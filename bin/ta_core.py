"""Collection engine: REST pull and S3-compatible object pull.

No Splunk import here, so the whole module runs in unit tests.
"""
import csv
import datetime as dt
import email.utils
import gzip
import hashlib
import hmac
import io
import itertools
import json
import random
import re
import time
from urllib.parse import quote, urljoin, urlsplit

import requests

RETRY_STATUS = (429, 500, 502, 503, 504)
MAX_IDS = 20000
MAX_PAGES = 10000


class ApiError(Exception):
    """The remote service refused a request or answered something unusable."""

    def __init__(self, message, status=None):
        super().__init__(message)
        self.status = status


# ------------------------------------------------------------------ helpers
def tmpl(text, ctx):
    return re.sub(r"\{(\w+)\}", lambda m: str(ctx.get(m.group(1), m.group(0))), text)


def dig(obj, path):
    if not path:
        return obj
    for key in path.split("."):
        if not isinstance(obj, dict):
            return None
        obj = obj.get(key)
    return obj


def parse_ts(value):
    """Epoch seconds from epoch s/ms/us/ns or an ISO 8601 text; None if neither. No zone means UTC."""
    if isinstance(value, bool) or value in (None, ""):
        return None
    if isinstance(value, str) and re.fullmatch(r"\d+(\.\d+)?", value):
        value = float(value)
    if isinstance(value, (int, float)):
        for limit, div in ((1e17, 1e9), (1e14, 1e6), (1e11, 1e3)):
            if value >= limit:
                return value / div
        return float(value)
    m = re.match(
        r"(\d{4})-(\d\d)-(\d\d)(?:[T ](\d\d):(\d\d)(?::(\d\d)(?:[.,](\d+))?)?)?\s*(Z|UTC|[+-]\d\d:?\d\d)?$",
        str(value).strip(),
    )
    if not m:
        return None
    y, mo, d, h, mi, s, frac, zone = m.groups()
    try:
        base = dt.datetime(int(y), int(mo), int(d), int(h or 0), int(mi or 0), min(int(s or 0), 59),
                           tzinfo=dt.timezone.utc).timestamp()
    except ValueError:
        return None
    if frac:
        base += float("0." + frac)
    if zone and zone[0] in "+-":
        z = zone.replace(":", "")
        off = int(z[1:3]) * 3600 + int(z[3:5]) * 60
        base -= off if z[0] == "+" else -off
    return base


def fmt_ts(epoch, style):
    if style == "epoch":
        return int(epoch)
    if style == "epoch_ms":
        return int(epoch * 1000)
    d = dt.datetime.fromtimestamp(epoch, dt.timezone.utc)
    return d.strftime({
        "iso": "%Y-%m-%dT%H:%M:%SZ",
        "iso_ms": "%Y-%m-%dT%H:%M:%S.000Z",
        "iso_nz": "%Y-%m-%dT%H:%M:%S",
        "sql": "%Y-%m-%d %H:%M:%S",
        "date": "%Y-%m-%d",
        "dmy": "%d/%m/%Y",
    }[style])


# --------------------------------------------------------------------- HTTP
class Http:
    """HTTP client with retries. Every outbound call of the add-on goes through it, so the proxy always applies."""

    def __init__(self, proxies=None, timeout=60, retries=5, sleep=time.sleep, log=None, require_https=True):
        self.session = requests.Session()
        self.session.trust_env = False
        self.session.proxies = proxies or {}
        self.timeout, self.retries, self.sleep, self.log = timeout, retries, sleep, log
        self.require_https = require_https
        self.session.headers["User-Agent"] = "Splunk-Add-on/1.0"

    def call(self, method, url, **kw):
        if self.require_https and not url.lower().startswith("https://"):
            raise ApiError("Only https:// URLs are allowed")
        where = url.split("?")[0]
        for attempt in range(self.retries + 1):
            wait, why, status = None, "", None
            try:
                # A redirect could carry a credential header to another host: never follow one.
                resp = self.session.request(method, url, timeout=self.timeout, allow_redirects=False, **kw)
                status = resp.status_code
                if status < 300:
                    return resp
                why = "HTTP %s" % status
                if status not in RETRY_STATUS:
                    raise ApiError("%s %s: %s %s" % (method, where, why, resp.text[:300]), status)
                wait = self._retry_after(resp.headers.get("Retry-After"))
            except (requests.ConnectionError, requests.Timeout) as exc:
                why = type(exc).__name__
            if attempt == self.retries:
                raise ApiError("%s %s: %s after %d attempts" % (method, where, why, attempt + 1), status)
            wait = min(2 ** attempt, 60) + random.random() if wait is None else wait
            if self.log:
                self.log.warning("%s %s: %s, retry in %.0f s", method, where, why, wait)
            self.sleep(wait)

    @staticmethod
    def _retry_after(value):
        if not value:
            return None
        if value.isdigit():
            return min(int(value), 300)
        try:
            return max(0, min(email.utils.parsedate_to_datetime(value).timestamp() - time.time(), 300))
        except (TypeError, ValueError):
            return None

    def json(self, method, url, **kw):
        resp = self.call(method, url, **kw)
        if not resp.content:
            return None
        try:
            return resp.json()
        except ValueError:
            raise ApiError("%s %s: the answer is not JSON" % (method, url.split("?")[0]), resp.status_code)


# --------------------------------------------------------------------- auth
class Auth:
    def __init__(self, spec, ctx, http):
        self.spec, self.ctx, self.http, self.expires = spec, dict(ctx), http, 0

    def kwargs(self):
        token = self.spec.get("token")
        if token and time.time() >= self.expires:
            kw = {"headers": {"Accept": "application/json"}}
            if token.get("basic"):
                kw["auth"] = tuple(self.ctx.get(k, "") for k in token["basic"])
            for kind in ("json", "data"):
                if kind in token:
                    kw[kind] = {k: tmpl(v, self.ctx) for k, v in token[kind].items() if tmpl(v, self.ctx) != ""}
            body = self.http.json("POST", tmpl(token["url"], self.ctx), **kw)
            value = dig(body, token["field"])
            if not value:
                raise ApiError("The token endpoint returned no token")
            self.ctx["token"] = value
            self.expires = time.time() + token.get("ttl", 240)
        kw = {"headers": {"Accept": "application/json"}}
        kw["headers"].update({k: tmpl(v, self.ctx) for k, v in self.spec.get("headers", {}).items()})
        if self.spec.get("basic"):
            kw["auth"] = tuple(self.ctx.get(k, "") for k in self.spec["basic"])
        return kw


# -------------------------------------------------------------- deduplication
class Window:
    """Keeps the newest time seen and the ids that the next poll may be served again."""

    def __init__(self, state, start, overlap):
        self.state = state
        self.since = state.get("since", start)
        self.floor = self.since - overlap
        self.overlap = overlap
        self.ids = dict(state.get("ids", {}))
        self.newest = self.since

    def is_new(self, key, ts):
        if ts < self.floor or key in self.ids:
            return False
        self.ids[key] = ts
        self.newest = max(self.newest, ts)
        return True

    def commit(self, advance=True):
        since = self.newest if advance else self.since
        keep = {k: t for k, t in self.ids.items() if t >= since - self.overlap}
        if len(keep) > MAX_IDS:
            keep = dict(sorted(keep.items(), key=lambda kv: kv[1])[-MAX_IDS:])
        self.state["since"], self.state["ids"] = since, keep


def record_key(rec, path):
    value = dig(rec, path) if path else None
    if value in (None, ""):
        value = json.dumps(rec, sort_keys=True, default=str)
    return hashlib.sha1(str(value).encode("utf-8", "replace")).hexdigest()[:16]


# ---------------------------------------------------------------- REST pull
def collect(spec, ctx, state, http, emit, save, now=None):
    """Poll one stream once. emit(record, epoch) is called for each new record, save() after each safe point."""
    now = time.time() if now is None else now
    if spec.get("handler"):
        return HANDLERS[spec["handler"]](spec, ctx, state, http, emit, save, now)
    return _pull(spec, ctx, state, http, emit, save, now)


def _same_origin(url, base):
    a, b = urlsplit(url), urlsplit(base)
    return (a.scheme, a.netloc) == (b.scheme, b.netloc)


def _pull(spec, ctx, state, http, emit, save, now):
    auth = Auth(spec, ctx, http)
    win = Window(state, now - int(ctx.get("lookback_hours", 24)) * 3600, spec.get("overlap", 300))
    page = spec.get("page") or {}
    size = page.get("size")
    params = {k: (tmpl(v, ctx) if isinstance(v, str) else v) for k, v in spec.get("params", {}).items()}
    params = {k: v for k, v in params.items() if v != ""}
    if spec.get("start"):
        name, style = spec["start"][:2]
        pattern = spec["start"][2] if len(spec["start"]) > 2 else "%s"
        value = fmt_ts(win.floor, style)
        params[name] = value if pattern == "%s" else pattern % value
    if spec.get("end"):
        params[spec["end"][0]] = fmt_ts(now, spec["end"][1])
    if page.get("size_param"):
        params[page["size_param"]] = size
    kind = page.get("type")
    position = page.get("start", 0 if kind == "offset" else 1)
    if kind in ("page", "offset", "page_next"):
        params[page["param"]] = position
    base = url = tmpl(spec["url"], ctx)
    asc, count, seen_pages = spec.get("order") == "asc", 0, set()
    try:
        for _ in range(MAX_PAGES):
            kw = auth.kwargs()
            if spec.get("send") == "json":
                kw["json"] = params
            elif params:
                kw["params"] = params
            body = http.json(spec.get("method", "GET"), url, **kw)
            recs = dig(body, spec.get("records", ""))
            recs = [] if recs is None else recs if isinstance(recs, list) else [recs]
            older = False
            for rec in recs:
                ts = parse_ts(dig(rec, spec["time"]))
                stamp = now if ts is None else ts
                older = older or stamp < win.floor
                if win.is_new(record_key(rec, spec.get("id")), stamp):
                    emit(rec, stamp)
                    count += 1
            if asc:
                win.commit()
                save()
            if spec.get("order") == "desc" and older:
                break
            # next page
            if kind in ("page", "offset"):
                if len(recs) < size:
                    break
                position += size if kind == "offset" else 1
                params[page["param"]] = position
                continue
            if kind not in ("page_next", "cursor", "url"):
                break
            nxt = dig(body, page["path"])
            if not nxt or str(nxt) in seen_pages:
                break
            seen_pages.add(str(nxt))
            if kind == "url":
                url = urljoin(base, str(nxt))
                if not _same_origin(url, base):
                    raise ApiError("The next page points to another host: refused")
                params = {}
            else:
                if page.get("only"):
                    params = {k: v for k, v in params.items() if k == page.get("size_param")}
                params[page["param"]] = nxt
    except Exception:
        # Remember what was sent, but do not move the start: the next poll fills the gap without duplicates.
        win.commit(advance=asc)
        save()
        raise
    win.commit()
    save()
    return count


# ----------------------------------------------------------- vendor handlers
def _id_stream(spec, ctx, state, http, emit, save, now):
    """Records are read by increasing numeric id (startid); an optional delta call returns the updated ones."""
    auth, count = Auth(spec, ctx, http), 0
    url, take = tmpl(spec["url"], ctx), 1000
    days = max(1, int(ctx.get("lookback_hours", 24)) // 24)
    while not state.get("history_done"):
        params = {"take": take}
        if state.get("start_id") is None:
            params["days"] = days
            if spec.get("delta"):
                params["startid"] = 0
        else:
            params["startid"] = state["start_id"]
        body = http.json("GET", url, params=params, **auth.kwargs())
        recs = dig(body, spec.get("records", "")) or []
        for rec in recs:
            emit(rec, parse_ts(dig(rec, spec["time"])) or now)
            count += 1
        if recs:
            state["start_id"] = max(int(r["id"]) for r in recs) + 1
        done = not recs if spec.get("delta") else len(recs) < take
        if done:
            if spec.get("delta"):
                state["delta_time"] = body.get("timeNow")
                state["history_done"] = True
            save()
            return count
        save()
    body = http.json("GET", url, params={"deltaTime": state["delta_time"]}, **auth.kwargs())
    for rec in body.get("entries") or []:
        emit(rec, parse_ts(dig(rec, spec["time"])) or now)
        count += 1
    state["delta_time"] = body.get("timeNow", state["delta_time"])
    save()
    return count


def _day_stream(spec, ctx, state, http, emit, save, now):
    """The API only filters by whole days: read day by day and drop what was already sent."""
    auth, count = Auth(spec, ctx, http), 0
    win = Window(state, now - int(ctx.get("lookback_hours", 24)) * 3600, 86400)
    day = win.since - win.since % 86400
    while day <= now:
        params = {"from": fmt_ts(day, "dmy"), "to": fmt_ts(day + 86400, "dmy")}
        for rec in http.json("GET", tmpl(spec["url"], ctx), params=params, **auth.kwargs()) or []:
            stamp = parse_ts(dig(rec, spec["time"])) or now
            if win.is_new(record_key(rec, None), stamp):
                emit(rec, stamp)
                count += 1
        win.commit()
        save()
        day += 86400
    return count


def _thor(spec, ctx, state, http, emit, save, now):
    """Finished scans first, then the JSON log of each one."""
    auth, count, base = Auth(spec, ctx, http), 0, ctx["url"].rstrip("/")
    since = int(state.get("since", now - int(ctx.get("lookback_hours", 24)) * 3600))
    done, offset, scans = set(state.get("scans", [])), 0, []
    while True:
        body = http.json("GET", base + "/v1/scan/search", params={
            "limit": 100, "offset": offset, "order_dir": "ASC", "order_field": "last_launcher_update",
            "condition": 'last_launcher_update >= %d AND (status = "successful" OR status = "failed")' % since,
        }, **auth.kwargs())
        data = body.get("data") or []
        scans += [s for s in data if not s.get("logs_encrypted") and "thor.json" in (s.get("available_logs") or [])]
        offset += 100
        if len(data) < 100:
            break
    for scan in scans:
        if scan["id"] in done:
            continue
        text = http.call("GET", base + "/v1/scan/log", params={"scan": scan["id"], "log": "thor.json"},
                         **auth.kwargs()).text
        for line in text.splitlines():
            if not line.strip():
                continue
            try:
                rec = json.loads(line)
            except ValueError:
                continue
            rec.setdefault("scan_id", scan["id"])
            emit(rec, parse_ts(rec.get("time")) or now)
            count += 1
        update = parse_ts(scan.get("last_launcher_update")) or since
        done = {scan["id"]} if update > since else done | {scan["id"]}
        since = max(since, int(update))
        state["since"], state["scans"] = since, sorted(done)
        save()
    return count


def _greenhouse(spec, ctx, state, http, emit, save, now):
    auth, count = Auth(spec, ctx, http), 0
    win = Window(state, now - int(ctx.get("lookback_hours", 24)) * 3600, 300)
    params = {"paging": "true", "after_time": fmt_ts(win.floor, "iso"), "before_time": fmt_ts(now, "iso")}
    extra = {}
    try:
        for _ in range(MAX_PAGES):
            kw = auth.kwargs()
            kw["headers"].update({"Size": "500"}, **extra)
            body = http.json("GET", tmpl(spec["url"], ctx), params=params, **kw)
            for rec in body.get("results") or []:
                stamp = parse_ts(rec.get("event_time")) or now
                if win.is_new(record_key(rec, None), stamp):
                    emit(rec, stamp)
                    count += 1
            paging = body.get("paging") or {}
            if not paging.get("next_search_after"):
                break
            extra = {"Pit-Id": str(paging["pit_id"]), "Search-After": str(paging["next_search_after"])}
    except Exception:
        win.commit(advance=False)
        save()
        raise
    win.commit()
    save()
    return count


def _smartsheet(spec, ctx, state, http, emit, save, now):
    auth, count = Auth(spec, ctx, http), 0
    for _ in range(MAX_PAGES):
        params = {"maxCount": 1000}
        if state.get("position"):
            params["streamPosition"] = state["position"]
        else:
            params["since"] = fmt_ts(now - int(ctx.get("lookback_hours", 24)) * 3600, "iso")
        body = http.json("GET", tmpl(spec["url"], ctx), params=params, **auth.kwargs())
        for rec in body.get("data") or []:
            emit(rec, parse_ts(rec.get("eventTimestamp")) or now)
            count += 1
        state["position"] = body.get("nextStreamPosition") or state.get("position")
        save()
        if not body.get("moreAvailable"):
            break
    return count


def _metabase(spec, ctx, state, http, emit, save, now):
    auth, count, table, col = Auth(spec, ctx, http), 0, spec["table"], spec["time"]
    win = Window(state, now - int(ctx.get("lookback_hours", 24)) * 3600, 120)
    offset, size = 0, 2000
    while True:
        # Table and column come from the add-on, dates are formatted here: no user text reaches the SQL.
        sql = "SELECT * FROM %s WHERE %s >= '%s' AND %s < '%s' ORDER BY %s ASC, id ASC LIMIT %d OFFSET %d" % (
            table, col, fmt_ts(win.floor, "sql"), col, fmt_ts(now, "sql"), col, size, offset)
        rows = http.json("POST", ctx["url"].rstrip("/") + "/api/dataset/json", json={
            "database": int(ctx["database_id"]), "type": "native", "parameters": [],
            "native": {"query": sql, "template-tags": {}}}, **auth.kwargs())
        if not isinstance(rows, list):
            raise ApiError("Metabase query failed: %s" % str(dig(rows, "error") or "unexpected answer")[:200])
        for rec in rows:
            stamp = parse_ts(rec.get(col)) or now
            if win.is_new(record_key(rec, "id"), stamp):
                emit(dict(rec, metabase_table=table), stamp)
                count += 1
        win.commit(advance=len(rows) < size)
        save()
        if len(rows) < size:
            return count
        offset += size


# ----------------------------------------------------- S3-compatible storage
def _sign(key, msg):
    return hmac.new(key, msg.encode("utf-8"), hashlib.sha256).digest()


def s3_headers(method, url, query, region, access, secret, now=None):
    """AWS Signature Version 4 for a request without a body."""
    stamp = dt.datetime.fromtimestamp(time.time() if now is None else now, dt.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    day, parts = stamp[:8], urlsplit(url)
    empty = hashlib.sha256(b"").hexdigest()
    signed = {"host": parts.netloc, "x-amz-content-sha256": empty, "x-amz-date": stamp}
    names = ";".join(sorted(signed))
    canonical = "\n".join([method, parts.path or "/", query,
                           "".join("%s:%s\n" % (k, signed[k]) for k in sorted(signed)), names, empty])
    scope = "%s/%s/s3/aws4_request" % (day, region)
    text = "\n".join(["AWS4-HMAC-SHA256", stamp, scope, hashlib.sha256(canonical.encode()).hexdigest()])
    key = _sign(_sign(_sign(_sign(("AWS4" + secret).encode(), day), region), "s3"), "aws4_request")
    sig = hmac.new(key, text.encode(), hashlib.sha256).hexdigest()
    return {"x-amz-content-sha256": empty, "x-amz-date": stamp,
            "Authorization": "AWS4-HMAC-SHA256 Credential=%s/%s, SignedHeaders=%s, Signature=%s" % (
                access, scope, names, sig)}


class S3:
    def __init__(self, ctx, http):
        self.ctx, self.http = ctx, http
        endpoint = tmpl(ctx.get("endpoint") or "https://{bucket}.s3.{region}.amazonaws.com", ctx).rstrip("/")
        has_bucket = "{bucket}" in (ctx.get("endpoint") or "{bucket}")
        self.root = endpoint if has_bucket else endpoint + "/" + quote(ctx["bucket"], safe="")

    def get(self, key="", query=None):
        qs = "&".join("%s=%s" % (quote(k, safe=""), quote(str(v), safe="")) for k, v in sorted((query or {}).items()))
        url = self.root + "/" + quote(key, safe="/~")
        headers = s3_headers("GET", url, qs, self.ctx["region"], self.ctx["access_key_id"],
                             self.ctx["secret_access_key"])
        return self.http.call("GET", url + ("?" + qs if qs else ""), headers=headers)

    def list(self, prefix):
        # shortcut: lists the whole prefix at each poll, use date-based prefixes above about 1 million objects
        from defusedxml import ElementTree

        token = None
        while True:
            query = {"list-type": "2", "prefix": prefix, "max-keys": "1000"}
            if token:
                query["continuation-token"] = token
            root = ElementTree.fromstring(self.get("", query).content)
            ns = root.tag.split("}")[0] + "}" if root.tag.startswith("{") else ""
            for item in root.iter(ns + "Contents"):
                yield item.findtext(ns + "Key"), parse_ts(item.findtext(ns + "LastModified")), int(
                    item.findtext(ns + "Size") or 0)
            token = root.findtext(ns + "NextContinuationToken")
            if root.findtext(ns + "IsTruncated") != "true" or not token:
                return


def parse_object(data, fmt="auto"):
    """Yield records from an object: gzip or plain; JSON lines, JSON array, {"Records": []}, CSV or text lines.
    Line formats are read as a stream, so that a large object does not fill the memory."""
    raw = io.BytesIO(data)
    if data[:2] == b"\x1f\x8b":
        raw = io.BufferedReader(gzip.GzipFile(fileobj=raw), 1 << 20)
    text = io.TextIOWrapper(raw, "utf-8-sig", "replace", newline="" if fmt == "csv" else None)
    if fmt == "csv":
        for row in csv.DictReader(text):
            yield {k: v for k, v in row.items() if k and v not in (None, "")}
        return
    if fmt == "text":
        for line in text:
            if line.strip():
                yield line.rstrip("\n")
        return
    first, second = "", ""
    for line in text:
        if line.strip():
            first, second = (first, line) if first else (line, "")
            if second:
                break
    try:
        head = json.loads(first) if first else None
        lines = bool(second)
    except ValueError:
        head, lines = None, second and first.lstrip()[:1] not in "[{"
    if not first:
        return
    if not lines:
        whole = head
        if head is None:
            body = first + second + text.read()
            try:
                whole = json.loads(body)
            except ValueError:
                whole = [ln for ln in body.split("\n") if ln.strip()]
        if isinstance(whole, dict):
            for name in ("Records", "records", "events"):
                if isinstance(whole.get(name), list):
                    whole = whole[name]
                    break
        for rec in whole if isinstance(whole, list) else [whole]:
            yield rec
        return
    for line in itertools.chain((first, second), text):
        if line.strip():
            try:
                yield json.loads(line)
            except ValueError:
                yield line.rstrip("\n")


def _s3(spec, ctx, state, http, emit, save, now):
    s3, count = S3(ctx, http), 0
    win = Window(state, now - int(ctx.get("lookback_hours", 24)) * 3600, 0)
    objects = sorted((o for o in s3.list(ctx.get("prefix") or "") if o[2] and o[1]), key=lambda o: (o[1], o[0]))
    for key, modified, _size in objects:
        # The key alone is not enough: a daily report is rewritten under the same name.
        if not win.is_new("%s@%s" % (key, modified), modified):
            continue
        try:
            for rec in parse_object(s3.get(key).content, spec.get("format", "auto")):
                stamp = parse_ts(dig(rec, spec["time"])) if spec.get("time") and isinstance(rec, dict) else None
                emit(rec, stamp)
                count += 1
        except (OSError, EOFError) as exc:
            if http.log:
                http.log.error("object %s skipped, not readable: %s", key, exc)
        win.commit()
        save()
    return count


HANDLERS = {"id_stream": _id_stream, "day_stream": _day_stream, "thor": _thor, "greenhouse": _greenhouse,
            "smartsheet": _smartsheet, "metabase": _metabase, "s3": _s3}
