#!/usr/bin/env python3
"""tools/leanfast.py: the request signature follows the server's spec, and callbacks are verified the same way."""
import hashlib, hmac, importlib.util, pathlib
spec = importlib.util.spec_from_file_location("leanfast", pathlib.Path(__file__).resolve().parent.parent / "tools/leanfast.py")
lf = importlib.util.module_from_spec(spec); spec.loader.exec_module(lf)
secret, ts, body = "00" * 32, "1796500000", b'{"a":1}'
want = hmac.new(secret.encode(), f"{ts}.POST./v1/batches.{hashlib.sha256(body).hexdigest()}".encode(), hashlib.sha256).hexdigest()
assert lf.sign(secret, ts, "post", "/v1/batches", body) == want
empty = hashlib.sha256(b"").hexdigest()
assert lf.sign(secret, ts, "GET", "/v1/batches/x/events?after=0&wait=30", b"") == hmac.new(
    secret.encode(), f"{ts}.GET./v1/batches/x/events?after=0&wait=30.{empty}".encode(), hashlib.sha256).hexdigest()
h = {"X-LF-Timestamp": ts, "X-LF-Signature": want}
assert lf.verify_callback(secret, h, "POST", "/v1/batches", body, now=int(ts) + 10)
assert not lf.verify_callback(secret, h, "POST", "/v1/batches", body, now=int(ts) + 301)      # too old
assert not lf.verify_callback(secret, h, "POST", "/v1/batches", body + b" ", now=int(ts))     # body changed
assert not lf.verify_callback(secret, {}, "POST", "/v1/batches", body)                         # no headers
print("ok")
