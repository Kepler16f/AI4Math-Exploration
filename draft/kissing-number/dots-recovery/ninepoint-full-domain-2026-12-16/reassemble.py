#!/usr/bin/env python3
"""Reassemble original archive, verifying every part and final SHA-256."""
from pathlib import Path
import hashlib, json
here=Path(__file__).resolve().parent
m=json.loads((here/"manifest.json").read_text())
parts=[]
for r in m["parts"]:
    p=(here/r["path"]).read_bytes()
    assert len(p)==r["bytes"], r["path"]
    assert hashlib.sha256(p).hexdigest()==r["sha256"], r["path"]
    assert hashlib.sha1(b"blob "+str(len(p)).encode()+b"\0"+p).hexdigest()==r["git_blob"], r["path"]
    parts.append(p)
b=b"".join(parts)
assert len(b)==m["bytes"]
assert hashlib.sha256(b).hexdigest()==m["sha256"]
assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==m["git_blob"]
(here/m["archive"]).write_bytes(b)
print("PASS",m["archive"],len(b),m["sha256"])
