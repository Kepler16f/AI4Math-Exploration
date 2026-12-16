#!/usr/bin/env python3
"""Reassemble deterministic gzip archives; verify SHA-256 of every part and output."""
import argparse, hashlib, json
from pathlib import Path
import urllib.request
P = Path(__file__).resolve().parent
URL = ("https://raw.githubusercontent.com/Kepler16f/AI4Math-Exploration/main/"
       "draft/kissing-number/dots-recovery/16-pair-bridge-and-c9-exact-improvements-2026-12-16/parts/")
ap = argparse.ArgumentParser()
ap.add_argument("--download", action="store_true", help="download any missing chunks from GitHub")
args = ap.parse_args()
M = json.loads((P / "manifest.json").read_text())
for name, spec in M.items():
    target = P / name
    tmp = target.with_suffix(".tmp")
    h = hashlib.sha256()
    total = 0
    with tmp.open("wb") as output:
        for entry in spec["parts"]:
            path = P / "parts" / entry["name"]
            if args.download and not path.exists():
                path.parent.mkdir(exist_ok=True)
                with urllib.request.urlopen(URL + entry["name"], timeout=90) as r:
                    b = r.read(entry["bytes"] + 1)
            else:
                b = path.read_bytes()
            if len(b) != entry["bytes"] or hashlib.sha256(b).hexdigest() != entry["sha256"]:
                raise ValueError("bad part: " + entry["name"])
            if args.download and not path.exists():
                path.write_bytes(b)
            total += len(b)
            h.update(b)
            output.write(b)
    if total != spec["bytes"] or h.hexdigest() != spec["sha256"]:
        raise ValueError("bad archive: " + name)
    tmp.replace(target)
    print("PASS", name, total, h.hexdigest())
