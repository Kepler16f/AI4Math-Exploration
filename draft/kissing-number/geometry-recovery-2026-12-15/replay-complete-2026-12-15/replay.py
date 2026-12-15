#!/usr/bin/env python3
"""Cold replay of the restored geometry suite. Python stdlib and g++ only.
Run from any directory; do not use python -O or compile with -DNDEBUG.
The generated raw logs are stored in a temporary or user-selected directory.
"""
import hashlib
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path
import tempfile

here = Path(__file__).resolve().parent
src = here.parent / "rebuilt_geo16"
out = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(tempfile.mkdtemp(prefix="kissing-replay-"))
out.mkdir(parents=True, exist_ok=True)

def run(name, cmd):
    print("RUN", name, flush=True)
    with (out / (name + ".log")).open("wb") as f:
        p = subprocess.run(cmd, cwd=src, stdout=f, stderr=subprocess.STDOUT)
    (out / (name + ".status")).write_text(str(p.returncode) + "\n")
    if p.returncode:
        raise RuntimeError((name, p.returncode, out))
    return (out / (name + ".log")).read_text()

for line in (here / "source-git-blobs.txt").read_text().splitlines():
    h, name = line.split()
    b = (src / name).read_bytes()
    assert hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest() == h, name

for x in ["triverify", "v3", "v4", "v11", "lens1", "lens3"]:
    run(x + ".compile", ["g++", "-O3", "-std=c++20", str(src / (x + ".cpp")), "-o", str(out / x)])
for line in (here / "triangle-tests.txt").read_text().splitlines():
    run("tri-" + line.replace(" ", "_"), [str(out / "triverify"), *line.split()])
for x in ["checklens.py", "checklens3.py", "checklens4.py"]:
    run(x, [sys.executable, str(src / x)])

expected = {"v3":[493,181,62,2,0], "v4":[536,188,67,2,0],
            "v11":[614,235,85,7,0], "lens1":[638,121,22,0], "lens3":[1104,298,45,0]}
for name, tail in expected.items():
    log = run(name, [str(out / name)])
    rows = [l.split() for l in log.splitlines() if re.match(r"^\d+ ", l)]
    end = 14 if name.startswith("lens") else 15
    actual = [int(x[4]) for x in rows if 11 <= int(x[0]) <= end]
    assert actual == tail, (name, actual)
    if name.startswith("v"):
        assert all(x[-3:-1] == ["0","0"] for x in rows)
    if name == "lens3":
        assert [int(x.split()[4]) for x in log.splitlines() if re.match(r"^weak \d+ ", x)] == [0,16,0,0,0]
        assert [int(x[5]) for x in rows if int(x[0]) in [12,13]] == [74053,68242]
    if name == "lens1":
        assert [int(x[5]) for x in rows if int(x[0]) in [12,13]] == [60793,53107]
    if name == "v11":
        assert [int(x.split()[2]) for x in log.splitlines() if x.startswith("forward ")] == [15,0,0,0,0]
    print(name, "PASS", actual, flush=True)

c,k = F(5289,34168),F(1763,4271)
t = F(4,3)*c
s = 1-t
assert 2*t == k
assert (c-F(3,4)*t*t)/s**2 == F(5289,27116) > F(3,16)
assert k/s == F(3526,6779)
assert k*t/s**2 == F(6216338,45954841)
assert 2*k*t/(17*s**2) == F(12432676,781232297)
print("PASS: all 5 main enumerations, 27 triangle tests, 3 polynomial checkers, rational constants")
print("Raw logs:",out)
