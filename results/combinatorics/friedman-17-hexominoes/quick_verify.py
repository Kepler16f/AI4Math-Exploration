#!/usr/bin/env python3
"""Review-package integrity and exact positive-witness checks.

This checker does not replay the large exhaustive negative searches. It independently
checks the hexomino catalogue, all marked placements, the saved explicit area-20/21
triple exclusions, and the regenerated atlas source, as well as replay summaries.
Uses only the Python standard library. Run at the root of the extracted package.
"""
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DIR = ((1, 0), (-1, 0), (0, 1), (0, -1))
EXPECTED_COUNTS = {15: 5, 16: 16, 17: 8, 18: 1, 19: 3, 20: 1, 22: 1}


def require(test, message):
    if not test:
        raise ValueError(message)


def cells(raw, label):
    require(isinstance(raw, list) and raw, f"{label}: not a nonempty coordinate list")
    require(all(isinstance(p, list) and len(p) == 2 and
                all(type(z) is int for z in p) for p in raw),
            f"{label}: coordinates must be pairs of integers")
    shape = tuple(map(tuple, raw))
    require(len(set(shape)) == len(shape), f"{label}: duplicate occupied cells")
    return shape


def connected(shape):
    universe = set(shape)
    seen = {shape[0]}
    queue = [shape[0]]
    for x, y in queue:
        for dx, dy in DIR:
            p = (x + dx, y + dy)
            if p in universe and p not in seen:
                seen.add(p)
                queue.append(p)
    return seen == universe


def orientations(shape):
    result = set()
    for swap in (0, 1):
        for sx in (-1, 1):
            for sy in (-1, 1):
                points = [(sx * p[swap], sy * p[1 - swap]) for p in shape]
                minx = min(x for x, _ in points)
                miny = min(y for _, y in points)
                result.add(tuple(sorted((x - minx, y - miny) for x, y in points)))
    return result


def canonical(shape):
    return min(orientations(shape))


def hex_catalogue():
    shapes = {((0, 0),)}
    counts = [1]
    for _ in range(5):
        shapes = {
            canonical(s + (p,))
            for s in shapes
            for x, y in s
            for dx, dy in DIR
            for p in [(x + dx, y + dy)]
            if p not in s
        }
        counts.append(len(shapes))
    require(counts == [1, 1, 2, 5, 12, 35], f"bad catalogue sizes: {counts}")
    return shapes


def has_pack(shape, frame, k):
    """Exact small-threshold mask search, independent of reproduction/verify.py."""
    if len(shape) * k > len(frame):
        return False
    index = {p: j for j, p in enumerate(frame)}
    masks = set()
    for orient in orientations(shape):
        # Every translate maps the fixed least orientation cell to a frame cell.
        ax, ay = orient[0]
        for x, y in frame:
            shiftx, shifty = x - ax, y - ay
            placed = [index.get((u + shiftx, v + shifty)) for u, v in orient]
            if None not in placed:
                masks.add(sum(1 << j for j in placed))
    m = sorted(masks)

    @lru_cache(None)
    def extend(i, occupied, left):
        if left == 0:
            return True
        return any(occupied & m[j] == 0 and extend(j + 1, occupied | m[j], left - 1)
                   for j in range(i, len(m) - left + 1))

    return extend(0, 0, k)


def check_witnesses(rep, paper):
    raw = (rep / "minima.jsonl").read_bytes()
    require((paper / "minima.jsonl").read_bytes() == raw, "paper witness input differs")
    rows = [json.loads(line) for line in raw.splitlines()]
    require(len(rows) == 35, "expected exactly 35 witness rows")
    require(Counter(row.get("minimum") for row in rows) == EXPECTED_COUNTS,
            "minimum-area frequencies mismatch")
    targets = set()
    for i, row in enumerate(rows, 1):
        title = f"row {i}"
        target = cells(row["target"], f"{title} target")
        frame = cells(row["frame"], f"{title} frame")
        require(len(target) == 6 and connected(target), f"{title}: not a hexomino")
        require(connected(frame), f"{title}: disconnected frame")
        key = canonical(target)
        require(key not in targets, f"{title}: duplicate free hexomino")
        targets.add(key)
        require(row["minimum"] == row["area"] == len(frame), f"{title}: area mismatch")
        k = row["count"]
        require(type(k) is int and k in (2, 3), f"{title}: wrong asserted count")
        copies = row["copies"]
        require(isinstance(copies, list) and len(copies) == k,
                f"{title}: wrong number of marked copies")
        used = set()
        for j, raw_copy in enumerate(copies, 1):
            part = cells(raw_copy, f"{title} marked copy {j}")
            require(len(part) == 6 and canonical(part) == key,
                    f"{title} marked copy {j}: not congruent to target")
            require(set(part) <= set(frame), f"{title} marked copy {j}: outside frame")
            require(not used.intersection(part), f"{title} marked copy {j}: overlap")
            used.update(part)
    require(targets == hex_catalogue(), "hexomino catalogue not covered exactly")
    require(Counter(row["count"] for row in rows) == {2: 34, 3: 1},
            "packing-number frequencies mismatch")

    out = subprocess.run([sys.executable, "-B", "verify.py", "minima.jsonl"],
                         cwd=rep, check=True, stdout=subprocess.PIPE).stdout
    result = [json.loads(line) for line in out.splitlines()]
    expected = [json.loads(line) for line in (rep / "verification.jsonl").read_bytes().splitlines()]
    require(len(result) == 35 and result == expected, "exact positive verification differs")

    # Regenerate the TeX source in isolation; do not modify the review package.
    with tempfile.TemporaryDirectory(prefix="friedman17-atlas-") as name:
        tmp = Path(name)
        for file in ("make_atlas.py", "minima.jsonl"):
            shutil.copyfile(paper / file, tmp / file)
        subprocess.run([sys.executable, "-B", "make_atlas.py"], cwd=tmp, check=True)
        require((paper / "atlas.tex").read_text(encoding="utf-8") ==
                (tmp / "atlas.tex").read_text(encoding="utf-8"),
                "atlas source does not match regeneration")


def check_reservoir_attachments(rep):
    """The archived reservoir verifier did not check this particular invariant."""
    path = rep / "baseline" / "reservoir_witnesses.jsonl"
    seen = set()
    for i, line in enumerate(path.read_text().splitlines(), 1):
        row = json.loads(line)
        target = cells(row["target"], f"reservoir {i} target")
        added = cells(row["added"], f"reservoir {i} attachment")
        key = canonical(target)
        require(key not in seen, f"reservoir {i}: repeated free target")
        seen.add(key)
        require(canonical(added) == key,
                f"reservoir {i}: attachment is not congruent to its target")
    require(seen == hex_catalogue(), "reservoir target catalogue not covered exactly")


def check_triple_exclusions(entries, area, target):
    seen = set()
    for i, entry in enumerate(entries, 1):
        label = f"E{area} exclusion {i}"
        frame = cells(entry["frame"], f"{label} frame")
        rival = cells(entry["competingShape"], f"{label} rival")
        key = canonical(frame)
        require(len(frame) == area and connected(frame), f"{label}: invalid frame")
        require(key not in seen, f"{label}: repeated free frame")
        seen.add(key)
        require(2 <= len(rival) <= area // 3 and connected(rival) and canonical(rival) != target,
                f"{label}: invalid rival")
        require(has_pack(target, frame, 3), f"{label}: target does not pack thrice")
        require(has_pack(rival, frame, 3) and not has_pack(rival, frame, 4),
                f"{label}: rival does not tie at three")


def check_saved_runs(audit, rep):
    d = (audit / "D19.log").read_text().splitlines()
    require("FAMILY 9 7765985" in d and "RESULT 24 9 3101993 70481 0" in d,
            "D19 replay totals mismatch")
    e_shape = canonical(((0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)))
    p = json.loads((audit / "E21-pair.json").read_text())
    require(canonical(cells(p["target"], "E21 pair target")) == e_shape and
            (p["area"], p["multiplicity"], p["family"], p["exactlyTwo"],
             p["compatible"], p["valid"], p["witnesses"]) ==
            (21, 2, 6008733, 3344622, 963757, 0, []),
            "E21 multiplicity-2 replay totals mismatch")
    t = json.loads((audit / "E21-triple.json").read_text())
    require(canonical(cells(t["target"], "E21 triple target")) == e_shape and
            (t["area"], t["multiplicity"], t["all"], t["containsThree"],
             t["good"], len(t["bad"])) == (21, 3, 1652, 246, [], 246),
            "E21 multiplicity-3 replay totals mismatch")
    check_triple_exclusions(t["bad"], 21, e_shape)
    t20 = json.loads((rep / "followup" / "f17v2_algebra_area20_mult3.json").read_text())
    require(canonical(cells(t20["target"], "E20 triple target")) == e_shape and
            (t20["area"], t20["multiplicity"], t20["all"],
             t20["good"], len(t20["bads"])) == (20, 3, 69, [], 2),
            "E20 multiplicity-3 replay totals mismatch")
    check_triple_exclusions(t20["bads"], 20, e_shape)


def main():
    rep = ROOT / "reproduction"
    check_witnesses(rep, ROOT / "paper")
    check_reservoir_attachments(rep)
    check_saved_runs(ROOT / "audit", rep)
    print("35 exact witnesses and all marked placements checked; free catalogue complete.")
    print("Atlas source matches regeneration; saved replay totals match.")
    print("35 reservoir attachments and 248 recorded area-20/21 triple rivals checked.")
    print("Exhaustive searches were not rerun.")


if __name__ == "__main__":
    main()
