# Independent replays

The [four coordinate witnesses](minima-witnesses.json) carry a shape ID,
target and frame row strings, and marked disjoint placements. Coordinates are
zero-based (column, row). These are the minimum witnesses of the public theorem.

From this directory, run:

    python3 H19Graph.py
    python3 verify_leaf_data.py
    python3 compact_t107.py
    python3 geo_minimum_rivals.py

The [independent area-19 C++ audit](AuditArea19.md) gives exact commands
and coverage arguments for the alternate donor choices. The
[minimum-search note](minimum-search.md) explains the mathematical reductions.
The audit scripts are independent checks; the end-to-end Lean result
does not assume their outputs. The 77-leaf data should not be used alone
as a coverage certificate.
