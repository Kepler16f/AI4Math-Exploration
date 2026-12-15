# Fresh complete replay of the recovered geometry suite

2026-12-15 UTC. All five previously timed-out principal enumerations now reached their terminal zero-survivor layers on the restored, hash-matched sources. All 27 distinct prerequisite triverify invocations and all three polynomial checkers were also freshly executed, each with exit status 0.

The terminal integer counts, including exceptional forward/weak classes and spectral cap checkpoints, were independently parsed from the execution logs. The compiler was GCC 14.2.0, with -O3 -std=c++20 and assertions enabled; Python 3.13.5 was used.

| Program | Ordinary survivors at k=11,...,terminal | Exit |
|---|---|---|
| v3 | 493,181,62,2,0 | 0 |
| v4 | 536,188,67,2,0 | 0 |
| v11 | 614,235,85,7,0 | 0 |
| lens1 | 638,121,22,0 | 0 |
| lens3 | 1104,298,45,0 | 0 |

v11 forward counts: 15,0,0,0,0. lens3 weak counts: 0,16,0,0,0. The lens1 k=12,13 cap records are 60793 and 53107; lens3 records are 74053 and 68242.

Files in this directory:
- main-normalized.log: observed main execution output with variable timing columns removed.
- triangle-tests.txt: all 27 distinct executed command arguments (all exit 0).
- source-git-blobs.txt: local Git blob hashes matched against repository tree f3a0d27aaf364a43d2ca1e3ea5ecea000e98a76c.
- replay.py: convenient cold-replay wrapper; compiles the existing exact checkers, saves fresh raw output and validates key counts. The constituent commands and the corresponding output checks were executed separately in this round; the combined wrapper is a newly assembled reproduction entry point.

These are successful replays of the existing proof/checker suite, not an external mathematical review or Lean formalization. They do not establish the reported 54 contact-arrangement / 105001-leaf C7 result or the five other order-seven exclusions, nor the original per-graph nine-point certificates. They do close the previously reported incomplete execution of the five archived main enumerators.
