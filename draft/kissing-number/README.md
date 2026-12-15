# Five-dimensional kissing-number research — draft evidence

Recovery and remote integrity audit: 2026-12-15. **This is an incomplete research draft; it does not prove the five-dimensional kissing number is 40.**

## Recovered material

- R01–R16, R18–R20, R22–R24: 22 original ZIP archives, 19 stored intact and R11–R13 stored as exact binary parts because the upload interface could not handle the complete files.
- R21: all seven original loose files, exact Python verification records and independent C++ replay (rewards 91 and 30).
- 32 other original standalone reports/verification files; 39 original standalone files including R21.
- R17: a newly reconstructed analytic note, not a recovered original computational certificate.
- Geometry: original 15-member TAR.GZ, extracted notes/checkers, fresh replay logs.
- Dots combinatorics: independently enumerated 6 order-7 and 170 order-9 strictly expanding triangle-free residual graph classes. This is not a geometric infeasibility certificate.

## Reproduction and audit

After cloning, enter this directory and run:

```sh
python reassemble.py --verify-only
python reassemble.py
```

The second command writes the three original ZIPs, checking SHA-256. Preserve the binary parts. See [original recovery manifest](recovery-2026-12-15/original-SHA256SUMS), [archive integrity audit](recovery-audit.json), and [remote Git audit](recovery-2026-12-15/remote-audit.json). The audited tree had 145 files; 88 transport entries (85 whole files and three split originals) and 39 standalone original files matched their local identities. All nine binary parts matched. Internal archive verification previously checked 1,529 checksum entries in 23 available manifests. Integrity checks are not end-to-end mathematical replay.

[R21 independent replay](R21/FRESH_CPP_REPLAY.md), [geometry recovery](geometry-recovery-2026-12-15/), [residual graph census](dots-recovery/graph-census/).

## Remaining gaps

Read [MISSING_CERTIFICATES.md](MISSING_CERTIFICATES.md). In particular the original Dots C7 interval exclusion and per-graph geometric exclusions are not fully recovered; reconstructed graph counts do not establish these exclusions. Five main geometry enumeration replays in the fresh check did not finish within the time limit. Historical verification records remain archived as such.

## Mandatory archiving policy for future rounds

For **every** research round, archive under this draft directory: dated proof notes with explicit assumptions, raw certificates, verifier/source and dependency versions, replay commands/logs, SHA-256 manifest, and precise unresolved cases. Independently verify what can be verified, clearly mark partial or conjectural results, commit each round to GitHub, and check the remote commit and file identities before reporting the round complete. Do not postpone uploads until a final proof; do not overwrite differing originals silently. Draft archiving is not publication or a claim of originality.
