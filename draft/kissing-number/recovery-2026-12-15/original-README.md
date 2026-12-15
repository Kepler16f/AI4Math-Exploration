# Five-dimensional kissing number: recovered draft evidence

Recovery snapshot: 2026-12-15. This is an incomplete research draft, not a proof that the five-dimensional kissing number is 40, not a new unconditional bound, and not a claim of originality or peer review.

## Archive coverage

- R01–R16, R18–R20, R22–R24: 22 original ZIP archives, including the initial 2026-12-13 archive.
- R21: seven recovered original loose files, plus new replay logs and independent exhaustive C++ input/output files.
- `geometry-recovery-2026-12-15`: the original recovered geometry TAR.GZ (15 files).
- 32 additional original standalone reports and verification records, grouped by round.
- R17: no original archive located in this recovery. Additional Dots-only certificates are not asserted to be fully recovered.

## Checks actually performed in this recovery

`recovery-audit.json` lists archive SHA-256 digests, all ZIP CRC checks and TAR member reads, and 1,529 matching entries in 23 available internal checksum manifests. Three archive SHA-256 values recorded in the external verification JSONs also match. These are integrity checks, not end-to-end mathematical proof verification of all rounds.

R21: both exact Python runs regenerated the two original verification JSON files byte-for-byte. Independent C++ exhaustive checks produced rewards 91 and 30. See `R21/replay-2026-12-15/`.

Reproduce R21 in a disposable copy of its directory (Python standard library, no `-O`; C++17 compiler):

```sh
python verify_r21.py full
python verify_r21.py zero
c++ -O2 -std=c++17 audit_joint.cpp -o audit_joint
./audit_joint < replay-2026-12-15/cpp_full.in
./audit_joint < replay-2026-12-15/cpp_zero.in
```

Expected: both Python runs print PASS; C++ prints `PASS exhaustive reward 91` and `PASS exhaustive reward 30`. Compare regenerated JSON against the archived originals. Other rounds' original verification claims, dependency versions, replay commands, and proof limitations are preserved inside the corresponding original archives/reports; their full mathematical replays were not rerun in this recovery.

## Archiving policy

Each subsequent research round should include original proof notes, certificate data, verifier source, reproducible commands, dependency versions, a SHA-256 manifest, replay results, and explicit unresolved cases. Do not label an unverified computational candidate as a theorem. Upload each completed round under this draft directory and verify the resulting commit. Preserve originals; never silently overwrite a differing existing file.
