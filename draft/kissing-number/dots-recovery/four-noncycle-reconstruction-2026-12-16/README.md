# Four complete seven-point noncycle exclusions (lossless archive)

2026-12-16 CST. This is the verified complete independent replacement for four graph classes, not the recovery of the original Dots source or original leaf counts. The attached ZIP contains the full proof note, original rational dual trees, compressed integer-positive-definite-matrix witness trees, two independent exact Python checkers, optional generation/conversion code, execution logs and an internal SHA-256 manifest.

| graph6 (backtick literal in first row) | Nodes | Excluded leaves | Maximum depth |
|---|---:|---:|---:|
| FCR`o | 245 | 123 | 11 |
| FCpr_ | 477 | 239 | 13 |
| FCrb_ | 673 | 337 | 14 |
| FCzb_ | 177 | 89 | 9 |

Both exact checkers were freshly run again after verifying the manifest of all 19 payload files. All 788 leaves passed, and both full coverage trees terminated with no open leaves. The original ZIP was transmitted losslessly; SHA-256: 02b19131623a4f8cf59147146738debfeee8055574a61da25c2beae5ca40b2cb; Git blob SHA-1: 48a4b531c223e2517f41463177c12da1c0bbe5bc.

Extract the ZIP in this directory and run with assertions enabled:

    sha256sum -c SHA256SUMS
    python verify_dual.py FCR-o-dual.json FCpr_-dual.json FCrb_-dual.json FCzb_-dual.json
    python verify_compact.py FCR-o-compact.bin.z FCpr_-compact.bin.z FCrb_-compact.bin.z FCzb_-compact.bin.z

Required premises: fully replayed Geo16C and Lens72, the independent 18-pair exclusion and anchor-promotion inequalities in ../anchor-promotion-2026-12-16/, and the seven-vertex graph census. These certificates cover the full continuous Gram entry boxes (without rank restrictions), and each leaf is checked using exact rational/integer arithmetic, not a solver status. See the archive's README.md for the mathematical proof and reproduction details. The optional discovery generator uses NumPy/SciPy, but neither exact verifier requires them.

This leaves FCpb_ (the five-cycle/four-cycle shared-edge graph) and C7 as the remaining unrestricted order-seven graph classes. The complete C7/C9 historical certificates and original order-nine per-graph correspondence are still missing; the preceding independently reconstructed near-contact domains remain restricted results. No global kissing-number improvement or Lean formalization is claimed.
