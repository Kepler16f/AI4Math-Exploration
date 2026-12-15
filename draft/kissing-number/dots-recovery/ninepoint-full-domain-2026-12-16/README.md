# Nine-point full-domain certificate recovery

2026-12-16 CST. Independently reconstructed full continuous-domain exclusions for seven distinct order-nine residual deep graph classes with sixteen exact antipodal pairs. This is not a recovery of the historical Dots 87/56 graph-ID mapping, nor of the original C9 leaf tree. No global kissing-number improvement is claimed.

| graph6 | edges | excluded leaves | open |
|---|---:|---:|---:|
| H?bbrpw | 16 | 330 | 0 |
| H?bfBpw | 15 | 355 | 0 |
| H?bfbpw | 16 | 805 | 0 |
| H?bff`w | 16 | 614 | 0 |
| H?bvbpw | 17 | 355 | 0 |
| H?bvf`w | 17 | 211 | 0 |
| H?rFf_{ | 16 | 136 | 0 |
| Total complete | | 2806 | 0 |

Two incomplete checkpoints: H?bfbPw (384 checked excluded leaves, 10 open); H?rDf_{ (632 checked excluded leaves, 4 open). Their checked exclusion leaves are valid restricted results but their whole graph classes are not excluded. They are stored separately and clearly marked.

All 2806 complete leaves have both the original rational LP-dual witnesses and compact integer-positive-definite-matrix witnesses. Both independent exact arithmetic checkers passed, and a third partial-tree checker validated all 1016 excluded leaves and the explicit open leaves of the two checkpoints. No solver status is trusted.

The full original ZIP (proof note, complete and partial certificate trees, three exact checkers, generator and resumption sources, logs, internal SHA256SUMS, replay entry point) is stored losslessly as nine binary parts. All nine Git blob SHA-1 values matched the locally verified archive chunks. Reassemble and verify:

    python reassemble.py
    python -m zipfile -e kissing5-ninepoint-reconstruction-2026-12-16.zip replay
    cd replay
    python replay_all.py

This requires Python's standard library only (assertions enabled). The optional discovery generator additionally requires NumPy/SciPy. See README.md inside the archive for the mathematical proof, geometric root enclosures, promoted energy secants, and exact coverage checks. The prior fully replayed Geo16C and Lens72 theorems and anchor-promotion inequality are required premises. The complete proof is independent of the original missing Dots certificates.

The four previously recovered noncycle order-seven exclusions are archived separately in ../four-noncycle-reconstruction-2026-12-16/. Unrestricted C7, FCpb_, C9 and remaining order-nine classes are still open recovery tasks. The original historical 87/56 correspondence has not been reconstructed. A nonuniform-weight numerical exploration of FCpb_ remained inconclusive and is not a proof.
