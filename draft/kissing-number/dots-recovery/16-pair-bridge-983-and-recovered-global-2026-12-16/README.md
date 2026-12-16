# Five-dimensional kissing codes: recovery and exact interval improvements

The exact complete count for 41 points with 16 antipodal pairs is
unchanged: [149 of 170 graphs are excluded](../16-pair-addendum-149-2026-12-16/).
All new restrictions below are scoped or necessary. The 17-pair full
replay is in [its existing archive](../c7-full-reconstruction-2026-12-16/).

* **Historical #134 (recovery ID #331).** The bridge depth interval
  [.980,.983] is impossible. Both exact replay implementations pass all 525,394 terminal checks,
  with 54 price rows. In conjunction with the preceding interval
  exclusions, the depth of this bridge must exceed .983. Use the joint
  verifier archive with the separately reassembled excess983.tree.zst.
* **Other bridge restrictions.** Pole322 strengthens the uniform
  residual-pair inner product to greater than −1+2.76×10⁻⁷.
  Continuity of the virtual pole gives a gap of 1.47×10⁻⁶ for recovery
  IDs 202 and 225, and 3.44×10⁻⁷ for seven other named words. The
  BridgeContinuityGate archive gives the earlier, independently
  reproducible intermediate bounds, and the affine/coupled tests apply
  to bridge depth ≥.999607 (the earlier affine archive is retained for reference). No whole graph is excluded.
* **Nine-cycle.** The finer depth-lattice check bounds uniform quartic
  energy by 352497807859678823/2160000000000000000 (<.163194);
  the 16-line frame T is strictly above 1.044 I, and at least 49 of
  the 144 anchor-to-residual absolute products exceed .470.
* **Recovery ID #206.** The coupled planar-strip certificate excludes
  perturbations of radius .0015 of the specified planar five-cycle and
  proves the angular slack exceeds 1.33×10⁻⁷. It checks 14,005 leaves.
* **Recovered global evidence.** The positive-graph archive includes
  the positive Hamilton-cycle and alternating-quotient replays.
  The geometric archive includes the two/three clean-row obstructions,
  cube test and exact population screens. These restore executable
  evidence rather than making new claims of complete kissing bounds.

Run `python3 reassemble.py` to verify and reassemble from a clone, or
`python3 reassemble.py --download` when only the manifest and script
are available. Unpack each tar independently. The Zstandard tree must
be decoded before running the bridge verifier; see REPLAY.md there.
