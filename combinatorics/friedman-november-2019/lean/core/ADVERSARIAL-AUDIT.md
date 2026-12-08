# Adversarial checks for the universal low-mean argument

- **No simple connectivity assumption.** A wall-free component
  after one tile deletion is side-closed except at that tile.
  Outward rays show it fits strictly between both coordinate
  extremes of the deleted tile. The sum of coordinate spans
  excludes every congruent tile even after an axis swap. This
  is also a formal Lean result on actual owner contacts.
- **Why arcs and pairs must be separate.** Starting from the
  cell-center graph gives one arc per unit contact. A loop is
  supported in one tile, whereas a pair may have several
  disjoint contact arcs and more than one bounded sector. Remove
  loops by innermost empty monogons; do not simply suppress every
  parallel edge before Euler counting.
- **Degenerate boards and repeated face edges.** Bound the outer
  face by its walk length \(2(w+h)-4\), valid also for a single row
  or column; bridges count twice. The degenerate one-vertex graph
  has a zero-length outer walk. No assumption that all face
  boundaries are simple cycles is used.
- **Proper subdigons can overlap.** The induction chooses only one
  child at a time, and its quotient retains any parent arc shared
  with it. An avoiding path remains avoiding when a passage is
  replaced by the retained edge. The two arc counts strictly
  decrease. If the child pair is also the parent pair, it is
  excluded at both levels, not subtracted twice from an adjacency
  that had been included.
- **Correct global selection.** The two boundary arcs of a pair's
  unbounded face in its own parallel subgraph surround all its
  bounded sectors. Different pairs' boundaries intersect in at
  most one vertex. Distinct maximals are interior-disjoint and
  neither contains any endpoint of the other in its interior.
  A proper nested pair has at least one endpoint strictly
  inside the larger profile; moreover the larger profile has at
  least one endpoint outside the nested disk. Therefore the
  closed vertex set of a proper nested profile is a strict
  subset. This is the structural input to the Lean finite
  laminar-profile module, not a conclusion proved by Lean
  plane topology.
- **Bounding box vs. lens.** Either endpoint tile may extend
  outside the lifted lens. Both endpoint tiles nevertheless
  lie in the pair's combined bounding box, together with every
  entire enclosed tile. Counting the two endpoint areas is
  valid there, and no tile is double counted. The cardinal
  arithmetic for this finite-cell capacity is formally checked.
- **All heights.** Fixed-width frontier can forget a retired
  tile's name only after its last possible contact has been
  seen. Its neighbor's already-incremented count remains, and a
  retired name cannot contribute another side contact. Counts
  and length are transition labels, so equal-degree-frequency
  requirements apply to automaton paths of arbitrary length.
- **Threshold.** Balance gives \(2E=\mu N\), not \(E=\mu N\).
  Both area and the positive longer side are used in the width
  cancellation. The coefficient is \(4a/(\gamma-\mu)\);
  the result does not cover arbitrary higher means.

No flaw found in the handwritten width and decision proof. The
companion Lean project checks finite geometry, finite contact and
region accounting, and arithmetic from explicit hypotheses. It
does not provide an end-to-end proof from the bare grid tiling:
the plane-map/Jordan construction and the infinite-length
decision procedure remain handwritten.
