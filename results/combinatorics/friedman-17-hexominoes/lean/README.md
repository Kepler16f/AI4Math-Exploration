# Lean 4.19 companion

This directory formalizes parts of the mathematical argument and checks the supplied finite witnesses. It does not certify the entire minimum table reported in the paper by itself.

## Reproduce

Install elan with Lean 4 support, then run in this directory:

    lake exe cache get
    lake build

The Lean version and Mathlib revision are pinned. On systems without the precompiled Mathlib cache, building the dependency from source takes longer. The native numerical searches are separate; they are not called by the Lean build.

## Claims

- Lower.lean and Deletion.lean: finite disjoint packing, strict growth for every connected deletion, existence of a connected one-cell deletion, the cardinal lower bound and the search multiplicity ranges. In particular a distinguishing hexomino frame has at least 15 cells.
- Assembly.lean: quotient connectivity under a disjoint cover by objects, all objects reachable by adjoining adjacent objects, and connectivity of actual cell unions when all objects are connected. This certifies the mathematical completeness principle, not refinement of the external donor or pair-search executables.
- ShapeCoverage.lean and Bridge.lean: adjacent cell growth is complete; every connected six-cell square-grid shape, rooted anywhere, is congruent under the stated free lattice symmetries to a target represented in the atlas. The 35 explicit records and the atlas list agree.
- Witness.lean: enumerates all relevant connected cell subsets of a candidate frame, groups by the eight square-grid symmetries and translations, and checks exact disjoint-packing thresholds against every shape that could tie. The verification theorem is in terms of all connected shapes, not only hexominoes or competitors in a supplied list. It is applied to the 35 concrete area-and-packing witnesses.
- Minima.lean: the five 15-cell records attain the generic lower bound, so both attainment and minimality are checked in Lean for those cases. The remaining 30 exact minimum claims use additional external exhaustive searches for the negative direction.
- Exist.lean: finite single-edge glueing/saturation, square-origin geometry, incidence counting and quantitative averaging inequalities. This does not encode a full infinite plane tiling or the bridge from an infinite tiling to all of the finite incidence premises.
- AuditCases.lean: explicit rejection tests for the 17-cell bar tie, a wrong claimed multiplicity, and a disconnected frame.

## Trusted base

The structural proofs use ordinary Lean/Mathlib axioms. For the explicitly finite calculations, Lean 4.19's native_decide trusts the compiled evaluation of a Lean decision procedure; the mathematical soundness of the witness checker is proved separately. See axioms.log for the actual #print axioms output. There is no sorryAx and no unverified C++ or JavaScript search result assumed as an axiom in this project.
