# Lean certificates for the four newly positive original-table entries

These **existence-only** theorems formalize balanced neighbor-count signatures
in Erich Friedman's November 2019 problem. They do not formalize a minimum-size
claim, a negative result, a search procedure, or the unresolved cases.

| Prototile and signature | Rectangle | Multiplicity per degree | Lean theorem |
|---|---:|---:|---|
| L tetromino, {4,5} | 12 × 12 | 18 | `Friedman2019.L4_45.exists_tiling` |
| L tetromino, {4,6} | 16 × 19 | 38 | `Friedman2019.L4_46.exists_tiling` |
| P pentomino, {3,5} | 10 × 18 | 18 | `Friedman2019.P5_35.exists_tiling` |
| L pentomino, {4,5} | 14 × 20 | 28 | `Friedman2019.L5_45.exists_tiling` |

The common mathematical proposition `HasBalancedTiling P w h S m`, in
`PositiveSemantics.lean`, does not mention a checker or a packed owner map.
It requires positive dimensions, a nonempty duplicate-free degree signature,
and positive common multiplicity. Every tile has no repeated cell; as a set its
cells are exactly a signed coordinate permutation and integer translation of
the normalized prototile. It lies within the rectangle. Every board cell belongs
to exactly one tile. Two distinct indexed tiles are neighbors if and only if
two of their cells share a unit side; diagonal contacts do not count.
`HasDegree` counts the duplicate-free set of such neighbors. The list of
per-tile degrees has exactly the stated multiplicity at every degree in the
signature, and no occurrence of a degree outside it.

Two logically distinct checks are used internally: the fast packed owner code
checks both directions of covering membership and helps compute the exact
correspondence with edge contacts; the supplied affine motions are independently
checked by exact integer equality and converted to the set-theoretic shape
criterion. `literal_sound` proves that the finite checks imply the statement
above. The graph degree is independent of the order in which neighboring tiles
are enumerated (`degree_unique`).

## Reproduction

Tested with Lean 4.19.0 (commit `6caaee842e94`). Requires only the Lean/Std
distribution; there is no Mathlib dependency.

```sh
# Optional independent check and byte-for-byte source regeneration check:
python3 generate.py --check

# Compile all statements and proof terms, printing their exact axiom audits:
LEAN_BIN=/path/to/lean sh build.sh
```

The generator uses direct pair comparisons, independent of the Lean owner map,
to count each neighboring tile once. It uses the coordinate files as data only.
The negative controls test incorrect translation, cell ownership, degree
multiplicity, diagonal adjacency, and two-unit-edge contacts with the same
neighbor. See `logs/` for the original successful compilation, axiom report,
and independent generator check. All four existence endpoints depend only on
Lean's standard `propext` and `Quot.sound`. All literal computations are checked
by kernel reduction with `decide`, not by a native-computation axiom.
