# Prior-art audit: unrestricted rank 36 in Erdős problem 616

**Search date: 14 December 2026.** I found no earlier public proof of
`t(36) = 7` in the sources checked. I also found no earlier proof of
the stronger upper bound with only subfamilies of at most seven edges
tested. This is a bounded search, not a priority guarantee, a correctness
review, or a solution for variable rank.

## Claim compared

For every 36-uniform set family, with no limit on its union and no
representation assumption, a common point for every nonempty subfamily
spanning at most 105 vertices forces a seven-point transversal (or a
smaller one). Seven is attained. For the upper bound alone one may
restrict the local test to at most seven edges while retaining the
105-vertex restriction. Testing any seven edges *without* a span condition
is a different hypothesis.

## What was already available

- **The sharp lower example is classical.** Erdős, Hajnal and Tuza,
  [*Local constraints ensuring small representing sets*](https://doi.org/10.1016/0097-3165%2891%2990074-Q),
  JCTA 58 (1991), 78–84: their core-and-private-padding construction
  specializes to H(36,19,13). Their rounded general bounds give
  floor(3·36/16 + 7/8) = 7 and ceil(36/5) = 8. See the
  [theorem record](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza)
  and [SciNet's extraction](https://api.scinet.pub/f/e18b081e-6e0d-4664-a08e-3f2013f0897a),
  which includes 36 among the ranks left undetermined by the older bounds.
  The rounded formulas matter: using the unrounded upper display would
  falsely make the problem look solved.
- **Minimum pairs and exterior petals have prior art.** The Davis
  repository's 27 November [petal argument](https://github.com/1337isnot1337/solved-conjectures/blob/3761aa49084594e3031ea4cfbc2a66aecefe63c5/research/erdos-hajnal-tuza-local-transversals/NEAR-THRESHOLD-PETALS.md)
  gives minimum intersection 8, eight disjoint exterior petals of size
  21 and hence at least 232 vertices in this case. Compare its
  [two-wing bound](https://github.com/1337isnot1337/solved-conjectures/blob/836f2de479041228b2683af8312299e075282287/research/erdos-hajnal-tuza-local-transversals/TWO-WING-BALANCE.md)
  (integer difference at most 4) and
  [minimum triangle bound](https://github.com/1337isnot1337/solved-conjectures/blob/a7fefe6935cb9fcda0cca1335448d87042e86c99/research/erdos-hajnal-tuza-local-transversals/MINIMUM-TRIANGLE-CORE-BOUND.md)
  (at most floor(61/9) = 6). The [linear-error theorem](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/linear-errors/)
  gives ceil(38/(5+10⁻⁸)) = 8. None of these bounds yields seven.
- **The seven-edge framework and checker have prior art.** Blake Stone's
  [geometry](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-26/geometry.md)
  applies with x=7 and δ=0; it also gives the 232-vertex obstruction
  under the restricted local test. Its six-edge counterexample specializes
  to all 36-subsets of a 43-set, so the necessity of testing seven rather
  than six is not new either. Stone's [table](https://github.com/blakestone-x/math/blob/c38e8640c47719e51f6db5dd87420f9787e2a7f7/Erdos-616/README.md)
  stops at 30, and the [rank-31 record](https://github.com/blakestone-x/math/blob/c38e8640c47719e51f6db5dd87420f9787e2a7f7/Erdos-616-rank-31/README.md)
  covers unions of size at most 200 plus structural constraints. The
  rank-36 C++ searches adapt Stone's [rank-31 checker](https://github.com/blakestone-x/math/blob/b8ae5f522b0b09efde8330a20f97182941fa734c/Erdos-616-rank-31/check.cpp);
  retain the upstream attribution and Apache-2.0 information with the sources.
- **The project's own [rank-31 proof](https://github.com/Kepler16f/AI4Math-Exploration/blob/c94d3ca3af17771021fe0f5278610f245f6a607d/combinatorics/erdos-616-rank-31/paper/Proof.md)**
  already uses repeated points and recenters a star by disjoint traces.
  The current proof need not import the rank-31 numerical certificate.
  Other related work includes the [rank-21 project](https://github.com/jerryj6/erdos-616-t21)
  and the two [aiXiv projective results](https://aixiv.online/problems/erdos-616);
  neither concerns unrestricted rank 36.

## Candidate contribution

The claim to highlight is **the missing upper bound of seven at rank 36**.
Its proof combines a strengthened repeated-point argument, control of
pair and projection sizes, rank-specific finite trace exclusions, and
a degree-count contradiction in the all-(4,4) case. In particular the
extra avoided point gives the initial spread bound without assuming
Stone's rank-31 pivot certificate. The proof paths using saturation or
one-point exchange are alternatives, not two independent discoveries.
The analytical methods and finite-search architecture have predecessors.
No claim is made that each individual ingredient is new.

## Checks and limitations

- GitHub: searched indexed code, repositories, commits and issues using
  `Erdos-616-rank-36`, `t(36)` with transversal/Erdős, `36-uniform` with
  `105` and transversal, `rank 36` with local transversal, the 1991
  paper title and variations on the problem number; inspected Stone,
  the project's own record, and the [Davis discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1019)
  including the nondefault [research index](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-hajnal-tuza-local-transversals/README.md).
  A [superficially matching rank-36/fewer-than-eight result](https://github.com/mxym/math/commit/50d0b5c496a572c53c9efad7a730148c1f7a33f2)
  concerns Seidel rank and transversal triangles, not hypergraph covers.
- Searched arXiv-indexed web results by paper title, problem number,
  local intersection/Helly, covering number, 3r−3 and local transversals;
  also used exact-rank and alternate representing-set language on the
  broader web, including MathOverflow and Zenodo. No matching result surfaced.
  This did not entail a full-text scan of every arXiv preprint.
- Cross-checked the [problem mirror](https://erdosproblems.ai/problems/616),
  [SciNet problem record](https://api.scinet.pub/p/d6b3ed12-aec2-4ba6-a16e-9cc7e2bcebcf),
  [Thesis](https://thsis.org/problems/erdos-616), [Cairn Commons](https://cairn-commons.com/problems/erdos-616),
  and [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/1cb942dd555764d5e0f3e6c52f8fe9410107b3c8/FormalConjectures/ErdosProblems/616.lean).
  An open label for the full function is not evidence that a particular
  rank is open. The original forum and publisher full text could not be
  read directly in this pass; use of the 1991 bounds was cross-checked
  against the theorem record and the mathematical specializations above.
  Searches may miss very recent, unindexed, privately circulated, or
  differently phrased work.
