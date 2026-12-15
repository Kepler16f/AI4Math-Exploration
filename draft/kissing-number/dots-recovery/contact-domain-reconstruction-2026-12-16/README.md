# Complete near-contact domains for C7 and C9 (independent reconstruction)

Date: 2026-12-16 CST. This is a new exact restricted result, not recovery of the historical unrestricted Dots 54-arrangement/105001-leaf C7 or 55330-leaf C9 certificate. The original data and domain definitions are still missing.

## Statements

Let 17 exact antipodal pairs plus seven residual points, or 16 exact antipodal pairs plus nine residual points, form a hypothetical 41-point kissing configuration in R^5. Assume the residual deep graph is C7 or C9 respectively (edge means dot strictly below -1/2). Put K={-1/2,0,1/2}. In either case it is impossible that every shallow residual dot is within 3/200 of K. The conclusion applies to the entire continuous neighborhood, without any assumption on the rank of the residual Gram. It is not an exclusion of all C7 or C9 configurations.

## Geometric reduction

Number the residual vertices cyclically modulo n, n=7 or 9. Every deep edge has respectively two or three mutually safe common nonneighbors in the residual; each checker explicitly confirms the requisite independent sets. Together with the original representatives these give 19 mutually safe directions, so the fully replayed Lens72 theorem yields deep magnitude x>18/25. Two incident deep edges of magnitudes a,b have a shallow chord between their other endpoints, so Cauchy-Schwarz gives a<=b/2+sqrt(3(1-b^2)/4), decreasing for b>=1/2. Thus every magnitude is <961/1000, using the rational comparison in the checkers.

For two consecutive deep edges, their two-step chord is at least 2(18/25)^2-1=23/625: write their endpoints as components parallel and perpendicular to the shared vertex, and use the triangle/Cauchy bound. In fact the strict deep lower bound makes this chord strictly larger. If every shallow dot is within eta=3/200 of K, each two-step chord must be in [1/2-eta,1/2]. A three-step chord cannot be within eta of +1/2: its first endpoint would have dots at least 1/2-eta to both endpoints of the last deep edge of the three-step path, since its two-step chord is already in that interval. The sum of those two dots would exceed the norm of the sum of the deep endpoints, by (1-2eta)^2>2(1-18/25). Hence every three-step chord lies in [-1/2,-1/2+eta] or [-eta,eta].

This leaves 2^7 patterns for C7 (all other shallow entries are fixed to the stated intervals). In C9 there are also nine four-step chords with three possible intervals each, yielding 2^9*3^9=10,077,696 patterns. All intervals are closed outward enclosures; the strict geometry only strengthens them.

## Exact certificates

For a PSD Gram G every integer vector v satisfies v^T G v>=0. For any nonnegative integer combination of such quadratic forms, the coefficient of each matrix entry is an integer. Maximize this linear form on the entire coordinate box by choosing its appropriate endpoint. A strictly negative upper bound excludes the box and all its continuous configurations.

C7: all 128 patterns are covered by 18 binary bracelet representatives (rotation and reflection of the three-step chords). The script verifies the full orbit cover, 17 single-vector witnesses and a positive combination of six additional integer vectors for the difficult representative 0000101. Every upper bound is strictly negative at eta=3/200.

C9: the archived prefix tree has 5338 directly excluded leaves and 30 full assignments (the generator reports INCOMPLETE because it deliberately does not apply the separate exceptional certificates). For every R leaf, c9_tree.txt records the prefix and an original integer vector. The verifier checks its upper bound using independent rational arithmetic, without relying on the generation/deduplication code. The prefix trie and mixed-radix volume sum prove a complete disjoint cover of the 10,077,696 nominal assignments. The 30 O leaves form three orbits; all are handled in the verifier. Two orbits have positive integer combinations of quadratic forms with strictly negative upper bounds. The final orbit 000010101212111111 uses the all-ones quadratic form to show sum of deep magnitudes <=181/25. Convexity of h(x)=x^4-x^2/4 on [18/25,961/1000] bounds the uniform nine-point energy by the corresponding secant:
E <= 51249980273/337500000000 < 5289/34168.
The last constant is the fully replayed Geo16C lower bound for nine points compatible with sixteen anchors. Shallow h terms are nonpositive. This closes all 30 exceptional leaves.

## Replay

Run with assertions enabled:

    python verify_c7_contacts.py
    python verify_c9_tree.py

The stored tree is sufficient for the independent verification. To regenerate it:

    g++ -O3 -std=c++20 generate_c9_tree.cpp -o generate_c9_tree
    ./generate_c9_tree 6 15 rebuilt_c9_tree.txt
    cmp rebuilt_c9_tree.txt c9_tree.txt
    python verify_c9_tree.py rebuilt_c9_tree.txt

The C++ generator examines 255666 vectors and retains 73260 active rows. All original witnesses and tree prefixes were independently checked in Python. A separate JS integer implementation regenerated the same tree byte-for-byte as checked by length and FNV-1a64 cb18a7e7ec52e4f4. SHA-256 of the locally checked 183280-byte tree: 7e3466c938cb5a113099634f15199c297feb095926bbce6c0814a43e3589427d. Fresh logs are included.

Exploratory joint LP/MILP relaxations, angular propagation, and rank probes were inconclusive for unrestricted graphs. They are not treated as full certificates. Floating optimization was used only to find candidate integer combinations; their positivity, endpoint bounds, and all coverage checks use exact arithmetic. No global kissing-number improvement, Lean formalization, or external originality claim is made. The full unrestricted 17-pair/16-pair graph exclusions remain outstanding.
