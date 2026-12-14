# An edge-critical counterexample would have pair intersections only 8 to 11

Supporting proof note. Use the notation and reductions in Progress.md. Assume the three local exclusions (6,7), (6,6), (5,6) have been certified. The resulting possibilities for two distinct-pivot companions are (4,4), (4,5), (5,5), (7,7), up to exchange of sides. In particular a wing overlap of 6 is forbidden and a wing overlap of 7 forces the other overlap to be 7.

## No intersection of size 14

Let A,B intersect in K of size 14. Every edge meets K in at least seven points by the small-triple inequality (when the trace is not small the assertion is automatic). Every seven-subset J of K occurs as a trace, and every edge C with this trace meets each anchor in exactly eight. Denote its extra points in the two anchors by a and b, respectively. For any edge D with complementary trace, the quartet A,B,C,D is empty, with repetition costs 14+9+9 before counting C,D coincidences outside the anchors. These coincidences number at most six. As |C∩D|≥8, the extra points a,b agree for C and D and C,D intersect in precisely eight. This proves independence of the representatives as well as agreement for complementary traces.

If J,L meet in six elements, the a labels agree. Otherwise at the minimum pair A,D where D has trace K∖J, edges of traces J and L are two companions at distinct pivots (a and the unique point of L∖J). Their A-wing overlap is six, impossible. Single-element swaps connect all seven-subsets of K, so a and likewise b are constant.

At the minimum pair A,C, D is a companion with pivot a. Any companion F at a different pivot k∈J omits a, hence meets K in at least eight. As |F∩A|=8, its A wing is precisely K∖J, the same as that of D. Its C wing therefore also equals that of D. Comparing any other companion at pivot a with such an F proves that each wing is fixed across all pivots and choices. Call this property rigidity.

This argument proves rigidity for every cross pair of the original two high anchors A,B and their two complementary trace edges C,D. In particular if any minimum pair X,Y is rigid and Z is a companion, take another companion Z' at a different pivot. Then |Z∩Z'|=14. X,Y are complementary seven-trace edges of this high pair, so X,Z and Y,Z are rigid as well.

Set H=K∪(C∩D), a disjoint union of size 22. The triangle A,C,D consists of rigid minimum pairs, each edge having a 15-trace on H. Its three omitted seven-sets in H are disjoint, with the common pivot left over. For any such triangle, replace one edge by the companion at any other pivot of the other two. The wings are fixed and contained in H; since the two fixed edges cover H and the new edge meets their union in exactly 15, its H-trace is those two wings plus its new pivot. Thus this swaps the singleton with any chosen element of the seven-set omitted by the replaced edge, and all three new pairs are rigid. These transpositions realize all ordered partitions 7+7+7+1 of H, and hence all 15-traces.

There cannot be a hidden common point outside H. Given a particular realized E, keep E fixed and use the same swaps on its other two partners, realizing all permutations of the 15 elements of E∩H. Thus each eight-subset Q of E∩H occurs as E∩G with H⊆E∪G. For F of a different realized trace, choose Q not contained in F. Small triple on E,G,F gives |F∩(E∪G)|≤15. So E and F share no point outside H. Take 20 points of H, partition them into four quintets, and take the four 15-traces obtained by omitting one quintet each. Their edges have empty total intersection and at least 60−20=40 repetitions, impossible.

In particular (7,7) is now excluded and the wing overlaps are always 4 or 5; two companions at different pivots intersect in at most 10.

## Common calculation for 13 and 12

Let K=A∩B have size 7+t, with t=6 or 5. Every edge meets K in at least t. Take any C with trace J of size t, so |A∩C|=|B∩C|=8. Its A- and B-wings U,V outside K have size 8−t. Write M=K∖J (seven points). At the minimum pair A,C, choose for each u∈U a companion F_u with pivot u. For any such F put q=|K∩F| and h=|B∩F|−8. Then F meets K only in M, and t≤q≤7, 0≤h≤q−t by small triple at A,B,F. Moreover **every point of F on B outside K lies in V**: A,B,C,F have empty intersection and cost
(7+t)+(16−t)+(16−q+h)=39−q+h
before C,F coincidences outside A∪B. Thus they can have at most q−1−h such coincidences. As |C∩F|=8 and |A∩C∩F|=1, they have at least 8−q+h coincidences in B∖A, the full size of F there.

## No intersection of size 13

Now t=6. The two companions at the two pivots in U can meet in at most five points on A. Their K traces are therefore two different six-subsets of M. Both have h=0 and contain all of V. They have at least 5+2=7 common points on B; the symmetric-difference bound at the minimum pair B,F with the other companion as donor gives at least 13 common points in total. This contradicts the ceiling of 10.

## No intersection of size 12

Now t=5. In a choice of three companions at U at most one can have q=5: two such are minimum to B and have at least 3+3=6 common points on B, forcing at least 11 in total by symmetric difference. Thus at least two have q≥6; as their overlap on A is at most five, both have q=6 with distinct omissions in M. If one has h=0, their common size on B is at least 5+1+h' where h' is the other's excess. Symmetric difference then gives a total intersection of at least 11+h', impossible. Hence both have h=1 and contain V. In fact no q=5 companion can occur, since with either q=6,h=1 neighbor at another pivot it has at least 4+3=7 common points on B, forcing at least 12 overall. The argument is symmetric for the other shore.

Choose two such q=6,h=1 companions F,G. Their traces intersect in a five-set L⊂M. Let D be any edge with trace L on K and let U_D,V_D be its two wings. The empty quartet A,B,C,D leaves 38−12−11−11=4 coincidences outside the anchors, so |U∩U_D|+|V∩V_D|≥4. Each summand is at most three, and a summand of one would make D a forbidden q=5 companion on the relevant shore. Thus |V∩V_D|≥2.

Now |B∩D∩F|=5+|V∩V_D|≥7. Symmetric difference at the minimum pair B,D gives |D∩F|≥12, so equality holds by the new pair cap, and |V∩V_D|=2. The same holds with G in place of F. Thus F,G contain the same seven points of B∩D. Choose a companion H of B,D at the remaining point. Small triple at D,F,H gives |D∩F∩H|≥5 (also true if the triple is large). Therefore H must contain all five points of (D∩F)∖B, and likewise all five of (D∩G)∖B. Those two sets intersect in at most two points since |F∩G|≤10 and |B∩F∩G|=8. This requires at least eight points of H in D∖B, but it has seven. Contradiction.
