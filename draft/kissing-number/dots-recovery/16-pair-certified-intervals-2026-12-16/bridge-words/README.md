# The remaining 22 classes at the 148-class checkpoint

This is a combinatorial audit of an index, **not** an additional geometric exclusion. Run after replaying the 144-class package and Addenda A, B and C (including ID 221). From the directory of this note:

    python3 -B bridge_words.py /path/to/Kissing5-16pairs-144 > regenerated.tsv
    diff -u words.tsv regenerated.tsv

For each strict deep edge XY, remove X and Y. If the other seven vertices induce a cycle, read them in each cyclic order. A letter X or Y means that the corresponding cycle vertex has a deep edge to that endpoint, and a dash means neither. No vertex can have both, by triangle-freeness. Take the lexicographically least word over rotations, reversals and exchange of the endpoints (dash precedes X and Y). The table gives a witness order using the **local** zero-based labels obtained by the main index permutation, not the public graph6 labeling.

Among all 170 graphs, exactly 21 admit this presentation. Two, 213 and 264, already have full trees. Each of the other 19 has just one canonical word even when more than one choice of XY is possible. The other three graphs still open at this checkpoint are exactly:

- 200: the cycle C9.
- 206: a pentagon with two internally disjoint extra paths of length three joining the endpoints of the same pentagon edge AB. Write these as A-x-y-B and A-u-v-B.
- 265: the same construction with the additional edge xv.

Thus all 22 fall into three coherent families. The bridge XY is not required to be a cut-edge in the graph-theoretic sense. It is only a complementary deep edge. A deep edge need not be an antipodal pair: an exclusion for 17 exact pairs cannot simply be applied here.
