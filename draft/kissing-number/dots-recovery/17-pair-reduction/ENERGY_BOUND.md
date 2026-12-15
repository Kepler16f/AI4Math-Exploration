# Seventeen-line energy lower bound from the restored sixteen-line certificate

2026-12-15 UTC. A derived analytic reduction, not a complete graph exclusion. Its only computational premise is the restored Geo16C theorem, whose main enumeration and prerequisites have now been freshly replayed (see geometry-recovery-2026-12-15/replay-complete-2026-12-15).

Let u_1,...,u_17 be mutually safe unit representatives in R^5, with absolute pairwise inner products <= 1/2. Let nu be any probability measure on at most eight unit vectors, each safe to all seventeen lines. This includes a weighting on the seven-point residual of a hypothetical 41-point configuration with 17 antipodal pairs. Define h(z)=z^4-z^2/4, q=-h, E=double integral h(x.y) dnu(x)dnu(y), L_j=integral q(u_j.x)dnu(x), L=sum L_j, Q=sum_{i<j}q(u_i.u_j), and Q_j=sum_{i != j}q(u_i.u_j). All L_j and Q_j are nonnegative by safety.

Geo16C asserts for sixteen safe lines and a probability measure on at most nine directions that is safe to those lines:

    E_16 > c + k L_16,  c=5289/34168, k=1763/4271.

Choose any j, omit u_j from the sixteen lines, and put nu' = t delta_{u_j}+s nu with t=1763/8542=4c/3=k/2 and s=1-t=6779/8542. The support is at most nine; all safety assumptions hold. Exactly

    E_16 = (3/4)t^2 + s^2 E - 2ts L_j,
    L_16 = t Q_j + s(L-L_j).

Substitution gives

    E > (c-(3/4)t^2)/s^2 + (k/s)L
        + ((2t-k)/s)L_j + (kt/s^2) Q_j.

The L_j coefficient vanishes. Hence for every j,

    E > 5289/27116 + (3526/6779)L + (6216338/45954841)Q_j.

Average over all 17 choices of j, using sum Q_j=2Q:

    E > 5289/27116 + (3526/6779)L + (12432676/781232297)Q.

In particular the minimum over probability weights of a seven-point residual exists by compactness and satisfies mu > 5289/27116 = 0.195050892462... . This strengthens the elementary 3/16=0.1875 necessary bound, and retains both line-residual and line-line losses. The arithmetic was checked with fractions.Fraction; see replay.py. This inference also works with eight residual directions (but not automatically nine). It does not use the unrecovered C7 or other per-graph certificates. No claim of originality, general graph exclusion or global kissing-number improvement is made.

A further directly reusable restriction from the replayed Lens72 theorem: if a residual deep edge has two independent common nonneighbors in the residual deep graph, these two points and the 17 line representatives form 19 mutually safe directions. Both endpoints are safe to all 19; their absolute inner product is therefore > .72. In the C7 graph every edge has such an independent pair (choose two nonadjacent vertices from the three common nonneighbors). The analogous restrictions for noncycle graphs can be obtained by exact graph enumeration.
