# R17 recovery: directional capacity of a seven-point residual core

Reconstruction dated 2026-12-15 from the 2026-12-14 13:23 UTC R17 discussion. That discussion explicitly reported analytic constraints only, no newly completed branch exclusion and no new large-scale computational certificate. This is a reconstructed proof note, not a recovered original attachment.

## Statement and proof

Let u_1,...,u_17 be unit representatives of 17 mutually compatible antipodal lines in R^5. Thus |u_i·u_k| <= 1/2 for i != k. Let y_1,...,y_7 be residual unit vectors safe to all representatives: |u_i·y_j| <= 1/2. For any probability weights a_j >= 0 with sum a_j = 1, put

    S = sum_i u_i u_i^T,
    M = sum_j a_j y_j y_j^T.

Both matrices are positive semidefinite and tr(M)=1. The following are necessary:

    tr(M S) <= 17/4,
    tr(S) = 17,
    289/5 <= tr(S^2) <= 85.

Indeed, tr(M S)=sum_{i,j} a_j (u_i·y_j)^2 <= 17/4 by compatibility. The trace of each rank-one summand of S is 1. By Cauchy–Schwarz on its five nonnegative eigenvalues, (tr S)^2 <= 5 tr(S^2). Finally, tr(S^2)=sum_{i,k}(u_i·u_k)^2 <= 17 + 17*16/4=85.

The same argument works for any nonempty collection of residual directions and any probability weights. In particular, y_j^T S y_j <= 17/4 individually. Any rigorous proof that every compatible 17-line frame for a specified residual core must satisfy tr(M S)>17/4 would exclude that completion. This last statement is a criterion, not a proof that every seven-cycle is excluded.

## Scope

These bounds are elementary exact analytic consequences. No numerical search or finite leaf certificate is needed to establish them. They do not settle the general seven-cycle, nine-cycle, or unrestricted five-dimensional kissing-number problem. The earlier R17 discussion mentioned those as targets, not established results. R18 and subsequent rounds have separate original proof materials.

No originality or publication claim is made. This reconstruction closes the R17 documentation gap only.
