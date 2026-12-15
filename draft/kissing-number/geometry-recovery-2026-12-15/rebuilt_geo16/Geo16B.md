# Supplement: raising the sixteen-line defect to .109

Use Geo16.md and the same 16+9 setting. With δ=.109,
b=1+4δ/63=15859/15750 and M=38503/7875, we have D+2Q>δ, hence

    E>47577/308024 + (15859/38503)L > .15445874+.41188998L.

The exact fractional inequality does not require safety between ν
and the lines; the decimal weakening uses L≥0. This does not
exclude an entire residual graph. The following changes suffice.

The first Q cap at k≤12 is now .0545. Thus d_k remains ≤.01165.
The ordinary triangle test is mandatory up to k=10 by l+6d'>.0545.
At k=11 test weak violations only if Q>.053 by the old l+5d' test.
At k=11,12 eliminate all types except (0,0,1) by the stronger
“easy” tests below. For two violations with intersection of size ≤2
the old argument at k=12 gives Q>.0233+.0312=.0545; at k=11 it
gives Q>2·.0312. All other thresholds and overlap tests are unchanged.

At k=12 the λ₂ test gives D+2Q≥.093+
[1.2−b(337/336+5.4·.0545/5)]²>.11011 if Q≥.0465. At k=13
use ε=rQ/4 in place of 1.35Q. Take r=4.8 if .0312≤Q≤.034
and r=5.4 for larger Q. Indeed d_k≤.034/4 in the first interval,
and (1/4−1/4.8)/4.8>.034/4. Thus each absolute squared-product
error is at most 4.8 times the pair loss there. In both ranges,
2Q+[1.2−b(337/336+ε)]²+[b(387/280−ε)−1.2]² is increasing, with
left endpoint values >.10933 and >.10986 respectively.

A sharper charge in the tangent test (1) of Geo16.md is useful.
For each pair let c_ij=max(0, V_ij at a contact or −V_ij at a
noncontact). Let r_i=max_{j≠i} c_ij, and choose t≥0. Put
u_i=max(0,r_i−t), U=Σ u_i. The elementary bound
c_ij≤t+(u_i+u_j)/2 implies

    Σ c_ij q_ij ≤ t Q_k + (U/2) d_k
                 ≤ min(t k(k−1)/240+U/[2(m+1)], max(t,U/(2m))) Q.

The second part uses Q_k+m d_k≤Q, with m=16−k≥1. Use t=r_j
for each j at k≥10 and take the minimum along with the old charge.
This is the variable cost in v4.cpp, with divisions rounded up. No
other changes in the pressure or rank tests are needed.

Replay with assertions enabled, from the current directory:

    g++ -O3 -std=c++20 triverify.cpp -o triverify
    for row in "6 5450" "5 5450 easy" "5 5300" "4 5450 easy" "4 4650" "3 4650 easy" "3 3900" "2 3120" "1 2330"; do ./triverify $row || exit 1; done
    g++ -O3 -std=c++20 v4.cpp -o v4
    ./v4

Require **both** integer columns immediately before the timing column
to be zero for every k; do not rely on exit status alone. At k=11..15
the numbers of surviving classes were 536,188,67,2,0 in x4.log.

