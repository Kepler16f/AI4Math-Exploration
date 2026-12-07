## Reproducibility

The accompanying baseline gives the completed classification through 17 and the fixed-area scans for D18 and E18–20. The following additional runs are for this follow-up. Tool requirements: a C++20 compiler with 128-bit unsigned integers, Python 3.10 or later, and Node.js.

    g++ -O3 -std=c++20 f17_number_exact.cpp -o exact
    ./exact 18 13
    ./exact 18 11 12
    ./exact 19 11 12

The first run is A; the second and third cover B and C. The IDs refer to the C++ catalogue and must not be compared with other codes by number. The C-pair negative check is a separate algorithm:

    g++ -O3 -std=c++17 f17v2_comb_C18.cpp -o check_C
    ./check_C 18

For E at area 21:

    g++ -O3 -std=c++20 f17v2_algebra_fast.cpp -o exact_X
    ./exact_X 21
    node f17v2_algebra_area21_mult3.js

The two E commands address different multiplicities, 2 and 3, respectively. The JavaScript result records an explicit rival for each candidate that packs three E’s. The native program also reproduces the area-20 multiplicity-2 run when called with argument 20.

The program verify.py in the package root independently validates geometrically all 35 selected coordinate witnesses in minima.jsonl. Each entry contains the target, frame and asserted packing count. An exhaustion result is needed to certify a minimum; the witness verifier alone proves only the upper bound.

For D at 19, either replay the completed donor-10 C++ run or replay donor 9 with the fork:

    ./exact 19 24
    g++ -O3 -std=c++20 D19_W_donor.cpp -o donor9
    ./donor9 19 24

The main negative certificate is the donor-10 log f17v2_graph_D19_baseline.log. D's positive area-20 witness is also verified independently by node f17v2_graph_verify20.js. Area 19 enumeration uses substantially more RAM than checking the witnesses.

The second D19 donor (ID 9) also completed: 7,765,985 connected free frames, 3,101,993 with precisely two target copies, and the same 70,481 passing all necessary deletion conditions, with zero distinguishing frames. Its raw output is D19_W_donor.log.
