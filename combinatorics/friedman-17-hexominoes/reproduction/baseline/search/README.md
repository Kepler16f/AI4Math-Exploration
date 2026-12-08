# Replaying the searches

The shape codes in each search are local to that search. Compare coordinates up to all eight symmetries, not just numerical IDs.

## Exhaustive baseline

    g++ -O3 -std=c++17 f17_comb_scan_v2.cpp -o scan
    ./scan 15 --witnesses
    ./scan 16
    node --max-old-space-size=2048 three_pentominoes.js all

The C++ search enumerates frames admitting two target copies; the Node search enumerates frames admitting three copies of a selected deleted pentomino. Both use exact set packing. They agree at 15 and 16; the two donor-family searches agree per target at 17. Node source emits JSON Lines; its min=100 is a sentinel. The file exact_through_17.json is a normalized table for the 35 targets. To rerun the second donor-family scans:

    node f17_alg_search.js 15
    node f17_alg_search.js 16 0 7 22 27 30
    node f17_alg_area17.js 17 2 3 5 8 9 12 13 14 16 23 24 29 32 34

## Focused extension

The 18-cell positive for ####/##.. needs no exhaustive area-18 search: exhaustive area <=17 certifies the lower bound and the coordinate checker certifies the upper bound.

    F17_MIN=18 F17_LIMIT=18 F17_TARGETS=4 F17_CAP=1000000 node focused_extension.js all
    node f17_alg_area18.js 18 12 23 24
    node f17_alg_area18.js 19 24

For the last two commands, the listed targets and sizes are fully scanned. Never read a capped run as an exclusion. The proof that any valid frame of size <=19 has exactly two target copies is given in the main note.

The native replays were tested on 64-bit Linux; use a 64-bit build with GCC or Clang and unsigned 128-bit integer support.

## Positive upper bounds

The seeded searches in f17_number_*.cpp only propose upper bounds; heuristic_witnesses.json records positive examples, not absence claims. The top-level verify.py independently tests each final small witness by enumerating connected cell subsets and computing exact packing thresholds. brute_verify.py is a second verifier that takes a JSON array of pairs [target ASCII, frame ASCII] on stdin for size 15–19. Both use geometric equivalence, not shape labels.

Additional full-frame cross-check for 17:

    g++ -O3 -std=c++17 -pthread f17_comb_scan_v4.cpp -o scan17
    ./scan17 17 --witnesses

The saved scan reports 40,705,723 connected free frames with a pair of some hexomino, of which 13,324,857 admit a pair of only one hexomino and 21,706 distinguish a hexomino. The counts include a separately excluded straight 17-cell frame. These counts include targets whose minimum was already below 17.

Extra lower bounds:

    g++ -O3 -std=c++20 f17_number_exact.cpp -o targeted_scan
    ./targeted_scan 18 11 12
    node f17_alg_area18.js 20 24
    node f17_alg_area20_xbranch_mult3.js

The first command scans the 2x3 rectangle and the 3-2-1 staircase triangle at 18, with no witness (own shape IDs). Both multiplicities 2 and 3 at area 20 are exhausted in the Node runs for the X-deletion hexomino, making its interval 21–22. For the multiplicity-3 run the deletion bound implies four copies of X, and at area 20 these must exactly tile. Each saved result reports the enumerated families or surviving candidates at its prescribed filtering stage.
