# R21 independent C++ replay, 2026-12-15

Original verification_full.json and verification_zero.json are preserved with byte-identical Git blob hashes.

Run, with assertions enabled:

    c++ -O3 -std=c++17 audit_joint.cpp -o audit_joint
    python make_audit_input.py full > cpp_full.in
    python make_audit_input.py zero > cpp_zero.in
    ./audit_joint < cpp_full.in
    ./audit_joint < cpp_zero.in

The reconstructed input files were compared against the original recovery inputs byte-for-byte; both matched. Fresh C++ results also matched original logs byte-for-byte:

    PASS exhaustive reward 91 nodes 17680056 leaves 16625315
    PASS exhaustive reward 30 nodes 3404 leaves 3073

The original Python certificate verifier is separate; this replay establishes the independent discrete optimization for the archived inputs, not an independent re-derivation of every continuous bound.
