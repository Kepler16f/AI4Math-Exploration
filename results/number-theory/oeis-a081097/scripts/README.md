# Reproduce the finite checks

Use Python 3.8+; no third-party dependencies. From this directory:

```sh
python3 verify.py
python3 independent.py
```

The first script checks finite congruence counts, exact seed lists, Hankel minors and periodic rules. The second is an independent implementation using exact integer arithmetic, with additional comparisons against the original two-floor condition and mutation checks. Both must exit with status zero. These are computational cross-checks, not a substitute for the [Lean proofs](../lean/REPRODUCE.md).
