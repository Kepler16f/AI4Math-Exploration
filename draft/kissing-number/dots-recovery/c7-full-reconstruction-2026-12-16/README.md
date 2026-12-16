# Five-dimensional kissing codes: complete 17-antipodal-pair exclusion

This independent reconstruction closes the unrestricted **17 exact antipodal pairs plus seven residual vertices** branch of the hypothetical 41-point code. Together with the earlier elimination of 18 or more pairs, it proves that any 41-point kissing code in dimension five has **at most 16 exact antipodal pairs**. It does not determine the five-dimensional kissing number.

The seven-vertex census gives six graphs. The archive contains complete exact exclusions for all five non-cycle graphs and for (C_7). The (C_7) endgame consists of 201 rational price rows checked on 1,511,319 nonzero cube labels, and an exact complete Gram tree with 33,376 exclusion leaves and zero open leaves. Independent arithmetic checkers are included. This is a replacement proof, not a copy of the historically reported 105,001-leaf certificate.

## Reproduce

From this directory after cloning or downloading the repository:

```sh
python3 reassemble.py
for file in C7-Full-*.tar.gz; do tar -xzf "$file"; done
cd C7-Full-2026-12-16
sh replay.sh
```

If you downloaded only this README and the two small files `reassemble.py` and `manifest.json`, use `python3 reassemble.py --download` to fetch and verify the binary parts. The full replay uses Python 3.10+ with assertions enabled, GNU g++ with C++20 and 128-bit integer support, and SymPy for the upstream geometry. The reconstruction explicitly checks **Geo16C** using `v11` and **Lens72** using `lens3`. All later exact verifiers use only the Python standard library. See the included proof README for assumptions, the 17-pair reduction, and each certificate's mathematical meaning.

Neither independent floating-point discovery nor an unverified solver status is used by the replay. The unrestricted 16-or-fewer-pair branch is separate.