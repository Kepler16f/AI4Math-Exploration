# Reassemble the Round15 #204 Step9325 companion

Download all 13 parts (00 through 12). Verify and concatenate:

```sh
sha256sum -c parts-SHA256SUMS
cat K5-Theta204-Step9325.tar.part?? > K5-Theta204-Step9325.tar
echo '56c178e4036bbb6d18070f7b5d3fd89e4ff087ed05f1163c733030fd3e9f6209  K5-Theta204-Step9325.tar' | sha256sum -c -
tar -xf K5-Theta204-Step9325.tar
```

This is a scoped central-depth certificate for residual graph #204, not a
whole-graph exclusion. The reconstructed tar has 135086080 bytes.
