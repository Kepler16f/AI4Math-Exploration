# Reassemble the exact #204 Step920 archive

    sha256sum -c parts-SHA256SUMS
    cat K5-Theta204-Step920.tar.part?? > K5-Theta204-Step920.tar
    echo '27bef60b85cea8c772c7e77579536a7d436e1eedda462c1cc44af03a48201552  K5-Theta204-Step920.tar' | sha256sum -c -
    tar -xf K5-Theta204-Step920.tar

The file parts are original byte slices, with no recompression.
The archive's exact replay covers depth .900 through .920.
The .720 through .900 portion is the separate archived Round12
certificate. Together these yield strict central depth >.920.
