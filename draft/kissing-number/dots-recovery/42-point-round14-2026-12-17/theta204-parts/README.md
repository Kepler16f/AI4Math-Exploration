# Reassemble the original Round14 theta companion
    sha256sum -c parts-SHA256SUMS
    cat K5-Theta204-Round14.tar.part?? > K5-Theta204-Round14.tar
    echo '6512150df8ac4b1a3690cdd3c19c52e7f827120a0acfd01cd52df97c899fc8ad  K5-Theta204-Round14.tar' | sha256sum -c -
    tar -xf K5-Theta204-Round14.tar
Then follow the README in the extracted directory.
