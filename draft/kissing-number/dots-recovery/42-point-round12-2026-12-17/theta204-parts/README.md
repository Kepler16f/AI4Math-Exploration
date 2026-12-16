# Reassemble the unchanged Theta204 Scope90 certificate

In this directory run:

    sha256sum -c parts-SHA256SUMS
    cat K5-Theta204-Scope90.tar.gz.part?? > K5-Theta204-Scope90.tar.gz
    echo 'bb1ff4dbd8c6c70b61e1e68411772ed0fdbb96bf5ce022c72541289e7225c89b  K5-Theta204-Scope90.tar.gz' | sha256sum -c -
    tar -xzf K5-Theta204-Scope90.tar.gz

The zero-padded parts are byte slices of the same release archive,
not separate mathematical certificates. Refer to the extracted
README for assumptions and replay instructions.
