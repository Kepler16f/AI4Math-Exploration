#!/usr/bin/env python3
"""Verify and losslessly reassemble original large certificate ZIPs."""
import argparse
import hashlib
import json
import os
import pathlib
import tempfile
import zipfile

root = pathlib.Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--verify-only', action='store_true')
args = parser.parse_args()
for item in json.loads((root / 'split-archives.json').read_text()):
    path = root / item['path']
    assert root in path.resolve().parents
    folder = pathlib.Path(str(path) + '.parts')
    blocks = []
    for part in item['parts']:
        chunk = (folder / part['name']).read_bytes()
        if len(chunk) != part['bytes'] or hashlib.sha256(chunk).hexdigest() != part['sha256']:
            raise RuntimeError(f'Part failed verification: {part["name"]}')
        blocks.append(chunk)
    data = b''.join(blocks)
    if len(data) != item['bytes'] or hashlib.sha256(data).hexdigest() != item['sha256']:
        raise RuntimeError(f'Archive failed verification: {path.name}')
    if path.exists() and path.read_bytes() != data:
        raise RuntimeError(f'Refusing to overwrite a different file: {path}')
    if not args.verify_only and not path.exists():
        fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=path.name + '.')
        try:
            with os.fdopen(fd, 'wb') as file:
                file.write(data)
            os.replace(tmp, path)
        finally:
            if os.path.exists(tmp):
                os.unlink(tmp)
    import io
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        bad = archive.testzip()
        if bad is not None:
            raise RuntimeError(f'ZIP CRC failure: {bad}')
    print('PASS', item['path'], len(data), item['sha256'])
