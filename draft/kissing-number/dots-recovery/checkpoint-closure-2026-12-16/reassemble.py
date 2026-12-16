#!/usr/bin/env python3
import hashlib,json
from pathlib import Path
from zipfile import ZipFile
root=Path(__file__).resolve().parent
m=json.loads((root/'manifest.json').read_text())
a=[]
for row in m['parts']:
 p=(root/row['path']).read_bytes()
 assert len(p)==row['bytes']
 assert hashlib.sha256(p).hexdigest()==row['sha256']
 assert hashlib.sha1(b'blob '+str(len(p)).encode()+b'\0'+p).hexdigest()==row['git_blob']
 a.append(p)
b=b''.join(a)
assert len(b)==m['bytes'] and hashlib.sha256(b).hexdigest()==m['sha256']
out=root/m['archive']
out.write_bytes(b)
print('PASS archive SHA256',m['sha256'])
print(out)
