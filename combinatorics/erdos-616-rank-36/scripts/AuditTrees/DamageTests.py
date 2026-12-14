"""Run with Python 3 from AuditTrees; argument: compiled Independent.cpp executable."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys

def main(program):
    exe = Path(program).resolve()
    filename = 'cap14-67.tree'
    ok = Path(filename).read_text()
    tests = [
        ('missing branch', ok.splitlines()[0] + '\n.\n', 'missing 1 responses'),
        ('8 banned points', ok.replace('13:6', '13:7', 1), 'ban must be 7'),
        ('duplicate cell', ok.replace('13:6', '7:6', 1), 'bad cell record'),
        ('cell overflow', ok.replace('13:6', '11:6', 1), 'invalid ban capacity'),
        ('wrong response', ok.replace('0:21', '0:20', 1), 'unlisted or duplicate response'),
    ]
    with TemporaryDirectory() as tmp:
        for name, text, expected in tests:
            (Path(tmp)/filename).write_text(text)
            out = run([exe], cwd=tmp, text=True, capture_output=True)
            if out.returncode != 1 or expected not in out.stderr:
                raise RuntimeError((name, out.stdout, out.stderr, out.returncode))
            print(name + ': rejected')

if __name__ == '__main__':
    main(sys.argv[1])
