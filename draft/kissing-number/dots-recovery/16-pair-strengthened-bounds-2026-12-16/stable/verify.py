"""Scalar checks for the stable 16+9 elimination. Requires audited C7 main package."""
from fractions import Fraction as F
from pathlib import Path
import os,sys,subprocess
if not __debug__: raise RuntimeError('enable assertions')
def check(delta,eps,threshold):
    u=F(1,2)+eps
    assert 0<eps<=F('0.00001') and 3*delta<=2*eps**2
    # On [0,u] the derivative t(4t²−1/2) has absolute value at most .251.
    L=F('.251')
    assert u*max(F('.5'),4*u*u-F('.5'))<L
    assert u*(1-1/(1+2*eps))==eps
    # Promotion with unit x and comparison with e = x/(1+2 eps).
    t=F(1763,8542); c=3*t/4/(1-t); C=2*t/(1-t)
    assert c==F(5289,27116) and C==F(3526,6779)>F('.52')
    assert c-C*L*eps > threshold>=F('.19505')
    assert threshold>F('.193738') and threshold>F('0.255')*F('.75')/F('1.005')
    assert threshold>F(3,16)
    # A single imperfect unit anchor x, all 18 losses incident to x.
    assert F('.35')**2*(1+2*eps)**2 < F(1,8) < F('.36')**2
    # On 0≤p≤1+2 eps, 0≤q≤1: U_p=K(2Ap(1−2p²)+2Dp q²).
    assert 1+F('1.35')*F('.25167')<F('1.34')
    a=1+2*eps
    deriv=F('1.34')*(a/4*(2*a*a-1)+2*a)
    assert deriv<F('3.1')
    # Exactly two of the 18 other anchors might exceed .5 against x.
    cost=2*(16+2*2)*L*eps+4*F('3.1')*eps
    assert cost < F(132792,10**9)
    # The original unshortened T has the required upper frame bound.
    def h(v): return v**4-v*v/4
    b=F(3)
    D=F(51,4)+b*b*F('.2015')+2*b*h(u)-(17+b)**2/28
    assert F('1.92')*D<F('.75')**2
    # Mixed-moment bound for the shortened T.
    b=F('2.2')
    m0=F(17,5)+F('3.4')/5-(F(51,4)-(17+b)**2/28)/2-F('1.945')
    assert m0==F(82,35)
    assert m0-b*h(u)-(u*u-F(1,4))>F('2.34')
    print("PASS", "delta =",delta,"epsilon =",eps,"energy floor >",threshold,
          "Lens budget surcharge <",F(132792,10**9),"mixed moment > 2.34")
check(F('5.8e-12'),F('2.95e-6'),F('.19505050'))
# Check exact Bernstein slack from the original Lens72 verifier.
if len(sys.argv)!=2:raise SystemExit('provide the path to C7-Full-2026-12-16')
directory=Path(sys.argv[1]).resolve()
cmd=[sys.executable,'-B',str(directory/'geometry'/'checklens3.py')]
output=subprocess.run(cmd,check=True,stdout=subprocess.PIPE,text=True).stdout.splitlines()
assert 'budget degree 16 Bernstein lower bound >= 132792 / 10^9' in output
print('PASS Lens72 Bernstein slack from the C7 package')
# Rerun solely the three groups that used the stronger floor.
import tempfile,shutil,hashlib
with tempfile.TemporaryDirectory() as tmp:
    for d,script,expected in [('lags','verify_lags.py',1),('four-hits','verify_four.py',2),('no-double-lite','verify_no_double.py',2)]:
        original=directory/d
        target=Path(tmp)/d
        target.mkdir()
        code=(original/script).read_bytes()
        assert code.count(b'19505089')==expected
        (target/script).write_bytes(code.replace(b'19505089',b'19505050'))
        for tree in original.glob('*.gz'):
            shutil.copyfile(tree,target/tree.name)
        subprocess.run([sys.executable,'-BS',str(target/script)],check=True)
print('PASS exact replay with energy floor .19505050')
