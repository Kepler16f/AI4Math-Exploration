"""Quantitative 16+9 near-antipodal exclusion, supplement to C7-Full-2026-12-16."""
from fractions import Fraction as F
from pathlib import Path
import os,sys,subprocess,tempfile
if not __debug__: raise RuntimeError('enable assertions')
if len(sys.argv)!=2:raise SystemExit('provide the path to C7-Full-2026-12-16')
directory=Path(sys.argv[1]).resolve()
root=Path(__file__).resolve().parent
delta=F(117060,10**6)
b=F(1763,1750)
M=21-16*b
def shift_checks():
    assert b==1+4*F('.117')/63
    assert F(6,5)/b<=F(167,140)
    assert F(63,4)+delta-12*b*b==F(3,4)*b*M+F('.00006')
    def check_error(cap,r,m):
        assert F(1,r)*(F(1,4)-F(1,r))>=cap/(m+1)
        assert F(1,r)>=F(418,1000)**2
    for k in range(1,16):
        cap,r=([5853]*12+[5100,3730,2540])[k-1],([48]*10+[50,54,57,56,57])[k-1]
        check_error(F(cap,100000),F(r,10),16-k)
        v=F(111,200)-F(r,10)*F(cap,100000)/(17-k)
        assert v>0 and v*v>delta
    def bank(a,c,r,k,l,hs):
        q=F(a,100000); q1=F(c,100000); r=F(r,10); u=F(6,5)
        check_error(q1,r,16-k)
        coeff=b*r/(17-k)
        vals=[u-b*l-coeff*q]+[b*h-u-coeff*q for h in hs]
        assert min(vals)>coeff*(q1-q)
        assert 2-2*coeff*sum(vals)>0
        assert 2*q+sum(z*z for z in vals)>delta
    bank(5100,5853,54,12,F(337,336),[])
    for a,c,r in [(3730,4000,51),(4000,5100,57)]:
        for hs in [[F(855,616)],[F(775,560),F(783,616)]]:
            bank(a,c,r,13,F(617,616),hs)
    print('PASS Geo16 bootstrap and shifted eigenvalue bounds at',delta)
shift_checks()
def check(gap,eps,threshold):
    u=F(1,2)+eps
    assert 0<eps<=F('0.00003') and 3*gap<=2*eps**2
    L=F('.251')
    assert u*max(F('.5'),4*u*u-F('.5'))<L
    assert u*(1-1/(1+2*eps))==eps
    t=b/M; c=3*t/4/(1-t)+F('.00006')/(M*(1-t))**2; C=2*t/(1-t)
    assert t==F(1763,8542)
    assert C==F(3526,6779)>F('.52')
    assert c-C*L*eps > threshold>=F('.19505')
    assert threshold>F('.193738') and threshold>F('0.255')*F('.75')/F('1.005')
    assert threshold>F(3,16)
    assert 1+F('1.35')*F('.25167')<F('1.34')
    a=1+2*eps
    deriv=F('1.34')*(a/4*(2*a*a-1)+2*(F(4,27)+2*eps))
    assert deriv<F('.74')
    cost=(4*L+4*F('.74'))*eps
    assert cost < F(132792,10**9)
    def h(v): return v**4-v*v/4
    c1=F(3)
    D=F(51,4)+c1*c1*F('.2015')+2*c1*h(u)-(17+c1)**2/28
    assert F('1.92')*D<F('.75')**2
    c1=F('2.2')
    m0=F(17,5)+F('3.4')/5-(F(51,4)-(17+c1)**2/28)/2-F('1.945')
    assert m0==F(82,35)
    assert m0-c1*h(u)-(u*u-F(1,4))>F('2.34')
    print("PASS", "gap =",gap,"epsilon =",eps,"energy floor >",threshold,
          "Lens budget surcharge <",F(132792,10**9),"mixed moment > 2.34")
check(F('6e-10'),F('3e-5'),F('.19505089'))
cmd=[sys.executable,'-B',str(directory/'geometry'/'checklens3.py')]
output=subprocess.run(cmd,check=True,stdout=subprocess.PIPE,text=True).stdout.splitlines()
assert 'budget degree 16 Bernstein lower bound >= 132792 / 10^9' in output
print('PASS Lens72 Bernstein slack from the C7 package')
# Only changes to the C++ verifiers: caps and defect, domain and cost clipping.
raw=(directory/'geometry'/'v11.cpp').read_text()
assert (root/'vplus.cpp').read_text()==raw.replace('117000','117060').replace('5850','5853')
raw=(directory/'geometry'/'triverify.cpp').read_text()
assert (root/'trirobust.cpp').read_text()==raw.replace('S/2','S/2+300').replace('-S/2+300','-S/2-300').replace('if(z<0) abort();','if(z<0) z=0;')
with tempfile.TemporaryDirectory() as td:
    def run(*args):
        return subprocess.run(args,check=True,stdout=subprocess.PIPE,text=True).stdout.splitlines()
    def compile_to(stem):
        dst=Path(td)/stem
        run('g++','-std=c++20','-O3','-ffp-contract=off',str(root/(stem+'.cpp')),'-o',dst)
        return dst
    tri=compile_to('trirobust')
    tests='9:7850 8:7850:e 8:7750 7:7850:e 7:7000 6:7500:e 6:6245 5:6950:e 5:5450 4:5853:e 4:4650 3:3900 2:3120 1:2330 0:1450'
    for test in tests.split():
        lines=run(tri,*test.split(':'))
        assert len(lines)==(4 if test.endswith(':e') else 5)
        print('PASS robust triangle',test,flush=True)
    rows=run(compile_to('vplus'))
    out=[];forward=[]
    for line in rows:
        fields=line.split()
        if fields[0]=='forward':forward.append(list(map(int,fields[1:])))
        else:
            assert len(fields)==8
            out.append(list(map(int,fields[:7])))
    assert [r[0] for r in out]==list(range(1,16))
    assert out[-1][4]==0 and all(r[5:]==[0,0] for r in out)
    assert forward==[[11,15],[12,0],[13,0],[14,0],[15,0]]
    print('PASS Geo16C+ counts', [r[4] for r in out[10:]])
