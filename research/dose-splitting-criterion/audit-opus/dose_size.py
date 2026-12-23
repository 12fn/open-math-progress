"""Size of the last dose in the limit problem of Theorem 3 (floating point). Balance derived by the referee:
v=u/(l r2) should tend to the root of v(1-(1-q)exp(-q v))=1, not to 1/q."""
import pathlib,numpy as np
from scipy.optimize import minimize_scalar,brentq
s=(pathlib.Path(__file__).parent/'limit_test.py').read_text();ns={'np':np}
exec(s[s.index('# x\'=g+'):s.index('def solve')],ns);G=ns['lnG']
for l in (.05,.3):
  for q in (.3,.5,.708,.9):
    v0=brentq(lambda v:v*(1-(1-q)*np.exp(-q*v))-1,.5,20);out=[]
    for r2 in (1e3,1e4,1e5):
        r=minimize_scalar(lambda v:G([v*l*r2],l,1.,1.,1.,r2,q,panels=120),bounds=(.3,6),method='bounded',options=dict(xatol=1e-9));out.append(round(r.x,4))
    print('l',l,'q',q,'v at r2=1e3,1e4,1e5',out,'balance root %.4f'%v0,'1/q %.4f'%(1/q))
