from fractions import Fraction as F
def check(b,m,A):
 q=b*A*(2*m+1)
 for L in range(b,8*b*2):
  if q%L:continue
  n=q//L
  if n<5:continue
  M=m-b
  for f in range(1,A//2+1):
   for t in range(1-L%2, 2*L,2):
    S=F(t*b,M)
    if S>F(b*L,2*m+1):break
    for d in range(1,L+1):
     x=S-F(d*f,A)
     if x.denominator>1:continue
     g=((m+1-2*b)*(2*m+1) if m<2*b else 0)
     H0=L*(2*b-m-1)//2+g*L//(2*m+1)
     V=-H0-t-2*x-d
     atom=[]
     ok=True
     for c,r in [(f,x+d),(A-f,x)]:
      U=H0+2*x+d-r
      p=F(b*(U+V)-m*r,2)
      if (p+F(b*(L-1),2)).denominator>1:ok=False
      for N,z in [(b,p),(b*m,b*U-p),(b*m,b*V-p)]:atom.append((z/N,N*c,c*z))
     if not ok:continue
     u=v=0;merit=[]
     for key,k,z in sorted(atom)[:-1]:
      u+=k;v+=z
      a,r=divmod(u,n)
      low=n*a*(a-L)//2+F(r*(2*a+1-L),2)
      merit.append(F(v-low,min(u,q-u)))
     if min(merit)<0:continue
     yield (b,m,A,L,f,int(x),d,t),n,round(float(min(merit)),3)
if __name__=='__main__':
 for b,m,A in [(9,11,2),(15,19,4),(3,11,8),(5,19,4),(7,27,4),(9,35,4),(11,43,16),(13,51,4),(15,59,4)]:
    R=list(check(b,m,A));R.sort(key=lambda t:-t[2]*t[1]);print((b,m,A),len(R),R[:6])
