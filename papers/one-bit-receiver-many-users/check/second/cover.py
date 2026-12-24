# Second program, part 3 of 4. Written by the AI session that refereed the proof; only this header and the lines marked (edit) were changed.
# Tiling check of the leaves: integer coordinates (unit 2^-22 in ln v, ln m). Every slab of width 1/8 (last one shorter) must be tiled exactly by proved rectangles and skipped boxes. Conditions of the skipped boxes of type 2, 3 checked here; type 1 (below the small-m line) written to low.txt for small.py.
import struct,math,sys
from mpmath import iv
K=int(sys.argv[3]) if len(sys.argv)>3 else 102328; iv.dps=30; U=2**22; X0=-21*U; XH=int(3.421875*U)
sys.setrecursionlimit(10000)
if len(sys.argv)>2: X0=int(float(sys.argv[1])*U); XH=int(float(sys.argv[2])*U)
rows=[]; d=open('leaves.bin','rb').read()
for r in struct.iter_unpack('<4i3d',d): rows.append((r[0],r[1],r[2],r[3],int(r[4]) if r[6]==-1 else 0))
print('records',len(rows),{t:sum(1 for r in rows if r[4]==t) for t in range(4)})
E=lambda z:iv.exp(iv.mpf(z)/U)  # true exponential; doubles of exp differ by < 1e-15 relative, slack 1e-12 kept below
slabs={}
for r in rows: slabs.setdefault(r[0]//(U//8) if r[0]>=0 else -((-r[0]+U//8-1)//(U//8)),[]).append(r)
def tile(box,L):
    x1,x2,y1,y2=box
    if len(L)==1 and L[0][:4]==box: return True
    if not L: return False
    for ax in (0,1):
        a,b=(x1,x2) if ax==0 else (y1,y2); 
        if (a+b)%2: continue
        m=(a+b)//2; i=2*ax
        if all(r[i+1]<=m or r[i]>=m for r in L):
            A=[r for r in L if r[i+1]<=m];B=[r for r in L if r[i]>=m]
            if not A or not B: return False
            if ax==0: return tile((x1,m,y1,y2),A) and tile((m,x2,y1,y2),B)
            return tile((x1,x2,y1,m),A) and tile((x1,x2,m,y2),B)
    return False
low=open('low.txt','w') if len(sys.argv)<2 else open('low_pl.txt','w'); keys=sorted(slabs); x=X0; ntop=0
for k in keys:
    L=slabs[k]; xa=min(r[0] for r in L); xb=max(r[1] for r in L); assert xa==x,(xa,x); assert xb-xa<=U//8; x=xb
    ya=min(r[2] for r in L); yb=max(r[3] for r in L); h=U//8; assert (yb-ya)%h==0
    for y in range(ya,yb,h):
        S=[r for r in L if r[2]>=y and r[3]<=y+h]; assert tile((xa,xb,y,y+h),S),('NOT TILED',xa/U,y/U); ntop+=1; 
    assert len(L)==sum(1 for r in L if (r[2]-ya)//h==(r[3]-1-ya)//h)
    assert (E(2*yb)/E(xb)).a>=K*(1+1e-10), ('top',xa/U)    # m^2>=K v at the upper edge for all v of the slab
    low.write('%d %d %d\n'%(xa,xb,ya))
assert x==XH
n2=n3=0
for r in rows:
    if r[4]==2: assert (E(2*r[2])/E(r[1])).a>=K; n2+=1
    if r[4]==3: assert E(r[2]).a>=15; n3+=1
    if r[4]==1: low.write('%d %d %d\n'%(r[0],r[1],r[3]))
print('slabs',len(keys),'top boxes',ntop,'tiled exactly; ln v from',X0/U,'to',x/U,'; type 2 checked',n2,'type 3',n3)
