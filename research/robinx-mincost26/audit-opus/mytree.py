# Independent lower-bound tree verifier (audit-opus). Written from proof.md's format spec only.
import sys, subprocess, itertools, xml.etree.ElementTree as ET
import os; D=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..') + '/'
TARGET=int(sys.argv[1]) if len(sys.argv)>1 else 10850
K=10000
n,R=26,25
C={}
for c in ET.parse(D+'data/MinCost26.xml').getroot().iter('cost'):
    C[(int(c.get('team1')),int(c.get('team2')),int(c.get('slot')))]=int(c.get('cost'))
pairs=list(itertools.combinations(range(n),2))  # lexicographic, increasing endpoints
P=len(pairs); assert P==325
cmin=[[min(C[(i,j,r)],C[(j,i,r)]) for r in range(R)] for i,j in pairs]
# sets
L=[l for l in open(D+'cert/lower.txt').read().split('\n') if l.strip()]
sets=[]
for l in L[27:]:
    v=list(map(int,l.split())); mult,rows=v[0],v[1:]
    assert len(set(rows))==len(rows)
    assert all(325<=x<325+26*25 for x in rows), rows
    rr={(x-325)//26 for x in rows}; assert len(rr)==1
    r=rr.pop(); S=frozenset((x-325)%26 for x in rows)
    sets.append((mult,r,S))
T=len(sets)
b=[len(S)//2 for _,_,S in sets]
print('sets',T,'sizes',sorted({len(S) for _,_,S in sets}),'all odd',all(len(S)%2 for _,_,S in sets))
inc=[[[t for t,(_,rt,S) in enumerate(sets) if rt==r and i in S and j in S] for r in range(R)] for (i,j) in pairs]
scale,claimed=map(int,L[0].split())
u=list(map(int,L[1].split())); assert len(u)==P
Y=[list(map(int,L[2+r].split())) for r in range(R)]; assert all(len(x)==n for x in Y)
mult=[m for m,_,_ in sets]; assert all(m>0 for m in mult)
ok=all(u[e]+Y[r][i]+Y[r][j]-sum(mult[t] for t in inc[e][r]) <= scale*cmin[e][r] for e,(i,j) in enumerate(pairs) for r in range(R))
Vb=sum(u)+sum(map(sum,Y))-sum(bb*m for bb,m in zip(b,mult))
print('base cert: dual feasible',ok,'value',Vb,'claimed',claimed,'bound',Vb/scale)
proc=subprocess.Popen(['xz','--threads=1','-dc',D+'cert/tree.txt.xz'],stdout=subprocess.PIPE,text=True)
lines=iter(proc.stdout)
Dm=[[True]*R for _ in range(P)]
meet=[[f for f,(a,bb) in enumerate(pairs) if f!=e and len({a,bb}&set(pairs[e]))>0] for e in range(P)]
thr=K*(TARGET-1)
stats=dict(nodes=0,leaves=0,inf=0,minV=None,maxdepth=0,fail=0)
KC=[[K*x for x in row] for row in cmin]
def leaf(vals):
    assert len(vals)==650+T, len(vals)
    y=[vals[r*n:(r+1)*n] for r in range(R)]
    z=vals[650:]
    if any(x>0 for x in z): stats['fail']+=1; print('z>0'); return
    tot=0
    for e,(i,j) in enumerate(pairs):
        best=None; De=Dm[e]; ke=KC[e]; ie=inc[e]
        for r in range(R):
            if De[r]:
                yr=y[r]
                v=ke[r]-yr[i]-yr[j]
                for t in ie[r]: v-=z[t]
                if best is None or v<best: best=v
        if best is None: stats['inf']+=1; return
        tot+=best
    V=tot+sum(vals[:650])+sum(bb*zz for bb,zz in zip(b,z))
    if stats['minV'] is None or V<stats['minV']: stats['minV']=V
    if not V>thr: stats['fail']+=1; print('FAIL leaf V',V)
# iterative preorder
stack=[]  # frames: (e,r,undo_list,phase)
def apply_first(e,r):
    undo=[]
    for rr in range(R):
        if rr!=r and Dm[e][rr]: undo.append((e,rr)); Dm[e][rr]=False
    for f in meet[e]:
        if Dm[f][r]: undo.append((f,r)); Dm[f][r]=False
    return undo
def restore(undo):
    for (f,rr) in undo: Dm[f][rr]=True
# use recursion via explicit stack of pending actions
todo=['node']
frames=[]
while todo:
    act=todo.pop()
    if act=='node':
        line=next(lines).split()
        stats['nodes']+=1
        stats['maxdepth']=max(stats['maxdepth'],len(frames))
        if line[0]=='L':
            stats['leaves']+=1; leaf(list(map(int,line[1:])))
        elif line[0]=='B':
            assert len(line)==2
            h=int(line[1]); e,r=divmod(h,25); assert 0<=e<P
            undo=apply_first(e,r)
            frames.append((e,r,undo))
            todo.append('second'); todo.append('node')
        else: raise SystemExit('bad line '+line[0])
    elif act=='second':
        e,r,undo=frames.pop()
        restore(undo)
        if Dm[e][r]: Dm[e][r]=False; u2=[(e,r)]
        else: u2=[]
        frames.append(('pop',u2))
        todo.append('endsecond'); todo.append('node')
    elif act=='endsecond':
        _,u2=frames.pop(); restore(u2)
extra=sum(1 for _ in lines)
print(stats,'extra lines',extra,'Dm restored all',all(all(x) for x in Dm))
print('weakest V',stats['minV'],'=> bound',stats['minV']/K,'target',TARGET)
