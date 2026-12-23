"""Direct exact ranks (definition of d(L), rational arithmetic) for whole models with 4 rigid missed sinks that violate (*). Upstream part = complete graph."""
import sys
src=open('ref_exact.py').read().split("if mode=='all'")[0]; sys.argv=['x','1','0','5']; exec(src)
def model(w,WE,In,WOut,sinks):
    V=list(range(w)); E=list(WE); I=list(In); O=list(WOut); 
    for (m,CE,B,Cin) in sinks:
        b=len(V); V+=range(b,b+m); E+=[(b+i,b+j) for i,j in CE]+[(u,b+x) for u,x in B]; O.append(b); I+=[b+x for x in Cin]
    return V,E,tuple(I),tuple(O)
K=lambda w:[(i,j) for i in range(w) for j in range(w) if i!=j]
s1=(3,[(0,1),(1,0),(1,2),(2,1)],[(0,2),(3,0),(4,1)],[])
s2=(3,[(0,2),(1,2),(2,0),(2,1)],[(1,2),(3,0),(4,0)],[])
s3=(3,[(0,1),(1,0),(1,2),(2,0)],[(0,0),(3,1)],[])
for name,w,In,WO,ss in (('4 x s1',5,(3,),(),[s1]*4),('5 x s1',5,(3,),(),[s1]*5),('7 x s1',5,(3,),(),[s1]*7),('4 x s1, inputs 3 4, output 2',5,(3,4),(2,),[s1]*4),('4 x s2, output 2',5,(3,),(2,),[s2]*4),('s2 s3 s2 s3, output 2',5,(3,),(2,),[s2,s3,s2,s3])):
    V,E,I,O=model(w,K(w),In,WO,ss); T=set(I)|set(O); full=dim(V,E,I,O,tuple(V)); 
    print(name,'n=%d |E|=%d |T|=%d'%(len(V),len(E),len(T)),'d(V)=',full,'maximal',full==len(E)+len(T),flush=True)
    full_at=lambda L:rank(jac(V,E,I,O,pt(V,E,L))[0])   # Conjecture 2: rank of dc on S at a generic point of Lambda_L
    for L in ((),(0,),(0,1),(0,1,2),tuple(range(w))):
        print('   L=',L,'rank dc at Lambda_L =',full_at(L),' d(L)=',dim(V,E,I,O,L),'|E|+nu=',len(E)+nu(V,E,T,L),flush=True)
