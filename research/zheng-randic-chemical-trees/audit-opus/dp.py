# Opus audit: exact max over ALL chemical trees of order n of H_T(t)=4^t(R_{-t}(T)-R_{-t}(P_n)) over nonpaths,
# via max-plus DP over rooted limbs (own derivation: limb sum G(p)=p*z-1+sum_children G_child(z)), pure Python, O(N^2).
import sys
NEG=float('-inf')
def maxH(t,N):
    u=2.0**t; w=(2/3)**t; v=0.5**t
    P=(1.0,w,v,u)
    ga={p:[NEG]*(N+1) for p in P}; gb={p:[NEG]*(N+1) for p in P}
    c2=[NEG]*(N+1)  # c2[m]=max_{i+j=m,i,j>=1} ga[v][i]+ga[v][j]
    for k in range(1,N+1):
        if k==1:
            for p in P: ga[p][1]=p*u-1
            continue
        m=k-1  # all ga[.][<=k-1] known
        av=ga[v]; c2[m]=max((av[i]+av[m-i] for i in range(1,m)),default=NEG)
        aw=ga[w]
        r2a=ga[1.0][k-1]; r2b=gb[1.0][k-1]
        r3=max((aw[i]+aw[k-1-i] for i in range(1,k-1)),default=NEG)
        r4=max((c2[i]+av[k-1-i] for i in range(2,k-1)),default=NEG)
        for p in P:
            br=max(p*w-1+r3,p*v-1+r4)
            ga[p][k]=max(p-1+r2a,br); gb[p][k]=max(p-1+r2b,br)
    q=u-1
    return [NEG]*2+[gb[u][n-1]-2*q for n in range(2,N+1)]
