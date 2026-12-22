from fractions import Fraction as Fr
memo={}
def E(n,R,W,r,w):
    if n==0 or R+W==0 or W==0: return Fr(0)
    k=(n,R,W,r,w)
    if k not in memo:
        N=R+W;p=Fr(W,N)
        v=p*(1+(w*E(n-1,R,W-1,r,w) if w else 0)+((1-w)*E(n-1,R,W,r,w) if w!=1 else 0))
        if R: v+=(1-p)*((r*E(n-1,R-1,W,r,w) if r else 0)+((1-r)*E(n-1,R,W,r,w) if r!=1 else 0))
        memo[k]=v
    return memo[k]
