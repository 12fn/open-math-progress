# Same opponent as section 2.2, but with the actual per-step bound 2+ceil(log2 B_i) in place of t+2.
# N = prod B_i, B_i = floor(K/(2 D r_i)), r_i = product of earlier step bounds, so A <= 1 + K/2 < K.
import math
def run(t,D):
    K=1<<t;r=1;S=0.0
    for i in range(D):
        B=K//(2*D*r)
        if B<2:return None
        S+=math.log2(B>>max(0,B.bit_length()-60))+max(0,B.bit_length()-60); r*=2+(B-1).bit_length()
    return S
for t in [200,800,2000,5000,10000,20000]:
    best=0
    D0=int(t/math.log2(t));
    for D in range(D0//2,2*D0,max(1,D0//60)):
        s=run(t,D)
        if s:best=max(best,s)
    q=best*math.log(t*math.log(2))/(t*t*math.log(2)); c=.25+.5*math.log(math.log(2))
    print(t,round(q,5),"predicted 1/2+%.4f/ln t ="%c,round(.5+c/math.log(t),5),flush=True)
