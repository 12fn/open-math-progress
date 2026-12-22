from shoot import *
for h in ('0.7605','0.7603','1.3082','1.3084'):
    e=e_of_h(L(h));md=modes(e);A,B,C=[float(v) for v in ABC(e,None,md)];D1,D2=[float(v) for v in weights(e,md)]
    print(h,'s1',2*A*D2-B*D1,'s2',2*C*D1-B*D2,flush=True)
