from shoot import *
for h in ('0.76070116','1.30802935','0.83211105','1.28311768'):
    e=e_of_h(L(h));md=modes(e);print(h,'half traces',[float(v[0]) for v in md],flush=True)
    try:print('   ABC',[float(v) for v in ABC(e,None,md)],'D',[float(v) for v in weights(e,md)])
    except Exception as ex:print('   ',repr(ex))
