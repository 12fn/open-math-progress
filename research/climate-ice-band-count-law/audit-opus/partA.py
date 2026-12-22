from hp import *
mod=Mod(); import time
t=time.time()
Tp,Q=qstar(mod,-39.3,297.39) if len(sys.argv)<2 else qstar(mod,*map(float,sys.argv[1:3]))
print('Q*',mp.nstr(Q,22),'Tpole*',mp.nstr(Tp,20),'r*',mp.nstr(ocean(mod,Tp,Q,mod.c)[0],20))
for k,v in consts(mod,Tp,Q).items(): print(k,mp.nstr(v,14))
print(time.time()-t)
