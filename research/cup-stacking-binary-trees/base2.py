import sys, json, os, time, game2
h=int(sys.argv[1]); b0=int(sys.argv[2]); mf=int(sys.argv[3]); off=int(sys.argv[4]); tl=float(sys.argv[5])
cap=h//2-off
fn=f"base/K3_h{h}_cap{cap}_mf{mf}_b{b0}.json"
t0=time.time()
r=game2.solve_game(h,3,b0=b0,tl=tl,workers=8,Lcap=cap,minfrac=(mf,100))
if isinstance(r,str): print(h,b0,mf,cap,r,f"{time.time()-t0:.0f}s")
else:
    json.dump(r,open(fn,"w")); print(h,b0,mf,cap,'OK',f"{time.time()-t0:.0f}s")
