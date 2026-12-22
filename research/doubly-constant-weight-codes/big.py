from generate import *
for v in [165,175,191]:
 for s in reversed(range(v,2*v,2)):
    path=Path(f'bases/{v}-{s}')
    if path.exists():continue
    for g,w,t in list(options(v,s))[:4]:
        m=(s*(v-1)//4-t*(w-1)//4)//g
        steps=m*(25000 if 2*v-s<15 else 7000)
        out=subprocess.run(list(map(str,('./search',v,s,g,w,t,v*1000+s,steps,1))),stdout=subprocess.PIPE)
        if out.returncode==0 and build(w,t):
            path.write_bytes(f'{g} {w} {t}\n'.encode()+out.stdout)
            break
    else:print("MISSING",v,s,flush=True)
