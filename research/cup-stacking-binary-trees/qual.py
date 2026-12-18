import glob,json,sys
lo,hi=int(sys.argv[1]),int(sys.argv[2])
best={}
for f in glob.glob('mixc/mix_h*.json'):
    h=int(f.split('mix_h')[1].split('_')[0])
    if not lo<=h<=hi: continue
    c=json.load(open(f))
    v=[int(z) for z in c['vec']]; t=sum(v); dev=max(abs(4*x-t)/(4*t) for x in v)
    ok=(4*c['top']<=h+16)
    if h not in best or (dev,c['top'])<best[h][:2]: best[h]=(dev,c['top'],ok,c['N'],c['d'])
miss=[h for h in range(lo,hi+1) if h not in best]
print('range',lo,hi,'missing',miss[:40],len(miss))
bad=[(h,'%.2e'%b[0],b[1],b[3],b[4]) for h,b in sorted(best.items()) if b[0]>2e-4]
print('dev>2e-4:',len(bad),bad[:30])
print('level bound violated:',[(h,b[1]) for h,b in sorted(best.items()) if not b[2]][:20])
print('max dev',max(b[0] for b in best.values()) if best else None)
