"""Choose one witness per input, preferring fewer switches then fewer moves."""
import glob,subprocess,json,sys
best={}
for path in sorted(glob.glob('runs/*')):
    for l in open(path):
        k,steps,c,*moves=l.split()
        if c=='1' or (c=='2' and path.startswith('runs/two')):
            best[k]=min(best.get(k,(3,)),(int(c),len(moves),l))
with open('paths','w') as f:
    for k in json.load(open('rows.json')):
        c,_,l=best[k]
        print(' '.join([k,'0',str(c)]+l.split()[3:]),file=f)
with open('input') as inp:
    p=subprocess.Popen(['./export_words','paths'],stdin=inp,stdout=subprocess.PIPE)
    subprocess.run([sys.executable,'pack.py'],stdin=p.stdout,check=True)
    if p.wait():raise RuntimeError('export failed')
