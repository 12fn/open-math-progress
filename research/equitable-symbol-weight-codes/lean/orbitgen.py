from pathlib import Path
for p in sorted(Path('seeds').glob('U*.json')):
    t=int(p.stem[1:])
    q=t+1
    tag='O'+str(q)
    w=[list(map(int,l.split())) for l in Path('cert/C'+str(q)+'.txt').read_text().splitlines()]
    rows=w[:5*t:t]+w[5*t:]
    for i,v in enumerate(w):
        j=i//t if i<5*t else 5+i-5*t
        for x in ([i%t] if j<5 else range(t)):
            for a,y in enumerate(v):
                k=(a-5*x)%(5*t) if a<5*t else a
                b=rows[j][k]
                if y!=(t if b==t else (x+b)%t):raise ValueError((i,a,x))
    Path('lean/'+tag+'Data.lean').write_text(f'''import OrbitData
open Orbit
namespace {tag}
def L : List Nat := {[sum(x*32**a for a,x in enumerate(v)) for v in rows]}
set_option maxHeartbeats 0
set_option maxRecDepth 10000
''' + ''.join(f'theorem row{j} : trial L {t} {j} = true := by decide +kernel\n' for j in range(10))+f'end {tag}\n')
    s=Path('lean/OrbitTemplate').read_text().replace('TT',str(t)).replace('QQ',str(q))
    Path('lean/'+tag+'.lean').write_text(s)
