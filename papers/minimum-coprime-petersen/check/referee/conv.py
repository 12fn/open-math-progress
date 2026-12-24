import json
for s in (1,3,5,7):
    d=json.load(open(f'../stride{s}.json'))
    assert set(d)=={'even','odd','closed','open'}
    with open(f's{s}.dat','w') as f:
        print(*d['even'],file=f); print(*d['odd'],file=f)
        assert len(d['closed'])==249-(2*s+1)+1 and len(d['open'])==210
        for k,l in enumerate(d['closed']): assert len(l)==2*(2*s+1+k); print(*l,file=f)
        for k,l in enumerate(d['open']): assert len(l)==2*(40+k); print(*l,file=f)
