"""Referee's corruptions. Run only in a scratch copy of the main folder, with this
file copied beside check.py. It changes files there while it runs."""
import io, json, sys, random, contextlib
sys.path.insert(0,'.')
import check as c, bounds, knots, witness
from pathlib import Path
from unittest.mock import patch
rows=open('tree.txt').readlines(); random.seed(3)
def rej(name,f):
    try:
        with contextlib.redirect_stdout(io.StringIO()): f()
    except Exception as e: print('rejected',name,'|',type(e).__name__,str(e)[:70]); return
    print('ACCEPTED',name)
def run(r): c.verify(io.StringIO(''.join(r)))
lists=[i for i,r in enumerate(rows) if r[0]=='[']; ints=[i for i,r in enumerate(rows) if r[0].isdigit()]
i=lists[1000]; v=json.loads(rows[i]); v[0]=-v[0]; rej('sign flip in one multiplier',lambda:run(rows[:i]+[json.dumps(v)+'\n']+rows[i+1:]))
j=lists[2000]; w=json.loads(rows[j])[:-1]; rej('short multiplier vector',lambda:run(rows[:j]+[json.dumps(w)+'\n']+rows[j+1:]))
k=lists[-1]; x=[0.5]*len(json.loads(rows[k])); rej('non-integer multipliers',lambda:run(rows[:k]+[json.dumps(x)+'\n']+rows[k+1:]))
rej('two records swapped',lambda:run(rows[:ints[5]]+[rows[ints[6]],rows[ints[5]]]+rows[ints[6]+1:]) if ints[6]==ints[5]+1 else run(rows[:ints[5]]+[rows[ints[6]]]+rows[ints[5]+1:]))
with patch.object(c,'ODD',c.ODD[:-1]): rej('one face map missing in branching',lambda:run(rows))
with patch.object(c,'strip',lambda p:False): rej('strip rule off',lambda:run(rows))
with patch.object(c,'TARGET',bounds.U*893//10000): rej('higher target 0.0893 with same tree',lambda:run(rows))
with patch.object(c,'example_code',lambda:('x',)): rej('example not recognised',lambda:run(rows))
ch=Path('changes.json').read_text(); prev=Path('previous.tsv').read_text(); tsv=Path('changes.tsv').read_text()
def with_file(p,new,f):
    old=Path(p).read_text(); Path(p).write_text(new)
    try: f()
    finally: Path(p).write_text(old)
d=json.loads(ch)
def alt(fn):
    e=json.loads(ch); fn(e); return json.dumps(e)
def a1(e): e[0]['angles'][0]+=10**10
def a2(e): e[0]['moves']=e[0]['moves'][:-1]
def a3(e): e[1]['pd'],e[0]['pd']=e[0]['pd'],e[1]['pd']
def a4(e): e[0]['signature']=e[3]['signature']
def a5(e):
    r=e[0]['pd'][0]; e[0]['pd'][0]=r[1:]+r[:1]
for n,f in [('angle moved',a1),('last move dropped',a2),('PD codes swapped',a3),('wrong signature',a4),('one crossing changed',a5)]: rej('changes.json: '+n,lambda:with_file('changes.json',alt(f),lambda:knots.check(False)))
rej('changes.tsv: 12a_220 upper 19 -> 18 exact',lambda:with_file('changes.tsv',tsv.replace('17\t18\t19\topen','17\t18\t18\tyes',1),lambda:knots.check(False)))
l=[x for x in prev.splitlines(True) if not x.startswith('9_41\t')]; rej('previous.tsv: row removed',lambda:with_file('previous.tsv',''.join(l),lambda:knots.check(False)))
ex=json.loads(Path('example.json').read_text()); ex['signature']=ex['signature'][:-1]+'n'; rej('example signature changed',lambda:with_file('example.json',json.dumps(ex),witness.check))
