"""My own corruptions of certificate.json, run through the author's check.py.  Also
corruptions of fiber_certificate.json against verify_fiber.py.  Needs a scratch dir argument."""
import json,subprocess,sys,copy,pathlib
here=pathlib.Path(__file__).resolve().parent; tmp=pathlib.Path(sys.argv[1])
O=json.loads((here.parent/"certificates"/"certificate.json").read_text())
def go(name,f,script,orig,want):
    d=copy.deepcopy(orig); f(d); q=tmp/"planted.json"; q.write_text(json.dumps(d))
    r=subprocess.run([sys.executable,"-B",str(script),str(q)],capture_output=True,text=True)
    ok=r.returncode==0 and "PASS" in r.stdout
    print(f"{'ok ' if ok==want else 'BAD'} {name}: {'accepted' if ok else 'rejected: '+(r.stderr.strip().splitlines() or r.stdout.strip().splitlines() or ['?'])[-1][:90]}")
def rel(d,i,k,v): d[1][i][k]=v
C=here.parent/"check.py"
T=[("negate a facet normal (harmless: N=-P, Q=-Q and -n lies in the same orbit)",lambda d:d[0].__setitem__(0,[-x for x in d[0][0]]),True),
("interior-of-ridge normal (sum of two normals)",lambda d:d[0].append([a+b for a,b in zip(d[0][7],d[0][8])]),False),
("generic vertex normal added",lambda d:d[0].append([1,7,-3,20,5,-11]),False),
("perturb one normal",lambda d:d[0][18].__setitem__(4,-2),False),
("drop the big orbit",lambda d:d[0].pop(18),False),
("drop a volume-0 orbit in the middle",lambda d:d[0].pop(9),False),
("float normal",lambda d:d[0][0].__setitem__(0,3.0),False),
("zero normal",lambda d:d[0].append([0]*6),False),
("double a normal (harmless)",lambda d:d[0].__setitem__(0,[2*x for x in d[0][0]]),True),
("reorder facets (harmless)",lambda d:d[0].reverse(),True),
("replace face by a two-term one",lambda d:d[1][4][0].__setitem__(0,[0,4]),False),
("wrong face, right shape",lambda d:d[1][3][0].__setitem__(2,[0,5,11]),False),
("duplicate a witness",lambda d:d[1].append(d[1][3]),False),
("swap witnesses' algebra",lambda d:(lambda a,b:(d[1].__setitem__(3,[a[0]]+b[1:]),d[1].__setitem__(4,[b[0]]+a[1:])))(d[1][3],d[1][4]),False),
("pretend no torsion: t=0,L=0 in row 1",lambda d:(rel(d,0,2,[0]*6),rel(d,0,3,[0]*4)),False),
("wrong base monomial",lambda d:d[1][2][1].__setitem__(1,[1,0,0,0,0,0]),False),
("swap base indices only",lambda d:d[1][2][4][0].__setitem__(0,1),False),
("k out of range",lambda d:d[1][0][4][3].__setitem__(1,3),False),
("negative k",lambda d:d[1][0][4][3].__setitem__(1,-1),False),
("residue 0",lambda d:d[1][3].__setitem__(-1,0),False),
("residue off by one",lambda d:d[1][3].__setitem__(-1,397321),False),
("three bases",lambda d:d[1][2][1].append([0]*6),False),
("boolean in place of integer",lambda d:d[1][0][4][1].__setitem__(1,False),False)]
for n,f,w in T: go(n,f,C,O,w)
F=json.loads((here.parent/"certificates"/"fiber_certificate.json").read_text()); V=here.parent/"verify_fiber.py"
for n,f in [("fiber: one coefficient of x",lambda d:d["x"][3].__setitem__(17,5)),("fiber: one target",lambda d:d["y"][1].__setitem__(0,9)),
            ("fiber: one coefficient of w",lambda d:d["w"].__setitem__(100,1)),("fiber: composite p",lambda d:d.__setitem__("p",1073741825))]: go(n,f,V,F,False)
