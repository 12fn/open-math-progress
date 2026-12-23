import types,test_second_check as T
S=T.SRC
def mk(rep):
    s=S
    for a,b in rep:
        assert s.count(a)==1,(a,s.count(a)); s=s.replace(a,b)
    M=types.ModuleType('alt'); exec(compile(s,'alt','exec'),M.__dict__); return M
# planted losses of rigour
for name,rep in dict(
  no_remainder=[("a=R[i][P+1]","a=arb(0)")],
  no_picard=[("if all(B[i].contains(N[i]) for i in range(n)): break","break")],
  drop_error_ball=[("e=[m[i]-c[i] for i in (0,1)]","e=[arb(0),arb(0)]")],
  half_width=[("W=arb(0,w)","W=arb(0,w/2)")],
  picard_time=[("H=arb(h/2,h/2)","H=arb(h/2,h/4)")]).items():
    try: r='noticed' if not T.agrees(mk(rep)) else 'NOT NOTICED'
    except ValueError as x: r='noticed (stops: %s)'%x
    print('plant',name,r,flush=True)
# is the centre c always inside the box b on which the Jacobian is taken?
G=("J=flow(q,b,","CNT[0]+=1; CNT[1]+= not all(b[i].contains(c[i]) for i in (0,1))\n        J=flow(q,b,")
import flint
M=mk([G]); M.CNT=[0,0]
for k in M.CASES:
    q=M.setup(M.CASES[k]); M.CNT[:]=[0,0]; M.cell(q,q['pt'],q['pt'],(0,0),0); a=tuple(M.CNT)
    M.CNT[:]=[0,0]
    for ed in range(3):
        for i in range(0,48,5): M.edge_cell(q,ed,i/16,1/16)
    print(k,'steps, centre outside box: point',a,'edges',tuple(M.CNT),flush=True)
