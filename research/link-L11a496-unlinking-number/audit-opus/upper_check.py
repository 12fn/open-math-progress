# Independent check of u<=4 witness and a sanity search over 3-subsets of this diagram.
import json, itertools, warnings, re
import snappy
warnings.filterwarnings("ignore")
from spherogram import Link
from database_knotinfo import link_list
cert = json.load(open("../certificate.json"))
pd = [tuple(r) for r in cert["pd"]]
row = [r for r in link_list(proper_links=True) if r['name']=='L11a496{0,0}'][0]
tab = [tuple(int(x) for x in re.findall(r'-?\d+', t)) for t in re.findall(r'\{([^{}]*)\}', row['pd_notation_vector'])]
print("PD identical to knotinfo DB L11a496{0,0}:", tab == pd)

def comp_next(pd):
    # strand successor: under a->c ; over between b,d. Determine orientation by consecutive labels within components.
    pass
def sign(r, comps):
    a,b,c,d = r
    # over strand goes d->b if b is successor of d along its component
    succ = {}
    for comp in comps:
        for i,e in enumerate(comp): succ[e] = comp[(i+1)%len(comp)]
    if succ[d] == b: return +1
    if succ[b] == d: return -1
    raise ValueError
comps = cert["components"]
signs = [sign(r, comps) for r in pd]
print("my signs:", signs, "positive rows:", [i+1 for i,s in enumerate(signs) if s>0], "cert:", cert["positive"])
def switch(pd, rows):
    out = []
    for i,r in enumerate(pd):
        a,b,c,d = r
        if i+1 in rows:
            s = sign(r, comps)
            out.append((d,a,b,c) if s>0 else (b,c,d,a))
        else: out.append(r)
    return out
def is_unlink(p):
    L = Link([list(r) for r in p])
    for _ in range(30):
        L.simplify('global')
        if len(L.crossings)==0: break
    return len(L.crossings)==0, len(L.link_components)+L.unlinked_unknot_components, len(L.crossings)
L0 = Link([list(r) for r in pd])
print("orig crossing signs (spherogram)", sorted(c.sign for c in L0.crossings))
W = switch(pd, cert["switch"])
LW = Link([list(r) for r in W])
print("switched signs", [sign(r,comps) for r in W])
print("switch rows", cert["switch"], "-> unlink?", is_unlink(W))
# sanity: no 3-subset of crossings of this diagram unlinks (expected by theorem)
print('3 sanity');hits3 = [S for S in itertools.combinations(range(1,12),3) if is_unlink(switch(pd,S))[0]]
print("3-subsets giving unlink in this diagram:", hits3)
hits4 = [S for S in itertools.combinations(range(1,12),4) if is_unlink(switch(pd,S))[0]]
print("number of 4-subsets giving unlink:", len(hits4), hits4[:10])
# exterior check for witness: fundamental group free rank 3
E = LW.exterior(); G = E.fundamental_group()
print("witness exterior pi1:", G)
print("original exterior pi1 gens:", L0.exterior().fundamental_group().num_generators(), "volume", L0.exterior().volume())
