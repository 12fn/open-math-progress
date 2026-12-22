# apply  H <= 6(b1min-1)  to every KnotInfo hyperbolic knot with cusp data
import ast,re,collections
from database_knotinfo import link_list
rows=link_list()[1:]
def c(s):
    s=s.replace('{','(').replace('}',')'); a,b=s.strip('() ').split(','); return complex(float(a),float(b))
st=collections.Counter(); bad=[]; sharp=[]; new=[]; tot=0; skipped=0
for r in rows:
    try: l,m=c(r['longitude_translation']),c(r['meridian_translation']); g=int(r['three_genus'])
    except Exception: skipped+=1; continue
    H=abs((l.conjugate()*m).imag)/abs(m)
    A=float(r['maximum_cusp_volume'])*2/float(r['meridian_length'])
    if abs(H-A)>1e-3: print('field mismatch',r['name'],H,A)
    lb=2
    while H>6*(lb-1): lb+=1        # least b1 allowed for ANY spanning surface
    cc=r['crosscap_number']; 
    if not cc: st['no cc']+=1; continue
    v=ast.literal_eval(cc); tot+=1
    lo,hi=(v,v) if isinstance(v,int) else v
    b=min(hi,2*g)
    if H>6*(b-1)+1e-6 : bad.append((r['name'],cc,g,H))
    if isinstance(v,int):
        st['known',v,lb]+=1; sharp.append((H/(6*(b-1)),r['name'],v,g,round(H,4)))
    else:
        st['range',tuple(v),lb]+=1
        if lb>lo: new.append((r['name'],v,g,round(H,5),lb))
print('tested',tot,'skipped (no cusp data)',skipped); print('CONTRADICTIONS',bad)
for k in sorted(st,key=str): print(k,st[k])
sharp.sort(reverse=True); print(*sharp[:12],sep='\n')
print('improves KnotInfo range:',*new,sep='\n')
