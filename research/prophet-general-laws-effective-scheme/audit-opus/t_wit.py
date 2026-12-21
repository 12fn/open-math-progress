from mydp import *
import glob
for f in sorted(glob.glob('sol_*eps*.out')+glob.glob('sol_*grid*.out')):
    L = open(f).read().splitlines()
    k = int(f.split('_')[1])
    up = F([l for l in L if l.startswith('lower')][0].split()[3])
    i = L.index('Chronological laws as value@probability')
    lst = [norm([(F(t.split('@')[0]), F(t.split('@')[1])) for t in l.split()]) for l in L[i+1:] if l.strip()]
    r = online(k, lst)[k]/prophet_state(k, lst)
    print(f, "k", k, "offers", len(lst), "max support", max(map(len, lst)), "my V/P", r, "claimed", up, "MATCH" if r == up else "MISMATCH")
