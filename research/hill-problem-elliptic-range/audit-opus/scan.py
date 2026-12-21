import numpy as np, json
from multiprocessing import Pool
from hillks import monodromy5, tests
H = np.concatenate([np.linspace(0.05, 3.0, 2951)])
def work(h):
    F, M = monodromy5(h); t = tests(h, F, M); t['h'] = h; return t
if __name__ == '__main__':
    with Pool(4) as p: rows = p.map(work, H, chunksize=20)
    json.dump(rows, open('scan.json', 'w'))
    keys = [k for k in rows[0] if k not in ('h', 'a1', 'a0', 'off', 'minusdiff')]
    for k in keys:
        v = np.array([r[k] for r in rows])
        sc = np.where(np.sign(v[:-1]) != np.sign(v[1:]))[0]
        print(f"{k:14s} sign changes at h~", [round((H[i]+H[i+1])/2, 4) for i in sc][:20],
              f" min|v|={np.abs(v).min():.2e} at h={H[np.abs(v).argmin()]:.3f}")
    # elliptic arcs
    lam = []
    for r in rows:
        D = r['Delta']
        if D > 0:
            s = np.sqrt(D); lam.append(((r['a1']-s)/2, (r['a1']+s)/2))
        else: lam.append((np.nan, np.nan))
    lam = np.array(lam)
    for lab, col in (('sigma', 0), ('tau', 1)):
        ell = np.abs(lam[:, col]) < 1
        ch = np.where(ell[:-1] != ell[1:])[0]
        print(lab, 'elliptic at start', ell[0], 'changes at', [round(H[i], 4) for i in ch])
    np.save('lam.npy', np.column_stack([H, lam]))
    print('max offblock', max(r['off'] for r in rows), 'max minusdiff', max(r['minusdiff'] for r in rows))
