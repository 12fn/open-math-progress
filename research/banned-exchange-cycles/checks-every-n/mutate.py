"""Sanity test: the checker must reject damaged certificates."""
import json, copy, io, contextlib, os, tempfile, check_tree4 as K
here = os.path.dirname(os.path.abspath(__file__)); N = json.load(open(os.path.join(here, 'tree4.json')))
def rejected(M):
    f = tempfile.NamedTemporaryFile('w', suffix='.json', delete=False); json.dump(M, f); f.close()
    try:
        with contextlib.redirect_stdout(io.StringIO()): K.main(f.name)
        return False
    except (AssertionError, KeyError, ValueError): return True
    finally: os.unlink(f.name)
bad = tot = 0
for i, x in enumerate(N):
    for j, s in enumerate(x['steps']):
        M = copy.deepcopy(N); del M[i]['steps'][j]; tot += 1; bad += not rejected(M)          # witness dropped
        for r in range(len(s.get('rules', []))):
            M = copy.deepcopy(N); del M[i]['steps'][j]['rules'][r]; tot += 1; bad += not rejected(M)   # rule dropped
            if len(s['rules'][r][1]) > 1:
                M = copy.deepcopy(N); M[i]['steps'][j]['rules'][r][1].pop(); tot += 1; bad += not rejected(M)  # alternative dropped
print("damaged certificates:", tot, "accepted by mistake:", bad)
raise SystemExit(bad != 0)
