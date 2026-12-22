# Recount of the one row of crit.out with 62 instead of 63 points.
# Uses the referee's search from crit.py with other starts. The weights are the
# rounded ones printed in crit.out. Added while the page was written.
src = open('crit.py').read().split('\nfor q in (3,4,5,6):')[0]
exec(src)
w = np.array([1.153, 0.314, 0.871, 0.914, 1.097, 0.559])
for n in (3000, 6000):
    print('q 6 B 60 starts', 2*n, 'crit', *crit(w, 60., n), 'expect 63', flush=True)
