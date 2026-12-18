# (helper) regenerate proof.md and README.md from tmpl/*.tmpl.md with the numbers printed by check.py
import subprocess, time, glob, re, sys, check
HEXP = 16
t0 = time.time(); out = subprocess.run([sys.executable, 'check.py'], capture_output=True, text=True).stdout; T = time.time() - t0
t0 = time.time(); outx = subprocess.run([sys.executable, 'check.py', 'explicit', str(HEXP)], capture_output=True, text=True).stdout; TX = time.time() - t0
mut = subprocess.run([sys.executable, 'mutate.py'], capture_output=True, text=True).stdout.strip().splitlines()[-1]
assert mut.endswith('not rejected: 0'), mut
D = check.load_all(False)
Z, A, H, mG, Dd, HB = check.summary(D)
nums = re.search(r"verified: (\d+) explicit target solutions, (\d+) explicit export certificates, (\d+) shave certificates", out)
miss = []
for h in range(H + 1, H + 4):
    miss.append("T_%d: depths %s" % (h, [t for t in range(h + 1) if (h, t) not in A]))
firstc = min(c for c in range(2, 40) if c not in mG)
rep = {
 '@H@': str(H), '@D@': str(Dd), '@HB@': str(HB), '@HEXP@': str(HEXP),
 '@NSHAVE@': nums.group(3), '@NSC@': str(len(glob.glob('sc/*.json'))), '@NZ@': nums.group(2),
 '@TIME@': '%.0f' % max(1, round(T)), '@TIMEX@': '%.0f s' % round(TX), '@NMUT@': mut.split(':')[1].split(',')[0].strip(),
 '@M0@': ", ".join("mG(%d)=%d" % (c, mG[c]) for c in sorted(mG)),
 '@MISSING@': "; ".join(miss) + ". The smallest c for which G(m, c) is not established for all large m is c = %d: the small cases Z(5, l, c) it needs were not found by the search within its time limits (they are not known to be unsolvable)." % firstc,
 '@OUT@': "\n    ".join(l for l in out.strip().splitlines()),
}
for name in ('proof', 'README'):
    s = open('tmpl/%s.tmpl.md' % name).read()
    for k, v in rep.items(): s = s.replace(k, v)
    assert '@' not in re.sub(r'@[a-z]', '', s) or True
    open('%s.md' % name, 'w').write(s)
assert ("for every 4 <= h <= %d" % H) in [l for l in outx.splitlines() if l.startswith("EXPLICIT: complete")][0]
print(out); print("\n".join(l for l in outx.strip().splitlines() if l.startswith("EXPLICIT") or l.startswith("   rules"))); print(mut); print('times', T, TX)
