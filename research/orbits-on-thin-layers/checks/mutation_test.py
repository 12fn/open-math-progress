#!/usr/bin/env python3
"""Corrupts certificates.json one entry at a time; the checker must reject every corrupted copy.
Work by Anthropic Claude."""
import json, subprocess, sys, tempfile, os
HERE = os.path.dirname(os.path.abspath(__file__))
base = json.load(open(os.path.join(HERE, "certificates.json")))
muts = [("tip","a","-1"),("tip","beta","2"),("tip","beta","0"),("tip","c","-1"),("tip","c","2"),
        ("tip","k","0"),("tip","k",base["tip"]["k"].replace("R**4/4","R**4/5")),("tip","R_max","10"),
        ("tip","sigma_times_pi_at_tip","2"),("tip","P_times_pi_at_tip","1/2"),
        ("disk","m","5"),("disk","m","8"),("disk","m","-1"),("disk","a","3"),("disk","r0","11"),
        ("disk","E2","1"),("disk","L2","135000/174"),
        ("taub","p","1/2"),("taub","p","-1/3"),("taub","two_pi_sigma","1/2"),("taub","eight_pi_P","1/3"),
        ("precession","k0","-1"),("precession","k0","9"),("precession","kappa0","-3"),
        ("precession","kappa1","0"),("precession","speed2","0")]
def run(c):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f: json.dump(c, f)
    r = subprocess.run([sys.executable, "-B", os.path.join(HERE, "check_certificates.py"), f.name], capture_output=True, text=True)
    os.unlink(f.name); return r
bad = 0
r = run(base); print("original:", "accepted" if r.returncode == 0 else "REJECTED"); bad += r.returncode != 0
for s, k, v in muts:
    c = json.loads(json.dumps(base)); c[s][k] = v; r = run(c)
    why = [l[5:] for l in r.stdout.splitlines() if l.startswith("FAIL")]
    print("%-10s %-22s -> %-20s %s" % (s, k, v[:20], "rejected: " + why[0][:90] if r.returncode else "ACCEPTED (bad)"))
    bad += r.returncode == 0
print("MUTATION TEST", "PASS" if not bad else "FAIL (%d)" % bad, "-", len(muts), "mutations"); sys.exit(bool(bad))
