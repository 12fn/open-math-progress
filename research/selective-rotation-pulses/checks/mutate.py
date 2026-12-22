"""Test the command line verifier on valid and damaged data without overwriting files."""
import json
import os
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "certificate.json")) as f:
    original = json.load(f)

def run(c):
    return subprocess.run([sys.executable, "-B", os.path.join(here, "check.py"), "/dev/stdin"], input=json.dumps(c),
                          capture_output=True, text=True)

if run(original).returncode:
    sys.exit("uncorrupted certificate failed")
for name, change, reason in [
    ("wrong winding", {"resonant_winding": 0}, "word"),
    ("wrong last bang", {"signs": [1,-1,1,1]}, "word"),
    ("missed root", {"time": ["22.42632945250", "22.42632945252"]}, "pair scalar signs"),
    ("wrong pulse", {"negative": ["4.0331680421","4.0331680422"]}, "negative"),
    ("wrong constant", {"constant": ["31.4158829027","31.4158829028"]}, "constant"),
    ("wrong optimum", {"optimum": ["12.5785883045","12.5785883046"]}, "optimum"),
]:
    result = run(original | change)
    if result.returncode != 1 or result.stderr.strip() != "REJECT " + reason:
        sys.exit("unexpected response to " + name + " " + result.stderr)
    print("PASS. Rejected", name)
