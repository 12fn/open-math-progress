"""Black-box tests for check.py. All temporary files stay next to the certificate."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

root = Path(__file__).resolve().parent
cert = root / "certificates" / "path.json"
raw = cert.read_text(encoding="utf-8")


def invoke(path):
    return subprocess.run([sys.executable, str(root / "check.py"), str(path)],
                          capture_output=True, text=True, check=False)


good = invoke(cert)
if good.returncode:
    sys.exit("Verifier failed on original: " + good.stderr)
print(good.stdout.strip())


def corrupt(label, mutation, expected):
    c = json.loads(raw)
    mutation(c)
    with TemporaryDirectory(dir=cert.parent) as d:
        corrupted = Path(d) / "bad.json"
        corrupted.write_text(json.dumps(c), encoding="utf-8")
        result = invoke(corrupted)
    if result.returncode != 1 or result.stderr.strip() != "REJECT " + expected:
        sys.exit(f"{label}: unexpected verifier response {result}")
    print(label, result.stderr.strip())


def spoil_forcing(c):
    # Add 0--3. The remaining triples are exactly the old ones avoiding this edge.
    # The pair 0,7 now has just one completion, 4. Keep the claimed f unchanged.
    c["edges"].insert(2, [0, 3])
    c["maximum_degree"] = 5
    c["maximum"] = [t for t in c["maximum"] if not {0, 3}.issubset(t)]


corrupt("invalid edge", lambda c: c["edges"].append([9, 9]), "bad vertex list in edges")
corrupt("missing edge", lambda c: c["edges"].pop(), "wrong alpha")
corrupt("lost maximum", lambda c: c["maximum"].pop(), "wrong family of maximum sets")
corrupt("false pair", lambda c: c.update(maximal_smaller=[[0, 7]]), "wrong smaller maximal sets")
corrupt("anti-core", lambda c: c.update(anti_core=[0]), "anti-core test failed")
corrupt("false f", lambda c: c.update(f=2), "forcing test failed")
corrupt("new adjacency and updated triples", spoil_forcing, "forcing test failed")
corrupt("false maximum degree", lambda c: c.update(maximum_degree=3), "maximum degree failed")

cert = root / "certificates" / "scout.json"
raw = cert.read_text(encoding="utf-8")
good = invoke(cert)
if good.returncode:
    sys.exit("Verifier failed on scout original: " + good.stderr)
print(good.stdout.strip())
corrupt("missing scout triple", lambda c: c["maximum"].pop(), "wrong family of maximum sets")
corrupt("false scout pair", lambda c: c.update(maximal_smaller=[[0, 7]]), "wrong smaller maximal sets")
