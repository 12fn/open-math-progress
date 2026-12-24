"""Load islpy only if its files have the stored SHA-256 hashes (islpy 2026.2.2, CPython 3.12, Linux x86-64).
The directory that contains the package can be given in the environment variable ISLPY_DIR."""
import hashlib
import importlib.util
import os
import sys


def need(ok, what):
    if not ok:
        sys.exit("FAILED: " + str(what))


if os.environ.get("ISLPY_DIR"):
    sys.path.insert(0, os.environ["ISLPY_DIR"])
spec = importlib.util.find_spec("islpy")
need(spec is not None, "islpy not found. Install islpy==2026.2.2 or set ISLPY_DIR")
root = os.path.dirname(os.path.dirname(os.path.abspath(spec.origin)))
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, "islpy-2026.2.2.sha256")) as f:
    for line in f:
        digest, name = line.split()
        need(os.path.exists(os.path.join(root, name)), name + " is missing: another version or platform of islpy")
        with open(os.path.join(root, name), "rb") as g:
            need(hashlib.sha256(g.read()).hexdigest() == digest, "hash of " + name)
import islpy as isl  # noqa: E402
