"""Run from the directory containing check and companion.cert."""
import pathlib, subprocess, tempfile

source = pathlib.Path("companion.cert").read_bytes()
def reject(data, expected):
    if data == source: raise ValueError("no mutation")
    with tempfile.NamedTemporaryFile(dir=".") as f:
        f.write(data)
        f.flush()
        p = subprocess.run(["./check", f.name], capture_output=True, text=True)
        if p.returncode != 1 or not p.stderr.startswith("REJECT " + expected):
            raise RuntimeError((p.returncode, p.stderr))
        print(p.stderr.strip())

# Still normalized, valid alphabet, but the first successor will be missing.
reject(source.replace(b"010101010000000000000000 ", b"510101010000000000000000 ",1),
       "not closed")
# Raise a potential on the first outgoing edge, preserving valid syntax.
reject(source.replace(b"010101010000000000000000 0 0 0 0",
                      b"010101010000000000000000 0 0 0 2",1),"edge inequality")
# Lower H for a noninitial state, also exercising the closed-form check.
reject(source.replace(b"000000000000000011111111 7 1 3 1",
                      b"000000000000000011111111 7 1 3 0",1),"slot formula")
print("PASS mutation tests")
