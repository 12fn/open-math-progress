"""Reproduce the optional survey, check the transcript and test a mutation."""
from pathlib import Path
import subprocess
import sys
import tempfile

base = Path(__file__).resolve().parent

def check(ok, msg):
    if not ok:
        sys.exit("FAILED "+msg)


with tempfile.TemporaryDirectory(dir=base) as tmp:
    folder = Path(tmp)
    cmd = [sys.executable,"-I","-B"]
    subprocess.run(cmd+[base/"archive.py","unpack",folder],check=True)
    run = cmd+[base/"verify.py",folder]
    result = subprocess.check_output(run)
    check(result==(base/"results.tsv").read_bytes(), "survey transcript")
    table = [list(map(int,line.split())) for line in result.splitlines()[1:]]
    leaf = [row for row in table if row[0]]
    check([r[1] for r in leaf]==[*range(121),150,180,200,240,300],"lengths")
    for _,length,L,U,l,u in leaf:
        check(L>0 and (u<0 if length<47 else l>0), "signs")
        check(l>U if length>=90 else u<L, "crossing")
    for a,b in zip(leaf,leaf[1:]):
        check(a[2]>b[3], "Bd order")
        check(a[5]<b[4] if b[1]<=103 else a[4]>b[5], "dB order")
    plain = table[len(leaf):]
    check([r[1] for r in plain]==list(range(121)), "control lengths")
    for _,length,L,U,l,u in plain:
        check(L>0 if length<=3 else U<0,"no leaf Bd")
        check(u<0 if length<=4 else l>0,"no leaf dB")
        check(U<leaf[length][2] and leaf[length][5]<l, "leaf effect")
    for a,b in zip(plain,plain[1:]):
        check(a[2]>b[3] if b[1]<=12 else a[3]<b[2], "control Bd order")
        check(a[5]<b[4] if b[1]<=15 else a[4]>b[5], "control dB order")
    print("PASS survey enclosures and comparisons")
    path = folder/"1_0"
    rows = [list(map(int,r.split())) for r in path.read_text().splitlines()]
    rows[1][2]+=1000
    rows[2][1]+=1000
    path.write_text("".join(" ".join(map(str,row))+"\n" for row in rows))
    bad = subprocess.run(run,capture_output=True)
    check(bad.returncode==1 and bad.stderr.startswith(b"REJECT drift 1_0 True True 2 1"),
          "mutation did not fail for the expected reason")
    print(bad.stderr.decode().strip())
