"""Run each checker unmodified. Also demand specific failures on two corruptions."""
from pathlib import Path
from subprocess import run
import sys
from tempfile import TemporaryDirectory

def execute(checker,path,expected=None):
    r=run([sys.executable,checker,str(path)],capture_output=True,text=True)
    if expected is None:
        if r.returncode or "PASS (" not in r.stdout:
            raise RuntimeError(r.stdout+r.stderr)
        print(checker,"accepted original",flush=True)
    else:
        if r.returncode==0 or expected not in r.stderr.splitlines()[-1]:
            raise RuntimeError(r.stdout+r.stderr)
        print(checker,"rejected",path.name,"on",expected,flush=True)

def main():
    cert=Path("certificate.txt")
    data=cert.read_text().split()
    with TemporaryDirectory(dir=".") as directory:
        def change(name,index,amount):
            vals=data.copy()
            vals[index]=str(int(vals[index])+amount)
            path=Path(directory)/name
            path.write_text(" ".join(vals)+"\n")
            return path
        # An incorrect mixed variation, and a plausible looking interval
        # both of whose endpoints lie on the same side of the root.
        false_entry=change("bad_derivative.txt",24,100)
        false_bracket=change("bad_bracket.txt",1,-1)
        for checker,entry,end in [("check.py","transfer index 22","bracket"),
                                  ("verify.py","table entry 22","endpoint sign")]:
            execute(checker,cert)
            execute(checker,false_entry,entry)
            execute(checker,false_bracket,end)
if __name__=="__main__":
    main()
