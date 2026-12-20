"""Run from grind3 with python3 -B test.py. All scratch files stay here."""
from pathlib import Path
import os, subprocess, tempfile
from crt import possible, load

def verify(binary, chain, ten):
    q,B=688650664411,2**37
    if not 50105*B<=10000*q<=50106*B or len(chain.read_text().splitlines())!=1:
        raise ValueError('chain band or input count')
    result=subprocess.run([binary,chain,ten],capture_output=True,text=True)
    if result.returncode:
        raise ValueError(result.stderr.strip())
    groups=load(result.stdout)
    if set(groups)!={0,1825,1103,1343,227,867} or groups.pop(0)!=[set()]:
        raise ValueError('group mismatch')
    for M,rows in groups.items():
        t=possible(rows)
        if t is not None:
            raise ValueError(f'compatible at {M}, t={t}')
    return sum(map(len,groups.values()))

def reject(binary,c,t,reason):
    try:
        verify(binary,c,t)
    except ValueError as err:
        if reason not in str(err):raise
        print("Rejected mutation",err)
    else:
        raise RuntimeError("mutation accepted")

def main():
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as name:
        work=Path(name)
        binary=work/'check'
        subprocess.run(['g++','-O3','-std=c++20','check.cpp','-o',binary],
                       check=True,env=dict(os.environ,TMPDIR=name))
        chain=Path('chain.txt')
        ten=Path('ten.txt')
        print("Verified uniform chain and",verify(binary,chain,ten),"valuation-ten rows")
        f=work/'mutant'
        f.write_text(chain.read_text().replace('8265','8428'))
        reject(binary,f,ten,'chain collision')
        f.write_text(''.join(row for row in ten.read_text().splitlines(True)
                             if not row.startswith('1103 109 ')))
        reject(binary,chain,f,'compatible at 1103')
if __name__=='__main__':main()
