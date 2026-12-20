"""Negative controls for the independent long proof, plus final scan checks."""
from inventory import counts
from pathlib import Path
import subprocess,sys

def controls():
    groups=iter(Path('rank_inputs').read_text().splitlines())
    tested=[]
    for row in groups:
        e,Q,mu,A,B,k=map(int,row.split())
        group=[next(groups) for i in range(k)]
        if Q!=1 or mu:continue
        data=[f'{e} {Q} {mu} 0 0 {k}',*group]
        s=subprocess.run(['./long'],text=True,input='\n'.join(data)+'\n',capture_output=True)
        assert s.returncode==1 and f'survivor {e} 1 0 ' in s.stderr
        print('Deletion exposed',s.stderr.splitlines()[-1])
        tested.append(e)
    assert tested==[11,12]

def scan():
    found=[]
    for log in sorted(Path.cwd().glob('scan*.log')):
        for row in log.read_text().splitlines():
            k,n,s=map(int,row.split())
            found.append((k,(n,s)))
    assert sorted(found)==sorted(counts().items())
    print('All independent coverage counts agree')
if __name__=='__main__':
    if 'scan' in sys.argv:scan()
    else:controls()
