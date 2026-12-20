"""Deliberately corrupt valid witnesses in memory. Optionally run a negative Lean test."""
from pathlib import Path
import subprocess
import sys
import check
import check_lower
import verify_batch

def rejects(fn, reason):
    try:fn()
    except ValueError as e:
        if reason not in str(e):raise
        return
    raise RuntimeError('checker accepted corruption: '+reason)

def main():
    for k,suffix in [(19,''),(586,''),(3718,''),(586,'-single'),(3718,'-single')]:
        def verify_one(txt):return check.check(k,txt,bool(suffix))
        src=Path(f'certificates/{k}{suffix}.txt').read_text()
        verify_one(src)
        lines=src.splitlines()
        for i,row in enumerate(lines):
            a,w=row.split()
            bad=lines.copy()
            bad[i]=f'{-int(a)} {w}'
            rejects(lambda:verify_one('\n'.join(bad)), 'expected')
        rejects(lambda:verify_one('\n'.join(lines[1:])), 'wrong count')
        print(f'{k}{suffix}', 'rejected every single coefficient negation and a deletion')
    src=Path('certificates/lower586.txt').read_text()
    check_lower.verify(src)
    rejects(lambda:check_lower.verify(src.replace('-1',' 1',1)),'wrong eigenvalue')
    lines=src.splitlines()
    lines[-1]=lines[0]
    rejects(lambda:check_lower.verify('\n'.join(lines)),'no conflict')
    print('Lower checker rejected reversed eigenvalue and repeated operator')
    data=verify_batch.inputs()
    rejects(lambda:check.check_rule(6,[],12,('0','1','24','015')),'bad induced graph')
    verify_batch.prior_cycles(data)
    broken=data.copy()
    broken[40]=data[8]
    rejects(lambda:verify_batch.prior_cycles(broken),'cycle mismatch')
    print('Rejected invalid independent-set and ring data')
    lines=Path('certificates/batch.txt').read_text().splitlines()
    for s in lines:
        verify_batch.verify(s,data)
        t=s.split()
        a,b,v=t[3].split(',')
        t[3]=f'{-int(a)},{-int(b)},{v}'
        rejects(lambda:verify_batch.verify(' '.join(t),data),'amplitude mismatch')
        t=s.split()
        t[1]='00'
        rejects(lambda:verify_batch.verify(' '.join(t),data),'cut size')
    print('Batch rejected coefficient and cut mutations for each of',len(lines),'certificates')
    if '--lean' in sys.argv:
        lean=Path('lean/Rows.lean').read_text().split('def graph586')[0]
        for src,good in [(lean,True),(lean.replace('wt (1)','wt (-1)',1),False)]:
            result=subprocess.run(['lean/run.sh','--stdin'],input=src,text=True,
                                  capture_output=True,timeout=180)
            msg=result.stdout+result.stderr
            if good and result.returncode!=0: raise RuntimeError(msg)
            if not good and (result.returncode==0 or 'decide' not in msg):
                raise RuntimeError('unexpected response to Lean mutation '+msg)
        print('Lean accepted class 19 and rejected its first coefficient negation')
if __name__=='__main__':main()
