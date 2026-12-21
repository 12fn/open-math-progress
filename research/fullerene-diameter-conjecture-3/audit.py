"""Check transcription of the two data tables against verified certificates."""
import re
from pathlib import Path
from check import require, load, verify

def table(path):
    values={}
    for row in Path(path).read_text(encoding='utf-8').splitlines():
        m=re.fullmatch(r'\| (\d+) \| (\d+)(?:(?:–| through )(\d+))? \| ([\d, ]+) \|',row)
        if not m:
            continue
        i,j,last,text=m.groups()
        lo,hi=int(j),int(last or j)
        nums=[int(v) for v in text.split(',')]
        require(hi-lo+1==len(nums),'row length')
        for k,v in enumerate(nums,lo):
            require((int(i),k) not in values,'duplicate entry')
            values[int(i),k]=v
    return values

def audit():
    full=table('proof.md')
    gaps=table('CONJECTURES.md')
    sample={(i,j) for i in range(1,6) for j in range(i,max(8,3*i+1)+1)}
    sample.add((2,10))
    require(set(full)==set(gaps)==sample and len(sample)==46,'coverage')
    for i,j in sorted(sample):
        d=verify(load(i,j),i,j)
        h=max(6*i+4*j,2*i+6*j)-1+int(j==2*i)
        require(full[i,j]==d and gaps[i,j]==d-h,f'transcription at {(i,j)}')
    print('All 46 diameters and 46 differences agree with the checked certificates.')

if __name__=='__main__':
    audit()
