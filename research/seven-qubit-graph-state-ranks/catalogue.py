"""Optional live audit. Independent of the parser used for graphs.txt."""
from urllib.request import urlopen
from pathlib import Path
import re
local={}
for line in Path('graphs.txt').read_text().splitlines():
    n,i,label,*tokens=line.split()
    local[int(i)]=(int(n),label,{int(t) for t in tokens})
fresh={}
for n,labels in [(7,{'3<4'}),(9,{'4<5','4<6'})]:
    url='https://www.codetables.de/larsed/entanglement/entanglement'+str(n)
    with urlopen(url,timeout=30) as response:
        for row in response:
            fields=row.decode().strip().split('\t')
            if len(fields)<6 or fields[5] not in labels:continue
            if int(fields[2])!=n:raise ValueError("size")
            edges=set()
            for block in [fields[n//2+7]]:
                for pair in re.findall(r'\b[0-9]-[0-9]\b',block):
                    a,b=sorted(map(int,pair.split('-')))
                    edges.add(10*a+b)
            fresh[int(fields[0])]=(n,fields[5],edges)
if fresh!=local:raise ValueError("catalogue changed or different data")
print("Live edge and ID comparison passed for",len(local),"inputs")
