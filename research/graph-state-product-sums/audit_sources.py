"""Optional live input audit. Never writes the publisher's data."""
from urllib.request import urlopen
from pathlib import Path
from check import CASES

def demand(cond):
    if not cond: raise ValueError("catalogue mismatch")

def published():
    seen={}
    for size in range(5,11):
        url=f'https://www.codetables.de/larsed/entanglement/entanglement{size}'
        with urlopen(url,timeout=60) as stream:
            for row in stream:
                fields=row.decode('ascii').strip().split('\t')
                number=int(fields[0])
                if fields[5].isdigit(): continue
                demand(fields[2]==str(size) and len(fields[5])==3 and fields[5][1]=='<')
                # 6 header fields, floor(n/2)-1 rank indices, C-M, two-col, representative.
                graph=fields[7+size//2]
                demand(graph.startswith('(') and graph.endswith(')'))
                edges=[]
                for color in graph[1:-1].split(')('):
                    for pair in color.split(','):
                        i,j=map(int,pair.split('-'))
                        demand(0<=i<j<size)
                        edges.append(str(i)+str(j))
                demand(len(edges)==int(fields[3].split(',')[0][1:]))
                demand(number not in seen)
                seen[number]=(size,fields[5],sorted(edges))
    return seen

def compare(rows,seen):
    demand(len(rows)==len(seen)==932)
    ids=set()
    for row in rows:
        k,n,e,*edges=row.split()
        k=int(k)
        demand(k not in ids and seen[k]==(int(n),e,edges))
        ids.add(k)
    for k,(n,_,edges) in CASES.items():
        demand(seen[k]==(n,{19:'3<4',586:'4<6',3718:'5<7'}[k],
                         sorted(edges.replace(',',' ').split())))

if __name__=='__main__':
    seen=published()
    rows=Path('instances.txt').read_text().splitlines()
    compare(rows,seen)
    print('All 932 interval inputs and three check.py transcriptions match.')
    rows[0]=rows[0].replace('2<3','1<3')
    try:compare(rows,seen)
    except ValueError:print('Rejected altered interval.')
    else:raise RuntimeError('accepted corrupt source table')
