"""Normalize the target inputs from the graph-state catalogue, in memory."""
from urllib.request import urlopen
import re
def records(n):
    url = 'https://www.codetables.de/larsed/entanglement/entanglement'+str(n)
    for line in urlopen(url).read().decode().splitlines():
        cells=line.split()
        if '<' in cells[5] and int(cells[5].split('<')[0])==n//2:
            edges=sorted(a+b for a,b in re.findall('(\\d)-(\\d)',cells[-2]))
            yield ' '.join([str(n),cells[0],cells[5]]+edges)
if __name__=='__main__':
    for n in (7,9):
        for record in records(n): print(record)
