"""Consistency checks on the tables and references in AUDIT.md."""
from pathlib import Path
from ast import literal_eval
import re
from algebra import read_table, insist

folder=Path(__file__).resolve().parent
s=(folder/'AUDIT.md').read_text()
for link in re.findall(r'\]\(([^)]+)\)',s):
    insist(link.startswith("https://") or (folder/link).is_file(),link)
report=[line.split('|')[1:-1] for line in s.splitlines() if re.match(r'^\| \d \| \(',line)]
insist(len(report)==9,'certificate table')
for data,(idx,row,v,w) in zip(report,read_table()):
    r,t,k,o,e,c,m,b,j,l,y,d,a,q=row
    actual=[u.strip().replace('−','-') for u in data]
    expected=[str(idx),f'({r},{t},{k})',f'({m},{b})',f'({j},{l})',
              f'({-r*k},{(t-r)*k})',f'({y},{d})',f'${a}+{q}Z$' if q else '$1$',
              f'({v},{w})',str(2*v+w+5*(q!=0)),str(c),f'{o},{e}']
    insist(actual==expected,actual,expected)
num=[line.split('|')[1:-1] for line in s.splitlines() if '→' in line]
insist(len(num)==9,'numerical table')
for data,raw in zip(num,(folder/'summary.log').read_text().splitlines()[1:10]):
    key,a,b,c,d,nz=raw.split(' | ')
    insist(literal_eval(data[0].strip())==literal_eval(key),key)
    insist(list(map(int,data[1].replace(',','').split('→')))==[int(a),int(b)],key,b)
    insist(list(map(int,data[2].replace(',','').split('→')))==[int(c),int(d)],key,d)
    insist(list(literal_eval(data[3].strip()))==literal_eval(nz),key,nz)
insist(all(line.count('$')%2==0 for line in s.split(chr(96)*3)[0].splitlines()),'math delimiting')
print('All local links, certificate table, numerical table and paired math delimiters checked.')
