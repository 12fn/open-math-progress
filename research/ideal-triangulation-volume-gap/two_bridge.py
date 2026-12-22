"""Which exact rows already follow from Ishikawa and Nemoto, Corollary 1.1?
Compares the Conway notation in KnotInfo with their two-bridge family."""
from check import *
def compare(text):
    p=Path(database_knotinfo.__file__).parent/'csv_data/knotinfo_data_complete.csv'
    with p.open(encoding='utf8') as f:
        conv={r['name']:r['conway_notation'].replace(' ','') for r in csv.DictReader(f,delimiter='|')}
    found=[]
    for r in csv.DictReader(text.splitlines(),delimiter='\t'):
        m=re.fullmatch(r'\[2(1*)2\]',conv[r['knot']])
        if m:
            u=2*(len(m[1])+2)-2
            require(r['exact']=='yes' and u==int(r['upper']),'Conway overlap')
            found.append((r['knot'],u))
    require(found==[('9_31',12),('10_45',14),('12a_499',18)],'comparison')
    return found
if __name__=='__main__':print(compare((ROOT/'exact.tsv').read_text()))
