from gen import new,save,here
from bank_gen import pack
for file in ['wide/89_12_88_35','wide/90_12_87_35','bank/199_13_-1','bank/200_14_-1']:
 n='Primer'+file.split('/')[1].split('_')[0]
 o=new(n,'Inventory')
 o.append(pack(here/(file+'.gz'),n,True)[0])
 o.append('#print axioms '+n)
 save(n,o)
from pathlib import Path
for w in (61,62,73,74):
 path,=Path('local/wide').glob(f'{w}_12_*.gz')
 n='Primer'+str(w)
 o=new(n,'Inventory')
 o.append(pack(path,n,True)[0])
 o.append('#print axioms '+n)
 save(n,o)
