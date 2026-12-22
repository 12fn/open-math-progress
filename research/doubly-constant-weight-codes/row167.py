"""First length 167, which the paper's list omits: build all 84 codes and check them."""
from family import family
from check import check
total=0
for s in range(167,334,2):
    total+=check(167,s,(' '.join(map(str,w)) for w in family(167,s)))
print(f'v=167  84 codes  {total} words')
