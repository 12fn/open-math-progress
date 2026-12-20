"""Build the finite vector files used for extending a seed."""
from pathlib import Path

def save(name, m):
    Path('cert/'+name).write_text(''.join(''.join('01'[v<0] for v in row)+'\n' for row in m))

# 14 length-24 vectors found by split.cpp
words = (8834405,14369225,6412165,7135545,12419239,9009955,3098195,5822551,
         761017,3255627,12954321,11186765,11564273,1863309)
save('split24', [[1-2*(x>>j&1) for j in range(24)] for x in words])

save('H16', [[(-1)**((i&j).bit_count()) for i in range(16)] for j in range(16)])
for q in (19,23,13):
    residues = {i**2%q for i in range(1,q)}
    def entry(i,j):
        if i==j: return 0
        if min(i,j)==0: return 1 if q==13 or i==0 else -1
        return 1 if (i-j)%q in residues else -1
    if q==13:
        def h(i,j):
            c = entry(i%14,j%14)
            if i//14==j//14: return (c or 1)*(-1)**(i//14)
            return c or -1
        save('H28', [[h(i,j) for j in range(28)] for i in range(28)])
    else:
        save('H'+str(q+1), [[entry(i,j) or 1 for j in range(q+1)] for i in range(q+1)])
