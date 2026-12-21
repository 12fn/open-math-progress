from fractions import Fraction
from subprocess import run

with open('digits.txt','w') as out:
    for m,k in [(4,1),(8,2),(16,5),(32,9),(64,19),(128,38)]:
        print(m,k,file=out)
        for yes in [True,False]:
            run(['./solve',str(m),str(k+int(not yes)),'1e-6' if yes else '0','1000','1','seed'],check=True)
            with open('seed') as f:
                values = [round(Fraction(s)*10**17) for s in f]
            if not yes:
                maximum=max(map(abs,values))
                values=[v*10**8//maximum for v in values]
            print(*values,file=out)
