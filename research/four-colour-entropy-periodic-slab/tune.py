"""Small exploratory grid, no certificate checks."""
from subprocess import check_output, STDOUT
def test(i,j,k):
    def rho(w):
        a=check_output(['./search','F'+str(w),'-18',str(i),str(j),str(k)],stderr=STDOUT)
        line=a.splitlines()[-1].split()
        return (float(line[1])+float(line[2]))/2
    b=(rho(7)/rho(5))**(1/6)
    print(i,j,k,b,flush=True)
for i in (1,2,3,5,8,12):
    for j in (0,1,2):
        test(i,j,1)
