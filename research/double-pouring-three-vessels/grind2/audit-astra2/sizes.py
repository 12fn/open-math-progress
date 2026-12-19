"""Inspect actual batch sizes after the Python prefilters, before C++."""
import sys
sys.path.insert(0,'..')
from check_powers import long_tests
fields='T J H TJH m2 max2m2Q term z bias offset_per_digit'.split()
maxima=[(0,()) for _ in fields]
count=0
for c in (7,13,27):
    for mu in range(4):
        for j in range(21):
            J=1<<j
            for T,H,m,P,z,bias,_,_,ranks,t in long_tests(10,c,mu,j):
                off=max(abs(d[1]) for R in ranks for d in R)
                k,l=T.bit_length()-1,H.bit_length()-1
                q=(c,mu,k,j,l)
                data=(T,J,H,T*J*H,m,2*m*1279,abs(t),abs(z),abs(bias),off)
                maxima=[max(pair,(x,q)) for pair,x in zip(maxima,data)]
                count+=1
print('Records',count)
for field,(x,key) in zip(fields,maxima):
    print(field,x,'bits',x.bit_length(),'at C,mu,k,j,l',key)

assert count==33035 and maxima[3][0]==2**48 and maxima[6][0]<2**50
assert maxima[-1][0]<2**35
