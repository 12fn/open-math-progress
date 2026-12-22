# applies the proposed coverage-link fix in a sandbox copy
p='scan.py';s=open(p).read()
old=""" a,b=slabs[i]
 if i==0:a=Q(0)
 if i==4:b=Q(47,100)
 if i==5:a,b=Q(1057,1000),Q(1071,1000)
 x=scaled_x(i,box(a,b))"""
new=""" x=scaled_x(i,box(*limits(i)))"""
assert old in s
s=s.replace(old,new).replace("def intervals(i):","""def limits(i):
 a,b=slabs[i]
 if i==0:a=Q(0)
 if i==4:b=Q(47,100)
 if i==5:a,b=Q(1057,1000),Q(1071,1000)
 return a,b
def intervals(i):""");open(p,'w').write(s)
p='verify.py';s=open(p).read()
i=s.index(" assert 76070117");j=s.index(" for x,sgn")
s=s[:i]+""" r=[limits(i) for i in range(6)]
 assert r[0][0]==0 and all(r[i][1]==r[i+1][0] for i in range(4))
 # e^2=h^3/2, so h<h(e) is the same as h^3<2e^2
 def below(h,e):return h**3*e.denominator**2<2*e.numerator**2*10**24
 assert below(76070117,r[4][1])
 assert not below(130802935,r[5][0])
 assert below(131808047,r[5][1])
"""+s[j:]
open(p,'w').write(s)
