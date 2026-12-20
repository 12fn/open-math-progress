from fractions import Fraction as F
import math
z=F(41,50); V=2*z+z*z/(1-z); print("V",V, V==F(2419,450))
# group normalisation: sum_r 2^r z^(r+2) V^-(r+1)/(1-z) = z^2/((1-z)(V-2z))
print("group sum =",z*z/((1-z)*(V-2*z)))
print("log2 V*1000",1000*math.log2(V),"log2(50/41)*1000",1000*math.log2(50/41))
# min{|b-D|,2.427b+.287D}<=1.826b+.413D for all D/b
bad=[x/1000 for x in range(0,100000) if min(abs(1-x/1000),2.427+.287*x/1000)>1.826+.413*x/1000+1e-12]
print("min-bound violations",bad[:5])
print("coarse",1000*math.log2(1.23),1000*math.log2(10000/2829), F(23,100)*F(123,100))
print("exponent",0.413+0.886*0.311)
# 20.3 constants
z=F(4,5); V=2*z+z*z/(1-z); G=2+z/(1-z); print("V20",V,"G",G,"G/(V-2)",G/(V-2))
print("630/(768/125-1)",630/(F(768,125)-1))
print("(5/4)^(27/5)*(768/125) vs 2^(22/5)",(1.25**5.4)*768/125,2**4.4)
print("124*(5/4)^-31",124*1.25**-31)
for e in range(12,200):
    R=e-2+2*math.ceil(math.log2(e))+30
    assert R-e>=36 and R<=4*e and 2**(R-e)>=2**28*e*e
    assert 6*R*R*2**(e+9-R)<1/8
    assert 12288*((36*R+64)*2**(e-R)+28*(R+1)*2**(-R))<1/4
    P=math.ceil(22*R/5); Ks=math.ceil(32*R/5)
    assert Ks>=2*R+P
    lhs=math.log2(124)+(e+P+5)*math.log2(1.25)+R*math.log2(768/125); assert lhs<P-2,(e,lhs,P)
print("theorem 20 constants ok for e in 12..199")
