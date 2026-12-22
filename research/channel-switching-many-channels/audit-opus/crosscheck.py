"""Compare lattice optimum (Richardson in h) with the continuous evaluator, and test node-count sensitivity of small gaps."""
import re,numpy as np
import contin3 as C
d=[(.1,),(.05,),(.025,),(1/60,)]
g=[.6213004417,.6225019873,.6230986939,.6232963939]
A=np.vander([x[0] for x in d],4,increasing=True); print('lattice extrapolated a=.5 c=.125:',np.linalg.solve(A,g)[0])
for a,c in((.5,.125),(.9,.9**2*.97),(.05,.0025*.97),(.97,.97**2*.02)):
    for deg in(8,10,14):
        o=C.Ev.__init__.__defaults__; C.Ev.__init__.__defaults__=(deg,)+o[1:]
        s,gc=C.best(a,c,'cool'); go=C.optimal(a,c,s)[0]; print(a,round(c,6),'deg',deg,'cool %.12f opt %.12f gap %.3e'%(gc,go,go-gc),flush=True)
