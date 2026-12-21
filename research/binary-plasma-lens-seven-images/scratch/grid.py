import numpy as np
s=np.linspace(1e-4,.1,300)[:,None]
w=np.linspace(3.9,4,400)[None,:]
j=1-s
b=.46-.50*(w-3.9)
c=5.10525+.0525*(.1-s)+.87*(w-3.9)
for i,v in enumerate([0,s*(2-4*s)/(1-4*s),.5,1.2,2.3,3.5,4.15,6]):
 r=v+2*w
 a=(v-1)*r*r+4*j*(v+w)**2-(b*b+c*c)*v**2
 m=4*j*v*(c*c*v*v+r*r+w*w*r)
 y=r*r+c*c*v**2
 p=(m*m-(4*j+v)*m*a*r+4*j*y*a*a)*(-1)**i
 if i==1:p=p/s**4
 ix,iy=np.unravel_index(p.argmin(),p.shape)
 print(i,p.min(),s[ix,0],w[0,iy])
