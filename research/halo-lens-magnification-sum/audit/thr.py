from fast import *
for nm,n,k in (('NFW',3.,4.55),('sNFW',3.5,3.55),('Hern',4.,2.45)):
    L=Lens(n,k).setup(); m,M,q,av,e=L.spread(80)
    t=M-.01*av; f=brentq(lambda lq:L.I(10**lq*L.Y)-t,-5,-1); print(nm,k,'spread over y>q Y falls to 1%% of average at q=%.5f, i.e. area fraction %.2g'%(10**f,10**(2*f)))
