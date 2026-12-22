from fm import *
for n in ['L11a192{0}','L11n118{1}']:
 V=form(get(ds[n]));H=V+V.transpose()
 print(n,H,sep='\n')
 print((H.inv()*abs(H.det())).tolist()[0])
