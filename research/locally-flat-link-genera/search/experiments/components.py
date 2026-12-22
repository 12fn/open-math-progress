from smooth import *
for n in ['L10a69{1}','L10a79{0}','L11a192{0}','L11n118{1}']:
 L=get(ds[n]);print(n,L.brief())
 for c in L.components():
  a=[]
  i=c
  while True:
   a.append(i.crossing().index())
   i=i.next()
   if i==c:break
  print([(j,L.crossing(j).sign()) for j in a if a.count(j)==2])
 print('g',ds[n]['gauss_notation'])
