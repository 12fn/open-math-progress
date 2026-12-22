from more import *
def overview():
 a=json.load(open('best.json'));b=json.load(open('low2.json'))
 print(len(a),len(b))
 for name in ds:
  d,V,H,D,r,n,k=inv(name)
  if name in a or name in b:continue
  print(name,'target',d['topological_four_genus'],d['smooth_four_genus'],d['conway_polynomial'],d['linking_matrix'],D,d['signature'],k)
  print(V)
if __name__=='__main__':overview()
