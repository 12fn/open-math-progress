# Two pictures are the same if the text between the numbers is equal and every number agrees to 0.2 (coordinates have one decimal).
import re,sys
if sys.flags.optimize: raise SystemExit('refuse -O')
num=re.compile(r'-?\d+\.\d+|-?\d+');a,b=[open(f).read() for f in sys.argv[1:3]];x,y=num.findall(a),num.findall(b)
assert num.sub('#',a)==num.sub('#',b) and len(x)==len(y)>100 and all(abs(float(u)-float(v))<=.2 for u,v in zip(x,y)),'the picture differs'
print('picture equal up to rounding')
