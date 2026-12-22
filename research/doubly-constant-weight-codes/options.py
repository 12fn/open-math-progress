def options(v,s):
 for g in reversed(range(2,v//4+1)):
  for a in range(4,v//g+1,4):
   w=v-a*g
   if w>v//2: continue
   for k in range(a,2*a+1,2):
    t=s-k*g
    if t<1 or (w>1 and not(w<=t<=2*w-1 or w==3 and t==1)) or (w,t)==(5,7):continue
    if t>(a-1)*g or a//2>k:continue
    if a*t+k*(w-1)>k*a*g:continue
    if g%2==0 and s*(v-1)//4-t*(w-1)//4>(v*(v-1)-w*(w-1)-g*a)//2:continue
    yield g,w,t
if __name__=='__main__':
 for v in [23,27,31,33,35,39,45,47,53,55,57,59,61,63,65,67,165,175,191]:
  print(v,[next(options(v,s),(1,))[0] for s in range(v,2*v,2)])
