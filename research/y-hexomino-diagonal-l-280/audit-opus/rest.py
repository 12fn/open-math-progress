tips={2:1,4:1,6:4,8:1,10:11,12:4,14:16,18:19,20:11}
rest=[];nt=0
for l in open('candidates.txt'):
    w,W,n=map(int,l.split())
    if w in tips and W-w>=tips[w]+4: nt+=1; continue
    rest.append((n,w,W))
print("tip-covered",nt,"rest",len(rest))
rest.sort(reverse=True)
open('rest.jobs','w').write("".join(f"board {w} {W} 120\n" for n,w,W in rest))
print(rest[:15])
