from pathlib import Path
order=[]
for k,t,h,m,batch in [(2,2,11,64,3),(2,3,18,64,3),(3,2,15,64,3),(3,3,22,32,3)]:
 stem=f'Short{k}{t}'
 count=((k+3)**(t+1)+m-1)//m
 names=[]
 for i in range(0,count,batch):
  name=stem+'B'+str(i)
  names.append(name)
  order.append(name+'.lean')
  with open(name+'.lean','w') as g:
   print('import Small\nnamespace Rainbow\nset_option maxHeartbeats 0\nset_option maxRecDepth 200000',file=g)
   for j in range(i,min(count,i+batch)):
    print(f'theorem {stem}test{j} : smallCheck {k} {t} {h} {m} {j*m} := by decide +kernel',file=g)
   print('end Rainbow',file=g)
 with open(stem+'.lean','w') as g:
  for n in names:print('import '+n,file=g)
  print('namespace Rainbow\nset_option maxHeartbeats 0',file=g)
  print(f'theorem short{k}{t} {{w : ℕ}} (g : Grid {k} (6*{t}) {t} w) : f{k} {t} ≤ w := by',file=g)
  print(f'  apply small_sound (m := {m}) (h := {h}) (by decide) (by decide) _ g\n  intro z; fin_cases z',file=g)
  for j in range(count):print(f'  · exact {stem}test{j}',file=g)
  print('end Rainbow',file=g)
 order.append(stem+'.lean')
Path('shortOrder').write_text('\n'.join(order)+'\n')
