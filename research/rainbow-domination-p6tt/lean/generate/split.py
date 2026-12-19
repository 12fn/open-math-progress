# Limit kernel memory per Lean invocation.
from pathlib import Path
with open('order','w') as order:
 for file in sorted(Path().glob('Anchor??.lean')):
  name=file.stem
  s=file.read_text()
  start=s.index('theorem test0Guard')
  end=s.index('noncomputable def chart')
  head=s[:start]
  block=head[:head.index('def x0')]
  Path(name+'Data.lean').write_text(head+f'end {name}\nend Rainbow\n')
  print(name+'Data.lean', file=order)
  parts=[]
  cap=4 if name[6]=='2' else 3
  M=8 if name[6]=='2' else 10
  for j in range(0,M,cap):
   n=name+'Part'+str(j)
   i=s.index('theorem test'+str(j)+'Guard')
   l=s.index('theorem test'+str(j+cap)+'Guard') if j+cap<M else end
   Path(n+'.lean').write_text('import '+name+'Data\n'+block[block.index('namespace Rainbow'):]+s[i:l]+f'end {name}\nend Rainbow\n')
   parts.append(n);print(n+'.lean',file=order)
  file.write_text(''.join('import '+n+'\n' for n in parts)+block[block.index('namespace Rainbow'):]+s[end:])
  print(file.name,file=order)
  if name in ['Anchor21','Anchor37']:print('Large'+name[6]+'.lean',file=order)
