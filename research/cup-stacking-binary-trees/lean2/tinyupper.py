from synth import *
def go(c,t):
 for m in range(7,12):
  if Path(f'../../grind3/bank/{c+m}_{m}_{t}.gz').exists():print('have',c,t,m);return
  signal.alarm(6)
  try:
   if zgen.build(c,t,m):
    print('found',c,t,m,flush=True);return
  except TimeoutError:pass
  finally:signal.alarm(0)
 print('miss',c,t,flush=True)
if __name__=='__main__':
 random.seed(2523)
 for c in range(16,22):
  for t in [0,2]:go(c,t)
 random.seed(4611)
 for L,m in [(15,10),(17,8),(18,9),(19,10)]:
  for t in (0,2):
   signal.alarm(10)
   try:print(L,m,t,zgen.build(L+1,t,m))
   except TimeoutError:print('timeout',L,m,t)
   finally:signal.alarm(0)
