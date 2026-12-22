from pathlib import Path
for tag in ['D31','C31']:
    w=[list(map(int,l.split())) for l in Path('cert/'+tag+'.txt').read_text().splitlines()]
    assert all(w[i][a]==(w[i//31*31][(a-i%31)%31 if a<31 else a]+i%31)%31 for i in range(155) for a in range(154))
    Path('lean/'+tag+'Data.lean').write_text(f'''import LiftData
open Lift
namespace {tag}
def L : List Nat := {[sum(x*32**i for i,x in enumerate(row)) for row in w[::31]]}
set_option maxHeartbeats 0
set_option maxRecDepth 10000
''' + ''.join(f'theorem row{j} : trial L {j} = true := by decide +kernel\n' for j in range(5)) + 'end '+tag+'\n')
    Path('lean/'+tag+'.lean').write_text(f'''import Lift
import {tag}Data
open Lift
namespace {tag}
''' + '''
theorem optimal31 : IsGreatest {m | hasSize 31 154 4 m} 155 := by
  refine ⟨lift L ?_, ?_⟩
  · simp [testAll,row0,row1,row2,row3,row4]
  · intro m hm
    obtain ⟨C,h,_⟩ := hm
    exact upperFive (q:=31) (by decide) C h
#print axioms optimal31
''' + 'end '+tag+'\n')
