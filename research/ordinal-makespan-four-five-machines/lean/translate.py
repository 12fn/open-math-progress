"""Translate the concrete offline packings to Lean theorem applications."""
from pathlib import Path
import json

def test(tag,row,j):
    limit,*blocks=row
    cum=[0]*m
    cumulative=[]
    weights=[]
    for r,(size,counts) in enumerate(blocks):
        cum=[x+y for x,y in zip(cum,counts)]
        cumulative.append(cum)
        weights.append(size-(blocks[r+1][0] if r+1<len(blocks) else 0))
    while len(weights)<4:
        cumulative.append(cum)
        weights.append(0)
    args=' '.join(map(str,[*map(sum,cumulative),*weights,limit]))
    vectors=' '.join('!'+str(v).replace(' ','') for v in cumulative)
    name=tag if j is None else tag+'_'+str(j)
    vec='' if j is None else f' (e {j})'
    print(f'''  have {name} := test ok small (by decide) (by decide) {args}
    {vectors}
    (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel){vec}''')

def bound(j,k,t,dep):
    print(f'  have cap{j}at{k} : s.c (e {j}) {k} ≤ {t} := by clear * - {dep}; omega')

def theorem(m,P,Q):
    rows=json.loads(Path(f'cert{m}.json').read_text())['instances']
    print(f'''
theorem lower{m} {{s : Schedule {m}}} {{r : ℝ}} (ok : achieves s r) : {P}/{Q} ≤ r := by
  by_contra! lt
  have small : r < (↑({P}:ℕ) : ℝ) / ↑({Q}:ℕ) := by norm_num; exact lt''')
    test('start',rows.pop('start'),None)
    print(f'''  obtain ⟨e,he⟩ := relabel s (by intro i; specialize start i; omega)
  have tot (k : ℕ) : {' + '.join(f's.c (e {i}) k' for i in range(m))} = k := by
    have hh := (Equiv.sum_comp e (fun i => s.c i k)).trans (s.total k)
    simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty,
      add_zero, ← add_assoc] at hh
    exact hh''')
    for i in range(m):
        print(f'  have first{i} : 1 ≤ s.c (e {i}) {i+1} := he {i}')
    for i in range(m-1):
        test('early',rows[f'pair{m-1}'],i)
        print(f'  have inc{i} := s.mono (e {i}) (by decide : {i+1} ≤ {m-1})')
    print(f'  have tpair := tot {m+1}\n  have pairPick : 2 ≤ s.c (e {m-1}) {m+1} := by omega')
    if m==5:
        for i in range(1,m):test('twice',rows['twice'],i)
        print('  have t10 := tot 10\n  have second : 2 ≤ s.c (e 0) 10 := by omega')
    print('  have tall := tot 60000')
    for i in range(m):
        key='tail'+str(i+1 if i!=m-2 else 0)
        test(key,rows[key],i)
        v=([8824,13236,21617,17649] if m==4 else [6900,9200,13800,17519,13801])[i]
        dep='pairPick' if i==m-1 else ('' if i==m-2 else f'first{i}')
        bound(i,60000,v,f'{key}_{i} {dep}')
    for i,v in enumerate([7400,11900,20200,16300] if m==4 else [5600,7900,12500,16250,12500]):
        deps=' '.join(f'cap{j}at60000' for j in range(m) if j!=i)
        print(f'  have low{i} : {v} ≤ s.c (e {i}) 60000 := by clear * - tall {deps}; omega')
    if m==4:
        for i in (0,2,3):
            key='eleven'+str({0:1,2:0,3:4}[i])
            test(key,rows[key],i)
        bound(0,11,2,'eleven1_0 first0')
        bound(2,11,3,'eleven0_2 low2')
        bound(3,11,3,'eleven4_3 pairPick')
        print('  have t11 := tot 11\n  have third : 3 ≤ s.c (e 1) 11 := by clear * - t11 cap0at11 cap2at11 cap3at11; omega')
        for k in (35,69):
            for j,label in enumerate(['split','flat','half'],1):
                key=f'k{k}'+label
                test(key,rows[key],j)
            for j,(v,label) in enumerate(zip(([7,12,10] if k==35 else [14,24,20]),['split','flat','half']),1):
                dep=['third first1','low2','pairPick low3'][j-1]
                bound(j,k,v,f'k{k}{label}_{j} {dep}')
            print(f'  have t{k} := tot {k}\n  have need{k} : {6 if k==35 else 11} ≤ s.c (e 0) {k} := by clear * - t{k} cap1at{k} cap2at{k} cap3at{k}; omega')
        test('both',rows['both'],0)
    else:
        for k in (27,106):
            for j,label in enumerate([2,3,0,5],1):
                key=f'k{k}i{label}'
                test(key,rows[key],j)
            for j,(v,label) in enumerate(zip(([4,6,7,6] if k==27 else [16,24,30,24]),[2,3,0,5]),1):
                dep=['first1 low1','first2 low2','low3' if k==27 else 'strong','pairPick low4'][j-1]
                bound(j,k,v,f'k{k}i{label}_{j} {dep}')
            print(f'  have t{k} := tot {k}')
            if k==27:
                print('  have fourth : 4 ≤ s.c (e 0) 27 := by clear * - t27 cap1at27 cap2at27 cap3at27 cap4at27; omega')
                test('splitRow',rows['split'],0)
                print('  have splitCap : s.c (e 0) 60000 ≤ 6003 := by clear * - first0 second fourth splitRow_0; omega')
                print('  have strong : 17100 ≤ s.c (e 3) 60000 := by clear * - tall splitCap cap1at60000 cap2at60000 cap4at60000; omega')
            else:
                print('  have twelfth : 12 ≤ s.c (e 0) 106 := by clear * - t106 cap1at106 cap2at106 cap3at106 cap4at106; omega')
        test('lastRow',rows['last'],0)
    print('  clear * - '+('first0 need35 need69 both_0' if m==4 else 'first0 second fourth twelfth lastRow_0'))
    print('  omega')
    print(f'''
theorem exact{m} : IsLeast {{r : ℝ | ∃ s : Schedule {m}, achieves s r}} ({P}/{Q}) :=
  ⟨upper{m}, fun _ ⟨_,ok⟩ => lower{m} ok⟩

theorem optimal{m} : IsLeast {{r : ℝ | ∃ a : ℕ → Fin {m}, competitive a r}} ({P}/{Q}) := by
  rw [feasible]
  exact exact{m}

#print axioms optimal{m}''')

print('''-- Translated from cert4.json and cert5.json by lean/translate.py.
import Upper
import Jobs
import Tests
namespace OrdinalSched
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096''')
for m,P,Q in ((4,49,34),(5,73,50)):
    theorem(m,P,Q)
print('end OrdinalSched')
