from pathlib import Path
print('''import Defs
namespace Lift

set_option maxHeartbeats 0
set_option maxRecDepth 8192
''')
for k in (16,20,24,28,0):
    file = f'H{k}' if k else 'split24'
    name = 'v'+str(k)
    print(f'def {name} : Nat → Nat')
    for i,row in enumerate((Path('cert')/file).read_text().splitlines()[:13]):
        print(f'  | {i} => {int(row[::-1],2)}')
    print('  | _ => 0')
    if k:
        print(f'''
theorem ok{k} : OK {k} := by
  refine ⟨fun i j => ({name} i.val).testBit j.val, ?_⟩
  unfold Orth
  simp_rw [← acc_eq]
  decide +kernel
''')
print('''
def l (a : K) (i : I) := (v0 a.val).testBit i.val
def r (a : K) (i : Fin 14) := (v0 a.val).testBit (10+i.val)

theorem lb : ∀ a, ∑ i, s (l a i) = 0 := by
  simp_rw [← acc_eq]
  decide +kernel
theorem rb : ∀ a, ∑ i, s (r a i) = 0 := by
  simp_rw [← acc_eq]
  decide +kernel
theorem split : ∀ a c, a ≠ c → (∑ i, s (l a i)*s (l c i)) +
    (∑ i, s (r a i)*s (r c i)) = 0 := by
  simp_rw [← acc_eq]
  decide +kernel
end Lift''')
