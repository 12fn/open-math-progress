from write import rows
for v in rows: print('import Row'+str(v))
print('''
open DCW
namespace Result

-- Exactly the next k odd second lengths starting at s
def Band (v s k : ℕ) := ∀ i : ℕ, i < k → Optimal v (s+2*i)

theorem stop (v s : ℕ) : Band v s 0 := by
  intro i hi
  omega

theorem step {v s k : ℕ} (h : Optimal v s) (t : Band v (s+2) k) : Band v s (k+1) := by
  intro i hi
  cases i with
  | zero => simpa using h
  | succ i =>
    rw [show s+2*(i+1)=s+2+2*i by omega]
    exact t i (by omega)

set_option maxRecDepth 5000
set_option maxHeartbeats 0
''')
for v in rows:
    print(f'theorem band{v} : Band {v} {v} {(v+1)//2} := by')
    for s in range(v,v*2,2):print(f'  refine step (k:={(2*v-1-s)//2}) Row{v}.opt{v}_{s} ?_')
    print('  exact stop _ _')
print('''
theorem specialize {v s : ℕ} (h : Band v v ((v+1)/2))
    (hv : v%2=1) (hs : s%2=1) (lo : v ≤ s) (hi : s ≤ 2*v-1) : Optimal v s := by
  have a := h ((s-v)/2) (by omega)
  rwa [show v+2*((s-v)/2)=s by omega] at a

theorem all_rows {v s : ℕ}
    (hv : v ∈ '''+str(rows)+''')
    (hs : s%2=1) (lo : v ≤ s) (hi : s ≤ 2*v-1) : Optimal v s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with '''+'|'.join(['rfl']*len(rows)))
for v in rows:print(f'  · exact specialize band{v} (by decide) hs lo hi')
print('#print axioms all_rows\nend Result')
