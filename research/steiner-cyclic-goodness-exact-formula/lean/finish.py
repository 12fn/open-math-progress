from generate import name,f

def finish():
    print('''
namespace Cyclic

lemma realizes {v k : ℕ} (g : ∃ S : STS (Fin v), Good S (Equiv.refl _) k)
    (e : (5*v+19)/18 = k) : (5*v+19)/18 ∈ feasible v := by
  obtain ⟨S,g⟩ := g
  rw [e]
  exact ⟨S,_,g⟩

set_option maxHeartbeats 4000000 in
theorem exact_witness (v : ℕ) (hv : 37 ≤ v) (adm : admissible v) :
    (5*v+19)/18 ∈ feasible v := by
  unfold admissible at adm''')
    cases=[(18,39,'case3'),(36,67,'case13o')]+[(18*d,18*t+r,name(r,t,d)) for r,t,d in f.families]
    print('''  by_cases h7 : v%18=7
  · rw [show v = 18*(v/18)+7 by omega]
    exact realizes (attained _ (by omega)) (by omega)''')
    for m,k,label in sorted(cases):
        if not m:
            print(f'''  by_cases h{k} : v={k}
  · rw [h{k}]
    exact realizes {label} (by omega)''')
            continue
        print(f'''  by_cases h{k} : v%{m}={k%m}
  · rw [show v = {m}*(v/{m}-{k//m})+{k} by omega]
    exact realizes ({label} _) (by omega)''')
    print('''  omega

/-- The maximum over arbitrary systems and cyclic orders. -/
theorem exact_formula (v : ℕ) (hv : 37 ≤ v) (adm : admissible v) :
    Lc v = (5*v+19)/18 := by
  have g := exact_witness v hv adm
  have h : Lc v ∈ feasible v := Nat.sSup_mem ⟨_,g⟩ (bounded hv adm)
  apply Nat.le_antisymm _ (le_csSup (bounded hv adm) g)
  obtain ⟨S,e,h⟩ := h
  exact upper S e hv adm h

#print axioms upper
#print axioms CP.row
#print axioms exact_witness
#print axioms exact_formula
end Cyclic''')
