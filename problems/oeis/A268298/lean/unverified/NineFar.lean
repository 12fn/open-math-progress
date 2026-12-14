import TopPattern
open Finset OMA.S_oeis_a268298
namespace A268298

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma nine_near_small {m l D : ℕ} (hm : 1 ≤ m) (hm' : m < 8) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (hD : m < D) (hD' : D ≤ 3*m) :
    2*(l*D/m).choose (m-1) ≤ l.choose (D-1) := by
  have h : ∀ i : Fin 8, ∀ j : Fin 9, ∀ k : Fin 22, let x:=i.val; let y:=9*x+j.val
      x < k.val → k.val ≤ 3*x →
        2*shortC (y*k.val/x) (x-1) ≤ shortC y (k.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  have hh := h ⟨m,hm'⟩ ⟨l-9*m,by omega⟩ ⟨D,by omega⟩ hD hD'
  dsimp only at hh
  rwa [Nat.add_sub_of_le hl] at hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma nine_far_bin {m : ℕ} (hm : 0 < m) :
    2*(54*m+139).choose (m-1) ≤ (9*m).choose (3*m-1) := by
  by_cases h : m < 20
  · have hh : ∀ i : Fin 20, 0 < i.val → 2*shortC (54*i.val+139) (i.val-1) ≤
        shortC (9*i.val) (3*i.val-1) := by decide +kernel
    rw [choose_short,choose_short]
    exact hh ⟨m,h⟩ hm
  have hh := weighted_pair (N:=9) (K:=3) (M:=61) (J:=1) (x:=m) (l:=307) (u:=165)
    (d:=20) (W:=2) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [one_mul] at hh
  exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))).trans hh.le

