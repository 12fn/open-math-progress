import TopThree
open Finset OMA.S_oeis_a268298
namespace A268298

def wsum (w : ℤ → ℕ → ℤ) (r : ℕ) (x u : ℤ) : ℕ → ℤ
  | 0 => w x 0*u
  | i+1 => wsum w r x u i + w x (i+1)*x^(r-i+1)

lemma wsum_eq (w : ℤ → ℕ → ℤ) (r : ℕ) (x u : ℤ) (n : ℕ) :
    wsum w r x u n = (∑ j ∈ range n,w x (j+1)*x^(r-j+1)) + w x 0*u := by
  induction n with
  | zero => simp [wsum]
  | succ n ih => rw [wsum,ih,sum_range_succ,add_right_comm]

theorem weight_test {p k r c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (h : 9*p^(r+1) ≤ 3^(k+1)) (ht : 2*p^(r+2)<3*3^(k+1))
    (hc : p ≡ c [MOD 3]) (w : ℤ → ℕ → ℤ)
    (hw : ∀ i : ℕ, 0 < i → i ≤ r+1 →
      w p i * ((p:ℤ)^i-1) = w p 0*((p:ℤ)^(r+2)+1))
    (hm : ∀ x y : ℤ, x ≡ y [ZMOD 27] → ∀ i : ℕ, i ≤ r+1 → w x i ≡ w y i [ZMOD 27])
    (hf : ∀ i j : Fin 27, i.val%3=c%3 → j.val%3=1 →
      ¬wsum w r i.val j.val (r+1) ≡ 0 [ZMOD 27]) :
    a (3^k*p^(r+2)) ≠ 1 := by
  intro he
  obtain ⟨u,hu,h0⟩ := top_weight hp hp3 hp2 h ht he _ (w p 0) (w p) hw rfl
  let i : Fin 27 := ⟨p%27,by omega⟩
  let j : Fin 27 := ⟨(u%27).toNat,by omega⟩
  have hi : (p:ℤ) ≡ i.val [ZMOD 27] := by dsimp [i];simp [Int.ModEq]
  have hj : u ≡ j.val [ZMOD 27] := by dsimp [j];simp [Int.ModEq];omega
  have hh := hf i j (by dsimp [i];rw [Nat.ModEq] at hc;omega)
    (by dsimp [j];rw [Int.ModEq] at hu;omega)
  apply hh
  rw [wsum_eq]
  apply Int.ModEq.trans _ h0
  refine Int.ModEq.add (Int.ModEq.sum ?_) ((hm _ _ hi 0 (by omega)).mul hj).symm
  intro z hz
  have := mem_range.mp hz
  exact ((hm _ _ hi (z+1) (by omega)).mul (hi.pow _)).symm
#print axioms weight_test
