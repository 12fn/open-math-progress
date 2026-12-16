import Mathlib
namespace A066023Investigation
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m ^ 7 + 1 = k * (n ^ 7 + 1)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.lean#L144-L150 (via LTS Wiki)
lemma cube_mem {n : ℕ} (hn : 1 < n) :
    ∃ k : ℕ, 1 < k ∧ (n^3)^7+1 = k*(n^7+1) := by
  have h : 1 < n^7 := one_lt_pow₀ hn (by decide)
  refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0 < n^7)
                                 (by omega : 0 < n^7-1); omega, ?_⟩
  zify [show 1 ≤ n^7 by omega]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.lean#L152-L157 (via LTS Wiki)
lemma between {n m k : ℕ} (hk : 1 < k) (h : m^7+1 = k*(n^7+1)) : n < m := by
  by_contra! hm
  have h1 := Nat.pow_le_pow_left hm 7
  have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.lean#L181-L193 (via LTS Wiki)
lemma cube_of_no_interior {n : ℕ} (hn : 1 < n)
    (h : ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) : a n = n^3 := by
  change sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3
  have hc := cube_mem hn
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) hc)
  refine le_csInf (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) ⟨n^3,hc⟩ ?_
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  have hl := between hk he
  by_contra! hu
  have hv : n^7+1 ∣ m^7+1 := ⟨k, by simpa [mul_comm] using he⟩
  exact h m hl hu hv

lemma cube_upper {n : ℕ} (hn : 1 < n) : a n ≤ n^3 :=
  Nat.sInf_le (cube_mem hn)

lemma base_lower {n : ℕ} (hn : 1 < n) : n < a n := by
  have h := Nat.sInf_mem (show {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}.Nonempty from ⟨n^3,cube_mem hn⟩)
  obtain ⟨k,hk,he⟩ := h
  exact between hk he

end A066023Investigation
#print axioms A066023Investigation.cube_of_no_interior
#print axioms A066023Investigation.base_lower
