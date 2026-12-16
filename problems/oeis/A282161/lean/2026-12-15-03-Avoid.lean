import Brun
namespace A282161.Brun
open Finset Polynomial

lemma height_bound {z : ℕ} (hz : 2≤z) : ∃ i, z ≤ height i ∧ height i ≤ z^2 := by
  have h : ∃ i, z ≤ height i := by
    have h' (i : ℕ) : i+2 ≤ height i := by
      induction i with
      | zero => exact le_rfl
      | succ i ih => rw [height];nlinarith
    exact ⟨z,by have := h' z;omega⟩
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero => rw [height];nlinarith
  | succ i =>
    have hl : ¬z ≤ height i := Nat.find_min h (by omega : i < Nat.find h)
    rw [height]
    exact Nat.pow_le_pow_left (le_of_not_ge hl) 2

lemma qualify {p : ℕ} (hp : Inert p) : valid p := by
  refine ⟨hp.1,?_⟩
  have hl := inert_large hp
  have h := hp.2
  by_contra! h'
  interval_cases p <;> first | exact (by decide : ¬Nat.Prime _) hp.1 | norm_num at h

def banned (m n p : ℕ) :=
  (range p).filter fun i => m*(1+90*i)^4 ≡ 5*n [MOD p]

lemma banned_count {p m : ℕ} (hp : Inert p) (hm : Root m) (n : ℕ) :
    (banned m n p).card ≤ 4 := by
  classical
  let : Fact p.Prime := ⟨hp.1⟩
  let b := (↑(5*n:ℕ) : ZMod p)/m
  have hs : (nthRootsFinset 4 b).card ≤ 4 :=
    (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (card_nthRoots 4 b)
  have hm' : (m : ZMod p) ≠ 0 := fun e =>
    no_inert_root hm hp ((ZMod.natCast_eq_zero_iff _ _).mp e)
  refine le_trans ?_ hs
  apply card_le_card_of_injOn (fun i => (↑(1+90*i:ℕ) : ZMod p))
  · intro i hi
    apply (mem_nthRootsFinset (by decide : 0<4) b).mpr
    rw [eq_div_iff hm',mul_comm]
    have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (mem_filter.mp hi).2
    push_cast at h ⊢
    exact h
  intro i hi j hj e
  have h90 : (↑(90:ℕ) : ZMod p) ≠ 0 :=
    fun e => inert90 hp ((ZMod.natCast_eq_zero_iff _ _).mp e)
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have e' := mul_left_cancel₀ h90 (add_left_cancel e)
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp e').eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

lemma avoid {m z : ℕ} (hz : 2≤z) (hm : Root m) (n : ℕ) :
    ∃ i < z^2048, ∀ p ≤ z, Inert p → ¬(m*(1+90*i)^4 ≡ 5*n [MOD p]) := by
  classical
  let f : Rule := {
    bad := fun p => if Inert p then banned m n p else ∅
    size := by
      intro p
      split
      · exact banned_count ‹_› hm n
      · simp
    small := by
      intro p r hr
      split at hr
      · exact mem_range.mp (mem_filter.mp hr).1
      · simp at hr }
  let S := (range (z+1)).filter Inert
  obtain ⟨j,h₁,h₂⟩ := height_bound hz
  have hS : ∀ p ∈ S, valid p ∧ p ≤ height j := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨qualify hp',le_trans (Nat.le_of_lt_succ (mem_range.mp hp)) h₁⟩
  obtain ⟨i,hi,hs⟩ := f.survive j S hS
  have hl : height j^1024 ≤ z^2048 := by
    rw [show 2048=2*1024 by decide,pow_mul]
    exact Nat.pow_le_pow_left h₂ _
  refine ⟨i,hi.trans_le hl,?_⟩
  intro p hp hpin he
  have hn := hs p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp),hpin⟩)
  simp only [f,if_pos hpin] at hn
  have hc : i%p ≡ i [MOD p] := by simp [Nat.ModEq]
  exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hpin.1.pos),
    ((((hc.mul_left 90).add_left 1).pow 4).mul_left m).trans he⟩)
end A282161.Brun
