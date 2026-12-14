import Alternative
import ThinPath
namespace Shift32

lemma thin_gap {b C : ℕ} {Q : ℕ → ℕ} (hb : 3 ≤ b)
    (hinj : Function.Injective Q) (hed : ∀ i, Edge b (Q i) (Q (i+1)))
    (hthin : FewPerSquare Q C) : LargeGaps b (3*(C+1)+1) := by
  by_contra h
  obtain ⟨M,hm⟩ := test_from_power hb h
  obtain ⟨D,hd⟩ := hthin
  let k := C+1
  let W := max (max D M) (max 1 (Q 0))
  have hw : 1 ≤ W := by unfold W; omega
  let X := W^(2*k+1)
  have hx : W ≤ X := Nat.le_self_pow (by omega) _
  have hwd : D ≤ X := (show D ≤ W by unfold W; omega).trans hx
  have ht : Test b X W k := hm W (by unfold W; omega)
  obtain ⟨n,hn,hgt⟩ := last_small hinj ((show Q 0 ≤ W by unfold W; omega).trans hx)
  have hu (i : ℕ) (hi : i ≤ k) : Q (n+i) ≤ X*W^i := by
    induction i with
    | zero => simpa using hn
    | succ i ih =>
      have hq := ih (by omega)
      obtain ⟨hp,_,ho,_,_,p,s,hpp,_,hdiv,_,_,hcl,_⟩ := hed (n+i)
      have hlow : p+32 < Q (n+i)^2*W := lt_of_not_ge fun hle =>
        ht _ hp ho (hq.trans (Nat.mul_le_mul_left X (Nat.pow_le_pow_right hw (by omega))))
          (hcl.mono hle)
      have hqr := (Nat.le_of_dvd (by omega : 0 < p+32) hdiv).trans hlow.le
      apply Nat.le_of_mul_le_mul_left _ hp.pos
      rw [pow_two,mul_assoc] at hqr
      rw [pow_succ,← mul_assoc X]
      exact hqr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq))
  let f (i : ℕ) := n+(i+1)
  have hf : Function.Injective f := fun _ _ he => Nat.add_right_cancel (Nat.add_left_cancel he)
  have hh : ((Finset.range k).image f).card ≤ C := by
    apply hd X hwd
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have hik := Finset.mem_range.mp hi
    unfold f
    refine ⟨hgt _ (by omega), (hu (i+1) hik).trans ?_⟩
    rw [pow_two]
    exact Nat.mul_le_mul_left X (Nat.pow_le_pow_right hw (by omega : i+1 ≤ 2*k+1))
  rw [Finset.card_image_of_injOn hf.injOn,Finset.card_range] at hh
  exact (Nat.lt_succ_self C).not_ge hh

theorem two_arithmetic_obstructions (h : ¬Perm) :
    (∃ e : ℕ, 0 < e ∧ Unlimited e) ∨
    ∃ e : ℕ, 0 < e ∧ ∀ b ≥ 3, LargeGaps b e := by
  obtain ⟨l,hl,hu | ⟨C,D,hc⟩⟩ := many_or_thin h
  · exact Or.inl ⟨_,pow_pos (by omega : 0 < l) 11,hu⟩
  right
  refine ⟨3*(C+1)+1,by omega,?_⟩
  intro b hb
  obtain ⟨Q,hq,hed,_,ht⟩ := hc b
  exact thin_gap hb hq hed ht

#print axioms thin_gap
#print axioms two_arithmetic_obstructions

