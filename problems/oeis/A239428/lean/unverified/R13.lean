import R12
namespace A239428.Four
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Nat hiding log
open Finset
open Real (log)

def allowed (K Y t j k : ℕ) :=
  Triple.moduli K Y t j ∩ Triple.moduli K Y (t+k) j

theorem allowed_sub (K Y t j k : ℕ) : allowed K Y t j k ⊆ primes K Y :=
  inter_subset_left.trans (Triple.moduli_sub ..)

theorem omitted_card {K Y t j k X : ℕ} (hk : 8 ≤ K) (ht : 2 ≤ t)
    (hx : t+k+j ≤ 2*X) (hd : 32 * Nat.log 2 (discriminant (2*X)) ≤ K) :
    8*(primes K Y \ allowed K Y t j k).card ≤ K := by
  have hs : primes K Y \ allowed K Y t j k ⊆
      (primes K Y \ Triple.moduli K Y t j) ∪ (primes K Y \ Triple.moduli K Y (t+k) j) := by
    intro p hp
    simp only [allowed,mem_sdiff,mem_union,mem_inter] at *
    tauto
  have h₀ := (card_le_card hs).trans (card_union_le ..)
  have h₁ := Triple.few_removed (j := j) (Y := Y) hk ht
  have h₂ := Triple.few_removed (j := j) (Y := Y) hk (by omega : 2 ≤ t+k)
  have h₃ := Nat.log_mono_right (b := 2) (Triple.disc_mono hx)
  have h₄ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t ≤ 2*X))
  have h₅ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t+j ≤ 2*X))
  have h₆ := Nat.log_mono_right (b := 2) (Triple.disc_mono (by omega : t+k ≤ 2*X))
  omega

theorem reciprocal_bound {K : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hc : 8*D.card ≤ K)
    (hs : ∀ p ∈ D, K ≤ p) : ∑ p ∈ D, 4/(p:ℝ) ≤ 1/2 := by
  have hb : (8:ℝ) * D.card ≤ K := by exact_mod_cast hc
  have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  calc
    _ ≤ ∑ _ ∈ D, 4/(K:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact div_le_div_of_nonneg_left (by norm_num) hK (by exact_mod_cast hs p hp)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hK]
      linarith

theorem support_four {A : Finset ℕ} {p a b c d : ℕ}
    (ha : a < p) (hb : b < p) (hc : c < p) (hd : d < p)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ x ∈ A, x%p ≠ a ∧ x%p ≠ b ∧ x%p ≠ c ∧ x%p ≠ d) :
    (support A p).card + 4 ≤ p := by
  have ht := Triple.support_three (A := insert d A) ha hb hc hab hac hbc (by
    intro x hx
    rcases mem_insert.mp hx with rfl | h'
    · rw [Nat.mod_eq_of_lt hd]
      exact ⟨had.symm,hbd.symm,hcd.symm⟩
    · exact ⟨(h x h').1,(h x h').2.1,(h x h').2.2.1⟩)
  have he : d ∉ support A p := by
    intro hh
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hh
    exact (h x hx).2.2.2 rfl
  unfold support at he
  rw [support,image_insert,Nat.mod_eq_of_lt hd,card_insert_of_notMem he] at ht
  exact ht

theorem separated {j p : ℕ} (hj : 0 < j) (hl : 2*j+1 < p)
    (a b : Bool) : ¬ (j + rootAt p a ≡ rootAt p b [MOD p]) := by
  intro he
  have h : j + rootAt p a < p := by unfold rootAt;split <;> omega
  have hx := he.eq_of_lt_of_lt h (rootAt_lt (by omega) b)
  unfold rootAt at hx
  split_ifs at hx <;> omega

theorem cross_neq {K Y t j p v : ℕ} (hp : p ∈ Triple.moduli K Y t j)
    {a b : Bool} (hv : j+v ≡ rootAt p b [MOD p])
    (c : Bool) :
    rootAt p a ≠ back p (t%p) (rootAt p c) ∧
      v ≠ back p (t%p) (rootAt p c) := by
  obtain ⟨hpp,hl,hu⟩ := prime_info.mp (Triple.moduli_sub _ _ _ _ hp)
  obtain ⟨hp₁,hp₂⟩ := mem_inter.mp hp
  have ht := (mem_filter.mp hp₁).2
  have ht' := (mem_filter.mp hp₂).2
  have h₀ := Nat.mod_lt t hpp.pos
  have h₃ : rootAt p c < p := by unfold rootAt;have := hpp.two_le;split <;> omega
  let w := back p (t%p) (rootAt p c)
  have hw : rootAt p c + w ≡ t [MOD p] := back_add h₀ h₃
  constructor
  · intro he
    apply ht a c
    rw [he,add_comm]
    exact hw.symm
  · intro he
    apply ht' b c
    have h := hw.symm.add (Nat.ModEq.refl j)
    change v=w at he
    rw [← he,show rootAt p c + v + j = j + v + rootAt p c by omega] at h
    exact h.trans (hv.add (Nat.ModEq.refl _))
end A239428.Four
