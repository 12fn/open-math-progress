import Constant
namespace A262954.Typical
open Finset Sift Local
open RootMoment (Grid points points_pos entry entry_nn variance var_nn overall overall_nn all_weight var_max)
open Moment (rect tuples tuples_mem)
open Shield (weight weight_zero weight_nonneg weight_total weighted_major)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N P Q U L B d s : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

theorem finite_mass (j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : Weight, mass n (allP (cutoff j)) (fun p => Nat.log p (cutoff j)) ≤ 2 * ∑ d ∈ t, n.val d := by
  let Z := cutoff j
  let K (p : ℕ) := Nat.log p Z
  have hz : 1 ≤ Z := (cutoff_le j).le
  have hs (p : ℕ) (hp : p ∈ allP Z) : p.Prime ∧ p ≤ cutoff j ∧ p^(K p) ≤ Z :=
    ⟨(mem_allP.mp hp).1,(mem_allP.mp hp).2,Nat.pow_log_le_self _ (by omega)⟩
  obtain ⟨t,ht,hf,hl,he⟩ := fits_exists hz j hs Z 1
  refine ⟨t,?_,?_,?_⟩
  · intro d hd
    obtain ⟨hd,h⟩ := mem_Icc.mp hd
    exact hf d (pack_full hd h) h
  · intro d hd
    have hh := hl d hd
    rw [max_eq_right hz,← pow_succ',← pow_add] at hh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (ht hd),hh⟩
  · intro n
    have h₁ := he n
    rw [pow_one] at h₁
    have h₂ := neg_le_abs ((∑ d ∈ t, n.val d)-mass n (allP Z) K)
    change mass n (allP Z) K ≤ _
    linarith only [h₁,h₂]

def stray (B b i j : ℕ) := (Ico i j).biUnion (bad B (2^b))

theorem stray_bound (hb : 64 ≤ B) (hb' : b ≤ B) (hi : 8 ≤ i) (hp : B^32 ≤ 2^i)
    (hu : 8*j ≤ b) (hh : H^4 ≤ 2^b) :
    H*(stray B b i j).card ≤ 64*2^b*B := by
  apply (Nat.mul_le_mul_left H card_biUnion_le).trans
  rw [mul_sum]
  apply (sum_le_sum (s:=Ico i j) (g:=fun _ => 64*2^b) ?_).trans
  · rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro k hk
    obtain ⟨hl,ht⟩ := mem_Ico.mp hk
    exact bad_le hb hb' (by omega) (hp.trans (Nat.pow_le_pow_right (by decide) hl)) (by omega) hh

theorem aux_bounds (hb : 64 ≤ B) (hu : B^128 ≤ 2^k) :
    8 ≤ aux B ∧ B^32 ≤ 2^(aux B) ∧ aux B ≤ k ∧ 32+16*B ≤ 2^(aux B) := by
  have ht : 1 ≤ length B := Nat.succ_pos _
  have hs : B^32 ≤ 2^(aux B) := by
    rw [aux,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
  have he : 2^length B ≤ B^2 := by
    rw [length,pow_succ,sq]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by omega)) (by omega)
  have hh : aux B ≤ k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [aux,mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left he 32).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hu
  refine ⟨by unfold aux;omega,hs,hh,?_⟩
  have h₁ := Nat.pow_le_pow_right (by omega : 0<B) (by decide : 2≤32)
  nlinarith

theorem short_floor (hb : 64 ≤ B) (hB : B=b+3) (hu : B^128 ≤ cutoff j) (hl : 8*2^j≤b) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n < 2^b, n ∉ stray B b (aux B) (2^j) → (1:ℚ) ≤ E B * ∑ d ∈ t, Local.b n d := by
  obtain ⟨t,h₁,h₂,h₃⟩ := finite_mass j
  refine ⟨t,h₁,h₂,?_⟩
  intro n hn hf
  obtain ⟨hi,_,hj,hp⟩ := aux_bounds hb hu
  have hw : ∀ k ∈ Ico (aux B) (2^j), n ∉ bad B (2^b) k :=
    fun k hk h => hf (mem_biUnion.mpr ⟨k,hk,h⟩)
  have ht : |drift (slice (aux B) (2^j)) n| ≤ 1 := by
    apply (drift_bound hj hw hn).trans
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : 2^j-aux B ≤ B)
  have hx := full_value hn hB hi hp hj ht
  have hf' := mul_le_mul_of_nonneg_left (h₃ (primitiveWeight n)) (div_nonneg (Nat.cast_nonneg _) (by norm_num) : (0:ℚ) ≤ E B /2)
  rw [← mul_assoc,div_mul_cancel₀ _ (by decide : (2:ℚ)≠0)] at hf'
  exact hx.trans hf'
end
end A262954.Typical
