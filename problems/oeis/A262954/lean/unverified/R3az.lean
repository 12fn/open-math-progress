import R3ay
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

theorem multi (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (hg : Controlled n H Z B ∅ f A) (hh : B*Z^498 ≤ H)
    (hq : (Q:ℚ) = 2*rate) (hs : 120*Q+124 ≤ s)
    (hy : cutoff j ≤ Z) (ht : S ⊆ primesTo (cutoff j))
    (hsm : smooth Z m) (hc : Free m S)
    (hl : m*(cutoff j)^(4*s) ≤ B) (hr : r < m) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤ H/(m:ℚ)*amount n S s A M := by
  induction j generalizing S s m r with
  | zero =>
    have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hl,hp,ho⟩ := mem_primesTo.mp (ht hp)
      have := hp.two_le
      norm_num [cutoff] at hl
      omega
    subst S
    have hm := budget_le (by decide : 0 < cutoff 0) hl
    apply le_trans (hg m hm hsm hc r hr)
    have hp := rate_pos
    rw [amount,weight,density,prod_empty,prod_empty,mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  | succ j ih =>
    let T := {p ∈ S | p ≤ cutoff j}
    have ht' : T ⊆ S := filter_subset ..
    have hT : T ⊆ primesTo (cutoff j) := fun p hp =>
      mem_primesTo.mpr ⟨(mem_filter.mp hp).2,(mem_primesTo.mp (ht (ht' hp))).2⟩
    have hV : S \ T ⊆ primesTo (cutoff (j+1)) := sdiff_subset.trans ht
    have hd : Disjoint (S \ T) T := disjoint_left.mpr fun _ hp => (mem_sdiff.mp hp).2
    have hw : weight (blocked n) (S \ T) ≤ 2^120 := by
      apply weight_le (cutoff_le j)
      intro p hp
      obtain ⟨hv,_,hu⟩ := Straight.sieve_primes n _ p (hV hp)
      rw [cutoff_succ] at hu
      exact ⟨hv,lt_of_not_ge (fun h => (mem_sdiff.mp hp).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)),hu⟩
    have hy' : cutoff j ≤ Z := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((cutoff_succ j).symm.le.trans hy)
    let D := m*cutoff (j+1)^s
    have hD : D*cutoff j^(4*(s+1)) ≤ B := budget_down (by omega) hl
    have hJ := lt_trans Nat.zero_lt_one (cutoff_le j)
    have hh' : D*cutoff j^498 ≤ H := (Nat.mul_le_mul
      (budget_le hJ hD) (Nat.pow_le_pow_left hy' 498)).trans hh
    have ht₁ : Controlled n H Z D T f (amount n T (s+1) A M) := by
      intro d hd hsm' hc' r hr
      exact ih (by omega) hy' hT hsm' hc' ((Nat.mul_le_mul_right _ hd).trans hD) hr
    have hp : 0 < Q := by
      have : (0:ℚ) < Q := by rw [hq]; exact mul_pos (by norm_num) rate_pos
      exact_mod_cast this
    have hv := band_sum (amount_nn n hT (s+1) ha hb) hb hp hf hT hh' ht₁
      (lt_trans Nat.zero_lt_one (cutoff_le (j+1))) hy hV hd hsm
      (fun p h => hc p (ht' h)) (fun p h => hc p (mem_sdiff.mp h).1)
      (show m*cutoff (j+1)^s ≤ D from le_rfl) hr
    rw [sdiff_union_of_subset ht'] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (amount_step n ht' ht hw hb hq hs)
      (by positivity))


theorem multi_flat (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (hg : flat H (cutoff j) (4*s) f A) (hh : (cutoff j)^(4*s+498) ≤ H)
    (hs : 120*2^257+124 ≤ s) (n : ℕ) :
    |∑ i ∈ candidates n H (primesTo (cutoff j)), f i| ≤
      H*amount n (primesTo (cutoff j)) s A M := by
  have hv : Controlled n H (cutoff j) ((cutoff j)^(4*s)) ∅ f A := by
    intro m hm he _ r hr
    simpa [sieveLine] using hg m hm he r hr
  have h₁ : smooth (cutoff j) 1 := fun p hp h => (hp.not_dvd_one h).elim
  have h₂ : ((2^257:ℕ):ℚ) = 2*rate := by unfold rate; push_cast; rw [pow_succ']
  rw [pow_add] at hh
  have he := multi ha hb hf hv hh h₂ hs le_rfl (Subset.refl _)
    h₁ (fun _ _ => Nat.coprime_one_right _) (by rw [one_mul]) (by decide : 0 < 1)
  have ht : sieveLine n H (primesTo (cutoff j)) 1 0 =
      candidates n H (primesTo (cutoff j)) := by
    have hl : line H 1 0 = range H := by ext; simp [line,Nat.mod_one]
    rw [sieveLine,hl]
    rfl
  rw [ht,Nat.cast_one,div_one] at he
  exact he

def small (j : ℕ) : ℚ := 1/2^(240*j+124)

theorem amount_flat (n : ℕ) (hk : L+124 ≤ 256*s) :
    amount n (primesTo (cutoff j)) s (small j) (2^L) ≤
      density (blocked n) (primesTo (cutoff j)) * (1/2^123) := by
  let S := primesTo (cutoff j)
  have hw : weight (blocked n) S ≤ 2^(120*j) := all_weight n j (Subset.refl _)
  have hd : 1 ≤ 2^(120*j)*density (blocked n) S :=
    density_lower j (Straight.sieve_primes n _)
  have he : small j * weight (blocked n) S ≤ density (blocked n) S/2^124 := by
    rw [small,show 240*j+124 = 120*j+120*j+124 by omega,pow_add,pow_add]
    apply le_trans (mul_le_mul_of_nonneg_left hw (by positivity))
    field_simp
    linarith only [hd]
  have hp := density_pos (valid_set n (Subset.refl S : S ⊆ primesTo (cutoff j)))
  have hf : (2:ℚ)^L*density (blocked n) S/rate^s ≤ density (blocked n) S/2^124 := by
    unfold rate
    rw [← pow_mul]
    have hg := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hk
    rw [pow_add] at hg
    field_simp
    linarith only [hg]
  unfold amount
  change small j * weight (blocked n) S + 2^L*density (blocked n) S/rate^s ≤
    density (blocked n) S * (1/2^123)
  linarith only [he,hf]

end
end Bands

end A262954
