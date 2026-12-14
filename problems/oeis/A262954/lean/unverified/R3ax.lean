import R3aw
open OMA.S_oeis_a262954
namespace A262954

namespace Bands
open Finset Sift Bilinear
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p : ℕ} {f : ℕ → ℚ} {A M : ℚ}

def Free (m : ℕ) (T : Finset ℕ) := ∀ p ∈ T, Nat.Coprime p m

def Controlled (n H Z B : ℕ) (T : Finset ℕ) (f : ℕ → ℚ) (A : ℚ) :=
  ∀ m ≤ B, smooth Z m → Free m T → ∀ r < m,
    |∑ i ∈ sieveLine n H T m r, f i| ≤ H/(m:ℚ)*A

theorem line_card (ht : T ⊆ primesTo (cutoff j)) (hm : Free m T)
    (hr : r < m) (hh : m*(cutoff j)^498 ≤ H) (n : ℕ) :
    ((sieveLine n H T m r).card:ℚ) ≤
      4 * (H/(m:ℚ)) * density (blocked n) T := by
  have hs (p : ℕ) (hp : p ∈ T) := Straight.sieve_primes n _ p (ht hp)
  have hc (p : ℕ) (hp : p ∈ T) : p.Coprime (2*m) := by
    obtain ⟨_,hpr,ho⟩ := mem_primesTo.mp (ht hp)
    exact ((Nat.coprime_primes hpr Nat.prime_two).mpr ho).mul_right (hm p hp)
  have he := (sieve_half (a:=phase n+2*r) (j:=j) (H:=len m H r)
    hs hc (len_lower (by omega) hh)).2
  have hw : (sieveLine n H T m r).card =
      (survivors (blocked n) T (phase n+2*r) (2*m) (len m H r)).card := by
    rw [← filter_class hr]
    apply congrArg Finset.card
    ext i
    rw [sieveLine,mem_filter,line,mem_filter,mem_filter,survivors,mem_filter]
    unfold point
    tauto
  have hl : (len m H r:ℚ) ≤ 2*(H/(m:ℚ)) := by
    have h₁ := cutoff_le j
    have hv : m ≤ H := (Nat.le_mul_of_pos_right _ (by positivity)).trans hh
    have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hu : (1:ℚ) ≤ H/(m:ℚ) := (one_le_div hp).mpr (by exact_mod_cast hv)
    linarith only [hu,(abs_le.mp (len_error (H:=H) (r:=r) (by omega : 0 < m))).2]
  have hd := (density_pos (fun p hp => (hs p hp).1)).le
  rw [hw]
  linarith only [he,mul_le_mul_of_nonneg_right hl hd,
    mul_nonneg (by positivity : (0:ℚ) ≤ H/(m:ℚ)) hd]


theorem band_zero (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (ht : T ⊆ primesTo (cutoff j)) (hm : Free m T)
    (hr : r < m) (hh : m*(cutoff j)^498 ≤ H) :
    |∑ i ∈ sieveLine n H (V ∪ T) m r, f i| ≤
      H/(m:ℚ)*envelope A (2*M*density (blocked n) T) Q 0 (weight (blocked n) V) := by
  have hs : sieveLine n H (V ∪ T) m r ⊆ sieveLine n H T m r := by
    intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,fun p hp => hs p (mem_union_right _ hp)⟩
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans (line_card ht hm hr hh n)
  have hd := (density_pos (fun p hp => (Straight.sieve_primes n _ p (ht hp)).1)).le
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans (sum_le_sum fun i hi => hf i (mem_range.mp
    (mem_filter.mp (mem_filter.mp hi).1).1))
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he hb)
  have hw := weight_ge (blocked n) V
  have hw' := zero_le_one.trans hw
  unfold envelope
  rw [pow_zero,div_one]
  have hu : 2*(2*M*density (blocked n) T) ≤ A*weight (blocked n) V +
      2*(2*M*density (blocked n) T)*weight (blocked n) V^Q :=
    le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ hw))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hu (by positivity))


theorem band_sum (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hf : ∀ i < H, |f i| ≤ M) (ht : T ⊆ primesTo (cutoff j))
    (hh : B*(cutoff j)^498 ≤ H) (hg : Controlled n H Z B T f A)
    (hy : 0 < Y) (hyz : Y ≤ Z) (hv : V ⊆ primesTo Y) (hd : Disjoint V T)
    (hsm : smooth Z m) (hm : Free m T) (hc : Free m V)
    (hl : m*Y^s ≤ B) (hr : r < m) :
    |∑ i ∈ sieveLine n H (V ∪ T) m r, f i| ≤
      H/(m:ℚ)*envelope A (2*M*density (blocked n) T) Q s (weight (blocked n) V) := by
  induction V using Finset.induction_on generalizing m r s with
  | empty =>
    rw [empty_union,weight,prod_empty,envelope,mul_one]
    have hm' : m ≤ B := (Nat.le_mul_of_pos_right _ (by positivity)).trans hl
    have hρ := (density_pos (fun p hp => (Straight.sieve_primes n _ p (ht hp)).1)).le
    exact (hg m hm' hsm hm r hr).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity))
  | @insert p V hp ih =>
    obtain ⟨hp',hv⟩ := insert_subset_iff.mp hv
    obtain ⟨hpY,hpr,ho⟩ := mem_primesTo.mp hp'
    obtain ⟨hpT,hd⟩ := disjoint_insert_left.mp hd
    have hpm := hc p (mem_insert_self ..)
    have hc' : Free m V := fun q hq => hc q (mem_insert_of_mem hq)
    cases s with
    | zero =>
      rw [pow_zero,mul_one] at hl
      exact band_zero ha hb hf ht hm hr ((Nat.mul_le_mul_right _ hl).trans hh)
    | succ s =>
      have he : smooth Z (p*m) := by
        intro q hq h
        rcases hq.dvd_mul.mp h with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq hq hpr).mp h]
          exact ⟨hpY.trans hyz,ho⟩
        · exact hsm q hq h
      have hu : Free (p*m) V := fun q hq =>
        ((Nat.coprime_primes (mem_primesTo.mp (hv hq)).2.1 hpr).mpr
          (fun h => hp (h ▸ hq))).mul_right (hc' q hq)
      have hu' : Free (p*m) T := fun q hq =>
        ((Nat.coprime_primes (mem_primesTo.mp (ht hq)).2.1 hpr).mpr
          (fun h => hpT (h ▸ hq))).mul_right (hm q hq)
      have hl' : p*m*Y^s ≤ B := by
        rw [mul_comm p,mul_assoc]
        exact le_trans (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hpY))
          (by rwa [← pow_succ'])
      have hi := line_extend hpr ho hpm hr (ih hv hd hsm hm hc' hl hr)
        (fun k hk => ih hv hd he hu' hu hl' hk)
      rw [insert_union]
      apply hi.trans
      rw [show weight (blocked n) (insert p V) =
          (1+5*(((blocked n p).card:ℚ)/p))*weight (blocked n) V by
            rw [weight,prod_insert hp,weight,mul_div_assoc]]
      have hρ := (density_pos (fun p hp => (Straight.sieve_primes n _ p (ht hp)).1)).le
      exact mul_le_mul_of_nonneg_left
        (envelope_step ha (by positivity) hq (by positivity)
          (zero_le_one.trans (weight_ge ..)) s) (by positivity)

end
end Bands

end A262954
