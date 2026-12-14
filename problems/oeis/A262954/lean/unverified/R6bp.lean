import R6bo
open OMA.S_oeis_a262954
namespace A262954
namespace Refine
open Finset Sift Bilinear Bands
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p v : ℕ} {f : ℕ → ℚ} {A M : ℚ}

def extendsBy (Z v m : ℕ) := ∃ a, smooth Z a ∧ m = v*a

def bound (n H Z v B : ℕ) (T : Finset ℕ) (f : ℕ → ℚ) (A : ℚ) :=
  ∀ m ≤ B, extendsBy Z v m → Free m T → ∀ r < m,
    |∑ i ∈ sieveLine n H T m r, f i| ≤ H/(m:ℚ)*A

theorem extend (hs : extendsBy Z v m) (hp : p ∈ primesTo Y) (hy : Y ≤ Z) :
    extendsBy Z v (p*m) := by
  obtain ⟨a,ha,rfl⟩ := hs
  refine ⟨p*a,?_,by ring⟩
  obtain ⟨hl,hr,ho⟩ := mem_primesTo.mp hp
  intro q hq h
  rcases hq.dvd_mul.mp h with h|h
  · rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp h]
    exact ⟨hl.trans hy,ho⟩
  exact ha q hq h


theorem band_sum' (ha : 0 ≤ A) (hb : 0 ≤ M) (hq : 0 < Q)
    (hf : ∀ i < H, |f i| ≤ M) (ht : T ⊆ primesTo (cutoff j))
    (hh : B*(cutoff j)^498 ≤ H) (hg : bound n H Z v B T f A)
    (hy : 0 < Y) (hyz : Y ≤ Z) (hv : V ⊆ primesTo Y) (hd : Disjoint V T)
    (hsm : extendsBy Z v m) (hm : Free m T) (hc : Free m V)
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
      have he := extend hsm hp' hyz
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
end Refine
namespace Refine
open Finset Sift Bilinear Bands
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p v : ℕ} {f : ℕ → ℚ} {A M : ℚ}
variable {u : ℕ}
theorem multi_line (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (hg : bound n H Z v B ∅ f A) (hh : B*Z^498 ≤ H)
    (hq : (Q:ℚ) = 2*(Flex.rate u)) (hs : 120*Q+124 ≤ s)
    (hy : cutoff j ≤ Z) (ht : S ⊆ primesTo (cutoff j))
    (hsm : extendsBy Z v m) (hc : Free m S)
    (hl : m*(cutoff j)^(4*s) ≤ B) (hr : r < m) :
    |∑ i ∈ sieveLine n H S m r, f i| ≤ H/(m:ℚ)*Flex.amount u n S s A M := by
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
    have hp := Flex.rate_pos (u:=u)
    rw [Flex.amount,weight,density,prod_empty,prod_empty,mul_one]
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
    have ht₁ : bound n H Z v D T f (Flex.amount u n T (s+1) A M) := by
      intro d hd hsm' hc' r hr
      exact ih (by omega) hy' hT hsm' hc' ((Nat.mul_le_mul_right _ hd).trans hD) hr
    have hp : 0 < Q := by
      have : (0:ℚ) < Q := by rw [hq]; exact mul_pos (by norm_num) (Flex.rate_pos (u:=u))
      exact_mod_cast this
    have hv := band_sum' (Flex.amount_nn (u:=u) n hT (s+1) ha hb) hb hp hf hT hh' ht₁
      (lt_trans Nat.zero_lt_one (cutoff_le (j+1))) hy hV hd hsm
      (fun p h => hc p (ht' h)) (fun p h => hc p (mem_sdiff.mp h).1)
      (show m*cutoff (j+1)^s ≤ D from le_rfl) hr
    rw [sdiff_union_of_subset ht'] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left (Flex.amount_step n ht' ht hw hb hq hs)
      (by positivity))



end
end Refine

end A262954
