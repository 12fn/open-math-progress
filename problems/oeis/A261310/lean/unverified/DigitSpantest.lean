import SpanCap
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def regularTimes (b n D : ℕ) := events b n \ singled b n (fun _ => D)

def radix (R p : ℕ) := Nat.log p R + 1
def blockDigit (R p x : ℕ) := x.factorization p / radix R p

variable {b n i p D R H s : ℕ}

theorem regular_power (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D) :
    p ^ (g i).factorization p ≤ D := by
  obtain ⟨he,hs⟩ := mem_sdiff.mp hi
  have hv : (g i).factorization p ≤ Nat.log p D := by
    by_contra! hh
    have hu : p^(Nat.log p D+1) ∣ g i :=
      (pow_dvd_pow p hh).trans (Nat.ordProj_dvd _ _)
    exact hs (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨he,hu⟩⟩)
  exact (Nat.pow_le_pow_right (bases_prime hp).1.pos hv).trans (Nat.pow_log_le_self p (by omega))

theorem base_small (hi : i ∈ regularTimes b n D) (hp : p ∈ bases b n) (hd : 1 ≤ D)
    (hh : 0 < H) (hr : D ≤ R^H) : (g i).factorization p < H * radix R p := by
  have ha := regular_power hi hp hd
  have hv := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (bases_prime hp).1.one_lt R) hh.ne'
  rw [←pow_mul,mul_comm _ H] at hv
  exact (Nat.pow_lt_pow_iff_right (bases_prime hp).1.one_lt).mp (ha.trans_lt (hr.trans_lt hv))


theorem digit_order {a c : ℕ} (he : a / radix R p = c / radix R p) :
    a ≤ min a c + Nat.log p R := by
  have hv := Nat.div_add_mod a (radix R p)
  have hh := Nat.div_add_mod c (radix R p)
  rw [he] at hv
  have ht := Nat.mod_lt a (show 0 < radix R p from Nat.succ_pos _)
  have hq : radix R p = Nat.log p R + 1 := rfl
  omega

theorem digit_dvd {j : ℕ} (hi : i ∈ events b n)
    (he : ∀ p ∈ bases b n, blockDigit R p (g i) = blockDigit R p (g j)) :
    g i ∣ Nat.gcd (g i) (g j) * periodMass (bases b n) (fun _ => R) := by
  have hg := (Nat.gcd_pos_of_pos_left (g j) (g_positive i)).ne'
  have hh : periodMass (bases b n) (fun _ => R) ≠ 0 := period_pos.ne'
  apply (Nat.factorization_le_iff_dvd (g_positive i).ne' (mul_ne_zero hg hh)).mp
  apply Finsupp.le_def.mpr
  intro p
  rw [Nat.factorization_mul hg hh,Nat.factorization_gcd (g_positive i).ne' (g_positive j).ne',
    Finsupp.add_apply,Finsupp.inf_apply]
  by_cases hp : p ∈ bases b n
  · apply (digit_order (R:=R) (p:=p) (a:=(g i).factorization p)
      (c:=(g j).factorization p) (he p hp)).trans
    apply Nat.add_le_add_left
    have hd : p^(Nat.log p R) ∣ periodMass (bases b n) (fun _ => R) :=
      dvd_prod_of_mem (fun t => t^(Nat.log t R)) hp
    have hu := (Nat.factorization_le_iff_dvd
      (pow_ne_zero _ (bases_prime hp).1.ne_zero) hh).mpr hd
    simpa only [Nat.factorization_pow_self (bases_prime hp).1] using Finsupp.le_def.mp hu p
  · have ht : (g i).factorization p = 0 := by
      by_cases hv : p.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        exact fun hd => hp (mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
          ⟨hv,hd,(g_positive i).ne'⟩⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ hv
    rw [ht];omega

end ZeroSpacing

