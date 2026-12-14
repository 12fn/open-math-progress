import PackMany
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

variable {b n s D m e U A : ℕ}

theorem span_gcd (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    {i j : ℕ} (hi : i ∈ events b n) (hj : j ∈ events b n) (hne : i ≠ j) :
    Nat.gcd (g i) (g j) ≤ D := by
  let r := Nat.gcd (g i) (g j)
  by_cases hr : r=1
  · exact hr.le.trans hd
  have hp := Nat.minFac_prime hr
  have ha := Nat.gcd_dvd_left (g i) (g j)
  have hb := Nat.gcd_dvd_right (g i) (g j)
  have h₁ := (Nat.minFac_dvd r).trans ha
  have h₂ := (Nat.minFac_dvd r).trans hb
  have hu : r.minFac ∈ bases b n :=
    mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hp,h₁,(g_positive i).ne'⟩⟩
  rcases lt_or_gt_of_ne hne with h|h
  · have : j ≤ i + D := hs _ hu i hi j hj h₁ h₂
    have := spacing_dvd ha hb h
    omega
  · have : i ≤ j + D := hs _ hu j hj i hi h₂ h₁
    have := spacing_dvd hb ha h
    omega

theorem period_limit (hd : 1 ≤ D) (hb : (bases b n).card ≤ s) :
    periodMass (bases b n) (fun _ => D) ≤ D^s := by
  apply le_trans (b:=∏ _p ∈ bases b n, D)
  · exact prod_le_prod' fun p _ => Nat.pow_log_le_self p (by omega : D ≠ 0)
  · rw [prod_const];exact Nat.pow_le_pow_right hd hb

theorem span_power (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hb : (bases b n).card ≤ s) {S : Finset ℕ} (hm : S.card=m)
    (hf : ∀ i ∈ S, i ∈ events b n ∧ i ∉ singled b n (fun _ => D))
    (hu : ∀ i ∈ S, U ≤ g i) (e : ℕ) :
    U^(m*(2*e)) ≤ D^(s*(e*(e+1))+(m-1)*m) := by
  have hh := pack_many (e:=e) (M:=periodMass (bases b n) (fun _ => D))
    period_pos.ne' hm (fun i hi => retained_dvd (hf i hi).1 (hf i hi).2) hu
    (fun i hi j hj => span_gcd hs hd (hf i hi).1 (hf j hj).1)
  apply hh.trans
  rw [pow_add,pow_mul D s]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (period_limit hd hb) _)


def aboveSize (b n A : ℕ) := (events b n).filter (fun i => A < g i)

theorem span_bound (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hb : (bases b n).card ≤ s) (hm : 0 < m) (he : 0 < e)
    (ha : D^(s*(e*(e+1))+(m-1)*m) ≤ A^(m*(2*e))) :
    (aboveSize b n A).card < s+m := by
  let F := aboveSize b n A
  let V := singled b n (fun _ => D)
  have hv : V.card ≤ s := (singled_card hs).trans hb
  have hq : F.card ≤ (F \ V).card + V.card := card_le_card_sdiff_add_card
  change F.card < _
  by_contra! hh
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (by omega : m ≤ (F \ V).card)
  have hu (i) (hi : i ∈ S) : i ∈ events b n ∧ A < g i ∧ i ∉ V := by
    obtain ⟨hf,hv⟩ := mem_sdiff.mp (hS hi)
    exact ⟨(mem_filter.mp hf).1,(mem_filter.mp hf).2,hv⟩
  have ht := span_power (U:=A+1) hs hd hb hc
    (fun i hi => ⟨(hu i hi).1,(hu i hi).2.2⟩) (fun i hi => (hu i hi).2.1) e
  exact not_lt_of_ge (ht.trans ha) (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by positivity))

theorem above_kept (h : b < n) : kept (aboveSize b n A) b n ≤ K b n * A := by
  apply kept_cap h
  intro i hi hn
  exact le_of_not_gt fun hu => hn (mem_filter.mpr ⟨hi,hu⟩)

end ZeroSpacing

