import V9
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}
theorem sub_core (n H : ℕ) : core n H ⊆ range H := by
  intro i hi; simp only [core,mem_filter] at hi;exact hi.1


def balanced (n r i : ℕ) := ∃ p q, p.Prime ∧ q.Prime ∧ p%8=7 ∧ q%8=7 ∧
    r^23 < p ∧ p < q ∧ q < r^26 ∧ Sift.residual n i = p*q

theorem Bare.double (hb : Bare n r) (hw : (2*r^12)^4 ≤ n) (hm : 8*n+1 ≤ r^49) (hr : 1 < r)
    (hi : i ∈ sift n 1 (r^23) (core n (r^12))) (hf : ¬∃ y, P n (point n i) y) :
    balanced n r i := by
  obtain ⟨ht,hs⟩ := mem_filter.mp hi
  have h₀ := mem_range.mp ((sub_core _ _) ht)
  have h₁ : i ∈ clean n (r^23) (r^12) := clean_spec.mpr
    ⟨h₀,fun q hq => hs q hq (mem_primes.mp hq).1.ne_one⟩
  have h₂ : 8*n+1 < (r^23)^4 := by
    rw [← pow_mul];exact hm.trans_lt (Nat.pow_lt_pow_right hr (by decide))
  obtain ⟨p,q,t,hp,hq,hp',hq',hl,hlt,he,hpos,_,_⟩ := LastPair.pair_of_miss hw h₁ h₂ hf
  have hv := (RedLog.residual_le n i).trans hm
  rw [he] at hv
  have h₃ : t ≤ r^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < r^23*r^23 by positivity)
    rw [← pow_add,← pow_add,pow_add r 23 23]
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul hl.le (hl.trans hlt).le)).trans hv
  have ht' : t=1 := by
    by_contra hh
    exact hb.none hw ht (Nat.minFac_prime hh)
      ((Nat.minFac_le hpos).trans h₃) ((Nat.minFac_dvd t).trans ⟨p*q,by rw [mul_comm,he]⟩)
  rw [ht',mul_one] at he hv
  obtain ⟨h₄,h₅⟩ := sevens hw h₀ hf he hp hq hp' hq'
  refine ⟨p,q,hp,hq,h₄,h₅,hl,hlt,?_,he⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (r^23))
  rw [← pow_add]
  exact (Nat.mul_lt_mul_of_pos_right hl hq.pos).trans_le hv

def Rare (n r : ℕ) := Bare n r ∧ ∃ T : Finset ℕ, T ⊆ core n (r^12) ∧
    r^10 ≤ 3125*(T.card+1) ∧ (∀ i ∈ T, balanced n r i) ∧
    ∀ i ∈ T, ∀ j ∈ T, ∀ p : ℕ, p.Prime → p ∣ Sift.residual n i → p ∣ Sift.residual n j → i=j

theorem Bare.force (hb : Bare n r) (hw : (2*r^12)^4 ≤ n)
    (hm : 8*n+1 ≤ r^49) (hy : Ready Y r) (hr : 100000 ≤ r)
    (ht : Mesh.tax 50 ≤ r) (hf : ¬GoalAt n) :
    Excess n 1 r (core n (r^12)) ∨ Rare n r := by
  by_cases he : Excess n 1 r (core n (r^12))
  · exact .inl he
  have hl := core_big hm ht (by omega)
  have h₀ : 100000*r^2 ≤ r^10 := by
    exact (Nat.mul_le_mul_right (r^2) (hr.trans (Nat.le_self_pow (by decide : 8 ≠ 0) _))).trans_eq
      (pow_add _ 8 2).symm
  have h₁ := bands hy (by omega) ((h₀.trans hl).trans_eq (congrArg card (hb.start hw)).symm) he
  rw [hb.start hw] at h₁
  obtain ⟨T,hT,hc,hh⟩ := misses_subset (sift n 1 (r^23) (core n (r^12))) hf
  have h₂ (i : ℕ) (hi : i ∈ T) := hb.double hw hm (by omega) (hT hi) (hh i hi)
  have h₃ : T ⊆ core n (r^12) := hT.trans (filter_subset ..)
  refine .inr ⟨hb,T,h₃,by omega,h₂,?_⟩
  intro i hi j hj p hp hpi hpj
  obtain ⟨a,b,ha,hb,ha',hb',hu,hv,_,h⟩ := h₂ i hi
  have h₄ : p%4=3 ∧ r^23 < p := by
    rw [h] at hpi
    rcases hp.dvd_mul.mp hpi with h|h
    · rw [(Nat.prime_dvd_prime_iff_eq hp ha).mp h];omega
    · rw [(Nat.prime_dvd_prime_iff_eq hp hb).mp h];omega
  have h₅ : 4*r^12 ≤ p := by
    refine le_trans ?_ h₄.2.le
    rw [show 23=11+12 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((by omega : 4 ≤ r).trans (Nat.le_self_pow (by decide) _))
  have h₆ : T ⊆ range (r^12) := h₃.trans (sub_core _ _)
  exact Rows5.unique_hit (mem_primes.mpr ⟨hp,h₄.1,le_rfl⟩) hw h₅ (h₆ hi) (h₆ hj) hpi hpj


end
end A262954.Shorten
