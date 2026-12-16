import D21
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K Y m r : ℕ}

theorem family_bound (s : Setup A N K Y) (T : Finset ℕ)
    (ht : ∀ q ∈ T, 0 < q ∧ tax q ≤ 1/8)
    (hM : m = ∏ q ∈ T, q) (hv : Y^40*m ≤ N) (r : ℕ) :
    (7/8:ℝ)^T.card*(bucket A m r).card*m*(factor K*log Y^2) ≤ 16*N := by
  have hm : 0 < m := hM.symm ▸ prod_pos (fun q hq => (ht q hq).1)
  obtain ⟨D,hd,he,hc⟩ := thin_family (quotient A m r) T (fun q hq => (ht q hq).2)
  have hb := quotient_bound s hm hv hd (by
    intro p hp
    obtain ⟨hp',hp'',_⟩ := Nat.mem_primeFactors.mp hp
    rw [hM] at hp''
    obtain ⟨q,hq,h⟩ := hp'.prime.exists_mem_finset_dvd hp''
    exact he q hq p (Nat.mem_primeFactors.mpr ⟨hp',h,(ht q hq).1.ne'⟩))
  rw [(quotient_info s.ha r (m := m)).2.1] at hc
  have := factor_pos K
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m))
    (by positivity)).trans hb

theorem spread_one (s : Setup A N K Y) (hm : 0 < m) (hv : Y^40*m ≤ N)
    (he : tax m ≤ 1/2) (r : ℕ) :
    ((bucket A m r).card:ℝ)*m*(factor K*log Y^2) ≤ 32*N := by
  obtain ⟨D,hd,hg,hc⟩ := thin_single (quotient A m r) m
  have hb := quotient_bound s hm hv hd hg
  rw [(quotient_info s.ha r (m := m)).2.1] at hc
  have := factor_pos K
  have hs : ((bucket A m r).card:ℝ) ≤ 2*D.card := by
    linarith only [hc,mul_le_mul_of_nonneg_right he
      (Nat.cast_nonneg (α := ℝ) (bucket A m r).card)]
  linarith only [hb,mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ m*(factor K*log Y^2) by positivity)]

end A239428.Classes
