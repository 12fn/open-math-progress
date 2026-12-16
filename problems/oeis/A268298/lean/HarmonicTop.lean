import HarmonicPeriod
open Finset OMA.S_oeis_a268298
namespace A268298

lemma harmonic_length (N : ℕ) (hN : 23 ≤ N) :
    ∃ w L : ℕ, 23 ≤ L ∧ L ≤ 68 ∧ 3^w*L ≤ N ∧ N < 3^w*(L+1) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ 68
    · exact ⟨0,N,hN,h,by simp,by simp⟩
    obtain ⟨w,L,hl,hu,h1,h2⟩ := ih (N/3) (by omega) (by omega)
    refine ⟨w+1,L,hl,hu,?_,?_⟩ <;> rw [pow_succ',mul_assoc] <;> omega

theorem harmonic_top {p k r d : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hr : d < r) (ht : 27*p^(r-1) ≤ 3^(k+1)) (hu : 3^(k+1) < p^r)
    (he : ¬3 ∣ p^r+1) (ha : (r-1)/d ≠ 2 ∧ (r-1)/d ≠ 7 ∧ (r-1)/d ≠ 22) :
    a (3^k*p^r) ≠ 1 := by
  let N := (r-1)/d
  have hN : 0 < N := Nat.div_pos (by omega) hd
  obtain ⟨w,L,hl,hL,hg,h1,h2⟩ : ∃ w L : ℕ, 0 < L ∧ L ≤ 68 ∧
      (L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) ∧ 3^w*L ≤ N ∧ N < 3^w*(L+1) := by
    by_cases h : 23 ≤ N
    · obtain ⟨w,L,hl,hL,h1,h2⟩ := harmonic_length N h
      exact ⟨w,L,by omega,hL,by omega,h1,h2⟩
    exact ⟨0,N,hN,by omega,ha,by simp,by simp⟩
  have hlow := (Nat.le_div_iff_mul_le hd).mp h1
  have hhigh := (Nat.div_lt_iff_lt_mul hd).mp h2
  rw [mul_comm _ d,← mul_assoc] at hlow hhigh
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  apply harmonic_period (w:=w) hp hp3 ho hd hd1 hd2 rfl hl hL hg (by omega)
    ((Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp.pos hlow)).trans ht)
  · intro i hi hir
    rw [show i=r by omega,Nat.sub_self,pow_zero,mul_one]
    exact odd_step hto ho.pow hu
  intro i _ hir
  rcases hir.eq_or_lt with rfl|h
  · have h1 := one_lt_pow₀ hp.one_lt hd.ne'
    have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    exact .inr (fun h => he ((dvd_pow_self 3 (by omega : padicValNat 3 (p^d-1)+w ≠ 0)).trans h))
  left
  have hh := Nat.pow_le_pow_right hp.pos (by omega : i ≤ r-1)
  have := pow_pos hp.pos i
  have hp0 := hp.pos
  exact (odd_step ho.pow hto (by omega)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
#print axioms harmonic_top
