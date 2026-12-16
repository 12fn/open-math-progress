import Vanishing
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def Good (q : ℕ) := Squarefree q ∧ ∀ p : ℕ, p.Prime → p ∣ q → 5 ≤ p

lemma Good.pos {q : ℕ} (h : Good q) : 0 < q := Nat.pos_of_ne_zero h.1.ne_zero

lemma Good.odd {q : ℕ} (h : Good q) : q.Coprime 8 := by
  have h2 : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
      have := h.2 _ Nat.prime_two hd
      omega
  exact h2.symm.pow_right 3

lemma Good.down {q d : ℕ} (h : Good q) (hd : d ∣ q) : Good d :=
  ⟨h.1.squarefree_of_dvd hd,fun p hp hh => h.2 p hp (dvd_trans hh hd)⟩

lemma Good.roots {q : ℕ} (h : Good q) (n : ℕ) :
    (rootsAt n q).card ≤ q.divisors.card ^ 2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases e : q = 1
    · simp [e,roots_one]
    have hp := Nat.minFac_prime e
    have hd := Nat.minFac_dvd q
    have hp5 := h.2 _ hp hd
    generalize q.minFac = p at *
    obtain ⟨d,rfl⟩ := hd
    have h0 := h.pos
    have hl : d < p*d := by nlinarith
    have hc := (Nat.squarefree_mul_iff.mp h.1).1
    rw [roots_crt hc,hc.card_divisors_mul,hp.divisors,
      card_insert_of_notMem (by simp [hp.ne_one.symm]),card_singleton,mul_pow]
    exact Nat.mul_le_mul (roots_bound hp hp5) (ih d hl (h.down (dvd_mul_left _ _)))

def Tau (M t : ℕ) := ∀ d ∈ Icc 1 M, d.divisors.card ≤ t

lemma resid_bound {M t q : ℕ} (ht : Tau M t) (hq : Good q) (hl : q ≤ M)
    (X n : ℕ) : |resid X q n| ≤ (t:ℝ)^3 := by
  have h0 := hq.pos
  rw [resid,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q by positivity),div_le_iff₀ (by positivity),mul_comm ((t:ℝ)^3)]
  apply (signed_segment_bound ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [ramCost,Nat.sum_divisorsAntidiagonal (fun a b => ((rootsAt n a).card:ℝ)/b)]
  apply (sum_le_sum (g := fun _ => (t:ℝ)^2) ?_).trans
  · rw [sum_const,nsmul_eq_mul,pow_succ' _ 2]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht q (mem_Icc.mpr ⟨h0,hl⟩)) (by positivity)
  intro d hd
  have h1 := Nat.pos_of_mem_divisors hd
  have hh := (Nat.mem_divisors.mp hd).1
  have h2 := Nat.le_of_dvd h0 hh
  apply (div_le_self (by positivity) (by exact_mod_cast Nat.div_pos h2 h1)).trans
  exact_mod_cast ((hq.down hh).roots n).trans (Nat.pow_le_pow_left
    (ht d (mem_Icc.mpr ⟨h1,h2.trans hl⟩)) 2)


end
end A270706.Level
