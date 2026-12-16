import Bexcept
namespace OMA.A277312
open Finset Filter ArithmeticFunction

lemma Sound.logsum {l : ℕ} [NeZero l] (hl : l.Prime) {Q : ℝ} (hq : 2 ≤ Q)
    (h : Sound Q l) {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2) (ht : s ≤ testPoint Q) :
    Real.log (1/(s-1)) - (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) ≤
      ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (s:ℂ)‖ := by
  classical
  let A := univ.erase (1 : DirichletCharacter ℂ l)
  have hQ : 0 < Q := by linarith
  have hb (χ : DirichletCharacter ℂ l) (hχ : χ ∈ A) :
      -(12*Real.log Q) ≤ Real.log ‖LSeries (fun n : ℕ => χ n) (s:ℂ)‖ := by
    have hu := Real.log_le_log (by positivity : 0 < 1/Q^12) (h χ (mem_erase.mp hχ).1 s hs ht)
    rw [one_div,Real.log_inv,Real.log_pow] at hu
    norm_num only [Nat.cast_ofNat] at hu
    exact hu
  have hu := sum_le_sum hb
  rw [sum_const,nsmul_eq_mul] at hu
  have hcard : (A.card:ℝ) ≤ (↑(l-1:ℕ):ℝ) := by
    have hh := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ l
    rw [Nat.card_eq_fintype_card,Nat.totient_prime hl] at hh
    exact_mod_cast ((card_le_univ A).trans_eq hh)
  have hle := mul_le_mul_of_nonneg_right hcard
    (show 0 ≤ 12*Real.log Q from mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
  unfold A at hu hle
  linarith only [Erdos980Mertens.principal_lb hl s hs hs',hu,hle]

lemma Sound.mertens {l X : ℕ} (hl : l.Prime) {Q : ℝ} (hq : 2 ≤ Q)
    (h : Sound Q l) (hx : 3 ≤ X) (hsize : Q^16 ≤ Real.log X) :
    Real.log (Real.log X) / l - (15 + 12 * Real.log Q) ≤
      ∑ p ∈ (Nat.primesLE X).filter (fun p => p%l=1), (1:ℝ)/p := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have h0 : 0 < Q := by linarith
  have hg := Erdos980Mertens.mertens_of_estimate hl
    (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) X (by exact_mod_cast hx) (by
      intro s hs hs' he
      refine h.logsum hl hq hs hs' ?_
      rw [he,testPoint]
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hsize) _)
  rw [Nat.floor_natCast] at hg
  have h1 : 1 ≤ ((l-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ l-1 by have := hl.two_le; omega)
  have h2 : (0:ℝ) < ((l-1:ℕ):ℝ) := by linarith
  have h3 : Real.log (Real.log X) / l ≤ 1 / (↑(l-1:ℕ):ℝ) * Real.log (Real.log X) := by
    rw [one_div,inv_mul_eq_div]
    apply div_le_div_of_nonneg_left _ h2 (by exact_mod_cast Nat.sub_le l 1)
    exact Real.log_nonneg ((one_le_pow₀ (show 1 ≤ Q by linarith)).trans hsize)
  have h4 : (Real.log 2 + ((l-1:ℕ):ℝ)*(12*Real.log Q)) / ((l-1:ℕ):ℝ) ≤
      1 + 12 * Real.log Q := by
    rw [div_le_iff₀ h2]
    linarith [Real.log_two_lt_d9]
  exact le_trans (by linarith only [h3,h4]) hg

lemma single_exception {Q : ℝ} (hq : 2 ≤ Q) :
    ∃ e : ℕ, ∀ l : ℕ, l.Prime → (l:ℝ) ≤ Q → l ≠ e → Sound Q l := by
  by_cases h : ∃ e : ℕ, e.Prime ∧ (e:ℝ) ≤ Q ∧ ¬ Sound Q e
  · obtain ⟨e,he,hQ,hn⟩ := h
    refine ⟨e,fun l hl hle hne => ?_⟩
    have : NeZero e := ⟨he.ne_zero⟩
    have : NeZero l := ⟨hl.ne_zero⟩
    exact (one_sound hq hle hQ ((Nat.coprime_primes hl he).mpr hne)).resolve_right hn
  exact ⟨0,fun l hl hle _ => by_contra fun h' => h ⟨l,hl,hle,h'⟩⟩

#print axioms Sound.mertens
#print axioms single_exception
