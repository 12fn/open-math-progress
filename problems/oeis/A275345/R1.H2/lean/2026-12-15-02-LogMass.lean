import MassG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section


lemma power_double {m k : ℕ} (hm : 0 < m) (hk : 2*k ≤ m+1) :
    (m+1)^k ≤ 2*m^k := by
  have hh := reverse_bernoulli (m := m) (k := k) hm
  have he : 2*(k:ℝ) ≤ m+1 := by exact_mod_cast hk
  have ha : ((m:ℝ)+1)^k ≤ 2*(m:ℝ)^k := by
    apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ ((m:ℝ)+1)^k by positivity)]
  exact_mod_cast ha

lemma log_mass_base {g G : ℕ} (hg : 0 < g) (hG : 0 < G) (he : g ≤ 2^G) :
    2 * (522*g*(512*g*G)^2)^(9*g) < 2^(512*g*G) := by
  have h1 : G ≤ 2^G := (Nat.lt_two_pow_self).le
  have hb : 522*g*(512*g*G)^2 ≤ 2^(28+5*G) := by
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (show 522 ≤ 2^10 by decide) he)
      (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul (show 512 ≤ 2^9 by decide) he) h1) _))
    rw [← pow_add,← pow_add,← pow_add,← pow_mul,← pow_add]
    exact le_of_eq (by congr 1;ring)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  rw [← pow_mul,← pow_succ']
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr
  nlinarith [Nat.le_mul_of_pos_right g hG]

lemma log_mass_ind {g G L : ℕ} (hg : 0 < g) (hG : 0 < G)
    (he : g ≤ 2^G) (hl : 512*g*G ≤ L) :
    2 * (522*g*L^2)^(9*g) < 2^L := by
  induction L, hl using Nat.le_induction with
  | base => exact log_mass_base hg hG he
  | succ m hm ih =>
    have hh := Nat.le_mul_of_pos_right (512*g) hG
    have hp := power_double (m := m) (k := 2*(9*g)) (by omega) (by omega)
    rw [mul_pow,← pow_mul] at ih ⊢
    rw [pow_succ' (2:ℕ) m]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)) ?_
    rw [mul_left_comm _ 2 (m^_),← mul_assoc 2 _ (m^_),mul_comm _ (m^_)] <;>
      nlinarith



lemma mass_log {g d n : ℕ} (hd : 0 < d) (hg : 0 < g)
    (hc : n ≤ 6 + 81*g*(Nat.log 2 d+1)^2) (hb : d ≤ (6*n)^(9*g)) :
    Nat.log 2 d + 1 < 512*g*(Nat.log 2 g+1) := by
  let L := Nat.log 2 d+1
  let G := Nat.log 2 g+1
  have hl : 0 < L := Nat.succ_pos _
  have hh : 0 < g*L^2 := by positivity
  have he : 6*n ≤ 522*g*L^2 := by
    change n ≤ 6 + 81*g*L^2 at hc
    rw [mul_assoc] at hc ⊢
    omega
  by_contra! hge
  have ht := log_mass_ind hg (Nat.succ_pos (Nat.log 2 g))
    (Nat.lt_pow_succ_log_self (by decide) _).le hge
  apply ht.not_ge
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self 2 hd.ne').trans
    (hb.trans (Nat.pow_le_pow_left he _)))

def degreeCap (g : ℕ) : ℕ := 2^(512*g*(Nat.log 2 g+1))

variable {s t : Multiset ℕ} {u : ℝ}

lemma MatchAt.log_degree (h : MatchAt s t u) :
    Nat.log 2 s.sum + 1 <
      512*(minpoly ℤ u).natDegree*(Nat.log 2 (minpoly ℤ u).natDegree+1) := by
  have hd := h.degree_bounds
  have hu : 0 < (minpoly ℤ u).natDegree := by omega
  rcases h.large_part with hl|hl
  · exact mass_log (by omega) hu h.card_limit (h.mass_bound hl)
  · rw [h.hd]
    exact mass_log (by rw [← h.hd];omega) hu h.flip.card_limit (h.flip.mass_bound hl)

lemma MatchAt.degree_cap (h : MatchAt s t u) :
    s.sum < degreeCap (minpoly ℤ u).natDegree := by
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
  exact Nat.pow_le_pow_right (by decide) h.log_degree.le

lemma bounded_degree (g : ℕ) :
    ∃ N, ∀ (s t : Multiset ℕ) (u : ℝ), MatchAt s t u → (minpoly ℤ u).natDegree ≤ g →
      s.sum < N := by
  refine ⟨degreeCap g,fun s t u h hg => h.degree_cap.trans_le ?_⟩
  unfold degreeCap
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hg)
    (Nat.add_le_add_right (Nat.log_mono_right hg) _))

end
end Granvik
