import Grouping
noncomputable section
namespace Nine
open Real
set_option maxHeartbeats 1000000

def sites (L : ℕ) := 16*L+8

lemma sites_even (L : ℕ) : Even (sites L) := by
  rw [Nat.even_iff]; unfold sites; omega

private lemma negative (t : ℕ) (h : sign t = -1) : t%2=1 ∧ t/8%2=1 := by
  rw [sign_eq,minus_mod] at h
  by_cases he : t%2=0
  · norm_num [he] at h
  by_cases ho : t/8%2=0
  · norm_num [he,ho] at h
  omega

theorem admissible (N : ℕ) (hN : 9 ≤ N) :
    (∀ a b : ℕ, a+b=N → sign a = sign b) ↔ (∃ L : ℕ, 1 ≤ L ∧ N = sites L) := by
  constructor
  · intro h
    have h₁ := negative (N-9) ((h _ 9 (by omega)).trans (by norm_num [sign_eq]))
    have h₂ := negative (N-15) ((h _ 15 (by omega)).trans (by norm_num [sign_eq]))
    exact ⟨N/16, by omega, by unfold sites; omega⟩
  · rintro ⟨L,_,rfl⟩ a b hab
    exact symmetry a b L hab

private lemma P_odd (n : ℕ) : P (2*n+1) = 0 := by
  induction n with
  | zero => norm_num [P]
  | succ n ih =>
    rw [show 2*(n+1)+1=2*n+1+2 by omega, P, ih, mul_zero]

theorem ends (L : ℕ) :
    C 0 (sites L) 0 = 1/2 + (-1:ℝ)^L * delta (sites L) ∧
    C 0 0 (sites L) = 1/2 - (-1:ℝ)^L * delta (sites L) := by
  have hn : sites L ≠ 0 := by unfold sites; omega
  have ht : cos ((sites L:ℝ)*π/2) = 1 := by
    rw [show (sites L:ℝ)*π/2 = ((4*L+2:ℕ):ℝ)*(2*π) by unfold sites; push_cast; ring,
        cos_nat_mul_two_pi]
  have ha : alt 0 (sites L) = -delta (sites L) := by
    unfold delta; rw [alt_eq,alt_eq]; ring
  rw [spectrum L (sites L) 0 (by simp [sites]),spectrum L 0 (sites L) (by simp [sites]),
    ha,ht]
  simp [hn,delta,sub_eq_add_neg]

private lemma bound (L a b : ℕ) (h : a+b=sites L) :
    P (sites L)*‖Z 0 a b‖ ≤ (1/2+delta (sites L)) * (P a * P b) := by
  have hn : sites L ≠ 0 := by unfold sites; omega
  have hd := (delta_bounds _ hn).1
  have hp : 0 < P (sites L) := by
    rw [show sites L=2*(8*L+4) by unfold sites; omega]; apply P_even
  have he : |(-1:ℝ)^L*delta (sites L)|=delta (sites L) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow,one_mul,abs_of_pos hd]
  simp only [Z, Complex.norm_real, Real.norm_eq_abs]
  by_cases ha : a=0
  · subst a; rw [zero_add] at h; subst b
    rw [(ends L).2,P,one_mul,mul_comm (1/2+delta _)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (abs_sub _ _).trans (by rw [he,abs_of_pos (by norm_num : (0:ℝ)<1/2)])
  by_cases hb : b=0
  · subst b; rw [add_zero] at h; subst a
    rw [(ends L).1,P,mul_one,mul_comm (1/2+delta _)]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (abs_add_le _ _).trans (by rw [he,abs_of_pos (by norm_num : (0:ℝ)<1/2)])
  rw [spectrum L a b h,zero_pow hb,zero_pow ha,zero_add,zero_div,zero_add]
  rcases Nat.even_or_odd b with heven|hodd
  · obtain ⟨v,rfl⟩ := even_iff_two_dvd.mp heven
    have hae : 2 ∣ a := by unfold sites at h; omega
    obtain ⟨u,rfl⟩ := hae
    have ht := interior_bound u v (by omega) (by omega)
    rw [show 2*(u+v)=sites L by omega] at ht
    rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      hp.le).trans (ht.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (P_even _).le (P_even _).le)
  · obtain ⟨v,rfl⟩ := hodd
    rw [show (((2*v+1:ℕ):ℝ)*π/2)=π/2+v*π by push_cast; ring,cos_add_nat_mul_pi,
      cos_pi_div_two,P_odd]
    simp

/-- Set of squared overlaps of arbitrary normalized complex product bras. -/
def scores (N : ℕ) : Set ℝ :=
  {z | ∃ l : List (ℂ × ℂ), l.length = N ∧ (∀ p ∈ l, unitP p) ∧ z = ‖amp l 0‖^2}

def EG (N : ℕ) := 1 - sSup (scores N)

def witness (L : ℕ) : List (ℂ × ℂ) :=
  List.replicate (sites L) (if Even L then (1,0) else (0,1))

theorem attained (L : ℕ) :
    amp (witness L) 0 = ((1/2+delta (sites L) : ℝ) : ℂ) := by
  rw [transform]
  unfold witness
  split_ifs with h
  · rw [(endpoint _ _).1]
    simp only [Z,(ends L).1,h.neg_one_pow,one_mul]
  · rw [(endpoint _ _).2]
    have hh := Nat.not_even_iff_odd.mp h
    simp [Z,(ends L).2,hh.neg_one_pow]

theorem optimum (L : ℕ) :
    IsGreatest (scores (sites L)) ((1/2+delta (sites L))^2) := by
  have hd := (delta_bounds (sites L) (by unfold sites; omega)).1
  have hm : 0 ≤ 1/2+delta (sites L) := by linarith
  constructor
  · refine ⟨witness L, by simp [witness], ?_, ?_⟩
    · intro p hp
      rw [witness,List.mem_replicate] at hp
      rw [hp.2]
      split <;> simp [unitP]
    · rw [attained,Complex.norm_real,Real.norm_of_nonneg hm]
  · rintro z ⟨l,hl,hu,rfl⟩
    apply (sq_le_sq₀ (norm_nonneg _) hm).mpr
    rw [transform]
    have h : sites L=2*(8*L+4) := by unfold sites; omega
    apply comparison (Z 0) l hu (8*L+4) (hl.trans h) _ hm
    rw [← h]
    exact bound L

theorem exact_value (L : ℕ) : EG (sites L) = 1-(1/2+delta (sites L))^2 := by
  rw [EG,(optimum L).csSup_eq]

theorem conjecture (L : ℕ) :
    3/4-lambda29 (sites L)-lambda29 (sites L)^2 < EG (sites L) := by
  rw [grouping _ (sites_even L),exact_value]
  obtain ⟨hd,h⟩ := delta_bounds (sites L) (by unfold sites; omega)
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < lam (sites L) + delta (sites L) by linarith)]

#print axioms Nine.exact_value
#print axioms Nine.conjecture
#print axioms Nine.attained
#print axioms Nine.admissible
end Nine
