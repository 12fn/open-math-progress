import Weights
open Finset
namespace Fast
noncomputable section

structure Shape (q : ℕ → ℝ) (n : ℕ) : Prop where
  pos : ∀ i < n, 0 < q i
  ratio : ∀ i j, i ≤ j → j+1 < n → q (j+1)/q j ≤ q (i+1)/q i

variable {q : ℕ → ℝ} {n : ℕ}

lemma Shape.lag (s : Shape q n) (a i d : ℕ) (hai : a ≤ i) (hi : i+d < n) :
    q (i+d)/q i ≤ q (a+d)/q a := by
  induction d with
  | zero => simp [ne_of_gt (s.pos i hi), ne_of_gt (s.pos a (by omega))]
  | succ d ih =>
    have h := mul_le_mul (s.ratio (a+d) (i+d) (by omega) hi) (ih (by omega))
      (div_nonneg (s.pos _ (by omega)).le (s.pos _ (by omega)).le)
      (div_nonneg (s.pos _ (by omega)).le (s.pos _ (by omega)).le)
    rwa [div_mul_div_cancel₀ (s.pos (i+d) (by omega)).ne',
         div_mul_div_cancel₀ (s.pos (a+d) (by omega)).ne'] at h

lemma Shape.fall (s : Shape q n) {x y z : ℕ} (h : x ≤ y) (k : y ≤ z)
    (hz : z < n) (hxy : q y < q x) : q z ≤ q y := by
  have step : ∀ l, y ≤ l → l+1 < n → q (l+1) ≤ q l := by
    intro l yl ln
    by_contra! hl
    have hinc : ∀ u, x ≤ u → u ≤ y → q x ≤ q u := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ u hu ih =>
        intro h'
        apply (ih (by omega)).trans
        have r := s.ratio u l (by omega) ln
        exact (one_le_div (s.pos u (by omega))).mp
          (((one_le_div (s.pos l (by omega))).mpr hl.le).trans r)
    exact hxy.not_ge (hinc y h le_rfl)
  induction z, k using Nat.le_induction with
  | base => exact le_rfl
  | succ l yl ih => exact (step l yl hz).trans (ih (by omega))

lemma pairAlg {p t r u : ℝ} (hp : 0 < p) (ht : 0 < t) (hr : 0 < r) (hu : 0 < u)
    (h : r ≤ u) (H : 1 < r → p*r ≤ t) (K : u < 1 → t ≤ p*u) :
    -(p*(1-r)) ≤ t*(1-1/u) := by
  rcases lt_or_ge 1 r with h1 | h1
  · calc
      _ = p*r*(1-1/r) := by field_simp; ring
      _ ≤ t*(1-1/u) := mul_le_mul (H h1)
        (sub_le_sub_left (one_div_le_one_div_of_le hr h) _)
        (sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le one_pos h1.le)) ht.le
  · rcases lt_or_ge u 1 with h2 | h2
    · calc
        _ ≤ -(p*(1-u)) := neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hp.le)
        _ = p*u*(1-1/u) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonpos_right (K h2)
          (sub_nonpos.mpr (by simpa using one_div_le_one_div_of_le hu h2.le))
    · exact (neg_nonpos.mpr (mul_nonneg hp.le (sub_nonneg.mpr h1))).trans
        (mul_nonneg ht.le (sub_nonneg.mpr (by simpa using one_div_le_one_div_of_le one_pos h2)))

def X (q : ℕ → ℝ) (d : ℕ) (p : ℕ × ℕ) := q p.1 * (1-q (p.2+d)/q p.2)
def Y (q : ℕ → ℝ) (d : ℕ) (p : ℕ × ℕ) := q (p.2+d) * (1-q p.1/q (p.1+d))

lemma Shape.pair (s : Shape q n) {d a i b j : ℕ} (hi : i+d < n)
    (ba : b ≤ a) (aj : a ≤ j) (ji : j ≤ i) :
    -X q d (a,i) ≤ Y q d (b,j) := by
  have p := s.pos a (by omega)
  have t := s.pos (j+d) (by omega)
  have pi := s.pos i (by omega)
  have pb := s.pos b (by omega)
  have r := div_pos (s.pos _ hi) pi
  have u := div_pos (s.pos (b+d) (by omega)) pb
  simp only [X,Y]
  rw [← one_div_div (q (b+d)) (q b)]
  apply pairAlg p t r u (s.lag b i d (by omega) hi)
  · intro h
    have lt := (one_lt_div pi).mp h
    have pai : q a ≤ q i := le_of_not_gt fun hh =>
      lt.not_ge (s.fall (by omega : a ≤ i) (by omega) hi hh)
    have l : q a * (q (i+d)/q i) ≤ q (a+d) := by
      rw [mul_comm]
      exact (le_div_iff₀ p).mp (s.lag a i d (by omega) hi)
    have l' : q a * (q (i+d)/q i) ≤ q (i+d) := by
      exact (mul_le_mul_of_nonneg_right pai r.le).trans_eq (by field_simp)
    by_contra! bad
    exact (bad.trans_le l').not_ge
      (s.fall (by omega : a+d ≤ j+d) (by omega) hi (bad.trans_le l))
  · intro h
    have lt := (div_lt_one pb).mp h
    have z := s.fall (by omega : b ≤ b+d) (by omega : b+d ≤ a+d) (by omega) lt
    have z' := s.fall (by omega : b ≤ a+d) (by omega : a+d ≤ j+d) (by omega) (z.trans_lt lt)
    rw [mul_comm]
    exact z'.trans ((div_le_iff₀ p).mp (s.lag b a d ba (by omega)))
