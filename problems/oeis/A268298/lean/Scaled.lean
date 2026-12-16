import RateVal
open Finset OMA.S_oeis_a268298
namespace A268298

def scaledG (t D : ℕ) (z : ℕ × ℕ) := G (t*(z.2*D)) (z.1*D)

lemma abs_scaled_base {A B D : ℕ} (ha : 0 < A) (hb : A < B) (hd : 2 ≤ D) :
    |G (B*D) (A*D)| = (scaledC A B D : ℤ) := by
  have h := Nat.le_mul_of_pos_left D ha
  have h' := Nat.mul_le_mul_right D (show A+1 ≤ B by omega)
  rw [add_mul,one_mul] at h'
  rw [G_F (by omega) (by omega)]
  simp [F,abs_mul,scaledC]

lemma abs_scaled {z : ℕ × ℕ} {t D : ℕ} (ha : 0 < rateA t z)
    (hb : rateA t z < rateB t z) (hd : 2 ≤ D) :
    |scaledG t D z| = (scaledC (rateA t z) (rateB t z) D : ℤ) := by
  unfold rateA rateB at *
  rw [scaledG,← mul_assoc]
  rcases le_total z.1 (t*z.2) with h|h
  · simp only [min_eq_left h,max_eq_right h] at ha hb ⊢
    exact abs_scaled_base ha hb hd
  simp only [min_eq_right h,max_eq_left h] at ha hb ⊢
  rw [G_swap,abs_neg]
  exact abs_scaled_base ha hb hd

lemma scaled_separate {R t D : ℕ} {z y : ℕ × ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hz : z ∈ R.divisorsAntidiagonal) (hy : y ∈ R.divisorsAntidiagonal) (hne : z ≠ y)
    (hd : rateLimit (t*R) R < D) :
    2*(R:ℤ)*|scaledG t D z| < |scaledG t D y| ∨ 2*(R:ℤ)*|scaledG t D y| < |scaledG t D z| := by
  obtain ⟨ha,hb,hq,_⟩ := rate_data h3 ht ht3 hz
  obtain ⟨ha',hb',hq',_⟩ := rate_data h3 ht ht3 hy
  have hd' : 2 ≤ D := (Nat.succ_le_succ (rateLimit_pos _ _)).trans hd
  rw [abs_scaled ha hb hd',abs_scaled ha' hb' hd']
  rcases lt_or_gt_of_ne (mt (rate_injective h3 ht ht3 hz hy) hne) with h|h
  · left;exact_mod_cast rate_sep ha hb hq ha' hb' hq' h hd
  right;exact_mod_cast rate_sep ha' hb' hq' ha hb hq h hd
#print axioms scaled_separate
