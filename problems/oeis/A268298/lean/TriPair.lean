import TriFac
open Finset OMA.S_oeis_a268298
namespace A268298


lemma mag_divides {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (heq : P=d*e) (hne : d ≠ e) :
    mag P (min d e) ≤ P^2 ∨ (mag P (min d e):ℤ) ∣ B d e := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : P=x*y) :
      mag P x ≤ P^2 ∨ (mag P x:ℤ) ∣ B y x := by
    rw [mag_prod hx h]
    rcases eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|h2
    · left
      rw [← Nat.choose_symm (by omega : x-1 ≤ x+1),show x+1-(x-1)=2 by omega]
      have hu : x+1 ≤ P := h.symm ▸ Nat.le_mul_of_pos_left _ hx
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hu (by omega : x+1-1 ≤ P)).trans (by rw [sq]))
    right
    rw [B,F,F,Nat.choose_eq_zero_of_lt (by omega : x < y-1),Nat.cast_zero,mul_zero,sub_zero]
    exact dvd_mul_left _ _
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,show B d e = -B e d by unfold B;ring,dvd_neg]
    exact aux hd h heq
  rw [min_eq_right h.le]
  exact aux he h (heq.trans (mul_comm _ _))

lemma mag_pair_lower {a b P : ℕ} {v w : ℤ} (hp : 0 < P) (h : magClose P a b) (hd : b ≤ 2*a)
    (hv : mag P a ≤ P^2 ∨ (mag P a:ℤ) ∣ v)
    (hw : mag P b ≤ P^2 ∨ (mag P b:ℤ) ∣ w) (hne : v+w≠0) :
    (mag P a:ℤ) ≤ (2*P:ℤ)^(37*(b-a)) * |v+w| := by
  have h0 := h.2.1
  have hp' : 1 ≤ (P:ℤ) := by omega
  have h1 : 1 ≤ |v+w| := by have := abs_pos.mpr hne;omega
  have hl : (4*P:ℤ)*P^2 ≤ (2*P:ℤ)^(37*(b-a)) * |v+w| := by
    calc
      _ ≤ (2*P:ℤ)^3 := by nlinarith [show 0 ≤ (P:ℤ)^3 by positivity]
      _ ≤ _ := by
        rw [← mul_one ((2*P:ℤ)^3)]
        exact mul_le_mul (pow_le_pow_right₀ (by omega) (by omega)) h1 (by decide) (by positivity)
  rcases hv with hv|hv
  · apply le_trans _ hl
    exact le_trans (by exact_mod_cast hv : (mag P a:ℤ) ≤ (P:ℤ)^2)
      (le_mul_of_one_le_left (by positivity) (by omega))
  rcases hw with hw|hw
  · apply le_trans _ hl
    exact_mod_cast h.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ hw)
  obtain ⟨z,hz,hz',hz''⟩ := mag_ratio h hd
  have h2 : (mag P a:ℤ) ∣ (v+w)*z := by
    rw [add_mul]
    apply dvd_add (dvd_mul_of_dvd_left hv _)
    exact dvd_trans (by exact_mod_cast hz'' : (mag P a:ℤ) ∣ mag P b*(z:ℤ)) (mul_dvd_mul hw (dvd_refl _))
  have h3 := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hne (by positivity : (z:ℤ)≠0))) (show (mag P a:ℤ) ∣ |(v+w)*z| by rcases le_total 0 ((v+w)*z) with h|h; rwa [abs_of_nonneg h];rwa [abs_of_nonpos h,dvd_neg])
  rw [abs_mul,Nat.abs_cast,mul_comm] at h3
  apply h3.trans
  gcongr
  exact_mod_cast hz'.trans (Nat.pow_le_pow_left (by omega : P≤2*P) _)

