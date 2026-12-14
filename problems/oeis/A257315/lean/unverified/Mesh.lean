import Capped
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}

def divisions (l n : ℕ) := 4*l*(n+1)
noncomputable def tick (H : ℝ) (l n j : ℕ) := (j:ℝ)*H / divisions l n

lemma divisions_pos (hl : 2 ≤ l) (n : ℕ) : 0 < divisions l n := by
  unfold divisions
  positivity

lemma tick_le (hh : 0 < H) (hl : 2 ≤ l) (hj : j < divisions l n) :
    tick H l n j ≤ H := by
  have hd : 0 < (divisions l n : ℝ) := by exact_mod_cast divisions_pos hl n
  rw [tick,div_le_iff₀ hd,mul_comm H]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) hh.le

lemma tick_between (hl : 2 ≤ l) (hh : 0 < H) (hu : R ≤ H) (hr : H < 2*l*R)
    (hj : (n+1:ℝ)*J ≤ n*R) (hj0 : 0 ≤ J) :
    ∃ j < divisions l n, J ≤ tick H l n j ∧ tick H l n j < R := by
  have hd : 0 < (divisions l n : ℝ) := by exact_mod_cast divisions_pos hl n
  have hd' : (divisions l n : ℝ) = 4*l*(n+1) := by simp [divisions]
  have hgap : (n+1:ℝ)*(R-J) ≥ R := by linarith
  have hsp : H < (divisions l n : ℝ)*(R-J) := by
    rw [hd']
    linarith [mul_le_mul_of_nonneg_left hgap (show (0:ℝ) ≤ 4*l by positivity)]
  let x := (divisions l n : ℝ)*J / H
  let j := ⌊x⌋₊+1
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hd.le hj0) hh.le
  have h1 : x ≤ j := by
    rw [show j = ⌊x⌋₊+1 by rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h2 : (j:ℝ) ≤ x + 1 := by
    rw [show j = ⌊x⌋₊+1 by rfl,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hx) _
  have h3 := (div_le_iff₀ hh).mp h1
  have h4 : (j:ℝ)-1 ≤ x := by linarith
  have h5 := (le_div_iff₀ hh).mp h4
  have h6 : (j:ℝ)*H < R * (divisions l n : ℝ) := by linarith
  have h7 : (j:ℝ) < (divisions l n : ℝ) := by
    apply lt_of_mul_lt_mul_right _ hh.le
    exact h6.trans_le (mul_le_mul_of_nonneg_right hu hd.le |>.trans_eq (mul_comm _ _))
  refine ⟨j,by exact_mod_cast h7,?_,(div_lt_iff₀ hd).mpr h6⟩
  rw [tick,le_div_iff₀ hd,mul_comm]
  exact h3


lemma RootRegular.ratio_cap (hc : RootRegular b n p c) (hn : 2 ≤ n)
    (hs : Sealed b D) (hp : p.Prime) (hb : D < p)
    (hk : 3 ≤ k) (he : a k = p*c) (hx : a (k+1) ≠ p) :
    (n+1:ℝ) * lg (capped (k+1)) ≤ n * lg (p*c) := by
  obtain ⟨h,r,hr,hd,z,hz,hzd,hsm,hpow⟩ := hc
  have h2 := h.1
  have hbig : D < a k := by rw [he]; exact hb.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hclear := hs.2 k (by omega) hbig _ hr (hd.trans (by rw [he]; exact dvd_mul_left _ _))
  have hlt := lt_of_not_ge (fun hle => hclear _ hz hzd hle hsm)
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]
  apply lg_pow_le (capped_pos (by omega))
  by_cases hpr : (a (k+1)).Prime
  · have hd' := (prime_neighbors (by omega) hpr).1
    rw [Nat.add_sub_cancel,he] at hd'
    have hd'' := (hpr.dvd_mul.mp hd').resolve_left (fun hh =>
      hx ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hh))
    have hle := (capped_bounds (by omega : 3 ≤ k+1)).2.trans
      (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd'') 2)
    exact (Nat.pow_le_pow_left hle _).trans (h.ratio hn)
  rw [capped_eq hpr]
  exact (Nat.pow_le_pow_left hlt.le _).trans hpow

structure CapSource (l : ℕ) (H : ℝ) (p : ℕ) : Prop where
  active : ∃ N, ActiveRoot N p
  lo : H < 2*l*lg p
  hi : 3*lg p ≤ 2*H

lemma CapSource.prime (h : CapSource l H p) : p.Prime := by
  obtain ⟨N,hn⟩ := h.active
  exact hn.1

lemma CapSource.big (h : CapSource l H p) (hl : 2 ≤ l) (hd : 2*l*lg D ≤ H) : D < p := by
  apply lt_of_lg h.prime.pos
  exact lt_of_mul_lt_mul_left (hd.trans_lt h.lo) (by positivity)

lemma CapSource.tick_down (h : CapSource l H p) (hl : 2 ≤ l) (hh : 0 < H)
    (hc : RootRegular b n p c) (hn : 2 ≤ n) (hs : Sealed b D) (hb : D < p)
    (hk : 4 ≤ k) (he : a k = p*c) (hx : a (k+1) ≠ p) :
    ∃ j < divisions l n, CapDown (tick H l n j) k := by
  have hp := h.prime
  have h2 := hc.1.1
  have hnp : ¬(a k).Prime := by rw [he]; exact Nat.not_prime_mul hp.ne_one (by omega)
  have hsq := lg_pow_le (by omega : 0 < c) (show c^2 ≤ p^1 by
    rw [pow_one]; exact hc.1.2.1)
  norm_num at hsq
  have heq := lg_prod hp.pos (by omega : 0 < c)
  have hu : lg (p*c) ≤ H := by linarith [h.hi]
  have hr : H < 2*l*lg (p*c) := by
    apply h.lo.trans_le
    exact mul_le_mul_of_nonneg_left (lg_le hp.pos (Nat.le_mul_of_pos_right _ (by omega)))
      (by positivity)
  obtain ⟨j,hj,hj',hj''⟩ := tick_between hl hh hu hr
    (hc.ratio_cap hn hs hp hb (by omega) he hx) (Real.log_natCast_nonneg _)
  exact ⟨j,hj,hk,by rwa [capped_eq hnp,he],hj'⟩

#print axioms CapSource.tick_down

