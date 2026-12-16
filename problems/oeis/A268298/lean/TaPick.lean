import TaCarry
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma ta_pick {p c : ℝ} (hp : 256 ≤ p) (hc : p-3≤c) (_hc' : c≤p-1) :
    ∃ (a b : ℕ) (u : ℝ), p/4-1 < (a:ℝ) ∧ (a:ℝ) ≤ p/4 ∧ 0<u ∧ u<1 ∧
      a+1/20 < p*u ∧ p*u < a+1/10 ∧ c*(p*u)=b+1/10 := by
  let a := ⌊p/4⌋₊
  let b := ⌊c*(a+1/20)⌋₊+1
  have ha : p/4-1 < (a:ℝ) := by have : p/4 < (a:ℝ)+1 := Nat.lt_floor_add_one _;linarith
  have ha' : (a:ℝ) ≤ p/4 := Nat.floor_le (by linarith)
  have hc0 : 0<c := by linarith
  have hp0 : 0<p := by linarith
  have hb : c*(a+1/20)<(b:ℝ) := by
    unfold b;push_cast;exact Nat.lt_floor_add_one _
  have hb' : (b:ℝ) ≤ c*(a+1/20)+1 := by
    unfold b;push_cast;gcongr;exact Nat.floor_le (by positivity)
  let u := ((b:ℝ)+1/10)/(c*p)
  have he : c*(p*u)=b+1/10 := by rw [←mul_assoc];unfold u;field_simp
  have h1 : a+1/20 < p*u := (mul_lt_mul_iff_right₀ hc0).mp (by linarith)
  have h2 : p*u < a+1/10 := (mul_lt_mul_iff_right₀ hc0).mp (by linarith)
  exact ⟨a,b,u,ha,ha',by unfold u;positivity,(mul_lt_mul_iff_right₀ hp0).mp (by linarith),h1,h2,he⟩

lemma ta_pick_shift {p c u v : ℝ} {a b : ℕ} (hp : 256≤p) (hc : p-3≤c) (hc' : c≤p-1)
    (ha : p/4-1 < (a:ℝ)) (ha' : (a:ℝ) ≤ p/4) (h1 : a+1/20 < p*u)
    (h2 : p*u < a+1/10) (he : c*(p*u)=b+1/10)
    (hv : v<u) (hd : u-v<1/(100*p^2)) :
    (a:ℝ) ≤ p*v ∧ p*v < a+1/10 ∧ (b:ℝ) ≤ p*(c*v) ∧ p*(c*v)<b+1/10 ∧
      1/5≤v ∧ v<1 ∧ ((a-1:ℕ):ℝ)+1/5 ≤ c*v ∧ c*v < ((a-1:ℕ):ℝ)+1 := by
  have hp0 : 0<p := by linarith
  have hc0 : 0<c := by linarith
  have hd' := (lt_div_iff₀ (by positivity : 0<100*p^2)).mp hd
  have h3 : p*(u-v) ≤ p^2*(u-v) := by gcongr;nlinarith
  have h4 : c*(p*(u-v)) ≤ p^2*(u-v) := by
    rw [←mul_assoc c,sq]
    gcongr;linarith
  have h5 : (a:ℝ) ≤ p*v := by linarith only [h1,h3,hd']
  have h6 : p*v < a+1/10 := (mul_lt_mul_of_pos_left hv hp0).trans h2
  have hv1 : 1/5 ≤ v := (mul_le_mul_iff_right₀ hp0).mp (by linarith)
  have hv2 : v<13/50 := (mul_lt_mul_iff_right₀ hp0).mp (by linarith)
  have ha0 : 1≤a := by exact_mod_cast (show (1:ℝ)≤a by linarith)
  rw [Nat.cast_sub ha0,Nat.cast_one]
  have hv0 : 0<v := by linarith
  exact ⟨h5,h6,by linarith only [he,h4,hd'],
    by linarith only [he,mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hv hp0) hc0],
    hv1,by linarith,by nlinarith [mul_le_mul_of_nonneg_right hc hv0.le],
    by nlinarith [mul_le_mul_of_nonneg_right hc' hv0.le]⟩
