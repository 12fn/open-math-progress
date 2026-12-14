import SpanTime
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def spanFactor (s H : ℕ) := 2^(5*(max (s+H^s).sqrt 2+1)+1) * (32*(s+1)+2*H^s)

variable {D R H s m b n : ℕ}

theorem span_factor_pos (s H : ℕ) : 0 < spanFactor s H := by unfold spanFactor;positivity

theorem span_main_term (B s H : ℕ) (hd : 1 ≤ D) (hr : 1 ≤ R) :
    20+11*(s*(D+B)+B)+(H*R)^s*(D+D*R^s) ≤
       (32*(s+1)+2*H^s)*(D*R^(2*s)+B) := by
  have h2 : 1 ≤ R^(2*s) := Nat.one_le_pow _ _ hr
  have hv := Nat.le_mul_of_pos_right D h2
  have ht : D*R^s ≤ D*R^(2*s) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
  have hh : (H*R)^s*(D+D*R^s) ≤ 2*H^s*(D*R^(2*s)) := by
    rw [two_mul s,pow_add] at ht ⊢
    rw [mul_pow]
    linarith only [Nat.mul_le_mul_left (H^s) ht]
  linarith only [hd,hv,Nat.mul_le_mul_left s hv,hh,Nat.zero_le (H^s*B),
    Nat.zero_le B,Nat.zero_le (s*B),Nat.zero_le (s*D)]

theorem no_root {A W : ℕ} (ha : 1 ≤ A) (hw : 1 ≤ W) (hb : B b ^ 2 ≤ 12*X b)
    (he : X b < A * (W + B b)) : X b < 48*A^2*W := by
  rcases le_total (B b) W with h|h
  · have hx : 2*A ≤ 48*A^2 := by nlinarith
    linarith only [he,Nat.mul_le_mul_left A h,Nat.mul_le_mul_right W hx]
  have hh : X b < 2*A*B b := by linarith only [he,Nat.mul_le_mul_left A h]
  have ht := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
  apply Nat.lt_of_mul_lt_mul_right (a:=X b)
  linarith only [ht,Nat.mul_le_mul_left (4*A^2) hb,
    Nat.le_mul_of_pos_right (48*A^2*X b) hw]


theorem choose_cap (hd : 1 ≤ D) (hh : 1 ≤ H) :
    ∃ R : ℕ, 1 ≤ R ∧ D ≤ R^H ∧ R^H ≤ 2^H * D := by
  have hv : ∃ r : ℕ, D ≤ r^H := ⟨D,Nat.le_self_pow (by omega) _⟩
  let R := Nat.find hv
  have hr : D ≤ R^H := Nat.find_spec hv
  have hs : 1 ≤ R := by
    by_contra! ha
    rw [show R=0 by omega,zero_pow (by omega : H≠0)] at hr;omega
  refine ⟨R,hs,hr,?_⟩
  by_cases hu : R=1
  · rw [hu,one_pow]
    exact Nat.mul_pos (by positivity) hd
  have he : (R-1)^H < D := not_le.mp (Nat.find_min hv (show R-1<R by omega))
  apply (Nat.pow_le_pow_left (show R ≤ 2*(R-1) by omega) H).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ he.le

namespace Cycle
variable (h : Cycle b n)
include h

theorem exponent_limit (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D)) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hr : D ≤ R^H) (hb : (bases b n).card ≤ s) :
    X b < 48*(spanFactor s H)^2*(D*R^(2*s)) := by
  have hu : 1 ≤ R := by
    by_contra! ht
    rw [show R=0 by omega,zero_pow (by omega : H≠0)] at hr;omega
  apply no_root (span_factor_pos s H) (Nat.mul_pos hd (by positivity))
  · have := h.pos
    rw [sq];apply (Nat.sqrt_le _).trans
    unfold X;omega
  apply (h.digit_drop hc hs hd hh hr hb).trans_le
  rw [spanFactor,mul_assoc]
  exact Nat.mul_le_mul_left _ (span_main_term _ _ _ hd hu)


theorem support_span (hc : ¬(X n).Prime) (hs : spans b n (fun _ => D))
    (hd : 1 ≤ D) (hb : (bases b n).card ≤ s) (hm : 1 ≤ m) :
    let H := (2*s+1)*m
    (X b)^m < (48*(spanFactor s H)^2)^m*2^H*D^(m+1) := by
  intro H
  have hh : 1 ≤ H := Nat.mul_pos (by omega : 0 < 2*s+1) hm
  obtain ⟨R,hp,hr,ht⟩ := choose_cap hd hh
  have hv := h.exponent_limit hc hs hd hh hr hb
  have hg : R^(2*s*m) ≤ 2^H * D :=
    (Nat.pow_le_pow_right hp (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans ht
  apply (Nat.pow_lt_pow_left hv (by omega : m ≠ 0)).trans_le
  rw [mul_pow,mul_pow D,←pow_mul R]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left (D^m) hg)).trans
  rw [pow_succ D]
  exact le_of_eq (by ring)

end Cycle
end ZeroSpacing

