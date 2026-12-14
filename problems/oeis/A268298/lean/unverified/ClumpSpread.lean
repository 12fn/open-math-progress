import ClumpReduce
open Finset OMA.S_oeis_a268298
namespace A268298


lemma clump_spread {R P a b c : ℕ} {L : ℝ} (hr : 2 ≤ R)
    (hl : 1 ≤ L) (hp : 0 < P) (hu : P ≤ R^30) (hl' : Real.log (2*P:ℝ) ≤ L)
    (h : magClose P a b) (hh : magThird P a b c) (hd : R^9 < b-a) (hd' : b-a ≤ R^11) :
    c ≤ R^15 ∧ |(c:ℝ)-a| ≤ radius R L ∧ |(c:ℝ)-b| ≤ radius R L := by
  have hR : 1 ≤ (R:ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hR0 : 0<R := by omega
  have hL : 0<L := by linarith
  have hP : (P:ℝ) ≤ ((R:ℝ)^15)^2 := by rw [← pow_mul];exact_mod_cast hu
  have hd0 : (R:ℝ)^9 ≤ (b:ℝ)-a := by rw [← Nat.cast_sub h.2.1.le];exact_mod_cast hd.le
  have hd1 : (b:ℝ)-a ≤ (R:ℝ)^11 := by rw [← Nat.cast_sub h.2.1.le];exact_mod_cast hd'
  have ht : (R:ℝ)^15 ≤ ((b:ℝ)-a)^2 := by
    have ht' := pow_le_pow_right₀ hR (by decide : 15 ≤ 9*2)
    rw [pow_mul] at ht'
    exact ht'.trans (pow_le_pow_left₀ (by positivity) hd0 _)
  have hw : (b:ℝ)-a ≤ 7*L*(R:ℝ)^13 := hd1.trans
    ((pow_le_pow_right₀ hR (by decide : 11 ≤ 13)).trans (le_mul_of_one_le_left (by positivity) (by linarith)))
  have hw' : (R:ℝ)^15 * (49*((b:ℝ)-a)*L) ≤ (7*L*(R:ℝ)^13)^2 := by
    calc
      _ ≤ (R:ℝ)^15 * (49*R^11*L) := by gcongr
      _ = 49*(R:ℝ)^26*L := by ring
      _ ≤ 49*(R:ℝ)^26*L^2 := by gcongr;nlinarith
      _ = _ := by ring
  have ha := mag_spread hp h hh hP (by positivity) ht hl' hw hw'
  rw [show 2*(7*L*(R:ℝ)^13)=radius R L by unfold radius;ring] at ha
  refine ⟨?_,ha⟩
  obtain ⟨_,_,_,hc,hc',_⟩ := hh
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [← pow_mul,sq]
  exact (Nat.mul_le_mul_left c hc'.le).trans ((Nat.mul_div_cancel' hc).le.trans hu)

