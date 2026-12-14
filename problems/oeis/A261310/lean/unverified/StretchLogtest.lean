import Stretch
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem cubic_ceiling {m : ℕ} (hm : 7 ≤ m) : m^3 ≤ 2^(m+2) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m.succ+2=(m+2)+1 by omega,pow_succ 2]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hm
    linarith only [ih,Nat.zero_le t,Nat.zero_le (t^2),Nat.zero_le (t^3)]

theorem sqrt_log_cap {b : ℕ} (hb : 1 ≤ b) :
    B b ≤ 2^(Nat.log 2 (X b)/2+3) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  have hs : B b^2 ≤ 16*X b := by
    apply (Nat.le_sqrt'.mp (show B b ≤ (11*X b+10).sqrt from le_rfl)).trans
    unfold X;omega
  apply hs.trans
  apply (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).le).trans
  rw [show 16=(2:ℕ)^4 by decide,←pow_add,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem few_if_no_stretch (hr : RatioFour b n)
    {z m : ℕ} (hz : 2 ≤ z) (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hn : ¬PrimeStretch b n z) : K b n+1 ≤ 2^(3*z+m+4) := by
  have hv := h.loose_card hr (by positivity : 0 < (2:ℕ)^(2*z))
  have hg := h.no_stretch hz hn
  calc
    _ ≤ 2^z * (2^(2*z)*(4*(Nat.log 2 (X b)+1))) := hg.trans (Nat.mul_le_mul_left _ hv)
    _ ≤ 2^z * (2^(2*z)*(4*2^(m+2))) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((show Nat.log 2 (X b)+1 ≤ m^3 from hl).trans (cubic_ceiling hm))))
    _ = _ := by
      rw [show 4 = (2:ℕ)^2 by decide,←pow_add,←pow_add,←pow_add,
        show z+(2*z+(2+(m+2)))=3*z+m+4 by omega]
      rfl


theorem must_stretch (hc : ¬(X n).Prime) (hr : RatioFour b n)
    {z m : ℕ} (hz : 2 ≤ z) (hm : 7 ≤ m) (hl : Nat.log 2 (X b) < m^3)
    (hx : 10*m+3*z+19 ≤ Nat.log 2 (X b)/2) : PrimeStretch b n z := by
  by_contra hn
  have hh := h.few_if_no_stretch hr hz hm hl hn
  have ht : T b n ≤ 2^(3*z+m+4+(Nat.log 2 (X b)/2+3)) := by
    rw [pow_add]
    exact (h.time_bound hc).trans (Nat.mul_le_mul hh (sqrt_log_cap h.pos))
  have hu : T b n+1 ≤ 2^(3*z+m+4+(Nat.log 2 (X b)/2+3)+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow (3*z+m+4+(Nat.log 2 (X b)/2+3)) 2 (by decide)
    omega
  have hv := (h.time_of_four hr (by omega : 2 ≤ m) hl).trans_le (Nat.mul_le_mul_left _ hu)
  rw [←pow_add] at hv
  have := log_from_power (by unfold X;omega) hv
  omega

end Cycle

def stretchExp (b : ℕ) := 7+(Nat.log 2 (X b)-222)/12

theorem stretch_scale {L : ℕ} (hl : 222 ≤ L) :
    L < (7+(L-222)/48)^3 ∧ 10*(7+(L-222)/48)+3*(7+(L-222)/12)+19 ≤ L/2 := by
  constructor
  · have hv : L < 270+48*((L-222)/48) := by omega
    exact hv.trans_le (by linarith only [Nat.zero_le ((L-222)/48),Nat.zero_le (((L-222)/48)^2),
      Nat.zero_le (((L-222)/48)^3)])
  · omega

theorem Cycle.prime_stretch {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime)
    (hr : RatioFour b n) : PrimeStretch b n (stretchExp b) := by
  obtain ⟨h1,h2⟩ := stretch_scale (h.log_lower hc)
  exact h.must_stretch hc hr (by unfold stretchExp;omega) (by omega) h1 h2

theorem of_prime_stretch (hf : ∀ b n, Restrictions b n →
    RatioFour b n ∧ ¬PrimeStretch b n (stretchExp b)) :
    ∀ n, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_restrictions
  intro b n hr
  by_contra hc
  obtain ⟨h1,h2⟩ := hf b n hr
  exact h2 (hr.chain.prime_stretch hc h1)

end ZeroSpacing

