import D103
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem Band.start_value (h : Band n G) :
    (G-4)*intervalCount (startAt n) ≤ 2*startAt n := by
  obtain ⟨r,hr,h'⟩ := h.divisor (by decide : 0 < 160) le_rfl
  obtain ⟨ha,hb,hc,_,hd,he⟩ := h.ends
  have h₀ := h.large
  have hl : startAt n ≤ r^2 := by
    have hh : 3*startAt n ≤ n := by omega
    apply le_of_mul_le_mul_right _ (show 0 < n by omega)
    linarith only [pow_le_pow_left₀ (Nat.zero_le _) hr 2,
      Nat.mul_le_mul_left (r^2) h.square,Nat.zero_le (r^2*G^2),Nat.mul_le_mul_right n hh]
  have ht := interval_upper (by omega : 0 < startAt n) (dvd_mul_right ..) he (by omega) hl
  linarith only [ht,h',ha,h.linear,h.big]

theorem Band.upper_properties (h : Band n G) :
    intervalCount (startAt n) ≤ upperCut n G ∧
    8*G*upperCut n G ≤ 5*n ∧ 800*G ≤ upperCut n G := by
  have hg := h.big
  have hp : 0 < G-4 := by omega
  obtain ⟨ha,hb,_⟩ := h.ends
  have h₁ : 2*startAt n < (G-4)*upperCut n G := by
    unfold upperCut
    rw [← mul_assoc,mul_comm ((G-4)*6480)]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have h₂ : (G-4)*upperCut n G ≤ 2*startAt n+(G-4)*6480 := by
    unfold upperCut
    rw [← mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  have hh : 40*((G-4)*upperCut n G) ≤ 21*n := by
    linarith only [h₂,hb,h.linear,h.large,Nat.mul_le_mul_right 6480 (Nat.sub_le G 4)]
  refine ⟨le_of_mul_le_mul_left (h.start_value.trans h₁.le) hp,?_,?_⟩
  · have he : 21*G ≤ 25*(G-4) := by omega
    linarith only [hh,Nat.mul_le_mul_right (upperCut n G) he]
  · apply le_of_mul_le_mul_left _ (show 0 < G by omega)
    linarith only [h₁,ha,h.square,Nat.mul_le_mul_right (upperCut n G) (Nat.sub_le G 4),
      Nat.zero_le (G^2)]

end

end A239428.Explicit
