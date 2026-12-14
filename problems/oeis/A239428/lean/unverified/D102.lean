import D101
namespace A239428.Explicit
open OMA.S_oeis_a239428 Sharp Chebyshev Finset
open Real (log)
open scoped Classical
noncomputable section
variable {n m t : ℕ}


variable {G : ℕ}

theorem Band.divisor (h : Band n G) {a : ℕ} (ha : 0 < a) (ha' : a ≤ 160) :
    ∃ r : ℕ, n ≤ (a+1)*r*G ∧ a*r*G ≤ n := by
  have hg := h.big
  let r := n/(a*G)
  have hh : n < (r+1)*(a*G) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have he : r*(a*G) ≤ n := Nat.div_mul_le_self _ _
  have ht : 160 ≤ r := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < a*G)).mpr
    apply le_trans _ h.linear
    linarith only [Nat.mul_le_mul_right G ha',hg]
  exact ⟨r,by linarith only [hh,Nat.mul_le_mul_right G (ha'.trans ht)],by linarith⟩

theorem Band.reach (h : Band n G) : 94*n ≤ 100*(G*intervalCount (endpoint n)) := by
  obtain ⟨r,hr,h'⟩ := h.divisor (by decide : 0 < 64) (by decide)
  have h₀ := h.large
  have ht := h.ends.2.2.2.1
  have hu := h.ends.2.2.2.2.1
  have he : 2*endpoint n ≤ r^2 := by
    apply le_trans (Nat.mul_le_mul_left 2 (endpoint_le n))
    apply le_of_mul_le_mul_right _ (show 0 < n by omega)
    linarith only [pow_le_pow_left₀ (Nat.zero_le _) hr 2,
      Nat.mul_le_mul_left (r^2) h.square,Nat.zero_le (r^2*G^2)]
  have hh := level_gap (by omega : 0 < endpoint n) (dvd_mul_right ..) hu he
  linarith only [hh,h',ht,h.linear,h.big]

theorem Band.lower_properties (h : Band n G) :
    90*n < 100*G*lowerCut n G ∧ lowerCut n G ≤ intervalCount (endpoint n) ∧
    400*G^2 ≤ lowerCut n G := by
  have hg := h.big
  let d := 100*G*6480
  have hd : 0 < d := by unfold d;positivity
  have h₁ : 90*n < 100*G*lowerCut n G := by
    unfold lowerCut
    rw [← mul_assoc,mul_comm (100*G*6480)]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h₂ : 100*G*lowerCut n G ≤ 90*n+100*G*6480 := by
    unfold lowerCut
    rw [← mul_assoc,Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _
  refine ⟨h₁,le_of_mul_le_mul_left (by linarith only [h₂,h.linear,h.reach]) (by positivity : 0 < 100*G),?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 100*G)
  linarith only [h₁,h.cube,Nat.zero_le (G^3)]

end

end A239428.Explicit
