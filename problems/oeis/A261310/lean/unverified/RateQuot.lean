import JointFour
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}

theorem Cycle.rate_quotient (h : Cycle b n) {d : ℕ} (hj : j ∈ events b n)
    (hd : gapTime b n j = t*d) (hr : g j = 1+s*d) :
    let i := prevJump b n j
    ∃ A, 0 < A ∧ A*g j = s*denom i + t*heightAfter i ∧
      A*g i = s*denom j + t*heightAfter j ∧ A*d = denom i + detGap i j ∧
      A ≡ t*heightAfter i [MOD s] := by
  let i := prevJump b n j
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hi : b ≤ i ∧ i < j := previousAt_bound _ hl
  have he := h.neighbor_product hj
  change heightAfter i * g i + 10 = heightBefore j * g j at he
  rw [mul_comm (heightAfter _),mul_comm (heightBefore _)] at he
  have hp := common_ten (size_clean i) he
  have hf : fixedRate b n s t j := by
    rw [fixedRate,hd,hr,Nat.add_sub_cancel_left];ring
  have hx := h.rate_move hj hf
  rw [h.rate_factor hi.1 (hi.2.trans hn),h.rate_factor hl.le hn] at hx
  have hv := hp.symm.dvd_of_dvd_mul_right (show g j ∣ (s*denom i+t*heightAfter i)*g i by
    rw [hx]; exact dvd_mul_left _ _)
  obtain ⟨A,hA⟩ := hv
  rw [mul_comm (g j) A] at hA
  have ha : A*g i = s*denom j+t*heightAfter j := by
    apply Nat.eq_of_mul_eq_mul_right (g_positive j)
    rw [mul_right_comm,←hA,hx]
  have hq := (h.neighbor_equations hj).2.1
  change heightAfter i*gapTime b n j=denom i+detGap i j*g j at hq
  rw [hd] at hq
  have hb : A*d = denom i+detGap i j := by
    apply Nat.eq_of_mul_eq_mul_right (g_positive j)
    rw [mul_right_comm,←hA]
    linarith only [hq,congrArg (denom i * ·) hr]
  have hh : 0 < A*d := by rw [hb];exact Nat.add_pos_left (denom_strict i) _
  refine ⟨A,Nat.pos_of_mul_pos_right hh,hA.symm,ha,hb,?_⟩
  have h1 : g j ≡ 1 [MOD s] := by rw [hr];simp [Nat.ModEq]
  have h2 := h1.mul_left A
  rw [mul_one,←hA] at h2
  exact h2.symm.trans (by simp [Nat.ModEq,i])

end ZeroSpacing

