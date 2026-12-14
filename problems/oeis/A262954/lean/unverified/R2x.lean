import R2w
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset
noncomputable section

theorem outer_alg {K H N b z : ℝ} (hk : 8192 ≤ K) (hh : K^400000000 ≤ H)
    (hb : b+3 ≤ K) (hb' : 0 ≤ b) (hn : 0 ≤ N) (hz : 0 ≤ z)
    (he : z ≤ H*K + H^2*(K/K^400000000)) :
    K^380000000 * (b^2*(64*(16*N)*(4*(b+3)*z))) ≤ N*(H/K^3)^2 := by
  have hk' : 1 ≤ K := by linarith
  have kp : 0 < K := by linarith
  have hp : 0 ≤ H := (by positivity : 0 ≤ K^400000000).trans hh
  have ht : H*K ≤ H^2*(K/K^400000000) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ H*K)]
  have ht' : z ≤ 2*H^2*(K/K^400000000) := by linarith
  have hb'' : b ≤ K := by linarith
  calc
    _ ≤ K^380000000 * (K^2*(64*(16*N)*(4*K*(2*H^2*(K/K^400000000)))) ) := by gcongr
    _ = (K^380000000*K^10*8192/K^400000000)*(N*(H/K^3)^2) := by
      field_simp
      ring
    _ ≤ 1*(N*(H/K^3)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by positivity),one_mul]
      apply (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^380000000*K^10)).trans
      rw [← pow_add,← pow_succ]
      exact pow_le_pow_right₀ hk' (by decide)
    _ = _ := one_mul _

theorem outer_rare {K H N D b : ℕ} {S W : Finset ℕ} (hk : 8192 ≤ K) (hx : taxOK K)
    (hh : H=K^1000000000) (hn : 0 < N) (hn' : N ≤ 2^b)
    (hb : b+3 ≤ K) (hd : D^2 ≤ 16*N) (hd' : D ≤ 2^(b+2))
    (hs : S ⊆ Icc 1 D) (hs' : ∀ q ∈ S, K^400000000 ≤ q)
    (hw : W ⊆ range N) (hf : ∀ n ∈ W, (H:ℝ)/K^3 ≤ |Arc.part H n S|) :
    K^380000000*W.card ≤ N := by
  have kp : 0 < K := by omega
  have hp : 0 < H := by rw [hh]; positivity
  have he : (W.card:ℝ)*((H:ℝ)/K^3)^2 ≤ ∑ n ∈ range N, (Arc.part H n S)^2 := by
    have h := sum_le_sum (s:=W) fun n h => pow_le_pow_left₀ (by positivity) (hf n h) 2
    simp only [sum_const,nsmul_eq_mul,sq_abs] at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg hw (fun _ _ _ => sq_nonneg _))
  have hd₁ := Mesh.tail_square hn' hs (by positivity : 0 < 16*N) hd (by omega) H
  have he' := mul_le_mul_of_nonneg_left (he.trans hd₁) (by positivity : 0 ≤ (K:ℝ)^380000000)
  rw [← mul_assoc] at he'
  have hv (r) (hr : r ≤ 8*H^4) : (Nat.divisors r).card ≤ K := by
    apply hx
    apply hr.trans
    rw [hh,← pow_mul]
    apply (Nat.mul_le_mul_right _ (by omega : 8 ≤ K)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right kp (by decide)
  have ha := Mesh.meet_sum hs (by positivity) hs' hv
  have hc : Mesh.har D ≤ (K:ℝ) := (Mesh.har_mono hd').trans
    ((Mesh.har_pow _).trans (by push_cast; exact_mod_cast (show b+2+1 ≤ K by omega)))
  have hr : K^400000000 ≤ H := by rw [hh]; exact Nat.pow_le_pow_right kp (by decide)
  have ha' := ha.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc
    (by positivity : 0 ≤ (H:ℝ))) _)
  push_cast at ha' he'
  have hl := outer_alg (by exact_mod_cast hk : (8192:ℝ) ≤ K) (by exact_mod_cast hr)
    (by exact_mod_cast hb : (b:ℝ)+3 ≤ K) (by positivity) (by positivity : 0 ≤ (N:ℝ))
    (sum_nonneg fun q _ => div_nonneg (Mesh.meet_pos H q) (by positivity)) ha'
  have h := le_of_mul_le_mul_right (he'.trans hl) (by positivity : 0 < ((H:ℝ)/K^3)^2)
  exact_mod_cast h


theorem tail_clear {H K E : ℕ} {x y : ℝ} (hk : 400000001 ≤ K)
    (hh : 0 < H) (he : E ≤ K)
    (hx : |x| ≤ 3*H/(K:ℝ)^4) (hy : |y| ≤ (H:ℝ)/K^3) :
    -(H:ℝ) < 8*E*(x+y) := by
  have hp : 0 < (K:ℝ) := by positivity
  have h : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have h₀ : 1 ≤ (K:ℝ) := by linarith
  have he' : (E:ℝ) ≤ K := by exact_mod_cast he
  have ht : 3*(H:ℝ)/K^4 ≤ (H:ℝ)/K^3 := by
    field_simp
    linarith
  have h₁ := (abs_le.mp hx).1
  have h₂ := (abs_le.mp hy).1
  have hh' : (0:ℝ) < H := by positivity
  have h₃ : 8*(K:ℝ)*(2*(H/K^3)) < H := by
    field_simp
    nlinarith
  apply lt_of_lt_of_le (b:=8*(E:ℝ)*(-(2*(H/(K:ℝ)^3))))
  · have h₄ := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ 2*(H/(K:ℝ)^3))
    linarith
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem collect {K H N : ℕ} {W V S : Finset ℕ}
    (hk : 400000001 ≤ K) (hh : H=K^1000000000) (hn : K^4400000000 ≤ N)
    (hw : K^379999999*W.card ≤ N) (hv : K^380000000*V.card ≤ N)
    (hs : ∀ n ∈ S, n ∉ W → n ∉ V → n < 2*H^4) :
    K^370000000*S.card ≤ N := by
  have hp : 0 < K := by omega
  have ht : S ⊆ (range (2*H^4) ∪ W) ∪ V := by
    intro n h
    simp only [mem_union,mem_range]
    by_cases h₁ : n ∈ W
    · tauto
    by_cases h₂ : n ∈ V
    · tauto
    exact .inl (.inl (hs n h h₁ h₂))
  have h₁ := (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (card_union_le ..) _))
  rw [card_range] at h₁
  have h₂ : 4*K^370000000*(2*H^4) ≤ N := by
    rw [hh,← pow_mul,show 4*K^370000000*(2*K^(1000000000*4)) =
      8*(K^370000000*K^(1000000000*4)) by ring,← pow_add]
    apply le_trans _ hn
    apply (Nat.mul_le_mul_right _ (show 8 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₃ : 4*K^370000000 ≤ K^379999999 := by
    apply (Nat.mul_le_mul_right _ (show 4 ≤ K by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hp (by decide)
  have h₄ := h₃.trans (Nat.pow_le_pow_right hp (show 379999999 ≤ 380000000 by decide))
  have h₅ := (Nat.mul_le_mul_right _ h₃).trans hw
  have h₆ := (Nat.mul_le_mul_right _ h₄).trans hv
  linarith only [h₂,h₅,h₆,Nat.mul_le_mul_left (4*K^370000000) h₁,Nat.zero_le N]

end
end Moment
end A262954
