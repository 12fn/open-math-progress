import R2y
open OMA.S_oeis_a262954
namespace A262954

namespace Moment
open Finset Wave

theorem param_big {w : ℕ} (hw : 4096 ≤ w) :
    4400000000*(w+1)+3 ≤ 2^w := by
  induction w, hw using Nat.le_induction with
  | base => decide +kernel
  | succ w _ ih =>
    rw [pow_succ]
    omega

theorem count_dyadic {X w b T : ℕ} (ht : Mesh.tax 20000000001 ≤ T)
    (hw : 4096 ≤ w) (ht' : T ≤ w)
    (hb : 4400000000*w ≤ b) (hb' : b < 4400000000*(w+1)) (hx : X < 2^b) :
    (2^w)^370000000*(bad X).card ≤ 2^b := by
  classical
  let K := 2^w
  let D := 2^(b/2+2)
  let N := 2^b
  have h₀ := param_big hw
  have hk : 400000001 ≤ K := by unfold K; omega
  have ht'' : taxOK K := tax_late (ht.trans (ht'.trans Nat.lt_two_pow_self.le))
  have h₁ : K^4400000000 ≤ N := by
    unfold K N
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hb
  have h₂ : D^2 ≤ 16*N := by
    change (2^(b/2+2))^2 ≤ 2^4*2^b
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 8*N ≤ D^2 := by
    change 2^3*2^b ≤ (2^(b/2+2))^2
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let F := (bad X).image Nat.succ
  have hf : ∀ n ∈ F, n < N ∧ ¬GoalAt n := by
    intro n h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hm,h⟩ := mem_filter.mp hm
    exact ⟨lt_of_le_of_lt (mem_range.mp hm) hx,h⟩
  have he := mass_count hw (show K=2^w from rfl) hk ht'' rfl h₁
    (show N ≤ 2^b from le_rfl) (by unfold K; omega) h₂
    (Nat.pow_le_pow_right (by decide) (by omega)) h₃ hf
  unfold F at he
  rwa [card_image_of_injective _ Nat.succ_injective] at he

theorem finish_twelfth {B X w b : ℕ} (hw : 4096 ≤ w)
    (hb : b < 4400000000*(w+1)) (hx : 2^b ≤ 2*X)
    (hX : X < 2^b) (h : (2^w)^370000000*B ≤ 2^b) :
    B^12 ≤ X^11 := by
  have hx' : X ≤ 2^((w*370000000-1)*12) :=
    hX.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₀ : 2^(w*370000000-1)*B ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega),pow_mul]
    exact h.trans hx
  have h₁ := Nat.pow_le_pow_left h₀ 12
  rw [mul_pow,← pow_mul] at h₁
  have hp : 0 < X := by
    have : 0 < 2^b := by positivity
    omega
  apply Nat.le_of_mul_le_mul_left _ hp
  exact ((Nat.mul_le_mul_right _ hx').trans h₁).trans_eq (pow_succ' X 11)

theorem exceptional_twelfth :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, (bad X).card^12 ≤ X^11 := by
  obtain ⟨T,hT,hT'⟩ : ∃ T : ℕ, Mesh.tax 20000000001 ≤ T ∧ 4096 ≤ T :=
    ⟨_,le_max_left _ _,le_max_right _ _⟩
  refine ⟨2^(4400000000*T),?_⟩
  intro X hx
  let b := Nat.log 2 X+1
  let w := b/4400000000
  have hl : 4400000000*T ≤ b := (Nat.le_log_of_pow_le (by decide) hx).trans
    (Nat.le_succ _)
  have ht : T ≤ w := (Nat.le_div_iff_mul_le (by decide)).mpr (by rwa [mul_comm])
  have hb : 4400000000*w ≤ b := Nat.mul_div_le _ _
  have hb' : b < 4400000000*(w+1) := Nat.lt_mul_div_succ _ (by decide)
  have h₁ : X < 2^b := Nat.lt_pow_succ_log_self (by decide) _
  have h₂ : 2^b ≤ 2*X := by
    rw [show b = _+1 from rfl,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by
      exact (lt_of_lt_of_le (by positivity) hx).ne'))
  exact finish_twelfth (hT'.trans ht) hb' h₂ h₁
    (count_dyadic hT (hT'.trans ht) ht hb hb' h₁)
end Moment

end A262954
