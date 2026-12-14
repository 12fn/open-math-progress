import TrioMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}


def tenth (b : ℕ) := (Nat.log 2 (X b)-222)/10

theorem tenth_pow (b m : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) (hm : tenth b=m) :
    2^(222+10*m) ≤ X b ∧ X b < 2^(232+10*m) := by
  unfold tenth at hm
  exact ⟨le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    222+10*m ≤ Nat.log 2 (X b))) (Nat.pow_log_le_self _ (by unfold X;omega)),
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (X b)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem tenth_root (b m : ℕ) (hl : 222 ≤ Nat.log 2 (X b)) (hm : tenth b=m) :
    2^(112+5*m) ≤ B b ∧ B b ≤ 2^(118+5*m) := by
  obtain ⟨h₁,h₂⟩ := tenth_pow b m hl hm
  constructor
  · apply Nat.le_sqrt'.mpr
    rw [←pow_mul,show (112+5*m)*2=222+10*m+2 by omega,pow_add _ _ 2];omega
  · by_contra! hh
    have hb : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have ht := (Nat.mul_lt_mul_of_lt_of_lt hh hh).trans_le hb
    rw [←sq,←pow_mul,show (118+5*m)*2=232+10*m+4 by omega,pow_add _ _ 4] at ht
    have : 0 < X b := by unfold X;omega
    omega

theorem tenth_control (hk : (m+1)*(D+1) ≤ 2^(49+4*m)) (h₁ : 2^(112+5*m) ≤ R)
    (h₂ : R ≤ 2^(118+5*m)) :
    (D+1)*R ≤ (trioRoot m)^10 ∧
    16*(2^42*((m+1)*((D+1)*R))*trioRoot m) ≤ R*R := by
  constructor
  · apply (Nat.mul_le_mul (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hk) h₂).trans
    unfold trioRoot
    rw [←pow_add,←pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : 16*2^42*(2^(49+4*m))*trioRoot m = 2^(112+5*m) := by
    unfold trioRoot
    rw [show 16*2^42=2^46 by decide,←pow_add,←pow_add]
    congr 1;omega
  calc
    _ = (16*2^42*((m+1)*(D+1))*trioRoot m)*R := by ring
    _ ≤ R*R := Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)).trans (hh.le.trans h₁))


theorem tenth_far (hk : (m+1)*(D+1) ≤ 2^(8+9*m)) (h₂ : R ≤ 2^(118+5*m)) :
    let d := 11*R + 2^153*(D+1)
    d ≤ (trioRoot m)^10 ∧ 2^42*((m+1)*d)*trioRoot m ≤ 2^(222+10*m) := by
  intro d
  have h1 : (m+1)*(11*R) ≤ 2^(161+9*m) := by
    have ha : m+1 ≤ 2^m := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul ha (Nat.mul_le_mul (by decide : 11 ≤ 2^4) h₂)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (m+1)*(2^153*(D+1)) ≤ 2^(161+9*m) := by
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ hk).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : (m+1)*d ≤ 2^(162+9*m) := by
    unfold d
    rw [mul_add,show 162+9*m=161+9*m+1 by omega,pow_succ 2 (161+9*m)];omega
  constructor
  · apply (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hd).trans
    unfold trioRoot
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)).trans
  unfold trioRoot
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end ZeroSpacing
