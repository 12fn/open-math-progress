import Rate
open Finset OMA.S_oeis_a268298
namespace A268298

lemma rate_exp {Q W H K D : ℕ} (hh : 0 < H) (hk : H < K)
    (hd : 2*W*(Q+1)*H^2+1 < D) : W*(Q*D+1)*H^D < K^D := by
  have hd2 : 2 ≤ D := by omega
  have h1 : W*(Q*D+1)*H^2 < D.choose 2 := by
    rw [Nat.choose_two_right]
    have h2 := Nat.mul_le_mul_left D (show 2*W*(Q+1)*H^2+1 ≤ D-1 by omega)
    have h3 := Nat.mul_le_mul_left (W*H^2) (show Q*D+1 ≤ (Q+1)*D by nlinarith)
    have h4 : 2*(W*(Q*D+1)*H^2)+2 ≤ D*(D-1) := by nlinarith only [hd2,h2,h3]
    omega
  have hu := wt_upper 1 H hd2
  rw [one_pow,mul_one,add_comm] at hu
  have he := Nat.mul_lt_mul_of_pos_right h1 (show 0 < H^(D-2) by positivity)
  rw [mul_assoc _ (H^2),← pow_add,Nat.add_sub_of_le hd2] at he
  exact (he.trans_le hu).trans_le (Nat.pow_le_pow_left hk D)

def rateLimit (Q R : ℕ) := 2*(2*R*Q^2)*(Q+1)*((Q^Q)^3)^2+1

lemma rateLimit_pos (Q R : ℕ) : 1 ≤ rateLimit Q R := by unfold rateLimit;omega

lemma rate_cross {A B a b Q R D : ℕ} (ha : 0 < A) (hb : A < B) (hq : B ≤ Q)
    (ha' : 0 < a) (hb' : a < b) (hq' : b ≤ Q)
    (hlt : rateNum B*rateDen a b < rateNum b*rateDen A B)
    (hd : rateLimit Q R < D) :
    (2*R*Q^2)*(Q*D+1)*(rateNum B*rateDen a b)^D < (rateNum b*rateDen A B)^D := by
  apply rate_exp (Nat.mul_pos (rate_num_pos (by omega)) (rate_den_pos ha' hb')) hlt
  have hl : rateNum B*rateDen a b ≤ (Q^Q)^3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (rate_bound ha hb hq).1 (rate_bound ha' hb' hq').2
  apply lt_of_le_of_lt _ hd
  unfold rateLimit
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) _
#print axioms rate_cross

lemma rate_sep {A B a b Q R D : ℕ} (ha : 0 < A) (hb : A < B) (hq : B ≤ Q)
    (ha' : 0 < a) (hb' : a < b) (hq' : b ≤ Q)
    (hlt : rateNum B*rateDen a b < rateNum b*rateDen A B)
    (hd : rateLimit Q R < D) : 2*R*scaledC A B D < scaledC a b D := by
  have hD : 0 < D := by omega
  have h1 := (rate_prev ha hb hD hq).1
  have h2 := (rate_prev ha' hb' hD hq').2
  have he := rate_cross ha hb hq ha' hb' hq' hlt hd
  have hq0 : 0 < Q := by omega
  have hv := rate_den_pos ha hb
  have hv' := rate_den_pos ha' hb'
  apply (Nat.mul_lt_mul_right
    (by positivity : 0 < (Q*D+1)*Q*(rateDen A B^D * rateDen a b^D))).mp
  calc
    _ = 2*R*(Q*D+1)*Q*(scaledC A B D*rateDen A B^D)*rateDen a b^D := by ring
    _ ≤ 2*R*(Q*D+1)*Q*(Q*rateNum B^D)*rateDen a b^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 2*R*Q^2*(Q*D+1)*(rateNum B*rateDen a b)^D := by rw [mul_pow];ring
    _ < (rateNum b*rateDen A B)^D := he
    _ = rateNum b^D*rateDen A B^D := mul_pow _ _ _
    _ ≤ (Q*D+1)*Q*(scaledC a b D*rateDen a b^D)*rateDen A B^D := Nat.mul_le_mul_right _ h2
    _ = _ := by ring
#print axioms rate_sep
