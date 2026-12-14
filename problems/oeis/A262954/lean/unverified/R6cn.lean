import R6cl
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


def reduced (w U X Y Z H : ℕ) :=
  series w fourth X (Nat.log 2 X + 1) *
    ((series w tri Y (Nat.log 2 Y + 1) *
      (series w quad Z (Nat.log 2 Z + 1) + series w plus H (Nat.log 2 H + 1))) %
        (1 <<< (w*U)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 20000000 in
theorem checked25000001 : checkBits 20 16777217 25000001 (reduced 20 25000001 71 7071 5001 1768) := by
  unfold checkBits
  decide +kernel

end Pack
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}

theorem at_least_mod {A : ℕ} (he : A ≡ encode w K f [MOD 2^(w*U)]) (hw : 2 ≤ w) (hl : L ≤ n) (hu : n < U) (hh : U ≤ K)
    (hf : ∀ i, f i ≤ marker w) (hc : checkBits w L U A) : 2 ≤ f n := by
  have hw' : 0 < w := by omega
  unfold checkBits at hc
  have ht := congrArg (fun x : ℕ => x.testBit (w-1+w*n)) hc
  have hh' : w-1+w*n < w*U := by
    have hv := Nat.mul_le_mul_left w hu
    rw [Nat.mul_succ] at hv
    omega
  have hv := he.add_right ((marker w-2)*unitSum w U)
  unfold Nat.ModEq at hv
  have hk := congrArg (fun a => Nat.testBit a (w-1+w*n)) hv
  simp only [Nat.testBit_mod_two_pow,decide_eq_true hh',Bool.true_and] at hk
  rw [Nat.testBit_and,mask hw' hl hu,Bool.and_true,hk,initial hw' hh,← encode_add] at ht
  have ha := twice_marker hw'
  have hb := marker_pos hw
  rw [bit hw' (hu.trans_le hh) (fun i => by have := hf i; split <;> omega),if_pos hu] at ht
  by_contra! he
  rw [Nat.testBit_eq_false_of_lt (show f n + (marker w - 2) < marker w by omega)] at ht
  contradiction



theorem cert_mod (hw : 2 ≤ w) (hc : X*Y ≤ marker w)
    (hb : checkBits w L U (reduced w U X Y Z H)) (hl : L ≤ n) (hu : n < U) : GoalAt n := by
  have he : reduced w U X Y Z H ≡ total w X Y Z H [MOD 2^(w*U)] := by
    rw [reduced,total,Nat.one_shiftLeft]
    exact Nat.ModEq.mul_left _ (Nat.mod_modEq ..)
  obtain ⟨K,hK,ht⟩ := encoded w U X Y Z H
  rw [ht] at he
  exact enough (at_least_mod he hw hl hu hK (fun i => (hits_le X Y Z H i).trans hc) hb)

theorem million25 (hn : 0 < n) (hl : n ≤ 25000000) : GoalAt n := by
  rcases le_or_gt n (2^24) with h|h
  · exact million16 hn h
  exact cert_mod (by decide) (by decide) checked25000001 h (by omega)

end Pack

end A262954
