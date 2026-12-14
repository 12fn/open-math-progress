import R6d
open OMA.S_oeis_a262954
namespace A262954
namespace Pack
open Finset
open scoped Classical
variable {s t i j n m d w k X Y Z r H L U K : ℕ} {f : ℕ → ℕ}


def encode (w K : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range K, (2^w)^i*f i

theorem encode_step (w K : ℕ) (f : ℕ → ℕ) : encode w (K+1) f =
    f 0 + 2^w * encode w K (fun i => f (i+1)) := by
  rw [encode,encode,sum_range_succ',pow_zero,one_mul,add_comm,mul_sum]
  simp only [pow_succ',mul_assoc]

theorem digits (h : n < K) (hf : ∀ i, f i < 2^w) :
    encode w K f / 2^(w*n) % 2^w = f n := by
  induction K generalizing f n with
  | zero => omega
  | succ K ih =>
    rw [encode_step]
    cases n with
    | zero => simp [Nat.mod_eq_of_lt (hf 0)]
    | succ n =>
      rw [Nat.mul_succ,add_comm (w*n),pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (hf 0),zero_add]
      exact ih (by omega) (fun i => hf _)

theorem bit (hw : 0 < w) (h : n < K) (hf : ∀ i, f i < 2^w) :
    (encode w K f).testBit (w-1+w*n) = (f n).testBit (w-1) := by
  rw [Nat.testBit_add,← digits h hf,Nat.testBit_mod_two_pow]
  simp [show w-1 < w by omega]

theorem encode_add (w K : ℕ) (f g : ℕ → ℕ) :
    encode w K (fun i => f i + g i) = encode w K f + encode w K g := by
  simp [encode,mul_add,sum_add_distrib]

theorem initial (hw : 0 < w) (h : U ≤ K) (c : ℕ) :
    c*unitSum w U = encode w K (fun i => if i < U then c else 0) := by
  rw [unit_eq hw,mul_sum,encode]
  apply sum_subset_zero_on_sdiff (range_mono h)
  · intro i hi
    rw [if_neg (fun hi' => (mem_sdiff.mp hi).2 (mem_range.mpr hi')),mul_zero]
  intro i hi
  rw [if_pos (mem_range.mp hi),mul_comm]


theorem marker_pos (hw : 2 ≤ w) : 2 ≤ marker w :=
  base_large (by omega : 0 < w-1)

theorem twice_marker (hw : 0 < w) : marker w + marker w = 2^w := by
  rw [marker,← mul_two,← pow_succ,Nat.sub_add_cancel hw]

theorem mask (hw : 0 < w) (hl : L ≤ n) (hu : n < U) :
    (marker w*(unitSum w U-unitSum w L)).testBit (w-1+w*n) = true := by
  have hh := twice_marker hw
  have hm : marker w < 2^w := by
    have : 0 < marker w := by unfold marker; positivity
    omega
  have he : marker w*(unitSum w U-unitSum w L) =
      encode w U (fun i => if i < L then 0 else marker w) := by
    have hp := initial hw (hl.trans hu.le) (marker w)
    have hk := initial hw (le_refl U) (marker w)
    rw [Nat.mul_sub, hp, hk, encode,encode,encode]
    symm
    apply Nat.eq_sub_of_add_eq
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)];split <;> simp
  rw [he,bit hw hu (fun i => by split <;> omega),if_neg hl.not_gt,marker,
    Nat.testBit_two_pow,decide_eq_true rfl]

theorem at_least (hw : 2 ≤ w) (hl : L ≤ n) (hu : n < U) (hh : U ≤ K)
    (hf : ∀ i, f i ≤ marker w) (hc : checkBits w L U (encode w K f)) : 2 ≤ f n := by
  have hw' : 0 < w := by omega
  unfold checkBits at hc
  have ht := congrArg (fun x : ℕ => x.testBit (w-1+w*n)) hc
  rw [Nat.testBit_and,mask hw' hl hu,Bool.and_true,initial hw' hh,← encode_add] at ht
  have ha := twice_marker hw'
  have hb := marker_pos hw
  rw [bit hw' (hu.trans_le hh) (fun i => by have := hf i; split <;> omega),if_pos hu] at ht
  by_contra! he
  rw [Nat.testBit_eq_false_of_lt (show f n + (marker w - 2) < marker w by omega)] at ht
  contradiction

end Pack


end A262954
