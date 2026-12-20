import Defs
namespace Lift

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def v16 : Nat → Nat
  | 0 => 0
  | 1 => 43690
  | 2 => 52428
  | 3 => 26214
  | 4 => 61680
  | 5 => 23130
  | 6 => 15420
  | 7 => 38550
  | 8 => 65280
  | 9 => 21930
  | 10 => 13260
  | 11 => 39270
  | 12 => 4080
  | _ => 0

theorem ok16 : OK 16 := by
  refine ⟨fun i j => (v16 i.val).testBit j.val, ?_⟩
  unfold Orth
  simp_rw [← acc_eq]
  decide +kernel

def v20 : Nat → Nat
  | 0 => 0
  | 1 => 398821
  | 2 => 797641
  | 3 => 546707
  | 4 => 44839
  | 5 => 89677
  | 6 => 179353
  | 7 => 358705
  | 8 => 717409
  | 9 => 386243
  | 10 => 772485
  | 11 => 496395
  | 12 => 992789
  | _ => 0

theorem ok20 : OK 20 := by
  refine ⟨fun i j => (v20 i.val).testBit j.val, ?_⟩
  unfold Orth
  simp_rw [← acc_eq]
  decide +kernel

def v24 : Nat → Nat
  | 0 => 0
  | 1 => 681661
  | 2 => 1363321
  | 3 => 2726641
  | 4 => 5453281
  | 5 => 10906561
  | 6 => 5035907
  | 7 => 10071813
  | 8 => 3366411
  | 9 => 6732821
  | 10 => 13465641
  | 11 => 10154067
  | 12 => 3530919
  | _ => 0

theorem ok24 : OK 24 := by
  refine ⟨fun i j => (v24 i.val).testBit j.val, ?_⟩
  unfold Orth
  simp_rw [← acc_eq]
  decide +kernel

def v28 : Nat → Nat
  | 0 => 16384
  | 1 => 83006408
  | 2 => 166012816
  | 3 => 63606562
  | 4 => 127213124
  | 5 => 254426248
  | 6 => 240433426
  | 7 => 212447782
  | 8 => 156476494
  | 9 => 44533918
  | 10 => 89067836
  | 11 => 178135672
  | 12 => 87852274
  | _ => 0

theorem ok28 : OK 28 := by
  refine ⟨fun i j => (v28 i.val).testBit j.val, ?_⟩
  unfold Orth
  simp_rw [← acc_eq]
  decide +kernel

def v0 : Nat → Nat
  | 0 => 8834405
  | 1 => 14369225
  | 2 => 6412165
  | 3 => 7135545
  | 4 => 12419239
  | 5 => 9009955
  | 6 => 3098195
  | 7 => 5822551
  | 8 => 761017
  | 9 => 3255627
  | 10 => 12954321
  | 11 => 11186765
  | 12 => 11564273
  | _ => 0

def l (a : K) (i : I) := (v0 a.val).testBit i.val
def r (a : K) (i : Fin 14) := (v0 a.val).testBit (10+i.val)

theorem lb : ∀ a, ∑ i, s (l a i) = 0 := by
  simp_rw [← acc_eq]
  decide +kernel
theorem rb : ∀ a, ∑ i, s (r a i) = 0 := by
  simp_rw [← acc_eq]
  decide +kernel
theorem split : ∀ a c, a ≠ c → (∑ i, s (l a i)*s (l c i)) +
    (∑ i, s (r a i)*s (r c i)) = 0 := by
  simp_rw [← acc_eq]
  decide +kernel
end Lift
