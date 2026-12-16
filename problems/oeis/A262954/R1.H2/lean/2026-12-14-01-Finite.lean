import Count
import Box1
import Box2
namespace A262954.Pack
open Finset
variable {D a b L U X Y Z H T n K : ℕ}

theorem verify_ok (ha : D ≤ a^2) (hb : D ≤ 8*b^2) (hb' : 0 < b)
    (hc : verify D a b L U X Y Z H T) (hl : L ≤ n) (hu : n < U) : GoalAt (n+D) := by
  obtain ⟨K,hK,he,hm⟩ := counted D a b U X Y Z H
  obtain ⟨hs,ht⟩ := hc
  let f := fun i => (group D a b X Y Z H i).card + if i < U then 510 else 0
  have he' : cut D a b X Y Z H + 510 * unitSum 10 U = encode 10 K f := by
    rw [he,initial (by decide) hK,← encode_add]
  have hm' : ∑ i ∈ range K, f i = X*Y*(Z+H) + 510*U := by
    simp only [f,sum_add_distrib,hm]
    rw [← sum_filter,show (range K).filter (· < U) = range U by
      ext i; simp only [mem_filter,mem_range]; omega]
    simp [mul_comm]
  rw [he',← hm'] at hs
  have hd := no_carry hs
  have ht' := congrArg (fun x : ℕ => x.testBit (10-1+10*n)) ht
  rw [Nat.testBit_and,he',show (512:ℕ) = marker 10 by decide,mask (by decide) hl hu,
    Bool.and_true] at ht'
  let g := fun i => if i < K then f i else 0
  have hf : ∀ i, g i < 2^10 := by
    intro i
    unfold g
    split
    · exact hd i ‹_›
    · decide
  have eg : encode 10 K f = encode 10 K g := by
    unfold encode
    exact sum_congr rfl fun i hi => by simp only [g, if_pos (mem_range.mp hi)]
  rw [eg, bit (by decide) (hu.trans_le hK) hf, show g n = f n from if_pos (hu.trans_le hK)] at ht'
  apply group_ok (X:=X) (Y:=Y) (Z:=Z) (H:=H) ha hb hb'
  by_contra! h
  have hlt : f n < 2^(10-1) := by unfold f;rw [if_pos hu];norm_num;omega
  rw [Nat.testBit_eq_false_of_lt hlt] at ht'
  contradiction

theorem million103 (hn : 0 < n) (hm : n ≤ 103000000) : GoalAt n := by
  rcases le_or_gt n 1000000 with h|h
  · exact small hn h
  rcases le_or_gt n 65000000 with h'|h'
  · exact verify_ok (by decide) (by decide) (by decide) box1 h (by omega)
  have he := verify_ok (n:=n-47000000) (by decide) (by decide) (by decide) box2
    (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at he
end A262954.Pack
#print axioms A262954.Pack.million103
