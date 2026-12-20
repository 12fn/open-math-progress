import Groups

namespace Cup
open Multiset Finsupp

def Allowed (d : ℕ) := d = 0 ∨ 4 ≤ d ∧ d ≤ 8

/-- Splitting one leaf block allows an additional incoming stack from
the half containing the target. Zero means no special leaf. -/
lemma cutBlock {d : ℕ} (hd : Allowed d) :
    St 3 3 (single (15-d,0) 1 + obj d 0) := by
  rcases hd with e|⟨lo,hi⟩
  · subst d; simpa [obj] using block0
  rw [obj, if_neg (show d ≠ 0 by omega)]
  interval_cases d
  · simpa only [toPop_cons,toPop_nil,add_zero] using
      block_ok [([false],[]), ([true],[]), ([],[false,false,false]), ([true,true,false],[true,true]), ([true,true,true],[true,true]), ([true,false],[true,false,true]), ([true,false,true],[true,false,false]), ([true,true],[true,false,false]), ([false,true,true],[false,true]), ([false,true],[false,false]), ([false,false],[false,true,false]), ([false,true,false],[false,false,true]), ([true,false,false],[false,false,true])] [((11,0),1),((4,0),1)] (by decide +kernel)
  · simpa only [toPop_cons,toPop_nil,add_zero] using
      block_ok [([false],[]), ([],[false,false]), ([false,false],[true]), ([true],[false,false,false]), ([true,true,false],[true,true]), ([true,true,true],[true,true]), ([true,false],[true,false,true]), ([true,false,true],[true,false,false]), ([true,true],[true,false,false]), ([false,true,false],[false,true]), ([false,true,true],[false,true]), ([false,true],[false,false,true]), ([true,false,false],[false,false,true])] [((10,0),1),((5,0),1)] (by decide +kernel)
  · simpa only [toPop_cons,toPop_nil,add_zero] using
      block_ok [([false,false],[false,false,true]), ([false],[]), ([true],[]), ([],[false,false,false]), ([false,false,true],[false,false,false]), ([true,true,false],[true,true]), ([true,true,true],[true,true]), ([true,false],[true,false,true]), ([true,false,true],[true,false,false]), ([true,true],[true,false,false]), ([false,true],[false,true,true]), ([false,true,true],[false,true,false]), ([true,false,false],[false,true,false])] [((9,0),1),((6,0),1)] (by decide +kernel)
  · simpa only [toPop_cons,toPop_nil,add_zero] using
      block_ok [([false],[]), ([true],[]), ([],[false,true,false]), ([false,false],[false,false,true]), ([false,false,true],[false,false,false]), ([false,true,false],[false,false,false]), ([true,true,false],[true,true]), ([true,true,true],[true,true]), ([true,false],[true,false,true]), ([true,false,true],[true,false,false]), ([true,true],[true,false,false]), ([false,true],[false,true,true]), ([true,false,false],[false,true,true])] [((8,0),1),((7,0),1)] (by decide +kernel)
  · simpa only [toPop_cons,toPop_nil,add_zero] using
      block_ok [([false],[false,false]), ([false,false,true],[false,false]), ([false,false],[false,true,false]), ([true],[]), ([],[false,true]), ([false,true],[false,false,false]), ([false,true,false],[false,false,false]), ([true,true,false],[true,true]), ([true,true,true],[true,true]), ([true,false],[true,false,true]), ([true,false,true],[true,false,false]), ([true,true],[true,false,false]), ([true,false,false],[false,true,true])] [((7,0),1),((8,0),1)] (by decide +kernel)

lemma reservedBlock {d a : ℕ} (hd : Allowed d) (ha : 0 < a) (b x y : ℕ) :
    ∃ r : Multiset ℕ,
      Groups 3 (a+b+x+y) (loads 0 r + loads 1 (recv1 b x y) + obj d 0) ∧
      r.card=a+x+y ∧ r.sum+d=a*15+x*6+y*7 ∧ ∀ u ∈ r, u ≤ 15 := by
  have hi : d ≤ 8 := by unfold Allowed at hd;omega
  cases a with
  | zero => omega
  | succ i =>
    refine ⟨(15-d) ::ₘ recv0 i x y,?_,?_,?_,?_⟩
    · have g := (receivers i b x y).add ((cutBlock hd).groups 1)
      rw [one_smul,show i+b+x+y+1=i+1+b+x+y by omega] at g
      rw [loads_cons]
      convert g using 1
      abel
    · rw [card_cons,(recv0_stats i x y).1]; omega
    · rw [Multiset.sum_cons,(recv0_stats i x y).2.1]; omega
    · rw [forall_mem_cons]
      exact ⟨by omega,(recv0_stats i x y).2.2⟩

end Cup
