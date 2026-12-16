import NormTurn4
namespace FourSquareRefinement.Norm22
variable {x y a b u v : ℤ} {n : ℕ}

lemma dirMul (x y t : ZMod 7) (h : x=2*y ∨ x= -2*y) :
    t*x=2*(t*y) ∨ t*x= -2*(t*y) := by
  rcases h with rfl|rfl
  · left; ring
  right; ring

lemma orient (hc : 7 ∣ a-b) (hn : ¬IsSquare (F x y:ZMod 7)) :
    ∃ u v, F a b*F x y=F u v ∧ direction u v := by
  have hab : (a:ZMod 7)=b := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr hc
    push_cast at hh
    exact sub_eq_zero.mp hh
  unfold F at hn
  push_cast at hn
  rcases turnField _ _ hn with h|h
  · refine ⟨_,_,product a b x y,(dirField _ _).mpr ?_⟩
    push_cast
    rw [hab,show (22:ZMod 7)=1 by decide,one_mul,← mul_sub,add_comm ((b:ZMod 7)*y),
      ← mul_add]
    exact dirMul _ _ _ h
  refine ⟨_,_,(congrArg (fun t => t*F x y) (negRight a b).symm).trans
    (product a (-b) x y),(dirField _ _).mpr ?_⟩
  push_cast
  rw [hab,show (22:ZMod 7)=1 by decide,one_mul,neg_mul,neg_mul,sub_neg_eq_add,
    ← mul_add,← sub_eq_add_neg,← mul_sub]
  exact dirMul _ _ _ h

theorem threeFactors {c d : ℤ} (hn : (n:ℤ)=F a b*(F c d*F x y))
    (hb : balanced a b) (hd : 7 ∣ b) (hc : 7 ∣ c-d) (hs : ¬IsSquare (F x y:ZMod 7)) :
    Good n := by
  obtain ⟨u,v,he,hr⟩ := orient hc hs
  rw [he] at hn
  exact signProduct hn hb hd hr

theorem factorRoot {m : ℕ} {c d : ℤ} (hn : (n:ℤ)=F a b*(F c d*m))
    (hb : balanced a b) (hd : 7 ∣ b) (hc : 7 ∣ c-d) (hs : ¬IsSquare (m:ZMod 7))
    (hr : IsSquare (-22:ZMod m)) (ho : (m:ZMod 8)=1 ∨ (m:ZMod 8)=7) : Good n := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hs ⟨0,by simp⟩)
  obtain ⟨x,y,he⟩ := ofRoot hm hr ho
  rw [he] at hn
  exact threeFactors hn hb hd hc (by rwa [← he,Int.cast_natCast])


end FourSquareRefinement.Norm22
