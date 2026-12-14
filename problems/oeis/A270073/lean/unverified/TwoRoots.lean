import PrimeClass
namespace FourSquareRefinement.Cornacchia
variable {p : ℕ} [Fact p.Prime] {A B C h : ℤ}

def residueOf (A B : ℤ) (r : ZMod p) : ℤ := ((r-B)/A).val

lemma residueOf_spec (hA : 0<A) (ha : A<p) (B : ℤ) (r : ZMod p) :
    (A:ZMod p)*(residueOf A B r:ZMod p)+B=r := by
  unfold residueOf
  rw [Int.cast_natCast,ZMod.natCast_zmod_val,mul_div_cancel₀ _ (leadingUnit hA ha)]
  ring

lemma recoverResidue (hA : 0<A) (ha : A<p) (B : ℤ) (hl : 0 ≤ h) (hu : h<p) :
    residueOf A B ((A:ZMod p)*(h:ZMod p)+(B:ZMod p))=h := by
  unfold residueOf
  rw [add_sub_cancel_right] 
  rw [mul_div_cancel_left₀ _ (leadingUnit hA ha),ZMod.val_intCast,Int.emod_eq_of_lt hl hu]

theorem classesTwo (hp : p%4=3) (hA : 0<A) (ha : A<p) (P : ℤ → ℤ → ℤ → Prop) :
    (∃ d N h, Class p A B C d N h ∧ P d N h) ↔
    let z := -((A*C-B^2:ℤ):ZMod p)
    let s := z^((p+1)/4)
    s^2=z ∧ (P 1 p (residueOf A B s) ∨ P 1 p (residueOf A B (-s))) := by
  let z := -((A*C-B^2:ℤ):ZMod p)
  let s := z^((p+1)/4)
  constructor
  · rintro ⟨d,N,h,cl,ht⟩
    obtain ⟨rfl,rfl⟩ := trivialDivisor cl hA ha
    have he := (byRoot hA ha cl.lower cl.upper).mp cl
    have hr := recoverResidue hA ha B cl.lower cl.upper
    rcases computeRoot hp he with h|h
    · rw [h] at he hr
      exact ⟨he,.inl (hr.symm ▸ ht)⟩
    · rw [h] at he hr
      rw [neg_sq] at he
      exact ⟨he,.inr (hr.symm ▸ ht)⟩
  · rintro ⟨he,ht⟩
    have ok (r : ZMod p) (h : r^2=z) (hr : P 1 p (residueOf A B r)) :
        ∃ d N h, Class p A B C d N h ∧ P d N h := by
      have hl : 0 ≤ residueOf A B r := by unfold residueOf; positivity
      have hu : residueOf A B r < p := by unfold residueOf; exact_mod_cast ZMod.val_lt _
      refine ⟨1,p,_,(byRoot hA ha hl hu).mpr ?_,hr⟩
      rw [residueOf_spec hA ha]; exact h
    exact ht.elim (ok s he) (ok (-s) (by rw [neg_sq]; exact he))

end FourSquareRefinement.Cornacchia
