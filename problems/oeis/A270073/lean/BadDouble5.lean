import BadResult5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

variable [Fact q.Prime] {α : ZMod q}

lemma collision {a b c d : ZMod q} (hne : (k:ZMod q)≠j)
    (h₁ : (k:ZMod q)*a-b=α*((k:ZMod q)*c-d))
    (h₂ : (j:ZMod q)*a-b=α*((j:ZMod q)*c-d)) :
    a=α*c ∧ b=α*d := by
  have he : a=α*c := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h₁-h₂
  exact ⟨he,by linear_combination (k:ZMod q)*he-h₁⟩

lemma twice (hne : (k:ZMod q)≠j) (hl : line (f.addMul g k (-1)) α)
    (hl' : line (f.addMul g j (-1)) α) : line f α ∧ line g α := by
  unfold line at *
  simp only [addMul,neg_one_mul,← sub_eq_add_neg,Int.cast_sub,Int.cast_mul] at hl hl'
  obtain ⟨a,b⟩ := collision hne hl.1 hl'.1
  obtain ⟨c,d⟩ := collision hne hl.2 hl'.2
  exact ⟨⟨a,c⟩,⟨b,d⟩⟩

lemma vanishing (hq : q%4=1) (h : f.Produces g v) (hr : root α)
    (ha : line f α) (hb : line g α) :
    (v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0 := by
  have h₂ := Circle.two_ne (Fact.out : q.Prime) (by omega)
  have hx : (v.x:ZMod q)=0 := by rw [← h.2.1,X];push_cast;rw [ha.1,hb.1];ring
  have hy : (v.y:ZMod q)=0 := by rw [← h.2.2.1,Y];push_cast;rw [ha.2,hb.2];ring
  have hw : 2*(v.w:ZMod q)=α^2*v.z := by
    rw [← Int.cast_ofNat (R:=ZMod q) (n:=2),← Int.cast_mul,← h.2.2.2.2.1,← h.2.2.2.1,W,Z]
    push_cast
    rw [ha.1,ha.2,hb.1,hb.2];ring
  refine ⟨hx,hy,?_⟩
  rw [N];push_cast;rw [hx,hy]
  apply mul_left_cancel₀ (pow_ne_zero 2 h₂)
  unfold root at hr
  linear_combination (2*(v.w:ZMod q)+α^2*v.z)*hw+(v.z:ZMod q)^2*hr

end FourSquareRefinement.Avoid
