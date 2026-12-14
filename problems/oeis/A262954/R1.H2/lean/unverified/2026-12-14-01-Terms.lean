import Cut
namespace A262954.Pack
open Finset
open OMA.S_oeis_a262954
variable {D a b L U X Y Z H T n K : ℕ}
def shifted (D a b : ℕ) : Choice Z H → ℕ
  | .inl i => (i.val+a)^2-D
  | .inr i => 8*(i.val+b)^2-D

def place (D a b : ℕ) (p : Box X Y Z H) :=
  fourth p.1.val + tri p.2.1.val + shifted D a b p.2.2

theorem shifted_inj (ha : D ≤ a^2) (hb : D ≤ 8*b^2) (hb' : 0 < b) :
    Function.Injective (shifted D a b (Z := Z) (H := H)) := by
  have h₁ (i : ℕ) : D ≤ (i+a)^2 := ha.trans (by gcongr; omega)
  have h₂ (i : ℕ) : D ≤ 8*(i+b)^2 := hb.trans (by gcongr; omega)
  have hn (i j : ℕ) : (i+a)^2-D ≠ 8*(j+b)^2-D := by
    intro h
    have he : (i+a)^2 = 8*(j+b)^2 := by have := h₁ i;have := h₂ j;omega
    apply sq_ne_eight (t:=i+a) _ (j+b) he
    by_contra! h
    rw [show i+a=0 by omega] at he
    have : 0 < 8*(j+b)^2 := by positivity
    omega
  rintro (i|i) (j|j) he <;> simp only [shifted] at he
  · have h : (i.val+a)^2 = (j.val+a)^2 := by have := h₁ i;have := h₁ j;omega
    exact congrArg Sum.inl (Fin.ext (Nat.add_right_cancel (Nat.pow_left_injective (by decide) h)))
  · exact (hn _ _ he).elim
  · exact (hn _ _ he.symm).elim
  · have h : (i.val+b)^2 = (j.val+b)^2 := by have := h₂ i;have := h₂ j;omega
    exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel (Nat.pow_left_injective (by decide) h)))

theorem as_pair (ha : D ≤ a^2) (hb : D ≤ 8*b^2)
    (p : Box X Y Z H) (he : place D a b p = n) :
    P (n+D) p.1.val (p.2.1.val+1) := by
  rcases p with ⟨x,y,(z|z)⟩
  · refine ⟨Nat.succ_pos _,z.val+a,.inl ?_⟩
    have hz : D ≤ (z.val+a)^2 := ha.trans (by gcongr;omega)
    change x.val^4 + (y.val+1)*(y.val+2)/2 + ((z.val+a)^2-D) = n at he
    dsimp;rw [show y.val+1+1=y.val+2 by omega];omega
  · refine ⟨Nat.succ_pos _,z.val+b,.inr ?_⟩
    have hz : D ≤ 8*(z.val+b)^2 := hb.trans (by gcongr;omega)
    change x.val^4 + (y.val+1)*(y.val+2)/2 + (8*(z.val+b)^2-D) = n at he
    dsimp;rw [show y.val+1+1=y.val+2 by omega];omega

def group (D a b X Y Z H n : ℕ) :=
  {p ∈ (univ : Finset (Box X Y Z H)) | place D a b p = n}

theorem group_ok (ha : D ≤ a^2) (hb : D ≤ 8*b^2) (hb' : 0 < b)
    (hc : 2 ≤ (group D a b X Y Z H n).card) : GoalAt (n+D) := by
  obtain ⟨p,hp,q,hq,hne⟩ := one_lt_card.mp hc
  have e := (mem_filter.mp hp).2
  have f := (mem_filter.mp hq).2
  apply ofTwo (as_pair ha hb p e) (as_pair ha hb q f)
  by_contra! h
  obtain ⟨x,y,z⟩ := p
  obtain ⟨u,v,w⟩ := q
  obtain rfl : x=u := Fin.ext h.1
  obtain rfl : y=v := Fin.ext (Nat.succ.inj h.2)
  have he : shifted D a b z = shifted D a b w := Nat.add_left_cancel (e.trans f.symm)
  exact hne (by rw [shifted_inj ha hb hb' he])

end A262954.Pack
