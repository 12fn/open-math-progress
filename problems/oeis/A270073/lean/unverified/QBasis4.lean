import Third4
namespace FourSquareRefinement.QuarticEdge
variable {p q l n m : ℕ} {x y a b c d Q L B J f g h : ℤ}

def len (x y : ℤ) := x^2+2*y^2
def form (x y : ℤ) := x^4+2*x^2*y^2+4*y^4
def dot (x y a b : ℤ) := x*a+2*y*b
lemma f_eq (x y : ℤ) : form x y=(len x y)^2-2*(x*y)^2 := by unfold form len; ring
lemma f_le (x y : ℤ) : form x y≤(len x y)^2 := by rw [f_eq]; nlinarith
lemma len_ge (x y : ℤ) : 0≤len x y := by unfold len; positivity
lemma f_pos (hl : 0<len x y) : 0<form x y := by
  have : (len x y)^2≤2*form x y := by unfold len form; nlinarith [sq_nonneg (x^2-2*y^2)]
  nlinarith
lemma halve (x y : ℤ) : form (2*x) y=4*form y x := by unfold form;ring
lemma gram (x y a b : ℤ) :
    len x y*len a b=2*(x*b-y*a)^2+dot x y a b^2 := by unfold len dot;ring
lemma basis (q : ℕ) (hq : 0<q) (r : ZMod q) (x y a b : ℤ) (hl : 0<len x y)
    (hd : (x*b-y*a)^2=(q:ℤ)^2)
    (hv : (x:ZMod q)=r*y) (hu : (a:ZMod q)=r*b) :
    ∃ X Y A B : ℤ, (X*B-Y*A)^2=(q:ℤ)^2 ∧ (X:ZMod q)=r*Y ∧ (A:ZMod q)=r*B ∧
      0<len X Y ∧ len X Y≤len A B ∧ 0≤dot X Y A B ∧ 2*dot X Y A B≤len X Y := by
  obtain ⟨k,hk,hk'⟩ := center _ (dot x y a b) hl
  let u := a-k*x
  let v := b-k*y
  have he : (x*v-y*u)^2=(q:ℤ)^2 := by unfold u v; rw [← hd]; ring
  have hr : (u:ZMod q)=r*v := by unfold u v; push_cast;rw [hu,hv];ring
  have ht : dot x y u v=dot x y a b-len x y*k := by unfold u v dot len;ring
  rcases lt_or_ge (len u v) (len x y) with h|h
  · by_cases hp : 0<len u v
    · exact basis q hq r u v x y hp (by rw [← he];ring) hr hv
    have hz : len u v=0 := le_antisymm (le_of_not_gt hp) (len_ge _ _)
    have hg := gram x y u v
    rw [he,hz,mul_zero] at hg
    have : 0<(q:ℤ) := by exact_mod_cast hq
    nlinarith [sq_nonneg (dot x y u v)]
  rcases le_total 0 (dot x y u v) with ht'|ht'
  · exact ⟨x,y,u,v,he,hv,hr,hl,h,ht',by omega⟩
  refine ⟨x,y,-u,-v,by rw [← he];ring,hv,by push_cast;rw [hr];ring,hl,
    by simpa [len] using h,?_,?_⟩ <;> unfold dot at * <;> linarith
termination_by (len x y).toNat
decreasing_by
  change (len u v).toNat < (len x y).toNat
  omega


end FourSquareRefinement.QuarticEdge
