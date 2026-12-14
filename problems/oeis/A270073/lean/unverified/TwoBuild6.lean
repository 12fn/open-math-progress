import TwoPath6
namespace FourSquareRefinement.TwoPivot
open Spin Sector River
variable {n : ℕ} {x y a b c d m z w u v : ℤ} {f g : Spin}
open PivotMin
variable {s : State}


lemma action (s : State) (l : List Bool) :
    ∃ g, pivot g=1 ∧ run s l=change s g := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨1,1,0,0⟩,by decide,by cases s;simp [run,change]⟩
  | append_singleton l i ih =>
    obtain ⟨g,hg,hl⟩ := ih
    exact ⟨shear g i,by rw [preserve,hg],by rw [append,hl,change_step]⟩

lemma half (he : 4*((n:ℤ)-x^2-y^2)=4*a^2+c^2) :
    ∃ w : ℤ, c=2*w ∧ (n:ℤ)=x^2+y^2+a^2+w^2 := by
  have h₄ : (2:ℤ)^2 ∣ c^2 := ⟨(n:ℤ)-x^2-y^2-a^2,by linarith⟩
  obtain ⟨w,rfl⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp h₄
  exact ⟨w,rfl,by linarith⟩

lemma seed.build (h : seed x y s) (hw : success n x y s) :
    ∃ f z w, Data n x y f z w := by
  obtain ⟨r,hr⟩ := h.chart
  obtain ⟨l,hl⟩ := hw
  obtain ⟨g,hg,he⟩ := action s l
  obtain ⟨hm,hf⟩ := hr.product g
  let f := prod r g
  rw [hg,mul_one] at hm
  rw [← he] at hf
  change pivot f=2 at hm
  change base x y f=_ at hf
  simp only [base,scaled,State.mk.injEq] at hf
  rcases hl with hs|hs
  · obtain ⟨w,hw,hn⟩ := half hs
    exact ⟨f,_,w,by rw [hm];decide,by rw [hm];exact hf.1,
      by rw [hm,hf.2.2,hw];ring,hn⟩
  obtain ⟨w,hw,hn⟩ := half hs
  let f' : Spin := ⟨f.d,f.c,f.b,f.a⟩
  have hp : pivot f'= -2 := by simp only [pivot,f'] at hm ⊢;linarith
  refine ⟨f',-(run s l).C,-w,by rw [hp];decide,?_,?_,by simpa only [neg_sq] using hn⟩
  · change Sector.right f x y=_
    rw [hp,hf.2.2];ring
  change Sector.left f x y=_
  rw [hp,hf.1,hw];ring

end FourSquareRefinement.TwoPivot
