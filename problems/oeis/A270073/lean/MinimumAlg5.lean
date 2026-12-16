import MinimumReduced5
namespace FourSquareRefinement.Minimum
open Sector Spin
variable {a b c D T x y i r M : ℤ} {n : ℕ} {f : Spin}

structure Result (a b c L : ℤ) : Prop where
  pos : 0<L
  witness : ∃ x y : ℤ, form a b c x y=L
  lower : ∀ x y, 0<form a b c x y → L≤form a b c x y
  small : ∀ x y, 0<form a b c x y → (form a b c x y)^2<a*c-b^2 →
    ∃ i : ℤ, form a b c x y=L*i^2

lemma Result.return_step {L : ℤ} (h : Result (last a b c) (mid a b) a L) :
    Result a b c L := by
  refine ⟨h.pos,?_,?_,?_⟩
  · obtain ⟨x,y,he⟩ := h.witness
    refine ⟨y-step a b*x,x,?_⟩
    rw [← rotate,sub_add_cancel,he]
  · intro x y ht
    rw [← rotate] at ht ⊢
    exact h.lower _ _ ht
  intro x y ht hd
  rw [← rotate] at ht hd ⊢
  exact h.small _ _ ht (by rw [stable];exact hd)

theorem algorithm (a b c : ℤ) (ha : 0<a) (hd : 0<a*c-b^2) :
    Result a b c (first a b c) := by
  have hs : 0<last a b c := by
    apply pos_of_mul_pos_left _ ha.le
    linarith only [stable a b c,hd,sq_nonneg (mid a b)]
  rw [first]
  split
  next hh =>
    exact (algorithm _ _ _ hs (by rw [stable];exact hd)).return_step
  next hh =>
    apply Result.return_step
    have hc : a≤last a b c := by omega
    refine ⟨ha,⟨0,1,by simp [form]⟩,?_,?_⟩
    · intro x y ht
      rw [show form (last a b c) (mid a b) a x y=form a (mid a b) (last a b c) y x by
        unfold form;ring] at ht ⊢
      exact bounded (middle ha) hc ha ht
    intro x y ht he
    rw [show form (last a b c) (mid a b) a x y=form a (mid a b) (last a b c) y x by
      unfold form;ring] at ht he ⊢
    rw [mul_comm (last a b c) a] at he
    have := along (middle ha) hc ha ht he
    exact ⟨y,by simp [form,this]⟩
termination_by a.toNat
decreasing_by omega

end FourSquareRefinement.Minimum
