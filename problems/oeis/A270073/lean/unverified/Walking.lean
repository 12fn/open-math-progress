import Travel
namespace FourSquareRefinement.Path
open Point
variable {R : ℤ} {m : ℕ} {p q : Point}

lemma travelScale (p : Point) (k : ℤ) (l : List Letter) :
    travel (dilate k p) l=dilate k (travel p l) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih =>
    change travel (act (dilate k p) a) l=dilate k (travel (act p a) l)
    rw [actScale,ih]

lemma travelQ (p : Point) (l : List Letter) : (travel p l).Q=p.Q := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => exact (ih (act p a)).trans (actQ p a)

lemma Walk.multiple (h : Walk R m p q) {k : ℤ} (hp : ∃ v, p=dilate k v) :
    ∃ u, q=dilate k u := by
  obtain ⟨v,rfl⟩ := hp
  obtain ⟨l,_,_,rfl⟩ := h
  exact ⟨_,travelScale v k l⟩

lemma Walk.eqQ (h : Walk R m p q) : q.Q=p.Q := by
  obtain ⟨l,_,_,rfl⟩ := h
  exact travelQ p l

lemma Walk.valid (h : Walk R m p q) (hp : Valid p) (hq : 0 ≤ q.x*q.y) : Valid q := by
  have hq' := h.eqQ.trans hp.1
  refine ⟨hq',hq,?_⟩
  by_contra! hf
  have ht : ∃ v, q=dilate 0 v := ⟨q,by rw [null hq' hf]; simp [dilate]⟩
  obtain ⟨u,hu⟩ := h.symm.multiple ht
  have := hp.2.2
  rw [hu] at this
  simp [N,dilate] at this

lemma param {x j t : ℤ} (hx : x≠0) (ht : t^2 ≤ R) (hu : (t-j*x)^2 ≤ R) :
    j^2 ≤ 4*R := by
  have h : 1 ≤ x^2 := by have := sq_pos_of_ne_zero hx; omega
  nlinarith only [ht,hu,sq_nonneg (2*t-j*x),mul_le_mul_of_nonneg_left h (sq_nonneg j)]

lemma tBound (hp : p.Q=0) : p.t^2 ≤ p.N := by
  unfold Q at hp
  unfold N
  nlinarith only [hp,sq_nonneg (p.x-p.y),sq_nonneg (p.z-p.w),sq_nonneg p.x,sq_nonneg p.y]

end FourSquareRefinement.Path
