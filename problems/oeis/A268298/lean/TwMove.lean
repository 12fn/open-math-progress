import TwTail
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_move_all {d k n : ℕ} (r : TmRow k n)
    (hd : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M)
    (j : Fin n) (hj : d<r.x j) : ∃ l, r.x j ≤ d*r.x l ∧ d*r.x l ≤ r.y j := by
  rcases hd with rfl|⟨hp,hp'⟩
  · let t := 3^(k+1)
    let f := (r.e j).val.1
    let g := (r.e j).val.2
    have ht : 0<t := by unfold t;positivity
    have hg : 1<g := (Nat.mul_lt_mul_left ht).mp (by rw [mul_one]; exact hj.trans_le (min_le_left _ _))
    obtain ⟨l,hl⟩ := th_row_index (g:=f) r hg ((mul_comm g f).trans (tm_row_props r j).2.2)
    refine ⟨l,?_⟩
    change min (t*g) f ≤ t*r.x l ∧ t*r.x l ≤ max (t*g) f
    rw [hl,mul_min]
    have h : f≤t*(3^(k+1)*f) :=
      (Nat.le_mul_of_pos_left _ ht).trans (Nat.le_mul_of_pos_left _ ht)
    exact ⟨le_min ((min_le_right _ _).trans h) (min_le_left _ _),
      (min_le_right _ _).trans (le_max_left _ _)⟩
  exact th_move r hp hp' j hj

lemma tw_move {d m : ℕ} (w : TwRow d m) (j : Fin m) (hc : 2*d≤w.c)
    (hj : d<w.r.x (w.e j)) (hx : w.r.Q≤2*w.r.x (w.e j)) :
    ∃ l, w.r.x (w.e j) ≤ d*w.r.x (w.e l) ∧ d*w.r.x (w.e l) ≤ w.r.y (w.e j) := by
  obtain ⟨l,h1,h2⟩ := tw_move_all w.r w.mode _ hj
  have hl : l∈Finset.univ.image w.e := by
    by_contra hf
    have h3 := w.wide l hf
    have h4 := Nat.mul_le_mul_right (w.r.x l) hc
    rw [mul_assoc] at h4
    omega
  obtain ⟨l,_,rfl⟩ := mem_image.mp hl
  exact ⟨l,h1,h2⟩
