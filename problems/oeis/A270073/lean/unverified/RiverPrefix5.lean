import RiverCode5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

open Finset

lemma count (n : ℕ) : (labels n).card=2*(2*n.sqrt+1)^2 := by
  have h : (interval n).card=2*n.sqrt+1 := by
    rw [interval,Int.card_Icc]
    omega
  rw [labels,card_product,card_product,h,sq]
  simp

def partialRun (x y : ℤ) (l : List Bool) (i : ℕ) := run (start x y) (l.take i)

lemma prefix_bound {l : List Bool} (hx : 0≤x) (hy : 0≤y)
    (he : score n x y (run (start x y) l)) (i : ℕ) :
    label (partialRun x y l i) ∈ labels n := by
  apply label_mem
  exact before_bound hx hy (l.take i) (l.drop i) (by rw [List.take_append_drop];exact he)

lemma minimal_prefix {l : List Bool} (he : score n x y (run (start x y) l))
    (hm : ∀ l' : List Bool, score n x y (run (start x y) l') → l.length≤l'.length)
    {i j : ℕ} (hj : j≤l.length) (hp : partialRun x y l i=partialRun x y l j) : j≤ i := by
  have hs : score n x y (run (start x y) (l.take i++l.drop j)) := by
    rw [show run (start x y) (l.take i++l.drop j)=run (partialRun x y l i) (l.drop j) by
      simp [run,partialRun,List.foldl_append],hp]
    rw [show run (partialRun x y l j) (l.drop j)=run (start x y) l by
      simp [partialRun,run,← List.foldl_append]]
    exact he
  have := hm _ hs
  rw [List.length_append,List.length_take,List.length_drop] at this
  omega

end FourSquareRefinement.River
