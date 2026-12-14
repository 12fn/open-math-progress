import RiverSmall5
namespace FourSquareRefinement.River.Traverse
open Finset
variable {n : ℕ} {x y : ℤ} {s : State}

lemma before_bound (ho : ordered s) (hD : disc s=x*y) (l l' : List Bool)
    (he : score n x y (run s (l++l'))) :
    let u := run s l
    u.B^2≤(n:ℤ) ∧ |u.A*u.C|≤(n:ℤ) := by
  obtain ⟨h₁,h₂⟩ := final_bound ((invariant_run s _).trans hD) he
  have hd := (invariant_run s l).trans hD
  unfold disc at hd
  have hh : (run s l).B^2≤(n:ℤ) := by
    rcases run_order (s:=s) (.inl ho) l with h|h
    · have ht := mul_nonpos_of_nonpos_of_nonneg h.1 h.2
      linarith
    rw [show run s (l++l')=run (run s l) l' by
      simp [run,List.foldl_append]] at h₂
    exact (aligned_run h l').trans h₂
  refine ⟨hh,abs_le.mpr ?_⟩
  constructor <;> linarith only [hh,h₁,hd,show 0≤x*y by rw [← hD,disc];exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg ho.1 ho.2).trans (sq_nonneg _)),sq_nonneg (run s l).B]

def partialRun (s : State) (l : List Bool) (i : ℕ) := run s (l.take i)

lemma prefix_bound {l : List Bool} (ho : ordered s) (hD : disc s=x*y)
    (he : score n x y (run s l)) (i : ℕ) :
    label (partialRun s l i) ∈ labels n := by
  apply label_mem
  exact before_bound ho hD (l.take i) (l.drop i) (by rw [List.take_append_drop];exact he)

lemma minimal_prefix {l : List Bool} (he : score n x y (run s l))
    (hm : ∀ l' : List Bool, score n x y (run s l') → l.length≤l'.length)
    {i j : ℕ} (hj : j≤l.length) (hp : partialRun s l i=partialRun s l j) : j≤ i := by
  have hs : score n x y (run s (l.take i++l.drop j)) := by
    rw [show run s (l.take i++l.drop j)=run (partialRun s l i) (l.drop j) by
      simp [run,partialRun,List.foldl_append],hp]
    rw [show run (partialRun s l j) (l.drop j)=run s l by
      simp [partialRun,run,← List.foldl_append]]
    exact he
  have := hm _ hs
  rw [List.length_append,List.length_take,List.length_drop] at this
  omega

theorem length_bound {l : List Bool} (ho : ordered s) (hD : disc s=x*y) (hd : ¬IsSquare (x*y))
    (he : score n x y (run s l))
    (hm : ∀ l' : List Bool, score n x y (run s l') → l.length≤l'.length) :
    l.length<2*(2*n.sqrt+1)^2 := by
  have ht : (range (l.length+1)).card≤(labels n).card := by
    apply card_le_card_of_injOn (fun i => label (partialRun s l i))
    · exact fun i _ => prefix_bound ho hD he i
    intro i hi j hj hij
    have hh : partialRun s l i=partialRun s l j :=
      label_inj hd ((invariant_run s _).trans hD) ((invariant_run s _).trans hD) hij
    exact le_antisymm (minimal_prefix he hm (Nat.le_of_lt_succ (mem_range.mp hi)) hh.symm)
      (minimal_prefix he hm (Nat.le_of_lt_succ (mem_range.mp hj)) hh)
  rw [card_range,count] at ht
  exact ht

theorem finite_iff (ho : ordered s) (hD : disc s=x*y) (hd : ¬IsSquare (x*y)) :
    success n x y s ↔ ∃ l : List Bool, l.length<2*(2*n.sqrt+1)^2 ∧
      score n x y (run s l) := by
  classical
  refine ⟨?_,fun ⟨l,_,hl⟩ => ⟨l,hl⟩⟩
  rintro ⟨l,hl⟩
  have H : ∃ k, ∃ l : List Bool, l.length=k ∧ score n x y (run s l) :=
    ⟨_,l,rfl,hl⟩
  obtain ⟨w,hw,h₁⟩ := Nat.find_spec H
  refine ⟨w,length_bound ho hD hd h₁ ?_,h₁⟩
  intro w' h'
  rw [hw]
  exact Nat.find_min' H ⟨w',rfl,h'⟩

end FourSquareRefinement.River.Traverse
