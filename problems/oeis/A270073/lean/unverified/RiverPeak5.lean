import RiverAll5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

def peak (s : State) := -s.A≤2*|s.B| ∧ s.C≤2*|s.B|

lemma peak_of_max (h : ¬IsSquare (x*y)) (s : winners n x y)
    (hu : ∀ u : winners n x y, |u.val.B|≤|s.val.B|) : peak s.val := by
  have hp := hu (prev h s)
  obtain ⟨v,hv⟩ := prev_surj n h s
  have hh := hu v
  have hg : step s.val (back v.val)=v.val := by
    rw [← show prior v.val (back v.val)=s.val from congrArg Subtype.val hv,restore]
  rw [← hg] at hh
  change |(prior s.val (back s.val)).B|≤|s.val.B| at hp
  obtain ⟨ha,hc⟩ := s.property.1
  have h₁ : mixed (step s.val (back v.val)) := by rw [hg];exact v.property.1
  have h₂ := (prev h s).property.1
  change mixed (prior s.val (back s.val)) at h₂
  generalize back v.val=i at hh h₁
  generalize back s.val=j at hp h₂
  cases i <;> cases j <;>
    simp only [peak,step,nextVal,prior,mixed,if_true,Bool.false_eq_true,if_false,abs_eq_max_neg]
      at hp hh h₁ h₂ ⊢ <;> omega

lemma peak_exists (h : ¬IsSquare (x*y)) (hs : HasStart n x y) :
    ∃ s : State, mixed s ∧ disc s=x*y ∧ peak s ∧ success n x y s := by
  classical
  obtain ⟨s,hs⟩ := hs
  let u : winners n x y := ⟨s,hs⟩
  let : Finite (winners n x y) := finite_winners n h
  let : Fintype (winners n x y) := Fintype.ofFinite _
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun v : winners n x y => |v.val.B|) ⟨u,Finset.mem_univ u⟩
  exact ⟨v.val,v.property.1,v.property.2.1,peak_of_max h v (fun w => hv w (Finset.mem_univ _)),
    v.property.2.2⟩

end FourSquareRefinement.River
