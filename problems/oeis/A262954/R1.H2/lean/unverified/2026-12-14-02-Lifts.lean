import SingularLift
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
open Wave (digit_lt digit_mod)
variable {x y : ℕ}

def children (n d p x : ℕ) := {j ∈ range p | 8*(x+d*j)^4 ≡ 8*n+1 [MOD d*p]}

theorem children_new (hp : p.Prime) (hd : ¬p∣d) (hx : x ∈ blocked n d) :
    (children n d p x).card = (blocked n p).card := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  let f (j : ℕ) := (x+d*j)%p
  have hmem (j : ℕ) : f j ∈ range p := mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hi : Set.InjOn f (range p) := by
    intro i hi j hj he
    have h : x+d*i ≡ x+d*j [MOD p] := he
    exact ((h.add_left_cancel' x).cancel_left_of_coprime hc).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have onto : (range p).image f = range p := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i _ => hmem i)) (card_image_of_injOn hi).ge
  have hh (j : ℕ) : j ∈ children n d p x ↔ j∈range p ∧ f j ∈ blocked n p := by
    have h₀ : f j ≡ x+d*j [MOD p] := Nat.mod_mod ..
    have h₁ := (h₀.pow 4).mul_left 8
    have h₂ := (((digit_mod x d j).pow 4).mul_left 8).trans (mem_filter.mp hx).2
    rw [children,mem_filter,← Nat.modEq_and_modEq_iff_modEq_mul hc.symm,
      and_iff_right h₂,blocked,mem_filter,and_iff_right (hmem j)]
    exact and_congr_right fun _ => ⟨h₁.trans,h₁.symm.trans⟩
  have he : (children n d p x).image f = blocked n p := by
    ext y
    refine ⟨fun hy => ?_,fun hy => ?_⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact ((hh j).mp hj).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (show y ∈ (range p).image f by
      rw [onto];exact (mem_filter.mp hy).1)
    exact mem_image.mpr ⟨j,(hh j).mpr ⟨hj,hy⟩,rfl⟩
  rw [← he]
  exact (card_image_of_injOn (hi.mono (filter_subset ..))).symm

theorem children_simple (hp : p.Prime) (h₂ : p≠2) (hd : p∣d) (hv : ¬p∣8*n+1)
    (hx : x ∈ blocked n d) : (children n d p x).card = 1 := by
  obtain ⟨j,hj,hu⟩ := Local.simple_root hp h₂ hv hd hx
  rw [card_eq_one]
  refine ⟨j,?_⟩
  ext i
  rw [children,mem_filter,mem_range,mem_singleton]
  exact ⟨hu i,by rintro rfl;exact hj⟩

theorem children_singular (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2)
    (hd : p∣d) (hv : p∣8*n+1) (hx : x ∈ blocked n d) (hy : y ∈ blocked n d) :
    children n d p x = children n d p y := by
  ext j
  have hg := root_congr hw hm hp h₂ hd hv
    ((((digit_mod x d j).pow 4).mul_left 8).trans (mem_filter.mp hx).2)
    ((((digit_mod y d j).pow 4).mul_left 8).trans (mem_filter.mp hy).2)
  rw [children,children,mem_filter,mem_filter]
  exact and_congr_right fun _ => ⟨hg.symm.trans,hg.trans⟩

theorem child_count (hw : shallow n X) (hm : d*p≤X) (hp : p.Prime) (h₂ : p ≠ 2) :
    ∃ k, ∀ x ∈ blocked n d, (children n d p x).card=k := by
  by_cases hd : p∣d
  · by_cases hv : p∣8*n+1
    · rcases (blocked n d).eq_empty_or_nonempty with hh|⟨x,hx⟩
      · exact ⟨0,by simp [hh]⟩
      exact ⟨_,fun y hy => congrArg Finset.card (children_singular hw hm hp h₂ hd hv hy hx)⟩
    exact ⟨1,fun _ hx => children_simple hp h₂ hd hv hx⟩
  exact ⟨_,fun _ hx => children_new hp hd hx⟩

end
end A262954.Wide
