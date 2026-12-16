import RiverCycle5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

lemma winner_bound (s : winners n x y) : label s.val ∈ labels (x*y).toNat := by
  obtain ⟨⟨ha,hc⟩,hd,_⟩ := s.property
  apply label_mem
  have h₁ := mul_neg_of_neg_of_pos ha hc
  unfold disc at hd
  rw [abs_of_neg h₁]
  have := sq_nonneg s.val.B
  omega

lemma finite_winners (n : ℕ) (h : ¬IsSquare (x*y)) : Finite (winners n x y) := by
  let code : winners n x y → ↥(labels (x*y).toNat) :=
    fun s => ⟨_,winner_bound s⟩
  apply Finite.of_injective code
  intro s t he
  exact Subtype.ext (label_inj h s.property.2.1 t.property.2.1 (congrArg Subtype.val he))

lemma prev_surj (n : ℕ) (h : ¬IsSquare (x*y)) :
    Function.Surjective (prev (n:=n) h) := by
  let : Finite (winners n x y) := finite_winners n h
  apply Finite.surjective_of_injective
  intro s t he
  exact Subtype.ext (prev_inj s.property.1 t.property.1 (congrArg Subtype.val he))

lemma forward (h : ¬IsSquare (x*y)) (s : winners n x y) (i : Bool)
    (hi : mixed (step s.val i)) : success n x y (step s.val i) := by
  obtain ⟨t,ht⟩ := prev_surj n h s
  have he : prior t.val (back t.val)=s.val := congrArg Subtype.val ht
  have hh : step s.val (back t.val)=t.val := by rw [← he,restore]
  have hu : mixed (step s.val (back t.val)) := hh.symm ▸ t.property.1
  rw [step_inj _ hi hu,hh]
  exact t.property.2.2

end FourSquareRefinement.River
