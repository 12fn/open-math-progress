import Exclusion
open Finset
namespace Plane.OrderSeven
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def block : S F → Finset (S F)
  | .inl (x,y) => insert (.inr (some x)) (univ.image (fun m => .inl (m,x*m-y)))
  | .inr (some a) => insert (.inr none) (univ.image (fun b => .inl (a,b)))
  | .inr none => insert (.inr none) ((univ : Finset F).image (fun a => .inr (some a)))

lemma blk (v w : S F) : w ∈ block v ↔ inc v w := by
  rcases v with ⟨x,y⟩|(_|x) <;> rcases w with ⟨m,b⟩|(_|m) <;>
    simp [inc,block,eq_sub_iff_add_eq,eq_comm,add_comm]

lemma degree (v : S F) : #(block v) = Fintype.card F + 1 := by
  rcases v with ⟨x,y⟩|(_|x) <;> rw [block, card_insert_of_notMem (by simp),
    card_image_of_injective _ (by intro _ _ h; simp at h; tauto),card_univ]

omit [Fintype F] [DecidableEq F] in
lemma joinAffine (x y a b : F) (ne : (x,y) ≠ (a,b)) :
    ∃! v : S F, inc (.inl (x,y)) v ∧ inc (.inl (a,b)) v := by
  by_cases h : x = a
  · subst a
    refine ⟨.inr (some x),⟨rfl,rfl⟩,?_⟩
    rintro (⟨m,c⟩|d) ⟨h₁,h₂⟩
    · simp only [inc] at h₁ h₂
      exact (ne (Prod.ext rfl (add_right_cancel (h₁.trans h₂.symm)))).elim
    · exact congrArg Sum.inr (Eq.symm h₁)
  let m := (y-b)/(x-a)
  have hm : m * (x-a) = y-b := (eq_div_iff (sub_ne_zero.mpr h)).mp rfl
  refine ⟨.inl (m,x*m-y),⟨?_,?_⟩,?_⟩
  · simp [inc]
  · simp only [inc]
    linear_combination hm
  · rintro (⟨u,c⟩|d) ⟨h₁,h₂⟩
    · simp only [inc] at h₁ h₂
      have e : u = m := by
        apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
        linear_combination h₂ - h₁
      subst u
      exact congrArg Sum.inl (Prod.ext rfl (by dsimp; linear_combination h₁))
    · exact (h (Option.some.inj ((show some x = d from h₁).trans (Eq.symm h₂)))).elim

omit [Fintype F] [DecidableEq F] in
lemma joinIdeal (x y : F) (d : Option F) :
    ∃! v : S F, inc (.inl (x,y)) v ∧ inc (.inr d) v := by
  cases d with
  | none =>
    refine ⟨.inr (some x),⟨rfl,Or.inl rfl⟩,?_⟩
    rintro (⟨m,b⟩|e) <;> simp [inc,eq_comm]
  | some m =>
    refine ⟨.inl (m,x*m-y),by simp [inc],?_⟩
    rintro (⟨a,b⟩|e) <;> simp [inc] <;> grind

omit [Fintype F] [DecidableEq F] in
lemma join (p q : S F) (hne : p ≠ q) : ∃! v : S F, inc p v ∧ inc q v := by
  rcases p with ⟨x,y⟩|d <;> rcases q with ⟨a,b⟩|e
  · exact joinAffine x y a b (fun h => hne (congrArg Sum.inl h))
  · exact joinIdeal x y e
  · simpa only [and_comm] using joinIdeal a b d
  · refine ⟨.inr none,⟨Or.inr rfl,Or.inr rfl⟩,?_⟩
    rintro (⟨m,c⟩|f) <;> simp [inc] <;> grind

def design (ord : Fintype.card F = 7) : Design (S F) where
  N := block
  size := by simp [S,ord]
  symm x y := by simp only [blk,mirror x]
  reg x := by rw [degree,ord]
  uniq x y ne := by
    obtain ⟨v,h,h'⟩ := join x y ne
    rw [card_eq_one]
    exact ⟨v,eq_singleton_iff_unique_mem.mpr (by simp only [mem_inter,blk]; exact ⟨h,h'⟩)⟩
end Plane.OrderSeven
