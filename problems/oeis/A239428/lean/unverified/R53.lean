import R52
namespace A239428.Grid
open OMA.S_oeis_a239428 A239428.Sift A239428.Ramp
open Triple (order depth)
open Finset Filter
open scoped Classical

abbrev Cell := ℕ × ℕ
abbrev Color := Bool × Bool

def label (N l x : ℕ) := 2*N+x-l

noncomputable def cloud (N h : ℕ) (R : Finset ℕ) (c : Color) (i : Cell) :=
  ((rows N h R i.1 i.2).filter fun x =>
    gateAt 0 c.1 (x+1) ∧ gateAt 0 c.2 (i.1+i.2-x+1)).image (label N i.1)

theorem has_test {x : ℕ} (hx : endsAt x) : ∃ b, gateAt 0 b (x+1) := by
  obtain ⟨u,hl,hu,b,h⟩ := Triple.transition (Nat.le_succ x)
    (show ¬ ((intervalCount x).Prime ↔ (intervalCount (x+1)).Prime) from fun h => hx.2 (h.mp hx.1))
  exact ⟨b,by rwa [show u = x+1 by omega] at h⟩

theorem color_cover {N h : ℕ} {R : Finset ℕ} {i : Cell} (hi : i.1 ≤ 2*N) :
    (rows N h R i.1 i.2).card ≤ ∑ c : Color, (cloud N h R c i).card := by
  let D := (rows N h R i.1 i.2).image (label N i.1)
  have hd : D.card = (rows N h R i.1 i.2).card := by
    apply Finset.card_image_of_injOn
    intro x _ y _ he
    unfold label at he
    omega
  have ht : D ⊆ univ.biUnion (fun c => cloud N h R c i) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,h₁,h₂,_⟩ := rows_info hx
    obtain ⟨a,ha⟩ := has_test h₁
    obtain ⟨b,hb⟩ := has_test h₂
    exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨hx,ha,hb⟩,rfl⟩⟩
  rw [← hd]
  exact (card_le_card ht).trans card_biUnion_le

theorem label_info {N h : ℕ} {R : Finset ℕ} {c : Color} {i : Cell} {z : ℕ}
    (hi : i.1+i.2 ≤ 2*N) (hz : z ∈ cloud N h R c i) :
    z ≤ 4*N ∧ ∃ x y, x+y=i.1+i.2 ∧ z+i.1=2*N+x ∧ z+y=2*N+i.2 ∧
      depth (order N) ≤ x ∧ depth (order N) ≤ y ∧
      gateAt 0 c.1 (x+1) ∧ gateAt 0 c.2 (y+1) ∧
      deep h y ∧ (intervalCount x).Prime ∧ ∀ j ∈ R, x ∉ ordered (i.1+j+1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  obtain ⟨ht,he,_,_,hd,h₃,h₄,h₅⟩ := rows_info hx
  unfold label
  exact ⟨by omega,x,i.1+i.2-x,by omega,by omega,by omega,h₃,h₄,h₁,h₂,hd,he.1,h₅⟩
end A239428.Grid
