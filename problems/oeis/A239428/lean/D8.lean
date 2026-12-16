import D7
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem record_info {n d i x a : ℕ} (h : (⟨i,x,a⟩ : Entry) ∈ records n d) :
    i ≤ d ∧ a ≤ d-i ∧ deep a x ∧ deep (d-i-a) (n-i-x) ∧
      (a=d ∨ endsAt x) ∧ (d-i-a=d-a ∨ endsAt (n-i-x)) := by
  obtain ⟨hi,hx,ha⟩ := mem_records.mp h
  obtain ⟨hl,h₁,h₂,h₃⟩ := mem_choices.mp ha
  refine ⟨hi,hl,h₁,h₂,?_⟩
  rcases (mem_sites.mp hx).2 with rfl|⟨ht,hu⟩
  · exact ⟨h₃,Or.inl rfl⟩
  · exact ⟨Or.inr ht,Or.inr hu⟩

theorem valid {n d : ℕ} (e : Entry) (h : e ∈ records n d) :
    start e ∈ ordered (n-d) := by
  obtain ⟨i,x,a⟩ := e
  obtain ⟨hi,ha,hx,hy,_⟩ := record_info h
  have := deep_gt hx
  have := deep_gt hy
  apply mem_ordered.mpr
  refine ⟨hx a le_rfl,?_⟩
  change (intervalCount (n-d-(x-a))).Prime
  rw [show n-d-(x-a) = n-i-x-(d-i-a) by omega]
  exact hy _ le_rfl

theorem injective (n d : ℕ) : Set.InjOn start ↑(records n d) := by
  rintro ⟨i,x,a⟩ he ⟨j,y,b⟩ hf heq
  change x-a=y-b at heq
  obtain ⟨hi,ha,hx,hx',hx₁,hx₂⟩ := record_info he
  obtain ⟨hj,hb,hy,hy',hy₁,hy₂⟩ := record_info hf
  obtain ⟨rfl,rfl⟩ := unique_advance hx hy heq (by omega : a ≤ d) (by omega) hx₁ hy₁
  have := deep_gt hx'
  have := deep_gt hy'
  have hh := unique_advance hx' hy' (by omega) (by omega : d-i-a ≤ d-a) (by omega) hx₂ hy₂
  rw [show i=j by omega]

end A239428.Runs
