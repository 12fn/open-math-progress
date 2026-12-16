import D6
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

noncomputable def sites (n i : ℕ) :=
  if i = 0 then ordered n else ends (n-i)

noncomputable def choices (m t x : ℕ) :=
  (range (t+1)).filter fun a =>
    deep a x ∧ deep (t-a) (m-x) ∧ (a=t ∨ endsAt x)

abbrev Entry := Σ _ : ℕ, Σ _ : ℕ, ℕ

noncomputable def records (n d : ℕ) : Finset Entry :=
  (range (d+1)).sigma fun i =>
    (sites n i).sigma fun x => choices (n-i) (d-i) x

def start (e : Entry) := e.2.1-e.2.2

theorem mem_sites {n i x : ℕ} :
    x ∈ sites n i ↔ x ∈ ordered (n-i) ∧
      (i=0 ∨ endsAt x ∧ endsAt (n-i-x)) := by
  by_cases hi : i=0 <;> simp [sites,hi,ends]

theorem mem_choices {m t x a : ℕ} :
    a ∈ choices m t x ↔
      a ≤ t ∧ deep a x ∧ deep (t-a) (m-x) ∧ (a=t ∨ endsAt x) := by
  simp [choices]

theorem mem_records {n d i x a : ℕ} :
    (⟨i,x,a⟩ : Entry) ∈ records n d ↔
      i ≤ d ∧ x ∈ sites n i ∧ a ∈ choices (n-i) (d-i) x := by
  simp [records]

theorem deep_of_forward {x a : ℕ} (h : ∀ j ≤ a, (intervalCount (x+j)).Prime) :
    deep a (x+a) := by
  intro i hi
  rw [show x+a-i=x+(a-i) by omega]
  exact h _ (by omega)

theorem unique_advance {x y a b t : ℕ}
    (hx : deep a x) (hy : deep b y) (he : x-a=y-b)
    (ha : a ≤ t) (hb : b ≤ t) (hx' : a=t ∨ endsAt x) (hy' : b=t ∨ endsAt y) :
    x=y ∧ a=b := by
  have := deep_gt hx
  have := deep_gt hy
  rcases lt_trichotomy x y with h | h | h
  · have := spacing (hx'.resolve_left (by omega)) hy h
    omega
  · omega
  · have := spacing (hy'.resolve_left (by omega)) hx h
    omega

end A239428.Runs
