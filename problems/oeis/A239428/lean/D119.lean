import D118
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

variable {x u v : ℕ}

theorem forced (hp : Previous n) (hx : (intervalCount x).Prime)
    (hb : 53 ≤ n-x) (h₁ : x ∉ ordered n) (hf : ¬Free n x)
    (he : ordered n = {u,v}) : v ∈ ordered (n-x) := by
  obtain ⟨y,hy,hm,hn⟩ := avoid_one hp hx hb h₁ hf u
  rw [he,mem_insert,mem_singleton] at hm
  rwa [← hm.resolve_left hn]

theorem exchange (hp : Previous n) (he : ordered n = {u,v}) (hu : u+v=n)
    (hl : u < v) (hx : (intervalCount x).Prime) (hb : 53 ≤ n-x)
    (h₁ : x ∉ ordered n) (h₂ : 53 ≤ u+x) (hd : x ≠ v-u)
    (h₃ : ¬(intervalCount (x-(v-u))).Prime) : Free n x ∨ Free n (v-x) := by
  have hx' := pos_of_good hx
  by_contra! h
  have ht := (mem_ordered.mp (forced hp hx hb h₁ h.1 he)).2
  have hz := (mem_ordered.mp (forced hp hx hb h₁ h.1 (by rw [he,pair_comm] :
    ordered n = {v,u}))).2
  have := pos_of_good ht
  have em : n-x-u = v-x := by omega
  rw [em] at hz
  have hf : v-x ∉ ordered n := by rw [he,mem_insert,mem_singleton];omega
  have hr := (mem_ordered.mp (forced hp hz (by omega) hf h.2 he)).2
  exact h₃ (by rwa [show x-(v-u)=n-(v-x)-v by omega])

theorem four_min (hx : (intervalCount x).Prime) : 4 ≤ x := by
  by_contra! h
  interval_cases x <;> revert hx <;> decide

theorem tiny (hp : Previous n) (he : ordered n = {u,v}) (hu : u+v=n)
    (hl : u < v) (hb : 53 ≤ u) :
    ∃ x ∈ ({4,6} : Finset ℕ), Free n x ∨ Free n (v-x) := by
  by_cases hd : v-u = 4
  · refine ⟨6,by simp,exchange hp he hu hl (by decide) (by omega)
      (by rw [he,mem_insert,mem_singleton];omega) (by omega) (by omega)
      (fun h => by have := four_min h;omega)⟩
  · refine ⟨4,by simp,exchange hp he hu hl (by decide) (by omega)
      (by rw [he,mem_insert,mem_singleton];omega) (by omega) (by omega)
      (fun h => by have := four_min h;omega)⟩

end A239428.Point
