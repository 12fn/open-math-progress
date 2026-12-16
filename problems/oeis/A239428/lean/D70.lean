import D69
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {δ : ℝ} {b L J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem thinning (f : ∀ k, ℕ → Fin (J k)) {X : Set ℕ} (hx : X.Infinite) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, u n ∈ X) ∧
      ∀ i j, i ≤ j → f (i+1) (u i) = f (i+1) (u j) := by
  let a := Nat.nth (fun n => n ∈ X)
  have hX : (Set.ofPred (fun n => n ∈ X)).Infinite := hx
  have ha : StrictMono a := Nat.nth_strictMono hX
  have hb (i : ℕ) : ∃ t, ∀ᶠ Y in scales, f (i+1) (a Y) = t := by
    obtain ⟨c,hc⟩ := freeze (fun Y _ => f (i+1) (a Y))
    exact ⟨c 0,hc 0⟩
  choose t ht using hb
  have hh (n : ℕ) : ∃ᶠ Y : ℕ in atTop, ∀ i ∈ range (n+1), f (i+1) (a Y) = t i := by
    have he : ∀ᶠ Y in scales, ∀ i ∈ range (n+1), f (i+1) (a Y) = t i :=
      (eventually_all_finset _).mpr fun i _ => ht i
    exact he.frequently.filter_mono scales_le
  obtain ⟨g,hg,hc⟩ := extraction_forall_of_frequently hh
  refine ⟨a ∘ g,ha.comp hg,fun n => Nat.nth_mem_of_infinite hX _,?_⟩
  intro i j hij
  exact (hc i i (mem_range.mpr (by omega))).trans (hc j i (mem_range.mpr (by omega))).symm

theorem cost_bound (n : ℕ) : ∑ i ∈ range n, rate (i+1) ≤ 1 := by
  suffices (∑ i ∈ range n, rate (i+1)) + rate n = 1 by linarith [rate_pos n]
  induction n with
  | zero => simp [rate]
  | succ n ih =>
    rw [sum_range_succ]
    have he : rate (n+1) = rate n/2 := by unfold rate;rw [pow_succ];ring
    linarith

theorem chain {u : ℕ → ℕ} (hu : ∀ i j, i ≤ j → f (i+1) (u i) = f (i+1) (u j))
    (r : ℕ) : Pattern f (range (r+1)) u (fun i => i+1) (u r) := by
  refine ⟨⟨r,mem_range.mpr (by omega),rfl⟩,cost_bound _,?_⟩
  intro i hi
  have := mem_range.mp hi
  exact ⟨u r,u i,1,by omega,(hu i r (by omega)).symm,by ring⟩

theorem infinite_patterns :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X : Set ℕ, X.Infinite →
    ∃ u : ℕ → ℕ, StrictMono u ∧ (∀ n, u n ∈ X) ∧
    ∀ r M B : ℕ, ∃ a > B, ∃ l > B, δ*l ≤ ((active a l M (range (r+1)) u).card:ℝ) := by
  obtain ⟨δ,J,f,b,L,h⟩ := law
  refine ⟨δ,h.pos,?_⟩
  intro X hx
  obtain ⟨u,hu,hh,he⟩ := thinning f hx
  exact ⟨u,hu,hh,fun r => finite_window h (chain he r)⟩

end

end A239428.Spectrum
