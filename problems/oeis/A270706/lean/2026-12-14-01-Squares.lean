import Scarce
namespace A270706.Level
open Finset Real Filter Moment
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

def axis (n i : ℕ) : Prop := ∃ u : ℕ, shift n (i+1) = (u:ℤ)^2
def axes (n X : ℕ) := (range X).filter (axis n)
def many_axes (X U V : ℕ) :=
  (range (U^2)).filter fun n => 8*n+1 < U^2 ∧ V ≤ (axes n X).card

lemma axis_count {E : Finset ℕ} {U : ℕ} (hE : ∀ n ∈ E, 8*n+1 < U^2) (i : ℕ) :
    (E.filter (fun n => axis n i)).card ≤ U := by
  let s := E.filter (fun n => axis n i)
  have h (n : ℕ) (hn : n ∈ s) : ∃ u : ℕ, shift n (i+1) = (u:ℤ)^2 := (mem_filter.mp hn).2
  choose! f hf using h
  have hs : s.image f ⊆ range U := by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    rw [mem_range]
    have hh := hf n hn
    unfold shift at hh
    have hp : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    have hi : (f n)^2 ≤ 8*n+1 := by
      exact_mod_cast (show (f n:ℤ)^2 ≤ 8*n+1 by linarith)
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hi.trans_lt (hE _ (mem_filter.mp hn).1))
  have hin : Set.InjOn f s := by
    intro a ha b hb he
    have h1 := hf a ha
    have h2 := hf b hb
    rw [he] at h1
    unfold shift at h1 h2
    omega
  simpa [card_image_of_injOn hin] using card_le_card hs

lemma axes_sum {E : Finset ℕ} {U : ℕ} (hE : ∀ n ∈ E, 8*n+1 < U^2) (X : ℕ) :
    ∑ n ∈ E, (axes n X).card ≤ X*U := by
  simp only [axes,card_filter]
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => U) fun i _ => ?_).trans (by simp)
  simpa only [card_filter] using axis_count hE i

lemma axes_bound (X U V : ℕ) : (many_axes X U V).card*V ≤ X*U := by
  have h : ∀ n ∈ many_axes X U V, 8*n+1 < U^2 := fun n hn => (mem_filter.mp hn).2.1
  rw [←smul_eq_mul,←sum_const]
  exact (sum_le_sum (fun n hn => (mem_filter.mp hn).2.2)).trans (axes_sum h X)

end
end A270706.Level
