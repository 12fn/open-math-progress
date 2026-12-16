import D60
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


theorem total_counts (A : Finset ℕ) (Y : ℕ) :
    (∑ t : ZMod P, counts A Y t)*P = ((A.card:ℝ)*log Y^2)^2 := by
  have hp : (0:ℝ) < P := by exact_mod_cast NeZero.pos P
  have hh : (A ×ˢ A).card = ∑ t : ZMod P, (sums A t).card :=
    card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => (z.1:ZMod P)+z.2)
      (fun _ _ => mem_univ _)
  simp only [counts,← mul_sum,← Nat.cast_sum,← hh,card_product,Nat.cast_mul]
  field_simp

theorem first_moment {c : ℝ} (hc : 0 < c) (hp : P = 5*N)
    (ha : c*N ≤ A.card*log Y^2) :
    4*(c^2/100)*P ≤ ∑ t : ZMod P, counts A Y t := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < P by exact_mod_cast NeZero.pos P)
  rw [total_counts,hp,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (pow_le_pow_left₀ (by positivity) ha 2)
  exact le_of_eq (by ring)

variable {ι : Type} {I : Finset ι} {τ : ℝ} {u : ι → ZMod P}

def origins (A : Finset ℕ) (Y : ℕ) (τ : ℝ) (I : Finset ι) (u : ι → ZMod P) :=
  (univ : Finset (ZMod P)).filter fun t => ∀ i ∈ I, τ < counts A Y (t+u i)

theorem local_cost (ht : 0 < τ) (t : ZMod P) :
    τ*counts A Y t ≤ 2*τ^2 + τ*(if t ∈ origins A Y τ I u then counts A Y t else 0) +
        ∑ i ∈ I, (counts A Y (t+u i) - counts A Y t)^2 := by
  have h0 : 0 ≤ ∑ i ∈ I, (counts A Y (t+u i) - counts A Y t)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  split
  · linarith [sq_nonneg τ]
  · rename_i h
    simp only [origins,mem_filter,mem_univ,true_and] at h
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    have hl := single_le_sum (f := fun i => (counts A Y (t+u i) - counts A Y t)^2)
      (fun _ _ => sq_nonneg _) hi
    have he : 0 ≤ (counts A Y (t+u i) - counts A Y t + τ/2)^2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hh ht.le]

end

end A239428.Spectrum
