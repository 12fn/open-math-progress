import D68
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open Classes
variable {δ : ℝ} {b L J : ℕ → ℕ} {f : ∀ k, ℕ → Fin (J k)}

theorem finite_window (h : Law f δ b L) {I : Finset ℕ} {w k : ℕ → ℕ} {s : ℕ}
    (hp : Pattern f I w k s) (M B : ℕ) :
    ∃ a > B, ∃ l > B, δ*l ≤ ((active a l M I w).card:ℝ) := by
  obtain ⟨Y,hy,hu,hv⟩ := ((h.start.eventually (eventually_gt_atTop B)).and
    ((h.length.eventually (eventually_gt_atTop B)).and (h.high I w k s hp M))).exists
  exact ⟨b Y,hy,L Y,hu,hv⟩

theorem progression {D x y : ℕ} (hxy : x < y) (he : f D x = f D y) :
    Pattern f (range (D+1)) (fun j => j*(y-x)) (fun _ => D) 0 := by
  refine ⟨⟨0,mem_range.mpr (by omega),zero_mul _⟩,?_,?_⟩
  · rw [sum_const,card_range,nsmul_eq_mul,rate,one_div,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast Nat.lt_two_pow_self (n:=D)
  · intro i hi
    have := mem_range.mp hi
    exact ⟨x,y,i,by omega,he,by rw [zero_add,← mul_add,Nat.sub_add_cancel hxy.le]⟩

theorem collision {J : ℕ} (f : ℕ → Fin J) {X : Finset ℕ} (h : J < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ f x = f y := by
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : X => f x.val)
    (by rw [Fintype.card_fin,Fintype.card_coe];exact h)
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun h => hne (Subtype.ext h)) with h|h
  · exact ⟨x,x.property,y,y.property,h,he⟩
  · exact ⟨y,y.property,x,x.property,h,he.symm⟩

theorem common_progressions :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : ℕ, ∃ J : ℕ, ∀ X : Finset ℕ, J < X.card →
    ∃ x ∈ X, ∃ y ∈ X, x < y ∧ ∀ M B : ℕ, ∃ a > B, ∃ l > B,
      δ*l ≤ ((active a l M (range (D+1)) (fun j => j*(y-x))).card:ℝ) := by
  obtain ⟨δ,J,f,b,L,h⟩ := law
  refine ⟨δ,h.pos,fun D => ⟨J D,?_⟩⟩
  intro X hX
  obtain ⟨x,hx,y,hy,hxy,he⟩ := collision (f D) hX
  exact ⟨x,hx,y,hy,hxy,finite_window h (progression hxy he)⟩

end

end A239428.Spectrum
