import GridHits
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m r t d x y c D R U b : ℕ} {l u v : List ℕ} {S : Finset ℕ}
theorem payment20 (b m c D : ℕ) (hu : 0 < U) (hr : U ≤ r) (ht : t ≤ R) :
    U*(∑ d ∈ range m, (visits20 b c D r t d).card*(2*t)) ≤ m*(2*U*R+D) := by
  let E := offsets c D m r t
  let H := fun d => (visits20 b c D r t d).card
  have he : (∑ d ∈ range m, H d*(2*t)) = ∑ d ∈ E, H d*(2*t) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hne
    have : H i=0 := by
      by_contra! h
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact hne (mem_filter.mpr ⟨hi,card_pos.mpr ⟨x,mem_filter.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩⟩⟩)
    rw [this,zero_mul]
  have h1 (d) (_ : d ∈ E) :
      U*(H d*(2*t)) ≤ 2*U*R+D*(r.gcd t) := by
    have hv : 2*(H d-1)*(U*t) ≤ D*r.gcd t :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans (visits_scale b c D r t d)
    calc
      _ ≤ U*((H d-1+1)*(2*t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2*U*t+2*(H d-1)*(U*t) := by ring
      _ ≤ 2*U*R+2*(10*D*r.gcd t) := Nat.add_le_add (Nat.mul_le_mul_left _ ht)
        (Nat.mul_le_mul_left _ hv)
      _ = _ := by ring
  have h2 : E.card ≤ m := (card_le_card (filter_subset _ _)).trans (by simp)
  have h3 : E.card*r.gcd t ≤ m := offsets_card (hu.trans_le hr)
  change U*(∑ d ∈ range m, H d*(2*t)) ≤ _
  rw [he,mul_sum]
  apply (sum_le_sum h1).trans
  rw [sum_const,smul_eq_mul]
  linarith only [Nat.mul_le_mul_right (2*U*R) h2,Nat.mul_le_mul_right (D) h3]

theorem efficient_budget20 (b m c D : ℕ) (hu : 0 < U) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*budget20 b S m c D ≤ S.card^2*m*(2*U*R+D) := by
  rw [budget20_eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ S, ∑ _t ∈ S, m*(2*U*R+D) := by
      apply sum_le_sum; intro r hr; rw [Finset.mul_sum]
      exact sum_le_sum (fun t ht => payment20 b m c D hu (hS r hr).1 (hS t ht).2)
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

end ZeroSpacing.Word


