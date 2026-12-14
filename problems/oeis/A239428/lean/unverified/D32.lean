import D31
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

def active (A : Finset ℕ) (k q r : ℕ) :=
  A.filter fun x => x%q ∈ compatible A k q r

theorem active_large {r : ℕ} (hr : r < q) (hm : 3*q < 4*(fat A k q).card) :
    A.card ≤ 4*k*(active A k q r).card := by
  let D := active A k q r
  let I := compatible A k q r
  have ht : Set.MapsTo (fun x => x%q) D I := fun _ h => (mem_filter.mp h).2
  have he (a) (ha : a ∈ I) : A.card ≤ 2*k*q*(bucket D q a).card := by
    have hh : bucket A q a ⊆ bucket D q a := by
      intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,by rwa [h]⟩,h⟩
    exact ((mem_filter.mp (mem_filter.mp ha).1).2).trans (Nat.mul_le_mul_left _ (card_le_card hh))
  have hu := sum_le_sum he
  rw [sum_const,smul_eq_mul,← mul_sum,show ∑ a ∈ I, (bucket D q a).card = D.card
    from (card_eq_sum_card_fiberwise ht).symm] at hu
  apply le_of_mul_le_mul_left _ (by omega : 0 < q)
  change _ ≤ q*(4*k*D.card)
  have hh : q ≤ 2*I.card := matched hr hm
  linarith only [hu,Nat.mul_le_mul_right A.card hh]

theorem pair_many (s : Block A N K L Y k q c R) {r : ℕ} (hr : r < q)
    (hm : 3*q < 4*(fat A k q).card) :
    A.card^2 ≤ 16*k^2*q*((A ×ˢ A).filter fun z =>
      (z.1+z.2)%q=r ∧ loss R L Y (z.1+z.2) ≤ 1/2).card := by
  let P := fun t => t%q=r ∧ loss R L Y t ≤ 1/2
  let D := active A k q r
  let f := fun x => (A.filter fun y => P (x+y)).card
  have h₁ (x) (hx : x ∈ D) : A.card ≤ 4*k*q*f x := by
    let b := back q r (x%q)
    have hb : b ∈ fat A k q := (mem_filter.mp (mem_filter.mp hx).2).2
    have hs : (bucket A q b).filter (fun y => loss R L Y (x+y) ≤ 1/2) ⊆
        A.filter fun y => P (x+y) := by
      intro y hy
      obtain ⟨hy,hL⟩ := mem_filter.mp hy
      obtain ⟨ha,h⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨ha,?_,hL⟩
      rw [Nat.add_mod,h]
      exact back_add hr (Nat.mod_lt _ s.hq)
    have ht : (bucket A q b).card ≤ 2*f x :=
      (half_clean s hb x).trans (Nat.mul_le_mul_left _ (card_le_card hs))
    exact (mem_filter.mp hb).2.trans ((Nat.mul_le_mul_left _ ht).trans_eq (by ring))
  have h₂ := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum] at h₂
  have h₃ : ∑ x ∈ D, f x ≤ ∑ x ∈ A, f x :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => Nat.zero_le _
  have he : ((A ×ˢ A).filter fun z => P (z.1+z.2)).card = ∑ x ∈ A, f x := by
    rw [card_eq_sum_ones,sum_filter,sum_product]
    apply sum_congr rfl
    intro x hx
    unfold f
    rw [card_eq_sum_ones,sum_filter]
  rw [he]
  have h₀ : A.card ≤ 4*k*D.card := active_large hr hm
  linarith only [Nat.mul_le_mul_right A.card h₀, Nat.mul_le_mul_left (4*k) h₂,
    Nat.mul_le_mul_left (16*k^2*q) h₃]

end A239428.Classes
