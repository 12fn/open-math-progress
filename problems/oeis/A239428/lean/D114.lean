import D113
namespace A239428.Frequent
open OMA.S_oeis_a239428 Finset Batch Explicit
open Triple (order)
open scoped Classical
variable {n m u v G : ℕ}

def high (n : ℕ) := (Ioc (n/4) n).filter fun t =>
  1 < a t ∧ n ≤ 40800*(order n+2)^4*a t

def cell (u v t : ℕ) :=
  (group u ×ˢ group v).filter (fun z => z.1+z.2=t)

theorem cell_bound (u v t : ℕ) : (cell u v t).card ≤ (group v).card := by
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ hz => (mem_product.mp (mem_filter.mp hz).1).2
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' he
    have hh : x+y=t := (mem_filter.mp h).2
    have hh' : x'+y'=t := (mem_filter.mp h').2
    change y=y' at he
    exact Prod.ext (by dsimp;omega) he

theorem cell_le (h : u+v=n) (t : ℕ) : (cell u v t).card ≤ 2*a t := by
  apply le_trans _ (fiber_le 0 n t)
  apply card_le_card
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hu : group u ⊆ good 0 n :=
    filter_subset_filter _ (Ioc_subset_Ioc (by omega) (by omega))
  have hv : group v ⊆ good 0 n :=
    filter_subset_filter _ (Ioc_subset_Ioc (by omega) (by omega))
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hu hx,hv hy⟩,he⟩

theorem cell_total (h : u+v=n) : (group u).card*(group v).card =
    ∑ t ∈ Ioc (n/4) n, (cell u v t).card := by
  rw [← card_product]
  apply card_eq_sum_card_fiberwise (f:=fun z : ℕ × ℕ => z.1+z.2)
  intro z hz
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have hu := mem_Ioc.mp (mem_filter.mp hx).1
  have hv := mem_Ioc.mp (mem_filter.mp hy).1
  exact mem_Ioc.mpr ⟨by dsimp;omega,by dsimp;omega⟩

theorem loss (h : Enough n u v) {t : ℕ} (ht : t ∈ Ioc (n/4) n) (hh : t ∉ high n) :
    2*n*(cell u v t).card ≤ (group u).card*(group v).card := by
  have hl := cell_le h.total t
  by_cases hv : 1 < a t
  · have hp : 40800*(order n+2)^4*a t < n :=
      lt_of_not_ge fun he => hh (mem_filter.mpr ⟨ht,hv,he⟩)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 10200*(order n+2)^4)
    linarith only [Nat.mul_le_mul h.first h.second,
      Nat.mul_le_mul_left n hp.le,Nat.mul_le_mul_left (20400*n*(order n+2)^4) hl]
  · have hh' : (cell u v t).card ≤ 2 := by omega
    linarith only [h.product,Nat.mul_le_mul_left n hh',Nat.zero_le n]

end A239428.Frequent
