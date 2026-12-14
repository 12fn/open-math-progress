import J32
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {ι : Type*} [Fintype ι] {M : ι → Move P}

def charge (r : ℕ) (f : ι → Option Cell) := ∏ i, price r (f i)

theorem charge_total (ι : Type*) [Fintype ι] (r : ℕ) :
    (∑ f : ι → Option Cell, charge r f) = (1+16641*rho^r)^Fintype.card ι := by
  unfold charge
  rw [← Fintype.prod_sum (κ := fun _ => Option Cell) (fun _ : ι => price r)]
  simp only [price_sum,prod_const,card_univ]

def boost (M : ι → Move P) (r : ℕ) (z : ZMod P) := ∏ i, (M i).factor z ^ r

theorem boost_bound (M : ι → Move P) (r : ℕ) (z : ZMod P) : ‖boost M r z‖ ≤ 1 := by
  rw [boost,norm_prod]
  refine prod_le_one (fun _ _ => norm_nonneg _) ?_
  intro i hi
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) ((M i).factor_le z)

theorem boost_price (M : ι → Move P) (r : ℕ) (z : ZMod P) :
    ‖boost M r z‖ ≤ charge r (code M z) := by
  rw [boost,norm_prod,charge]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact (M i).price_bound z r

theorem Separate.sum (hs : Separate A M) (r : ℕ) :
    (∑ z ∈ univ.filter (High A), ‖boost M r z‖) ≤ (1+16641*rho^r)^Fintype.card ι := by
  have hi : Set.InjOn (code M) ↑(univ.filter (High A)) :=
    fun _ hz _ hw => hs.inj (mem_filter.mp hz).2 (mem_filter.mp hw).2
  apply (sum_le_sum (fun z _ => boost_price M r z)).trans
  rw [← sum_image hi,← charge_total]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    prod_nonneg (fun _ _ => (price_pos ..).le)

end
end A239428.Cyclic
