import Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Hoffman

abbrev Palette := Fin 6
variable {f : V → Palette} {S : Finset V} {K : Finset Palette} {c : Palette}

open Classical in
noncomputable def missing (f : V → Palette) (K : Finset Palette)
    (v : V) (j : K) : Bool := decide (¬ Sees f v j.val)

-- K contains the other colours still to be read. The known coordinates
-- (including the own-colour slot) agree throughout S.
def Cell (f : V → Palette) (S : Finset V) (K : Finset Palette) (c : Palette) : Prop :=
  (∀ u ∈ S, f u = c) ∧
  ∀ u ∈ S, ∀ v ∈ S, ∀ j, j ∉ K → (Sees f u j ↔ Sees f v j)

theorem whole_class (hf : NL f) (c : Palette) :
    Cell f (Finset.univ.filter fun u => f u = c) (Finset.univ.erase c) c := by
  have no : ∀ u, f u = c → ¬Sees f u c := by
    rintro u hu ⟨w, hw, h⟩
    exact hf.2.1 u w hw (hu.trans h.symm)
  constructor
  · simp
  · intro u hu v hv j hj
    have : j = c := by simpa using hj
    subst j
    exact iff_of_false (no u (Finset.mem_filter.mp hu).2)
      (no v (Finset.mem_filter.mp hv).2)

theorem cell_injection (hf : NL f) (h : Cell f S K c) :
    Set.InjOn (missing f K) ↑S := by
  intro u hu v hv eq
  apply hf.2.2 u v ((h.1 u hu).trans (h.1 v hv).symm)
  intro j
  by_cases hj : j ∈ K
  · simpa [missing] using congrFun eq ⟨j, hj⟩
  · exact h.2 u hu v hv j hj

-- D is any collection of possible remaining words. It may e.g. exclude
-- the all-missing word when there is a neighbour in the residual graph.
theorem cell_capacity (hf : NL f) (h : Cell f S K c)
    (D : Finset (K → Bool)) (allowed : ∀ v ∈ S, missing f K v ∈ D) :
    S.card ≤ D.card :=
  Finset.card_le_card_of_injOn _ allowed (cell_injection hf h)

theorem projection (hf : NL f) (h : Cell f S K c) : S.card ≤ 2^K.card := by
  have a := cell_capacity hf h Finset.univ (fun _ _ => Finset.mem_univ _)
  simpa using a

-- Threshold form of the cheapest-words lower bound. Choose t to be the
-- S.card-th smallest price in D when S is nonempty.
theorem cell_price (hf : NL f) (h : Cell f S K c)
    (D : Finset (K → Bool)) (allowed : ∀ v ∈ S, missing f K v ∈ D)
    (price : (K → Bool) → ℕ) (t : ℕ) :
    S.card * t ≤ (∑ v ∈ S, price (missing f K v)) + ∑ w ∈ D, (t - price w) := by
  classical
  have sub : S.image (missing f K) ⊆ D := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    exact allowed v hv
  have disc : (∑ w ∈ S.image (missing f K), (t - price w)) ≤ ∑ w ∈ D, (t - price w) :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_image (cell_injection hf h)] at disc
  calc
    _ = ∑ _v ∈ S, t := by simp
    _ ≤ ∑ v ∈ S, (price (missing f K v) + (t - price (missing f K v))) :=
      Finset.sum_le_sum fun v _ => by omega
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact Nat.add_le_add_left disc _

#print axioms whole_class
#print axioms cell_capacity
#print axioms projection
#print axioms cell_price
end Hoffman

namespace Hoffman

open Classical in
noncomputable def missCount (f : V → Palette) (j : Palette) : ℕ :=
  (Finset.univ.filter fun v => f v ≠ j ∧ ¬ Sees f v j).card

abbrev other (c : Palette) : Finset Palette := Finset.univ.erase c

def weight (c : Palette) (J : Finset Palette) (w : other c → Bool) : ℕ :=
  ∑ j ∈ J, if hj : j ∈ other c then (w ⟨j,hj⟩).toNat else 0

open Classical in
theorem count_by_columns (f : V → Palette) (J : Finset Palette) :
    (∑ c, ∑ v ∈ Finset.univ.filter (fun u => f u = c),
        weight c J (missing f (other c) v)) = ∑ j ∈ J, missCount f j := by
  unfold missCount
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter (fun v => f v ≠ _ ∧ ¬ Sees f v _)]
  rw [Finset.sum_comm (s := J)]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset V) f
    (fun v => ∑ j ∈ J, if f v ≠ j ∧ ¬Sees f v j then (1 : ℕ) else 0)]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro v hv
  have hc := (Finset.mem_filter.mp hv).2
  unfold weight
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j = c
  · simp [other, hc, h]
  · by_cases see : Sees f v j <;> simp [other, hc, h, Ne.symm h, missing, see]

-- Equation (1) in threshold form, for an arbitrary set of columns J and
-- an arbitrary price cutoff for each of the six own colours.
theorem profile_bound {f : V → Palette} (hf : NL f)
    (J : Finset Palette) (t : Palette → ℕ) :
    (∑ c, ((Finset.univ.filter fun u => f u = c).card * t c -
      ∑ w : other c → Bool, (t c - weight c J w))) ≤ ∑ j ∈ J, missCount f j := by
  rw [← count_by_columns]
  refine Finset.sum_le_sum fun c _ => Nat.sub_le_iff_le_add.mpr ?_
  exact cell_price hf (whole_class hf c) Finset.univ
    (fun _ _ => Finset.mem_univ _) (weight c J) (t c)

#print axioms profile_bound
end Hoffman
