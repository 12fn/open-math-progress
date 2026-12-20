import Mathlib

/- A formal reduction of the four-dimensional coding problem to one planar
   predicate. The planar predicate is checked outside Lean. -/
noncomputable section
open Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace Nine

abbrev I := Fin 29

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V]

def zeros (g : I → V →ₗ[K] K) (x : V) : Finset I := univ.filter fun i => g i x = 0

lemma zeros_zero (g : I → V →ₗ[K] K) : zeros g 0 = univ := by
  simp [zeros]

@[simp] lemma mem_zeros {g : I → V →ₗ[K] K} {x : V} {i : I} :
    i ∈ zeros g x ↔ g i x = 0 := by simp [zeros]

def vanish (g : I → V →ₗ[K] K) (s : Finset I) : Submodule K V :=
  LinearMap.ker (LinearMap.pi (fun i : ↥s => g i))

lemma mem_vanish (g : I → V →ₗ[K] K) (s : Finset I) (x : V) :
    x ∈ vanish g s ↔ s ⊆ zeros g x := by
  simp [vanish, LinearMap.mem_ker, funext_iff, Finset.subset_iff]

lemma lower (g : I → V →ₗ[K] K) (s : Finset I) :
    finrank K V ≤ s.card + finrank K (vanish g s) := by
  let p := LinearMap.pi (fun i : ↥s => g i)
  have h := (LinearMap.range p).finrank_le
  rw [finrank_pi, Fintype.card_coe] at h
  exact p.finrank_range_add_finrank_ker ▸ Nat.add_le_add_right h _

lemma sum_boole_nat {α : Type} (p : α → Prop) [DecidablePred p] (s : Finset α) :
    (∑ a ∈ s, if p a then 1 else 0) = (s.filter p).card := by
  simp

-- Double counting the zeros of all words of any subspace U.
theorem incidences (g : I → V →ₗ[K] K) (U : Submodule K V) [Fintype U] :
    ∑ x : U, (zeros g x).card =
      ∑ i : I, Fintype.card K ^ finrank K (LinearMap.ker ((g i).domRestrict U)) := by
  simp_rw [zeros, ← sum_boole_nat]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_boole_nat, ← Module.card_eq_pow_finrank]
  exact (Fintype.card_subtype (fun x : U => g i x = 0)).symm

variable [Fintype V]
variable (q : Fintype.card K = 9) (g : I → V →ₗ[K] K)
variable (small : ∀ x : V, x ≠ 0 → (zeros g x).card ≤ 5)
include q small

theorem triple_upper (s : Finset I) (hs : s.card = 3) :
    finrank K (vanish g s) ≤ 1 := by
  let U := vanish g s
  let N := 9 ^ finrank K U
  have hN : Fintype.card U = N := by rw [Module.card_eq_pow_finrank (K := K), q]
  have ub : ∑ x : U, (zeros g x).card ≤ 5*N + 24 := by
    calc
      _ ≤ ∑ x : U, (5 + if x = 0 then 24 else 0) := by
        refine sum_le_sum ?_
        intro x _
        by_cases e : x = 0
        · simp [e, zeros_zero, I]
        · simpa [e] using small x (fun h => e (Subtype.ext h))
      _ = _ := by simp [sum_add_distrib, hN, Nat.mul_comm]
  have lb : (∑ i : I, (N + if i ∈ s then 8*N else 0)) ≤
      ∑ x : U, 9 * (zeros g x).card := by
    rw [← mul_sum, incidences, q, mul_sum]
    apply sum_le_sum
    intro i _
    let p := (g i).domRestrict U
    change N + _ ≤ 9 * 9 ^ finrank K (LinearMap.ker p)
    by_cases hi : i ∈ s
    · have hp : p = 0 := by
        ext x
        exact mem_zeros.mp ((mem_vanish g s x).mp x.property hi)
      rw [if_pos hi, hp, LinearMap.ker_zero, finrank_top]
      unfold N
      omega
    · rw [if_neg hi, add_zero, mul_comm, ← pow_succ]
      apply Nat.pow_le_pow_right (by decide)
      have h := (LinearMap.range p).finrank_le
      rw [finrank_self] at h
      have := p.finrank_range_add_finrank_ker
      omega
  rw [← mul_sum, sum_add_distrib, ← sum_filter] at lb
  simp [hs, I] at lb
  by_contra! hn
  have : 9 ^ 2 ≤ N := Nat.pow_le_pow_right (by decide) hn
  omega

omit q small in
lemma moment (t : ℕ) :
    ∑ x : V, (zeros g x).card.choose t =
    ∑ s ∈ (univ : Finset I).powersetCard t, Fintype.card K ^ finrank K (vanish g s) := by
  have hz (x : V) : (zeros g x).powersetCard t =
      ((univ : Finset I).powersetCard t).filter (fun s => s ⊆ zeros g x) := by
    ext
    simp [mem_powersetCard, and_comm]
  simp_rw [← card_powersetCard, hz, ← sum_boole_nat]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_boole_nat, ← Module.card_eq_pow_finrank]
  simp_rw [← mem_vanish]
  exact (Fintype.card_subtype (fun x : V => x ∈ vanish g s)).symm

variable (dim : finrank K V = 4)
include dim
lemma triples :
    ∑ x ∈ univ.erase (0 : V), (zeros g x).card.choose 3 = 29232 := by
  have h : ∑ x : V, (zeros g x).card.choose 3 = 32886 := by
    rw [moment]
    calc
      _ = ∑ _s ∈ (univ : Finset I).powersetCard 3, 9 := by
        apply sum_congr rfl
        intro s hs
        have h := (mem_powersetCard.mp hs).2
        have hu := triple_upper q g small s h
        have hl := lower g s
        rw [show finrank K (vanish g s) = 1 by omega, q, pow_one]
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin]; decide +kernel
  rw [← add_sum_erase _ _ (mem_univ (0 : V)), zeros_zero, card_univ, Fintype.card_fin] at h
  rw [show Nat.choose 29 3 = 3654 by decide +kernel] at h
  omega

-- Rank of the common kernel for one or two coordinates as well as triples.
lemma rank_small (s : Finset I) (hs : s.card ≤ 3) :
    finrank K (vanish g s) = 4 - s.card := by
  have hc : 3 ≤ (univ : Finset I).card := by simp [I]
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq (subset_univ s) hs hc
  have hu := triple_upper q g small t ht
  have hl := lower g s
  have hr := lower g (t \ s)
  have hst' : vanish g s ⊓ vanish g (t \ s) ≤ vanish g t := by
    intro x hx
    rw [mem_vanish]
    obtain ⟨u,v⟩ := Submodule.mem_inf.mp hx
    rw [mem_vanish] at u v
    intro i hi
    by_cases h : i ∈ s
    · exact u h
    · exact v (mem_sdiff.mpr ⟨hi,h⟩)
  have hm := Submodule.finrank_mono hst'
  have hp := Submodule.finrank_sup_add_finrank_inf_eq (vanish g s) (vanish g (t \ s))
  have hb := (vanish g s ⊔ vanish g (t \ s)).finrank_le
  rw [card_sdiff_of_subset hst] at hr
  omega

/-- Realize a 28-point set as 28 linear forms on a three-dimensional
    space. Every pair of forms has joint kernel of dimension one.
    The erased index labels the projection centre. -/
def Planar (K : Type) [Field K] : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module K W] [FiniteDimensional K W],
    finrank K W = 3 →
    ∀ (i : I) (a : I → W →ₗ[K] K),
    (∀ j k : I, j ≠ i → k ≠ i → j ≠ k →
      finrank K (LinearMap.ker (a j) ⊓ LinearMap.ker (a k) : Submodule K W) = 1) →
    (∀ w : W, w ≠ 0 → ((zeros a w).erase i).card ≤ 4) →
    ∀ w : W, w ≠ 0 → ((zeros a w).erase i).card = 1 ∨ ((zeros a w).erase i).card = 4

lemma proj_pair (i j k : I) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    let U := vanish g {i}
    let a := fun l => (g l).domRestrict U
    finrank K (LinearMap.ker (a j) ⊓ LinearMap.ker (a k) : Submodule K U) = 1 := by
  let U := vanish g {i}
  let a := fun l => (g l).domRestrict U
  let T : Submodule K U := LinearMap.ker (a j) ⊓ LinearMap.ker (a k)
  have e : T.map U.subtype = vanish g {i,j,k} := by
    ext x
    rw [mem_vanish]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have h := (mem_vanish g {i} u).mp u.property
      have h1 : g j u = 0 ∧ g k u = 0 := hu
      simp_all only [Submodule.subtype_apply, insert_subset_iff, singleton_subset_iff, mem_zeros, true_and]
    · intro h
      simp only [insert_subset_iff, singleton_subset_iff, mem_zeros] at h
      have h0 : x ∈ U := (mem_vanish _ _ _).mpr (by simp [h.1])
      exact ⟨⟨x,h0⟩,⟨h.2.1,h.2.2⟩,rfl⟩
  have h3 : ({i,j,k} : Finset I).card = 3 := by simp [Ne.symm hj,Ne.symm hk,hjk]
  have r := rank_small q g small dim {i,j,k} h3.le
  rw [← e, ← (Submodule.equivMapOfInjective U.subtype U.subtype_injective T).finrank_eq, h3] at r
  exact r

theorem exclusion (planar : Planar K) : False := by
  have h : 10 ∣ ∑ x ∈ univ.erase (0 : V), (zeros g x).card.choose 3 := by
    apply dvd_sum
    intro x hx
    have nx := (mem_erase.mp hx).1
    by_cases he : zeros g x = ∅
    · simp [he]
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
    let U := vanish g {i}
    let a := fun l => (g l).domRestrict U
    have hu : finrank K U = 3 := by
      simpa [U] using rank_small q g small dim {i} (by simp)
    have hz (u : U) : ((zeros a u).erase i).card + 1 = (zeros g u).card := by
      have hiu : i ∈ zeros g u := (mem_vanish _ _ _).mp u.property (by simp)
      have e : zeros a u = zeros g u := by ext; simp [a]
      rw [e, card_erase_add_one hiu]
    have hc (u : U) (nu : u ≠ 0) : ((zeros a u).erase i).card ≤ 4 := by
      have := small u (fun h => nu (Subtype.ext h))
      have := hz u
      omega
    have h0 : x ∈ U := (mem_vanish _ _ _).mpr (by simp [hi])
    let u : U := ⟨x,h0⟩
    have h1 := planar U hu i a (proj_pair q g small dim i) hc u
        (fun h => nx (congrArg Subtype.val h))
    change 10 ∣ (zeros g u.val).card.choose 3
    rw [← hz]
    rcases h1 with h|h <;> rw [h] <;> decide +kernel
  rw [triples q g small dim] at h
  omega
#print axioms Nine.exclusion
end Nine
