import Epair
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

noncomputable def upperDivisors (p k : ℕ) :=
  insert k ((successful p).filter fun u => u * partner p u = k)

lemma upperDivisors_spec {p k u : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) :
    u ∈ upperDivisors p k ↔ u ∈ k.divisors ∧ k/u < u := by
  obtain ⟨hpk,_,hs,_⟩ := witness_shape hp (by omega) hk he
  have hk0 : 0 < k := by omega
  constructor
  · intro h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hk0.ne'⟩,by rw [Nat.div_self hk0]; omega⟩
    obtain ⟨hsu,hk'⟩ := mem_filter.mp h
    obtain ⟨hv,hvu,_⟩ := success_sound hsu
    have hne : partner p u ≠ u := by
      intro heq
      have hc := (mem_filter.mp hsu).2.2.2.2.1
      rw [heq,Nat.coprime_self] at hc
      omega
    rw [← hk',Nat.mul_div_cancel_left _ (by omega : 0 < u)]
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right ..,by omega⟩,lt_of_le_of_ne hvu hne⟩
  · rintro ⟨hu,hlt⟩
    have hu0 := Nat.pos_of_mem_divisors hu
    have hud := Nat.dvd_of_mem_divisors hu
    have hmul := Nat.mul_div_cancel' hud
    have hv : 0 < k/u := Nat.div_pos (Nat.le_of_dvd hk0 hud) hu0
    by_cases h : k/u = 1
    · rw [h,mul_one] at hmul
      exact mem_insert.mpr (Or.inl hmul)
    obtain ⟨hsu,hv'⟩ := success_complete hp hp2 (show 1 < k/u by omega) hlt.le
      (by rwa [hmul]) (by rwa [hmul])
    exact mem_insert_of_mem (mem_filter.mpr ⟨hsu,by rw [hv',hmul]⟩)

lemma count_paired_divisors {k : ℕ} (hs : Squarefree k) (hk : 1 < k) {U : Finset ℕ}
    (hU : ∀ u, u ∈ U ↔ u ∈ k.divisors ∧ k/u < u) :
    k.divisors.card = 2 * U.card := by
  have hkv (u : ℕ) (hu : u ∈ k.divisors) :
      k/u ∈ k.divisors ∧ k/(k/u) = u ∧ k/u ≠ u := by
    have h0 := Nat.pos_of_mem_divisors hu
    have hd := Nat.dvd_of_mem_divisors hu
    have hu' := Nat.div_mul_cancel hd
    have hv : 0 < k/u := Nat.div_pos (Nat.le_of_dvd (by omega) hd) h0
    refine ⟨Nat.mem_divisors.mpr ⟨⟨u,hu'.symm⟩,hs.ne_zero⟩,
      Nat.div_eq_of_eq_mul_right hv hu'.symm,fun he => ?_⟩
    rw [he] at hu'
    have h := Nat.coprime_of_squarefree_mul (hu'.symm ▸ hs : Squarefree (u*u))
    rw [Nat.coprime_self] at h
    rw [h,one_mul] at hu'
    omega
  let f := fun u => k/u
  have hdis : Disjoint U (U.image f) := by
    apply disjoint_left.mpr
    intro u hu hf
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hf
    obtain ⟨hv,hlt⟩ := (hU v).mp hv
    have hh := ((hU _).mp hu).2
    unfold f at hh
    rw [(hkv v hv).2.1] at hh
    omega
  have he : k.divisors = U ∪ U.image f := by
    ext u
    rw [mem_union]
    constructor
    · intro hu
      obtain ⟨hv,he,hne⟩ := hkv u hu
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inl ((hU _).mpr ⟨hu,h⟩)
      · exact Or.inr (mem_image.mpr ⟨k/u,(hU _).mpr ⟨hv,by rwa [he]⟩,he⟩)
    · rintro (hu|hu)
      · exact ((hU u).mp hu).1
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
        exact (hkv v ((hU _).mp hv).1).1
  have hi : Set.InjOn f (U : Set ℕ) := by
    intro u hu v hv he
    exact (hkv u ((hU u).mp hu).1).2.1.symm.trans
      ((congrArg f he).trans (hkv v ((hU v).mp hv).1).2.1)
  rw [he,card_union_of_disjoint hdis,card_image_of_injOn hi,two_mul]
#print axioms count_paired_divisors
end OMA.A277312
