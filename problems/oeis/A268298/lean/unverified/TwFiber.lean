import TwDense
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_fiber {L R Q c A B : ℕ} (hM : 0<L*R) (hb : L.divisors.card≤B)
    (h : B*A < (twBand Q c (L*R)).card) :
    ∃ S ⊆ R.divisors, A<S.card ∧ ∀ x ∈ S, ∀ y ∈ S, x≤4*c^2*y := by
  let T := fun u => R.divisors.filter (fun v => u*v∈twBand Q c (L*R))
  have hs : twBand Q c (L*R) ⊆ L.divisors.biUnion (fun u => (T u).image (u*·)) := by
    intro f hf
    obtain ⟨hf1,_⟩ := mem_filter.mp hf
    obtain ⟨x,y,hx,hy,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hf1)
    have hl : L≠0 := by rintro rfl;simp at hM
    have hr : R≠0 := by rintro rfl;simp at hM
    exact mem_biUnion.mpr ⟨x,Nat.mem_divisors.mpr ⟨hx,hl⟩,
      mem_image.mpr ⟨y,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hy,hr⟩,he ▸ hf⟩,he.symm⟩⟩
  have hu : ∃ u∈L.divisors, A<(T u).card := by
    by_contra! hf
    have hh := (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
      (sum_le_sum (g:=fun _ => A) (fun u hu => card_image_le.trans (hf u hu))))
    rw [sum_const,nsmul_eq_mul] at hh
    exact (not_le_of_gt h) (hh.trans (Nat.mul_le_mul_right _ hb))
  obtain ⟨u,hu,hu'⟩ := hu
  refine ⟨T u,filter_subset _ _,hu',?_⟩
  intro x hx y hy
  have h1 := (mem_filter.mp (mem_filter.mp hx).2).2.2
  have h2 := (mem_filter.mp (mem_filter.mp hy).2).2.1
  have h3 : 0<u := Nat.pos_of_mem_divisors hu
  apply (Nat.mul_le_mul_left_iff h3).mp
  exact h1.trans ((Nat.mul_le_mul_left _ h2).trans (by ring_nf;exact le_rfl))

lemma tw_pow_le {p x y r : ℕ} (hp : p.Prime) (hx : x∈(p^r).divisors)
    (hy : y∈(p^r).divisors) (h : x<y) : p*x≤y := by
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hx)
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hy)
  rw [←pow_succ']
  exact Nat.pow_le_pow_right hp.pos ((pow_lt_pow_iff_right₀ hp.one_lt).mp h)
