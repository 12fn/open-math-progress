import Kcrowd
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma shift_cap :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ q ∈ k.primeFactors, (q-1).primeFactors.card ≤ 40*R := by
  refine ⟨_,prolific_light.image gapPrime,?_⟩
  filter_upwards [eventually_ge_atTop 1] with R hr p hp hs Y hY hy hout k hk he q hq
  have h2 := (level_ge R).trans_lt (scale_prime hs hr)
  obtain ⟨hpk,ho,hsq,hn⟩ := witness_shape hp h2.ne' hk he
  have ht := two_lam_lt (by omega) ho hsq hn
  by_contra! h
  have hle : q ≤ Y := (Nat.le_of_mem_primeFactors hq).trans (by omega)
  refine hout (mem_image.mpr ⟨k,mem_biUnion.mpr ⟨q,mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨hle,Nat.prime_of_mem_primeFactors hq⟩,h⟩,?_⟩,he⟩)
  refine mem_image.mpr ⟨k-1,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact Nat.dvd_of_mem_primeFactors hq

def assigned (k : ℕ) (f : ℕ → ℕ) (q : ℕ) :=
  (carmichael k).primeFactors.filter (fun l => f l = q)

def Assignment (k : ℕ) (f : ℕ → ℕ) :=
  ∀ l ∈ (carmichael k).primeFactors, f l ∈ k.primeFactors ∧ l ∣ f l - 1

lemma assign_exists {k : ℕ} (hs : Squarefree k) (ho : Odd k) :
    ∃ f : ℕ → ℕ, Assignment k f := by
  have hh (l : ℕ) (hl : l ∈ (carmichael k).primeFactors) :
      ∃ q ∈ k.primeFactors, l ∣ q-1 := by
    have hd := Nat.dvd_of_mem_primeFactors hl
    rw [sqfree_lcm hs] at hd
    obtain ⟨q,hq,hql⟩ := ((Nat.prime_of_mem_primeFactors hl).prime.dvd_finsetProd_iff
      carmichael).mp (hd.trans (lcm_dvd_prod _ _))
    have h2 : q ≠ 2 := by
      rintro rfl
      have := Nat.dvd_of_mem_primeFactors hq
      rw [Nat.odd_iff] at ho
      omega
    rw [lam_prime (Nat.prime_of_mem_primeFactors hq) h2] at hql
    exact ⟨q,hq,hql⟩
  choose! f hf hg using hh
  exact ⟨f,fun l hl => ⟨hf l hl,hg l hl⟩⟩

lemma Assignment.sum {k : ℕ} {f : ℕ → ℕ} (h : Assignment k f) :
    ∑ q ∈ k.primeFactors, (assigned k f q).card = (carmichael k).primeFactors.card := by
  have hh := sum_fiberwise_of_maps_to (g:=f) (fun l hl => (h l hl).1) (fun _ => (1:ℕ))
  simpa [assigned] using hh

lemma Assignment.sub {k q : ℕ} {f : ℕ → ℕ} (h : Assignment k f) (hq : q ∈ k.primeFactors) :
    assigned k f q ⊆ (q-1).primeFactors := by
  intro l hl
  obtain ⟨hl,he⟩ := mem_filter.mp hl
  have h1 := (Nat.prime_of_mem_primeFactors hq).one_lt
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hl,he ▸ (h l hl).2,by omega⟩
#print axioms Assignment.sum

end OMA.A277312
