import WindowInject5
namespace FourSquareRefinement.Window
open Finset Moment Boxes
variable {F : Type*} [Field F] {p K U V L M N q : ℕ} {i : F} {z w u v : ℤ × ℤ}

variable (A : Supply U) {S : Finset Pair}

lemma box_zn (hz : z∈Boxes.box 0 K) : 0<zn z ∧ (zn z).natAbs≤2*K^2 := by
  have h₁ := bound_norm (box_bound hz)
  have h₂ : 0<z.1 := (mem_Ioc.mp (mem_product.mp hz).1).1
  have h₃ : 0<zn z := by unfold zn;positivity
  refine ⟨h₃,?_⟩
  have hh : zn z≤((2*K^2:ℕ):ℤ) := by push_cast;exact h₁
  omega

lemma few_drops (hm : 1<M) (hk : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hz : z∈Boxes.box 0 K) : (A.primes.filter fun q : ℕ => (q:ℤ) ∣ zn z).card≤4 := by
  let P := A.primes.filter fun q : ℕ => (q:ℤ) ∣ zn z
  have hn := box_zn hz
  have hs : P⊆(zn z).natAbs.primeFactors := by
    intro q hq
    obtain ⟨hu,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨A.prime q hu,by simpa using Int.natAbs_dvd_natAbs.mpr hd,
      by omega⟩
  have hd := (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd (zn z).natAbs)
  have hv : M^P.card≤(zn z).natAbs := by
    apply le_trans _ (Nat.le_of_dvd (by omega) hd)
    rw [← prod_const]
    exact prod_le_prod' (fun q hq => (ha q (mem_filter.mp hq).1).le)
  change P.card≤4
  exact le_of_not_gt (fun h => (hk.not_ge ((Nat.pow_le_pow_right (by omega) h.le).trans
    (hv.trans hn.2))))

lemma keep_sub (S : Finset Pair) : keep A S⊆S ×ˢ A.primes := filter_subset _ _

lemma loss (hm : 1<M) (hk : 2*K^2<M^4) (ha : ∀ q∈A.primes, M<q)
    (hs : S⊆Boxes.box 0 K) : ((S ×ˢ A.primes) \ keep A S).card≤S.card*4 := by
  let B := fun z => (A.primes.filter (fun q : ℕ => (q:ℤ) ∣ zn z)).image (fun q => (z,q))
  have he : (S ×ˢ A.primes) \ keep A S ⊆ S.biUnion B := by
    rintro ⟨z,q⟩ hh
    obtain ⟨hz,hq⟩ := mem_product.mp (mem_sdiff.mp hh).1
    refine mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,?_⟩,rfl⟩⟩
    by_contra h
    exact (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨mem_product.mpr ⟨hz,hq⟩,h⟩)
  apply ((card_le_card he).trans card_biUnion_le).trans
  have heq : S.card*4=∑ _z∈S, (4:ℕ) := by simp
  rw [heq]
  exact sum_le_sum (fun z hz => card_image_le.trans (few_drops A hm hk ha (hs hz)))

end FourSquareRefinement.Window
