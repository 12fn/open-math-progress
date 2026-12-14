import R35
namespace A239428.Translates
open A239428.Sift A239428.Frequency
open Triple (base)
open Finset
open Real (log)

def divisors (U : Finset ℕ) :=
  (U ×ˢ U).biUnion (fun z => (z.1-z.2).primeFactors)

theorem divisor_bound {N : ℕ} {U : Finset ℕ} (hn : 1 ≤ N) (hu : U ⊆ enters N) :
    (divisors U).card ≤ U.card^2 * Nat.log 2 (2*N) := by
  have hh (z) (h : z ∈ U ×ˢ U) : (z.1-z.2).primeFactors.card ≤ Nat.log 2 (2*N) := by
    have he := (enter_info hn (hu (mem_product.mp h).1)).2.1
    rcases Nat.eq_zero_or_pos (z.1-z.2) with hz|hz
    · simp [hz]
    exact (primes_card_log hz).trans (Nat.log_mono_right (by omega))
  have ht := sum_le_card_nsmul (U ×ˢ U) _ _ hh
  rw [smul_eq_mul,card_product,← sq] at ht
  exact le_trans card_biUnion_le ht

theorem residue_inj {U : Finset ℕ} {p : ℕ} (hp : p.Prime) (hu : p ∉ divisors U) :
    Set.InjOn (fun i : ℕ => (i+(p+1)/2)%p) ↑U := by
  have aux (x y : ℕ) (hx : x ∈ U) (hy : y ∈ U) (hlt : x < y)
      (he : x ≡ y [MOD p]) : False :=
    hu (mem_biUnion.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,
      Nat.mem_primeFactors.mpr ⟨hp,(Nat.modEq_iff_dvd' hlt.le).mp he,
        (by dsimp;omega)⟩⟩)
  intro x hx y hy he
  have ht : x ≡ y [MOD p] :=
    Nat.ModEq.add_right_cancel' ((p+1)/2) (show x+(p+1)/2 ≡ y+(p+1)/2 [MOD p] from he)
  rcases lt_trichotomy x y with h|h|h
  · exact (aux _ _ hx hy h ht).elim
  · exact h
  · exact (aux _ _ hy hx h ht.symm).elim

theorem classes {N K Y p : ℕ} {U V : Finset ℕ}
    (hk : 8 ≤ K) (hy : Y ≤ N) (hp : p ∈ primes K Y) (hc : p ∉ divisors U)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    (support V p).card + U.card ≤ p := by
  obtain ⟨hp',hl,hu⟩ := prime_info.mp hp
  let R := U.image (fun i => (i+(p+1)/2)%p)
  have hr : R.card = U.card := Finset.card_image_of_injOn (residue_inj hp' hc)
  have hd : Disjoint (support V p) R := by
    rw [disjoint_left]
    intro a ha he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨x,hx,hx'⟩ := mem_image.mp he
    obtain ⟨ht',_,_,hg⟩ := enter_info (by omega) (h t ht x hx)
    have hm : x+(p+1)/2 ≡ x+(t-x) [MOD p] := by
      rw [Nat.add_sub_of_le (by omega)]
      exact hx'
    have hn := (Nat.ModEq.add_left_cancel' _ hm).symm
    exact no_root hp' (by omega) (by omega : p < t-x) hg
      ((show (t-x)%p = (p+1)/2%p from hn).trans (Nat.mod_eq_of_lt (by omega)))
  have hs : support V p ∪ R ⊆ range p := by
    intro i hi
    rcases mem_union.mp hi with h|h <;> obtain ⟨x,_,rfl⟩ := mem_image.mp h <;>
      exact mem_range.mpr (Nat.mod_lt _ hp'.pos)
  have hh := card_le_card hs
  rwa [card_union_of_disjoint hd,hr,card_range] at hh

theorem intersections_of {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : ∀ D ⊆ primes K Y, D ⊆ divisors U → 1/2 ≤ ∏ p ∈ D, Triple.unitFactor p)
    (hx : (Y^U.card)^40 ≤ 8*N) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  let P := primes K Y \ divisors U
  have hp : P ⊆ primes K Y := sdiff_subset
  have hs' : primes K Y \ P ⊆ divisors U := by
    intro i hi
    obtain ⟨hi,h'⟩ := mem_sdiff.mp hi
    by_contra hc
    exact h' (mem_sdiff.mpr ⟨hi,hc⟩)
  have hr := hc _ sdiff_subset hs'
  have hl : V ⊆ range (8*N) := by
    intro t ht
    have := mem_Ioc.mp (mem_filter.mp (hv ht)).1
    exact mem_range.mpr (by omega)
  have hh := general_bound hk hy hs hd hp hr hx hl
    (fun p h' => classes hk hy' (hp h') (mem_sdiff.mp h').2 h)
  rw [Nat.cast_mul,Nat.cast_ofNat,← mul_assoc (4:ℝ) 8,show (4:ℝ)*8=32 by norm_num] at hh
  exact hh

theorem intersections {K Y N : ℕ} {U V : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hy' : Y ≤ N) (hs : 1 ≤ U.card) (hd : 2*U.card ≤ K)
    (hc : 8*(U.card^2 * Nat.log 2 (2*N)) ≤ K)
    (hx : (Y^U.card)^40 ≤ 8*N) (hu : U ⊆ enters N) (hv : V ⊆ targets N)
    (h : ∀ t ∈ V, ∀ x ∈ U, t-x ∈ enters N) :
    V.card * (base 8 * log Y)^U.card ≤
      32*N * (8*(1+10*log K))^U.card := by
  apply intersections_of hk hy hy' hs hd _ hx hv h
  intro D hd' hs'
  have hr := (Nat.mul_le_mul_left 8
    ((card_le_card hs').trans (divisor_bound (by omega) hu))).trans hc
  have he : primes K Y \ (primes K Y \ D) = D := by
    ext p
    simp only [mem_sdiff]
    have : p ∈ D → p ∈ primes K Y := fun h => hd' h
    tauto
  have hD := Triple.removed (Y := Y) (P := primes K Y \ D) hk (by rw [he];exact hr)
  rwa [he] at hD
end A239428.Translates
