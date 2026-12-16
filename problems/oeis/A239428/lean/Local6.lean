import Local5
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Edge A239428.Short A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

def piece (N L q : ℕ) (U : Finset ℕ) (z : ℕ × Bool) :=
  (clean N L q U).filter (gateAt z.1 z.2)

theorem piece_bound {Y K N L q : ℕ} {T U : Finset ℕ} {z : ℕ × Bool}
    (hq : 0 < q) (hk : K = 2*q+8) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hn : Y^40 ≤ N)
    (hu : T ⊆ U) (hhalf : ∀ p ∈ U, 2*(rich N L p).card ≤ p)
    (hz : z ∈ Icc 1 q ×ˢ (univ : Finset Bool)) :
    (piece N L q U z).card * (gain K T * log Y ^ 2) ≤ 12*N := by
  have h₁ : Y ≤ N := (Nat.le_self_pow (by decide : 40 ≠ 0) Y).trans hn
  have hz' := mem_Icc.mp (mem_product.mp hz).1
  have hs : piece N L q U z ⊆ range (3*N) := by
    intro x hx
    have hx' := enter_info (by omega : 1 ≤ N) (mem_filter.mp (mem_filter.mp hx).1).1
    exact mem_range.mpr (by omega)
  have ha : ∀ p ∈ primes K Y, if p ∈ T then 2*(support (piece N L q U z) p).card ≤ p
      else (support (piece N L q U z) p).card + 2 ≤ p := by
    intro p hp
    obtain ⟨hpr,hpl,hpu⟩ := prime_info.mp hp
    split
    · rename_i h
      apply le_trans _ (hhalf p (hu h))
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro r hr
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
      have hh : x ∈ clean N L q U := (mem_filter.mp hx).1
      obtain ⟨hl,hr,hg,_⟩ := enter_info (by omega) (mem_filter.mp hh).1
      exact in_rich hh (hu h) (Nat.zero_le q) (mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨by omega,by omega⟩,hg⟩)
    · apply two_roots (j := z.1) (b := z.2) hpr (by omega) (by omega)
      intro x hx
      obtain ⟨hh,hg⟩ := mem_filter.mp hx
      obtain ⟨hl,hr,hg',hp'⟩ := enter_info (by omega) (mem_filter.mp hh).1
      exact ⟨by omega,hp',hg⟩
  have hh := bound (by omega : 8 ≤ K) hy ht hm (by omega : Y^40 ≤ 3*N) hs ha
  push_cast at hh
  linarith

theorem clean_upper {Y K N L q : ℕ} {T U : Finset ℕ}
    (hq : 0 < q) (hk : K = 2*q+8) (hy : K ≤ Y)
    (ht : T ⊆ primes K Y) (hm : modulus T ≤ Y) (hn : Y^40 ≤ N)
    (hu : T ⊆ U) (hqu : q ∈ U) (hhalf : ∀ p ∈ U, 2*(rich N L p).card ≤ p) :
    (clean N L q U).card * (gain K T * log Y ^ 2) ≤ 24*q*N := by
  let J := Icc 1 q ×ˢ (univ : Finset Bool)
  have h₁ : Y ≤ N := (Nat.le_self_pow (by decide : 40 ≠ 0) Y).trans hn
  have hs : clean N L q U ⊆ J.biUnion (piece N L q U) := by
    intro x hx
    obtain ⟨j,hj,b,hb⟩ := gate_exists (by omega) hqu hq (hhalf q hqu) hx
    exact mem_biUnion.mpr ⟨(j,b),mem_product.mpr ⟨hj,mem_univ _⟩,mem_filter.mpr ⟨hx,hb⟩⟩
  have hc : (clean N L q U).card ≤ ∑ z ∈ J, (piece N L q U z).card :=
    (card_le_card hs).trans card_biUnion_le
  have hg : 0 ≤ gain K T := mul_nonneg (by positivity)
    (prod_nonneg fun p hp => (euler_pos (mem_primesLE.mp hp).2).le)
  calc
    _ ≤ (∑ z ∈ J, ((piece N L q U z).card:ℝ)) * (gain K T * log Y ^ 2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ ≤ ∑ _z ∈ J, (12:ℝ)*N := by
      rw [sum_mul]
      exact sum_le_sum fun z hz => piece_bound hq hk hy ht hm hn hu hhalf hz
    _ = _ := by
      have hj : J.card = q*2 := by simp [J, Nat.card_Icc]
      rw [sum_const,nsmul_eq_mul,hj]
      push_cast
      ring
end A239428.Sift
