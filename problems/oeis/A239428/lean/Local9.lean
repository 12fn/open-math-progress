import Local8
namespace A239428.Sift
open OMA.S_oeis_a239428 A239428.Residues
open Nat hiding log
open Finset Filter
open Real (log)

theorem support_sub {A B : Finset ℕ} (h : A ⊆ B) (p : ℕ) :
    support A p ⊆ support B p := image_mono _ h

theorem divide_support {A D : Finset ℕ} {p r q : ℕ} (hc : q.Coprime p)
    (h : ∀ x ∈ D, r+p*x ∈ A) : (support D q).card ≤ (support A q).card := by
  apply card_le_card_of_injOn (fun y => (r+p*y)%q)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨r+p*x,h x hx,?_⟩
    dsimp
    rw [Nat.add_mod r (p*(x%q)),Nat.mul_mod_mod,Nat.add_mod r (p*x)]
  · intro x hx y hy he
    have ht := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_left_cancel' r (show r+p*x ≡ r+p*y [MOD q] from he))
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact Nat.mod_mod i q ▸ (show (i%q)%q = (j%q)%q from ht).trans (Nat.mod_mod j q)

theorem sieve2 {Y K X : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hx : Y^40 ≤ X) (hd : D ⊆ range X)
    (hs : ∀ q ∈ primes K Y, (support D q).card+2 ≤ q) :
    D.card*(factor K*log Y^2) ≤ 4*X := by
  simpa [gain,factor] using bound hk hy (empty_subset (primes K Y))
    (by simp [modulus];omega) hx hd (by simpa using hs)

theorem two_parts {Y K X p : ℕ} {D : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hx : Y^40 ≤ X) (hp : p ∈ primes K Y) (hd : D ⊆ range X)
    (hs : ∀ q ∈ primes K Y, q ≠ p → (support D q).card+2 ≤ q) :
    D.card*(factor K*log Y^2) ≤ 8*X := by
  let C := D.filter fun x => x%p < 2
  let B := D.filter fun x => ¬ x%p < 2
  have h₁ : C ⊆ D := filter_subset ..
  have h₂ : B ⊆ D := filter_subset ..
  have ht : ∀ S ⊆ D, (support S p).card+2 ≤ p →
      S.card*(factor K*log Y^2) ≤ 4*X := by
    intro S hS h'
    apply sieve2 hk hy hx (hS.trans hd)
    intro q hq
    rcases eq_or_ne q p with rfl | h
    · exact h'
    · exact le_trans (Nat.add_le_add_right (card_le_card (support_sub hS q)) _) (hs q hq h)
  have hl := (prime_info.mp hp).2.1
  have hc := ht C h₁ (by
    have hh : support C p ⊆ range 2 := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (mem_filter.mp hx).2
    have := card_le_card hh
    rw [card_range] at this
    omega)
  have hb := ht B h₂ (support_two (a := 0) (b := 1) (by omega) (by omega) (by omega)
    (by intro x hx; have h : ¬ x%p < 2 := (mem_filter.mp hx).2; omega))
  have he : C.card+B.card = D.card := card_filter_add_card_filter_not ..
  rw [← he,Nat.cast_add]
  linarith

theorem spread {Y K N p : ℕ} {A : Finset ℕ} (hk : 8 ≤ K) (hy : K ≤ Y)
    (hn : Y^80 ≤ N) (hp : p ∈ primes K Y) (ha : A ⊆ range (3*N))
    (hs : ∀ q ∈ primes K Y, (support A q).card+2 ≤ q) (r : ℕ) :
    (bucket A p r).card*(factor K*log Y^2) ≤ 32*(N:ℝ)/p := by
  let D := (bucket A p r).image (· / p)
  obtain ⟨hpr,hpl,hpu⟩ := prime_info.mp hp
  have hY : 0 < Y := by omega
  have hpn : p ≤ N := hpu.trans ((Nat.le_self_pow (by decide : 80 ≠ 0) Y).trans hn)
  have he : ∀ x ∈ D, r+p*x ∈ A := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨hz,h'⟩ := mem_filter.mp hz
    rw [← h',Nat.mod_add_div]
    exact hz
  have hcard : D.card = (bucket A p r).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hh
    have h₁ : x%p = r := (mem_filter.mp hx).2
    have h₂ : y%p = r := (mem_filter.mp hy).2
    change x/p=y/p at hh
    exact (Nat.mod_add_div x p).symm.trans (by rw [hh,h₁,← h₂,Nat.mod_add_div])
  have hd : D ⊆ range (3*N/p+1) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (ha (mem_filter.mp hz).1)).le))
  have hx : Y^40 ≤ 3*N/p+1 := by
    apply le_trans _ (Nat.le_succ _)
    rw [Nat.le_div_iff_mul_le hpr.pos]
    exact (Nat.mul_le_mul_left _ hpu).trans ((show Y^40*Y ≤ Y^80 by
      rw [← pow_succ]; exact Nat.pow_le_pow_right hY (by decide)).trans (by omega))
  have hh := two_parts hk hy hx hp hd (by
    intro q hq he'
    have hc := (coprime_primes (prime_info.mp hq).1 hpr).mpr he'
    exact (Nat.add_le_add_right (divide_support hc he) 2).trans (hs q hq))
  rw [← hcard]
  apply hh.trans
  rw [le_div_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
  exact_mod_cast (show 8*(3*N/p+1)*p ≤ 32*N by
    linarith only [hpn,Nat.div_mul_le_self (3*N) p])
end A239428.Sift
