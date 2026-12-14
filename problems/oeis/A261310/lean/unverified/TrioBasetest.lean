import Pair4
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

abbrev L : ℕ := 2^21
abbrev H : ℕ := 2^25
abbrev U : ℕ := 2^75

structure Frame (S : Finset ℕ) (r : ℕ) : Prop where
  top : r.Prime
  big : 2^153 ≤ r
  few : S.card ≤ 2
  good : ∀ p ∈ S, Nat.Prime p ∧ p < r

def moduli (S : Finset ℕ) (t : ℕ) := S.image fun p => p^(Nat.log p t+1)
def low (S : Finset ℕ) (t x : ℕ) := ∀ d ∈ moduli S t, ¬d ∣ x

namespace Frame
variable (f : Frame S r)
include f

theorem power_info {d : ℕ} (hd : d ∈ moduli S t) :
    t < d ∧ Nat.Coprime r d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨h₁,h₂⟩ := f.good p hp
  exact ⟨Nat.lt_pow_succ_log_self h₁.one_lt _,
    (f.top.coprime_iff_not_dvd.mpr (fun h => h₂.not_ge (Nat.le_of_dvd h₁.pos h))).pow_right _⟩

theorem limited_dvd (hx : 1 < x) (hs : usesPrimes S x) (hl : low S t x) :
    x ∣ periodMass S (fun _ => t) := by
  have hp : 0 < periodMass S (fun _ => t) := by
    exact prod_pos (fun p hp => pow_pos (f.good p hp).1.pos _)
  apply (Nat.factorization_le_iff_dvd (by omega) hp.ne').mp
  apply Finsupp.le_def.mpr
  intro p
  by_cases h : p ∈ S
  · have hd : p^(Nat.log p t) ∣ periodMass S (fun _ => t) :=
      dvd_prod_of_mem (fun q => q^(Nat.log q t)) h
    have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (f.good p h).1.ne_zero) hp.ne').mpr hd
    refine le_trans ?_ (Finsupp.le_def.mp hv p)
    rw [Nat.factorization_pow_self (f.good p h).1]
    by_contra! hh
    exact hl _ (mem_image_of_mem _ h) ((pow_dvd_pow p hh).trans (Nat.ordProj_dvd x p))
  by_cases h' : p.Prime
  · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => h (hs _ h' hd))];omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ h'];omega


theorem mass_info (ht : 0 < t) :
    0 < periodMass S (fun _ => t) ∧ periodMass S (fun _ => t) ≤ t^2 := by
  refine ⟨prod_pos (fun p hp => pow_pos (f.good p hp).1.pos _),?_⟩
  apply le_trans (b:=∏ _p ∈ S, t)
  · exact prod_le_prod' fun p _ => Nat.pow_log_le_self p ht.ne'
  · rw [prod_const];exact Nat.pow_le_pow_right ht f.few

theorem low_bound (hx : 1 < x) (hs : usesPrimes S x) (hl : low S U x) : x ≤ U^2 :=
  (Nat.le_of_dvd (f.mass_info (show 0 < U by decide)).1 (f.limited_dvd hx hs hl)).trans
    (f.mass_info (show 0 < U by decide)).2

theorem other (hs : usesPrimes S x) : ¬r ∣ x := by
  intro hd
  exact lt_irrefl r (f.good _ (hs r f.top hd)).2

end Frame

def smallSteps (S : Finset ℕ) := insert 0 ((S ×ˢ range 76).image (fun a => a.1^a.2 - 1))
def offsets (S : Finset ℕ) :=
  (smallSteps S ×ˢ smallSteps S).image (fun a => a.1 + a.2)
def codes (S : Finset ℕ) := (moduli S U ×ˢ offsets S) ×ˢ (univ : Finset Bool)

theorem Frame.code_count (f : Frame S r) : (codes S).card ≤ 4*153^2 := by
  have hm : (moduli S U).card ≤ 2 := card_image_le.trans f.few
  have hh : (smallSteps S).card ≤ 153 := by
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range]
    have := f.few
    omega
  have hd : (offsets S).card ≤ 153^2 := by
    apply card_image_le.trans
    rw [card_product,sq];exact Nat.mul_le_mul hh hh
  unfold codes
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hd)).trans (by decide)

end ZeroSpacing.Trio

