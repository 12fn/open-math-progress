import R3
namespace A239428.Triple
open OMA.S_oeis_a239428 A239428.Sift A239428.Edge A239428.Lag
open Nat hiding log
open Finset
open Real (log)

theorem disc_mono {u v : ℕ} (huv : u ≤ v) : discriminant u ≤ discriminant v := by
  unfold discriminant
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)

structure Settings (K Y X h : ℕ) : Prop where
  hk : 8 ≤ K
  hy : K ≤ Y
  hx : Y^80 ≤ X
  hl : 16 * Nat.log 2 (discriminant (2*X)) ≤ K
  hh : 4*h+1 ≤ K

noncomputable def error (K Y X : ℕ) : ℝ :=
  2048 * X * (1+10*log K)^3 / (base 8 * log Y)^3

theorem error_nonneg (K Y X : ℕ) : 0 ≤ error K Y X := by
  have := Real.log_natCast_nonneg K
  have := Real.log_natCast_nonneg Y
  have := base_pos 8
  unfold error
  positivity

theorem candidate_bound {K Y X h t j : ℕ} (s : Settings K Y X h)
    (ht : 2 ≤ t) (ht' : t < X) (hj : 1 ≤ j) (hj' : j ≤ 2*h)
    (hz : t+j ≤ 2*X) (a b c : Bool) :
    ((candidates Y t j a b c).card:ℝ) ≤ error K Y X := by
  have hb : 8*(primes K Y \ moduli K Y t j).card ≤ K := by
    have h₀ := few_removed (Y := Y) (j := j) s.hk ht
    have h₁ := Nat.log_mono_right (b := 2) (disc_mono hz)
    have h₂ := Nat.log_mono_right (b := 2) (disc_mono (by omega : t ≤ 2*X))
    have := s.hl
    omega
  have hA : candidates Y t j a b c ⊆ range X :=
    (filter_subset ..).trans ((filter_subset ..).trans (range_mono ht'))
  have hl := Real.log_pos (by exact_mod_cast (show 1 < Y from
      lt_of_lt_of_le (by have := s.hk;omega) s.hy) : (1:ℝ) < Y)
  have := base_pos 8
  apply (le_div_iff₀ (by positivity : (0:ℝ) < (base 8 * log Y)^3)).mpr
  exact sieve_three s.hk s.hy (moduli_sub K Y t j) hb s.hx hA
    (fun _ h => roots s.hk hj (by have := s.hh;omega) h a b c)

abbrev Index := ℕ × ℕ × ℕ × Bool × Bool × Bool
def indices (d : ℕ) : Finset Index :=
  range d ×ˢ range d ×ˢ range d ×ˢ (univ : Finset (Bool × Bool × Bool))
def piece (Y m : ℕ) (i : Index) :=
  let (a,b,c,p,q,r) := i
  (candidates Y (m-a+(c+1)) (a+(b+1)) p q r).image (·+a)
def exceptions (Y m d : ℕ) := (indices d).biUnion (piece Y m)

theorem index_card (d : ℕ) : (indices d).card = 8*d^3 := by
  simp [indices]
  ring

theorem count_exceptions {K Y X h m d : ℕ} (s : Settings K Y X h)
    (hd : d ≤ h) (hm : d ≤ m) (hx : m+d < X) :
    ((exceptions Y m d).card:ℝ) ≤ 8*(d:ℝ)^3 * error K Y X := by
  have hh : ∀ i ∈ indices d, ((piece Y m i).card:ℝ) ≤ error K Y X := by
    rintro ⟨a,b,c,p,q,r⟩ hi
    simp only [indices,mem_product,mem_range] at hi
    have ht := candidate_bound (t := m-a+(c+1)) (j := a+(b+1))
      s (by omega) (by omega) (by omega) (by omega) (by omega) p q r
    exact le_trans (Nat.cast_le.mpr card_image_le) ht
  calc
    _ ≤ ((∑ i ∈ indices d, (piece Y m i).card : ℕ):ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ _ := by
      rw [Nat.cast_sum]
      have ht := sum_le_card_nsmul (indices d) _ _ hh
      rw [nsmul_eq_mul,index_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ht
      exact ht
end A239428.Triple
