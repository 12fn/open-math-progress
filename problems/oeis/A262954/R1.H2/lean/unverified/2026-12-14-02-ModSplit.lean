import Silent
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)
open scoped ComplexConjugate
open MainWeight (roughSet)
open Wide (rootAmp rootAvg odd_mem)
open Spectrum (Index freq)
open LowFreq (band band_size)

theorem sparse_singular (hg : 0<g) (hd : g∣8*n+1) (hl : l∣g) (hs : Squarefree l) :
    l*(blocked n g).card ≤ g := by
  have hp := Nat.pos_of_dvd_of_pos hl hg
  have h₈ : l.Coprime 8 := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    have h := hl.trans hd
    by_contra! ha
    have := (show 2∣l by omega).trans h
    omega))).pow_right 3
  have he (x) (hx : x∈blocked n g) : l∣x := by
    have hv := ((mem_filter.mp hx).2.dvd_iff hl).mpr (hl.trans hd)
    exact (hs.dvd_pow_iff_dvd (by decide : 4≠0)).mp (h₈.dvd_of_dvd_mul_left hv)
  have hf : (blocked n g).card ≤ (range (g/l)).card := by
    apply card_le_card_of_injOn (fun x => x/l)
    · intro x hx
      rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul hp,Nat.div_mul_cancel hl]
      exact mem_range.mp (mem_filter.mp hx).1
    intro x hx y hy hh
    have ht := congrArg (·*l) (show x/l=y/l from hh)
    rwa [Nat.div_mul_cancel (he _ hx),Nat.div_mul_cancel (he _ hy)] at ht
  rw [card_range] at hf
  exact (Nat.mul_le_mul_left l hf).trans_eq (Nat.mul_div_cancel' hl)

theorem reduced_div (hq : 0<q) (hd : q∣g*e) : q/q.gcd g ∣ e := by
  have hp := Nat.gcd_pos_of_pos_left g hq
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hp
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hd

theorem decompose_cost (hq : 0<q) (hg : 0<g) (ht : 0<T)
    (hd : g∣8*n+1) (ho : e%2=1) (hc : e.Coprime (8*n+1))
    (he : e=q/(q.gcd g)*T) (hs : Squarefree (q.gcd (8*n+1))) :
    q*(blocked n (g*e)).card*T ≤ q.divisors.card^2*T.divisors.card^2*(g*e) := by
  let l := q.gcd g
  let v := q/l
  have hl : l∣g := Nat.gcd_dvd_right ..
  have h₁ := sparse_singular hg hd hl (hs.squarefree_of_dvd (Nat.dvd_gcd (Nat.gcd_dvd_left ..)
    (hl.trans hd)))
  have hv : v∣q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hp : 0<e := by rw [he]; exact Nat.mul_pos (Nat.pos_of_dvd_of_pos hv hq) ht
  have h₂ : (blocked n e).card ≤ q.divisors.card^2*T.divisors.card^2 := by
    apply (clean_roots ho hc).trans
    have hu : e.divisors.card ≤ q.divisors.card*T.divisors.card := by
      have hh := tau_prod v T
      unfold LogBound.tau at hh
      have h : (v*T).divisors.card ≤ v.divisors.card*T.divisors.card := by exact_mod_cast hh
      rw [he]
      exact h.trans (Nat.mul_le_mul_right _ (card_le_card (Nat.divisors_subset_of_dvd hq.ne' hv)))
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hu _
  have hh : l*e=q*T := by rw [he,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  rw [blocked_mul hg hp (hc.of_dvd_right hd).symm]
  calc
    _ = l*(blocked n g).card*(blocked n e).card*e := by
      rw [show q*((blocked n g).card*(blocked n e).card)*T = q*T*((blocked n g).card*(blocked n e).card) by ring,← hh];ring
    _ ≤ g*(q.divisors.card^2*T.divisors.card^2)*e := Nat.mul_le_mul_right _ (Nat.mul_le_mul h₁ h₂)
    _ = _ := by ring

end
end A262954.Window
