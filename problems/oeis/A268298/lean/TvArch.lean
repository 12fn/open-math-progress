import TvSize
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

structure TvBig (R k p q : ℕ) : Prop where
  prime : p.Prime
  prime' : q.Prime
  large : 2*R<p
  ord : p<q
  size : 3^(k+1)*p*q≤R^4
  sol : a (3^k*(p*q))=1

lemma tv_big {R k p q t : ℕ} (hr : 256≤R) (ht : t=3^(k+1)) (e : TvBig R k p q) :
    9≤t ∧ t≤R ∧ t*p+1<q ∧ q≤3*(t*p) ∧ q≤3*R^2 := by
  have hp := e.large
  have ho := e.ord
  have h := e.size
  rw [←ht] at h
  obtain ⟨hk,hw⟩ := semiprime_window e.prime e.prime' (by omega) ho e.sol
  rw [←ht] at hw
  have ht9 : 9≤t := by rw [ht];exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2≤k+1)
  have hh : t*p≤2*R^2 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    have h1 : t*p≤2*q := by
      rcases hw with hh|hh
      · exfalso
        have h2 : 4*R^2≤p*q := by nlinarith
        nlinarith [Nat.mul_le_mul (show R^2+1≤t by omega) h2]
      nlinarith [hh.1]
    nlinarith [Nat.mul_le_mul_left (t*p) h1]
  have h1 : t≤R := by nlinarith
  have h3 : ¬3∣p := fun hd => (e.prime.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  have h2 : t*p<q := by
    rcases lt_trichotomy (t*p) q with h'|h'|h'
    · exact h'
    · have := e.prime'.eq_one_or_self_of_dvd p (show p∣q by rw [←h'];exact dvd_mul_left _ _);omega
    have hv := middle_odd_factor (k:=k) (s:=0) e.prime' e.prime.one_lt
      (e.prime.odd_of_ne_two (by omega)) h3 ho (by rwa [←ht]) (by simpa using e.sol)
    rw [e.prime.minFac_eq,←ht] at hv
    omega
  have h4 : t*p+1<q := odd_step (by rw [ht]; exact (by decide : Odd 3).pow.mul (e.prime.odd_of_ne_two (by omega))) (e.prime'.odd_of_ne_two (by omega)) h2
  have h5 : 2*q<3*(t*p) := by
    rcases hw with h'|h'
    · have : p≤p*q := Nat.le_mul_of_pos_right p e.prime'.pos
      omega
    exact h'.2
  exact ⟨ht9,h1,h4,by omega,by omega⟩
