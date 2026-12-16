import ChainSmall
open Finset OMA.S_oeis_a268298
namespace A268298

lemma exp_quad {a b c k n : ℕ} (hb : 0 < b) (hn : 150 ≤ n)
    (h0 : c*(k+1)*150^2*a^150 < b^150) (hs : 151^2*a ≤ 150^2*b) :
    c*n*(k*n+1)*a^n < b^n := by
  have h : c*(k+1)*n^2*a^n < b^n := by
    induction n,hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      have hh : (n+1)^2*a ≤ n^2*b := by
        have h1 := Nat.mul_le_mul_right a
          (Nat.pow_le_pow_left (by omega : 150*(n+1) ≤ 151*n) 2)
        have h2 := Nat.mul_le_mul_left (n^2) hs
        nlinarith only [h1,h2]
      rw [pow_succ a,pow_succ b]
      calc
        _ = c*(k+1)*a^n*((n+1)^2*a) := by ring
        _ ≤ c*(k+1)*a^n*(n^2*b) := Nat.mul_le_mul_left _ hh
        _ = c*(k+1)*n^2*a^n*b := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right ih hb
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_right
  calc
    _ ≤ c*n*(k*n+n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma slope_quad {u l z : ℕ} (hz : 150 ≤ z) (hs : 151^2*u ≤ 150^2*l) :
    (z+1)*u ≤ z*l := by
  have h := Nat.mul_le_mul_right u (by omega : 150*(z+1) ≤ 151*z)
  nlinarith [Nat.mul_le_mul_left z hs]

lemma quad_weight {N M z l u : ℕ} (hz : 150 ≤ z)
    (hn : 8 < N) (hm : 2*6 ≤ M) (hl : 0 < l)
    (h1 : M^M ≤ u*(6^6*(M-6)^(M-6))) (h2 : l*(8^8*(N-8)^(N-8)) ≤ N^N)
    (h3 : (800*N*(N-8))*(N+1)*150^2*u^150 < l^150) (h4 : 151^2*u ≤ 150^2*l) :
    800*z*(M*z).choose (6*z-1) < (N*z).choose (8*z-1) := by
  apply weighted_pair (l:=l) (u:=u) le_rfl (by omega) (by decide) hn (by decide) hm
    hl h1 h2 _ (slope_quad hz h4)
  rw [show 800*z*N*(N-8) = 800*N*(N-8)*z by ring]
  exact exp_quad hl hz h3 h4

lemma quad_bins {z : ℕ} (hz : 150 ≤ z) :
    800*z*(46*z).choose (6*z-1) < (32*z).choose (8*z-1) ∧
    800*z*(48*z).choose (6*z-1) < (33*z).choose (8*z-1) := by
  constructor
  · exact quad_weight (l:=65314500) (u:=54394264) hz (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  exact quad_weight (l:=86644281) (u:=71482823) hz (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
#print axioms quad_bins

lemma quad_mags {P z c : ℕ} (hz : 150 ≤ z) (hc : c ≤ 6*z) (hl : 4*(8*z)^2 < P)
    (hu : P < 8*c^2) (hd : 8*z ∣ P) (he : c ∣ P) :
    800*z*mag P c < mag P (8*z) := by
  obtain ⟨l,el⟩ := hd
  obtain ⟨m,em⟩ := he
  have hc0 : 0 < c := by nlinarith
  have h1 : 32*z ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 8*z)).mp
    rw [← el]
    nlinarith
  have h2 : m < 8*c := by
    apply (Nat.mul_lt_mul_left hc0).mp
    rw [← em]
    nlinarith
  rw [mag_prod hc0 em,mag_prod (by omega : 0 < 8*z) el]
  have hm (N : ℕ) (h : m ≤ N) (h' : 12*z ≤ N) : m.choose (c-1) ≤ N.choose (6*z-1) :=
    (Nat.choose_le_choose _ h).trans (bin_monotone_half (by omega) (by omega))
  obtain ⟨ha,hb⟩ := quad_bins hz
  by_cases h : m ≤ 46*z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hm _ h (by omega)))
      (ha.trans_le (Nat.choose_le_choose _ h1))
  have hl' : 33*z ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 8*z)).mp
    rw [← el]
    nlinarith [Nat.mul_le_mul (by omega : 46*z ≤ 8*c) (by omega : 46*z ≤ m)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hm (48*z) (by omega) (by omega)))
    (hb.trans_le (Nat.choose_le_choose _ hl'))
#print axioms quad_mags
