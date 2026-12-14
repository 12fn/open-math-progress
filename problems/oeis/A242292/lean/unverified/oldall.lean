import modApi
namespace PrimeCollision
open OMA.S_oeis_a242292 PairGrid
variable {n k L D T p : ℕ}

theorem overlap_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n)
    (hD : 3 ≤ D) (hT : n ≤ T*D) : overlap n k ≤ 2^D*n^T := by
  by_contra! hh
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) hT hD hh
  exact RationalGrid.no_exception hn hr hpow

theorem primitive_large (hn : 2^1024 ≤ Nat.log 2 n+1) (hp : p.Prime)
    (hd : p ∣ 2^n-n) (hD : 3 ≤ D) (hT : n ≤ T*D) (hl : 2^D*n^T < p) : Prim n p := by
  refine ⟨hp,hd,fun k hk hkn hpk => hl.not_ge ?_⟩
  have hg : 0 < overlap n k := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  exact (Nat.le_of_dvd hg (Nat.dvd_gcd hd hpk)).trans (overlap_limit hn hk hkn hD hT)

def rootWidth (n L : ℕ) := Nat.sqrt (n/L)+1

theorem root_params (h : Large n L) :
    3 ≤ L*rootWidth n L ∧ n ≤ rootWidth n L*(L*rootWidth n L) ∧
      rootWidth n L ≤ n ∧ L*(rootWidth n L)^2 ≤ 4*n := by
  have hl := h.lo
  have h1 := h.first
  have hl' : 0 < L := by omega
  let x := Nat.sqrt (n/L)
  have hx : 0 < x := Nat.sqrt_pos.mpr (Nat.div_pos (by omega) hl')
  have h2 : x*x*L ≤ n := (Nat.mul_le_mul_right L (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  have h3 : n < (x+1)*(x+1)*L := (Nat.div_lt_iff_lt_mul hl').mp (Nat.lt_succ_sqrt _)
  change 3 ≤ L*(x+1) ∧ n ≤ (x+1)*(L*(x+1)) ∧ x+1 ≤ n ∧ L*(x+1)^2 ≤ 4*n
  have h4 : (x+1)^2 ≤ 4*(x*x) := by nlinarith
  have h5 := Nat.le_mul_of_pos_right x hx
  have h6 := Nat.mul_le_mul_right (x*x) hl
  rw [mul_comm L] at h6
  constructor
  · nlinarith
  refine ⟨h3.le.trans_eq (by ring),by omega,?_⟩
  nlinarith only [Nat.mul_le_mul_left L h4,h2]

set_option exponentiation.threshold 2048 in
theorem old_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n) :
    let L := Nat.log 2 n+1
    overlap n k ≤ 2^(2*L*rootWidth n L) := by
  let L := Nat.log 2 n+1
  have hm : 1024 ≤ Nat.log 2 n := by omega
  have hL : Large n L := ⟨by unfold L; omega,(log_sixtyfour hm).trans
    (Nat.pow_log_le_self _ (hk.trans hkn).ne'),(Nat.lt_pow_succ_log_self (by decide) _).le⟩
  obtain ⟨hD,hT,_,_⟩ := root_params hL
  apply (overlap_limit hn hk hkn hD hT).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL.up _)).trans
  rw [← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

end PrimeCollision
