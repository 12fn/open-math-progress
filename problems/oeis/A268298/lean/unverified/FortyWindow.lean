import FortyFamilies
open Finset OMA.S_oeis_a268298
namespace A268298

def fortyTest (p r : ℕ) : Bool :=
  let M := p^r
  let t := 3^(Nat.log 3 M)
  windowTest p r || decide (6*t ≤ 81*(M+1-t))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma check_forty_windows : ∀ i : Fin 43, 41 ≤ 6*i.val+5 →
    let p := 6*i.val+5
    fortyTest p 133 = true ∧ fortyTest p 141 = true ∧ fortyTest p 399 = true ∧
    fortyTest p 423 = true ∧ fortyTest p 1197 = true ∧ fortyTest p 3591 = true := by
  decide +kernel

lemma forty_window_fail {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (ho : Odd r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) : fortyTest p r ≠ true := by
  have hu := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at hu
  have hk := Nat.log_eq_of_pow_le_of_lt_pow hu.le
    (show p^r<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  have hsize : 2900 ≤ p^r := le_trans (by decide : 2900 ≤ 41^7)
    ((Nat.pow_le_pow_left hp' 7).trans (Nat.pow_le_pow_right hp.pos hr))
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime (by omega : p^r ≠ 1)
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hg := forty_gap hsize (by omega) (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hl hu he
  simp [fortyTest,hk,not_le_of_gt hg,odd_window_fail hp (by omega) hr ho hl he]
#print axioms check_forty_windows
#print axioms forty_window_fail
