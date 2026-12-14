import FortyFinish
open Finset OMA.S_oeis_a268298
namespace A268298

def largeWindowTest (p r : ℕ) : Bool :=
  let M := p^r
  decide (5*p^(r-1) ≤ 2*(M+1-3^(Nat.log 3 M)))


lemma large_window_fail {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) : largeWindowTest p r ≠ true := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rw [hmin];omega) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have ht := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at ht
  have hk := Nat.log_eq_of_pow_le_of_lt_pow ht.le
    (show p^r<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  simp [largeWindowTest,hk,not_le_of_gt hu]

theorem top_limit
    (large_check_16 : ∀ i : Fin 729,
    largeWindowTest (19683*i.val+275) 16 = true ∧
    largeWindowTest (19683*i.val+13826) 16 = true)
    (large_check_423 : ∀ u : Fin 27, ∀ i : Fin 729,
    let v := u.val*729+i.val
    largeWindowTest (729*v+155) 423 = true ∧
    largeWindowTest (729*v+359) 423 = true) {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    14348907 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359))) := by
  obtain ⟨hbig,h⟩ := forty_main hp hp' hr hl he
  refine ⟨?_,h⟩
  by_contra! hsmall
  apply large_window_fail hp hbig hr hl he
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · have h1 := large_check_16 ⟨p/19683,by omega⟩
    dsimp only at h1
    rcases h with h|h
    · rw [show 19683*(p/19683)+275=p by omega] at h1;exact h1.1
    rw [show 19683*(p/19683)+13826=p by omega] at h1
    exact h1.2
  have h1 := large_check_423 ⟨p/729/729,by omega⟩ ⟨p/729%729,by omega⟩
  dsimp only at h1
  rw [show p/729/729*729+p/729%729=p/729 by omega] at h1
  rcases h with h|h
  · rw [show 729*(p/729)+155=p by omega] at h1
    exact h1.1
  rw [show 729*(p/729)+359=p by omega] at h1
  exact h1.2
#print axioms top_limit
