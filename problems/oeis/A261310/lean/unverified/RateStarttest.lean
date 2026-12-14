import RateLevel
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}


theorem rate_small {x : ℕ} (hx : 1 < x) (hd : s ∣ x-1) (ht : s < t)
    (he : t*(x-1) ≤ s*x) : x=s+1 := by
  have := Nat.le_of_dvd (show 0 < x-1 by omega) hd
  have h := (Nat.mul_le_mul_right (x-1) ht).trans he
  rw [Nat.succ_mul,Nat.mul_sub,mul_one] at h
  omega

theorem rate_pair_order {x y : ℕ} (hx : 1 < x) (hy : x < y)
    (hu : s ∣ x-1) (hv : s ∣ y-1) :
    (s+1)*(2*s+1) ≤ x*y := by
  have := Nat.le_of_dvd (show 0 < x-1 by omega) hu
  have := Nat.le_of_dvd (show 0 < y-1-(x-1) by omega) (Nat.dvd_sub hv hu)
  exact Nat.mul_le_mul (by omega) (by omega)

theorem rate_shape {x : ℕ} (hx : 1 < x) (hp : Nat.Coprime x 10) :
    x = 3 ∨ 7 ≤ x := by
  have h1 : ¬2 ∣ x := fun hd => (by decide : ¬Nat.Coprime 2 10) (hp.of_dvd_left hd)
  have h2 : ¬5 ∣ x := fun hd => (by decide : ¬Nat.Coprime 5 10) (hp.of_dvd_left hd)
  omega

theorem rate_pair_arith {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : x.Coprime 10) (hq : y.Coprime 10) (hne : x ≠ y) (hs : 0 < s) (ht : 0 < t)
    (hc : s.Coprime t) (hu : s ∣ x-1) (hv : s ∣ y-1)
    (he : t*(x-1) ≤ s*x) (hf : t*(y-1) ≤ s*y) (hd : x*y ∣ s+11*t) : False := by
  have hl : t ≤ s := by
    by_contra! h
    exact hne ((rate_small hx hu h he).trans (rate_small hy hv h hf).symm)
  have hk := Nat.le_of_dvd (by omega : 0 < s+11*t) hd
  have hh : (s+1)*(2*s+1) ≤ x*y := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact rate_pair_order hx h hu hv
    rw [mul_comm x y];exact rate_pair_order hy h hv hu
  have h4 : s ≤ 4 := by
    by_contra! h
    nlinarith only [hk,hl,hh,show 5 ≤ s by omega]
  have h₁ := rate_shape hx hp
  have h₂ := rate_shape hy hq
  have h3 : x = 3 ∨ y = 3 := by
    by_contra! h
    have := Nat.mul_le_mul (show 7 ≤ x by omega) (show 7 ≤ y by omega)
    omega
  have h5 : 21 ≤ x*y := by
    rcases h3 with h|h
    · rw [h];omega
    rw [h];omega
  have h6 : s ≤ 2 := by
    rcases h3 with h|h
    · rw [h] at hu;exact Nat.le_of_dvd (by decide) hu
    rw [h] at hv;exact Nat.le_of_dvd (by decide) hv
  have h7 : t ≠ 2 := by
    intro h
    rw [show s=2 by omega,h] at hc
    exact absurd hc (by decide)
  omega


theorem Cycle.first_bend (h : Cycle b n) (hp : (X b).Prime)
    (hi : i ∈ events b n) (hj : j ∈ events b n)
    (h1 : prevJump b n i = b) (h2 : prevJump b n j = i)
    (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hu : fixedRate b n s t i) (hv : fixedRate b n s t j) : False := by
  obtain ⟨⟨hl,hr⟩,gi⟩ := mem_events.mp hi
  obtain ⟨⟨hl',hr'⟩,gj⟩ := mem_events.mp hj
  have he := (h.previous_candidate hl' hr'.le).2
  rw [h2] at he
  have hco := h.neighbors_coprime hi he
  have hne : g i ≠ g j := by
    intro hh
    have := hco.gcd_eq_one
    rw [hh,Nat.gcd_self] at this
    omega
  apply rate_pair_arith gi gj (size_clean _) (size_clean _) hne hs ht hc
  · exact hc.dvd_of_dvd_mul_left (hu ▸ dvd_mul_right _ _)
  · exact hc.dvd_of_dvd_mul_left (hv ▸ dvd_mul_right _ _)
  · rw [← show s*gapTime b n i=t*(g i-1) from hu]
    exact Nat.mul_le_mul_left _ (h.gap_control hi).1
  · rw [← show s*gapTime b n j=t*(g j-1) from hv]
    exact Nat.mul_le_mul_left _ (h.gap_control hj).1
  have ha := h.rate_move hi hu
  have hb := h.rate_move hj hv
  rw [h1,h.rate_start] at ha
  rw [h2] at hb
  have hd : g i*g j ∣ (s+11*t)*X b := by
    rw [ha]
    exact hco.symm.mul_dvd_of_dvd_of_dvd (h.rate_dvd hl.le hr) (by rw [hb];exact h.rate_dvd hl'.le hr')
  have hij : i < j := h2 ▸ (show prevJump b n j < j from
    (previousAt_bound (events b n) hl').2)
  have := h.advance hl hr
  have := h.advance hl' hr'
  have := h.decrease (by omega : b < b+1) (show b+1 ≤ i from hl) hr.le
  have := h.decrease (by omega : b < i+1) (show i+1 ≤ j from hij) hr'.le
  have := reset h.pos h.start
  have hpi := hp.coprime_iff_not_dvd.mpr
    (show ¬ X b ∣ g i by intro h;have := Nat.le_of_dvd (by omega) h;omega)
  have hpj := hp.coprime_iff_not_dvd.mpr
    (show ¬ X b ∣ g j by intro h;have := Nat.le_of_dvd (by omega) h;omega)
  exact (hpi.mul_right hpj).symm.dvd_of_dvd_mul_right hd

end ZeroSpacing

