import CubeRange
open Finset OMA.S_oeis_a268298
namespace A268298

lemma cube_digit_simple {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 7 [MOD 9])
    (ht : 3 ∣ t) (ht' : ¬ p ∣ t) (hl : 2*p^2+t ≤ p^3)
    (hu : p^3 < 3*p^2+t) : ¬ p ∣ t+t/p := by
  intro hd
  have hp0 : 0 < p := by omega
  have hp3 : p ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have h1 := Nat.mod_add_div t p
  have h2 := Nat.mod_lt t hp0
  have h3 : 0 < t%p := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr ht')
  have h4 : p^2 ≤ 3*p+t/p := by
    by_contra! hh
    have hv := Nat.mul_le_mul_left p hh
    nlinarith
  have h5 : 2*p+t/p < p^2 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left p hh]
  let a := 3*p+t/p-p^2
  have ha : a+p^2=3*p+t/p := Nat.sub_add_cancel h4
  have hd' : p ∣ t%p+a := by
    apply (Nat.dvd_add_left (dvd_pow_self p (by decide : 2 ≠ 0))).mp
    rw [add_assoc,ha,add_left_comm]
    apply dvd_add (dvd_mul_left p 3)
    exact (Nat.dvd_add_left (dvd_mul_right p (t/p))).mp (by
      rw [add_right_comm, h1];exact hd)
  have hh : t%p+a=p := by
    obtain ⟨u,hu⟩ := hd'
    rcases lt_trichotomy u 1 with h|h|h
    · rw [show u=0 by omega,mul_zero] at hu;omega
    · rwa [h,mul_one] at hu
    have := Nat.mul_le_mul_left p h
    omega
  have hv := ((hp3.mul_right (t/p)).add_left (t%p))
  have hw := hp3.pow 2
  rw [h1] at hv
  rw [Nat.ModEq] at hv hw hp3
  omega

lemma cube_variables {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) :
    ∃ v u : ℕ, 3^(k+1)=1+p*v ∧ v+2*p+u=p^2 ∧ 2*u<p ∧ u ≡ 3 [MOD 9] ∧ Odd u := by
  have hp' := cube_big hp hp3 he
  have hc := cofactor_cube_digit hp hp3 he
  obtain ⟨ht,ht',_,hl,hu⟩ := cube_equation hp hp3 he
  have hpt : ¬p ∣ 3^(k+1) := fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h);omega)
  have h3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have h9 : 9 ∣ 3^(k+1) := by
    have hk : 2 ≤ k+1 := by
      by_contra! h
      rw [show k=0 by omega] at ht'
      have := Nat.pow_le_pow_left hp' 3
      omega
    exact pow_dvd_pow 3 hk
  have hn := cube_digit_simple hp' hc h3 hpt (by omega) (by omega)
  obtain ⟨v,hv,_⟩ := (pure_odd_obstruction (s:=1) hp hp3 (by omega) (by decide) he).2.resolve_left
    (fun h => hn h.1)
  rw [pow_one] at hv
  have heq : 3^(k+1)=1+p*v := by omega
  have hlo : 2*p^2+3^(k+1) ≤ p^3 := by omega
  have hup : 2*(p^3+1) < 5*p^2+2*3^(k+1) := by omega
  have hlt : v+2*p < p^2 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    nlinarith
  obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le hlt.le
  have hpu : 2*u<p := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    nlinarith [congrArg (p * ·) hu']
  have hv9 : v ≡ 5 [MOD 9] := by
    have h := (hc.mul_right v).add_left 1
    rw [← heq] at h
    have h1 := h.symm.trans (Nat.modEq_zero_iff_dvd.mpr h9)
    have h2 := h1.mul_left 4
    rw [Nat.ModEq] at h2 ⊢
    simp only [mul_add,← mul_assoc, mul_zero] at h2
    omega
  have hu9 : u ≡ 3 [MOD 9] := by
    have h := hc.pow 2
    rw [Nat.ModEq] at h hc hv9 ⊢
    omega
  refine ⟨v,u,heq,hu'.symm,hpu,hu9,?_⟩
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := (by decide : Odd 3).pow (n:=k+1)
  obtain ⟨c,hc'⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=2)
  have hh : p*v=2*(a*v)+v := by rw [ha];ring
  exact ⟨u/2,by omega⟩
#print axioms cube_variables
