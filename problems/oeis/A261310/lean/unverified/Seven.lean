import Slopes
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Seven

def param (j : ℕ) := 858517660*j+26142769
def output (j : ℕ) := 51*param j+10

theorem small {j w s d : ℕ} (hw : 3 ≤ w) (hw' : w ≤ 9)
    (hs : Prior (output j+20) w s d) : False := by
  have hd := hs.clear_run 3 (by decide) (by unfold output; omega)
  have hv := hs.val
  have hm := hs.divisor
  have h1 := hs.nontriv
  have h2 : s ≤ 11 := (Nat.le_of_dvd (by omega) hv).trans (by omega)
  unfold output param at hm
  interval_cases s <;> omega

theorem middle {j s d : ℕ} (hs : Prior (output j+160) 17 s d) : False := by
  have hd := hs.clear_run 11 (by decide) (by unfold output param; omega)
  have hv := hs.val
  have hm := hs.divisor
  have h1 := hs.nontriv
  have h2 : s ≤ 21 := (Nat.le_of_dvd (by omega) hv).trans (by omega)
  unfold output param at hm
  interval_cases s <;> omega

theorem forced {p c r s d : ℕ} (hc : c.Coprime 10) (hr : r ∣ c)
    (hp : 1 < p) (hd : p ∣ c) (hm : r%p+1=p) (hs : Prior c r s d) : False := by
  have := hs.clear_run p hp hd
  have he : d=0 := by omega
  subst d
  have h1 : s ∣ c := hs.val.trans hr
  have h2 := Nat.dvd_sub h1 hs.divisor
  rw [show c-(c-10)=10 by have := hs.room; omega] at h2
  exact hs.nontriv.ne ((hs.prime_to_ten hc).eq_one_of_dvd h2).symm



theorem six_cases {j r u : ℕ} (hp : (param j).Prime) (hr : Prior (output j) 0 r u) :
    r=3 ∨ r=17 ∨ r=51 ∨ r=param j ∨ r=3*param j ∨ r=17*param j := by
  have hd := hr.divisor
  rw [output,Nat.add_sub_cancel] at hd
  have hn := hr.nontriv
  have hu : r < 51*param j := by have := hr.room; unfold output at *; omega
  obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd
  have hh : x=1 ∨ x=3 ∨ x=17 ∨ x=51 := by
    obtain ⟨a,b,ha,hb,hx⟩ := Nat.dvd_mul.mp (show x ∣ 3*17 from hx)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hb with rfl|rfl <;> omega
  rcases hh with rfl|rfl|rfl|rfl <;> rcases (Nat.dvd_prime hp).mp hy with h|h <;>
    rw [h] at he <;> omega

theorem no_three (j : ℕ) (hp : (param j).Prime) : ¬Trace (output j) 0 3 := by
  rw [Trace]
  rintro ⟨r,u,hr,ht⟩
  have hu := hr.clear_run 7 (by decide) (by unfold output param; omega)
  have hd : r ∣ u := by simpa using hr.val
  by_cases hr3 : r=3
  · subst r
    rw [Trace] at ht
    obtain ⟨s,d,hs,_⟩ := ht
    exact small (by omega) (by omega) hs
  have hrr := (six_cases hp hr).resolve_left hr3
  have hr6 : 6 < r := by unfold param at hrr; omega
  have hu0 : u=0 := by
    by_contra! hne
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd
    omega
  subst u
  rw [zero_add,zero_add] at ht
  have hc : (output j+10*(r-1)).Coprime 10 := by
    rw [Nat.coprime_add_mul_left_left]
    unfold output param
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec]
    rw [show (51*(858517660*j+26142769)+10)%10=9 by omega]
    decide
  have hrc : r ∣ output j+10*(r-1) := by
    have := hr.nontriv
    rw [show output j+10*(r-1)=(output j-10)+10*r by unfold output; omega]
    exact dvd_add hr.divisor (dvd_mul_left _ _)
  by_cases hb : r=3*param j
  · refine slope17_1.forbid hc ?_ ?_ ht
    · unfold output; omega
    · unfold output; omega
  rw [Trace] at ht
  obtain ⟨s,d,hs,_⟩ := ht
  rcases hrr with h|h|h|h|h
  · subst r
    exact middle hs
  · exact forced hc hrc (by decide : 1 < 13) (by unfold output param; omega)
      (by omega) hs
  · exact forced hc hrc (by decide : 1 < 61) (by unfold output param at *; omega)
      (by unfold param at h; omega) hs
  · contradiction
  · exact forced hc hrc (by decide : 1 < 13) (by unfold output param at *; omega)
      (by unfold param at h; omega) hs


theorem excluded {j n : ℕ} (hp : (param j).Prime) (he : X n = output j) : a n ≠ 0 := by
  have hn : 1 ≤ n := by unfold X output param at *; omega
  have hc : ¬(X n).Prime := by
    intro h
    have h7 : 7 ∣ X n := by rw [he]; unfold output param; omega
    have hlt : 7 < X n := by unfold X; omega
    exact hlt.ne (((Nat.dvd_prime h).mp h7).resolve_left (by decide))
  intro hz
  obtain ⟨b,_,h,_⟩ := tail_necessary hn hz hc
  apply no_three j hp
  rw [← he]
  exact h.zero_trace (by have := h.jumps387 hc; omega)

theorem arbitrarily_large (N : ℕ) :
    ∃ n > N, n%2 = 0 ∧ 7 ∣ X n ∧ X n%3=1 ∧
      (∃ p : ℕ, p.Prime ∧ X (n-1)=51*p) ∧ a n ≠ 0 := by
  obtain ⟨p,hp,hpr,hq⟩ := Nat.forall_exists_prime_gt_and_modEq (10*N+10)
    (by decide : 858517660 ≠ 0)
    (by decide +kernel : Nat.Coprime 26142769 858517660)
  let j := p / 858517660
  have hparam : p = param j := by unfold Nat.ModEq at hq; unfold param j; omega
  let n := (51*p+1)/10
  have he : X n = output j := by unfold X n output; unfold param at *; omega
  have hh := excluded (hparam ▸ hpr : (param j).Prime) he
  refine ⟨n,?_,?_,?_,?_,⟨p,hpr,?_⟩,hh⟩ <;> unfold n X output param at * <;> omega

end ZeroSpacing.Seven
