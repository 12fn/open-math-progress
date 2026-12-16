import Allowance
namespace A270706.Average
open Finset Real Filter Smooth
noncomputable section
open scoped Classical

open A270706.Fourier
open A270706.Moment (depth magnify)
set_option exponentiation.threshold 5000

def width (T : ℕ) := radius T^400
lemma width_eq (T : ℕ) : width T = T^(100*2^depth*400) := by
  rw [width,radius_id,←pow_mul]
lemma width_lt (T : ℕ) : T ≤ width T := by
  rw [width_eq]
  exact Nat.le_self_pow (by positivity) _

def rangeFits (m T : ℕ) :=
  width T^4*room m^24 ≤ m ∧ m ≤ width T^4*room m^25

lemma aligned (t₀ : ℕ) : ∀ᶠ m : ℕ in atTop, ∃ T ≥ t₀, rangeFits m T := by
  let a := 100*2^depth*400
  let v := t₀+1
  filter_upwards [room_small 500,room_grows.eventually (eventually_ge_atTop (width v^4)),
    room_grows.eventually (eventually_ge_atTop (2^(a*4)))] with m hm hv hc
  let u := room m
  have hu : 0 < u := lt_of_lt_of_le (by positivity : 0 < 2^(a*4)) hc
  have hv' : width v^4*u^24 ≤ m := by
    apply le_trans _ hm
    apply (Nat.mul_le_mul_right _ hv).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hu (by decide)
  let f := fun t => width t^4*u^24
  have hex : ∃ t, m < f t := by
    refine ⟨m+1,?_⟩
    exact (Nat.lt_succ_self _).trans_le ((width_lt _).trans
      ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (pow_pos hu _))))
  let t := Nat.find hex
  have htv : v < t := by
    by_contra! h
    have hh : width t ≤ width v := by rw [width_eq,width_eq];gcongr
    exact (Nat.find_spec hex).not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh 4)).trans hv')
  have ht : 0 < t := by omega
  refine ⟨t-1,by unfold v at htv;omega,le_of_not_gt (Nat.find_min hex (by omega : t-1 < t)),?_⟩
  apply (Nat.find_spec hex).le.trans
  have h1 : width t^4 ≤ width (t-1)^4*u := by
    rw [width_eq,width_eq,←pow_mul,←pow_mul]
    have hh : t ≤ (t-1)*2 := by unfold v at htv;omega
    apply (Nat.pow_le_pow_left hh _).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ hc
  apply (Nat.mul_le_mul_right _ h1).trans
  rw [mul_assoc,←pow_succ']

lemma room_le {m T : ℕ} (hu : 12000 ≤ room m) (hs : room m^500 ≤ m)
    (h : rangeFits m T) : room m^100 ≤ width T := by
  have hu' : 0 < room m := by omega
  by_contra! hlt
  have hh := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0))
    (pow_pos hu' 25)
  rw [←pow_mul,←pow_add] at hh
  exact (h.2.trans_lt hh).not_ge ((Nat.pow_le_pow_right hu' (by decide)).trans hs)

lemma radius_fits {m T : ℕ} (hu : 12000 ≤ room m) (hs : room m^500 ≤ m)
    (h : rangeFits m T) : radius T^1600 ≤ m ∧ m ≤ radius T^2020 := by
  have hu' : 0 < room m := by omega
  have hk := room_le hu hs h
  have h1 : room m^25 ≤ radius T^420 := by
    have h0 : 0 < radius T := Nat.pos_of_ne_zero fun he => by
      rw [width,he,zero_pow (by decide)] at hk
      exact (Nat.not_lt_of_ge hk) (pow_pos hu' _)
    exact (Nat.pow_le_pow_right hu' (by decide : 25 ≤ 100)).trans
      (hk.trans (Nat.pow_le_pow_right h0 (by decide)))
  have hw : width T^4 = radius T^1600 := by rw [width,←pow_mul]
  constructor
  · rw [←hw]
    exact (Nat.le_mul_of_pos_right _ (pow_pos hu' _)).trans h.1
  · apply h.2.trans
    rw [hw,show 2020 = 1600+420 by decide,pow_add]
    exact Nat.mul_le_mul_left _ h1


def few (n : ℕ) := (score n).toNat^4 * room (2*n)^16 ≤ n

lemma few_window {m n T : ℕ} (hn : 3*m ≤ 4*n) (hm : n < m)
    (hu : 12000 ≤ room m) (h : rangeFits m T) (hf : few n) :
    (score n:ℝ) ≤ (width T:ℝ)*(room m:ℝ)^3 := by
  have h1 : 0 < room m := by omega
  have hl : (score n).toNat ≤ width T * (room m)^3 := by
    by_contra! he
    have h' : (width T * room m^3)^4 * room m^16 <
        (score n).toNat^4 * room (2*n)^16 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left he (by decide : 4 ≠ 0))
        (pow_pos h1 _)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (room_mono (by omega)) _))
    rw [mul_pow,←pow_mul,mul_assoc,←pow_add] at h'
    exact (h'.trans_le hf).not_ge (hm.le.trans (h.2.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by decide)))))
  apply le_trans (b:=((score n).toNat:ℝ))
  · exact_mod_cast Int.self_le_toNat _
  exact_mod_cast hl

lemma cover_room {m T : ℕ} (hu : 12000 ≤ room m) (hs : room m^500 ≤ m)
    (h : rangeFits m T) :
    128*(width T*room m^5)^4 ≤ m ∧ 10*(room m^3)^6 ≤ width T*room m^5 := by
  have h1 : 0 < room m := by omega
  have hw := room_le hu hs h
  constructor
  · apply le_trans _ h.1
    rw [mul_pow,mul_left_comm,←pow_mul,show 24 = 4+5*4 by decide,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((show 128 ≤ room m by omega).trans (Nat.le_self_pow (by decide) _)))
  · apply le_trans _ (Nat.mul_le_mul_right _ hw)
    rw [←pow_mul,←pow_add]
    apply (Nat.mul_le_mul_right _ (by omega : 10 ≤ room m)).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right h1 (by decide)

end
end A270706.Average
