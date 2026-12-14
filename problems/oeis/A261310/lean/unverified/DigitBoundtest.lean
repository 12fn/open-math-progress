import Digits
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
set_option exponentiation.threshold 1024

theorem times_le_pow {t : ℕ} (ht : 1 ≤ t) {a : ℕ} (ha : 2 ≤ a) : t*a ≤ a^t := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [pow_succ,Nat.succ_mul]
    calc
      _ ≤ t*a*2 := by have := Nat.mul_le_mul_right a ht; omega
      _ ≤ _ := Nat.mul_le_mul ih ha

theorem product_powers (a b c t : ℕ) (ht : 0 < t) :
    a*(b^t*c^t)^2 ≤ (a*(b*c)^2)^t := by
  rw [← Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm t,Nat.pow_mul,Nat.mul_pow a]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' a)

namespace Cycle
variable {b n t : ℕ} (h : Cycle b n)
include h

theorem scale_reset (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n ≤ t*330) :
    X b < (2^308)^t := by
  by_contra! hu
  have hv : 12*K b n+31 ≤ (2^12)^t :=
    le_trans (by omega) (times_le_pow ht (show 2 ≤ 2^12 by decide))
  have hw : (2^140)^t*cost b n ≤ X b := by
    apply h.scale_cost hc
    calc
      _ ≤ 12*((2^140)^t*(2^12)^t)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) _)
      _ ≤ _ := product_powers _ _ _ _ ht
      _ ≤ (2^308)^t := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := hu
  exact (not_lt_of_ge ((counts_le h.lt).1.trans hk)) (h.at_scale ht hw)

theorem scale_duration (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n+1 ≤ t*512) :
    T b n < (2^320)^t := by
  have hr := h.scale_reset hc (t:=2*t) (by omega) (by omega)
  have hv : K b n+1 ≤ (2^9)^t := hk.trans (times_le_pow ht (by decide))
  have hb : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    exact (Nat.sqrt_le _).trans (by unfold X; omega)
  have ht' : T b n ≤ (K b n+1)*B b := h.time_bound hc
  by_contra! hu
  have hs : ((2^320)^t)^2 < ((2^320)^t)^2 := by
    calc
      _ ≤ ((2^9)^t*B b)^2 :=
        Nat.pow_le_pow_left (hu.trans (ht'.trans (Nat.mul_le_mul_right _ hv))) _
      _ = ((2^9)^t)^2*(B b)^2 := Nat.mul_pow _ _ _
      _ < ((2^9)^t)^2*(12*(2^308)^(2*t)) :=
        Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_left hr (by decide)))
          (by positivity)
      _ = 12*((2^9)^t*(2^308)^t)^2 := by rw [Nat.mul_comm 2 t,Nat.pow_mul,Nat.mul_pow]; ring
      _ ≤ _ := product_powers _ _ _ _ ht
      _ ≤ ((2^320)^2)^t := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
  exact lt_irrefl _ hs


theorem cover_small {p : ℕ} {l : List ℕ} (hc : ¬ (X n).Prime) (hk : 316 ≤ K b n)
    (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hu : ∃ i ∈ events b n, p ∣ g i) :
    p < (2^320)^(2^(l.length-8)) := by
  have hmk := h.marks hf
  rw [List.length_cons,pow_succ] at hmk
  have hl : 8 ≤ l.length := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show l.length ≤ 7 by omega)
    omega
  let t := 2^(l.length-8)
  have ht : 0 < t := by unfold t; positivity
  have he : 2^l.length = t * 256 := by
    unfold t
    rw [show (256:ℕ) = 2^8 by decide, ← pow_add,Nat.sub_add_cancel hl]
  have hd := h.scale_duration hc ht (by omega)
  by_cases hp : p ≤ T b n
  · exact hp.trans_lt hd
  have hsh := h.marks_last hf (lt_of_not_ge hp)
  have hs := h.scale_reset hc ht (by omega)
  obtain ⟨i,hi,hp⟩ := hu
  obtain ⟨⟨hi,hi'⟩,hg⟩ := mem_events.mp hi
  have hav := h.decrease (show b < b+1 by omega) hi hi'.le
  rw [reset h.pos h.start] at hav
  have hstep := h.advance hi hi'
  have := Nat.le_of_dvd (show 0 < g i by omega) hp
  exact (lt_of_le_of_lt (by omega : p ≤ X b) hs).trans_le (Nat.pow_le_pow_left (by decide) _)

end Cycle

def rapid : List ℕ → Prop
  | [] => True
  | p::l => 2*l.prod+1 ≤ p ∧ rapid l

theorem rapid_growth {l : List ℕ} (hl : rapid l) (hn : l ≠ []) :
    6^(2^(l.length-1)) ≤ 2*l.prod := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [rapid] at hl
    rw [List.length_cons,Nat.add_sub_cancel,List.prod_cons]
    by_cases he : l = []
    · subst l
      simp at hl ⊢
      omega
    have hh := ih hl.2 he
    have hp := hl.1
    have ht : 0 < l.length := List.length_pos_iff.mpr he
    rw [show 2^l.length=2^(l.length-1)*2 by rw [← pow_succ,Nat.sub_add_cancel ht],pow_mul]
    exact (Nat.pow_le_pow_left hh 2).trans (by nlinarith only [Nat.mul_le_mul_right l.prod hp,Nat.zero_le l.prod])

theorem rapid_large {p : ℕ} {l : List ℕ} (hl : rapid (p::l)) (hh : 8 ≤ l.length) :
    (2^320)^(2^(l.length-8)) ≤ p := by
  rw [rapid] at hl
  have he : l ≠ [] := by intro h; simp [h] at hh
  have hv := rapid_growth hl.2 he
  rw [show l.length-1 = 7+(l.length-8) by omega,pow_add,pow_mul] at hv
  exact (Nat.pow_le_pow_left (by decide : 2^320 ≤ 6^(2^7)) _).trans (hv.trans (by omega))


theorem Cycle.rapid_prime {b n : ℕ} (h : Cycle b n) (hk : 316 ≤ K b n) {l : List ℕ}
    (hl : rapid l) (hf : ∀ i ∈ events b n, covered l (g i)) : (X n).Prime := by
  by_contra hc
  induction l with
  | nil =>
    have := h.marks hf
    simp at this
    omega
  | cons p l ih =>
    by_cases hu : ∃ i ∈ events b n, p ∣ g i
    · have hh : 8 ≤ l.length := by
        have hmk := h.marks hf
        rw [List.length_cons,pow_succ] at hmk
        by_contra! hh
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show l.length ≤ 7 by omega)
        omega
      exact not_lt_of_ge (rapid_large hl hh) (h.cover_small hc hk hf hu)
    apply ih (show rapid l from (show _ ∧ rapid l from hl).2)
    intro i hi
    have hv := hf i hi
    rw [covered] at hv
    exact hv.resolve_right fun hx => hu ⟨i,hi,hx.2.2⟩

end ZeroSpacing


