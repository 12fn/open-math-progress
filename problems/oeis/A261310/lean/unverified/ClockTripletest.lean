import SpanAsym
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c r s t w : ℕ} {l : List ℕ}

theorem first_odd (h : Word c (r::l)) : ¬2 ∣ r := by
  cases h with
  | link _ _ _ hp _ =>
    intro hd
    exact (by decide : ¬ Nat.Coprime 2 10) (hp.of_dvd_left hd)

theorem congruent_two (h : Word c (r::s::t::l)) (hr : w ∣ r) (ht : w ∣ t) :
    w ∣ s-2 := by
  cases h with
  | link hx hc hd hp hw =>
    cases hw with
    | link hs _ _ _ hv =>
      cases hv with
      | link _ _ hdiv _ _ =>
        have h1 := Nat.dvd_sub (ht.trans hdiv) (hr.trans hd)
        have h2 := Nat.dvd_sub h1 (dvd_mul_of_dvd_right hr 10)
        rw [show c+10*(r-1)+10*(s-1)-10-(c-10)-10*r=10*(s-2) by omega] at h2
        exact (hp.of_dvd_left hr).dvd_of_dvd_mul_left h2

theorem clock_three (ht : timely w (r::s::t::l) = true) :
    Nat.gcd r t ≤ r.minFac + s.minFac := by
  have hh : ∀ a b, cap a b ≤ b.minFac := by
    intro a b
    unfold cap
    dsimp only
    split <;> omega
  rw [timely,Bool.and_eq_true,enough,Bool.and_eq_true,enough,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq] at ht
  exact ht.1.2.1.trans (Nat.add_le_add (hh _ _) (hh _ _))


theorem skip_gap {x y z : ℕ} (hx : 1 < x) (hy : x < y) (hz : y < z)
    (ho : ¬2 ∣ x) (hyo : ¬2 ∣ y) (hzo : ¬2 ∣ z)
    (hd : x ∣ z) (he : x ∣ y-2) : x+y < z := by
  have hh := (show Nat.Prime 2 by decide).coprime_iff_not_dvd.mpr ho
  have hm := hh.mul_dvd_of_dvd_of_dvd (show 2 ∣ z-(y-2) by omega) (Nat.dvd_sub hd he)
  have := Nat.le_of_dvd (show 0 < z-(y-2) by omega) hm
  omega

theorem small_dvd {x y : ℕ} (hx : 1 < x) (hy : x ≤ y) (hc : x ∣ y ∨ y ∣ x) : x ∣ y := by
  rcases hc with h|h
  · exact h
  rw [le_antisymm hy (Nat.le_of_dvd (by omega) h)]

theorem clock_next (ht : timely w (r::l) = true) : timely r l = true := by
  rw [timely,Bool.and_eq_true] at ht
  exact ht.2

end ZeroSpacing.Word

