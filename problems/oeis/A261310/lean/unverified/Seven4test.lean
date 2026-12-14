import ClockTriple
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word

theorem one_side {x y r s t : ℕ}
    (hx : 1 < x) (hy : 1 < y) 
    (ho : ¬2 ∣ x) (hyo : ¬2 ∣ y) (hro : ¬2 ∣ r)
    (hv : min x r < y) (hu : min y s < r) (hh : min r t < s)
    (hxr : x ∣ r ∨ r ∣ x) (hys : y ∣ s ∨ s ∣ y)
    (hd : x ∣ r → x ∣ y-2) (hrt : r ∣ t)
    (h : r ≤ t) (hc : x ∣ r → x ∣ t → Nat.gcd r t ≤ x + s.minFac) :
    False := by
  have hx' := small_dvd hx (by omega) hxr
  have hy' := small_dvd hy (by omega) hys
  have hg := skip_gap hx (by omega : x < y) (by omega : y < r) ho hyo hro hx' (hd hx')
  specialize hc hx' (hx'.trans hrt)
  rw [Nat.gcd_eq_left hrt] at hc
  have := Nat.minFac_le_of_dvd hy hy'
  omega


variable {c x y r s t u v w : ℕ} {l : List ℕ}

theorem no_seven (h : Word c (x::y::r::s::t::u::v::l))
    (ht : timely w (x::y::r::s::t::u::v::l) = true)
    (hc : comparable (x::y::r::s::t::u::v::l)) : False := by
  simp only [comparable] at hc
  obtain ⟨ha,hb,hd,he,hf,_⟩ := hc
  have h1 := h.next
  have h2 := h1.next
  have h3 := h2.next
  have h4 := h3.next
  have h5 := h4.next
  have h6 := h5.next
  have hh := clock_three (clock_next (clock_next ht))
  rcases le_total r t with hrt|htr
  · exact one_side h.first h1.first h.first_odd h1.first_odd h2.first_odd
      (h.valley ha) (h1.valley hb) (h2.valley hd) ha hb
      (h.congruent_two (dvd_refl _)) (small_dvd h2.first hrt hd) hrt
      (fun hxr _ => hh.trans (Nat.add_le_add_right (Nat.minFac_le_of_dvd h.first hxr) _))
  · rw [Nat.gcd_comm] at hh
    exact one_side h6.first h5.first h6.first_odd h5.first_odd h4.first_odd
      (by rw [min_comm]; exact h4.valley hf) (by rw [min_comm]; exact h3.valley he)
      (by rw [min_comm]; exact h2.valley hd) hf.symm he.symm
      (fun hd => h4.congruent_two hd (dvd_refl _)) (small_dvd h4.first htr hd.symm) htr
      (fun _ hvr => hh.trans (Nat.add_le_add_right (Nat.minFac_le_of_dvd h6.first hvr) _))

theorem six (h : Word c l) (ht : timely w l = true) (hc : comparable l) : l.length ≤ 6 := by
  match l with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] => simp
  | _::_::_::_::_::_::_::_ => exact (h.no_seven ht hc).elim

end ZeroSpacing.Word

