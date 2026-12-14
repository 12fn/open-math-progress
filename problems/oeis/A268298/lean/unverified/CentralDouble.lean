import DoublePeaks
open Finset OMA.S_oeis_a268298
namespace A268298

theorem central_double {d R k : ℕ} (h3 : ¬3 ∣ 2*d*R) (hk : 384 ≤ 3^(k+1))
    (hd : 5 ≤ d) (hl : 3^(k+1)*(2*d)<R)
    (hadj : ∀ x : ℕ, x ∣ 2*d*R → x < R → x ≤ 2*d)
    (hprev : ∀ x : ℕ, x ∣ 2*d*R → x < 2*d → x=d ∨ 192*x ≤ d) :
    a (3^k*(2*d*R)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  obtain ⟨_,hR,_⟩ := central_even_window h3 hd hl hadj (by
    intro x hx hx';have := hprev x hx hx';omega) he
  change 384 ≤ t at hk
  change 2*(t*(2*d)) < R at hR
  rw [mul_left_comm t 2] at hR
  have htu : 729 ≤ t*d := le_trans (by decide : 729 ≤ 384*5) (Nat.mul_le_mul hk hd)
  have hp : 0 < d := by omega
  have hp' : 0 < R := by omega
  have hP : t*(2*d*R)=2*(t*d)*R := by ring
  refine double_peaks (k:=k) (by positivity) h3 (show 2*R*d=2*d*R by ring)
    (mul_comm R (2*d)) (by omega) (by omega) (by omega)
    ⟨2,⟨d*R,by ring⟩,by decide,by omega,by omega⟩ htu (by omega) hP
    (min_eq_left (by omega : t*d ≤ 2*R)) (by change min (t*(2*d)) R = _;rw [mul_left_comm];omega)
    ?_ he
  intro x y hxy hx hx'
  have ht : 384*d ≤ t*d := Nat.mul_le_mul_right d hk
  by_cases h : x<R
  · have h1 := hadj x ⟨y,hxy.symm⟩ h
    exact le_trans (min_le_right _ _) (by omega)
  have hy : y ≤ 2*d := (Nat.mul_le_mul_left_iff hp').mp
    ((Nat.mul_le_mul_right y (le_of_not_gt h)).trans_eq (hxy.trans (mul_comm _ _)))
  have hy' : y ≠ 2*d := by
    intro hv;subst y;exact hx' (Nat.mul_right_cancel (by omega : 0 < 2*d) (hxy.trans (mul_comm _ _)))
  have hyd : y ≠ d := by
    intro hv;subst y;exact hx (Nat.mul_right_cancel hp (by rw [hxy];ring))
  have h2 := (hprev y ⟨x,hxy.symm.trans (mul_comm _ _)⟩ (lt_of_le_of_ne hy hy')).resolve_left hyd
  apply le_trans (min_le_left _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 192)]
  exact le_trans (le_of_eq (by change t*y*192=t*(192*y);ring)) (Nat.mul_le_mul_left _ h2)
#print axioms central_double

lemma rough_twice_gap {d x : ℕ} (hd : 1 < d) (hf : 384 ≤ d.minFac)
    (hx : x ∣ 2*d) (hx' : x < 2*d) : x=d ∨ 192*x ≤ d := by
  obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  have hi' := Nat.prime_two.eq_one_or_self_of_dvd i hi
  by_cases h : j=d
  · subst j;rcases hi' with rfl|rfl
    · exact Or.inl (one_mul _)
    exact (lt_irrefl _ hx').elim
  have hj' : j < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hj) h
  obtain ⟨v,hv⟩ := hj
  have hv' : 1 < v := by by_contra! hn;nlinarith
  have hm := (proper_divisor hv.symm hv').2
  right
  rcases hi' with rfl|rfl <;> nlinarith [Nat.mul_le_mul_left j (hf.trans hm)]
#print axioms rough_twice_gap
