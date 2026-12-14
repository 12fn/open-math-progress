
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem reverse_count {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (hsmall : a (n-1) ≤ B b) :
    a u ≤ 2^(L b t - L b u) * (a t + (t-u) + (J t-J u)*B b) := by
  induction t, hut using Nat.le_induction with
  | base => simp
  | succ t hut ih =>
    specialize ih (by omega)
    have lo := hu.trans_le hut
    have hs := h.advance lo ht
    have hj := jmono hut
    have hl := mono_L b hut
    have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    rw [L, J, show t+1-u=t-u+1 by omega]
    apply ih.trans
    by_cases hlarge : B b < g t
    · have hpos : 0 < a (t+1) := by
        by_cases he : t+1 = n
        · rw [show n-1=t by omega] at hsmall
          omega
        · exact Nat.pos_of_ne_zero (h.mid _ (by omega) (by omega))
      have hd : g t ∣ a (t+1) := (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
        (by rw [hs]; exact Nat.gcd_dvd_left _ _)
      have := Nat.le_of_dvd hpos hd
      rw [if_pos hlarge, if_pos (by omega : 1 < g t),
        show L b t+1-L b u = L b t-L b u+1 by omega, pow_succ,
        show J t+1-J u = J t-J u+1 by omega, mul_assoc]
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul, one_mul]
      omega
    · rw [if_neg hlarge, Nat.add_zero (L b t)]
      apply Nat.mul_le_mul_left
      split
      · rw [show J t+1-J u = J t-J u+1 by omega, Nat.add_mul, one_mul]
        omega
      · rw [Nat.add_zero (J t)]
        omega

omit h in
theorem split_index {r : ℕ} (hn : b+1 ≤ n) (hr : G b n ≤ 2*r) :
    ∃ t, b+1 ≤ t ∧ t ≤ n ∧ G b t ≤ r ∧ L b n - L b t ≤ r := by
  let f := fun t => L b t ≤ L b (b+1) + r
  let t := Nat.findGreatest f n
  have hs : f (b+1) := Nat.le_add_right _ _
  have ht : b+1 ≤ t := Nat.le_findGreatest hn hs
  have htn : t ≤ n := Nat.findGreatest_le _
  have hlt : L b t ≤ L b (b+1) + r := Nat.findGreatest_spec (P := f) hn hs
  unfold G at *
  refine ⟨t, ht, htn, by omega, ?_⟩
  by_cases he : t = n
  · rw [he, Nat.sub_self]; omega
  have hx : ¬ f (t+1) := Nat.findGreatest_is_greatest (P := f) (Nat.lt_succ_self t) (by omega)
  unfold f at hx
  rw [L] at hx
  split at hx <;> omega

theorem two_sided {r : ℕ} (hcomp : ¬ (X n).Prime)
    (hsmall : a (n-1) ≤ B b) (hr : G b n ≤ 2*r) :
    X b ≤ 2^r*(14*K b n+22)*B b := by
  obtain ⟨t, ht, htn, h1, h2⟩ := split_index h.lt hr
  have hf := h.count_big ht htn
  have hb := h.reverse_count ht htn le_rfl hsmall
  rw [h.stop, zero_add] at hb
  have hj := jmono ht
  have hj' := jmono htn
  have hcap : K b t ≤ K b n := by unfold K; omega
  have hcap' : J n - J t ≤ K b n := by unfold K; omega
  have htime : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hcomp
  have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  have hlow : X b ≤ H t + a t := by unfold H X; omega
  apply hlow.trans
  rw [Nat.mul_assoc]
  apply le_trans (Nat.add_le_add
    (hf.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h1)))
    (hb.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h2))))
  rw [← Nat.mul_add]
  apply Nat.mul_le_mul_left
  have hm := Nat.mul_le_mul_right (B b) hcap
  have hm' := Nat.mul_le_mul_right (B b) hcap'
  have htn' : t-(b+1) ≤ n-(b+1) := by omega
  have hnt' : n-t ≤ n-(b+1) := by omega
  nlinarith only [hm,hm',htn',hnt',htime,hB]

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem final_divisor :
    1 ≤ a (n-1) ∧ a (n-1) ∣ X (n-1) ∧ a (n-1) < X (n-1) := by
  have hlt := h.lt
  have hne : n ≠ b+1 := by
    intro he
    have hh := h.stop
    rw [he, reset h.pos h.start] at hh
    unfold X at hh
    omega
  have hbn : b < n-1 := by omega
  have hv := h.mid _ hbn (by omega)
  have hh := h.advance hbn (by omega)
  rw [show n-1+1=n by omega, h.stop, zero_add] at hh
  refine ⟨by omega, ?_, (h.size hbn (by omega)).1⟩
  rw [← hh]
  exact Nat.gcd_dvd_right _ _

theorem final_previous (hn : b+2 < n) :
    a (n-2) = a (n-1)+1 ∧ (a (n-1)+1).Coprime (X (n-2)) := by
  have hs := h.advance (i := n-2) (by omega) (by omega)
  rw [show n-2+1=n-1 by omega] at hs
  have hd : g (n-2) ∣ a (n-1) :=
    (Nat.dvd_add_iff_left (dvd_refl _)).mpr (by rw [hs]; exact Nat.gcd_dvd_left _ _)
  have hd1 := hd.trans h.final_divisor.2.1
  have hd2 : g (n-2) ∣ X (n-2) := Nat.gcd_dvd_right _ _
  have h10 : g (n-2) ∣ 10 := by
    have := Nat.dvd_sub hd1 hd2
    rwa [show X (n-1) - X (n-2) = 10 by unfold X; omega] at this
  have h1 : g (n-2) = 1 := by
    have h9 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h10 (n-2))).mpr hd2
    have := Nat.dvd_sub h10 h9
    exact Nat.eq_one_of_dvd_one this
  rw [h1] at hs
  exact ⟨hs.symm, by rw [hs]; exact h1⟩

end Cycle
