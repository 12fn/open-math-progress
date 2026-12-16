import TuStep
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

def tuQ (t L : ℕ) := max L (t*(L/L.minFac))

lemma tu_height {p t L x y : ℕ} (hp : p.Prime) (hL : 1<L) (he : x*y=L*p)
    (hx : x≠p) : min (t*y) x ≤ tuQ t L := by
  rcases prime_cofactor_pair hp he with ⟨h1,h2⟩|⟨_,h2⟩
  · obtain ⟨a,rfl⟩ := h1
    have ha : y*a=L := Nat.mul_right_cancel hp.pos (by rw [←he];ring)
    have ha' : 1<a := by
      have h0 : 0<a := Nat.pos_of_mul_pos_left (ha.symm ▸ (by omega : 0<L) : 0<y*a)
      have h : a≠1 := by rintro rfl; simp at hx
      omega
    exact (min_le_left _ _).trans ((Nat.mul_le_mul_left t (proper_divisor ha ha').1).trans
      (le_max_right _ _))
  exact (min_le_right _ _).trans ((Nat.le_of_dvd (by omega) h2).trans (le_max_left _ _))

lemma tu_max {p t L : ℕ} (_hL : 1<L) (h : tuQ t L≤p) (ht : 0<t) :
    ∃ u v, u*v=L*p ∧ min (t*v) u=tuQ t L := by
  unfold tuQ at h ⊢
  rcases le_total (t*(L/L.minFac)) L with h1|h1
  · rw [max_eq_left h1]
    exact ⟨L,p,rfl,min_eq_right (by have := Nat.le_mul_of_pos_left p ht;omega)⟩
  rw [max_eq_right h1]
  refine ⟨p*L.minFac,L/L.minFac,?_,min_eq_left ?_⟩
  · rw [mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd L),mul_comm]
  · exact (le_max_right _ _).trans (h.trans (Nat.le_mul_of_pos_right _ (Nat.minFac_pos _)))

lemma tu_size {t L C : ℕ} (hc : 0<C) (hL : 1<L)
    (ht : 256*C≤t) (hm : 256*C≤L.minFac) :
    256≤tuQ t L ∧ 256*C*tuQ t L≤t*L ∧ tuQ t L∣t*L := by
  have h := Nat.minFac_le (by omega : 0<L)
  have h1 := Nat.mul_div_cancel' (Nat.minFac_dvd L)
  unfold tuQ
  refine ⟨by omega,?_,?_⟩
  · rcases max_choice L (t*(L/L.minFac)) with hh|hh
    · rw [hh];exact Nat.mul_le_mul_right _ ht
    rw [hh,mul_left_comm]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hm).trans_eq h1)
  rcases max_choice L (t*(L/L.minFac)) with hh|hh
  · rw [hh];exact dvd_mul_left _ _
  rw [hh]
  exact mul_dvd_mul_left _ ⟨L.minFac,by rw [mul_comm,h1]⟩
