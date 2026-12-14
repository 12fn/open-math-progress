import Audited
namespace ZeroSpacing.Cycle
open Finset
variable {b n : ℕ} (h : Cycle b n)
include h

set_option maxHeartbeats 800000 in
theorem robust_residue (E : Finset ℕ) {m : ℕ} (hm : 0 < m) (hc : m.Coprime 10)
    (hd : ∀ i, b < i → i < n → i ∉ E → g i ∣ m)
    {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ z, 0 < z ∧ 10*z ≡ C t [MOD m] ∧
      2*kept E b t+3*z ≤ 3*(ignored E t+1)*m := by
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨z,hp,hz,hr⟩ := positive_residue hm hc (C (b+1))
    refine ⟨z,hp,hr,?_⟩
    rw [show kept E b (b+1)=0 by simp [kept]]
    nlinarith only [hz,Nat.zero_le (ignored E (b+1)*m)]
  | succ t ht ih =>
    obtain ⟨z,hp,hr,hb⟩ := ih (by omega)
    rw [next_kept E ht, next_ignored]
    by_cases he : t ∈ E
    · obtain ⟨y,hy,hle,hr'⟩ := positive_residue hm hc (C (t+1))
      refine ⟨y,hy,hr',?_⟩
      rw [if_pos he,if_neg (by simp [he] : ¬(1 < g t ∧ t ∉ E))]
      nlinarith only [hb,hle,hp]
    have hgm := hd t ht hi he
    have hdiv : g t ∣ C t := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
    have hgy := (hc.of_dvd_left hgm).dvd_of_dvd_mul_left ((hr.dvd_iff hgm).mpr hdiv)
    have hle := Nat.le_of_dvd hp hgy
    have hs := h.advance ht hi
    refine ⟨z+1-g t, by omega, ?_, ?_⟩
    · apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (10*g t))
      rw [show 10*(z+1-g t)+10*g t = 10*z+10 by omega,
          show C (t+1)+10*g t = C t+10 by unfold C X; omega]
      exact hr.add_right _
    · have h2 : g t ≠ 2 := by
        have hh : g t ∣ X t := Nat.gcd_dvd_right _ _
        intro hg
        rw [hg] at hh
        unfold X at hh
        omega
      have hg := h.pos_g ht hi
      rw [if_neg he,Nat.add_zero (ignored E t)]
      split <;> omega

theorem robust_multiple (hbad : ¬ (X n).Prime) (E : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hc : m.Coprime 10) (hd : ∀ i, b < i → i < n → i ∉ E → g i ∣ m) :
    X b ≤ 2^E.card*(10+22*B b+18*(E.card+1)*m) := by
  obtain ⟨z,hz,_,hbound⟩ := h.robust_residue E hm hc hd h.lt le_rfl
  have hk : ignored E n ≤ E.card := card_filter_le _ _
  apply (h.kept_necessary hbad E).trans
  apply Nat.mul_le_mul_left
  nlinarith only [hbound,hz,Nat.mul_le_mul_right m hk]
end ZeroSpacing.Cycle

namespace ZeroSpacing.Cycle
open OMA.S_oeis_a261310

theorem pair_remainder {b n i j : ℕ} (h : Cycle b n) (lo : b < i) (ij : i < j)
    (hi : j < n) :
    g i*g j ≤ X n*(11*(X b-g i-g j)+10) := by
  have hp := h.decrease (i := b+1) (j := i) (by omega) lo (by omega)
  rw [reset h.pos h.start] at hp
  have hmid := h.decrease (i := i+1) (j := j) (by omega) ij hi.le
  have hu := h.advance lo (ij.trans hi)
  have hv := h.advance (lo.trans ij) hi
  have hh := (h.size lo (ij.trans hi).le).1
  apply (h.separation lo ij hi).trans
  apply Nat.mul_le_mul
  · unfold X; omega
  · unfold H X at *
    omega

end ZeroSpacing.Cycle
#print axioms ZeroSpacing.Cycle.robust_multiple
#print axioms ZeroSpacing.Cycle.pair_remainder
