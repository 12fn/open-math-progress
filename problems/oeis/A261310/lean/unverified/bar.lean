
end Cycle

theorem positive_residue {m : ℕ} (hm : 0 < m) (hc : m.Coprime 10) (c : ℕ) :
    ∃ z, 0 < z ∧ z ≤ m ∧ 10*z ≡ c [MOD m] := by
  obtain ⟨k, hkm, hk⟩ := Nat.chineseRemainder hc c 0
  have hd : 10 ∣ k := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hk)
  obtain ⟨y, rfl⟩ := hd
  have hh := ((Nat.mod_modEq y m).mul_left 10).trans hkm
  by_cases h : y % m = 0
  · refine ⟨m, hm, le_rfl, ?_⟩
    rw [h, Nat.mul_zero] at hh
    exact Nat.ModEq.trans (by simp [Nat.ModEq]) hh
  · exact ⟨y%m, Nat.pos_of_ne_zero h, (Nat.mod_lt _ hm).le, hh⟩

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem residue {m u v z : ℕ} (hc : m.Coprime 10)
    (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hd : ∀ t, u ≤ t → t < v → g t ∣ m)
    (hp : 0 < z) (hr : 10*z ≡ C u [MOD m]) :
    ∃ y, 0 < y ∧ y + a u + u = z + a v + v ∧ 10*y ≡ C v [MOD m] := by
  induction v, huv using Nat.le_induction with
  | base => exact ⟨z,hp,rfl,hr⟩
  | succ t hut ih =>
    obtain ⟨y, hy, he, hey⟩ := ih (by omega) (fun i hi hit => hd i hi (by omega))
    have hgm := hd t hut (by omega)
    have hdiv : g t ∣ C t := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 10)
    have hgy := (hc.of_dvd_left hgm).dvd_of_dvd_mul_left ((hey.dvd_iff hgm).mpr hdiv)
    have hle := Nat.le_of_dvd hy hgy
    have hs := h.advance (hu.trans_le hut) hv
    refine ⟨y+1-g t, by omega, by omega, ?_⟩
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (10*g t))
    rw [show 10*(y+1-g t)+10*g t = 10*y+10 by omega,
        show C (t+1)+10*g t = C t+10 by unfold C X; omega]
    exact hey.add_right _

theorem common_multiple {m u v : ℕ} (hm : 0 < m) (hc : m.Coprime 10)
    (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hd : ∀ t, u ≤ t → t < v → g t ∣ m) :
    a u + u < m + a v + v := by
  obtain ⟨z, hp, hz, hr⟩ := positive_residue hm hc (C u)
  obtain ⟨y, hy, he, _⟩ := h.residue hc hu huv hv hd hp hr
  omega

theorem lost (hbig : 20000 ≤ X b) (hcomp : ¬ (X n).Prime) :
    9 * X b < 20 * (X b - (n-(b+1))) := by
  have hs := small_gap h.pos h.start h.lt h.mid h.stop hcomp
  have hc := h.candidate_cap h.lt le_rfl
  rw [C, h.stop] at hc
  have hsq : 40*(X n).sqrt ≤ X b := by
    by_contra! hn
    have hh := Nat.mul_lt_mul_of_lt_of_lt hn hn
    have hle := Nat.sqrt_le (X n)
    nlinarith only [hh, hle, hc, Nat.mul_le_mul_right (X b) hbig, hbig]
  omega

theorem large_multiple {m : ℕ} (hm : 0 < m) (hc : m.Coprime 10)
    (hd : ∀ t, b < t → t < n → g t ∣ m)
    (hbig : 20000 ≤ X b) (hcomp : ¬ (X n).Prime) :
    9*X b < 20*m := by
  have h1 := h.lost hbig hcomp
  have h2 := h.common_multiple hm hc (u := b+1) (by omega) h.lt le_rfl hd
  rw [reset h.pos h.start, h.stop] at h2
  have := h.lt
  omega

end Cycle
