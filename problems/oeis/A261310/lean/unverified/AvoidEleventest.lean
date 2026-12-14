import GapEleven
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

instance decideBlocked (x : ℕ) : Decidable (blocked x) := by
  unfold blocked
  infer_instance

set_option maxHeartbeats 800000 in
theorem jump_residues : ∀ a t : Fin 11, t.val ≠ 0 →
    ∃ k : Fin 5, ¬ blocked (a.val+t.val*k.val) := by decide +kernel

theorem safe_jump (ht : t%11 ≠ 0) (a : ℕ) :
    ∃ k < 5, ¬blocked (a+t*k) := by
  obtain ⟨k,hk⟩ := jump_residues ⟨a%11,by omega⟩ ⟨t%11,by omega⟩ ht
  have he : (a+t*k.val)%11=(a%11+t%11*k.val)%11 := by
    simp [Nat.add_mod,Nat.mul_mod]
  refine ⟨k.val,k.isLt,?_⟩
  change ¬ blocked (a%11+t%11*k.val) at hk
  unfold blocked at *
  rwa [he]

theorem safe_residue (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) (c : ℕ) :
    ∃ z<5*M, M ∣ c+10*z ∧ ¬blocked (c+10*z) := by
  obtain ⟨z,hz,hd⟩ := negative_residue hm hp c
  obtain ⟨k,hk,hb⟩ := safe_jump (show 10*M%11 ≠ 0 by omega) (c+10*z)
  refine ⟨z+M*k,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left M (show k≤4 by omega)
    omega
  · rw [show c+10*(z+M*k)=(10*z+c)+M*(10*k) by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  rwa [show c+10*(z+M*k)=(c+10*z)+10*M*k by ring]


theorem safe_pay (h : Word c u) (hl : ∀ r ∈ u, smallThree r)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : keptLarge M t)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance u ≤ z := by
  have h₁ := Nat.dvd_sub (hr.2.trans hz) he
  rw [Nat.add_sub_cancel_left] at h₁
  have h₂ := hq.dvd_of_dvd_mul_left h₁
  have h₃ := Nat.dvd_sub hd (ht.2.trans hz)
  rw [show c+10*distance u-10-(c+10*z)=10*(distance u-z-1) by omega] at h₃
  have h₄ := hp.dvd_of_dvd_mul_left h₃
  have hv := h.three_bound hl
  by_contra! hn
  have hw : z=0 ∨ 13 ≤ z := by
    by_cases h0 : z=0
    · exact .inl h0
    exact .inr (hr.1.trans (Nat.le_of_dvd (by omega) h₂))
  have hu : z+1=distance u ∨ 13 ≤ distance u-z-1 := by
    by_cases h0 : z+1=distance u
    · exact .inl h0
    exact .inr (ht.1.trans (Nat.le_of_dvd (by omega) h₄))
  have := h.not_one
  exact hb (h.three_blocked hl (by omega) (by omega))

end ZeroSpacing.Word

