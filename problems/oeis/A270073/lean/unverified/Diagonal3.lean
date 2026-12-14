import RationalRoots
namespace FourSquareRefinement.Blade
variable {D k n : ℕ}

lemma RNorm.localDiag {p : ℕ} (hk : 0<k) (hs : Squarefree (k*D)) (hp : p ∣ k*D)
    (hl : ¬IsSquare ((k:ℕ):ZMod p)) : ¬RNorm D k := by
  intro h
  apply hl
  simpa using (h.diagonal hk hs).map (ZMod.castHom hp (ZMod p))

lemma RNorm.ramified {p : ℕ} (hk : 0<k) (hp : Squarefree p) (hd : D=p*k)
    (hl : ¬IsSquare ((k:ℕ):ZMod p)) : ¬RNorm D k := by
  intro h
  have h₁ : RNorm (-(k:ℚ)) (-(k:ℚ)) := ⟨0,1,by ring⟩
  have h₂ := h₁.mul (h.swap (by positivity))
  rw [hd,Nat.cast_mul,neg_mul_neg,show (k:ℚ)*(p*k)=(k:ℚ)^2*p by ring] at h₂
  have h₃ : RNorm (-(k:ℚ)) (k^2) := ⟨k,0,by ring⟩
  apply hl
  simpa using RNorm.roots (d:=-(k:ℤ)) hp (by simpa using (h₃.cancel (by positivity)).mp h₂)

def simpleD (D : ℕ) := D=3 ∨ D=11 ∨ D=35 ∨ D=51 ∨ D=67 ∨
  D=115 ∨ D=163 ∨ D=187 ∨ D=235 ∨ D=427

def excluded (D k : ℕ) := (D=35 ∧ (k=3 ∨ k=7)) ∨ (D=51 ∧ (k=17 ∨ k=5)) ∨
  (D=115 ∧ (k=23 ∨ k=7)) ∨ (D=187 ∧ (k=17 ∨ k=7)) ∨
  (D=235 ∧ (k=47 ∨ k=13)) ∨ (D=427 ∧ (k=61 ∨ k=17))
instance (D k : ℕ) : Decidable (excluded D k) := by unfold excluded; infer_instance

lemma excludedBad (h : excluded D k) : ¬RNorm D k := by
  rcases h with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩
  · apply RNorm.localDiag (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=3) <;> decide +kernel
  · apply RNorm.localDiag (p:=3) <;> decide +kernel
  · apply RNorm.ramified (p:=5) <;> decide +kernel
  · apply RNorm.localDiag (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=11) <;> decide +kernel
  · apply RNorm.localDiag (p:=11) <;> decide +kernel
  · apply RNorm.ramified (p:=5) <;> decide +kernel
  · apply RNorm.localDiag (p:=5) <;> decide +kernel
  · apply RNorm.ramified (p:=7) <;> decide +kernel
  · apply RNorm.localDiag (p:=7) <;> decide +kernel

end FourSquareRefinement.Blade
