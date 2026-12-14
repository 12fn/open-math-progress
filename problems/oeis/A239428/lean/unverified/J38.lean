import J37
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

variable {f g : ZMod P → ℂ} {t : ZMod P}

def Realized (k : ℕ) (t : ZMod P) := ∃ x : ℕ, Pack k x ∧ x ≤ k*P ∧ (x:ZMod P) = t
def Carried (k : ℕ) (f : ZMod P → ℂ) := ∀ t, evalAt f t ≠ 0 → Realized k t
def Cost (k : ℕ) (f : ZMod P → ℂ) := ∀ ⦃r : ℕ⦄ ⦃g : ZMod P → ℂ⦄,
  Carried r g → Carried (r+k) (g*f)

def shiftBy (t z : ZMod P) := stdAddChar (z*t)

omit [NeZero P] in
theorem Realized.add {u : ZMod P} (ht : Realized k t) (hu : Realized r u) : Realized (k+r) (t+u) := by
  obtain ⟨x,hx,hx',rfl⟩ := ht
  obtain ⟨y,hy,hy',rfl⟩ := hu
  exact ⟨x+y,hx.join hy,by rw [add_mul];omega,Nat.cast_add ..⟩

theorem Carried.start (P : ℕ) [NeZero P] : Carried 0 (1 : ZMod P → ℂ) := by
  intro t ht
  have hh : t=0 := by
    by_contra h
    apply ht
    have he (z : ZMod P) : z*(-t) = -t*z := mul_comm ..
    simp only [evalAt,Pi.one_apply,one_mul,he,Spectrum.orth,neg_eq_zero,if_neg h]
  exact ⟨0,empty_pack _,by simp,by simp [hh]⟩

theorem Cost.finish (hf : Cost k f) : Carried k f := by
  simpa using hf (Carried.start P)

theorem eval_shift (g : ZMod P → ℂ) (w t : ZMod P) :
    evalAt (g * shiftBy w) t = evalAt g (t-w) := by
  apply sum_congr rfl
  intro z hz
  rw [Pi.mul_apply,shiftBy,mul_assoc,← map_add_eq_mul,← mul_add,neg_sub,sub_eq_add_neg]

theorem Realized.shift (ht : Realized k t) : Cost k (shiftBy t) := by
  intro r g h u hu
  rw [eval_shift] at hu
  simpa using (h _ hu).add ht

theorem cost_one (P : ℕ) [NeZero P] (k : ℕ) : Cost k (1 : ZMod P → ℂ) := by
  have h : Realized k (0:ZMod P) := ⟨0,empty_pack _,Nat.zero_le _,Nat.cast_zero⟩
  have he : shiftBy (0:ZMod P) = 1 := by ext;simp [shiftBy]
  rw [← he]
  exact h.shift

end
end A239428.Cyclic
