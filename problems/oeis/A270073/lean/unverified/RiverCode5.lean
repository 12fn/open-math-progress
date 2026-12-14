import RiverBound5
namespace FourSquareRefinement.River
open Spin Sector
variable {n : ℕ} {x y a b c d D : ℤ} {f : Spin}

open Finset
variable {s t : State}
def label (s : State) : Bool × ℤ × ℤ :=
  if |s.A|≤|s.C| then (true,s.A,s.B) else (false,s.C,s.B)

lemma label_inj (h : ¬IsSquare D) (hs : disc s=D) (ht : disc t=D)
    (he : label s=label t) : s=t := by
  have h₁ : s.A≠0 := by
    intro hz
    exact h ⟨s.B,by rw [← hs,disc,hz];ring⟩
  have h₂ : s.C≠0 := by
    intro hz
    exact h ⟨s.B,by rw [← hs,disc,hz];ring⟩
  obtain ⟨a,b,c⟩ := s
  obtain ⟨r,u,v⟩ := t
  simp only [label,disc,State.mk.injEq] at h₁ h₂ hs ht he ⊢
  split_ifs at he <;> simp only [Prod.mk.injEq,true_and,reduceCtorEq,false_and] at he
  · obtain ⟨rfl,rfl⟩ := he
    exact ⟨rfl,rfl,mul_left_cancel₀ h₁ (by linarith)⟩
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨mul_right_cancel₀ h₂ (by linarith),rfl,rfl⟩

noncomputable def interval (n : ℕ) := Icc (-(n.sqrt:ℤ)) (n.sqrt:ℤ)
noncomputable def labels (n : ℕ) := (univ : Finset Bool) ×ˢ interval n ×ˢ interval n

lemma interval_mem (h : a^2≤(n:ℤ)) : a∈interval n := by
  have ht : a.natAbs^2≤n := by exact_mod_cast (show (a.natAbs:ℤ)^2≤n by simpa)
  have hu := Nat.le_sqrt'.mpr ht
  rw [interval,mem_Icc,← abs_le]
  exact_mod_cast (show |a|≤(n.sqrt:ℤ) by rw [← Int.natCast_natAbs];omega)

lemma label_mem (h : s.B^2≤(n:ℤ) ∧ |s.A*s.C|≤(n:ℤ)) : label s∈labels n := by
  rw [abs_mul] at h
  unfold label
  split
  next hh =>
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨interval_mem
      (by rw [← sq_abs,sq];exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans h.2),
      interval_mem h.1⟩⟩
  next hh =>
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨interval_mem
      (by rw [← sq_abs,sq];exact (mul_le_mul_of_nonneg_right (le_of_not_ge hh) (abs_nonneg _)).trans h.2),
      interval_mem h.1⟩⟩

end FourSquareRefinement.River
