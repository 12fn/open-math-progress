import TailCount
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}
open Arc (trace segment cut)
open Mesh (har har_pow har_mono meet)
variable {E C J : ℕ}
open OMA.S_oeis_a262954 (a)

def smallShell (b : ℕ) := {n ∈ range (2^b) |
  bits n = b ∧ FourthFree (8*n+1) ∧ OMA.S_oeis_a262954.a n≤1}

def outerRate (b : ℕ) := 1+tailRate b (Nat.log 2 b+1)

theorem outer_mono (h : b≤B) : outerRate b ≤ outerRate B := by
  have h₁ := Nat.log_mono_right (b:=2) h
  unfold outerRate tailRate spend costU invU
  gcongr <;> omega

theorem smallShell_mem : n ∈ smallShell b ↔
    bits n=b ∧ FourthFree (8*n+1) ∧ OMA.S_oeis_a262954.a n≤1 := by
  rw [smallShell,mem_filter,mem_range,and_iff_right_of_imp]
  rintro ⟨rfl,_⟩
  have := Majority.precision n
  omega

theorem in_union (g : LargeAt n w) (hw : rankBits n = w) (hb : b=bits n) :
    smallShell b ⊆ flaggedAll b w ∪ strong b w := by
  intro m hm
  obtain ⟨h₁,h₂,h₃⟩ := smallShell_mem.mp hm
  have he := h₁.trans hb
  have gh : LargeAt m w := ⟨g.wide,he.symm ▸ g.low,he.symm ▸ g.high⟩
  have wh : rankBits m=w := by rw [rankBits,he,← rankBits,hw]
  have hs : shallow m (2*spanT m) := fun p hp _ => h₂ p hp.one_lt
  have hf : ¬GoalAt m := by
    intro h
    have := gh.big
    have ht := h.2 (by have := h.1 (by omega);omega)
    simp [exceptions] at ht
    omega
  rw [← h₁,mem_union]
  apply (force_or_flag gh wh hf hs).imp_right
  intro ht
  exact mem_filter.mpr ⟨mem_range.mpr (by have := Majority.precision m;omega),ht⟩

theorem shell_bound (hb : 2^63≤b) : horiz b*(smallShell b).card ≤ 2^b*outerRate b := by
  rcases (smallShell b).eq_empty_or_nonempty with he|⟨n,hn⟩
  · rw [he,card_empty,mul_zero];exact Nat.zero_le _
  obtain ⟨rfl,_,_⟩ := smallShell_mem.mp hn
  have hr : 64≤rankBits n := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hb)
  have g := make_large hr
  apply (Nat.mul_le_mul_left _ ((card_le_card (in_union g rfl rfl)).trans (card_union_le ..))).trans
  rw [mul_add,outerRate,mul_add (2^bits n),mul_one]
  apply Nat.add_le_add _ (strong_bound g)
  apply (Nat.mul_le_mul_left _ (all_bound hr g.linear g.high)).trans
  rw [horiz,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end
end A262954.Window
