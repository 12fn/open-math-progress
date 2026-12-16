import J30
namespace A239428.Cyclic
open OMA.S_oeis_a239428 Finset ZMod AddChar
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset (ZMod P)} {L T : Finset ℕ} {a b m n k r d : ℕ}

abbrev Cell := Fin 129 × Fin 129

def digit (x : ℝ) : Fin 129 :=
  ⟨min 128 ⌊64*(x+1)⌋₊,by omega⟩

theorem digit_close {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : digit x = digit y) :
    |x-y| < 1/64 := by
  have ht (t : ℝ) (ht : |t| ≤ 1) :
      ((digit t).val:ℝ) ≤ 64*(t+1) ∧ 64*(t+1) < ((digit t).val:ℝ)+1 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    have ha : ⌊64*(t+1)⌋₊ ≤ 128 :=
      Nat.floor_le_of_le (by norm_num;linarith)
    simp only [digit,min_eq_right ha]
    exact ⟨Nat.floor_le (by linarith),Nat.lt_floor_add_one _⟩
  have h₁ := ht x hx
  rw [he] at h₁
  have h₂ := ht y hy
  rw [abs_lt]
  constructor <;> linarith

def tile (z : ℂ) : Option Cell :=
  if ‖z-1‖ < 1/32 then none else some (digit z.re,digit z.im)

theorem tile_close {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (he : tile z = tile w) :
    dist z w < 1/16 := by
  unfold tile at he
  split_ifs at he with h k
  · have ht := dist_triangle_right z w 1
    simp only [dist_eq_norm] at ht ⊢
    linarith
  · obtain ⟨he₁,he₂⟩ := Prod.mk.inj (Option.some.inj he)
    have ht := digit_close ((Complex.abs_re_le_norm _).trans_eq hz)
      ((Complex.abs_re_le_norm _).trans_eq hw) he₁
    have hs := digit_close ((Complex.abs_im_le_norm _).trans_eq hz)
      ((Complex.abs_im_le_norm _).trans_eq hw) he₂
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    linarith

end
end A239428.Cyclic
