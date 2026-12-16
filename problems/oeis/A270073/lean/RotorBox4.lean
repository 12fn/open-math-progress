import RotorCode4
namespace FourSquareRefinement.Rotor
open Quaternion
variable {p n m : ℕ}

def R (n : ℕ) := n.sqrt.sqrt
abbrev Cube (r : ℕ) := Fin 4 → Fin (r+1)
def point {r : ℕ} (f : Cube r) : ℍ[ℤ] := ⟨(f 0).val,(f 1).val,(f 2).val,(f 3).val⟩

lemma above (n : ℕ) : n<(R n+1)^4 := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul]
  have hh : n.sqrt<(R n+1)^2 := Nat.lt_succ_sqrt' n.sqrt
  exact (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left hh 2)

lemma below (n : ℕ) : R n^4≤n := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul]
  exact (Nat.pow_le_pow_left (by simpa [R,sq] using Nat.sqrt_le n.sqrt :
    R n^2≤n.sqrt) 2).trans (by simpa [sq] using Nat.sqrt_le n)

lemma point_inj {r : ℕ} : Function.Injective (point (r:=r)) := by
  intro f g h
  have hh (i : Fin 4) : coord (point f) i=coord (point g) i := congrArg (fun a => coord a i) h
  funext i
  apply Fin.ext
  have := hh i
  fin_cases i <;> simp [point,coord] at this <;> exact this

lemma point_sq {r : ℕ} (i j : Fin (r+1)) :
    ((i.val:ℤ)-j.val)^2 ≤ (r:ℤ)^2 := by
  have hu : -(r:ℤ)≤(i.val:ℤ)-j.val := by omega
  have hv : (i.val:ℤ)-j.val≤r := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

lemma point_dist {r : ℕ} (f g : Cube r) :
    normSq (point f-point g) ≤ 4*(r:ℤ)^2 := by
  rw [normSq_def',re_sub,imI_sub,imJ_sub,imK_sub]
  change ((↑(f 0).val:ℤ)-↑(g 0).val)^2+((↑(f 1).val:ℤ)-↑(g 1).val)^2+
    ((↑(f 2).val:ℤ)-↑(g 2).val)^2+((↑(f 3).val:ℤ)-↑(g 3).val)^2 ≤ _
  linarith only [point_sq (f 0) (g 0),point_sq (f 1) (g 1),point_sq (f 2) (g 2),
    point_sq (f 3) (g 3)]


end FourSquareRefinement.Rotor
