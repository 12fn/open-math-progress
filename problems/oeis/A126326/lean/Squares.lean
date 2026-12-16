import Mathlib

namespace A126326Squares

abbrev State (R : Type*) := R × R × R

def step {R : Type*} [Ring R] (v : State R) : State R :=
  (v.2.1, v.2.2, 219*v.2.2 - 651*v.2.1 + v.1)

def castState (p : ℕ) (v : State ℤ) : State (ZMod p) := (v.1, v.2.1, v.2.2)

theorem cast_step (p : ℕ) : Function.Semiconj (castState p) step step := by
  intro v
  simp [castState, step]

def value (v : State ℤ) (k : ℕ) : ℤ := (step^[k] v).1

def squareResidue (p : ℕ) (z : ZMod p) : Prop :=
  ∃ x ∈ Finset.range p, (x*x) % p = z.val

instance (p : ℕ) (z : ZMod p) : Decidable (squareResidue p z) := by
  unfold squareResidue
  infer_instance

theorem squareResidue_of_square (p : ℕ) [NeZero p] (z : ZMod p) (hz : IsSquare z) :
    squareResidue p z := by
  rcases hz with ⟨y,rfl⟩
  exact ⟨y.val,Finset.mem_range.mpr (ZMod.val_lt y),(ZMod.val_mul y y).symm⟩

theorem square_constraint (p t : ℕ) [NeZero p] (v : State ℤ)
    (hperiod : step^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsSquare (value v k)) :
    squareResidue p ((step^[k % t] (castState p v)).1) := by
  have hp : Function.IsPeriodicPt step t (castState p v) := hperiod
  rw [hp.iterate_mod_apply k]
  have hc := (cast_step p).iterate_right k v
  have he := congrArg (fun z : State (ZMod p) => z.1) hc
  change (value v k : ZMod p) = (step^[k] (castState p v)).1 at he
  rw [← he]
  apply squareResidue_of_square
  rcases hs with ⟨u,hu⟩
  refine ⟨(u : ZMod p), ?_⟩
  simpa only [Int.cast_mul] using congrArg (fun x : ℤ => (x : ZMod p)) hu


def lifts (old factor : ℕ) (A : List ℕ) : List ℕ :=
  (List.range factor).flatMap fun q => A.map fun a => old*q+a

theorem mem_lifts (old factor k : ℕ) (ho : 0 < old) (hf : 0 < factor)
    (A : List ℕ) (hA : k % old ∈ A) : k % (old*factor) ∈ lifts old factor A := by
  have hm : k % (old*factor) < old*factor := Nat.mod_lt k (Nat.mul_pos ho hf)
  have hq : k % (old*factor) / old < factor := (Nat.div_lt_iff_lt_mul ho).mpr (by simpa [Nat.mul_comm] using hm)
  apply List.mem_flatMap.mpr
  refine ⟨k % (old*factor) / old, List.mem_range.mpr hq, ?_⟩
  apply List.mem_map.mpr
  refine ⟨k % old, hA, ?_⟩
  have he := Nat.mod_add_div (k % (old*factor)) old
  rw [Nat.mod_mod_of_dvd k (dvd_mul_right old factor)] at he
  omega

theorem sieve_step (p t old factor : ℕ) [NeZero p] (v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : step^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      squareResidue p ((step^[j % t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsSquare (value v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B := by
  have hp := square_constraint p t v hperiod k hs
  have hh := hcheck (k % (old*factor)) (mem_lifts old factor k ho hf A hA)
  rw [Nat.mod_mod_of_dvd k ht] at hh
  exact hh hp

end A126326Squares
