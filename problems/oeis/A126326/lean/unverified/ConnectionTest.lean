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
namespace A126326Squares

def baseStep (v : State ℤ) : State ℤ := (v.2.1, v.2.2, 2*v.2.2+4*v.2.1-2*v.1)
def scale (a : ℤ) (v : State ℤ) : State ℤ := (a*v.1,a*v.2.1,a*v.2.2)
def blockStep (v : State ℤ) : State ℤ :=
  (-11*v.1+18*v.2.1+18*v.2.2,-36*v.1+61*v.2.1+54*v.2.2,
   -108*v.1+180*v.2.1+169*v.2.2)

theorem base_six (v : State ℤ) : baseStep^[6] v = scale 4 (blockStep v) := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply, baseStep, scale, blockStep]
  ring_nf
  simp

theorem block_scale (a : ℤ) (v : State ℤ) : blockStep (scale a v) = scale a (blockStep v) := by
  rcases v with ⟨x,y,z⟩
  simp only [blockStep, scale, Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem scale_scale (a b : ℤ) (v : State ℤ) : scale a (scale b v) = scale (a*b) v := by
  rcases v with ⟨x,y,z⟩
  simp [scale, mul_assoc]

theorem base_blocks (k : ℕ) (v : State ℤ) :
    baseStep^[6*k] v = scale (4^k) (blockStep^[k] v) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [show 6*(k+1)=6+6*k by omega, Function.iterate_add_apply, ih, base_six,
      block_scale, scale_scale, Function.iterate_succ_apply', pow_succ']

def observe (v : State ℤ) : State ℤ := (v.1,(blockStep v).1,(blockStep (blockStep v)).1)

theorem observe_step : Function.Semiconj observe blockStep step := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe, blockStep, step, Prod.mk.injEq]
  ring_nf
  simp

theorem first_blocks (k : ℕ) (v : State ℤ) :
    (baseStep^[6*k] v).1 = 4^k * value (observe v) k := by
  rw [base_blocks]
  have h := congrArg (fun v : State ℤ => v.1) (observe_step.iterate_right k v)
  change (blockStep^[k] v).1 = value (observe v) k at h
  exact congrArg (fun x => 4^k*x) h

theorem nonsquare_scaled (k : ℕ) (z : ℤ) (hz : ¬ IsSquare z) : ¬ IsSquare (4^k*z) := by
  intro h
  apply hz
  apply Rat.isSquare_intCast_iff.mp
  have hq : IsSquare ((4:ℚ)^k*(z:ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using Rat.isSquare_intCast_iff.mpr h
  have h4 : IsSquare ((4:ℚ)^k) := by
    refine ⟨(2:ℚ)^k,?_⟩
    rw [← mul_pow]
    norm_num
  have hd := hq.div h4
  simpa using hd

def tail (n : ℕ) : ℤ :=
  (baseStep^[n/2] (if n % 2 = 0 then (752,1968,6594) else (1618,5090,15620))).1

def tailSeed (r : ℕ) : State ℤ :=
  baseStep^[r/2] (if r % 2 = 0 then (752,1968,6594) else (1618,5090,15620))

theorem tail_blocks (r k : ℕ) : tail (r+12*k) = 4^k * value (observe (tailSeed r)) k := by
  unfold tail
  have hm : (r+12*k)%2 = r%2 := by omega
  have hd : (r+12*k)/2 = 6*k+r/2 := by omega
  rw [hm, hd, Function.iterate_add_apply, first_blocks]
  rfl

end A126326Squares
