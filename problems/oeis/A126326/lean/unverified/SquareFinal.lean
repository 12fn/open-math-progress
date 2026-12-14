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
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def seed0 : State ℤ := (752, 145844, 31452032)
theorem nonsquare0 (k : ℕ) : ¬ IsSquare (value seed0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 3 1 1 1 seed0 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed1 : State ℤ := (1618, 354982, 76680442)
theorem nonsquare1 (k : ℕ) : ¬ IsSquare (value seed1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 16 4 1 4 seed1 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed2 : State ℤ := (1968, 449052, 97061928)
theorem nonsquare2 (k : ℕ) : ¬ IsSquare (value seed2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 9 1 1 1 seed2 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed3 : State ℤ := (5090, 1095722, 236646434)
theorem nonsquare3 (k : ℕ) : ¬ IsSquare (value seed3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 2 ∈ ([] : List ℕ) :=
    sieve_step 16 2 1 2 seed3 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed4 : State ℤ := (6594, 1387410, 299550498)
theorem nonsquare4 (k : ℕ) : ¬ IsSquare (value seed4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 16 1 1 1 seed4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed5 : State ℤ := (15620, 3381236, 730320788)
theorem nonsquare5 (k : ℕ) : ¬ IsSquare (value seed5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 3 1 1 1 seed5 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed6 : State ℤ := (19556, 4279340, 924444644)
theorem nonsquare6 (k : ℕ) : ¬ IsSquare (value seed6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 3 1 1 1 seed6 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed7 : State ℤ := (48364, 10435396, 2253866428)
theorem nonsquare7 (k : ℕ) : ¬ IsSquare (value seed7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 20 ∈ ([0,2,3,5,9,11,15,16,17,18,19] : List ℕ) :=
    sieve_step 41 20 1 20 seed7 [0] [0,2,3,5,9,11,15,16,17,18,19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 20 ∈ ([2,5,11,15,17] : List ℕ) :=
    sieve_step 251 20 20 1 seed7 [0,2,3,5,9,11,15,16,17,18,19] [2,5,11,15,17]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 60 ∈ ([15,17,25,31,35,42,45] : List ℕ) :=
    sieve_step 1061 60 20 3 seed7 [2,5,11,15,17] [15,17,25,31,35,42,45]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 240 ∈ ([15,17,25,31,35,42,75,91,95,135,165,197,211,215,222] : List ℕ) :=
    sieve_step 17 48 60 4 seed7 [15,17,25,31,35,42,45] [15,17,25,31,35,42,75,91,95,135,165,197,211,215,222]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 480 ∈ ([17,25,165,197,257,265,405,437] : List ℕ) :=
    sieve_step 256 32 240 2 seed7 [15,17,25,31,35,42,75,91,95,135,165,197,211,215,222] [17,25,165,197,257,265,405,437]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 480 ∈ ([257] : List ℕ) :=
    sieve_step 31 160 480 1 seed7 [17,25,165,197,257,265,405,437] [257]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 5280 ∈ ([257,737,1697,2657,3617,4577,5057] : List ℕ) :=
    sieve_step 331 165 480 11 seed7 [257] [257,737,1697,2657,3617,4577,5057]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 5280 ∈ ([257,1697,3617] : List ℕ) :=
    sieve_step 109 220 5280 1 seed7 [257,737,1697,2657,3617,4577,5057] [257,1697,3617]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  have h9 : k % 89760 ∈ ([1697,3617,5537,6977,10817,12257,17537,28097,30017,35297,37217,42497,47777,53057,54497,58337,59777,61697,66977,68897,72257,77537,82817,86177] : List ℕ) :=
    sieve_step 137 34 5280 17 seed7 [257,1697,3617] [1697,3617,5537,6977,10817,12257,17537,28097,30017,35297,37217,42497,47777,53057,54497,58337,59777,61697,66977,68897,72257,77537,82817,86177]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h8
  have h10 : k % 89760 ∈ ([1697,42497,66977] : List ℕ) :=
    sieve_step 12241 408 89760 1 seed7 [1697,3617,5537,6977,10817,12257,17537,28097,30017,35297,37217,42497,47777,53057,54497,58337,59777,61697,66977,68897,72257,77537,82817,86177] [1697,42497,66977]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h9
  have h11 : k % 89760 ∈ ([] : List ℕ) :=
    sieve_step 373 561 89760 1 seed7 [1697,42497,66977] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h10
  simpa only [List.not_mem_nil] using h11

def seed8 : State ℤ := (61552, 13210216, 2852967424)
theorem nonsquare8 (k : ℕ) : ¬ IsSquare (value seed8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 20 ∈ ([1,4,9,10,12,19] : List ℕ) :=
    sieve_step 41 20 1 20 seed8 [0] [1,4,9,10,12,19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 20 ∈ ([1,4,9,10,19] : List ℕ) :=
    sieve_step 251 20 20 1 seed8 [1,4,9,10,12,19] [1,4,9,10,19]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 160 ∈ ([4,10,84,130] : List ℕ) :=
    sieve_step 256 32 20 8 seed8 [1,4,9,10,19] [4,10,84,130]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  have h4 : k % 480 ∈ ([4,84,170,244,324] : List ℕ) :=
    sieve_step 17 48 160 3 seed8 [4,10,84,130] [4,84,170,244,324]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h3
  have h5 : k % 1440 ∈ ([4,244,484,724,964,1204] : List ℕ) :=
    sieve_step 19 45 480 3 seed8 [4,84,170,244,324] [4,244,484,724,964,1204]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h4
  have h6 : k % 15840 ∈ ([1444,1924,2164,2404,4084,4564,4804,5044,6724,7204,7444,7684,9364,9844,10084,10324,12004,12484,12724,12964,14644,15124,15364,15604] : List ℕ) :=
    sieve_step 397 66 1440 11 seed8 [4,244,484,724,964,1204] [1444,1924,2164,2404,4084,4564,4804,5044,6724,7204,7444,7684,9364,9844,10084,10324,12004,12484,12724,12964,14644,15124,15364,15604]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h5
  have h7 : k % 15840 ∈ ([1444,2404,4084,5044,6724,7684,9364,10324,12004,12964,14644,15604] : List ℕ) :=
    sieve_step 89 220 15840 1 seed8 [1444,1924,2164,2404,4084,4564,4804,5044,6724,7204,7444,7684,9364,9844,10084,10324,12004,12484,12724,12964,14644,15124,15364,15604] [1444,2404,4084,5044,6724,7684,9364,10324,12004,12964,14644,15604]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h6
  have h8 : k % 15840 ∈ ([] : List ℕ) :=
    sieve_step 109 220 15840 1 seed8 [1444,2404,4084,5044,6724,7684,9364,10324,12004,12964,14644,15604] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h7
  simpa only [List.not_mem_nil] using h8

def seed9 : State ℤ := (149028, 32204292, 6955723140)
theorem nonsquare9 (k : ℕ) : ¬ IsSquare (value seed9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 9 1 1 1 seed9 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed10 : State ℤ := (188140, 40762972, 8804612428)
theorem nonsquare10 (k : ℕ) : ¬ IsSquare (value seed10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 16 1 1 1 seed10 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

def seed11 : State ℤ := (460272, 99387696, 21466270416)
theorem nonsquare11 (k : ℕ) : ¬ IsSquare (value seed11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 1 ∈ ([] : List ℕ) :=
    sieve_step 9 1 1 1 seed11 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simpa only [List.not_mem_nil] using h1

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

namespace A126326Squares

theorem tail_shift (n j : ℕ) : tail (n+2*j) =
    (baseStep^[j] (baseStep^[n/2]
      (if n%2=0 then (752,1968,6594) else (1618,5090,15620)))).1 := by
  unfold tail
  rw [show (n+2*j)%2=n%2 by omega, show (n+2*j)/2=j+n/2 by omega,
    Function.iterate_add_apply]

theorem tail_recurrence (n : ℕ) :
    tail (n+6) = 2*tail (n+4)+4*tail (n+2)-2*tail n := by
  have h2 := tail_shift n 1
  have h4 := tail_shift n 2
  have h6 := tail_shift n 3
  simp only [mul_one, Nat.reduceMul] at h2 h4 h6
  rw [h2,h4,h6]
  simp [Function.iterate_succ_apply, baseStep, tail]

end A126326Squares

namespace A126326Squares

theorem nonsquare_tail_residue (r : Fin 12) (k : ℕ) : ¬ IsSquare (tail (r.val+12*k)) := by
  fin_cases r <;> rw [tail_blocks] <;> apply nonsquare_scaled
  · change ¬ IsSquare (value seed0 k)
    exact nonsquare0 k
  · change ¬ IsSquare (value seed1 k)
    exact nonsquare1 k
  · change ¬ IsSquare (value seed2 k)
    exact nonsquare2 k
  · change ¬ IsSquare (value seed3 k)
    exact nonsquare3 k
  · change ¬ IsSquare (value seed4 k)
    exact nonsquare4 k
  · change ¬ IsSquare (value seed5 k)
    exact nonsquare5 k
  · change ¬ IsSquare (value seed6 k)
    exact nonsquare6 k
  · change ¬ IsSquare (value seed7 k)
    exact nonsquare7 k
  · change ¬ IsSquare (value seed8 k)
    exact nonsquare8 k
  · change ¬ IsSquare (value seed9 k)
    exact nonsquare9 k
  · change ¬ IsSquare (value seed10 k)
    exact nonsquare10 k
  · change ¬ IsSquare (value seed11 k)
    exact nonsquare11 k

theorem nonsquare_tail (n : ℕ) : ¬ IsSquare (tail n) := by
  have h := nonsquare_tail_residue ⟨n%12,Nat.mod_lt n (by decide)⟩ (n/12)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_even_power (n k : ℕ) (x : ℤ) : tail n ≠ x^(2*k) := by
  intro he
  apply nonsquare_tail n
  rw [he]
  apply Even.isSquare_pow
  exact ⟨k,by omega⟩

end A126326Squares

#print axioms A126326Squares.nonsquare_tail
#print axioms A126326Squares.tail_recurrence
#print axioms A126326Squares.tail_ne_even_power
