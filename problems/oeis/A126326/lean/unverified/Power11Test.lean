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
namespace A126326Powers
open A126326Squares (State castState lifts mem_lifts)

def step {R : Type*} [Ring R] (c v : State R) : State R :=
  (v.2.1,v.2.2,c.2.2*v.2.2+c.2.1*v.2.1+c.1*v.1)

theorem cast_step (p : ℕ) (c : State ℤ) :
    Function.Semiconj (castState p) (step c) (step (castState p c)) := by
  intro v
  simp [castState,step]

def value (c v : State ℤ) (k : ℕ) : ℤ := ((step c)^[k] v).1

def IsPower (q : ℕ) (z : ℤ) : Prop := ∃ x : ℤ, z=x^q

def powerResidue (q p : ℕ) (z : ZMod p) : Prop :=
  ∃ x ∈ Finset.range p, (x : ZMod p)^q=z

instance (q p : ℕ) (z : ZMod p) : Decidable (powerResidue q p z) := by
  unfold powerResidue
  infer_instance

theorem power_constraint (q p t : ℕ) [NeZero p] (c v : State ℤ)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (k : ℕ) (hs : IsPower q (value c v k)) :
    powerResidue q p (((step (castState p c))^[k%t] (castState p v)).1) := by
  have hp : Function.IsPeriodicPt (step (castState p c)) t (castState p v) := hperiod
  rw [hp.iterate_mod_apply k]
  have he := congrArg (fun z : State (ZMod p) => z.1) ((cast_step p c).iterate_right k v)
  change (value c v k : ZMod p) = ((step (castState p c))^[k] (castState p v)).1 at he
  rw [← he]
  rcases hs with ⟨x,hx⟩
  refine ⟨(x : ZMod p).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
  simp only [ZMod.natCast_zmod_val]
  rw [hx, Int.cast_pow]

theorem sieve_step (q p t old factor : ℕ) [NeZero p] (c v : State ℤ)
    (A B : List ℕ) (ht : t ∣ old*factor) (ho : 0 < old) (hf : 0 < factor)
    (hperiod : (step (castState p c))^[t] (castState p v) = castState p v)
    (hcheck : ∀ j ∈ lifts old factor A,
      powerResidue q p (((step (castState p c))^[j%t] (castState p v)).1) → j ∈ B)
    (k : ℕ) (hs : IsPower q (value c v k)) (hA : k % old ∈ A) : k % (old*factor) ∈ B := by
  have hp := power_constraint q p t c v hperiod k hs
  have hh := hcheck (k % (old*factor)) (mem_lifts old factor k ho hf A hA)
  rw [Nat.mod_mod_of_dvd k ht] at hh
  exact hh hp

theorem nonpower_scaled (q : ℕ) (hq : q ≠ 0) (b z : ℤ) (hb : b ≠ 0)
    (hz : ¬ IsPower q z) : ¬ IsPower q (b^q*z) := by
  rintro ⟨x,hx⟩
  have hd : b^q ∣ x^q := ⟨z,hx.symm⟩
  obtain ⟨y,hy⟩ := (Int.pow_dvd_pow_iff hq).mp hd
  apply hz
  refine ⟨y,?_⟩
  rw [hy,mul_pow] at hx
  exact mul_left_cancel₀ (pow_ne_zero q hb) hx

end A126326Powers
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
namespace A126326Powers
open A126326Squares (State scale scale_scale baseStep tail tailSeed)

def dStep (v : State ℤ) : State ℤ :=
  (-v.1+2*v.2.1+v.2.2,-2*v.1+3*v.2.1+4*v.2.2,-8*v.1+14*v.2.1+11*v.2.2)

def block5 (v : State ℤ) : State ℤ :=
  (-36337*v.1+60902*v.2.1+56065*v.2.2,-112130*v.1+187923*v.2.1+173032*v.2.2,
    -346064*v.1+579998*v.2.1+533987*v.2.2)

theorem base_three (v : State ℤ) : baseStep^[3] v = scale 2 (dStep v) := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,baseStep,scale,dStep]
  ring_nf
  simp

theorem d_scale (a : ℤ) (v : State ℤ) : dStep (scale a v) = scale a (dStep v) := by
  rcases v with ⟨x,y,z⟩
  simp only [dStep,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem blocks (f g : State ℤ → State ℤ) (s : ℕ) (c : ℤ)
    (hbase : ∀ v, f^[s] v = scale c (g v))
    (hscale : ∀ a v, g (scale a v) = scale a (g v)) (k : ℕ) (v : State ℤ) :
    f^[s*k] v = scale (c^k) (g^[k] v) := by
  induction k with
  | zero => simp [scale]
  | succ k ih =>
    rw [show s*(k+1)=s+s*k by ring,Function.iterate_add_apply,ih,hbase,hscale,
      scale_scale,Function.iterate_succ_apply',pow_succ']

theorem d_five (v : State ℤ) : dStep^[5] v = block5 v := by
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_succ_apply,dStep,block5]
  ring_nf
  simp

def observe (b : State ℤ → State ℤ) (v : State ℤ) : State ℤ := (v.1,(b v).1,(b (b v)).1)

theorem first_blocks (b : State ℤ → State ℤ) (c : State ℤ) (s : ℕ) (a : ℤ)
    (hbase : ∀ v, baseStep^[s] v = scale a (b v))
    (hscale : ∀ a v, b (scale a v) = scale a (b v))
    (hobs : Function.Semiconj (observe b) b (step c)) (k : ℕ) (v : State ℤ) :
    (baseStep^[s*k] v).1 = a^k*value c (observe b v) k := by
  rw [blocks baseStep b s a hbase hscale]
  have h := congrArg (fun v : State ℤ => v.1) (hobs.iterate_right k v)
  change (b^[k] v).1 = value c (observe b v) k at h
  exact congrArg (fun x => a^k*x) h

theorem pow_comm (q k : ℕ) : ((2:ℤ)^q)^k = ((2:ℤ)^k)^q := by
  rw [← pow_mul,← pow_mul,Nat.mul_comm]
end A126326Powers

namespace A126326Powers
open A126326Squares (State)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def coeff11 : State ℤ := (-1,2974816379293861,6907805548657)

def seed11_0 : State ℤ := (752, 4657238163175894, 32171295627232773786769754612)
theorem nonpower11_0 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_0 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([1,11] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_0 [0] [1,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 12 10 coeff11 seed11_0 [1,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_1 : State ℤ := (1618, 11354669850533810, 78435851401532433492519155758)
theorem nonpower11_1 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_1 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_1 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_2 : State ℤ := (1968, 14372843333180996, 99284806932776527740343000980)
theorem nonpower11_2 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_2 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_2 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_3 : State ℤ := (5090, 35041989510066594, 242063249588774508806401665962)
theorem nonpower11_3 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_3 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([10] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_3 [0] [10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_3 [10] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_4 : State ℤ := (6594, 44356465836418382, 306405840843240056379941175186)
theorem nonpower11_4 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_4 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_4 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_5 : State ℤ := (15620, 108144142012846968, 747038704297567620667028843108)
theorem nonpower11_5 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_5 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([6] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_5 [0] [6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_5 [6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_6 : State ℤ := (19556, 136889828679208960, 945608318163120676147714845068)
theorem nonpower11_6 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_6 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_6 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_7 : State ℤ := (48364, 333746902364892692, 2305458704147168409574626038548)
theorem nonpower11_7 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_7 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([4] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_7 [0] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_7 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_8 : State ℤ := (61552, 422459834037729456, 2918270385833648522334508388920)
theorem nonpower11_8 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_8 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([4] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_8 [0] [4]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_8 [4] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_9 : State ℤ := (149028, 1029986393761040068, 7114945726307058284204564117604)
theorem nonpower11_9 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_9 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([8,18,28] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_9 [0] [8,18,28]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_9 [8,18,28] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_10 : State ℤ := (188140, 1303766051119457988, 9006162362633299636499993807740)
theorem nonpower11_10 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_10 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([8,18,28] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_10 [0] [8,18,28]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_10 [8,18,28] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_11 : State ℤ := (460272, 3178672112955956968, 21957648860607654965373574703184)
theorem nonpower11_11 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_11 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([6] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_11 [0] [6]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_11 [6] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_12 : State ℤ := (583376, 4023591781031415880, 27794189632274952010042591481024)
theorem nonpower11_12 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_12 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_12 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_13 : State ℤ := (1419928, 9809795996226288824, 67764163218149206248416153799688)
theorem nonpower11_13 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_13 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([0,10,20] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_13 [0] [0,10,20]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_13 [0,10,20] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_14 : State ℤ := (1796208, 12417328098465204800, 85776487943415805521416141415168)
theorem nonpower11_14 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_14 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 1 60 coeff11 seed11_14 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_15 : State ℤ := (4382888, 30274307656754325384, 209129030426114915789917478176904)
theorem nonpower11_15 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_15 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8,11] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_15 [0] [8,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_15 [8,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_16 : State ℤ := (5549640, 38321491218817157144, 264717409690664819810002661138952)
theorem nonpower11_16 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_16 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_16 [0] [8]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_16 [8] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_17 : State ℤ := (13524944, 93430455072501892128, 645399416003611346642752422146192)
theorem nonpower11_17 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_17 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_17 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_18 : State ℤ := (17117360, 118265111269432301728, 816952391890442957685584704976528)
theorem nonpower11_18 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_18 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_18 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_19 : State ℤ := (41741584, 288338548779568508144, 1991786627275383943948342449400624)
theorem nonpower11_19 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_19 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_19 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_20 : State ℤ := (52840864, 364981531217202822432, 2521221446656713583568347771678528)
theorem nonpower11_20 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_20 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_20 [0] [8]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 12 10 coeff11 seed11_20 [8] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_21 : State ℤ := (128817168, 889850302535635934032, 6146912857712983442887859631032208)
theorem nonpower11_21 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_21 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([0] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_21 [0] [0]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_21 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_22 : State ℤ := (163051888, 1126380525074500537488, 7780817641493869358259029040985264)
theorem nonpower11_22 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_22 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([3] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_22 [0] [3]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_22 [3] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_23 : State ℤ := (397550784, 2746193890044542116384, 18970173392520279968283584215374528)
theorem nonpower11_23 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_23 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_23 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_24 : State ℤ := (503232512, 3476156952478947761248, 24012616285833707135420279758731584)
theorem nonpower11_24 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_24 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_24 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_25 : State ℤ := (1226887072, 8475111892672490952608, 58544424961341725820221922056076640)
theorem nonpower11_25 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_25 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_25 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_26 : State ℤ := (1552990848, 10727872942821492027584, 74106060244329464536739980138047168)
theorem nonpower11_26 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_26 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([0,1,3,10,11,13,20,21,23] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_26 [0] [0,1,3,10,11,13,20,21,23]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 30 4 coeff11 seed11_26 [0,1,3,10,11,13,20,21,23] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_27 : State ℤ := (3786342944, 26155298740451878502688, 180675717777338604627802461711586976)
theorem nonpower11_27 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_27 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([2] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_27 [0] [2]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_27 [2] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_28 : State ℤ := (4792807968, 33107612645409774025184, 228700950349006018898643021229050144)
theorem nonpower11_28 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_28 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_28 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_29 : State ℤ := (11685132608, 80718657271504636583040, 557588788615003552599925443216731456)
theorem nonpower11_29 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_29 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([0,7] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_29 [0] [0,7]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_29 [0,7] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_30 : State ℤ := (14791114304, 102174403157147620638208, 705800909103662481673405403492825792)
theorem nonpower11_30 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_30 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_30 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_31 : State ℤ := (36061862848, 249108285719471805271616, 1720791598416678072070616889167657536)
theorem nonpower11_31 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_31 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 1 60 coeff11 seed11_31 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_32 : State ℤ := (45647478784, 315323511010291353321984, 2178193499114690109867902931625757824)
theorem nonpower11_32 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_32 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_32 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_33 : State ℤ := (111291570240, 768780603044058399870016, 5310586915738693145285330627779066944)
theorem nonpower11_33 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_33 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_33 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_34 : State ℤ := (140873798848, 973129409358353641146432, 6722188733946018108632141434764718528)
theorem nonpower11_34 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_34 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_34 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_35 : State ℤ := (343460326656, 2372557034422994747660416, 16389162647914091473653277925795301120)
theorem nonpower11_35 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_35 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([10] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_35 [0] [10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 12 5 coeff11 seed11_35 [10] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_36 : State ℤ := (434755284224, 3003204056443577454304384, 20745549646143471693389083789046816768)
theorem nonpower11_36 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_36 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([8] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_36 [0] [8]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_36 [8] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_37 : State ℤ := (1059963208576, 7322019909583279484257664, 50579089761949599384306644584371554944)
theorem nonpower11_37 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_37 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_37 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_38 : State ℤ := (1341710806272, 9268278728299986766550528, 64023467229841635601570927453900992000)
theorem nonpower11_38 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_38 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_38 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_39 : State ℤ := (3271184583296, 22596706750770421159416960, 156093656284078178372655739616366180480)
theorem nonpower11_39 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_39 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_39 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_40 : State ℤ := (4140695151744, 28603114863657576068025728, 197584755576365121759433907194459814016)
theorem nonpower11_40 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_40 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 1 60 coeff11 seed11_40 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_41 : State ℤ := (10095301347584, 69736379071027970760543744, 481725346320126571335231501718627978496)
theorem nonpower11_41 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_41 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_41 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_42 : State ℤ := (12778722960128, 88272936527627944293644800, 609772280779809842538373356626429962496)
theorem nonpower11_42 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_42 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([3,7,11,15] : List ℕ) :=
    sieve_step 11 8192 16 1 16 coeff11 seed11_42 [0] [3,7,11,15]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 240 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 16 15 coeff11 seed11_42 [3,7,11,15] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_43 : State ℤ := (31155414611200, 215215545325971067190240000, 1486667138252666657392472672733977569024)
theorem nonpower11_43 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_43 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([7,17,27] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_43 [0] [7,17,27]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_43 [7,17,27] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_44 : State ℤ := (39436804914688, 272421775053286219326291456, 1881836649405396900911340487122897197056)
theorem nonpower11_44 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_44 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_44 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_45 : State ℤ := (96149665446144, 664183193434513175103821056, 4588048349217683243380559873109734691072)
theorem nonpower11_45 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_45 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_45 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_46 : State ℤ := (121707111366400, 840729066489769063691110656, 5807592910777302928457306586362594616064)
theorem nonpower11_46 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_46 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 16 1 16 coeff11 seed11_46 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_47 : State ℤ := (296730386641920, 2049755810030854677447514624, 14159314558805779973660547433718123701248)
theorem nonpower11_47 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_47 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_47 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_48 : State ℤ := (375603996471296, 2594599360137427116100097536, 17922987857616573775483228407963918095360)
theorem nonpower11_48 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_48 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_48 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_49 : State ℤ := (915748605846016, 6325813303147819920929833472, 43697488237976959606058389014407231028736)
theorem nonpower11_49 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_49 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 16 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 16 1 16 coeff11 seed11_49 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_50 : State ℤ := (1159162828578816, 8007271436127358048312054784, 55312674059531565462973002187132420260864)
theorem nonpower11_50 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_50 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_50 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_51 : State ℤ := (2826119427367424, 19522283459550032201442083328, 134856138012741672619997848017467487480320)
theorem nonpower11_51 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_51 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 8 1 8 coeff11 seed11_51 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_52 : State ℤ := (3577327420310016, 24711482179824886433642278400, 170702113727974820170964304833395323671040)
theorem nonpower11_52 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_52 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 8 1 8 coeff11 seed11_52 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_53 : State ℤ := (8721772504835072, 60248308511629634731708471296, 416183599859779623716908157225127651673088)
theorem nonpower11_53 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_53 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_53 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_54 : State ℤ := (11040098161992704, 76262851383884350828332580864, 526808947978842754642854161599392492194816)
theorem nonpower11_54 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_54 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_54 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_55 : State ℤ := (26916525507447808, 185934124255163758427325608960, 1284396775294572018701690928491310791209984)
theorem nonpower11_55 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_55 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 8 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 8 1 8 coeff11 seed11_55 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_56 : State ℤ := (34071180348067840, 235357088614813531294610165760, 1625801002750521659043619538158101438552064)
theorem nonpower11_56 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_56 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([7,17,27] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_56 [0] [7,17,27]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 120 ∈ ([] : List ℕ) :=
    sieve_step 11 89 40 30 4 coeff11 seed11_56 [7,17,27] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_57 : State ℤ := (83067902179501056, 573816915637745991378600936448, 3963815674002779187031018789848197214151680)
theorem nonpower11_57 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_57 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 4 1 4 coeff11 seed11_57 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_58 : State ℤ := (105148098503486464, 726342618405514693035266098176, 5017433569960464696316727113046982198541312)
theorem nonpower11_58 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_58 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 4 ∈ ([] : List ℕ) :=
    sieve_step 11 8192 4 1 4 coeff11 seed11_58 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_59 : State ℤ := (256358361379123200, 1770873711272887747003087366144, 12232851249464287201434984979211382289797120)
theorem nonpower11_59 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_59 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([3,10] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_59 [0] [3,10]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([3,27] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_59 [3,10] [3,27]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 720 ∈ ([] : List ℕ) :=
    sieve_step 11 199 720 60 12 coeff11 seed11_59 [3,27] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed11_60 : State ℤ := (324500722075258880, 2241587888502514809592307697664, 15484453254965330519522224055527585166901248)
theorem nonpower11_60 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_60 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([7,11] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_60 [0] [7,11]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_60 [7,11] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_61 : State ℤ := (791155280461355008, 5465146836586431942665927260160, 37752171644350547113590663260832931853780992)
theorem nonpower11_61 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_61 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([1] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_61 [0] [1]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([13,49] : List ℕ) :=
    sieve_step 11 331 30 12 5 coeff11 seed11_61 [1] [13,49]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  have h3 : k % 720 ∈ ([] : List ℕ) :=
    sieve_step 11 199 720 60 12 coeff11 seed11_61 [13,49] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h2
  simp only [List.not_mem_nil] at h3

def seed11_62 : State ℤ := (1001451477468327936, 6917832073397461328736459456512, 47787038784271476506224117486926896250863616)
theorem nonpower11_62 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_62 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_62 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_63 : State ℤ := (2441608202080200704, 16866154686988922890587002112000, 116508116938552684658859228858814998438447104)
theorem nonpower11_63 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_63 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_63 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

def seed11_64 : State ℤ := (3090609646230718464, 21349330463993952509771617507328, 147477023448483345697903676969870168772249600)
theorem nonpower11_64 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_64 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 30 ∈ ([2,12,22] : List ℕ) :=
    sieve_step 11 331 30 1 30 coeff11 seed11_64 [0] [2,12,22]
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  have h2 : k % 60 ∈ ([] : List ℕ) :=
    sieve_step 11 661 60 30 2 coeff11 seed11_64 [2,12,22] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h1
  simp only [List.not_mem_nil] at h2

def seed11_65 : State ℤ := (7535120803247575040, 52051149297777798057831538532352, 359559217955578983369211140802538959712423936)
theorem nonpower11_65 (k : ℕ) : ¬ IsPower 11 (value coeff11 seed11_65 k) := by
  intro hs
  have h0 : k % 1 ∈ ([0] : List ℕ) := by simp [Nat.mod_one]
  have h1 : k % 12 ∈ ([] : List ℕ) :=
    sieve_step 11 397 12 1 12 coeff11 seed11_65 [0] []
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) k hs h0
  simp only [List.not_mem_nil] at h1

end A126326Powers
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace A126326Powers
open A126326Squares (State scale baseStep tail tailSeed)
def block11 (v : State ℤ) : State ℤ := ((-366098251945)*v.1+(613569541220)*v.2.1+(564913435171)*v.2.2,(-1129826870342)*v.1+(1893555488739)*v.2.1+(1743396411562)*v.2.2,(-3486792823124)*v.1+(5843758775906)*v.2.1+(5380348311863)*v.2.2)

theorem d_eleven (v : State ℤ) : dStep^[11] v = block11 v := by
  rw [show 11=5+(5+1) by decide,Function.iterate_add_apply,Function.iterate_add_apply,d_five,d_five]
  rcases v with ⟨a,b,c⟩
  simp [Function.iterate_one,dStep,block5,block11]
  ring_nf
  simp

theorem base_thirtythree (v : State ℤ) : baseStep^[33] v = scale 2048 (block11 v) := by
  have h := blocks baseStep dStep 3 2 base_three d_scale 11 v
  simpa [d_eleven] using h

theorem block11_scale (a : ℤ) (v : State ℤ) : block11 (scale a v) = scale a (block11 v) := by
  rcases v with ⟨x,y,z⟩
  simp only [block11,scale,Prod.mk.injEq]
  ring_nf
  simp

theorem observe11 : Function.Semiconj (observe block11) block11 (step coeff11) := by
  intro v
  rcases v with ⟨x,y,z⟩
  simp only [observe,block11,step,coeff11,Prod.mk.injEq]
  ring_nf
  simp

theorem tail_blocks11 (r k : ℕ) :
    tail (r+66*k) = 2048^k*value coeff11 (observe block11 (tailSeed r)) k := by
  unfold tail
  rw [show (r+66*k)%2=r%2 by omega,show (r+66*k)/2=33*k+r/2 by omega,
    Function.iterate_add_apply,first_blocks block11 coeff11 33 2048 base_thirtythree block11_scale observe11]
  rfl

end A126326Powers

namespace A126326Powers
open A126326Squares (tail)

theorem tailSeed_add_two (r : ℕ) : tailSeed (r+2) = baseStep (tailSeed r) := by
  unfold tailSeed
  rw [show (r+2)%2=r%2 by omega,show (r+2)/2=r/2+1 by omega,
    Function.iterate_succ_apply']

theorem tailSeed_value11_0 : tailSeed 0 = (752, 1968, 6594) := by
  rfl

theorem tailSeed_value11_1 : tailSeed 1 = (1618, 5090, 15620) := by
  rfl

theorem tailSeed_value11_2 : tailSeed 2 = (1968, 6594, 19556) := by
  have h := tailSeed_add_two 0
  rw [tailSeed_value11_0] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_3 : tailSeed 3 = (5090, 15620, 48364) := by
  have h := tailSeed_add_two 1
  rw [tailSeed_value11_1] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_4 : tailSeed 4 = (6594, 19556, 61552) := by
  have h := tailSeed_add_two 2
  rw [tailSeed_value11_2] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_5 : tailSeed 5 = (15620, 48364, 149028) := by
  have h := tailSeed_add_two 3
  rw [tailSeed_value11_3] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_6 : tailSeed 6 = (19556, 61552, 188140) := by
  have h := tailSeed_add_two 4
  rw [tailSeed_value11_4] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_7 : tailSeed 7 = (48364, 149028, 460272) := by
  have h := tailSeed_add_two 5
  rw [tailSeed_value11_5] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_8 : tailSeed 8 = (61552, 188140, 583376) := by
  have h := tailSeed_add_two 6
  rw [tailSeed_value11_6] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_9 : tailSeed 9 = (149028, 460272, 1419928) := by
  have h := tailSeed_add_two 7
  rw [tailSeed_value11_7] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_10 : tailSeed 10 = (188140, 583376, 1796208) := by
  have h := tailSeed_add_two 8
  rw [tailSeed_value11_8] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_11 : tailSeed 11 = (460272, 1419928, 4382888) := by
  have h := tailSeed_add_two 9
  rw [tailSeed_value11_9] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_12 : tailSeed 12 = (583376, 1796208, 5549640) := by
  have h := tailSeed_add_two 10
  rw [tailSeed_value11_10] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_13 : tailSeed 13 = (1419928, 4382888, 13524944) := by
  have h := tailSeed_add_two 11
  rw [tailSeed_value11_11] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_14 : tailSeed 14 = (1796208, 5549640, 17117360) := by
  have h := tailSeed_add_two 12
  rw [tailSeed_value11_12] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_15 : tailSeed 15 = (4382888, 13524944, 41741584) := by
  have h := tailSeed_add_two 13
  rw [tailSeed_value11_13] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_16 : tailSeed 16 = (5549640, 17117360, 52840864) := by
  have h := tailSeed_add_two 14
  rw [tailSeed_value11_14] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_17 : tailSeed 17 = (13524944, 41741584, 128817168) := by
  have h := tailSeed_add_two 15
  rw [tailSeed_value11_15] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_18 : tailSeed 18 = (17117360, 52840864, 163051888) := by
  have h := tailSeed_add_two 16
  rw [tailSeed_value11_16] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_19 : tailSeed 19 = (41741584, 128817168, 397550784) := by
  have h := tailSeed_add_two 17
  rw [tailSeed_value11_17] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_20 : tailSeed 20 = (52840864, 163051888, 503232512) := by
  have h := tailSeed_add_two 18
  rw [tailSeed_value11_18] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_21 : tailSeed 21 = (128817168, 397550784, 1226887072) := by
  have h := tailSeed_add_two 19
  rw [tailSeed_value11_19] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_22 : tailSeed 22 = (163051888, 503232512, 1552990848) := by
  have h := tailSeed_add_two 20
  rw [tailSeed_value11_20] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_23 : tailSeed 23 = (397550784, 1226887072, 3786342944) := by
  have h := tailSeed_add_two 21
  rw [tailSeed_value11_21] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_24 : tailSeed 24 = (503232512, 1552990848, 4792807968) := by
  have h := tailSeed_add_two 22
  rw [tailSeed_value11_22] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_25 : tailSeed 25 = (1226887072, 3786342944, 11685132608) := by
  have h := tailSeed_add_two 23
  rw [tailSeed_value11_23] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_26 : tailSeed 26 = (1552990848, 4792807968, 14791114304) := by
  have h := tailSeed_add_two 24
  rw [tailSeed_value11_24] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_27 : tailSeed 27 = (3786342944, 11685132608, 36061862848) := by
  have h := tailSeed_add_two 25
  rw [tailSeed_value11_25] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_28 : tailSeed 28 = (4792807968, 14791114304, 45647478784) := by
  have h := tailSeed_add_two 26
  rw [tailSeed_value11_26] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_29 : tailSeed 29 = (11685132608, 36061862848, 111291570240) := by
  have h := tailSeed_add_two 27
  rw [tailSeed_value11_27] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_30 : tailSeed 30 = (14791114304, 45647478784, 140873798848) := by
  have h := tailSeed_add_two 28
  rw [tailSeed_value11_28] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_31 : tailSeed 31 = (36061862848, 111291570240, 343460326656) := by
  have h := tailSeed_add_two 29
  rw [tailSeed_value11_29] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_32 : tailSeed 32 = (45647478784, 140873798848, 434755284224) := by
  have h := tailSeed_add_two 30
  rw [tailSeed_value11_30] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_33 : tailSeed 33 = (111291570240, 343460326656, 1059963208576) := by
  have h := tailSeed_add_two 31
  rw [tailSeed_value11_31] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_34 : tailSeed 34 = (140873798848, 434755284224, 1341710806272) := by
  have h := tailSeed_add_two 32
  rw [tailSeed_value11_32] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_35 : tailSeed 35 = (343460326656, 1059963208576, 3271184583296) := by
  have h := tailSeed_add_two 33
  rw [tailSeed_value11_33] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_36 : tailSeed 36 = (434755284224, 1341710806272, 4140695151744) := by
  have h := tailSeed_add_two 34
  rw [tailSeed_value11_34] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_37 : tailSeed 37 = (1059963208576, 3271184583296, 10095301347584) := by
  have h := tailSeed_add_two 35
  rw [tailSeed_value11_35] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_38 : tailSeed 38 = (1341710806272, 4140695151744, 12778722960128) := by
  have h := tailSeed_add_two 36
  rw [tailSeed_value11_36] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_39 : tailSeed 39 = (3271184583296, 10095301347584, 31155414611200) := by
  have h := tailSeed_add_two 37
  rw [tailSeed_value11_37] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_40 : tailSeed 40 = (4140695151744, 12778722960128, 39436804914688) := by
  have h := tailSeed_add_two 38
  rw [tailSeed_value11_38] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_41 : tailSeed 41 = (10095301347584, 31155414611200, 96149665446144) := by
  have h := tailSeed_add_two 39
  rw [tailSeed_value11_39] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_42 : tailSeed 42 = (12778722960128, 39436804914688, 121707111366400) := by
  have h := tailSeed_add_two 40
  rw [tailSeed_value11_40] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_43 : tailSeed 43 = (31155414611200, 96149665446144, 296730386641920) := by
  have h := tailSeed_add_two 41
  rw [tailSeed_value11_41] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_44 : tailSeed 44 = (39436804914688, 121707111366400, 375603996471296) := by
  have h := tailSeed_add_two 42
  rw [tailSeed_value11_42] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_45 : tailSeed 45 = (96149665446144, 296730386641920, 915748605846016) := by
  have h := tailSeed_add_two 43
  rw [tailSeed_value11_43] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_46 : tailSeed 46 = (121707111366400, 375603996471296, 1159162828578816) := by
  have h := tailSeed_add_two 44
  rw [tailSeed_value11_44] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_47 : tailSeed 47 = (296730386641920, 915748605846016, 2826119427367424) := by
  have h := tailSeed_add_two 45
  rw [tailSeed_value11_45] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_48 : tailSeed 48 = (375603996471296, 1159162828578816, 3577327420310016) := by
  have h := tailSeed_add_two 46
  rw [tailSeed_value11_46] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_49 : tailSeed 49 = (915748605846016, 2826119427367424, 8721772504835072) := by
  have h := tailSeed_add_two 47
  rw [tailSeed_value11_47] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_50 : tailSeed 50 = (1159162828578816, 3577327420310016, 11040098161992704) := by
  have h := tailSeed_add_two 48
  rw [tailSeed_value11_48] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_51 : tailSeed 51 = (2826119427367424, 8721772504835072, 26916525507447808) := by
  have h := tailSeed_add_two 49
  rw [tailSeed_value11_49] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_52 : tailSeed 52 = (3577327420310016, 11040098161992704, 34071180348067840) := by
  have h := tailSeed_add_two 50
  rw [tailSeed_value11_50] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_53 : tailSeed 53 = (8721772504835072, 26916525507447808, 83067902179501056) := by
  have h := tailSeed_add_two 51
  rw [tailSeed_value11_51] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_54 : tailSeed 54 = (11040098161992704, 34071180348067840, 105148098503486464) := by
  have h := tailSeed_add_two 52
  rw [tailSeed_value11_52] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_55 : tailSeed 55 = (26916525507447808, 83067902179501056, 256358361379123200) := by
  have h := tailSeed_add_two 53
  rw [tailSeed_value11_53] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_56 : tailSeed 56 = (34071180348067840, 105148098503486464, 324500722075258880) := by
  have h := tailSeed_add_two 54
  rw [tailSeed_value11_54] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_57 : tailSeed 57 = (83067902179501056, 256358361379123200, 791155280461355008) := by
  have h := tailSeed_add_two 55
  rw [tailSeed_value11_55] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_58 : tailSeed 58 = (105148098503486464, 324500722075258880, 1001451477468327936) := by
  have h := tailSeed_add_two 56
  rw [tailSeed_value11_56] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_59 : tailSeed 59 = (256358361379123200, 791155280461355008, 2441608202080200704) := by
  have h := tailSeed_add_two 57
  rw [tailSeed_value11_57] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_60 : tailSeed 60 = (324500722075258880, 1001451477468327936, 3090609646230718464) := by
  have h := tailSeed_add_two 58
  rw [tailSeed_value11_58] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_61 : tailSeed 61 = (791155280461355008, 2441608202080200704, 7535120803247575040) := by
  have h := tailSeed_add_two 59
  rw [tailSeed_value11_59] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_62 : tailSeed 62 = (1001451477468327936, 3090609646230718464, 9538023758184230912) := by
  have h := tailSeed_add_two 60
  rw [tailSeed_value11_60] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_63 : tailSeed 63 = (2441608202080200704, 7535120803247575040, 23254363853893242880) := by
  have h := tailSeed_add_two 61
  rw [tailSeed_value11_61] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_64 : tailSeed 64 = (3090609646230718464, 9538023758184230912, 29435583146354679808) := by
  have h := tailSeed_add_two 62
  rw [tailSeed_value11_62] at h
  norm_num [baseStep] at h
  exact h

theorem tailSeed_value11_65 : tailSeed 65 = (7535120803247575040, 23254363853893242880, 71765994516616384512) := by
  have h := tailSeed_add_two 63
  rw [tailSeed_value11_63] at h
  norm_num [baseStep] at h
  exact h

theorem nonpower_tail_residue11 (r : Fin 66) (k : ℕ) : ¬ IsPower 11 (tail (r.val+66*k)) := by
  have hp : (2048:ℤ)^k = ((2:ℤ)^k)^11 := by simpa only [Int.reducePow] using pow_comm 11 k
  fin_cases r <;> rw [tail_blocks11,hp] <;>
    apply nonpower_scaled 11 (by decide) ((2:ℤ)^k) _ (pow_ne_zero k (by decide))
  · rw [tailSeed_value11_0]
    change ¬ IsPower 11 (value coeff11 seed11_0 k)
    exact nonpower11_0 k
  · rw [tailSeed_value11_1]
    change ¬ IsPower 11 (value coeff11 seed11_1 k)
    exact nonpower11_1 k
  · rw [tailSeed_value11_2]
    change ¬ IsPower 11 (value coeff11 seed11_2 k)
    exact nonpower11_2 k
  · rw [tailSeed_value11_3]
    change ¬ IsPower 11 (value coeff11 seed11_3 k)
    exact nonpower11_3 k
  · rw [tailSeed_value11_4]
    change ¬ IsPower 11 (value coeff11 seed11_4 k)
    exact nonpower11_4 k
  · rw [tailSeed_value11_5]
    change ¬ IsPower 11 (value coeff11 seed11_5 k)
    exact nonpower11_5 k
  · rw [tailSeed_value11_6]
    change ¬ IsPower 11 (value coeff11 seed11_6 k)
    exact nonpower11_6 k
  · rw [tailSeed_value11_7]
    change ¬ IsPower 11 (value coeff11 seed11_7 k)
    exact nonpower11_7 k
  · rw [tailSeed_value11_8]
    change ¬ IsPower 11 (value coeff11 seed11_8 k)
    exact nonpower11_8 k
  · rw [tailSeed_value11_9]
    change ¬ IsPower 11 (value coeff11 seed11_9 k)
    exact nonpower11_9 k
  · rw [tailSeed_value11_10]
    change ¬ IsPower 11 (value coeff11 seed11_10 k)
    exact nonpower11_10 k
  · rw [tailSeed_value11_11]
    change ¬ IsPower 11 (value coeff11 seed11_11 k)
    exact nonpower11_11 k
  · rw [tailSeed_value11_12]
    change ¬ IsPower 11 (value coeff11 seed11_12 k)
    exact nonpower11_12 k
  · rw [tailSeed_value11_13]
    change ¬ IsPower 11 (value coeff11 seed11_13 k)
    exact nonpower11_13 k
  · rw [tailSeed_value11_14]
    change ¬ IsPower 11 (value coeff11 seed11_14 k)
    exact nonpower11_14 k
  · rw [tailSeed_value11_15]
    change ¬ IsPower 11 (value coeff11 seed11_15 k)
    exact nonpower11_15 k
  · rw [tailSeed_value11_16]
    change ¬ IsPower 11 (value coeff11 seed11_16 k)
    exact nonpower11_16 k
  · rw [tailSeed_value11_17]
    change ¬ IsPower 11 (value coeff11 seed11_17 k)
    exact nonpower11_17 k
  · rw [tailSeed_value11_18]
    change ¬ IsPower 11 (value coeff11 seed11_18 k)
    exact nonpower11_18 k
  · rw [tailSeed_value11_19]
    change ¬ IsPower 11 (value coeff11 seed11_19 k)
    exact nonpower11_19 k
  · rw [tailSeed_value11_20]
    change ¬ IsPower 11 (value coeff11 seed11_20 k)
    exact nonpower11_20 k
  · rw [tailSeed_value11_21]
    change ¬ IsPower 11 (value coeff11 seed11_21 k)
    exact nonpower11_21 k
  · rw [tailSeed_value11_22]
    change ¬ IsPower 11 (value coeff11 seed11_22 k)
    exact nonpower11_22 k
  · rw [tailSeed_value11_23]
    change ¬ IsPower 11 (value coeff11 seed11_23 k)
    exact nonpower11_23 k
  · rw [tailSeed_value11_24]
    change ¬ IsPower 11 (value coeff11 seed11_24 k)
    exact nonpower11_24 k
  · rw [tailSeed_value11_25]
    change ¬ IsPower 11 (value coeff11 seed11_25 k)
    exact nonpower11_25 k
  · rw [tailSeed_value11_26]
    change ¬ IsPower 11 (value coeff11 seed11_26 k)
    exact nonpower11_26 k
  · rw [tailSeed_value11_27]
    change ¬ IsPower 11 (value coeff11 seed11_27 k)
    exact nonpower11_27 k
  · rw [tailSeed_value11_28]
    change ¬ IsPower 11 (value coeff11 seed11_28 k)
    exact nonpower11_28 k
  · rw [tailSeed_value11_29]
    change ¬ IsPower 11 (value coeff11 seed11_29 k)
    exact nonpower11_29 k
  · rw [tailSeed_value11_30]
    change ¬ IsPower 11 (value coeff11 seed11_30 k)
    exact nonpower11_30 k
  · rw [tailSeed_value11_31]
    change ¬ IsPower 11 (value coeff11 seed11_31 k)
    exact nonpower11_31 k
  · rw [tailSeed_value11_32]
    change ¬ IsPower 11 (value coeff11 seed11_32 k)
    exact nonpower11_32 k
  · rw [tailSeed_value11_33]
    change ¬ IsPower 11 (value coeff11 seed11_33 k)
    exact nonpower11_33 k
  · rw [tailSeed_value11_34]
    change ¬ IsPower 11 (value coeff11 seed11_34 k)
    exact nonpower11_34 k
  · rw [tailSeed_value11_35]
    change ¬ IsPower 11 (value coeff11 seed11_35 k)
    exact nonpower11_35 k
  · rw [tailSeed_value11_36]
    change ¬ IsPower 11 (value coeff11 seed11_36 k)
    exact nonpower11_36 k
  · rw [tailSeed_value11_37]
    change ¬ IsPower 11 (value coeff11 seed11_37 k)
    exact nonpower11_37 k
  · rw [tailSeed_value11_38]
    change ¬ IsPower 11 (value coeff11 seed11_38 k)
    exact nonpower11_38 k
  · rw [tailSeed_value11_39]
    change ¬ IsPower 11 (value coeff11 seed11_39 k)
    exact nonpower11_39 k
  · rw [tailSeed_value11_40]
    change ¬ IsPower 11 (value coeff11 seed11_40 k)
    exact nonpower11_40 k
  · rw [tailSeed_value11_41]
    change ¬ IsPower 11 (value coeff11 seed11_41 k)
    exact nonpower11_41 k
  · rw [tailSeed_value11_42]
    change ¬ IsPower 11 (value coeff11 seed11_42 k)
    exact nonpower11_42 k
  · rw [tailSeed_value11_43]
    change ¬ IsPower 11 (value coeff11 seed11_43 k)
    exact nonpower11_43 k
  · rw [tailSeed_value11_44]
    change ¬ IsPower 11 (value coeff11 seed11_44 k)
    exact nonpower11_44 k
  · rw [tailSeed_value11_45]
    change ¬ IsPower 11 (value coeff11 seed11_45 k)
    exact nonpower11_45 k
  · rw [tailSeed_value11_46]
    change ¬ IsPower 11 (value coeff11 seed11_46 k)
    exact nonpower11_46 k
  · rw [tailSeed_value11_47]
    change ¬ IsPower 11 (value coeff11 seed11_47 k)
    exact nonpower11_47 k
  · rw [tailSeed_value11_48]
    change ¬ IsPower 11 (value coeff11 seed11_48 k)
    exact nonpower11_48 k
  · rw [tailSeed_value11_49]
    change ¬ IsPower 11 (value coeff11 seed11_49 k)
    exact nonpower11_49 k
  · rw [tailSeed_value11_50]
    change ¬ IsPower 11 (value coeff11 seed11_50 k)
    exact nonpower11_50 k
  · rw [tailSeed_value11_51]
    change ¬ IsPower 11 (value coeff11 seed11_51 k)
    exact nonpower11_51 k
  · rw [tailSeed_value11_52]
    change ¬ IsPower 11 (value coeff11 seed11_52 k)
    exact nonpower11_52 k
  · rw [tailSeed_value11_53]
    change ¬ IsPower 11 (value coeff11 seed11_53 k)
    exact nonpower11_53 k
  · rw [tailSeed_value11_54]
    change ¬ IsPower 11 (value coeff11 seed11_54 k)
    exact nonpower11_54 k
  · rw [tailSeed_value11_55]
    change ¬ IsPower 11 (value coeff11 seed11_55 k)
    exact nonpower11_55 k
  · rw [tailSeed_value11_56]
    change ¬ IsPower 11 (value coeff11 seed11_56 k)
    exact nonpower11_56 k
  · rw [tailSeed_value11_57]
    change ¬ IsPower 11 (value coeff11 seed11_57 k)
    exact nonpower11_57 k
  · rw [tailSeed_value11_58]
    change ¬ IsPower 11 (value coeff11 seed11_58 k)
    exact nonpower11_58 k
  · rw [tailSeed_value11_59]
    change ¬ IsPower 11 (value coeff11 seed11_59 k)
    exact nonpower11_59 k
  · rw [tailSeed_value11_60]
    change ¬ IsPower 11 (value coeff11 seed11_60 k)
    exact nonpower11_60 k
  · rw [tailSeed_value11_61]
    change ¬ IsPower 11 (value coeff11 seed11_61 k)
    exact nonpower11_61 k
  · rw [tailSeed_value11_62]
    change ¬ IsPower 11 (value coeff11 seed11_62 k)
    exact nonpower11_62 k
  · rw [tailSeed_value11_63]
    change ¬ IsPower 11 (value coeff11 seed11_63 k)
    exact nonpower11_63 k
  · rw [tailSeed_value11_64]
    change ¬ IsPower 11 (value coeff11 seed11_64 k)
    exact nonpower11_64 k
  · rw [tailSeed_value11_65]
    change ¬ IsPower 11 (value coeff11 seed11_65 k)
    exact nonpower11_65 k

theorem nonpower_tail11 (n : ℕ) : ¬ IsPower 11 (tail n) := by
  have h := nonpower_tail_residue11 ⟨n%66,Nat.mod_lt n (by decide)⟩ (n/66)
  simpa only [Nat.mod_add_div] using h

theorem tail_ne_power_multiple11 (n k : ℕ) (x : ℤ) : tail n ≠ x^(11*k) := by
  intro he
  apply nonpower_tail11 n
  refine ⟨x^k,?_⟩
  rw [he,← pow_mul,Nat.mul_comm]
end A126326Powers

#print axioms A126326Powers.nonpower_tail11
