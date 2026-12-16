import Base16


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
namespace A126326GeneratingFunction
open PowerSeries OMA.S_oeis_a126326

noncomputable def F : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (a n : ℚ)
noncomputable def denominator : PowerSeries ℚ := 1 - 2*X^2 - 4*X^4 + 2*X^6
noncomputable def numerator : PowerSeries ℚ :=
  X * (1-X) * (1+3*X+6*X^2+11*X^3+10*X^4+15*X^5+6*X^6+
    4*X^7+10*X^8+166*X^10+52*X^11+236*X^12-236*X^13-210*X^14)

theorem numerator_expanded : numerator =
  X + C (2 : ℚ) * X^2 + C (3 : ℚ) * X^3 + C (5 : ℚ) * X^4 - X^5 + C (5 : ℚ) * X^6 - C (9 : ℚ) * X^7 -
    C (2 : ℚ) * X^8 + C (6 : ℚ) * X^9 - C (10 : ℚ) * X^10 + C (166 : ℚ) * X^11 - C (114 : ℚ) * X^12 +
    C (184 : ℚ) * X^13 - C (472 : ℚ) * X^14 + C (26 : ℚ) * X^15 + C (210 : ℚ) * X^16 := by
  simp only [numerator, map_ofNat]
  ring

theorem coefficient_product (n : ℕ) : coeff n (F*denominator) =
    (if n=0 then 0 else (a n : ℚ)) -
    2 * (if 2≤n then (if n-2=0 then 0 else (a (n-2):ℚ)) else 0) -
    4 * (if 4≤n then (if n-4=0 then 0 else (a (n-4):ℚ)) else 0) +
    2 * (if 6≤n then (if n-6=0 then 0 else (a (n-6):ℚ)) else 0) := by
  have h : F*denominator = F - C (2 : ℚ) * (F*X^2) - C (4 : ℚ) * (F*X^4) + C (2 : ℚ) * (F*X^6) := by
    simp only [denominator,map_ofNat]
    ring
  rw [h]
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk]

theorem numerator_high (n : ℕ) (hn : 16<n) : coeff n numerator = 0 := by
  rw [numerator_expanded]
  have h1 : n≠1 := by omega
  have h2 : n≠2 := by omega
  have h3 : n≠3 := by omega
  have h4 : n≠4 := by omega
  have h5 : n≠5 := by omega
  have h6 : n≠6 := by omega
  have h7 : n≠7 := by omega
  have h8 : n≠8 := by omega
  have h9 : n≠9 := by omega
  have h10 : n≠10 := by omega
  have h11 : n≠11 := by omega
  have h12 : n≠12 := by omega
  have h13 : n≠13 := by omega
  have h14 : n≠14 := by omega
  have h15 : n≠15 := by omega
  have h16 : n≠16 := by omega
  simp [map_add,map_sub,coeff_C_mul,coeff_X,coeff_X_pow,h1,h2,h3,h4,h5,h6,h7,h8,
    h9,h10,h11,h12,h13,h14,h15,h16]

theorem gf_of_recurrence
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6)) :
    F*denominator = numerator := by
  apply PowerSeries.ext
  intro n
  by_cases hn : 16<n
  · rw [coefficient_product,numerator_high n hn]
    have hq : (a n : ℚ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by exact_mod_cast hr n hn
    have h0 : n≠0 := by omega
    have h2 : 2≤n := by omega
    have h4 : 4≤n := by omega
    have h6 : 6≤n := by omega
    have hz2 : n-2≠0 := by omega
    have hz4 : n-4≠0 := by omega
    have hz6 : n-6≠0 := by omega
    simp only [h0,h2,h4,h6,hz2,hz4,hz6,if_true,if_false]
    linarith
  · have hn' : n≤16 := by omega
    rw [coefficient_product,numerator_expanded]
    interval_cases n <;>
      norm_num [map_add,map_sub,coeff_C_mul,coeff_X,coeff_X_pow,
        A126326Certificate.value1,A126326Certificate.value2,A126326Certificate.value3,
        A126326Certificate.value4,A126326Certificate.value5,A126326Certificate.value6,
        A126326Certificate.value7,A126326Certificate.value8,A126326Certificate.value9,
        A126326Certificate.value10,A126326Certificate.value11,A126326Certificate.value12,
        A126326Certificate.value13,A126326Certificate.value14,A126326Certificate.value15,
        A126326Certificate.value16]

end A126326GeneratingFunction

namespace A126326GeneratingFunction
open PowerSeries OMA.S_oeis_a126326

theorem recurrence_of_gf (hf : F*denominator=numerator) (n : ℕ) (hn : 16<n) :
    (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by
  have hc := congrArg (coeff n) hf
  rw [coefficient_product,numerator_high n hn] at hc
  have h0 : n≠0 := by omega
  have h2 : 2≤n := by omega
  have h4 : 4≤n := by omega
  have h6 : 6≤n := by omega
  have hz2 : n-2≠0 := by omega
  have hz4 : n-4≠0 := by omega
  have hz6 : n-6≠0 := by omega
  simp only [h0,h2,h4,h6,hz2,hz4,hz6,if_true,if_false] at hc
  have hq : (a n : ℚ)=2*a (n-2)+4*a (n-4)-2*a (n-6) := by linarith
  exact_mod_cast hq

theorem gf_iff_recurrence : F*denominator=numerator ↔
    ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6) :=
  ⟨recurrence_of_gf,gf_of_recurrence⟩

end A126326GeneratingFunction
namespace A126326GeneratingFunction
open OMA.S_oeis_a126326 A126326Squares

theorem tail_identification
    (hr : ∀ n : ℕ, 16<n → (a n : ℤ)=2*a (n-2)+4*a (n-4)-2*a (n-6))
    (n : ℕ) : (a (n+12) : ℤ) = tail n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<6
    · interval_cases n
      all_goals try norm_num [tail,Function.iterate_succ_apply,baseStep,
        A126326Certificate.value12,A126326Certificate.value13,A126326Certificate.value14,
        A126326Certificate.value15,A126326Certificate.value16]
      have h17 := hr 17 (by decide)
      norm_num [A126326Certificate.value15,A126326Certificate.value13,
        A126326Certificate.value11] at h17
      exact h17
    · have hn6 : 6≤n := by omega
      have h := hr (n+12) (by omega)
      rw [show n+12-2=(n-2)+12 by omega,show n+12-4=(n-4)+12 by omega,
        show n+12-6=(n-6)+12 by omega,
        ih (n-2) (by omega),ih (n-4) (by omega),ih (n-6) (by omega)] at h
      rw [h]
      have ht := tail_recurrence (n-6)
      rw [show n-6+6=n by omega,show n-6+4=n-2 by omega,show n-6+2=n-4 by omega] at ht
      exact ht.symm

end A126326GeneratingFunction

#print axioms A126326GeneratingFunction.gf_iff_recurrence
#print axioms A126326GeneratingFunction.tail_identification
