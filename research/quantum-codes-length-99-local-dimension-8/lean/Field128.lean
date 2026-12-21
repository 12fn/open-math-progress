import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.FieldTheory.Finite.Basic

/- A concrete binary field. No primality or irreducibility oracle.
   The lookup tables below are data, with their laws proved in this file. -/
namespace Q99
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

def sweep (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && sweep f n

theorem swept {f : ℕ → Bool} {n : ℕ} (h : sweep f n = true) {i : ℕ} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sweep, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · exact e.symm ▸ h.1
    exact ih h.2 e

@[ext] structure K where
  v : ℕ
  bound : v < 128
  deriving DecidableEq

namespace K
def byte (b i : ℕ) := (b >>> (8*i)) % 128
def num (i : ℕ) : K := ⟨i%128, Nat.mod_lt _ (by decide)⟩

def log (x : K) : ℕ :=
  byte 0x79787a3132537b185465332819697c3c66505548294b345d6a241a6e3d587d0c51766763494e56224c742a725e2c3512252e6b456f601b4259143e1e0d377e06773052176427683b4f474a5c236d570b75624d2173712b112d445f41131d36052f16263a465b6c0a6120701043401c0415395a091f0f3f0338080e0207010000 x.v

def e (i : ℕ) : K :=
  num (byte 0x416171797d7f7e3f5e2f562b542a154b6432194d6772395d6f763b5c2e174a255368341a0d476231596d777a3d5f6e375a2d576a355b6c361b4c261348241209456370381c0e0742215169757b7c3e1f4e275229556b743a1d4f6633582c160b442211496573783c1e0f46235028140a05436030180c060340201008040201 (i%127))

instance : Zero K := ⟨⟨0, by decide⟩⟩
instance : One K := ⟨⟨1, by decide⟩⟩
instance : Neg K := ⟨id⟩
instance : Add K := ⟨fun x y => ⟨x.v ^^^ y.v, Nat.xor_lt_two_pow (n:=7) x.bound y.bound⟩⟩
instance : Mul K := ⟨fun x y =>
  if x.v == 0 || y.v == 0 then 0 else e (log x + log y)⟩
instance : Inv K := ⟨fun x => if x.v == 0 then 0 else e (127-log x)⟩

lemma num_v (x : K) : num x.v = x := K.ext (Nat.mod_eq_of_lt x.bound)
lemma v_zero : (0 : K).v = 0 := rfl
lemma nz {x : K} (h : x ≠ 0) : x.v ≠ 0 := fun H => h (K.ext H)
lemma bySweep {p : K → Bool} (h : sweep (fun i => p (num i)) 128 = true)
    (x : K) : p x = true := by
  simpa only [num_v] using (show p (num x.v) = true from swept h x.bound)

lemma table (i : ℕ) : e i ≠ 0 ∧ log (e i) = i%127 := by
  have t : sweep (fun j => ((e j).v != 0) && (log (e j) == j)) 127 = true := by
    decide +kernel
  have h := swept t (Nat.mod_lt i (show 0 < 127 by decide))
  have eq : e (i%127) = e i := by simp [e]
  simp only [eq, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  exact ⟨fun H => h.1 (congrArg K.v H), h.2⟩

lemma toLog {x : K} (h : x ≠ 0) : x = e (log x) := by
  have H := bySweep (p:=fun y => (y.v == 0) || (y.v == (e (log y)).v))
    (by decide +kernel) x
  simp only [Bool.or_eq_true, beq_iff_eq, nz h, false_or] at H
  exact K.ext H

lemma prod (i j : ℕ) : e i * e j = e (i+j) := by
  change (if (e i).v == 0 || (e j).v == 0 then (0:K) else _) = _
  simp only [Bool.or_eq_true, beq_iff_eq, nz (table i).1, nz (table j).1,
    or_self, if_false, (table i).2, (table j).2]
  unfold e
  rw [Nat.add_mod_mod, Nat.mod_add_mod]

lemma zm (a : K) : 0*a = 0 := rfl
lemma mz (a : K) : a*0 = 0 := by
  change (if a.v == 0 || (0:K).v == 0 then (0:K) else _) = _
  simp [v_zero]

lemma assoc (a b c : K) : a*b*c = a*(b*c) := by
  by_cases ha : a = 0
  · simp only [ha, zm]
  by_cases hb : b = 0
  · simp only [hb, zm, mz]
  by_cases hc : c = 0
  · simp only [hc, mz]
  rw [toLog ha, toLog hb, toLog hc, prod, prod, prod, prod, Nat.add_assoc]

lemma unit (a : K) : 1*a = a := by
  by_cases h : a = 0
  · rw [h,mz]
  rw [toLog h, show (1:K) = e 0 by rfl, prod, Nat.zero_add]

def step (v : ℕ) := (v <<< 1) ^^^ (if v.testBit 6 then 131 else 0)
lemma step_spec (x : K) : (e 1 * x).v = step x.v := by
  exact beq_iff_eq.mp (bySweep (p:=fun y => (e 1 * y).v == step y.v)
    (by decide +kernel) x)

lemma step_add (x y : ℕ) : step (x ^^^ y) = step x ^^^ step y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [step, Nat.testBit_xor, Nat.testBit_shiftLeft]
  cases x.testBit 6 <;> cases y.testBit 6 <;>
    simp <;> grind

lemma distrib (a b c : K) : a * (b+c) = a*b + a*c := by
  have s (x y : K) : e 1 * (x+y) = e 1*x + e 1*y := by
    apply K.ext
    change (e 1 * (x+y)).v = (e 1*x).v ^^^ (e 1*y).v
    rw [step_spec,step_spec,step_spec]
    exact step_add _ _
  by_cases h : a = 0
  · simp only [h, zm]; rfl
  rw [toLog h]
  generalize log a = n
  induction n with
  | zero => rw [show e 0 = 1 by rfl, unit, unit, unit]
  | succ n ih =>
    rw [Nat.add_comm n, ←prod, assoc, assoc, assoc, ih, s]

instance : Field K := Field.ofMinimalAxioms K
  (fun a b c => K.ext (Nat.xor_assoc a.v b.v c.v))
  (fun a => K.ext (Nat.zero_xor a.v))
  (fun a => K.ext (Nat.xor_self a.v))
  assoc
  (by
    intro x y
    by_cases hx : x = 0
    · rw [hx,zm,mz]
    by_cases hy : y = 0
    · rw [hy,zm,mz]
    rw [toLog hx,toLog hy,prod,prod,Nat.add_comm])
  unit
  (by
    intro a ha
    have H := bySweep (p:=fun y => (y.v == 0) || ((y*y⁻¹).v == 1))
      (by decide +kernel) a
    simp only [Bool.or_eq_true, beq_iff_eq, nz ha, false_or] at H
    exact K.ext H)
  rfl distrib ⟨0,1,by decide⟩

instance : CharP K 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by rw [Nat.cast_ofNat]; rfl)

def asFin : K ≃ Fin 128 :=
  ⟨fun x => ⟨x.v,x.bound⟩, fun i => ⟨i.val,i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
instance : Fintype K := Fintype.ofEquiv _ asFin.symm
theorem size : Fintype.card K = 128 := (Fintype.card_congr asFin).trans (Fintype.card_fin _)
#print axioms K.instField
end K
end Q99
