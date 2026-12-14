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
