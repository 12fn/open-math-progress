import Bishop
namespace Bishop
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem full_bit (n j : Nat) :
    (full n).testBit j = decide (j < 2^n) := by
  simp [full, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem wave_bit (n i j : Nat) :
    (wave n i).testBit j = (decide (j < 2^n) && j.testBit i) := by
  induction n generalizing j with
  | zero =>
    by_cases h : j < 1
    · have : j = 0 := by omega
      simp [this, wave]
    · simp [wave,h]
  | succ n ih =>
    rw [wave, Nat.pow_succ]
    by_cases e : i = n
    · subst i
      simp only [BEq.rfl, ↓reduceIte, Nat.testBit_shiftLeft, full_bit]
      by_cases h : j < 2^n
      · simp [Nat.testBit_lt_two_pow h, show ¬j ≥ 2^n by omega]
      by_cases g : j < 2^n * 2
      · have d : j / 2^n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        simp [Nat.testBit_eq_decide_div_mod_eq, d, show j ≥ 2^n by omega,
          show j-2^n < 2^n by omega, g]
      · simp [g, show ¬j-2^n < 2^n by omega]
    · simp only [beq_iff_eq, e, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
      by_cases h : j < 2^n
      · simp [h, show ¬j ≥ 2^n by omega, show j < 2^n * 2 by omega]
      by_cases g : j < 2^n * 2
      · have d : j-2^n < 2^n := by omega
        have s : (j - 2^n).testBit i = j.testBit i := by
          by_cases hi : i < n
          · have r := Nat.testBit_mod_two_pow j n i
            rw [Nat.mod_eq_sub_mod (by omega : j ≥ 2^n), Nat.mod_eq_of_lt d] at r
            simpa [hi] using r
          · have l : j < 2^i := Nat.lt_of_lt_of_le (by rw [Nat.pow_succ]; exact g :
                j < 2^(n+1)) (Nat.pow_le_pow_right (by decide) (by omega))
            rw [Nat.testBit_lt_two_pow (by omega : j-2^n < 2^i), Nat.testBit_lt_two_pow l]
        simp [g,h,d,show j ≥ 2^n by omega,s]
      · simp [h,g,show ¬j-2^n < 2^n by omega]

theorem variable_bit (v n i : Nat) :
    (variableAt n (v / 2^n) i).testBit (v % 2^n) = v.testBit i := by
  have h := Nat.mod_lt v (Nat.two_pow_pos n)
  unfold variableAt
  split
  next hi => simp [wave_bit,h,Nat.testBit_mod_two_pow,hi]
  next hi =>
    rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega : n ≤ i)]
    cases v.testBit i <;> simp [full_bit,h]

theorem encode (a : Nat → Bool) (n : Nat) :
    ∃ v < 2^n, ∀ i < n, v.testBit i = a i := by
  induction n generalizing a with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨v,hv,h⟩ := ih (fun i => a (i+1))
    refine ⟨2*v+(a 0).toNat, ?_, ?_⟩
    · rw [Nat.pow_succ]; cases a 0 <;> simp <;> omega
    · intro i hi
      cases i with
      | zero => rw [Nat.testBit_zero]; cases a 0 <;> simp <;> omega
      | succ i =>
        have d : (2*v+(a 0).toNat)/2 = v := by cases a 0 <;> simp <;> omega
        rw [Nat.testBit_succ,d]; exact h i (by omega)

def value (j : Nat) : List Nat → Nat
  | [] => 0
  | d::ds => (d.testBit j).toNat + 2 * value j ds

theorem increment (x j : Nat) (ds : List Nat) :
    ∃ c, value j (inc x ds) + 2^ds.length * c = value j ds + (x.testBit j).toNat := by
  induction ds generalizing x with
  | nil => exact ⟨(x.testBit j).toNat, by simp [inc,value]⟩
  | cons d ds ih =>
    obtain ⟨c,h⟩ := ih (x &&& d)
    refine ⟨c, ?_⟩
    rw [inc,value,value,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,
        Nat.testBit_xor]
    rw [Nat.testBit_and] at h
    cases hx : x.testBit j <;> cases hd : d.testBit j <;> simp [hx, hd] at h ⊢ <;> omega

theorem counter_length (xs : List Nat) : (counter xs).length = 6 := by
  have len (x : Nat) (ds : List Nat) : (inc x ds).length = ds.length := by
    induction ds generalizing x <;> simp_all [inc]
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (len x (counter xs)).trans ih

theorem counter_value (j : Nat) (xs : List Nat) (h : xs.length < 64) :
    value j (counter xs) = xs.countP (fun x => x.testBit j) := by
  induction xs with
  | nil => simp [counter,value]
  | cons x xs ih =>
    rw [List.length_cons] at h
    obtain ⟨c,r⟩ := increment x j (counter xs)
    rw [ih (by omega),counter_length] at r
    have le : xs.countP (fun y => y.testBit j) ≤ xs.length := List.countP_le_length
    rw [List.countP_cons]
    change value j (inc x (counter xs)) = _
    cases hx : x.testBit j <;> simp [hx] at r ⊢ <;> omega

theorem ge_bit (u j : Nat) (hu : u.testBit j = true) (ds : List Nat) (t : Nat) :
    (ge u ds t).testBit j = true ↔ t ≤ value j ds := by
  induction ds generalizing t with
  | nil => by_cases h : t = 0 <;> simp [ge,value,h,hu]
  | cons d ds ih =>
    rw [ge,value]
    simp only [beq_iff_eq]
    split
    · rw [ih]; cases d.testBit j <;> simp <;> omega
    · rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih]
      cases d.testBit j <;> simp <;> omega
end Bishop
