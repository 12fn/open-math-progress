import Events
import Compute
namespace Bishop
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Bounds (p k l w f z : Nat) : Prop :=
  (4 ≤ k ∨ 15 ≤ l) ∧
  (5 ≤ k ∨ ¬3 ≤ w) ∧
  (6 ≤ k ∨ ¬5 ≤ w) ∧
  (7 ≤ k ∨ ¬9 ≤ w) ∧
  (8 ≤ k ∨ ¬11 ≤ w) ∧
  (9 ≤ k ∨ ¬13 ≤ w) ∧
  (10 ≤ k ∨ ¬17 ≤ w) ∧
  (11 ≤ k ∨ ¬20 ≤ w) ∧
  (if p == 0 then 11 ≤ k ∨ ¬19 ≤ w ∨ (¬1 ≤ z ∧ 7 ≤ f)
   else (11 ≤ k ∨ ¬19 ≤ w) ∧ (5 ≤ k ∨ ¬2 ≤ w ∨ 1 ≤ f ∨ ¬7 ≤ z ∨ 8 ≤ z))

theorem extract (p u j : Nat) (hu : u.testBit j = true)
    (k l w f z : Nat → Nat) (K L W F Z : Nat)
    (hk : ∀ t, (k t).testBit j = true ↔ t ≤ K)
    (hl : ∀ t, (l t).testBit j = true ↔ t ≤ L)
    (hw : ∀ t, (w t).testBit j = true ↔ t ≤ W)
    (hf : ∀ t, (f t).testBit j = true ↔ t ≤ F)
    (hz : ∀ t, (z t).testBit j = true ↔ t ≤ Z)
    (good : checks p u k l w f z = u) :
    Bounds p K L W F Z := by
  have h := (congrArg (fun x : Nat => x.testBit j) good).trans hu
  by_cases hp : p = 0 <;>
    simp only [checks,Bounds,beq_iff_eq,hp,↓reduceIte,Nat.testBit_and,Nat.testBit_or,
      Nat.testBit_xor,hu,Bool.true_xor,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',← Bool.not_eq_true,hk,hl,hw,hf,hz,and_assoc,or_assoc] at h ⊢ <;> exact h

theorem bound (p : Nat) (hp : p < 2) (b : Board) :
    let h := freq b (side p)
    Bounds p (pieces b (side p)) (h 0 + h 1) (h 3 + h 4 + h 4) (h 4) (h 0) := by
  obtain ⟨v,hv,enc⟩ := encode (fun i => b (2*i+p)) 25
  let j := v % 2^23
  let a := fun x => variableAt 23 (v/2^23) (x/2)
  have ha : ∀ i ∈ side p, (a i).testBit j = b i := by
    intro i hi
    simp only [side,grid,List.mem_filter,List.mem_range,beq_iff_eq] at hi
    unfold a j
    rw [variable_bit,enc (i/2) (by omega),show 2*(i/2)+p=i by omega]
  have hu : (full 23).testBit j = true :=
    (full_bit 23 j).trans (decide_eq_true (Nat.mod_lt v (Nat.two_pow_pos 23)))
  let bits := fun e => (side p).map (event (full 23) e a)
  let cnt := fun xs => ge (full 23) (counter xs)
  have size (e : Event) : (bits e).length ≤ 25 := by
    unfold bits
    rw [List.length_map]
    have : p = 0 ∨ p = 1 := by omega
    rcases this with rfl|rfl <;> decide +kernel
  have len (e : Event) : (bits e).length < 64 := Nat.lt_of_le_of_lt (size e) (by decide)
  have hw : (bits .high ++ bits .four).length < 64 := by
    rw [List.length_append]
    have := size .high
    have := size .four
    omega
  have hs (xs : List Nat) (hl : xs.length < 64) (t : Nat) :
      (cnt xs t).testBit j = true ↔ t ≤ xs.countP (fun x => x.testBit j) := by
    rw [←counter_value j xs hl]
    exact ge_bit _ _ hu _ _
  have ht := totals _ _ _ hu a b ha
  have good := computed p (v / 2^23) hp (by omega)
  refine extract p (full 23) j hu (cnt (bits .piece)) (cnt (bits .low))
    (cnt (bits .high ++ bits .four)) (cnt (bits .four)) (cnt (bits .zero)) _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ good
  · intro t; rw [hs _ (len _), show (bits .piece).countP _ = _ from ht .piece]
  · intro t; rw [hs _ (len _), show (bits .low).countP _ = _ from ht .low]
  · intro t; rw [hs _ hw,List.countP_append, show (bits .high).countP _ = _ from ht .high,
      show (bits .four).countP _ = _ from ht .four]
  · intro t; rw [hs _ (len _), show (bits .four).countP _ = _ from ht .four]
  · intro t; rw [hs _ (len _), show (bits .zero).countP _ = _ from ht .zero]
end Bishop
