import Gaps
import Verify
import Mathlib.Tactic.Ring

namespace A211384Partial
open OMA.S_oeis_a211384

def roundTo (m x : ℕ) := (x/m+1)*m

theorem roundTo_shift {m T : ℕ} (hp : 0<m) (h : m ∣ T) (x : ℕ) :
    roundTo m (x+T) = roundTo m x + T := by
  obtain ⟨k,rfl⟩ := h
  unfold roundTo
  rw [Nat.add_mul_div_left _ _ hp]
  ring

def sweep (ms : List ℕ) (x : ℕ) := ms.foldl (fun y m => roundTo m y) x

theorem sweep_shift {T : ℕ} (ms : List ℕ) (x : ℕ)
    (h : ∀ m ∈ ms, 0<m ∧ m ∣ T) : sweep ms (x+T) = sweep ms x + T := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (by simp)
    change sweep ms (roundTo m (x+T)) = sweep ms (roundTo m x)+T
    rw [roundTo_shift hm.1 hm.2, ih _ (fun j hj => h j (by simp [hj]))]

def moduliAt (xs : List ℕ) := xs.map (fun n => n.properDivisors.lcm a)

set_option maxRecDepth 100000 in
private theorem seven_moduli :
    moduliAt [42,43,44,45,46,47,48,49] = [156,1,198,280,597,1,216,13] := by
  decide +kernel

/-- A starting value satisfying all the divisibility conditions at 42 can
force a unit step at 49 even with the exact intervening moduli. -/
theorem compatible_window_at_seven (B : ℕ) :
    ∃ x>B, (42 : ℕ).properDivisors.lcm a ∣ x ∧
      sweep (moduliAt [43,44,45,46,47,48,49]) x =
      sweep (moduliAt [43,44,45,46,47,48]) x + 1 := by
  let period := 156*198*280*597*216*13
  let T := period * B
  refine ⟨6396+T, ?_, ?_, ?_⟩
  · dsimp [T,period]; omega
  · have h42 := congrArg (fun l => l.headD 0) seven_moduli
    change (42 : ℕ).properDivisors.lcm a = 156 at h42
    rw [h42]
    apply dvd_add (by decide)
    exact dvd_mul_of_dvd_left (by decide : 156 ∣ period) _
  · have h7 := congrArg List.tail seven_moduli
    change moduliAt [43,44,45,46,47,48,49] = [1,198,280,597,1,216,13] at h7
    have h6 := congrArg (List.take 6) h7
    change moduliAt [43,44,45,46,47,48] = [1,198,280,597,1,216] at h6
    have common : ∀ m ∈ [1,198,280,597,1,216,13], 0<m ∧ m ∣ T := by
      intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact ⟨by decide, dvd_mul_of_dvd_left (by decide) B⟩
    rw [h7,h6,sweep_shift _ _ common,sweep_shift]
    · have h : sweep [1,198,280,597,1,216,13] 6396 =
          sweep [1,198,280,597,1,216] 6396 + 1 := by decide
      omega
    · intro m hm
      exact common m (by simp_all; omega)

end A211384Partial
