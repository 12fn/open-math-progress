import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace Seven

abbrev F := ZMod 7
instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev Words (n : ℕ) := Fin n → F

def weight {n : ℕ} (c : Words n) :=
  (Finset.univ.filter fun j => c j ≠ 0).card

def HasCode (n d : ℕ) : Prop :=
  ∃ C : Submodule F (Words n), Module.finrank F C = 4 ∧
    (∀ x ∈ C, x ≠ 0 → d ≤ weight x) ∧ (∃ x ∈ C, x ≠ 0 ∧ weight x = d)

def r0 : List ℕ := [0, 5, 2, 0, 0, 0, 5, 1, 4, 4, 2, 5, 3, 2, 2, 0, 5, 6, 2, 1, 1, 1, 4]
def r1 : List ℕ := [0, 0, 5, 2, 0, 4, 0, 5, 1, 4, 2, 2, 5, 3, 2, 1, 0, 5, 6, 2, 3, 1, 1]
def r2 : List ℕ := [0, 0, 0, 5, 2, 4, 4, 0, 5, 1, 2, 2, 2, 5, 3, 2, 1, 0, 5, 6, 5, 3, 1]
def r3 : List ℕ := [2, 0, 0, 0, 5, 1, 4, 4, 0, 5, 3, 2, 2, 2, 5, 6, 2, 1, 0, 5, 4, 5, 3]

def valAt (a b c d j : ℕ) : ℕ :=
  (a * r0[j]?.getD 0 + b * r1[j]?.getD 0 + c * r2[j]?.getD 0 + d * r3[j]?.getD 0) % 7

def wt (n a b c d : ℕ) : ℕ :=
  (List.finRange n).countP fun i => valAt a b c d i.val != 0

def batch (a : Fin 7) : Bool :=
  (List.finRange 7).all fun b => (List.finRange 7).all fun c =>
  (List.finRange 7).all fun d =>
    a.val + b.val + c.val + d.val == 0 || (decide (17 ≤ wt 23 a b c d) && decide (16 ≤ wt 22 a b c d))

def enc (n : ℕ) : Words 4 →ₗ[F] Words n where
  toFun z j :=
    z 0 * (r0[j.val]?.getD 0 : ℕ) + z 1 * (r1[j.val]?.getD 0 : ℕ) +
    z 2 * (r2[j.val]?.getD 0 : ℕ) + z 3 * (r3[j.val]?.getD 0 : ℕ)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem eval (n : ℕ) (x : Words 4) (j : Fin n) :
    (enc n x j).val = valAt (x 0).val (x 1).val (x 2).val (x 3).val j.val := by
  unfold valAt
  rw [← ZMod.val_natCast]
  congr 1
  simp [enc]

theorem eval_wt (n : ℕ) (x : Words 4) :
    weight (enc n x) = wt n (x 0).val (x 1).val (x 2).val (x 3).val := by
  have hu : (List.finRange n).toFinset = Finset.univ := by ext; simp
  unfold weight wt
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter _), List.toFinset_filter, hu]
  congr 1
  apply Finset.filter_congr
  intro j _
  simp only [bne_iff_ne, ← eval, ne_eq, ZMod.val_eq_zero]

theorem both (ok : (List.finRange 7).all batch = true) (z : Words 4) (hz : z ≠ 0) :
    17 ≤ weight (enc 23 z) ∧ 16 ≤ weight (enc 22 z) := by
  simp only [List.all_eq_true, batch, List.mem_finRange, forall_const,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  have h := ok (z 0) (z 1) (z 2) (z 3)
  rw [eval_wt, eval_wt]
  rcases h with h | h
  · exfalso
    apply hz
    change (z 0).val + (z 1).val + (z 2).val + (z 3).val = 0 at h
    funext i
    rw [Pi.zero_apply, ← ZMod.val_eq_zero]
    fin_cases i
    · change (z 0).val = 0; omega
    · change (z 1).val = 0; omega
    · change (z 2).val = 0; omega
    · change (z 3).val = 0; omega
  · exact h

theorem realize {n d : ℕ} (hd : 0 < d)
    (h : ∀ x : Words 4, x ≠ 0 → d ≤ weight (enc n x))
    (e : wt n 0 1 0 1 = d) : HasCode n d := by
  have zero : weight (0 : Words n) = 0 := by simp [weight]
  have hinj : Function.Injective (enc n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    by_contra hne
    have := h x hne
    rw [hx,zero] at this
    omega
  refine ⟨(enc n).range, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  · rintro _ ⟨x,rfl⟩ hx
    exact h x (fun h0 => hx (by rw [h0, map_zero]))
  · let x : Words 4 := fun i => if i = 1 ∨ i = 3 then 1 else 0
    have hx : weight (enc n x) = d := by rw [eval_wt]; exact e
    refine ⟨enc n x, ⟨x,rfl⟩, ?_, hx⟩
    intro he
    rw [he,zero] at hx
    omega

set_option maxHeartbeats 3000000
theorem row0 : batch 0 = true := by decide +kernel
theorem row1 : batch 1 = true := by decide +kernel
theorem row2 : batch 2 = true := by decide +kernel
theorem row3 : batch 3 = true := by decide +kernel
theorem row4 : batch 4 = true := by decide +kernel
theorem row5 : batch 5 = true := by decide +kernel
theorem row6 : batch 6 = true := by decide +kernel

theorem verified : (List.finRange 7).all batch = true := by
  rw [List.all_eq_true]
  intro i _
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6

theorem length23 : HasCode 23 17 :=
  realize (by decide) (fun x hx => (both verified x hx).1) (by decide +kernel)

theorem length22 : HasCode 22 16 :=
  realize (by decide) (fun x hx => (both verified x hx).2) (by decide +kernel)

#print axioms length23
#print axioms length22
end Seven
