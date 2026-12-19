import Pencil

namespace Plane
open Function Fintype

variable {V C D F : Type}
def seesC (E : V → V → Prop) (c : V → C) (v : V) (z : C) :=
  ∃ w, E v w ∧ c w = z

def NL (E : V → V → Prop) (c : V → C) : Prop :=
  (∀ v w, E v w → c v ≠ c w) ∧
  ∀ v w, c v = c w → seesC E c v = seesC E c w → v = w

def HasNL (E : V → V → Prop) (k : ℕ) := ∃ c : V → Fin k, NL E c

lemma bound_of_NL [Fintype C] {E : V → V → Prop} {c : V → C} {k : ℕ}
    (hnl : NL E c) (h : card C ≤ k) : HasNL E k := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α:=C) (β:=Fin k) (by simpa)
  have pull (v : V) (z : C) : seesC E (f ∘ c) v (f z) ↔ seesC E c v z := by
    simp [seesC]
  refine ⟨f ∘ c, fun v w h => f.injective.ne (hnl.1 v w h), ?_⟩
  intro v w eq he
  apply hnl.2 v w (f.injective eq)
  funext z
  exact propext (by rw [← pull, ← pull, he])

variable [Field F]

def adj : S F ⊕ S F → S F ⊕ S F → Prop
  | .inl a, .inr b => inc a b
  | .inr b, .inl a => inc a b
  | _,_ => False

theorem double {T : Type} (r : T → S F → Prop)
    (uniq : ∀ c d p, r c p → r d p → c = d)
    (sep : Injective (fun l c => ∃ p, inc p l ∧ r c p)) :
    ∃ c : S F ⊕ S F → Option T ⊕ Option T, NL adj c := by
  classical
  let f (p : S F) := if h : ∃ z, r z p then some h.choose else none
  have hf (p : S F) (z : T) : f p = some z ↔ r z p := by
    dsimp [f]
    split
    next h =>
      simp only [Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec,fun hz => uniq _ _ _ h.choose_spec hz⟩
    next h => simp [show ¬r z p from fun e => h ⟨z,e⟩]
  let c : S F ⊕ S F → Option T ⊕ Option T := Sum.map f f
  have left (v : S F) (z : T) : seesC adj c (.inl v) (.inr (some z)) ↔
      ∃ p, inc p v ∧ r z p := by
    simp [c, seesC, Sum.exists, adj, hf, mirror v]
  have right (v : S F) (z : T) : seesC adj c (.inr v) (.inl (some z)) ↔
      ∃ p, inc p v ∧ r z p := by
    simp [c, seesC, Sum.exists, adj, hf]
  refine ⟨c, ?_, ?_⟩
  · rintro (v|v) (w|w) <;> simp [adj,c]
  · rintro (v|v) (w|w) h e
    · apply congrArg Sum.inl
      apply sep
      funext z
      exact propext (by dsimp only; rw [← left, ← left, e])
    · simp [c] at h
    · simp [c] at h
    · apply congrArg Sum.inr
      apply sep
      funext z
      exact propext (by dsimp only; rw [← right, ← right, e])

theorem numeric (q : ℕ) (hq : 76 ≤ q) : 10 * Nat.clog 2 (q+1) + 6 ≤ q := by
  have grow (i : ℕ) (hi : 7 ≤ i) : 10 * (i + 1) + 6 ≤ 2 ^ i := by
    induction i, hi using Nat.le_induction with
    | base => decide
    | succ i h ih => rw [Nat.pow_succ]; omega
  by_cases h : Nat.clog 2 (q+1) ≤ 7
  · omega
  have e := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (show 1 < q+1 by omega)
  have he : (Nat.clog 2 (q+1)).pred = Nat.clog 2 (q+1) - 1 := Nat.pred_eq_sub_one
  have g := grow (Nat.clog 2 (q+1)).pred (by omega)
  omega

variable [Fintype F]
theorem logarithmic (hq : 76 ≤ card F) :
    HasNL (@adj F _) (10 * Nat.clog 2 (card F + 1) + 6) := by
  classical
  let m := Nat.clog 2 (card F + 1)
  let t := 4*m + 1
  have h : 10*m + 6 ≤ card F := numeric _ hq
  obtain ⟨s⟩ := Embedding.nonempty_of_card_le (α:=Fin t) (β:=F)
    (by rw [card_fin]; dsimp [t]; omega)
  obtain ⟨u⟩ := Embedding.nonempty_of_card_le (α:=Fin m) (β:=F)
    (by rw [card_fin]; omega)
  have hc : card F+1 ≤ 2^m := Nat.le_pow_clog (by decide) _
  obtain ⟨D⟩ := Embedding.nonempty_of_card_le (α:=Option F) (β:=Fin m → Bool)
    (by simpa)
  have hpow : card (F × F) * card (F × F) * 2 < 2^t := by
    have hlt := Nat.pow_lt_pow_left (show card F < 2^m by omega) (show 4 ≠ 0 by decide)
    rw [card_prod, show t = m*4+1 by dsimp [t]; omega, Nat.pow_succ, Nat.pow_mul]
    rw [show card F * card F * (card F * card F) = card F^4 by ring]
    exact Nat.mul_lt_mul_of_pos_right hlt (by decide)
  obtain ⟨B,hB⟩ := code (fun e i => proj e (s i)) (one_meet s (by unfold t; omega)) hpow
  let M (i : Fin t) (y : F) := if ∃ x, B i x = true then B i y else true
  have full (i : Fin t) : ∃ y, M i y = true := by
    by_cases e : ∃ x, B i x = true
    · simp [M,e]
    · exact ⟨0,by simp [M,e]⟩
  have sep : Injective (fun e i => M i (proj e (s i))) := by
    intro a b eq
    apply hB
    funext i
    by_cases e : ∃ x, B i x = true
    · simpa [M,e] using congrFun eq i
    · have all (x : F) : B i x = false := Bool.eq_false_iff.mpr (fun hx => e ⟨x,hx⟩)
      exact (all _).trans (all _).symm
  obtain ⟨c,hc'⟩ := double (mark s M D u) (mark_unique s M D u)
    (resolves s M D u full sep)
  apply bound_of_NL hc'
  simp only [Tag,card_sum,card_option,card_fin]
  dsimp [t,m]
  omega

theorem large (hq : 76 ≤ card F) : HasNL (@adj F _) (card F) := by
  obtain ⟨c,h⟩ := logarithmic hq
  apply bound_of_NL h
  rw [card_fin]
  exact numeric _ hq

#print axioms Plane.logarithmic
#print axioms Plane.large
end Plane
