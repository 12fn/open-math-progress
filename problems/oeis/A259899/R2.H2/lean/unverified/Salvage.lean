import Mathlib

/-!
# A259899: A formula for the modal height of Dyck paths

Sources: https://oeis.org/A259899, https://oeis.org/A080936, and
https://oeis.org/A265179 (the exact definition of the slope constant).
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dd7c0d0453f0a398ca3f7129edd4f71425b7d967/statements/oeis-a259899.lean (via LTS Wiki)
namespace OMA.S_oeis_a259899

/-- A path is represented by its heights at times `0, ..., 2*n`. -/
def dyckHeightCount (n height : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun path : Fin (2 * n + 1) → Fin (n + 1) =>
    (path 0).val = 0 ∧
    (path (Fin.last (2 * n))).val = 0 ∧
    (∀ i : Fin (2 * n),
      (path i.castSucc).val + 1 = (path i.succ).val ∨
      (path i.succ).val + 1 = (path i.castSucc).val) ∧
    (∀ i, (path i).val ≤ height) ∧ (∃ i, (path i).val = height))).card

/-- The least height attaining the largest count, over heights `1` to `n`. -/
noncomputable def modalHeight (n : ℕ) : ℕ :=
  sInf {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h}

/-- The function on positive reals whose maximum defines A265179. -/
noncomputable def heightDensity (x : ℝ) : ℝ :=
  x * ∑' j : ℕ,
    let a := (j : ℝ) + 1
    a ^ 2 * (2 * a ^ 2 * x ^ 2 - 3) * Real.exp (-(a ^ 2 * x ^ 2))

end OMA.S_oeis_a259899


namespace OMA.R_oeis_a259899_R2
open OMA.S_oeis_a259899

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dd7c0d0453f0a398ca3f7129edd4f71425b7d967/reductions/oeis-a259899.R2.lean#L39-L43 (via LTS Wiki)
def H2 : Prop :=
  ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
    ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋

end OMA.R_oeis_a259899_R2

open OMA.S_oeis_a259899 Finset

/-! ## Height comparisons and the first strictly winning row -/

namespace HeightSwitch

/-- Walks with a one-way edge from a+1 to a+2. -/
def J (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i = 1 then 1 else 0
  | t+1, i =>
    if 0 < i ∧ i ≤ a+b+2 then
      J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1)
    else 0

@[simp] lemma left (a b t : ℕ) : J a b t 0 = 0 := by
  cases t <;> simp [J]

lemma right (a b t i : ℕ) (hi : a+b+2 < i) : J a b t i = 0 := by
  cases t <;> simp only [J] <;> split <;> omega

lemma step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+b+2) :
    J a b (t+1) i = J a b t (i-1) + if i = a+1 then 0 else J a b t (i+1) := by
  rw [J, if_pos ⟨hi, hi'⟩]

def E (a b t : ℕ) := J a b t (a+b+2)

lemma terminal (a b t : ℕ) :
    E a b (t+2) = J a b t (a+b) + if b = 0 then 0 else E a b t := by
  unfold E
  rw [step _ _ _ _ (by omega) (by omega), if_neg (by omega), right a b (t+1) (a+b+2+1) (by omega),
    Nat.add_zero, step _ _ _ _ (by omega) (by omega)]
  simp

lemma diagonal (a b i : ℕ) (hi : i < a+b+2) : 0 < J a b i (i+1) := by
  induction i with
  | zero => simp [J]
  | succ i ih =>
    rw [step _ _ _ _ (by omega) (by omega), Nat.add_sub_cancel]
    exact Nat.add_pos_left (ih (by omega)) _

lemma terminal_pos (a b k : ℕ) (hb : 0 < b) : 0 < E a b (a+b+1+2*k) := by
  induction k with
  | zero => exact diagonal a b (a+b+1) (by omega)
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, terminal, if_neg hb.ne']
    exact Nat.add_pos_right _ ih

lemma cross {x y u v p q r s : ℕ} (A B : Prop) [Decidable A] [Decidable B]
    (h₁ : x * v ≤ y * u) (h₂ : x * s ≤ y * r)
    (h₃ : p * v ≤ q * u) (h₄ : p * s ≤ q * r) :
    (x + if A then 0 else p) * (v + if B then 0 else s) ≤
    (y + if A then 0 else q) * (u + if B then 0 else r) := by
  by_cases ha : A <;> by_cases hb : B <;>
    simp only [ha, hb, if_true, if_false, add_zero, add_mul, mul_add] <;> omega

lemma compare_space (a b x y : ℕ) (hx : y ≤ 1) (hy : x = 0 ∨ y = 0)
    (t i j : ℕ) (hij : i ≤ j) (hp : i % 2 = j % 2) :
    J a b (x+t) i * J (a+1) b (y+t) (j+1) ≤
    J (a+1) b (y+t) (i+1) * J a b (x+t) j := by
  induction t generalizing i j with
  | zero =>
    simp only [Nat.add_zero]
    rcases hy with rfl | rfl
    · by_cases hi : i = 1
      · subst i
        by_cases hj : j = 1
        · subst j; exact le_of_eq (mul_comm _ _)
        · interval_cases y <;> simp [J, show j ≠ 0 by omega, show j ≠ 1 by omega]
      · simp [J, hi]
    · by_cases hj : j = 0
      · have : i = 0 := by omega
        simp [this]
      · simp [J, hj]
  | succ t ih =>
    by_cases hi : i = 0
    · simp [hi]
    by_cases hj : a+b+2 < j
    · rw [right (a+1) b _ (j+1) (by omega), mul_zero]; omega
    by_cases he : i = j
    · subst i; exact le_of_eq (mul_comm _ _)
    simp only [← Nat.add_assoc x t 1, ← Nat.add_assoc y t 1]
    rw [step a b _ i (by omega) (by omega), step (a+1) b _ (j+1) (by omega) (by omega),
      step (a+1) b _ (i+1) (by omega) (by omega), step a b _ j (by omega) (by omega)]
    rw [show i+1-1 = i-1+1 by omega, show j+1-1 = j-1+1 by omega]
    simp only [Nat.add_right_cancel_iff]
    apply cross
    all_goals apply ih <;> omega

lemma compare_time (a b x y : ℕ) (hy : y ≤ 1) (hz : x = 0 ∨ y = 0) (t : ℕ) :
    E a b (x+t+2) * E (a+1) b (y+t) ≤ E (a+1) b (y+t+2) * E a b (x+t) := by
  have h := compare_space a b x y hy hz t (a+b) (a+b+2) (by omega) (by omega)
  rw [terminal, terminal]
  unfold E
  rw [show a+1+b = a+b+1 by omega, show a+b+1+2 = a+b+2+1 by omega]
  split <;> simp only [add_zero, add_mul] <;> nlinarith only [h]

def W (a t i : ℕ) := if i ≤ a+1 then J a 0 t i else 0

@[simp] lemma W_zero (a t : ℕ) : W a t 0 = 0 := by simp [W]

lemma W_out (a t i : ℕ) (hi : a+1 < i) : W a t i = 0 := by
  simp [W, hi.not_ge]

@[simp] lemma W_init (a i : ℕ) : W a 0 i = if i = 1 then 1 else 0 := by
  simp only [W, J]
  split <;> split <;> omega

lemma W_step (a t i : ℕ) (hi : 0 < i) (hi' : i ≤ a+1) :
    W a (t+1) i = W a t (i-1) + W a t (i+1) := by
  unfold W
  rw [if_pos hi', if_pos (show i-1 ≤ a+1 by omega), step _ _ _ _ hi (by omega)]
  split <;> split <;> first | rfl | omega

lemma J_first (a b t i : ℕ) (hi : i ≤ a+1) : J a b t i = W a t i := by
  induction t generalizing i with
  | zero => simp [J]
  | succ t ih =>
    by_cases he : i = 0
    · simp [he]
    rw [step _ _ _ _ (by omega) (by omega), W_step _ _ _ (by omega) hi, ih _ (by omega)]
    split
    · rw [W_out _ _ (i+1) (by omega)]
    · rw [ih (i+1) (by omega)]

def C (a b t i : ℕ) := ∑ k ∈ range t, W a (t-1-k) (a+1) * W b k i

@[simp] lemma C_zero (a b t : ℕ) : C a b t 0 = 0 := by simp [C]

lemma C_step (a b t i : ℕ) (hi : 0 < i) (hi' : i ≤ b+1) :
    C a b (t+1) i = C a b t (i-1) + C a b t (i+1) +
      if i = 1 then W a t (a+1) else 0 := by
  unfold C
  rw [sum_range_succ', ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k _
    rw [W_step _ _ _ hi hi', mul_add, show t+1-1-(k+1) = t-1-k by omega]
  · simp [mul_ite]

lemma J_second (a b t i : ℕ) (hi : 0 < i) :
    J a b t (a+1+i) = C a b t i := by
  induction t generalizing i with
  | zero => simp [J, C, show a+1+i ≠ 1 by omega]
  | succ t ih =>
    by_cases hb : b+1 < i
    · rw [right _ _ _ _ (by omega)]
      simp [C, W_out b _ i hb]
    rw [step _ _ _ _ (by omega) (by omega), if_neg (by omega), C_step _ _ _ _ hi (by omega),
      Nat.add_assoc (a+1) i 1, ih (i+1) (by omega)]
    split
    · subst i
      rw [Nat.add_sub_cancel, J_first _ _ _ _ le_rfl, Nat.sub_self, C_zero]
      omega
    · rw [show a+1+i-1 = a+1+(i-1) by omega, ih (i-1) (by omega)]
      omega

lemma E_swap (a b t : ℕ) : E a b t = E b a t := by
  unfold E
  rw [show a+b+2 = a+1+(b+1) by omega, show b+a+2 = b+1+(a+1) by omega,
    J_second _ _ _ _ (by omega), J_second _ _ _ _ (by omega)]
  unfold C
  rw [← sum_range_reflect (fun k => W b (t-1-k) (b+1) * W a k (a+1)) t]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [show t-1-(t-1-k) = k by omega, mul_comm]

lemma unfold_walk (h t i : ℕ) (hi : i ≤ h+2) :
    W (h+1) t i = W h t i + C h (h+1) t (h+3-i) := by
  induction t generalizing i with
  | zero => simp [C]
  | succ t ih =>
    by_cases hz : i = 0
    · subst i
      rw [W_zero, W_zero]
      simp [C, W_out (h+1) _ (h+3) (by omega)]
    rw [W_step _ _ _ (by omega) hi, C_step _ _ _ _ (by omega) (by omega),
      ih (i-1) (by omega), show h+3-(i-1) = h+3-i+1 by omega]
    by_cases ht : i = h+2
    · subst i
      rw [W_out (h+1) t (h+2+1) (by omega), W_out h (t+1) (h+2) (by omega),
        if_pos (by omega), show h+3-(h+2)-1 = 0 by omega, C_zero, show h+2-1 = h+1 by omega]
      omega
    · rw [if_neg (by omega), W_step h t i (by omega) (by omega), ih (i+1) (by omega),
        show h+3-(i+1) = h+3-i-1 by omega]
      omega

lemma W_return (h t : ℕ) :
    W (h+1) t 1 = W h t 1 + E h (h+1) t := by
  rw [unfold_walk _ _ _ (by omega)]
  unfold E
  rw [show h+(h+1)+2 = h+1+(h+2) by omega, J_second _ _ _ _ (by omega)]
  rfl

def P (n h t i : ℕ) : Finset (Fin (t+1) → Fin (n+1)) :=
  univ.filter fun p => (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h)

lemma mem_P {n h t i : ℕ} {p : Fin (t+1) → Fin (n+1)} :
    p ∈ P n h t i ↔ (p 0).val = 0 ∧ (p (Fin.last t)).val + 1 = i ∧
    (∀ k : Fin t, (p k.castSucc).val + 1 = (p k.succ).val ∨
      (p k.succ).val + 1 = (p k.castSucc).val) ∧ (∀ k, (p k).val ≤ h) := by
  simp only [P, mem_filter, mem_univ, true_and]

lemma trim {n h t i : ℕ} (p : Fin (t+1) → Fin (n+1))
    (q : Fin (t+2) → Fin (n+1)) (hq : ∀ k, q k.castSucc = p k)
    (he : (q (Fin.last (t+1))).val + 1 = i) (hi : i ≤ h+1) :
    q ∈ P n h (t+1) i ↔ p ∈ P n h t (i-1) ∪ P n h t (i+1) := by
  rw [mem_union, mem_P, mem_P, mem_P]
  have he' := he
  change (q (Fin.last t.succ)).val + 1 = i at he
  have hz := hq 0
  rw [Fin.castSucc_zero] at hz
  constructor
  · rintro ⟨h₀, _, hs, hb⟩
    have hs' := fun k : Fin t => hs k.castSucc
    simp only [Fin.succ_castSucc, hq] at hs'
    have hb' : ∀ k, (p k).val ≤ h := fun k => (hq k) ▸ hb k.castSucc
    have hl := hs (Fin.last t)
    rw [hq, Fin.succ_last] at hl
    rw [← hz]
    rcases hl with hl | hl
    · exact Or.inl ⟨h₀, by omega, hs', hb'⟩
    · exact Or.inr ⟨h₀, by omega, hs', hb'⟩
  · rintro (⟨h₀, hl, hs, hb⟩ | ⟨h₀, hl, hs, hb⟩)
    all_goals
      refine ⟨hz ▸ h₀, he, ?_, ?_⟩
      · intro k
        cases k using Fin.lastCases with
        | last => rw [hq, Fin.succ_last]; omega
        | cast k => rw [Fin.succ_castSucc, hq, hq]; exact hs k
      · intro k
        cases k using Fin.lastCases with
        | last => omega
        | cast k => rw [hq]; exact hb k

lemma P_step (n h t i : ℕ) (hn : h ≤ n) (hi : 0 < i) (hi' : i ≤ h+1) :
    #(P n h (t+1) i) = #(P n h t (i-1)) + #(P n h t (i+1)) := by
  have hd : Disjoint (P n h t (i-1)) (P n h t (i+1)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    have := (mem_P.mp hp).2.1
    have := (mem_P.mp hp').2.1
    omega
  rw [← card_union_of_disjoint hd]
  let v : Fin (n+1) := ⟨i-1, by omega⟩
  let f : (Fin (t+1) → Fin (n+1)) → Fin (t+2) → Fin (n+1) :=
    fun p => Fin.snoc (α := fun _ => Fin (n+1)) p v
  have hf (p : Fin (t+1) → Fin (n+1)) (k : Fin (t+1)) : f p k.castSucc = p k :=
    Fin.snoc_castSucc (α := fun _ => Fin (n+1)) v p k
  have hl (p : Fin (t+1) → Fin (n+1)) : (f p (Fin.last (t+1))).val + 1 = i := by
    simp only [f, Fin.snoc_last, v]
    omega
  symm
  apply card_bij (fun p _ => f p)
  · exact fun p hp => (trim p _ (hf p) (hl p) hi').mpr hp
  · intro p _ r _ he
    funext k
    simpa only [hf] using congrFun he k.castSucc
  · intro q hq
    let p := fun k : Fin (t+1) => q k.castSucc
    have he := (mem_P.mp hq).2.1
    refine ⟨p, (trim p q (fun _ => rfl) he hi').mp hq, ?_⟩
    funext k
    cases k using Fin.lastCases with
    | last => apply Fin.ext; have := hl p; omega
    | cast k => exact hf p k

lemma P_card (n h t i : ℕ) (hn : h ≤ n) : #(P n h t i) = W h t i := by
  induction t generalizing i with
  | zero =>
    rw [W_init]
    split
    next he =>
      subst i
      have hp : P n h 0 1 = {fun _ => 0} := by
        ext p
        rw [mem_P, mem_singleton]
        constructor
        · intro h
          funext k
          rw [show k = 0 by omega]
          exact Fin.ext h.1
        · rintro rfl
          simp
      rw [hp, card_singleton]
    next he =>
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨h₀,hl,_⟩ := mem_P.mp hp
      rw [show Fin.last 0 = 0 by omega] at hl
      omega
  | succ t ih =>
    by_cases hi : 0 < i ∧ i ≤ h+1
    · rw [P_step _ _ _ _ hn hi.1 hi.2, ih, ih, W_step _ _ _ hi.1 hi.2]
    · have hp : P n h (t+1) i = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨_, he, _, hb⟩ := mem_P.mp hp
        specialize hb (Fin.last (t+1))
        omega
      rw [hp, card_empty]
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · rw [W_zero]
      · rw [W_out _ _ _ (by omega)]

lemma count_E (n h : ℕ) (hn : h+1 ≤ n) :
    dyckHeightCount n (h+1) = E h (h+1) (2*n) := by
  classical
  have he : P n (h+1) (2*n) 1 = P n h (2*n) 1 ∪
      (P n (h+1) (2*n) 1).filter (fun p => ∃ i, (p i).val = h+1) := by
    ext p
    simp only [mem_union, mem_filter, mem_P]
    constructor
    · rintro ⟨h₀, hl, hs, hb⟩
      by_cases hh : ∃ i, (p i).val = h+1
      · exact .inr ⟨⟨h₀,hl,hs,hb⟩,hh⟩
      · push Not at hh
        exact .inl ⟨h₀,hl,hs,fun i => by specialize hh i; specialize hb i; omega⟩
    · rintro (⟨h₀, hl, hs, hb⟩ | ⟨hp, _⟩)
      · exact ⟨h₀, hl, hs, fun i => (hb i).trans (by omega)⟩
      · exact hp
  have hd : Disjoint (P n h (2*n) 1)
      ((P n (h+1) (2*n) 1).filter (fun p => ∃ i, (p i).val = h+1)) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨i, hpi⟩ := (mem_filter.mp hp').2
    have := (mem_P.mp hp).2.2.2 i
    omega
  have hc := congrArg Finset.card he
  rw [card_union_of_disjoint hd, P_card _ _ _ _ hn, P_card _ h _ _ (by omega), W_return] at hc
  rw [Nat.add_left_cancel hc]
  simp only [dyckHeightCount, P, filter_filter, and_assoc, Nat.succ.injEq]

lemma count_pos (n h : ℕ) (hh : 1 ≤ h) (hn : h ≤ n) : 0 < dyckHeightCount n h := by
  obtain _ | h := h
  · omega
  rw [count_E n h hn, show 2*n = h+(h+1)+1+2*(n-(h+1)) by omega]
  exact terminal_pos _ _ _ (by omega)

lemma middle_pos (n h : ℕ) (hn : h+2 ≤ n) : 0 < E (h+1) (h+1) (2*n-1) := by
  rw [show 2*n-1 = h+1+(h+1)+1+2*(n-(h+2)) by omega]
  exact terminal_pos _ _ _ (by omega)

lemma chain_ratio {x y u v p q : ℕ} (h₁ : x * v ≤ y * u) (h₂ : u * q ≤ v * p)
    (hu : 0 < u) (hv : 0 < v) : x * q ≤ y * p := by
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hu hv)
  calc
    _ = (x * v) * (u * q) := by ring
    _ ≤ (y * u) * (v * p) := Nat.mul_le_mul h₁ h₂
    _ = _ := by ring

lemma compare_next (n h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) :
    dyckHeightCount (n+1) h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount (n+1) (h+1) := by
  obtain _ | h := h
  · omega
  rw [count_E _ h (by omega), count_E _ (h+1) hn, count_E _ h (by omega),
    count_E _ (h+1) (by omega), E_swap (h+1) (h+2), E_swap (h+1) (h+2)]
  refine chain_ratio ?_ ?_ (middle_pos (n+1) h (by omega)) (middle_pos n h hn)
  · have he := compare_time h (h+1) 1 0 (by omega) (by omega) (2*n-1)
    rw [show 1+(2*n-1) = 2*n by omega, zero_add, show 2*n-1+2 = 2*(n+1)-1 by omega,
      show 2*n+2 = 2*(n+1) by omega, mul_comm (E _ _ (2*(n+1)-1))] at he
    exact he
  · have he := compare_time (h+1) (h+1) 0 1 (by omega) (by omega) (2*n-1)
    rw [show 1+(2*n-1) = 2*n by omega, zero_add, show 2*n-1+2 = 2*(n+1)-1 by omega,
      show 2*n+2 = 2*(n+1) by omega, mul_comm (E (h+1+1) _ (2*(n+1)))] at he
    exact he

theorem compare_rows (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m) :
    dyckHeightCount m h * dyckHeightCount n (h+1) ≤
    dyckHeightCount n h * dyckHeightCount m (h+1) := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have he := compare_next m h hh (by omega)
    rw [mul_comm (dyckHeightCount m h)] at he
    rw [mul_comm (dyckHeightCount n h)] at ih
    rw [mul_comm (dyckHeightCount n h)]
    exact chain_ratio he ih (count_pos m h hh (by omega))
      (count_pos m (h+1) (by omega) (by omega))

theorem higher_later (n m h : ℕ) (hh : 1 ≤ h) (hn : h+1 ≤ n) (hm : n ≤ m)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    dyckHeightCount m h < dyckHeightCount m (h+1) := by
  have hc := compare_rows n m h hh hn hm
  by_contra! he
  exact (not_lt_of_ge hc) <| calc
    _ ≤ dyckHeightCount n h * dyckHeightCount m h := Nat.mul_le_mul_left _ he
    _ = _ := mul_comm _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left hwin (count_pos _ _ hh (by omega))

theorem compare_columns (n m i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ n) (hm : n ≤ m) :
    dyckHeightCount m i * dyckHeightCount n j ≤
    dyckHeightCount n i * dyckHeightCount m j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    exact chain_ratio (ih (by omega)) (compare_rows n m j (by omega) hj hm)
      (count_pos m j (by omega) (by omega)) (count_pos n j (by omega) (by omega))

lemma mode_spec (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ modalHeight n ∧ modalHeight n ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n (modalHeight n) := by
  unfold modalHeight
  apply Nat.sInf_mem (s := {h : ℕ | 1 ≤ h ∧ h ≤ n ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ n → dyckHeightCount n k ≤ dyckHeightCount n h})
  obtain ⟨k, hk, hmax⟩ := exists_max_image (Icc 1 n) (dyckHeightCount n)
    ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  exact ⟨k, (mem_Icc.mp hk).1, (mem_Icc.mp hk).2, fun i hi hi' => hmax i (mem_Icc.mpr ⟨hi, hi'⟩)⟩

lemma mode_strict (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k < modalHeight n) :
    dyckHeightCount n k < dyckHeightCount n (modalHeight n) := by
  by_contra! h
  obtain ⟨_, hm, hmax⟩ := mode_spec n hn
  apply hkn.not_ge
  unfold modalHeight
  apply Nat.sInf_le
  exact ⟨hk, hkn.le.trans hm, fun j hj hj' => (hmax j hj hj').trans h⟩

theorem mode_mono (n m : ℕ) (hn : 1 ≤ n) (hm : n ≤ m) :
    modalHeight n ≤ modalHeight m := by
  by_contra! h
  obtain ⟨hn₁, hn₂, _⟩ := mode_spec n hn
  obtain ⟨hm₁, _, hmax⟩ := mode_spec m (hn.trans hm)
  have hc := compare_columns n m _ _ hm₁ h.le hn₂ hm
  apply (not_lt_of_ge hc)
  calc
    _ ≤ dyckHeightCount n (modalHeight m) * dyckHeightCount m (modalHeight m) :=
      Nat.mul_le_mul_left _ (hmax _ hn₁ (hn₂.trans hm))
    _ = _ := mul_comm _ _
    _ < _ := Nat.mul_lt_mul_of_pos_left (mode_strict n _ hn hm₁ h)
      (count_pos m _ hm₁ (by omega))

lemma peak (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hl : ∀ i, 1 ≤ i → i < k → dyckHeightCount n i < dyckHeightCount n (i+1))
    (hr : ∀ i, k ≤ i → i < n → dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    modalHeight n = k := by
  obtain ⟨ha, hb, hm⟩ := mode_spec n (by omega)
  rcases lt_trichotomy (modalHeight n) k with h|h|h
  · exact ((hl _ ha h).not_ge (hm _ (by omega) (by omega))).elim
  · exact h
  · have hle : ∀ i, k ≤ i → i ≤ n → dyckHeightCount n i ≤ dyckHeightCount n k := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i hi ih => exact fun hi' => (hr i hi hi').trans (ih (by omega))
    exact ((mode_strict n k (by omega) hk h).not_ge (hle _ h.le hb)).elim

/-! ## Equivalent adjacent-column tests for the floor law -/

def Switches (f : ℕ → ℕ) : Prop :=
  ∀ h : ℕ, 1 ≤ h → h < f h ∧
    dyckHeightCount (f h) h < dyckHeightCount (f h) (h+1) ∧
    (h+1 < f h → dyckHeightCount (f h-1) (h+1) ≤ dyckHeightCount (f h-1) h)

lemma win_iff {f : ℕ → ℕ} (hs : Switches f) (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ f h ≤ n := by
  obtain ⟨hf, hw, hl⟩ := hs h hh
  constructor
  · intro hwin
    by_contra! hlt
    exact (higher_later n (f h-1) h hh hn (by omega) hwin).not_ge (hl (by omega))
  · exact fun he => higher_later _ _ _ hh hf he hw

lemma mode_of_switches {f : ℕ → ℕ} (hs : Switches f)
    (n k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ n)
    (hf : ∀ i : ℕ, 1 ≤ i → i < n → (f i ≤ n ↔ i < k)) :
    modalHeight n = k := by
  apply peak n k hk hk'
  · exact fun i hi hi' => (win_iff hs n i hi (by omega)).mpr ((hf i hi (by omega)).mpr hi')
  · intro i hi hi'
    apply le_of_not_gt
    rw [win_iff hs n i (by omega) hi', hf i (by omega) hi']
    exact hi.not_gt

noncomputable def boundary (s q : ℝ) (h : ℕ) : ℕ :=
  ⌈(((h : ℝ)+2)^2-q)/s⌉₊

lemma boundary_le {s q : ℝ} (hs : 0 < s) (n h : ℕ) :
    boundary s q h ≤ n ↔ ((h : ℝ)+2)^2 ≤ s*n+q := by
  rw [boundary, Nat.ceil_le, div_le_iff₀ hs]
  constructor <;> intro <;> linarith

lemma floor_boundary {s q : ℝ} (hs : 0 < s) (n h : ℕ) (hp : 0 ≤ s*n+q) :
    boundary s q h ≤ n ↔ (h : ℤ) < ⌊Real.sqrt (s*n+q)-1⌋ := by
  rw [boundary_le hs, ← Real.le_sqrt (by positivity) hp, ← Int.add_one_le_iff, Int.le_floor]
  push_cast
  constructor <;> intro <;> linarith

lemma boundary_above {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (h : ℕ) (hh : 1 ≤ h) : h < boundary s q h := by
  rw [← not_le, boundary_le hs]
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  nlinarith

lemma boundary_incr {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq' : q ≤ 4) (h : ℕ) :
    boundary s q h < boundary s q (h+1) := by
  rw [← not_le, boundary_le hs]
  by_cases hz : boundary s q h = 0
  · rw [hz]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hh : ¬ boundary s q h ≤ boundary s q h - 1 := by omega
  rw [boundary_le hs, Nat.cast_sub (by omega), Nat.cast_one] at hh
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) h]

lemma formula_of_switches {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary s q)) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋ := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ s*n+q := by nlinarith
  have hs₀ : 0 < s := by linarith
  let m := ⌊Real.sqrt (s*n+q)-1⌋
  have hlo : (0 : ℤ) < m := by
    rw [← Int.natCast_zero, ← floor_boundary hs₀ n 0 hp, boundary_le hs₀]
    push_cast
    nlinarith
  have hhi : m ≤ n := by
    apply le_of_not_gt
    rw [← floor_boundary hs₀ n n hp]
    exact (boundary_above hs₀ hs' hq' n hn).not_ge
  have he : modalHeight n = m.toNat := by
    apply mode_of_switches ht n _ (by omega) (by omega)
    intro i hi hi'
    rw [floor_boundary hs₀ n i hp]
    omega
  exact ⟨hp, by rw [he]; exact Int.toNat_of_nonneg hlo.le⟩

lemma switches_of_formula {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq' : q ≤ 4)
    (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) :
    Switches (boundary s q) := by
  have hs₀ : 0 < s := by linarith
  have he (n i : ℕ) (hn : 1 ≤ n) : boundary s q i ≤ n ↔ i < modalHeight n := by
    rw [floor_boundary hs₀ n i (hf n hn).1, ← (hf n hn).2]
    exact_mod_cast Iff.rfl
  intro h hh
  have hlo := boundary_above hs₀ hs' hq' h hh
  have hhi := boundary_incr hs₀ hs' hq' h
  refine ⟨hlo, ?_, ?_⟩
  · have he₁ := (he (boundary s q h) h (by omega)).mp le_rfl
    have he₂ := mt (he (boundary s q h) (h+1) (by omega)).mpr hhi.not_ge
    have hwin := mode_strict _ _ (by omega) hh he₁
    rwa [show modalHeight (boundary s q h) = h+1 by omega] at hwin
  · intro hp
    have he₁ := mt (he (boundary s q h-1) h (by omega)).mpr (by omega)
    have hi := boundary_incr hs₀ hs' hq' (h-1)
    rw [Nat.sub_add_cancel hh] at hi
    have he₂ := (he (boundary s q h-1) (h-1) (by omega)).mp (by omega)
    have hw := (mode_spec (boundary s q h-1) (by omega)).2.2 (h+1) (by omega) (by omega)
    rwa [show modalHeight (boundary s q h-1) = h by omega] at hw

theorem floor_criterion {s q : ℝ} (hs : 2 ≤ s) (hs' : s ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    (∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (s*n+q)-1⌋) ↔ Switches (boundary s q) :=
  ⟨switches_of_formula hs hs' hq', fun ht => formula_of_switches hs hs' hq hq' ht⟩

theorem sufficient (K q : ℝ) (hK : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hs : 2 ≤ K^2) (hs' : K^2 ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (ht : Switches (boundary (K^2) q)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  refine ⟨K, q, -1, hK, hm, ?_⟩
  simpa only [sub_eq_add_neg] using (floor_criterion hs hs' hq hq').mpr ht

open OMA.S_oeis_a259899 Finset
open Real Filter Topology
noncomputable section

/-! ## Theta sums and the unique maximizer -/

def term (k n : ℕ) (u : ℝ) : ℝ :=
  ((n : ℝ)+1)^(2*k) * exp (-u*((n : ℝ)+1)^2)

def G (k : ℕ) (u : ℝ) := ∑' n : ℕ, term k n u

lemma term_sum (k : ℕ) {u : ℝ} (hu : 0 < u) : Summable (fun n => term k n u) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_exp_neg_nat_mul (2*k) hu)
  apply Summable.of_nonneg_of_le _ _ h
  · intro n; unfold term; positivity
  · intro n
    unfold term
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma term_deriv (k n : ℕ) (u : ℝ) :
    HasDerivAt (term k n) (-term (k+1) n u) u := by
  unfold term
  convert! (((hasDerivAt_id' u).neg.mul_const (((n : ℝ)+1)^2)).exp.const_mul
    (((n : ℝ)+1)^(2*k))) using 1
  rw [Nat.mul_add, pow_add]
  dsimp
  ring

lemma G_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (G k) (-G (k+1) u) u := by
  have hu' : u ∈ Set.Ioi (u/2) := by simp; linarith
  unfold G
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected (g := term k)
    (g' := fun n x => -term (k+1) n x) (term_sum (k+1) (half_pos hu))
    isOpen_Ioi isPreconnected_Ioi (fun n x _ => term_deriv k n x) ?_ hu'
    (term_sum k hu) hu'
  intro n x hx
  rw [norm_neg, Real.norm_of_nonneg (show 0 ≤ term (k+1) n x by unfold term; positivity)]
  unfold term
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (le_of_lt hx)) (sq_nonneg _)

lemma theta_int {u : ℝ} (hu : 0 < u) :
    ∑' n : ℤ, exp (-u*(n : ℝ)^2) = 1 + 2 * G 0 u := by
  have h : HasSum (fun n : ℕ => exp (-u*((n : ℝ)+1)^2)) (G 0 u) := by
    simpa only [G, term, mul_zero, pow_zero, one_mul] using (term_sum 0 hu).hasSum
  have h' : HasSum (fun n : ℕ => exp (-u*(n : ℝ)^2)) (G 0 u + 1) := by
    have he := (hasSum_nat_add_iff (f := fun n : ℕ => exp (-u*(n : ℝ)^2)) 1).mp
      (show HasSum _ (G 0 u) by simpa using h)
    simpa using he
  rw [show 1 + 2 * G 0 u = G 0 u + 1 + G 0 u by ring]
  apply HasSum.tsum_eq
  apply HasSum.of_nat_of_neg_add_one
  · simpa using h'
  · simpa only [Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, neg_sq] using h

lemma inversion {x : ℝ} (hx : 0 < x) :
    x * (1 + 2 * G 0 (x^2)) = √π * (1 + 2 * G 0 ((π/x)^2)) := by
  have he := Real.tsum_exp_neg_mul_int_sq (a := x^2/π) (by positivity)
  rw [show -π * (x^2/π) = -(x^2) by field_simp,
      show -π / (x^2/π) = -((π/x)^2) by field_simp,
      theta_int (by positivity), theta_int (by positivity),
      ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le] at he
  rw [he]
  field_simp

lemma density_eq {x : ℝ} (hx : 0 < x) :
    heightDensity x = 2*x^3 * G 2 (x^2) - 3*x * G 1 (x^2) := by
  unfold heightDensity G
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← ((term_sum 2 (sq_pos_of_pos hx)).mul_left _).tsum_sub
      ((term_sum 1 (sq_pos_of_pos hx)).mul_left _)]
  apply tsum_congr
  intro n
  dsimp [term]
  rw [show -x^2 * ((n : ℝ)+1)^2 = -(((n : ℝ)+1)^2*x^2) by ring]
  ring

lemma G_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k (z^2)) (-2*x * G (k+1) (x^2)) x := by
  convert! (G_deriv k (sq_pos_of_pos hx)).comp (h := fun y : ℝ => y^2) x ((hasDerivAt_id' x).pow 2) using 1
  norm_num
  ring

lemma G_inv (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z => G k ((π/z)^2)) (2*π^2/x^3 * G (k+1) ((π/x)^2)) x := by
  have hi : HasDerivAt (fun z : ℝ => π/z) (-π/x^2) x := by
    convert! (hasDerivAt_const x π).div (hasDerivAt_id' x) hx.ne' using 1
    simp
  convert! (G_deriv k (show 0 < (π/x)^2 by positivity)).comp x (hi.pow 2) using 1
  norm_num
  field_simp

lemma inversion_one {x : ℝ} (hx : 0 < x) :
    1 + 2 * G 0 (x^2) - 4*x^2 * G 1 (x^2) =
    4 * √π * π^2 / x^3 * G 1 ((π/x)^2) := by
  have ha := (hasDerivAt_id' x).fun_mul (((G_sq 0 hx).const_mul 2).const_add 1)
  have hb := (((G_inv 0 hx).const_mul 2).const_add 1).const_mul (√π)
  have he := ha.unique (hb.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using inversion hy))
  dsimp at he
  field_simp at he ⊢
  linarith

lemma density_dual {x : ℝ} (hx : 0 < x) :
    heightDensity x = √π / π^2 * ((π/x)^3 * heightDensity (π/x)) := by
  have ha := (((G_sq 0 hx).const_mul 2).const_add 1).fun_sub
    ((((hasDerivAt_id' x).pow 2).const_mul 4).fun_mul (G_sq 1 hx))
  have hb := ((hasDerivAt_const x (4 * √π * π^2)).div
    ((hasDerivAt_id' x).pow 3) (by dsimp; positivity)).fun_mul (G_inv 1 hx)
  have he := ha.unique (hb.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using inversion_one hy))
  rw [density_eq hx, density_eq (by positivity)]
  norm_num at he
  field_simp at he ⊢
  linarith

lemma G_positive (k : ℕ) {u : ℝ} (hu : 0 < u) : 0 < G k u := by
  apply (term_sum k hu).tsum_pos (i := 0)
  · intro n; unfold term; positivity
  · unfold term; positivity

lemma G_grows (k : ℕ) {u : ℝ} (hu : 0 < u) : G k u ≤ G (k+1) u := by
  refine (term_sum k hu).tsum_le_tsum ?_ (term_sum (k+1) hu)
  intro n
  unfold term
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  exact pow_le_pow_right₀ (by simp) (by omega)

lemma density_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt heightDensity
    (12*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 3 * G 1 (x^2)) x := by
  have hd := ((((hasDerivAt_id' x).pow 3).const_mul 2).fun_mul (G_sq 2 hx)).fun_sub
    (((hasDerivAt_id' x).const_mul 3).fun_mul (G_sq 1 hx))
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (show heightDensity =ᶠ[𝓝 x] fun y => 2*y^3 * G 2 (y^2) - 3*y * G 1 (y^2) from by
      filter_upwards [Ioi_mem_nhds hx] with y hy using density_eq hy)
  convert! hd using 1
  norm_num
  ring

lemma weighted_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => t^3 * heightDensity t)
      (x^3 * (18*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - 12 * G 1 (x^2))) x := by
  convert! ((hasDerivAt_id' x).pow 3).fun_mul (density_deriv hx) using 1
  norm_num [density_eq hx]
  ring

lemma tail_negative {x a c : ℝ} (hx : 0 < x) (hc : 0 < c) (h : a ≤ 4*x^2) :
    a*x^2 * G 2 (x^2) - 4*x^4 * G 3 (x^2) - c * G 1 (x^2) < 0 := by
  have hp := sq_pos_of_pos hx
  have he : a*x^2 * G 2 (x^2) ≤ (4*x^2)*x^2 * G 3 (x^2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h hp.le) (G_grows 2 hp) (G_positive 2 hp).le
      (by positivity)
  linarith only [he, mul_pos hc (G_positive 1 hp)]

lemma right_tail : StrictAntiOn heightDensity (Set.Ici (√3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x hx
    exact (density_deriv (lt_of_lt_of_le (by positivity : 0 < √3) hx)).continuousAt.continuousWithinAt
  · intro x hx
    have he : √3 ≤ x := interior_subset hx
    have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < √3) he
    rw [(density_deriv hp).deriv]
    exact tail_negative hp (by norm_num) (by linarith [(sqrt_le_iff.mp he).2])

lemma dual_tail : StrictAntiOn (fun y : ℝ => y^3 * heightDensity y) (Set.Ici (π/√2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro y hy
    have hp : 0 < y := lt_of_lt_of_le (by positivity : 0 < π/√2) hy
    exact (weighted_deriv hp).continuousAt.continuousWithinAt
  · intro y hy
    have he : π/√2 ≤ y := interior_subset hy
    have hp : 0 < y := lt_of_lt_of_le (by positivity : 0 < π/√2) he
    have hb := pow_le_pow_left₀ (by positivity) he 2
    rw [div_pow, sq_sqrt (by norm_num)] at hb
    rw [(weighted_deriv hp).deriv]
    apply mul_neg_of_pos_of_neg (by positivity)
    exact tail_negative hp (by norm_num) (by nlinarith [pi_gt_three])

lemma left_tail {x : ℝ} (hx : 0 < x) (hl : x < √2) : heightDensity x < heightDensity (√2) := by
  rw [density_dual hx, density_dual (show 0 < √2 by positivity)]
  have he : π/√2 < π/x := div_lt_div_of_pos_left pi_pos hx hl
  exact mul_lt_mul_of_pos_left (dual_tail (Set.mem_Ici.mpr le_rfl)
    (Set.mem_Ici.mpr he.le) he) (by positivity)

/-- The interval giving the correct scale is compact, and the density
    outside it is strictly below one of its endpoint values. -/
theorem scale_exists : ∃ K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    2 ≤ K^2 ∧ K^2 ≤ 3 := by
  have hle : √2 ≤ √3 := sqrt_le_sqrt (by norm_num)
  have hc : ContinuousOn heightDensity (Set.Icc (√2) (√3)) := by
    intro x hx
    exact (density_deriv (lt_of_lt_of_le (by positivity : 0 < √2) hx.1)).continuousAt.continuousWithinAt
  obtain ⟨K, ⟨hlo, hhi⟩, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle) hc
  have hk : 0 < K := lt_of_lt_of_le (by positivity : 0 < √2) hlo
  refine ⟨K, hk, ?_, (sqrt_le_iff.mp hlo).2, (le_sqrt hk.le (by norm_num)).mp hhi⟩
  intro x hx
  rcases lt_or_ge x (√2) with h|h
  · exact (left_tail hx h).le.trans (hmax ⟨le_rfl, hle⟩)
  rcases le_or_gt x (√3) with h'|h'
  · exact hmax ⟨h,h'⟩
  · exact (right_tail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h'.le) h').le.trans
      (hmax ⟨hle,le_rfl⟩)

def major (a u : ℝ) := 4 * a^4 * (u*a^2-2)^2 * exp (-u*a^2)

lemma major_start {u : ℝ} (hu : 2 ≤ u) : major 2 u ≤ 6 * exp (-u) := by
  have he : 384 ≤ exp 6 := by
    have hl : 2.71 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have hh := pow_le_pow_left₀ (by norm_num) hl 6
    rw [← exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hv : u*2^2 - 2 ≤ 6 * exp (3*(u-2)/2) := by
    linarith [add_one_le_exp (3*(u-2)/2)]
  unfold major
  calc
    _ ≤ 4 * 2^4 * (6 * exp (3*(u-2)/2))^2 * exp (-u*2^2) := by
      gcongr; linarith
    _ = 2304 * exp (-u) / exp 6 := by
      rw [mul_pow, sq (exp _), ← exp_add, ← mul_assoc, mul_assoc (4 * 2^4 * 6^2), ← exp_add,
        show 3*(u-2)/2+3*(u-2)/2 + -u*2^2 = -u-6 by ring, exp_sub]
      ring
    _ ≤ _ := by
      rw [div_le_iff₀ (exp_pos _)]
      nlinarith only [mul_le_mul_of_nonneg_left he (exp_pos (-u)).le]

lemma major_step {a u : ℝ} (ha : 2 ≤ a) (hu : 2 ≤ u) :
    major (a+1) u ≤ major a u * (1/8) := by
  have hb : a+1 ≤ 3/2*a := by linarith
  have hc : u*(a+1)^2-2 ≤ 3*(u*a^2-2) := by
    have he : 2 ≤ 3*a^2 - (a+1)^2 := by nlinarith
    nlinarith [mul_le_mul hu he (by norm_num) (by linarith)]
  have hd : exp (-u*(a+1)^2) ≤ exp (-u*a^2) / 1024 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<1024)]
    have he : 1024 ≤ exp 10 := by
      have hh := pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 10
      rw [← exp_nat_mul] at hh
      norm_num at hh
      exact hh
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    nlinarith
  have hh : 0 ≤ u*(a+1)^2-2 := by
    nlinarith [mul_le_mul hu
      (show (1 : ℝ) ≤ (a+1)^2 by nlinarith) (by norm_num) (by linarith)]
  unfold major
  calc
    _ ≤ 4 * (3/2*a)^4 * (3*(u*a^2-2))^2 * (exp (-u*a^2)/1024) := by
      gcongr
    _ ≤ _ := by
      have he : 0 ≤ a^4 * (u*a^2-2)^2 * exp (-u*a^2) := by positivity
      linarith only [he]

lemma major_bound {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    major ((n : ℝ)+2) u ≤ 6 * exp (-u) * (1/8)^n := by
  induction n with
  | zero => simpa using major_start hu
  | succ n ih =>
    rw [Nat.cast_succ, show (n : ℝ)+1+2 = n+2+1 by ring, pow_succ, ← mul_assoc]
    exact (major_step (by simp) hu).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

def curvature (u : ℝ) := 4*u^2*G 4 u - 20*u*G 3 u + 15*G 2 u
def summand (u : ℝ) (n : ℕ) :=
  4*u^2*term 4 n u - 20*u*term 3 n u + 15*term 2 n u

lemma summand_major {u : ℝ} (hu : 2 ≤ u) (n : ℕ) :
    summand u (n+1) ≤ major ((n : ℝ)+2) u := by
  unfold summand major term
  rw [Nat.cast_succ, show (n : ℝ)+1+1 = n+2 by ring]
  have hp : 0 ≤ ((n : ℝ)+2)^4 * (4*u*((n : ℝ)+2)^2+1) * exp (-u*((n : ℝ)+2)^2) := by
    have : 0 ≤ u := by linarith
    positivity
  norm_num
  rw [neg_mul] at hp
  linarith only [hp]

lemma curvature_neg {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) : curvature u < 0 := by
  have hp : 0 < u := by linarith
  have hh : HasSum (summand u) (curvature u) :=
    (((term_sum 4 hp).hasSum.mul_left (4*u^2)).sub
      ((term_sum 3 hp).hasSum.mul_left (20*u))).add ((term_sum 2 hp).hasSum.mul_left 15)
  have ht : HasSum (fun n => summand u (n+1)) (curvature u - summand u 0) := by
    rw [hasSum_nat_add_iff]
    simpa using hh
  have hb := hasSum_le (fun n => (summand_major hu n).trans (major_bound hu n)) ht
    ((hasSum_geometric_of_lt_one (r := (1:ℝ)/8) (by norm_num) (by norm_num)).mul_left
      (6 * exp (-u)))
  have he : summand u 0 ≤ -9 * exp (-u) := by
    norm_num [summand, term]
    have h : 4*u^2-20*u+15 ≤ -9 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (exp_pos (-u)).le]
  linarith [exp_pos (-u)]

lemma density_second {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv heightDensity) (2*x*curvature (x^2)) x := by
  have hd := (((((hasDerivAt_id' x).pow 2).const_mul 12).fun_mul (G_sq 2 hx)).fun_sub
    ((((hasDerivAt_id' x).pow 4).const_mul 4).fun_mul (G_sq 3 hx))).fun_sub
      ((G_sq 1 hx).const_mul 3)
  refine (show HasDerivAt (fun y => 12*y^2 * G 2 (y^2) - 4*y^4 * G 3 (y^2) - 3 * G 1 (y^2)) (2*x*curvature (x^2)) x from ?_).congr_of_eventuallyEq ?_
  · convert! hd using 1
    norm_num [curvature]
    ring
  · filter_upwards [Ioi_mem_nhds hx] with y hy using (density_deriv hy).deriv

lemma slope_strict : StrictAntiOn (deriv heightDensity) (Set.Icc (√2) (√3)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x hx
    have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < √2) hx.1
    exact (density_second hp).continuousAt.continuousWithinAt
  · intro x hx
    obtain ⟨hl, hr⟩ := (show x ∈ Set.Icc (√2) (√3) from interior_subset hx)
    have hp : 0 < x := lt_of_lt_of_le (by positivity : 0 < √2) hl
    rw [(density_second hp).deriv]
    exact mul_neg_of_pos_of_neg (by positivity)
      (curvature_neg (sqrt_le_iff.mp hl).2 ((le_sqrt hp.le (by norm_num)).mp hr))

lemma scale_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    K ∈ Set.Icc (√2) (√3) := by
  constructor
  · by_contra! he
    exact (left_tail hk he).not_ge (hm (show (0:ℝ) < √2 by positivity))
  · by_contra! he
    exact (right_tail (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr he.le) he).not_ge
      (hm (show (0:ℝ) < √3 by positivity))

theorem scale_unique : ∃! K : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K := by
  obtain ⟨K, hk, hm, _⟩ := scale_exists
  refine ⟨K, ⟨hk, hm⟩, ?_⟩
  rintro y ⟨hy, hm'⟩
  apply slope_strict.injOn (scale_range hy hm') (scale_range hk hm)
  rw [(hm'.isLocalMax (Ioi_mem_nhds hy)).deriv_eq_zero,
    (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero]

def bin (t : ℕ) (z : ℤ) : ℝ := if 0 ≤ z then t.choose z.toNat else 0

lemma bin_vanish (t : ℕ) (z : ℤ) (h : z < 0 ∨ (t : ℤ) < z) : bin t z = 0 := by
  unfold bin
  split
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rfl

lemma bin_reflect (t : ℕ) (z : ℤ) : bin t (t-z) = bin t z := by
  by_cases h : 0 ≤ z ∧ z ≤ (t : ℤ)
  · rw [bin, bin, if_pos (by omega), if_pos h.1,
      Nat.choose_symm_of_eq_add (show t = ((t : ℤ)-z).toNat + z.toNat by omega)]
  · rw [bin_vanish t _ (by omega), bin_vanish t _ (by omega)]

lemma bin_pascal (t : ℕ) (z : ℤ) : bin (t+1) z = bin t (z-1) + bin t z := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · rw [bin_vanish _ _ (.inl h), bin_vanish _ _ (.inl (by omega)), bin_vanish _ _ (.inl h)]
    simp
  · simp [bin]
  · rw [bin, bin, bin, if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show z.toNat = (z-1).toNat+1 by omega, Nat.choose_succ_succ, Nat.cast_add]

def per (t : ℕ) (L z : ℤ) : ℝ := ∑' j : ℤ, bin t (z+j*L)

lemma per_sum (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    Summable (fun j : ℤ => bin t (z+j*L)) := by
  apply summable_of_ne_finset_zero (s := Icc (-(z.natAbs : ℤ)) (t+z.natAbs : ℤ))
  intro j hj
  rw [mem_Icc] at hj
  apply bin_vanish
  rcases le_or_gt 0 j with h|h
  · have := mul_le_mul_of_nonneg_left hL h
    omega
  · have := mul_le_mul_of_nonpos_left hL h.le
    omega

lemma per_step (t : ℕ) {L : ℤ} (hL : 1 ≤ L) (z : ℤ) :
    per (t+1) L z = per t L (z-1) + per t L z := by
  unfold per
  rw [← (per_sum t hL _).tsum_add (per_sum t hL _)]
  apply tsum_congr
  intro j
  rw [bin_pascal, show z+j*L-1 = z-1+j*L by ring]

lemma per_symm (t : ℕ) (L z : ℤ) : per t L (t-z) = per t L z := by
  unfold per
  rw [← (Equiv.neg ℤ).tsum_eq (fun j => bin t (z+j*L))]
  apply tsum_congr
  intro j
  change bin t _ = bin t (z+ -j*L)
  rw [show (t : ℤ)-z+j*L = t-(z+ -j*L) by ring, bin_reflect]

lemma per_shift (t : ℕ) (L z : ℤ) : per t L (z+L) = per t L z := by
  unfold per
  rw [← (Equiv.addRight 1).tsum_eq (fun j => bin t (z+j*L))]
  apply tsum_congr
  intro j
  change bin t _ = bin t (z+(j+1)*L)
  rw [show z+L+j*L = z+(j+1)*L by ring]

lemma per_init {L z : ℤ} (hz : 0 ≤ z) (hz' : z < L) :
    per 0 L z = if z = 0 then 1 else 0 := by
  unfold per
  rw [tsum_eq_single 0]
  · simp only [zero_mul, add_zero]
    split
    · subst z; simp [bin]
    · exact bin_vanish _ _ (by omega)
  · intro j hj
    apply bin_vanish
    rcases lt_or_gt_of_ne hj with h|h
    · have := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) (show 0 ≤ L by omega)
      omega
    · have := mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ L by omega)
      omega

lemma images (a t i : ℕ) (z : ℤ) (hi : i ≤ a+2) (hz : 2*z = (t:ℤ)+i-1) :
    (W a t i : ℝ) = per t (a+2) z - per t (a+2) (z+1) := by
  induction t generalizing z i with
  | zero =>
    rw [W_init, per_init (by omega) (by omega), per_init (by omega) (by omega)]
    split_ifs <;> first | omega | norm_num
  | succ t ih =>
    by_cases h₀ : i = 0
    · subst i
      rw [W_zero, show z+1 = ((t+1 : ℕ) : ℤ)-z by omega, per_symm]
      simp
    by_cases h₁ : i = a+2
    · rw [W_out _ _ _ (by omega), show z+1 = ((t+1 : ℕ) : ℤ)-z+(a+2) by omega,
        per_shift, per_symm]
      simp
    rw [W_step _ _ _ (by omega) (by omega), Nat.cast_add,
      ih (i-1) (z-1) (by omega) (by omega), ih (i+1) z (by omega) (by omega),
      per_step t (by omega) z, per_step t (by omega) (z+1), sub_add_cancel, add_sub_cancel_right]
    ring

/-! ## Central binomial coefficients and the reflection formula -/

def B (n : ℕ) (k : ℤ) := bin (2*n) (n+k)

def diff (f : ℤ → ℝ) (k : ℤ) := f (k+1) - 2*f k + f (k-1)

lemma B_symm (n : ℕ) (k : ℤ) : B n (-k) = B n k := by
  unfold B
  rw [show (n:ℤ)+ -k = ((2*n:ℕ):ℤ) - (n+k) by omega, bin_reflect]

lemma paired {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℕ => f (↑j+1) + f (-(↑j+1))) ((∑' k, f k) - f 0) := by
  have he := hf.hasSum.nat_add_neg
  have h := (hasSum_nat_add_iff (f := fun j : ℕ => f j + f (-↑j)) 1
    (g := (∑' k, f k) - f 0)).mpr
  simp only [sum_range_one, Nat.cast_zero, neg_zero, Nat.cast_add, Nat.cast_one] at h
  apply h
  convert! he using 1
  ring

lemma reflection (a n : ℕ) :
    HasSum (fun j : ℕ => diff (B n) ((j+1 : ℤ)*(a+2)))
      (B n 0 - B n 1 - (W a (2*n) 1 : ℝ)) := by
  have hL : (1:ℤ) ≤ a+2 := by omega
  have he := (paired (per_sum (2*n) hL (n+1))).sub (paired (per_sum (2*n) hL n))
  rw [images a (2*n) 1 n (by omega) (by omega)]
  convert! he using 1
  · funext j
    let k := ((j:ℤ)+1)*(a+2)
    change diff (B n) k = bin (2*n) (n+1+k) + bin (2*n) (n+1+ -((j:ℤ)+1)*(a+2)) -
      (bin (2*n) (n+k) + bin (2*n) (n+ -((j:ℤ)+1)*(a+2)))
    rw [neg_mul]
    change diff (B n) k = bin (2*n) (n+1+k) + bin (2*n) (n+1+ -k) - (B n k + B n (-k))
    rw [show (n:ℤ)+1+k = n+(k+1) by ring, show (n:ℤ)+1+ -k = n+ -(k-1) by ring]
    change diff (B n) k = B n (k+1) + B n (-(k-1)) - (B n k + B n (-k))
    rw [B_symm, B_symm, diff]
    ring
  · simp only [B, per, zero_mul, add_zero]
    ring

lemma telescope_down (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ v ∈ range m, diff f (k-v) = (f (k+1) - f k) - (f (k-m+1) - f (k-m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, diff, Nat.cast_succ,
      show k-(m+1) = k-m-1 by ring, sub_add_cancel]
    ring

lemma telescope_up (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, (f (k+u+1) - f (k+u)) = f (k+m) - f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
    ring

lemma triangle (f : ℤ → ℝ) (k : ℤ) (m : ℕ) :
    ∑ u ∈ range m, ∑ v ∈ range m, diff f (k+u-v) =
      f (k+m) - 2*f k + f (k-m) := by
  simp_rw [telescope_down]
  rw [sum_sub_distrib, telescope_up]
  simp_rw [show ∀ u : ℕ, k+u-m = k-m+u by intro; ring]
  rw [telescope_up, sub_add_cancel]
  ring

def triangleTerm (n h j : ℕ) : ℝ :=
  ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
    diff (diff (B n)) (((j:ℤ)+1)*(h+2)+u-v)

lemma compare_sum (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (triangleTerm n (h+1))
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)) := by
  have he := ((reflection (h+2) n).sub ((reflection (h+1) n).mul_left 2)).add (reflection h n)
  rw [count_E n h (by omega), count_E n (h+1) hn]
  convert! he using 1
  · funext j
    rw [triangleTerm, triangle]
    push_cast
    rw [show ((j:ℤ)+1)*(h+1+2)+(j+1) = (j+1)*(h+2+2) by ring,
      show ((j:ℤ)+1)*(h+1+2)-(j+1) = (j+1)*(h+2) by ring]
  · rw [W_return (h+1), W_return h, Nat.cast_add, Nat.cast_add]
    ring

lemma bin_raise (t : ℕ) (z : ℤ) :
    bin t z * ((t:ℝ)+1) = bin (t+1) z * (t+1-(z:ℝ)) := by
  by_cases he : 0 ≤ z ∧ z ≤ (t:ℤ)+1
  · have ht : z.toNat ≤ t+1 := by omega
    rw [bin, bin, if_pos he.1, if_pos he.1]
    have hh := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_mul_succ_eq t z.toNat)
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_add, Nat.cast_one,
      show ((z.toNat : ℕ):ℝ) = z by exact_mod_cast Int.toNat_of_nonneg he.1] at hh
  · rw [bin_vanish t z (by omega), bin_vanish (t+1) z (by omega), zero_mul, zero_mul]

lemma bin_raise' (t : ℕ) (z : ℤ) :
    bin t (z-1) * ((t:ℝ)+1) = bin (t+1) z * (z:ℝ) := by
  rw [← bin_reflect t (z-1), bin_raise, show (t:ℤ)-(z-1) = ((t+1:ℕ):ℤ)-z by omega,
    bin_reflect]
  push_cast
  ring

/-- Backward differences, scaled by the rising factorial. -/
def delta (t : ℕ) : ℕ → ℤ → ℝ
  | 0, z => bin t z
  | k+1, z => (delta t k z - delta t k (z-1)) * ((t+k : ℕ)+1 : ℝ)

lemma delta_step {t k : ℕ} (p : ℝ → ℝ → ℝ)
    (h : ∀ z : ℤ, delta t k z = bin (t+k) z * p (t+k) (2*z-(t+k) : ℝ)) (z : ℤ) :
    delta t (k+1) z = bin (t+k+1) z *
      (((t+k:ℝ)+1-z) * p (t+k) (2*z-(t+k)) - z * p (t+k) (2*(z-1)-(t+k))) := by
  rw [delta, h, h, sub_mul, mul_right_comm, mul_right_comm (bin _ (z-1)),
    bin_raise, bin_raise']
  push_cast
  ring

lemma delta_one (t : ℕ) (z : ℤ) :
    delta t 1 z = bin (t+1) z * (-(2*(z:ℝ)-(t+1))) := by
  rw [delta, delta, delta, Nat.add_zero, sub_mul, bin_raise, bin_raise']
  ring

lemma delta_two (t : ℕ) (z : ℤ) :
    delta t 2 z = bin (t+2) z * ((2*(z:ℝ)-(t+2))^2-(t+2)) := by
  rw [delta_step (k := 1) (fun _ x => -x) (by simpa using delta_one t)]
  push_cast
  ring

lemma delta_three (t : ℕ) (z : ℤ) :
    delta t 3 z = bin (t+3) z *
      (-(2*(z:ℝ)-(t+3))^3+(3*(t+3)-2)*(2*z-(t+3))) := by
  rw [delta_step (k := 2) (fun N x => x^2-N) (by simpa using delta_two t)]
  push_cast
  ring

lemma delta_four (t : ℕ) (z : ℤ) :
    delta t 4 z = bin (t+4) z * ((2*(z:ℝ)-(t+4))^4 -
      (6*(t+4)-8)*(2*z-(t+4))^2 + 3*(t+4)*(t+2)) := by
  rw [delta_step (k := 3) (fun N x => -x^3+(3*N-2)*x) (by simpa using delta_three t)]
  push_cast
  ring

def normFactor (n : ℕ) : ℝ := (2*n+1 : ℝ)*(2*n+2)*(2*n+3)*(2*n+4)

def quartic (n : ℕ) (k : ℤ) : ℝ :=
  16*(k:ℝ)^4 - 4*(6*(2*n+4)-8)*k^2 + 3*(2*n+4)*(2*n+2)

lemma delta_diff (n : ℕ) (k : ℤ) :
    delta (2*n) 4 (n+k+2) = normFactor n * diff (diff (B n)) k := by
  simp only [delta, diff, B, normFactor]
  push_cast
  ring_nf

lemma fourth (n : ℕ) (k : ℤ) :
    normFactor n * diff (diff (B n)) k = B (n+2) k * quartic n k := by
  rw [← delta_diff, delta_four, B, quartic, show 2*(n+2) = 2*n+4 by omega,
    show ((n+2:ℕ):ℤ)+k = n+k+2 by omega]
  push_cast
  ring

def weighted (n h j : ℕ) : ℝ :=
  ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
    let k : ℤ := ((j:ℤ)+1)*(h+2)+u-v
    B (n+2) k * quartic n k

lemma compare_weighted (n h : ℕ) (hn : h+2 ≤ n) :
    HasSum (weighted n (h+1))
      (normFactor n * ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2))) := by
  convert! (compare_sum n h hn).mul_left (normFactor n) using 1
  funext j
  simp only [weighted, triangleTerm, mul_sum, fourth]

def width (n : ℕ) : ℝ := n+5/2
def ratio (n k : ℕ) : ℝ := B (n+2) k / B (n+2) 0
def qarg (m k : ℝ) := k^2/m
/-! ## Uniform exponential approximation to a binomial ratio -/

def loss (m k : ℝ) := qarg m k + (qarg m k)^2/(6*m) - qarg m k/(12*m^2)
def gap (m k : ℝ) := (k+1/2)/m

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

lemma B_nonneg (n : ℕ) (k : ℤ) : 0 ≤ B n k := by
  unfold B bin
  split <;> positivity

lemma B_pos (n : ℕ) : 0 < B n 0 := by
  rw [B, add_zero, bin, if_pos (by omega), Int.toNat_natCast]
  exact_mod_cast Nat.choose_pos (by omega : n ≤ 2*n)

lemma ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k :=
  div_nonneg (B_nonneg _ _) (B_pos _).le

@[simp] lemma ratio_zero (n : ℕ) : ratio n 0 = 1 := by
  simp [ratio, (B_pos (n+2)).ne']

lemma B_next (n k : ℕ) :
    B n (k+1) * (n+1+(k:ℝ)) = B n k * (n-(k:ℝ)) := by
  unfold B
  have h₁ := bin_raise (2*n) ((n:ℤ)+(k+1))
  have h₂ := bin_raise' (2*n) ((n:ℤ)+(k+1))
  rw [show (n:ℤ)+(k+1)-1 = n+k by ring] at h₂
  push_cast at h₁ h₂
  apply mul_right_cancel₀ (show (2*(n:ℝ)+1) ≠ 0 by positivity)
  linear_combination (n+1+(k:ℝ)) * h₁ - (n-(k:ℝ)) * h₂

lemma ratio_step (n k : ℕ) :
    ratio n (k+1) = ratio n k * ((1 - gap (width n) k)/(1 + gap (width n) k)) := by
  have he := B_next (n+2) k
  rw [ratio, ratio, Nat.cast_succ]
  push_cast at he
  unfold gap width
  field_simp [(B_pos (n+2)).ne']
  linarith only [he]

lemma loss_step (m k : ℝ) (hm : 0 < m) :
    loss m (k+1) = loss m k + (2 * gap m k + 2 * (gap m k)^3/3) := by
  unfold loss qarg gap
  field_simp
  ring

lemma ratio_exp {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) = exp (-log ((1+v)/(1-v))) := by
  rw [exp_neg, exp_log (div_pos (by linarith) (by linarith)), inv_div]

lemma step_upper {v : ℝ} (hv : 0 ≤ v) (hv' : v < 1) :
    (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3)) := by
  rw [ratio_exp hv hv', exp_le_exp]
  have he := Real.sum_range_le_log_div hv hv' 2
  norm_num [sum_range_succ] at he
  linarith

lemma step_lower {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3)-3*v^5) ≤ (1-v)/(1+v) := by
  rw [ratio_exp hv (by linarith), exp_le_exp]
  have he := Real.log_div_le_sum_range_add hv (by linarith) 2
  norm_num [sum_range_succ] at he
  have hb : 2*(v^5/(1-v^2)) ≤ 3*v^5 := by
    rw [← mul_div_assoc, div_le_iff₀ (by nlinarith : 0 < 1-v^2)]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ 3*(1-v^2) by nlinarith)
      (show 0 ≤ v^5 by positivity)]
  linarith

lemma ratio_upper (n k : ℕ) : ratio n k ≤ exp (-loss (width n) k) := by
  have hm := width_pos n
  induction k with
  | zero => simp [loss, qarg]
  | succ k ih =>
    rw [ratio_step, Nat.cast_succ, loss_step _ _ hm, neg_add, exp_add]
    have hv : 0 ≤ gap (width n) k := by unfold gap; positivity
    by_cases hl : gap (width n) k < 1
    · exact mul_le_mul ih (step_upper hv hl) (div_nonneg (by linarith) (by linarith))
        (exp_pos _).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (ratio_nonneg n k)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))).trans (by positivity)

lemma fifth (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^6/m^5 + 3*(gap m k)^5 ≤ 3*(k+1)^6/m^5 := by
  unfold gap
  rw [div_pow, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := pow_le_pow_left₀ (by positivity) (show k+1/2 ≤ k+1 by linarith) 5
  linarith only [he, mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hk (show k ≤ k+1 by linarith) 5) hk]

lemma ratio_lower (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss (width n) k - 3*(k:ℝ)^6/(width n)^5) ≤ ratio n k := by
  have hm := width_pos n
  induction k with
  | zero => simp [loss, qarg]
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    rw [ratio_step, Nat.cast_succ, loss_step _ _ hm]
    have hv : 0 ≤ gap (width n) k := by unfold gap; positivity
    have hv' : gap (width n) k ≤ 1/2 := by
      rw [gap, div_le_iff₀ hm]; linarith
    refine le_trans ?_ (mul_le_mul (ih (by linarith)) (step_lower hv hv')
      (exp_pos _).le (ratio_nonneg _ _))
    rw [← exp_add, exp_le_exp]
    linarith only [fifth _ _ hm (Nat.cast_nonneg (α := ℝ) k)]

lemma exp_upper {d : ℝ} (hd : 0 ≤ d) : exp (-d) ≤ 1-d+d^2 := by
  rcases le_or_gt d 1 with h|h
  · have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (show |-d| ≤ 1 by rwa [abs_neg, abs_of_nonneg hd]))).2
    linarith
  · exact (Real.exp_le_one_iff.mpr (by linarith : -d ≤ 0)).trans (by nlinarith)

lemma loss_bounds (m : ℝ) (hm : 0 < m) (k : ℕ) :
    0 ≤ loss m k - qarg m k ∧ loss m k - qarg m k ≤ (qarg m k)^2/(6*m) := by
  have hp : 0 ≤ qarg m k := div_nonneg (sq_nonneg _) hm.le
  constructor
  · unfold loss qarg
    field_simp
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      have h := pow_le_pow_right₀ hk' (by decide : 2 ≤ 4)
      nlinarith
  · unfold loss
    linarith [show 0 ≤ qarg m k / (12*m^2) by positivity]

def errorPoly (p : ℝ) := p/12+16*p^2+3*p^3+p^4/36

lemma bin_error_hi (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) * (1-p^2/(6*m) + errorPoly p/m^2) := by
  have hm' : 0 < m := hm.symm ▸ width_pos n
  have hp' : 0 ≤ p := by rw [hp, qarg]; positivity
  have hu := ratio_upper n k
  rw [← hm, show -loss m k = -p + -(loss m k - p) by ring, exp_add] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  have hd := loss_bounds m hm' k
  rw [← hp] at hd
  refine (exp_upper hd.1).trans ?_
  have hs := pow_le_pow_left₀ hd.1 hd.2 2
  refine (add_le_add (le_refl _) hs).trans ?_
  rw [loss, ← hp, errorPoly]
  field_simp
  linarith only [sq_nonneg p, show 0 ≤ p^3 by positivity]

lemma bin_error_lo (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    exp (-p) * (1-p^2/(6*m) - errorPoly p/m^2) ≤ ratio n k := by
  have hm' : 0 < m := hm.symm ▸ width_pos n
  have hp' : 0 ≤ p := by rw [hp, qarg]; positivity
  by_cases hk : 2*(k:ℝ) ≤ m
  · have hl := ratio_lower n k (by rwa [← hm])
    rw [← hm, show -loss m k - 3*(k:ℝ)^6/m^5 = -p + (p-loss m k-3*p^3/m^2) by
      rw [hp, qarg]; field_simp; ring, exp_add] at hl
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (add_one_le_exp _))
      (exp_pos _).le) hl
    rw [loss, ← hp, errorPoly]
    field_simp
    nlinarith [sq_nonneg (p^2)]
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_) (ratio_nonneg n k)
    have hb : m ≤ 4*p := by
      rw [hp, qarg, ← mul_div_assoc, le_div_iff₀ hm']
      nlinarith
    have he : 1 ≤ errorPoly p / m^2 := by
      rw [le_div_iff₀ (by positivity), errorPoly]
      nlinarith [pow_le_pow_left₀ hm'.le hb 2, show 0 ≤ p^3 by positivity, sq_nonneg (p^2)]
    linarith [show 0 ≤ p^2/(6*m) by positivity]

lemma bin_error (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    |ratio n k - exp (-p)*(1-p^2/(6*m))| ≤ exp (-p) * (errorPoly p/m^2) := by
  rw [abs_le]
  constructor <;> linarith only [bin_error_hi n k m p hm hp, bin_error_lo n k m p hm hp]

def pol (p : ℝ) := 4*p^2-12*p+3
def lin (p : ℝ) := 14*p-6
def leading (p : ℝ) := exp (-p) * pol p
def corr (p : ℝ) := exp (-p) * (lin p - p^2*pol p/6)
def kernel (n k : ℕ) := ratio n k * (quartic n k / (4 * (width n)^2))

lemma kernel_eq (n k : ℕ) (m p : ℝ) (hm : m = width n) (hp : p = qarg m k) :
    kernel n k = ratio n k * (pol p + lin p/m + 9/(4*m^2)) := by
  rw [kernel, ← hm, hp, pol, lin, qarg, quartic]
  push_cast
  subst m
  unfold width
  field_simp
  ring

lemma pol_bound {p A : ℝ} (hA : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A) :
    |pol p| ≤ 20*A^2 ∧ |lin p| ≤ 20*A ∧ errorPoly p ≤ 20*A^4 := by
  have ht := pow_le_pow_left₀ hp hp' 2
  have ha : A ≤ A^2 := by nlinarith
  have h₂ : A^2 ≤ A^4 := pow_le_pow_right₀ hA (by decide)
  have h₃ := (pow_le_pow_left₀ hp hp' 3).trans (pow_le_pow_right₀ hA (by decide : 3 ≤ 4))
  have h₄ := pow_le_pow_left₀ hp hp' 4
  unfold pol lin errorPoly
  rw [abs_le, abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> nlinarith

lemma ratio_le (n k : ℕ) {m p : ℝ} (hm : m = width n) (hp : p = qarg m k) :
    ratio n k ≤ exp (-p) := by
  subst p m
  exact (ratio_upper n k).trans (exp_le_exp.mpr (neg_le_neg (sub_nonneg.mp
    (loss_bounds _ (width_pos n) k).1)))

lemma ratio_scaled (n k : ℕ) {m p A : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) :
    |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) ∧
    |m * (ratio n k - exp (-p))| ≤ exp (-p) * (21*A^4) := by
  have hm' : 1 ≤ m := by rw [hm, width]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hmp : 0 < m := by linarith
  have hpp : 0 ≤ p := by rw [hp, qarg]; positivity
  have he := bin_error n k m p hm hp
  have hs : |m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))| ≤ exp (-p) * (20*A^4) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
    rw [show m^2 * (exp (-p) * (errorPoly p/m^2)) = exp (-p)*errorPoly p by field_simp]
    exact mul_le_mul_of_nonneg_left (pol_bound hA hpp hp').2.2 (exp_pos _).le
  refine ⟨hs, ?_⟩
  rw [show m * (ratio n k - exp (-p)) = m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m)))/m -
    exp (-p)*p^2/6 by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos hmp, abs_of_nonneg (by positivity : 0 ≤ exp (-p)*p^2/6)]
  have he' := (div_le_self (abs_nonneg _) hm').trans hs
  have ht := (pow_le_pow_left₀ hpp hp' 2).trans (pow_le_pow_right₀ hA (by decide : 2 ≤ 4))
  linarith only [he', mul_le_mul_of_nonneg_left ht (exp_pos (-p)).le,
    show 0 ≤ exp (-p)*p^2 by positivity]

lemma kernel_bound (n k : ℕ) {m p A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hM : exp (-p) ≤ M) :
    |kernel n k - (leading p + corr p/m)| ≤ 1000*A^6*M/m^2 := by
  have hmp : 0 < m := hm.symm ▸ width_pos n
  have hpp : 0 ≤ p := by rw [hp, qarg]; positivity
  have hAp : 0 < A := by linarith
  have hMp : 0 < M := lt_of_lt_of_le (exp_pos _) hM
  obtain ⟨h₁,h₂⟩ := ratio_scaled n k hm hp hA hp'
  obtain ⟨h₃,h₄,_⟩ := pol_bound hA hpp hp'
  have h₅ := (ratio_le n k hm hp).trans hM
  rw [le_div_iff₀ (by positivity : 0 < m^2), mul_comm, ← abs_of_nonneg (sq_nonneg m)]
  rw [← abs_mul]
  rw [show m^2 * (kernel n k - (leading p + corr p/m)) =
      m^2 * (ratio n k - exp (-p)*(1-p^2/(6*m))) * pol p +
      m * (ratio n k - exp (-p)) * lin p + ratio n k * (9/4) by
    rw [kernel_eq n k m p hm hp, leading, corr]
    field_simp
    ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul _ (pol p), abs_mul _ (lin p), abs_of_nonneg
    (show 0 ≤ ratio n k * (9/4) by have := ratio_nonneg n k; positivity)]
  calc
    _ ≤ M * (20*A^4)*(20*A^2) + M*(21*A^4)*(20*A) + M*(9/4) := by
      refine add_le_add (add_le_add ?_ ?_) (by gcongr)
      · exact mul_le_mul (h₁.trans (by gcongr)) h₃ (abs_nonneg _) (by positivity)
      · exact mul_le_mul (h₂.trans (by gcongr)) h₄ (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by decide : 5 ≤ 6)) hMp.le,
        mul_le_mul_of_nonneg_left (one_le_pow₀ hA (n := 6)) hMp.le, hMp]

def lead1 (p : ℝ) := exp (-p) * (-4*p^2+20*p-15)
def lead2 (p : ℝ) := exp (-p) * (4*p^2-28*p+35)
def lead3 (p : ℝ) := exp (-p) * (-4*p^2+36*p-63)
def lead4 (p : ℝ) := exp (-p) * (4*p^2-44*p+99)
def corr1 (p : ℝ) := exp (-p) * (2/3*p^4-14/3*p^3+13/2*p^2-15*p+20)
def corr2 (p : ℝ) := exp (-p) * (-2/3*p^4+22/3*p^3-41/2*p^2+28*p-35)

lemma quad_der (a b c p : ℝ) :
    HasDerivAt (fun x => exp (-x) * (a*x^2+b*x+c))
      (exp (-p) * (-a*p^2+(2*a-b)*p+(b-c))) p := by
  have h := hasDerivAt_id' p
  convert! h.neg.exp.fun_mul ((((h.pow 2).const_mul a).fun_add
    (h.const_mul b)).add_const c) using 1
  norm_num
  ring

lemma lead_der1 (p : ℝ) : HasDerivAt leading (lead1 p) p := by
  convert! quad_der 4 (-12) 3 p using 1
  · ext x; unfold leading pol; ring
  · unfold lead1; ring

lemma lead_der2 (p : ℝ) : HasDerivAt lead1 (lead2 p) p := by
  convert! quad_der (-4) 20 (-15) p using 1
  · unfold lead2; ring

lemma lead_der3 (p : ℝ) : HasDerivAt lead2 (lead3 p) p := by
  convert! quad_der 4 (-28) 35 p using 1
  · ext x; unfold lead2; ring
  · unfold lead3; ring

lemma lead_der4 (p : ℝ) : HasDerivAt lead3 (lead4 p) p := by
  convert! quad_der (-4) 36 (-63) p using 1
  · unfold lead4; ring

lemma corr_der1 (p : ℝ) : HasDerivAt corr (corr1 p) p := by
  have h := hasDerivAt_id' p
  convert! (quad_der 0 14 (-6) p).fun_sub
    ((((h.pow 2).fun_mul (lead_der1 p))).div_const 6) using 1
  · ext x; simp only [corr, lin, leading, Pi.pow_apply]; ring
  · norm_num [corr1, leading, lead1, pol]
    ring

lemma corr_der2 (p : ℝ) : HasDerivAt corr1 (corr2 p) p := by
  have h := hasDerivAt_id' p
  convert! h.neg.exp.fun_mul ((((((h.pow 4).const_mul (2/3)).fun_sub
    ((h.pow 3).const_mul (14/3))).fun_add ((h.pow 2).const_mul (13/2))).fun_sub
      (h.const_mul 15)).add_const 20) using 1
  norm_num [corr2]
  ring

lemma lead_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |lead2 p| ≤ 200*A^2*M ∧ |lead3 p| ≤ 200*A^2*M ∧ |lead4 p| ≤ 200*A^2*M := by
  have h := pow_le_pow_left₀ hp hp' 2
  have hh : A ≤ A^2 := by nlinarith
  rw [lead2, lead3, lead4, abs_mul, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    mul_comm (200*A^2)]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply mul_le_mul he _ (abs_nonneg _) ((exp_pos _).le.trans he)
    rw [abs_le]
    constructor <;> linarith [sq_nonneg p]

lemma corr_bounds {A M p : ℝ} (ha : 1 ≤ A) (hp : 0 ≤ p) (hp' : p ≤ A)
    (he : exp (-p) ≤ M) :
    |corr1 p| ≤ 100*A^4*M ∧ |corr2 p| ≤ 100*A^4*M := by
  have h₁ : A ≤ A^4 := by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 4)
  have h₂ := (pow_le_pow_left₀ hp hp' 2).trans (pow_le_pow_right₀ ha (by decide : 2 ≤ 4))
  have h₃ := (pow_le_pow_left₀ hp hp' 3).trans (pow_le_pow_right₀ ha (by decide : 3 ≤ 4))
  have h₄ := pow_le_pow_left₀ hp hp' 4
  rw [corr1, corr2, abs_mul, abs_mul, abs_of_pos (exp_pos _), mul_comm (100*A^4)]
  constructor
  all_goals
    apply mul_le_mul he _ (abs_nonneg _) ((exp_pos _).le.trans he)
    rw [abs_le]
    constructor <;> linarith [sq_nonneg p, pow_nonneg hp 3, pow_nonneg hp 4]

lemma center_bound {p z x : ℝ} (hx : x ∈ Set.uIcc z p) : |p-x| ≤ |p-z| := by
  rw [Set.mem_uIcc] at hx
  rcases hx with h|h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith

def cubic (z d : ℝ) :=
  leading z + lead1 z*d + lead2 z*d^2/2 + lead3 z*d^3/6

lemma cubic_der (p t : ℝ) :
    HasDerivAt (fun x => cubic x (p-x)) (lead4 t*(p-t)^3/6) t := by
  have h := (hasDerivAt_id' t).const_sub p
  have hh := (((lead_der1 t).fun_add ((lead_der2 t).fun_mul h)).fun_add
    (((lead_der3 t).fun_mul (h.pow 2)).div_const 2)).fun_add
      (((lead_der4 t).fun_mul (h.pow 3)).div_const 6)
  convert! hh using 1
  simp only [Pi.pow_apply]
  ring

lemma taylor_lead {p z F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ x ∈ Set.uIcc z p, |lead4 x| ≤ F) :
    |leading p - cubic z (p-z)| ≤ F*(p-z)^4 := by
  have ht : ∀ x ∈ Set.uIcc z p, ‖lead4 x*(p-x)^3/6‖ ≤ F*|p-z|^3 := by
    intro x hx
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    exact (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 6)).trans
      (mul_le_mul (hb x hx) (pow_le_pow_left₀ (abs_nonneg _) (center_bound hx) 3) (by positivity) hF)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (cubic_der p x).hasDerivWithinAt) ht (convex_uIcc z p)
    Set.left_mem_uIcc Set.right_mem_uIcc
  have h₀ : cubic p (p-p) = leading p := by simp [cubic]
  rw [Real.norm_eq_abs, h₀, Real.norm_eq_abs, mul_assoc, ← pow_succ, Even.pow_abs (by decide : Even 4)] at he
  exact he

lemma linear_der (p t : ℝ) :
    HasDerivAt (fun x => corr x + corr1 x*(p-x)) (corr2 t*(p-t)) t := by
  convert! (corr_der1 t).fun_add ((corr_der2 t).fun_mul ((hasDerivAt_id' t).const_sub p)) using 1
  ring

lemma taylor_corr {p z F : ℝ} (hF : 0 ≤ F) (hb : ∀ x ∈ Set.uIcc z p, |corr2 x| ≤ F) :
    |corr p - (corr z + corr1 z*(p-z))| ≤ F*(p-z)^2 := by
  have ht : ∀ x ∈ Set.uIcc z p, ‖corr2 x*(p-x)‖ ≤ F*|p-z| := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb x hx) (center_bound hx) (abs_nonneg _) hF
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (linear_der p x).hasDerivWithinAt) ht (convex_uIcc z p)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [Real.norm_eq_abs, sub_self, mul_zero, add_zero, mul_assoc, ← sq, sq_abs] using he

lemma kernel_taylor (n k : ℕ) {m p z A M : ℝ} (hm : m = width n) (hp : p = qarg m k)
    (hA : 1 ≤ A) (hp' : p ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A)
    (hM : exp (-p) ≤ M) (hzM : exp (-z) ≤ M) (hd : (p-z)^2 ≤ 4*A^2/m) :
    |kernel n k - (cubic z (p-z) + (corr z + corr1 z*(p-z))/m)| ≤ 5000*A^6*M/m^2 := by
  have hmp : 0 < m := hm.symm ▸ width_pos n
  have hpp : 0 ≤ p := by rw [hp, qarg]; positivity
  have hAp : 0 < A := by linarith
  have hMp : 0 < M := lt_of_lt_of_le (exp_pos _) hM
  have hb (x : ℝ) (hx : x ∈ Set.uIcc z p) : 0 ≤ x ∧ x ≤ A ∧ exp (-x) ≤ M := by
    rw [Set.mem_uIcc] at hx
    rcases hx with ⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨hz.trans h, h'.trans hp', (exp_le_exp.mpr (neg_le_neg h)).trans hzM⟩
    · exact ⟨hpp.trans h, h'.trans hz', (exp_le_exp.mpr (neg_le_neg h)).trans hM⟩
  have ht := taylor_lead (p := p) (z := z) (show 0 ≤ 200*A^2*M by positivity) (fun x hx =>
    (lead_bounds hA (hb x hx).1 (hb x hx).2.1 (hb x hx).2.2).2.2)
  have hu := taylor_corr (p := p) (z := z) (show 0 ≤ 100*A^4*M by positivity) (fun x hx =>
    (corr_bounds hA (hb x hx).1 (hb x hx).2.1 (hb x hx).2.2).2)
  have hv := kernel_bound n k hm hp hA hp' hM
  have ht' : |leading p - cubic z (p-z)| ≤ 3200*A^6*M/m^2 := by
    rw [show (p-z)^4 = ((p-z)^2)^2 by ring] at ht
    refine ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hd 2)
      (by positivity)).trans_eq ?_)
    ring
  have hu' : |(corr p - (corr z + corr1 z*(p-z)))/m| ≤ 400*A^6*M/m^2 := by
    rw [abs_div, abs_of_pos hmp]
    refine (div_le_div_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left hd
      (by positivity))) hmp.le).trans_eq ?_
    ring
  have he : 0 ≤ A^6*M/m^2 := by positivity
  rw [abs_le] at hv ht' hu' ⊢
  constructor <;> simp only [sub_div, add_div, mul_div_assoc] at * <;> linarith

def approx (z m d : ℝ) := cubic z d + (corr z + corr1 z*d)/m

def localTerm (z m b r : ℝ) :=
  leading z + (lead1 z*b + lead2 z*r/2 + corr z)/m

lemma avg_eq {z m b c r t : ℝ} (hm : 0 < m) (he : m^2*c^2 = m*r + t) :
    (approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r =
    (lead2 z * (b^2+t)/2 + lead3 z * b * (b^2/m + 3*m*c^2)/6 + corr1 z*b)/m^2 := by
  unfold approx cubic localTerm
  field_simp
  linear_combination 12*m * lead2 z * he

lemma avg_bound {z m b c r t A M : ℝ} (hm : 1 ≤ m) (he : m^2*c^2 = m*r+t)
    (ha : 1 ≤ A) (hz : 0 ≤ z) (hz' : z ≤ A) (hM : exp (-z) ≤ M)
    (hb : |b| ≤ A) (hc : m*c^2 ≤ A^2) (ht : |t| ≤ A^2) :
    |(approx z m (b/m+c) + approx z m (b/m-c))/2 - localTerm z m b r| ≤
      1000*A^6*M/m^2 := by
  have hm' : 0 < m := by linarith
  have ha' : 0 < A := by linarith
  have hmM : 0 < M := lt_of_lt_of_le (exp_pos _) hM
  obtain ⟨h₂,h₃,_⟩ := lead_bounds ha hz hz' hM
  have h₁ := (corr_bounds ha hz hz' hM).1
  have hb' : b^2 ≤ A^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hd : |b^2+t| ≤ 2*A^2 := by
    rw [abs_le] at ht ⊢
    constructor <;> linarith [sq_nonneg b]
  have hf : |b^2/m + 3*m*c^2| ≤ 4*A^2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ b^2/m + 3*m*c^2)]
    linarith only [hc, (div_le_self (sq_nonneg _) hm).trans hb']
  rw [avg_eq hm' he, abs_div, abs_of_pos (sq_pos_of_pos hm')]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos (by norm_num : (0:ℝ)<6)]
  calc
    _ ≤ 200*A^2*M * (2*A^2)/2 + 200*A^2*M*A * (4*A^2)/6 + 100*A^4*M*A := by
      gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 4 ≤ 6)) hmM.le,
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (by decide : 5 ≤ 6)) hmM.le,
        show 0 ≤ A^6*M by positivity]

structure Window (s m L : ℝ) : Prop where
  sl : 2 ≤ s
  sr : s ≤ 3
  ml : 25 ≤ m
  ll : 0 ≤ L
  near : |L^2-s*m| ≤ 8

def radius (a : ℝ) := 10*a^2
def weight (a : ℝ) := exp (-(a^2))
def drift (s m L a r : ℝ) := a^2*(L^2-s*m)+r^2
def tilt (m L a r : ℝ) := 2*a*L*r/m

variable {s m L a r : ℝ}

lemma Window.square (h : Window s m L) :
    2*m-8 ≤ L^2 ∧ L^2 ≤ 4*m ∧ 1 ≤ L := by
  obtain ⟨hs,hs',hm,hl,hw⟩ := h
  rw [abs_le] at hw
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma radius_ge (ha : 1 ≤ a) : 1 ≤ radius a := by unfold radius; nlinarith

lemma center_range (h : Window s m L) (_ha : 1 ≤ a) :
    0 ≤ a^2*s ∧ a^2*s ≤ radius a ∧ exp (-(a^2*s)) ≤ weight a := by
  unfold radius weight
  rw [exp_le_exp]
  have := mul_le_mul_of_nonneg_left h.sl (sq_nonneg a)
  have := mul_le_mul_of_nonneg_left h.sr (sq_nonneg a)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma arg_range (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ radius a := by
  have hm : 0 < m := by linarith [h.ml]
  have hl := h.square
  have ha' : 0 ≤ a := by linarith
  rw [abs_le] at hr
  rw [qarg, radius, le_div_iff₀ hm, div_le_iff₀ hm]
  constructor
  · have he : m ≤ (L-1)^2 := by nlinarith [sq_nonneg (L-4), h.ml]
    refine (mul_le_mul_of_nonneg_left he (sq_nonneg a)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha' (by linarith)) (by linarith) 2
  · have he : (L+1)^2 ≤ 10*m := by nlinarith [sq_nonneg (L-1), h.ml]
    have hp : 0 ≤ a*L+r := by nlinarith
    refine (pow_le_pow_left₀ hp (show a*L+r ≤ a*(L+1) by linarith) 2).trans ?_
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg a)]

lemma geom_bounds (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    |drift s m L a r| ≤ radius a ∧ m*(tilt m L a r)^2 ≤ (radius a)^2 ∧
    |4*a^2*(L^2-s*m)*r^2| ≤ (radius a)^2 := by
  have hr' : r^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hm : 0 < m := by linarith [h.ml]
  have hw := h.near
  unfold drift radius tilt
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at hw ⊢
    constructor <;> linarith [mul_le_mul_of_nonneg_left hw.1 (sq_nonneg a),
      mul_le_mul_of_nonneg_left hw.2 (sq_nonneg a), sq_nonneg r]
  · have he := mul_le_mul h.square.2.1 hr' (sq_nonneg r) (by positivity)
    field_simp
    linarith [show 0 ≤ m*a^2 by positivity,
      show 0 ≤ a^4*m by positivity]
  · rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 4*a^2 by positivity), abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ 4*a^2*8*a^2 := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ a^4 by positivity]

lemma deviation (h : Window s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    (drift s m L a r/m + tilt m L a r)^2 ≤ 4*(radius a)^2/m := by
  obtain ⟨hb,hc,_⟩ := geom_bounds h ha hr
  have hm : 0 < m := by linarith [h.ml]
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hb'
  have he : (drift s m L a r/m)^2 ≤ (radius a)^2/m := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_right hb' (sq_nonneg m)).trans (div_le_div_of_nonneg_left (sq_nonneg _) hm (by nlinarith [h.ml]))
  have hf := (le_div_iff₀ hm).mpr (show (tilt m L a r)^2*m ≤ (radius a)^2 by linarith)
  rw [mul_div_assoc]
  linarith only [he, hf, sq_nonneg (drift s m L a r/m - tilt m L a r)]

lemma kernel_window {n k : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*weight a/m^2 := by
  have hp : 0 < m := by linarith [h.ml]
  have he : qarg m (a*L+r) - a^2*s = drift s m L a r/m + tilt m L a r := by
    unfold qarg drift tilt
    field_simp
    ring
  rw [← he, approx]
  obtain ⟨h₁,h₂,h₃⟩ := center_range h ha
  exact kernel_taylor n k hm (by rw [hk]) (radius_ge ha) (arg_range h ha hr).2 h₁ h₂
    (exp_le_exp.mpr (neg_le_neg (arg_range h ha hr).1)) h₃ (by rw [he]; exact deviation h ha hr)

def localApprox (s m L a r : ℝ) :=
  localTerm (a^2*s) m (drift s m L a r) (4*(a^2*s)*r^2)

lemma pair_estimate {n k l : ℕ} (hm : m = width n) (h : Window s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*weight a/m^2 := by
  have hp : 0 < m := by linarith [h.ml]
  have hu := kernel_window hm h ha hr hk
  have hv := kernel_window (k := l) (r := -r) hm h ha (by rwa [abs_neg]) (by rw [hl]; ring)
  rw [show drift s m L a (-r) = drift s m L a r by unfold drift; rw [neg_sq],
      show tilt m L a (-r) = -tilt m L a r by unfold tilt; ring, ← sub_eq_add_neg] at hv
  obtain ⟨hb,hc,ht⟩ := geom_bounds h ha hr
  obtain ⟨hz,hz',hM⟩ := center_range h ha
  have he : m^2*(tilt m L a r)^2 = m*(4*(a^2*s)*r^2)+4*a^2*(L^2-s*m)*r^2 := by
    unfold tilt
    field_simp
    ring
  have hw := avg_bound (by linarith [h.ml]) he (radius_ge ha) hz hz' hM hb hc ht
  unfold localApprox
  rw [abs_le] at hu hv hw ⊢
  simp only [div_eq_mul_inv] at hu hv hw ⊢
  constructor <;> linarith only [hu, hv, hw]

def offset (h j u v : ℕ) := (j+1)*(h+2)+u-v

lemma offset_ge (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    v ≤ (j+1)*(h+2)+u := by
  rw [mem_range] at hv
  have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
  omega

lemma offset_cast (h j u v : ℕ) (hv : v ∈ range (j+1)) :
    (offset h j u v : ℝ) = ((j:ℝ)+1)*(h+2)+((u:ℝ)-v) := by
  rw [offset, Nat.cast_sub (offset_ge h j u v hv)]
  push_cast
  ring

def block (n h j : ℕ) : ℝ :=
  ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), kernel n (offset h j u v)

def comparison (n h : ℕ) : ℝ :=
  normFactor n * ((dyckHeightCount n h : ℝ) - dyckHeightCount n (h+1)) /
    (B (n+2) 0 * (4*(width n)^2))

lemma block_sum (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    HasSum (block n h) (comparison n h) := by
  obtain _|h := h
  · omega
  refine ((compare_weighted n h hn).div_const (B (n+2) 0 * (4*(width n)^2))).congr_fun ?_
  intro j
  unfold block weighted
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro u _
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro v hv
  rw [kernel, ratio, offset, Nat.cast_sub (offset_ge _ _ _ _ hv)]
  push_cast
  rw [div_mul_div_comm]

lemma block_avg (n h j : ℕ) :
    block n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1),
      (kernel n (offset h j u v) + kernel n (offset h j v u))/2 := by
  unfold block
  simp only [← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun u v => kernel n (offset h j v u))]
  ring

lemma sum_first (n : ℕ) : ∑ i ∈ range n, (i : ℝ) = n*(n-1 : ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

lemma sum_square (n : ℕ) :
    ∑ i ∈ range n, (i : ℝ)^2 = n*(n-1 : ℝ)*(2*n-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

lemma moment (n : ℕ) :
    ∑ u ∈ range n, ∑ v ∈ range n, ((u:ℝ)-v)^2 = (n:ℝ)^2*((n:ℝ)^2-1)/6 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, ← sum_mul, sum_square, sum_first]
  ring

def baseTerm (s a : ℝ) := a^2*leading (a^2*s)
def slopeTerm (s a : ℝ) := a^4*lead1 (a^2*s)
def constantTerm (s a : ℝ) :=
  a^2*corr (a^2*s) + a^2*(a^2-1)/6 * (lead1 (a^2*s) + 2*(a^2*s)*lead2 (a^2*s))
def model (s m L a : ℝ) :=
  baseTerm s a + (slopeTerm s a*(L^2-s*m) + constantTerm s a)/m

lemma sum_local (s m L : ℝ) (j : ℕ) :
    ∑ u ∈ range j, ∑ v ∈ range j, localApprox s m L j ((u:ℝ)-v) =
      model s m L j := by
  have he (r : ℝ) : localApprox s m L j r =
      (leading ((j:ℝ)^2*s) + (lead1 ((j:ℝ)^2*s) * ((j:ℝ)^2*(L^2-s*m)) +
        corr ((j:ℝ)^2*s))/m) +
      ((lead1 ((j:ℝ)^2*s) + 2*((j:ℝ)^2*s)*lead2 ((j:ℝ)^2*s))/m) * r^2 := by
    unfold localApprox localTerm drift
    ring
  simp only [he, sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum, moment]
  unfold model baseTerm slopeTerm constantTerm
  ring

def cost (a : ℝ) := 6000*a^2*(radius a)^6*weight a

lemma block_estimate {n h j : ℕ} (hw : Window s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ cost (j+1)/(width n)^2 := by
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp, block_avg, ← sum_local, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let a : ℝ := ((j+1:ℕ):ℝ)
  let c := 6000*(radius a)^6*weight a/(width n)^2
  have he : cost a / (width n)^2 = ∑ _u ∈ range (j+1), ∑ _v ∈ range (j+1), c := by
    simp only [cost, sum_const, nsmul_eq_mul, card_range, c, a]
    ring
  rw [he]
  apply sum_le_sum
  intro u hu
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro v hv
  have hr : |(u:ℝ)-v| ≤ a := by
    have hu' : (u:ℝ) < a := by unfold a; exact_mod_cast mem_range.mp hu
    have hv' : (v:ℝ) < a := by unfold a; exact_mod_cast mem_range.mp hv
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  apply pair_estimate rfl hw (show 1 ≤ a by simp [a]) hr
  · simpa [a] using offset_cast h j u v hv
  · rw [offset_cast h j v u hu]
    dsimp [a]
    push_cast
    ring

/-! ## The first correction and the intercept of the floor law -/

def bias (s : ℝ) :=
  ((-2*s^4+4*s^3)/3)*G 5 s + (2*s^3/3-10*s^2)*G 4 s +
    (19*s^2/2+15*s)*G 3 s + (-s-5/2)*G 2 s + (-7/2)*G 1 s

def errorConstant := 6000 * 10^6 * G 7 1

lemma error_pos : 0 < errorConstant := by
  unfold errorConstant
  have := G_positive 7 (by norm_num : (0:ℝ) < 1)
  positivity

lemma cost_sum :
    HasSum (fun j : ℕ => cost ((j:ℝ)+1)) errorConstant := by
  refine ((term_sum 7 (by norm_num : (0:ℝ) < 1)).hasSum.mul_left (6000*10^6)).congr_fun ?_
  intro j
  unfold cost radius weight term
  ring_nf

lemma bias_sum (hs : 0 < s) : HasSum (fun j : ℕ => constantTerm s ((j:ℝ)+1)) (bias s) := by
  refine ((((((term_sum 5 hs).hasSum.mul_left ((-2*s^4+4*s^3)/3)).add
    ((term_sum 4 hs).hasSum.mul_left (2*s^3/3-10*s^2))).add
    ((term_sum 3 hs).hasSum.mul_left (19*s^2/2+15*s))).add
    ((term_sum 2 hs).hasSum.mul_left (-s-5/2))).add
    ((term_sum 1 hs).hasSum.mul_left (-7/2))).congr_fun ?_
  intro j
  unfold constantTerm corr lin pol lead1 lead2 term
  ring_nf

lemma slope_sum (hs : 0 < s) :
    HasSum (fun j : ℕ => slopeTerm s ((j:ℝ)+1)) (-curvature s) := by
  refine ((((term_sum 4 hs).hasSum.mul_left (4*s^2)).sub
    ((term_sum 3 hs).hasSum.mul_left (20*s))).add
      ((term_sum 2 hs).hasSum.mul_left 15)).neg.congr_fun ?_
  intro j
  unfold slopeTerm lead1 term
  ring_nf

lemma base_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    HasSum (fun j : ℕ => baseTerm (K^2) ((j:ℝ)+1)) 0 := by
  have he := (hm.isLocalMax (Ioi_mem_nhds hk)).hasDerivAt_eq_zero (density_deriv hk)
  have hs := sq_pos_of_pos hk
  have hh := ((((term_sum 2 hs).hasSum.mul_left (12*K^2)).sub
    ((term_sum 3 hs).hasSum.mul_left (4*K^4))).sub
      ((term_sum 1 hs).hasSum.mul_left 3)).neg
  unfold G at he
  rw [he, neg_zero] at hh
  apply hh.congr_fun
  intro j
  unfold baseTerm leading pol term
  ring_nf

lemma model_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (m L : ℝ) :
    HasSum (fun j : ℕ => model (K^2) m L ((j:ℝ)+1))
      ((-curvature (K^2)*(L^2-K^2*m) + bias (K^2))/m) := by
  have hs := sq_pos_of_pos hk
  simpa only [model, zero_add] using (base_sum hk hm).add
    ((((slope_sum hs).mul_right (L^2-K^2*m)).add (bias_sum hs)).div_const m)

def shiftQ (s : ℝ) := 5*s/2 + bias s/curvature s
def residual (s : ℝ) (n h : ℕ) := ((h:ℝ)+2)^2-s*n-shiftQ s

lemma scale_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    2 ≤ K^2 ∧ K^2 ≤ 3 :=
  ⟨(sqrt_le_iff.mp (scale_range hk hm).1).2,
    (le_sqrt hk.le (by norm_num)).mp (scale_range hk hm).2⟩

lemma scale_curv {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    curvature (K^2) < 0 :=
  curvature_neg (scale_bounds hk hm).1 (scale_bounds hk hm).2

lemma shift_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    -curvature (K^2) * residual (K^2) n h =
    -curvature (K^2) * (((h:ℝ)+2)^2 - K^2*width n) + bias (K^2) := by
  have he := (scale_curv hk hm).ne
  unfold residual shiftQ width
  field_simp
  ring

theorem comparison_expansion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2)) :
    |comparison n h - (-curvature (K^2) * residual (K^2) n h)/width n| ≤
      errorConstant/(width n)^2 := by
  rw [shift_formula hk hm]
  have ht := (block_sum n h hh hn).sub (model_sum hk hm (width n) (h+2))
  have hu := cost_sum.div_const ((width n)^2)
  rw [abs_le]
  refine ⟨hasSum_le ?_ hu.neg ht, hasSum_le ?_ ht hu⟩
  · intro j
    exact (abs_le.mp (block_estimate (j := j) hw)).1
  · intro j
    exact (abs_le.mp (block_estimate (j := j) hw)).2

lemma comparison_sign (n h : ℕ) : comparison n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1) := by
  have he : 0 < normFactor n := by unfold normFactor; positivity
  have hf : 0 < B (n+2) 0 * (4*(width n)^2) := by
    have := B_pos (n+2)
    have := width_pos n
    positivity
  rw [comparison, div_lt_iff₀ hf, zero_mul, ← mul_zero (normFactor n), mul_lt_mul_iff_right₀ he, sub_neg]
  exact_mod_cast Iff.rfl

theorem outside_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (hsep : errorConstant < -curvature (K^2) * |residual (K^2) n h| * width n) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  rw [← comparison_sign, boundary_le (sq_pos_of_pos hk)]
  have he := abs_le.mp (comparison_expansion hk hm hh hn hw)
  have hp := width_pos n
  have he₁ := he.1
  have he₂ := he.2
  field_simp at he₁ he₂
  unfold residual at *
  rcases le_or_gt (((h:ℝ)+2)^2) (K^2*n + shiftQ (K^2)) with hle|hlt
  · rw [abs_of_nonpos (by linarith : ((h:ℝ)+2)^2 - K^2*n - shiftQ (K^2) ≤ 0)] at hsep
    exact iff_of_true (by nlinarith [sq_pos_of_pos hp]) hle
  · rw [abs_of_pos (by linarith : 0 < ((h:ℝ)+2)^2 - K^2*n - shiftQ (K^2))] at hsep
    exact iff_of_false (by nlinarith [sq_pos_of_pos hp]) hlt.not_ge

lemma exp_eight : 2900 ≤ exp 8 := by
  have hh := pow_le_pow_left₀ (by norm_num) (show 2.71 ≤ exp 1 by linarith [exp_one_gt_d9]) 8
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith

lemma exp_large : 1200000000 ≤ exp 21 := by
  have hh := pow_le_pow_left₀ (by norm_num) (show 2.71 ≤ exp 1 by linarith [exp_one_gt_d9]) 21
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith

lemma two_bound {s : ℝ} (hs : 8/3 ≤ s) :
    exp (-(2^2*s)) ≤ exp (-s)/2900 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
  exact (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans
    (by rw [← exp_add, exp_le_exp]; linarith)

lemma tail_power {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    ((j:ℝ)+3)^10 * exp (-(((j:ℝ)+3)^2*s)) ≤ exp (-s)/20000 * (1/2)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ (by norm_num : (0:ℝ)<20000)]
    calc
      _ ≤ exp (-(3^2*s)) * exp 21 := by
        linarith only [mul_le_mul_of_nonneg_left exp_large (exp_pos (-(3^2*s))).le,
          exp_pos (-(3^2*s))]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+3 = j+3+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc]
    let a := (j:ℝ)+3
    have ha : 3 ≤ a := by simp [a]
    have hb : a+1 ≤ 4/3*a := by linarith
    have he : exp (-((a+1)^2*s)) ≤ exp (-(a^2*s))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change (a+1)^10 * _ ≤ a^10 * _ * _
    calc
      _ ≤ (4/3*a)^10 * (exp (-(a^2*s))/2900) :=
        mul_le_mul (pow_le_pow_left₀ (by linarith) hb _) he (exp_pos _).le (by positivity)
      _ ≤ _ := by
        linarith only [show 0 ≤ a^10 * exp (-(a^2*s)) by positivity]

lemma three_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 3 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2)| ≤ c * exp (-s)/10000 := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+3)) (S-(f 1 + f 2)) := by
    have he : HasSum (fun j : ℕ => f (((j+2 : ℕ):ℝ)+1)) (S-(f 1 + f 2)) := by
      rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1))]
      norm_num [sum_range_succ]
      convert! hf using 1
    apply he.congr_fun
    intro j
    push_cast
    congr 1
    ring
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (c*(exp (-s)/20000))
  have hx (j : ℕ) : |f ((j:ℝ)+3)| ≤ c*(exp (-s)/20000)*(1/2)^j := by
    rw [mul_assoc c]
    exact (hb _ (by simp)).trans (mul_le_mul_of_nonneg_left (tail_power hs j) hc)
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hg.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hg
  rw [abs_le]
  constructor <;> linarith

lemma base_general {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm (x^2) ((j:ℝ)+1)) (-deriv heightDensity x) := by
  rw [(density_deriv hx).deriv]
  have hs := sq_pos_of_pos hx
  refine ((((term_sum 2 hs).hasSum.mul_left (12*x^2)).sub
    ((term_sum 3 hs).hasSum.mul_left (4*x^4))).sub
      ((term_sum 1 hs).hasSum.mul_left 3)).neg.congr_fun ?_
  intro j
  unfold baseTerm leading pol term
  ring_nf

lemma base_small : 0 < deriv heightDensity (√(8/3)) := by
  have hh := base_general (show 0 < √(8/3) by positivity)
  rw [sq_sqrt (by norm_num)] at hh
  have ht := three_tail (s := 8/3) (c := 100) le_rfl (by norm_num) (baseTerm (8/3)) hh
  have hb (a : ℝ) (ha : 3 ≤ a) :
      |baseTerm (8/3) a| ≤ 100*(a^10 * exp (-(a^2*(8/3)))) := by
    have ha' : 1 ≤ a := by linarith
    have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
    have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
    have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
    rw [baseTerm, leading, pol, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 100]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [abs_le]
    constructor <;> linarith [pow_nonneg (show 0 ≤ a by linarith) 2, pow_nonneg (show 0 ≤ a by linarith) 4, pow_nonneg (show 0 ≤ a by linarith) 6]
  have he := (abs_le.mp (ht hb)).2
  simp only [baseTerm, leading, pol, one_pow, one_mul] at he
  linarith only [he, two_bound (s := 8/3) le_rfl, exp_pos (-(8/3))]

theorem scale_refined {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    8/3 ≤ K^2 ∧ K^2 ≤ 11/4 := by
  constructor
  · have hx : √(8/3) ∈ Set.Icc (√2) (√3) :=
      ⟨sqrt_le_sqrt (by norm_num), sqrt_le_sqrt (by norm_num)⟩
    rw [← show √(8/3) ≤ K ↔ 8/3 ≤ K^2 by rw [sqrt_le_iff, and_iff_right hk.le]]
    by_contra! h
    have he := slope_strict (scale_range hk hm) hx h
    rw [(hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero] at he
    exact base_small.not_gt he
  · by_contra! hb
    have hpos (j : ℕ) : 0 < baseTerm (K^2) ((j:ℝ)+1) := by
      have ha : 1 ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (by simp)
      have hz : 11/4 < ((j:ℝ)+1)^2*K^2 := by nlinarith
      have he : 0 < pol (((j:ℝ)+1)^2*K^2) := by unfold pol; nlinarith
      unfold baseTerm leading
      positivity
    have ht := base_sum hk hm
    have hp := ht.summable.tsum_pos (fun j => (hpos j).le) 0 (hpos 0)
    rw [ht.tsum_eq] at hp
    exact lt_irrefl _ hp

def correctionTest (s q a : ℝ) := (5*s/2-q) * slopeTerm s a - constantTerm s a
def polyTest (s q a : ℝ) := 7/2*a^2 +
    (-15*(5*s/2-q)+s+5/2)*a^4 +
    (20*s*(5*s/2-q)-(19*s^2/2+15*s))*a^6 +
    (-4*s^2*(5*s/2-q)-(2*s^3/3-10*s^2))*a^8 +
    ((2*s^4-4*s^3)/3)*a^10

lemma test_eq (s q a : ℝ) :
    correctionTest s q a = polyTest s q a * exp (-(a^2*s)) := by
  unfold correctionTest polyTest slopeTerm constantTerm lead1 lead2 corr lin pol
  ring

lemma poly_bound {s q a : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) (ha : 3 ≤ a) :
    |polyTest s q a| ≤ 1000*a^10 := by
  have hp : 0 ≤ s := by linarith
  have hp' : s ≤ 3 := by linarith
  have hp₂ := pow_le_pow_left₀ hp hp' 2
  have hp₃ := pow_le_pow_left₀ hp hp' 3
  have hp₄ := pow_le_pow_left₀ hp hp' 4
  have h₀ : 0 ≤ 5*s/2-q := by linarith
  have h₁ : 5*s/2-q ≤ 4 := by linarith
  have hh : 1 ≤ a := by linarith
  have bound (x : ℝ) (k : ℕ) (hk : k ≤ 10) (hx : |x| ≤ 200) :
      |x*a^k| ≤ 200*a^10 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ a) k)]
    exact mul_le_mul hx (pow_le_pow_right₀ hh hk) (by positivity) (by norm_num)
  unfold polyTest
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (200*a^10+200*a^10+200*a^10+200*a^10) + 200*a^10 := by
      refine add_le_add ((abs_add_le _ _).trans ?_) (bound _ _ (by decide) ?_)
      · refine add_le_add ((abs_add_le _ _).trans ?_) (bound _ _ (by decide) ?_)
        · refine add_le_add ((abs_add_le _ _).trans ?_) (bound _ _ (by decide) ?_)
          · exact add_le_add (bound _ _ (by decide) (by norm_num)) (bound _ _ (by decide)
              (by rw [abs_le]; constructor <;> linarith))
          · rw [abs_le]
            have := mul_le_mul hp' h₁ h₀ (by norm_num)
            have := mul_nonneg hp h₀
            constructor <;> linarith [sq_nonneg s]
        · rw [abs_le]
          have := mul_le_mul hp₂ h₁ h₀ (by norm_num)
          have := mul_nonneg (sq_nonneg s) h₀
          constructor <;> linarith [sq_nonneg s, pow_nonneg hp 3]
      · rw [abs_le]
        constructor <;> linarith [pow_nonneg hp 3, pow_nonneg hp 4]
    _ = _ := by ring

lemma test_bounds {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    4 ≤ polyTest s 3 1 ∧ 0 ≤ polyTest s 3 2 ∧
    polyTest s 4 1 ≤ -4 ∧ polyTest s 4 2 ≤ 7000 := by
  have hd : 0 ≤ s-8/3 := by linarith
  have hd' : s-8/3 ≤ 1/12 := by linarith
  have h₂ := pow_le_pow_left₀ hd hd' 2
  have h₃ := pow_le_pow_left₀ hd hd' 3
  have h₄ := pow_le_pow_left₀ hd hd' 4
  have h₂' := pow_nonneg hd 2
  have h₃' := pow_nonneg hd 3
  have h₄' := pow_nonneg hd 4
  unfold polyTest
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma test_tail {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)))| ≤
      1000 * exp (-s)/10000 := by
  have hp : 0 < s := by linarith
  have hc := (curvature_neg (show 2 ≤ s by linarith) (by linarith)).ne
  have hh : HasSum (fun j : ℕ => correctionTest s q ((j:ℝ)+1)) ((-curvature s)*(shiftQ s-q)) := by
    rw [show -curvature s*(shiftQ s-q) = (5*s/2-q)*(-curvature s) - bias s by
      unfold shiftQ; field_simp; ring]
    exact ((slope_sum hp).mul_left (5*s/2-q)).sub (bias_sum hp)
  have he := three_tail hs (by norm_num : (0:ℝ) ≤ 1000) _ hh (fun a ha => by
    rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
    exact mul_le_mul_of_nonneg_right (poly_bound hs hs' hq hq' ha) (exp_pos _).le)
  simpa only [test_eq, one_pow, one_mul] using he

theorem shift_range {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    3 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 4 := by
  obtain ⟨hs,hs'⟩ := scale_refined hk hm
  have hc := neg_pos.mpr (scale_curv hk hm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := test_bounds hs hs'
  have he₁ := exp_pos (-(K^2))
  have he₂ := exp_pos (-(2^2*K^2))
  constructor
  · have ht := (abs_le.mp (test_tail hs hs' le_rfl (by norm_num))).1
    apply le_of_mul_le_mul_left _ hc
    have hA := mul_le_mul_of_nonneg_right h₁ he₁.le
    have hB := mul_nonneg h₂ he₂.le
    linear_combination ht + hA + hB + (39/10)*he₁.le
  · have ht := (abs_le.mp (test_tail hs hs' (by norm_num) le_rfl)).2
    apply le_of_mul_le_mul_left _ hc
    linear_combination ht + mul_le_mul_of_nonneg_right h₃ he₁.le +
      mul_le_mul_of_nonneg_right h₄ he₂.le + 7000 * two_bound hs + (39/10-70/29) * he₁.le

def Near (s : ℝ) (n h : ℕ) : Prop :=
  width n < 25 ∨ -curvature s * |residual s n h| * width n ≤ errorConstant

def CloseChecks (s : ℝ) : Prop :=
  ∀ n h : ℕ, 1 ≤ h → h < n →
    (n = boundary s (shiftQ s) h ∨ n+1 = boundary s (shiftQ s) h) →
    Near s n h →
    (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary s (shiftQ s) h ≤ n)

lemma boundary_window {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h)
    (hn : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h)
    (hn' : 25 ≤ width n) : Window (K^2) (width n) (h+2) := by
  obtain ⟨hs,hs'⟩ := scale_bounds hk hm
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  have hp := sq_pos_of_pos hk
  have hb := boundary_above hp hs' hq' h hh
  have ha : boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by omega
  have hc : ¬boundary (K^2) (shiftQ (K^2)) h ≤ n-1 := by omega
  rw [boundary_le hp, Nat.cast_succ] at ha
  rw [boundary_le hp, Nat.cast_sub (by omega), Nat.cast_one] at hc
  refine ⟨hs, hs', hn', by positivity, ?_⟩
  rw [abs_le, width]
  constructor <;> linarith

lemma near_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔ Switches (boundary (K^2) (shiftQ (K^2))) := by
  obtain ⟨hs,hs'⟩ := scale_bounds hk hm
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  constructor
  · intro ht h hh
    have he := boundary_above (sq_pos_of_pos hk) hs' hq' h hh
    have hu (n : ℕ) (hn : h < n)
        (hb : n = boundary (K^2) (shiftQ (K^2)) h ∨ n+1 = boundary (K^2) (shiftQ (K^2)) h) :
        dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
      by_cases hc : Near (K^2) n h
      · exact ht n h hh hn hb hc
      rw [Near, not_or, not_lt, not_le] at hc
      exact outside_error hk hm hh hn (boundary_window hk hm hh hb hc.1) hc.2
    refine ⟨he, (hu _ he (.inl rfl)).mpr le_rfl, ?_⟩
    intro hp
    apply le_of_not_gt
    rw [hu _ (by omega) (.inr (by omega))]
    omega
  · exact fun ht n h hh hn _ _ => win_iff ht n h hh hn

theorem reduction {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    CloseChecks (K^2) ↔
    ∀ n : ℕ, 1 ≤ n → 0 ≤ K^2*n + shiftQ (K^2) ∧
      (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n + shiftQ (K^2)) - 1⌋ := by
  obtain ⟨hs,hs'⟩ := scale_bounds hk hm
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  exact (near_iff hk hm).trans (floor_criterion hs hs' hq hq').symm

theorem from_close (ht : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
    CloseChecks (K^2)) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  obtain ⟨K, hk, hm, _⟩ := scale_exists
  refine ⟨K, shiftQ (K^2), -1, hk, hm, ?_⟩
  simpa only [sub_eq_add_neg] using (reduction hk hm).mp (ht K hk hm)

def angle (h : ℕ) := π / (h+2)
def wave (h i : ℕ) := sin (i * angle h)
def rate (h : ℕ) := 2*cos (angle h)

lemma wave_positive (h i : ℕ) (hi : 0 < i) (hi' : i ≤ h+1) : 0 < wave h i := by
  unfold wave angle
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm (i:ℝ)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast (show i < h+2 by omega)) pi_pos

@[simp] lemma wave_zero (h : ℕ) : wave h 0 = 0 := by simp [wave]

@[simp] lemma wave_end (h : ℕ) : wave h (h+2) = 0 := by
  unfold wave angle
  push_cast
  rw [mul_div_cancel₀ _ (by positivity)]
  exact sin_pi

lemma rate_pos (h : ℕ) (hh : 1 ≤ h) : 0 < rate h := by
  unfold rate angle
  apply mul_pos (by norm_num)
  apply cos_pos_of_mem_Ioo
  constructor
  · exact lt_trans (by linarith [pi_pos] : -(π/2) < 0) (by positivity)
  · exact div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith [show (1:ℝ) ≤ h by exact_mod_cast hh])

lemma rate_lt (h : ℕ) : rate h < rate (h+1) := by
  unfold rate angle
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  refine cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · exact div_le_self pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) h])
  · apply div_lt_div_of_pos_left pi_pos (by positivity)
    push_cast; linarith

lemma wave_step (h i : ℕ) (hi : 0 < i) :
    wave h (i-1) + wave h (i+1) = rate h * wave h i := by
  unfold wave rate
  rw [Nat.cast_sub hi, Nat.cast_one, Nat.cast_succ, sin_add_sin]
  rw [show (((i:ℝ)-1)*angle h + (i+1)*angle h)/2 = i*angle h by ring,
    show (((i:ℝ)-1)*angle h - (i+1)*angle h)/2 = -angle h by ring, cos_neg]
  ring

lemma W_reach (h t i : ℕ) (hh : 1 ≤ h) (hi : 0 < i) (hi' : i ≤ h+1)
    (ht : i ≤ t+1) (hp : i%2 = (t+1)%2) : 0 < W h t i := by
  induction t generalizing i with
  | zero => simp [show i = 1 by omega]
  | succ t ih =>
    rw [W_step _ _ _ hi hi']
    by_cases he : i = 1
    · exact Nat.add_pos_right _ (ih (i+1) (by omega) (by omega) (by omega) (by omega))
    · exact Nat.add_pos_left (ih (i-1) (by omega) (by omega) (by omega) (by omega)) _

lemma W_upper (h t i : ℕ) (hi : i ≤ h+2) :
    (W h t i : ℝ)*wave h 1 ≤ rate h ^ t * wave h i := by
  induction t generalizing i with
  | zero =>
    rw [W_init, pow_zero, one_mul]
    split
    · subst i; simp
    · simp only [Nat.cast_zero, zero_mul]
      by_cases he : i = 0 ∨ i = h+2
      · rcases he with rfl|rfl <;> simp
      exact (wave_positive h i (by omega) (by omega)).le
  | succ t ih =>
    by_cases he : i = 0 ∨ i = h+2
    · rcases he with rfl|rfl
      · simp
      · rw [W_out _ _ _ (by omega), wave_end]; simp
    rw [W_step _ _ _ (by omega) (by omega), Nat.cast_add, add_mul, pow_succ, mul_assoc,
      ← wave_step _ _ (by omega), mul_add]
    exact add_le_add (ih _ (by omega)) (ih _ (by omega))

lemma W_lower (h t i : ℕ) (hh : 1 ≤ h) (hi : i ≤ h+2) (hp : i%2 = (t+1)%2) :
    rate h ^ t * wave h i ≤ (W h (2*h+t) i : ℝ) := by
  induction t generalizing i with
  | zero =>
    rw [pow_zero, one_mul]
    by_cases he : i = 0 ∨ i = h+2
    · rcases he with rfl|rfl <;> simp
    have hh' : 1 ≤ W h (2*h+0) i := W_reach h _ _ hh (by omega) (by omega) (by omega) (by omega)
    exact (sin_le_one _).trans (by exact_mod_cast hh')
  | succ t ih =>
    by_cases he : i = 0 ∨ i = h+2
    · rcases he with rfl|rfl <;> simp
    rw [← Nat.add_assoc, W_step _ _ _ (by omega) (by omega), Nat.cast_add, pow_succ,
      mul_assoc, ← wave_step _ _ (by omega), mul_add]
    exact add_le_add (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega))

lemma W_return_upper (h t : ℕ) : (W h t 1 : ℝ) ≤ rate h ^ t :=
  le_of_mul_le_mul_right (W_upper h t 1 (by omega)) (wave_positive h 1 (by omega) (by omega))

lemma W_growth (h : ℕ) (hh : 1 ≤ h) : ∃ n : ℕ, h < n ∧ W h (2*n) 1 * 2 < W (h+1) (2*n) 1 := by
  have hr := rate_pos h hh
  have hw := wave_positive (h+1) 1 (by omega) (by omega)
  have ht : 1 < (rate (h+1) / rate h)^2 :=
    one_lt_pow₀ ((one_lt_div hr).mpr (rate_lt h)) (by decide)
  obtain ⟨t, ht'⟩ := pow_unbounded_of_one_lt (2*rate h^(2*(h+1))/wave (h+1) 1) ht
  refine ⟨h+1+t, by omega, ?_⟩
  rw [← pow_mul, div_pow, div_lt_div_iff₀ hw (pow_pos hr _)] at ht'
  have hu := W_return_upper h (2*(h+1+t))
  rw [Nat.mul_add, pow_add, ← Nat.mul_add] at hu
  have hl := W_lower (h+1) (2*t) 1 (by omega) (by omega) (by omega)
  rw [← Nat.mul_add] at hl
  have he : (W h (2*(h+1+t)) 1 : ℝ)*2 < W (h+1) (2*(h+1+t)) 1 := by
    linarith only [ht', hu, hl]
  exact_mod_cast he

lemma eventually_win (h : ℕ) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, dyckHeightCount n h < dyckHeightCount n (h+1) := by
  obtain ⟨n, hn, he⟩ := W_growth h hh
  have hw : dyckHeightCount n h < dyckHeightCount n (h+1) := by
    obtain _|h := h
    · omega
    rw [count_E _ _ (by omega), count_E _ _ hn]
    rw [W_return (h+1), W_return h] at he
    omega
  exact (eventually_ge_atTop n).mono fun m hm => higher_later n m h hh hn hm hw

lemma mode_unbounded : Tendsto modalHeight atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro a
  have h : ∀ᶠ n in atTop, ∀ i ∈ Icc 1 a, dyckHeightCount n i < dyckHeightCount n (i+1) := by
    rw [eventually_all_finset]
    exact fun i hi => eventually_win i (mem_Icc.mp hi).1
  filter_upwards [h, eventually_gt_atTop a] with n hn ha
  obtain ⟨hl,_,hm⟩ := mode_spec n (by omega)
  by_contra! he
  exact (hn _ (mem_Icc.mpr ⟨hl,he.le⟩)).not_ge (hm _ (by omega) (by omega))

/-- In the switch region a fixed nonzero margin eventually decides the sign. -/
lemma stable_sign {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      ε ≤ |residual (K^2) n h| → |residual (K^2) n h| ≤ 3 →
      (dyckHeightCount n h < dyckHeightCount n (h+1) ↔ residual (K^2) n h ≤ 0) := by
  have hc := neg_pos.mpr (scale_curv hk hm)
  obtain ⟨N,hN⟩ := exists_nat_gt (errorConstant/(-curvature (K^2)*ε))
  rw [div_lt_iff₀ (mul_pos hc hε)] at hN
  filter_upwards [eventually_ge_atTop 25, eventually_ge_atTop N] with h hh hh'
  intro n hn hlo hhi
  have hmn : 25 ≤ width n := by
    unfold width
    linarith [show 25 ≤ (n:ℝ) by exact_mod_cast (by omega : 25 ≤ n)]
  have hN' : (N:ℝ) ≤ width n := by
    unfold width
    linarith [show (N:ℝ) ≤ n by exact_mod_cast (by omega : N ≤ n)]
  have hw : Window (K^2) (width n) (h+2) := by
    obtain ⟨hs,hs'⟩ := scale_refined hk hm
    obtain ⟨hq,hq'⟩ := shift_range hk hm
    refine ⟨by linarith,by linarith,hmn,by positivity,?_⟩
    rw [residual, abs_le] at hhi
    rw [width, abs_le]
    constructor <;> linarith
  have he : errorConstant < -curvature (K^2)*|residual (K^2) n h| * width n := by
    rw [mul_comm (N:ℝ)] at hN
    exact hN.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left hlo hc.le) hN'
      (by positivity) (by positivity))
  rw [outside_error hk hm (by omega) hn hw he, boundary_le (sq_pos_of_pos hk), residual]
  constructor <;> intro <;> linarith

lemma wide_boundary {s q : ℝ} (hs : 0 < s) (hs' : s ≤ 3) (hq : q ≤ 5)
    {h : ℕ} (hh : 2 ≤ h) : h+1 < boundary s q h := by
  rw [← not_le, boundary_le hs, Nat.cast_succ]
  have hh' : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  nlinarith

lemma straddle {s q : ℝ} (hs : 0 < s) (h : ℕ) (hf : 1 ≤ boundary s q h) :
    s*((boundary s q h : ℝ)-1)+q < ((h:ℝ)+2)^2 ∧
      ((h:ℝ)+2)^2 ≤ s*boundary s q h+q := by
  have he : ¬ boundary s q h ≤ boundary s q h - 1 := by omega
  rw [boundary_le hs, Nat.cast_sub hf, Nat.cast_one, not_le] at he
  exact ⟨he,(boundary_le hs _ _).mp le_rfl⟩

theorem stable_comparisons {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) (hε' : ε ≤ 1/4) :
    ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, h < n →
      (residual (K^2) n h ≤ -ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (ε < residual (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) := by
  have hs := sq_pos_of_pos hk
  have hs' := (scale_refined hk hm).2
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  filter_upwards [stable_sign hk hm hε, eventually_ge_atTop 2] with h he hh
  intro n hn
  constructor
  · intro hlo
    let q := shiftQ (K^2)-ε
    let m := boundary (K^2) q h
    have hh' : h+1 < m := wide_boundary hs (by linarith) (by dsimp [q]; linarith) hh
    have hl : m ≤ n := by
      rw [show m = boundary (K^2) q h from rfl, boundary_le hs]
      dsimp [q]
      unfold residual at hlo
      linarith
    have hm' : -3 ≤ residual (K^2) m h ∧ residual (K^2) m h ≤ -ε := by
      have hb := straddle (q := q) hs h (by omega)
      change K^2*((m:ℝ)-1)+q < _ ∧ _ ≤ K^2*m+q at hb
      dsimp [q] at hb
      unfold residual
      constructor <;> linarith
    have hb := he m (by omega) (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_le]; constructor <;> linarith)
    exact higher_later m n h (by omega) (by omega) hl (hb.mpr (by linarith))
  · intro hhi
    let q := shiftQ (K^2)+ε
    let m := boundary (K^2) q h
    have hh' : h+1 < m := wide_boundary hs (by linarith) (by dsimp [q]; linarith) hh
    have hu : n < m := by
      rw [← not_le, show m = boundary (K^2) q h from rfl, boundary_le hs]
      dsimp [q]
      unfold residual at hhi
      linarith
    have hm' : ε < residual (K^2) (m-1) h ∧ residual (K^2) (m-1) h ≤ 3 := by
      have hb := straddle (q := q) hs h (by omega)
      change K^2*((m:ℝ)-1)+q < _ ∧ _ ≤ K^2*m+q at hb
      dsimp [q] at hb
      rw [residual, Nat.cast_sub (by omega), Nat.cast_one]
      constructor <;> linarith
    have hb := he (m-1) (by omega) (by rw [abs_of_pos (by linarith)]; linarith)
      (by rw [abs_le]; constructor <;> linarith)
    by_contra! hwin
    have := hb.mp (higher_later n _ h (by omega) hn (by omega) hwin)
    linarith

theorem mode_straddles {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((modalHeight n : ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2)+ε ∧
      K^2*n+shiftQ (K^2)-ε < ((modalHeight n : ℝ)+2)^2 := by
  let δ := min ε (1/4)
  have hd : 0 < δ := lt_min hε (by norm_num)
  have hd' : δ ≤ ε := min_le_left _ _
  obtain ⟨H,hH⟩ := eventually_atTop.mp (stable_comparisons hk hm hd (min_le_right _ _))
  filter_upwards [mode_unbounded.eventually (eventually_ge_atTop (H+2)),
    eventually_ge_atTop 1] with n hN hn
  change H+2 ≤ modalHeight n at hN
  obtain ⟨_,hl,hmax⟩ := mode_spec n hn
  constructor
  · have hh := (hH (modalHeight n-1) (by omega) n (by omega)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ modalHeight n)] at hh
    have hu := mt hh (mode_strict n (modalHeight n-1) hn (by omega) (by omega)).not_ge
    rw [residual, Nat.cast_sub (by omega), Nat.cast_one] at hu
    linarith
  · rcases hl.eq_or_lt with he|he
    · rw [he]
      have hs := (scale_bounds hk hm).2
      have hq := (shift_range hk hm).2
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · have hh := (hH (modalHeight n) (by omega) n he).1
      have hu := mt hh (hmax _ (by omega) he).not_gt
      unfold residual at hu
      linarith

theorem eventual_floor_bounds {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ⌊√(K^2*n+shiftQ (K^2)-ε)-1⌋ ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ ⌊√(K^2*n+shiftQ (K^2)+ε)-1⌋ := by
  filter_upwards [mode_straddles hk hm hε] with n hn
  obtain ⟨hl,hr⟩ := hn
  constructor
  · rw [← Int.lt_add_one_iff, Int.floor_lt]
    push_cast
    have he : √(K^2*n+shiftQ (K^2)-ε) < (modalHeight n:ℝ)+2 :=
      (Real.sqrt_lt' (by positivity)).mpr hr
    linarith
  · rw [Int.le_floor, Int.cast_natCast]
    exact le_sub_iff_add_le.mpr ((le_sqrt (by positivity) ((sq_nonneg _).trans hl)).mpr hl)

/-! ## Necessity of the offsets -/

def Formula (s q r : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 ≤ s*n+q ∧ (modalHeight n : ℤ) = ⌊√(s*n+q)+r⌋

lemma formula_cross {s q r : ℝ} (hf : Formula s q r) {n h : ℕ} (hn : 1 ≤ n)
    (hh : r ≤ (h:ℝ)+1) :
    h < modalHeight n ↔ ((h:ℝ)+1-r)^2 ≤ s*n+q := by
  have h₁ : h < modalHeight n ↔ (h:ℤ)+1 ≤ (modalHeight n:ℤ) := by omega
  rw [h₁, (hf n hn).2, Int.le_floor, ← Real.le_sqrt (by linarith) (hf n hn).1]
  push_cast
  constructor <;> intro <;> linarith

lemma mode_cross {s q : ℝ} {n h : ℕ}
    (h₁ : ((modalHeight n : ℝ)+1)^2 ≤ s*n+q+1)
    (h₂ : s*n+q-1 < ((modalHeight n : ℝ)+2)^2) :
    (((h:ℝ)+2)^2 ≤ s*n+q-1 → h < modalHeight n) ∧
    (h < modalHeight n → ((h:ℝ)+2)^2 ≤ s*n+q+1) := by
  constructor
  · intro hh
    by_contra! he
    exact (h₂.not_ge ((pow_le_pow_left₀ (by positivity)
      (show (modalHeight n:ℝ)+2 ≤ h+2 by gcongr) 2).trans hh))
  · intro hh
    exact (pow_le_pow_left₀ (by positivity) (by
      have ht : (h:ℝ)+1 ≤ modalHeight n := by exact_mod_cast hh
      linarith) 2).trans h₁

lemma formula_dist {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) :
    ∀ᶠ h : ℕ in atTop, |(((h:ℝ)+1-r)^2-((h:ℝ)+2)^2) - (q-shiftQ (K^2))| ≤ 4 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mode_straddles hk hm (by norm_num : (0:ℝ)<1))
  obtain ⟨R,hR⟩ := exists_nat_gt r
  have hs := sq_pos_of_pos hk
  have hs' := (scale_bounds hk hm).2
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop R, eventually_ge_atTop 2]
    with h h₀ h₁ h₂
  have hr : r ≤ (h:ℝ)+1 := by linarith [show (R:ℝ) ≤ h by exact_mod_cast h₁]
  rw [abs_le]
  constructor
  · let m := boundary (K^2) (shiftQ (K^2)+1) h
    have hh : h+1 < m := wide_boundary hs hs' (by linarith) h₂
    have hb := straddle (q := shiftQ (K^2)+1) hs h (by omega)
    obtain ⟨hlo,hhi⟩ := hN (m-1) (by omega)
    have he := (formula_cross hf (n := m-1) (by omega) hr).mpr
    have ht := (mode_cross (h := h) hlo hhi).2
    rw [Nat.cast_sub (by omega), Nat.cast_one] at he ht
    change K^2*((m:ℝ)-1)+_ < _ ∧ _ ≤ K^2*m+_ at hb
    have hu := mt (ht ∘ he) (by linarith)
    linarith
  · let m := boundary (K^2) (shiftQ (K^2)-1) h
    have hh : h+1 < m := wide_boundary hs hs' (by linarith) h₂
    have hb := straddle (q := shiftQ (K^2)-1) hs h (by omega)
    obtain ⟨hlo,hhi⟩ := hN m (by omega)
    have he := (formula_cross hf (n := m) (by omega) hr).mp
    have ht := (mode_cross (h := h) hlo hhi).1
    change K^2*((m:ℝ)-1)+_ < _ ∧ _ ≤ K^2*m+_ at hb
    have hu := he (ht (by linarith))
    linarith

theorem forced_r {K q r : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (hf : Formula (K^2) q r) : r = -1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (formula_dist hk hm hf)
  have aux (h : ℕ) (hh : N ≤ h) : |2*((h:ℝ)-N)*(r+1)| ≤ 8 := by
    have h₁ := abs_le.mp (hN h hh)
    have h₂ := abs_le.mp (hN N le_rfl)
    rw [abs_le]
    constructor <;> linarith
  by_contra h
  have hp : 0 < |r+1| := abs_pos.mpr (by intro he; apply h; linarith)
  obtain ⟨k,hk'⟩ := exists_nat_gt (4/|r+1|)
  rw [div_lt_iff₀ hp] at hk'
  have he := aux (N+k) (by omega)
  rw [Nat.cast_add, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*(k:ℝ))] at he
  linarith

abbrev Circle := AddCircle (1 : ℝ)

lemma circle_return (x : Circle) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ Tendsto (fun i => f i • x) atTop (𝓝 0) := by
  obtain ⟨y, φ, hφ, ht⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => n • x)
  let f (n : ℕ) := φ (n+n)-φ n
  have hf (n : ℕ) : n ≤ f n := by
    have he : ∀ k : ℕ, φ n + k ≤ φ (n+k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (by omega)))
    dsimp [f]
    specialize he n
    omega
  have hh : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id
  refine ⟨f, tendsto_atTop_mono hf tendsto_id, ?_⟩
  have he := (ht.comp hh).sub ht
  rw [sub_self] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp [Function.comp]
  rw [eq_comm, eq_sub_iff_add_eq, ← add_smul, show f n + φ n = φ (n+n) by
    dsimp [f]; exact Nat.sub_add_cancel (hφ.monotone (by omega))]

lemma square_return (x : Circle) (N : ℕ) :
    (0 : Circle) ∈ closure {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y} := by
  let S := {y : Circle | ∃ m : ℕ, N ≤ m ∧ m^2 • x = y}
  obtain ⟨f,hf,ht⟩ := circle_return x
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq (fun n => f n ^ 2 • x)
  have hf' := hf.comp hφ.tendsto_atTop
  have hy' : y ∈ closure S := by
    apply isClosed_closure.mem_of_tendsto hy
    filter_upwards [hf'.eventually (eventually_ge_atTop N)] with i hi
    exact subset_closure ⟨f (φ i), hi, rfl⟩
  have hadd : Set.MapsTo (fun a => a + y) S (closure S) := by
    rintro _ ⟨m,hm,rfl⟩
    have hlim := (ht.comp hφ.tendsto_atTop).const_smul (2*m)
    have hsum := ((tendsto_const_nhds (x := m^2 • x)).add hlim).add hy
    rw [smul_zero, add_zero] at hsum
    apply isClosed_closure.mem_of_tendsto hsum
    refine Eventually.of_forall fun i => subset_closure ⟨m+f (φ i), by omega, ?_⟩
    dsimp [Function.comp]
    rw [add_sq, add_smul, add_smul, mul_smul (2*m)]
  have hadd' (a : Circle) (ha : a ∈ closure S) : a+y ∈ closure S := by
    simpa only [closure_closure, Pi.add_apply, id_eq] using map_mem_closure
      (continuous_id.add (continuous_const (y := y))) ha hadd
  have hn (k : ℕ) : (k+1) • y ∈ closure S := by
    induction k with
    | zero => simpa using hy'
    | succ k ih => rw [add_smul, one_smul]; exact hadd' _ ih
  obtain ⟨g,hg,hg'⟩ := circle_return y
  apply isClosed_closure.mem_of_tendsto hg'
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with i hi
  simpa only [Nat.sub_add_cancel hi] using hn (g i-1)

lemma tiny_square (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z : ℤ, |(m:ℝ)^2*α-z| < δ := by
  obtain ⟨_,⟨m,hm,rfl⟩,h⟩ := Metric.mem_closure_iff.mp
    (square_return (α : Circle) N) δ hd
  rw [dist_zero_left, ← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.norm_eq] at h
  push_cast at h
  simp only [inv_one, one_mul, mul_one] at h
  exact ⟨m,hm,_,h⟩

lemma square_grid {δ d t : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hs : d < 1)
    (hs' : d < δ^2/8) (ht : 1 ≤ t) (ht' : t < 2) :
    ∃ k : ℕ, 1 ≤ k ∧ |(k:ℝ)^2*d-t| < δ := by
  let x := √(t/d)
  have hx : 1 ≤ x := (le_sqrt (by norm_num) (by positivity)).mpr
    (by rw [one_pow, le_div_iff₀ hd]; linarith)
  have he : x^2*d = t := by rw [show x = √(t/d) from rfl, sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']
  let k := ⌊x⌋₊
  have h₁ : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  have h₂ : x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : 0 ≤ (k:ℝ) := by positivity
  have h₄ : 2*x*d < δ := by
    have hl : (2*x*d)^2 < δ^2 := by
      calc
        _ = 4*(x^2*d)*d := by ring
        _ = 4*t*d := by rw [he]
        _ < _ := by nlinarith
    nlinarith
  have h₅ : x^2 - (k:ℝ)^2 ≤ 2*x := by nlinarith
  refine ⟨k, ?_, ?_⟩
  · by_contra! h
    rw [show k = 0 by omega, Nat.cast_zero] at h₂
    linarith
  · rw [abs_lt]
    constructor
    · linarith [mul_le_mul_of_nonneg_right h₅ hd.le]
    · linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₃ h₁ 2) hd.le]

lemma signed_grid {δ d : ℝ} (β : ℝ) (hδ : 0 < δ) (hd : d ≠ 0)
    (hs : |d| < 1) (hs' : |d| < δ^2/8) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*d - j - β| < δ := by
  have step (b : ℝ) :
      ∃ k : ℕ, 1 ≤ k ∧ ∃ j : ℤ, |(k:ℝ)^2*|d| - j - b| < δ := by
    obtain ⟨k,hk,he⟩ := square_grid hδ (abs_pos.mpr hd) hs hs' (t := Int.fract b + 1)
      (by linarith [Int.fract_nonneg b]) (by linarith [Int.fract_lt_one b])
    refine ⟨k,hk,1-⌊b⌋,?_⟩
    rw [Int.fract] at he
    push_cast
    convert! he using 2
    ring
  rcases lt_or_gt_of_ne hd with h|h
  · obtain ⟨k,hk,j,hj⟩ := step (-β)
    rw [abs_of_neg h] at hj
    refine ⟨k,hk,-j,?_⟩
    rw [Int.cast_neg, ← abs_neg]
    convert! hj using 2
    ring
  · simpa only [abs_of_pos h] using step β

lemma irrational_squares {α : ℝ} (hα : Irrational α) (β : ℝ) (N : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, N ≤ L ∧ ∃ n : ℤ, |(L:ℝ)^2*α - n - β| < δ := by
  obtain ⟨m,hm,z,hz⟩ := tiny_square α (N+1)
    (show 0 < min 1 (δ^2/8) by positivity)
  have hd : (m:ℝ)^2*α - z ≠ 0 := by
    have he := (hα.natCast_mul (pow_ne_zero 2 (by omega : m ≠ 0))).ne_int z
    rw [Nat.cast_pow] at he
    exact sub_ne_zero.mpr he
  obtain ⟨k,hk,j,hj⟩ := signed_grid β hδ hd (lt_min_iff.mp hz).1 (lt_min_iff.mp hz).2
  refine ⟨k*m, le_trans (by omega : N ≤ m) (Nat.le_mul_of_pos_left m hk),
    (k:ℤ)^2*z+j, ?_⟩
  push_cast
  convert! hj using 2
  ring

theorem gap_hits {s u v : ℝ} (hs : 0 < s) (hi : Irrational s)
    (huv : u < v) (N : ℕ) :
    ∃ n h : ℕ, N ≤ n ∧ u < ((h:ℝ)+2)^2-s*n ∧ ((h:ℝ)+2)^2-s*n < v := by
  obtain ⟨M,hM⟩ := exists_nat_gt (v+s*N)
  obtain ⟨L,hL,z,hz⟩ := irrational_squares hi.inv ((v+u)/(2*s)) (M+2)
    (show 0 < (v-u)/(2*s) by exact div_pos (by linarith) (by positivity))
  rw [abs_lt] at hz
  have hl := hz.1
  have hr := hz.2
  field_simp at hl hr
  have hh : (N:ℝ) ≤ z := by
    by_contra! hc
    have hl' : (M:ℝ)+2 ≤ L := by exact_mod_cast hL
    nlinarith [Nat.cast_nonneg (α := ℝ) M, mul_lt_mul_of_pos_left hc hs]
  have hn : (N:ℤ) ≤ z := by exact_mod_cast hh
  refine ⟨z.toNat,L-2,by omega,?_⟩
  rw [Nat.cast_sub (by omega), Nat.cast_ofNat, sub_add_cancel,
    show ((z.toNat:ℕ):ℝ) = z by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)]
  constructor <;> linarith

theorem forced_q {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) (hf : Formula (K^2) q r) : q = shiftQ (K^2) := by
  have hr := forced_r hk hm hf
  subst r
  by_contra hq
  let ε := |q-shiftQ (K^2)|/2
  have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hq))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mode_straddles hk hm hε)
  have hc (n h : ℕ) (hn : N+1 ≤ n) :
      h < modalHeight n ↔ ((h:ℝ)+2)^2-K^2*n ≤ q := by
    rw [formula_cross hf (by omega) (by linarith [Nat.cast_nonneg (α := ℝ) h])]
    constructor <;> intro <;> linarith
  rcases lt_or_gt_of_ne hq with h|h
  · have he : q < shiftQ (K^2)-ε := by
      dsimp [ε]; rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨n,i,hn,hl,hu⟩ := gap_hits (sq_pos_of_pos hk) hi he (N+1)
    have hh : modalHeight n ≤ i := le_of_not_gt (mt (hc _ _ hn).mp hl.not_ge)
    have hh' : (modalHeight n : ℝ) ≤ i := by exact_mod_cast hh
    nlinarith [(hN n (by omega)).2, Nat.cast_nonneg (α := ℝ) (modalHeight n)]
  · have he : shiftQ (K^2)+ε < q := by
      dsimp [ε]; rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨n,i,hn,hl,hu⟩ := gap_hits (sq_pos_of_pos hk) hi he (N+1)
    have hh := (hc n i hn).mpr hu.le
    have hh' : (i:ℝ)+1 ≤ modalHeight n := by exact_mod_cast hh
    nlinarith [(hN n (by omega)).1, Nat.cast_nonneg (α := ℝ) i]

theorem exact_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Irrational (K^2)) :
    (∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) ↔ CloseChecks (K^2) := by
  constructor
  · rintro ⟨J,q,r,hj,hj',hf⟩
    have he := scale_unique.unique (y₁ := J) (y₂ := K) ⟨hj,hj'⟩ ⟨hk,hm⟩
    subst J
    have hr := forced_r hk hm hf
    have hq := forced_q hk hm hi hf
    subst r q
    apply (reduction hk hm).mpr
    simpa only [Formula,sub_eq_add_neg] using hf
  · intro hc
    refine ⟨K,shiftQ (K^2),-1,hk,hm,?_⟩
    simpa only [Formula,sub_eq_add_neg] using (reduction hk hm).mp hc

/-! ## Second-order expansion along close switches -/

def loss2 (m k : ℝ) := loss m k + (k^6/15 - k^4/12 + 7*k^2/240)/m^5

lemma loss2_step (m k : ℝ) (hm : 0 < m) :
    loss2 m (k+1) = loss2 m k +
      (2*gap m k + 2*(gap m k)^3/3 + 2*(gap m k)^5/5) := by
  rw [loss2, loss2, loss_step _ _ hm]
  unfold gap
  field_simp
  ring

lemma log_step2 {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/2) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-3*v^7) ≤ (1-v)/(1+v) ∧
      (1-v)/(1+v) ≤ exp (-(2*v+2*v^3/3+2*v^5/5)) := by
  rw [ratio_exp hv (by linarith), exp_le_exp, exp_le_exp]
  have he := Real.log_div_le_sum_range_add hv (by linarith) 3
  have hf := Real.sum_range_le_log_div hv (by linarith) 3
  norm_num [sum_range_succ] at he hf
  have hb : 2*(v^7/(1-v^2)) ≤ 3*v^7 := by
    rw [← mul_div_assoc, div_le_iff₀ (by nlinarith : 0 < 1-v^2)]
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ 3*(1-v^2) by nlinarith)
      (show 0 ≤ v^7 by positivity)]
  constructor <;> linarith

lemma seventh (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    3*k^8/m^7 + 3*(gap m k)^7 ≤ 3*(k+1)^8/m^7 := by
  unfold gap
  rw [div_pow, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have he := pow_le_pow_left₀ (by positivity) (show k+1/2 ≤ k+1 by linarith) 7
  linarith only [he, mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hk (show k ≤ k+1 by linarith) 7) hk]

lemma ratio_sandwich (n k : ℕ) (hk : 2*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - 3*(k:ℝ)^8/(width n)^7) ≤ ratio n k ∧
      ratio n k ≤ exp (-loss2 (width n) k) := by
  have hm := width_pos n
  induction k with
  | zero => simp [loss2, loss, qarg]
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    rw [ratio_step, Nat.cast_succ, loss2_step _ _ hm]
    have hv : 0 ≤ gap (width n) k := by unfold gap; positivity
    have hv' : gap (width n) k ≤ 1/2 := by rw [gap, div_le_iff₀ hm]; linarith
    obtain ⟨hl,hu⟩ := ih (by linarith)
    obtain ⟨ha,hb⟩ := log_step2 hv hv'
    constructor
    · refine le_trans ?_ (mul_le_mul hl ha (exp_pos _).le (ratio_nonneg _ _))
      rw [← exp_add, exp_le_exp]
      linarith only [seventh _ _ hm (Nat.cast_nonneg (α := ℝ) k)]
    · rw [neg_add, exp_add]
      exact mul_le_mul hu hb ((exp_pos _).le.trans ha) (exp_pos _).le

def logFix (p x c : ℝ) := p/12-p^3/15+p^2*x/12-7*p*x^2/240 - c*p^4*x

lemma loss2_cast (m k c : ℝ) (hm : 0 < m) :
    -loss2 m k - c*k^8/m^7 =
      -qarg m k + (-(qarg m k)^2/6 / m + logFix (qarg m k) m⁻¹ c / m^2) := by
  unfold logFix loss2 loss qarg
  field_simp
  ring

section Limits

variable {ι : Type} {l : Filter ι} {m u v p : ι → ℝ} {U V z : ℝ}

lemma exp_small_limit (hm : Tendsto m l atTop) (hu : Tendsto u l (𝓝 U))
    (hv : Tendsto v l (𝓝 V)) :
    Tendsto (fun i => m i ^ 2 * (exp (u i/m i+v i/m i^2) - (1+u i/m i))) l
      (𝓝 (V + U^2/2)) := by
  let d := fun i => u i/m i+v i/m i^2
  have hm' := hm.eventually (eventually_gt_atTop 0)
  have ht : Tendsto (fun i => u i + v i/m i) l (𝓝 U) := by
    simpa only [add_zero] using hu.add (hv.div_atTop hm)
  have hd : Tendsto d l (𝓝 0) := by
    refine (ht.div_atTop hm).congr' ?_
    filter_upwards [hm'] with i hi
    dsimp [d]
    field_simp
  have he : Tendsto (fun i => m i ^ 2 * (exp (d i) - (1+d i+(d i)^2/2))) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _)
      ?_ (((ht.abs.pow 3).mul_const (4/18)).div_atTop hm)
    filter_upwards [hm', hd.abs.eventually_le_const (show |(0:ℝ)| < 1 by norm_num)] with i hi hi'
    have hb := Real.exp_bound hi' (by decide : 0 < 3)
    norm_num [sum_range_succ, Nat.factorial] at hb
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hi)]
    refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
    rw [show d i = (u i + v i/m i)/m i by dsimp [d]; field_simp,
      abs_div, abs_of_pos hi]
    field_simp
    ring
  have hc := he.add (hv.add ((ht.pow 2).div_const 2))
  rw [zero_add] at hc
  refine hc.congr' ?_
  filter_upwards [hm'] with i hi
  dsimp [d]
  field_simp
  ring

def bSecond (z : ℝ) := z/12-z^3/15+z^4/72

lemma exp_ratio_limit (hm : Tendsto m l atTop) (hp : Tendsto p l (𝓝 z)) (c : ℝ) :
    Tendsto (fun i => m i ^ 2 * (exp (-p i+(-(p i)^2/6/m i + logFix (p i) (m i)⁻¹ c/m i^2)) -
      exp (-p i)*(1-(p i)^2/(6*m i)))) l (𝓝 (exp (-z)*bSecond z)) := by
  have hu := ((hp.pow 2).neg).div_const 6
  have hv : Tendsto (fun i => logFix (p i) (m i)⁻¹ c) l (𝓝 (logFix z 0 c)) := by
    have ht := hm.inv_tendsto_atTop
    unfold logFix
    simpa only [Pi.inv_apply] using
      ((((hp.div_const 12).sub ((hp.pow 3).div_const 15)).add
        (((hp.pow 2).mul ht).div_const 12)).sub
          ((((hp.const_mul 7).mul (ht.pow 2)).div_const 240))).sub
          ((((hp.pow 4).const_mul c).mul ht))
  have he := hp.neg.rexp.mul (exp_small_limit hm hu hv)
  rw [show logFix z 0 c + (-z^2/6)^2/2 = bSecond z by unfold logFix bSecond; ring] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [exp_add (-p i)]
  ring

variable {n k : ι → ℕ}

lemma bin_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (ratio (n i) (k i) - exp (-t)*(1-t^2/(6*w)))) l (𝓝 (exp (-z)*bSecond z)) := by
  have hk : ∀ᶠ i in l, 2 * (k i : ℝ) ≤ width (n i) := by
    filter_upwards [hp.eventually_le_const (lt_add_one z),
      hm.eventually (eventually_ge_atTop (4*(z+1)))] with i hi hi'
    rw [qarg, div_le_iff₀ (width_pos _)] at hi
    have hh := width_pos (n i)
    nlinarith [mul_le_mul_of_nonneg_right hi' hh.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (exp_ratio_limit hm hp 3)
    (exp_ratio_limit hm hp 0) ?_ ?_
  · filter_upwards [hk] with i hi
    rw [← loss2_cast _ _ _ (width_pos _)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (ratio_sandwich _ _ hi).1 le_rfl) (sq_nonneg _)
  · filter_upwards [hk] with i hi
    rw [← loss2_cast _ _ _ (width_pos _), zero_mul, zero_div, sub_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (ratio_sandwich _ _ hi).2 le_rfl) (sq_nonneg _)

def kernel2 (z : ℝ) :=
  exp (-z) * (9/4 - lin z*z^2/6 + pol z * bSecond z)

lemma kernel_second (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z)) :
    Tendsto (fun i =>
      let w := width (n i)
      let t := qarg w (k i)
      w^2 * (kernel (n i) (k i) - (leading t + corr t/w))) l (𝓝 (kernel2 z)) := by
  let w i := width (n i)
  let t i := qarg (w i) (k i)
  have hb := bin_second hm hp
  have h₁ : Tendsto (fun i => w i * (ratio (n i) (k i) - exp (-t i))) l
      (𝓝 (0 - exp (-z)*z^2/6)) := by
    refine ((hb.div_atTop hm).sub ((hp.neg.rexp.mul (hp.pow 2)).div_const 6)).congr'
      (Eventually.of_forall fun i => ?_)
    dsimp [t, w]
    have hi := width_pos (n i)
    field_simp
    ring
  have h₂ : Tendsto (fun i => ratio (n i) (k i)) l (𝓝 (exp (-z))) := by
    have he := (h₁.div_atTop hm).add hp.neg.rexp
    rw [zero_add] at he
    refine he.congr' (Eventually.of_forall fun i => ?_)
    dsimp [w,t]
    have hi := width_pos (n i)
    field_simp
    ring
  have hpol : Continuous pol := by unfold pol; fun_prop
  have hlin : Continuous lin := by unfold lin; fun_prop
  have he := ((hb.mul (hpol.tendsto z |>.comp hp)).add
    (h₁.mul (hlin.tendsto z |>.comp hp))).add (h₂.mul_const (9/4))
  convert! he using 2
  · rename_i i
    dsimp [Function.comp, t, w]
    rw [kernel_eq _ _ _ _ rfl rfl, leading, corr]
    have hi := width_pos (n i)
    field_simp
    ring
  · unfold kernel2
    ring

lemma remainder_point (f g ψ G : ℝ → ℝ) (p z : ℝ)
    (hf : ∀ x, HasDerivAt f (ψ x * G x) x)
    (hg : ∀ x, HasDerivAt g (G x) x)
    (hn : ∀ x, p ≠ x → G x ≠ 0) :
    ∃ c ∈ Set.uIcc z p, f p - f z = ψ c * (g p - g z) := by
  have he (a b : ℝ) (hab : a < b) (hp : p = a ∨ p = b) :
      ∃ c ∈ Set.Icc a b, f b - f a = ψ c * (g b - g a) := by
    obtain ⟨c,hc,hh⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
      (fun x => ψ x * G x) hab (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => hf x) g G (fun x _ => (hg x).continuousAt.continuousWithinAt)
        (fun x _ => hg x)
    refine ⟨c, Set.Ioo_subset_Icc_self hc, ?_⟩
    apply mul_right_cancel₀ (hn c (by rcases hp with h|h <;> grind))
    linarith only [hh]
  rcases lt_trichotomy z p with h|h|h
  · rw [Set.uIcc_of_le h.le]
    exact he z p h (.inr rfl)
  · subst z
    exact ⟨p,Set.left_mem_uIcc,by simp⟩
  · rw [Set.uIcc_of_ge h.le]
    obtain ⟨c,hc,hc'⟩ := he p z h (.inl rfl)
    exact ⟨c,hc,by linarith⟩

lemma fourth_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, leading p - cubic z (p-z) = lead4 c * ((p-z)^4/24) := by
  have hf (x : ℝ) : HasDerivAt (fun t => cubic t (p-t)) (lead4 x*((p-x)^3/6)) x := by
    rw [← mul_div_assoc]
    exact cubic_der p x
  have hg (x : ℝ) : HasDerivAt (fun t => -(p-t)^4/24) ((p-x)^3/6) x := by
    convert! (((((hasDerivAt_id' x).const_sub p).pow 4).neg).div_const 24) using 1
    norm_num
    ring
  obtain ⟨c,hc,h⟩ := remainder_point _ _ lead4 (fun x => (p-x)^3/6) p z hf hg
    (by intro x hx; exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hx)) (by norm_num))
  refine ⟨c,hc,?_⟩
  have he : cubic p (p-p) = leading p := by simp [cubic]
  rw [he] at h
  linarith only [h]

lemma second_remainder (p z : ℝ) :
    ∃ c ∈ Set.uIcc z p, corr p - (corr z + corr1 z*(p-z)) = corr2 c * ((p-z)^2/2) := by
  have hg (x : ℝ) : HasDerivAt (fun t => -(p-t)^2/2) (p-x) x := by
    convert! (((((hasDerivAt_id' x).const_sub p).pow 2).neg).div_const 2) using 1
    norm_num
  obtain ⟨c,hc,h⟩ := remainder_point _ _ corr2 (fun x => p-x) p z
    (linear_der p) hg (by intro x hx; exact sub_ne_zero.mpr hx)
  exact ⟨c,hc,by linarith only [h]⟩

lemma tendsto_mid {c : ι → ℝ} (hp : Tendsto p l (𝓝 z))
    (hc : ∀ i, c i ∈ Set.uIcc z (p i)) : Tendsto c l (𝓝 z) := by
  have hlo := (tendsto_const_nhds (x := z)).min hp
  have hhi := (tendsto_const_nhds (x := z)).max hp
  rw [min_self] at hlo
  rw [max_self] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun i => (hc i).1) (fun i => (hc i).2)

def pointCorrection (z D : ℝ) := kernel2 z + lead4 z*(D^2/24) + corr2 z*(D/2)

lemma point_limit {D : ℝ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hp : Tendsto (fun i => qarg (width (n i)) (k i)) l (𝓝 z))
    (hd : Tendsto (fun i => width (n i) * (qarg (width (n i)) (k i) - z)^2) l (𝓝 D)) :
    Tendsto (fun i => (width (n i))^2 * (kernel (n i) (k i) -
      approx z (width (n i)) (qarg (width (n i)) (k i)-z))) l (𝓝 (pointCorrection z D)) := by
  let p := fun i => qarg (width (n i)) (k i)
  choose c hc he using fun i => fourth_remainder (p i) z
  choose b hb hf using fun i => second_remainder (p i) z
  have hu := ((show Continuous lead4 by unfold lead4; fun_prop).tendsto z).comp (tendsto_mid hp hc)
  have hv := ((show Continuous corr2 by unfold corr2; fun_prop).tendsto z).comp (tendsto_mid hp hb)
  refine (((kernel_second hm hp).add (hu.mul ((hd.pow 2).div_const 24))).add
    (hv.mul (hd.div_const 2))).congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp, approx]
  have h₁ := (he i).symm
  have h₂ := (hf i).symm
  dsimp [p] at h₁ h₂
  have hi := width_pos (n i)
  field_simp
  linear_combination 48*width (n i)*h₁ + 48*h₂

variable {L : ι → ℝ} {s w a r : ℝ}

lemma tilt_square_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => m i * (tilt (m i) (L i) a r)^2) l (𝓝 (4*(a^2*s)*r^2)) := by
  have he := (((hw.const_mul (4*a^2)).mul_const (r^2)).div_atTop hm).const_add (4*(a^2*s)*r^2)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  dsimp [tilt]
  field_simp
  ring

lemma tendsto_zero_sq {u : ι → ℝ} (hu : Tendsto (fun i => u i ^ 2) l (𝓝 0)) :
    Tendsto u l (𝓝 0) := by
  have he := hu.sqrt
  rw [sqrt_zero] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [sqrt_sq_eq_abs, sub_zero, Real.norm_eq_abs] using he

lemma tilt_limit (hm : Tendsto m l atTop)
    (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => tilt (m i) (L i) a r) l (𝓝 0) := by
  apply tendsto_zero_sq
  refine ((tilt_square_limit hm hw a r).div_atTop hm).congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
  field_simp

lemma drift_limit (hw : Tendsto (fun i => (L i)^2-s*m i) l (𝓝 w)) (a r : ℝ) :
    Tendsto (fun i => drift s (m i) (L i) a r) l (𝓝 (a^2*w+r^2)) :=
  (hw.const_mul (a^2)).add_const (r^2)

lemma offset_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) :
    Tendsto (fun i => width (n i)^2 * (kernel (n i) (k i) -
      approx (a^2*s) (width (n i)) (drift s (width (n i)) (L i) a r/width (n i) +
        tilt (width (n i)) (L i) a r))) l (𝓝 (pointCorrection (a^2*s) (4*(a^2*s)*r^2))) := by
  let m := fun i => width (n i)
  let p := fun i => qarg (m i) (k i)
  let b := fun i => drift s (m i) (L i) a r
  let c := fun i => tilt (m i) (L i) a r
  have he (i) : p i - a^2*s = b i/m i + c i := by
    dsimp [p,b,c,qarg,drift,tilt,m]
    rw [hk i]
    have := width_pos (n i)
    field_simp
    ring
  have hb := drift_limit hw a r
  have hc := tilt_limit hm hw a r
  have hd : Tendsto p l (𝓝 (a^2*s)) := by
    have hf := ((hb.div_atTop hm).add hc).add_const (a^2*s)
    rw [zero_add,zero_add] at hf
    refine hf.congr' (Eventually.of_forall fun i => ?_)
    exact (sub_eq_iff_eq_add.mp (he i)).symm
  have hsq : Tendsto (fun i => m i*(p i-a^2*s)^2) l (𝓝 (4*(a^2*s)*r^2)) := by
    have hf := (((hb.pow 2).div_atTop hm).add (((hb.mul hc).const_mul 2))).add
      (tilt_square_limit hm hw a r)
    simp only [mul_zero, zero_add] at hf
    refine hf.congr' (Eventually.of_forall fun i => ?_)
    change b i ^ 2 / m i + 2*(b i*c i) + m i*c i^2 = m i*(p i-a^2*s)^2
    rw [he]
    have : 0 < m i := width_pos _
    field_simp
    ring
  exact (point_limit hm hd hsq).congr' (Eventually.of_forall fun i =>
    by dsimp only; rw [show qarg (width (n i)) (k i) - a^2*s = _ from he i])

def extra (z B D T : ℝ) :=
  lead2 z*(B^2+T)/2 + lead3 z*B*D/2 + corr1 z*B

def coefficient (s w a r : ℝ) :=
  pointCorrection (a^2*s) (4*(a^2*s)*r^2) +
    extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2)

lemma extra_limit (hpos : ∀ i, 0 < m i) (hm : Tendsto m l atTop) (hw : Tendsto (fun i => L i ^ 2-s*m i) l (𝓝 w))
    (a r : ℝ) :
    Tendsto (fun i =>
      let b := drift s (m i) (L i) a r
      let c := tilt (m i) (L i) a r
      (m i)^2 * ((approx (a^2*s) (m i) (b/m i+c) + approx (a^2*s) (m i) (b/m i-c))/2 -
        localApprox s (m i) (L i) a r)) l
      (𝓝 (extra (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*a^2*w*r^2))) := by
  let z := a^2*s
  have hb := drift_limit hw a r
  have hc := tilt_square_limit hm hw a r
  have ht := (hw.const_mul (4*a^2)).mul_const (r^2)
  have he := (((((hb.pow 2).add ht).const_mul (lead2 z)).div_const 2).add
    (((hb.const_mul (lead3 z)).mul (((hb.pow 2).div_atTop hm).add (hc.const_mul 3))).div_const 6)).add
      (hb.const_mul (corr1 z))
  convert! he using 2
  · rename_i i
    let b := drift s (m i) (L i) a r
    let c := tilt (m i) (L i) a r
    have hi := hpos i
    have heq : m i^2*c^2 = m i*(4*(a^2*s)*r^2)+4*a^2*(L i^2-s*m i)*r^2 := by
      dsimp [c,tilt]
      field_simp
      ring
    dsimp only [localApprox,z]
    rw [avg_eq hi heq]
    field_simp
    ring
  · unfold extra z
    ring

lemma pair_limit {k' : ι → ℕ} (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => L i ^ 2-s*width (n i)) l (𝓝 w))
    (hk : ∀ i, (k i : ℝ) = a*L i+r) (hk' : ∀ i, (k' i : ℝ) = a*L i-r) :
    Tendsto (fun i => width (n i)^2 *
      ((kernel (n i) (k i)+kernel (n i) (k' i))/2-localApprox s (width (n i)) (L i) a r))
      l (𝓝 (coefficient s w a r)) := by
  have hu := offset_limit hm hw hk
  have hv := offset_limit (k := k') (r := -r) (a := a) hm hw
    (fun i => by rw [hk']; ring)
  have he := ((hu.add hv).div_const 2).add (extra_limit (fun i => width_pos (n i)) hm hw a r)
  convert! he using 2
  · rename_i i
    dsimp only
    rw [show drift s (width (n i)) (L i) a (-r) = drift s (width (n i)) (L i) a r by
      unfold drift; rw [neg_sq],
      show tilt (width (n i)) (L i) a (-r) = -tilt (width (n i)) (L i) a r by unfold tilt; ring]
    simp only [sub_eq_add_neg]
    ring
  · rw [neg_sq, coefficient]
    ring

def blockCorrection (s w : ℝ) (j : ℕ) :=
  ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), coefficient s w (j+1) ((u:ℝ)-v)

def nextCoeff (s w : ℝ) := ∑' j : ℕ, blockCorrection s w j

variable {h : ι → ℕ}

lemma block_limit (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-s*width (n i)) l (𝓝 w)) (j : ℕ) :
    Tendsto (fun i => width (n i)^2 * (block (n i) (h i) j -
      model s (width (n i)) (h i+2) (j+1))) l (𝓝 (blockCorrection s w j)) := by
  simp only [block_avg, show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp, ← sum_local,
    ← sum_sub_distrib, mul_sum, blockCorrection]
  apply tendsto_finsetSum
  intro u hu
  apply tendsto_finsetSum
  intro v hv
  push_cast
  apply pair_limit hm hw
  · intro i
    rw [offset_cast _ _ _ _ hv]
  · intro i
    rw [offset_cast _ _ _ _ hu]
    ring

lemma second_expansion {K : ℝ} (hk : 0 < K) (hK : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hm : Tendsto (fun i => width (n i)) l atTop)
    (hw : Tendsto (fun i => ((h i:ℝ)+2)^2-K^2*width (n i)) l (𝓝 w))
    (hh : ∀ᶠ i in l, 1 ≤ h i ∧ h i < n i ∧ Window (K^2) (width (n i)) (h i+2)) :
    Tendsto (fun i => width (n i)^2 * (comparison (n i) (h i) -
      (-curvature (K^2)*residual (K^2) (n i) (h i))/width (n i))) l
        (𝓝 (nextCoeff (K^2) w)) := by
  have he := tendsto_tsum_of_dominated_convergence cost_sum.summable
    (block_limit hm hw)
  have hg : ∀ᶠ i in l, ∀ j : ℕ, ‖width (n i)^2 * (block (n i) (h i) j -
      model (K^2) (width (n i)) (h i+2) (j+1))‖ ≤ cost (j+1) := by
    filter_upwards [hh] with i hi
    intro j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos (width_pos _))).mp (block_estimate hi.2.2)
  refine (he hg).congr' ?_
  filter_upwards [hh] with i hi
  rw [shift_formula hk hK]
  exact (((block_sum (n i) (h i) hi.1 hi.2.1).sub
    (model_sum hk hK (width (n i)) (h i+2))).mul_left _).tsum_eq

end Limits

lemma exp_eight_up : exp (8+7/100) ≤ 3400 := by
  have he := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) 8
  rw [← exp_nat_mul] at he
  norm_num at he
  rw [exp_add]
  refine (mul_le_mul he (exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 7/100) (by norm_num)) (exp_pos _).le (by norm_num)).trans ?_
  norm_num

lemma two_lower {s : ℝ} (hs : s ≤ 269/100) :
    exp (-s)/3400 ≤ exp (-(2^2*s)) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<3400)]
  exact le_trans (by rw [← exp_add, exp_le_exp]; linarith)
    (mul_le_mul_of_nonneg_left exp_eight_up (exp_pos _).le)

lemma base_tail {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)))| ≤ 100*exp (-s)/10000 := by
  have hp : 0 < s := by linarith
  have hh := base_general (sqrt_pos_of_pos hp)
  rw [sq_sqrt hp.le] at hh
  have ht := three_tail hs (c := 100) (by norm_num) (baseTerm s) hh (fun a ha => by
    have ha' : 1 ≤ a := by linarith
    have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
    have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
    have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
    rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
      ← mul_assoc 100]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h₁ : a^2*s ≤ 3*a^2 := by nlinarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    have h₃ : 0 ≤ a^2*s := by positivity
    rw [pol, abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
      mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*s)), pow_nonneg (show 0 ≤ a by linarith) 4])
  convert! ht using 2
  unfold baseTerm leading
  ring_nf

lemma sharp_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    267/100 ≤ K^2 ∧ K^2 ≤ 269/100 := by
  have ha : √(267/100) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by norm_num), sqrt_le_sqrt (by norm_num)⟩
  have hb : √(269/100) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by norm_num), sqrt_le_sqrt (by norm_num)⟩
  have hd := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  constructor
  · rw [← show √(267/100) ≤ K ↔ 267/100 ≤ K^2 by rw [sqrt_le_iff, and_iff_right hk.le]]
    by_contra! h
    have he := slope_strict (scale_range hk hm) ha h
    rw [hd] at he
    have ht := (abs_le.mp (base_tail (s := 267/100) (by norm_num) (by norm_num))).2
    unfold pol at ht
    linarith only [ht, he, two_bound (s := 267/100) (by norm_num), exp_pos (-(267/100))]
  · rw [← le_sqrt hk.le (by norm_num : (0:ℝ) ≤ 269/100)]
    by_contra! h
    have he := slope_strict hb (scale_range hk hm) h
    rw [hd] at he
    have ht := (abs_le.mp (base_tail (s := 269/100) (by norm_num) (by norm_num))).1
    unfold pol at ht
    linarith only [ht, he, two_lower (s := 269/100) le_rfl, exp_pos (-(269/100))]

lemma sharp_tests {s : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100) :
    -102/100 ≤ polyTest s (354/100) 1 ∧ 3900 ≤ polyTest s (354/100) 2 ∧
    polyTest s (365/100) 1 ≤ -174/100 ∧ polyTest s (365/100) 2 ≤ 4600 := by
  have hd : 0 ≤ s-267/100 := by linarith
  have hd' : s-267/100 ≤ 2/100 := by linarith
  have h₂ := pow_le_pow_left₀ hd hd' 2
  have h₃ := pow_le_pow_left₀ hd hd' 3
  have h₄ := pow_le_pow_left₀ hd hd' 4
  have h₂' := pow_nonneg hd 2
  have h₃' := pow_nonneg hd 3
  have h₄' := pow_nonneg hd 4
  unfold polyTest
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma sharp_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    354/100 ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ 365/100 := by
  obtain ⟨hs,hs'⟩ := sharp_scale hk hm
  obtain ⟨hl,hr⟩ := scale_refined hk hm
  have hc := neg_pos.mpr (scale_curv hk hm)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sharp_tests hs hs'
  have he₁ := exp_pos (-(K^2))
  have he₂ := exp_pos (-(2^2*K^2))
  constructor
  · have ht := (abs_le.mp (test_tail (q := 354/100) hl hr (by norm_num) (by norm_num))).1
    apply le_of_mul_le_mul_left _ hc
    linear_combination ht + mul_le_mul_of_nonneg_right h₁ he₁.le +
      mul_le_mul_of_nonneg_right h₂ he₂.le + 3900 * two_lower hs' +
      (39/34-102/100-1/10) * he₁.le
  · have ht := (abs_le.mp (test_tail (q := 365/100) hl hr (by norm_num) (by norm_num))).2
    apply le_of_mul_le_mul_left _ hc
    linear_combination ht + mul_le_mul_of_nonneg_right h₃ he₁.le +
      mul_le_mul_of_nonneg_right h₄ he₂.le + 4600 * two_bound hl +
      (174/100-1/10-46/29) * he₁.le

def plain (s w a r : ℝ) :=
  let z := a^2*s
  let B := a^2*w+r^2
  let D := 4*z*r^2
  let T := 4*a^2*w*r^2
  (9/4 - lin z*z^2/6 + pol z*bSecond z) +
  (4*z^2-44*z+99)*(D^2/24) +
  (-2/3*z^4+22/3*z^3-41/2*z^2+28*z-35)*(D/2) +
  (4*z^2-28*z+35)*(B^2+T)/2 + (-4*z^2+36*z-63)*B*D/2 +
  (2/3*z^4-14/3*z^3+13/2*z^2-15*z+20)*B

lemma coeff_plain (s w a r : ℝ) :
    coefficient s w a r = plain s w a r * exp (-(a^2*s)) := by
  unfold coefficient pointCorrection extra kernel2 lead2 lead3 lead4 corr1 corr2 plain
  ring

lemma abs_monomial {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) (i j k l : ℕ) (hk : k+l ≤ 12) :
    -(3^i*4^j*a^12) ≤ s^i*w^j*a^k*r^l ∧ s^i*w^j*a^k*r^l ≤ 3^i*4^j*a^12 := by
  rw [← abs_le, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow, abs_of_pos
    (by linarith : 0 < a)]
  have hp : 0 < a := by linarith
  calc
    _ ≤ (3:ℝ)^i*4^j*a^k*a^l := by gcongr
    _ ≤ _ := by
      rw [mul_assoc _ (a^k) (a^l), ← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hk) (by positivity)

lemma plain_bound {s w a r : ℝ} (hs : |s| ≤ 3) (hw : |w| ≤ 4) (ha : 1 ≤ a)
    (hr : |r| ≤ a) : |plain s w a r| ≤ 20000*a^12 := by
  have h := abs_monomial hs hw ha hr
  unfold plain lin pol bSecond
  rw [abs_le]
  constructor <;> linarith only [show 0 ≤ a^12 by positivity,
    h 2 2 8 0 (by decide),
    h 2 1 6 2 (by decide),
    h 2 0 4 4 (by decide),
    h 1 2 6 0 (by decide),
    h 1 1 4 2 (by decide),
    h 1 0 2 4 (by decide),
    h 0 2 4 0 (by decide),
    h 0 1 2 2 (by decide),
    h 0 0 0 4 (by decide),
    h 3 1 8 2 (by decide),
    h 3 0 6 4 (by decide),
    h 4 0 8 4 (by decide),
    h 4 1 10 0 (by decide),
    h 4 0 8 2 (by decide),
    h 3 1 8 0 (by decide),
    h 3 0 6 2 (by decide),
    h 2 1 6 0 (by decide),
    h 2 0 4 2 (by decide),
    h 1 1 4 0 (by decide),
    h 1 0 2 2 (by decide),
    h 0 1 2 0 (by decide),
    h 0 0 0 2 (by decide),
    h 5 0 10 2 (by decide),
    h 3 0 6 0 (by decide),
    h 0 0 0 0 (by decide),
    h 5 0 10 0 (by decide),
    h 6 0 12 0 (by decide),
    h 4 0 8 0 (by decide),
    h 1 0 2 0 (by decide)]

def plainBlock (s q : ℝ) (j : ℕ) :=
  ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), plain s (q-5*s/2) (j+1) ((u:ℝ)-v)

lemma block_plain (s q : ℝ) (j : ℕ) :
    blockCorrection s (q-5*s/2) j = plainBlock s q j * exp (-(((j:ℝ)+1)^2*s)) := by
  simp only [blockCorrection, coeff_plain, plainBlock, sum_mul]

lemma shifted_bound {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) (i j : ℕ) :
    -((1/100)^i*(6/100)^j) ≤ (s-268/100)^i * (q-36/10)^j ∧
      (s-268/100)^i * (q-36/10)^j ≤ (1/100)^i*(6/100)^j := by
  have ha : |s-268/100| ≤ 1/100 := by rw [abs_le]; constructor <;> linarith
  have hb : |q-36/10| ≤ 6/100 := by rw [abs_le]; constructor <;> linarith
  rw [← abs_le, abs_mul, abs_pow, abs_pow]
  gcongr

lemma eval_block_0 (s q : ℝ) :
    plainBlock s q 0 = (2)*s^2*q^2 +
    (-44/3)*s^3*q +
    (3001/120)*s^4 +
    (-14)*s*q^2 +
    (153/2)*s^2*q +
    (-2119/20)*s^3 +
    (35/2)*q^2 +
    (-205/2)*s*q +
    (1175/8)*s^2 +
    (2/3)*s^4*q +
    (-21/10)*s^5 +
    (20)*q +
    (-199/4)*s +
    (9/4) +
    (1/18)*s^6 := by
  simp only [plainBlock, sum_range_succ, sum_range_zero, plain, pol, lin, bSecond]
  push_cast
  ring

lemma bound_block_0 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 0 ≤ 51/100 := by
  rw [eval_block_0]
  have h := shifted_bound hs hs' hq hq'
  linarith only [h 2 2, h 3 1, h 4 0, h 1 2, h 2 1, h 3 0, h 0 2, h 1 1, h 2 0, h 4 1, h 5 0, h 0 1, h 1 0, h 6 0]

lemma eval_block_1 (s q : ℝ) :
    plainBlock s q 1 = (2048)*s^2*q^2 +
    (-57344/3)*s^3*q +
    (30336)*s^2*q +
    (675968/15)*s^4 +
    (-323136/5)*s^3 +
    (32680)*s^2 +
    (-3584)*s*q^2 +
    (-13280)*s*q +
    (-4696)*s +
    (1120)*q^2 +
    (1160)*q +
    (84) +
    (8192/3)*s^4*q +
    (-169984/15)*s^5 +
    (8192/9)*s^6 := by
  simp only [plainBlock, sum_range_succ, sum_range_zero, plain, pol, lin, bSecond]
  push_cast
  ring

lemma bound_block_1 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 1 ≤ -2600 := by
  rw [eval_block_1]
  have h := shifted_bound hs hs' hq hq'
  linarith only [h 2 2, h 3 1, h 2 1, h 4 0, h 3 0, h 2 0, h 1 2, h 1 1, h 1 0, h 0 2, h 0 1, h 4 1, h 5 0, h 6 0]

lemma eval_block_2 (s q : ℝ) :
    plainBlock s q 2 = (118098)*s^2*q^2 +
    (-1495908)*s^3*q +
    (2473497/2)*s^2*q +
    (195537483/40)*s^4 +
    (-78229719/20)*s^3 +
    (8690895/8)*s^2 +
    (-91854)*s*q^2 +
    (-557685/2)*s*q +
    (-347679/4)*s +
    (25515/2)*q^2 +
    (12960)*q +
    (3561/4) +
    (354294)*s^4*q +
    (-20608101/10)*s^5 +
    (531441/2)*s^6 := by
  simp only [plainBlock, sum_range_succ, sum_range_zero, plain, pol, lin, bSecond]
  push_cast
  ring

lemma bound_block_2 {s q : ℝ} (hs : 267/100 ≤ s) (hs' : s ≤ 269/100)
    (hq : 354/100 ≤ q) (hq' : q ≤ 365/100) :
    plainBlock s q 2 ≤ 0 := by
  rw [eval_block_2]
  have h := shifted_bound hs hs' hq hq'
  linarith only [h 2 2, h 3 1, h 2 1, h 4 0, h 3 0, h 2 0, h 1 2, h 1 1, h 1 0, h 0 2, h 0 1, h 4 1, h 5 0, h 6 0]

lemma correction_tail {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    20000*((j:ℝ)+4)^14 * exp (-(((j:ℝ)+4)^2*s)) ≤ exp (-s)/1000 * (1/2)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight 5
    rw [← exp_nat_mul] at he
    norm_num at he
    calc
      _ ≤ exp (-(4^2*s)) * exp 40 := by
        linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-(4^2*s))).le,
          exp_pos (-(4^2*s))]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+4 = j+4+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc]
    let a := (j:ℝ)+4
    have ha : 4 ≤ a := by simp [a]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-((a+1)^2*s)) ≤ exp (-(a^2*s))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change 20000*(a+1)^14 * _ ≤ 20000*a^14 * _ * _
    calc
      _ ≤ 20000*(5/4*a)^14 * (exp (-(a^2*s))/2900) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^14*exp (-(a^2*s)) by positivity]

lemma tail_actual {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (j : ℕ) : |blockCorrection s (q-5*s/2) (j+3)| ≤ exp (-s)/1000*(1/2)^j := by
  rw [block_plain, abs_mul, abs_of_pos (exp_pos _), Nat.cast_add, Nat.cast_ofNat,
    show (j:ℝ)+3+1 = j+4 by ring]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (correction_tail hs j)
  have hw : |q-5*s/2| ≤ 4 := by rw [abs_le]; constructor <;> linarith
  have ht : |s| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  let c := 20000*((j:ℝ)+4)^12
  have he : 20000*((j:ℝ)+4)^14 = ∑ _u ∈ range (j+3+1), ∑ _v ∈ range (j+3+1), c := by
    simp only [sum_const, nsmul_eq_mul, card_range, c]
    push_cast
    ring
  rw [he]
  unfold plainBlock
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro u hu
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro v hv
  rw [mem_range] at hu hv
  have hu' : (u:ℝ) < j+4 := by exact_mod_cast hu
  have hv' : (v:ℝ) < j+4 := by exact_mod_cast hv
  push_cast
  rw [show (j:ℝ)+3+1 = j+4 by ring]
  apply plain_bound ht hw
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  · rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) v, Nat.cast_nonneg (α := ℝ) u]

theorem correction_neg {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    nextCoeff (K^2) (shiftQ (K^2)-5*K^2/2) < 0 := by
  obtain ⟨hs,hs'⟩ := sharp_scale hk hm
  obtain ⟨hq,hq'⟩ := sharp_shift hk hm
  obtain ⟨hl,hr⟩ := scale_refined hk hm
  obtain ⟨ha,hb⟩ := shift_range hk hm
  let s := K^2
  let q := shiftQ s
  let f := blockCorrection s (q-5*s/2)
  have ht : ∀ j : ℕ, |f (j+3)| ≤ exp (-s)/1000*(1/2)^j := tail_actual hl hr ha hb
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (exp (-s)/1000)
  have hh : Summable (fun j => f (j+3)) :=
    Summable.of_norm_bounded hg.summable (by simpa only [Real.norm_eq_abs] using ht)
  have hu := hasSum_le (fun j => (le_abs_self _).trans (ht j)) hh.hasSum hg
  have he := (hasSum_nat_add_iff 3 (f := f)).mp hh.hasSum
  change ∑' j, f j < 0
  rw [he.tsum_eq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, zero_add]
  have h₀ : f 0 ≤ 51/100 * exp (-s) := by
    unfold f
    rw [block_plain, Nat.cast_zero, zero_add, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right (bound_block_0 hs hs' hq hq') (exp_pos _).le
  have h₁ : f 1 ≤ -2600 * (exp (-s)/3400) := by
    unfold f
    rw [block_plain, Nat.cast_one, show (1:ℝ)+1 = 2 by norm_num]
    exact (mul_le_mul_of_nonneg_right (bound_block_1 hs hs' hq hq') (exp_pos _).le).trans
      (mul_le_mul_of_nonpos_left (two_lower hs') (by norm_num))
  have h₂ : f 2 ≤ 0 := by
    unfold f
    rw [block_plain]
    exact mul_nonpos_of_nonpos_of_nonneg (bound_block_2 hs hs' hq hq') (exp_pos _).le
  norm_num at hu
  linarith only [hu,h₀,h₁,h₂,exp_pos (-s)]

/-! ## The sign threshold for early switches -/

def tau (s : ℝ) := nextCoeff s (shiftQ s-5*s/2) / curvature s

lemma tau_pos {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    0 < tau (K^2) := div_pos_of_neg_of_neg (correction_neg hk hm) (scale_curv hk hm)

def scaled (s : ℝ) (n h : ℕ) := width n * residual s n h

def closeSet (s : ℝ) : Set (ℕ × ℕ) := {p |
  1 ≤ p.2 ∧ p.2 < p.1 ∧ Window s (width p.1) (p.2+2) ∧
    |scaled s p.1 p.2| ≤ errorConstant / (-curvature s) + tau s}

def focus (s : ℝ) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ 𝓟 (closeSet s)

lemma focus_rows (s : ℝ) : Tendsto Prod.fst (focus s) (atTop : Filter ℕ) :=
  tendsto_comap.mono_left inf_le_left

lemma width_top : Tendsto width atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro n
  unfold width
  linarith

lemma focus_mem (s : ℝ) : ∀ᶠ p in focus s, p ∈ closeSet s := by
  rw [focus, eventually_inf_principal]
  exact Eventually.of_forall (fun _ => id)

lemma focus_zero {K : ℝ} (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => residual (K^2) p.1 p.2) (focus (K^2)) (𝓝 0) := by
  have htop := width_top.comp (focus_rows (K^2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := errorConstant / (-curvature (K^2)) + tau (K^2))).div_atTop htop)
  filter_upwards [focus_mem (K^2)] with p hp
  have he := hp.2.2.2
  rw [sub_zero, Real.norm_eq_abs, Function.comp_apply, le_div_iff₀ (width_pos _), mul_comm]
  rwa [scaled, abs_mul, abs_of_pos (width_pos _)] at he

def normalized (s : ℝ) (n h : ℕ) :=
  (width n)^2 * comparison n h / (-curvature s)

lemma focus_limit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun p : ℕ × ℕ => normalized (K^2) p.1 p.2 - scaled (K^2) p.1 p.2)
      (focus (K^2)) (𝓝 (-tau (K^2))) := by
  have hw : Tendsto (fun p : ℕ × ℕ => ((p.2:ℝ)+2)^2-K^2*width p.1)
      (focus (K^2)) (𝓝 (shiftQ (K^2)-5*K^2/2)) := by
    have he := (focus_zero hk hm).add_const (shiftQ (K^2)-5*K^2/2)
    rw [zero_add] at he
    refine he.congr' (Eventually.of_forall fun p => ?_)
    dsimp only [residual,width]
    ring
  have he := (second_expansion (n := Prod.fst) (h := Prod.snd) hk hm
    (width_top.comp (focus_rows (K^2))) hw ((focus_mem (K^2)).mono
      (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1⟩))).div_const (-curvature (K^2))
  rw [div_neg, ← tau] at he
  refine he.congr' (Eventually.of_forall fun p => ?_)
  dsimp only [normalized, scaled]
  have := (scale_curv hk hm).ne
  have := width_pos p.1
  field_simp
  ring

lemma normalized_sign {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) :
    normalized (K^2) n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1) := by
  rw [← comparison_sign, normalized, div_lt_iff₀ (neg_pos.mpr (scale_curv hk hm)),
    zero_mul, ← mul_zero ((width n)^2), mul_lt_mul_iff_right₀ (sq_pos_of_pos (width_pos n)), mul_zero]

lemma close_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n,h) ∈ closeSet (K^2) →
      (scaled (K^2) n h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) := by
  have he := (focus_limit hk hm).eventually
    (Ioo_mem_nhds (show -tau (K^2)-ε < -tau (K^2) by linarith)
      (show -tau (K^2) < -tau (K^2)+ε by linarith))
  rw [focus, eventually_inf_principal, eventually_comap] at he
  filter_upwards [he] with n hn
  intro h hh
  have hu := hn (n,h) rfl hh
  dsimp only at hu
  rw [← normalized_sign hk hm, ← not_lt, ← normalized_sign hk hm]
  constructor <;> intro <;> linarith

lemma near_close {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Window (K^2) (width n) (h+2))
    (he : Near (K^2) n h) : (n,h) ∈ closeSet (K^2) := by
  refine ⟨hh,hn,hw,le_add_of_le_of_nonneg ?_ (tau_pos hk hm).le⟩
  change |scaled _ n h| ≤ _
  rw [scaled, abs_mul, abs_of_pos (width_pos _), le_div_iff₀ (neg_pos.mpr (scale_curv hk hm))]
  linarith only [he.resolve_left hw.ml.not_gt]

def SwitchRow (s : ℝ) (n h : ℕ) :=
  n = boundary s (shiftQ s) h ∨ n+1 = boundary s (shiftQ s) h

lemma timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ h : ℕ in atTop,
      let n := boundary (K^2) (shiftQ (K^2)) h
      dyckHeightCount n h < dyckHeightCount n (h+1) := by
  have ht := tau_pos hk hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (close_estimate hk hm (half_pos ht))
  have hp := sq_pos_of_pos hk
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 25] with h h₁ h₂
  let m := boundary (K^2) (shiftQ (K^2)) h
  have hi : h < m := boundary_above hp (scale_bounds hk hm).2 (shift_range hk hm).2 _ (by omega)
  have hw := boundary_window hk hm (by omega : 1 ≤ h) (n := m) (.inl rfl)
    (by unfold width; linarith [show (25:ℝ) ≤ m by exact_mod_cast (by omega : 25 ≤ m)])
  by_cases he : Near (K^2) m h
  · apply (hN m (by omega) h (near_close hk hm (by omega) hi hw he)).1
    have hl : residual (K^2) m h ≤ 0 := by
      unfold residual
      linarith only [(boundary_le hp m h).mp le_rfl]
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (width_pos _).le hl) (by linarith)
  · rw [Near,not_or,not_le] at he
    exact (outside_error hk hm (by omega) hi hw he.2).mpr le_rfl

def previous (s : ℝ) (h : ℕ) := boundary s (shiftQ s) h - 1
def remainder (s : ℝ) (h : ℕ) :=
  (((h:ℝ)+2)^2-shiftQ s)/s + 1 - boundary s (shiftQ s) h
def grid (s : ℝ) (h : ℕ) := ((h:ℝ)+2)^2 * remainder s h

lemma grid_facts {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) :
    h < previous (K^2) h ∧ 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 ∧
    residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h ∧
    grid (K^2) h ≤ scaled (K^2) (previous (K^2) h) h ∧
    scaled (K^2) (previous (K^2) h) h ≤ grid (K^2) h + 8 * remainder (K^2) h := by
  have hp := sq_pos_of_pos hk
  obtain ⟨hs,hs'⟩ := sharp_scale hk hm
  obtain ⟨hq,hq'⟩ := sharp_shift hk hm
  have hb := wide_boundary (q := shiftQ (K^2)) hp (by linarith) (by linarith) hh
  obtain ⟨hl,hr⟩ := straddle hp h (by omega : 1 ≤ boundary (K^2) (shiftQ (K^2)) h)
  have hd : 0 < remainder (K^2) h ∧ remainder (K^2) h ≤ 1 := by
    unfold remainder
    constructor <;> field_simp <;> linarith
  have he : residual (K^2) (previous (K^2) h) h = K^2 * remainder (K^2) h := by
    rw [residual, previous, Nat.cast_sub (by omega), Nat.cast_one, remainder]
    field_simp
    ring
  refine ⟨by unfold previous; omega, hd.1, hd.2, he, ?_⟩
  have hw : 0 ≤ width (previous (K^2) h)*K^2 - ((h:ℝ)+2)^2 ∧
      width (previous (K^2) h)*K^2 - ((h:ℝ)+2)^2 ≤ 8 := by
    rw [width, previous, Nat.cast_sub (by omega), Nat.cast_one]
    constructor <;> linarith
  rw [scaled, he, grid]
  constructor <;> linarith only [mul_nonneg hw.1 hd.1.le,
    mul_le_mul_of_nonneg_right hw.2 hd.1.le]

lemma previous_estimate {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,
      let n := previous (K^2) h
      (grid (K^2) h < tau (K^2)-ε → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (tau (K^2)+ε < grid (K^2) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) := by
  have ht := tau_pos hk hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp (close_estimate hk hm (half_pos hε))
  obtain ⟨M,hM⟩ := exists_nat_gt (16*tau (K^2)/ε)
  rw [div_lt_iff₀ hε] at hM
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 25, eventually_ge_atTop M]
    with h h₁ h₂ h₃
  let n := previous (K^2) h
  obtain ⟨hi,hd,_,he,hlo,hhi⟩ := grid_facts hk hm h (by omega)
  have hn : n+1 = boundary (K^2) (shiftQ (K^2)) h := by unfold n previous at *; omega
  have hw := boundary_window hk hm (by omega : 1 ≤ h) (n := n) (.inr hn)
    (by unfold width; linarith [show (25:ℝ) ≤ n by exact_mod_cast (by omega : 25 ≤ n)])
  constructor
  · intro hg
    have hb : 8 * remainder (K^2) h < ε/2 := by
      have hl : (M:ℝ) ≤ ((h:ℝ)+2)^2 := by
        have hh' : (M:ℝ) ≤ h := by exact_mod_cast h₃
        nlinarith [Nat.cast_nonneg (α := ℝ) h]
      by_contra! hh
      unfold grid at hg
      nlinarith [mul_le_mul hl hh (by positivity) (sq_nonneg _)]
    have hl : scaled (K^2) n h < tau (K^2)-ε/2 := by dsimp [n]; linarith
    have hc : (n,h) ∈ closeSet (K^2) := by
      refine ⟨by omega, hi, hw, ?_⟩
      change |scaled _ n h| ≤ _
      have hpos : 0 ≤ scaled (K^2) n h := by
        unfold n scaled; rw [he]; exact mul_nonneg (width_pos _).le (by positivity)
      rw [abs_of_nonneg hpos]
      linarith [div_pos error_pos (neg_pos.mpr (scale_curv hk hm))]
    exact (hN n (by omega) h hc).1 hl
  · intro hg
    by_cases hc : Near (K^2) n h
    · exact (hN n (by omega) h (near_close hk hm (by omega) hi hw hc)).2 (by dsimp [n]; linarith)
    · rw [Near,not_or,not_le] at hc
      apply le_of_not_gt
      rw [outside_error hk hm (by omega) hi hw hc.2]
      omega

lemma rational_spacing {s : ℝ} (hr : ¬ Irrational s) :
    ∃ d : ℝ, 0 < d ∧ ∀ n h : ℕ, 0 < residual s n h → d ≤ residual s n h := by
  obtain ⟨y,hy⟩ := Classical.not_not.mp hr
  have he : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
  have hq : s * (y.den:ℝ) = y.num := by
    rw [← hy, Rat.cast_def, div_mul_cancel₀ _ he.ne']
  let x := shiftQ s * y.den
  have hx := Int.lt_floor_add_one x
  refine ⟨(⌊x⌋+1-x)/y.den, div_pos (by linarith) he, ?_⟩
  intro n h hp
  let z : ℤ := ((h:ℤ)+2)^2*(y.den:ℤ)-y.num*(n:ℤ)
  have hz : residual s n h * y.den = z - x := by
    unfold residual z x
    push_cast
    linear_combination -(n:ℝ)*hq
  have hzx : x < z := by linarith [mul_pos hp he]
  have hh : (⌊x⌋:ℝ) + 1 ≤ z := by
    exact_mod_cast (show ⌊x⌋+1 ≤ z by have := Int.floor_lt.mpr hzx; omega)
  rw [div_le_iff₀ he, hz]
  linarith

lemma rational_grid {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ¬ Irrational (K^2)) :
    Tendsto (grid (K^2)) atTop atTop := by
  obtain ⟨d,hd,hpos⟩ := rational_spacing hr
  have hp := sq_pos_of_pos hk
  apply tendsto_atTop.2
  intro c
  obtain ⟨N,hN⟩ := exists_nat_gt (c*K^2/d)
  rw [div_lt_iff₀ hd] at hN
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with h hh hh'
  obtain ⟨_,hlo,_,he,_⟩ := grid_facts hk hm h hh'
  have hv := hpos (previous (K^2) h) h (by rw [he]; positivity)
  rw [he] at hv
  have hl : (N:ℝ) ≤ ((h:ℝ)+2)^2 := by
    nlinarith [show (N:ℝ) ≤ h by exact_mod_cast hh, Nat.cast_nonneg (α := ℝ) h]
  apply le_of_mul_le_mul_right _ hp
  unfold grid
  linarith only [hN, mul_le_mul hl hv hd.le (sq_nonneg _)]

theorem required_grid_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : ∃ J q r : ℝ, J ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) J ∧
      Formula (J^2) q r) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop, tau (K^2)-ε ≤ grid (K^2) h := by
  intro ε hε
  by_cases hi : Irrational (K^2)
  · have ht := (near_iff hk hm).mp ((exact_criterion hk hm hi).mp hf)
    filter_upwards [previous_estimate hk hm hε, eventually_ge_atTop 2] with h he hh
    obtain ⟨_,_,hw⟩ := ht h (by omega)
    have hb := wide_boundary (q := shiftQ (K^2)) (sq_pos_of_pos hk) (scale_bounds hk hm).2
      (by linarith [(shift_range hk hm).2]) hh
    exact le_of_not_gt (mt he.1 (hw hb).not_gt)
  · exact (rational_grid hk hm hi).eventually (eventually_ge_atTop _)

theorem eventual_switches {K ε : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hε : 0 < ε) (hg : ∀ᶠ h : ℕ in atTop, tau (K^2)+ε < grid (K^2) h) :
    ∀ᶠ h : ℕ in atTop,
      let n := boundary (K^2) (shiftQ (K^2)) h
      dyckHeightCount n h < dyckHeightCount n (h+1) ∧
      dyckHeightCount (n-1) (h+1) ≤ dyckHeightCount (n-1) h := by
  filter_upwards [previous_estimate hk hm hε, timely hk hm, hg] with h he ht hh
  exact ⟨ht, he.2 hh⟩

lemma all_large_columns {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → h < n →
      (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
      (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) := by
  have hs := sq_pos_of_pos hk
  have hs' := scale_bounds hk hm
  obtain ⟨H,hH⟩ := eventually_atTop.mp ((timely hk hm).and
    (stable_comparisons hk hm (by norm_num : (0:ℝ)<1/4) le_rfl))
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ h ∈ Icc 1 H,
      dyckHeightCount n h < dyckHeightCount n (h+1) ∧ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    rw [eventually_all_finset]
    intro h hh
    exact (eventually_win h (mem_Icc.mp hh).1).and (eventually_ge_atTop _)
  filter_upwards [hsmall] with n hn
  intro h hh hi
  rcases le_or_gt H h with hle|hlt
  · constructor
    · exact fun he => higher_later _ _ h hh (boundary_above hs hs'.2 (shift_range hk hm).2 _ hh)
        he (hH h hle).1
    · intro he
      rw [← not_le, boundary_le hs, Nat.cast_succ] at he
      exact ((hH h hle).2 n hi).2 (by unfold residual; linarith)
  · obtain ⟨hwin,hb⟩ := hn h (mem_Icc.mpr ⟨hh,hlt.le⟩)
    exact ⟨fun _ => hwin,fun he => by omega⟩

theorem eventually_unimodal {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℕ, 1 ≤ i → i < j → j < n →
      dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
      dyckHeightCount n (j+1) ≤ dyckHeightCount n j := by
  have hp := sq_pos_of_pos hk
  have hi : StrictMono (boundary (K^2) (shiftQ (K^2))) :=
    strictMono_nat_of_lt_succ (boundary_incr hp (scale_bounds hk hm).2 (shift_range hk hm).2)
  filter_upwards [all_large_columns hk hm] with n hn
  intro i j h₁ h₂ h₃ h₄
  have ht := mt (hn i h₁ (by omega)).1 h₄.not_gt
  exact (hn j (by omega) h₃).2 (by have := hi h₂; omega)

def guess (s : ℝ) (n : ℕ) : ℤ := ⌊√(s*n+shiftQ s)-1⌋

theorem between_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∀ᶠ n : ℕ in atTop, guess (K^2) n ≤ (modalHeight n : ℤ) ∧
      (modalHeight n : ℤ) ≤ guess (K^2) (n+1) := by
  have hs := sq_pos_of_pos hk
  have hs' := (scale_bounds hk hm).2
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  filter_upwards [all_large_columns hk hm, eventually_ge_atTop 1,
    mode_unbounded.eventually (eventually_ge_atTop 2)] with n hn hp hN
  obtain ⟨ha,hb,hmax⟩ := mode_spec n hp
  change 2 ≤ modalHeight n at hN
  constructor
  · by_contra! he
    have hh := (floor_boundary (q := shiftQ (K^2)) hs n (modalHeight n) (by positivity)).mpr he
    have ht := boundary_above hs hs' hq.2 _ ha
    exact (hn _ ha (ht.trans_le hh)).1 hh |>.not_ge (hmax _ (by omega) (by omega))
  · have ht := mode_strict n (modalHeight n-1) hp (by omega) (by omega)
    have he := (hn (modalHeight n-1) (by omega) (by omega)).2
    rw [Nat.sub_add_cancel ha] at he
    have hu := (floor_boundary (q := shiftQ (K^2)) hs (n+1) (modalHeight n-1)
      (by positivity)).mp (le_of_not_gt (mt he ht.not_ge))
    unfold guess
    omega

lemma guess_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) : guess (K^2) (n+1) ≤ guess (K^2) n + 1 := by
  have hs := sq_pos_of_pos hk
  have hs' := scale_bounds hk hm
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  have hr : 1 ≤ √(K^2*n+shiftQ (K^2)) := by
    rw [le_sqrt (by norm_num) (by positivity)]
    linarith [show 0 ≤ K^2*n by positivity]
  have ht : √(K^2*(n+1:ℕ)+shiftQ (K^2)) ≤ √(K^2*n+shiftQ (K^2))+1 := by
    rw [sqrt_le_iff]
    constructor
    · positivity
    push_cast
    nlinarith [sq_sqrt (show 0 ≤ K^2*n+shiftQ (K^2) by positivity)]
  unfold guess
  rw [← Int.floor_add_one]
  exact Int.floor_mono (by linarith)

lemma guess_mono (s : ℝ) (hs : 0 ≤ s) : Monotone (guess s) := by
  intro n m hnm
  unfold guess
  exact Int.floor_mono (by gcongr)

def misses (s : ℝ) (N : ℕ) := #{n ∈ range N | (modalHeight n : ℤ) ≠ guess s n}

theorem exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ∃ H : ℕ, ∀ N : ℕ, (misses (K^2) N : ℝ) ≤ H + √(K^2*N+shiftQ (K^2)) := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp (between_rows hk hm)
  have hs := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hp : 0 ≤ guess (K^2) 0 := by
    rw [guess, Int.le_floor]
    simp only [Int.cast_zero, Nat.cast_zero, mul_zero, zero_add, sub_nonneg]
    rw [le_sqrt (by norm_num) (by linarith)]
    linarith
  refine ⟨H,fun N => ?_⟩
  have hb : (misses (K^2) N : ℤ) ≤ H + guess (K^2) N := by
    have he (n : ℕ) :
        (if (modalHeight n : ℤ) ≠ guess (K^2) n then (1:ℤ) else 0) ≤
        (if n < H then 1 else 0) + (guess (K^2) (n+1)-guess (K^2) n) := by
      have ht := guess_mono _ hs.le (show n ≤ n+1 by omega)
      by_cases hn : n < H
      · split_ifs <;> omega
      · have hh := hH n (by omega)
        split_ifs <;> omega
    have hu := sum_le_sum (s := range N) (fun n _ => he n)
    rw [sum_add_distrib, sum_range_sub, sum_boole, sum_boole] at hu
    have hl : #{n ∈ range N | n < H} ≤ H := by
      rw [← card_range H]
      exact card_le_card (fun n hn => mem_range.mpr (by simpa using (mem_filter.mp hn).2))
    unfold misses
    omega
  have hh : (misses (K^2) N : ℝ) ≤ H + (guess (K^2) N : ℝ) := by exact_mod_cast hb
  exact hh.trans (add_le_add_right ((Int.floor_le _).trans (by linarith)) _)

theorem density_one {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N : ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨H,hH⟩ := exceptions hk hm
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := (tendsto_const_nhds (x := (H:ℝ))).div_atTop ht
  have hu := ((tendsto_const_nhds (x := K^2)).div_atTop ht).add
    (((tendsto_const_nhds (x := shiftQ (K^2))).div_atTop ht).div_atTop ht)
  have he := hl.add hu.sqrt
  simp only [zero_add,sqrt_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ he
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hq : 0 ≤ shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine (div_le_div_of_nonneg_right (hH N) (by positivity : 0 ≤ (N:ℝ))).trans_eq ?_
  rw [add_div, show K^2/N + shiftQ (K^2)/N/N = (K^2*N+shiftQ (K^2))/(N:ℝ)^2 by
      field_simp, Real.sqrt_div (by positivity), sqrt_sq (by positivity)]

/-! ## Exact integer verification for the first hundred switches -/

def fastB (n k : ℕ) :=
  if k ≤ n then (2*n).factorial / ((n+k).factorial*(n-k).factorial) else 0

def unitTerm (n L j : ℕ) : ℤ :=
  let k := j*L
  (4*(k:ℤ)^2-(2*n+2 : ℤ))*fastB (n+1) k

def fastSum (n L : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => fastSum n L j + unitTerm n L (j+1)

def strip (n h : ℕ) := fastSum n (h+2) ((n+1)/(h+2))

def signTest (n h : ℕ) : ℤ :=
  strip n (h+1) - 2 * strip n h + strip n (h-1)

lemma fastB_cast (n k : ℕ) : (fastB n k : ℝ) = B n k := by
  rw [B, bin, if_pos (by omega), fastB, ← Nat.cast_add, Int.toNat_natCast]
  split
  · rw [Nat.choose_eq_factorial_div_factorial (by omega), show 2*n-(n+k)=n-k by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]

lemma double_diff (n : ℕ) (k : ℤ) :
    (2*n+1:ℝ)*(2*n+2)*diff (B n) k =
      (4*(k:ℝ)^2-(2*n+2))*B (n+1) k := by
  have he := delta_two (2*n) (n+k+1)
  simp only [delta] at he
  rw [show 2*n+2 = 2*(n+1) by omega, show (n:ℤ)+k+1 = ((n+1:ℕ):ℤ)+k by omega] at he
  unfold diff B
  push_cast at he ⊢
  ring_nf at he ⊢
  linarith only [he]

lemma unit_cast (n a j : ℕ) :
    (unitTerm n (a+2) (j+1) : ℝ) = ((2*n+1:ℝ)*(2*n+2))*diff (B n) ((j+1:ℤ)*(a+2)) := by
  rw [double_diff]
  simp only [unitTerm, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_add,
    Int.cast_natCast, fastB_cast]
  push_cast
  ring

lemma fastSum_eq (n L u : ℕ) :
    (fastSum n L u : ℝ) = ∑ j ∈ range u, (unitTerm n L (j+1) : ℝ) := by
  induction u with
  | zero => simp [fastSum]
  | succ u ih => rw [fastSum, Int.cast_add, ih, sum_range_succ]

lemma strip_eq (n a : ℕ) :
    (strip n a : ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      (B n 0-B n 1-(W a (2*n) 1 : ℝ)) := by
  have he := (reflection a n).mul_left ((2*n+1:ℝ)*(2*n+2))
  rw [strip, fastSum_eq]
  refine (hasSum_sum_of_ne_finset_zero ?_).unique (he.congr_fun (unit_cast n a))
  intro j hj
  rw [mem_range] at hj
  have hlt : n+1 < (j+1)*(a+2) := (Nat.div_lt_iff_lt_mul (by omega)).mp (by omega)
  simp [unitTerm, fastB, hlt.not_ge]

lemma sign_exact (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    signTest n h < 0 ↔ dyckHeightCount n h < dyckHeightCount n (h+1) := by
  obtain _|h := h
  · omega
  rw [← Int.cast_lt (R := ℝ), Int.cast_zero, signTest, Nat.add_sub_cancel,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, strip_eq, strip_eq, strip_eq,
    W_return (h+1), W_return h, Nat.cast_add, Nat.cast_add,
    count_E _ h (by omega), count_E _ (h+1) hn, ← Nat.cast_lt (α := ℝ)]
  have he : 0 < (2*n+1:ℝ)*(2*n+2) := by positivity
  conv_rhs => rw [← mul_lt_mul_iff_right₀ he]
  constructor <;> intro <;> linarith

lemma exp_interval {x : ℝ} (hx : |x| ≤ 1) :
    let S := 1+x+x^2/2+x^3/6+x^4/24+x^5/120+x^6/720+x^7/5040
    S - x^8/30000 ≤ exp x ∧ exp x ≤ S + x^8/30000 := by
  have he := Real.exp_bound hx (by decide : 0 < 8)
  rw [Even.pow_abs (by decide : Even 8)] at he
  norm_num [sum_range_succ, Nat.factorial] at he
  dsimp only
  constructor <;> linarith only [abs_le.mp he, sq_nonneg (x^4)]

def sLo : ℝ := 267996985/100000000
def sHi : ℝ := 267996987/100000000
def qLo : ℝ := 359340/100000
def qHi : ℝ := 359343/100000

lemma exp_close_bounds {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    (31023325/10000 ≤ exp (3*s) ∧ exp (3*s) ≤ 31023328/10000) ∧
    (2047000000 ≤ exp (8*s) ∧ exp (8*s) ≤ 2048000000) := by
  have hl : (2.7182818283:ℝ)^8 ≤ exp 8 := by
    have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  have hu : exp 8 ≤ (2.7182818286:ℝ)^8 := by
    have := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  have hl' : (2.7182818283:ℝ)^21 ≤ exp 21 := by
    have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 21
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  have hu' : exp 21 ≤ (2.7182818286:ℝ)^21 := by
    have := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 21
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one] at this
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · refine le_trans ?_ (exp_le_exp.mpr (show 3*sLo ≤ 3*s by linarith))
    rw [show 3*sLo = 8+0.03990955 by norm_num [sLo], exp_add]
    have h := (exp_interval (show |(0.03990955:ℝ)| ≤ 1 by norm_num)).1
    exact le_trans (by norm_num) (mul_le_mul hl h (by norm_num) (exp_pos _).le)
  · refine le_trans (exp_le_exp.mpr (show 3*s ≤ 3*sHi by linarith)) ?_
    rw [show 3*sHi = 8+0.03990961 by norm_num [sHi], exp_add]
    have h := (exp_interval (show |(0.03990961:ℝ)| ≤ 1 by norm_num)).2
    exact le_trans (mul_le_mul hu h (exp_pos _).le (by positivity)) (by norm_num)
  · refine le_trans ?_ (exp_le_exp.mpr (show 8*sLo ≤ 8*s by linarith))
    rw [show 8*sLo = 21+0.4397588 by norm_num [sLo], exp_add]
    have h := (exp_interval (show |(0.4397588:ℝ)| ≤ 1 by norm_num)).1
    exact le_trans (by norm_num) (mul_le_mul hl' h (by norm_num) (exp_pos _).le)
  · refine le_trans (exp_le_exp.mpr (show 8*s ≤ 8*sHi by linarith)) ?_
    rw [show 8*sHi = 21+0.43975896 by norm_num [sHi], exp_add]
    have h := (exp_interval (show |(0.43975896:ℝ)| ≤ 1 by norm_num)).2
    exact le_trans (mul_le_mul hu' h (exp_pos _).le (by positivity)) (by norm_num)

lemma four_tail {s c S : ℝ} (hs : 8/3 ≤ s) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hf : HasSum (fun j : ℕ => f (j+1)) S)
    (hb : ∀ a : ℝ, 4 ≤ a → |f a| ≤ c*(a^10 * exp (-(a^2*s)))) :
    |S - (f 1 + f 2 + f 3)| ≤ c * exp (-s)/2500000000 := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+4)) (S-(f 1 + f 2 + f 3)) := by
    have he : HasSum (fun j : ℕ => f (((j+3 : ℕ):ℝ)+1)) (S-(f 1 + f 2 + f 3)) := by
      rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1))]
      norm_num [sum_range_succ]
      convert! hf using 1
    apply he.congr_fun
    intro j
    push_cast
    congr 1
    ring
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (c*(exp (-s)/5000000000))
  have hx (j : ℕ) : |f ((j:ℝ)+4)| ≤ c*(exp (-s)/5000000000)*(1/2)^j := by
    rw [mul_assoc c]
    refine (hb _ (by simp)).trans (mul_le_mul_of_nonneg_left ?_ hc)
    have h₀ : 250*((j:ℝ)+4)^10 ≤ ((j:ℝ)+4)^14 := by
      rw [show 14 = 4+10 by decide, pow_add]
      have he := pow_le_pow_left₀ (by norm_num) (show (4:ℝ) ≤ j+4 by simp) 4
      gcongr
      linarith
    linarith only [correction_tail hs j,
      mul_le_mul_of_nonneg_right h₀ (exp_pos (-(((j:ℝ)+4)^2*s))).le]
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hg.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hg
  rw [abs_le]
  constructor <;> linarith

lemma rel_exp {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    exp (-s)/3102.3328 ≤ exp (-(2^2*s)) ∧ exp (-(2^2*s)) ≤ exp (-s)/3102.3325 ∧
    exp (-s)/2048000000 ≤ exp (-(3^2*s)) ∧ exp (-(3^2*s)) ≤ exp (-s)/2047000000 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := exp_close_bounds hs hs'
  rw [show -(2^2*s) = -s-3*s by ring, show -(3^2*s) = -s-8*s by ring, exp_sub, exp_sub]
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity); linarith

lemma base_tail3 {s : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    |-deriv heightDensity (√s) -
      (pol s * exp (-s) + 4 * pol (2^2*s) * exp (-(2^2*s)) + 9 * pol (3^2*s) * exp (-(3^2*s)))| ≤ 100*exp (-s)/2500000000 := by
  have hp : 0 < s := by linarith
  have hh := base_general (sqrt_pos_of_pos hp)
  rw [sq_sqrt hp.le] at hh
  have ht := four_tail hs (c := 100) (by norm_num) (baseTerm s) hh (fun a ha => by
    have ha' : 1 ≤ a := by linarith
    have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
    have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
    have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
    rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
      ← mul_assoc 100]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    have h₁ : a^2*s ≤ 3*a^2 := by nlinarith
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    have h₃ : 0 ≤ a^2*s := by positivity
    rw [pol, abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
      mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*s)), pow_nonneg (show 0 ≤ a by linarith) 4])
  convert! ht using 2
  unfold baseTerm leading
  ring_nf

lemma precise_scale {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    sLo ≤ K^2 ∧ K^2 ≤ sHi := by
  have ha : √sLo ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by norm_num [sLo]), sqrt_le_sqrt (by norm_num [sLo])⟩
  have hb : √sHi ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by norm_num [sHi]), sqrt_le_sqrt (by norm_num [sHi])⟩
  have hd := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  have hs : sLo ≤ sHi := by norm_num [sLo,sHi]
  constructor
  · rw [← show √sLo ≤ K ↔ sLo ≤ K^2 by rw [sqrt_le_iff, and_iff_right hk.le]]
    by_contra! h
    have he := slope_strict (scale_range hk hm) ha h
    rw [hd] at he
    have ht := (abs_le.mp (base_tail3 (s := sLo) (by norm_num [sLo]) (by norm_num [sLo]))).2
    have hu := rel_exp le_rfl hs
    have hv := exp_pos (-sLo)
    unfold pol at ht
    unfold sLo at he ht hu hv
    norm_num at ht he hu hv
    linarith only [ht,he,hu,hv]
  · rw [← le_sqrt hk.le (by norm_num [sHi] : (0:ℝ) ≤ sHi)]
    by_contra! h
    have he := slope_strict hb (scale_range hk hm) h
    rw [hd] at he
    have ht := (abs_le.mp (base_tail3 (s := sHi) (by norm_num [sHi]) (by norm_num [sHi]))).1
    have hu := rel_exp hs le_rfl
    have hv := exp_pos (-sHi)
    unfold pol at ht
    unfold sHi at he ht hu hv
    norm_num at ht he hu hv
    linarith only [ht,he,hu,hv]

lemma tight_tests {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    -1.37235 ≤ polyTest s qLo 1 ∧ 4257.33 ≤ polyTest s qLo 2 ∧ 355700 ≤ polyTest s qLo 3 ∧
    polyTest s qHi 1 ≤ -1.37264 ∧ polyTest s qHi 2 ≤ 4257.46 ∧ polyTest s qHi 3 ≤ 355800 := by
  unfold sLo at hs
  unfold sHi at hs'
  have hd : 0 ≤ s-2.67996985 := by linarith
  have hd' : s-2.67996985 ≤ 0.00000002 := by linarith
  have h₂ := pow_le_pow_left₀ hd hd' 2
  have h₃ := pow_le_pow_left₀ hd hd' 3
  have h₄ := pow_le_pow_left₀ hd hd' 4
  have h₂' := pow_nonneg hd 2
  have h₃' := pow_nonneg hd 3
  have h₄' := pow_nonneg hd 4
  unfold polyTest qLo qHi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma test_tail3 {s q : ℝ} (hs : 8/3 ≤ s) (hs' : s ≤ 11/4)
    (hq : 3 ≤ q) (hq' : q ≤ 4) :
    |(-curvature s)*(shiftQ s - q) -
      (polyTest s q 1 * exp (-s) + polyTest s q 2 * exp (-(2^2*s)) + polyTest s q 3 * exp (-(3^2*s)))| ≤
      1000 * exp (-s)/2500000000 := by
  have hp : 0 < s := by linarith
  have hc := (curvature_neg (show 2 ≤ s by linarith) (by linarith)).ne
  have hh : HasSum (fun j : ℕ => correctionTest s q ((j:ℝ)+1)) ((-curvature s)*(shiftQ s-q)) := by
    rw [show -curvature s*(shiftQ s-q) = (5*s/2-q)*(-curvature s) - bias s by
      unfold shiftQ; field_simp; ring]
    exact ((slope_sum hp).mul_left (5*s/2-q)).sub (bias_sum hp)
  have he := four_tail hs (by norm_num : (0:ℝ) ≤ 1000) _ hh (fun a ha => by
    rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
    exact mul_le_mul_of_nonneg_right (poly_bound hs hs' hq hq' (by linarith : 3 ≤ a)) (exp_pos _).le)
  simpa only [test_eq, one_pow, one_mul] using he

theorem precise_shift {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    qLo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ qHi := by
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hl,hr⟩ := scale_refined hk hm
  have hc := neg_pos.mpr (scale_curv hk hm)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := tight_tests hs hs'
  have he₁ := exp_pos (-(K^2))
  have he₂ := exp_pos (-(2^2*K^2))
  have he₃ := exp_pos (-(3^2*K^2))
  obtain ⟨ha,hb,hu,hv⟩ := rel_exp hs hs'
  constructor
  · have ht := (abs_le.mp (test_tail3 (q := qLo) hl hr (by norm_num [qLo]) (by norm_num [qLo]))).1
    apply le_of_mul_le_mul_left _ hc
    linear_combination ht + mul_le_mul_of_nonneg_right h₁ he₁.le +
      mul_le_mul_of_nonneg_right h₂ he₂.le + mul_le_mul_of_nonneg_right h₃ he₃.le +
      4257.33 * ha + 355700 * hu +
      (4257.33/3102.3328+355700/2048000000-1.37235-1000/2500000000) * he₁.le
  · have ht := (abs_le.mp (test_tail3 (q := qHi) hl hr (by norm_num [qHi]) (by norm_num [qHi]))).2
    apply le_of_mul_le_mul_left _ hc
    linear_combination ht + mul_le_mul_of_nonneg_right h₄ he₁.le +
      mul_le_mul_of_nonneg_right h₅ he₂.le + mul_le_mul_of_nonneg_right h₆ he₃.le +
      4257.46 * hb + 355800 * hv +
      (1.37264-4257.46/3102.3325-355800/2047000000-1000/2500000000) * he₁.le

def firstRow (h : ℕ) : ℕ :=
  ((h+2)^2*100000000 - 359340000 + 267996984) / 267996985

def verify (h : ℕ) : Bool :=
  let m := firstRow h
  decide (h+1 < m ∧
    (m-1)*267996987 + 359343000 < (h+2)^2*100000000 ∧
    (h+2)^2*100000000 ≤ m*267996985 + 359340000 ∧
    signTest m h < 0 ∧ 0 ≤ signTest (m-1) h)

def segment (a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => segment a j && verify (a+j)

lemma segment_spec (a j : ℕ) (hs : segment a j = true) (h : ℕ) (hl : a ≤ h) (hr : h < a+j) :
    verify h = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [segment, Bool.and_eq_true] at hs
    rcases lt_or_eq_of_le (show h ≤ a+j by omega) with h₁|rfl
    · exact ih hs.1 h₁
    · exact hs.2

lemma checked_row {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hv : verify h = true) :
    boundary (K^2) (shiftQ (K^2)) h = firstRow h ∧
    h+1 < firstRow h ∧
    dyckHeightCount (firstRow h) h < dyckHeightCount (firstRow h) (h+1) ∧
    dyckHeightCount (firstRow h-1) (h+1) ≤ dyckHeightCount (firstRow h-1) h := by
  unfold verify at hv
  simp only [decide_eq_true_eq] at hv
  obtain ⟨hn,hl,hr,h₁,h₂⟩ := hv
  refine ⟨?_,hn,(sign_exact _ _ hh (by omega)).mp h₁,
    le_of_not_gt (mt (sign_exact _ _ hh (by omega)).mpr h₂.not_gt)⟩
  have hp := sq_pos_of_pos hk
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hq,hq'⟩ := precise_shift hk hm
  have hlo : (((firstRow h-1:ℕ):ℝ))*267996987 + 359343000 <
      ((h:ℝ)+2)^2*100000000 := by exact_mod_cast hl
  have hhi : ((h:ℝ)+2)^2*100000000 ≤ firstRow h * (267996985:ℝ) + 359340000 :=
    by exact_mod_cast hr
  have hb : boundary (K^2) (shiftQ (K^2)) h ≤ firstRow h := by
    rw [boundary_le hp]
    have he := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) (firstRow h))
    unfold sLo at he
    unfold qLo at hq
    linarith only [hhi,he,hq]
  have ha : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ firstRow h-1 := by
    rw [boundary_le hp]
    have he := mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg (α := ℝ) (firstRow h-1))
    unfold sHi at he
    unfold qHi at hq'
    linarith only [hlo,he,hq']
  omega

lemma quartic_pos {n : ℕ} {k : ℤ} (hk : 11*((n:ℝ)+2) ≤ 4*(k:ℝ)^2) :
    0 < quartic n k := by
  let x := (k:ℝ)^2
  let y := (n:ℝ)+2
  have hp : 0 < y := by dsimp [y]; positivity
  have hl : 11*y ≤ 4*x := hk
  have hd : 0 ≤ (4*x-11*y)*(4*x-y) := mul_nonneg (by linarith) (by linarith)
  unfold quartic
  dsimp [x,y] at hd hl hp
  linarith only [hd,hl,hp, sq_nonneg ((n:ℝ)+2)]

theorem descending_tail (n h : ℕ) (hh : 1 ≤ h) (hn : h < n)
    (ht : 11*(n+2) ≤ 4*(h+2)^2) : dyckHeightCount n (h+1) ≤ dyckHeightCount n h := by
  obtain _|h := h
  · omega
  have he := compare_weighted n h hn
  have hu : 0 ≤ normFactor n *
      ((dyckHeightCount n (h+1) : ℝ) - dyckHeightCount n (h+2)) := by
    rw [← he.tsum_eq]
    apply tsum_nonneg
    intro j
    unfold weighted
    apply sum_nonneg
    intro u hu
    apply sum_nonneg
    intro v hv
    refine mul_nonneg (B_nonneg _ _) (quartic_pos ?_).le
    rw [mem_range] at hv
    have hk : ((h:ℤ)+1)+2 ≤ ((j:ℤ)+1)*(h+1+2)+u-v := by
      nlinarith [Int.natCast_nonneg u, show (v:ℤ) ≤ j by exact_mod_cast Nat.le_of_lt_succ hv]
    have hh' : (h:ℝ)+1+2 ≤ ((((j:ℤ)+1)*(h+1+2)+u-v : ℤ):ℝ) := by exact_mod_cast hk
    exact le_trans (by exact_mod_cast ht : 11*((n:ℝ)+2) ≤ 4*((h:ℝ)+1+2)^2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh' 2) (by norm_num))
  have hp : 0 < normFactor n := by unfold normFactor; positivity
  have hv := sub_nonneg.mp (nonneg_of_mul_nonneg_right hu hp)
  exact_mod_cast hv

lemma win_of_check {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hv : verify h = true) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  obtain ⟨he,hf,hw,hl⟩ := checked_row hk hm hh hv
  rw [he]
  constructor
  · intro hwin
    by_contra! hlt
    exact (higher_later n (firstRow h-1) h hh hn (by omega) hwin).not_ge hl
  · exact fun hle => higher_later _ _ _ hh (by omega) hle hw

lemma tail_agrees {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (ht : 11*(n+2) ≤ 4*(h+2)^2) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  rw [iff_false_intro (descending_tail n h hh hn ht).not_gt, boundary_le (sq_pos_of_pos hk),
    false_iff]
  have he : 11*((n:ℝ)+2) ≤ 4*((h:ℝ)+2)^2 := by exact_mod_cast ht
  linarith only [he,(shift_range hk hm).2,
    mul_le_mul_of_nonneg_right (scale_refined hk hm).2 (Nat.cast_nonneg (α := ℝ) n)]

set_option maxRecDepth 100000 in
lemma first_segment : segment 1 64 = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma second_segment : segment 65 36 = true := by decide +kernel

theorem verified_prefix (h : ℕ) (hh : 1 ≤ h) (hu : h ≤ 100) : verify h = true := by
  by_cases h' : h ≤ 64
  · exact segment_spec _ _ first_segment h hh (by omega)
  · exact segment_spec _ _ second_segment h (by omega) (by omega)

theorem prefix_comparison {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) (hu : n ≤ 3855) :
    dyckHeightCount n h < dyckHeightCount n (h+1) ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases h' : h ≤ 100
  · exact win_of_check hk hm n h hh hn (verified_prefix h hh h')
  · apply tail_agrees hk hm n h hh hn
    have he := Nat.pow_le_pow_left (show 103 ≤ h+2 by omega) 2
    omega

theorem prefix_formula {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 3855) :
    0 ≤ K^2*n+shiftQ (K^2) ∧ (modalHeight n : ℤ) = guess (K^2) n := by
  have hs₀ := sq_pos_of_pos hk
  obtain ⟨hs,hs'⟩ := scale_bounds hk hm
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 ≤ K^2*n+shiftQ (K^2) := by nlinarith
  let m := guess (K^2) n
  have hlo : (0 : ℤ) < m := by
    unfold m guess
    rw [← Int.natCast_zero, ← floor_boundary hs₀ n 0 hp, boundary_le hs₀]
    push_cast
    nlinarith
  have hhi : m ≤ n := by
    apply le_of_not_gt
    unfold m guess
    rw [← floor_boundary hs₀ n n hp]
    exact (boundary_above hs₀ hs' hq' n hn).not_ge
  have he (i : ℕ) (hi : 1 ≤ i) (hi' : i < n) :
      dyckHeightCount n i < dyckHeightCount n (i+1) ↔ (i : ℤ) < m :=
    (prefix_comparison hk hm n i hi hi' hu).trans (floor_boundary hs₀ n i hp)
  have hh : modalHeight n = m.toNat := by
    apply peak n _ (by omega) (by omega)
    · exact fun i hi hi' => (he i hi (by omega)).mpr (by omega)
    · intro i hi hi'
      apply le_of_not_gt
      rw [he i (by omega) hi']
      omega
  exact ⟨hp, by rw [hh]; exact Int.toNat_of_nonneg hlo.le⟩

/-! ## Certified interval arithmetic for the paired remainder -/

namespace Bounds

def S : ℤ := 10^230*10^230
lemma S_pos : (0:ℝ) < S := by norm_num [S]

structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Fits (b : Box) (u : ℝ) : Prop := b.lo ≤ u*(S:ℝ) ∧ u*(S:ℝ) ≤ b.hi

def whole (a : ℕ) : Box := ⟨a*S,a*S⟩

lemma Fits.whole (a : ℕ) : Fits (Bounds.whole a) a := by simp [Fits, Bounds.whole]

instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Sub Box := ⟨fun a b => a + (-b)⟩

def down (a b : ℤ) := a/b
def up (a b : ℤ) := -((-a)/b)
def shrink (a : Box) (b : ℕ) : Box := ⟨down a.lo b, up a.hi b⟩

def times (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lr := a.lo*b.hi
  let rl := a.hi*b.lo
  let rr := a.hi*b.hi
  ⟨down (min (min ll lr) (min rl rr)) S, up (max (max ll lr) (max rl rr)) S⟩

instance : Mul Box := ⟨times⟩

variable {a b : Box} {x y : ℝ}

lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y) := by
  change Fits ⟨a.lo+b.lo,a.hi+b.hi⟩ _
  simp only [Fits, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x) := by
  change Fits ⟨-a.hi,-a.lo⟩ _
  simp only [Fits, Int.cast_neg, neg_mul, neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y) := ha.add hb.neg

lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a := by
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast Int.ediv_mul_le a h.ne'

lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  unfold up
  have h := down_le (-a) b hb
  unfold down at h
  push_cast at *
  linarith

lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n) := by
  have hh : (0:ℝ) < (n:ℤ) := by exact_mod_cast hn
  have he := down_le a.lo n hh
  have hf := le_up a.hi n hh
  rw [Int.cast_natCast] at he hf
  unfold Fits shrink
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨he.trans ha.1,ha.2.trans hf⟩

lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v)) := by
  have H (t : ℝ) : min (t*u) (t*v) ≤ t*y ∧ t*y ≤ max (t*u) (t*v) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hu ht),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv ht)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv ht),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hu ht)⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨min_le_of_left_le ((H p).1.trans (mul_le_mul_of_nonneg_right hp hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hq hy).trans (H q).2)⟩
  · exact ⟨min_le_of_right_le ((H q).1.trans (mul_le_mul_of_nonpos_right hq hy)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hp hy).trans (H p).2)⟩

lemma Fits.mul (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y) := by
  have hh := mul_corners ha.1 ha.2 hb.1 hb.2
  change Fits (times a b) _
  unfold Fits times
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    refine (down_le _ _ S_pos).trans ?_
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.1
  · apply le_of_mul_le_mul_right _ S_pos
    refine le_trans ?_ (le_up _ _ S_pos)
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.2

def compute {α : Type} [Add α] [Sub α] [Mul α] [Neg α]
    (nat : ℕ → α) (frac : α → ℕ → α) (z b D T x e i j k : α) : α × α × α :=
  let d := (D + (x * T))
  let v := (z + (b * x))
  let A0 := ((-b) - (frac (z * z) 6))
  let A1 := ((((frac (-((b * (v + z)) + d)) 6) + (frac v 12)) - (frac (v * ((v * v) + (((nat 3) * x) * d))) 15)) + (x * e))
  let B1 := ((frac (-v) 3) + (x * ((frac (nat 1) 12) - (frac (((nat 3) * (v * v)) + (x * d)) 15))))
  let A := (A0 + (x * A1))
  let B := ((-(nat 1)) + (x * B1))
  let P := ((((nat 4) * (z * z)) - ((nat 12) * z)) + (nat 3))
  let E0 := (((((((nat 8) * z) - (nat 12)) * b) + ((nat 4) * D)) + ((nat 14) * z)) - (nat 6))
  let E1 := (((((nat 4) * (b * b)) + ((nat 4) * T)) + ((nat 14) * b)) + (frac (nat 9) 4))
  let E := (E0 + (x * E1))
  let O0 := (((nat 8) * z) - (nat 12))
  let O1 := (((nat 8) * b) + (nat 14))
  let O := (O0 + (x * O1))
  let u := ((x * d) * (B * B))
  let F := ((frac (T + ((d * B1) * (B - (nat 1)))) 2) + ((frac ((d * d) * ((B * B) * (B * B))) 24) * ((nat 1) + (frac (u * i) 30))))
  let G := ((frac (d * (B * B)) 6) * ((nat 1) + (frac (u * j) 20)))
  let H := (A1 + ((frac (A * A) 2) * ((nat 1) + (frac ((x * A) * k) 3))))
  let M := ((E0 + (frac (P * D) 2)) - (D * O0))
  let N := ((((E1 + (frac (E * D) 2)) + ((P + (x * E)) * F)) - (T * O0)) + (d * (((B1 * O) - O1) + ((B * O) * G))))
  let R := ((N + (A0 * (M + (x * N)))) + (H * (P + (x * (M + (x * N))))))
  let U := (x * A)
  (U, u, R)

def fdiv (t : ℝ) (n : ℕ) := t/n

set_option maxHeartbeats 2000000 in
lemma compute_fits {z b D T x e i j k : ℝ}
    {z' b' D' T' x' e' i' j' k' : Box}
    (hz : Fits z' z)
    (hb : Fits b' b)
    (hD : Fits D' D)
    (hT : Fits T' T)
    (hx : Fits x' x)
    (he : Fits e' e)
    (hi : Fits i' i)
    (hj : Fits j' j)
    (hk : Fits k' k)
    :
    let c := compute whole shrink z' b' D' T' x' e' i' j' k'
    let t := compute Nat.cast fdiv z b D T x e i j k
    Fits c.1 t.1 ∧ Fits c.2.1 t.2.1 ∧ Fits c.2.2 t.2.2 := by
  have hd := (hD.add (hx.mul hT))
  have hv := (hz.add (hb.mul hx))
  have hA0 := ((hb.neg).sub ((hz.mul hz).div 6 (by decide)))
  have hA1 := (((((((hb.mul (hv.add hz)).add hd).neg).div 6 (by decide)).add (hv.div 12 (by decide))).sub ((hv.mul ((hv.mul hv).add (((Fits.whole 3).mul hx).mul hd))).div 15 (by decide))).add (hx.mul he))
  have hB1 := (((hv.neg).div 3 (by decide)).add (hx.mul (((Fits.whole 1).div 12 (by decide)).sub ((((Fits.whole 3).mul (hv.mul hv)).add (hx.mul hd)).div 15 (by decide)))))
  have hA := (hA0.add (hx.mul hA1))
  have hB := (((Fits.whole 1).neg).add (hx.mul hB1))
  have hP := ((((Fits.whole 4).mul (hz.mul hz)).sub ((Fits.whole 12).mul hz)).add (Fits.whole 3))
  have hE0 := (((((((Fits.whole 8).mul hz).sub (Fits.whole 12)).mul hb).add ((Fits.whole 4).mul hD)).add ((Fits.whole 14).mul hz)).sub (Fits.whole 6))
  have hE1 := (((((Fits.whole 4).mul (hb.mul hb)).add ((Fits.whole 4).mul hT)).add ((Fits.whole 14).mul hb)).add ((Fits.whole 9).div 4 (by decide)))
  have hE := (hE0.add (hx.mul hE1))
  have hO0 := (((Fits.whole 8).mul hz).sub (Fits.whole 12))
  have hO1 := (((Fits.whole 8).mul hb).add (Fits.whole 14))
  have hO := (hO0.add (hx.mul hO1))
  have hu := ((hx.mul hd).mul (hB.mul hB))
  have hF := (((hT.add ((hd.mul hB1).mul (hB.sub (Fits.whole 1)))).div 2 (by decide)).add ((((hd.mul hd).mul ((hB.mul hB).mul (hB.mul hB))).div 24 (by decide)).mul ((Fits.whole 1).add ((hu.mul hi).div 30 (by decide)))))
  have hG := (((hd.mul (hB.mul hB)).div 6 (by decide)).mul ((Fits.whole 1).add ((hu.mul hj).div 20 (by decide))))
  have hH := (hA1.add (((hA.mul hA).div 2 (by decide)).mul ((Fits.whole 1).add (((hx.mul hA).mul hk).div 3 (by decide)))))
  have hM := ((hE0.add ((hP.mul hD).div 2 (by decide))).sub (hD.mul hO0))
  have hN := ((((hE1.add ((hE.mul hD).div 2 (by decide))).add ((hP.add (hx.mul hE)).mul hF)).sub (hT.mul hO0)).add (hd.mul (((hB1.mul hO).sub hO1).add ((hB.mul hO).mul hG))))
  have hR := ((hN.add (hA0.mul (hM.add (hx.mul hN)))).add (hH.mul (hP.add (hx.mul (hM.add (hx.mul hN))))))
  have hU := (hx.mul hA)
  exact ⟨hU, hu, hR⟩

def micro (l u : ℤ) : Box := ⟨l*10^221*10^221,u*10^221*10^221⟩

def scaleBox : Box := micro 2679969850000000000 2679969870000000000
def xBox : Box := ⟨0, S/3800+1⟩
def remBox : Box := ⟨-3*S,3*S⟩
def wBox (t : ℕ) : Box :=
  micro (-3106530000000000000-t*100000000000000) (-3106470000000000000+t*100000000000000)
def errBox (a : ℕ) : Box :=
  let U := (3:ℤ)*a*a
  ⟨-(U^4*(S/20)+S),U^2*S⟩

def boxes (sb wb xb : Box) (a r : ℕ) :=
  let aa := whole (a*a)
  let rr := whole (r*r)
  let z := aa * sb
  let w := aa * wb
  compute whole shrink z (w+rr) (whole 4*z*rr) (whole 4*w*rr)
    xb (errBox a) remBox remBox remBox

def values (t a r : ℕ) := boxes scaleBox (wBox t) xBox a r

def passes (c : Box × Box × Box) : Prop :=
  (-S) ≤ c.1.lo ∧ c.1.hi ≤ S ∧ c.2.1.hi ≤ S

instance (c : Box × Box × Box) : Decidable (passes c) := by unfold passes; infer_instance

def safe (t a r : ℕ) := passes (values t a r)

instance (t a r : ℕ) : Decidable (safe t a r) := by unfold safe; infer_instance

def multBox (a : ℕ) : Box :=
  if a = 1 then whole 1 else if a = 2 then micro 322337000000000 322340000000000
  else if a = 3 then micro 0 500000000 else micro 0 10

def unitBox (t a r : ℕ) := multBox a * (values t a r).2.2

def headBox (t : ℕ) :=
  let f := unitBox t
  f 1 0 + (whole 2*f 2 0 + whole 2*f 2 1) +
    (whole 3*f 3 0 + whole 4*f 3 1 + whole 2*f 3 2) +
    (whole 4*f 4 0 + whole 6*f 4 1 + whole 4*f 4 2 + whole 2*f 4 3)

def valid (t : ℕ) : Prop :=
  safe t 1 0 ∧ safe t 2 0 ∧ safe t 2 1 ∧ safe t 3 0 ∧ safe t 3 1 ∧ safe t 3 2 ∧
  safe t 4 0 ∧ safe t 4 1 ∧ safe t 4 2 ∧ safe t 4 3

instance (t : ℕ) : Decidable (valid t) := by unfold valid; infer_instance

set_option maxRecDepth 10000 in
lemma valid_three : valid 10 ∧ valid 1000 ∧ valid 27000 := by decide +kernel

set_option maxRecDepth 10000 in
lemma bounds_three :
    (-14)*S ≤ 10*(headBox 10).lo ∧ 10*(headBox 10).hi ≤ -4*S ∧
    (-12)*S ≤ (headBox 1000).lo ∧ (headBox 1000).hi ≤ 12*S ∧
    (-400)*S ≤ (headBox 27000).lo ∧ (headBox 27000).hi ≤ 400*S := by decide +kernel

lemma scale_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) : Fits scaleBox s := by
  norm_num [Fits,micro,scaleBox,S,sLo,sHi] at *
  constructor <;> linarith

lemma x_fits {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/3800) : Fits xBox x := by
  norm_num [Fits,xBox,S]
  constructor <;> linarith

lemma w_fits {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h t : ℕ) (ht : |residual (K^2) n h| ≤ t/10000) :
    Fits (wBox t) (((h:ℝ)+2)^2-K^2*width n) := by
  obtain ⟨ha,hb⟩ := precise_scale hk hm
  obtain ⟨hc,hd⟩ := precise_shift hk hm
  unfold sLo at ha
  unfold sHi at hb
  unfold qLo at hc
  unfold qHi at hd
  rw [abs_le,residual] at ht
  norm_num [Fits,micro,wBox,S,width]
  constructor <;> linarith

lemma rem_fits {y : ℝ} (hy : |y| ≤ 3) : Fits remBox y := by
  rw [abs_le] at hy
  norm_num [Fits, remBox, S]
  constructor <;> linarith

lemma err_fits (a : ℕ) {e : ℝ} (he : -(3*(a:ℝ)^2)^4/20-1 ≤ e) (he' : e ≤ (3*(a:ℝ)^2)^2) :
    Fits (errBox a) e := by
  norm_num [Fits,errBox,S]
  constructor <;> linarith

lemma mult_fits {s : ℝ} (hs : sLo ≤ s) (hs' : s ≤ sHi) {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 4) :
    Fits (multBox a) (exp (-((a:ℝ)^2*s))/exp (-s)) := by
  obtain ⟨h1,h2,h3,h4⟩ := rel_exp hs hs'
  have hp := exp_pos (-s)
  have he : exp (-(4^2*s)) * 100000000000000000 ≤ exp (-s) := by
    have h := pow_le_pow_left₀ (by norm_num) exp_eight 5
    rw [← exp_nat_mul] at h
    norm_num at h
    refine le_trans (mul_le_mul_of_nonneg_left (show 100000000000000000 ≤ exp 40 by
      linarith only [h]) (exp_pos _).le) ?_
    rw [← exp_add, exp_le_exp]
    unfold sLo at hs
    linarith
  interval_cases a
  · norm_num [Fits,micro,multBox,whole,ne_of_gt hp]
  all_goals
    norm_num [Fits,micro,multBox,S,div_mul_eq_mul_div,le_div_iff₀ hp,div_le_iff₀ hp] at *
    constructor <;> first | positivity | linarith

lemma valid.safe_at {t : ℕ} (hv : valid t) {a r : ℕ} (ha : a ≤ 4) (hr : r < a) :
    safe t a r := by
  rcases hv with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  interval_cases a <;> interval_cases r
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

def ApproxBox (bnd : Box) (z b D T x e : ℝ) : Prop :=
  ∀ i j k : ℝ, |i| ≤ 3 → |j| ≤ 3 → |k| ≤ 3 →
    let u := compute Nat.cast fdiv z b D T x e i j k
    |u.1| ≤ 1 ∧ u.2.1 ≤ 1 ∧ Fits bnd u.2.2

lemma box_approx {a r : ℕ} {sb wb xb : Box} (hsa : passes (boxes sb wb xb a r)) {s w x e : ℝ}
    (hs : Fits sb s) (hw : Fits wb w) (hx : Fits xb x)
    (he : Fits (errBox a) e) :
    ApproxBox (boxes sb wb xb a r).2.2 ((a:ℝ)^2*s) ((a:ℝ)^2*w+(r:ℝ)^2)
      (4*((a:ℝ)^2*s)*(r:ℝ)^2) (4*((a:ℝ)^2*w)*(r:ℝ)^2) x e := by
  have aa : Fits (whole (a*a)) ((a:ℝ)^2) := by simpa [pow_two] using Fits.whole (a*a)
  have rr : Fits (whole (r*r)) ((r:ℝ)^2) := by simpa [pow_two] using Fits.whole (r*r)
  have four : Fits (whole 4) 4 := by simpa using Fits.whole 4
  intro i j k hi hj hk u
  obtain ⟨h₁,h₂,h₃⟩ := compute_fits (aa.mul hs) ((aa.mul hw).add rr)
    ((four.mul (aa.mul hs)).mul rr) ((four.mul (aa.mul hw)).mul rr)
    hx he (rem_fits hi) (rem_fits hj) (rem_fits hk)
  let c := boxes sb wb xb a r
  change Fits c.1 u.1 at h₁
  change Fits c.2.1 u.2.1 at h₂
  obtain ⟨hl,hr,hu⟩ := hsa
  have hl' : -(S:ℝ) ≤ c.1.lo := by exact_mod_cast hl
  have hr' : (c.1.hi:ℝ) ≤ S := by exact_mod_cast hr
  have hu' : (c.2.1.hi:ℝ) ≤ S := by exact_mod_cast hu
  refine ⟨abs_le.mpr ⟨?_,?_⟩,?_,h₃⟩
  · apply le_of_mul_le_mul_right _ S_pos
    simpa using hl'.trans h₁.1
  · apply le_of_mul_le_mul_right _ S_pos
    simpa using h₁.2.trans hr'
  · apply le_of_mul_le_mul_right _ S_pos
    simpa using h₂.2.trans hu'

end Bounds

lemma jet_bound {p c : ℝ} (hp : |p| ≤ 1) (hc : c ∈ Set.uIcc 0 p) :
    |exp c| ≤ 3 := by
  rw [abs_of_pos (exp_pos c)]
  apply le_trans (b := exp 1) _ (by linarith [exp_one_lt_d9])
  rw [exp_le_exp]
  have he := (abs_le.mp hp).2
  rw [Set.mem_uIcc] at hc
  rcases hc with h|h <;> linarith

def expJet (t d : ℝ) := exp t + exp t*d + exp t*d^2/2

lemma exp_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ exp p = 1 + p + p^2/2 + p^3*u/6 := by
  have hf (t : ℝ) : HasDerivAt (fun x => expJet x (p-x))
      (exp t * ((p-t)^2/2)) t := by
    have h := (hasDerivAt_id' t).const_sub p
    convert! (((Real.hasDerivAt_exp t).fun_add
      ((Real.hasDerivAt_exp t).fun_mul h)).fun_add
      (((Real.hasDerivAt_exp t).fun_mul (h.pow 2)).div_const 2)) using 1
    norm_num
    ring
  have hg (t : ℝ) : HasDerivAt (fun x => -(p-x)^3/6) ((p-t)^2/2) t := by
    convert! (((((hasDerivAt_id' t).const_sub p).pow 3).neg).div_const 6) using 1
    norm_num
    ring
  obtain ⟨c,hc,he⟩ := remainder_point _ _ exp (fun t => (p-t)^2/2) p 0 hf hg
    (by intro t ht; exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht)) (by norm_num))
  refine ⟨exp c,?_,?_⟩
  · exact jet_bound hp hc
  · norm_num [expJet] at he
    linarith only [he]

def coshJet (t d : ℝ) := cosh t + sinh t*d + cosh t*d^2/2 + sinh t*d^3/6 + cosh t*d^4/24 + sinh t*d^5/120

lemma cosh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ cosh p = 1 + p^2/2 + p^4/24 + p^6*u/720 := by
  have hf (t : ℝ) : HasDerivAt (fun x => coshJet x (p-x))
      (cosh t * ((p-t)^5/120)) t := by
    have h := (hasDerivAt_id' t).const_sub p
    convert! ((((((Real.hasDerivAt_cosh t).fun_add
      ((Real.hasDerivAt_sinh t).fun_mul h)).fun_add
      (((Real.hasDerivAt_cosh t).fun_mul (h.pow 2)).div_const 2)).fun_add
      (((Real.hasDerivAt_sinh t).fun_mul (h.pow 3)).div_const 6)).fun_add
      (((Real.hasDerivAt_cosh t).fun_mul (h.pow 4)).div_const 24)).fun_add
      (((Real.hasDerivAt_sinh t).fun_mul (h.pow 5)).div_const 120)) using 1
    norm_num
    ring
  have hg (t : ℝ) : HasDerivAt (fun x => -(p-x)^6/720) ((p-t)^5/120) t := by
    convert! (((((hasDerivAt_id' t).const_sub p).pow 6).neg).div_const 720) using 1
    norm_num
    ring
  obtain ⟨c,hc,he⟩ := remainder_point _ _ cosh (fun t => (p-t)^5/120) p 0 hf hg
    (by intro t ht; exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht)) (by norm_num))
  refine ⟨cosh c,?_,?_⟩
  · have hc' : -c ∈ Set.uIcc 0 (-p) := by
      rw [Set.mem_uIcc] at hc ⊢
      rcases hc with h|h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    have h1 := abs_le.mp (jet_bound hp hc)
    have h2 := abs_le.mp (jet_bound (p := -p) (by rwa [abs_neg]) hc')
    rw [cosh_eq, abs_le]
    constructor <;> linarith
  · norm_num [coshJet] at he
    linarith only [he]

def sinhJet (t d : ℝ) := sinh t + cosh t*d + sinh t*d^2/2 + cosh t*d^3/6 + sinh t*d^4/24

lemma sinh_jet (p : ℝ) (hp : |p| ≤ 1) :
    ∃ u : ℝ, |u| ≤ 3 ∧ sinh p = p + p^3/6 + p^5*u/120 := by
  have hf (t : ℝ) : HasDerivAt (fun x => sinhJet x (p-x))
      (cosh t * ((p-t)^4/24)) t := by
    have h := (hasDerivAt_id' t).const_sub p
    convert! (((((Real.hasDerivAt_sinh t).fun_add
      ((Real.hasDerivAt_cosh t).fun_mul h)).fun_add
      (((Real.hasDerivAt_sinh t).fun_mul (h.pow 2)).div_const 2)).fun_add
      (((Real.hasDerivAt_cosh t).fun_mul (h.pow 3)).div_const 6)).fun_add
      (((Real.hasDerivAt_sinh t).fun_mul (h.pow 4)).div_const 24)) using 1
    norm_num
    ring
  have hg (t : ℝ) : HasDerivAt (fun x => -(p-x)^5/120) ((p-t)^4/24) t := by
    convert! (((((hasDerivAt_id' t).const_sub p).pow 5).neg).div_const 120) using 1
    norm_num
    ring
  obtain ⟨c,hc,he⟩ := remainder_point _ _ cosh (fun t => (p-t)^4/24) p 0 hf hg
    (by intro t ht; exact div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ht)) (by norm_num))
  refine ⟨cosh c,?_,?_⟩
  · have hc' : -c ∈ Set.uIcc 0 (-p) := by
      rw [Set.mem_uIcc] at hc ⊢
      rcases hc with h|h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    have h1 := abs_le.mp (jet_bound hp hc)
    have h2 := abs_le.mp (jet_bound (p := -p) (by rwa [abs_neg]) hc')
    rw [cosh_eq, abs_le]
    constructor <;> linarith
  · norm_num [sinhJet] at he
    linarith only [he]

/-! ## The analytic meaning of the interval calculation -/

def expo (x e p : ℝ) := -p - x*p^2/6 + x^2*(p/12-p^3/15) + x^3*e
def quart (x p : ℝ) := pol p + x*lin p + x^2*(9/4)
def sample (x e p : ℝ) := exp (expo x e p) * quart x p

lemma expo_split (x e z b d c : ℝ) (hc : c^2 = x*d) :
    let v := z+b*x
    let A0 := -b-z*z/6
    let A1 := -(b*(v+z)+d)/6+v/12-v*(v*v+3*x*d)/15+x*e
    let B1 := -v/3+x*(1/12-(3*(v*v)+x*d)/15)
    expo x e (v+c) = -z+x*(A0+x*A1)+c*(-1+x*B1) := by
  unfold expo
  dsimp only
  linear_combination (-x/6-x^2*(3*(z+b*x)+c)/15)*hc

lemma quart_split (x z b D T c : ℝ) (hc : c^2 = x*(D+x*T)) :
    let P := 4*(z*z)-12*z+3
    let E0 := (8*z-12)*b+4*D+14*z-6
    let E1 := 4*(b*b)+4*T+14*b+9/4
    quart x (z+b*x+c) = P+x*(E0+x*E1)+c*(8*z-12+x*(8*b+14)) := by
  unfold quart pol lin
  dsimp only
  linear_combination 4*hc

lemma mean_exp (z y u V W : ℝ) :
    (exp (-z+y+u)*(V+W)+exp (-z+y+(-u))*(V+(-W)))/2 =
    exp (-z)*exp y*(V*cosh u+W*sinh u) := by
  rw [cosh_eq,sinh_eq,exp_add,exp_add,exp_add,exp_add]
  ring

lemma cosh_expand (x d D T B B1 i c : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (hi : cosh (c*B) = 1+(c*B)^2/2+(c*B)^4/24+(c*B)^6*i/720) :
    cosh (c*B) = 1+x*D/2+x^2*((T+d*B1*(B-1))/2+
      (d*d)*((B*B)*(B*B))/24*(1+x*d*(B*B)*i/30)) := by
  rw [hi,show (c*B)^6 = ((c*B)^2)^3 by ring, show (c*B)^4 = ((c*B)^2)^2 by ring,
    mul_pow, hc]
  linear_combination x/2*hd + x*d*(B-1)/2*hb

lemma sinh_expand (x d B j c : ℝ) (hc : c^2 = x*d)
    (hj : sinh (c*B) = c*B+(c*B)^3/6+(c*B)^5*j/120) :
    sinh (c*B) = c*B*(1+x*(d*(B*B)/6*(1+x*d*(B*B)*j/20))) := by
  rw [hj,show (c*B)^5 = ((c*B)^2)^2*(c*B) by ring,
    show (c*B)^3 = (c*B)^2*(c*B) by ring, mul_pow,hc]
  ring

lemma exp_expand (x A A0 A1 k : ℝ) (ha : A = A0+x*A1)
    (hk : exp (x*A) = 1+x*A+(x*A)^2/2+(x*A)^3*k/6) :
    exp (x*A) = 1+x*A0+x^2*(A1+(A*A)/2*(1+x*A*k/3)) := by
  rw [hk]
  linear_combination x*ha

lemma inside_expand (x d D T B B1 c P E E0 E1 O O0 O1 F G : ℝ) (hc : c^2 = x*d)
    (hd : d = D+x*T) (hb : B = -1+x*B1)
    (he : E = E0+x*E1) (ho : O = O0+x*O1) :
    let M := E0+P*D/2-D*O0
    let N := E1+E*D/2+(P+x*E)*F-T*O0+d*(B1*O-O1+B*O*G)
    (P+x*E)*(1+x*D/2+x^2*F)+c*O*(c*B*(1+x*G)) = P+x*(M+x*N) := by
  dsimp only
  linear_combination x*he + O*B*(1+x*G)*hc + x*d*O*hb - x*d*ho - x*O0*hd

lemma outer_expand (x A0 H P M N : ℝ) :
    (1+x*A0+x^2*H)*(P+x*(M+x*N)) =
    P+x*(M+A0*P)+x^2*(N+A0*(M+x*N)+H*(P+x*(M+x*N))) := by ring

def localX (z x b D : ℝ) := leading z + x*(lead1 z*b + lead2 z*D/2 + corr z)

lemma localX_eq (z x b D : ℝ) :
    let P := 4*(z*z)-12*z+3
    let M := (8*z-12)*b+4*D+14*z-6+P*D/2-D*(8*z-12)
    exp (-z)*(P+x*(M+(-b-z*z/6)*P)) = localX z x b D := by
  unfold localX leading lead1 lead2 corr lin pol
  dsimp only
  ring

open Bounds

set_option maxHeartbeats 1500000 in
lemma sample_pair {bnd : Box} {z b D T x e c : ℝ}
    (h : ApproxBox bnd z b D T x e) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, Fits bnd R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R := by
  let d := D+x*T
  let v := z+b*x
  let A0 := -b-z*z/6
  let A1 := -(b*(v+z)+d)/6+v/12-v*(v*v+3*x*d)/15+x*e
  let B1 := -v/3+x*(1/12-(3*(v*v)+x*d)/15)
  let A := A0+x*A1
  let B := -1+x*B1
  let P := 4*(z*z)-12*z+3
  let E0 := (8*z-12)*b+4*D+14*z-6
  let E1 := 4*(b*b)+4*T+14*b+9/4
  let E := E0+x*E1
  let O0 := 8*z-12
  let O1 := 8*b+14
  let O := O0+x*O1
  let u := x*d*(B*B)
  let F (i : ℝ) := (T+d*B1*(B-1))/2+(d*d)*((B*B)*(B*B))/24*(1+u*i/30)
  let G (j : ℝ) := d*(B*B)/6*(1+u*j/20)
  let H (k : ℝ) := A1+(A*A)/2*(1+x*A*k/3)
  let M := E0+P*D/2-D*O0
  let N (i j : ℝ) := E1+E*D/2+(P+x*E)*F i-T*O0+d*(B1*O-O1+B*O*G j)
  let R (i j k : ℝ) := N i j+A0*(M+x*N i j)+H k*(P+x*(M+x*N i j))
  have hcpt (i j k : ℝ) :
      compute Nat.cast fdiv z b D T x e i j k = (x*A,u,R i j k) := by
    simp only [compute,fdiv,Nat.cast_ofNat,Nat.cast_one]
    rfl
  have h₀ := h 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  rw [hcpt] at h₀
  have hB : |c*B| ≤ 1 := by
    have hle : (c*B)^2 ≤ 1 := by rw [mul_pow,hc,pow_two B]; exact h₀.2.1
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨i,hi,hi'⟩ := cosh_jet _ hB
  obtain ⟨j,hj,hj'⟩ := sinh_jet _ hB
  obtain ⟨k,hk,hk'⟩ := exp_jet (x*A) h₀.1
  have hr := h i j k hi hj hk
  rw [hcpt] at hr
  refine ⟨R i j k,hr.2.2,?_⟩
  have hp (y : ℝ) (hy : y^2 = x*d) :
      sample x e (v+y) = exp (-z+x*A+y*B)*(P+x*E+y*O) :=
    congrArg₂ (· * ·) (congrArg exp (expo_split x e z b d y hy)) (quart_split x z b D T y hy)
  rw [sub_eq_add_neg (z+b*x),hp c hc,hp (-c) (by rwa [neg_sq]), neg_mul, neg_mul,
      mean_exp, cosh_expand x d D T B B1 i c hc rfl rfl hi',
      sinh_expand x d B j c hc hj',exp_expand x A A0 A1 k rfl hk']
  have he := inside_expand x d D T B B1 c P E E0 E1 O O0 O1 (F i) (G j) hc rfl rfl rfl rfl
  change exp (-z)*(1+x*A0+x^2*H k)*
    ((P+x*E)*(1+x*D/2+x^2*F i)+c*O*(c*B*(1+x*G j))) = _
  rw [he,mul_assoc,outer_expand, mul_add,localX_eq z x b D]
  rw [← mul_assoc]

lemma small_log {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/6) :
    exp (-(2*v+2*v^3/3+2*v^5/5)-2*v^7/5) ≤ (1-v)/(1+v) := by
  rw [ratio_exp hv (by linarith), exp_le_exp]
  have he := Real.log_div_le_sum_range_add hv (by linarith) 4
  norm_num [sum_range_succ] at he
  have hb : 2*(v^9/(1-v^2)) ≤ v^7/10 := by
    rw [← mul_div_assoc, div_le_iff₀ (by nlinarith : 0 < 1-v^2)]
    linarith only [mul_le_mul_of_nonneg_left (show 2*v^2 ≤ (1-v^2)/10 by nlinarith)
      (show 0 ≤ v^7 by positivity)]
  linarith [show 0 ≤ v^7 by positivity]

lemma seventh_tight (m k : ℝ) (hm : 0 < m) (hk : 0 ≤ k) :
    k^8/20/m^7 + 2*(gap m k)^7/5 ≤ (k+1)^8/20/m^7 := by
  unfold gap
  field_simp
  norm_num
  linarith only [show 0 ≤ k^6 by positivity,show 0 ≤ k^5 by positivity,
    show 0 ≤ k^4 by positivity,show 0 ≤ k^3 by positivity, sq_nonneg k,hk]

lemma ratio_refined (n k : ℕ) (hk : 6*(k:ℝ) ≤ width n) :
    exp (-loss2 (width n) k - (k:ℝ)^8/20/(width n)^7) ≤ ratio n k := by
  have hm := width_pos n
  induction k with
  | zero => simp [loss2, loss, qarg]
  | succ k ih =>
    rw [Nat.cast_succ] at hk
    rw [ratio_step, Nat.cast_succ, loss2_step _ _ hm]
    have hv : 0 ≤ gap (width n) k := by unfold gap; positivity
    have hv' : gap (width n) k ≤ 1/6 := by rw [gap, div_le_iff₀ hm]; linarith
    refine le_trans ?_ (mul_le_mul (ih (by linarith)) (small_log hv hv')
      (exp_pos _).le (ratio_nonneg _ _))
    rw [← exp_add, exp_le_exp]
    linarith only [seventh_tight _ _ hm (Nat.cast_nonneg (α := ℝ) k)]

lemma ratio_pair (n k : ℕ) {p x U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    exp (expo x (-U^4/20-1) p) ≤ ratio n k ∧ ratio n k ≤ exp (expo x (U^2) p) := by
  have hm := width_pos n
  have hx0 : 0 < x := hx.symm ▸ inv_pos.mpr hm
  have hx1 : x ≤ 1/3800 := by rw [hx,inv_eq_one_div]; gcongr
  have hpp : 0 ≤ p := by rw [hp,qarg]; positivity
  have hk : 6*(k:ℝ) ≤ width n := by
    have h : p ≤ width n/36 := by linarith
    rw [hp,qarg,div_le_iff₀ hm] at h
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have he (b : ℝ) :
      -loss2 (width n) k - b*(k:ℝ)^8/(width n)^7 =
      expo x (p^2/12-7*p*x/240-b*p^4) p := by
    rw [loss2_cast _ _ b hm,← hp,expo,hx,logFix]
    field_simp
    ring
  have hf {u v : ℝ} (huv : u ≤ v) : exp (expo x u p) ≤ exp (expo x v p) := by
    rw [exp_le_exp,expo,expo]
    gcongr
  constructor
  · refine le_trans ?_ (ratio_refined n k hk)
    rw [show (k:ℝ)^8/20 = (1/20)*(k:ℝ)^8 by ring,he]
    apply hf
    linarith only [pow_le_pow_left₀ hpp hu 4, sq_nonneg p,show 7*p*x/240 ≤ 1 by
      rw [hx]; field_simp; linarith]
  · refine le_trans (ratio_sandwich n k (by linarith [Nat.cast_nonneg (α := ℝ) k])).2 ?_
    have h := he 0
    rw [zero_mul,zero_div,sub_zero] at h
    rw [h]
    apply hf
    nlinarith [pow_le_pow_left₀ hpp hu 2]

structure Sharp (s m L : ℝ) : Prop extends Window s m L where
  smin : sLo ≤ s
  smax : s ≤ sHi
  mmin : 3800 ≤ m
  Lmin : 103 ≤ L

lemma Sharp.arg {s m L a r : ℝ} (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a) :
    5/2*a^2 ≤ qarg m (a*L+r) ∧ qarg m (a*L+r) ≤ 3*a^2 := by
  have hm : 0 < m := by linarith [h.mmin]
  have hl := h.Lmin
  have h₁ := h.smin
  have h₂ := h.smax
  unfold sLo at h₁
  unfold sHi at h₂
  have he := abs_le.mp h.near
  have h₃ : 2.6*m ≤ L^2 := by nlinarith [h.mmin]
  have h₄ : L^2 ≤ 2.75*m := by nlinarith [h.mmin]
  rw [abs_le] at hr
  have hh : 0.99*a*L ≤ a*L+r := by nlinarith
  have hh' : a*L+r ≤ 1.01*a*L := by nlinarith
  have hh₀ : 0 ≤ 0.99*a*L := by nlinarith
  rw [qarg,le_div_iff₀ hm,div_le_iff₀ hm]
  constructor
  · refine le_trans ?_ (pow_le_pow_left₀ hh₀ hh 2)
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg a),
      mul_nonneg (sq_nonneg a) hm.le]
  · refine (pow_le_pow_left₀ (hh₀.trans hh) hh' 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg a),
      mul_nonneg (sq_nonneg a) hm.le]

lemma quart_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : 3 ≤ p) : 0 ≤ quart x p := by
  unfold quart pol lin
  nlinarith [mul_nonneg hx (show 0 ≤ 14*p-6 by linarith)]

lemma ratio_weight {n k : ℕ} {x p U : ℝ} (hn : 3800 ≤ width n)
    (hx : x = (width n)⁻¹) (hp : p = qarg (width n) k)
    (hu : p ≤ U) (hu' : 36*U ≤ width n) :
    (0 ≤ quart x p →
      sample x (-U^4/20-1) p ≤ kernel n k ∧ kernel n k ≤ sample x (U^2) p) ∧
    (quart x p ≤ 0 →
      sample x (U^2) p ≤ kernel n k ∧ kernel n k ≤ sample x (-U^4/20-1) p) := by
  obtain ⟨h₁,h₂⟩ := ratio_pair n k hn hx hp hu hu'
  have he : kernel n k = ratio n k * quart x p := by
    rw [kernel_eq n k (width n) p rfl hp,hx,quart]
    ring
  rw [he,sample,sample]
  exact ⟨fun h => ⟨mul_le_mul_of_nonneg_right h₁ h,mul_le_mul_of_nonneg_right h₂ h⟩,
    fun h => ⟨mul_le_mul_of_nonpos_right h₂ h,mul_le_mul_of_nonpos_right h₁ h⟩⟩

lemma real_pair_sandwich {s L a r x : ℝ} {n k l : ℕ}
    (h : Sharp s (width n) L) (hx : x = (width n)⁻¹)
    (ha : 1 ≤ a) (ha' : 36*(3*a^2) ≤ width n) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    let U := 3*a^2
    let p := qarg (width n) k
    let q := qarg (width n) l
    let f := fun e => (sample x e p+sample x e q)/2
    let y := (kernel n k+kernel n l)/2
    (f (-U^4/20-1) ≤ y ∧ y ≤ f (U^2)) ∨ (f (U^2) ≤ y ∧ y ≤ f (-U^4/20-1)) := by
  intro U p q f y
  have hu : 36*U ≤ width n := ha'
  have hp : 5/2*a^2 ≤ p ∧ p ≤ U := by unfold p; rw [hk]; exact h.arg ha hr
  have hq : 5/2*a^2 ≤ q ∧ q ≤ U := by
    unfold q
    rw [hl,sub_eq_add_neg]
    exact h.arg ha (by rwa [abs_neg])
  have h₁ := ratio_weight (k := k) h.mmin hx (show p = _ from rfl) hp.2 hu
  have h₂ := ratio_weight (k := l) h.mmin hx (show q = _ from rfl) hq.2 hu
  have hx' : 0 ≤ x := hx.symm ▸ (inv_pos.mpr (width_pos n)).le
  have he : (0 ≤ quart x p ∧ 0 ≤ quart x q) ∨ (quart x p ≤ 0 ∧ quart x q ≤ 0) := by
    rcases hr' with ht|ht
    · exact .inl ⟨quart_nonneg hx' (by nlinarith [hp.1]),quart_nonneg hx' (by nlinarith [hq.1])⟩
    · have he : p = q := by unfold p q; rw [hk,hl,ht,add_zero,sub_zero]
      rw [he]
      rcases le_total 0 (quart x q) with hd|hd
      · exact .inl ⟨hd,hd⟩
      · exact .inr ⟨hd,hd⟩
  dsimp only [f,y,U]
  rcases he with h'|h'
  · left
    exact ⟨by linarith only [h₁.1 h'.1,h₂.1 h'.2], by linarith only [h₁.1 h'.1,h₂.1 h'.2]⟩
  · right
    exact ⟨by linarith only [h₁.2 h'.1,h₂.2 h'.2], by linarith only [h₁.2 h'.1,h₂.2 h'.2]⟩

lemma fit_sandwich {b : Box} {u v y : ℝ} (hu : Fits b u) (hv : Fits b v)
    (h : u ≤ y ∧ y ≤ v) : Fits b y :=
  ⟨hu.1.trans (mul_le_mul_of_nonneg_right h.1 S_pos.le),
    (mul_le_mul_of_nonneg_right h.2 S_pos.le).trans hv.2⟩

def normalizeAt (s m : ℝ) := m^2 / exp (-s)

lemma scaled_sample {s m L : ℝ} {a r : ℕ} {sb wb xb mb : Box}
    (h : Sharp s m L) (hs : Fits sb s) (hw : Fits wb (L^2-s*m)) (hx : Fits xb m⁻¹)
    (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s))) (hsa : passes (boxes sb wb xb a r))
    {e : ℝ} (he : Fits (errBox a) e) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)) := by
  have hm : 0 < m := by linarith [h.mmin]
  let z := (a:ℝ)^2*s
  let b := (a:ℝ)^2*(L^2-s*m)+(r:ℝ)^2
  let c := 2*a*L*r/m
  let D := 4*z*(r:ℝ)^2
  let T := 4*((a:ℝ)^2*(L^2-s*m))*(r:ℝ)^2
  have hc : c^2 = m⁻¹*(D+m⁻¹*T) := by
    dsimp [c,D,T,z]
    field_simp
    ring
  obtain ⟨R,hR,hr⟩ := sample_pair (box_approx hsa hs hw hx he) hc
  have hp : qarg m (a*L+r) = z+b*m⁻¹+c := by
    unfold qarg
    dsimp [z,b,c]
    field_simp
    ring
  have hq : qarg m (a*L-r) = z+b*m⁻¹-c := by
    unfold qarg
    dsimp [z,b,c]
    field_simp
    ring
  have hlocal : localApprox s m L a r = localX z m⁻¹ b D := by
    unfold localApprox drift localTerm localX
    dsimp [D,b,z]
    ring
  rw [hp,hq,hlocal,hr,add_sub_cancel_left]
  convert! hmul.mul hR using 1
  unfold normalizeAt
  field_simp

lemma paired_box {s L : ℝ} {a r n k l : ℕ} {sb wb xb mb : Box}
    (h : Sharp s (width n) L) (hsc : Fits sb s) (hw : Fits wb (L^2-s*width n))
    (hx : Fits xb (width n)⁻¹) (hmul : Fits mb (exp (-((a:ℝ)^2*s))/exp (-s)))
    (hsa : passes (boxes sb wb xb a r)) (ha : 36*(3*(a:ℝ)^2) ≤ width n) (hr : r < a)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    Fits (mb*(boxes sb wb xb a r).2.2)
      (normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r)) := by
  have ha' : 1 ≤ a := by omega
  have e1 := scaled_sample h hsc hw hx hmul hsa (err_fits a le_rfl (by
    linarith only [sq_nonneg (3*(a:ℝ)^2), show 0 ≤ (3*(a:ℝ)^2)^4 by positivity]))
  have e2 := scaled_sample h hsc hw hx hmul hsa (err_fits a (by
    linarith only [sq_nonneg (3*(a:ℝ)^2), show 0 ≤ (3*(a:ℝ)^2)^4 by positivity]) le_rfl)
  rw [← hk,← hl] at e1 e2
  have hre : 2 ≤ (a:ℝ) ∨ (r:ℝ) = 0 := by exact_mod_cast (by omega : 2 ≤ a ∨ r = 0)
  have hrr : |(r:ℝ)| ≤ a := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hr.le
  have hs := real_pair_sandwich h rfl (by exact_mod_cast ha') ha hrr hre hk hl
  have hp : 0 ≤ normalizeAt s (width n) := by unfold normalizeAt; positivity
  rcases hs with h'|h'
  · apply fit_sandwich e1 e2
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub h'.1 le_rfl) hp,
      mul_le_mul_of_nonneg_left (sub_le_sub h'.2 le_rfl) hp⟩
  · apply fit_sandwich e2 e1
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub h'.1 le_rfl) hp,
      mul_le_mul_of_nonneg_left (sub_le_sub h'.2 le_rfl) hp⟩

def measured (s : ℝ) (n h j : ℕ) :=
  normalizeAt s (width n) * (block n h j - model s (width n) (h+2) (j+1))

def piece (s : ℝ) (n h j r : ℕ) :=
  normalizeAt s (width n)*((kernel n ((j+1)*(h+2)+r)+kernel n ((j+1)*(h+2)-r))/2 -
    localApprox s (width n) (h+2) (j+1) r)

lemma piece_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t)
    (j r : ℕ) (hj : j ≤ 3) (hr : r ≤ j) :
    Fits (unitBox t (j+1) r) (piece s n h j r) := by
  unfold piece
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by push_cast; rfl]
  have he : 36*(3*((j+1:ℕ):ℝ)^2) ≤ width n := by
    have hj' : ((j+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show j+1 ≤ 4 by omega)
    nlinarith [hw.mmin, Nat.cast_nonneg (α := ℝ) (j+1)]
  apply paired_box hw (scale_fits hw.smin hw.smax) hb
    (x_fits (inv_pos.mpr (width_pos n)) (by rw [inv_eq_one_div]; gcongr; exact hw.mmin))
    (mult_fits hw.smin hw.smax (by omega : 1 ≤ j+1) (by omega))
    (hv.safe_at (by omega : j+1 ≤ 4) (by omega : r < j+1)) he (by omega)
  · push_cast; ring
  · have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

lemma measured_eq (s : ℝ) (n h j : ℕ) :
    measured s n h j =
    ∑ u ∈ range (j+1), ∑ v ∈ range (j+1), piece s n h j (u-v+(v-u)) := by
  rw [measured,block_avg,show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp, ← sum_local,
    ← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro v hv
  unfold piece
  rw [Nat.cast_succ]
  have hl : localApprox s (width n) (h+2) (j+1) ((u:ℝ)-v) =
      localApprox s (width n) (h+2) (j+1) (u-v+(v-u) : ℕ) := by
    have he : ((u:ℝ)-v)^2 = ((u-v+(v-u) : ℕ):ℝ)^2 := by
      rcases le_total u v with ht|ht
      · rw [Nat.sub_eq_zero_of_le ht,zero_add,Nat.cast_sub ht]
        ring
      · rw [Nat.sub_eq_zero_of_le ht,add_zero,Nat.cast_sub ht]
    unfold localApprox drift
    rw [he]
  rw [hl]
  unfold offset
  rcases le_total u v with ht|ht
  · rw [show (j+1)*(h+2)+u-v = (j+1)*(h+2)-(u-v+(v-u)) by omega,
        show (j+1)*(h+2)+v-u = (j+1)*(h+2)+(u-v+(v-u)) by omega,add_comm (kernel _ _)]
  · rw [show (j+1)*(h+2)+u-v = (j+1)*(h+2)+(u-v+(v-u)) by omega,
        show (j+1)*(h+2)+v-u = (j+1)*(h+2)-(u-v+(v-u)) by omega]

lemma head_fits {s : ℝ} {t n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hb : Fits (wBox t) (((h:ℝ)+2)^2-s*width n)) (hv : valid t) :
    Fits (headBox t) (∑ j ∈ range 4, measured s n h j) := by
  have h₁ := piece_fits hw hb hv
  let p := fun j r => piece s n h j r
  have he : ∑ j ∈ range 4, measured s n h j =
      p 0 0 + (2*p 1 0 + 2*p 1 1) + (3*p 2 0 + 4*p 2 1 + 2*p 2 2) +
      (4*p 3 0 + 6*p 3 1 + 4*p 3 2 + 2*p 3 3) := by
    norm_num [sum_range_succ,measured_eq,p]
    ring
  rw [he]
  have h₂ : Fits (whole 2) 2 := by simpa using Fits.whole 2
  have h₃ : Fits (whole 3) 3 := by simpa using Fits.whole 3
  have h₄ : Fits (whole 4) 4 := by simpa using Fits.whole 4
  have h₆ : Fits (whole 6) 6 := by simpa using Fits.whole 6
  have h₁' := h₁ 0 0 (by decide) (by decide)
  have b₁ := (h₂.mul (h₁ 1 0 (by decide) (by decide))).add (h₂.mul (h₁ 1 1 (by decide) (by decide)))
  have b₂ := ((h₃.mul (h₁ 2 0 (by decide) (by decide))).add
    (h₄.mul (h₁ 2 1 (by decide) (by decide)))).add (h₂.mul (h₁ 2 2 (by decide) (by decide)))
  have b₃ := (((h₄.mul (h₁ 3 0 (by decide) (by decide))).add
    (h₆.mul (h₁ 3 1 (by decide) (by decide)))).add
    (h₄.mul (h₁ 3 2 (by decide) (by decide)))).add (h₂.mul (h₁ 3 3 (by decide) (by decide)))
  exact ((h₁'.add b₁).add b₂).add b₃

open Bounds

/-! ## Effective tail estimates and uniform switch bounds -/

def sharpWeight (a : ℝ) := exp (-(5/2*a^2))
def sharpCost (a : ℝ) := 6000*a^2*(radius a)^6*sharpWeight a

lemma Sharp.weight {s m L a : ℝ} (h : Sharp s m L) : exp (-(a^2*s)) ≤ sharpWeight a := by
  unfold sharpWeight
  rw [exp_le_exp]
  have hs := h.smin
  unfold sLo at hs
  linarith only [mul_le_mul_of_nonneg_left (show 5/2 ≤ s by linarith) (sq_nonneg a)]

variable {s m L a r : ℝ}

lemma sharp_kernel_window {n k : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) :
    |kernel n k - approx (a^2*s) m (drift s m L a r/m + tilt m L a r)| ≤
      5000*(radius a)^6*sharpWeight a/m^2 := by
  have hp : 0 < m := by linarith [h.ml]
  have he : qarg m (a*L+r) - a^2*s = drift s m L a r/m + tilt m L a r := by
    unfold qarg drift tilt
    field_simp
    ring
  rw [← he, approx]
  obtain ⟨h₁,h₂,_⟩ := center_range h.toWindow ha
  exact kernel_taylor n k hm (by rw [hk]) (radius_ge ha) (arg_range h.toWindow ha hr).2 h₁ h₂
    (exp_le_exp.mpr (neg_le_neg (h.arg ha hr).1)) h.weight (by rw [he]; exact deviation h.toWindow ha hr)

lemma sharp_pair_estimate {n k l : ℕ} (hm : m = width n) (h : Sharp s m L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |(kernel n k + kernel n l)/2 - localApprox s m L a r| ≤
      6000*(radius a)^6*sharpWeight a/m^2 := by
  have hp : 0 < m := by linarith [h.ml]
  have hu := sharp_kernel_window hm h ha hr hk
  have hv := sharp_kernel_window (k := l) (r := -r) hm h ha (by rwa [abs_neg]) (by rw [hl]; ring)
  rw [show drift s m L a (-r) = drift s m L a r by unfold drift; rw [neg_sq],
      show tilt m L a (-r) = -tilt m L a r by unfold tilt; ring, ← sub_eq_add_neg] at hv
  obtain ⟨hb,hc,ht⟩ := geom_bounds h.toWindow ha hr
  obtain ⟨hz,hz',_⟩ := center_range h.toWindow ha
  have he : m^2*(tilt m L a r)^2 = m*(4*(a^2*s)*r^2)+4*a^2*(L^2-s*m)*r^2 := by
    unfold tilt
    field_simp
    ring
  have hw := avg_bound (by linarith [h.ml]) he (radius_ge ha) hz hz' h.weight hb hc ht
  unfold localApprox
  rw [abs_le] at hu hv hw ⊢
  simp only [div_eq_mul_inv] at hu hv hw ⊢
  constructor <;> linarith only [hu, hv, hw]

lemma sharp_block_estimate {n h j : ℕ} (hw : Sharp s (width n) (h+2)) :
    |block n h j - model s (width n) (h+2) (j+1)| ≤ sharpCost (j+1)/(width n)^2 := by
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp, block_avg, ← sum_local, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let a : ℝ := ((j+1:ℕ):ℝ)
  let c := 6000*(radius a)^6*sharpWeight a/(width n)^2
  have he : sharpCost a / (width n)^2 = ∑ _u ∈ range (j+1), ∑ _v ∈ range (j+1), c := by
    simp only [sharpCost, sum_const, nsmul_eq_mul, card_range, c, a]
    ring
  rw [he]
  apply sum_le_sum
  intro u hu
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro v hv
  have hr : |(u:ℝ)-v| ≤ a := by
    have hu' : (u:ℝ) < a := by unfold a; exact_mod_cast mem_range.mp hu
    have hv' : (v:ℝ) < a := by unfold a; exact_mod_cast mem_range.mp hv
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
  apply sharp_pair_estimate rfl hw (show 1 ≤ a by simp [a]) hr
  · simpa [a] using offset_cast h j u v hv
  · rw [offset_cast h j v u hu]
    dsimp [a]
    push_cast
    ring

lemma sharpCost_eq (a : ℝ) : sharpCost a = 6000000000*a^14*exp (-(5/2*a^2)) := by
  unfold sharpCost radius sharpWeight
  ring

lemma sharp_tail (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+5) ≤ exp (-s)/1000 * (1/2)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ (by norm_num : (0:ℝ)<1000),
      sharpCost_eq]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight 7
    rw [← exp_nat_mul] at he
    norm_num at he
    calc
      _ ≤ exp (-(5/2*5^2)) * exp 56 := by
        linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-(5/2*5^2))).le,
          exp_pos (-(5/2*5^2))]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+5 = j+5+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc]
    let a := (j:ℝ)+5
    have ha : 5 ≤ a := by simp [a]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-(5/2*(a+1)^2)) ≤ exp (-(5/2*a^2))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change sharpCost (a+1) ≤ sharpCost a * _
    rw [sharpCost_eq,sharpCost_eq]
    calc
      _ ≤ 6000000000*(5/4*a)^14 * (exp (-(5/2*a^2))/2900) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^14*exp (-(5/2*a^2)) by positivity]

lemma measured_tail {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+4)| ≤ 1/1000*(1/2)^j := by
  have hm := width_pos n
  have he := exp_pos (-s)
  rw [measured,normalizeAt,abs_mul,abs_of_pos (by positivity : 0 < width n^2/exp (-s))]
  refine (mul_le_mul_of_nonneg_left (sharp_block_estimate hw) (by positivity)).trans ?_
  rw [Nat.cast_add,Nat.cast_ofNat,show (j:ℝ)+4+1 = j+5 by ring]
  calc
    _ = sharpCost (j+5)/exp (-s) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ he]
      linarith only [sharp_tail hw.sr j]

def slopeScale (s : ℝ) := -curvature s / exp (-s)
def observed (s : ℝ) (n h : ℕ) := normalizeAt s (width n)*comparison n h
def adjustment (s : ℝ) (n h : ℕ) := observed s n h - slopeScale s*scaled s n h

lemma measured_sum {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    HasSum (measured (K^2) n h) (adjustment (K^2) n h) := by
  have he := ((block_sum n h hh hn).sub (model_sum hk hm (width n) (h+2))).mul_left
    (normalizeAt (K^2) (width n))
  have hw := width_pos n
  convert! he using 1
  unfold adjustment observed slopeScale scaled normalizeAt
  have hu := shift_formula hk hm n h
  field_simp
  linear_combination -hu

lemma effective_tail {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j| ≤ 1/500 := by
  have he : HasSum (fun j : ℕ => measured (K^2) n h (j+4))
      (adjustment (K^2) n h - ∑ j ∈ range 4, measured (K^2) n h j) := by
    rw [hasSum_nat_add_iff]
    convert! measured_sum hk hm hh hn using 1
    ring
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (1/1000)
  have hl := hasSum_le (fun j => (abs_le.mp (measured_tail hw j)).1) hg.neg he
  have hr := hasSum_le (fun j => (abs_le.mp (measured_tail hw j)).2) he hg
  rw [abs_le]
  constructor <;> linarith

lemma slope_term_bound (hs : 8/3 ≤ s) (hs' : s ≤ 3) (ha : 3 ≤ a) :
    |slopeTerm s a| ≤ 200*(a^10 * exp (-(a^2*s))) := by
  have hu : 1 ≤ a := by linarith
  have h₁ := pow_le_pow_right₀ hu (by decide : 4 ≤ 10)
  have h₂ := pow_le_pow_right₀ hu (by decide : 6 ≤ 10)
  have h₃ := pow_le_pow_right₀ hu (by decide : 8 ≤ 10)
  have hb : |a^4*(-4*(a^2*s)^2 + 20*(a^2*s) -15)| ≤ 200*a^10 := by
    rw [abs_le]
    have hp : 0 ≤ s := by linarith
    constructor <;> linarith only [h₁,h₂,h₃,
      mul_le_mul_of_nonneg_left hs' (show 0 ≤ a^6 by positivity),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hs' 2) (show 0 ≤ a^8 by positivity),
      show 0 ≤ a^8*s^2 by positivity, show 0 ≤ a^6*s by positivity,
      show 0 ≤ a^4 by positivity,show 0 ≤ a^10 by positivity]
  unfold slopeTerm lead1
  rw [mul_left_comm, abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq (by ring)

lemma slope_scale_bound (hs : sLo ≤ s) (hs' : s ≤ sHi) :
    8 ≤ slopeScale s ∧ slopeScale s ≤ 9 := by
  obtain ⟨h₁,h₂,_⟩ := rel_exp hs hs'
  unfold sLo at hs
  unfold sHi at hs'
  have hp := exp_pos (-s)
  obtain ⟨hl,hr⟩ := abs_le.mp (three_tail (s := s) (by linarith) (by norm_num : (0:ℝ) ≤ 200)
    (slopeTerm s) (slope_sum (by linarith)) (fun _ ha => slope_term_bound (by linarith) (by linarith) ha))
  have hu : 9.8 ≤ -4*s^2+20*s-15 ∧ -4*s^2+20*s-15 ≤ 9.9 := by
    constructor <;> nlinarith
  have hv : -4300 ≤ 16*(-4*(2^2*s)^2+20*(2^2*s)-15) ∧
      16*(-4*(2^2*s)^2+20*(2^2*s)-15) ≤ -4100 := by constructor <;> nlinarith
  simp only [slopeTerm,lead1,one_pow,one_mul] at hl hr
  rw [slopeScale, le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · linear_combination hl + mul_le_mul_of_nonneg_right hu.1 hp.le +
      mul_le_mul_of_nonneg_right hv.1 (exp_pos (-(2^2*s))).le + 4300*h₂ +
      (9.8-0.02-4300/3102.3325-8)*hp.le
  · linear_combination hr + mul_le_mul_of_nonneg_right hu.2 hp.le +
      mul_le_mul_of_nonneg_right hv.2 (exp_pos (-(2^2*s))).le + 4100*h₁ +
      (9-9.9-0.02+4100/3102.3328)*hp.le

lemma fit_bounds {b : Box} {v : ℝ} {l u p : ℤ} (h : Fits b v) (hp : 0 < p)
    (hl : l*S ≤ p*b.lo) (hu : p*b.hi ≤ u*S) :
    l ≤ (p:ℝ)*v ∧ (p:ℝ)*v ≤ u := by
  have hl' : (l:ℝ)*S ≤ (p:ℝ)*b.lo := by exact_mod_cast hl
  have hu' : (p:ℝ)*b.hi ≤ (u:ℝ)*S := by exact_mod_cast hu
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    rw [mul_assoc]
    exact hl'.trans (mul_le_mul_of_nonneg_left h.1 hp'.le)
  · apply le_of_mul_le_mul_right _ S_pos
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.2 hp'.le).trans hu'

lemma adjustment_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    (|residual (K^2) n h| ≤ 0.001 →
      -1.41 ≤ adjustment (K^2) n h ∧ adjustment (K^2) n h ≤ -0.39) ∧
    (|residual (K^2) n h| ≤ 0.1 → |adjustment (K^2) n h| ≤ 13) ∧
    (|residual (K^2) n h| ≤ 2.7 → |adjustment (K^2) n h| ≤ 401) := by
  have he := abs_le.mp (effective_tail hk hm hh hn hw)
  have hf (t : ℕ) (hv : valid t) (ht : |residual (K^2) n h| ≤ t/10000) :=
    head_fits hw (w_fits hk hm n h t ht) hv
  obtain ⟨h1,h2,h3⟩ := valid_three
  obtain ⟨b1,b2,b3,b4,b5,b6⟩ := bounds_three
  refine ⟨?_,?_,?_⟩
  · intro ha
    have hc := fit_bounds (hf 10 h1 (by norm_num; linarith)) (by decide) b1 b2
    norm_num at hc
    constructor <;> linarith only [he,hc]
  · intro ha
    have hc := fit_bounds (p := 1) (l := -12) (u := 12) (hf 1000 h2 (by norm_num; linarith))
      (by decide) (by rw [one_mul]; exact b3) (by rw [one_mul]; exact b4)
    norm_num at hc
    rw [abs_le]
    constructor <;> linarith only [he,hc]
  · intro ha
    have hc := fit_bounds (p := 1) (l := -400) (u := 400) (hf 27000 h3 (by norm_num; linarith))
      (by decide) (by rw [one_mul]; exact b5) (by rw [one_mul]; exact b6)
    norm_num at hc
    rw [abs_le]
    constructor <;> linarith only [he,hc]

lemma switch_estimates {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hb : SwitchRow (K^2) n h) :
    Sharp (K^2) (width n) (h+2) ∧ |residual (K^2) n h| ≤ 2.7 := by
  have hp := sq_pos_of_pos hk
  have hs := precise_scale hk hm
  have hq := shift_range hk hm
  have he := boundary_above hp (scale_bounds hk hm).2 hq.2 h (by omega)
  have hh' : 103 ≤ (h:ℝ)+2 := by exact_mod_cast (by omega : 103 ≤ h+2)
  have hs' : K^2 ≤ 2.7 := by unfold sHi at hs; linarith
  unfold SwitchRow at hb
  have ha : boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by omega
  have hc : ¬boundary (K^2) (shiftQ (K^2)) h ≤ n-1 := by omega
  rw [boundary_le hp,Nat.cast_succ] at ha
  rw [boundary_le hp, Nat.cast_sub (by omega), Nat.cast_one] at hc
  have hn' : 3800 ≤ width n := by
    unfold width
    nlinarith [pow_le_pow_left₀ (by norm_num) hh' 2]
  refine ⟨⟨boundary_window hk hm (by omega) hb (by linarith),hs.1,hs.2,hn',hh'⟩,?_⟩
  rw [abs_le,residual]
  constructor <;> linarith

lemma sign_arithmetic {m C R V : ℝ} (hm : 3800 ≤ m) (hc : 8 ≤ C) (hc' : C ≤ 9)
    (h₁ : |R| ≤ 0.001 → -1.41 ≤ V - C*(m*R) ∧ V - C*(m*R) ≤ -0.39)
    (h₂ : |R| ≤ 0.1 → |V - C*(m*R)| ≤ 13) (h₃ : |V - C*(m*R)| ≤ 401) :
    (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V) := by
  have hp : 0 < m := by linarith
  by_cases h : |R| ≤ 0.001
  · obtain ⟨hl,hr⟩ := h₁ h
    constructor
    · intro hu
      linarith only [hr,hc',mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ C)]
    · intro hu
      linarith only [hl,hc,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ C)]
  have he (d E : ℝ) (hd : 0 < d) (hd' : d < |R|) (hE : E < 8*3800*d)
      (he : |V - C*(m*R)| ≤ E) (hd'' : 0.04 < 3800*d) :
      (m*R ≤ 0.04 → V < 0) ∧ (0.18 ≤ m*R → 0 < V) := by
    rw [abs_le] at he
    have hx : 3800*d < |m*R| := by
      rw [abs_mul,abs_of_pos hp]
      exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hm hd' hd.le hp
    rw [lt_abs] at hx
    have hl := mul_le_mul_of_nonneg_right hc (show 0 ≤ 3800*d by positivity)
    rcases hx with hu|hu
    · have hg := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ C by linarith)
      constructor <;> intro <;> linarith
    · have hg := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ C by linarith)
      constructor <;> intro <;> linarith
  by_cases hu : |R| ≤ 0.1
  · exact he 0.001 13 (by norm_num) (lt_of_not_ge h) (by norm_num) (h₂ hu) (by norm_num)
  · exact he 0.1 401 (by norm_num) (lt_of_not_ge hu) (by norm_num) h₃ (by norm_num)

lemma observed_sign (s : ℝ) (n h : ℕ) : observed s n h < 0 ↔
    dyckHeightCount n h < dyckHeightCount n (h+1) := by
  have hp : 0 < normalizeAt s (width n) := div_pos (sq_pos_of_pos (width_pos _)) (exp_pos _)
  rw [observed, ← mul_zero (normalizeAt s (width n)), mul_lt_mul_iff_right₀ hp,comparison_sign]

theorem switch_signs {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : SwitchRow (K^2) n h) :
    (scaled (K^2) n h ≤ 0.04 → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (0.18 ≤ scaled (K^2) n h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) := by
  obtain ⟨hw,hr⟩ := switch_estimates hk hm hh hb
  obtain ⟨h₁,h₂,h₃⟩ := adjustment_bounds hk hm (by omega) hn hw
  have hc := slope_scale_bound hw.smin hw.smax
  have he := sign_arithmetic (V := observed (K^2) n h) hw.mmin hc.1 hc.2 h₁ h₂ (h₃ hr)
  exact ⟨fun h => (observed_sign _ _ _).mp (he.1 h),
    fun h => le_of_not_gt (mt (observed_sign _ _ _).mpr (he.2 h).le.not_gt)⟩

theorem all_timely {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 1 ≤ h) :
    let n := boundary (K^2) (shiftQ (K^2)) h
    dyckHeightCount n h < dyckHeightCount n (h+1) := by
  intro n
  have hp := sq_pos_of_pos hk
  have hn : h < n := boundary_above hp (scale_bounds hk hm).2 (shift_range hk hm).2 h hh
  by_cases h' : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix _ hh h')).mpr le_rfl
  apply (switch_signs hk hm (by omega) hn (.inl rfl)).1
  have hl : residual (K^2) n h ≤ 0 := by
    unfold residual
    linarith only [(boundary_le hp n h).mp le_rfl]
  exact (mul_nonpos_of_nonneg_of_nonpos (width_pos n).le hl).trans (by norm_num)

set_option maxRecDepth 10000 in
lemma extra_certificate : valid 54000 ∧ (-1100)*S ≤ (headBox 54000).lo ∧
    (headBox 54000).hi ≤ 1100*S := by decide +kernel

lemma two_before {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    dyckHeightCount n (h+1) ≤ dyckHeightCount n h := by
  have hp := sq_pos_of_pos hk
  have hs := precise_scale hk hm
  have hq := shift_range hk hm
  have hh' : 103 ≤ (h:ℝ)+2 := by exact_mod_cast (by omega : 103 ≤ h+2)
  have hs' : 2.6 ≤ K^2 ∧ K^2 ≤ 2.7 := by
    unfold sLo sHi at hs
    constructor <;> linarith
  have ha := straddle (q := shiftQ (K^2)) hp h (by omega)
  rw [← hb] at ha
  push_cast at ha
  have hn' : 3800 ≤ width n := by
    unfold width
    nlinarith [pow_le_pow_left₀ (by norm_num) hh' 2]
  have hw : Sharp (K^2) (width n) (h+2) := by
    refine ⟨⟨by linarith,by linarith,by linarith,by positivity,?_⟩,hs.1,hs.2,hn',hh'⟩
    rw [abs_le,width]
    constructor <;> linarith
  obtain ⟨hv,hl,hr⟩ := extra_certificate
  have hR : 2.6 ≤ residual (K^2) n h ∧ residual (K^2) n h ≤ 5.4 := by
    unfold residual
    constructor <;> linarith
  have hf := head_fits hw (w_fits hk hm n h 54000 (by rw [abs_le]; norm_num; constructor <;> linarith)) hv
  have hc := fit_bounds (p := 1) (l := -1100) (u := 1100) hf (by decide)
    (by rw [one_mul]; exact hl) (by rw [one_mul]; exact hr)
  norm_num at hc
  have he := abs_le.mp (effective_tail hk hm (by omega) hn hw)
  have hd : -1101 ≤ adjustment (K^2) n h := by linarith only [he,hc]
  have ht : 3800*2.6 ≤ scaled (K^2) n h :=
    mul_le_mul hn' hR.1 (by norm_num) (width_pos _).le
  rw [← not_lt, ← observed_sign (K^2)]
  unfold adjustment at hd
  linarith only [hd,mul_le_mul (slope_scale_bound hs.1 hs.2).1 ht (by norm_num)
    (by linarith [(slope_scale_bound hs.1 hs.2).1])]

theorem column_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n h : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (boundary (K^2) (shiftQ (K^2)) h ≤ n → dyckHeightCount n h < dyckHeightCount n (h+1)) ∧
    (n+1 < boundary (K^2) (shiftQ (K^2)) h → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) := by
  have he := boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 h hh
  refine ⟨fun ht => higher_later _ n h hh he ht (all_timely hk hm h hh),?_⟩
  intro ht
  by_cases h' : h ≤ 100
  · apply le_of_not_gt
    rw [win_of_check hk hm n h hh hn (verified_prefix h hh h')]
    omega
  let m := boundary (K^2) (shiftQ (K^2)) h - 2
  have hnm : n ≤ m := by unfold m; omega
  have hu := two_before hk hm (by omega : 100 < h) (hn.trans_le hnm) (by unfold m; omega)
  exact le_of_not_gt (mt (higher_later n m h hh hn hnm) hu.not_gt)

theorem unimodal (n i j : ℕ) (h₁ : 1 ≤ i) (h₂ : i < j) (h₃ : j < n)
    (h₄ : dyckHeightCount n (i+1) ≤ dyckHeightCount n i) :
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hi : StrictMono (boundary (K^2) (shiftQ (K^2))) :=
    strictMono_nat_of_lt_succ (boundary_incr (sq_pos_of_pos hk) (scale_bounds hk hm).2
      (shift_range hk hm).2)
  have ht := mt (column_bounds hk hm n i h₁ (by omega)).1 h₄.not_gt
  exact (column_bounds hk hm n j (by omega) h₃).2 (by have := hi h₂; omega)

theorem all_rows {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hp : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n : ℤ) ∧ (modalHeight n : ℤ) ≤ guess (K^2) (n+1) := by
  have hs := sq_pos_of_pos hk
  have hs' := (scale_bounds hk hm).2
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  have hn := column_bounds hk hm n
  obtain ⟨ha,hb,hmax⟩ := mode_spec n hp
  constructor
  · by_contra! he
    have hh := (floor_boundary (q := shiftQ (K^2)) hs n (modalHeight n) (by positivity)).mpr he
    have ht := boundary_above hs hs' hq.2 _ ha
    exact (hn _ ha (ht.trans_le hh)).1 hh |>.not_ge (hmax _ (by omega) (by omega))
  · by_cases hN : 2 ≤ modalHeight n
    · have ht := mode_strict n (modalHeight n-1) hp (by omega) (by omega)
      have he := (hn (modalHeight n-1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel ha] at he
      have hu := (floor_boundary (q := shiftQ (K^2)) hs (n+1) (modalHeight n-1)
        (by positivity)).mp (le_of_not_gt (mt he ht.not_ge))
      unfold guess
      omega
    · have hu : (0:ℤ) < guess (K^2) (n+1) := by
        unfold guess
        rw [← Int.natCast_zero,← floor_boundary hs (n+1) 0 (by positivity), boundary_le hs]
        push_cast
        nlinarith [(scale_bounds hk hm).1,show 0 ≤ K^2*n by positivity]
      omega

lemma rational_repeat (hp : 0 < s) (hi : ¬ Irrational s) (n h N : ℕ) :
    ∃ i j : ℕ, N < i ∧ ((j:ℝ)+2)^2-s*i = ((h:ℝ)+2)^2-s*n := by
  obtain ⟨y,hy⟩ := Classical.not_not.mp hi
  have he : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
  have hq : s * (y.den:ℝ) = y.num := by
    rw [← hy, Rat.cast_def, div_mul_cancel₀ _ he.ne']
  have hy' : 0 < y.num := by
    have hp' : (0:ℝ) < y.num := by rw [← hq]; positivity
    exact_mod_cast hp'
  let a := y.num.toNat
  have ha : s*(y.den:ℝ) = a := by rw [hq]; exact_mod_cast (Int.toNat_of_nonneg hy'.le).symm
  have hd := y.den_pos
  let T := N+1
  let D := 2*(h+2) + a*T
  have hD : 0 < D := by unfold D; omega
  refine ⟨n+T*(y.den*D), h+a*T, ?_, ?_⟩
  · have hh := Nat.le_mul_of_pos_right T (Nat.mul_pos hd hD)
    unfold T at *
    omega
  · dsimp only [D]
    push_cast
    linear_combination -(T:ℝ)*(2*(h+2)+a*T)*ha

lemma exact_residual {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n h : ℕ) (hn : 1 ≤ n) (hh : h < modalHeight n) :
    residual (K^2) n h ≤ 0 := by
  have hr := forced_r hk hm hf
  subst r
  have hc (n h : ℕ) (hn : 1 ≤ n) :
      h < modalHeight n ↔ ((h:ℝ)+2)^2-K^2*n ≤ q := by
    rw [formula_cross hf hn (by linarith [Nat.cast_nonneg (α := ℝ) h])]
    constructor <;> intro <;> linarith
  have hh' := (hc n h hn).mp hh
  by_cases hi : Irrational (K^2)
  · unfold residual
    linarith only [forced_q hk hm hi hf,hh']
  · by_contra! ht
    obtain ⟨N,hN⟩ := eventually_atTop.mp (mode_straddles hk hm (half_pos ht))
    obtain ⟨i,j,hi',he⟩ := rational_repeat (sq_pos_of_pos hk) hi n h N
    have hu := (hc i j (by omega)).mpr (he.trans_le hh')
    have hj : (j:ℝ)+1 ≤ modalHeight i := by exact_mod_cast hu
    have hg := pow_le_pow_left₀ (by positivity) (add_le_add_left hj 1) 2
    unfold residual at ht
    have hl := (hN i (by omega)).1
    unfold residual at hl
    linarith only [hg,hl,he,ht]

theorem forced_prediction {K q r : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hf : Formula (K^2) q r) (n : ℕ) (hn : 1 ≤ n) : (modalHeight n:ℤ) = guess (K^2) n := by
  obtain ⟨ha,_,_⟩ := mode_spec n hn
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have he := exact_residual hk hm hf n (modalHeight n-1) hn (by omega)
  unfold residual at he
  have hp := sq_pos_of_pos hk
  have hu := (floor_boundary (q := shiftQ (K^2)) hp n (modalHeight n-1) (by positivity)).mp
    ((boundary_le hp _ _).mpr (by linarith only [he]))
  exact le_antisymm (by unfold guess; omega) (all_rows hk hm n hn).1

/-! ## Unconditional reduction of the conjecture -/

def Law : Prop :=
  ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
    Formula (K^2) q r

theorem law_iff_switches {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ Switches (boundary (K^2) (shiftQ (K^2))) := by
  rw [← floor_criterion (scale_bounds hk hm).1 (scale_bounds hk hm).2
    (shift_range hk hm).1 (shift_range hk hm).2]
  constructor
  · rintro ⟨J,q,r,hj,hj',hf⟩ n hn
    have he := scale_unique.unique (y₁ := J) (y₂ := K) ⟨hj,hj'⟩ ⟨hk,hm⟩
    subst J
    have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    exact ⟨by positivity,forced_prediction hk hm hf n hn⟩
  · intro ht
    exact ⟨K,shiftQ (K^2),-1,hk,hm,by simpa only [Formula,sub_eq_add_neg] using ht⟩

lemma before_boundary {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    h < previous (K^2) h ∧ previous (K^2) h + 1 = boundary (K^2) (shiftQ (K^2)) h := by
  have he := (grid_facts hk hm h (by omega)).1
  exact ⟨he, by unfold previous at *; omega⟩

def lateTest (s : ℝ) (h : ℕ) : Prop :=
  0 ≤ signTest (previous s h) h

lemma late_iff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    lateTest (K^2) h ↔ dyckHeightCount (previous (K^2) h) (h+1) ≤
      dyckHeightCount (previous (K^2) h) h := by
  rw [lateTest, ← not_lt,sign_exact _ _ (by omega) (before_boundary hk hm hh).1,not_lt]

theorem late_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 100 < h) :
    (lateTest (K^2) h → 0.039 ≤ grid (K^2) h) ∧
    (0.18 ≤ grid (K^2) h → lateTest (K^2) h) := by
  obtain ⟨hn,hb⟩ := before_boundary hk hm hh
  obtain ⟨h₁,h₂⟩ := switch_signs hk hm hh hn (.inr hb)
  obtain ⟨_,hr,_,_,hl,hu⟩ := grid_facts hk hm h (by omega)
  rw [late_iff hk hm hh]
  refine ⟨?_,fun hf => h₂ (hf.trans hl)⟩
  intro hw
  have ht := lt_of_not_ge (mt h₁ hw.not_gt)
  have he : 103 ≤ (h:ℝ)+2 := by exact_mod_cast (by omega : 103 ≤ h+2)
  have hg : 103^2*remainder (K^2) h ≤ grid (K^2) h :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he 2) hr.le
  linarith only [ht,hg,hu]

theorem law_iff_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → lateTest (K^2) h := by
  rw [law_iff_switches hk hm]
  constructor
  · intro ht h hh
    rw [late_iff hk hm hh]
    have hb := before_boundary hk hm hh
    apply (ht h (by omega)).2.2
    omega
  · intro ht h hh
    have hp := sq_pos_of_pos hk
    refine ⟨boundary_above hp (scale_bounds hk hm).2 (shift_range hk hm).2 h hh,
      all_timely hk hm h hh, ?_⟩
    intro hn
    by_cases hl : h ≤ 100
    · obtain ⟨he,_,_,hf⟩ := checked_row hk hm hh (verified_prefix h hh hl)
      rwa [he]
    exact (late_iff hk hm (by omega : 100 < h)).mp (ht h (by omega))

theorem effective_reduction {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 100 < h → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h := by
  rw [law_iff_late hk hm]
  constructor
  · exact fun ht h hh _ => ⟨(late_bounds hk hm hh).1 (ht h hh),ht h hh⟩
  · intro ht h hh
    rcases lt_or_ge (grid (K^2) h) 0.18 with h'|h'
    · exact (ht h hh h').2
    · exact (late_bounds hk hm hh).2 h'

theorem of_grid_bound {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 100 < h → 0.18 ≤ grid (K^2) h) : Law := by
  rw [law_iff_late hk hm]
  exact fun h hh => (late_bounds hk hm hh).2 (hg h hh)

/-! ## High-precision enclosures and modular certificates -/

namespace Lattice
open Bounds

def powers (x : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => powers x n * x

lemma powers_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n) := by
  induction n with
  | zero => simpa [powers] using Fits.whole 1
  | succ n ih => rw [powers,pow_succ]; exact ih.mul hx

def seriesBox (x : Box) : ℕ → Box × Box
  | 0 => (whole 0, whole 1)
  | n+1 =>
    let b := seriesBox x n
    (b.1+b.2,shrink (b.2*x) (n+1))

lemma series_ok {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial) := by
  induction n with
  | zero =>
    constructor
    · simpa [seriesBox] using Fits.whole 0
    · simpa [seriesBox] using Fits.whole 1
  | succ n ih =>
    rw [seriesBox,sum_range_succ]
    refine ⟨ih.1.add ih.2,?_⟩
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1:ℕ):ℝ),← div_div,
      ← div_mul_eq_mul_div]
    exact (ih.2.mul hx).div (n+1) (by omega)

def evBox (b : Box) := powers ((seriesBox (shrink (-b) 4) 280).1 + ⟨-1,1⟩) 4

lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 280, v^k/k.factorial) := by
  have he := Real.exp_bound hv (by decide : 0 < 280)
  have h : 281*S ≤ ((Nat.factorial 280:ℤ)*280) := by decide +kernel
  have hh : (281:ℝ)*S ≤ (Nat.factorial 280:ℝ)*280 := by exact_mod_cast h
  have hi : |exp v - ∑ k ∈ range 280, v^k/k.factorial| * S ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right he S_pos.le) ?_
    have h1 := pow_le_one₀ (abs_nonneg v) hv (n := 280)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) S_pos.le) ?_
    rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  rw [← abs_of_pos S_pos,← abs_mul,abs_le] at hi
  simpa [Fits] using hi

lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s)) := by
  have hv : |-s/4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ht := (series_ok (hb.neg.div 4 (by decide)) 280).1
  rw [Nat.cast_ofNat] at ht
  have he := powers_ok (ht.add (series_accuracy hv)) 4
  rwa [add_sub_cancel, ← exp_nat_mul,Nat.cast_ofNat,show 4*(-s/4) = -s by ring] at he
def a0 : ℕ := 2679969859528661318968482068934634562079521416020698206308865265236834541836041029329383070380982915077932305098550171825487074761662754934844554453986673182983511847151824975652592449024699130409507295832009018103515349479227331882224030174470503860357442077598363755163079357484362934216956266969416618003936178853146240028450312375977485780675111205752155760701437787845839279779550505065039293085871295826256716991187974193346242
def b0 : ℕ := 35934147640689834124489890504675840357748729485387611967898599838661336531813703504629509415059089431063203943830214930180350670090031076459922946664606555136042278676811368479793547385087902805633941832777705347959886266327089588261927560940277154170432567407069966516483595306508484330429728323954376538904948805085652624247545364551140793442893655488354096502095620087835497172323016561607745895838676484560025014708471331

def baseB (x : Box) (a : ℕ) :=
  let z := powers (whole a) 2 * x
  powers (whole a) 2 * (whole 4*powers z 2-whole 12*z+whole 3) *
    powers (evBox x) (a^2)

def testB (x y : Box) (a : ℕ) :=
  let A := powers (whole a)
  let u := shrink (whole 5*x) 2 - y
  (shrink (whole 7) 2*A 2 +
    (-whole 15*u+x+shrink (whole 5) 2)*A 4 +
    (whole 20*x*u-(shrink (whole 19*powers x 2) 2+whole 15*x))*A 6 +
    (-whole 4*powers x 2*u-(shrink (whole 2*powers x 3) 3-whole 10*powers x 2))*A 8 +
    shrink (whole 2*powers x 4-whole 4*powers x 3) 3*A 10) *
    powers (evBox x) (a^2)

lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s))) := by
  have he := powers_ok (ev_ok hb hs hs') (a^2)
  rwa [← exp_nat_mul,Nat.cast_pow,mul_neg] at he

lemma baseB_ok {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a) := by
  have ha := powers_ok (Fits.whole a) 2
  have hz := ha.mul hx
  have hp := (((Fits.whole 4).mul (powers_ok hz 2)).sub ((Fits.whole 12).mul hz)).add
    (Fits.whole 3)
  have ht := (ha.mul hp).mul (ev_power hx hs hs' a)
  rw [baseTerm,leading,mul_comm (exp _),← mul_assoc]
  simpa only [Nat.cast_ofNat,pol,baseB] using ht

lemma testB_ok {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a) := by
  have ha := powers_ok (Fits.whole a)
  have hz := powers_ok hx
  have hu := (((Fits.whole 5).mul hx).div 2 (by decide)).sub hy
  have h1 := ((Fits.whole 7).div 2 (by decide)).mul (ha 2)
  have h2 := (((((Fits.whole 15).neg.mul hu).add hx).add
    ((Fits.whole 5).div 2 (by decide)))).mul (ha 4)
  have h3 := ((((Fits.whole 20).mul hx).mul hu).sub
    ((((Fits.whole 19).mul (hz 2)).div 2 (by decide)).add ((Fits.whole 15).mul hx))).mul (ha 6)
  have h4 := ((((Fits.whole 4).neg.mul (hz 2)).mul hu).sub
    ((((Fits.whole 2).mul (hz 3)).div 3 (by decide)).sub
      ((Fits.whole 10).mul (hz 2)))).mul (ha 8)
  have h5 := ((((Fits.whole 2).mul (hz 4)).sub
    ((Fits.whole 4).mul (hz 3))).div 3 (by decide)).mul (ha 10)
  have ht := ((((h1.add h2).add h3).add h4).add h5).mul (ev_power hx hs hs' a)
  rw [test_eq]
  simpa only [Nat.cast_ofNat,polyTest,testB] using ht

def firstBoxes (f : ℕ → Box) : ℕ → Box
  | 0 => whole 0
  | n+1 => firstBoxes f n + f (n+1)

lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1)) := by
  induction n with
  | zero => simpa [firstBoxes] using Fits.whole 0
  | succ n ih =>
    rw [firstBoxes,sum_range_succ]
    exact ih.add (by simpa only [Nat.cast_succ] using hf (n+1))

def leftS : Box := ⟨(a0-1:ℤ)*10^28,(a0-1:ℤ)*10^28⟩
def rightS : Box := ⟨(a0+2:ℤ)*10^28,(a0+2:ℤ)*10^28⟩
def betweenS : Box := ⟨leftS.lo,rightS.hi⟩
def leftQ : Box := ⟨(b0-1:ℤ)*10^36,(b0-1:ℤ)*10^36⟩
def rightQ : Box := ⟨(b0+2:ℤ)*10^36,(b0+2:ℤ)*10^36⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
lemma sign_cert :
    (firstBoxes (baseB leftS) 20).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 20).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 20).lo ∧
    (firstBoxes (testB betweenS rightQ) 20).hi < -(10^15) := by decide +kernel

lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+21)^10*exp (-(((j:ℝ)+21)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ S_pos]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight 147
    rw [← exp_nat_mul] at he
    norm_num at he
    have ht : 1000*21^10*(S:ℝ) ≤ exp (21^2*s) := by
      refine le_trans ?_ (le_trans he (exp_le_exp.mpr (by linarith)))
      norm_num [S]
    rw [exp_neg]
    have hp := exp_pos (21^2*s)
    field_simp
    linarith only [ht]
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+21 = j+21+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc (1/(S:ℝ))]
    let a := (j:ℝ)+21
    have ha : 21 ≤ a := by simp [a]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-((a+1)^2*s)) ≤ exp (-(a^2*s))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change 1000*((a+1)^10 * _) ≤ 1000*(a^10 * _) * _
    calc
      _ ≤ 1000*((5/4*a)^10 * (exp (-(a^2*s))/2900)) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^10*exp (-(a^2*s)) by positivity]

lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 20 + ⟨-2,2⟩) v := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+21)) (v-∑ j ∈ range 20, f ((j:ℝ)+1)) := by
    have he : HasSum (fun j : ℕ => f (((j+20 : ℕ):ℝ)+1)) (v-∑ j ∈ range 20, f ((j:ℝ)+1)) := by
      rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1))]
      convert! hf using 1
      ring
    apply he.congr_fun
    intro j
    push_cast
    congr 1
    ring
  have hgeo := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (1/(S:ℝ))
  have hx (j : ℕ) : |f ((j:ℝ)+21)| ≤ 1/(S:ℝ)*(1/2)^j :=
    (hb _ (by simp)).trans (far_terms hs j)
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hgeo.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hgeo
  have hh : Fits ⟨-2,2⟩ (v-∑ j ∈ range 20, f ((j:ℝ)+1)) := by
    norm_num [Fits]
    constructor
    · rw [← div_le_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hl ⊢
      linarith only [hl]
    · rw [← le_div_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hr ⊢
      linarith only [hr]
  simpa only [add_sub_cancel] using (first_ok hg 20).add hh

lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 20 + ⟨-2,2⟩) (-deriv heightDensity (√s)) := by
  have hp : 0 < s := by linarith
  have hh := base_general (sqrt_pos_of_pos hp)
  rw [sq_sqrt hp.le] at hh
  refine far_fit hs (baseTerm s) _ hh ?_ (baseB_ok hx (by linarith) (by linarith))
  intro a ha
  have ha' : 1 ≤ a := by linarith
  have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
  have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
  have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
  rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
    ← mul_assoc 1000]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ : a^2*s ≤ 3*a^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 0 ≤ a^2*s := by positivity
  rw [pol, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
    mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*s)), pow_nonneg (show 0 ≤ a by linarith) 4]

lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) 20 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q)) := by
  have hp : 0 < s := by linarith
  have hc := (curvature_neg (show 2 ≤ s by linarith) (by linarith)).ne
  have hh : HasSum (fun j : ℕ => correctionTest s q ((j:ℝ)+1)) ((-curvature s)*(shiftQ s-q)) := by
    rw [show -curvature s*(shiftQ s-q) = (5*s/2-q)*(-curvature s) - bias s by
      unfold shiftQ; field_simp; ring]
    exact ((slope_sum hp).mul_left (5*s/2-q)).sub (bias_sum hp)
  refine far_fit hs _ _ hh ?_ (testB_ok hx hy (by linarith) (by linarith))
  intro a ha
  rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
  exact mul_le_mul_of_nonneg_right (poly_bound hs hs' hq hq' (by linarith : 3 ≤ a)) (exp_pos _).le

lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0 := by
  have hh : (x.hi:ℝ) < -(10^15) := by exact_mod_cast hu
  have he : s*S ≤ ((x.hi+2:ℤ):ℝ) := h.2
  push_cast at he
  exact neg_of_mul_neg_left (by linarith : s*S < 0) S_pos.le

lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s := by
  have hh : (10:ℝ)^15 < x.lo := by exact_mod_cast hu
  have he : ((x.lo + -2:ℤ):ℝ) ≤ s*S := h.1
  push_cast at he
  exact pos_of_mul_pos_left (by linarith : 0 < s*S) S_pos.le

def val (z : ℤ) : ℝ := z / (S:ℝ)

lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo) := by
  rw [Fits,val,div_mul_cancel₀ _ S_pos.ne',hb]
  exact ⟨le_rfl,le_rfl⟩

lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4 := by
  have hl : 8*(S:ℝ) ≤ 3*(z:ℝ) := by exact_mod_cast h.1
  have hu : 4*(z:ℝ) ≤ 11*(S:ℝ) := by exact_mod_cast h.2
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  constructor <;> linarith

lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4 := by
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  exact_mod_cast h

theorem fine_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2)) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sign_cert
  have hd := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  have hl := val_s (z := leftS.lo) (by decide +kernel)
  have hr := val_s (z := rightS.lo) (by decide +kernel)
  have ha : √(val leftS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hb : √(val rightS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hs : Fits betweenS (K^2) := by
    change (leftS.lo:ℝ) ≤ K^2*S ∧ K^2*S ≤ (rightS.lo:ℝ)
    rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
    change val leftS.lo ≤ K^2 ∧ K^2 ≤ val rightS.lo
    constructor
    · rw [← show √(val leftS.lo) ≤ K ↔ val leftS.lo ≤ K^2 by
        rw [sqrt_le_iff,and_iff_right hk.le]]
      by_contra! h
      have he := slope_strict (scale_range hk hm) ha h
      rw [hd] at he
      linarith only [neg_of_cert (base_eval (val_ok leftS rfl) hl.1 hl.2) h₁,he]
    · rw [← le_sqrt hk.le (by linarith : 0 ≤ val rightS.lo)]
      by_contra! h
      have he := slope_strict hb (scale_range hk hm) h
      rw [hd] at he
      linarith only [pos_of_cert (base_eval (val_ok rightS rfl) hr.1 hr.2) h₂,he]
  refine ⟨hs,?_⟩
  have hq := val_q (z := leftQ.lo) (by decide +kernel)
  have hq' := val_q (z := rightQ.lo) (by decide +kernel)
  obtain ⟨hs₁,hs₂⟩ := scale_refined hk hm
  have hp := neg_pos.mpr (scale_curv hk hm)
  change (leftQ.lo:ℝ) ≤ shiftQ (K^2)*S ∧ shiftQ (K^2)*S ≤ (rightQ.lo:ℝ)
  rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
  change val leftQ.lo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ val rightQ.lo
  constructor
  · have hl' := pos_of_cert (test_eval hs (val_ok leftQ rfl) hs₁ hs₂ hq.1 hq.2) h₃
    exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right hl' hp.le))
  · have hr' := neg_of_cert (test_eval hs (val_ok rightQ rfl) hs₁ hs₂ hq'.1 hq'.2) h₄
    exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right hr' hp.le))

end Lattice

namespace Lattice
open Bounds

/-! ## Continued fraction parameters for the finite sieve -/

structure Step where
  u : ℕ
  v : ℕ
  prevNum : ℕ
  prevDen : ℕ
  num : ℕ
  den : ℕ
  sign : ℤ

def Step.next (c : Step) : Step :=
  let k := c.u / c.v
  ⟨c.v,c.u%c.v,c.num,c.den,c.prevNum+k*c.num,c.prevDen+k*c.den,-c.sign⟩

def initial : Step := ⟨S.toNat,leftS.lo.toNat,0,1,1,0,1⟩

def Step.inv (c : Step) := c.sign*c.prevDen
def Step.last (c : Step) := (c.den-1).sqrt

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*leftS.lo-M*S) 0 * (B:ℤ)^2

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*rightS.hi-M*S) 0 * (B:ℤ)^2

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  decide (k < A^2 ∨ B^2 < k ∨ k.sqrt^2 ≠ k)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)^2
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B^2 < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if c.last < A then scan c.next A j
    else if band A c.last c.num c.den c.inv then scan c.next (c.last+1) j
    else A

def limit := scan initial 103 385

lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [clearRun,Bool.and_eq_true] at ht
    rcases lt_or_eq_of_le (show u ≤ d+j by omega) with h|rfl
    · exact ih ht.1 h
    · exact ht.2

lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L) (hr : L ≤ B) (hM : B^2 < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False := by
  have hp : v*p ≡ 1 [ZMOD (M:ℤ)] := hv
  have ht : (p:ℤ)*(L:ℤ)^2-M*n ≡ (p:ℤ)*(L:ℤ)^2 [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_sub_cancel]
    exact dvd_mul_right _ _
  have heq : v*(p*(L:ℤ)^2-M*n) ≡ (L:ℤ)^2 [ZMOD (M:ℤ)] := by
    apply (ht.mul_left v).trans
    rw [← mul_assoc]
    simpa using hp.mul_right ((L:ℤ)^2)
  have hb := Nat.pow_le_pow_left hr 2
  have hlt : (L:ℤ)^2 < M := by exact_mod_cast hb.trans_lt hM
  have hval : (v*(p*(L:ℤ)^2-M*n)%M).toNat = L^2 := by
    rw [heq, Int.emod_eq_of_lt (by positivity) hlt,← Int.natCast_pow,Int.toNat_natCast]
  unfold clearAt at he
  simp only [hval,decide_eq_true_eq] at he
  rcases he with h|h|h
  · exact h.not_ge (Nat.pow_le_pow_left hl 2)
  · exact h.not_ge hb
  · exact h (by rw [pow_two L, Nat.sqrt_eq, pow_two])

def Threat (s q : ℝ) (L : ℕ) : Prop :=
  ∃ n : ℕ, n ≤ L^2 ∧ 0 < (L:ℝ)^2-s*n-q ∧ 2*(L:ℝ)^2*((L:ℝ)^2-s*n-q) ≤ 1

lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False := by
  let D := 2*(A:ℤ)^2
  let l := -((-lower p M B)/S)
  let m := ((D*upper p M B+p*S)/(D*S)+1-l).toNat
  let d := (p:ℤ)*L^2-M*n
  have hp : (0:ℤ) < S := by exact_mod_cast S_pos
  have hd : 0 < D := by dsimp [D]; positivity
  change (decide (B^2 < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lower p M B ∧
    D*upper p M B+p*S < (l+m)*D*S) && clearRun A B M v l m) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hM,hv,ha,hb⟩,hc⟩ := ht
  have hd1 : l ≤ d := by
    have hu : l-1 < d := lt_of_mul_lt_mul_right (ha.trans_le h₁) hp.le
    exact Int.sub_one_lt_iff.mp hu
  have hd2 : d < l+m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd hp).le
    rw [← mul_assoc (l+m:ℤ),show d*(D*S) = D*(d*S) by ring]
    exact lt_of_le_of_lt h₂ hb
  exact excluded hl hr hM hv (clearRun_spec hc d hd1 hd2)

lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N := by
  constructor
  · exact (mul_le_mul_of_nonpos_left hn (min_le_right a 0)).trans
      (mul_le_mul_of_nonneg_right ((min_le_left a 0).trans ha) hy)
  · exact (mul_le_mul_of_nonneg_right (hb.trans (le_max_left b 0)) hy).trans
      (mul_le_mul_of_nonneg_left hn (le_max_right b 0))

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast hn.trans (Nat.pow_le_pow_left hr 2)
  have ha : (A:ℝ)^2 ≤ (L:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₁ := mul_interval
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 hp) (le_refl ((M:ℝ)*S)))
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.2 hp) (le_refl ((M:ℝ)*S)))
    (Nat.cast_nonneg (α := ℝ) n) hn'
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hq.1 hp) h₁.1
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left hq.2 hp) h₁.2
  have h₄ : 2*(A:ℝ)^2*((L:ℝ)^2-s*n-q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr0.le) hr1
  dsimp only [betweenS] at h₂ h₃
  have hS := S_pos
  apply band_impossible (n := n) hA hl hr ht
  · rw [← Int.cast_le (R := ℝ),lower]
    push_cast
    linear_combination h₂ + (p:ℝ)*(S:ℝ)*hr0.le
  · rw [← Int.cast_le (R := ℝ),upper]
    push_cast
    linear_combination 2*(A:ℝ)^2*h₃ + (p:ℝ)*(S:ℝ)*h₄

lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L := by
  induction fuel generalizing c A with
  | zero => rw [scan] at hr; exact (hr.not_ge hl).elim
  | succ j ih =>
    rw [scan] at hr
    split at hr
    · exact ih c.next A hA hl hr
    · split at hr
      · rename_i ht
        rcases le_or_gt L c.last with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim

lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2) := by
  obtain ⟨_,hp,_,he,_⟩ := grid_facts hk hm h (by omega)
  have hs := (precise_scale hk hm).2
  unfold sHi at hs
  have hx : 0 < residual (K^2) (previous (K^2) h) h := by rw [he]; positivity
  refine ⟨previous (K^2) h,?_,?_,?_⟩
  · unfold residual at hx
    have ht : (previous (K^2) h:ℝ) ≤ ((h:ℝ)+2)^2 := by
      nlinarith only [hx,(shift_range hk hm).1,
        mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ)
          (previous (K^2) h)), Nat.cast_nonneg (α := ℝ) (previous (K^2) h)]
    exact_mod_cast ht
  · push_cast
    exact hx
  · push_cast
    change 2*((h:ℝ)+2)^2*residual (K^2) (previous (K^2) h) h ≤ _
    rw [he]
    unfold grid at hg
    linarith only [mul_le_mul_of_nonneg_left hg.le (sq_nonneg K),hs]

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hk hm
  unfold limit at hu
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  exact le_of_not_gt (fun ht => scan_safe hs hq initial 103 385 (h+2)
    (by decide) hl hu (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < limit) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < (limit:ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n := by
  have hp := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  obtain ⟨hl,hr⟩ := all_rows hk hm n hn
  refine le_antisymm ?_ hl
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  let h := modalHeight n - 1
  have he : (h:ℤ) < modalHeight n := by unfold h; omega
  have hf := floor_boundary (q := shiftQ (K^2)) hp n h (by positivity)
  have hg := (floor_boundary (q := shiftQ (K^2)) hp (n+1) h (by positivity)).mpr (he.trans_le hr)
  have hs := ((boundary_le hp _ _).mp hg).trans_lt hu
  have hlim : h+2 < limit := by
    have ht : (h:ℝ)+2 < limit := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hs
    exact_mod_cast ht
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith [(scale_bounds hk hm).1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma covered : 18*10^99 < limit := by decide +kernel

theorem certified_200 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^200) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hk hm n hn ?_⟩
  have hh : (18:ℝ)*10^99 ≤ limit := by exact_mod_cast covered.le
  have hl : (n:ℝ) ≤ 10^200 := by exact_mod_cast hu
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have h1 := pow_le_pow_left₀ (by norm_num) hh 2
  rw [Nat.cast_succ] at he ⊢
  norm_num at h1
  have ht : (3:ℝ)*10^200+7 < (18*10^99)^2 := by norm_num
  have ht' := ht.trans_le (pow_le_pow_left₀ (by norm_num) hh 2)
  linarith only [ht',hl,he,hq.2]

theorem unbounded_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 → grid (K^2) h < 0.18 →
      0.039 ≤ grid (K^2) h ∧ lateTest (K^2) h := by
  rw [effective_reduction hk hm]
  constructor
  · intro ht h hh
    exact ht h (by omega)
  · intro ht h hh hg
    apply ht h _ hg
    by_contra! h'
    exact hg.not_ge (grid_prefix hk hm h hh (h'.trans_lt covered))

end Lattice

/-! ## Narrow bounds for the transition after the finite sieve -/

namespace Threshold
open Bounds _root_.HeightSwitch.Lattice

def tinyX : Box := ⟨0,10^131*10^130⟩
def narrowW :=
  (⟨leftQ.lo,rightQ.hi⟩ : Box) - shrink (whole 5*betweenS) 2 + ⟨0,10^131*10^131⟩

def fineUnit (a r : ℕ) : Box :=
  powers (evBox betweenS) (a^2-1) * (boxes betweenS narrowW tinyX a r).2.2

def sumB (f : ℕ → Box) : ℕ → Box
  | 0 => whole 0
  | j+1 => sumB f j + f j

def total :=
  sumB (fun j => sumB (fun u => fineUnit (j+1) 0 +
    whole 2 * sumB (fun v => fineUnit (j+1) (v+1)) u) (j+1)) 13

def audit (a : ℕ) : ℕ → Bool
  | 0 => true
  | r+1 => audit a r && decide (passes (boxes betweenS narrowW tinyX a r))

def tested : ℕ → Bool
  | 0 => true
  | j+1 => tested j && audit (j+1) (j+1)

def slopeBox :=
  (firstBoxes (testB betweenS (whole 3)) 20 + ⟨-2,2⟩) -
    (firstBoxes (testB betweenS (whole 4)) 20 + ⟨-2,2⟩)

def interceptBox := evBox betweenS * (total + ⟨-(10^140*10^140),10^140*10^140⟩)
def digits : ℤ := 1047129519234539540115830571455582147955719696804403323099413812366157163025080779912072456491186974776064464903390787273188503000348047693441914201273670218378
def edge (i : ℤ) : Box :=
  ⟨(digits+i)*(10^150*10^150),(digits+i)*(10^150*10^150)⟩
def thresholdBox (i : ℤ) := slopeBox*edge i + interceptBox
variable {s : ℝ}

lemma tail13 (hs : s ≤ 3) (j : ℕ) :
    sharpCost (j+14) ≤ exp (-s)/(2*10^180) * (1/2)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ (by norm_num : (0:ℝ)<(2*10^180)),
      sharpCost_eq]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight 60
    rw [← exp_nat_mul] at he
    norm_num at he
    calc
      _ ≤ exp (-(5/2*14^2)) * exp 480 := by
        linarith only [mul_le_mul_of_nonneg_left he (exp_pos (-(5/2*14^2))).le,
          exp_pos (-(5/2*14^2))]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+14 = j+14+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc]
    let a := (j:ℝ)+14
    have ha : 5 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-(5/2*(a+1)^2)) ≤ exp (-(5/2*a^2))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change sharpCost (a+1) ≤ sharpCost a * _
    rw [sharpCost_eq,sharpCost_eq]
    calc
      _ ≤ 6000000000*(5/4*a)^14 * (exp (-(5/2*a^2))/2900) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^14*exp (-(5/2*a^2)) by positivity]

lemma measured13 {n h : ℕ} (hw : Sharp s (width n) (h+2)) (j : ℕ) :
    |measured s n h (j+13)| ≤ 1/(2*10^180)*(1/2)^j := by
  have hm := width_pos n
  have he := exp_pos (-s)
  rw [measured,normalizeAt,abs_mul,abs_of_pos (by positivity : 0 < width n^2/exp (-s))]
  refine (mul_le_mul_of_nonneg_left (sharp_block_estimate hw) (by positivity)).trans ?_
  rw [Nat.cast_add,Nat.cast_ofNat,show (j:ℝ)+13+1 = j+14 by ring]
  calc
    _ = sharpCost (j+14)/exp (-s) := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ he]
      linarith only [tail13 hw.sr j]

lemma effective13 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 1 ≤ h) (hn : h < n) (hw : Sharp (K^2) (width n) (h+2)) :
    |adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j| ≤ 1/10^180 := by
  have he : HasSum (fun j : ℕ => measured (K^2) n h (j+13))
      (adjustment (K^2) n h - ∑ j ∈ range 13, measured (K^2) n h j) := by
    rw [hasSum_nat_add_iff]
    convert! measured_sum hk hm hh hn using 1
    ring
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (1/(2*10^180))
  have hl := hasSum_le (fun j => (abs_le.mp (measured13 hw j)).1) hg.neg he
  have hr := hasSum_le (fun j => (abs_le.mp (measured13 hw j)).2) he hg
  rw [abs_le]
  constructor <;> linarith

lemma audit_ok (a b : ℕ) (h : audit a b = true) (r : ℕ) (hr : r < b) :
    passes (boxes betweenS narrowW tinyX a r) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [audit,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases lt_or_eq_of_le (show r ≤ b by omega) with h'|rfl
    · exact ih h.1 h'
    · exact h.2

lemma tested_ok (n : ℕ) (h : tested n = true) (j r : ℕ) (hj : j < n) (hr : r ≤ j) :
    passes (boxes betweenS narrowW tinyX (j+1) r) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tested,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (show j ≤ n by omega) with h'|rfl
    · exact ih h.1 h'
    · exact audit_ok _ _ h.2 r (by omega)

lemma sumB_ok {f : ℕ → Box} {g : ℕ → ℝ} (n : ℕ)
    (h : ∀ j, j < n → Fits (f j) (g j)) : Fits (sumB f n) (∑ j ∈ range n, g j) := by
  induction n with
  | zero => simpa [sumB] using Fits.whole 0
  | succ n ih =>
    rw [sumB,sum_range_succ]
    exact (ih fun j hj => h j (by omega)).add (h n (by omega))

lemma fine_power (hs : Fits betweenS s) (hl : 2 ≤ s) (hu : s ≤ 3)
    {a : ℕ} (ha : 1 ≤ a) :
    Fits (powers (evBox betweenS) (a^2-1)) (exp (-((a:ℝ)^2*s))/exp (-s)) := by
  have he := powers_ok (ev_ok hs hl hu) (a^2-1)
  rw [← exp_nat_mul,Nat.cast_sub (one_le_pow₀ ha),Nat.cast_pow,Nat.cast_one] at he
  rw [← exp_sub,show -((a:ℝ)^2*s) - -s = ((a:ℝ)^2-1)* -s by ring]
  exact he

lemma precise_piece {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true)
    (j r : ℕ) (hj : j < 13) (hr : r ≤ j) :
    Fits (fineUnit (j+1) r) (piece s n h j r) := by
  unfold piece
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp]
  have he : 36*(3*((j+1:ℕ):ℝ)^2) ≤ width n := by
    have hj' : ((j+1:ℕ):ℝ) ≤ 13 := by exact_mod_cast (show j+1 ≤ 13 by omega)
    have hm' : 20000 ≤ width n := le_trans (by norm_num) hm
    nlinarith [Nat.cast_nonneg (α := ℝ) (j+1)]
  apply paired_box hw hs hb hx (fine_power hs hw.sl hw.sr (by omega : 1 ≤ j+1))
    (tested_ok 13 hv j r hj hr) he (by omega)
  · push_cast; ring
  · have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

lemma double_eq (f : ℕ → ℝ) (n : ℕ) :
    (∑ u ∈ range n, ∑ v ∈ range n, f (u-v+(v-u))) =
    ∑ u ∈ range n, (f 0 + 2*∑ v ∈ range u, f (v+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun u => f 0 + 2*∑ v ∈ range u, f (v+1))]
    simp only [sum_range_succ, sum_add_distrib, ih, Nat.sub_self, zero_add]
    have h1 : (∑ u ∈ range n, f (u-n+(n-u))) = ∑ v ∈ range n, f (v+1) := by
      rw [← sum_range_reflect (fun v => f (v+1))]
      exact sum_congr rfl (fun u hu => congrArg f (by rw [mem_range] at hu; omega))
    have h2 : (∑ v ∈ range n, f (n-v+(v-n))) = ∑ v ∈ range n, f (v+1) := by
      rw [← sum_range_reflect (fun v => f (v+1))]
      exact sum_congr rfl (fun v hv => congrArg f (by rw [mem_range] at hv; omega))
    rw [h1,h2]
    ring

lemma total_fit {s : ℝ} {n h : ℕ} (hw : Sharp s (width n) (h+2))
    (hs : Fits betweenS s) (hb : Fits narrowW (((h:ℝ)+2)^2-s*width n))
    (hx : Fits tinyX (width n)⁻¹) (hm : 10^199 ≤ width n) (hv : tested 13 = true) :
    Fits total (∑ j ∈ range 13, measured s n h j) := by
  unfold total
  apply sumB_ok
  intro j hj
  rw [measured_eq, double_eq]
  apply sumB_ok
  intro u hu
  apply Fits.add (precise_piece hw hs hb hx hm hv j 0 hj (by omega))
  apply Fits.mul (show Fits (whole 2) 2 by simpa using Fits.whole 2)
  apply sumB_ok
  intro v hv'
  exact precise_piece hw hs hb hx hm hv j _ hj (by omega)

lemma slope_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits slopeBox (-curvature (K^2)) := by
  obtain ⟨hl,hu⟩ := scale_refined hk hm
  have ht := (fine_bounds hk hm).1
  have he := test_eval ht (Fits.whole 3) hl hu (by norm_num) (by norm_num)
  have hf := test_eval ht (Fits.whole 4) hl hu (by norm_num) (by norm_num)
  convert! he.sub hf using 1
  push_cast
  ring

lemma close_input {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) :
    let n := previous (K^2) h
    10^199 ≤ width n ∧ Fits tinyX (width n)⁻¹ ∧
    Fits narrowW (((h:ℝ)+2)^2-K^2*width n) ∧ scaled (K^2) n h ≤ grid (K^2) h + 1/10^190 := by
  intro n
  have hh' : 18*10^99 ≤ (h:ℝ)+2 := by exact_mod_cast hh.le
  have hl : (10:ℝ)^200 ≤ ((h:ℝ)+2)^2 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hh' 2)
  have hb := before_boundary hk hm (by omega : 100 < h)
  have hw := (switch_estimates (n := previous (K^2) h) hk hm (by omega : 100 < h) (.inr hb.2)).1
  obtain ⟨_,hr,_,he,_,hu⟩ := grid_facts hk hm h (by omega)
  have hn : 10^199 ≤ width n := by
    have hy : ((h:ℝ)+2)^2 ≤ 4*width n := hw.toWindow.square.2.1
    norm_num at hl ⊢
    linarith only [hy,hl]
  have ht : remainder (K^2) h ≤ 1/10^200 := by
    have hj := mul_le_mul_of_nonneg_right hl hr.le
    unfold grid at hg
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hj,hg]
  have hp := width_pos n
  refine ⟨hn,?_,?_,?_⟩
  · have hc : (width n)⁻¹ ≤ 1/10^199 := by rw [inv_eq_one_div]; gcongr
    norm_num [Fits,tinyX,S]
    constructor
    · positivity
    · linarith only [hc]
  · obtain ⟨hs,hq⟩ := fine_bounds hk hm
    have hf := hq.sub (((Fits.whole 5).mul hs).div 2 (by decide))
    simp only [Nat.cast_ofNat] at hf
    have hR : 0 ≤ residual (K^2) n h ∧ residual (K^2) n h ≤ 1/10^198 := by
      change residual (K^2) n h = _ at he
      rw [he]
      refine ⟨by positivity,?_⟩
      have hj := mul_le_mul (scale_bounds hk hm).2 ht hr.le (by norm_num)
      linarith only [hj]
    have hbox : Fits ⟨0,10^131*10^131⟩ (residual (K^2) n h) := by
      norm_num [Fits,S]
      constructor <;> linarith only [hR]
    convert! hf.add hbox using 1
    unfold residual width
    ring
  · change scaled (K^2) n h ≤ _ at hu
    linarith only [hu,ht]

def cutoff (i : ℤ) : ℝ := ((digits:ℝ)+i)/10^160

lemma cutoff_fit (i : ℤ) : Fits (edge i) (cutoff i) := by
  simp only [Fits,edge,cutoff,S,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Int.cast_mul]
  constructor <;> apply le_of_eq <;> ring

lemma threshold_fit {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18)
    (hv : tested 13 = true) (i : ℤ) :
    let n := previous (K^2) h
    Fits (thresholdBox i) ((-curvature (K^2))*cutoff i + exp (-(K^2))*adjustment (K^2) n h) := by
  intro n
  have hb := before_boundary hk hm (by omega : 100 < h)
  have hw := (switch_estimates (n := previous (K^2) h) hk hm (by omega : 100 < h) (.inr hb.2)).1
  obtain ⟨hn,hx,hm',_⟩ := close_input hk hm hh hg
  have hs := (fine_bounds hk hm).1
  have ht := total_fit hw hs hm' hx hn hv
  have he := abs_le.mp (effective13 hk hm (by omega) hb.1 hw)
  let y := ∑ j ∈ range 13, measured (K^2) n h j
  have hj : Fits ⟨-(10^140*10^140),10^140*10^140⟩ (adjustment (K^2) n h - y) := by
    change -(1/10^180) ≤ adjustment (K^2) n h - y ∧ adjustment (K^2) n h - y ≤ 1/10^180 at he
    norm_num [Fits,S]
    constructor <;> linarith only [he]
  apply Fits.add ((slope_fit hk hm).mul (cutoff_fit i))
  apply Fits.mul (ev_ok hs hw.sl hw.sr)
  simpa only [y,n, add_sub_cancel] using ht.add hj

def Certificate : Prop :=
  tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo

lemma sign_cut {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.18) (hc : Certificate) :
    let n := previous (K^2) h
    (scaled (K^2) n h ≤ cutoff (-1) → observed (K^2) n h < 0) ∧
    (cutoff 2 ≤ scaled (K^2) n h → 0 < observed (K^2) n h) := by
  intro n
  have he := exp_pos (-(K^2))
  have hs := neg_pos.mpr (scale_curv hk hm)
  have hx (i : ℤ) :
      Fits (thresholdBox i)
        (exp (-(K^2))*observed (K^2) n h + -curvature (K^2)*(cutoff i-scaled (K^2) n h)) := by
    convert! threshold_fit hk hm hh hg hc.1 i using 1
    unfold adjustment slopeScale
    dsimp only [n]
    field_simp
    ring
  constructor
  · intro hl
    have hu : ((thresholdBox (-1)).hi:ℝ) < 0 := by exact_mod_cast hc.2.1
    have hn := neg_of_mul_neg_left (((hx (-1)).2.trans_lt hu)) S_pos.le
    apply neg_of_mul_neg_right _ he.le
    linarith only [hn,mul_nonneg hs.le (sub_nonneg.mpr hl)]
  · intro hl
    have hu : (0:ℝ) < (thresholdBox 2).lo := by exact_mod_cast hc.2.2
    have hn := pos_of_mul_pos_left (hu.trans_le (hx 2).1) S_pos.le
    apply pos_of_mul_pos_right _ he.le
    linarith only [hn,mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hl)]

lemma edge_bounds :
    cutoff 2 < 0.18 ∧ cutoff (-2) + 1/10^190 ≤ cutoff (-1) ∧
    0.10471295192345 < cutoff (-2) ∧ cutoff 2 < 0.10471295192346 := by
  norm_num [cutoff,digits]

lemma sharp_late {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hc : Certificate) :
    (lateTest (K^2) h → cutoff (-2) < grid (K^2) h) ∧
    (cutoff 2 ≤ grid (K^2) h → lateTest (K^2) h) := by
  have hl : 100 < h := by omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := edge_bounds
  by_cases hg : grid (K^2) h < 0.18
  · have he := sign_cut hk hm hh hg hc
    have hz := (close_input hk hm hh hg).2.2.2
    have ht := (grid_facts hk hm h (by omega)).2.2.2.2.1
    rw [late_iff hk hm hl,← not_lt, ← observed_sign (K^2)]
    exact ⟨fun h => lt_of_not_ge fun h' => h (he.1 (by linarith only [hz,h',h₂])),
      fun h => (he.2 (h.trans ht)).le.not_gt⟩
  · have hle := le_of_not_gt hg
    exact ⟨fun _ => by unfold cutoff at *; push_cast at *; linarith, fun _ => (late_bounds hk hm hl).2 hle⟩

lemma with_cutoff {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Certificate) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  constructor
  · intro law h hh
    have he := (law_iff_late hk hm).mp law h (by omega)
    exact ⟨(sharp_late hk hm hh hc).1 he,fun _ => he⟩
  · intro ht
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt (h+2) (18*10^99) with hu|hu
    · exact (late_bounds hk hm hh).2 (grid_prefix hk hm h hh (hu.trans_lt covered))
    rcases lt_or_ge (grid (K^2) h) (cutoff 2) with h'|h'
    · exact (ht h hu).2 h'
    · exact (sharp_late hk hm hu hc).2 h'

lemma width_cutoff : cutoff 2 - cutoff (-2) = 4/10^160 := by
  unfold cutoff
  push_cast
  ring
set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
lemma tight_cert :
    tested 13 = true ∧ (thresholdBox (-1)).hi < 0 ∧ 0 < (thresholdBox 2).lo := by decide +kernel

theorem exact_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) :=
  with_cutoff hk hm tight_cert

theorem sufficient_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hg : ∀ h : ℕ, 18*10^99 < h+2 → cutoff 2 ≤ grid (K^2) h) : Law := by
  apply (exact_test hk hm).mpr
  intro h hh
  have ht : cutoff (-2) < cutoff 2 := by linarith only [width_cutoff]
  exact ⟨ht.trans_le (hg h hh),fun h' => (h'.not_ge (hg h hh)).elim⟩

end Threshold

/-! ## Separation of triples and density estimates for the possible exceptions -/

namespace Isolation
open Bounds _root_.HeightSwitch.Lattice Threshold

def possible (s : ℝ) (h : ℕ) : Prop :=
  18*10^99 < h+2 ∧ grid s h < 0.18

lemma residual_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i h : ℕ} (hl : i ≤ h) (he : possible (K^2) h) :
    0 ≤ residual (K^2) (previous (K^2) h) h ∧
      residual (K^2) (previous (K^2) h) h ≤ 1/((i:ℝ)+2)^2 := by
  rcases he with ⟨hh,hg⟩
  obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm h (by omega)
  rw [hr]
  refine ⟨by positivity,?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hj : ((i:ℝ)+2)^2 ≤ ((h:ℝ)+2)^2 := by gcongr
  have ht := mul_le_mul_of_nonneg_left hj hp.le
  unfold grid at hg
  have h := (scale_bounds hk hm).2
  linarith only [mul_le_mul_of_nonneg_left hg.le (sq_nonneg K),
    mul_le_mul_of_nonneg_left ht (sq_nonneg K),h]

def Separation (s : ℝ) (D : ℕ) (δ : ℝ) : Prop :=
  ∀ u : ℕ, 1 ≤ u → u ≤ D^3 → ∀ v : ℤ, δ ≤ |(u:ℝ)-s*v|

def Sparse (s : ℝ) (N D : ℕ) : Prop :=
  ∀ i j k : ℕ, N ≤ i → i < j → j < k → k-i ≤ D →
    possible s i → possible s j → possible s k → False

lemma triangle {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k D : ℕ} (hij : i < j) (hjk : j < k) (hd : k-i ≤ D)
    (hi : possible (K^2) i) (hj : possible (K^2) j) (hk' : possible (K^2) k) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ D^3 ∧ ∃ v : ℤ,
      |(u:ℝ)-K^2*v| ≤ D*(1/((i:ℝ)+2)^2) := by
  let d := j-i
  let e := k-j
  let n := previous (K^2)
  let R := fun h => residual (K^2) (n h) h
  have hd' : d+e ≤ D := by unfold d e; omega
  have hd₁ : 0 < d := by unfold d; omega
  have he₁ : 0 < e := by unfold e; omega
  refine ⟨d*e*(d+e),by exact Nat.succ_le_of_lt (by positivity),?_,
    (e:ℤ)*n i + (d:ℤ)*n k - ((d:ℤ)+e)*n j,?_⟩
  · rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hd'
  · have hh : (d:ℝ)*(e:ℝ)*(d+e:ℝ) -
        K^2*((e:ℝ)*n i + (d:ℝ)*n k - ((d:ℝ)+e)*n j) =
        e*R i+d*R k-((d:ℝ)+e)*R j := by
      unfold R residual d e
      rw [Nat.cast_sub hij.le, Nat.cast_sub hjk.le]
      ring
    push_cast
    rw [hh]
    let B := 1/((i:ℝ)+2)^2
    have hb : 0 < B := by unfold B; positivity
    have h0 : 0 ≤ R i ∧ R i ≤ B := residual_small hk hm le_rfl hi
    have h1 : 0 ≤ R j ∧ R j ≤ B := residual_small hk hm hij.le hj
    have h2 : 0 ≤ R k ∧ R k ≤ B := residual_small hk hm (hij.trans hjk).le hk'
    have hle : (d:ℝ)+e ≤ D := by exact_mod_cast hd'
    have hu := mul_le_mul_of_nonneg_right hle hb.le
    change |_| ≤ (D:ℝ)*B
    rw [abs_le]
    constructor <;> linarith only [hu,
      mul_le_mul_of_nonneg_left h0.2 (Nat.cast_nonneg (α := ℝ) e),
      mul_le_mul_of_nonneg_left h1.2 (by positivity : (0:ℝ) ≤ d+e),
      mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg (α := ℝ) d),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) e) h0.1,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h2.1,
      mul_nonneg (by positivity : (0:ℝ) ≤ d+e) h1.1]
def P : ℕ := 334524194541648067222984613569340944788400897679019276688010789289960834239396126979859752110268168020454418429218613478543645378125691550393953595646
def Q : ℕ := 124823864474536434848438767446835191467750897181568167577686580156462940304344962417844004276467486785041201811608881652614298608518365671704446022047

set_option maxRecDepth 20000 in
lemma rational_cert : 10^147 < P ∧ Q ≤ 2*10^149 ∧ P.Coprime Q ∧
    -(S:ℤ) ≤ 10^149*((Q:ℤ)*betweenS.lo-P*S) ∧
    10^149*((Q:ℤ)*betweenS.hi-P*S) ≤ S := by decide +kernel

lemma rational_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(Q:ℝ)*K^2-P| ≤ 1/10^149 := by
  have hs := (fine_bounds hk hm).1
  obtain ⟨_,_,_,hl,hr⟩ := rational_cert
  have hl' : -(S:ℝ) ≤ 10^149*((Q:ℝ)*betweenS.lo-P*S) := by exact_mod_cast hl
  have hr' : 10^149*((Q:ℝ)*betweenS.hi-P*S) ≤ S := by exact_mod_cast hr
  rw [abs_le]
  have hq := Nat.cast_nonneg (α := ℝ) Q
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]

lemma separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Separation (K^2) (10^49) (1/10^150) := by
  intro u hu hu' v
  by_contra! he
  have hu0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu1 : (u:ℝ) ≤ 10^147 := by
    exact_mod_cast (show u ≤ 10^147 from hu'.trans_eq (by norm_num))
  have hv : |(v:ℝ)| ≤ 10^147 := by
    have hy := abs_lt.mp he
    have hs := (scale_bounds hk hm).1
    rw [abs_le]
    constructor
    · by_contra! hv'
      nlinarith only [hu0,hy,mul_le_mul_of_nonpos_right hs (show (v:ℝ) ≤ 0 by linarith),hv']
    · by_contra! hv'
      nlinarith only [hu1,hy,mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ v by linarith),hv']
  have hQ : (Q:ℝ) ≤ 2*10^149 := by exact_mod_cast rational_cert.2.1
  have h₁ := mul_le_mul hQ he.le (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (rational_est hk hm) hv (abs_nonneg _) (by norm_num)
  have ht : |(Q:ℝ)*u-P*v| < 1 := by
    rw [show (Q:ℝ)*u-P*v = Q*(u-K^2*v) + (Q*K^2-P)*v by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) Q)]
    linarith only [h₁,h₂]
  have hz : |(Q:ℤ)*u-P*v| < 1 := by exact_mod_cast ht
  have he' : (Q:ℤ)*u = P*v := by rw [abs_lt] at hz; omega
  have hv' : Q*u = P*v.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs he'
  have hd := rational_cert.2.2.1.dvd_of_dvd_mul_left (show P ∣ Q*u from ⟨v.natAbs,hv'⟩)
  exact ((Nat.le_of_dvd hu hd).trans (show u ≤ 10^147 from hu'.trans_eq
    (by norm_num))).not_gt rational_cert.1

theorem isolated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sparse (K^2) 0 (10^49) := by
  intro i j k _ hij hjk hd hi hj hk'
  obtain ⟨u,hu,hu',v,hv⟩ := triangle hk hm hij hjk hd hi hj hk'
  have ht := separated hk hm u hu hu' v
  have he : 18*10^99 ≤ (i:ℝ)+2 := by exact_mod_cast hi.1.le
  have hb := ht.trans hv
  rw [mul_one_div,le_div_iff₀ (by positivity)] at hb
  push_cast at hb
  linarith only [hb,pow_le_pow_left₀ (by norm_num) he 2]

lemma irr_sep {s : ℝ} (hs : 0 < s) (hi : Irrational s) (D : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ Separation s D δ := by
  let f := fun u : ℕ => |(u:ℝ)-s*round ((u:ℝ)/s)|
  have hp (u : ℕ) (hu : 1 ≤ u) : 0 < f u := by
    have hu' : 0 < (u:ℝ) := by positivity
    apply abs_pos.mpr
    intro he
    have he' := sub_eq_zero.mp he
    let z := round ((u:ℝ)/s)
    have hz : (z:ℝ) ≠ 0 := by
      change (u:ℝ) = s*z at he'
      intro h
      rw [h,mul_zero] at he'
      exact hu'.ne' he'
    apply hi
    refine ⟨(u:ℚ)/z,?_⟩
    push_cast
    exact (div_eq_iff hz).mpr he'
  let U := Icc 1 (D^3+1)
  obtain ⟨m,hm,hmin⟩ := U.exists_min_image f ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  refine ⟨f m,hp m (mem_Icc.mp hm).1,?_⟩
  intro u hu hu' v
  refine (hmin u (mem_Icc.mpr ⟨hu,by omega⟩)).trans ?_
  have h := mul_le_mul_of_nonneg_left (round_le ((u:ℝ)/s) v) hs.le
  rwa [← abs_of_pos hs,← abs_mul,← abs_mul,mul_sub,mul_sub,abs_of_pos hs,mul_div_cancel₀ _ hs.ne'] at h

theorem sparse_all {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (D : ℕ) : ∃ N, Sparse (K^2) N D := by
  by_cases hi : Irrational (K^2)
  · obtain ⟨δ,hδ,hsep⟩ := irr_sep (sq_pos_of_pos hk) hi D
    obtain ⟨N,hN⟩ := exists_nat_gt (D/δ)
    rw [div_lt_iff₀ hδ] at hN
    refine ⟨N,?_⟩
    intro i j k hni hij hjk hd hi hj hk'
    obtain ⟨u,hu,hu',v,hv⟩ := triangle hk hm hij hjk hd hi hj hk'
    have hb := (hsep u hu hu' v).trans hv
    rw [mul_one_div,le_div_iff₀ (by positivity)] at hb
    have he : (N:ℝ) ≤ ((i:ℝ)+2)^2 := by
      nlinarith [show (N:ℝ) ≤ i by exact_mod_cast hni,Nat.cast_nonneg (α := ℝ) i]
    linarith only [hN,hb,mul_le_mul_of_nonneg_right he hδ.le]
  · obtain ⟨N,hN⟩ := eventually_atTop.mp ((rational_grid hk hm hi).eventually
      (eventually_ge_atTop 0.18))
    exact ⟨N,fun i _ _ hni _ _ _ hi _ _ => hi.2.not_ge (hN i hni)⟩

lemma miss_position {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    let h := modalHeight n-1
    possible (K^2) h ∧ n = previous (K^2) h := by
  intro h
  have hg := all_rows hk hm n hn
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  have hf := lt_of_le_of_ne hg.1 (Ne.symm he)
  have hs := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  have ht : (h:ℤ) < (modalHeight n:ℤ) := by unfold h; omega
  have hr : ¬boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    rw [floor_boundary hs n h (by positivity)]
    change ¬ (h:ℤ) < guess (K^2) n
    unfold h
    omega
  have hu := (floor_boundary (q := shiftQ (K^2)) hs (n+1) h (by positivity)).mpr
    (ht.trans_le hg.2)
  have hp : n = previous (K^2) h := by unfold previous; omega
  have hh : 1 ≤ h := by
    by_contra! hl
    rw [boundary_le hs] at hr
    have h0 : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [h0] at hr
    nlinarith [(scale_bounds hk hm).1]
  have hi : h < modalHeight n := by exact_mod_cast ht
  have hh' := mode_strict n h hn hh hi
  rw [show modalHeight n = h+1 by unfold h; omega] at hh'
  have hl : 18*10^99 < h+2 := by
    by_contra! hlim
    exact hr (known_prefix hk hm hh (hlim.trans_lt covered) (hi.trans_le hb) hh')
  refine ⟨⟨hl,?_⟩,hp⟩
  by_contra! hbad
  have hw := (late_iff hk hm (by omega : 100 < h)).mp ((late_bounds hk hm (by omega : 100 < h)).2 hbad)
  rw [← hp] at hw
  exact hh'.not_ge hw

lemma sort_three (f : ℕ → Prop) (a b c : ℕ) (ha : f a) (hb : f b) (hc : f c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ i j k, i < j ∧ j < k ∧ f i ∧ f j ∧ f k := by
  rcases lt_or_gt_of_ne hab with h|h
  · rcases lt_or_gt_of_ne hbc with h'|h'
    · exact ⟨a,b,c,h,h',ha,hb,hc⟩
    · rcases lt_or_gt_of_ne hac with hu|hu
      · exact ⟨a,c,b,hu,h',ha,hc,hb⟩
      · exact ⟨c,a,b,hu,h,hc,ha,hb⟩
  · rcases lt_or_gt_of_ne hac with h'|h'
    · exact ⟨b,a,c,h,h',hb,ha,hc⟩
    · rcases lt_or_gt_of_ne hbc with hu|hu
      · exact ⟨b,c,a,hu,h',hb,hc,ha⟩
      · exact ⟨c,b,a,hu,h,hc,hb,ha⟩

lemma sparse_card {s : ℝ} {N D : ℕ} (h : Sparse s N D) (hd : 0 < D)
    (T : Finset ℕ) (H : ℕ) (ht : ∀ i ∈ T, i ≤ H ∧ N ≤ i ∧ possible s i) :
    T.card ≤ 2*(H/D+1) := by
  rw [← card_range (H/D+1)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => i/D)
  · exact fun a ha => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (ht a ha).1))
  intro b _
  by_contra! he
  obtain ⟨u,v,w,hu,hv,hw,huv,huw,hvw⟩ := two_lt_card_iff.mp he
  obtain ⟨i,j,k,hij,hjk,hi,hj,hk⟩ := sort_three
    (fun i => i ∈ T ∧ i/D = b) u v w (mem_filter.mp hu) (mem_filter.mp hv) (mem_filter.mp hw)
    huv huw hvw
  have hl := Nat.div_mul_le_self i D
  have hr := Nat.lt_mul_div_succ k hd
  rw [hi.2] at hl
  rw [hk.2,mul_comm D,Nat.add_mul,one_mul] at hr
  exact h i j k (ht i hi.1).2.1 hij hjk (by omega)
    (ht i hi.1).2.2 (ht j hj.1).2.2 (ht k hk.1).2.2

lemma sparse_misses {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) : misses (K^2) N ≤ 1+B+2*((guess (K^2) N).toNat/D+1) := by
  classical
  let H := (guess (K^2) N).toNat
  let T := {i ∈ range (H+1) | B ≤ i ∧ possible (K^2) i}
  have hT : T.card ≤ 2*(H/D+1) := by
    apply sparse_card hb hd
    intro i hi
    exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1),(mem_filter.mp hi).2⟩
  let U := {n ∈ range N | (modalHeight n:ℤ) ≠ guess (K^2) n}
  have hU : U.card ≤ 1 + (U.erase 0).card := by
    by_cases h : 0 ∈ U
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  have he (n : ℕ) (hn : n ∈ U.erase 0) : possible (K^2) (modalHeight n-1) ∧
      n = previous (K^2) (modalHeight n-1) := by
    obtain ⟨h1,h2⟩ := mem_erase.mp hn
    exact miss_position hk hm (by omega) (mem_filter.mp h2).2
  have hf : (U.erase 0).card ≤ (range B ∪ T).card := by
    apply card_le_card_of_injOn (fun n => modalHeight n-1)
    · intro n hn
      obtain ⟨h1,h2⟩ := mem_erase.mp hn
      have hl := mem_range.mp (mem_filter.mp h2).1
      have hc := ((all_rows hk hm n (by omega)).2.trans
        (guess_mono _ (sq_nonneg K) (show n+1 ≤ N by omega)))
      have hu : modalHeight n-1 < H+1 := by unfold H; omega
      rcases lt_or_ge (modalHeight n-1) B with h|h
      · exact mem_union_left _ (mem_range.mpr h)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hu,h,(he n hn).1⟩)
    · intro n hn m hm' heq
      exact (he n hn).2.trans ((congrArg (previous (K^2)) heq).trans (he m hm').2.symm)
  have hh := hf.trans (card_union_le (range B) T)
  rw [card_range] at hh
  change U.card ≤ 1+B+2*(H/D+1)
  omega

lemma sparse_estimate {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {B D : ℕ} (hb : Sparse (K^2) B D) (hd : 0 < D)
    (N : ℕ) (hn : 1 ≤ N) :
    (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D + 6*√(N:ℝ) := by
  have h := Nat.mul_le_mul_right D (sparse_misses hk hm hb hd N)
  have he : misses (K^2) N*D ≤ (B+3)*D+2*(guess (K^2) N).toNat := by
    refine h.trans ?_
    linarith only [Nat.div_mul_le_self (guess (K^2) N).toNat D]
  have hh : (misses (K^2) N:ℝ)*D ≤ ((B:ℝ)+3)*D+2*((guess (K^2) N).toNat:ℝ) :=
    by exact_mod_cast he
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hh' : ((guess (K^2) N).toNat:ℝ) ≤ 3*√(N:ℝ) := by
    rcases le_total (guess (K^2) N) 0 with hu|hu
    · rw [Int.toNat_of_nonpos hu,Nat.cast_zero]; positivity
    · rw [← Int.cast_natCast, Int.toNat_of_nonneg hu]
      apply (Int.floor_le _).trans
      have h₁ : √(K^2*N+shiftQ (K^2)) ≤ 3*√(N:ℝ) := by
        rw [sqrt_le_iff]
        refine ⟨by positivity,?_⟩
        rw [mul_pow,sq_sqrt (by positivity)]
        linarith only [hn', (shift_range hk hm).2,
          mul_le_mul_of_nonneg_right (scale_bounds hk hm).2
            (Nat.cast_nonneg (α := ℝ) N)]
      linarith
  linarith only [hh,hh']

theorem uniform_exceptions {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) (hn : 1 ≤ N) : (misses (K^2) N:ℝ) ≤ 3 + 6*√(N:ℝ)/10^49 := by
  have h := sparse_estimate hk hm (isolated hk hm) (by positivity) N hn
  push_cast at h
  linarith only [h]

theorem negligible {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Tendsto (fun N : ℕ => (misses (K^2) N:ℝ)/√(N:ℝ)) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · exact fun a ha => Eventually.of_forall fun n => ha.trans_le (by positivity)
  intro ε hε
  obtain ⟨D,hD⟩ := exists_nat_gt (12/ε)
  have hd' : (0:ℝ) < D := lt_trans (by positivity) hD
  have hd : 0 < D := by exact_mod_cast hd'
  rw [div_lt_iff₀ hε] at hD
  obtain ⟨B,hB⟩ := sparse_all hk hm D
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually
    (eventually_gt_atTop (((B:ℝ)+3)*D))] with N hn hu
  have hp : 0 < √(N:ℝ) := by positivity
  change ((B:ℝ)+3)*D < √(N:ℝ) at hu
  rw [div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ hd'.le
  linarith only [sparse_estimate hk hm hB hd N hn,hu,mul_lt_mul_of_pos_right hD hp,hp]

end Isolation

/-! ## One possible square class per record denominator -/

namespace Records
open Bounds _root_.HeightSwitch.Lattice Threshold

def num (α : ℝ) (m : ℕ) := round (m*α)

def err (α : ℝ) (m : ℕ) := |m*α - num α m|

def Record (α : ℝ) (m : ℕ) := 0 < m ∧ ∀ j : ℕ, 0 < j → j < m → err α m < err α j

lemma record_exists (α : ℝ) (N : ℕ) (hn : 0 < N) :
    ∃ m : ℕ, Record α m ∧ m ≤ N ∧ err α m ≤ 1/((N:ℝ)+1) := by
  let U := Icc 1 N
  obtain ⟨i,hi,hle⟩ := U.exists_min_image (err α) ⟨1,mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  let T := U.filter fun j => err α j = err α i
  have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let m := T.min' ht
  obtain ⟨hm,he⟩ := mem_filter.mp (T.min'_mem ht)
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  refine ⟨m,⟨hl,?_⟩,hu,?_⟩
  · intro j hj hj'
    have hmem : j ∈ U := mem_Icc.mpr ⟨hj,hj'.le.trans hu⟩
    rw [he]
    refine lt_of_le_of_ne (hle _ hmem) ?_
    intro hh
    exact hj'.not_ge (T.min'_le _ (mem_filter.mpr ⟨hmem,hh.symm⟩))
  · obtain ⟨k,hk,hk',h⟩ := Real.exists_nat_abs_mul_sub_round_le α hn
    rw [he]
    exact (hle k (mem_Icc.mpr ⟨hk,hk'⟩)).trans h

def classValue (s : ℝ) (m : ℕ) := ⌊(m:ℝ)*(shiftQ s/s)+2/3⌋

lemma class_forced {α β : ℝ} {m X n : ℕ} (hx : 0 < X)
    (hm : m ≤ 3*X) (he : err α m ≤ 1/((3:ℝ)*X+1))
    (hr : 0 < X*α-n-β) (hg : (X:ℝ)*(X*α-n-β) < 0.11) :
    num α m * (X:ℤ) - m*n = ⌊(m:ℝ)*β+2/3⌋ := by
  have hl : (m:ℝ) ≤ 3*X := by exact_mod_cast hm
  have hp : 0 ≤ X*α-n-β := hr.le
  have h1 : (m:ℝ)*(X*α-n-β) < 0.33 := by
    linarith only [hg,mul_le_mul_of_nonneg_right hl hp]
  have h2 : |(X:ℝ)*(m*α-num α m)| < 1/3 := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) ?_
    rw [mul_one_div,div_lt_iff₀ (by positivity)]
    linarith
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hp
  rw [abs_lt] at h2
  symm
  rw [Int.floor_eq_iff]
  push_cast
  constructor <;> linarith only [h1,h2,h3]

def aStar : ℕ := 2590431220199043400749284292952380615062909636784687422371234236139090198666330885731781025525514061786709231566486056117690156639086543963151627086991354527725092907078647136004799824377151815347295
def mStar : ℕ := 6942277593315489080208500615085064466000655704591598639642714749735761588687013515131935886723788601382928234583418135376818604112050367972485228811253501538866648567799130166361028168149249937889534

lemma record_coprime {α : ℝ} {m : ℕ} (h : Record α m) :
    m.Coprime (num α m).natAbs := by
  apply Nat.coprime_of_dvd
  intro k hk hkm hkp
  obtain ⟨j,hj⟩ := hkm
  obtain ⟨z,hz⟩ := Int.natCast_dvd.mpr hkp
  have hj' : 0 < j := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hj; exact h.1.ne' hj)
  have hlt : j < m := by nlinarith [hk.two_le]
  have h0 := h.2 j hj' hlt
  have h₁ : err α j ≤ |j*α-z| := round_le _ _
  have h₂ : err α m = k*|j*α-z| := by
    unfold err
    rw [hz,hj, Nat.cast_mul,Int.cast_mul, Int.cast_natCast,
      mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h₃ : (1:ℝ) ≤ k := by exact_mod_cast hk.one_lt.le
  rw [h₂] at h0
  exact h0.not_ge (h₁.trans (le_mul_of_one_le_left (abs_nonneg _) h₃))

lemma unique_class {s : ℝ} {m : ℕ} (h : Record (1/s) m) {X Y : ℤ}
    (hx : num (1/s) m * X ≡ classValue s m [ZMOD (m:ℤ)])
    (hy : num (1/s) m * Y ≡ classValue s m [ZMOD (m:ℤ)]) :
    X ≡ Y [ZMOD (m:ℤ)] := by
  have hg : Int.gcd (m:ℤ) (num (1/s) m) = 1 := by
    change (Int.natAbs (m:ℤ)).gcd _ = _
    simpa using (record_coprime h).gcd_eq_one
  have hp : (0:ℤ) < m := by exact_mod_cast h.1
  simpa only [hg,Nat.cast_one,Int.ediv_one] using (hx.trans hy.symm).cancel_left_div_gcd hp

set_option maxRecDepth 10000 in
lemma check_star : mStar.Coprime aStar ∧ 10^198 < mStar ∧ mStar ≤ 10^199 ∧
    -(S:ℤ) ≤ 10^200*((aStar:ℤ)*betweenS.lo-mStar*S) ∧
    10^200*((aStar:ℤ)*betweenS.hi-mStar*S) ≤ S := by decide +kernel

lemma star_est {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    |(aStar:ℝ)*K^2-mStar| ≤ 1/10^200 := by
  have hs := (fine_bounds hk hm).1
  obtain ⟨_,_,_,hl,hr⟩ := check_star
  have hl' : -(S:ℝ) ≤ 10^200*((aStar:ℝ)*betweenS.lo-mStar*S) := by exact_mod_cast hl
  have hr' : 10^200*((aStar:ℝ)*betweenS.hi-mStar*S) ≤ S := by exact_mod_cast hr
  rw [abs_le]
  have hq := Nat.cast_nonneg (α := ℝ) aStar
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]

lemma record_large {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} (h : Record (1/K^2) m) (he : err (1/K^2) m ≤ 1/10^200) :
    10^198 < m := by
  by_contra! hsmall
  have h1 : |mStar*(1/K^2) - aStar| ≤ 1/10^200 := by
    rw [show mStar*(1/K^2) - aStar = -(aStar*K^2-mStar)/K^2 by field_simp; ring,
      abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hk)]
    exact (div_le_self (abs_nonneg _) (by linarith [(scale_bounds hk hm).1])).trans (star_est hk hm)
  let p := num (1/K^2) m
  have h2 : |m*(1/K^2) - (p:ℝ)| ≤ 1/10^200 := he
  have hu : (mStar:ℝ) ≤ 10^199 := by exact_mod_cast check_star.2.2.1
  have hv : (m:ℝ) ≤ 10^198 := by exact_mod_cast hsmall
  have hs : |(m:ℝ)*aStar-mStar*(p:ℝ)| < 1 := by
    rw [show (m:ℝ)*aStar-mStar*(p:ℝ) =
        mStar*(m*(1/K^2) - (p:ℝ)) - m*(mStar*(1/K^2) - (aStar:ℝ)) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) mStar),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [mul_le_mul hu h2 (abs_nonneg _) (by positivity),
      mul_le_mul hv h1 (abs_nonneg _) (by positivity)]
  have hz : |(m:ℤ)*aStar-mStar*p| < 1 := by exact_mod_cast hs
  have hf : (m:ℤ)*aStar=mStar*p := by rw [abs_lt] at hz; omega
  have hd := check_star.1.dvd_of_dvd_mul_right
    (show mStar ∣ m*aStar by rw [← Int.natCast_dvd_natCast, Nat.cast_mul]; exact ⟨p,hf⟩)
  exact ((Nat.le_of_dvd h.1 hd).trans hsmall).not_gt check_star.2.1

def Candidate (s : ℝ) (m X : ℕ) : Prop :=
  m ≤ 3*X ∧ (3*(X:ℝ)+1)*err (1/s) m ≤ 1 ∧
    num (1/s) m * (X:ℤ) ≡ classValue s m [ZMOD (m:ℤ)]

lemma candidate_exists {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 18*10^99 < h+2) (hg : grid (K^2) h < 0.11) :
    ∃ m : ℕ, 10^198 < m ∧ Record (1/K^2) m ∧ Candidate (K^2) m ((h+2)^2) := by
  let X := (h+2)^2
  have hp : 0 < X := by unfold X; positivity
  obtain ⟨m,hrec,hm',he⟩ := record_exists (1/K^2) (3*X) (by positivity)
  push_cast at he
  have hh' : 18*10^99 ≤ (h:ℝ)+2 := by exact_mod_cast hh.le
  have hx : (10:ℝ)^200 ≤ X := by
    unfold X
    push_cast
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hh' 2)
  have he' : err (1/K^2) m ≤ 1/10^200 := he.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  refine ⟨m,record_large hk hm hrec he',hrec,hm',?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 3*(X:ℝ)+1)).mp he
  · have hr : (X:ℝ)*(1/K^2) - previous (K^2) h - shiftQ (K^2)/K^2 =
        remainder (K^2) h := by
      have hb := before_boundary hk hm (by omega : 100 < h)
      unfold X remainder
      rw [← hb.2]
      push_cast
      ring
    have ht := (grid_facts hk hm h (by omega)).2.1
    rw [← hr] at ht
    have hX : (X:ℝ) = ((h:ℝ)+2)^2 := by simp [X]
    have hi := class_forced hp hm' he ht (by rw [hr,hX]; exact hg)
    rw [Int.modEq_iff_dvd]
    change (m:ℤ) ∣ classValue (K^2) m - num (1/K^2) m * (X:ℤ)
    unfold classValue
    rw [← hi]
    exact ⟨-(previous (K^2) h:ℤ), by ring⟩

theorem record_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m →
      ∀ h : ℕ, 18*10^99 < h+2 → Candidate (K^2) m ((h+2)^2) →
        cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  rw [exact_test hk hm]
  constructor
  · exact fun ht _ _ _ h hh _ => ht h hh
  · intro ht h hh
    by_cases hg : grid (K^2) h < 0.11
    · obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hh hg
      exact ht m hm' hr h hh hc
    · have hl := edge_bounds.2.2.2
      have hu : cutoff (-2) < cutoff 2 := by linarith only [width_cutoff]
      exact ⟨by linarith, fun h' => by linarith⟩

def deviationAt (α : ℝ) (m : ℕ) := m*α - num α m

lemma record_opposite {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n)
    (hh : n < 2*m) : deviationAt α m * deviationAt α n < 0 := by
  have h1 := hn.2 m hm.1 h
  have h2 := hm.2 (n-m) (by omega) (by omega)
  have hd : err α (n-m) ≤ |deviationAt α n - deviationAt α m| := by
    have he := round_le ((n-m:ℕ)*α) (num α n-num α m)
    unfold err num deviationAt
    convert! he using 2
    push_cast [Nat.cast_sub h.le]
    ring
  change |deviationAt α n| < |deviationAt α m| at h1
  have hv : |deviationAt α m| < |deviationAt α n - deviationAt α m| := h2.trans_le hd
  generalize deviationAt α m = x, deviationAt α n = y at h1 hv ⊢
  rcases lt_trichotomy x 0 with hx|hx|hx
  · apply mul_neg_of_neg_of_pos hx
    by_contra! hy
    rw [abs_of_neg hx,abs_of_nonpos hy] at h1
    rw [abs_of_neg hx,abs_of_pos (by linarith : 0 < y-x)] at hv
    linarith
  · rw [hx,abs_zero] at h1
    exact (h1.not_ge (abs_nonneg _)).elim
  · apply mul_neg_of_pos_of_neg hx
    by_contra! hy
    rw [abs_of_pos hx,abs_of_nonneg hy] at h1
    rw [abs_of_pos hx,abs_of_neg (by linarith : y-x < 0)] at hv
    linarith

theorem records_double {α : ℝ} {i j k : ℕ}
    (hi : Record α i) (hj : Record α j) (hk : Record α k) (hij : i < j) (hjk : j < k) :
    2*i ≤ k := by
  by_contra! h
  have h₁ := record_opposite hi hj hij (by omega)
  have h₂ := record_opposite hi hk (by omega) h
  have h₃ := record_opposite hj hk hjk (by omega)
  have hh := mul_pos_of_neg_of_neg h₁ h₂
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (deviationAt α i)) h₃.le]

lemma determinant_ne {α : ℝ} {m n : ℕ} (hm : Record α m) (hn : Record α n) (h : m < n) :
    (m:ℤ)*num α n - n*num α m ≠ 0 := by
  intro he
  have hh := hn.2 m hm.1 h
  have he' : (m:ℝ)*num α n = n*(num α m:ℝ) := by exact_mod_cast sub_eq_zero.mp he
  have hu : (m:ℝ)*err α n = n*err α m := by
    unfold err
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    simp only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    have eq : (m:ℝ)*(n*α-num α n) = n*(m*α-num α m) := by linarith
    simpa only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using congrArg abs eq
  have hp : (0:ℝ) < m := by exact_mod_cast hm.1
  have hq : (m:ℝ) ≤ n := by exact_mod_cast h.le
  have hge : 0 ≤ err α m := abs_nonneg _
  exact (hu ▸ (mul_lt_mul_of_pos_left hh hp) : (n:ℝ)*err α m < m*err α m).not_ge
    (mul_le_mul_of_nonneg_right hq hge)

lemma candidate_span {s : ℝ} {m n X : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hc : Candidate s m X) : 3*X+1 < m+n := by
  let α := 1/s
  have ht : (1:ℤ) ≤ |(m:ℤ)*num α n-n*num α m| :=
    Int.add_one_le_of_lt (abs_pos.mpr (determinant_ne hm hn h))
  have he : (1:ℝ) ≤ |(m:ℝ)*num α n-n*num α m| := by exact_mod_cast ht
  have hu : 1 < ((m:ℝ)+n)*err α m := by
    have hlt := hn.2 m hm.1 h
    have hp : (0:ℝ) < m := by exact_mod_cast hm.1
    rw [show (m:ℝ)*num α n-n*num α m =
        n*(m*α-num α m)-m*(n*α-num α n) by ring] at he
    have hh := he.trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hh
    change 1 ≤ n*err α m + m*err α n at hh
    change err α n < err α m at hlt
    linarith only [hh,mul_lt_mul_of_pos_left hlt hp]
  have hv := lt_of_mul_lt_mul_right (hc.2.1.trans_lt hu)
    (show 0 ≤ err α m by exact abs_nonneg _)
  exact_mod_cast hv

lemma candidate_unique {s : ℝ} {m n X Y : ℕ} (hm : Record (1/s) m) (hn : Record (1/s) n)
    (h : m < n) (hd : n ≤ 3*m)
    (hx : Candidate s m X) (hy : Candidate s m Y) : X = Y := by
  have he := unique_class hm hx.2.2 hy.2.2
  have ht : X ≡ Y [MOD m] := by
    change X%m = Y%m
    rw [← Int.natCast_inj,Int.natCast_emod,Int.natCast_emod]
    exact he
  have hu := candidate_span hm hn h hx
  have hv := candidate_span hm hn h hy
  apply ht.eq_of_abs_lt
  have hx' := hx.1
  have hy' := hy.1
  rw [abs_lt]
  omega

lemma later_record {α : ℝ} (hi : Irrational α) (m : ℕ) (hm : Record α m) :
    ∃ n : ℕ, Record α n ∧ m < n := by
  have hp : 0 < err α m :=
    abs_pos.mpr (sub_ne_zero.mpr ((hi.natCast_mul hm.1.ne').ne_int _))
  obtain ⟨N,hN⟩ := exists_nat_gt (1/err α m)
  rw [div_lt_iff₀ hp] at hN
  have hn : 0 < N := by by_contra! h; rw [show N=0 by omega,Nat.cast_zero,zero_mul] at hN; norm_num at hN
  obtain ⟨n,hr,_,he⟩ := record_exists α N hn
  have ht : err α n < err α m :=
    he.trans_lt ((div_lt_iff₀ (by positivity : (0:ℝ) < N+1)).mpr (by linarith))
  refine ⟨n,hr,?_⟩
  rcases lt_trichotomy n m with h|h|h
  · exact ((hm.2 n hr.1 h).asymm ht).elim
  · exact (ht.ne (congrArg _ h)).elim
  · exact h

def Required (s : ℝ) (m h : ℕ) :=
  18*10^99 < h+2 ∧ Candidate s m ((h+2)^2) ∧ grid s h < 0.11

theorem finite_step {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (m : ℕ) (hr : Record (1/K^2) m) : {h : ℕ | Required (K^2) m h}.Finite := by
  by_cases hi : Irrational (K^2)
  · have hi' : Irrational (1/K^2) := by simpa using hi.inv
    obtain ⟨n,hn,hlt⟩ := later_record hi' m hr
    refine (Set.finite_Iio (m+n)).subset ?_
    intro h hh
    have he := candidate_span hr hn hlt hh.2.1
    change h < m+n
    nlinarith
  · obtain ⟨N,hN⟩ := eventually_atTop.mp ((rational_grid hk hm hi).eventually
      (eventually_ge_atTop 0.11))
    refine (Set.finite_Iio N).subset ?_
    exact fun h hh => lt_of_not_ge fun ht => hh.2.2.not_ge (hN h ht)

theorem sparse_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ h, Required (K^2) m h →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  rw [record_criterion hk hm]
  constructor
  · exact fun ht m hm hr h hh => ht m hm hr h hh.1 hh.2.1
  · intro ht m hm hr h hh hc
    by_cases hg : grid (K^2) h < 0.11
    · exact ht m hm hr h ⟨hh,hc,hg⟩
    · have hl := edge_bounds.2.2.2
      have hu : cutoff (-2) < cutoff 2 := by linarith only [width_cutoff]
      exact ⟨by linarith, fun h' => by linarith⟩

def rootClass (s : ℝ) (m : ℕ) : ℕ :=
  ((Int.gcdB m (num (1/s) m) * classValue s m) % (m:ℤ)).toNat

lemma rootClass_spec {s : ℝ} {m : ℕ} (hr : Record (1/s) m) :
    rootClass s m < m ∧ num (1/s) m * (rootClass s m:ℤ) ≡ classValue s m [ZMOD (m:ℤ)] := by
  have hpos : (0:ℤ) < m := by exact_mod_cast hr.1
  let p := num (1/s) m
  let d := classValue s m
  let b := Int.gcdB m p
  let a := Int.gcdA m p
  have hg : Int.gcd (m:ℤ) p = 1 := by
    change (Int.natAbs (m:ℤ)).gcd _ = _
    simpa [p] using (record_coprime hr).gcd_eq_one
  have he : 1 = m*a+p*b := by
    have ht := Int.gcd_eq_gcd_ab m p
    rwa [hg,Nat.cast_one] at ht
  have hb : (rootClass s m:ℤ) = b*d%m := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  constructor
  · have hl : (rootClass s m:ℤ) < m := hb.trans_lt (Int.emod_lt_of_pos _ hpos)
    exact_mod_cast hl
  · have h₁ : p*(b*d) ≡ d [ZMOD (m:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨a*d,by linear_combination d*he⟩
    have h₂ : (rootClass s m:ℤ) ≡ b*d [ZMOD (m:ℤ)] := by
      rw [hb]
      exact Int.emod_emod _ _
    exact (h₂.mul_left p).trans h₁

lemma candidate_mod {s : ℝ} {m X : ℕ} (hr : Record (1/s) m) (hc : Candidate s m X) :
    X % m = rootClass s m := by
  obtain ⟨h₁,h₂⟩ := rootClass_spec hr
  have ht := unique_class hr hc.2.2 h₂
  have he : X%m = rootClass s m % m := by
    rw [← Int.natCast_inj,Int.natCast_emod,Int.natCast_emod]
    exact ht
  exact he.trans (Nat.mod_eq_of_lt h₁)

def indexSquare (s : ℝ) (m j : ℕ) := rootClass s m + m*j

lemma candidate_index {s : ℝ} {m h : ℕ} (hr : Record (1/s) m)
    (hc : Candidate s m ((h+2)^2)) :
    ∃ j : ℕ, indexSquare s m j = (h+2)^2 ∧
      ∀ n, Record (1/s) n → m < n → 3*m*j < m+n := by
  let X := (h+2)^2
  refine ⟨X/m,?_,?_⟩
  · unfold indexSquare
    rw [← candidate_mod hr hc]
    exact Nat.mod_add_div X m
  · intro n hn hm
    have ht := candidate_span hr hn hm hc
    have hh := Nat.mul_div_le X m
    unfold X at *
    nlinarith

def Check (s : ℝ) (m j : ℕ) : Prop :=
  let X := indexSquare s m j
  let h := X.sqrt-2
  (h+2)^2 = X → Required s m h →
    cutoff (-2) < grid s h ∧ (grid s h < cutoff 2 → lateTest s h)

theorem final_criterion {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
      (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j := by
  rw [sparse_criterion hk hm]
  constructor
  · intro ht m hm hr j _ _ hh
    exact ht m hm hr _ hh
  · intro ht m hm hr h hh
    obtain ⟨j,he,hj⟩ := candidate_index hr hh.2.1
    have hc := ht m hm hr j hj
    dsimp only [Check] at hc
    rw [he,pow_two (h+2),Nat.sqrt_eq,Nat.add_sub_cancel] at hc
    exact hc (by rw [pow_two]) hh

theorem by_records
    (H : ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ m : ℕ, 10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j) :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  exact (final_criterion hk hm).mpr (H K hk hm)

/-! ## Passage from strict records to continued fraction convergents -/

def Best (x : ℝ) (m : ℕ) (p : ℤ) : Prop :=
  -1/2 < m*x-p ∧ m*x-p < 1 ∧
    ∀ j : ℕ, 0 < j → j < m → ∀ z : ℤ, |m*x-p| < |j*x-z|

lemma first_best {x : ℝ} {p : ℤ} (h : Best x 1 p) :
    ∃ n : ℕ, (p:ℚ)/((1:ℕ):ℚ) = x.convergent n := by
  obtain ⟨hl,hr,_⟩ := h
  rw [Nat.cast_one,one_mul] at hl hr
  by_cases ht : (p:ℝ) ≤ x
  · have he := Int.floor_eq_iff.mpr (show (p:ℝ) ≤ x ∧ x < (p:ℝ)+1 from ⟨ht,by linarith⟩)
    exact ⟨0,by simp [he]⟩
  · have he : ⌊x⌋ = p-1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    have hf : 1/2 < Int.fract x := by rw [Int.fract,he]; push_cast; linarith
    have hh : 0 < Int.fract x := by linarith
    have hu : ⌊(Int.fract x)⁻¹⌋ = 1 := by
      rw [Int.floor_eq_iff,Int.cast_one,inv_eq_one_div,le_div_iff₀ hh,div_lt_iff₀ hh]
      constructor <;> linarith [Int.fract_lt_one x]
    exact ⟨1,by simp [hu,he]⟩

lemma best_step {x : ℝ} {p : ℤ} {m : ℕ} (hm : 1 < m) (h : Best x m p) :
    ∃ r : ℕ, 0 < r ∧ r < m ∧ (r:ℤ) = p-m*⌊x⌋ ∧
      Best (Int.fract x)⁻¹ r (m:ℤ) := by
  let t := Int.fract x
  let R := p-(m:ℤ)*⌊x⌋
  let E : ℝ := m*x-p
  have ht : 0 ≤ t := Int.fract_nonneg _
  have ht' : t < 1 := Int.fract_lt_one _
  have hr : E = m*t-R := by unfold E t R Int.fract; push_cast; ring
  have he : |E| < t := by
    have hh := h.2.2 1 (by decide) hm ⌊x⌋
    rw [Nat.cast_one,one_mul] at hh
    change |E| < |t| at hh
    rw [abs_of_nonneg ht] at hh
    exact hh
  have he' : |E| < 1-t := by
    have hh := h.2.2 1 (by decide) hm (⌊x⌋+1)
    rw [Nat.cast_one,one_mul,Int.cast_add,Int.cast_one,
      show x-((⌊x⌋:ℝ)+1) = t-1 by unfold t Int.fract; ring,abs_of_neg (by linarith : t-1 < 0)] at hh
    linarith
  have hm' : (1:ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 < t := (abs_nonneg _).trans_lt he
  have hR : (0:ℝ) < R := by nlinarith [(abs_lt.mp he).2]
  have hR' : (R:ℝ) < m := by nlinarith [(abs_lt.mp he').1]
  let r := R.toNat
  have hr' : (r:ℤ) = R := Int.toNat_of_nonneg (by exact_mod_cast hR.le)
  have hh : (r:ℝ) = R := by exact_mod_cast hr'
  have hr0 : 0 < r := by exact_mod_cast (show (0:ℝ) < r by linarith)
  have hr1 : r < m := by exact_mod_cast (show (r:ℝ) < m by linarith)
  refine ⟨r,hr0,hr1,hr',?_⟩
  have ht2 : E < t/2 := by
    have hw := h.2.2 (m-1) (by omega) (by omega) (p-⌊x⌋)
    rw [Nat.cast_sub (by omega),Nat.cast_one,Int.cast_sub,
      show ((m:ℝ)-1)*x-((p:ℝ)-⌊x⌋) = E-t by unfold E t Int.fract; ring,
      abs_of_neg (show E-t < 0 by linarith [(abs_lt.mp he).2])] at hw
    change |E| < _ at hw
    linarith [le_abs_self E]
  have hE : r*t⁻¹-(m:ℤ) = -E/t := by
    push_cast
    field_simp
    linarith
  change Best t⁻¹ r _
  rw [Best,hE]
  refine ⟨(lt_div_iff₀ ht0).mpr (by linarith),
    (div_lt_iff₀ ht0).mpr (by linarith [(abs_lt.mp he).1]),?_⟩
  intro j hj hj' z
  by_contra! hy
  rw [show (j:ℝ)*t⁻¹-z = (j-z*t)/t by field_simp,abs_div,abs_div,abs_neg,
    div_le_div_iff_of_pos_right (abs_pos.mpr ht0.ne')] at hy
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj2 : (j:ℝ)+1 ≤ r := by exact_mod_cast hj'
  have hz : (0:ℝ) < z := by
    apply pos_of_mul_pos_left _ ht0.le
    linarith [(abs_le.mp hy).2]
  have hz' : (z:ℝ) < m := by
    apply lt_of_mul_lt_mul_right _ ht0.le
    linarith [(abs_le.mp hy).1, (neg_le_abs E)]
  have hzz := Int.toNat_of_nonneg (show 0 ≤ z by exact_mod_cast hz.le)
  have hz1 : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast hzz
  have hz2 : 0 < z.toNat := by exact_mod_cast (show (0:ℝ) < z.toNat by linarith)
  have hz3 : z.toNat < m := by exact_mod_cast (show (z.toNat:ℝ) < m by linarith)
  have hw := h.2.2 _ hz2 hz3 (z*⌊x⌋+j)
  rw [hz1, Int.cast_add,Int.cast_mul,Int.cast_natCast,
    show (z:ℝ)*x-(z*⌊x⌋+j) = -(j-z*t) by unfold t Int.fract; ring, abs_neg] at hw
  exact hw.not_ge hy

lemma best_convergent {x : ℝ} {p : ℤ} {m : ℕ} (hm : 0 < m) (h : Best x m p) :
    ∃ n : ℕ, (p:ℚ)/m = x.convergent n := by
  induction m using Nat.strong_induction_on generalizing x p with
  | h m ih =>
    rcases eq_or_lt_of_le (show 1 ≤ m from hm) with he|he
    · have hh : m = 1 := by omega
      subst m
      exact first_best h
    obtain ⟨r,hr,hr',hp,hh⟩ := best_step he h
    obtain ⟨n,hn⟩ := ih r hr' hr hh
    refine ⟨n+1,?_⟩
    rw [Real.convergent_succ,← hn,Int.cast_natCast,inv_div]
    have ht : (r:ℚ) = p-(m:ℚ)*⌊x⌋ := by exact_mod_cast hp
    rw [ht]
    field_simp
    ring

theorem record_convergent {x : ℝ} {m : ℕ} (hm : 1 < m) (h : Record x m) :
    ∃ n : ℕ, (x.convergent n).den = m := by
  have hh : Best x m (num x m) := by
    have ht : err x m < 1/2 := (h.2 1 (by decide) hm).trans_le (abs_sub_round _)
    unfold err at ht
    refine ⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2], ?_⟩
    exact fun j hj hj' z => (h.2 j hj hj').trans_le (round_le _ _)
  obtain ⟨n,hn⟩ := best_convergent h.1 hh
  have hd := Rat.den_div_eq_of_coprime (b := (m:ℤ)) (a := num x m)
    (by exact_mod_cast h.1) (by simpa using (record_coprime h).symm)
  rw [Int.cast_natCast,hn] at hd
  exact ⟨n,by exact_mod_cast hd⟩

theorem convergent_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Law ↔ ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) → Check (K^2) m j := by
  rw [final_criterion hk hm]
  constructor
  · exact fun ht t => ht _
  · intro ht m hl hr
    obtain ⟨t,rfl⟩ := record_convergent (by omega : 1 < m) hr
    exact ht t hl hr

theorem sufficient_nonsquare {K : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ j : ℕ,
        (∀ n, Record (1/K^2) n → m < n → 3*m*j < m+n) →
          Candidate (K^2) m (indexSquare (K^2) m j) →
            ¬ IsSquare (indexSquare (K^2) m j)) :
    Law := by
  rw [convergent_criterion hk hm]
  intro t m hl hr j hj
  unfold Check
  intro X h he hh
  have hc : Candidate (K^2) m X := he ▸ hh.2.1
  exact (H t hl hr j hj hc ⟨h+2,he.symm.trans (pow_two _)⟩).elim
end Records
end
end HeightSwitch

namespace HeightSwitch
open OMA.S_oeis_a259899 Real
noncomputable section
theorem empirical_shift_fails {K r : ℝ} (hk : 0<K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    ¬ Formula (K^2) 3.6 r := by
  intro hf
  have hr := forced_r hk hm hf
  subst r
  obtain ⟨hs,hu⟩ := precise_scale hk hm
  have hq := (precise_shift hk hm).2
  unfold sLo at hs
  unfold sHi at hu
  unfold qHi at hq
  have hw : (860:ℕ) < modalHeight 277257 := by
    rw [formula_cross hf (by decide) (by norm_num)]
    push_cast
    linarith
  obtain ⟨hn, he⟩ := Lattice.certified_200 hk hm 277257 (by decide) (by norm_num)
  have hh : ((860:ℕ):ℤ) < (modalHeight 277257:ℤ) := by exact_mod_cast hw
  rw [he, ← floor_boundary (sq_pos_of_pos hk) 277257 860 hn, boundary_le (sq_pos_of_pos hk)] at hh
  push_cast at hh
  linarith
end
end HeightSwitch

namespace HeightSwitch
open OMA.S_oeis_a259899 Real
noncomputable section

theorem empirical_example {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    modalHeight 277257 = 860 ∧ ⌊√(K^2*277257+3.6)-1⌋ = 861 := by
  obtain ⟨hs,hu⟩ := precise_scale hk hm
  obtain ⟨hl,hq⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hu
  unfold qLo at hl
  unfold qHi at hq
  obtain ⟨hn,he⟩ := Lattice.certified_200 hk hm 277257 (by decide) (by norm_num)
  have eq (y : ℝ) (a : ℕ) (hy : 0 ≤ y)
      (h₁ : ((a:ℝ)+1)^2 ≤ y) (h₂ : y < ((a:ℝ)+2)^2) : ⌊√y-1⌋ = (a:ℤ) := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · linarith [(Real.le_sqrt (by positivity) hy).mpr h₁]
    · linarith [(Real.sqrt_lt' (by positivity)).mpr h₂]
  push_cast at hn he
  constructor
  · rw [eq _ 860 hn (by push_cast; linarith) (by push_cast; linarith)] at he
    exact_mod_cast he
  · exact eq _ 861 (by positivity) (by push_cast; linarith) (by push_cast; linarith)
end
end HeightSwitch

namespace HeightSwitch
open OMA.S_oeis_a259899

/-- The existential law through row 10^200. -/
theorem law_through_200 :
    ∃ K q r : ℝ, K ∈ Set.Ioi (0 : ℝ) ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  obtain ⟨K, ⟨hk, hm⟩, _⟩ := scale_unique
  refine ⟨K, shiftQ (K^2), -1, hk, hm, fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using Lattice.certified_200 hk hm n hn hu

theorem law_iff_test :
    Law ↔ ∀ K : ℝ, 0 < K → IsMaxOn heightDensity (Set.Ioi 0) K →
      ∀ h : ℕ, 18*10^99 < h+2 →
        Threshold.cutoff (-2) < grid (K^2) h ∧
          (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h) := by
  constructor
  · exact fun hl _ hk hm => (Threshold.exact_test hk hm).mp hl
  · intro ht
    obtain ⟨K, ⟨hk, hm⟩, _⟩ := scale_unique
    exact (Threshold.exact_test hk hm).mpr (ht K hk hm)
end HeightSwitch

open Real
namespace HeightSwitch.Endpoints
noncomputable section

/-- Bounds for two evaluations at distance of order x. -/
structure Cap (a x : ℝ) (c e d : ℕ) (u v : ℝ) : Prop where
  ha : 1 ≤ a
  hx : 0 ≤ x
  left : |u| ≤ c*a^d
  right : |v| ≤ c*a^d
  diff : |u-v| ≤ e*a^d*x

namespace Cap
variable {a x u v w y : ℝ} {c e d p q r : ℕ}

lemma same (ha : 1 ≤ a) (hx : 0 ≤ x) (h : |u| ≤ c*a^d) : Cap a x c c d u u := by
  have : 0 < a := by linarith
  exact ⟨ha,hx,h,h,by rw [sub_self, abs_zero]; positivity⟩

lemma whole (ha : 1 ≤ a) (hx : 0 ≤ x) (n : ℕ) : Cap a x n n 0 n n :=
  same ha hx (by simp)

lemma enlarge (h : Cap a x c e d u v) (hc : c ≤ p) (he : e ≤ q) (hd : d ≤ r) :
    Cap a x p q r u v := by
  have ha := h.ha
  have hx := h.hx
  have : 0 < a := by linarith
  have hp := pow_le_pow_right₀ ha hd
  exact ⟨ha,hx,h.left.trans (by gcongr),h.right.trans (by gcongr),h.diff.trans (by gcongr)⟩

lemma neg (h : Cap a x c e d u v) : Cap a x c e d (-u) (-v) := by
  refine ⟨h.ha,h.hx,by rw [abs_neg]; exact h.left,by rw [abs_neg]; exact h.right,?_⟩
  rw [show -u - -v = -(u-v) by ring, abs_neg]
  exact h.diff

lemma add (h : Cap a x c e d u v) (g : Cap a x p q r w y) :
    Cap a x (c+p) (e+q) (max d r) (u+w) (v+y) := by
  have H := h.enlarge le_rfl le_rfl (le_max_left d r)
  have G := g.enlarge le_rfl le_rfl (le_max_right d r)
  refine ⟨h.ha,h.hx,?_,?_,?_⟩
  · rw [Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add H.left G.left)
  · rw [Nat.cast_add,add_mul]
    exact (abs_add_le _ _).trans (add_le_add H.right G.right)
  · rw [Nat.cast_add,add_mul,add_mul,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add H.diff G.diff)

lemma sub (h : Cap a x c e d u v) (g : Cap a x p q r w y) :
    Cap a x (c+p) (e+q) (max d r) (u-w) (v-y) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : Cap a x c e d u v) (g : Cap a x p q r w y) :
    Cap a x (c*p) (e*p+c*q) (d+r) (u*w) (v*y) := by
  have ha : 0 < a := by linarith [h.ha]
  have hx := h.hx
  refine ⟨h.ha,h.hx,?_,?_,?_⟩
  · rw [abs_mul,Nat.cast_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul h.left g.left (abs_nonneg _) (by positivity)
  · rw [abs_mul,Nat.cast_mul,pow_add,mul_mul_mul_comm]
    exact mul_le_mul h.right g.right (abs_nonneg _) (by positivity)
  · rw [show u*w-v*y = (u-v)*w+v*(w-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul h.diff g.left (abs_nonneg _) (by positivity))
      (mul_le_mul h.right g.diff (abs_nonneg _) (by positivity))).trans ?_
    push_cast
    rw [pow_add]
    exact le_of_eq (by ring)

lemma div (h : Cap a x c e d u v) (n : ℕ) (hn : 1 ≤ n) :
    Cap a x c e d (u/n) (v/n) := by
  have he (t : ℝ) : |t/n| ≤ |t| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hn)
  exact ⟨h.ha,h.hx,(he _).trans h.left,(he _).trans h.right,
    by rw [← sub_div]; exact (he _).trans h.diff⟩
end Cap
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section

set_option maxHeartbeats 2000000 in
lemma computation {a z b D T x e i j k b' T' : ℝ}
    (hz : Cap a x 3 3 2 z z) (hb : Cap a x 10 10 2 b b')
    (hD : Cap a x 12 12 4 D D) (hT : Cap a x 40 40 4 T T')
    (hx : Cap a x 1 1 0 x 0) (he : Cap a x 100 100 8 e e)
    (hi : Cap a x 3 3 0 i i) (hj : Cap a x 3 3 0 j j) (hk : Cap a x 3 3 0 k k) :
    let t := compute Nat.cast fdiv z b D T x e i j k
    let v := compute Nat.cast fdiv z b' D T' 0 0 0 0 0
    |t.1| ≤ 10^9*a^12*x ∧ |t.2.1| ≤ 10^9*a^12*x ∧
    |v.2.2| ≤ 10^37*a^64 ∧ |t.2.2 - v.2.2| ≤ 10^39*a^64*x := by
  have hd := (hD.add (hx.mul hT))
  have hv := (hz.add (hb.mul hx))
  have hA0 := ((hb.neg).sub ((hz.mul hz).div 6 (by decide)))
  have hA1 := (((((((hb.mul (hv.add hz)).add hd).neg).div 6 (by decide)).add (hv.div 12 (by decide))).sub ((hv.mul ((hv.mul hv).add (((Cap.whole hz.ha hz.hx 3).mul hx).mul hd))).div 15 (by decide))).add (hx.mul he))
  have hB1 := (((hv.neg).div 3 (by decide)).add (hx.mul (((Cap.whole hz.ha hz.hx 1).div 12 (by decide)).sub ((((Cap.whole hz.ha hz.hx 3).mul (hv.mul hv)).add (hx.mul hd)).div 15 (by decide)))))
  have hA := (hA0.add (hx.mul hA1))
  have hB := (((Cap.whole hz.ha hz.hx 1).neg).add (hx.mul hB1))
  have hP := ((((Cap.whole hz.ha hz.hx 4).mul (hz.mul hz)).sub ((Cap.whole hz.ha hz.hx 12).mul hz)).add (Cap.whole hz.ha hz.hx 3))
  have hE0 := (((((((Cap.whole hz.ha hz.hx 8).mul hz).sub (Cap.whole hz.ha hz.hx 12)).mul hb).add ((Cap.whole hz.ha hz.hx 4).mul hD)).add ((Cap.whole hz.ha hz.hx 14).mul hz)).sub (Cap.whole hz.ha hz.hx 6))
  have hE1 := (((((Cap.whole hz.ha hz.hx 4).mul (hb.mul hb)).add ((Cap.whole hz.ha hz.hx 4).mul hT)).add ((Cap.whole hz.ha hz.hx 14).mul hb)).add ((Cap.whole hz.ha hz.hx 9).div 4 (by decide)))
  have hE := (hE0.add (hx.mul hE1))
  have hO0 := (((Cap.whole hz.ha hz.hx 8).mul hz).sub (Cap.whole hz.ha hz.hx 12))
  have hO1 := (((Cap.whole hz.ha hz.hx 8).mul hb).add (Cap.whole hz.ha hz.hx 14))
  have hO := (hO0.add (hx.mul hO1))
  have hu := ((hx.mul hd).mul (hB.mul hB))
  have hF := (((hT.add ((hd.mul hB1).mul (hB.sub (Cap.whole hz.ha hz.hx 1)))).div 2 (by decide)).add ((((hd.mul hd).mul ((hB.mul hB).mul (hB.mul hB))).div 24 (by decide)).mul ((Cap.whole hz.ha hz.hx 1).add ((hu.mul hi).div 30 (by decide)))))
  have hG := (((hd.mul (hB.mul hB)).div 6 (by decide)).mul ((Cap.whole hz.ha hz.hx 1).add ((hu.mul hj).div 20 (by decide))))
  have hH := (hA1.add (((hA.mul hA).div 2 (by decide)).mul ((Cap.whole hz.ha hz.hx 1).add (((hx.mul hA).mul hk).div 3 (by decide)))))
  have hM := ((hE0.add ((hP.mul hD).div 2 (by decide))).sub (hD.mul hO0))
  have hN := ((((hE1.add ((hE.mul hD).div 2 (by decide))).add ((hP.add (hx.mul hE)).mul hF)).sub (hT.mul hO0)).add (hd.mul (((hB1.mul hO).sub hO1).add ((hB.mul hO).mul hG))))
  have hR := ((hN.add (hA0.mul (hM.add (hx.mul hN)))).add (hH.mul (hP.add (hx.mul (hM.add (hx.mul hN))))))
  have hU := (hx.mul hA)
  let t := compute Nat.cast fdiv z b D T x e i j k
  let v := compute Nat.cast fdiv z b' D T' 0 e i j k
  have hu' : Cap a x (10^9) (10^9) 12 t.2.1 v.2.1 :=
    hu.enlarge (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hU' : Cap a x (10^9) (10^9) 12 t.1 v.1 :=
    hU.enlarge (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hR' : Cap a x (10^37) (10^39) 64 t.2.2 v.2.2 :=
    hR.enlarge (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hz1 : v.1 = 0 := by simp [v,compute]
  have hz2 : v.2.1 = 0 := by simp [v,compute]
  have hv0 : (compute Nat.cast fdiv z b' D T' 0 0 0 0 0).2.2 = v.2.2 := by
    simp [v,compute,fdiv]
  dsimp only
  rw [hv0]
  exact ⟨by simpa only [hz1,sub_zero,Nat.cast_pow,Nat.cast_ofNat] using hU'.diff,
    by simpa only [hz2,sub_zero,Nat.cast_pow,Nat.cast_ofNat] using hu'.diff,
    by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hR'.right,
    by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hR'.diff⟩
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section

def limitR (s w a r : ℝ) :=
  (compute Nat.cast fdiv (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2) (4*(a^2*w)*r^2)
    0 0 0 0 0).2.2

lemma parameters {s a r w w' x e i j k : ℝ}
    (hs : 2 ≤ s) (hs' : s ≤ 3) (ha : 1 ≤ a) (hr : |r| ≤ a)
    (hw : |w| ≤ 8) (hw' : |w-w'| ≤ x) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (he : |e| ≤ 100*a^8) (hi : |i| ≤ 3) (hj : |j| ≤ 3) (hk : |k| ≤ 3) :
    let t := compute Nat.cast fdiv (a^2*s) (a^2*w+r^2) (4*(a^2*s)*r^2)
      (4*(a^2*w)*r^2) x e i j k
    |t.1| ≤ 10^9*a^12*x ∧ |t.2.1| ≤ 10^9*a^12*x ∧
    |limitR s w' a r| ≤ 10^37*a^64 ∧ |t.2.2 - limitR s w' a r| ≤ 10^39*a^64*x := by
  have ha' : 0 < a := by linarith
  have hr' : r^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hw₁ : |w'| ≤ 9 := by
    rw [abs_le] at hw hw' ⊢
    constructor <;> linarith
  have bnd {u : ℝ} (hu : |u| ≤ 9) : |a^2*u+r^2| ≤ 10*a^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)]
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  have bndT {u v : ℝ} (hu : |u| ≤ v) :
      |4*(a^2*u)*r^2| ≤ 4*v*a^4 := by
    simp only [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r),
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    have hv := (abs_nonneg _).trans hu
    calc
      _ ≤ 4*(a^2*v)*a^2 := by gcongr
      _ = _ := by ring
  have hw₂ : |w| ≤ 9 := by linarith
  have hs₂ : |s| ≤ 3 := by rw [abs_le]; constructor <;> linarith
  apply computation
  · apply Cap.same ha hx
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hs₂ (sq_nonneg a)]
  · refine ⟨ha,hx,by simpa using bnd hw₂,by simpa using bnd hw₁,?_⟩
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul,abs_of_nonneg (sq_nonneg a)]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hw' (sq_nonneg a), mul_nonneg (sq_nonneg a) hx]
  · apply Cap.same ha hx
    push_cast
    linarith [bndT hs₂]
  · refine ⟨ha,hx,?_,?_,?_⟩
    · push_cast; linarith [bndT hw₂,show 0 ≤ a^4 by positivity]
    · push_cast; linarith [bndT hw₁,show 0 ≤ a^4 by positivity]
    · rw [← sub_mul,← mul_sub,← mul_sub]
      push_cast
      linarith [bndT hw',show 0 ≤ a^4*x by positivity]
  · exact ⟨ha,hx,by simpa [abs_of_nonneg hx] using hx',by simp,by simp [abs_of_nonneg hx]⟩
  · exact Cap.same ha hx (by simpa using he)
  · exact Cap.same ha hx (by simpa using hi)
  · exact Cap.same ha hx (by simpa using hj)
  · exact Cap.same ha hx (by simpa using hk)
set_option maxHeartbeats 1500000 in
lemma pair_bound {P₀ : ℝ → Prop} {z b D T x e c : ℝ}
    (h : ∀ i j k : ℝ, |i| ≤ 3 → |j| ≤ 3 → |k| ≤ 3 →
      let u := compute Nat.cast fdiv z b D T x e i j k
      |u.1| ≤ 1 ∧ u.2.1 ≤ 1 ∧ P₀ u.2.2) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, P₀ R ∧
      (sample x e (z+b*x+c)+sample x e (z+b*x-c))/2 =
      localX z x b D + exp (-z)*x^2*R := by
  let d := D+x*T
  let v := z+b*x
  let A0 := -b-z*z/6
  let A1 := -(b*(v+z)+d)/6+v/12-v*(v*v+3*x*d)/15+x*e
  let B1 := -v/3+x*(1/12-(3*(v*v)+x*d)/15)
  let A := A0+x*A1
  let B := -1+x*B1
  let P := 4*(z*z)-12*z+3
  let E0 := (8*z-12)*b+4*D+14*z-6
  let E1 := 4*(b*b)+4*T+14*b+9/4
  let E := E0+x*E1
  let O0 := 8*z-12
  let O1 := 8*b+14
  let O := O0+x*O1
  let u := x*d*(B*B)
  let F (i : ℝ) := (T+d*B1*(B-1))/2+(d*d)*((B*B)*(B*B))/24*(1+u*i/30)
  let G (j : ℝ) := d*(B*B)/6*(1+u*j/20)
  let H (k : ℝ) := A1+(A*A)/2*(1+x*A*k/3)
  let M := E0+P*D/2-D*O0
  let N (i j : ℝ) := E1+E*D/2+(P+x*E)*F i-T*O0+d*(B1*O-O1+B*O*G j)
  let R (i j k : ℝ) := N i j+A0*(M+x*N i j)+H k*(P+x*(M+x*N i j))
  have hcpt (i j k : ℝ) :
      compute Nat.cast fdiv z b D T x e i j k = (x*A,u,R i j k) := by
    simp only [compute,fdiv,Nat.cast_ofNat,Nat.cast_one]
    rfl
  have h₀ := h 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  rw [hcpt] at h₀
  have hB : |c*B| ≤ 1 := by
    have hle : (c*B)^2 ≤ 1 := by rw [mul_pow,hc,pow_two B]; exact h₀.2.1
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨i,hi,hi'⟩ := cosh_jet _ hB
  obtain ⟨j,hj,hj'⟩ := sinh_jet _ hB
  obtain ⟨k,hk,hk'⟩ := exp_jet (x*A) h₀.1
  have hr := h i j k hi hj hk
  rw [hcpt] at hr
  refine ⟨R i j k,hr.2.2,?_⟩
  have hp (y : ℝ) (hy : y^2 = x*d) :
      sample x e (v+y) = exp (-z+x*A+y*B)*(P+x*E+y*O) :=
    congrArg₂ (· * ·) (congrArg exp (expo_split x e z b d y hy)) (quart_split x z b D T y hy)
  rw [sub_eq_add_neg (z+b*x),hp c hc,hp (-c) (by rwa [neg_sq]), neg_mul, neg_mul,
      mean_exp, cosh_expand x d D T B B1 i c hc rfl rfl hi',
      sinh_expand x d B j c hc hj',exp_expand x A A0 A1 k rfl hk']
  have he := inside_expand x d D T B B1 c P E E0 E1 O O0 O1 (F i) (G j) hc rfl rfl rfl rfl
  change exp (-z)*(1+x*A0+x^2*H k)*
    ((P+x*E)*(1+x*D/2+x^2*F i)+c*O*(c*B*(1+x*G j))) = _
  rw [he,mul_assoc,outer_expand, mul_add,localX_eq z x b D]
  rw [← mul_assoc]


def center (s w a r : ℝ) := exp (-(a^2*s))/exp (-s)*limitR s w a r
def allowance (s m a : ℝ) := 10^47*a^76*sharpWeight a / exp (-s) / m
variable {s m L a r w : ℝ}

lemma sample_bound (h : Sharp s m L) (ha : 1 ≤ a) (hr : |r| ≤ a)
    (hw : |L^2-s*m-w| ≤ m⁻¹) (hma : 10^9*a^12 ≤ m)
    {e : ℝ} (he : |e| ≤ 100*a^8) :
    |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r) -
      center s w a r| ≤ allowance s m a := by
  have hm : 0 < m := by linarith [h.mmin]
  let z := a^2*s
  let b := a^2*(L^2-s*m)+r^2
  let c := 2*a*L*r/m
  let D := 4*z*r^2
  let T := 4*(a^2*(L^2-s*m))*r^2
  have hc : c^2 = m⁻¹*(D+m⁻¹*T) := by
    dsimp [c,D,T,z]
    field_simp
    ring
  have hsmall : 10^9*a^12*m⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hm, one_mul]; exact hma
  obtain ⟨R,hR,hr'⟩ := pair_bound (z := z) (b := b) (e := e)
    (P₀ := fun R => |R - limitR s w a r| ≤ 10^39*a^64*m⁻¹) (fun i j k hi hj hk => by
      have hb := parameters h.sl h.sr ha hr h.near hw (inv_pos.mpr hm).le
        (by rw [inv_eq_one_div,div_le_iff₀ hm]; linarith [h.mmin]) he hi hj hk
      exact ⟨hb.1.trans hsmall,(le_abs_self _).trans (hb.2.1.trans hsmall),hb.2.2.2⟩) hc
  have hp : qarg m (a*L+r) = z+b*m⁻¹+c := by
    unfold qarg
    dsimp [z,b,c]
    field_simp
    ring
  have hq : qarg m (a*L-r) = z+b*m⁻¹-c := by
    unfold qarg
    dsimp [z,b,c]
    field_simp
    ring
  have hlocal : localApprox s m L a r = localX z m⁻¹ b D := by
    unfold localApprox drift localTerm localX
    dsimp [D,b,z]
    ring
  rw [hp,hq,hlocal,hr',add_sub_cancel_left]
  rw [center,show normalizeAt s m*(exp (-z)*m⁻¹^2*R) =
      exp (-(a^2*s))/exp (-s)*R by unfold normalizeAt z; field_simp, ← mul_sub,
      abs_mul,abs_of_pos (by positivity : 0 < exp (-(a^2*s))/exp (-s))]
  have hu : 10^39*a^64 ≤ 10^47*a^76 := by
    have : 0 < a := by linarith
    gcongr <;> norm_num
  refine (mul_le_mul (div_le_div_of_nonneg_right h.weight (exp_pos (-s)).le)
    (hR.trans (mul_le_mul_of_nonneg_right hu (inv_pos.mpr hm).le)) (abs_nonneg _)
    (by unfold sharpWeight; positivity)).trans ?_
  unfold allowance
  exact le_of_eq (by ring)
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds
noncomputable section
variable {s m L a r w : ℝ}

lemma far_pair {n k l : ℕ} (h : Sharp s (width n) L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hw : |L^2-s*width n-w| ≤ (width n)⁻¹)
    (hma : width n ≤ 10^9*a^12)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r)
      - center s w a r| ≤ allowance s (width n) a := by
  have hm := width_pos n
  have hw' : 0 < sharpWeight a := exp_pos _
  have ha' : 0 < a := by linarith
  have h₁ := sharp_pair_estimate rfl h ha hr hk hl
  have h₂ := (parameters h.sl h.sr ha hr h.near hw (inv_pos.mpr hm).le
    (by rw [inv_eq_one_div,div_le_iff₀ hm]; linarith [h.mmin])
    (e := 0) (by rw [abs_zero]; positivity) (i := 0) (j := 0) (k := 0)
    (by norm_num) (by norm_num) (by norm_num)).2.2.1
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by unfold normalizeAt; positivity : 0 < normalizeAt s (width n)),
    center,abs_mul,abs_of_pos (by positivity : 0 < exp (-(a^2*s))/exp (-s))]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by unfold normalizeAt; positivity))
    (mul_le_mul (div_le_div_of_nonneg_right h.weight (exp_pos (-s)).le) h₂ (abs_nonneg _)
      (by positivity))).trans ?_
  unfold normalizeAt radius allowance
  field_simp
  have he : (6000*(10*a^2)^6 + 10^37*a^64) * width n ≤ 10^47*a^76 := by
    refine (mul_le_mul_of_nonneg_left hma (by positivity : (0:ℝ) ≤ 6000*(10*a^2)^6 + 10^37*a^64)).trans ?_
    linarith only [pow_le_pow_right₀ ha (by decide : 24 ≤ 76), show 0 ≤ a^76 by positivity]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 10^6*a^12)
  linarith only [he]

lemma pair_est {n k l : ℕ} (h : Sharp s (width n) L)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0)
    (hw : |L^2-s*width n-w| ≤ (width n)⁻¹)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    |normalizeAt s (width n)*((kernel n k+kernel n l)/2-localApprox s (width n) L a r)
      - center s w a r| ≤ allowance s (width n) a := by
  rcases le_total (width n) (10^9*a^12) with hma|hma
  · exact far_pair h ha hr hw hma hk hl
  have h₁ := sample_bound h ha hr hw hma (e := -(3*a^2)^4/20-1) (by
    rw [abs_le]
    constructor <;> linarith only [one_le_pow₀ (n := 8) ha])
  have h₂ := sample_bound h ha hr hw hma (e := (3*a^2)^2) (by
    rw [abs_of_nonneg (sq_nonneg _)]
    linarith only [pow_le_pow_right₀ ha (by decide : 4 ≤ 8), one_le_pow₀ (n := 8) ha])
  rw [← hk, ← hl,abs_le] at h₁ h₂
  have hu : 36*(3*a^2) ≤ width n := by
    linarith only [hma,pow_le_pow_right₀ ha (by decide : 2 ≤ 12),sq_nonneg a]
  have hs := real_pair_sandwich h rfl ha hu hr hr' hk hl
  have hp : 0 ≤ normalizeAt s (width n) := by unfold normalizeAt; positivity
  rw [abs_le]
  rcases hs with H|H <;> constructor <;>
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left H.1 hp,mul_le_mul_of_nonneg_left H.2 hp]

def refBlock (s w : ℝ) (j : ℕ) :=
  ∑ u ∈ Finset.range (j+1), ∑ v ∈ Finset.range (j+1), center s w (j+1) (↑(u-v+(v-u)) : ℝ)

open Finset

lemma block_est {n h : ℕ} (hf : Sharp s (width n) (h+2))
    (hw : |((h:ℝ)+2)^2-s*width n-w| ≤ (width n)⁻¹) (j : ℕ) :
    |measured s n h j - refBlock s w j| ≤ ((j:ℝ)+1)^2 * allowance s (width n) (j+1) := by
  rw [measured_eq,refBlock,← sum_sub_distrib]
  let t := allowance s (width n) (j+1)
  rw [show ((j:ℝ)+1)^2 * allowance s (width n) (j+1) =
    ∑ _u ∈ range (j+1), ∑ _v ∈ range (j+1), t by simp [t]; ring]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  let r := u-v+(v-u)
  have hr : r ≤ j := by
    have := mem_range.mp hu
    have := mem_range.mp hv
    unfold r
    omega
  have ht : |(r:ℝ)| ≤ j+1 := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show r ≤ j+1 by omega)
  have hr' : 2 ≤ (j:ℝ)+1 ∨ (r:ℝ) = 0 := by
    exact_mod_cast (show 2 ≤ j+1 ∨ r = 0 by omega)
  unfold piece
  apply pair_est hf (by simp) ht hr' hw
  · simp [r]
  · have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
    rw [Nat.cast_sub (by change r ≤ _; omega)]
    simp [r]

lemma poly_exp (a : ℝ) :
    a^78 * exp (-(2*a^2)) ≤ 10^35 := by
  have h := pow_div_factorial_le_exp (2*a^2) (by positivity) 39
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  norm_num [Nat.factorial] at h
  linarith only [h,exp_pos (2*a^2)]

lemma gaussian (j : ℕ) :
    sharpWeight (j+1) ≤ exp (-(2*((j:ℝ)+1)^2)) * (1/2)^j := by
  have hh : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hh j) (exp_pos _).le)
  rw [sharpWeight,← exp_nat_mul, ← exp_add,exp_le_exp]
  nlinarith

lemma summand (hs : s ≤ 3) (hm : 0 < m) (j : ℕ) :
    ((j:ℝ)+1)^2 * allowance s m (j+1) ≤ (10^84/m)*(1/2)^j := by
  let a := (j:ℝ)+1
  have hu : exp s ≤ 100 := by
    have he := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 3
    rw [← exp_nat_mul] at he
    norm_num at he
    exact (exp_le_exp.mpr hs).trans (by linarith)
  calc
    _ = (10^47/m) * (a^78 * sharpWeight a) * exp s := by
      unfold allowance a
      rw [exp_neg]
      field_simp
    _ ≤ (10^47/m) * ((a^78 * exp (-(2*a^2))) * (1/2)^j) * 100 := by
      rw [mul_assoc (a^78)]
      have := gaussian j
      unfold sharpWeight a at *
      gcongr
    _ ≤ (10^47/m) * (10^35 * (1/2)^j) * 100 := by
      have := poly_exp a
      gcongr
    _ = _ := by ring
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section

def X (h : ℕ) : ℝ := ((h:ℝ)+2)^2
def w0 (s : ℝ) := shiftQ s - 5*s/2
def score (s : ℝ) (h : ℕ) := observed s (previous s h) h
def errAt (s : ℝ) (h : ℕ) := score s h - slopeScale s * grid s h

variable {K : ℝ} {m h i j k : ℕ}

lemma Xpos (h : ℕ) : 0 < X h := by unfold X; positivity

lemma Xmono : StrictMono X := by
  intro i j h
  unfold X
  gcongr

lemma point (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    let s := K^2
    let n := previous s h
    let M := width n
    Sharp s M (h+2) ∧ |X h-s*M-w0 s| ≤ M⁻¹ ∧ X h ≤ 4*M ∧
      |errAt s h-adjustment s n h| ≤ 100/X h := by
  intro s n M
  have hh : 100 < h := by have := hp.1; omega
  have hf : Sharp s M (h+2) :=
    (switch_estimates hk hm hh (.inr (before_boundary hk hm hh).2)).1
  obtain ⟨hl,hu,_⟩ := hf.toWindow.square
  change 2*M-8 ≤ X h at hl
  have hx := Xpos h
  have ht : M ≤ X h := by linarith [hf.mmin]
  have h0 := width_pos n
  have hpos : 0 < M := h0
  have he : Isolation.possible (K^2) h := ⟨hp.1,by linarith only [hp.2.2]⟩
  obtain ⟨hr,hr'⟩ := Isolation.residual_small hk hm le_rfl he
  refine ⟨hf,?_,hu,?_⟩
  · have eq : X h-s*M-w0 s = residual (K^2) (previous (K^2) h) h := by
      unfold X M n width w0 s residual; ring
    rw [eq,abs_of_nonneg hr,inv_eq_one_div]
    exact hr'.trans (one_div_le_one_div_of_le hpos ht)
  · obtain ⟨_,hrp,_,_,h₁,h₂⟩ := grid_facts hk hm h (by omega)
    have hb : remainder s h ≤ 1/X h := by
      rw [le_div_iff₀ hx, mul_comm]
      change grid (K^2) h ≤ 1
      linarith only [hp.2.2]
    have hu' : scaled s n h - grid s h ≤ 8/X h := by
      change scaled s n h ≤ grid s h + 8*remainder s h at h₂
      rw [div_eq_mul_inv] at hb ⊢
      linarith only [h₂,hb]
    have hp' : 0 ≤ scaled s n h - grid s h := sub_nonneg.mpr h₁
    have heq : errAt s h - adjustment s n h = slopeScale s * (scaled s n h-grid s h) := by
      unfold errAt score adjustment n; ring
    obtain ⟨hsl,hsu⟩ := slope_scale_bound hf.smin hf.smax
    rw [heq,abs_of_nonneg (mul_nonneg (by linarith) hp')]
    refine (mul_le_mul hsu hu' hp' (by norm_num)).trans ?_
    field_simp
    norm_num

lemma approx_block (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) (j : ℕ) :
    |measured (K^2) (previous (K^2) h) h j - refBlock (K^2) (w0 (K^2)) j| ≤
      4*10^84/X h*(1/2)^j := by
  obtain ⟨hf, hw, hx,_⟩ := point hk hm hp
  have hp' := width_pos (previous (K^2) h)
  refine ((block_est hf hw j).trans (summand hf.sr hp' j)).trans ?_
  have hpos := Xpos h
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ hp' hpos]
  linarith only [hx]

lemma has_adjust (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    HasSum (measured (K^2) (previous (K^2) h) h)
      (adjustment (K^2) (previous (K^2) h) h) := by
  have := hp.1
  exact measured_sum hk hm (by omega) (before_boundary hk hm (by omega : 100 < h)).1

lemma variation {m₂ : ℕ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Required (K^2) m i) (hj : Required (K^2) m₂ j)
    (h₁ : h ≤ i) (h₂ : h ≤ j) :
    errAt (K^2) i - errAt (K^2) j ≤ 10^90/X h := by
  let s := K^2
  let f (u : ℕ) := measured s (previous s u) u
  have pos := Xpos h
  have hd := (has_adjust hk hm hi).sub (has_adjust hk hm hj)
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (8*10^84/X h)
  have he (b : ℕ) : f i b - f j b ≤ 8*10^84/X h * (1/2)^b := by
    have est {u r : ℕ} (hu : Required (K^2) r u) (hl : h ≤ u) :
        |f u b - refBlock s (w0 s) b| ≤ 4*10^84/X h * (1/2)^b :=
      (approx_block hk hm hu b).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) pos (Xmono.monotone hl)) (by positivity))
    have hl := (abs_le.mp (est hi h₁)).2
    have hr := (abs_le.mp (est hj h₂)).1
    rw [div_eq_mul_inv] at hl hr ⊢
    linarith only [hl,hr]
  have hb := hasSum_le he hd hg
  have bound {u r : ℕ} (hu : Required (K^2) r u) (hl : h ≤ u) :=
    (point hk hm hu).2.2.2.trans
      (div_le_div_of_nonneg_left (by norm_num) pos (Xmono.monotone hl))
  have hl := (abs_le.mp (bound hi h₁)).2
  have hr := (abs_le.mp (bound hj h₂)).1
  norm_num at hb
  simp only [div_eq_mul_inv] at hl hr hb ⊢
  linarith only [hl,hr,hb,inv_pos.mpr pos]
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section
variable {K : ℝ} {m h i j k : ℕ}

lemma class_eq (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    (m:ℝ)*remainder (K^2) h =
      X h * deviationAt (1/K^2) m + ((classValue (K^2) m : ℝ) - m*(shiftQ (K^2)/K^2)) := by
  have hh := hp.1
  have hb := (before_boundary hk hm (by omega : 100 < h)).2
  have ht := (grid_facts hk hm h (by omega)).2.1
  have hg := hp.2.2
  let Y := (h+2)^2
  have hy : (Y:ℝ) = X h := by simp [Y,X]
  have hr : Y*(1/K^2) - previous (K^2) h - shiftQ (K^2)/K^2 =
      remainder (K^2) h := by
    rw [hy,X,remainder,← hb]
    push_cast
    ring
  have he := hp.2.1.2.1
  rw [mul_comm] at he
  have he' := (le_div_iff₀ (by positivity : (0:ℝ) < 3*(Y:ℝ)+1)).mpr he
  have hi := class_forced (n := previous (K^2) h) (β := shiftQ (K^2)/K^2)
    (by unfold Y; positivity : 0 < Y) hp.2.1.1 he' (hr.symm ▸ ht) (by rw [hr,hy]; exact hg)
  change _ = classValue (K^2) m at hi
  rw [← hi, ← hr, ← hy,deviationAt]
  push_cast
  ring

lemma affine (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m)
    (hi : Required (K^2) m i) (hj : Required (K^2) m j) (hk' : Required (K^2) m k) :
    (X k-X i)*remainder (K^2) j =
      (X k-X j)*remainder (K^2) i + (X j-X i)*remainder (K^2) k := by
  apply mul_left_cancel₀ (by exact_mod_cast hr.1.ne' : (m:ℝ) ≠ 0)
  linear_combination (X k-X i)*class_eq hk hm hj -
    (X k-X j)*class_eq hk hm hi - (X j-X i)*class_eq hk hm hk'

lemma gap_div {s : ℝ} (hr : Record (1/s) m)
    (hi : Required s m i) (hj : Required s m j) (hk' : Required s m k) :
    (m:ℤ) ∣ ((j:ℤ)-i)*(k-j)*((k:ℤ)-i) := by
  have h₁ := (unique_class hr hi.2.1.2.2 hj.2.1.2.2).dvd
  have h₂ := (unique_class hr hj.2.1.2.2 hk'.2.1.2.2).dvd
  push_cast at h₁ h₂
  convert! dvd_sub (dvd_mul_of_dvd_right h₂ ((j:ℤ)-i)) (dvd_mul_of_dvd_right h₁ ((k:ℤ)-j)) using 1
  ring

lemma gap_prod {s : ℝ} (hr : Record (1/s) m) (hm : 10^198 < m)
    (hi : Required s m i) (hj : Required s m j) (hk' : Required s m k)
    (hij : i < j) (hjk : j < k) :
    (10:ℝ)^98 ≤ ((j:ℝ)-i)*(k-j) := by
  have h₁ : (1:ℤ) ≤ (j:ℤ)-i := by omega
  have h₂ : (1:ℤ) ≤ (k:ℤ)-j := by omega
  let d := (j:ℤ)-i
  let e := (k:ℤ)-j
  have hd : 1 ≤ d := h₁
  have he : 1 ≤ e := h₂
  have ht : (m:ℤ) ∣ d*e*(d+e) := by
    rw [show d + e = (k:ℤ)-i by unfold d e; ring]
    exact gap_div hr hi hj hk'
  have hs := Int.le_of_dvd (show 0 < d*e*(d+e) by have : 0 < d := hd; have : 0 < e := he; positivity) ht
  have hm' : (10:ℤ)^198 < m := by exact_mod_cast hm
  have hab : d + e ≤ 2*(d*e) := by nlinarith
  have hp : 0 ≤ d*e := by nlinarith
  have hb : 10^98 ≤ d*e := by
    by_contra! h
    have hu := mul_le_mul_of_nonneg_left hab hp
    nlinarith only [hu,hs,hm',mul_self_le_mul_self hp h.le]
  unfold d e at hb
  exact_mod_cast hb
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section

lemma square_gap {a b c : ℝ} (ha : 0 < a) (hb : 10^99 < b)
    (hd : 1 ≤ b-a) (he : 1 ≤ c-b) (hp : 10^98 ≤ (b-a)*(c-b)) :
    10^96*c^2 ≤ (b^2-a^2)*(c^2-b^2) := by
  have hb' : 0 < b := by linarith
  have hc : 0 < c := by linarith
  have h₁ : b*(b-a) ≤ b^2-a^2 := by nlinarith
  have h₂ : c*(c-b) ≤ c^2-b^2 := by nlinarith
  have h₃ : 10^96*c ≤ b*((b-a)*(c-b)) := by
    rcases le_total c (2*b) with h|h
    · linarith only [mul_le_mul_of_nonneg_left hp hb'.le,h,hb']
    · have ht : c/2 ≤ (b-a)*(c-b) := by nlinarith
      linarith only [mul_le_mul hb.le ht (by positivity) hb'.le,hc]
  refine le_trans ?_ (mul_le_mul h₁ h₂ (by nlinarith) (by nlinarith))
  linarith only [mul_le_mul_of_nonneg_left h₃ hc.le]

lemma interp {A B C x y z g : ℝ} (ha : 0 < A) (hab : A < B) (hbc : B < C)
    (hg : 1/10 ≤ g) (hx : g ≤ A*x) (hz : g ≤ C*z)
    (he : (C-A)*y = (C-B)*x + (B-A)*z)
    (hgaps : 10^96 * C ≤ (B-A)*(C-B)) :
    g + 10^95/A ≤ B*y := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have ht : 10^95*C ≤ g*((B-A)*(C-B)) := by
    have hu : 0 ≤ (B-A)*(C-B) := by nlinarith
    linarith only [hgaps,mul_le_mul_of_nonneg_right hg hu]
  have hca : 0 < C-A := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ ha]
  apply le_of_mul_le_mul_left _ (mul_pos hc hca)
  have h₁ : 0 ≤ B*C*(C-B) := mul_nonneg (by positivity) (by linarith)
  have h₂ : 0 ≤ B*A*(B-A) := mul_nonneg (by positivity) (by linarith)
  linear_combination -B*A*C*he + B*C*(C-B)*hx + B*A*(B-A)*hz + (C-A)*ht

variable {K : ℝ} {m h i j k : ℕ}

lemma gain {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (hi : Required (K^2) m i) (hj : Required (K^2) m j) (hk' : Required (K^2) m k)
    (hij : i < j) (hjk : j < k)
    (gi : 1/10 ≤ grid (K^2) i) (gk : 1/10 ≤ grid (K^2) k) :
    min (grid (K^2) i) (grid (K^2) k) + 10^95 / X i ≤ grid (K^2) j := by
  have hgap := gap_prod hr hl hi hj hk' hij hjk
  have hb : 10^99 < (j:ℝ)+2 := by exact_mod_cast (show 10^99 < j+2 by have := hj.1; omega)
  apply interp (Xpos i) (Xmono hij) (Xmono hjk) (le_min gi gk)
    (min_le_left _ _) (min_le_right _ _) (affine hk hm hr hi hj hk')
  have hd : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have he : (j:ℝ)+1 ≤ k := by exact_mod_cast hjk
  exact square_gap (by positivity) hb (by linarith) (by linarith) (by linarith only [hgap])

lemma test_iff (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hp : Required (K^2) m h) :
    lateTest (K^2) h ↔ 0 ≤ score (K^2) h := by
  have := hp.1
  rw [late_iff hk hm (by omega : 100 < h),score,← not_lt,← observed_sign (K^2),not_lt]

lemma propagate {m₂ : ℕ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Required (K^2) m i) (hj : Required (K^2) m₂ j)
    (h₁ : h ≤ i) (h₂ : h ≤ j) (ht : lateTest (K^2) i)
    (hg : grid (K^2) i + 10^95/X h ≤ grid (K^2) j) : lateTest (K^2) j := by
  have hx := Xpos h
  have he := variation hk hm hi hj h₁ h₂
  have hl := (test_iff hk hm hi).mp ht
  apply (test_iff hk hm hj).mpr
  have hs := (point hk hm hj).1
  have hu := (slope_scale_bound hs.smin hs.smax).1
  have hb : 10^95/X h ≤ grid (K^2) j - grid (K^2) i := by linarith
  have hc := mul_le_mul hu hb (by positivity) (by linarith)
  unfold errAt at he
  simp only [div_eq_mul_inv] at he hc
  linarith only [hc,he,hl,inv_pos.mpr hx]

lemma interior (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (hi : Required (K^2) m i) (hj : Required (K^2) m j) (hk' : Required (K^2) m k)
    (hij : i < j) (hjk : j < k)
    (ti : lateTest (K^2) i) (tk : lateTest (K^2) k) : lateTest (K^2) j := by
  have low {u : ℕ} (hu : Required (K^2) m u) (ht : lateTest (K^2) u) :
      1/10 ≤ grid (K^2) u := by
    have hh := (Threshold.sharp_late hk hm hu.1 Threshold.tight_cert).1 ht
    linarith only [hh,Threshold.edge_bounds.2.2.1]
  have he := gain hk hm hr hl hi hj hk' hij hjk (low hi ti) (low hk' tk)
  rcases le_total (grid (K^2) i) (grid (K^2) k) with h|h
  · rw [min_eq_left h] at he
    exact propagate hk hm hi hj le_rfl hij.le ti he
  · rw [min_eq_right h] at he
    exact propagate hk hm hk' hj (hij.trans hjk).le hij.le tk he
end
end HeightSwitch.Endpoints

namespace HeightSwitch.Endpoints
open Real Bounds Records OMA.S_oeis_a259899
noncomputable section

theorem law_iff_h2 : Law ↔ OMA.R_oeis_a259899_R2.H2 := by
  constructor
  · rintro ⟨K,q,r,hk,hM,hf⟩ J hj hN
    have he := scale_unique.unique (y₁ := K) (y₂ := J) ⟨hk,hM⟩ ⟨hj,hN⟩
    subst J
    exact ⟨q,r,hf⟩
  · intro h
    obtain ⟨K, ⟨hk,hm⟩,_⟩ := scale_unique
    obtain ⟨q,r,hf⟩ := h K hk hm
    exact ⟨K,q,r,hk,hm,hf⟩

def Extreme (s : ℝ) (m h : ℕ) : Prop :=
  Required s m h ∧ ((∀ i, Required s m i → h ≤ i) ∨ (∀ i, Required s m i → i ≤ h))

lemma at_most_two {s : ℝ} {m i j k : ℕ} (hi : Extreme s m i)
    (hj : Extreme s m j) (hk : Extreme s m k) (hij : i < j) (hjk : j < k) :
    False := by
  rcases hj.2 with h|h
  · exact hij.not_ge (h _ hi.1)
  · exact hjk.not_ge (h _ hk.1)

variable {K : ℝ} {m h : ℕ}

theorem all_of_extremes (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, Extreme (K^2) m i → lateTest (K^2) i)
    (hh : Required (K^2) m h) : lateTest (K^2) h := by
  classical
  let T := (finite_step hk hm m hr).toFinset
  have mem (i) : i ∈ T ↔ Required (K^2) m i := Set.Finite.mem_toFinset _
  have H : h ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Required (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Required (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with hf|hf
  · exact hf.symm ▸ tk
  exact interior hk hm hr hl hi hh hk' he hf ti tk

def ExtremesPass (s : ℝ) :=
  ∀ m : ℕ, 10^198 < m → Record (1/s) m → ∀ h, Extreme s m h → lateTest s h

theorem h2_iff_extremes (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔ ExtremesPass (K^2) := by
  rw [← law_iff_h2]
  constructor
  · intro H m _ _ h hh
    have := hh.1.1
    exact (law_iff_late hk hm).mp H h (by omega)
  · intro ht
    apply (sparse_criterion hk hm).mpr
    intro m hl hr h hh
    have hh' := all_of_extremes hk hm hr hl (ht m hl hr) hh
    exact ⟨(Threshold.sharp_late hk hm hh.1 Threshold.tight_cert).1 hh', fun _ => hh'⟩

theorem h2_iff_two_per_convergent (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
    ∀ t : ℕ, let m := ((1/K^2 : ℝ).convergent t).den
      10^198 < m → Record (1/K^2) m → ∀ h, Extreme (K^2) m h →
        dyckHeightCount (previous (K^2) h) (h+1) ≤ dyckHeightCount (previous (K^2) h) h := by
  rw [h2_iff_extremes hk hm]
  constructor
  · intro H t m hl hr h hh
    have := hh.1.1
    exact (late_iff hk hm (by omega : 100 < h)).mp (H m hl hr h hh)
  · intro H m hl hr h hh
    obtain ⟨t,he⟩ := record_convergent (by omega : 1 < m) hr
    have ht := H t
    dsimp only at ht
    rw [he] at ht
    have := hh.1.1
    exact (late_iff hk hm (by omega : 100 < h)).mpr (ht hl hr h hh)

end
end HeightSwitch.Endpoints

namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

def V (n h : ℕ) : ℚ :=
  (2*(n:ℚ)+3)*(n+2)*signTest n h / ((2*(n:ℚ)+5)*fastB (n+2) 0)

def Cross (h n : ℕ) : Prop :=
  h < n ∧ 0 ≤ signTest n h ∧ signTest (n+1) h < 0

def J (h n : ℕ) : ℚ := n + V n h/(V n h-V (n+1) h)

noncomputable section
def x (s : ℝ) (h : ℕ) := (X h-shiftQ s)/s
def c (s : ℝ) := -curvature s * s

lemma sign_cast {h : ℕ} (n : ℕ) (hh : 1 ≤ h) (hn : h < n) :
    (signTest n h:ℝ) = ((2*n+1:ℝ)*(2*n+2))*
      ((dyckHeightCount n h:ℝ)-dyckHeightCount n (h+1)) := by
  obtain _|h := h
  · omega
  rw [signTest, Nat.add_sub_cancel, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, strip_eq, strip_eq, strip_eq, W_return (h+1), W_return h,
    Nat.cast_add, Nat.cast_add, count_E _ h (by omega), count_E _ (h+1) hn]
  ring

lemma V_cast {h n : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    (V n h : ℝ) = width n * comparison n h := by
  have hb := B_pos (n+2)
  unfold V
  push_cast
  rw [fastB_cast,sign_cast n hh hn,comparison,normFactor,width]
  norm_num
  field_simp
  ring

lemma V_sign {h n : ℕ} (hh : 1 ≤ h) (hn : h < n) :
    (V n h : ℝ) < 0 ↔ signTest n h < 0 := by
  rw [V_cast hh hn,← mul_zero (width n),mul_lt_mul_iff_right₀ (width_pos _),comparison_sign,sign_exact n h hh hn]

variable {K : ℝ} {h n : ℕ}

lemma c_pos (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) : 1/2 ≤ c (K^2) := by
  obtain ⟨hl,hu⟩ := scale_bounds hk hm
  have hc := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
  rw [slopeScale,le_div_iff₀ (exp_pos _)] at hc
  have h₁ := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le 3
  rw [← exp_nat_mul] at h₁
  norm_num at h₁
  have he : 1/27 ≤ exp (-(K^2)) := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (exp_pos _) ((exp_le_exp.mpr hu).trans h₁)
  unfold c
  nlinarith

lemma V_approx (hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1 ≤ h) (hn : h < n)
    (hw : Sharp (K^2) (width n) (h+2)) (had : |adjustment (K^2) n h| ≤ 1101) :
    |(V n h:ℝ) - c (K^2) * (x (K^2) h-n)| ≤ 4404 / X h := by
  have hp := width_pos n
  have hs := sq_pos_of_pos hk
  have he : exp (-(K^2)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  have eq : (V n h:ℝ) - c (K^2) * (x (K^2) h-n) =
      adjustment (K^2) n h * exp (-(K^2)) / width n := by
    rw [V_cast hh hn,adjustment,observed,slopeScale,scaled,normalizeAt,c,x,residual,X]
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos hp,abs_mul,abs_of_pos (exp_pos _)]
  refine (div_le_div_of_nonneg_right (mul_le_mul had he (exp_pos _).le (by norm_num)) hp.le).trans ?_
  rw [div_le_div_iff₀ hp (Xpos _)]
  have hu : X h ≤ 4*width n := hw.toWindow.square.2.1
  linarith only [hu]

lemma second_prev {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h : ℕ} (hh : 100 < h) (hn : h < n) (hb : n+2 = boundary (K^2) (shiftQ (K^2)) h) :
    Sharp (K^2) (width n) (h+2) ∧ |adjustment (K^2) n h| ≤ 1101 := by
  have hp := sq_pos_of_pos hk
  have hs := precise_scale hk hm
  have hq := shift_range hk hm
  have hh' : 103 ≤ (h:ℝ)+2 := by exact_mod_cast (by omega : 103 ≤ h+2)
  have hs' : 2.6 ≤ K^2 ∧ K^2 ≤ 2.7 := by
    unfold sLo sHi at hs
    constructor <;> linarith
  have ha := straddle (q := shiftQ (K^2)) hp h (by omega)
  rw [← hb] at ha
  push_cast at ha
  have hn' : 3800 ≤ width n := by
    unfold width
    nlinarith [pow_le_pow_left₀ (by norm_num) hh' 2]
  have hw : Sharp (K^2) (width n) (h+2) := by
    refine ⟨⟨by linarith,by linarith,by linarith,by positivity,?_⟩,hs.1,hs.2,hn',hh'⟩
    rw [abs_le,width]
    constructor <;> linarith
  obtain ⟨hv,hl,hr⟩ := extra_certificate
  have hR : 2.6 ≤ residual (K^2) n h ∧ residual (K^2) n h ≤ 5.4 := by
    unfold residual
    constructor <;> linarith
  have hf := head_fits hw (w_fits hk hm n h 54000 (by rw [abs_le]; norm_num; constructor <;> linarith)) hv
  have hc := fit_bounds (p := 1) (l := -1100) (u := 1100) hf (by decide)
    (by rw [one_mul]; exact hl) (by rw [one_mul]; exact hr)
  norm_num at hc
  have he := abs_le.mp (effective_tail hk hm (by omega) hn hw)
  refine ⟨hw,abs_le.mpr ?_⟩
  constructor <;> linarith only [he,hc]

lemma cross_exists (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) : ∃ n, Cross h n := by
  let b := boundary (K^2) (shiftQ (K^2)) h
  have ht : h+2 < b := by
    have hp := sq_pos_of_pos hk
    have he : ¬ b ≤ h+2 := by
      rw [show b = _ from rfl, boundary_le hp]
      push_cast
      have hi : (100:ℝ) < h := by exact_mod_cast hh
      nlinarith [(shift_range hk hm).2,mul_le_mul_of_nonneg_right (scale_bounds hk hm).2
        (by positivity : 0 ≤ (h:ℝ)+2)]
    omega
  have win : signTest b h < 0 :=
    (sign_exact b h (by omega) (by omega)).mpr (all_timely hk hm h (by omega))
  have loss : 0 ≤ signTest (b-2) h := by
    rw [← not_lt,sign_exact _ _ (by omega) (by omega),not_lt]
    exact two_before hk hm hh (by omega) (show b-2+2 = b by omega)
  rcases lt_or_ge (signTest (b-1) h) 0 with h'|h'
  · exact ⟨b-2,by omega,loss,by rw [show b-2+1=b-1 by omega]; exact h'⟩
  · exact ⟨b-1,by omega,h',by rw [show b-1+1=b by omega]; exact win⟩

lemma cross_region (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) : SwitchRow (K^2) (n+1) h := by
  obtain ⟨hn,hl,hr⟩ := hc
  rw [← not_lt,sign_exact _ _ (by omega) hn] at hl
  rw [sign_exact _ _ (by omega) (by omega)] at hr
  have h₁ := mt (column_bounds hk hm n h (by omega) hn).1 hl
  have h₂ := mt (column_bounds hk hm (n+1) h (by omega) (by omega)).2 hr.not_ge
  unfold SwitchRow
  omega

lemma cross_coarse (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) :
    |x (K^2) h - ((n:ℝ)+1)| ≤ 1 := by
  have hs := sq_pos_of_pos hk
  have he := cross_region hk hm hh hc
  obtain ⟨hl,hu⟩ := straddle (q := shiftQ (K^2)) hs h (by unfold SwitchRow at he; omega)
  rw [abs_le,x,X,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hs,div_le_iff₀ hs]
  rcases he with h'|h' <;> rw [← h'] at hl hu <;> push_cast at hl hu <;>
    constructor <;> linarith

lemma cross_est (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) {t : ℕ} (ht : t = n ∨ t = n+1) :
    |(V t h:ℝ) - c (K^2)*(x (K^2) h-t)| ≤ 4404 / X h := by
  have he := cross_region hk hm hh hc
  have hn := hc.1
  have ht' : h < t := by omega
  by_cases hb : SwitchRow (K^2) t h
  · obtain ⟨hw,hr⟩ := switch_estimates hk hm hh hb
    exact V_approx hk hm (by omega) ht' hw
      (((adjustment_bounds hk hm (by omega) ht' hw).2.2 hr).trans (by norm_num))
  · obtain ⟨hw,hd⟩ := second_prev hk hm hh ht' (by unfold SwitchRow at *; omega)
    exact V_approx hk hm (by omega) ht' hw hd
end
end HeightSwitch.Discrete

namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

def stretch (t h : ℕ) := t*(h+2)-2

lemma interp_zero {a b C y n R : ℝ} (ha : 0 ≤ a) (hb : b < 0)
    (hC : 1/2 ≤ C) (hR : 0 < R)
    (hl : |a-C*(y-n)| ≤ 4404 / R) (hr : |b-C*(y-(n+1))| ≤ 4404 / R) :
    |n+a/(a-b)-y| ≤ 10000/R := by
  let p := a/(a-b)
  have hd : 0 < a-b := by linarith
  have hp : 0 ≤ p := div_nonneg ha hd.le
  have hq : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith))
  have hz : (1-p)*a+p*b = 0 := by
    unfold p
    field_simp
    ring
  have he : C*(n+p-y) = (1-p)*(a-C*(y-n))+p*(b-C*(y-(n+1))) := by
    linear_combination -hz
  have hu : |C*(n+p-y)| ≤ 4404 / R := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left hl hq)
      (mul_le_mul_of_nonneg_left hr hp)).trans ?_
    exact le_of_eq (by ring)
  rw [abs_mul,abs_of_pos (by linarith : 0 < C)] at hu
  change |n+p-y| ≤ 10000/R
  have ht := mul_le_mul_of_nonneg_right hC (abs_nonneg (n+p-y))
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [hu,ht,inv_pos.mpr hR]

variable {K : ℝ} {h n t u v : ℕ}

lemma sample_est (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) :
    |(J h n:ℝ) - x (K^2) h| ≤ 10000/X h := by
  have hn := hc.1
  have h₁ := le_of_not_gt (mt (V_sign (by omega : 1 ≤ h) hn).mp hc.2.1.not_gt)
  have h₂ := (V_sign (by omega : 1 ≤ h) (by omega : h < n+1)).mpr hc.2.2
  have hr := cross_est hk hm hh hc (t := n+1) (.inr rfl)
  rw [Nat.cast_add,Nat.cast_one] at hr
  unfold J
  push_cast
  exact interp_zero h₁ h₂ (c_pos hk hm) (Xpos _) (cross_est hk hm hh hc (.inl rfl)) hr

lemma stretch_ge (ht : 1 ≤ t) (h : ℕ) : h ≤ stretch t h := by
  have := Nat.mul_le_mul_right (h+2) ht
  unfold stretch
  omega

lemma stretch_X (ht : 1 ≤ t) (h : ℕ) : X (stretch t h) = (t:ℝ)^2 * X h := by
  have := Nat.mul_le_mul_right (h+2) ht
  rw [X,X,stretch,Nat.cast_sub (by omega)]
  push_cast; ring

lemma samples (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (ht : 1 ≤ t)
    (hu : Cross (stretch t h) u) (hv : Cross (stretch (t^2) h) v) :
    |((t:ℝ)^2+1)*(J (stretch t h) u : ℝ) - ((v:ℝ)+1) - (t:ℝ)^2*x (K^2) h| ≤ 3 := by
  have ht' := one_le_pow₀ (n := 2) ht
  have ht₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hq := one_le_pow₀ (n := 2) ht₁
  have he := sample_est hk hm (hh.trans_le (stretch_ge ht h)) hu
  have hf := cross_coarse hk hm (hh.trans_le (stretch_ge ht' h)) hv
  have hx : 10000 ≤ X h := by
    unfold X
    nlinarith [show (100:ℝ) < h by exact_mod_cast hh]
  have hd : ((t:ℝ)^2+1)*(10000/X (stretch t h)) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (Xpos _),stretch_X ht]
    nlinarith
  have eq : ((t:ℝ)^2+1)*x (K^2) (stretch t h) - x (K^2) (stretch (t^2) h) =
      (t:ℝ)^2*x (K^2) h := by
    unfold x
    rw [stretch_X ht,stretch_X ht',Nat.cast_pow]
    ring
  rw [← eq,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by positivity : 0 < (t:ℝ)^2+1),abs_sub_comm ((v:ℝ)+1)]
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (t:ℝ)^2+1),hd,hf]
end HeightSwitch.Discrete

namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

/-- Extrapolate a rational comparison at two enlarged heights. -/
def Test (h t n u v : ℕ) : Prop :=
  ((t:ℚ)^2+1)*J (stretch t h) u ≤ (t:ℚ)^2*(n+1) + (v+1) + 3

def Arithmetic : Prop :=
  ∀ h t n u v : ℕ, 100 < h → 1 ≤ t →
    Cross h n → Cross (stretch t h) u → Cross (stretch (t^2) h) v →
      Test h t n u v

variable {K : ℝ} {h n t u v : ℕ}

lemma test_real : Test h t n u v ↔ ((t:ℝ)^2+1)*(J (stretch t h) u : ℝ) ≤
    (t:ℝ)^2*(n+1) + (v+1) + 3 := by
  unfold Test
  rw [← Rat.cast_le (K := ℝ)]
  push_cast; rfl

lemma upper_iff (hk : 0 < K) (h n : ℕ) :
    x (K^2) h ≤ (n:ℝ)+1 ↔ boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by
  rw [x,X,div_le_iff₀ (sq_pos_of_pos hk),boundary_le (sq_pos_of_pos hk),Nat.cast_succ]
  constructor <;> intro <;> linarith

lemma test_of_law (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : Law) (hh : 100 < h) (ht : 1 ≤ t)
    (hc : Cross h n) (hu : Cross (stretch t h) u) (hv : Cross (stretch (t^2) h) v) :
    Test h t n u v := by
  have ht' := (win_iff ((law_iff_switches hk hm).mp hl)
    (n+1) h (by omega) (by have := hc.1; omega)).mp
    ((sign_exact (n+1) h (by omega) (by have := hc.1; omega)).mp hc.2.2)
  have hx := (upper_iff hk h n).mpr ht'
  have he := (abs_le.mp (samples hk hm hh ht hu hv)).2
  rw [test_real]
  linarith only [he,mul_le_mul_of_nonneg_left hx (sq_nonneg (t:ℝ))]

lemma extrapolate (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : Arithmetic) (hh : 100 < h) (hc : Cross h n) :
    x (K^2) h ≤ (n:ℝ)+1 := by
  by_contra! hbad
  let d := x (K^2) h - ((n:ℝ)+1)
  have hd : 0 < d := sub_pos.mpr hbad
  obtain ⟨t,ht⟩ := exists_nat_gt (6/d)
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  have ht₁ : 1 ≤ t := by exact_mod_cast (show 0 < t by exact_mod_cast ht')
  obtain ⟨u,hu⟩ := cross_exists hk hm (hh.trans_le (stretch_ge ht₁ h))
  obtain ⟨v,hv⟩ := cross_exists hk hm
    (hh.trans_le (stretch_ge (one_le_pow₀ (n := 2) ht₁) h))
  have he := (abs_le.mp (samples hk hm hh ht₁ hu hv)).1
  have hf := test_real.mp (H h t n u v hh ht₁ hc hu hv)
  have hq : 6 < (t:ℝ)^2*d := by
    have ht₂ : (1:ℝ) ≤ t := by exact_mod_cast ht₁
    exact ((div_lt_iff₀ hd).mp ht).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) hd.le)
  unfold d at hq
  linarith only [he,hf,hq]

theorem h2_iff_arithmetic : OMA.R_oeis_a259899_R2.H2 ↔ Arithmetic := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [← law_iff_h2]
  constructor
  · exact fun H _ _ _ _ _ hh ht hc hu hv => test_of_law hk hm H hh ht hc hu hv
  · intro H
    apply (law_iff_late hk hm).mpr
    intro h hh
    obtain ⟨n,hc⟩ := cross_exists hk hm hh
    have hle := (upper_iff hk h n).mp (extrapolate hk hm H hh hc)
    have he := cross_region hk hm hh hc
    have hb := (before_boundary hk hm hh).2
    have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
    unfold lateTest
    rw [hprev]
    exact hc.2.1
end HeightSwitch.Discrete

namespace HeightSwitch.Discrete
open Real Bounds Endpoints OMA.S_oeis_a259899

def Close (h n : ℕ) : Prop :=
  Cross h n ∧ -(↑(n+1:ℕ)+(5:ℚ)/2)*V (n+1) h ≤ 1/10

variable {K : ℝ} {h n : ℕ}

lemma exp_scale (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    14.1 ≤ exp (K^2) ∧ exp (K^2) ≤ 15 := by
  obtain ⟨hl,hu⟩ := (exp_close_bounds (precise_scale hk hm).1 (precise_scale hk hm).2).1
  have he : exp (3*K^2) = exp (K^2)^3 := by simpa using exp_nat_mul (K^2) 3
  rw [he] at hl hu
  constructor
  · by_contra! h
    linarith only [hl,pow_le_pow_left₀ (exp_pos _).le h.le 3]
  · by_contra! h
    linarith only [hu,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15) h.le 3]

lemma close_iff (_hk : 0 < K) (_hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < h) (hc : Cross h n) :
    Close h n ↔ -exp (K^2)/10 ≤ observed (K^2) (n+1) h := by
  have hle := hc.1
  have he : observed (K^2) (n+1) h =
      width (n+1) * (V (n+1) h:ℝ) * exp (K^2) := by
    rw [observed,normalizeAt,exp_neg,V_cast (by omega) (by omega)]
    field_simp
  rw [Close,and_iff_right hc, ← Rat.cast_le (K := ℝ), he]
  push_cast
  unfold width
  rw [show -exp (K^2) / 10 = (-1/10)*exp (K^2) by ring,mul_le_mul_iff_left₀ (exp_pos _)]
  push_cast
  constructor <;> intro <;> linarith

lemma residual_eq (hk : 0 < K) (h p : ℕ) :
    residual (K^2) p h = K^2*(x (K^2) h-p) := by
  rw [residual,x,X]
  field_simp; ring

lemma win_negative (_hk : 0 < K) (hh : 100 < h) (hc : Cross h n) :
    observed (K^2) (n+1) h < 0 :=
  (observed_sign (K^2) _ _).mpr
    ((sign_exact _ _ (by omega) (by have := hc.1; omega)).mp hc.2.2)

lemma narrow (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n)
    (hd : Close h n ∨ (n:ℝ)+1 < x (K^2) h) :
    -1.41 ≤ adjustment (K^2) (n+1) h ∧ adjustment (K^2) (n+1) h ≤ -0.39 := by
  have hn := hc.1
  have he := cross_region hk hm (by omega) hc
  obtain ⟨hw,hr⟩ := switch_estimates hk hm (by omega) he
  obtain ⟨hl,_,hu⟩ := adjustment_bounds hk hm (by omega) (by omega) hw
  apply hl
  have hs := (slope_scale_bound hw.smin hw.smax).1
  have hM : 250000 ≤ width (n+1) := by
    have hx : (1000:ℝ) ≤ h := by exact_mod_cast hh
    nlinarith [hw.toWindow.square.2.1]
  have ht : 2000000 ≤ slopeScale (K^2)*width (n+1) := by
    linarith only [mul_le_mul hs hM (by norm_num) (by linarith)]
  have hb := abs_le.mp (hu hr)
  have hv := win_negative hk (by omega) hc
  unfold adjustment scaled at hb
  rw [abs_le]
  constructor
  · rcases hd with hd|hd
    · have hf := (close_iff hk hm (by omega) hc).mp hd
      have hx : -1.5 ≤ observed (K^2) (n+1) h := by linarith only [hf,(exp_scale hk hm).2]
      by_contra! hneg
      linarith only [mul_le_mul_of_nonneg_left hneg.le (show 0 ≤ slopeScale (K^2)*width (n+1)
        by linarith),ht,hx,hb]
    · rw [residual_eq hk, Nat.cast_succ]
      linarith only [mul_nonneg (sq_nonneg K) (sub_nonneg.mpr hd.le)]
  · by_contra! hpos
    linarith only [mul_le_mul ht hpos.le (by norm_num) (by linarith),hb,hv]

lemma early_close (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) (he : (n:ℝ)+1 < x (K^2) h) : Close h n := by
  have hd := (narrow hk hm hh hc (.inr he)).1
  have hs := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
  have hp : 0 ≤ scaled (K^2) (n+1) h := by
    rw [scaled,residual_eq hk,Nat.cast_succ]
    exact mul_nonneg (width_pos _).le (mul_nonneg (sq_nonneg K) (sub_nonneg.mpr he.le))
  apply (close_iff hk hm (by omega) hc).mpr
  unfold adjustment at hd
  linarith only [hd,mul_nonneg (show 0 ≤ slopeScale (K^2) by linarith) hp,(exp_scale hk hm).1]

lemma close_range (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Close h n) :
    -0.14 / X h ≤ x (K^2) h - ((n:ℝ)+1) ∧ x (K^2) h - ((n:ℝ)+1) ≤ 0.18 / X h := by
  have hd := narrow hk hm hh hc.1 (.inl hc)
  have hv := win_negative hk (by omega) hc.1
  have hf := (close_iff hk hm (by omega) hc.1).mp hc
  have he := cross_region hk hm (by omega) hc.1
  obtain ⟨hw,hr⟩ := switch_estimates hk hm (by omega) he
  have hs := (slope_scale_bound hw.smin hw.smax).1
  have hx : X h ≤ K^2*width (n+1) := by
    have hq := (precise_shift hk hm).2
    have ht := hw.smin
    unfold sLo at ht
    unfold qHi at hq
    unfold residual at hr
    unfold width X
    linarith only [ht,hq,(abs_le.mp hr).2]
  have ha : 8*X h ≤ slopeScale (K^2)*(K^2*width (n+1)) :=
    mul_le_mul hs hx (Xpos h).le (by linarith)
  unfold adjustment scaled at hd
  rw [residual_eq hk, Nat.cast_succ] at hd
  rw [div_le_iff₀ (Xpos h), le_div_iff₀ (Xpos h)]
  constructor
  · by_contra! hbad
    have ht : x (K^2) h - ((n:ℝ)+1) ≤ 0 :=
      (neg_of_mul_neg_left (hbad.trans (by norm_num)) (Xpos h).le).le
    linarith only [hd,hf,(exp_scale hk hm).2,mul_le_mul_of_nonpos_right ha ht,hbad]
  · by_contra! hbad
    have ht : 0 ≤ x (K^2) h - ((n:ℝ)+1) :=
      (pos_of_mul_pos_left (lt_trans (by norm_num) hbad) (Xpos h).le).le
    linarith only [hd,hv,mul_le_mul_of_nonneg_right ha ht,hbad]
end HeightSwitch.Discrete

namespace HeightSwitch.Discrete
open Real Endpoints OMA.S_oeis_a259899

lemma strip_det {A B C a b c : ℝ} (ha : 0 < A) (hab : A < B) (hbc : B < C)
    (hr : C ≤ 4*A)
    (h₁ : -0.14/A ≤ a ∧ a ≤ 0.18/A) (h₂ : -0.14/B ≤ b ∧ b ≤ 0.18/B)
    (h₃ : -0.14/C ≤ c ∧ c ≤ 0.18/C) :
    |(C-A)*b - (C-B)*a - (B-A)*c| < 1 := by
  have bounds {x y : ℝ} (hx : A ≤ x) (hy : -0.14/x ≤ y ∧ y ≤ 0.18/x) :
      -0.14/A ≤ y ∧ y ≤ 0.18/A := by
    refine ⟨le_trans ?_ hy.1,hy.2.trans (div_le_div_of_nonneg_left (by norm_num) ha hx)⟩
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) ha hx)
  have ht {x u : ℝ} (hx : -0.14/A ≤ x ∧ x ≤ 0.18/A) (hu : 0 ≤ u) :
      u*(-0.14/A) ≤ u*x ∧ u*x ≤ u*(0.18/A) :=
    ⟨mul_le_mul_of_nonneg_left hx.1 hu,mul_le_mul_of_nonneg_left hx.2 hu⟩
  have he := ht h₁ (sub_nonneg.mpr hbc.le)
  have hf := ht (bounds hab.le h₂) (sub_nonneg.mpr (hab.trans hbc).le)
  have hg := ht (bounds (hab.trans hbc).le h₃) (sub_nonneg.mpr hab.le)
  have h : C/A ≤ 4 := (div_le_iff₀ ha).mpr hr
  have h' := div_self ha.ne'
  simp only [div_eq_mul_inv] at he hf hg h h'
  rw [abs_lt]
  constructor <;> linarith only [he,hf,hg,h,h']

variable {K : ℝ} {i j k u v w : ℕ}

noncomputable def before (s : ℝ) (h n : ℕ) : ℝ := x s h - ((n:ℝ)+1)

lemma line (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Close i u) (hj : Close j v) (hk' : Close k w)
    (hl : 1000 ≤ i) (hij : i < j) (hjk : j < k) (hu : k+2 ≤ 2*(i+2)) :
    (X k-X i)*before (K^2) j v =
      (X k-X j)*before (K^2) i u + (X j-X i)*before (K^2) k w := by
  have hX : X k ≤ 4*X i := by
    have he : (k:ℝ)+2 ≤ 2*(i+2) := by exact_mod_cast hu
    unfold X
    linarith only [pow_le_pow_left₀ (by positivity) he 2]
  have det := strip_det (Xpos _) (Xmono hij) (Xmono hjk) hX
    (close_range hk hm hl hi) (close_range hk hm (by omega) hj)
    (close_range hk hm (by omega) hk')
  let t (h : ℕ) := ((h:ℤ)+2)^2
  let d := (t k-t i)*(-(v:ℤ)) + (t k-t j)*u + (t j-t i)*w
  have heq :
      (X k-X i)*before (K^2) j v - (X k-X j)*before (K^2) i u -
        (X j-X i)*before (K^2) k w = (d:ℝ) := by
    unfold before x X d t
    push_cast
    ring
  have hd : |(d:ℝ)| < 1 := by rw [← heq]; exact det
  have hz : |d| < 1 := by exact_mod_cast hd
  have he : d = 0 := by rw [abs_lt] at hz; omega
  rw [he,Int.cast_zero] at heq
  linarith only [heq]

lemma line_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : Close i u) (hj : Close j v) (hk' : Close k w)
    (hl : 1000 ≤ i) (hij : i < j) (hjk : j < k) (hu : k+2 ≤ 2*(i+2))
    (h₁ : before (K^2) i u ≤ 0) (h₂ : before (K^2) k w ≤ 0) :
    before (K^2) j v ≤ 0 := by
  have he := line hk hm hi hj hk' hl hij hjk hu
  apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr (Xmono (hij.trans hjk)))
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Xmono hjk).le) h₁)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Xmono hij).le) h₂)

lemma unique_cross {h : ℕ} (hh : 1 ≤ h) (hu : Cross h u) (hv : Cross h v) : u = v := by
  have step {a b : ℕ} (ha : Cross h a) (hb : Cross h b) : b ≤ a := by
    by_contra! hlt
    have h₁ := ha.1
    have h₂ := (sign_exact (a+1) h hh (by omega)).mp ha.2.2
    have h₃ := higher_later (a+1) b h hh (by omega) hlt h₂
    exact hb.2.1.not_gt ((sign_exact b h hh hb.1).mpr h₃)
  exact le_antisymm (step hv hu) (step hu hv)

lemma cross_bound (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 100 < i) (hc : Cross i u) : u ≤ (i+2)^2 := by
  have hl := hc.1
  have ht := mt (column_bounds hk hm u i (by omega) hl).1
    (mt (sign_exact u i (by omega) hl).mpr hc.2.1.not_gt)
  rw [boundary_le (sq_pos_of_pos hk)] at ht
  have he : (u:ℝ) ≤ ((i:ℝ)+2)^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_right (scale_bounds hk hm).1
      (Nat.cast_nonneg (α := ℝ) u), (shift_range hk hm).1,Nat.cast_nonneg (α := ℝ) u]
  exact_mod_cast he

lemma lift_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 100 < h)
    (H : ∀ t u v : ℕ, 1 ≤ t → Cross (stretch t h) u → Cross (stretch (t^2) h) v →
      Test h t n u v) : before (K^2) h n ≤ 0 := by
  rw [before,sub_nonpos]
  by_contra! hbad
  let d := x (K^2) h - ((n:ℝ)+1)
  have hd : 0 < d := sub_pos.mpr hbad
  obtain ⟨t,ht⟩ := exists_nat_gt (6/d)
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  have ht₁ : 1 ≤ t := by exact_mod_cast (show 0 < t by exact_mod_cast ht')
  obtain ⟨u,hu⟩ := cross_exists hk hm (hh.trans_le (stretch_ge ht₁ h))
  obtain ⟨v,hv⟩ := cross_exists hk hm
    (hh.trans_le (stretch_ge (one_le_pow₀ (n := 2) ht₁) h))
  have he := (abs_le.mp (samples hk hm hh ht₁ hu hv)).1
  have hf := test_real.mp (H t u v ht₁ hu hv)
  have hq : 6 < (t:ℝ)^2*d := by
    have ht₂ : (1:ℝ) ≤ t := by exact_mod_cast ht₁
    exact ((div_lt_iff₀ hd).mp ht).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith) hd.le)
  unfold d at hq
  linarith only [he,hf,hq]

instance (h n : ℕ) : Decidable (Cross h n) := by unfold Cross; infer_instance
instance (h n : ℕ) : Decidable (Close h n) := by unfold Close; infer_instance
instance (h t n u v : ℕ) : Decidable (Test h t n u v) := by unfold Test; infer_instance

def blockHeights (r : ℕ) : Finset ℕ :=
  (Finset.range (2^(r+1))).filter fun h =>
    1000 ≤ h ∧ (h+2).log2 = r ∧ ∃ n ∈ Finset.range ((h+2)^2+1), Close h n

def Target (r h : ℕ) : Prop :=
  h ∈ blockHeights r ∧
    ((∀ i ∈ blockHeights r, h ≤ i) ∨ (∀ i ∈ blockHeights r, i ≤ h))

lemma in_block (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ i) (hc : Close i u) : i ∈ blockHeights (i+2).log2 := by
  have ht := cross_bound hk hm (by omega) hc.1
  have he := Nat.lt_log2_self (n := i+2)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh,rfl,
    u,Finset.mem_range.mpr (by omega),hc⟩

lemma same_block {r : ℕ} (hi : i ∈ blockHeights r) (hj : j ∈ blockHeights r) :
    j+2 ≤ 2*(i+2) := by
  have he := ((Nat.log2_eq_iff (n := i+2) (by omega)).mp
    (Finset.mem_filter.mp hi).2.2.1).1
  have hf := ((Nat.log2_eq_iff (n := j+2) (by omega)).mp
    (Finset.mem_filter.mp hj).2.2.1).2
  rw [pow_succ] at hf
  omega

lemma two_targets {r : ℕ} (hi : Target r i) (hj : Target r j) (hk : Target r k)
    (hl : i < j) (hu : j < k) : False := by
  rcases hj.2 with ht|ht
  · exact hl.not_ge (ht i hi.1)
  · exact hu.not_ge (ht k hk.1)

def EndpointTests : Prop :=
  ∀ r h n : ℕ, Target r h → Cross h n → ∀ t u v : ℕ, 1 ≤ t →
    Cross (stretch t h) u → Cross (stretch (t^2) h) v → Test h t n u v

lemma block_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : EndpointTests) (hh : 1000 ≤ j) (hc : Close j v) :
    before (K^2) j v ≤ 0 := by
  let r := (j+2).log2
  let T := blockHeights r
  have hj : j ∈ T := in_block hk hm hh hc
  have ht : T.Nonempty := ⟨j,hj⟩
  let i := T.min' ht
  let k := T.max' ht
  have hi : i ∈ T := T.min'_mem ht
  have hk' : k ∈ T := T.max'_mem ht
  have tm : Target r i := ⟨hi,.inl (fun b hb => T.min'_le b hb)⟩
  have tM : Target r k := ⟨hk',.inr (fun b hb => T.le_max' b hb)⟩
  obtain ⟨hl,_,u,_,hu⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨hr,_,w,_,hw⟩ := (Finset.mem_filter.mp hk').2
  rcases lt_or_eq_of_le (T.min'_le _ hj) with h₁|h₁
  · rcases lt_or_eq_of_le (T.le_max' _ hj) with h₂|h₂
    · exact line_safe hk hm hu hc hw hl h₁ h₂ (same_block hi hk')
        (lift_test hk hm (by omega) (H _ _ _ tm hu.1))
        (lift_test hk hm (by omega) (H _ _ _ tM hw.1))
    · exact lift_test hk hm (by omega) (H r j v (h₂.symm ▸ tM) hc.1)
  · exact lift_test hk hm (by omega) (H r j v (h₁ ▸ tm) hc.1)
end HeightSwitch.Discrete

namespace HeightSwitch.Discrete
open Real Endpoints OMA.S_oeis_a259899

theorem h2_iff_endpoint_tests : OMA.R_oeis_a259899_R2.H2 ↔ EndpointTests := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  constructor
  · intro H r h n he hc t u v ht hu hv
    have hh := (Finset.mem_filter.mp he.1).2.1
    exact (h2_iff_arithmetic.mp H) h t n u v (by omega) ht hc hu hv
  · intro H
    apply law_iff_h2.mp
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hle : x (K^2) h ≤ (n:ℝ)+1 := by
        by_contra! he
        have hu := block_safe hk hm H hh' (early_close hk hm hh' hc he)
        exact he.not_ge (sub_nonpos.mp hu)
      have hb := (upper_iff hk h n).mp hle
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)

end HeightSwitch.Discrete

namespace HeightSwitch.Extend
open Real Finset OMA.S_oeis_a259899

class Data where
  S : ℤ
  N : ℕ
  A : ℕ
  exponent : ℕ
  sl : ℤ
  su : ℤ
  ql : ℤ
  qu : ℤ
open Data

section
variable [Data]

class Precision : Prop where
  posS : 0 < S
  posN : 0 < N
  minA : 20 ≤ A
  fac : ((N:ℤ)+1)*S ≤ (Nat.factorial N:ℤ)*N
  small : 3*exponent ≤ (A+1)^2
  tail : 1000*((A:ℤ)+1)^10*S ≤ 2900^exponent

lemma S_pos [Precision] : (0:ℝ) < S := by exact_mod_cast Precision.posS
noncomputable section
structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Fits (b : Box) (u : ℝ) : Prop := b.lo ≤ u*(S:ℝ) ∧ u*(S:ℝ) ≤ b.hi

def whole (a : ℕ) : Box := ⟨a*S,a*S⟩

lemma Fits.whole (a : ℕ) : Fits (Extend.whole a) a := by simp [Fits, Extend.whole]

scoped instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
scoped instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
scoped instance : Sub Box := ⟨fun a b => a + (-b)⟩

def down (a b : ℤ) := a/b
def up (a b : ℤ) := -((-a)/b)
def shrink (a : Box) (b : ℕ) : Box := ⟨down a.lo b, up a.hi b⟩

def times (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lr := a.lo*b.hi
  let rl := a.hi*b.lo
  let rr := a.hi*b.hi
  ⟨down (min (min ll lr) (min rl rr)) S, up (max (max ll lr) (max rl rr)) S⟩

scoped instance : Mul Box := ⟨times⟩

variable {a b : Box} {x y : ℝ}

lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y) := by
  change Fits ⟨a.lo+b.lo,a.hi+b.hi⟩ _
  simp only [Fits, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x) := by
  change Fits ⟨-a.hi,-a.lo⟩ _
  simp only [Fits, Int.cast_neg, neg_mul, neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y) := ha.add hb.neg

omit [Data] in
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a := by
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast Int.ediv_mul_le a h.ne'

omit [Data] in
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  unfold up
  have h := down_le (-a) b hb
  unfold down at h
  push_cast at *
  linarith

lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n) := by
  have hh : (0:ℝ) < (n:ℤ) := by exact_mod_cast hn
  have he := down_le a.lo n hh
  have hf := le_up a.hi n hh
  rw [Int.cast_natCast] at he hf
  unfold Fits shrink
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨he.trans ha.1,ha.2.trans hf⟩

omit [Data] in
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v)) := by
  have H (t : ℝ) : min (t*u) (t*v) ≤ t*y ∧ t*y ≤ max (t*u) (t*v) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hu ht),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv ht)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv ht),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hu ht)⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨min_le_of_left_le ((H p).1.trans (mul_le_mul_of_nonneg_right hp hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hq hy).trans (H q).2)⟩
  · exact ⟨min_le_of_right_le ((H q).1.trans (mul_le_mul_of_nonpos_right hq hy)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hp hy).trans (H p).2)⟩

lemma Fits.mul [Precision] (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y) := by
  have hh := mul_corners ha.1 ha.2 hb.1 hb.2
  change Fits (times a b) _
  unfold Fits times
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    refine (down_le _ _ S_pos).trans ?_
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.1
  · apply le_of_mul_le_mul_right _ S_pos
    refine le_trans ?_ (le_up _ _ S_pos)
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.2

def powers (x : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => powers x n * x

lemma powers_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n) := by
  induction n with
  | zero => simpa [powers] using Fits.whole 1
  | succ n ih => rw [powers,pow_succ]; exact ih.mul hx

def seriesBox (x : Box) : ℕ → Box × Box
  | 0 => (whole 0, whole 1)
  | n+1 =>
    let b := seriesBox x n
    (b.1+b.2,shrink (b.2*x) (n+1))

lemma series_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial) := by
  induction n with
  | zero =>
    constructor
    · simpa [seriesBox] using Fits.whole 0
    · simpa [seriesBox] using Fits.whole 1
  | succ n ih =>
    rw [seriesBox,sum_range_succ]
    refine ⟨ih.1.add ih.2,?_⟩
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1:ℕ):ℝ),← div_div,
      ← div_mul_eq_mul_div]
    exact (ih.2.mul hx).div (n+1) (by omega)

def evBox (b : Box) := powers ((seriesBox (shrink (-b) 4) N).1 + ⟨-1,1⟩) 4

lemma series_accuracy [Precision] {v : ℝ} (hv : |v| ≤ 1) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range N, v^k/k.factorial) := by
  have hn := Precision.posN
  have he := Real.exp_bound hv (Precision.posN : 0 < N)
  have h : ((N:ℤ)+1)*S ≤ ((Nat.factorial N:ℤ)*N) := Precision.fac
  have hh : (((N:ℤ)+1):ℝ)*S ≤ (Nat.factorial N:ℝ)*N := by exact_mod_cast h
  have hi : |exp v - ∑ k ∈ range N, v^k/k.factorial| * S ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right he S_pos.le) ?_
    have h1 := pow_le_one₀ (abs_nonneg v) hv (n := N)
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) S_pos.le) ?_
    rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  rw [← abs_of_pos S_pos,← abs_mul,abs_le] at hi
  simpa [Fits] using hi

lemma ev_ok [Precision] {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s)) := by
  have hv : |-s/4| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have ht := (series_ok (hb.neg.div 4 (by decide)) N).1
  rw [Nat.cast_ofNat] at ht
  have he := powers_ok (ht.add (series_accuracy hv)) 4
  rwa [add_sub_cancel, ← exp_nat_mul,Nat.cast_ofNat,show 4*(-s/4) = -s by ring] at he
def baseB (x : Box) (a : ℕ) :=
  let z := powers (whole a) 2 * x
  powers (whole a) 2 * (whole 4*powers z 2-whole 12*z+whole 3) *
    powers (evBox x) (a^2)

def testB (x y : Box) (a : ℕ) :=
  let A := powers (whole a)
  let u := shrink (whole 5*x) 2 - y
  (shrink (whole 7) 2*A 2 +
    (-whole 15*u+x+shrink (whole 5) 2)*A 4 +
    (whole 20*x*u-(shrink (whole 19*powers x 2) 2+whole 15*x))*A 6 +
    (-whole 4*powers x 2*u-(shrink (whole 2*powers x 3) 3-whole 10*powers x 2))*A 8 +
    shrink (whole 2*powers x 4-whole 4*powers x 3) 3*A 10) *
    powers (evBox x) (a^2)

lemma ev_power [Precision] {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (powers (evBox b) (a^2)) (exp (-((a:ℝ)^2*s))) := by
  have he := powers_ok (ev_ok hb hs hs') (a^2)
  rwa [← exp_nat_mul,Nat.cast_pow,mul_neg] at he

lemma baseB_ok [Precision] {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a) := by
  have ha := powers_ok (Fits.whole a) 2
  have hz := ha.mul hx
  have hp := (((Fits.whole 4).mul (powers_ok hz 2)).sub ((Fits.whole 12).mul hz)).add
    (Fits.whole 3)
  have ht := (ha.mul hp).mul (ev_power hx hs hs' a)
  rw [baseTerm,leading,mul_comm (exp _),← mul_assoc]
  simpa only [Nat.cast_ofNat,pol,baseB] using ht

lemma testB_ok [Precision] {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a) := by
  have ha := powers_ok (Fits.whole a)
  have hz := powers_ok hx
  have hu := (((Fits.whole 5).mul hx).div 2 (by decide)).sub hy
  have h1 := ((Fits.whole 7).div 2 (by decide)).mul (ha 2)
  have h2 := (((((Fits.whole 15).neg.mul hu).add hx).add
    ((Fits.whole 5).div 2 (by decide)))).mul (ha 4)
  have h3 := ((((Fits.whole 20).mul hx).mul hu).sub
    ((((Fits.whole 19).mul (hz 2)).div 2 (by decide)).add ((Fits.whole 15).mul hx))).mul (ha 6)
  have h4 := ((((Fits.whole 4).neg.mul (hz 2)).mul hu).sub
    ((((Fits.whole 2).mul (hz 3)).div 3 (by decide)).sub
      ((Fits.whole 10).mul (hz 2)))).mul (ha 8)
  have h5 := ((((Fits.whole 2).mul (hz 4)).sub
    ((Fits.whole 4).mul (hz 3))).div 3 (by decide)).mul (ha 10)
  have ht := ((((h1.add h2).add h3).add h4).add h5).mul (ev_power hx hs hs' a)
  rw [test_eq]
  simpa only [Nat.cast_ofNat,polyTest,testB] using ht

def firstBoxes (f : ℕ → Box) : ℕ → Box
  | 0 => whole 0
  | n+1 => firstBoxes f n + f (n+1)

lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1)) := by
  induction n with
  | zero => simpa [firstBoxes] using Fits.whole 0
  | succ n ih =>
    rw [firstBoxes,sum_range_succ]
    exact ih.add (by simpa only [Nat.cast_succ] using hf (n+1))


def leftS : Box := ⟨sl,sl⟩
def rightS : Box := ⟨su,su⟩
def betweenS : Box := ⟨sl,su⟩
def leftQ : Box := ⟨ql,ql⟩
def rightQ : Box := ⟨qu,qu⟩

def Valid : Prop :=
  (8*S ≤ 3*sl ∧ 4*sl ≤ 11*S) ∧ (8*S ≤ 3*su ∧ 4*su ≤ 11*S) ∧
  (3*S ≤ ql ∧ ql ≤ 4*S) ∧ (3*S ≤ qu ∧ qu ≤ 4*S) ∧
  (firstBoxes (baseB leftS) A).hi < -(10^15) ∧
  10^15 < (firstBoxes (baseB rightS) A).lo ∧
  10^15 < (firstBoxes (testB betweenS leftQ) A).lo ∧
  (firstBoxes (testB betweenS rightQ) A).hi < -(10^15)

instance : Decidable Valid := by unfold Valid; infer_instance

variable [Precision]

end
end
end HeightSwitch.Extend

namespace HeightSwitch.Extend
open Real Finset OMA.S_oeis_a259899 Data
noncomputable section
variable [Data] [Precision]

lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+(A+1))^10*exp (-(((j:ℝ)+(A+1))^2*s))) ≤ (1/(S:ℝ))*(1/2)^j := by
  have ha' : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ S_pos]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight exponent
    rw [← exp_nat_mul] at he
    have hex : 3*(exponent:ℝ) ≤ ((A:ℝ)+1)^2 := by exact_mod_cast Precision.small
    have hx : 1000*((A:ℝ)+1)^10*(S:ℝ) ≤ 2900^exponent := by exact_mod_cast Precision.tail
    have ht := hx.trans (he.trans (exp_le_exp.mpr
      (show (exponent:ℝ)*8 ≤ ((A:ℝ)+1)^2*s by
        linarith only [hex,mul_le_mul_of_nonneg_left hs (sq_nonneg ((A:ℝ)+1))])))
    rw [exp_neg]
    have hp := exp_pos (((A:ℝ)+1)^2*s)
    field_simp
    linarith only [ht]
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+(A+1) = j+(A+1)+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc (1/(S:ℝ))]
    let a := (j:ℝ)+(A+1)
    have ha : 21 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-((a+1)^2*s)) ≤ exp (-(a^2*s))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change 1000*((a+1)^10 * _) ≤ 1000*(a^10 * _) * _
    calc
      _ ≤ 1000*((5/4*a)^10 * (exp (-(a^2*s))/2900)) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^10*exp (-(a^2*s)) by positivity]

lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, ((A:ℝ)+1) ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g A + ⟨-2,2⟩) v := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+((A:ℝ)+1))) (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
    have he : HasSum (fun j : ℕ => f (((j+A : ℕ):ℝ)+1)) (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
      rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1))]
      convert! hf using 1
      ring
    apply he.congr_fun
    intro j
    push_cast
    congr 1
    ring
  have hgeo := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (1/(S:ℝ))
  have hx (j : ℕ) : |f ((j:ℝ)+((A:ℝ)+1))| ≤ 1/(S:ℝ)*(1/2)^j :=
    (hb _ (by simp)).trans (far_terms hs j)
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hgeo.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hgeo
  have hh : Fits ⟨-2,2⟩ (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
    norm_num [Fits]
    constructor
    · rw [← div_le_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hl ⊢
      linarith only [hl]
    · rw [← le_div_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hr ⊢
      linarith only [hr]
  simpa only [add_sub_cancel] using (first_ok hg A).add hh

lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) A + ⟨-2,2⟩) (-deriv heightDensity (√s)) := by
  have hp : 0 < s := by linarith
  have hh := base_general (sqrt_pos_of_pos hp)
  rw [sq_sqrt hp.le] at hh
  refine far_fit hs (baseTerm s) _ hh ?_ (baseB_ok hx (by linarith) (by linarith))
  intro a ha
  have hA : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  have hA' : 21 ≤ a := by linarith
  have ha' : 1 ≤ a := by linarith
  have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
  have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
  have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
  rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
    ← mul_assoc 1000]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ : a^2*s ≤ 3*a^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 0 ≤ a^2*s := by positivity
  rw [pol, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
    mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*s)), pow_nonneg (show 0 ≤ a by linarith) 4]

lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) A + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q)) := by
  have hp : 0 < s := by linarith
  have hc := (curvature_neg (show 2 ≤ s by linarith) (by linarith)).ne
  have hh : HasSum (fun j : ℕ => correctionTest s q ((j:ℝ)+1)) ((-curvature s)*(shiftQ s-q)) := by
    rw [show -curvature s*(shiftQ s-q) = (5*s/2-q)*(-curvature s) - bias s by
      unfold shiftQ; field_simp; ring]
    exact ((slope_sum hp).mul_left (5*s/2-q)).sub (bias_sum hp)
  refine far_fit hs _ _ hh ?_ (testB_ok hx hy (by linarith) (by linarith))
  intro a ha
  have hA : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  have hA' : 21 ≤ a := by linarith
  rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
  exact mul_le_mul_of_nonneg_right (poly_bound hs hs' hq hq' (by linarith : 3 ≤ a)) (exp_pos _).le

lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0 := by
  have hh : (x.hi:ℝ) < -(10^15) := by exact_mod_cast hu
  have he : s*S ≤ ((x.hi+2:ℤ):ℝ) := h.2
  push_cast at he
  exact neg_of_mul_neg_left (by linarith : s*S < 0) S_pos.le

lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s := by
  have hh : (10:ℝ)^15 < x.lo := by exact_mod_cast hu
  have he : ((x.lo + -2:ℤ):ℝ) ≤ s*S := h.1
  push_cast at he
  exact pos_of_mul_pos_left (by linarith : 0 < s*S) S_pos.le

def val (z : ℤ) : ℝ := z / (S:ℝ)

lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo) := by
  rw [Fits,val,div_mul_cancel₀ _ S_pos.ne',hb]
  exact ⟨le_rfl,le_rfl⟩

lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4 := by
  have hl : 8*(S:ℝ) ≤ 3*(z:ℝ) := by exact_mod_cast h.1
  have hu : 4*(z:ℝ) ≤ 11*(S:ℝ) := by exact_mod_cast h.2
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  constructor <;> linarith

lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4 := by
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  exact_mod_cast h

theorem fine_bounds (hv : Valid) {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2)) := by
  obtain ⟨hslo,hshi,hqlo,hqhi,h₁,h₂,h₃,h₄⟩ := hv
  have hd := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  have hl := val_s (z := leftS.lo) hslo
  have hr := val_s (z := rightS.lo) hshi
  have ha : √(val leftS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hb : √(val rightS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hs : Fits betweenS (K^2) := by
    change (leftS.lo:ℝ) ≤ K^2*S ∧ K^2*S ≤ (rightS.lo:ℝ)
    rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
    change val leftS.lo ≤ K^2 ∧ K^2 ≤ val rightS.lo
    constructor
    · rw [← show √(val leftS.lo) ≤ K ↔ val leftS.lo ≤ K^2 by
        rw [sqrt_le_iff,and_iff_right hk.le]]
      by_contra! h
      have he := slope_strict (scale_range hk hm) ha h
      rw [hd] at he
      linarith only [neg_of_cert (base_eval (val_ok leftS rfl) hl.1 hl.2) h₁,he]
    · rw [← le_sqrt hk.le (by linarith : 0 ≤ val rightS.lo)]
      by_contra! h
      have he := slope_strict hb (scale_range hk hm) h
      rw [hd] at he
      linarith only [pos_of_cert (base_eval (val_ok rightS rfl) hr.1 hr.2) h₂,he]
  refine ⟨hs,?_⟩
  have hq := val_q (z := leftQ.lo) hqlo
  have hq' := val_q (z := rightQ.lo) hqhi
  obtain ⟨hs₁,hs₂⟩ := scale_refined hk hm
  have hp := neg_pos.mpr (scale_curv hk hm)
  change (leftQ.lo:ℝ) ≤ shiftQ (K^2)*S ∧ shiftQ (K^2)*S ≤ (rightQ.lo:ℝ)
  rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
  change val leftQ.lo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ val rightQ.lo
  constructor
  · have hl' := pos_of_cert (test_eval hs (val_ok leftQ rfl) hs₁ hs₂ hq.1 hq.2) h₃
    exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right hl' hp.le))
  · have hr' := neg_of_cert (test_eval hs (val_ok rightQ rfl) hs₁ hs₂ hq'.1 hq'.2) h₄
    exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right hr' hp.le))

end
end HeightSwitch.Extend

namespace HeightSwitch.Extend
open Real Finset OMA.S_oeis_a259899 Data
open HeightSwitch.Lattice (Step clearRun clearRun_spec excluded Threat threat_of_small mul_interval)
noncomputable section
variable [Data] [Precision]
def initial : Step := ⟨S.toNat,sl.toNat,0,1,1,0,1⟩

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*sl-M*S) 0 * (B:ℤ)^2

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*su-M*S) 0 * (B:ℤ)^2

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)^2
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B^2 < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if c.last < A then scan c.next A j
    else if band A c.last c.num c.den c.inv then scan c.next (c.last+1) j
    else A


def limit (fuel : ℕ) := scan initial 103 fuel

lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False := by
  let D := 2*(A:ℤ)^2
  let l := -((-lower p M B)/S)
  let m := ((D*upper p M B+p*S)/(D*S)+1-l).toNat
  let d := (p:ℤ)*L^2-M*n
  have hp : (0:ℤ) < S := by exact_mod_cast S_pos
  have hd : 0 < D := by dsimp [D]; positivity
  change (decide (B^2 < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lower p M B ∧
    D*upper p M B+p*S < (l+m)*D*S) && clearRun A B M v l m) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hM,hv,ha,hb⟩,hc⟩ := ht
  have hd1 : l ≤ d := by
    have hu : l-1 < d := lt_of_mul_lt_mul_right (ha.trans_le h₁) hp.le
    exact Int.sub_one_lt_iff.mp hu
  have hd2 : d < l+m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd hp).le
    rw [← mul_assoc (l+m:ℤ),show d*(D*S) = D*(d*S) by ring]
    exact lt_of_le_of_lt h₂ hb
  exact excluded hl hr hM hv (clearRun_spec hc d hd1 hd2)

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast hn.trans (Nat.pow_le_pow_left hr 2)
  have ha : (A:ℝ)^2 ≤ (L:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₁ := mul_interval
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 hp) (le_refl ((M:ℝ)*S)))
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.2 hp) (le_refl ((M:ℝ)*S)))
    (Nat.cast_nonneg (α := ℝ) n) hn'
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hq.1 hp) h₁.1
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left hq.2 hp) h₁.2
  have h₄ : 2*(A:ℝ)^2*((L:ℝ)^2-s*n-q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr0.le) hr1
  dsimp only [betweenS] at h₂ h₃
  have hS := S_pos
  apply band_impossible (n := n) hA hl hr ht
  · rw [← Int.cast_le (R := ℝ),lower]
    push_cast
    linear_combination h₂ + (p:ℝ)*(S:ℝ)*hr0.le
  · rw [← Int.cast_le (R := ℝ),upper]
    push_cast
    linear_combination 2*(A:ℝ)^2*h₃ + (p:ℝ)*(S:ℝ)*h₄

lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L := by
  induction fuel generalizing c A with
  | zero => rw [scan] at hr; exact (hr.not_ge hl).elim
  | succ j ih =>
    rw [scan] at hr
    split at hr
    · exact ih c.next A hA hl hr
    · split at hr
      · rename_i ht
        rcases le_or_gt L c.last with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim

variable (hv : Valid) (fuel : ℕ)
include hv

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < (limit fuel)) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hv hk hm
  unfold limit at hu
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  exact le_of_not_gt (fun ht => scan_safe hs hq initial 103 fuel (h+2)
    (by decide) hl hu (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < (limit fuel)) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hv fuel hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < ((limit fuel):ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n := by
  have hp := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  obtain ⟨hl,hr⟩ := all_rows hk hm n hn
  refine le_antisymm ?_ hl
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  let h := modalHeight n - 1
  have he : (h:ℤ) < modalHeight n := by unfold h; omega
  have hf := floor_boundary (q := shiftQ (K^2)) hp n h (by positivity)
  have hg := (floor_boundary (q := shiftQ (K^2)) hp (n+1) h (by positivity)).mpr (he.trans_le hr)
  have hs := ((boundary_le hp _ _).mp hg).trans_lt hu
  have hlim : h+2 < (limit fuel) := by
    have ht : (h:ℝ)+2 < (limit fuel) := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hs
    exact_mod_cast ht
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hv fuel hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith [(scale_bounds hk hm).1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega

theorem certify {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (hc : 3*N+7 < (limit fuel)^2)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hv fuel hk hm n hn ?_⟩
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hx : 3*(N:ℝ)+7 < (limit fuel:ℝ)^2 := by exact_mod_cast hc
  have ht : (n:ℝ) ≤ N := by exact_mod_cast hu
  rw [Nat.cast_succ] at he ⊢
  linarith only [ht,hx,he,hq.2]
end
end HeightSwitch.Extend


namespace HeightSwitch.Extend.Big
def a0 : ℕ := 2679969859528661318968482068934634562079521416020698206308865265236834541836041029329383070380982915077932305098550171825487074761662754934844554453986673182983511847151824975652592449024699130409507295832009018103515349479227331882224030174470503860357442077598363755163079357484362934216956266969416618003936178853146240028450312375977485780675111205752155760701437787845839279779550505065039293085871295826256716991187974193346242719968970219345132686127214687352694241635855934800997901882226389974309519896753335825277304595205369794130514115964920893669250584434776633550365084295700197740345619405094566342407819073414544436086689038998307533758323690800257144941025768002855041458520586771422651299636774291457184551473013576308333218560365077893149353047752632003341023113148604007922687518961813458318364286910933613538566838008247728969685577639632025290849117076723842523165959407242462465327734548332526864318504273054067425055138061623049612545492697234266967554169310433078470206070165271723951860157577317891579022721823754287711684998236500029092283630582866891540522801006296029930062931450049108326153115363924820474600176033588082146332487273013601632203636306383453465670044213161313269560456951067382146981575069484390273432840372763539910322484563555553197042965314960490491393783984175995743525253292095620892908246041068198647104037942136156407988350430425237385602945960953455730207640662188609772885344618539699205052117156738454824442920016115590622584164981094523007979317396211627305253955206777803912742080191567450104425985247545660148636472807588950157436711578894010418795172821518633010015603845775526116067034460462446849229806455826590377632241961753802423078147633368742577430982446477668424068068675528277360881617684100940053318960602536513397348294072626540334522132734434264541343346707216343047460938247827229579456937432617945939645984387152358358087968686393862634856170309780610639204004483041259601641416287452454195974254419573323043935911419773253644252103481824416457294600760313722508079666831940935941426352384456
def b0 : ℕ := 35934147640689834124489890504675840357748729485387611967898599838661336531813703504629509415059089431063203943830214930180350670090031076459922946664606555136042278676811368479793547385087902805633941832777705347959886266327089588261927560940277154170432567407069966516483595306508484330429728323954376538904948805085652624247545364551140793442893655488354096502095620087835497172323016561607745895838676484560025014708471331351990867110603627149522681177431267981163629549782841374653988938440440106612511378306874246245646836508464889363878769252167318537727900814725083839607960432225310837264867256834399618297452861973583211772657477284393892879743367805885355418286779805440878165872415803028143149909625314135187756521262310706424434500868337171699777942081549315544542532436753396712812583327690215857408062338474766722231073316956175576800187176702350281595188627189824149523518336087833068306809324051674578684620926646209603384068500045805831524255449665065189073369882223427146648063851522854324458621326137038301459688639261090428130751299239358856722308915001315511760422877884357242878804782360607710135381315316332667732506173601603344631513503190726262991468780331393133605908223119214056064224641571785536232530606421539861611272428274891636147889283218850679885575405866082632260223350913655808840899366284739952795749778237394905932898257762835224352830288642608912082033985633676048242835058246837326723281606730093051417341991513186902163132964257833608854897430014725848470214266581391252973834043879660356269836843574757502919519239832719551234711903313762293740223136331150371216686176510648224938700625470547979021378316375747730909544122508478302759657608380902109176092851166680537470469104696229371083961418872499073032362887935508594595872647168877918932613255429915017704587994760497861693876407863562775335581770479379652227532623645331386652824030266987250378505720803235141575185705269523817304767207178342297288827580620937531005999587197765821449527476452432743182670111288855895114782486278810885115663148308113395406192


local instance config : Data where
  S := (10^210)^10
  N := 850
  A := 44
  exponent := 675
  sl := (a0-1:ℤ)*10^36
  su := (a0+2:ℤ)*10^36
  ql := (b0-1:ℤ)*10^44
  qu := (b0+2:ℤ)*10^44

set_option maxRecDepth 100000 in
local instance quality : Precision := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem valid : Valid := by decide +kernel
end HeightSwitch.Extend.Big

namespace HeightSwitch.Extend.Fast
open Finset OMA.S_oeis_a259899
open HeightSwitch.Lattice (Step Threat threat_of_small mul_interval)
open Data

def bit (m b x : ℕ) : Bool := decide ((b / 2^(x%m))%2 = 1)
def full (m b : ℕ) : Bool := (List.range m).all fun v => bit m b (v^2)

lemma square_bit {m b : ℕ} (hm : 0 < m) (hf : full m b = true) (L : ℕ) :
    bit m b (L^2) = true := by
  unfold full at hf
  have hu := List.all_eq_true.mp hf (L%m) (List.mem_range.mpr (Nat.mod_lt L hm))
  have hh : (L%m)^2 % m = L^2 % m := by simp [pow_two,Nat.mul_mod_mod,Nat.mod_mul_mod]
  simpa only [bit,hh] using hu

def masks (x : ℕ) :=
  bit 64 144680414395695635 x &&
  bit 63 288872697407275667 x &&
  bit 55 615814660213299 x &&
  bit 221 1902691931378299041757545416576313148667104431336290058356702519827 x &&
  bit 19 199411 x &&
  bit 23 340831 x &&
  bit 29 332473075 x &&
  bit 31 303908791 x &&
  bit 37 96068509339 x

lemma square_masks (L : ℕ) : masks (L^2) = true := by
  simp only [masks,Bool.and_eq_true]
  repeat' first | constructor | exact square_bit (by decide) (by decide +kernel) L

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  if k < A ∨ B < k then true else
    !(masks k)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [clearRun,Bool.and_eq_true] at ht
    rcases lt_or_eq_of_le (show u ≤ d+j by omega) with h|rfl
    · exact ih ht.1 h
    · exact ht.2

lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False := by
  have hp : v*p ≡ 1 [ZMOD (M:ℤ)] := hv
  have ht : (p:ℤ)*(L:ℤ)^2-M*n ≡ (p:ℤ)*(L:ℤ)^2 [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_sub_cancel]
    exact dvd_mul_right _ _
  have heq : v*(p*(L:ℤ)^2-M*n) ≡ (L:ℤ)^2 [ZMOD (M:ℤ)] := by
    apply (ht.mul_left v).trans
    rw [← mul_assoc]
    simpa using hp.mul_right ((L:ℤ)^2)
  have hb := hr
  have hlt : (L:ℤ)^2 < M := by exact_mod_cast hb.trans_lt hM
  have hval : (v*(p*(L:ℤ)^2-M*n)%M).toNat = L^2 := by
    rw [heq, Int.emod_eq_of_lt (by positivity) hlt,← Int.natCast_pow,Int.toNat_natCast]

  simp only [clearAt,hval,hl.not_gt,hr.not_gt,or_self,if_false,square_masks,Bool.not_true,
    Bool.false_eq_true] at he


noncomputable section
variable [Data] [Precision]
def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*sl-M*S) 0 * (B:ℤ)

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*su-M*S) 0 * (B:ℤ)

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if (c.den-1) < A then scan c.next A j
    else if band A (c.den-1) c.num c.den c.inv then scan c.next ((c.den-1)+1) j
    else A


def limit (fuel : ℕ) := scan initial (103^2) fuel

lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False := by
  let D := 2*(A:ℤ)
  let l := -((-lower p M B)/S)
  let m := ((D*upper p M B+p*S)/(D*S)+1-l).toNat
  let d := (p:ℤ)*L^2-M*n
  have hp : (0:ℤ) < S := by exact_mod_cast S_pos
  have hd : 0 < D := by dsimp [D]; positivity
  change (decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lower p M B ∧
    D*upper p M B+p*S < (l+m)*D*S) && clearRun A B M v l m) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hM,hv,ha,hb⟩,hc⟩ := ht
  have hd1 : l ≤ d := by
    have hu : l-1 < d := lt_of_mul_lt_mul_right (ha.trans_le h₁) hp.le
    exact Int.sub_one_lt_iff.mp hu
  have hd2 : d < l+m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd hp).le
    rw [← mul_assoc (l+m:ℤ),show d*(D*S) = D*(d*S) by ring]
    exact lt_of_le_of_lt h₂ hb
  exact excluded hl hr hM hv (clearRun_spec hc d hd1 hd2)

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hn.trans hr
  have ha : (A:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast hl
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₁ := mul_interval
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 hp) (le_refl ((M:ℝ)*S)))
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.2 hp) (le_refl ((M:ℝ)*S)))
    (Nat.cast_nonneg (α := ℝ) n) hn'
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hq.1 hp) h₁.1
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left hq.2 hp) h₁.2
  have h₄ : 2*(A:ℝ)*((L:ℝ)^2-s*n-q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr0.le) hr1
  dsimp only [betweenS] at h₂ h₃
  have hS := S_pos
  apply band_impossible (n := n) hA hl hr ht
  · rw [← Int.cast_le (R := ℝ),lower]
    push_cast
    linear_combination h₂ + (p:ℝ)*(S:ℝ)*hr0.le
  · rw [← Int.cast_le (R := ℝ),upper]
    push_cast
    linear_combination 2*(A:ℝ)*h₃ + (p:ℝ)*(S:ℝ)*h₄

lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L := by
  induction fuel generalizing c A with
  | zero => rw [scan] at hr; exact (hr.not_ge hl).elim
  | succ j ih =>
    rw [scan] at hr
    split at hr
    · exact ih c.next A hA hl hr
    · split at hr
      · rename_i ht
        rcases le_or_gt (L^2) (c.den-1) with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim

end
end HeightSwitch.Extend.Fast

namespace HeightSwitch.Extend.Fast
open Real Finset OMA.S_oeis_a259899 Data
open HeightSwitch.Lattice (threat_of_small)
noncomputable section
variable [Data] [Precision]
variable (hv : Valid) (fuel : ℕ)
include hv

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : (h+2)^2 < (limit fuel)) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hv hk hm
  unfold limit at hu
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  exact le_of_not_gt (fun ht => scan_safe hs hq initial (103^2) fuel (h+2)
    (by decide) (Nat.pow_le_pow_left hl 2) hu (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : (h+2)^2 < (limit fuel)) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hv fuel hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < ((limit fuel):ℝ)) :
    (modalHeight n:ℤ) = guess (K^2) n := by
  have hp := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  obtain ⟨hl,hr⟩ := all_rows hk hm n hn
  refine le_antisymm ?_ hl
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  let h := modalHeight n - 1
  have he : (h:ℤ) < modalHeight n := by unfold h; omega
  have hf := floor_boundary (q := shiftQ (K^2)) hp n h (by positivity)
  have hg := (floor_boundary (q := shiftQ (K^2)) hp (n+1) h (by positivity)).mpr (he.trans_le hr)
  have hs := ((boundary_le hp _ _).mp hg).trans_lt hu
  have hlim : (h+2)^2 < limit fuel := by exact_mod_cast hs
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hv fuel hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith [(scale_bounds hk hm).1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega

theorem certify {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (hc : 3*N+7 < (limit fuel))
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hv fuel hk hm n hn ?_⟩
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hx : 3*(N:ℝ)+7 < (limit fuel:ℝ) := by exact_mod_cast hc
  have ht : (n:ℝ) ≤ N := by exact_mod_cast hu
  rw [Nat.cast_succ] at he ⊢
  linarith only [ht,hx,he,hq.2]
end
end HeightSwitch.Extend.Fast

namespace HeightSwitch.Extend.Fast
open OMA.S_oeis_a259899
attribute [local instance] Big.config Big.quality
set_option maxRecDepth 140000 in
set_option maxHeartbeats 16000000 in
lemma covered : 4*10^1000 < limit 1921 := by decide +kernel
end HeightSwitch.Extend.Fast

namespace HeightSwitch.Extend.Fast
open OMA.S_oeis_a259899
attribute [local instance] Big.config Big.quality

theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^1000) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n+shiftQ (K^2)) - 1⌋ :=
  certify Big.valid 1921 hk hm (lt_trans (by decide +kernel : 3*10^1000+7 < 4*10^1000) covered) n hn hu

theorem h2_through_1000 :
    ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
      ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  intro K hk hm
  refine ⟨shiftQ (K^2), -1,fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using certified_1000 hk hm n hn hu
end HeightSwitch.Extend.Fast


namespace HeightSwitch.Runs
open OMA.S_oeis_a259899 Threshold
noncomputable section

def Y (n : ℕ) : ℤ := (((modalHeight n - 1 : ℕ) : ℤ) + 2)^2
def R (s : ℝ) (n : ℕ) : ℝ := Y n - s*n - shiftQ s
def Small (s : ℝ) (n : ℕ) : Prop := 0 < n ∧ 0 < R s n ∧ n * R s n < 0.105

lemma miss_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (hn : 1 ≤ n) (he : (modalHeight n:ℤ) ≠ guess (K^2) n) :
    Small (K^2) n := by
  let h := modalHeight n - 1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h + 2 at hl
  change n = previous (K^2) h at hp
  have hg : grid (K^2) h < 0.105 := by
    by_contra! hbad
    have hcut := edge_bounds.2.2.2
    have ht := (sharp_late hk hm hl tight_cert).2 (by linarith only [hcut,hbad])
    have hw := (late_iff hk hm (by omega : 100 < h)).mp ht
    rw [←hp] at hw
    have hi : modalHeight n = h + 1 := by unfold h at *; omega
    have hstrict := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hstrict
    exact hstrict.not_ge hw
  obtain ⟨_,hr,_,hres,_⟩ := grid_facts hk hm h (by omega)
  rw [←hp] at hres
  have heq : R (K^2) n = residual (K^2) n h := by simp [R,Y,residual,h]
  have hpos := mul_pos (sq_pos_of_pos hk) hr
  refine ⟨hn,heq.symm ▸ (hres.symm ▸ hpos : 0 < residual (K^2) n h),?_⟩
  rw [heq,hres,mul_left_comm,← mul_assoc]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hr.le) hg
  unfold residual at hres
  linarith only [hres, hpos, (sharp_shift hk hm).1]

lemma numeric {B C t d u v w : ℝ}
    (hB : 0 < B) (hC : 0 < C) (ht : 0 < t) (hd : 0 < d)
    (hB' : B ≤ 4) (hC' : C ≤ 1-t/4) (ht' : t ≤ 3) (hd' : d ≤ 3/4)
    (hBd : B ≤ 1+4*d)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hu' : u < 0.105) (hv' : v < 0.105) (hw' : w < 0.105)
    (z : ℤ) (hz : (z:ℝ) = B*t*u+C*d*w-(t+d)*v) :
    z = 0 ∨ (z = 1 ∧ 2 < B ∧ 0.08 < u ∧ v < 0.08) := by
  have hc : C ≤ 1 := by linarith
  have hc' : 0 ≤ 1-t/4 := hC.le.trans hC'
  have ht₁ : C*d*w ≤ 1*(3/4)*0.105 := by gcongr
  have ht₂ : B*t*u ≤ 4*3*0.105 := by gcongr
  have ht₃ : (t+d)*v ≤ (3+3/4)*0.105 := by gcongr
  have hpos : 0 < (t+d)*v := by positivity
  have hl : (-1:ℤ) < z := by
    have he : (-1:ℝ) < z := by
      linarith only [hz, ht₃, show 0 < B*t*u by positivity, show 0 < C*d*w by positivity]
    exact_mod_cast he
  have hr : z < (2:ℤ) := by
    have he : (z:ℝ) < 2 := by linarith only [hz,ht₁,ht₂,hpos]
    exact_mod_cast he
  by_cases h : z = 0
  · exact Or.inl h
  have he : z = 1 := by omega
  rw [he,Int.cast_one] at hz
  refine Or.inr ⟨he,?_,?_,?_⟩
  · by_contra! hf
    have hh : B*t*u ≤ 2*3*0.105 := by gcongr
    linarith only [hz,ht₁,hh,hpos]
  · by_contra! hf
    have hh : B*t*u ≤ 4*t*0.08 := by gcongr
    have hj : C*d*w ≤ (1-t/4)*(3/4)*0.105 := by gcongr
    linarith only [hz,hh,hj,hpos,ht']
  · by_contra! hf
    have hh : B*t*u ≤ (1+4*d)*t*0.105 := by gcongr
    have hj : C*d*w ≤ (1-t/4)*d*0.105 := by gcongr
    have hm : (t+d)*0.08 ≤ (t+d)*v := by gcongr
    have hk : d*t ≤ (3/4)*3 := by gcongr
    linarith only [hz,hh,hj,hm,hk,hd',ht']

def det (a b c : ℕ) : ℤ :=
  ((b:ℤ)-a)*(Y c-Y b)-((c:ℤ)-b)*(Y b-Y a)

lemma det_eq (s : ℝ) (a b c : ℕ) :
    (det a b c:ℝ) = ((c:ℝ)-b)*R s a + ((b:ℝ)-a)*R s c - ((c:ℝ)-a)*R s b := by
  unfold det R
  push_cast
  ring

lemma triple {s : ℝ} {a b c : ℕ} (ha : Small s a) (hb : Small s b) (hc : Small s c)
    (hab : a < b) (hbc : b < c) (hba : b ≤ 4*a) (hcb : c ≤ 4*b) :
    det a b c = 0 ∨ (det a b c = 1 ∧ 2*a < b ∧
      0.08 < a * R s a ∧ b * R s b < 0.08) := by
  have A : (0:ℝ) < a := by exact_mod_cast ha.1
  have B : (0:ℝ) < b := by exact_mod_cast hb.1
  have C : (0:ℝ) < c := by exact_mod_cast hc.1
  have H : (a:ℝ) < b := by exact_mod_cast hab
  have J : (b:ℝ) < c := by exact_mod_cast hbc
  have H' : (b:ℝ) ≤ 4*a := by exact_mod_cast hba
  have J' : (c:ℝ) ≤ 4*b := by exact_mod_cast hcb
  have h₁ : (b:ℝ)/c ≤ 1-((c:ℝ)-b)/b/4 := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr J.le) (sub_nonneg.mpr J')]
  have h₂ : (b:ℝ)/a ≤ 1+4*(((b:ℝ)-a)/b) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr H.le) (sub_nonneg.mpr H')]
  have h₃ : ((c:ℝ)-b)/b ≤ 3 := by rw [div_le_iff₀ B]; linarith
  have h₄ : ((b:ℝ)-a)/b ≤ 3/4 := by rw [div_le_iff₀ B]; linarith
  have hx := numeric (by positivity) (by positivity) (div_pos (sub_pos.mpr J) B)
    (div_pos (sub_pos.mpr H) B) ((div_le_iff₀ A).mpr H') h₁ h₃ h₄ h₂
    (mul_pos A ha.2.1) (mul_pos B hb.2.1) (mul_pos C hc.2.1)
    ha.2.2 hb.2.2 hc.2.2 (det a b c) (by rw [det_eq s]; field_simp; ring)
  rcases hx with h|⟨h,h',h''⟩
  · exact Or.inl h
  · have hh := (lt_div_iff₀ A).mp h'
    exact Or.inr ⟨h,by exact_mod_cast hh,h''⟩

theorem four {s : ℝ} {a b c z : ℕ} (ha : Small s a) (hb : Small s b)
    (hc : Small s c) (hz : Small s z) (hab : a < b) (hbc : b < c) (hcz : c < z)
    (hba : b ≤ 4*a) (hcb : c ≤ 4*b) (hzc : z ≤ 4*c) :
    det b c z = 0 := by
  rcases triple hb hc hz hbc hcz hcb hzc with h|⟨h,h',hu,_⟩
  · exact h
  rcases triple ha hb hc hab hbc hba hcb with e|⟨_,_,_,hv⟩
  · have hd : ((c:ℤ)-b) ∣ ((b:ℤ)-a) := by
      refine ⟨((b:ℤ)-a)*(Y z-Y c)-((z:ℤ)-c)*(Y b-Y a),?_⟩
      unfold det at e h
      linear_combination -((b:ℤ)-a)*h - ((z:ℤ)-c)*e
    have := Int.le_of_dvd (by omega) hd
    omega
  · exact False.elim (hu.not_ge hv.le)

lemma extend_line {s m q : ℝ} {a b c : ℕ} (hab : a < b) (h : det a b c = 0)
    (ha : R s a = m*a+q) (hb : R s b = m*b+q) : R s c = m*c+q := by
  have e := det_eq s a b c
  rw [h,Int.cast_zero,ha,hb] at e
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt (show (a:ℝ)<b by exact_mod_cast hab)))
  linear_combination -e

lemma linear_impossible {s m q : ℝ}
    (h : ∀ N : ℕ, ∃ k ≥ N, Small s k ∧ R s k = m*k+q) : False := by
  obtain ⟨b,_,hb,hb'⟩ := h 0
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / R s b)
  obtain ⟨c,hc,hc',hc''⟩ := h (max N b)
  have hc₁ : (N:ℝ) ≤ c := by exact_mod_cast (le_of_max_le_left hc)
  have hc₂ : (b:ℝ) ≤ c := by exact_mod_cast (le_of_max_le_right hc)
  have hmc : m < 0 := by
    by_contra! hf
    have hq : R s b ≤ R s c := by rw [hb',hc'']; gcongr
    have hu := (div_lt_iff₀ hb.2.1).mp (hN.trans_le hc₁)
    linarith only [hu, hc'.2.2, mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg c)]
  obtain ⟨M,hM⟩ := exists_nat_gt (q/(-m))
  obtain ⟨z,hz,hz',hz''⟩ := h M
  have hu := (div_lt_iff₀ (neg_pos.mpr hmc)).mp
    (hM.trans_le (show (M:ℝ) ≤ z by exact_mod_cast hz))
  linarith only [hu,hz'.2.1,hz'']

theorem empty_interval (s : ℝ) (N : ℕ) :
    ∃ n > N, ∀ k : ℕ, n < k → k ≤ 4*n → ¬ Small s k := by
  by_contra! hits
  obtain ⟨a,ha,_,sa⟩ := hits (N+1) (by omega)
  obtain ⟨b,hab,hba,sb⟩ := hits a (by omega)
  obtain ⟨c,hbc,hcb,sc⟩ := hits b (by omega)
  let m := (R s c - R s b)/((c:ℝ)-b)
  let q := R s b - m*b
  have rb : R s b = m*b+q := by unfold q; ring
  have rc : R s c = m*c+q := by
    have hne : (c:ℝ)-b ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hbc))
    unfold q m
    field_simp
    ring
  have seq (r : ℕ) : ∃ i j k : ℕ, r ≤ k ∧ N < k ∧ i < j ∧ j < k ∧
      j ≤ 4*i ∧ k ≤ 4*j ∧ Small s i ∧ Small s j ∧ Small s k ∧
      R s j = m*j+q ∧ R s k = m*k+q := by
    induction r with
    | zero => exact ⟨a,b,c,by omega,by omega,hab,hbc,hba,hcb,sa,sb,sc,rb,rc⟩
    | succ r ih =>
      obtain ⟨i,j,k,hr,hk,hij,hjk,hji,hkj,si,sj,sk,rj,rk⟩ := ih
      obtain ⟨l,hkl,hlk,sl⟩ := hits k hk
      have hdet := four si sj sk sl hij hjk hkl hji hkj hlk
      exact ⟨j,k,l,by omega,by omega,hjk,hkl,hkj,hlk,sj,sk,sl,rk,
        extend_line hjk hdet rj rk⟩
  apply linear_impossible (s := s) (m := m) (q := q)
  intro r
  obtain ⟨_,_,k,hk,_,_,_,_,_,_,_,sk,_,rk⟩ := seq r
  exact ⟨k,hk,sk,rk⟩

theorem exact_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) :
    ∃ n > N, ∀ k : ℕ, n < k → k ≤ 4*n →
      0 ≤ K^2*k+shiftQ (K^2) ∧
      (modalHeight k:ℤ) = ⌊Real.sqrt (K^2*k+shiftQ (K^2)) + (-1)⌋ := by
  obtain ⟨n,hn,h⟩ := empty_interval (K^2) N
  refine ⟨n,hn,?_⟩
  intro k hnk hkn
  have hq : 0 < shiftQ (K^2) := by linarith [(sharp_shift hk hm).1]
  refine ⟨by positivity,?_⟩
  rw [← sub_eq_add_neg]
  change (modalHeight k:ℤ) = guess (K^2) k
  by_contra hf
  exact h k hnk hkn (miss_small hk hm (by omega) hf)

end
end HeightSwitch.Runs

namespace HeightSwitch.Periods
open Filter Topology
noncomputable section

def locus (x : Circle) (N d k : ℕ) : Set (Circle × Circle) :=
  {p | ∃ n : ℕ, N ≤ n ∧ ((d*n+k) • x,(d*n+k)^2 • x) = p}
def orbit (x : Circle) (N d k : ℕ) := closure (locus x N d k)
def vertical (x : Circle) (N : ℕ) := {y : Circle | (0,y) ∈ orbit x N 1 0}

variable {x u v y z : Circle} {N d k : ℕ}

lemma translate (m : ℕ) (h : (v,z) ∈ orbit x N 1 0) :
    (m • x + v,m^2 • x + z + (2*m) • v) ∈ orbit x N 1 0 := by
  let f : Circle × Circle → Circle × Circle :=
    fun p => (m • x + p.1,m^2 • x + p.2 + (2*m) • p.1)
  have ht : Set.MapsTo f (locus x N 1 0) (locus x N 1 0) := by
    rintro _ ⟨n,hn,rfl⟩
    refine ⟨m+n,by omega,?_⟩
    simp only [f,one_mul,add_zero,add_nsmul,add_sq,mul_smul (2*m)]
    abel_nf
  have he := map_mem_closure (show Continuous f by unfold f; fun_prop) h ht
  exact he

lemma compose (hu : (u,y) ∈ orbit x N d k) (hv : (v,z) ∈ orbit x N 1 0)
    (hd : d • v = 0) :
    (u+v,y+z+(2*k) • v) ∈ orbit x N 1 0 := by
  let f : Circle × Circle → Circle × Circle :=
    fun p => (p.1 + v,p.2 + z + (2*k) • v)
  have ht : Set.MapsTo f (locus x N d k) (orbit x N 1 0) := by
    rintro _ ⟨n,hn,rfl⟩
    have he := translate (d*n+k) hv
    rw [show 2*(d*n+k) = (2*n)*d + 2*k by ring,add_nsmul _ (2*n*d),mul_smul (2*n) d,hd,smul_zero,zero_add] at he
    exact he
  have he := map_mem_closure (show Continuous f by unfold f; fun_prop) hu ht
  unfold orbit at he
  rw [closure_closure] at he
  exact he

lemma vadd (hy : y ∈ vertical x N) (hz : z ∈ vertical x N) : y+z ∈ vertical x N := by
  have ht := compose (u := 0) (v := 0) (d := 1) (k := 0) hy hz (by simp)
  change ((0:Circle),y+z) ∈ orbit x N 1 0
  simpa only [zero_add,smul_zero,add_zero] using ht

lemma vsub (hy : y ∈ vertical x N) (hz : z ∈ vertical x N) : y-z ∈ vertical x N := by
  have hh (i : ℕ) : y+i • z ∈ vertical x N := by
    induction i with
    | zero => simpa using hy
    | succ i ih => rw [add_nsmul,one_smul,← add_assoc]; exact vadd ih hz
  have hc : IsClosed (vertical x N) :=
    isClosed_closure.preimage (show Continuous (fun a : Circle => ((0 : Circle),a)) by fun_prop)
  obtain ⟨f,hf,ht⟩ := circle_return z
  have he := (tendsto_const_nhds (x := y)).add (ht.sub (tendsto_const_nhds (x := z)))
  rw [zero_sub,← sub_eq_add_neg] at he
  apply hc.mem_of_tendsto he
  filter_upwards [hf.eventually (eventually_ge_atTop 1)] with i hi
  have heq : f i • z - z = (f i - 1) • z := by
    rw [sub_eq_iff_eq_add,← succ_nsmul,Nat.sub_add_cancel hi]
  simpa only [heq] using hh (f i - 1)

lemma relax (hd : 0 < d) (h : (u,y) ∈ orbit x N d k) : (u,y) ∈ orbit x N 1 0 := by
  refine closure_mono ?_ h
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨d*n+k, hn.trans ((Nat.le_mul_of_pos_left n hd).trans (by omega)),by simp⟩

lemma lift_orbit {α : ℝ} (hi : Irrational α) (N d k : ℕ) (hd : 0 < d) (r : ℝ) :
    ∃ y, ((r:Circle),y) ∈ orbit (α:Circle) N d k := by
  let T := orbit (α:Circle) N d k
  have hc : IsClosed (Prod.fst '' T) :=
    (IsClosed.isCompact (show IsClosed T from isClosed_closure) |>.image continuous_fst).isClosed
  suffices (r:Circle) ∈ closure (Prod.fst '' T) by
    rw [hc.closure_eq] at this
    obtain ⟨⟨_,y⟩,hy,rfl'⟩ := this
    exact ⟨y,rfl' ▸ hy⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m,hm,z,hz⟩ := irrational_squares (hi.natCast_mul hd.ne') (r-k*α) N (show 0 < min ε (|(1:ℝ)|/2) by positivity)
  let n := d*m^2+k
  have hnn : N ≤ m^2 := hm.trans (Nat.le_self_pow (by decide) m)
  refine ⟨n • (α:Circle),⟨(_,n^2 • (α:Circle)),subset_closure ⟨m^2,hnn,rfl⟩,rfl⟩,?_⟩
  have h0 : ((z:ℝ):Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨z,by simp⟩
  rw [dist_comm,dist_eq_norm,← AddCircle.coe_nsmul,← AddCircle.coe_sub]
  have h1 : n • α-r = ((m:ℝ)^2*(d*α)-z-(r-k*α))+z := by
    simp only [n,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [h1,AddCircle.coe_add,h0,add_zero]
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (lt_min_iff.mp hz).2.le]
  exact (lt_min_iff.mp hz).1

theorem signed_fiber {α : ℝ} (hi : Irrational α) (N d : ℕ) (hd : 0 < d) :
    ((-(2:ℝ)/(d:ℝ):ℝ):Circle) ∈ vertical (α:Circle) N := by
  let r : ℝ := 1/d
  have hr : d • (r:Circle) = 0 := by
    rw [← AddCircle.coe_nsmul,nsmul_eq_mul,show (d:ℝ)*r = 1 by unfold r; field_simp]
    exact AddCircle.coe_period 1
  obtain ⟨y,hy⟩ := lift_orbit hi N d 0 hd r
  obtain ⟨z,hz⟩ := lift_orbit hi N d 1 hd (-r)
  rw [AddCircle.coe_neg] at hz
  have he := compose hy (relax hd hz) (by rw [smul_neg,hr,neg_zero])
  have hf := compose hz (relax hd hy) hr
  rw [add_neg_cancel,mul_zero,zero_smul,add_zero] at he
  rw [neg_add_cancel,mul_one,add_comm z y] at hf
  have hg := vsub (x := (α:Circle)) (N := N) (y := y+z) (z := y+z+2 • (r:Circle)) he hf
  rw [show y+z-(y+z+2 • (r:Circle)) = -(2 • (r:Circle)) by abel,
    ← AddCircle.coe_nsmul,← AddCircle.coe_neg,nsmul_eq_mul] at hg
  rw [show -(2:ℝ)/d = -((↑(2:ℕ):ℝ)*r) by unfold r; push_cast; ring]
  exact hg

theorem simultaneous (α : ℝ) (N : ℕ) {ε B : ℝ} (hε : 0 < ε) (hB : 1 ≤ B) :
    ∃ t ≥ N, ∃ a b : ℤ, -ε < (t:ℝ)^2*α-b ∧
      (t:ℝ)^2*α-b ≤ -(B*|(t:ℝ)*α-a|) := by
  by_cases hi : Irrational α
  · obtain ⟨d,hd⟩ := exists_nat_gt (3/ε)
    have hp : (0:ℝ) < d := lt_trans (by positivity) hd
    have hp' : 0 < d := by exact_mod_cast hp
    have he : 3/(d:ℝ) < ε := by
      rw [div_lt_iff₀ hp,mul_comm]
      exact (div_lt_iff₀ hε).mp hd
    have hb : 0 < B := by linarith
    let δ := 1/(d:ℝ)/B
    have hy := signed_fiber hi N d hp'
    change ((0:Circle),((-(2:ℝ)/d : ℝ):Circle)) ∈ closure (locus (α:Circle) N 1 0) at hy
    obtain ⟨_,⟨t,ht,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hy δ (by unfold δ; positivity)
    simp only [Prod.dist_eq,max_lt_iff,one_mul,add_zero] at hu
    obtain ⟨hu,hv⟩ := hu
    rw [dist_zero_left,← AddCircle.coe_nsmul,nsmul_eq_mul,AddCircle.norm_eq] at hu
    rw [dist_comm,dist_eq_norm,← AddCircle.coe_nsmul,← AddCircle.coe_sub,nsmul_eq_mul,
      Nat.cast_pow,AddCircle.norm_eq] at hv
    simp only [inv_one,one_mul,mul_one] at hu hv
    refine ⟨t,ht,round (t*α),round ((t:ℝ)^2*α- -2/d),?_⟩
    have hd' : δ ≤ 1/(d:ℝ) := div_le_self (by positivity) hB
    have hlin := (lt_div_iff₀ hb).mp hu
    rw [abs_lt,neg_div] at hv
    rw [neg_div]
    simp only [div_eq_mul_inv] at hv hlin hd' he ⊢
    constructor <;> linarith only [hv.1,hv.2,hlin,hd',he]
  · obtain ⟨y,hy⟩ := Classical.not_not.mp hi
    let t := y.den*N
    let a : ℤ := y.num*N
    have ha : (t:ℝ)*α = a := by
      have hq : α * (y.den:ℝ) = y.num := by
        rw [← hy, Rat.cast_def, div_mul_cancel₀ _ (by exact_mod_cast y.den_pos.ne')]
      unfold t a
      push_cast
      linear_combination (N:ℝ)*hq
    refine ⟨t,Nat.le_mul_of_pos_left N y.den_pos,a,t*a,?_⟩
    rw [pow_two,mul_assoc,ha,Int.cast_mul (↑t:ℤ) a,Int.cast_natCast,sub_self,sub_self,abs_zero,
      mul_zero,neg_zero]
    exact ⟨neg_lt_zero.mpr hε,le_rfl⟩

end
end HeightSwitch.Periods

namespace HeightSwitch.Periods
open Filter Topology OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section

def step (a b : ℤ) (h j : ℕ) := 2*((h:ℤ)+2)*j*a+(j:ℤ)^2*b

def Repeats : Prop :=
  ∀ H N : ℕ, ∃ t ≥ N, ∃ a b : ℤ, ∀ h j n m : ℕ, 100 < h → h ≤ H → j ≤ H →
    Cross h n → Cross (h+j*t) m → (m:ℤ) = (n:ℤ)+step a b h j

variable {K : ℝ} {h H j n m : ℕ}

lemma rounded (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (law : Law) (hh : 100 < h) (hc : Cross h n) :
    n < x (K^2) h ∧ x (K^2) h ≤ (n:ℝ)+1 := by
  obtain ⟨hn,hl,hr⟩ := hc
  have hs := (law_iff_switches hk hm).mp law
  have hu := (win_iff hs (n+1) h (by omega) (by omega)).mp
    ((sign_exact (n+1) h (by omega) (by omega)).mp hr)
  have hv : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    intro he
    exact hl.not_gt ((sign_exact n h (by omega) hn).mpr
      ((win_iff hs n h (by omega) hn).mpr he))
  refine ⟨?_,(upper_iff hk h n).mpr hu⟩
  rw [boundary_le (sq_pos_of_pos hk),not_le] at hv
  rw [x,X,lt_div_iff₀ (sq_pos_of_pos hk)]
  linarith

lemma buffer (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ℕ) : ∃ δ > (0:ℝ), ∀ h n : ℕ, 100 < h → h ≤ H → Cross h n →
      n + δ ≤ x (K^2) h := by
  have aux {h : ℕ} (hh : 100 < h) :
      (previous (K^2) h : ℝ) < x (K^2) h := by
    have he := (before_boundary hk hm hh).2
    have ht : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ previous (K^2) h := by omega
    rw [boundary_le (sq_pos_of_pos hk),not_le] at ht
    rw [x,X,lt_div_iff₀ (sq_pos_of_pos hk)]
    linarith
  induction H with
  | zero => exact ⟨1,one_pos,fun h n hh hu => by omega⟩
  | succ H ih =>
    obtain ⟨δ,hδ,he⟩ := ih
    by_cases hh : 100 < H+1
    · refine ⟨min δ (x (K^2) (H+1) - previous (K^2) (H+1)),
        lt_min hδ (sub_pos.mpr (aux hh)),?_⟩
      intro h n hl hu hc
      rcases Nat.eq_or_lt_of_le hu with rfl|hlt
      · have hf := cross_region hk hm hl hc
        have hnf : n ≤ previous (K^2) (H+1) := by unfold SwitchRow at hf; unfold previous; omega
        have hg : (n:ℝ) ≤ previous (K^2) (H+1) := by exact_mod_cast hnf
        linarith only [hg,min_le_right δ (x (K^2) (H+1) - previous (K^2) (H+1))]
      · exact (add_le_add le_rfl (min_le_left _ _)).trans (he h n hl (by omega) hc)
    · exact ⟨1,one_pos,fun h n hl hu => by omega⟩

lemma drift_bounds {δ u v : ℝ} (_hδ : 0 < δ) (hh : h ≤ H) (hj : j ≤ H)
    (hl : -(δ/(2*((H:ℝ)+1)^2)) < v) (hu : v ≤ -(2*((H:ℝ)+2)*|u|)) :
    -δ < 2*((h:ℝ)+2)*j*u+(j:ℝ)^2*v ∧ 2*((h:ℝ)+2)*j*u+(j:ℝ)^2*v ≤ 0 := by
  have ha : 2*((h:ℝ)+2)*j*|u| ≤ 2*((H:ℝ)+2)*|u| *(j:ℝ)^2 := by
    rw [mul_right_comm _ |u|]
    have hx : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
    gcongr
  have hb := mul_le_mul_of_nonneg_right hu (sq_nonneg (j:ℝ))
  have he : -(2*((h:ℝ)+2)*j*|u|) ≤ 2*((h:ℝ)+2)*j*u ∧
      2*((h:ℝ)+2)*j*u ≤ 2*((h:ℝ)+2)*j*|u| := by
    rw [← abs_le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((h:ℝ)+2)*j)]
  have hv : v ≤ 0 := hu.trans (neg_nonpos.mpr (by positivity))
  have hf := (neg_lt.mp hl)
  rw [lt_div_iff₀ (by positivity)] at hf
  have hr : (j:ℝ)^2 ≤ ((H:ℝ)+1)^2 := by
    have hj' : (j:ℝ) ≤ H := by exact_mod_cast hj
    gcongr
    linarith
  constructor <;> linarith only [ha,hb,he.1,he.2,hf,mul_le_mul_of_nonpos_right hr hv]

lemma drift_eq (s : ℝ) (h j t : ℕ) (a b : ℤ) :
    x s (h+j*t) - x s h - step a b h j =
      2*((h:ℝ)+2)*j*(t*s⁻¹-a)+(j:ℝ)^2*((t:ℝ)^2*s⁻¹-b) := by
  unfold x X step
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem repeats_of_law (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (law : Law) : Repeats := by
  intro H N
  obtain ⟨δ,hδ,hbuf⟩ := buffer hk hm H
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ N
    (show 0 < δ/(2*((H:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((H:ℝ)+2) by linarith)
  refine ⟨t,ht,a,b,?_⟩
  intro h j n m hh hH hj hc hd
  have ha := drift_bounds hδ hH hj hlo hhi
  rw [← drift_eq] at ha
  obtain ⟨_,hb⟩ := rounded hk hm law hh hc
  obtain ⟨hl,hu⟩ := rounded hk hm law (by omega : 100 < h+j*t) hd
  have h₁ : (m:ℤ) < (n:ℤ)+step a b h j+1 := by
    have he : (m:ℝ) < (n:ℝ)+step a b h j+1 := by linarith only [ha.2,hb,hl]
    exact_mod_cast he
  have h₂ : (n:ℤ)+step a b h j < (m:ℤ)+1 := by
    have he : (n:ℝ)+step a b h j < (m:ℝ)+1 := by
      linarith only [ha.1,hu,hbuf h n hh hH hc]
    exact_mod_cast he
  omega

end
end HeightSwitch.Periods

namespace HeightSwitch.Periods
open Filter Topology OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section

lemma uniform_square (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ v : ℝ, ∃ q : ℕ, N ≤ q ∧ q ≤ B ∧ ∃ z : ℤ, |(q:ℝ)^2*v-z| < δ := by
  by_contra! hf
  choose v hv using hf
  have hr (n : ℕ) : Int.fract (v n) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hr
  obtain ⟨q,hq,z,hz⟩ := tiny_square x N hd
  have ht := ((hx.const_mul ((q:ℝ)^2)).sub_const (z:ℝ)).abs
  obtain ⟨i,hi,hi'⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop q)).and
    (ht.eventually (gt_mem_nhds hz))).exists
  apply (hv (φ i) q hq hi (z+(q:ℤ)^2*⌊v (φ i)⌋)).not_gt
  change |(q:ℝ)^2*Int.fract (v (φ i))-z| < δ at hi'
  unfold Int.fract at hi'
  push_cast
  convert! hi' using 2
  ring

lemma uniform_return (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ u v : ℝ, ∃ j : ℕ, N ≤ j ∧ j ≤ B ∧
      ∃ z : ℤ, |u*j+v*(j:ℝ)^2-z| < δ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/δ)
  have hM' : (0:ℝ) < M := lt_trans (by positivity) hM
  obtain ⟨B,hB⟩ := uniform_square N (show 0 < δ/2/(M:ℝ)^2 by positivity)
  refine ⟨M*B,?_⟩
  intro u v
  obtain ⟨q,hq,hq',z,hz⟩ := hB v
  obtain ⟨k,hk,hk',he⟩ := Real.exists_nat_abs_mul_sub_round_le (u*q)
    (show 0 < M by exact_mod_cast hM')
  refine ⟨k*q,hq.trans (Nat.le_mul_of_pos_left q hk),Nat.mul_le_mul hk' hq',
    round (k*(u*q))+(k:ℤ)^2*z,?_⟩
  have hg : 1/((M:ℝ)+1) < δ/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ hd).mp hM,hd]
  have hj : |(k:ℝ)^2*((q:ℝ)^2*v-z)| < δ/2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ (by positivity : 0 < (M:ℝ)^2)).mp hz)
    rw [mul_comm]
    gcongr
  push_cast
  rw [show u*((k:ℝ)*q)+v*(k*q:ℝ)^2-((round ((k:ℝ)*(u*q)):ℝ)+k^2*(z:ℝ)) =
      ((k:ℝ)*(u*q)-round ((k:ℝ)*(u*q)))+(k:ℝ)^2*((q:ℝ)^2*v-z) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [he,hg,hj])

def ParityRecurrence : Prop :=
  ∀ h n : ℕ, 1000 ≤ h → Cross h n → ∀ B : ℕ, ∃ t : ℕ, 1 ≤ t ∧
    ∀ j m : ℕ, j ≤ B → Cross (h+j*t) m → m%2 = n%2

theorem parity_of_repeats (hr : Repeats) : ParityRecurrence := by
  intro h n hh hc B
  obtain ⟨t,ht,a,b,he⟩ := hr (h+2*B) 1
  refine ⟨2*t,by omega,?_⟩
  intro j m hj hm
  rw [show j*(2*t) = 2*j*t by ring] at hm
  have hf := he h (2*j) n m (by omega) (by omega) (by omega) hc hm
  unfold step at hf
  push_cast at hf
  have heq : (m:ℤ) = n + 2*(2*(h+2)*j*a+2*j^2*b) := by rw [hf]; ring
  omega

variable {K : ℝ} {h n : ℕ}

lemma upper_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) :
    (x (K^2) h - ((n:ℝ)+1))*X h ≤ 0.18 := by
  rcases le_or_gt (x (K^2) h) ((n:ℝ)+1) with he|he
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (Xpos h).le).trans (by norm_num)
  exact (le_div_iff₀ (Xpos _)).mp (close_range hk hm hh (early_close hk hm hh hc he)).2

lemma parity_upper (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : ParityRecurrence) (hh : 1000 ≤ h) (hc : Cross h n) :
    x (K^2) h ≤ (n:ℝ)+1 := by
  by_contra! hf
  let δ := x (K^2) h - ((n:ℝ)+1)
  have hd : 0 < δ := sub_pos.mpr hf
  have hd' : δ ≤ 0.18 := by
    have hx : 1 ≤ X h := by unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]
    exact (le_mul_of_one_le_right hd.le hx).trans (upper_gap hk hm hh hc)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨B,hB⟩ := uniform_return N (show 0 < δ/8 by positivity)
  obtain ⟨t,ht,he⟩ := hr h n hh hc B
  obtain ⟨j,hj,hj',z,hz⟩ := hB (((h:ℝ)+2)*t/(K^2)) ((t:ℝ)^2/(2*K^2))
  obtain ⟨m,hc'⟩ := cross_exists hk hm (show 100 < h+j*t by omega)
  have hpar := he j m hj' hc'
  have hx : (N:ℝ) ≤ X (h+j*t) := by
    have hj'' : (N:ℝ) ≤ (h+j*t:ℕ) := by
      exact_mod_cast (hj.trans ((Nat.le_mul_of_pos_right j ht).trans (by omega)))
    unfold X
    nlinarith
  have hδ : 1 < X (h+j*t)*δ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) (h+j*t)-((m:ℝ)+1) < δ/2 := by
    apply lt_of_mul_lt_mul_right _ (Xpos (h+j*t)).le
    linarith only [hδ,upper_gap hk hm (by omega) hc']
  have hq := (abs_le.mp (cross_coarse hk hm (by omega) hc')).1
  have hu : |x (K^2) (h+j*t)-x (K^2) h-2*z| < δ/4 := by
    rw [show x (K^2) (h+j*t)-x (K^2) h-2*z =
      2*((((h:ℝ)+2)*t/K^2)*j+((t:ℝ)^2/(2*K^2))*(j:ℝ)^2-z) by
        unfold x X; push_cast; field_simp; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hz]
  rw [abs_lt] at hu
  have hi : (n:ℤ)+2*z < m := by
    have hi' : (n:ℝ)+2*z < m := by unfold δ at *; linarith only [hp,hu.1,hd]
    exact_mod_cast hi'
  have hl : (m:ℤ) < (n:ℤ)+2*z+2 := by
    have hl' : (m:ℝ) < (n:ℝ)+2*z+2 := by unfold δ at *; linarith only [hq,hu.2,hd']
    exact_mod_cast hl'
  omega

theorem h2_iff_parity : OMA.R_oeis_a259899_R2.H2 ↔ ParityRecurrence := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [← law_iff_h2]
  constructor
  · exact fun hl => parity_of_repeats (repeats_of_law hk hm hl)
  · intro hr
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hb := (upper_iff hk h n).mp (parity_upper hk hm hr hh' hc)
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)

theorem h2_iff_repeats : OMA.R_oeis_a259899_R2.H2 ↔ Repeats := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  exact ⟨fun h => repeats_of_law hk hm (law_iff_h2.mpr h),
    fun h => h2_iff_parity.mpr (parity_of_repeats h)⟩

end
end HeightSwitch.Periods

namespace HeightSwitch.Weyl
open Finset Complex Real
open scoped ComplexConjugate
noncomputable section

def E (u : ℝ) := Complex.exp (↑(2*π*u)*I)
lemma E_norm (u : ℝ) : ‖E u‖ = 1 := norm_exp_ofReal_mul_I _
lemma E_add (u v : ℝ) : E (u+v) = E u * E v := by
  simp only [E,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]
lemma E_mul (u : ℝ) (a : ℕ) : E (a*u) = E u ^ a := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast; ring
lemma E_zero : E 0 = 1 := by simp [E]
lemma E_int (z : ℤ) : E z = 1 := by
  rw [E,Complex.exp_eq_one_iff]
  exact ⟨z,by push_cast; ring⟩
lemma E_ne {u : ℝ} (hu : ∀ z : ℤ, u ≠ z) : E u ≠ 1 := by
  rw [ne_eq,E,Complex.exp_eq_one_iff]
  rintro ⟨z,hz⟩
  apply hu z
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (show 2*(π:ℂ)*I ≠ 0 from mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  push_cast at hz ⊢
  linear_combination hz
lemma E_conj (u : ℝ) : conj (E u) = E (-u) := by
  have hn : E u ≠ 0 := norm_ne_zero_iff.mp (by rw [E_norm]; norm_num)
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,E_norm,← E_add,add_neg_cancel,E_zero]
  norm_num
lemma E_geom (u : ℝ) (n : ℕ) :
    (∑ j ∈ range n, E (j*u)) * (E u-1) = E (n*u)-1 := by
  simp only [E_mul,geom_sum_mul]

lemma E_sin {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/2) : 4*u ≤ ‖E u-1‖ := by
  have hs := Real.mul_le_sin (x := π*u) (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_left hu' Real.pi_pos.le])
  rw [show 2/π*(π*u) = 2*u by field_simp] at hs
  have hh : (E (u/2)-E (-(u/2))).im = 2*Real.sin (π*u) := by
    rw [← E_conj,Complex.sub_im,Complex.conj_im]
    unfold E
    rw [show 2*π*(u/2) = π*u by ring,Complex.exp_ofReal_mul_I_im]
    ring
  have he : ‖E (u/2)-E (-(u/2))‖ = ‖E u-1‖ := by
    rw [← mul_one ‖_‖,← E_norm (u/2),← norm_mul,sub_mul,← E_add,← E_add,
      neg_add_cancel,E_zero,show u/2+u/2 = u by ring]
  rw [← he]
  exact le_trans (by rw [hh]; linarith) (Complex.im_le_norm _)

lemma E_dist (u : ℝ) : 4*|u-round u| ≤ ‖E u-1‖ := by
  have h := E_sin (abs_nonneg _) (abs_sub_round u)
  have he : E (u-round u) = E u := by
    rw [sub_eq_add_neg,E_add,← Int.cast_neg,E_int,mul_one]
  rcases le_total 0 (u-round u) with hh|hh
  · rwa [abs_of_nonneg hh,he,← abs_of_nonneg hh] at h
  · have hm : ‖E |u-round u|-1‖ = ‖E u-1‖ := by
      rw [abs_of_nonpos hh,← E_conj,he,← map_one (starRingEnd ℂ),← map_sub,Complex.norm_conj,map_one]
    exact h.trans_eq hm

lemma geom_control {u D : ℝ} (hD : 0 < D) (hu : 1/D ≤ |u-round u|) (n : ℕ) :
    ‖∑ j ∈ range n, E (j*u)‖ ≤ D := by
  have h1 : 1 ≤ |u-round u| *D := (div_le_iff₀ hD).mp hu
  have h2 := norm_sub_le (E (n*u)) 1
  rw [← E_geom,E_norm,norm_one,norm_mul] at h2
  by_contra! hh
  have ht := mul_le_mul_of_nonneg_left (E_dist u)
    (norm_nonneg (∑ j ∈ range n, E (j*u)))
  nlinarith only [ht,h2,h1,mul_le_mul_of_nonneg_right hh.le (abs_nonneg (u-round u))]

lemma energy (m T : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range m, ‖∑ i ∈ range T, E (f a i)‖^2 =
      ∑ i ∈ range T, ∑ j ∈ range T, (∑ a ∈ range m, E (f a i-f a j)).re := by
  have he (a : ℕ) : ‖∑ i ∈ range T, E (f a i)‖^2 =
      ∑ i ∈ range T, ∑ j ∈ range T, (E (f a i-f a j)).re := by
    let z := ∑ i ∈ range T, E (f a i)
    have hc : ‖z‖^2 = (z*conj z).re := by rw [Complex.mul_conj,ofReal_re,Complex.sq_norm]
    unfold z at hc
    rw [hc,map_sum,sum_mul]
    simp only [mul_sum,Complex.re_sum,sub_eq_add_neg,E_add,E_conj]
  simp_rw [he,Complex.re_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

lemma period_sum {f : ℕ → ℂ} {m : ℕ} (hp : ∀ a, f (m+a) = f a) (j : ℕ) :
    ∑ a ∈ range m, f (j+a) = ∑ a ∈ range m, f a := by
  have he := sum_range_add f j m
  rw [add_comm j m,sum_range_add] at he
  simp_rw [hp] at he
  exact add_left_cancel (he.symm.trans (add_comm _ _))

def Sep (α : ℝ) (N : ℕ) :=
  ∀ k : ℤ, k ≠ 0 → |k| ≤ N → ∀ z : ℤ, (k:ℝ)*α ≠ z

lemma shift_energy {α : ℝ} {m H : ℕ} {p k : ℤ} (hp : (m:ℝ)*α = p)
    (hk : ∀ i j : ℕ, i < H → j < H → i ≠ j →
      ∀ z : ℤ, (2*(k:ℝ)*(i-j:ℝ))*α ≠ z) :
    ∑ a ∈ range m, ‖∑ i ∈ range H, E ((k:ℝ)*α*((i:ℝ)+a)^2)‖^2 =
      (H:ℝ)*m := by
  rw [energy m H (fun a i => (k:ℝ)*α*((i:ℝ)+a)^2)]
  have h (i j : ℕ) (hi : i ∈ range H) (hj : j ∈ range H) :
      (∑ a ∈ range m, E ((k:ℝ)*α*((i:ℝ)+a)^2 - k*α*((j:ℝ)+a)^2)).re =
        if j = i then (m:ℝ) else 0 := by
    by_cases hji : j = i
    · subst j; simp [E_zero]
    let u := 2*(k:ℝ)*((i:ℝ)-j)*α
    have he : E u ≠ 1 := E_ne (hk i j (mem_range.mp hi) (mem_range.mp hj) (Ne.symm hji))
    have heq : (m:ℝ)*u = ((2*k*((i:ℤ)-j)*p:ℤ):ℝ) := by
      unfold u
      push_cast
      linear_combination 2*(k:ℝ)*(i-j:ℝ)*hp
    have hg := E_geom u m
    rw [heq,E_int,sub_self] at hg
    have hv := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr he)
    have hf (a : ℕ) :
        E ((k:ℝ)*α*((i:ℝ)+a)^2 - k*α*((j:ℝ)+a)^2) =
        E ((k:ℝ)*α*((i:ℝ)^2-(j:ℝ)^2))*E (a*u) := by
      rw [← E_add]
      congr 1
      unfold u
      ring
    simp_rw [hf]
    rw [← mul_sum,hv,mul_zero,Complex.zero_re,if_neg hji]
  calc
    _ = ∑ i ∈ range H, ∑ j ∈ range H, if j = i then (m:ℝ) else 0 :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i j hi hj
    _ = ∑ _i ∈ range H, (m:ℝ) := sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp

lemma shift_reindex {α : ℝ} {m : ℕ} {p : ℤ} (hp : (m:ℝ)*α = p) (k : ℤ) (i : ℕ) :
    ∑ a ∈ range m, E ((k:ℝ)*α*((i:ℝ)+a)^2) =
      ∑ a ∈ range m, E ((k:ℝ)*α*(a:ℝ)^2) := by
  have hf (a : ℕ) : E ((k:ℝ)*α*((m+a:ℕ):ℝ)^2) = E ((k:ℝ)*α*(a:ℝ)^2) := by
    have he : (k:ℝ)*α*((m+a:ℕ):ℝ)^2 = (k:ℝ)*α*(a:ℝ)^2 +
        ((k*p*((m:ℤ)+2*a):ℤ):ℝ) := by
      push_cast
      linear_combination (k:ℝ)*(m+2*a:ℝ)*hp
    rw [he,E_add,E_int,mul_one]
  simpa only [Nat.cast_add] using
    period_sum (f := fun a => E ((k:ℝ)*α*(a:ℝ)^2)) hf i

lemma gauss_bound {α : ℝ} {m T H : ℕ} {p k : ℤ} (hp : (m:ℝ)*α = p)
    (hs : Sep α (2*T*H)) (ht : 0 < T) (hh : H = (2*T)^2)
    (hk : k ≠ 0) (hk' : |k| ≤ (T:ℤ)) :
    ‖∑ a ∈ range m, E ((k:ℝ)*α*(a:ℝ)^2)‖ ≤ (m:ℝ)/(2*T) := by
  have hx (i j : ℕ) (hi : i < H) (hj : j < H) (hn : i ≠ j) (z : ℤ) :
      (2*(k:ℝ)*(i-j:ℝ))*α ≠ z := by
    have he : 2*k*((i:ℤ)-j) ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hk) (by omega)
    have hbe : |2*k*((i:ℤ)-j)| ≤ (↑(2*T*H:ℕ):ℤ) := by
      rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
      push_cast
      have hb : |(i:ℤ)-j| ≤ (H:ℤ) := by rw [abs_le]; omega
      gcongr
    have he' := hs _ he hbe z
    push_cast at he'
    exact he'
  let f (a i : ℕ) := E ((k:ℝ)*α*((i:ℝ)+a)^2)
  let S := ∑ a ∈ range m, E ((k:ℝ)*α*(a:ℝ)^2)
  have hcs := sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1:ℝ))
    (fun a => ‖∑ i ∈ range H, f a i‖)
  have heq : ∑ a ∈ range m, ‖∑ i ∈ range H, f a i‖^2 = (H:ℝ)*m :=
    shift_energy hp hx
  simp only [one_mul,one_pow,heq,sum_const,card_range,nsmul_eq_mul,mul_one] at hcs
  have hb : ‖∑ a ∈ range m, ∑ i ∈ range H, f a i‖^2 ≤ (m:ℝ)*(H*m:ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans hcs
  have hg (i : ℕ) : ∑ a ∈ range m, f a i = S := shift_reindex hp k i
  rw [sum_comm] at hb
  simp only [hg,sum_const,card_range,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hb
  rw [hh] at hb
  push_cast at hb
  rw [le_div_iff₀ (by positivity)]
  change ‖S‖*(2*T:ℝ) ≤ m
  have hsq : (‖S‖*(2*T:ℝ))^2 ≤ (m:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (2*T:ℝ)^2 by positivity)
    linarith only [hb]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma fejer_bound {α : ℝ} {m T H : ℕ} {p : ℤ} (hp : (m:ℝ)*α = p)
    (hs : Sep α (2*T*H)) (ht : 0 < T) (hh : H = (2*T)^2) (c : ℝ) :
    (m:ℝ)*T/2 ≤ ∑ a ∈ range m,
      ‖∑ i ∈ range T, E (i*((a:ℝ)^2*α+c))‖^2 := by
  let f (a i : ℕ) := i*((a:ℝ)^2*α+c)
  let F (i j : ℕ) := (∑ a ∈ range m, E (f a i - f a j)).re
  have hb (i j : ℕ) (hi : i ∈ range T) (hj : j ∈ range T) :
      (if j = i then (m:ℝ) else 0) - (m:ℝ)/(2*T) ≤ F i j := by
    by_cases he : j = i
    · subst j
      have hF : F i i = m := by simp [F,E_zero]
      rw [if_pos rfl,hF]
      exact sub_le_self _ (by positivity)
    rw [if_neg he,zero_sub]
    have hk : |(i:ℤ)-j| ≤ (T:ℤ) := by
      rw [abs_le]
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    have hg := gauss_bound hp hs ht hh (by omega) hk
    have heq (a : ℕ) : E (f a i - f a j) =
        E (((i:ℝ)-j)*c)*E ((((i:ℤ)-j:ℤ):ℝ)*α*(a:ℝ)^2) := by
      rw [← E_add]
      unfold f
      congr 1
      push_cast
      ring
    have hu : ‖∑ a ∈ range m, E (f a i - f a j)‖ ≤ (m:ℝ)/(2*T) := by
      simp_rw [heq,← mul_sum,norm_mul,E_norm,one_mul]
      exact hg
    exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hu)).1
  rw [energy m T f]
  refine le_trans ?_ (sum_le_sum (fun i hi => sum_le_sum (fun j hj => hb i j hi hj)))
  have heq (i : ℕ) (hi : i ∈ range T) :
      (∑ j ∈ range T, ((if j = i then (m:ℝ) else 0)-(m:ℝ)/(2*T))) = (m:ℝ)/2 := by
    rw [sum_sub_distrib]
    simp only [sum_ite_eq', hi, if_true, sum_const,card_range,nsmul_eq_mul]
    field_simp
    ring
  rw [sum_congr rfl heq,sum_const,card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem square_target {α : ℝ} {m T H : ℕ} {p : ℤ} (hp : (m:ℝ)*α = p) (hm : 0 < m)
    (hs : Sep α (2*T*H)) (ht : 0 < T) (hh : H = (2*T)^2)
    {D : ℝ} (hd : 0 < D) (hl : 2*D^2 < T) :
    ∃ q : ℕ, ∃ z : ℤ, -3/D < (q:ℝ)^2*α-z ∧ (q:ℝ)^2*α-z < -1/D := by
  have hb := fejer_bound hp hs ht hh (2/D)
  suffices ∃ q : ℕ, |((q:ℝ)^2*α+2/D)-round ((q:ℝ)^2*α+2/D)| < 1/D by
    obtain ⟨q,hq⟩ := this
    refine ⟨q,round ((q:ℝ)^2*α+2/D),?_⟩
    rw [abs_lt] at hq
    simp only [div_eq_mul_inv] at hq ⊢
    constructor <;> linarith only [hq.1,hq.2]
  by_contra! hf
  have he := hb.trans (sum_le_sum (fun q _ =>
    pow_le_pow_left₀ (norm_nonneg _) (geom_control hd (hf q) T) 2))
  rw [sum_const,card_range,nsmul_eq_mul] at he
  linarith only [he,mul_lt_mul_of_pos_left hl (show (0:ℝ) < m by positivity)]

end
end HeightSwitch.Weyl

namespace HeightSwitch.Weyl
open OMA.S_oeis_a259899 Extend Extend.Data
noncomputable section

lemma in_farey {s : ℝ} (h : 0 < s) {p q r t : ℤ}
    (hp : 0 < p) (_hq : 0 < q) (hr : 0 < r) (_ht : 0 < t)
    (he : q*r-p*t = 1) (hl : (p:ℝ) < q*s) (hu : (t:ℝ)*s < r)
    {N : ℕ} (hN : (N:ℤ) < p+r) : Sep s⁻¹ N := by
  have aux (k z : ℤ) (hk : 0 < k) (hk' : k ≤ (N:ℤ)) (hz : (k:ℝ)*s⁻¹ = z) : False := by
    have hzpos : 0 < (z:ℝ) := by rw [← hz]; positivity
    have hkz : s*z = (k:ℝ) := by rw [← hz]; field_simp
    have h₁ : 0 < q*k-p*z := by
      have h₁' : (0:ℝ) < q*(k:ℝ)-p*(z:ℝ) := by
        rw [← hkz]; linarith only [mul_lt_mul_of_pos_right hl hzpos]
      exact_mod_cast h₁'
    have h₂ : 0 < r*z-t*k := by
      have h₂' : (0:ℝ) < r*(z:ℝ)-t*(k:ℝ) := by
        rw [← hkz]; linarith only [mul_lt_mul_of_pos_right hu hzpos]
      exact_mod_cast h₂'
    have eq : k = r*(q*k-p*z)+p*(r*z-t*k) := by linear_combination -k*he
    have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ q*k-p*z by omega) hr.le
    have h₄ := mul_le_mul_of_nonneg_left (show 1 ≤ r*z-t*k by omega) hp.le
    omega
  intro k hk hk' z hz
  rw [abs_le] at hk'
  rcases lt_or_gt_of_ne hk with hl'|hl'
  · exact aux (-k) (-z) (by omega) (by omega) (by rw [Int.cast_neg,Int.cast_neg,neg_mul,hz])
  exact aux k z hl' hk'.2 hz

def fracP : ℤ := 50708157117437242524466093063178297293791488133105570127344493007675265098125842300743167048867694559155815510314756653634667637621593963248314277764290877224172672736975553722172847359844809436811076472632569215728442745454366703678442007141858785141418644363431397058200162222773185005744818562057771998990619932070239521721173753804835555451704403208571053503850822706649558061722105856386803854948663686866133498833852986975471369634203390890108608302513372985991699855349830049628359560327310156026202196475616677357381007145382955514355058543366319279168283369373646278599296635746069864952419139714257393893296581434475331732288652542825632344573823645877871676841208098315727223006551105109518217825649330542286297824770949320902302294897967116927972158922441998971126277372378176636640075276
def fracQ : ℤ := 18921166944151946692228780631173880432879067120577680293008700831452700653162106263531282084916088184169604115193372739739290546662560521417589613541214640188662246684135454071655893481705791319143683979060895302517246241230241159926319250983835623582883613759641756293029448216046772569093030321122199709488155811710289721750295036877033369349450724871804719287339593840716737573944526503100562101789944782115271113096987807062163254063446058543647510591698266662378943197861067578912633556964576042865890652658396965032774442369836287731119654213727848008868454787509227923500905009293765522983488621251454533435131582015629330207301494212008641501712441198338984550666837206120341207891239480860836559091165712103701313942719522046535866238781995201480289672300654327837531134759666497510993086277
def fracR : ℤ := 255906567278259644391210798082743678556807479139918962142716480335910237590550322697356836539078670823178145767880926098580996125602705182066405440548747253579032319342885035034900899165241881298514624107268701396829433976120606447083196207334965569398984691954886504247260546940393486944730999920630654942233030542191389948077062984619854480208972802594395084050519485470218124302602380323780558661174061810439425462326572352560971693797968892995402586953152519412741721483676293856160470107365955138206605753081810605638649909388076555689794854153867348680585456149133001878579379680343757930975171948568302608759829304949490506518654471933103209650469399120899354750596555876080406767633170088550544666227763114527661642194668024534642233395114991094318717102752191633931490426892727744907977245589
def fracT : ℤ := 95488599011060189573412372379831441912555956912575883076184461746687961763689869798777384026439987391754515838914941008060230309315913007533138307082716922154207316656703160907982399676463335402208660068781134277100825490769157811454235756095087992901766889893076259459419628520499377645908718906730058640626732225169971184832503025051364642090415478879411719233069575565258046769953120596760802493009114050666402254968017760134397525965060510056507976958720586242444585851489156486028028652392641269413966979057995058003950796122762081317631846784902063780926336430341338561664375789788937531391610362093855876613723458000008907552007299406891735152734964188697790653740135324578842997886257021296180460668368306598940112607621132385547479053259698421014873932784691873161538796945344914660374029102

attribute [local instance] Big.config Big.quality

theorem separated {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Sep (K^2)⁻¹ (2*10^262*(2*10^262)^2) := by
  obtain ⟨hl,hu⟩ := (Extend.fine_bounds Big.valid hk hm).1
  change (sl:ℝ) ≤ K^2*S at hl
  change K^2*(S:ℝ) ≤ su at hu
  have h₁ : fracP*S < fracQ*sl := by decide +kernel
  have h₂ : fracT*su < fracR*S := by decide +kernel
  have hq : 0 < fracQ := by decide +kernel
  have ht : 0 < fracT := by decide +kernel
  refine in_farey (sq_pos_of_pos hk) (p := fracP) (r := fracR)
    (by decide +kernel) hq (by decide +kernel) ht (by decide +kernel) ?_ ?_ (by decide +kernel)
  · have he : (fracP:ℝ)*S < fracQ*(sl:ℝ) := by exact_mod_cast h₁
    apply lt_of_mul_lt_mul_right _ S_pos.le
    rw [mul_assoc]
    exact he.trans_le (mul_le_mul_of_nonneg_left hl (by exact_mod_cast hq.le))
  · have he : (fracT:ℝ)*su < fracR*(S:ℝ) := by exact_mod_cast h₂
    apply lt_of_mul_lt_mul_right _ S_pos.le
    rw [mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by exact_mod_cast ht.le)) he

theorem short_arc {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {m : ℕ} {p : ℤ} (hp : (m:ℝ)*(K^2)⁻¹ = p) (hm' : 0 < m) :
    ∃ q : ℕ, ∃ z : ℤ, -3/(10:ℝ)^130 < (q:ℝ)^2*(K^2)⁻¹-z ∧
      (q:ℝ)^2*(K^2)⁻¹-z < -1/(10:ℝ)^130 :=
  square_target hp hm' (separated hk hm) (by positivity) rfl (by positivity) (by exact_mod_cast (by decide +kernel : (2:ℕ)*(10^130)^2 < 10^262))
end
end HeightSwitch.Weyl

namespace HeightSwitch.Periods
open OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section

def GoodStep (α : ℝ) (h : ℕ) (t a b : ℤ) :=
  (-1/(10:ℝ)^32 ≤ 2*((h:ℝ)+2)*t*α-a ∧
    2*((h:ℝ)+2)*t*α-a ≤ 1/(10:ℝ)^131) ∧
  (-1/(10:ℝ)^65 ≤ (t:ℝ)^2*α-b ∧
    (t:ℝ)^2*α-b ≤ -1/(10:ℝ)^130)

lemma offset_of_square {α : ℝ} {q : ℕ} {z : ℤ}
    (hl : -3/(10:ℝ)^130 < (q:ℝ)^2*α-z) (hu : (q:ℝ)^2*α-z < -1/(10:ℝ)^130)
    (h : ℕ) : ∃ t a b : ℤ, GoodStep α h t a b := by
  let y := 2*((h:ℝ)+2)*q*α
  obtain ⟨k,hk,hk',he⟩ := Real.exists_nat_abs_mul_sub_round_le y
    (show 0 < 10^32 by decide)
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (k:ℝ) ≤ 10^32 := by exact_mod_cast hk'
  have hu' := mul_le_mul_of_nonneg_left hu.le (sq_nonneg (k:ℝ))
  have hl' := mul_le_mul_of_nonneg_left hl.le (sq_nonneg (k:ℝ))
  have hk₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) h₁ 2
  have hk₂ := pow_le_pow_left₀ (by positivity) h₂ 2
  have hb : -1/(10:ℝ)^65 ≤ (k*q:ℝ)^2*α-(k:ℝ)^2*z ∧
      (k*q:ℝ)^2*α-(k:ℝ)^2*z ≤ -1/(10:ℝ)^130 := by
    constructor
    · linarith only [hl',hk₂]
    · linarith only [hu',hk₁]
  push_cast at he
  have hy : |k*y-round (k*y)| ≤ 1/(10:ℝ)^32 :=
    he.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [abs_le] at hy
  rcases le_total (k*y) (round (k*y):ℝ) with h'|h'
  · refine ⟨k*q,round (k*y),(k:ℤ)^2*z,?_⟩
    unfold GoodStep
    push_cast
    refine ⟨?_,hb⟩
    unfold y at *
    constructor <;> linarith only [hy.1,h']
  · refine ⟨-((k:ℤ)*q),-round (k*y),(k:ℤ)^2*z,?_⟩
    unfold GoodStep
    push_cast
    rw [neg_sq]
    refine ⟨?_,hb⟩
    unfold y at *
    constructor <;> linarith only [hy.2,h']

lemma offset_period {α : ℝ} {m : ℕ} {p t a b : ℤ} {h : ℕ}
    (hm : 0 < m) (he : (m:ℝ)*α = p) (hg : GoodStep α h t a b) (N : ℕ) :
    ∃ n ≥ N, ∃ a' b' : ℤ, GoodStep α h n a' b' := by
  let l := N+t.natAbs
  have hl : N+t.natAbs ≤ l*m := Nat.le_mul_of_pos_right l hm
  let n := ((l:ℤ)*m+t).toNat
  have hn : N ≤ n := by unfold n; omega
  have hn' : (n:ℝ) = l*m+(t:ℝ) := by
    exact_mod_cast (show (n:ℤ) = l*m+t by unfold n; omega)
  refine ⟨n,hn,a+2*((h:ℤ)+2)*l*p,b+l*p*((l:ℤ)*m+2*t),?_⟩
  unfold GoodStep
  push_cast
  rw [hn']
  have ha : 2*((h:ℝ)+2)*(l*m+(t:ℝ))*α-(a+2*((h:ℝ)+2)*l*p) =
      2*((h:ℝ)+2)*t*α-a := by linear_combination 2*((h:ℝ)+2)*l*he
  have hb : (l*m+(t:ℝ))^2*α-(b+(l:ℝ)*p*(l*m+2*(t:ℝ))) =
      (t:ℝ)^2*α-b := by linear_combination (l:ℝ)*(l*m+2*(t:ℝ))*he
  rw [ha,hb]
  exact hg

lemma irrational_offset {α : ℝ} (hi : Irrational α) (h N : ℕ) :
    ∃ n ≥ N, ∃ a b : ℤ, GoodStep α h n a b := by
  let d : ℕ := 10^130
  have hb : 0 < 2*((h:ℝ)+2) := by positivity
  let r : ℝ := 1/10^131
  have hr : 0 < r := by unfold r; positivity
  have hy := signed_fiber hi N d (by unfold d; positivity)
  change ((0:Circle),((-(2:ℝ)/d : ℝ):Circle)) ∈ closure (locus (α:Circle) N 1 0) at hy
  obtain ⟨_,⟨t,ht,rfl⟩,hu⟩ := Metric.mem_closure_iff.mp hy (min r (r/(2*(h+2:ℝ))))
    (lt_min hr (div_pos hr hb))
  simp only [Prod.dist_eq,max_lt_iff,one_mul,add_zero] at hu
  obtain ⟨hu,hv⟩ := hu
  rw [dist_zero_left,← AddCircle.coe_nsmul,nsmul_eq_mul,AddCircle.norm_eq] at hu
  rw [dist_comm,dist_eq_norm,← AddCircle.coe_nsmul,← AddCircle.coe_sub,nsmul_eq_mul,
    Nat.cast_pow,AddCircle.norm_eq] at hv
  simp only [inv_one,one_mul,mul_one,d,Nat.cast_pow,Nat.cast_ofNat] at hu hv
  have hlin := (lt_div_iff₀ hb).mp (lt_min_iff.mp hu).2
  rw [← abs_of_pos hb,← abs_mul,abs_lt] at hlin
  have hs := abs_lt.mp (lt_min_iff.mp hv).1
  refine ⟨t,ht,2*((h:ℤ)+2)*round (t*α),round ((t:ℝ)^2*α- -2/10^130),?_⟩
  unfold GoodStep
  unfold r at hlin hs
  push_cast
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hlin.1,hlin.2,hs.1,hs.2]

lemma find_offset {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h N : ℕ) : ∃ n ≥ N, ∃ a b : ℤ, GoodStep (K^2)⁻¹ h n a b := by
  by_cases hi : Irrational (K^2)⁻¹
  · exact irrational_offset hi h N
  obtain ⟨r,hr⟩ := Classical.not_not.mp hi
  have he : (r.den:ℝ)*(K^2)⁻¹ = r.num := by
    rw [← hr,Rat.cast_def,mul_comm,div_mul_cancel₀ _ (by exact_mod_cast r.den_pos.ne')]
  obtain ⟨q,z,hl,hu⟩ := Weyl.short_arc hk hm he r.den_pos
  obtain ⟨t,a,b,hg⟩ := offset_of_square hl hu h
  exact offset_period r.den_pos he hg N

lemma offset_shift {α : ℝ} {t h j : ℕ} {a b : ℤ}
    (hs : GoodStep α h t a b) (hj : 1 ≤ j) (hu : j ≤ 10^30) :
    -1/2 ≤ 2*((h:ℝ)+2)*(j*(2*t:ℝ))*α+(j*(2*t:ℝ))^2*α-2*(j*(a:ℝ)+2*j^2*b)
    ∧ 2*((h:ℝ)+2)*(j*(2*t:ℝ))*α+(j*(2*t:ℝ))^2*α-2*(j*(a:ℝ)+2*j^2*b)
      ≤ -1/(10:ℝ)^130 := by
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  have h₂ : (j:ℝ) ≤ 10^30 := by exact_mod_cast hu
  have h₃ : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
  have h₄ := pow_le_pow_left₀ (by positivity) h₂ 2
  unfold GoodStep at hs
  push_cast at hs
  constructor
  · linarith only [h₂,h₄,mul_le_mul_of_nonneg_left hs.1.1 (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hs.2.1 (sq_nonneg (j:ℝ))]
  · linarith only [h₁,h₃,mul_le_mul_of_nonneg_left hs.1.2 (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_left hs.2.2 (sq_nonneg (j:ℝ))]

variable {K : ℝ} {h n : ℕ}

section
open Extend
attribute [local instance] Big.config Big.quality

lemma fine_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) :
    x (K^2) h ≤ (n:ℝ)+1+1/10^990 := by
  by_cases hl : (h+2)^2 < Fast.limit 1921
  · have hf := Fast.known_prefix Big.valid 1921 hk hm (by omega : 1 ≤ h) hl
      (show h < n+1 by have := hc.1; omega)
      ((sign_exact (n+1) h (by omega) (by have := hc.1; omega)).mp hc.2.2)
    exact ((upper_iff hk h n).mpr hf).trans (le_add_of_nonneg_right (by positivity))
  have he : 4*10^1000 ≤ (h+2)^2 := Fast.covered.le.trans (le_of_not_gt hl)
  have hx : 4*(10:ℝ)^1000 ≤ X h := by unfold X; exact_mod_cast he
  have hy : 0.18 < 1/(10:ℝ)^990 * (4*10^1000) := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 990 ≤ 1000)
    rw [one_mul]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num : (0.18:ℝ) < 4) (by positivity)) (mul_le_mul_of_nonneg_left hp (by norm_num))
  have hz := hy.trans_le (mul_le_mul_of_nonneg_left hx (by positivity))
  have hu := le_of_mul_le_mul_right ((upper_gap hk hm hh hc).trans hz.le) (Xpos _)
  exact sub_le_iff_le_add'.mp hu
end

end
end HeightSwitch.Periods

namespace HeightSwitch.Periods
open OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section
variable {K : ℝ} {h n : ℕ}

lemma strict_lower (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) : (n:ℝ) < x (K^2) h := by
  obtain ⟨δ,hδ,he⟩ := buffer hk hm h
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hδ) (he h n (by omega) le_rfl hc)

lemma lock_parity (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {δ : ℝ} (hd : 0 < δ) (n : ℕ) :
    ∃ N : ℕ, ∀ l m : ℕ, 1000 ≤ l → N ≤ l → Cross l m →
      ∀ z : ℤ, δ ≤ x (K^2) l - n - 2*z → x (K^2) l - n - 2*z ≤ 1 →
        (m:ℤ) = n + 2*z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  refine ⟨N,?_⟩
  intro l m hl hn hc z hu hv
  have hx : (N:ℝ) ≤ X l := by
    have ht : (N:ℝ) ≤ l := by exact_mod_cast hn
    unfold X
    nlinarith
  have hδ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) l-((m:ℝ)+1) < δ := by
    apply lt_of_mul_lt_mul_right _ (Xpos l).le
    linarith only [hδ,upper_gap hk hm hl hc]
  have h₁ : (m:ℤ) < (n:ℤ)+2*z+1 := by
    have he : (m:ℝ) < (n:ℝ)+2*z+1 := by linarith only [strict_lower hk hm hl hc,hv]
    exact_mod_cast he
  have h₂ : (n:ℤ)+2*z < (m:ℤ)+1 := by
    have he : (n:ℝ)+2*z < (m:ℝ)+1 := by linarith only [hu,hp]
    exact_mod_cast he
  omega

def Pattern (h n B : ℕ) : Prop :=
  ∀ L : ℕ, ∃ t ≥ L, ∃ a b : ℤ, ∀ j m : ℕ, j ≤ B → Cross (h+j*t) m →
    (m:ℤ) = n + 2*((j:ℤ)*a+(j:ℤ)^2*b)

lemma same_cross (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) {m : ℕ} (hc : Cross h n) (hc' : Cross h m) : m = n := by
  have ha := cross_region hk hm (by omega) hc
  have hb := cross_region hk hm (by omega) hc'
  have he : n+1 ≠ m := by
    intro he
    exact hc'.2.1.not_gt (he ▸ hc.2.2)
  have hf : m+1 ≠ n := by
    intro hf
    exact hc.2.1.not_gt (hf ▸ hc'.2.2)
  unfold SwitchRow at *
  omega

lemma pattern_of_shift (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) {δ : ℝ} (hd : 0 < δ) {B : ℕ}
    (hs : ∀ N : ℕ, ∃ t ≥ N, ∃ a b : ℤ, ∀ j : ℕ, 1 ≤ j → j ≤ B →
      δ ≤ x (K^2) (h+j*t) - n - 2*(j*(a:ℝ)+(j:ℝ)^2*b) ∧
      x (K^2) (h+j*t) - n - 2*(j*(a:ℝ)+(j:ℝ)^2*b) ≤ 1) :
    Pattern h n B := by
  obtain ⟨N,hN⟩ := lock_parity hk hm hd n
  intro L
  obtain ⟨t,ht,a,b,hf⟩ := hs (N+L)
  refine ⟨t,by omega,a,b,?_⟩
  intro j m hj hc'
  by_cases hz : j = 0
  · subst j
    simp only [zero_mul,add_zero] at hc'
    simp [same_cross hk hm hh hc hc']
  have ht' : t ≤ j*t := Nat.le_mul_of_pos_left _ (by omega)
  apply hN (h+j*t) m (by omega) (by omega) hc'
  · push_cast
    exact (hf j (by omega) hj).1
  · push_cast
    exact (hf j (by omega) hj).2

lemma pattern_of_correct (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 1000 ≤ h) (hc : Cross h n) (hu : x (K^2) h ≤ (n:ℝ)+1) (B : ℕ) :
    Pattern h n B := by
  let δ := (x (K^2) h-n)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr (strict_lower hk hm hh hc))
  apply pattern_of_shift hk hm hh hc hd
  intro N
  let H := h+2*B
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ N
    (show 0 < δ/(2*((H:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((H:ℝ)+2) by linarith)
  refine ⟨2*t,by omega,2*((h:ℤ)+2)*a,2*b,?_⟩
  intro j _ hj
  have ha := drift_bounds hd (show h ≤ H by unfold H; omega)
    (show 2*j ≤ H by unfold H; omega) hlo hhi
  rw [← drift_eq,show 2*j*t = j*(2*t) by ring] at ha
  unfold step at ha
  unfold δ at ha ⊢
  push_cast at ha ⊢
  constructor <;> linarith only [hu,ha.1,ha.2]

theorem long_patterns (h n : ℕ) (hh : 1000 ≤ h) (hc : Cross h n) :
    Pattern h n (10^30) := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rcases le_or_gt (x (K^2) h) ((n:ℝ)+1) with hu|he
  · exact pattern_of_correct hk hm hh hc hu _
  apply pattern_of_shift hk hm hh hc (show (0:ℝ) < 1/2 by norm_num)
  intro N
  obtain ⟨t,ht,a,b,hs⟩ := find_offset hk hm h N
  refine ⟨2*t,by omega,a,2*b,?_⟩
  intro j hj hu
  have ha := offset_shift hs hj hu
  have hx : x (K^2) (h+j*(2*t)) = x (K^2) h +
      2*((h:ℝ)+2)*(j*(2*t:ℝ))*(K^2)⁻¹+(j*(2*t:ℝ))^2*(K^2)⁻¹ := by
    unfold x X
    push_cast
    simp only [div_eq_mul_inv]
    ring
  have hf : x (K^2) h ≤ (n:ℝ)+1+1/10^130 :=
    (fine_gap hk hm hh hc).trans (add_le_add le_rfl
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))))
  rw [hx]
  push_cast
  constructor <;> linarith only [he,hf,ha.1,ha.2]

theorem long_parity (h n : ℕ) (hh : 1000 ≤ h) (hc : Cross h n) (N : ℕ) :
    ∃ t ≥ N, ∀ j m : ℕ, j ≤ 10^30 → Cross (h+j*t) m → m%2 = n%2 := by
  obtain ⟨t,ht,a,b,he⟩ := long_patterns h n hh hc N
  refine ⟨t,ht,?_⟩
  intro j m hj hm
  have := he j m hj hm
  omega

end
end HeightSwitch.Periods

namespace HeightSwitch.Descent
open OMA.S_oeis_a259899 Endpoints Records Threshold
noncomputable section

def frac (x : ℝ) := x + 1 - ⌈x⌉
def arg (s : ℝ) (L : ℕ) := ((L:ℝ)^2-shiftQ s)/s
def level (s : ℝ) (L : ℕ) := frac (arg s L)

lemma frac_range (x : ℝ) : 0 < frac x ∧ frac x ≤ 1 := by
  unfold frac
  constructor <;> linarith only [Int.ceil_lt_add_one x,Int.le_ceil x]

lemma frac_eq {x y : ℝ} {z : ℤ} (he : x-y = z) : frac x = frac y := by
  rw [sub_eq_iff_eq_add.mp he,frac,frac,Int.ceil_intCast_add]
  push_cast; ring

lemma same_rem {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 2 ≤ h) : level (K^2) (h+2) = remainder (K^2) h := by
  have hr := (grid_facts hk hm h hh).2
  let x := arg (K^2) (h+2)
  let z := boundary (K^2) (shiftQ (K^2)) h
  have he : remainder (K^2) h = x+1-z := by
    simp only [x,z,arg,remainder,Nat.cast_add,Nat.cast_ofNat]
  have hz : ⌈x⌉ = z := by
    have hi := hr.1
    have hj := hr.2.1
    rw [he] at hi hj
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith
  change frac x = _
  rw [frac,hz,Int.cast_natCast,he]

def approx (L : ℕ) := (100000000*L^2+176653974)/267996985

lemma small_table : ∀ L : Fin 103,
    267996987*approx L + 300000 < 100000000*L.val^2+176650970 ∧
    100000000*L.val^2+176653974 < 267996985*(approx L+1) := by decide +kernel

variable {K : ℝ} {i j L : ℕ}

lemma small (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : L < 103) : 1/1000 < level (K^2) L := by
  let n := approx L
  have ha : 267996987*(n:ℝ)+300000 < 100000000*(L:ℝ)^2+176650970 :=
    by exact_mod_cast (small_table ⟨L,hl⟩).1
  have hb : 100000000*(L:ℝ)^2+176653974 < 267996985*((n:ℝ)+1) :=
    by exact_mod_cast (small_table ⟨L,hl⟩).2
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hq,hq'⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hs'
  unfold qLo at hq
  unfold qHi at hq'
  have lo : (n:ℝ)-2+1/1000 < arg (K^2) L := by
    rw [arg,lt_div_iff₀ (sq_pos_of_pos hk)]
    linarith only [ha,hs,hs',hq',mul_le_mul_of_nonneg_left hs' (Nat.cast_nonneg n)]
  have hi : arg (K^2) L < (n:ℝ)-1 := by
    rw [arg,div_lt_iff₀ (sq_pos_of_pos hk)]
    linarith only [hb,hs,hs',hq,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]
  have he : ⌈arg (K^2) L⌉ = (n:ℤ)-1 := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith only [lo,hi]
  rw [level,frac,he]
  push_cast; linarith only [lo]

lemma level_grid (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i : ℕ} (hi : 2 ≤ i) : grid (K^2) i = ((i+2:ℕ):ℝ)^2 * level (K^2) (i+2) := by
  rw [same_rem hk hm i hi]
  simp [grid]

lemma inherit_late (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 18*10^99 < i+2) (hij : i < j)
    (ht : lateTest (K^2) i) (hg : grid (K^2) i + 10^95/X i ≤ grid (K^2) j) :
    lateTest (K^2) j := by
  by_cases hj : grid (K^2) j < 0.11
  · have gi : grid (K^2) i < 0.11 := by linarith [show 0 < 10^95/X i from div_pos (by norm_num) (Xpos i)]
    obtain ⟨m,_,_,h₁⟩ := candidate_exists hk hm hi gi
    have hl : 18*10^99 < j+2 := by omega
    obtain ⟨m',_,_,h₂⟩ := candidate_exists hk hm hl hj
    exact propagate hk hm (m := m) (m₂ := m') ⟨hi,h₁,gi⟩ ⟨hl,h₂,hj⟩ le_rfl hij.le ht hg
  · exact (sharp_late hk hm (by omega : 18*10^99 < j+2) tight_cert).2
      (by linarith only [hj,edge_bounds.2.2.2])

lemma inherit_rem (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 18*10^99 < i+2) (hij : i < j)
    (ht : lateTest (K^2) i) (hf : level (K^2) (i+2) ≤ level (K^2) (j+2)) :
    lateTest (K^2) j := by
  have hlow : 1/10 < grid (K^2) i :=
    lt_trans (by linarith only [edge_bounds.2.2.1]) ((sharp_late hk hm hi tight_cert).1 ht)
  have hx : 10^96 ≤ X j-X i := by
    have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    have hl : 18*10^99 < (i:ℝ)+2 := by exact_mod_cast hi
    unfold X
    linarith only [hl,pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1+2)
      (add_le_add_left hu 2) 2]
  rw [same_rem hk hm i (by omega),same_rem hk hm j (by omega)] at hf
  have h1 := mul_le_mul_of_nonneg_left hf (Xpos j).le
  have h2 := mul_le_mul_of_nonneg_right hx (show 0 ≤ grid (K^2) i by linarith)
  apply inherit_late hk hm hi hij ht
  rw [← le_sub_iff_add_le',div_le_iff₀ (Xpos i)]
  change 10^95 ≤ (X j*remainder (K^2) j-X i*remainder (K^2) i)*X i
  change 1/10 < X i*remainder (K^2) i at hlow
  change (10:ℝ)^96*(X i*remainder (K^2) i) ≤ _*(X i*remainder (K^2) i) at h2
  linarith only [h2,hlow,mul_le_mul_of_nonneg_right h1 (Xpos i).le]

lemma prefix_level (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : L ≤ 18*10^99) (hj : 18*10^99 < j+2)
    (he : level (K^2) L ≤ level (K^2) (j+2)) : lateTest (K^2) j := by
  apply (late_bounds hk hm (by omega : 100 < j)).2
  rw [level_grid hk hm (by omega)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  by_cases hs : L < 103
  · have hf := small hk hm hs
    have hg : (20:ℝ) ≤ (j+2:ℕ) := by exact_mod_cast (by omega : 20 ≤ j+2)
    exact le_trans (by norm_num : (0.18:ℝ) ≤ 20^2*(1/1000))
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) hg 2) hf.le (by norm_num) (sq_nonneg _))
  let i := L-2
  have hi : i+2 = L := by unfold i; omega
  have h1 := Lattice.grid_prefix hk hm i (by omega) ((hi.le.trans hl).trans_lt Lattice.covered)
  rw [level_grid hk hm (by omega),hi] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast hl.trans hj.le : (L:ℝ) ≤ (j+2:ℕ)) 2) (frac_range _).1.le)

def Minimum (s : ℝ) (L : ℕ) : Prop := ∀ i < L, level s L < level s i

theorem h2_iff_minima (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ j : ℕ, 18*10^99 < j+2 → Minimum (K^2) (j+2) → lateTest (K^2) j := by
  rw [← law_iff_h2]
  constructor
  · exact fun h j hj _ => (law_iff_late hk hm).mp h j (by omega)
  intro h
  apply (law_iff_late hk hm).mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hh
    rcases lt_or_ge (18*10^99) (j+2) with hj|hj
    · by_cases ht : Minimum (K^2) (j+2)
      · exact h j hj ht
      unfold Minimum at ht
      push Not at ht
      obtain ⟨L,hL,he⟩ := ht
      rcases le_or_gt L (18*10^99) with hl|hl
      · exact prefix_level hk hm hl hj he
      let i := L-2
      have hi : i+2 = L := by unfold i; omega
      rw [← hi] at he
      exact inherit_rem hk hm (by omega) (by omega) (ih i (by omega) (by omega)) he
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm j hh (hj.trans_lt Lattice.covered)

lemma half_period {m : ℕ} {p : ℤ} {s : ℝ} (hm : 0 < m)
    (hp : (m:ℝ)/s = p) (hr : Minimum s L) : 2*L ≤ m := by
  by_contra! hh
  let i := ((L:ℤ)-m).natAbs
  have hi : i < L := by unfold i; omega
  have hsq : (i:ℝ)^2 = ((L:ℝ)-m)^2 := by
    have he : (i:ℝ) = |(L:ℝ)-m| := by unfold i; simp
    rw [he,sq_abs]
  have he : arg s L - arg s i = (((2*(L:ℤ)-m)*p : ℤ):ℝ) := by
    unfold arg
    rw [hsq]
    push_cast
    rw [← hp]
    ring
  exact (hr i hi).ne (frac_eq he)

theorem finite_rational {m : ℕ} {p : ℤ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 0 < m) (hp : (m:ℝ)/K^2 = p) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ j : ℕ, 18*10^99 < j+2 → 2*(j+2) ≤ m → lateTest (K^2) j := by
  constructor
  · exact fun h j _ _ => (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
  · exact fun h => (h2_iff_minima hk hm).mpr fun j hj hr => h j hj (half_period hl hp hr)

end
end HeightSwitch.Descent

namespace HeightSwitch.Rapid
open Real Finset OMA.S_oeis_a259899

class Data where
  S : ℤ
  N : ℕ
  A : ℕ
  exponent : ℕ
  sl : ℤ
  su : ℤ
  ql : ℤ
  qu : ℤ
open Data

section
variable [Data]

class Precision : Prop where
  posS : 0 < S
  posN : 0 < N
  minA : 20 ≤ A
  fac : ((N:ℤ)+1)*S ≤ (Nat.factorial N:ℤ)*N*((10:ℤ)^21)^N
  small : 3*exponent ≤ (A+1)^2
  tail : 1000*((A:ℤ)+1)^10*S ≤ 2900^exponent

lemma S_pos [Precision] : (0:ℝ) < S := by exact_mod_cast Precision.posS
noncomputable section
structure Box where
  lo : ℤ
  hi : ℤ
  deriving Repr

def Fits (b : Box) (u : ℝ) : Prop := b.lo ≤ u*(S:ℝ) ∧ u*(S:ℝ) ≤ b.hi

def whole (a : ℕ) : Box := ⟨a*S,a*S⟩

lemma Fits.whole (a : ℕ) : Fits (Rapid.whole a) a := by simp [Fits, Rapid.whole]

scoped instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
scoped instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
scoped instance : Sub Box := ⟨fun a b => a + (-b)⟩

def down (a b : ℤ) := a/b
def up (a b : ℤ) := -((-a)/b)
def shrink (a : Box) (b : ℕ) : Box := ⟨down a.lo b, up a.hi b⟩

def times (a b : Box) : Box :=
  let ll := a.lo*b.lo
  let lr := a.lo*b.hi
  let rl := a.hi*b.lo
  let rr := a.hi*b.hi
  ⟨down (min (min ll lr) (min rl rr)) S, up (max (max ll lr) (max rl rr)) S⟩

scoped instance : Mul Box := ⟨times⟩

variable {a b : Box} {x y : ℝ}

lemma Fits.add (ha : Fits a x) (hb : Fits b y) : Fits (a+b) (x+y) := by
  change Fits ⟨a.lo+b.lo,a.hi+b.hi⟩ _
  simp only [Fits, Int.cast_add, add_mul]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

lemma Fits.neg (ha : Fits a x) : Fits (-a) (-x) := by
  change Fits ⟨-a.hi,-a.lo⟩ _
  simp only [Fits, Int.cast_neg, neg_mul, neg_le_neg_iff]
  exact ⟨ha.2,ha.1⟩

lemma Fits.sub (ha : Fits a x) (hb : Fits b y) : Fits (a-b) (x-y) := ha.add hb.neg

omit [Data] in
lemma down_le (a b : ℤ) (hb : (0:ℝ) < b) : (down a b:ℝ)*b ≤ a := by
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast Int.ediv_mul_le a h.ne'

omit [Data] in
lemma le_up (a b : ℤ) (hb : (0:ℝ) < b) : (a:ℝ) ≤ (up a b:ℝ)*b := by
  unfold up
  have h := down_le (-a) b hb
  unfold down at h
  push_cast at *
  linarith

lemma Fits.div (ha : Fits a x) (n : ℕ) (hn : 0 < n) : Fits (shrink a n) (x/n) := by
  have hh : (0:ℝ) < (n:ℤ) := by exact_mod_cast hn
  have he := down_le a.lo n hh
  have hf := le_up a.hi n hh
  rw [Int.cast_natCast] at he hf
  unfold Fits shrink
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  exact ⟨he.trans ha.1,ha.2.trans hf⟩

omit [Data] in
lemma mul_corners {p q u v : ℝ} (hp : p ≤ x) (hq : x ≤ q) (hu : u ≤ y) (hv : y ≤ v) :
    min (min (p*u) (p*v)) (min (q*u) (q*v)) ≤ x*y ∧
    x*y ≤ max (max (p*u) (p*v)) (max (q*u) (q*v)) := by
  have H (t : ℝ) : min (t*u) (t*v) ≤ t*y ∧ t*y ≤ max (t*u) (t*v) := by
    rcases le_total 0 t with ht|ht
    · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hu ht),
        le_max_of_le_right (mul_le_mul_of_nonneg_left hv ht)⟩
    · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hv ht),
        le_max_of_le_left (mul_le_mul_of_nonpos_left hu ht)⟩
  rcases le_total 0 y with hy|hy
  · exact ⟨min_le_of_left_le ((H p).1.trans (mul_le_mul_of_nonneg_right hp hy)),
      le_max_of_le_right ((mul_le_mul_of_nonneg_right hq hy).trans (H q).2)⟩
  · exact ⟨min_le_of_right_le ((H q).1.trans (mul_le_mul_of_nonpos_right hq hy)),
      le_max_of_le_left ((mul_le_mul_of_nonpos_right hp hy).trans (H p).2)⟩

lemma Fits.mul [Precision] (ha : Fits a x) (hb : Fits b y) : Fits (a*b) (x*y) := by
  have hh := mul_corners ha.1 ha.2 hb.1 hb.2
  change Fits (times a b) _
  unfold Fits times
  dsimp only
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    refine (down_le _ _ S_pos).trans ?_
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.1
  · apply le_of_mul_le_mul_right _ S_pos
    refine le_trans ?_ (le_up _ _ S_pos)
    push_cast
    rw [show x*y*(S:ℝ)*S=x*S*(y*S) by ring]
    exact hh.2

def powers (x : Box) : ℕ → Box
  | 0 => whole 1
  | n+1 => powers x n * x

lemma powers_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) : Fits (powers x n) (v^n) := by
  induction n with
  | zero => simpa [powers] using Fits.whole 1
  | succ n ih => rw [powers,pow_succ]; exact ih.mul hx

def seriesBox (x : Box) : ℕ → Box × Box
  | 0 => (whole 0, whole 1)
  | n+1 =>
    let b := seriesBox x n
    (b.1+b.2,shrink (b.2*x) (n+1))

lemma series_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (n : ℕ) :
    Fits (seriesBox x n).1 (∑ k ∈ range n, v^k/k.factorial) ∧
    Fits (seriesBox x n).2 (v^n/n.factorial) := by
  induction n with
  | zero =>
    constructor
    · simpa [seriesBox] using Fits.whole 0
    · simpa [seriesBox] using Fits.whole 1
  | succ n ih =>
    rw [seriesBox,sum_range_succ]
    refine ⟨ih.1.add ih.2,?_⟩
    rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,mul_comm ((n+1:ℕ):ℝ),← div_div,
      ← div_mul_eq_mul_div]
    exact (ih.2.mul hx).div (n+1) (by omega)

def ladder (x : Box) : ℕ → ℕ → Box
  | 0,n => powers x n
  | k+1,n =>
    let y := ladder x k (n/2)
    if n%2 = 0 then y*y else y*y*x

lemma ladder_ok [Precision] {x : Box} {v : ℝ} (hx : Fits x v) (k n : ℕ) :
    Fits (ladder x k n) (v^n) := by
  induction k generalizing n with
  | zero => exact powers_ok hx n
  | succ k ih =>
    have hh := (ih (n/2)).mul (ih (n/2))
    rw [ladder]
    split
    · rw [← pow_add,show n/2+n/2 = n by omega] at hh
      exact hh
    · have hh' := hh.mul hx
      rw [← pow_add,← pow_succ,show n/2+n/2+1=n by omega] at hh'
      exact hh'

def evBox (b : Box) := ladder ((seriesBox (shrink (-b) (2^72)) N).1 + ⟨-1,1⟩) 72 (2^72)

lemma series_accuracy [Precision] {v : ℝ} (hv : |v| ≤ 1/10^21) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range N, v^k/k.factorial) := by
  have hn := Precision.posN
  have he := Real.exp_bound (hv.trans (by norm_num : (1:ℝ)/10^21 ≤ 1)) (Precision.posN : 0 < N)
  have h : ((N:ℤ)+1)*S ≤ ((Nat.factorial N:ℤ)*N*((10:ℤ)^21)^N) := Precision.fac
  have hh : (((N:ℤ)+1):ℝ)*S ≤ (Nat.factorial N:ℝ)*N*((10:ℝ)^21)^N := by exact_mod_cast h
  have hi : |exp v - ∑ k ∈ range N, v^k/k.factorial| * S ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right he S_pos.le) ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg v) hv N
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) S_pos.le) ?_
    push_cast at hh
    rw [one_div_pow]
    field_simp
    rw [Nat.cast_succ]
    linarith only [hh]
  rw [← abs_of_pos S_pos,← abs_mul,abs_le] at hi
  simpa [Fits] using hi

lemma ev_ok [Precision] {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s)) := by
  have hv : |-s/(↑(2^72:ℕ):ℝ)| ≤ 1/10^21 := by
    push_cast; rw [abs_le]; constructor <;> linarith
  have ht := (series_ok (hb.neg.div (2^72) (by positivity)) N).1
  have he := ladder_ok (ht.add (series_accuracy hv)) 72 (2^72)
  rw [add_sub_cancel,← exp_nat_mul,mul_div_cancel₀ _ (by positivity)] at he
  exact he
def baseB (x : Box) (a : ℕ) :=
  let z := powers (whole a) 2 * x
  powers (whole a) 2 * (whole 4*powers z 2-whole 12*z+whole 3) *
    ladder (evBox x) 15 (a^2)

def testB (x y : Box) (a : ℕ) :=
  let A := powers (whole a)
  let u := shrink (whole 5*x) 2 - y
  (shrink (whole 7) 2*A 2 +
    (-whole 15*u+x+shrink (whole 5) 2)*A 4 +
    (whole 20*x*u-(shrink (whole 19*powers x 2) 2+whole 15*x))*A 6 +
    (-whole 4*powers x 2*u-(shrink (whole 2*powers x 3) 3-whole 10*powers x 2))*A 8 +
    shrink (whole 2*powers x 4-whole 4*powers x 3) 3*A 10) *
    ladder (evBox x) 15 (a^2)

lemma ev_power [Precision] {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (ladder (evBox b) 15 (a^2)) (exp (-((a:ℝ)^2*s))) := by
  have he := ladder_ok (ev_ok hb hs hs') 15 (a^2)
  rwa [← exp_nat_mul,Nat.cast_pow,mul_neg] at he

lemma baseB_ok [Precision] {x : Box} {s : ℝ} (hx : Fits x s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (baseB x a) (baseTerm s a) := by
  have ha := powers_ok (Fits.whole a) 2
  have hz := ha.mul hx
  have hp := (((Fits.whole 4).mul (powers_ok hz 2)).sub ((Fits.whole 12).mul hz)).add
    (Fits.whole 3)
  have ht := (ha.mul hp).mul (ev_power hx hs hs' a)
  rw [baseTerm,leading,mul_comm (exp _),← mul_assoc]
  simpa only [Nat.cast_ofNat,pol,baseB] using ht

lemma testB_ok [Precision] {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (testB x y a) (correctionTest s q a) := by
  have ha := powers_ok (Fits.whole a)
  have hz := powers_ok hx
  have hu := (((Fits.whole 5).mul hx).div 2 (by decide)).sub hy
  have h1 := ((Fits.whole 7).div 2 (by decide)).mul (ha 2)
  have h2 := (((((Fits.whole 15).neg.mul hu).add hx).add
    ((Fits.whole 5).div 2 (by decide)))).mul (ha 4)
  have h3 := ((((Fits.whole 20).mul hx).mul hu).sub
    ((((Fits.whole 19).mul (hz 2)).div 2 (by decide)).add ((Fits.whole 15).mul hx))).mul (ha 6)
  have h4 := ((((Fits.whole 4).neg.mul (hz 2)).mul hu).sub
    ((((Fits.whole 2).mul (hz 3)).div 3 (by decide)).sub
      ((Fits.whole 10).mul (hz 2)))).mul (ha 8)
  have h5 := ((((Fits.whole 2).mul (hz 4)).sub
    ((Fits.whole 4).mul (hz 3))).div 3 (by decide)).mul (ha 10)
  have ht := ((((h1.add h2).add h3).add h4).add h5).mul (ev_power hx hs hs' a)
  rw [test_eq]
  simpa only [Nat.cast_ofNat,polyTest,testB] using ht

def firstBoxes (f : ℕ → Box) : ℕ → Box
  | 0 => whole 0
  | n+1 => firstBoxes f n + f (n+1)

lemma first_ok {f : ℕ → Box} {g : ℝ → ℝ} (hf : ∀ a : ℕ, Fits (f a) (g a)) (n : ℕ) :
    Fits (firstBoxes f n) (∑ j ∈ range n, g ((j:ℝ)+1)) := by
  induction n with
  | zero => simpa [firstBoxes] using Fits.whole 0
  | succ n ih =>
    rw [firstBoxes,sum_range_succ]
    exact ih.add (by simpa only [Nat.cast_succ] using hf (n+1))


def leftS : Box := ⟨sl,sl⟩
def rightS : Box := ⟨su,su⟩
def betweenS : Box := ⟨sl,su⟩
def leftQ : Box := ⟨ql,ql⟩
def rightQ : Box := ⟨qu,qu⟩

def Valid : Prop :=
  (8*S ≤ 3*sl ∧ 4*sl ≤ 11*S) ∧ (8*S ≤ 3*su ∧ 4*su ≤ 11*S) ∧
  (3*S ≤ ql ∧ ql ≤ 4*S) ∧ (3*S ≤ qu ∧ qu ≤ 4*S) ∧
  (firstBoxes (baseB leftS) A).hi < -(10^15) ∧
  10^15 < (firstBoxes (baseB rightS) A).lo ∧
  10^15 < (firstBoxes (testB betweenS leftQ) A).lo ∧
  (firstBoxes (testB betweenS rightQ) A).hi < -(10^15)

instance : Decidable Valid := by unfold Valid; infer_instance

variable [Precision]

end
end
end HeightSwitch.Rapid

namespace HeightSwitch.Rapid
open Real Finset OMA.S_oeis_a259899 Data
noncomputable section
variable [Data] [Precision]

lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+(A+1))^10*exp (-(((j:ℝ)+(A+1))^2*s))) ≤ (1/(S:ℝ))*(1/2)^j := by
  have ha' : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ S_pos]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight exponent
    rw [← exp_nat_mul] at he
    have hex : 3*(exponent:ℝ) ≤ ((A:ℝ)+1)^2 := by exact_mod_cast Precision.small
    have hx : 1000*((A:ℝ)+1)^10*(S:ℝ) ≤ 2900^exponent := by exact_mod_cast Precision.tail
    have ht := hx.trans (he.trans (exp_le_exp.mpr
      (show (exponent:ℝ)*8 ≤ ((A:ℝ)+1)^2*s by
        linarith only [hex,mul_le_mul_of_nonneg_left hs (sq_nonneg ((A:ℝ)+1))])))
    rw [exp_neg]
    have hp := exp_pos (((A:ℝ)+1)^2*s)
    field_simp
    linarith only [ht]
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+(A+1) = j+(A+1)+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc (1/(S:ℝ))]
    let a := (j:ℝ)+(A+1)
    have ha : 21 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) j]
    have hb : a+1 ≤ 5/4*a := by linarith
    have he : exp (-((a+1)^2*s)) ≤ exp (-(a^2*s))/2900 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2900)]
      refine (mul_le_mul_of_nonneg_left exp_eight (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/2))
    change 1000*((a+1)^10 * _) ≤ 1000*(a^10 * _) * _
    calc
      _ ≤ 1000*((5/4*a)^10 * (exp (-(a^2*s))/2900)) := by gcongr
      _ ≤ _ := by linarith only [show 0 ≤ a^10*exp (-(a^2*s)) by positivity]

lemma far_fit {s v : ℝ} (hs : 8/3 ≤ s) (f : ℝ → ℝ) (g : ℕ → Box)
    (hf : HasSum (fun j : ℕ => f (j+1)) v)
    (hb : ∀ a : ℝ, ((A:ℝ)+1) ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g A + ⟨-2,2⟩) v := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+((A:ℝ)+1))) (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
    have he : HasSum (fun j : ℕ => f (((j+A : ℕ):ℝ)+1)) (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
      rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1))]
      convert! hf using 1
      ring
    apply he.congr_fun
    intro j
    push_cast
    congr 1
    ring
  have hgeo := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (1/(S:ℝ))
  have hx (j : ℕ) : |f ((j:ℝ)+((A:ℝ)+1))| ≤ 1/(S:ℝ)*(1/2)^j :=
    (hb _ (by simp)).trans (far_terms hs j)
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hgeo.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hgeo
  have hh : Fits ⟨-2,2⟩ (v-∑ j ∈ range A, f ((j:ℝ)+1)) := by
    norm_num [Fits]
    constructor
    · rw [← div_le_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hl ⊢
      linarith only [hl]
    · rw [← le_div_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hr ⊢
      linarith only [hr]
  simpa only [add_sub_cancel] using (first_ok hg A).add hh

lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) A + ⟨-2,2⟩) (-deriv heightDensity (√s)) := by
  have hp : 0 < s := by linarith
  have hh := base_general (sqrt_pos_of_pos hp)
  rw [sq_sqrt hp.le] at hh
  refine far_fit hs (baseTerm s) _ hh ?_ (baseB_ok hx (by linarith) (by linarith))
  intro a ha
  have hA : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  have hA' : 21 ≤ a := by linarith
  have ha' : 1 ≤ a := by linarith
  have hu := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
  have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
  have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
  rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
    ← mul_assoc 1000]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ : a^2*s ≤ 3*a^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 0 ≤ a^2*s := by positivity
  rw [pol, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
    mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*s)), pow_nonneg (show 0 ≤ a by linarith) 4]

lemma test_eval {x y : Box} {s q : ℝ} (hx : Fits x s) (hy : Fits y q)
    (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) (hq : 3 ≤ q) (hq' : q ≤ 4) :
    Fits (firstBoxes (testB x y) A + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q)) := by
  have hp : 0 < s := by linarith
  have hc := (curvature_neg (show 2 ≤ s by linarith) (by linarith)).ne
  have hh : HasSum (fun j : ℕ => correctionTest s q ((j:ℝ)+1)) ((-curvature s)*(shiftQ s-q)) := by
    rw [show -curvature s*(shiftQ s-q) = (5*s/2-q)*(-curvature s) - bias s by
      unfold shiftQ; field_simp; ring]
    exact ((slope_sum hp).mul_left (5*s/2-q)).sub (bias_sum hp)
  refine far_fit hs _ _ hh ?_ (testB_ok hx hy (by linarith) (by linarith))
  intro a ha
  have hA : (20:ℝ) ≤ A := by exact_mod_cast Precision.minA
  have hA' : 21 ≤ a := by linarith
  rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
  exact mul_le_mul_of_nonneg_right (poly_bound hs hs' hq hq' (by linarith : 3 ≤ a)) (exp_pos _).le

lemma neg_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : x.hi < -(10^15)) : s < 0 := by
  have hh : (x.hi:ℝ) < -(10^15) := by exact_mod_cast hu
  have he : s*S ≤ ((x.hi+2:ℤ):ℝ) := h.2
  push_cast at he
  exact neg_of_mul_neg_left (by linarith : s*S < 0) S_pos.le

lemma pos_of_cert {x : Box} {s : ℝ} (h : Fits (x+⟨-2,2⟩) s)
    (hu : 10^15 < x.lo) : 0 < s := by
  have hh : (10:ℝ)^15 < x.lo := by exact_mod_cast hu
  have he : ((x.lo + -2:ℤ):ℝ) ≤ s*S := h.1
  push_cast at he
  exact pos_of_mul_pos_left (by linarith : 0 < s*S) S_pos.le

def val (z : ℤ) : ℝ := z / (S:ℝ)

lemma val_ok (b : Box) (hb : b.lo = b.hi) : Fits b (val b.lo) := by
  rw [Fits,val,div_mul_cancel₀ _ S_pos.ne',hb]
  exact ⟨le_rfl,le_rfl⟩

lemma val_s {z : ℤ} (h : 8*S ≤ 3*z ∧ 4*z ≤ 11*S) :
    8/3 ≤ val z ∧ val z ≤ 11/4 := by
  have hl : 8*(S:ℝ) ≤ 3*(z:ℝ) := by exact_mod_cast h.1
  have hu : 4*(z:ℝ) ≤ 11*(S:ℝ) := by exact_mod_cast h.2
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  constructor <;> linarith

lemma val_q {z : ℤ} (h : 3*S ≤ z ∧ z ≤ 4*S) :
    3 ≤ val z ∧ val z ≤ 4 := by
  rw [val, le_div_iff₀ S_pos,div_le_iff₀ S_pos]
  exact_mod_cast h

theorem fine_bounds (hv : Valid) {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    Fits betweenS (K^2) ∧ Fits ⟨leftQ.lo,rightQ.hi⟩ (shiftQ (K^2)) := by
  obtain ⟨hslo,hshi,hqlo,hqhi,h₁,h₂,h₃,h₄⟩ := hv
  have hd := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  have hl := val_s (z := leftS.lo) hslo
  have hr := val_s (z := rightS.lo) hshi
  have ha : √(val leftS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hb : √(val rightS.lo) ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hs : Fits betweenS (K^2) := by
    change (leftS.lo:ℝ) ≤ K^2*S ∧ K^2*S ≤ (rightS.lo:ℝ)
    rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
    change val leftS.lo ≤ K^2 ∧ K^2 ≤ val rightS.lo
    constructor
    · rw [← show √(val leftS.lo) ≤ K ↔ val leftS.lo ≤ K^2 by
        rw [sqrt_le_iff,and_iff_right hk.le]]
      by_contra! h
      have he := slope_strict (scale_range hk hm) ha h
      rw [hd] at he
      linarith only [neg_of_cert (base_eval (val_ok leftS rfl) hl.1 hl.2) h₁,he]
    · rw [← le_sqrt hk.le (by linarith : 0 ≤ val rightS.lo)]
      by_contra! h
      have he := slope_strict hb (scale_range hk hm) h
      rw [hd] at he
      linarith only [pos_of_cert (base_eval (val_ok rightS rfl) hr.1 hr.2) h₂,he]
  refine ⟨hs,?_⟩
  have hq := val_q (z := leftQ.lo) hqlo
  have hq' := val_q (z := rightQ.lo) hqhi
  obtain ⟨hs₁,hs₂⟩ := scale_refined hk hm
  have hp := neg_pos.mpr (scale_curv hk hm)
  change (leftQ.lo:ℝ) ≤ shiftQ (K^2)*S ∧ shiftQ (K^2)*S ≤ (rightQ.lo:ℝ)
  rw [← div_le_iff₀ S_pos,← le_div_iff₀ S_pos]
  change val leftQ.lo ≤ shiftQ (K^2) ∧ shiftQ (K^2) ≤ val rightQ.lo
  constructor
  · have hl' := pos_of_cert (test_eval hs (val_ok leftQ rfl) hs₁ hs₂ hq.1 hq.2) h₃
    exact le_of_lt (sub_pos.mp (pos_of_mul_pos_right hl' hp.le))
  · have hr' := neg_of_cert (test_eval hs (val_ok rightQ rfl) hs₁ hs₂ hq'.1 hq'.2) h₄
    exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right hr' hp.le))

end
end HeightSwitch.Rapid


namespace HeightSwitch.Rapid.High
def a0 : ℕ := 2679969859528661318968482068934634562079521416020698206308865265236834541836041029329383070380982915077932305098550171825487074761662754934844554453986673182983511847151824975652592449024699130409507295832009018103515349479227331882224030174470503860357442077598363755163079357484362934216956266969416618003936178853146240028450312375977485780675111205752155760701437787845839279779550505065039293085871295826256716991187974193346242719968970219345132686127214687352694241635855934800997901882226389974309519896753335825277304595205369794130514115964920893669250584434776633550365084295700197740345619405094566342407819073414544436086689038998307533758323690800257144941025768002855041458520586771422651299636774291457184551473013576308333218560365077893149353047752632003341023113148604007922687518961813458318364286910933613538566838008247728969685577639632025290849117076723842523165959407242462465327734548332526864318504273054067425055138061623049612545492697234266967554169310433078470206070165271723951860157577317891579022721823754287711684998236500029092283630582866891540522801006296029930062931450049108326153115363924820474600176033588082146332487273013601632203636306383453465670044213161313269560456951067382146981575069484390273432840372763539910322484563555553197042965314960490491393783984175995743525253292095620892908246041068198647104037942136156407988350430425237385602945960953455730207640662188609772885344618539699205052117156738454824442920016115590622584164981094523007979317396211627305253955206777803912742080191567450104425985247545660148636472807588950157436711578894010418795172821518633010015603845775526116067034460462446849229806455826590377632241961753802423078147633368742577430982446477668424068068675528277360881617684100940053318960602536513397348294072626540334522132734434264541343346707216343047460938247827229579456937432617945939645984387152358358087968686393862634856170309780610639204004483041259601641416287452454195974254419573323043935911419773253644252103481824416457294600760313722508079666831940935941426352384456135818703338717983173399685873237595263197616132674498030444406098807700587009024004490540053431621130976058303714538379606258724391367520145282742376067091461549653735480119131061299684014065486262111844344311716214249213236617344625382071373897031079483814466732214958982595272270701380280746159294837967289209573139988660713906121387844986973169429658314958269595180714352903929901689407575028580335835825320103082367706981090804752810565655058018262436517873317091452372249460491299021852587892624568927553162926308420195481256761670639145737849679917595270243215863400240966828370552635103395353602375521557655216512289269133921547087204416682206411507819089074788089462244577851603021857601733958134415719446624654483750157097737890706124824555226701722404456483007987686576710091012886386787424202671341854813806085756122674691955206364854056976334532053067899028583908932583366186092757615372447275286020457083515202714275815621573305380426858468272342044190299979018987377831211896098868797715648483397911703436284464669572811181617913870660084840738408232221284874477813274077834964880014274874894270863681001317760893955588338414633335513580931861081066098438218127006764361672861326856275866176849572335330515745993523121543351661503393594582143000967304850702617225986153556437485134539053957041425072355525783919450861928615993956298077546999261919930030450944115892913238912148553686982552215733674841347527415590835877302485521938153128269788996723652354046430816608872774893769252558251945084742048934146527111738420154240864208041140204518984066844906514720426428284313007863030861139043957651538598126213499435533240571103945964646819076377962493777110305472420273827983104649092183640804266789442136398023329528616380055608739297975714914810437759364535694125186358718338562815714200670959915801492475256426637518783390279862118413782818227396991434233226735807530427804192221420975880910840975510584851818348775258999605247787367405048183201982330176519525179866595961116929113168996284381404037280268797989726960866615221048678389973974854926988475142675246814846718000015643570391054593781832301400788505996435893165184681472022760933054417305918041203818252350896576602299474733614278047734121570264195478047187358887759538967820512416359281410652230916866731598724094484225753854264337923823298509581256131173082779265105038163300683038341454524353975117007433037866779377487472306293705360556013074147779775582804523952982241506140102936208149999223204956381398546513392233289767955310893800467912602985954437651754423159562112915250945286772245046865332254958878624555178629403835404904678213549289599215535679477029732667122885433130254506779387783840785361325909324333643895768947035271358398995894037074421837094123576045206665240283707174820331580004810273442993277116099849747044847629841742177473926610328464036853904302306429427536185810933988451734312864169381290946181209282784922841927495423596471961047854699629475502502277439204037026923367017093640305952722272646649010702000701255369597081188294017305957102547569484795568464678999528931429412119668285880396356431927819414941083139145434523021976791011800812437347621109713090048646412853744549454637623509095407057857250876461648033226862542561509461844932880980993057519446776933061568011279787323802573133558210798362278021775113457704766515871575269540187062539742871552081582585852636532018653744664149924882967002652562388041248244911323551284599744483141843036588756300229522489047012230856663551368411854520741667481257534364804099768250409012993842361997181265287136923714344147488221005682137604776192522181769862358939589115993949939789811650000148306649366272469687418153343959338539648703531660070761039857067076133742771155016703440196623741378867914018972930746211771735751357584997516461938123298948790044916631184420869737328698779661899161086769851003288036466010494961111004000953799141157767997651988466330989793121545905807639328067102223834068662487946888914505433441658843426618081976248499418999996250942844738300908059767353958448429728439310436549918753530377906618650014842037846831283461689137538140251682691218309797462142632931548944203111323921941808883822571047955644030673322688624838149158406075175343112680015363161671474414910682031750133669472957811076264498522845483243132591860133215254085421015380682875197601247576717750117306772057419652159063477322789869925755054789137873828258782315077556559144186001608686779913982988502486689152146276361117719626291003416601044937520679435782262861247959360355098855235682246793398021380272881830189943268779640101577989173634570433224922136256020278152942462037284927357972593511637829619089014529709869030839309062605587861254805417012134889537688291848622218286054318421254900573126855973117650250370120471150648791179204541969663027249810026520266882031308178966031747353977872728528617455877723878093533193323921046160210069777116255339815846330830089895104780655071677545245493191055051335523564202663347534261198654252263882354608998891640838834557998466550356445766401407964040250246577901675156779311637973553182484394408181254059575098756736558426138795119538022428479509065052004150300883709285189861851602983267065354099935761848370006904212264226971018965968990330911808457617198495664091510421468520846037158300242228656781749742416715057990868454780516980524386104374978951530247752091225983388057271511673997524600903753853744561098907027334261899624807687351361743085653588487485031533960319451313892894981964524589080228893219171850450697993644287723488366656439094817699418959949929217576958801602590408645303966439717850425113005259128941342974315732797166221357188435761234144083858089925539096813270605324128649262942210794190197582129304682842201105319535988958611396440182674244045819762412522777606621457066425200630473810909683168427217505062226906799556038020250213035942630399549496258136578896805715724258549435830070426438322944115384528145197654586239503693753691971332545716545076350564669953409204920458487790985183162740866561327897064265968763873891137086608337405643851776817225737117824912603948353071460699574767131540116424386004143367217144828886428807555381155891940304407059433326834401132414499760539619889173935262925692965007871074552778790220906905248976952832150214398820760113403774737355964342934143468339266413870821433246976086724517666489828074558757805352108547598089937109897274565422216204114767451756668386739402561911689314559802264846064071998965820009483774178000118055408085067105888091314057170523499939678780374660683090509940680266282909672674683117418922432588978580706923812399914713394644978707496227719067657673462572327080812844873505313952061069579066444380342227573830166329327388019104773409124813659673151159586458360751933879265944315662820125063917375364199575903589885412258844716975244912287794309719205576184172965197846833832879040332231482639430119123830009321852576112504789531747419033104162556596569166740833013297850255284064579123039320527461559541209388995861066383974830655288991536367551375986166187213747077704936148772945302766738689333842032745655396878038264929927635687312726022405727037889744035417138775804335474519494016673527114575408589502777131559622521738148157279606762606154579700590394005451180715445510436934156098282571958576567536677003661235442146731108695904662320614740512232952204373862672159362210636917379467589615116666539130351507591861505767859615915231940419323484765042727330236896070290586264077651716023069663629876907136754462919692165526097744359806813997505275680468882672999023519805089559538397468558230954161158971070988891871356326652416542084633485489713417699342295311218550499111192995718927019128593386892807084030902234072600051261734636878874278659852700965744885252877633623403787156386032489772931367816098162206600329504935825522568280322326941316594259290773506576680077539455170930698597409081443828495974105967335973720189907360697628950862472793694836250292106977946063234502551841045824446994951661833618850721913132755524981854544776750493055627438592768030514720665514461854030871083483568376171858543820551215184129761862007643352512396329896580971048438398299405460549888719894725550405969956155592552771014842839049594934909635154001788895157263662511912793259522169151381777694201791145267193545892005273772644612711146153701001476395801963269201592891811868810931775706339541390852209058634088929721002181106874669877342025041346941096888583804482511279333265963649703988644172607457119992201867430854891823038292641853520805064813954615481065223067094552427234632239829583200750127196803261009615692313256658138079823331690454557038672999303564697088074652659531212204321368768139182367368225212884986026619736814153625836594485568682295994454555442673041701666979562279872963849841445776291794114698962612138421157897156606276968318307680502402211912607404197561577291791361751745336163650631254967464134584531432018590789506033954165930283595184224277339035891580209279796115308351335212664010918109620903081823464802184357624008282655395901392187434147683316516673634959839383428052393085334438622692743779235919057103849276839350420044034284015556242854030364563926990534580258857474482035014374391463836118391514636868517765672273837004950609430375592407960696501234379140512457507055538644740070962117103141233250050264384073172815788067465982175175465854707639368298847429909391361967558033006531178471953330795778921636483823782377535097578856640896864589386606876218254423560970727772987890599292674174034231284104476849985209512660497545712660916932234477022478954160899508851892107021363823994535670271093047118940528222503071714452859925861289107250737066485628580366485824787409107349289055114954195179085854168248795160598685169170653142080697157040181610515886718253341763637531256540194273907427936193597299920240777888548370089227956687347996890518265778130008717577927108079031540764107657247113152264617861675945319185888411595300540838949763390694843744817582983675481355008630727758812295424079161477052657320952280570144633294346038162811392527968850028802342195390584770078500821921967548244124537827410468675617360676985106748040925599119340704271187130890787590555866669711955761616855747702999924757441479746079140863480690912683662866481592287472394148358251207693795500785044802979507994822911536146920642061000137566363346126220251519638139696779613484279385702514186570839799709480051609247527185632416421046378079216280771492396217758415901554686198120263797943726722147310535861150789373124161745427705636832852722909014383584822547593815701324567845588607413982372594293188994729658424695600931113123133397009074173267478161341376182316879433819721713548279237053956823239060588074024644301109425209424317199172906871453602693046277458646715854120127520877649711065862627777886720008828390877154395343102335099037861242640697230309955158185169891842163355551506959937538696168866923596604393036005230515246888552179303939440285791862244806420411200032661345430206424857281087046511410050592362692930464491558345582756623344899405653996894576004280137262671703462468076926612553606143678295251491884391638834577249315819814997392672358941347439071042828100124388624396181325138618749827553886615294785298308725699987413514633374733535588413756280396980524906417030400129766616287077117755030925510311942550999661065868359765362961989582933118308989711229459938450742282829666804396782441973286851113658884820044970640893994856260090483852465585265724435678712986976588222519437188488982284525618996296510546141912134103463207505359426034765368991931972275055044791353883769841133319921261521754402091146582689313216614142535612570748382081181206898562548469824771415494387854806352712943145419804840057854754991558229443932106745532244710993428993455737706931562001142187581294240211080929359446095414107640339365832301479609639928346130108507731374065863345154981899739247254123398427751194962078446082964208280370631619622913273647408099752119236485483206251843416875570915840584995510952117707527925842016971104460974415011947384282120628877987554240662704891492845829325186656119263197407249523365429858500071289784053836052710538402659002019169502665381078463350311960184618428885448246674364769938531770965050118147888983882342626862090627849701868225710290392764579216293577894732195923265565350481712016159632785570029675579845927617671243427469694250934494484255548029603155696163492945123339972965022044823021022261569834132592580124360620551344697018552667015133243051353479581293372034682129688708433636015193450935466809996231784939204906603312380276241055415033223861627469679549999678294177129011004356502052762721016254609605541046404445471029314958217708909738775090985561542206120555699299321700593352535730336934900770336582933990345131876779983973955767036596871393924502276099134521683533380002092321540852527464074913015416460327698492256936862751932203324372416965889694258584226144506735081170526694150465852604220628616142542157775135946381376206884911694309880483042586775787143466290131380442037384551071653502697380446296246300483161885600037055962082782882496406640396477828694135643600568946510584781879722729306265427474069846983441474986924210140296684188051704513993300108841714485366087048760510951912568917881258968714370816504328165766024761296206931048455607549043813744058407279952720554018847206101962872615491622143872633137779136457843057846712407601598342555232130146306092238590912705367139440709474593541496779702336906396283597363922517784626131685033248695306124760798245600763963932851448365884101110289911410961006755548834995970089266280075804509296727423154399047608960275355253893826837662505588002821780943704702306602929596048442589673001065207524612234716469924218633344756502863218806739082479697144313607424429308588904207987091642051787826671751745421331542584405842014289189398337790328158933212834275175532132815884577445942199885918332622896696074711841510223866152030176454736360766598991407989922649601842397221687181527001289641434705231392885503829963089580775139054328145313038956125449837201818781471037572705385424039373459069361587219820770589768012346078451826283686656855361271156973194491838451057119149334387994540579265294932754644513384909720810602043923362023780735231504749581680480903185305141413405202227620631825668471793510975193311054805903385538543231830213742595761816714745529660821289499207097079797835706989716041364818152253693386004155758674960768919719203544197344511409260769475283831334111010393904029704770487455614218822067885748741886956566282736258775045214448081673655122258743776294136101565830445664330668124993118325299177544650550687773593148452143731652939951971785431616802893674877945391567028170258546802026132680464084823940633914134985217863838260534713695488777517891259904553710934814376562448738789718613966773839909891413950278438474038453553978123161408586644271822572744514826060929647456220234320455250151018272729244883938250030892005008852942603988156459127481984357398949377145885755191785073776412061256950843089117930676703558771345664910368915781340900570314790875088455330283760635444644435240409849458471853099333052170149234963167101210527986708632882396271279065887991954185191767830565084169270677088266332790217381796612772415596658282967884479439997018451111031164803547436981618990486475350807823988659617255236270191357246573806470612170675724919164424093072092165679222037659940211697262828111914114321826257128852791702273280727611576367512822375510773685376419161236441577137557703662636202894135138728294500281530115755778940178292145074361463940036525750805320172762561183971727123160557925484532313955151297220978238958013972053522434795051448655011710869985321294595980209651399586247995355943449610981581455065231953248945590804983524119270401062676064364648463073516445608088441252558743406019035612307845358276164350894329079842200264787410823454195122487621857126982358707296976077034087636932010064583496977070458775277308342604182843800893650851042037548373740416932869490890424147110278799344598693723745408726283790712789168505919587861563252080233403919582247253581269251084628297851567205581326442983970957888896948918986828792830628835672990492983148994815611689781779007573153384764619206176052110811898058076573909727014378060152425345906859164099092237645835478614072178428388486280156480478786875644615169621919568764236012552876016657169082609450390828951881020566962631088516867466450626745261535516263905253505075767914377838150118160129614911650487891755428790481753905723200990672485670894740319727402256698703956786501084595125166987043795883098651277497116910912317601489105658112013404484034336014353269900068177453896000866217601839809051082617755136847393749203559357343441620045950560023474425373374773126363085389118087674081343331309668131599167471865205481648543434756212970956007937898353947413513540048479519133869647997580826700901610556647019036470158695267520716683955880688551221903033496077469542305964772652255554214789864109106967623226099708151607610474145319475166993469367829715151958804222148439018035688107733907626293952345964059135833598601329641351753911794155764466842465952454336611439401623890569094794210364323349411150130894269816678241829003402422685363505695846667043202708336695004145311932970587692709582046838503551751682383020581745511972608747029835820052150400917665068105006297461773475233154379994912100262396249205610094398132907241235818396950842388134025099180152328501713954040659497125681847328479954879662345608091975361184331321614319144852516893659594565234268919843544551921406482124066102285677536288954260979978039951721906181492524605635106467450074790114928353373967061506773950104704025603340044896907660307025755562940284717639020331371228694822188952650408349108069214164526702667717528396213431520213461565103989857468166927100301906446235799042255720105482866312340476544858028861024170432437527970993512496648602882811407355184817672
def b0 : ℕ := 35934147640689834124489890504675840357748729485387611967898599838661336531813703504629509415059089431063203943830214930180350670090031076459922946664606555136042278676811368479793547385087902805633941832777705347959886266327089588261927560940277154170432567407069966516483595306508484330429728323954376538904948805085652624247545364551140793442893655488354096502095620087835497172323016561607745895838676484560025014708471331351990867110603627149522681177431267981163629549782841374653988938440440106612511378306874246245646836508464889363878769252167318537727900814725083839607960432225310837264867256834399618297452861973583211772657477284393892879743367805885355418286779805440878165872415803028143149909625314135187756521262310706424434500868337171699777942081549315544542532436753396712812583327690215857408062338474766722231073316956175576800187176702350281595188627189824149523518336087833068306809324051674578684620926646209603384068500045805831524255449665065189073369882223427146648063851522854324458621326137038301459688639261090428130751299239358856722308915001315511760422877884357242878804782360607710135381315316332667732506173601603344631513503190726262991468780331393133605908223119214056064224641571785536232530606421539861611272428274891636147889283218850679885575405866082632260223350913655808840899366284739952795749778237394905932898257762835224352830288642608912082033985633676048242835058246837326723281606730093051417341991513186902163132964257833608854897430014725848470214266581391252973834043879660356269836843574757502919519239832719551234711903313762293740223136331150371216686176510648224938700625470547979021378316375747730909544122508478302759657608380902109176092851166680537470469104696229371083961418872499073032362887935508594595872647168877918932613255429915017704587994760497861693876407863562775335581770479379652227532623645331386652824030266987250378505720803235141575185705269523817304767207178342297288827580620937531005999587197765821449527476452432743182670111288855895114782486278810885115663148308113395406192181837789378349875837083242045543487238646060282126732003936443903642411723757826420221303550911796823691024527753551854146426788441633032540487672699815614746159527128391331917454008887095259904849740423043660251315640601109911920075411921320116733070458279269366236227348241817398263388620461655246371148791631312602842192139324211577840551972830849177513279623263678330259758182050273035463960789131413256762032341174361492560263144766107901316891162336869062645473540630104384044247347463085362622898405306817003571138846877316252693619163229328943278012818080134778686640178122874570133099256112406148716839102375339928830592014823141957497712159132416833028311675161451042796715159317600386674313199812600959316495985800820033611568156977636310432892450667435705266932827335922994113476683341361486534155363258470377010240334036058936407384860466347710904319062558072038156900230011873642414671798591345649928469669112534039761197057071878910087998979968506892580303900728017211521801577253480783653033075682406226072228193339249434109361736012629522871912685522965380526253385002805340718751987951385970540872756279685098566639377324735676149969188201995971368009468670876533154138076901720039305335612705629344343264391310779294935082647620983739921757679480620774311179378836141745103985961946176927510026965052918330445777240050333752084821172009156624500559204762786621305529819823613521095856566374984434384650641708259494722180500289398414214932301303342074445013027054665985307985677019948271986472570720053998497533232908501545101808810439444669912842477424658061700796555167760728648691199111558548510322715211002859543290427191916011808784294573078851373462766024332566033245505966940506802649596423791019563859567160340117524754010540957387621513137229382966370682430311588447377440480897908722513300218427259039512299210487034234841300531577075419551629640190339391646739073553463610613145064342940486314987316355836052607660337741081866391758688158169960705851187212665163990258659441838089616455831974130766182206264388302460061892072155376394684152615529941293855378937375609316504013176865831819014524735316628399025235184035793052980807971793966716142375444476444596783824014126136147350184903469104581240477029467577163889122238812035909040540880611631983122027343334850879210439633731376391858450786164084160420491653944265195447569944170937055418333154783193079832483883429418679718048850484670315101760295897654666543780888768843008614131891898305079136200793871142397916196182197216795147927734636694379915916559543623075324941873211487193817667207500094730217757125123534736619854167862811499144717980979290096474878897085973285370856155475813369621432749144444597012245233952261714288230657378984833116643779744914134274011152309848102392422263527502367568970353941071330855959471810922395141240203574751709874983935250747725071668629753600857674372544775995746467617065094192910876562696719034996038644175703495471654591142635389594575358601395332399976442263551961942689566701184771547540458174040865194867323526095729221816848778719795256135564836627853229415667592864580325513112753221685698378886672980696990407478607391156132477652545095494295056791891487602886071544357971508913317494119011639449558305459953946271585828862081087364190720020797115579248524911957394363778484624794303751612475206618102245957855786424055913674405969812984196099533848825044142744623126533737354374238572490851251719211514711786430307922285227975605890912129813097657110900274870950162626956523163810530558857371508853852765568792154657815050381271045198431873758022130814688101634672572692467782811954956673604687384820664318951991173300348207103311647463083475426171145858534101357508026783562554028036243219957685516206401653107284334647217991802376049422635423362073433753536454963425422077602357625637943069722552371918139080487716441880882885882023478043991387613025951008712247137786224631458305147144424198560337441544252769948669938004439291953238244768589442021536238243251945270960914823272727740777525576400193448281972324456973179282283485506682128991873771262855117071911275930189273707586848126226448059563113995568892554286121349034948102759044353904323498900964031403979472918741220073729062006421559902370055139353763439326702217385636108966479327701434345583166257465187375065048472056547591952752680667319909651982714561600226885723185343215651192875913516087252928351221307631510296089441136497713623924442887547733152810916223534154212280082705911596438533185870899099015522173337471867588218678404452505314709613694061853960632251563734205142940560855719916532048859190291636787722315579056312982445239400954031743513028373475097441519375331363762802558796843992493605211426432753473183251054160650174044970106326421792212882437082396125378268827201716178354001393272526393797011607838108959195654137784962062434153002945456981066843964736161118180260240468299384562874791310569672202311391241285643964529705723654414237117739517999061991500798981637553763100059407060102801553404664211630720843923763748255805998220875314963298067209954934196549464718102954474730883745447795977261005864405615812444007903342985900061723791529433543035702083864952463596657258042342325638664039210726200734588004860293687029314582291961615911215484984641297208695157361790507451377043190747464883315040632320995565166794931425274753330458498822570760090323043578623090654548097882728753596247466322501474493944818512718646606727018697853921645947623641134769188426237400279621588392639975995347656425302550805136432385304276110766235321568594091293070751547888053298879389151420022742571755109552195176336227620538446207068039944800996506941378460457098494745203922542114225738921898200332805389228176331469595029374004192405726036767205279764124429709665297313204491627199423626271597719850819237208828907535065412246341962396577494826232716141254800768198981261939697396807326317495394256852867372547664121141264574709639725241388043422690546834626881783535737293981959007625113944077784709961339029486107962145986612754440401404500137892818263707011214184550864659599413230560084995295212275681839443102505687265732324660014020204715196591721285686609668225901076265991557282125869777834474185694275557798316983135639009820095060626950418927915097961184818792383024004782515358696371440623163708451734101388457813510974978939179727047240088776477068456801350394221696728487548759660751216319336771100757158955201087341082380807413585557908868549633749921355022872788084413892066280950055250002772237800430174198015689400762523205045365729612952707485243535723034814496064032465367629653486434517506917491929847672233295932970663342122657509434693820819612699823751691377358366316734558354305352781063653940824430898292091352719856805125842700974622421167937708882515650253729452752500154147822456543429000815821691072119210694330336319450818253276393675685455984115126500944573956314683941528513013900295855886862666352619096873607596674535631705059906836798335564344576769662408981970399720623508695726235436351435735388690640336823762543010720280650316097244687318098352988832191717802406876602075326309815685164486773440268672544820921019612079390769358125424378793641898961619314881032353571073635995220126592485915931633976572792285687565129421961378058846347985753775655871234610107471568084747032615029979851102081304092540616102336737852815740531120241612560686903026284286819870698143581005104068986986287701969256816091548833817841842245988553390616156006780565051048006853234831804583761849086928419848430574472843246821032470870914362917227980676042125699382322789245878514650601468095604087449751309805191722119734002286220202667580560706834474473180638222262505091325082842201290830983636141571081699713678771267351455468379720514691956881526249734508316793366500498175784614926581093577306699163769253677433847580733930886973959186841371562201922999985781368481089374074457722629724010958382736378575861085423840720745266823027652570049335764011527742684332307921060955437290189482317689290254716590126573851532572468248866528875208228942954104477613835287789822323531527067106771103186030458206872467754511410344980071380209159082843666474346449888335629319744894131360140578562469852660535831898031848475511816828979899054125717906004740130217779000030189292836534074913616690944261592207818462407379531018878033541649651237856331966593399109529316813867428134806550593455046187222915212474595217226834814161784974046554558459889525068854185391792565328805695829431359783164610110595574335636737273861962478892815888028728551411483659955259758639955572233882953677532941957503646353233694511191594014137821991137715395069775461377762519054094479992550810357627805042769563142191608682532210687790921967352457302583664237292964253728557899139398803576116719431690188496107317254807354124654310794895472311372053228789526369433298727561953459222901533526625567124154740599198801881143100486510297854127653327257863429350016691127476262047855154000896324228678711463291616305646947166363811766270075502108051947643996566416614802715503015849405233276697009199787688420858137004588951726547739559670129782211206141902828840095423657027652584295458187260473771113108895586286125996779589454010347865625300419550502215118319178771858222279218581760786596889607410132993554951285394606398420339941630922380344560754277325110796786738189704117023604578216490045733619528099720843393807328325921171345642020548318584243915937684998539799202290448491849575271449059813611609806194547103885658294461684573419248251528067490876967726144121293184540598539846694372992321364857933706975208373203903495199257776213727316301118801450479145143754630947508136002768136276712462286075985950438231531653054677177678300392190572604192614874791546710881836902553301882615016932907510055319672082159044128741627963288781781386731291829360409693492008024487706487335570054505382227460216566513807187204510969168825924359671582053329808456718679647442488171533477998614410911431942958307106820748169887569294192603046793333168556623859283539671667885638429353826632796939344242547717367139996574173936962599562545450887088040338881107121556055711164718095434622280402668080242984305037587435067496452495286445922722222372518986230174959741981766567352240312606193641201156757512255689903111286167926141781351352890150876416622341210043113435155204193144211281794385864190036424442083996223139207677906714912250134018422538906226278084314386635924300879951167655847675534106108145947578947981121152402589075015874920782248706552739688147877590286272834466351904517332471610972009937962705030810176579472077123042840033562730957743203275289747685123586810029043105468966131775415709543147515609001463373045200316215954845439186889675750652880618555865924692290823454715948123952755415867712330499816953001929203500213267533313029080026755384006259638466539284467091653628596929578544358347195157183158919385112524102156264282559092214601648467233185964579824810349076295074119892695016373546975418155046975031523058271310800750159209244054187962110963235952923775463510137678829307787624172960579368556911670315462713783580521944873090563923584482768835466486770806054813156751619330124502213469026599528381667922361694421487033140675569186495283857241062179958071496546303279692662664218478798294934949064480295637222370701970293518208954104619328561259305383113289041769564830864109066576068662787146270016600917389252236939584503887219648304148179211125972650146873117822983245761211490985697686872609112303372003158651641357856520152974437724341852965555358082282397506762490881564402989604457044933633276146060323494001463316602846734921545191553892242619115019405083827378356234236946118005553282198207106691582118030265644932917862026025144030421013780911880357094978397983148437515098357299134205640987461601995630121793567844664985389495222243809422074813580516030037527695933089280228135888754181928047891246074560646167528539835103075403373043593127524808430779187132430891795284571006563248682213911285662625707954801931419313811176217955937362312423107399448088381164406000922008180099277895553002826854270042051081311399002716054948993562733303912937930276463375416347438974552750419006604147091436413531872206094770069395311461422583954267030434969674254067937421922219936837460761073300234803548763906695629394970800244395999178366095389544200977414428108624159024835813339113269885452223362917457039866348999468603542971121379559272141858113475473240062265378410000034373029639446342009970679103915586823721389891491521532179448905426488231667174351759172529503299213713332509870220666136425831744762868137096690069916530906442415194948775153478818669941318231577749011723573248071476395237103887567017980742478789180506373269254685838619341669910896511661892803809957404956142809612380905914852826956939410242292336339093942122482832050869006692349810436584916541137315736076468802264716046570912046580897157680994221691604915336454471967713815976663975260982719244369178722727507029048799462525466905448511045093763056067744944606978628536529045011548302880264885868111065614459326610779582482491063227921767176189358322788817774757903715173016867021036668784090140574564606997465995251478997568717002204376915222463924697468485050411443368729612963081776441729392621760798700902972204851517641982036378781254728268433251702578420388252481742436243484438652117159150644659205146003717783691341274789924355800765106332249282037069834461960373094555929592285716674799513151045688177206129660629363379773302316309624387820352289426090426445604161209171136549031142939567238074028295689333414537303927507400114616388838770182104075205612014947264919931865187650610008688786809949354185203407040904570554488845153457023775988395416129740112458891544810256714993113170286710532234554707002302494179223050832758200718020544019954941228736741723188078071616979401727664199302575285419753270918651796328891199912732529782036962023249730771506877726001992220112555101691594181321209236865529503077821158235166245250751611243986120257795633133886392160892428422165626952867562582411625671175432145243412433134853671579768867850210486294228599760940134705035062986596126906268313235902841533016047581691538830705398248830716366983204417303264252377807197084571191909865366127607707960407777190302961284313905093535345273037230979522649857248207823236952965000510244325926398413796536139235547068206231924253527344120939143583584104300772907660610462901394328480812386739372374161557654433552258509488478322285141163318403551259012188108918669764958577913986209293429654427855556708292570048605688447042831787646075715905406059275768630608460365855119099832335107191701240358686780467569818702068067250526971872805095535694456823115400357721591107631482810704480063655343660579831947790980352047065395051185518347215391006148758472702739303654027389265438905903849942876699077192445013604193095592911723500064687465201776495661304230484518385573367496015445624277026740113079670972392090468653975937252916898878296159622563393176082259953086332711449100034434223810872776057460807008562729513354407014155100843521642637637268858813669672571990921195151325883014644717108955285309149946160848763378020579190499784234887365486809478920406657936050290289149416780001924316585127914606893478721651943706969432124161009994852586357487037616677357047131093076482440518150775427859555013577945148689237428912624891730067305148489820615918701548338865328849356269357860165041875811882018853048377338201654040270435362971614912625113112215377091201923660425600503575217107216100408194796705431752647695522869512057839816235515577387807778767835515435873231824652187780040091389742602515561155257932894181600673486159909855961102154329459429784872620163692944229474801434822037256513641265388135246419195681998437147232869025745585655690783850422116255387271977740850295896877086501889161182970378319981359566684582280273888411787877676680793951336709848521633616844115900023642667650245884787609280700050524546009870613357935984484716769244379090572485321436723696036096885469890503535426874796347477479158073834005812760838512961680665414332650525898862318961610558629699614159641280490517614019111792487772053396437798473098775895596470615929591866137732560755333549677862350140123868119392310262447489709887161929257036493807114794042613184841286107704800107013866634827172999931385960919695687746051558918535946721141402496473982106790152808189631012130594701196075354063952995443936956489538261667564273745493351654026818115730594586168819681246404554212266931697368637941536508881761071497682982190606942820007018583383259012797477474938982193722859605687549809252187758916991009963024957059908517202562498846897123386223745344629578108788530197693646614213009754354188219478048556084930282600264424267757447144194970188223434803754030276303060428859281712176017424420272180600758711530384336243878970183403086386222557594161801241322914363462335408644022347850732975266760574202339516033006667319413080211282022988128476207830902757379088027341482467462768997943016796276583636599413279815046042157988872005630400057438604399480102166166207960676075861705462681414495484856855892691469354641172061514243228166949019141524973886350451964838856426606155294114518763415740309154705092531010692222013383658191116352118228669440575387120456041451247328868765406154235974494698469508271827649280792496793106268850291006475554074884575747499643965274911610400503595661240292350275977734646034532812273150148710557724222551013965754772519870066710762814855015260689068036746422883475174335388216708965941428728992688446491390789226523745620022130577540713410791733485109598644450836206250349609125999410064416688853647112320795444095050373359328935331081880784116496625532499169885034948869381955336527017454098688167233996490797516020985031364216353330684963963885499741756574110868472187234813219579452919766777142462629982963220547826962568438335849341255369379537170177455922586271

local instance config : Data where
  S := (10^201)^100
  N := 900
  A := 134
  exponent := 6075
  sl := (a0-1:ℤ)*10^36
  su := (a0+2:ℤ)*10^36
  ql := (b0-1:ℤ)*10^44
  qu := (b0+2:ℤ)*10^44

set_option maxRecDepth 100000 in
local instance quality : Precision := by
  constructor <;> decide +kernel


end HeightSwitch.Rapid.High

namespace HeightSwitch.Rapid.High
attribute [local instance] config quality
set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
theorem valid : Valid := by decide +kernel

end HeightSwitch.Rapid.High

namespace HeightSwitch.Rapid.Fast
open Finset OMA.S_oeis_a259899
open HeightSwitch.Lattice (Step Threat threat_of_small mul_interval)
open Data

def bit (m b x : ℕ) : Bool := decide ((b / 2^(x%m))%2 = 1)
def full (m b : ℕ) : Bool := (List.range m).all fun v => bit m b (v^2)

lemma square_bit {m b : ℕ} (hm : 0 < m) (hf : full m b = true) (L : ℕ) :
    bit m b (L^2) = true := by
  unfold full at hf
  have hu := List.all_eq_true.mp hf (L%m) (List.mem_range.mpr (Nat.mod_lt L hm))
  have hh : (L%m)^2 % m = L^2 % m := by simp [pow_two,Nat.mul_mod_mod,Nat.mod_mul_mod]
  simpa only [bit,hh] using hu

def masks (x : ℕ) :=
  bit 64 144680414395695635 x &&
  bit 63 288872697407275667 x &&
  bit 55 615814660213299 x &&
  bit 221 1902691931378299041757545416576313148667104431336290058356702519827 x &&
  bit 19 199411 x &&
  bit 23 340831 x &&
  bit 29 332473075 x &&
  bit 31 303908791 x &&
  bit 37 96068509339 x &&
  bit 41 1870503675703 x &&
  bit 43 3678700564051 x &&
  bit 47 4626135339999 x &&
  bit 53 5310023542746835 x &&
  bit 59 156326468341437115 x &&
  bit 61 1662926210933060155 x &&
  bit 67 61808106872519771731 x &&
  bit 71 20052041432995567487 x &&
  bit 73 9059857384996697084767 x &&
  bit 79 89932533647391829339959 x

lemma square_masks (L : ℕ) : masks (L^2) = true := by
  simp only [masks,Bool.and_eq_true]
  repeat' first | constructor | exact square_bit (by decide) (by decide +kernel) L

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  if k < A ∨ B < k then true else
    !(masks k)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [clearRun,Bool.and_eq_true] at ht
    rcases lt_or_eq_of_le (show u ≤ d+j by omega) with h|rfl
    · exact ih ht.1 h
    · exact ht.2

lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False := by
  have hp : v*p ≡ 1 [ZMOD (M:ℤ)] := hv
  have ht : (p:ℤ)*(L:ℤ)^2-M*n ≡ (p:ℤ)*(L:ℤ)^2 [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_sub_cancel]
    exact dvd_mul_right _ _
  have heq : v*(p*(L:ℤ)^2-M*n) ≡ (L:ℤ)^2 [ZMOD (M:ℤ)] := by
    apply (ht.mul_left v).trans
    rw [← mul_assoc]
    simpa using hp.mul_right ((L:ℤ)^2)
  have hb := hr
  have hlt : (L:ℤ)^2 < M := by exact_mod_cast hb.trans_lt hM
  have hval : (v*(p*(L:ℤ)^2-M*n)%M).toNat = L^2 := by
    rw [heq, Int.emod_eq_of_lt (by positivity) hlt,← Int.natCast_pow,Int.toNat_natCast]

  simp only [clearAt,hval,hl.not_gt,hr.not_gt,or_self,if_false,square_masks,Bool.not_true,
    Bool.false_eq_true] at he


noncomputable section
variable [Data] [Precision]
def initial : Step := ⟨S.toNat,sl.toNat,0,1,1,0,1⟩

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*sl-M*S) 0 * (B:ℤ)

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*su-M*S) 0 * (B:ℤ)

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if (c.den-1) < A then scan c.next A j
    else if band A (c.den-1) c.num c.den c.inv then scan c.next ((c.den-1)+1) j
    else A


def limit (fuel : ℕ) := scan initial (103^2) fuel

lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False := by
  let D := 2*(A:ℤ)
  let l := -((-lower p M B)/S)
  let m := ((D*upper p M B+p*S)/(D*S)+1-l).toNat
  let d := (p:ℤ)*L^2-M*n
  have hp : (0:ℤ) < S := by exact_mod_cast S_pos
  have hd : 0 < D := by dsimp [D]; positivity
  change (decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lower p M B ∧
    D*upper p M B+p*S < (l+m)*D*S) && clearRun A B M v l m) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hM,hv,ha,hb⟩,hc⟩ := ht
  have hd1 : l ≤ d := by
    have hu : l-1 < d := lt_of_mul_lt_mul_right (ha.trans_le h₁) hp.le
    exact Int.sub_one_lt_iff.mp hu
  have hd2 : d < l+m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd hp).le
    rw [← mul_assoc (l+m:ℤ),show d*(D*S) = D*(d*S) by ring]
    exact lt_of_le_of_lt h₂ hb
  exact excluded hl hr hM hv (clearRun_spec hc d hd1 hd2)

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hn.trans hr
  have ha : (A:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast hl
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₁ := mul_interval
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 hp) (le_refl ((M:ℝ)*S)))
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.2 hp) (le_refl ((M:ℝ)*S)))
    (Nat.cast_nonneg (α := ℝ) n) hn'
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hq.1 hp) h₁.1
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left hq.2 hp) h₁.2
  have h₄ : 2*(A:ℝ)*((L:ℝ)^2-s*n-q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr0.le) hr1
  dsimp only [betweenS] at h₂ h₃
  have hS := S_pos
  apply band_impossible (n := n) hA hl hr ht
  · rw [← Int.cast_le (R := ℝ),lower]
    push_cast
    linear_combination h₂ + (p:ℝ)*(S:ℝ)*hr0.le
  · rw [← Int.cast_le (R := ℝ),upper]
    push_cast
    linear_combination 2*(A:ℝ)*h₃ + (p:ℝ)*(S:ℝ)*h₄

lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L := by
  induction fuel generalizing c A with
  | zero => rw [scan] at hr; exact (hr.not_ge hl).elim
  | succ j ih =>
    rw [scan] at hr
    split at hr
    · exact ih c.next A hA hl hr
    · split at hr
      · rename_i ht
        rcases le_or_gt (L^2) (c.den-1) with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim



def state : ℕ → Step
  | 0 => initial
  | n+1 => (state n).next

def cut (i : ℕ) := max (103^2) (state i).prevDen
def OK (i len : ℕ) := cut (i+len) ≤ scan (state i) (cut i) len
instance (i len : ℕ) : Decidable (OK i len) := by unfold OK; infer_instance

def UpTo (i : ℕ) := ∀ (s q : ℝ), Fits betweenS s → Fits ⟨leftQ.lo,rightQ.hi⟩ q →
  ∀ L : ℕ, 103 ≤ L → L^2 < cut i → ¬ Threat s q L

omit [Precision] in
lemma start : UpTo 0 := by
  intro s q hs hq L hL he
  have ht : cut 0 = 103^2 := rfl
  rw [ht] at he
  exact False.elim (he.not_ge (Nat.pow_le_pow_left hL 2))

lemma more {i len : ℕ} (h : UpTo i) (he : OK i len) : UpTo (i+len) := by
  intro s q hs hq L hL hu
  rcases lt_or_ge (L^2) (cut i) with hl|hl
  · exact h s q hs hq L hL hl
  · exact scan_safe hs hq (state i) (cut i) len L
      (lt_of_lt_of_le (by decide : 0 < 103^2) (le_max_left _ _)) hl (hu.trans_le he)

end
end HeightSwitch.Rapid.Fast

namespace HeightSwitch.Rapid.Fast
open Real Finset OMA.S_oeis_a259899 Data
open HeightSwitch.Lattice (threat_of_small)
noncomputable section
variable [Data] [Precision]
variable (hv : Valid) (fuel : ℕ) (passed : UpTo fuel)
include hv passed

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : (h+2)^2 < (cut fuel)) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hv hk hm
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  exact le_of_not_gt (fun ht => passed _ _ hs hq _ hl hu (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : (h+2)^2 < (cut fuel)) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hv fuel passed hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < ((cut fuel):ℝ)) :
    (modalHeight n:ℤ) = guess (K^2) n := by
  have hp := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  obtain ⟨hl,hr⟩ := all_rows hk hm n hn
  refine le_antisymm ?_ hl
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  let h := modalHeight n - 1
  have he : (h:ℤ) < modalHeight n := by unfold h; omega
  have hf := floor_boundary (q := shiftQ (K^2)) hp n h (by positivity)
  have hg := (floor_boundary (q := shiftQ (K^2)) hp (n+1) h (by positivity)).mpr (he.trans_le hr)
  have hs := ((boundary_le hp _ _).mp hg).trans_lt hu
  have hlim : (h+2)^2 < cut fuel := by exact_mod_cast hs
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hv fuel passed hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith [(scale_bounds hk hm).1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega

theorem certify {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (hc : 3*N+7 < (cut fuel))
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hv fuel passed hk hm n hn ?_⟩
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hx : 3*(N:ℝ)+7 < (cut fuel:ℝ) := by exact_mod_cast hc
  have ht : (n:ℝ) ≤ N := by exact_mod_cast hu
  rw [Nat.cast_succ] at he ⊢
  linarith only [ht,hx,he,hq.2]
end
end HeightSwitch.Rapid.Fast

namespace HeightSwitch.Rapid.Fast
attribute [local instance] High.config High.quality
section
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma far : 4*(10^200)^50 < cut 19295 := by decide +kernel
lemma pass1000 : UpTo 1000 := more (i := 0) (len := 1000) start (by decide +kernel)
lemma pass2000 : UpTo 2000 := more (i := 1000) (len := 1000) pass1000 (by decide +kernel)
lemma pass3000 : UpTo 3000 := more (i := 2000) (len := 1000) pass2000 (by decide +kernel)
lemma pass4000 : UpTo 4000 := more (i := 3000) (len := 1000) pass3000 (by decide +kernel)
lemma pass5000 : UpTo 5000 := more (i := 4000) (len := 1000) pass4000 (by decide +kernel)
lemma pass6000 : UpTo 6000 := more (i := 5000) (len := 1000) pass5000 (by decide +kernel)
lemma pass7000 : UpTo 7000 := more (i := 6000) (len := 1000) pass6000 (by decide +kernel)
lemma pass8000 : UpTo 8000 := more (i := 7000) (len := 1000) pass7000 (by decide +kernel)
lemma pass9000 : UpTo 9000 := more (i := 8000) (len := 1000) pass8000 (by decide +kernel)
lemma pass10000 : UpTo 10000 := more (i := 9000) (len := 1000) pass9000 (by decide +kernel)
lemma pass11000 : UpTo 11000 := more (i := 10000) (len := 1000) pass10000 (by decide +kernel)
lemma pass12000 : UpTo 12000 := more (i := 11000) (len := 1000) pass11000 (by decide +kernel)
lemma pass13000 : UpTo 13000 := more (i := 12000) (len := 1000) pass12000 (by decide +kernel)
lemma pass14000 : UpTo 14000 := more (i := 13000) (len := 1000) pass13000 (by decide +kernel)
lemma pass15000 : UpTo 15000 := more (i := 14000) (len := 1000) pass14000 (by decide +kernel)
lemma pass16000 : UpTo 16000 := more (i := 15000) (len := 1000) pass15000 (by decide +kernel)
lemma pass17000 : UpTo 17000 := more (i := 16000) (len := 1000) pass16000 (by decide +kernel)
lemma pass18000 : UpTo 18000 := more (i := 17000) (len := 1000) pass17000 (by decide +kernel)
lemma pass19295 : UpTo 19295 := more (i := 18000) (len := 1295) pass18000 (by decide +kernel)
end
end HeightSwitch.Rapid.Fast


namespace HeightSwitch.Rapid.Fast
open OMA.S_oeis_a259899
attribute [local instance] High.config High.quality

theorem certified_10000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 10^10000) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊Real.sqrt (K^2*n+shiftQ (K^2)) - 1⌋ := by
  have he : 3*(10^200)^50+7 < cut 19295 :=
    lt_trans (by decide +kernel : 3*(10^200)^50+7 < 4*(10^200)^50) far
  rw [← pow_mul] at he
  exact certify High.valid 19295 pass19295 hk hm he n hn hu

theorem h2_through_10000 :
    ∀ K : ℝ, K ∈ Set.Ioi (0 : ℝ) → IsMaxOn heightDensity (Set.Ioi (0 : ℝ)) K →
      ∃ q r : ℝ, ∀ n : ℕ, 1 ≤ n → n ≤ 10^10000 → 0 ≤ K ^ 2 * n + q ∧
        (modalHeight n : ℤ) = ⌊Real.sqrt (K ^ 2 * n + q) + r⌋ := by
  intro K hk hm
  refine ⟨shiftQ (K^2), -1,fun n hn hu => ?_⟩
  simpa only [sub_eq_add_neg] using certified_10000 hk hm n hn hu

end HeightSwitch.Rapid.Fast

namespace HeightSwitch.Tail
open Descent OMA.S_oeis_a259899 Set Filter Topology
noncomputable section

def event (f : ℝ → ℝ) (ε : ℕ → ℝ) (L : ℕ) :=
  {a : ℝ | ∃ z : ℤ, 0 < (L:ℝ)^2*a+f a-z ∧ (L:ℝ)^2*a+f a-z < ε L}

lemma event_open {f : ℝ → ℝ} (hf : Continuous f) (ε : ℕ → ℝ) (L : ℕ) :
    IsOpen (event f ε L) := by
  rw [isOpen_iff_forall_mem_open]
  rintro a ⟨z,hz⟩
  refine ⟨(fun x => (L:ℝ)^2*x+f x-z) ⁻¹' Ioo 0 (ε L),fun x h => ⟨z,h⟩,
    isOpen_Ioo.preimage (by fun_prop),hz⟩

lemma reach {f : ℝ → ℝ} (hf : Continuous f) {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i)
    {u v : ℝ} (hu : u < v) (N : ℕ) :
    ∃ L ≥ N, ∃ a ∈ Icc u v, a ∈ event f ε L := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((3+f u-f v)/(v-u))
  let L := max M N
  have hl : (M:ℝ) ≤ (L:ℝ)^2 := by
    exact_mod_cast (le_max_left M N).trans (Nat.le_self_pow (by decide : 2 ≠ 0) L)
  let g (x : ℝ) := (L:ℝ)^2*x+f x
  have hd : g u + 3 < g v := by
    unfold g
    linarith only [(div_lt_iff₀ (sub_pos.mpr hu)).mp (hM.trans_le hl)]
  let z : ℤ := ⌊g u⌋ + 1
  obtain ⟨d,h₁,h₂⟩ := exists_between (lt_min (he L) (by norm_num : (0:ℝ)<1))
  have hmem : (z:ℝ)+d ∈ Icc (g u) (g v) := by
    unfold z
    push_cast
    constructor <;> linarith only [hd,h₁,(lt_min_iff.mp h₂).2,Int.floor_le (g u),
      Int.lt_floor_add_one (g u)]
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hu.le
    (show ContinuousOn g (Icc u v) by unfold g; fun_prop) hmem
  refine ⟨L,le_max_right _ _,x,hx,z,?_⟩
  change 0 < g x-z ∧ g x-z < ε L
  rw [hx',add_sub_cancel_left]
  exact ⟨h₁,(lt_min_iff.mp h₂).1⟩

theorem arbitrarily_close {f : ℝ → ℝ} (hf : Continuous f) {ε : ℕ → ℝ} (he : ∀ i, 0 < ε i) :
    Dense {a | ∀ N : ℕ, ∃ L ≥ N, a ∈ event f ε L} := by
  let U (N : ℕ) := ⋃ L ≥ N, event f ε L
  have ho (N : ℕ) : IsOpen (U N) :=
    isOpen_iUnion fun L => isOpen_iUnion fun _ => event_open hf ε L
  have hd (N : ℕ) : Dense (U N) := by
    apply dense_iff_exists_between.mpr
    intro x y hxy
    obtain ⟨u,hx,hu⟩ := exists_between hxy
    obtain ⟨v,hv,hy⟩ := exists_between hu
    obtain ⟨L,hL,a,ha,h⟩ := reach hf he hv N
    exact ⟨a,mem_iUnion₂.mpr ⟨L,hL,h⟩,hx.trans_le ha.1,ha.2.trans_lt hy⟩
  apply (dense_iInter_of_isOpen ho hd).mono
  intro a ha N
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (mem_iInter.mp ha N)
  exact ⟨i,hi,h⟩
lemma shift_cont {s : ℝ} (hl : 2 ≤ s) (hu : s ≤ 3) : ContinuousAt shiftQ s := by
  have hp : 0 < s := by linarith
  have hG (j : ℕ) : ContinuousAt (G j) s := (G_deriv j hp).continuousAt
  have hc : ContinuousAt curvature s := by unfold curvature; fun_prop
  have hb : ContinuousAt bias s := by unfold bias; fun_prop
  exact ContinuousAt.add (show ContinuousAt (fun u : ℝ => 5*u/2) s by fun_prop)
    (hb.div hc (curvature_neg hl hu).ne)

def clamp (x : ℝ) := max (1/3) (min x (1/2))
def offset (x : ℝ) := -x*shiftQ (clamp x)⁻¹

lemma offset_cont : Continuous offset := by
  rw [continuous_iff_continuousAt]
  intro x
  have hl : 1/3 ≤ clamp x := le_max_left _ _
  have hu : clamp x ≤ 1/2 := max_le (by norm_num) (min_le_right _ _)
  have hp : 0 < clamp x := by linarith
  have h1 : 2 ≤ (clamp x)⁻¹ := (le_inv_comm₀ (by norm_num) hp).mpr (by simpa using hu)
  have h2 : (clamp x)⁻¹ ≤ 3 := (inv_le_comm₀ hp (by norm_num)).mpr (by simpa using hl)
  have hc : ContinuousAt clamp x := by unfold clamp; fun_prop
  have ht : ContinuousAt (shiftQ ∘ clamp⁻¹) x := ContinuousAt.comp (f := clamp⁻¹) (shift_cont h1 h2) (hc.inv₀ hp.ne')
  exact continuousAt_id.neg.mul ht

lemma offset_eq {x : ℝ} (hx : x ∈ Icc (1/3:ℝ) (1/2)) (L : ℕ) :
    arg x⁻¹ L = (L:ℝ)^2*x + offset x := by
  rw [arg,offset,clamp,min_eq_left hx.2,max_eq_right hx.1,div_inv_eq_mul]
  ring

theorem tiny_dense {u v : ℝ} (hu : 1/3 ≤ u) (hv : v ≤ 1/2) (huv : u < v) :
    ∃ a ∈ Ioo u v, ∀ N : ℕ, ∃ L ≥ N, (L:ℝ)^2*level a⁻¹ L < 1/100 := by
  obtain ⟨a,ha,h⟩ := (arbitrarily_close offset_cont
    (show ∀ i : ℕ, 0 < (1/100)/((i:ℝ)^2+1) by intro i; positivity)).exists_between huv
  refine ⟨a,h,?_⟩
  intro N
  obtain ⟨L,hL,z,hl,hr⟩ := ha N
  refine ⟨L,hL,?_⟩
  have hx : a ∈ Icc (1/3:ℝ) (1/2) := ⟨hu.trans h.1.le,h.2.le.trans hv⟩
  rw [level,offset_eq hx,frac]
  set y := (L:ℝ)^2*a + offset a
  have hb : (z:ℝ) < y := sub_pos.mp hl
  have hc : (z:ℝ)+1 ≤ ⌈y⌉ := by
    have hi : z < ⌈y⌉ := by exact_mod_cast hb.trans_le (Int.le_ceil y)
    exact_mod_cast hi
  have hf := (lt_div_iff₀ (by positivity : 0 < (L:ℝ)^2+1)).mp hr
  linarith only [hf,hl,mul_le_mul_of_nonneg_left hc (sq_nonneg (L:ℝ))]

end
end HeightSwitch.Tail

namespace HeightSwitch.Tail
open Descent Set Filter Topology MeasureTheory
noncomputable section

lemma smooth_G (k : ℕ) : ContDiffOn ℝ 1 (G k) (Ioi 0) := by
  rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (G_deriv k hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  have h : ContinuousOn (fun x => -G (k+1) x) (Ioi 0) :=
    fun x hx => (G_deriv (k+1) hx).continuousAt.neg.continuousWithinAt
  exact h.congr (fun _ hx => (G_deriv k hx).deriv)

def I := Icc (1/3:ℝ) (1/2)
def f (a : ℝ) := -a * shiftQ a⁻¹

lemma smooth_f : ContDiffOn ℝ 1 f I := by
  have hg (k : ℕ) : ContDiffOn ℝ 1 (G k) (Icc 2 3) :=
    (smooth_G k).mono (fun _ hx => lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1)
  have hc : ContDiffOn ℝ 1 curvature (Icc 2 3) := by unfold curvature; fun_prop
  have hb : ContDiffOn ℝ 1 bias (Icc 2 3) := by unfold bias; fun_prop
  have hq : ContDiffOn ℝ 1 shiftQ (Icc 2 3) :=
    (show ContDiffOn ℝ 1 (fun u : ℝ => 5*u/2) (Icc 2 3) by fun_prop).add
      (hb.div hc (fun x hx => (curvature_neg hx.1 hx.2).ne))
  have hp (a : ℝ) (ha : a ∈ I) : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hi : ContDiffOn ℝ 1 (fun a : ℝ => a⁻¹) I :=
    contDiffOn_id.inv fun a ha => (hp a ha).ne'
  have he : MapsTo (fun a : ℝ => a⁻¹) I (Icc 2 3) := by
    intro a ha
    exact ⟨(le_inv_comm₀ (by norm_num) (hp a ha)).mpr (by simpa using ha.2),
      (inv_le_comm₀ (hp a ha) (by norm_num)).mpr (by simpa using ha.1)⟩
  exact contDiffOn_id.neg.mul (hq.comp hi he)
def cell (X c : ℝ) (z : ℕ) :=
  {a ∈ I | 0 < X*a+f a-z ∧ X*a+f a-z < c/X}

lemma cell_width {X c : ℝ} {z : ℕ} (hX : 0 < X)
    (hb : ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ X/2*|x-y|)
    {x y : ℝ} (hx : x ∈ cell X c z) (hy : y ∈ cell X c z) : x-y ≤ 2*c/X^2 := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_total x y with h|h
  · have hp := (lt_trans hx.2.1 hx.2.2)
    rw [lt_div_iff₀ hX] at hp
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)).trans (by linarith)
  have hf := (abs_le.mp (hb x hx.1 y hy.1)).1
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hf
  have hu : X/2*(x-y) ≤ c/X := by linarith only [hf,hx.2.2,hy.2.1]
  linarith only [(le_div_iff₀ hX).mp hu]

lemma cell_volume {X c : ℝ} (z : ℕ) (hX : 0 < X)
    (hb : ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ X/2*|x-y|) :
    volume (cell X c z) ≤ ENNReal.ofReal (4*c/X^2) := by
  rcases Set.eq_empty_or_nonempty (cell X c z) with he|⟨y,hy⟩
  · simp [he]
  have hsub : cell X c z ⊆ Icc (y-2*c/X^2) (y+2*c/X^2) := by
    intro x hx
    exact ⟨by linarith only [cell_width hX hb hy hx],by linarith only [cell_width hX hb hx hy]⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc,show y+2*c/X^2-(y-2*c/X^2) = 4*c/X^2 by ring]

def block (c : ℝ) (L : ℕ) := ⋃ z ∈ Finset.range (L^2), cell ((L:ℝ)^2) c z

lemma block_volume {c : ℝ} (L : ℕ) (hL : 0 < L)
    (hb : ∀ x ∈ I, ∀ y ∈ I, |f x-f y| ≤ (L:ℝ)^2/2*|x-y|) :
    volume (block c L) ≤ ENNReal.ofReal (4*c/(L:ℝ)^2) := by
  unfold block
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (fun z _ =>
    cell_volume (c := c) z (by positivity : 0 < (L:ℝ)^2) hb)).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),Nat.cast_pow]
  exact le_of_eq (by congr 1; field_simp)

lemma square_tends : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop :=
  tendsto_atTop_mono (fun n => by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)) tendsto_natCast_atTop_atTop

lemma few_blocks (c : ℝ) (hc : 0 ≤ c) :
    ∀ᵐ a : ℝ, ∀ᶠ L : ℕ in atTop, a ∉ block c L := by
  obtain ⟨B,hB⟩ := smooth_f.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((square_tends.eventually (eventually_ge_atTop (2*(B:ℝ)))).and (eventually_ge_atTop 1))
  let A (L : ℕ) := if N ≤ L then block c L else ∅
  have hb (L : ℕ) : volume (A L) ≤ ENNReal.ofReal (4*c*(1/(L:ℝ)^2)) := by
    unfold A
    split
    next hl =>
      rw [← mul_div_assoc,mul_one]
      apply block_volume L (hN L hl).2
      intro x hx y hy
      have hh := hB.dist_le_mul x hx y hy
      rw [Real.dist_eq,Real.dist_eq] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (by linarith only [(hN L hl).1]) (abs_nonneg _))
    next => simp
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4*c)
  have hsum := ENNReal.tsum_le_tsum hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs] at hsum
  have ha := ae_eventually_notMem (hsum.trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [ha] with a h
  filter_upwards [h,eventually_ge_atTop N] with L he hl
  simpa only [A,if_pos hl] using he

lemma witness {a c : ℝ} (ha : a ∈ I) {L : ℕ} (hL : 0 < L)
    (hb : 3*(|f a|+2) ≤ (L:ℝ)^2) (hc : (L:ℝ)^2*level a⁻¹ L < c) :
    a ∈ block c L := by
  let y := arg a⁻¹ L
  let z : ℤ := ⌈y⌉-1
  have he : level a⁻¹ L = y - z := by
    change y+1-⌈y⌉ = _
    unfold z; push_cast; ring
  have hy : y = (L:ℝ)^2*a + f a := by unfold y arg f; rw [div_inv_eq_mul]; ring
  have hr : 0 < y-z ∧ y-z ≤ 1 := by rw [← he]; exact frac_range _
  have hz : 0 ≤ z := by
    have ht : (0:ℝ) ≤ z := by
      linarith only [hr.2,hy,hb,neg_le_abs (f a),mul_le_mul_of_nonneg_left ha.1 (sq_nonneg (L:ℝ))]
    exact_mod_cast ht
  have hz' : z < (L:ℤ)^2 := by
    have ht : (z:ℝ) < (L:ℝ)^2 := by
      linarith only [sq_nonneg (L:ℝ),hr.1,hy,hb,le_abs_self (f a),mul_le_mul_of_nonneg_left ha.2 (sq_nonneg (L:ℝ))]
    exact_mod_cast ht
  rw [← Int.natCast_pow] at hz'
  refine mem_iUnion₂.mpr ⟨z.toNat,Finset.mem_range.mpr (by omega),ha,?_⟩
  rw [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg hz,← hy]
  rw [he] at hc
  exact ⟨hr.1,(lt_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])⟩

theorem almost_all : ∀ᵐ a : ℝ, a ∈ I →
    Tendsto (fun L : ℕ => (L:ℝ)^2*level a⁻¹ L) atTop atTop := by
  have h : ∀ᵐ a : ℝ, ∀ c : ℕ, ∀ᶠ L : ℕ in atTop, a ∉ block c L :=
    ae_all_iff.mpr (fun c => few_blocks c (by positivity))
  filter_upwards [h] with a ha
  intro hi
  apply tendsto_atTop.2
  intro b
  obtain ⟨c,hc⟩ := exists_nat_gt b
  filter_upwards [ha c,eventually_ge_atTop 1,
    square_tends.eventually (eventually_ge_atTop (3*(|f a|+2)))] with L hL hl hb
  exact hc.le.trans (le_of_not_gt fun hf => hL (witness hi hl hb hf))

end
end HeightSwitch.Tail


namespace HeightSwitch.Last
open OMA.S_oeis_a259899 Descent Records Endpoints Threshold Rapid Rapid.Fast Rapid.Data
noncomputable section
attribute [local instance] High.config High.quality

def den := cut 19295
def top := (state 19294).num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
lemma certificate :
    den.Coprime top ∧ 18*(10^200)^50 < den ∧ den < 19*(10^200)^50 ∧
    -(S:ℤ) ≤ 20*((10:ℤ)^200)^50*((top:ℤ)*sl-den*S) ∧
    20*((10:ℤ)^200)^50*((top:ℤ)*su-den*S) ≤ S ∧
    -(S:ℤ) ≤ (den:ℤ)*((top:ℤ)*sl-den*S) ∧
    (den:ℤ)*((top:ℤ)*su-den*S) ≤ S := by decide +kernel

variable {K : ℝ} {m j : ℕ}

lemma den_error (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    (den:ℝ)*|(top:ℝ)*K^2-den| ≤ 1 := by
  have hs := (Rapid.fine_bounds High.valid hk hm).1
  change (sl:ℝ) ≤ K^2*S ∧ K^2*(S:ℝ) ≤ su at hs
  obtain ⟨_,_,_,_,_,hl,hr⟩ := certificate
  have hl' : -(S:ℝ) ≤ (den:ℝ)*((top:ℝ)*sl-den*S) := by exact_mod_cast hl
  have hr' : (den:ℝ)*((top:ℝ)*su-den*S) ≤ S := by exact_mod_cast hr
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) den),← abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) den),abs_le]
  have hq : 0 ≤ (den:ℝ)*top := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl',mul_le_mul_of_nonneg_left hs.1 hq]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr',mul_le_mul_of_nonneg_left hs.2 hq]
lemma lower {s : ℝ} {b a m Y : ℕ} (hs : 2 ≤ s) (hc : b.Coprime a)
    (ha : (b:ℝ)*|(a:ℝ)*s-b| ≤ 1) (hm : 0 < m)
    (hY : b ≤ Y) (he : (3*(Y:ℝ)+1)*err (1/s) m ≤ 1) :
    b ≤ m := by
  by_contra! hl
  have h : (0:ℝ) < s := by linarith
  let p := num (1/s) m
  have h1 : (b:ℝ)*|m*(1/s)-(p:ℝ)| ≤ 1/3 := by
    have h' : 3*(b:ℝ) ≤ 3*(Y:ℝ)+1 := by
      linarith only [show (b:ℝ) ≤ Y by exact_mod_cast hY]
    change (b:ℝ)*err (1/s) m ≤ 1/3
    have hn : 0 ≤ err (1/s) m := abs_nonneg _
    linarith only [he,mul_le_mul_of_nonneg_right h' hn]
  have h2 : (m:ℝ)*|b*(1/s)-(a:ℝ)| ≤ 1/2 := by
    rw [show b*(1/s)-(a:ℝ) = -(a*s-(b:ℝ))/s by field_simp; ring,
      abs_div,abs_neg,abs_of_pos h,← mul_div_assoc,div_le_iff₀ h]
    have ht : (m:ℝ) ≤ b := by exact_mod_cast hl.le
    linarith only [hs,ha,mul_le_mul_of_nonneg_right ht (abs_nonneg (a*s-(b:ℝ)))]
  have hb : |(m:ℝ)*a-b*(p:ℝ)| < 1 := by
    rw [show (m:ℝ)*a-b*(p:ℝ) =
        b*(m*(1/s)-(p:ℝ))-m*(b*(1/s)-(a:ℝ)) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [h1,h2]
  have hz : |(m:ℤ)*a-b*p| < 1 := by exact_mod_cast hb
  have hf : (m:ℤ)*a=b*p := by rw [abs_lt] at hz; omega
  have hd := hc.dvd_of_dvd_mul_right
    (show b ∣ m*a by rw [← Int.natCast_dvd_natCast,Nat.cast_mul]; exact ⟨p,hf⟩)
  exact hl.not_ge (Nat.le_of_dvd hm hd)

def Keep (s : ℝ) (m h : ℕ) : Prop :=
  Required s m h ∧ den ≤ (h+2)^2 ∧ Minimum s (h+2) ∧ grid s h < cutoff 2

def EndCheck (s : ℝ) (m h : ℕ) : Prop :=
  Keep s m h ∧ ((∀ i, Keep s m i → h ≤ i) ∨ (∀ i, Keep s m i → i ≤ h))

lemma monotone_class (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hmp : 0 < m) (hd : 0 ≤ deviationAt (1/K^2) m) {i j : ℕ}
    (hi : Keep (K^2) m i) (hj : Keep (K^2) m j) (hij : i < j) : False := by
  have hi' := hi.1.1
  have hf := hj.2.2.1 (i+2) (by omega)
  rw [same_rem hk hm i (by omega),same_rem hk hm j (by omega)] at hf
  have hpos : (0:ℝ) < m := by exact_mod_cast hmp
  exact (mul_lt_mul_of_pos_left hf hpos).not_ge (by
    rw [class_eq hk hm hi.1,class_eq hk hm hj.1]
    exact add_le_add (mul_le_mul_of_nonneg_right (Xmono hij).le hd) le_rfl)

lemma restricted (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, EndCheck (K^2) m i → lateTest (K^2) i)
    (hh : Keep (K^2) m j) : lateTest (K^2) j := by
  classical
  have hf : {i | Keep (K^2) m i}.Finite :=
    (finite_step hk hm m hr).subset fun _ h => h.1
  let T := hf.toFinset
  have mem (i) : i ∈ T ↔ Keep (K^2) m i := Set.Finite.mem_toFinset _
  have H : j ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Keep (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Keep (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with he'|he'
  · exact he'.symm ▸ tk
  exact interior hk hm hr hl hi.1 hh.1 hk'.1 he he' ti tk

theorem criterion (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ m : ℕ, den ≤ m → Record (1/K^2) m →
        ∀ j, EndCheck (K^2) m j → lateTest (K^2) j := by
  constructor
  · intro h m _ _ j hj
    have := hj.1.1.1
    exact (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
  intro ht
  apply (h2_iff_minima hk hm).mpr
  intro j hj hmin
  by_cases hl : (j+2)^2 < den
  · apply (late_bounds hk hm (by omega : 100 < j)).2
    exact Rapid.Fast.grid_prefix High.valid 19295 pass19295 hk hm j (by omega) hl
  rcases lt_or_ge (grid (K^2) j) (cutoff 2) with hg|hg
  · have hb : grid (K^2) j < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hj hb
    have hden := lower (scale_bounds hk hm).1 certificate.1 (den_error hk hm) hr.1
      (le_of_not_gt hl) hc.2.1
    exact restricted hk hm hr hm' (ht _ hden hr) ⟨⟨hj,hc,hb⟩,le_of_not_gt hl,hmin,hg⟩
  · exact (sharp_late hk hm hj tight_cert).2 hg

theorem final_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ t : ℕ, let m := ((1/K^2:ℝ).convergent t).den
        den ≤ m → Record (1/K^2) m → ∀ j : ℕ, EndCheck (K^2) m j →
          cutoff (-2) < grid (K^2) j ∧
          dyckHeightCount (previous (K^2) j) (j+1) ≤ dyckHeightCount (previous (K^2) j) j := by
  rw [criterion hk hm]
  constructor
  · intro h t m hl hr j hj
    have ht := h _ hl hr j hj
    have h₁ := hj.1.1.1
    exact ⟨(sharp_late hk hm h₁ tight_cert).1 ht,(late_iff hk hm (by omega : 100 < j)).mp ht⟩
  · intro h m hl hr j hj
    have h₁ := hj.1.1.1
    have hu : 1 < den := lt_trans (by decide +kernel : 1 < 18*(10^200)^50) certificate.2.1
    obtain ⟨t,he⟩ := record_convergent (hu.trans_le hl) hr
    have hh := h t
    dsimp only at hh
    rw [he] at hh
    exact (late_iff hk hm (by omega : 100 < j)).mpr (hh hl hr j hj).2

end
end HeightSwitch.Last

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real
noncomputable section

def U (s : ℝ) (n : ℕ) (d : ℝ) :=
  let y := s*n+shiftQ s
  (y+√(y^2+4*s*d))/2

lemma compare {s d Z : ℝ} (hs : 0 < s) (hd : 0 < d) (n : ℕ) (hz : 0 < Z) :
    Z ≤ U s n d ↔ Z*(Z-s*n-shiftQ s) ≤ s*d := by
  let y := s*n+shiftQ s
  have hp : 0 < y^2+4*s*d := by positivity
  have hh := sq_sqrt hp.le
  have ht : 0 < √(y^2+4*s*d) := sqrt_pos.mpr hp
  have hq : y < √(y^2+4*s*d) := by nlinarith [mul_pos hs hd]
  have he : 0 < 2*Z-y+√(y^2+4*s*d) := by linarith
  change Z ≤ (y+√(y^2+4*s*d))/2 ↔ _
  have hf : (2*Z-y-√(y^2+4*s*d))*(2*Z-y+√(y^2+4*s*d)) =
      4*(Z*(Z-s*n-shiftQ s)-s*d) := by
    unfold y at *
    linear_combination -hh
  rw [show Z ≤ (y+√(y^2+4*s*d))/2 ↔ 2*Z-y-√(y^2+4*s*d) ≤ 0 by
    constructor <;> intro <;> linarith,← mul_le_mul_iff_left₀ he,zero_mul,hf]
  constructor <;> intro <;> linarith

lemma tiny_table : ∀ L : Fin 103, 3 ≤ L.val →
    267996987*3+20*L.val^2*(267996987*Descent.approx L) <
      20*L.val^2*(100000000*L.val^2+176650970) := by decide +kernel

variable {K : ℝ} {n h : ℕ}

lemma tiny_safe (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) (hu : L < 103) (hn : (n:ℝ) < arg (K^2) L) :
    K^2*(3/20) < (L:ℝ)^2*((L:ℝ)^2-K^2*n-shiftQ (K^2)) := by
  let w := Descent.approx L
  have ha : 267996987*3+20*(L:ℝ)^2*(267996987*w) <
      20*(L:ℝ)^2*(100000000*(L:ℝ)^2+176650970) := by
    exact_mod_cast tiny_table ⟨L,hu⟩ hl
  have hb : 100000000*(L:ℝ)^2+176653974 < 267996985*((w:ℝ)+1) :=
    by exact_mod_cast (small_table ⟨L,hu⟩).2
  obtain ⟨hs,hs'⟩ := precise_scale hk hm
  obtain ⟨hq,hq'⟩ := precise_shift hk hm
  unfold sLo at hs
  unfold sHi at hs'
  unfold qLo at hq
  unfold qHi at hq'
  have hi : arg (K^2) L < (w:ℝ)-1 := by
    rw [arg,div_lt_iff₀ (sq_pos_of_pos hk)]
    linarith only [hb,hs,hs',hq,mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg w)]
  have he : (n:ℝ)+1 < (w:ℝ) := by linarith only [hn,hi]
  have he' : n+1 < w := by exact_mod_cast he
  have hw : (n:ℝ)+2 ≤ w := by exact_mod_cast (show n+2 ≤ w by omega)
  have hf : K^2*n+shiftQ (K^2) ≤ (267996987*(w:ℝ)-176650970)/100000000 := by
    linarith only [hw,mul_le_mul_of_nonneg_left hw (sq_nonneg K),hs,hq',
      mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg w)]
  linarith only [ha,hs',mul_le_mul_of_nonneg_left hf (sq_nonneg (L:ℝ))]

lemma previous_mul (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 2 ≤ h) :
    X h * (X h-K^2*previous (K^2) h-shiftQ (K^2)) = K^2 * grid (K^2) h := by
  change X h * residual (K^2) (previous (K^2) h) h = K^2 * (X h * remainder (K^2) h)
  rw [(grid_facts hk hm h hh).2.2.2.1]; ring

lemma lower_rad (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) : U (K^2) n (cutoff (-2)) < X (modalHeight n) := by
  let s := K^2
  let h := modalHeight n
  have hs : 0 < s := sq_pos_of_pos hk
  have hq : 0 < shiftQ s := by have := shift_range hk hm; unfold s; linarith
  apply lt_of_not_ge
  rw [compare hs (by linarith only [edge_bounds.2.2.1]) n (Xpos _),not_le]
  have hn' : ¬ boundary s (shiftQ s) h ≤ n := by
    rw [floor_boundary hs _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  have hc : cutoff (-2) < 0.15 := by linarith only [width_cutoff,edge_bounds.2.2.2]
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  change 1 ≤ h at ha
  change s*cutoff (-2) < X h*(X h-s*n-shiftQ s)
  rcases le_or_gt h 100 with hh|hh
  · have he : (n:ℝ) < Descent.arg s (h+2) := by
      rw [boundary_le hs,not_le] at hn'
      rw [Descent.arg,lt_div_iff₀ hs]
      push_cast
      linarith
    have hf := tiny_safe hk hm (by omega : 3 ≤ h+2) (by omega) he
    rw [Nat.cast_add,Nat.cast_ofNat] at hf
    exact (mul_lt_mul_of_pos_left (by linarith : cutoff (-2) < 3/20) hs).trans hf
  have hp := (before_boundary hk hm hh).2
  have hnp : n ≤ previous s h := by unfold previous; omega
  have hgrid := previous_mul hk hm (by omega : 2 ≤ h)
  rcases hnp.eq_or_lt with h₁|h₁
  · have hl : lateTest (K^2) h := by
      apply (late_iff hk hm hh).mpr
      rw [← show n = previous (K^2) h from h₁]
      exact hmax _ (by omega) ((Nat.succ_le_of_lt (before_boundary hk hm hh).1).trans h₁.ge)
    have he : cutoff (-2) < grid s h := by
      rcases lt_or_ge (18*10^99) (h+2) with hg|hg
      · exact (sharp_late hk hm hg tight_cert).1 hl
      · exact lt_of_lt_of_le (by linarith only [hc] : cutoff (-2) < 0.18)
          (Lattice.grid_prefix hk hm h hh (hg.trans_lt Lattice.covered))
    rw [h₁]
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left he hs) hgrid.symm
  · have hr : 0 ≤ grid (K^2) h := mul_nonneg (sq_nonneg _)
      (grid_facts hk hm h (by omega)).2.1.le
    have ht : s*cutoff (-2) < s*X h := mul_lt_mul_of_pos_left (by
      unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]) hs
    have h₁' : (n:ℝ)+1 ≤ previous s h := by exact_mod_cast h₁
    change X h * (X h-s*previous s h-shiftQ s) = s*grid (K^2) h at hgrid
    linarith only [ht,hgrid,mul_nonneg hs.le hr,
      mul_le_mul_of_nonneg_left h₁' (mul_pos hs (Xpos h)).le]

lemma cutoff_pos : 0 < cutoff (-2) ∧ 0 < cutoff 2 := by
  constructor <;> linarith only [edge_bounds.2.2.1,width_cutoff]

lemma upper_rad (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) :
    ((modalHeight n:ℝ)+1)^2 ≤ U (K^2) n (cutoff 2) := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  rw [compare hs cutoff_pos.2 n (by positivity)]
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have ht := (Int.le_floor (a := Real.sqrt (K^2*n+shiftQ (K^2))-1)).mp he.le
    rw [Int.cast_natCast] at ht
    have hh : ((modalHeight n:ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2) :=
      (le_sqrt (by positivity) (by positivity)).mp (by linarith only [ht])
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hh]))
      (mul_pos hs cutoff_pos.2).le
  let h := modalHeight n-1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h+2 at hl
  change n = previous (K^2) h at hp
  have hi : modalHeight n = h+1 := by unfold h at *; omega
  have hg : grid (K^2) h < cutoff 2 := by
    by_contra! hb
    have ht := (late_iff hk hm (by omega : 100 < h)).mp
      ((sharp_late hk hm hl tight_cert).2 hb)
    rw [← hp] at ht
    have hu := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hu
    exact hu.not_ge ht
  have hsq : ((modalHeight n:ℝ)+1)^2 = X h := by rw [hi,Nat.cast_succ,X]; ring
  rw [hsq,hp,previous_mul hk hm (by omega)]
  exact (mul_lt_mul_of_pos_left hg hs).le

lemma U_ge {s d : ℝ} (hs : 0 < s) (hq : 0 < shiftQ s) (hd : 0 < d) (n : ℕ) :
    s*n+shiftQ s ≤ U s n d := by
  rw [compare hs hd n (by positivity)]
  have ht : s*n+shiftQ s-s*n-shiftQ s = 0 := by ring
  rw [ht,mul_zero]
  positivity

theorem sandwich (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ⌊√(U (K^2) n (cutoff (-2))) - 1⌋ ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ ⌊√(U (K^2) n (cutoff 2)) - 1⌋ := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : 0 < K^2*n+shiftQ (K^2) := by positivity
  constructor
  · have ht := (sqrt_lt (hp.le.trans (U_ge (sq_pos_of_pos hk) hq cutoff_pos.1 n))
      (show (0:ℝ) ≤ modalHeight n+2 by positivity)).mpr (lower_rad hk hm hn)
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith
  · have ht := (le_sqrt (by positivity : (0:ℝ) ≤ modalHeight n+1)
      (hp.le.trans (U_ge (sq_pos_of_pos hk) hq cutoff_pos.2 n))).mpr (upper_rad hk hm hn)
    rw [Int.le_floor,Int.cast_natCast]
    linarith

lemma U_eq {s d : ℝ} (hs : 0 < s) (hd : 0 < d) (n : ℕ) :
    (U s n d - (s*n+shiftQ s))*U s n d = s*d := by
  let y := s*n+shiftQ s
  change ((y+√(y^2+4*s*d))/2-y)*((y+√(y^2+4*s*d))/2) = s*d
  linear_combination sq_sqrt (by positivity : 0 ≤ y^2+4*s*d) / 4

lemma U_width (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {d : ℝ} (hd : 0 < d) (n : ℕ) :
    0 ≤ U (K^2) n d - (K^2*n+shiftQ (K^2)) ∧
    U (K^2) n d - (K^2*n+shiftQ (K^2)) ≤ d/((n:ℝ)+1) := by
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ht := U_ge hs (hs.trans_le hq) hd n
  have he : K^2*(n+1:ℝ) ≤ U (K^2) n d := by linarith
  refine ⟨sub_nonneg.mpr ht,?_⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht),U_eq hs hd n]

lemma radical_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
    U (K^2) n (cutoff 2) - U (K^2) n (cutoff (-2)) ≤ (4/10^160)/((n:ℝ)+1) := by
  let a := U (K^2) n (cutoff (-2))
  let b := U (K^2) n (cutoff 2)
  let y := K^2*n + shiftQ (K^2)
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ha : y ≤ a := U_ge hs (hs.trans_le hq) cutoff_pos.1 n
  have hb : y ≤ b := U_ge hs (hs.trans_le hq) cutoff_pos.2 n
  have he : K^2*(n+1:ℝ) ≤ b+a-y := by unfold y at *; linarith
  have h : (b-a)*(b+a-y) = K^2*(4/10^160) := by
    unfold a b y
    rw [← width_cutoff]
    linear_combination (U_eq hs cutoff_pos.2 n) - (U_eq hs cutoff_pos.1 n)
  have hab : 0 < b-a := pos_of_mul_pos_left (h.symm ▸ (by positivity : 0 < K^2*(4/10^160)))
    (le_trans (by positivity) he)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  change K^2*((b-a)*(n+1:ℝ)) ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left he hab.le]

theorem near_formula (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ cutoff 2 / ((max n (10^10000:ℕ):ℝ)+1) ∧
      (modalHeight n:ℤ) = ⌊√(K^2*n+shiftQ (K^2)+e) - 1⌋ := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · exact ⟨0,le_rfl,div_nonneg cutoff_pos.2.le (by positivity),by rw [add_zero]; exact he⟩
  have hbig : 10^10000 < n := by
    by_contra! hn'
    exact he (Rapid.Fast.certified_10000 hk hm n hn hn').2
  have hh : (modalHeight n:ℤ) = guess (K^2) (n+1) := by
    have ht := all_rows hk hm n hn
    have hg := guess_step hk hm n
    omega
  obtain ⟨hl,hu⟩ := U_width hk hm cutoff_pos.2 n
  rw [max_eq_left (Nat.cast_le (α := ℝ) |>.mpr hbig.le)]
  refine ⟨_,hl,hu,?_⟩
  rw [add_sub_cancel]
  refine le_antisymm (sandwich hk hm n hn).2 ?_
  rw [hh]
  apply Int.floor_mono
  apply sub_le_sub _ le_rfl
  apply Real.sqrt_le_sqrt
  have hd : cutoff 2/((n:ℝ)+1) ≤ 0.18 :=
    (div_le_self cutoff_pos.2.le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans edge_bounds.1.le
  rw [Nat.cast_succ]
  linarith only [hu,hd,(scale_bounds hk hm).1]

theorem uniform_bracket (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    guess (K^2) n ≤ (modalHeight n:ℤ) ∧ (modalHeight n:ℤ) ≤
      ⌊√(K^2*n+shiftQ (K^2)+cutoff 2/((10:ℝ)^10000+1)) - 1⌋ := by
  obtain ⟨e,_,he,hm'⟩ := near_formula hk hm n hn
  refine ⟨(all_rows hk hm n hn).1,?_⟩
  rw [hm']
  apply Int.floor_mono
  apply sub_le_sub _ le_rfl
  apply Real.sqrt_le_sqrt
  apply add_le_add le_rfl
  apply he.trans
  apply div_le_div_of_nonneg_left cutoff_pos.2.le (by positivity)
  apply add_le_add _ le_rfl
  exact_mod_cast le_max_right n (10^10000:ℕ)

end
end HeightSwitch.Root

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds
noncomputable section

def reference (s : ℝ) := ∑' b, refBlock s (w0 s) b
def centerCut (s : ℝ) := min (cutoff 2) (max (cutoff (-2)) (-reference s/slopeScale s))

variable {K : ℝ} {n m h : ℕ}

lemma reference_error (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Required (K^2) m h) :
    |errAt (K^2) h-reference (K^2)| ≤ 10^90/X h := by
  let s := K^2
  let f := measured s (previous s h) h
  let g := refBlock s (w0 s)
  have hf : HasSum f (adjustment s (previous s h) h) := has_adjust hk hm hr
  have ht := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left (4*10^84/X h)
  have he (b : ℕ) : |f b-g b| ≤ (4*10^84/X h)*(1/2)^b := approx_block hk hm hr b
  have hd : Summable (fun b => f b-g b) := Summable.of_norm_bounded ht.summable
    (by simpa only [Real.norm_eq_abs] using he)
  have hg : Summable g := by
    convert! hf.summable.sub hd using 1
    funext b
    simp
  have hv := hf.sub hg.hasSum
  have hu := hasSum_le (fun b => (abs_le.mp (he b)).2) hv ht
  have hl := hasSum_le (fun b => (abs_le.mp (he b)).1) ht.neg hv
  have hq := abs_le.mp (point hk hm hr).2.2.2
  change -((4*10^84/X h)*(1-(1:ℝ)/2)⁻¹) ≤ adjustment (K^2) (previous (K^2) h) h-reference (K^2) at hl
  change adjustment (K^2) (previous (K^2) h) h-reference (K^2) ≤ (4*10^84/X h)*(1-(1:ℝ)/2)⁻¹ at hu
  rw [abs_le]
  norm_num at hl hu
  simp only [div_eq_mul_inv] at hl hu hq ⊢
  constructor <;> linarith only [hl,hu,hq.1,hq.2,inv_pos.mpr (Xpos h)]

lemma center_bounds (s : ℝ) : cutoff (-2) ≤ centerCut s ∧ centerCut s ≤ cutoff 2 :=
  ⟨le_min (by linarith only [width_cutoff]) (le_max_left _ _),min_le_left _ _⟩

lemma refine_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 18*10^99 < h+2) :
    (lateTest (K^2) h → centerCut (K^2)-10^90/X h < grid (K^2) h) ∧
    (centerCut (K^2)+10^90/X h ≤ grid (K^2) h → lateTest (K^2) h) := by
  have h₀ := sharp_late hk hm hh tight_cert
  have hd : 0 < 10^90/X h := div_pos (by norm_num) (Xpos _)
  have hc := (center_bounds (K^2)).2
  by_cases hg : grid (K^2) h < cutoff 2
  · have hb : grid (K^2) h < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,_,_,hcan⟩ := candidate_exists hk hm hh hb
    have hr : Required (K^2) m h := ⟨hh,hcan,hb⟩
    have he := abs_le.mp (reference_error hk hm hr)
    unfold errAt at he
    have hl := (slope_scale_bound (precise_scale hk hm).1 (precise_scale hk hm).2).1
    have hp : 0 < slopeScale (K^2) := by linarith
    have hx : 10^90/X h < slopeScale (K^2)*(10^90/X h) :=
      lt_mul_of_one_lt_left hd (by linarith only [hl])
    constructor
    · intro ht
      have hf := h₀.1 ht
      have hs := (test_iff hk hm hr).mp ht
      rw [sub_lt_iff_lt_add,centerCut]
      apply lt_of_le_of_lt (min_le_right _ _)
      apply max_lt (by linarith only [hf,hd])
      rw [div_lt_iff₀ hp]
      linarith only [hs,he.2,hx]
    · intro ht
      have h1 : centerCut (K^2) < cutoff 2 := by linarith only [ht,hg,hd]
      have h2 : -reference (K^2)/slopeScale (K^2) ≤ centerCut (K^2) := by
        unfold centerCut at h1 ⊢
        rw [min_eq_right ((min_lt_iff.mp h1).resolve_left (lt_irrefl _)).le]
        exact le_max_right _ _
      rw [div_le_iff₀ hp] at h2
      apply (test_iff hk hm hr).mpr
      linarith only [he.1,h2,hx,mul_le_mul_of_nonneg_left ht hp.le]
  · exact ⟨fun _ => by linarith only [hg,hc,hd],fun _ => h₀.2 (le_of_not_gt hg)⟩

def low (s : ℝ) (n : ℕ) := max (cutoff (-2)) (centerCut s-10^90/((n:ℝ)+1))
def high (s : ℝ) (n : ℕ) := min (cutoff 2) (centerCut s+10^90/((n:ℝ)+1))

lemma low_bounds (s : ℝ) (n : ℕ) : cutoff (-2) ≤ low s n ∧ low s n < cutoff 2 := by
  have h : 0 < 10^90/((n:ℝ)+1) := by positivity
  exact ⟨le_max_left _ _,max_lt (by linarith only [width_cutoff])
    (by linarith only [h,(center_bounds s).2])⟩

lemma high_bounds (s : ℝ) (n : ℕ) : cutoff (-2) < high s n ∧ high s n ≤ cutoff 2 := by
  have h : 0 < 10^90/((n:ℝ)+1) := by positivity
  exact ⟨lt_min (by linarith only [width_cutoff])
    (by linarith only [h,(center_bounds s).1]),min_le_left _ _⟩

lemma big_X (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hh : 2 ≤ h) : (previous (K^2) h:ℝ)+1 ≤ X h := by
  obtain ⟨_,hr,_,he,_⟩ := grid_facts hk hm h hh
  unfold residual at he
  unfold X
  linarith only [he, (shift_range hk hm).1,mul_pos (sq_pos_of_pos hk) hr,
    mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ) (previous (K^2) h)),
    Nat.cast_nonneg (α := ℝ) (previous (K^2) h)]

end
end HeightSwitch.Root

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real
noncomputable section

variable {K : ℝ} {n h : ℕ}

lemma lower_tight (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) : U (K^2) n (low (K^2) n) < X (modalHeight n) := by
  let s := K^2
  let h := modalHeight n
  have hs : 0 < s := sq_pos_of_pos hk
  have hq : 0 < shiftQ s := by have := shift_range hk hm; unfold s; linarith
  apply lt_of_not_ge
  rw [compare hs (cutoff_pos.1.trans_le (low_bounds _ _).1) n (Xpos _),not_le]
  have hn' : ¬ boundary s (shiftQ s) h ≤ n := by
    rw [floor_boundary hs _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  have hc : low (K^2) n < 0.15 := by linarith only [(low_bounds (K^2) n).2,edge_bounds.2.2.2]
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  change 1 ≤ h at ha
  change s*low (K^2) n < X h*(X h-s*n-shiftQ s)
  rcases le_or_gt h 100 with hh|hh
  · have he : (n:ℝ) < Descent.arg s (h+2) := by
      rw [boundary_le hs,not_le] at hn'
      rw [Descent.arg,lt_div_iff₀ hs]
      push_cast
      linarith
    have hf := tiny_safe hk hm (by omega : 3 ≤ h+2) (by omega) he
    rw [Nat.cast_add,Nat.cast_ofNat] at hf
    exact (mul_lt_mul_of_pos_left (by linarith : low (K^2) n < 3/20) hs).trans hf
  have hp := (before_boundary hk hm hh).2
  have hnp : n ≤ previous s h := by unfold previous; omega
  have hgrid := previous_mul hk hm (by omega : 2 ≤ h)
  rcases hnp.eq_or_lt with h₁|h₁
  · have hl : lateTest (K^2) h := by
      apply (late_iff hk hm hh).mpr
      rw [← show n = previous (K^2) h from h₁]
      exact hmax _ (by omega) ((Nat.succ_le_of_lt (before_boundary hk hm hh).1).trans h₁.ge)
    have he : low (K^2) n < grid s h := by
      rcases lt_or_ge (18*10^99) (h+2) with hg|hg
      · apply max_lt ((sharp_late hk hm hg tight_cert).1 hl)
        have ht : (n:ℝ)+1 ≤ X h := by rw [h₁]; exact big_X hk hm (by omega)
        exact lt_of_le_of_lt (sub_le_sub_left (div_le_div_of_nonneg_left
          (by norm_num) (by positivity) ht) _) ((refine_test hk hm hg).1 hl)
      · exact lt_of_lt_of_le (by linarith only [hc] : low (K^2) n < 0.18)
          (Lattice.grid_prefix hk hm h hh (hg.trans_lt Lattice.covered))
    rw [h₁] at he ⊢
    exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left he hs) hgrid.symm
  · have hr : 0 ≤ grid (K^2) h := mul_nonneg (sq_nonneg _)
      (grid_facts hk hm h (by omega)).2.1.le
    have ht : s*low (K^2) n < s*X h := mul_lt_mul_of_pos_left (by
      unfold X; nlinarith [Nat.cast_nonneg (α := ℝ) h]) hs
    have h₁' : (n:ℝ)+1 ≤ previous s h := by exact_mod_cast h₁
    change X h * (X h-s*previous s h-shiftQ s) = s*grid (K^2) h at hgrid
    linarith only [ht,hgrid,mul_nonneg hs.le hr,
      mul_le_mul_of_nonneg_left h₁' (mul_pos hs (Xpos h)).le]

lemma upper_tight (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hn : 1 ≤ n) :
    ((modalHeight n:ℝ)+1)^2 ≤ U (K^2) n (high (K^2) n) := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  rw [compare hs (cutoff_pos.1.trans (high_bounds _ _).1) n (by positivity)]
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have ht := (Int.le_floor (a := Real.sqrt (K^2*n+shiftQ (K^2))-1)).mp he.le
    rw [Int.cast_natCast] at ht
    have hh : ((modalHeight n:ℝ)+1)^2 ≤ K^2*n+shiftQ (K^2) :=
      (le_sqrt (by positivity) (by positivity)).mp (by linarith only [ht])
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hh]))
      (mul_pos hs (cutoff_pos.1.trans (high_bounds _ _).1)).le
  let h := modalHeight n-1
  obtain ⟨⟨hl,_⟩,hp⟩ := Isolation.miss_position hk hm hn he
  change 18*10^99 < h+2 at hl
  change n = previous (K^2) h at hp
  have hi : modalHeight n = h+1 := by unfold h at *; omega
  have hf : ¬ lateTest (K^2) h := by
    intro hlate
    have ht := (late_iff hk hm (by omega : 100 < h)).mp hlate
    rw [← hp] at ht
    have hu := mode_strict n h hn (by omega) (by omega)
    rw [hi] at hu
    exact hu.not_ge ht
  have hg : grid (K^2) h < high (K^2) n := by
    apply lt_min (lt_of_not_ge (mt (sharp_late hk hm hl tight_cert).2 hf))
    have ht : (n:ℝ)+1 ≤ X h := by rw [hp]; exact big_X hk hm (by omega)
    exact lt_of_lt_of_le (lt_of_not_ge (mt (refine_test hk hm hl).2 hf))
      (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by positivity) ht))
  rw [hp] at hg
  have hsq : ((modalHeight n:ℝ)+1)^2 = X h := by rw [hi,Nat.cast_succ,X]; ring
  rw [hsq,hp,previous_mul hk hm (by omega)]
  exact (mul_lt_mul_of_pos_left hg hs).le

theorem tight_sandwich (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ⌊√(U (K^2) n (low (K^2) n)) - 1⌋ ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ ⌊√(U (K^2) n (high (K^2) n)) - 1⌋ := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : 0 < K^2*n+shiftQ (K^2) := by positivity
  constructor
  · have ht := (sqrt_lt (hp.le.trans (U_ge (sq_pos_of_pos hk) hq (cutoff_pos.1.trans_le (low_bounds _ _).1) n))
      (show (0:ℝ) ≤ modalHeight n+2 by positivity)).mpr (lower_tight hk hm hn)
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    linarith
  · have ht := (le_sqrt (by positivity : (0:ℝ) ≤ modalHeight n+1)
      (hp.le.trans (U_ge (sq_pos_of_pos hk) hq (cutoff_pos.1.trans (high_bounds _ _).1) n))).mpr (upper_tight hk hm hn)
    rw [Int.le_floor,Int.cast_natCast]
    linarith

lemma tight_gap (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (n : ℕ) :
    U (K^2) n (high (K^2) n) - U (K^2) n (low (K^2) n) ≤ 2*10^90/((n:ℝ)+1)^2 := by
  let a := U (K^2) n (low (K^2) n)
  let b := U (K^2) n (high (K^2) n)
  let y := K^2*n + shiftQ (K^2)
  have hs := sq_pos_of_pos hk
  have hq : K^2 ≤ shiftQ (K^2) := by linarith [(scale_bounds hk hm).2,(shift_range hk hm).1]
  have ha : y ≤ a := U_ge hs (hs.trans_le hq) (cutoff_pos.1.trans_le (low_bounds _ _).1) n
  have hb : y ≤ b := U_ge hs (hs.trans_le hq) (cutoff_pos.1.trans (high_bounds _ _).1) n
  have he : K^2*(n+1:ℝ) ≤ b+a-y := by unfold y at *; linarith
  have h : (b-a)*(b+a-y) = K^2*(high (K^2) n-low (K^2) n) := by
    unfold a b y
    linear_combination (U_eq hs (cutoff_pos.1.trans (high_bounds _ _).1) n) - (U_eq hs (cutoff_pos.1.trans_le (low_bounds _ _).1) n)
  change b-a ≤ _
  rcases le_or_gt (b-a) 0 with hn|hn
  · exact hn.trans (by positivity)
  have hw : high (K^2) n-low (K^2) n ≤ 2*10^90/((n:ℝ)+1) := by
    unfold high low
    have hmax := le_max_right (cutoff (-2)) (centerCut (K^2)-10^90/((n:ℝ)+1))
    have hmin := min_le_right (cutoff 2) (centerCut (K^2)+10^90/((n:ℝ)+1))
    simp only [div_eq_mul_inv] at *
    linarith only [hmax,hmin]
  rw [sq, ← div_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,mul_le_mul_of_nonneg_left he hn.le,mul_le_mul_of_nonneg_left hw hs.le]

end
end HeightSwitch.Root

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds
noncomputable section
variable {K : ℝ} {i j : ℕ}

lemma first_spacing (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 100 < i) (hij : i < j) (hj : 18*10^99 < j+2)
    (hti : lateTest (K^2) i) (htj : ¬lateTest (K^2) j) :
    0.10471295*(X j-X i) <
      X i*X j*(remainder (K^2) i-remainder (K^2) j) := by
  let s := K^2
  have hjg : grid s j < cutoff 2 :=
    lt_of_not_ge (mt (sharp_late hk hm hj tight_cert).2 htj)
  have ha : 0 < (X j-X i)*(grid s i-0.10471295) + X i*(grid s i-grid s j) := by
    rcases le_or_gt (i+2) (18*10^99) with h|h
    · have h0 : 0.18 ≤ grid s i :=
        Lattice.grid_prefix hk hm i hi (h.trans_lt Lattice.covered)
      exact add_pos (mul_pos (sub_pos.mpr (Xmono hij)) (by linarith only [h0]))
        (mul_pos (Xpos _) (by linarith only [h0,hjg,edge_bounds.1]))
    have h0 : 10^100 ≤ X j-X i := by
      have hu : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
      have hl : 18*10^99 < (i:ℝ)+2 := by exact_mod_cast h
      unfold X
      linarith only [hl,pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)+1+2)
        (add_le_add_left hu 2) 2]
    have h1 : 1/10^9 < grid s i-0.10471295 := by
      unfold s
      linarith only [(sharp_late hk hm h tight_cert).1 hti, edge_bounds.2.2.1]
    have h2 : grid s j < centerCut s + 10^90/X i :=
      lt_of_lt_of_le (lt_of_not_ge (mt (refine_test hk hm hj).2 htj))
        (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (Xpos _) (Xmono hij).le))
    have h3 : grid s j-grid s i < 2*10^90/X i := by
      have ht : centerCut s-10^90/X i < grid s i := (refine_test hk hm h).1 hti
      simp only [div_eq_mul_inv] at h2 ht ⊢
      linarith
    rw [lt_div_iff₀ (Xpos _)] at h3
    linarith only [h3,mul_le_mul h0 h1.le (by norm_num) (by linarith only [h0])]
  change 0 < (X j-X i)*(X i*remainder (K^2) i-0.10471295) +
      X i*(X i*remainder (K^2) i-X j*remainder (K^2) j) at ha
  linarith only [ha]

def Spaced (s : ℝ) (j : ℕ) : Prop :=
  ∀ i : ℕ, 100 < i → i < j → ∀ z : ℤ, (X j-X i)/s ≤ z →
    0.10471295*(X j-X i) < X i*X j*((z:ℝ) - (X j-X i)/s)

lemma first_spaced (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hj : 18*10^99 < j+2) (htj : ¬lateTest (K^2) j)
    (hi : ∀ i, 100 < i → i < j → lateTest (K^2) i) :
    Spaced (K^2) j := by
  intro i hi' hij z hz
  apply (first_spacing hk hm hi' hij hj (hi i hi' hij) htj).trans_le
  apply mul_le_mul_of_nonneg_left _ (mul_pos (Xpos i) (Xpos j)).le
  let b := boundary (K^2) (shiftQ (K^2))
  have he : remainder (K^2) i-remainder (K^2) j =
      ((b j:ℝ)-b i)-(X j-X i)/K^2 := by
    unfold b remainder X
    ring
  have hn : ((b j:ℝ)-b i) < z+1 := by
    linarith only [(grid_facts hk hm i (by omega)).2.2.1,
      (grid_facts hk hm j (by omega)).2.1,hz,he]
  have hn' : (b j:ℤ)-b i < z+1 := by exact_mod_cast hn
  rw [he]
  exact sub_le_sub (by exact_mod_cast (by omega : (b j:ℤ)-b i ≤ z)) le_rfl

end
end HeightSwitch.Root

namespace HeightSwitch.Root
open OMA.S_oeis_a259899 Threshold Endpoints Descent Real Records Bounds Last Rapid.Fast
noncomputable section
attribute [local instance] Rapid.High.config Rapid.High.quality
variable {K : ℝ} {i j m : ℕ}

def Survivor (s : ℝ) (m j : ℕ) :=
  Keep s m j ∧ Spaced s j ∧ grid s j < centerCut s + 10^90/X j

def Check (s : ℝ) (m h : ℕ) : Prop :=
  Survivor s m h ∧ ((∀ i, Survivor s m i → h ≤ i) ∨ (∀ i, Survivor s m i → i ≤ h))

lemma survivor_pass (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hr : Record (1/K^2) m) (hl : 10^198 < m)
    (ht : ∀ i, Check (K^2) m i → lateTest (K^2) i)
    (hh : Survivor (K^2) m j) : lateTest (K^2) j := by
  classical
  have hf : {i | Survivor (K^2) m i}.Finite :=
    (finite_step hk hm m hr).subset fun _ h => h.1.1
  let T := hf.toFinset
  have mem (i) : i ∈ T ↔ Survivor (K^2) m i := Set.Finite.mem_toFinset _
  have H : j ∈ T := (mem _).mpr hh
  have ht' : T.Nonempty := ⟨_,H⟩
  let i := T.min' ht'
  let k := T.max' ht'
  have hi : Survivor (K^2) m i := (mem _).mp (T.min'_mem ht')
  have hk' : Survivor (K^2) m k := (mem _).mp (T.max'_mem ht')
  have ti := ht i ⟨hi,.inl (fun j hj => T.min'_le _ ((mem j).mpr hj))⟩
  have tk := ht k ⟨hk',.inr (fun j hj => T.le_max' _ ((mem j).mpr hj))⟩
  rcases (T.min'_le _ H).eq_or_lt with he|he
  · exact he ▸ ti
  rcases (T.le_max' _ H).eq_or_lt with he'|he'
  · exact he'.symm ▸ tk
  exact interior hk hm hr hl hi.1.1 hh.1.1 hk'.1.1 he he' ti tk


theorem root_test (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔
      ∀ m : ℕ, den ≤ m → Record (1/K^2) m →
        ∀ j, Check (K^2) m j →
        max (cutoff (-2)) (centerCut (K^2) - 10^90/X j) < grid (K^2) j ∧
        dyckHeightCount (previous (K^2) j) (j+1) ≤ dyckHeightCount (previous (K^2) j) j := by
  constructor
  · intro h m _ _ j hj
    have hlarge := hj.1.1.1.1
    have ht := (law_iff_late hk hm).mp (law_iff_h2.mpr h) j (by omega)
    exact ⟨max_lt ((sharp_late hk hm hlarge tight_cert).1 ht)
      ((refine_test hk hm hlarge).1 ht),(late_iff hk hm (by omega : 100 < j)).mp ht⟩
  intro ht
  apply law_iff_h2.mp
  apply (law_iff_late hk hm).mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hh
    by_cases hl : (j+2)^2 < den
    · apply (late_bounds hk hm hh).2
      exact Rapid.Fast.grid_prefix Rapid.High.valid 19295 pass19295 hk hm j hh hl
    by_contra hf
    have hj : 18*10^99 < j+2 := by
      by_contra! he
      exact hf ((late_bounds hk hm hh).2
        (Lattice.grid_prefix hk hm j hh (he.trans_lt Lattice.covered)))
    have hmin : Minimum (K^2) (j+2) := by
      intro L hL
      by_contra! he
      rcases le_or_gt L (18*10^99) with h|h
      · exact hf (prefix_level hk hm h hj he)
      let i := L-2
      have hi : i+2 = L := by unfold i; omega
      rw [← hi] at he
      exact hf (inherit_rem hk hm (by omega) (by omega) (ih i (by omega) (by omega)) he)
    have hg := lt_of_not_ge (mt (sharp_late hk hm hj tight_cert).2 hf)
    have hb : grid (K^2) j < 0.11 := hg.trans (by linarith only [edge_bounds.2.2.2])
    obtain ⟨m,hm',hr,hc⟩ := candidate_exists hk hm hj hb
    have hden := Last.lower (scale_bounds hk hm).1 Last.certificate.1 (den_error hk hm) hr.1
      (le_of_not_gt hl) hc.2.1
    have hs : Survivor (K^2) m j := ⟨⟨⟨hj,hc,hb⟩,le_of_not_gt hl,hmin,hg⟩,
      first_spaced hk hm hj hf (fun i h₁ h₂ => ih i h₂ h₁),
      lt_of_not_ge (mt (refine_test hk hm hj).2 hf)⟩
    apply hf
    apply survivor_pass hk hm hr hm' _ hs
    intro i hi
    have := hi.1.1.1.1
    exact (late_iff hk hm (by omega : 100 < i)).mpr (ht m hden hr i hi).2

end
end HeightSwitch.Root

namespace HeightSwitch.Secant
open OMA.S_oeis_a259899 Discrete Periods Endpoints
noncomputable section

def slope (i j u v : ℕ) : ℚ :=
  ((v:ℚ)-u-1)/(((j:ℚ)+2)^2-((i:ℚ)+2)^2)

def Upper (s : ℝ) : Prop :=
  ∀ i j u v : ℕ, 1000 ≤ i → i < j → Cross i u → Cross j v → (slope i j u v:ℝ) < 1/s

def Extend : Prop :=
  ∀ i j u v : ℕ, 1000 ≤ i → i < j → Cross i u → Cross j v →
    ∃ k w : ℕ, j < k ∧ Cross k w ∧ slope i j u v < slope j k v w

variable {K : ℝ} {i j u v : ℕ}

lemma slope_cast (i j u v : ℕ) : (slope i j u v:ℝ) =
    ((v:ℝ)-u-1)/(X j-X i) := by unfold slope X; push_cast; rfl

lemma below_iff {s : ℝ} (hij : i < j) :
    (slope i j u v:ℝ) < 1/s ↔ (v:ℝ)-u-1 < x s j - x s i := by
  rw [slope_cast,div_lt_iff₀ (sub_pos.mpr (Xmono hij))]
  have he : 1/s*(X j-X i) = x s j - x s i := by unfold x; simp only [div_eq_mul_inv]; ring
  rw [he]

lemma recover (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hu : Upper (K^2)) (hi : 1000 ≤ i) (hc : Cross i u) :
    x (K^2) i ≤ (u:ℝ)+1 := by
  by_contra! hf
  let δ := x (K^2) i - ((u:ℝ)+1)
  have hd : 0 < δ := sub_pos.mpr hf
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ (N+1)
    (show 0 < (δ/2)/(2*((i:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((i:ℝ)+2) by linarith)
  have ha := drift_bounds (by positivity : 0 < δ/2) (le_refl i) (by omega : 1 ≤ i) hlo hhi
  rw [← drift_eq,one_mul] at ha
  obtain ⟨v,hv⟩ := cross_exists hk hm (show 100 < i+t by omega)
  have hx : (N:ℝ) ≤ X (i+t) := by
    have he : (N:ℝ) ≤ (i+t:ℕ) := by exact_mod_cast (show N ≤ i+t by omega)
    unfold X
    nlinarith
  have hδ : 1 < X (i+t)*δ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) (i+t)-((v:ℝ)+1) < δ/2 := by
    apply lt_of_mul_lt_mul_right _ (Xpos (i+t)).le
    linarith only [hδ,upper_gap hk hm (by omega) hv]
  have he := (below_iff (by omega : i < i+t)).mp (hu i (i+t) u v hi (by omega) hc hv)
  have hl : (u:ℤ)+Periods.step a b i 1 < v := by
    have h : (u:ℝ)+Periods.step a b i 1 < v := by unfold δ at *; linarith only [ha.1,hp]
    exact_mod_cast h
  have hh : (v:ℤ) < (u:ℤ)+Periods.step a b i 1+1 := by
    have h : (v:ℝ) < (u:ℝ)+Periods.step a b i 1+1 := by linarith only [he,ha.2]
    exact_mod_cast h
  omega

theorem upper_iff_h2 (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔ Upper (K^2) := by
  rw [← law_iff_h2]
  constructor
  · intro hl i j u v hi hij hc hd
    have hu := rounded hk hm hl (by omega) hc
    have hv := rounded hk hm hl (by omega) hd
    exact (below_iff hij).mpr (by linarith)
  · intro hr
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hb := (upper_iff hk h n).mp (recover hk hm hr hh' hc)
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)


lemma near (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 1000 ≤ i) (hij : i < j) (hc : Cross i u) (he : Cross j v)
    {δ : ℝ} (hd : 0 < δ) (hj : 3/δ < j) :
    |(slope i j u v:ℝ) - 1/K^2| < δ := by
  have hs : (j:ℝ) ≤ X j-X i := by
    have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold X
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hd' := (div_lt_iff₀ hd).mp (hj.trans_le hs)
  have h := abs_le.mp (cross_coarse hk hm (by omega) hc)
  have h' := abs_le.mp (cross_coarse hk hm (by omega) he)
  have hp := sub_pos.mpr (Xmono hij)
  have hx : 1/K^2*(X j-X i) = x (K^2) j - x (K^2) i := by
    unfold x
    simp only [div_eq_mul_inv]; ring
  rw [slope_cast,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ hp,sub_lt_iff_lt_add,div_lt_iff₀ hp]
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2,hx,hd']

lemma chain (hr : Extend) (hi : 1000 ≤ i) (hij : i < j) (hc : Cross i u) (he : Cross j v)
    (N : ℕ) : ∃ a b c d : ℕ, 1000 ≤ a ∧ a < b ∧ Cross a c ∧ Cross b d ∧
      N ≤ b ∧ slope i j u v ≤ slope a b c d := by
  induction N with
  | zero => exact ⟨i,j,u,v,hi,hij,hc,he,Nat.zero_le _,le_rfl⟩
  | succ N ih =>
    obtain ⟨a,b,c,d,ha,hb,hc',hd',hn,hs⟩ := ih
    obtain ⟨k,w,hk,hw,ht⟩ := hr a b c d ha hb hc' hd'
    exact ⟨b,k,d,w,by omega,hk,hd',hw,by omega,hs.trans ht.le⟩

theorem h2_iff_extend : OMA.R_oeis_a259899_R2.H2 ↔ Extend := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [upper_iff_h2 hk hm]
  constructor
  · intro hu i j u v hi hij hc he
    have hd := sub_pos.mpr (hu i j u v hi hij hc he)
    obtain ⟨N,hN⟩ := exists_nat_gt (3/(1/K^2-(slope i j u v:ℝ)))
    let k := N+j+1
    have hjk : j < k := by unfold k; omega
    obtain ⟨w,hw⟩ := cross_exists hk hm (show 100 < k by omega)
    have h := near hk hm (by omega) hjk he hw hd
      (hN.trans_le (by exact_mod_cast (show N ≤ k by unfold k; omega)))
    have h' : (slope i j u v:ℝ) < slope j k v w := by linarith only [(abs_lt.mp h).1]
    exact ⟨k,w,hjk,hw,by exact_mod_cast h'⟩
  · intro hr i j u v hi hij hc he
    by_contra! hf
    obtain ⟨k,w,hk',hw,ht⟩ := hr i j u v hi hij hc he
    have hd := sub_pos.mpr (hf.trans_lt (show (slope i j u v:ℝ) < slope j k v w by exact_mod_cast ht))
    obtain ⟨N,hN⟩ := exists_nat_gt (3/((slope j k v w:ℝ)-1/K^2))
    obtain ⟨a,b,c,d,ha,hb,hc',hd',hn,hs⟩ := chain hr (by omega) hk' he hw N
    have h := near hk hm ha hb hc' hd' hd (hN.trans_le (by exact_mod_cast hn))
    have h' : (slope j k v w:ℝ) ≤ slope a b c d := by exact_mod_cast hs
    linarith only [h',(abs_lt.mp h).2]

end
end HeightSwitch.Secant
namespace HeightSwitch.Rapid.Fast
attribute [local instance] High.config High.quality
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
lemma band0 : OK 0 1000 := by decide +kernel
lemma band18 : OK 18000 1295 := by decide +kernel
end HeightSwitch.Rapid.Fast
