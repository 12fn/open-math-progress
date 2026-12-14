import Mathlib

/-!
# A259899: A formula for the modal height of Dyck paths

Sources: https://oeis.org/A259899, https://oeis.org/A080936, and
https://oeis.org/A265179 (the exact definition of the slope constant).
-/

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

open OMA.S_oeis_a259899 Finset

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
#print axioms HeightSwitch.floor_criterion
#print axioms HeightSwitch.sufficient
#print axioms HeightSwitch.mode_mono
