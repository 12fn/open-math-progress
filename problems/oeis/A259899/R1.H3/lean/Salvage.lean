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


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6708e71104bc97231e2830a0a56f513a9058fe0d/reductions/oeis-a259899.R1.lean (via LTS Wiki)
namespace OMA.R_oeis_a259899_R1

open OMA.S_oeis_a259899

/-- Diagonalize the adjacency matrix of the path on heights zero through h.
Subtracting the two return counts selects a specified maximum height. -/
def H1 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    (dyckHeightCount n (k+1) : ℝ) = F n (k+1) - F n k

/-- After the first weak descent, the height counts in the row never rise. -/
def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → i < j → j < n →
    dyckHeightCount n (i+1) ≤ dyckHeightCount n i →
    dyckHeightCount n (j+1) ≤ dyckHeightCount n j

/-- Only the centered second differences at the two neighbors of the
predicted mode enter these finite trigonometric tests. A tie favors the
smaller height. -/
def H3 : Prop :=
  let F (n h : ℕ) : ℝ :=
    2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
      let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
      (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)
  ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
      (m : ℤ) = ⌊Real.sqrt (K^2*n+q) - 1⌋ ∧
      (∀ k : ℕ, k+2 = m → 2 * F n (k+1) < F n k + F n (k+2)) ∧
      (∀ k : ℕ, k+1 = m → m < n → F n k + F n (k+2) ≤ 2 * F n (k+1))

lemma least_peak {g : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (shape : ∀ i j, 1 ≤ i → i < j → j < n → g (i+1) ≤ g i → g (j+1) ≤ g j)
    (left : ∀ k, k+2 = m → g (k+1) < g (k+2))
    (right : ∀ k, k+1 = m → m < n → g (k+2) ≤ g (k+1)) :
    sInf {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j} = m := by
  have asc (i : ℕ) (hi : 1 ≤ i) (him : i < m) : g i < g (i+1) := by
    obtain ⟨t,ht⟩ : ∃ t, t+2 = m := ⟨m-2,by omega⟩
    have hl := left t ht
    by_cases he : i = t+1
    · simpa [he] using hl
    · by_contra! h
      exact (not_le_of_gt hl) (shape i (t+1) hi (by omega) (by omega) h)
  have desc (i : ℕ) (hi : m ≤ i) (hin : i < n) : g (i+1) ≤ g i := by
    obtain ⟨t,ht⟩ : ∃ t, t+1 = m := ⟨m-1,by omega⟩
    have hh : g (m+1) ≤ g m := by simpa [← ht] using right t ht (by omega)
    rcases eq_or_lt_of_le hi with rfl | lt
    · exact hh
    · exact shape _ _ hm lt hin hh
  have before (i : ℕ) (hi : 1 ≤ i) (him : i < m) : g i < g m := by
    have rising (j : ℕ) (hij : i < j) : j ≤ m → g i < g j := by
      induction j, hij using Nat.le_induction with
      | base => exact fun _ => asc i hi him
      | succ j hj ih => exact fun h => (ih (by omega)).trans (asc j (by omega) (by omega))
    exact rising m him le_rfl
  have after (i : ℕ) (hi : m ≤ i) : i ≤ n → g i ≤ g m := by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i hi ih => exact fun h => (desc i hi (by omega)).trans (ih (by omega))
  let T := {j : ℕ | 1 ≤ j ∧ j ≤ n ∧ ∀ k, 1 ≤ k → k ≤ n → g k ≤ g j}
  have mem : m ∈ T := by
    refine ⟨hm,hmn,?_⟩
    intro k hk hkn
    rcases lt_or_ge k m with hl|hr
    · exact (before k hk hl).le
    · exact after k hr hkn
  change sInf T = m
  apply le_antisymm (Nat.sInf_le mem)
  have hs := Nat.sInf_mem (show T.Nonempty from ⟨m,mem⟩)
  by_contra! h
  exact (not_le_of_gt (before _ hs.1 h)) (hs.2.2 m hm hmn)

end OMA.R_oeis_a259899_R1

section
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

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6708e71104bc97231e2830a0a56f513a9058fe0d/proofs/oeis-a259899.R1.H1.lean (via LTS Wiki)
open Real Finset
namespace DyckSpectrum
noncomputable section

def angle (h j : ℕ) : ℝ := Real.pi*((j:ℝ)+1)/((h:ℝ)+2)
def cosineSum (h k : ℕ) : ℝ := ∑ j ∈ range (h+1), Real.cos ((k:ℝ)*angle h j)

lemma telescope (a : ℝ) (d : ℕ) :
    2 * Real.sin (a/2) * (∑ j ∈ range d, Real.cos (((j:ℝ)+1)*a)) =
      Real.sin (((d:ℝ)+1/2)*a)-Real.sin (a/2) := by
  induction d with
  | zero => simp; ring_nf
  | succ d ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    have h₁ : ((d:ℝ)+1+1/2)*a = ((d:ℝ)+1)*a+a/2 := by ring
    have h₂ : ((d:ℝ)+1/2)*a = ((d:ℝ)+1)*a-a/2 := by ring
    rw [h₁,h₂,Real.sin_add,Real.sin_sub]
    ring

lemma cosineSum_value {h k : ℕ} (hk : 0 < k) (hkl : k < 2*(h+2)) :
    2*cosineSum h k = -1-Real.cos ((k:ℝ)*Real.pi) := by
  let a := (k:ℝ)*Real.pi/((h:ℝ)+2)
  have hal : 0 < a/2 := by dsimp [a]; positivity
  have hau : a/2 < Real.pi := by
    dsimp [a]
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),div_lt_iff₀ (by positivity)]
    have hk' : (k:ℝ) < 2*((h:ℝ)+2) := by exact_mod_cast hkl
    nlinarith only [mul_lt_mul_of_pos_right hk' Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi hal hau
  have hc : cosineSum h k = ∑ j ∈ range (h+1), Real.cos (((j:ℝ)+1)*a) := by
    unfold cosineSum
    apply sum_congr rfl
    intro j _
    congr 1
    dsimp [a,angle]; ring
  rw [hc]
  have eq := telescope a (h+1)
  have hr : (((h+1:ℕ):ℝ)+1/2)*a = (k:ℝ)*Real.pi-a/2 := by
    dsimp [a]; push_cast; field_simp; ring
  rw [hr,Real.sin_sub,Real.sin_nat_mul_pi] at eq
  apply mul_right_cancel₀ hs.ne'
  linarith only [eq]

lemma cosineSum_skip {h k : ℕ} (hk : 0 < k) (hkl : k+2 < 2*(h+2)) :
    cosineSum h k = cosineSum h (k+2) := by
  have a := cosineSum_value hk (by omega : k < 2*(h+2))
  have b := cosineSum_value (by omega : 0 < k+2) hkl
  rw [show ((k+2:ℕ):ℝ)*π = (k:ℝ)*π+2*π by push_cast; ring,Real.cos_add_two_pi] at b
  linarith

def kernel (h t x : ℕ) : ℝ :=
  2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
    let a := angle h j
    Real.sin a * Real.sin ((x:ℝ)*a) * (2*Real.cos a)^t

lemma initial (h k : ℕ) (hk : k ≤ h) :
    kernel h 0 (k+1) = if k=0 then 1 else 0 := by
  have prod (j : ℕ) :
      2 * (Real.sin (angle h j) * Real.sin (((k:ℝ)+1)*angle h j)) =
        Real.cos ((k:ℝ)*angle h j)-Real.cos (((k:ℝ)+2)*angle h j) := by
    let a := angle h j
    change 2*(sin a*sin (((k:ℝ)+1)*a)) = cos ((k:ℝ)*a)-cos (((k:ℝ)+2)*a)
    rw [show (k:ℝ)*a = ((k:ℝ)+1)*a-a by ring, show ((k:ℝ)+2)*a = ((k:ℝ)+1)*a+a by ring, cos_sub,cos_add]
    ring
  have sums : ((h:ℝ)+2)*kernel h 0 (k+1) = cosineSum h k-cosineSum h (k+2) := by
    unfold kernel cosineSum
    simp only [pow_zero,mul_one,Nat.cast_succ]
    rw [← mul_assoc, show ((h:ℝ)+2)*(2/((h:ℝ)+2)) = 2 by field_simp, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun j _ => by convert prod j using 1; ring_nf
  split_ifs with h0
  · subst k
    have z : cosineSum h 0 = (h:ℝ)+1 := by simp [cosineSum]
    have b := cosineSum_value (h:=h) (by decide : 0 < 2) (by omega)
    simp at b
    rw [z] at sums
    apply mul_left_cancel₀ (by positivity : (h:ℝ)+2 ≠ 0)
    nlinarith
  · rw [cosineSum_skip (by omega : 0<k) (by omega),sub_self] at sums
    exact (mul_eq_zero.mp sums).resolve_left (by positivity)

lemma left_boundary (h t : ℕ) : kernel h t 0 = 0 := by simp [kernel]

lemma right_boundary (h t : ℕ) : kernel h t (h+2) = 0 := by
  unfold kernel
  suffices hh : ∀ j, Real.sin (((h+2:ℕ):ℝ)*angle h j) = 0 by simp only [hh,mul_zero,zero_mul,Finset.sum_const_zero]
  intro j
  rw [show ((h+2:ℕ):ℝ)*angle h j = ((j+1:ℕ):ℝ)*Real.pi by
    unfold angle; push_cast; field_simp,Real.sin_nat_mul_pi]

lemma propagate (h t k : ℕ) : kernel h (t+1) (k+1) = kernel h t k + kernel h t (k+2) := by
  unfold kernel
  rw [← mul_add,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  let a := angle h j
  have ht : sin ((k:ℝ)*a)+sin (((k:ℝ)+2)*a) = 2*cos a*sin (((k:ℝ)+1)*a) := by
    rw [show (k:ℝ)*a = ((k:ℝ)+1)*a-a by ring,show ((k:ℝ)+2)*a = ((k:ℝ)+1)*a+a by ring,sin_add,sin_sub]
    ring
  change sin a*sin (((k+1:ℕ):ℝ)*a)*(2*cos a)^(t+1) = _
  push_cast
  change _ = sin a*sin ((k:ℝ)*a)*(2*cos a)^t + sin a*sin (((k:ℝ)+2)*a)*(2*cos a)^t
  rw [pow_succ]
  linear_combination -(sin a * (2*cos a)^t)*ht

def paths (h : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x=1 then 1 else 0
  | t+1, x => if x=0 ∨ h+2 ≤ x then 0 else paths h t (x-1)+paths h t (x+1)

lemma paths_left (h t : ℕ) : paths h t 0 = 0 := by cases t <;> simp [paths]
lemma paths_right (h t : ℕ) : paths h t (h+2) = 0 := by
  cases t <;> simp [paths,show h+2 ≠ 1 by omega]

lemma kernel_eq (h t x : ℕ) (hx : x ≤ h+2) : kernel h t x = (paths h t x : ℝ) := by
  induction t generalizing x with
  | zero =>
    rcases x with _|k
    · simp [left_boundary,paths_left]
    · by_cases hb : k=h+1
      · subst k; simp [right_boundary,paths_right]
      · rw [initial h k (by omega)]; simp [paths]
  | succ t ih =>
    rcases x with _|k
    · simp [left_boundary,paths_left]
    · by_cases hb : k=h+1
      · subst k; simp [right_boundary,paths_right]
      · rw [propagate,ih k (by omega),ih (k+2) (by omega)]
        simp [paths,show ¬h+2 ≤ k+1 by omega]

theorem returns (h n : ℕ) : (paths h (2*n) 1 : ℝ) =
    2 / ((h:ℝ)+2) * ∑ j ∈ range (h+1),
      let a := Real.pi*((j:ℝ)+1)/((h:ℝ)+2)
      (Real.sin a)^2 * (2*Real.cos a)^(2*n) := by
  rw [← kernel_eq h (2*n) 1 (by omega)]
  simp [kernel,angle,pow_two]

end
end DyckSpectrum
open Finset
namespace DyckSpectrum
noncomputable section

def edges {t h : ℕ} (p : Fin (t+1) → Fin (h+1)) : Prop :=
  ∀ i : Fin t, (p i.castSucc).val+1 = (p i.succ).val ∨ (p i.succ).val+1 = (p i.castSucc).val
def ends (h t x : ℕ) : Finset (Fin (t+1) → Fin (h+1)) := by
  classical
  exact univ.filter fun p => (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x

lemma ends_mem {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) :
    p ∈ ends h t x ↔ (p 0).val=0 ∧ edges p ∧ (p (Fin.last t)).val+1=x := by
  classical
  simp [ends]

lemma edges_snoc {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (v : Fin (h+1)) :
    edges (Fin.snoc p v) ↔ edges p ∧
      ((p (Fin.last t)).val+1=v.val ∨ v.val+1=(p (Fin.last t)).val) := by
  unfold edges
  rw [Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,Fin.succ_last]

lemma ends_succ {h t k : ℕ} (hk : k ≤ h) :
    (ends h (t+1) (k+1)).card = (ends h t k).card + (ends h t (k+2)).card := by
  classical
  let v : Fin (h+1) := ⟨k,by omega⟩
  let append : (Fin (t+1) → Fin (h+1)) ↪ (Fin (t+2) → Fin (h+1)) :=
    ⟨fun p => Fin.snoc p v,Fin.snoc_left_injective (α:=fun _ => Fin (h+1)) v⟩
  have he : ends h (t+1) (k+1) = ((ends h t k) ∪ (ends h t (k+2))).map append := by
    ext z
    constructor
    · intro hz
      obtain ⟨ha,hb,hc⟩ := (ends_mem z).1 hz
      have hv : z (Fin.last (t+1)) = v := Fin.ext (by dsimp [v]; omega)
      have restore : Fin.snoc (Fin.init z) v = z := by rw [← hv,Fin.snoc_init_self]
      have h := (edges_snoc (Fin.init z) v).1 (by rw [restore]; exact hb)
      apply mem_map.mpr
      refine ⟨Fin.init z,?_,restore⟩
      have hh : (Fin.init z 0).val = 0 := ha
      rcases h.2 with hl|hr
      · exact mem_union_left _ ((ends_mem _).2 ⟨hh,h.1,hl⟩)
      · apply mem_union_right; apply (ends_mem _).2
        exact ⟨hh,h.1,by change k+1 = _ at hr; omega⟩
    · rintro hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      change Fin.snoc p v ∈ ends _ _ _
      apply (ends_mem _).2
      simp only [Fin.snoc_apply_zero,Fin.snoc_last,edges_snoc]
      rcases mem_union.mp hp with hp|hp <;> obtain ⟨ha,hb,hc⟩ := (ends_mem _).1 hp
      · exact ⟨ha,⟨hb,Or.inl hc⟩,rfl⟩
      · exact ⟨ha,⟨hb,Or.inr (by change k+1 = _; omega)⟩,rfl⟩
  rw [he,card_map,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro p ha hb
  have h1 := ((ends_mem _).mp ha).2.2
  have h2 := ((ends_mem _).mp hb).2.2
  omega

lemma ends_bound {h t x : ℕ} (p : Fin (t+1) → Fin (h+1)) (hp : p ∈ ends h t x) :
    1 ≤ x ∧ x ≤ h+1 := by
  have he := ((ends_mem _).1 hp).2.2
  have := (p (Fin.last t)).isLt
  omega

lemma word_count (h t x : ℕ) : (ends h t x).card = paths h t x := by
  classical
  by_cases hb : x=0 ∨ h+2 ≤ x
  · have emp : ends h t x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have := ends_bound p hp
      omega
    rw [emp,card_empty]
    cases t <;> simp [paths,hb,show x ≠ 1 by omega]
  · obtain ⟨k,rfl⟩ : ∃ k, x=k+1 := ⟨x-1,by omega⟩
    induction t generalizing k with
    | zero =>
      by_cases hk : k=0
      · subst k
        have eqs : ends h 0 1 = {fun _ => 0} := by
          ext p
          simp only [ends_mem,mem_singleton]
          constructor
          · rintro ⟨ha,_,_⟩
            funext i
            have hh : i=0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
            subst i; exact Fin.ext ha
          · rintro rfl
            exact ⟨rfl,fun i => Fin.elim0 i,rfl⟩
        simp [eqs,paths]
      · have he : ends h 0 (k+1) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨ha,_,hc⟩ := (ends_mem p).mp hp
          rw [show Fin.last 0 = 0 by rfl,ha] at hc
          omega
        simp [he,paths,hk]
    | succ t ih =>
      rw [ends_succ (by omega : k ≤ h),paths,if_neg hb]
      simp only [Nat.add_sub_cancel]
      have one (y : ℕ) : (ends h t y).card = paths h t y := by
        by_cases hy : y=0 ∨ h+2 ≤ y
        · have emp : ends h t y = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro p hp
            have := ends_bound p hp
            omega
          cases t <;> simp [emp,paths,hy,show y ≠ 1 by omega]
        · obtain ⟨v,rfl⟩ : ∃ v, y=v+1 := ⟨y-1,by omega⟩
          exact ih v hy
      rw [one k,one (k+2)]

lemma travel {h t : ℕ} (p : Fin (t+1) → Fin (h+1)) (he : edges p) :
    ∀ i j : Fin (t+1), i ≤ j →
      (p j).val ≤ (p i).val+(j.val-i.val) ∧ (p i).val ≤ (p j).val+(j.val-i.val) := by
  intro i
  have aux (m : ℕ) (hm : i.val ≤ m) : ∀ ht : m < t+1,
      (p ⟨m,ht⟩).val ≤ (p i).val+(m-i.val) ∧ (p i).val ≤ (p ⟨m,ht⟩).val+(m-i.val) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      intro ht
      let j : Fin t := ⟨m,by omega⟩
      have hp := he j
      have hh := ih (by omega)
      change (p ⟨m,_⟩).val+1 = (p ⟨m+1,_⟩).val ∨ (p ⟨m+1,_⟩).val+1=(p ⟨m,_⟩).val at hp
      omega
  exact fun j hij => aux j.val hij j.isLt

lemma midpoint_bound {h n : ℕ} (p : Fin (2*n+1) → Fin (h+1)) (hp : p ∈ ends h (2*n) 1) :
    ∀ i, (p i).val ≤ n := by
  intro i
  obtain ⟨ha,he,hb⟩ := (ends_mem p).mp hp
  have l := (travel p he 0 i (Fin.zero_le _)).1
  have r := (travel p he i (Fin.last _) (Fin.le_last _)).2
  simp only [Fin.val_zero,Fin.val_last,ha,Nat.zero_add,Nat.sub_zero] at l r
  omega


def capped (n h : ℕ) : Finset (Fin (2*n+1) → Fin (n+1)) := by
  classical
  exact (ends n (2*n) 1).filter (fun p => ∀ i, (p i).val ≤ h)

def resize {t u : ℕ} (h : ℕ) (p : Fin (t+1) → Fin (u+1)) (i : Fin (t+1)) : Fin (h+1) :=
  ⟨min (p i).val h,by have := min_le_right (p i).val h; omega⟩

lemma resize_val {t u h : ℕ} (p : Fin (t+1) → Fin (u+1)) (hp : ∀ i, (p i).val ≤ h) (i) :
    (resize h p i).val = (p i).val := min_eq_left (hp i)

lemma move_end {u h t x : ℕ} {p : Fin (t+1) → Fin (u+1)}
    (hp : p ∈ ends u t x) (hb : ∀ i, (p i).val ≤ h) : resize h p ∈ ends h t x := by
  rw [ends_mem] at hp ⊢
  simpa only [edges,resize_val p hb] using hp

lemma capped_card (n h : ℕ) : (capped n h).card = (ends h (2*n) 1).card := by
  classical
  unfold capped
  apply card_nbij' (resize h) (resize n)
  · intro p hp
    obtain ⟨he,hb⟩ := mem_filter.mp hp
    exact move_end he hb
  · intro p hp
    have hb := midpoint_bound p hp
    exact mem_filter.mpr ⟨move_end hp hb,fun i => by rw [resize_val p hb i]; have := (p i).isLt; omega⟩
  · intro p hp
    have hb := (mem_filter.mp hp).2
    funext i
    apply Fin.ext
    have hh := (p i).isLt
    simp [resize,min_eq_left (hb i),min_eq_left (by omega : (p i).val ≤ n)]
  · intro p hp
    have hb := midpoint_bound p hp
    funext i
    apply Fin.ext
    have hh := (p i).isLt
    simp [resize,min_eq_left (hb i),min_eq_left (by omega : (p i).val ≤ h)]

open OMA.S_oeis_a259899

lemma layer (n k : ℕ) :
    dyckHeightCount n (k+1)+(capped n k).card = (capped n (k+1)).card := by
  classical
  let hit (p : Fin (2*n+1) → Fin (n+1)) := ∃ i, (p i).val=k+1
  have pos : ((capped n (k+1)).filter hit).card = dyckHeightCount n (k+1) := by
    unfold dyckHeightCount
    congr 1
    ext p
    simp only [capped,mem_filter,ends_mem,mem_univ,true_and,edges,hit]
    constructor
    · rintro ⟨⟨⟨ha,hb,hc⟩,hd⟩,he⟩
      exact ⟨ha,by omega,hb,hd,he⟩
    · rintro ⟨ha,hb,hc,hd,he⟩
      exact ⟨⟨⟨ha,hc,by omega⟩,hd⟩,he⟩
  have neg : (capped n (k+1)).filter (fun p => ¬hit p) = capped n k := by
    ext p
    simp only [capped,mem_filter,hit,not_exists]
    constructor
    · rintro ⟨⟨he,ha⟩,hb⟩
      exact ⟨he,fun i => by have := ha i; have := hb i; omega⟩
    · rintro ⟨he,hb⟩
      exact ⟨⟨he,fun i => (hb i).trans (by omega)⟩,fun i => by have := hb i; omega⟩
  simpa only [pos,neg] using (capped n (k+1)).card_filter_add_card_filter_not hit

theorem height_spectral (n k : ℕ) :
    (dyckHeightCount n (k+1) : ℝ) = kernel (k+1) (2*n) 1 - kernel k (2*n) 1 := by
  have h := layer n k
  rw [capped_card,capped_card,word_count,word_count] at h
  rw [kernel_eq (k+1) (2*n) 1 (by omega),kernel_eq k (2*n) 1 (by omega)]
  exact (eq_sub_iff_add_eq).2 (by exact_mod_cast h)

end
end DyckSpectrum

theorem spectralH1 : OMA.R_oeis_a259899_R1.H1 := by
  intro n _ k
  have he := DyckSpectrum.height_spectral n k
  rw [DyckSpectrum.kernel_eq (k+1) (2*n) 1 (by omega),
    DyckSpectrum.kernel_eq k (2*n) 1 (by omega),
    DyckSpectrum.returns,DyckSpectrum.returns] at he
  exact he

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch
namespace Local
noncomputable section

def F (n h : ℕ) : ℝ :=
  2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
    let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
    (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)

def Left (n m : ℕ) :=
  ∀ k : ℕ, k+2 = m → 2 * F n (k+1) < F n k + F n (k+2)

def Right (n m : ℕ) :=
  ∀ k : ℕ, k+1 = m → m < n → F n k + F n (k+2) ≤ 2 * F n (k+1)

def Pass (n : ℕ) (v : ℤ) := ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
  (m:ℤ) = v ∧ Left n m ∧ Right n m

lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2) := by
  have h (i : ℕ) : (dyckHeightCount n (i+1) : ℝ) = F n (i+1) - F n i :=
    spectralH1 n hn i
  rw [← Nat.cast_lt (α := ℝ), h, h]
  constructor <;> intro <;> linarith

lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v := by
  constructor
  · rintro ⟨m,hm,hu,rfl,hl,hr⟩
    suffices modalHeight n = m by rw [this]
    apply least_peak hm hu (unimodal n)
    · exact fun k hk => (comparison hn k).mp (hl k hk)
    · intro k hk hmn
      exact le_of_not_gt (mt (comparison hn k).mpr (hr k hk hmn).not_gt)
  · rintro rfl
    obtain ⟨hl,hu,hmax⟩ := mode_spec n hn
    refine ⟨_,hl,hu,rfl,?_,?_⟩
    · intro k hk
      apply (comparison hn k).mpr
      rw [hk]
      exact mode_strict n _ hn (by omega) (by omega)
    · intro k hk hmn
      apply le_of_not_gt
      exact mt (comparison hn k).mp (by rw [hk]; exact (hmax _ (by omega) (by omega)).not_gt)

lemma h3_iff_law : H3 ↔ Law := by
  constructor
  · rintro ⟨K,q,hk,hm,hq,h⟩
    refine ⟨K,q,-1,hk,hm,fun n hn => ⟨by positivity,?_⟩⟩
    rw [← sub_eq_add_neg]
    exact (pass_iff hn _).mp (h n hn)
  · rintro ⟨K,q,r,hk,hm,hf⟩
    have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    exact ⟨K,shiftQ (K^2),hk,hm,hs,fun n hn =>
      (pass_iff hn _).mpr (forced_prediction hk hm hf n hn)⟩

theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h) :=
  h3_iff_law.trans (Threshold.exact_test hk hm)

theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋ := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  exact ⟨K,_,hk,hm,hs,fun n hn hu =>
    (pass_iff hn _).mpr (Lattice.certified_200 hk hm n hn hu).2⟩

lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : (0:ℤ) < guess (K^2) n := by
    unfold guess
    rw [← Int.natCast_zero,← floor_boundary hs n 0 (by positivity),boundary_le hs]
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [(scale_bounds hk hm).1,(shift_range hk hm).1]
  let m := (guess (K^2) n).toNat
  have hv : (m:ℤ) = guess (K^2) n := Int.toNat_of_nonneg hp.le
  have hu := (all_rows hk hm n hn).1
  have hmn := (mode_spec n hn).2.1
  refine ⟨m,by omega,by omega,hv,?_⟩
  intro k he
  apply (comparison hn k).mpr
  apply (column_bounds hk hm n (k+1) (by omega) (by omega)).1
  rw [floor_boundary hs _ _ (by positivity)]
  change ((k+1:ℕ):ℤ) < guess (K^2) n
  omega
end
end Local
end HeightSwitch

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Dilation
noncomputable section

def win (L n : ℕ) : Prop := L-2 < n ∧
  dyckHeightCount n (L-2) < dyckHeightCount n (L-2+1)

def first (L : ℕ) := sInf {n : ℕ | win L n}

lemma first_spec {L : ℕ} (h : 3 ≤ L) : win L (first L) := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hh : 1 ≤ L-2 := by omega
  exact Nat.sInf_mem (s := {n : ℕ | win L n}) ⟨_,
    boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 _ hh,
    all_timely hk hm _ hh⟩

lemma first_le {L n : ℕ} (h : 3 ≤ L) : first L ≤ n ↔ win L n := by
  refine ⟨fun hn => ?_, fun hw => Nat.sInf_le (s := {n : ℕ | win L n}) hw⟩
  obtain ⟨hl,hw⟩ := first_spec h
  exact ⟨hl.trans_le hn,higher_later _ _ _ (by omega) hl hn hw⟩

def x (s : ℝ) (L : ℕ) := ((L:ℝ)^2-shiftQ s)/s

lemma as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
    boundary s (shiftQ s) (L-2) = ⌈x s L⌉₊ := by
  simp only [boundary,x,Nat.cast_sub (by omega : 2 ≤ L),Nat.cast_ofNat,sub_add_cancel]

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma first_bounds {L : ℕ} (h : 3 ≤ L) :
    x (K^2) L - 1 ≤ first L ∧ (first L : ℝ) < x (K^2) L + 1 := by
  have hh : 1 ≤ L-2 := by omega
  have ht := boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 _ hh
  have hu := (first_le h).mpr ⟨ht,all_timely hk hm _ hh⟩
  obtain ⟨hl,hw⟩ := first_spec h
  have he := le_of_not_gt (mt (column_bounds hk hm _ _ hh hl).2 hw.not_ge)
  rw [as_ceil _ h] at hu he ht
  have hp : 0 < x (K^2) L := Nat.ceil_pos.mp (by omega)
  have h1 : x (K^2) L ≤ ((first L + 1 : ℕ) : ℝ) := Nat.ceil_le.mp he
  have h2 := Nat.ceil_lt_add_one hp.le
  have h3 : (first L : ℝ) ≤ ⌈x (K^2) L⌉₊ := by exact_mod_cast hu
  push_cast at h1
  constructor <;> linarith

lemma asymptotic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, x (K^2) L - ε ≤ first L := by
  have hp := sq_pos_of_pos hk
  let δ := min (K^2*ε) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (stable_comparisons hk hm hd (min_le_right _ _))
  filter_upwards [eventually_ge_atTop (N+3)] with L hL
  obtain ⟨hl,hw⟩ := first_spec (by omega : 3 ≤ L)
  have h1 := le_of_not_gt (mt (hN (L-2) (by omega) _ hl).2 hw.not_ge)
  rw [residual,Nat.cast_sub (by omega : 2 ≤ L),Nat.cast_ofNat,sub_add_cancel] at h1
  rw [sub_le_iff_le_add,x,div_le_iff₀ hp]
  linarith only [h1,show δ ≤ K^2*ε from min_le_left _ _]

theorem h3_first : H3 ↔ ∀ L : ℕ, 3 ≤ L → x (K^2) L ≤ first L := by
  rw [Local.h3_iff_law, law_iff_switches hk hm]
  constructor
  · intro ht L hL
    obtain ⟨hl,hw⟩ := first_spec hL
    rw [← Nat.ceil_le, ← as_ceil _ hL]
    exact (win_iff ht _ _ (by omega) hl).mp hw
  · intro ht h hh
    refine ⟨boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 _ hh,
      all_timely hk hm h hh, ?_⟩
    intro hn
    apply le_of_not_gt
    intro hw
    have he := Nat.ceil_le.mpr (ht (h+2) (by omega))
    rw [← as_ceil _ (by omega : 3 ≤ h+2),Nat.add_sub_cancel] at he
    have hf := (first_le (n := boundary (K^2) (shiftQ (K^2)) h - 1) (by omega : 3 ≤ h+2)).mpr
      (by rw [win,Nat.add_sub_cancel]; exact ⟨by omega,hw⟩)
    omega

lemma on_law (ht : H3) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ (first L:ℝ)-x (K^2) L ∧ (first L:ℝ)-x (K^2) L < 1 :=
  ⟨sub_nonneg.mpr ((h3_first hk hm).mp ht L hL),by linarith [(first_bounds hk hm hL).2]⟩

end
end HeightSwitch.Dilation

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Dilation
noncomputable section

lemma dilate_phase (α : ℝ) {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∃ D : ℕ, N ≤ D ∧ ∃ z : ℤ, 0 ≤ z-((D:ℝ)^2-1)*α ∧ z-((D:ℝ)^2-1)*α < δ := by
  by_cases hi : Irrational α
  · obtain ⟨D,hD,z,hz⟩ := irrational_squares hi (α-δ/2) N (half_pos hd)
    rw [abs_lt] at hz
    exact ⟨D,hD,z,by linarith,by linarith⟩
  · obtain ⟨y,hy⟩ := Classical.not_not.mp hi
    have hp : 0 < (y.den:ℝ) := by exact_mod_cast y.den_pos
    let D := y.den*N+1
    have hD : N ≤ D := by unfold D; have := Nat.le_mul_of_pos_left N y.den_pos; omega
    refine ⟨D,hD,y.num*N*((D:ℤ)+1),?_⟩
    have he : ((y.num*N*((D:ℤ)+1):ℤ):ℝ) - ((D:ℝ)^2-1)*α = 0 := by
      unfold D
      rw [← hy,Rat.cast_def]
      push_cast
      field_simp
      ring
    rw [he]
    exact ⟨le_rfl,hd⟩

def delta (s : ℝ) (D : ℕ) (z : ℤ) := z-((D:ℝ)^2-1)*(1/s)

lemma x_mul (s : ℝ) (D L : ℕ) (z : ℤ) :
    x s (D*L) = x s L + ((z:ℝ) - delta s D z)*L^2 := by
  unfold x delta
  push_cast
  ring

def gain (D L : ℕ) : ℤ := (first (D*L) : ℤ) - first L

def Balanced : Prop :=
  ∀ L J N : ℕ, 3 ≤ L → 3 ≤ J → ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧
    ∃ z : ℤ, gain D L ≤ z*L^2 ∧ z*J^2 ≤ gain D J

lemma large {L D : ℕ} (hL : 3 ≤ L) (hD : 1 ≤ D) : 3 ≤ D*L :=
  hL.trans (Nat.le_mul_of_pos_left L hD)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma match_gain (ht : H3) {L : ℕ} (hl : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ D : ℕ, 1 ≤ D → ∀ z : ℤ,
      0 ≤ delta (K^2) D z → delta (K^2) D z < ε → gain D L = z*L^2 := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨ha,hb⟩ := on_law hk hm ht hl
  refine ⟨(1-((first L:ℝ)-x (K^2) L))/L^2,div_pos (by linarith) (by positivity),?_⟩
  intro D hD z h0 h1
  rw [lt_div_iff₀ (by positivity)] at h1
  obtain ⟨hc,hd⟩ := on_law hk hm ht (large hl hD)
  rw [x_mul _ D L z] at hc hd
  have he : |(gain D L : ℝ) - ((z*L^2:ℤ):ℝ)| < 1 := by
    unfold gain
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [ha,h1,hc,hd,mul_nonneg h0 (sq_nonneg (L:ℝ))]
  have hf : |gain D L-z*L^2| < 1 := by exact_mod_cast he
  rw [abs_lt] at hf
  omega

theorem pair_repeat (ht : H3) (L J N : ℕ) (hl : 3 ≤ L) (hj : 3 ≤ J) :
    ∃ D : ℕ, N ≤ D ∧ 1 ≤ D ∧ ∃ z : ℤ, gain D L = z*L^2 ∧ gain D J = z*J^2 := by
  obtain ⟨ε,he,h₁⟩ := match_gain hk hm ht hl
  obtain ⟨δ,hd,h₂⟩ := match_gain hk hm ht hj
  obtain ⟨D,hD,z,h0,h1⟩ := dilate_phase (1/K^2) (lt_min he hd) (N+1)
  have h : 1 ≤ D := by omega
  exact ⟨D,by omega,h,z,h₁ D h z h0 (lt_min_iff.mp h1).1,h₂ D h z h0 (lt_min_iff.mp h1).2⟩

theorem from_pairs (hp : Balanced) : H3 := by
  rw [h3_first hk hm]
  intro L hl
  by_contra! hw
  let ε := (x (K^2) L - first L)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm he)
  obtain ⟨j,hj⟩ := exists_nat_gt (2*(L:ℝ)^2/ε)
  let J := j+3
  have hJ : 3 ≤ J := by omega
  have hj' : 2*(L:ℝ)^2 < ε*J^2 := by
    rw [div_lt_iff₀ he] at hj
    have hq : (j:ℝ) ≤ (J:ℝ)^2 := by unfold J; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    exact hj.trans_le (by rw [mul_comm]; gcongr)
  obtain ⟨D,hD,h1,z,hz,hy⟩ := hp L J N hl hJ
  have ha := hN (D*L) (hD.trans (Nat.le_mul_of_pos_right D (by omega)))
  rw [x_mul _ D L z] at ha
  have hb : ε ≤ delta (K^2) D z * L^2 := by
    have ht : (first (D*L):ℝ)-first L ≤ (z:ℝ)*L^2 := by unfold gain at hz; exact_mod_cast hz
    unfold ε at *
    linarith only [ha,ht]
  have hc : delta (K^2) D z * J^2 < 2 := by
    have ht : (z:ℝ)*J^2 ≤ (first (D*J):ℝ)-first J := by unfold gain at hy; exact_mod_cast hy
    have hu := (first_bounds hk hm (large hJ h1)).2
    rw [x_mul _ D J z] at hu
    linarith only [hu,ht,(first_bounds hk hm hJ).1]
  have hL : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  linarith only [hj',mul_le_mul_of_nonneg_right hb (sq_nonneg (J:ℝ)),
    mul_lt_mul_of_pos_right hc (sq_pos_of_pos hL)]

omit hk hm in
theorem integer_criterion : H3 ↔ Balanced := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  refine ⟨?_,from_pairs hk hm⟩
  intro ht L J N hl hj
  obtain ⟨D,hD,h1,z,hz,hy⟩ := pair_repeat hk hm ht L J N hl hj
  exact ⟨D,hD,h1,z,hz.le,hy.ge⟩

end
end HeightSwitch.Dilation

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Gaps
open Threshold
noncomputable section

def A (n : ℕ) : ℤ := ((modalHeight n:ℤ)+1)^2
def R (s : ℝ) (n : ℕ) : ℝ := A n-s*n-shiftQ s
def Bad (s : ℝ) (n : ℕ) := 1 ≤ n ∧ ¬ Local.Pass n (guess s n)

lemma bad_sharp {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < cutoff 2 := by
  have he := mt (Local.pass_iff h.1 (guess (K^2) n)).mpr h.2
  let j := modalHeight n - 1
  obtain ⟨⟨hl,_⟩,hn⟩ := Isolation.miss_position hk hm h.1 he
  change 18*10^99 < j+2 at hl
  change n = previous (K^2) j at hn
  have ha := (mode_spec n h.1).1
  have hj : j+1 = modalHeight n := Nat.sub_add_cancel ha
  have hw : dyckHeightCount n j < dyckHeightCount n (j+1) := by
    rw [hj]
    exact mode_strict n j h.1 (by omega) (by omega)
  have hg : grid (K^2) j < cutoff 2 := by
    apply lt_of_not_ge
    intro hf
    have ht := (sharp_late hk hm hl tight_cert).2 hf
    have hh := (late_iff hk hm (by omega : 100 < j)).mp ht
    rw [← hn] at hh
    exact hw.not_ge hh
  have hv : R (K^2) n = residual (K^2) (previous (K^2) j) j := by
    unfold R A residual
    rw [← hn,← hj]
    push_cast
    ring
  obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm j (by omega)
  rw [hv,hr]
  refine ⟨by positivity,?_⟩
  have hf : (n:ℝ)*K^2 ≤ ((j:ℝ)+2)^2 := by
    have hu : 0 < residual (K^2) n j := by rw [hn,hr]; positivity
    unfold residual at hu
    linarith only [hu,(shift_range hk hm).1]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hf hp.le).trans_lt hg

lemma bad_residual {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n : ℕ} (h : Bad (K^2) n) : 0 < R (K^2) n ∧ (n:ℝ)*R (K^2) n < 0.105 := by
  obtain ⟨hl,hu⟩ := bad_sharp hk hm h
  exact ⟨hl,hu.trans (by linarith only [edge_bounds.2.2.2])⟩

lemma area {i j k x y z : ℝ} (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h1 : j ≤ 3.52*i) (h2 : k ≤ 3.52*j)
    (hx : 0 < x ∧ i*x < 0.105) (hy : 0 < y ∧ j*y < 0.105)
    (hz : 0 < z ∧ k*z < 0.105) :
    |(k-j)*x + (j-i)*z - (k-i)*y| < 1 := by
  rw [abs_lt]
  constructor
  · linarith only [mul_pos (sub_pos.mpr hjk) hx.1, mul_pos (sub_pos.mpr hij) hz.1,
      mul_pos hi hy.1, mul_le_mul_of_nonneg_right h2 hy.1.le, hy.2]
  have h0 := mul_pos (sub_pos.mpr (hij.trans hjk)) hy.1
  rcases le_or_gt k (2*j) with hk|hk
  · linarith only [mul_le_mul_of_nonneg_right (show k-j ≤ 3.52*i by linarith) hx.1.le,
      mul_le_mul_of_nonneg_right (show j-i ≤ k by linarith) hz.1.le, hx.2,hz.2,h0]
  · linarith only [mul_le_mul_of_nonneg_right (show k-j ≤ 2.52*3.52*i by linarith) hx.1.le,
      mul_le_mul_of_nonneg_right (show 2*(j-i) ≤ k by linarith) hz.1.le,hx.2,hz.2,h0]

def NearPair (i j : ℕ) := i < j ∧ 25*j ≤ 88*i

lemma on_line {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j k : ℕ} (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hu : Bad (K^2) k)
    (hij : NearPair i j) (hjk : NearPair j k) :
    ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = 0 := by
  have h1 : (25:ℝ)*j ≤ 88*i := by exact_mod_cast hij.2
  have h2 : (25:ℝ)*k ≤ 88*j := by exact_mod_cast hjk.2
  have h := area (i := i) (j := j) (k := k)
    (by exact_mod_cast (show 0 < i from hi.1)) (by exact_mod_cast hij.1)
    (by exact_mod_cast hjk.1) (by linarith) (by linarith)
    (bad_residual hk hm hi) (bad_residual hk hm hj) (bad_residual hk hm hu)
  let d : ℤ := ((k:ℤ)-j)*A i + (j-i:ℤ)*A k - (k-i:ℤ)*A j
  have he : ((k:ℝ)-j)*R (K^2) i + (j-i:ℝ)*R (K^2) k - (k-i:ℝ)*R (K^2) j = (d:ℝ) := by
    unfold d R
    push_cast
    ring
  rw [he] at h ⊢
  have hd : |d| < 1 := by exact_mod_cast h
  rw [abs_lt] at hd
  exact_mod_cast (show d = 0 by omega)

lemma line_step {s a b : ℝ} {i j k : ℕ}
    (hi : R s i = a*i+b) (hj : R s j = a*j+b) (hij : i < j)
    (h : ((k:ℝ)-j)*R s i + (j-i:ℝ)*R s k - (k-i:ℝ)*R s j = 0) :
    R s k = a*k+b := by
  rw [hi,hj] at h
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (j:ℝ) ≠ i by exact_mod_cast hij.ne'))
  linarith only [h]

lemma unbounded_impossible {s a b : ℝ}
    (h : ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ R s m = a*m+b ∧ 0 < R s m ∧ (m:ℝ)*R s m < 0.105) :
    False := by
  rcases le_or_gt 0 a with ha|ha
  · obtain ⟨i,_,hi,hp,_⟩ := h 0
    obtain ⟨N,hN⟩ := exists_nat_gt (0.105/R s i)
    rw [div_lt_iff₀ hp] at hN
    obtain ⟨j,hj,hj',_,hu⟩ := h (i+N)
    have ht : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
    have hv : (N:ℝ) ≤ j := by exact_mod_cast (show N ≤ j by omega)
    have hh : R s i ≤ R s j := by rw [hi,hj']; gcongr
    exact hu.not_ge (hN.le.trans (mul_le_mul hv hh hp.le (Nat.cast_nonneg _)))
  · obtain ⟨N,hN⟩ := exists_nat_gt (b/(-a))
    rw [div_lt_iff₀ (by linarith)] at hN
    obtain ⟨j,hj,hj',hp,_⟩ := h N
    have ht : (N:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hp,hj',hN,mul_le_mul_of_nonpos_left ht ha.le]

theorem long_intervals {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (N : ℕ) : ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → 2*n ≤ 7*M → Local.Pass n (guess (K^2) n) := by
  by_contra! h
  have step (i : ℕ) (hi : N+200 ≤ i) : ∃ j : ℕ, NearPair i j ∧ Bad (K^2) j := by
    obtain ⟨j,hj,hj',hf⟩ := h (i+1) (by omega) (by omega)
    exact ⟨j,⟨by omega,by omega⟩,by omega,hf⟩
  obtain ⟨u,⟨hu,_⟩,bu⟩ := step (N+200) le_rfl
  obtain ⟨v,huv,bv⟩ := step u (by omega)
  let a := (R (K^2) v-R (K^2) u)/((v:ℝ)-u)
  let b := R (K^2) u-a*u
  have aux (M : ℕ) : ∃ i j : ℕ, N+200 ≤ i ∧ M ≤ i ∧ NearPair i j ∧
      Bad (K^2) i ∧ Bad (K^2) j ∧ R (K^2) i = a*i+b ∧ R (K^2) j = a*j+b := by
    induction M with
    | zero =>
      refine ⟨u,v,by omega,by omega,huv,bu,bv,by unfold b; ring,?_⟩
      have hp : (v:ℝ) ≠ u := by exact_mod_cast huv.1.ne'
      have ht : a*((v:ℝ)-u) = R (K^2) v-R (K^2) u := div_mul_cancel₀ _ (sub_ne_zero.mpr hp)
      unfold b
      linarith only [ht]
    | succ M ih =>
      obtain ⟨i,j,hi,hM,hij,bi,bj,li,lj⟩ := ih
      have hj := hij.1
      obtain ⟨k,hjk,bk⟩ := step j (by omega)
      exact ⟨j,k,by omega,by omega,hjk,bj,bk,lj,
        line_step li lj hj (on_line hk hm bi bj bk hij hjk)⟩
  apply unbounded_impossible (s := K^2) (a := a) (b := b)
  intro M
  obtain ⟨i,_,_,hi,_,bi,_,li,_⟩ := aux M
  exact ⟨i,hi,li,bad_residual hk hm bi⟩

end
end HeightSwitch.Gaps

end

section
open OMA.S_oeis_a259899 Filter
namespace HeightSwitch.Gaps
noncomputable section

def Dense (s : ℝ) (N C : ℕ) :=
  ∀ M : ℕ, N ≤ M → ∃ n : ℕ, M ≤ n ∧ n ≤ C*M ∧ Bad s n

lemma choose_scale {N C d : ℕ} {e : ℝ} (hc : 1 ≤ C) (he : 0 < e)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*e < 1) (h₂ : 100*(C:ℝ)^4*d*e < 1) :
    ∃ M : ℕ, N ≤ M ∧ 10*(C:ℝ)^2*d < (M:ℝ) ∧
      1 ≤ 10*(C:ℝ)^2*M*e ∧ 10*(C:ℝ)^2*M*e < 2 := by
  have hC : (0:ℝ) < C := by exact_mod_cast (show 0 < C from hc)
  let w := 10*(C:ℝ)^2*e
  have hw : 0 < w := by unfold w; positivity
  let M := ⌈1/w⌉₊
  have hl : 1 ≤ M*w := (div_le_iff₀ hw).mp (Nat.le_ceil _)
  have hu : M*w < 1+w := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/w)) hw
    rwa [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h
  have hN : (N:ℝ)+1 < M := by
    apply lt_of_mul_lt_mul_right _ hw.le
    unfold w at *
    linarith only [h₁,hl]
  have ht : 10*(C:ℝ)^2*d < (M:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hw.le
    unfold w at *
    linarith only [h₂,hl]
  have ha : (N:ℝ) ≤ M := by linarith
  refine ⟨M,by exact_mod_cast ha,ht,?_⟩
  have h0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hw.le
  unfold w at *
  constructor <;> linarith only [hl,hu,h₁,h0]

lemma integer_separation {s : ℝ} {u v d : ℕ} {p : ℤ}
    (h : |(d:ℝ)*(R s u - R s v)| < 0.2)
    (h' : |((v:ℝ)-u)*(d*s-p)| < 0.5) :
    (d:ℝ)*(R s u - R s v) = ((v:ℝ)-u)*(d*s-p) := by
  let b : ℤ := d*(A u-A v) + (v-u:ℤ)*p
  have he : (d:ℝ)*(R s u - R s v)-((v:ℝ)-u)*(d*s-p) = (b:ℝ) := by
    unfold R b
    push_cast
    ring
  have hb : |(b:ℝ)| < 1 := by
    rw [← he]
    exact (abs_sub _ _).trans_lt (by linarith only [h,h'])
  have hh : |b| < 1 := by exact_mod_cast hb
  rw [abs_lt] at hh
  apply sub_eq_zero.mp
  rw [he]
  exact_mod_cast (show b = 0 by omega)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma rational_finite (hi : ¬ Irrational (K^2)) :
    ∀ᶠ n : ℕ in atTop, ¬ Bad (K^2) n := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (tendsto_atTop.mp (rational_grid hk hm hi) 0.18)
  filter_upwards [mode_unbounded.eventually (eventually_ge_atTop (M+1))] with n h
  intro hn
  have ht := mt (Local.pass_iff hn.1 _).mpr hn.2
  have hu := (Isolation.miss_position hk hm hn.1 ht).1.2
  exact hu.not_ge (hM _ (by omega))

lemma dense_irrational {N C : ℕ} (h : Dense (K^2) N C) : Irrational (K^2) := by
  by_contra hi
  obtain ⟨M,hM⟩ := eventually_atTop.mp (rational_finite hk hm hi)
  obtain ⟨i,hi,_,hb⟩ := h (M+N) (by omega)
  exact hM i (by omega) hb

lemma scale_forbidden {C M u v d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (hu : Bad (K^2) u) (hv : Bad (K^2) v)
    (hu' : M ≤ u) (hv' : 2*u ≤ v) (hv'' : v ≤ 2*C^2*M)
    (ht : 10*(C:ℝ)^2*d < (M:ℝ))
    (hl : 1 ≤ 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p|)
    (hh : 10*(C:ℝ)^2*M*|(d:ℝ)*K^2-p| < 2) : False := by
  let W := 10*(C:ℝ)^2
  have hW : 10 ≤ W := by
    unfold W
    have hC : (1:ℝ) ≤ C := by exact_mod_cast hc
    nlinarith
  have h₁ : ∀ k : ℕ, M ≤ k → Bad (K^2) k →
      0 ≤ W*(d*R (K^2) k) ∧ W*(d*R (K^2) k) < 0.105 := by
    intro k h h'
    obtain ⟨ha,hb⟩ := bad_residual hk hm h'
    have hk' : W*d < k := ht.trans_le (by exact_mod_cast h)
    rw [← mul_assoc]
    exact ⟨mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ha.le,
      (mul_lt_mul_of_pos_right hk' ha).trans hb⟩
  have h₂ : W * |(d:ℝ)*(R (K^2) u - R (K^2) v)| < 0.105 := by
    rw [← abs_of_pos (show 0 < W by linarith), ← abs_mul,abs_lt]
    constructor <;> linarith only [h₁ u hu' hu,h₁ v (by omega) hv]
  have h₃ : (M:ℝ) ≤ (v:ℝ)-u := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show M+u ≤ v by omega)
  have h₄ : (v:ℝ)-u ≤ 2*C^2*M := (sub_le_self _ (Nat.cast_nonneg _)).trans
    (by exact_mod_cast hv'')
  have h₅ : 1 ≤ W * |((v:ℝ)-u)*(d*K^2-p)| ∧ |((v:ℝ)-u)*(d*K^2-p)| < 0.5 := by
    rw [abs_mul,abs_of_nonneg ((Nat.cast_nonneg _).trans h₃)]
    constructor
    · rw [← mul_assoc]
      exact le_trans hl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₃ (by positivity)) (abs_nonneg _))
    · linarith only [hh,mul_le_mul_of_nonneg_right h₄ (abs_nonneg ((d:ℝ)*K^2-p))]
  have h₆ : |(d:ℝ)*(R (K^2) u - R (K^2) v)| < 0.2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_right hW
      (abs_nonneg ((d:ℝ)*(R (K^2) u - R (K^2) v)))]
  rw [integer_separation h₆ h₅.2] at h₂
  linarith only [h₂,h₅.1]

lemma no_small_approx {N C d : ℕ} {p : ℤ} (hc : 1 ≤ C)
    (h : Dense (K^2) N C) (hd : 0 < d)
    (h₁ : 10*(C:ℝ)^2*(N+1:ℝ)*|(d:ℝ)*K^2-p| < 1)
    (h₂ : 100*(C:ℝ)^4*d*|(d:ℝ)*K^2-p| < 1) : False := by
  have he := abs_pos.mpr (sub_ne_zero.mpr
    (((dense_irrational hk hm h).natCast_mul hd.ne').ne_int p))
  obtain ⟨M,hM,ht,hl,hh⟩ := choose_scale hc he h₁ h₂
  obtain ⟨u,hu,hu',bu⟩ := h M hM
  have hv : M ≤ C*M := Nat.le_mul_of_pos_left M hc
  obtain ⟨v,hv',hv'',bv⟩ := h (2*(C*M)) (by omega)
  rw [show C*(2*(C*M)) = 2*C^2*M by ring] at hv''
  exact scale_forbidden hk hm hc bu bv hu (by omega) hv'' ht hl hh

def BadlyApproximable (s : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → ∀ p : ℤ, c ≤ (d:ℝ)*|(d:ℝ)*s-p|

theorem bounded_type {N C : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C) :
    BadlyApproximable (K^2) := by
  have hC : (1:ℝ) ≤ C := by exact_mod_cast hc
  let W := 100*(C:ℝ)^4*(N+1:ℝ)
  have hp : 0 < W := by unfold W; positivity
  refine ⟨1/W,by positivity,?_⟩
  intro d hd p
  rw [div_le_iff₀ hp]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  by_contra! he
  apply no_small_approx hk hm (p := p) hc h hd
  · have hC' : 10*(C:ℝ)^2 ≤ 100*(C:ℝ)^4 := by
      have hl := pow_le_pow_right₀ hC (by decide : 2 ≤ 4)
      linarith [sq_nonneg (C:ℝ)]
    have hL : 10*(C:ℝ)^2*((N:ℝ)+1) ≤ (d:ℝ)*W := by
      refine le_trans (mul_le_mul_of_nonneg_right hC' (by positivity)) ?_
      exact le_mul_of_one_le_left hp.le hd'
    linarith only [he,mul_le_mul_of_nonneg_right hL (abs_nonneg ((d:ℝ)*K^2-p))]
  · have hL : 100*(C:ℝ)^4 ≤ W := by
      unfold W
      exact le_mul_of_one_le_right (by positivity) (by simp)
    linarith only [he,mul_le_mul_of_nonneg_right hL
      (show 0 ≤ (d:ℝ)*|(d:ℝ)*K^2-p| by positivity)]

theorem multiplicative_gap {N C i j : ℕ} (hc : 1 ≤ C) (h : Dense (K^2) N C)
    (hi : Bad (K^2) i) (hj : Bad (K^2) j) (hij : i < j)
    (hi' : 2*C^2*(N+1) ≤ i) : 9*i < 100*C^4*(j-i) := by
  let d := j-i
  let p := A j-A i
  have hd : 0 < d := by unfold d; omega
  have he : (d:ℝ)*K^2-p = R (K^2) i - R (K^2) j := by
    unfold R d p
    rw [Nat.cast_sub hij.le]
    push_cast
    ring
  have he' : (i:ℝ)*|(d:ℝ)*K^2-p| < 0.105 := by
    rw [he,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i),← abs_mul,abs_lt]
    obtain ⟨ha,hb⟩ := bad_residual hk hm hi
    obtain ⟨hu,hv⟩ := bad_residual hk hm hj
    have hl : (i:ℝ) < j := by exact_mod_cast hij
    constructor <;> linarith only [hb,hv,mul_lt_mul_of_pos_right hl hu,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hu.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) i) ha.le]
  by_contra! hh
  apply no_small_approx hk hm (p := p) hc h hd
  · have h₁ : 2*(C:ℝ)^2*(N+1:ℝ) ≤ i := by exact_mod_cast hi'
    linarith only [he',mul_le_mul_of_nonneg_right h₁ (abs_nonneg ((d:ℝ)*K^2-p))]
  · have h₂ : 100*(C:ℝ)^4*d ≤ 9*i := by exact_mod_cast hh
    linarith only [he',mul_le_mul_of_nonneg_right h₂ (abs_nonneg ((d:ℝ)*K^2-p))]

theorem gap_alternative (C : ℕ) (hc : 1 ≤ C) :
    (∀ N : ℕ, ∃ M : ℕ, N ≤ M ∧ 1 ≤ M ∧
      ∀ n : ℕ, M ≤ n → n ≤ C*M → Local.Pass n (guess (K^2) n)) ∨
    (BadlyApproximable (K^2) ∧ ∃ L : ℕ, ∀ i j : ℕ, L ≤ i → i < j →
      Bad (K^2) i → Bad (K^2) j → 9*i < 100*C^4*(j-i)) := by
  by_cases h : ∃ N, Dense (K^2) N C
  · obtain ⟨N,h⟩ := h
    exact .inr ⟨bounded_type hk hm hc h, _, fun _ _ hi hij bi bj =>
      multiplicative_gap hk hm hc h bi bj hij hi⟩
  · left
    intro N
    have hn : ¬ Dense (K^2) (N+1) C := fun hh => h ⟨_,hh⟩
    unfold Dense Bad at hn
    push Not at hn
    obtain ⟨M,hM,ht⟩ := hn
    exact ⟨M,by omega,by omega,fun n hu hv => ht n hu hv (by omega)⟩
end
end HeightSwitch.Gaps

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real
namespace HeightSwitch.Envelope
open Threshold
noncomputable section

def guard (h : ℕ) : Prop :=
  let n := firstRow h - 1
  10500000+(n+3)*(n*267996987+359343000) < (n+3)*(h+2)^2*100000000

instance (h : ℕ) : Decidable (guard h) := by unfold guard; infer_instance

lemma small_check : ∀ h ∈ Icc 1 100, guard h := by decide +kernel

lemma slope_bounds :
    0 < cutoff (-2) ∧ cutoff (-2) < cutoff 3 ∧ cutoff 3 < 0.105 ∧
      cutoff 3 = cutoff 2 + 1/10^160 ∧ cutoff 3 - cutoff (-2) = 5/10^160 := by
  norm_num [cutoff,Threshold.digits]

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma small_residual {h n : ℕ} (hh : 1 ≤ h) (hu : h ≤ 100)
    (hn : n = previous (K^2) h) : 0.105 < ((n:ℝ)+3)*residual (K^2) n h := by
  have hw := small_check h (mem_Icc.mpr ⟨hh,hu⟩)
  have hb := (checked_row hk hm hh (verified_prefix h hh hu)).1
  rw [previous,hb] at hn
  have ht : (10500000:ℝ)+(n+3)*(n*267996987+359343000) <
      (n+3)*(h+2:ℝ)^2*100000000 := by
    rw [hn]
    exact_mod_cast (show 10500000+(firstRow h-1+3)*((firstRow h-1)*267996987+359343000) <
      (firstRow h-1+3)*(h+2)^2*100000000 from hw)
  have hs := (precise_scale hk hm).2
  have hq := (precise_shift hk hm).2
  unfold sHi at hs
  unfold qHi at hq
  unfold residual
  have h1 := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n)
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add h1 hq) (by positivity : 0 ≤ (n:ℝ)+3)]

lemma previous_grid {n h : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) :
    grid (K^2) h ≤ ((n:ℝ)+3)*residual (K^2) n h ∧
    (n:ℝ)*residual (K^2) n h ≤ grid (K^2) h := by
  obtain ⟨_,hp,_,hr,hl,_⟩ := grid_facts hk hm h hh
  rw [← hn] at hr hl
  have hR : 0 < residual (K^2) n h := by rw [hr]; positivity
  have hx : K^2*n ≤ ((h:ℝ)+2)^2 := by
    unfold residual at hR
    linarith only [hR,(shift_range hk hm).1]
  constructor
  · unfold scaled width at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) hR.le)
  · rw [hr,← mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hx hp.le

lemma lower_aux {n h : ℕ} (hh : 1 ≤ h)
    (hl : n = previous (K^2) h)
    (hw : h < n → dyckHeightCount n (h+1) ≤ dyckHeightCount n h) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n h := by
  by_cases hu : h ≤ 100
  · exact (slope_bounds.2.1.trans slope_bounds.2.2.1).trans (small_residual hk hm hh hu hl)
  have hp := (previous_grid hk hm (by omega : 2 ≤ h) hl).1
  refine lt_of_lt_of_le ?_ hp
  rcases lt_or_ge (18*10^99) (h+2) with h₁|h₁
  · apply (sharp_late hk hm h₁ tight_cert).1
    rw [late_iff hk hm (by omega : 100 < h),← hl]
    apply hw
    rw [hl]
    exact (before_boundary hk hm (by omega : 100 < h)).1
  · exact (slope_bounds.2.1.trans (slope_bounds.2.2.1.trans (by norm_num : (0.105:ℝ)<0.18))).trans_le
      (Lattice.grid_prefix hk hm h (by omega) (h₁.trans_lt Lattice.covered))

lemma lower_residual {n : ℕ} (hn : 1 ≤ n) :
    cutoff (-2) < ((n:ℝ)+3)*residual (K^2) n (modalHeight n) := by
  have hp := sq_pos_of_pos hk
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hl : n < boundary (K^2) (shiftQ (K^2)) (modalHeight n) := by
    rw [← not_le,floor_boundary hp _ _ (by positivity)]
    exact (all_rows hk hm n hn).1.not_gt
  obtain ⟨ha,_,hmax⟩ := mode_spec n hn
  by_cases hb : n+1 = boundary (K^2) (shiftQ (K^2)) (modalHeight n)
  · exact lower_aux hk hm ha (by unfold previous; omega)
      (fun hm' => hmax _ (by omega) hm')
  have hR : K^2 < residual (K^2) n (modalHeight n) := by
    have ht : ¬ boundary (K^2) (shiftQ (K^2)) (modalHeight n) ≤ n+1 := by omega
    rw [boundary_le hp,Nat.cast_succ] at ht
    unfold residual
    linarith
  have hq := (scale_bounds hk hm).1
  have ht := mul_pos (show 0 < (n:ℝ)+2 by positivity) (hp.trans hR)
  linarith only [ht,hq,hR,slope_bounds.2.1,slope_bounds.2.2.1]

lemma upper_residual {n : ℕ} (hn : 1 ≤ n) :
    ((n:ℝ)+3)*Gaps.R (K^2) n ≤ cutoff 3 := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have hf := (mode_spec n hn).1
    have hp : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    have hs := sq_pos_of_pos hk
    have hb : boundary (K^2) (shiftQ (K^2)) (modalHeight n-1) ≤ n := by
      rw [floor_boundary hs _ _ (by positivity)]
      change ((modalHeight n-1:ℕ):ℤ) < guess (K^2) n
      omega
    rw [boundary_le hs,Nat.cast_sub hf,Nat.cast_one] at hb
    have hr : Gaps.R (K^2) n ≤ 0 := by
      unfold Gaps.R Gaps.A
      push_cast
      linarith only [hb]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr).trans
      (slope_bounds.1.trans slope_bounds.2.1).le
  have hu : 10^200 < n := lt_of_not_ge fun hl => he (Lattice.certified_200 hk hm n hn hl).2
  have hu' : (10:ℝ)^200 < n := by exact_mod_cast hu
  obtain ⟨hr,ht⟩ := Gaps.bad_sharp hk hm ⟨hn,mt (Local.pass_iff hn _).mp he⟩
  have h3 : 3*Gaps.R (K^2) n < 1/10^160 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 10^160)]
    have hn' : (3:ℝ)*10^160 < n := lt_trans (by norm_num) hu'
    linarith only [mul_lt_mul_of_pos_right hn' hr,ht,edge_bounds.2.2.2]
  rw [slope_bounds.2.2.2.1]
  linarith only [ht,h3]

def refined (s c : ℝ) (n : ℕ) : ℤ :=
  ⌊√(s*n + shiftQ s + c/((n:ℝ)+3)) - 1⌋

theorem bracket {n : ℕ} (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n ≤ (modalHeight n:ℤ) ∧
    (modalHeight n:ℤ) ≤ refined (K^2) (cutoff 3) n := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have h3 := slope_bounds.1.trans slope_bounds.2.1
  constructor
  · rw [refined,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    rw [sub_lt_iff_lt_add,sqrt_lt' (by positivity)]
    have he := lower_residual hk hm hn
    unfold residual at he
    have ht := (div_lt_iff₀' (by positivity : 0 < (n:ℝ)+3)).mpr he
    linarith only [ht]
  · rw [refined,Int.le_floor]
    push_cast
    rw [le_sub_iff_add_le,le_sqrt (by positivity) (by positivity)]
    have he := upper_residual hk hm hn
    have ht := (le_div_iff₀' (by positivity : 0 < (n:ℝ)+3)).mpr he
    unfold Gaps.R Gaps.A at ht
    push_cast at ht
    linarith only [ht]

theorem exact_prediction :
    H3 ↔ ∀ n : ℕ, 1 ≤ n → (modalHeight n:ℤ) = guess (K^2) n := by
  rw [Local.h3_iff_law]
  constructor
  · rintro ⟨J,q,r,hj,hj',hf⟩
    have e := scale_unique.unique (y₁ := J) (y₂ := K) ⟨hj,hj'⟩ ⟨hk,hm⟩
    subst J
    exact fun n hn => forced_prediction hk hm hf n hn
  · intro ht
    refine ⟨K,shiftQ (K^2),-1,hk,hm,?_⟩
    have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    intro n hn
    exact ⟨by positivity,by rw [← sub_eq_add_neg]; exact ht n hn⟩

omit hk hm in
lemma prediction_mono {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    guess (K^2) n ≤ refined (K^2) c n := by
  unfold guess refined
  apply Int.floor_mono
  refine sub_le_sub (sqrt_le_sqrt ?_) le_rfl
  exact le_add_of_nonneg_right (by positivity)

theorem necessary (ht : H3) (n : ℕ) (hn : 1 ≤ n) :
    refined (K^2) (cutoff (-2)) n = guess (K^2) n := by
  exact le_antisymm ((bracket hk hm hn).1.trans_eq ((exact_prediction hk hm).mp ht n hn))
    (prediction_mono slope_bounds.1.le n)

theorem sufficient (ht : ∀ n : ℕ, 1 ≤ n → refined (K^2) (cutoff 3) n = guess (K^2) n) : H3 := by
  apply (exact_prediction hk hm).mpr
  intro n hn
  exact le_antisymm ((bracket hk hm hn).2.trans_eq (ht n hn)) (all_rows hk hm n hn).1

omit hk hm in
theorem uniform_envelope :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧
      0 < q ∧ 0.10471295192345 < c ∧ c < 0.10471295192346 ∧
      ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+c/((n:ℝ)+3))-1⌋ ≤ (m:ℤ) ∧
        (m:ℤ) ≤ ⌊√(K^2*n+q+(c+5/10^160)/((n:ℝ)+3))-1⌋ ∧
        Local.Left n m ∧ Local.Right n m := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine ⟨K,_,cutoff (-2),hk,hm,hs,edge_bounds.2.2.1,?_,?_⟩
  · linarith only [edge_bounds.2.2.2,width_cutoff]
  intro n hn
  obtain ⟨m,hl,hu,hv,ha,hb⟩ := (Local.pass_iff hn _).mpr (Eq.refl (modalHeight n:ℤ))
  obtain ⟨h₁,h₂⟩ := bracket hk hm hn
  have he : cutoff (-2)+5/10^160 = cutoff 3 := by linarith only [slope_bounds.2.2.2.2]
  rw [he]
  exact ⟨m,hl,hu,h₁.trans_eq hv.symm,hv.trans_le h₂,ha,hb⟩
end
end HeightSwitch.Envelope

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Bounds

def S : ℤ := (10^216)^39
lemma S_pos : (0:ℝ) < S := by unfold S; positivity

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

end Bounds
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds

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

def squareIter (b : Box) : ℕ → Box
  | 0 => b
  | j+1 => let c := squareIter b j; c*c

lemma iter_ok {b : Box} {v : ℝ} (hv : Fits b (exp v)) (j : ℕ) :
    Fits (squareIter b j) (exp (2^j*v)) := by
  induction j with
  | zero => simpa [squareIter] using hv
  | succ j ih =>
    rw [squareIter,show (2:ℝ)^(j+1)*v = 2^j*v+2^j*v by ring,exp_add]
    exact ih.mul ih

def binary (b : Box) (n : ℕ) : ℕ → Box
  | 0 => whole 1
  | j+1 =>
    if n = 0 then whole 1 else
    let c := binary b (n/2) j
    if n%2 = 0 then c*c else c*c*b

lemma binary_ok {x : Box} {v : ℝ} (h : Fits x v) (n j : ℕ) (hj : n ≤ j) :
    Fits (binary x n j) (v^n) := by
  induction j generalizing n with
  | zero => simpa [binary,show n = 0 by omega] using Fits.whole 1
  | succ j ih =>
    rw [binary]
    by_cases hn : n = 0
    · simpa [hn] using Fits.whole 1
    have ht := ih (n/2) (by omega)
    rw [if_neg hn]
    dsimp only
    split
    · convert! ht.mul ht using 1
      rw [← pow_add,show n/2+n/2=n by omega]
    · convert! (ht.mul ht).mul h using 1
      rw [← pow_add,← pow_succ,show n/2+n/2+1=n by omega]

def rapid (b : Box) (n : ℕ) := binary b n n

def evBox (b : Box) := squareIter ((seriesBox (shrink (-b) (2^224)) 136).1 + ⟨-1,1⟩) 224

set_option maxRecDepth 60000 in
lemma series_accuracy {v : ℝ} (hv : |v| ≤ 1/10^64) :
    Fits ⟨-1,1⟩ (exp v - ∑ k ∈ range 136, v^k/k.factorial) := by
  have he := Real.exp_bound (hv.trans (by norm_num : (1:ℝ)/10^64 ≤ 1)) (by decide : 0 < 136)
  have h : 137*S ≤ ((10:ℤ)^64)^136*(Nat.factorial 136*136) := by decide +kernel
  have hh : (137:ℝ)*S ≤ ((10:ℝ)^64)^136*(Nat.factorial 136*136) := by exact_mod_cast h
  have hi : |exp v - ∑ k ∈ range 136, v^k/k.factorial| * S ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right he S_pos.le) ?_
    have h1 := pow_le_pow_left₀ (abs_nonneg v) hv 136
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1 (by positivity)) S_pos.le) ?_
    rw [div_pow,one_pow]
    push_cast
    field_simp
    rw [← pow_mul,← mul_assoc] at hh
    exact hh
  rw [← abs_of_pos S_pos,← abs_mul,abs_le] at hi
  simpa [Fits] using hi

lemma ev_ok {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) :
    Fits (evBox b) (exp (-s)) := by
  have hv : |-s/2^224| ≤ 1/10^64 := by rw [abs_le]; constructor <;> linarith
  have ht := (series_ok (hb.neg.div (2^224) (by decide)) 136).1
  rw [Nat.cast_pow,Nat.cast_ofNat] at ht
  have hu := ht.add (series_accuracy hv)
  rw [add_sub_cancel] at hu
  have he := iter_ok hu 224
  rwa [show (2:ℝ)^224*(-s/2^224) = -s by field_simp] at he
def a0 : ℕ := 267996985952866131896848206893463456207952141602069820630886526523683454183604102932938307038098291507793230509855017182548707476166275493484455445398667318298351184715182497565259244902469913040950729583200901810351534947922733188222403017447050386035744207759836375516307935748436293421695626696941661800393617885314624002845031237597748578067511120575215576070143778784583927977955050506503929308587129582625671699118797419334624271996897021934513268612721468735269424163585593480099790188222638997430951989675333582527730459520536979413051411596492089366925058443477663355036508429570019774034561940509456634240781907341454443608668903899830753375832369080025714494102576800285504145852058677142265129963677429145718455147301357630833321856036507789314935304775263200334102311314860400792268751896181345831836428691093361353856683800824772896968557763963202529084911707672384252316595940724246246532773454833252686431850427305406742505513806162304961254549269723426696755416931043307847020607016527172395186015757731789157902272182375428771168499823650002909228363058286689154052280100629602993006293145004910832615311536392482047460017603358808214633248727301360163220363630638345346567004421316131326956045695106738214698157506948439027343284037276353991032248456355555319704296531496049049139378398417599574352525329209562089290824604106819864710403794213615640798835043042523738560294596095345573020764066218860977288534461853969920505211715673845482444292001611559062258416498109452300797931739621162730525395520677780391274208019156745010442598524754566014863647280758895015743671157889401041879517282151863301001560384577552611606703446046244684922980645582659037763224196175380242307814763336874257743098244647766842406806867552827736088161768410094005331896060253651339734829407262654033452213273443426454134334670721634304746093824782722957945693743261794593964598438715235835808796868639386263485617030978061063920400448304125960164141628745245419597425441957332304393591141977325364425210348182441645729460076031372250807966683194093594142635238445613581870333871798317339968587323759526319761613267449803044440609880770058700902400449054005343162113097605830371453837960625872439136752014528274237606709146154965373548011913106129968401406548626211184434431171621424921323661734462538207137389703107948381446673221495898259527227070138028074615929483796728920957313998866071390612138784498697316942965831495826959518071435290392990168940757502858033583582532010308236770698109080475281056565505801826243651787331709145237224946049129902185258789262456892755316292630842019548125676167063914573784967991759527024321586340024096682837055263510339535360237552155765521651228926913392154708720441668220641150781908907478808946224457785160302185760173395813441571944662465448375015709773789070612482455522670172240445648300798768657671009101288638678742420267134185481380608575612267469195520636485405697633453205306789902858390893258336618609275761537244727528602045708351520271427581562157330538042685846827234204419029997901898737783121189609886879771564848339791170343628446466957281118161791387066008484073840823222128487447781327407783496488001427487489427086368100131776089395558833841463333551358093186108106609843821812700676436167286132685627586617684957233533051574599352312154335166150339359458214300096730485070261722598615355643748513453905395704142507235552578391945086192861599395629807754699926191993003045094411589291323891214855368698255221573367484134752741559083587730248552193815312826978899672365235404643081660887277489376925255825194508474204893414652711173842015424086420804114020451898406684490651472042642828431300786303086113904395765153859812621349943553324057110394596464681907637796249377711030547242027382798310464909218364080426678944213639802332952861638005560873929797571491481043775936453569412518635871833856281571420067095991580149247525642663751878339027986211841378281822739699143423322673580753042780419222142097588091084097551058485181834877525899960524778736740504818320198233017651952517986659596111692911316899628438140403728026879798972696086661522104867838997397485492698847514267524681484671800001564357039105459378183230140078850599643589316518468147202276093305441730591804120381825235089657660229947473361427804773412157026419547804718735888775953896782051241635928141065223091686673159872409448422575385426433792382329850958125613117308277926510503816330068303834145452435397511700743303786677937748747230629370536055601307414777977558280452395298224150614010293620814999922320495638139854651339223328976795531089380046791260298595443765175442315956211291525094528677224504686533225495887862455517862940383540490467821354928959921553567947702973266712288543313025450677938778384078536132590932433364389576894703527135839899589403707442183709412357604520666524028370717482033158000481027344299327711609984974704484762984174217747392661032846403685390430230642942753618581093398845173431286416938129094618120928278492284192749542359647196104785469962947550250227743920403702692336701709364030595272227264664901070200070125536959708118829401730595710254756948479556846467899952893142941211966828588039635643192781941494108313914543452302197679101180081243734762110971309004864641285374454945463762350909540705785725087646164803322686254256150946184493288098099305751944677693306156801127978732380257313355821079836227802177511345770476651587157526954018706253974287155208158258585263653201865374466414992488296700265256238804124824491132355128459974448314184303658875630022952248904701223085666355136841185452074166748125753436480409976825040901299384236199718126528713692371434414748822100568213760477619252218176986235893958911599394993978981165000014830664936627246968741815334395933853964870353166007076103985706707613374277115501670344019662374137886791401897293074621177173575135758499751646193812329894879004491663118442086973732869877966189916108676985100328803646601049496111100400095379914115776799765198846633098979312154590580763932806710222383406866248794688891450543344165884342661808197624849941899999625094284473830090805976735395844842972843931043654991875353037790661865001484203784683128346168913753814025168269121830979746214263293154894420311132392194180888382257104795564403067332268862483814915840607517534311268001536316167147441491068203175013366947295781107626449852284548324313259186013321525408542101538068287519760124757671775011730677205741965215906347732278986992575505478913787382825878231507755655914418600160868677991398298850248668915214627636111771962629100341660104493752067943578226286124795936035509885523568224679339802138027288183018994326877964010157798917363457043322492213625602027815294246203728492735797259351163782961908901452970986903083930906260558786125480541701213488953768829184862221828605431842125490057312685597311765025037012047115064879117920454196966302724981002652026688203130817896603174735397787272852861745587772387809353319332392104616021006977711625533981584633083008989510478065507167754524549319105505133552356420266334753426119865425226388235460899889164083883455799846655035644576640140796404025024657790167515677931163797355318248439440818125405957509875673655842613879511953802242847950906505200415030088370928518986185160298326706535409993576184837000690421226422697101896596899033091180845761719849566409151042146852084603715830024222865678174974241671505799086845478051698052438610437497895153024775209122598338805727151167399752460090375385374456109890702733426189962480768735136174308565358848748503153396031945131389289498196452458908022889321917185045069799364428772348836665643909481769941895994992921757695880160259040864530396643971785042511300525912894134297431573279716622135718843576123414408385808992553909681327060532412864926294221079419019758212930468284220110531953598895861139644018267424404581976241252277760662145706642520063047381090968316842721750506222690679955603802025021303594263039954949625813657889680571572425854943583007042643832294411538452814519765458623950369375369197133254571654507635056466995340920492045848779098518316274086656132789706426596876387389113708660833740564385177681722573711782491260394835307146069957476713154011642438600414336721714482888642880755538115589194030440705943332683440113241449976053961988917393526292569296500787107455277879022
def b0 : ℕ := 35934147640689834124489890504675840357748729485387611967898599838661336531813703504629509415059089431063203943830214930180350670090031076459922946664606555136042278676811368479793547385087902805633941832777705347959886266327089588261927560940277154170432567407069966516483595306508484330429728323954376538904948805085652624247545364551140793442893655488354096502095620087835497172323016561607745895838676484560025014708471331351990867110603627149522681177431267981163629549782841374653988938440440106612511378306874246245646836508464889363878769252167318537727900814725083839607960432225310837264867256834399618297452861973583211772657477284393892879743367805885355418286779805440878165872415803028143149909625314135187756521262310706424434500868337171699777942081549315544542532436753396712812583327690215857408062338474766722231073316956175576800187176702350281595188627189824149523518336087833068306809324051674578684620926646209603384068500045805831524255449665065189073369882223427146648063851522854324458621326137038301459688639261090428130751299239358856722308915001315511760422877884357242878804782360607710135381315316332667732506173601603344631513503190726262991468780331393133605908223119214056064224641571785536232530606421539861611272428274891636147889283218850679885575405866082632260223350913655808840899366284739952795749778237394905932898257762835224352830288642608912082033985633676048242835058246837326723281606730093051417341991513186902163132964257833608854897430014725848470214266581391252973834043879660356269836843574757502919519239832719551234711903313762293740223136331150371216686176510648224938700625470547979021378316375747730909544122508478302759657608380902109176092851166680537470469104696229371083961418872499073032362887935508594595872647168877918932613255429915017704587994760497861693876407863562775335581770479379652227532623645331386652824030266987250378505720803235141575185705269523817304767207178342297288827580620937531005999587197765821449527476452432743182670111288855895114782486278810885115663148308113395406192181837789378349875837083242045543487238646060282126732003936443903642411723757826420221303550911796823691024527753551854146426788441633032540487672699815614746159527128391331917454008887095259904849740423043660251315640601109911920075411921320116733070458279269366236227348241817398263388620461655246371148791631312602842192139324211577840551972830849177513279623263678330259758182050273035463960789131413256762032341174361492560263144766107901316891162336869062645473540630104384044247347463085362622898405306817003571138846877316252693619163229328943278012818080134778686640178122874570133099256112406148716839102375339928830592014823141957497712159132416833028311675161451042796715159317600386674313199812600959316495985800820033611568156977636310432892450667435705266932827335922994113476683341361486534155363258470377010240334036058936407384860466347710904319062558072038156900230011873642414671798591345649928469669112534039761197057071878910087998979968506892580303900728017211521801577253480783653033075682406226072228193339249434109361736012629522871912685522965380526253385002805340718751987951385970540872756279685098566639377324735676149969188201995971368009468670876533154138076901720039305335612705629344343264391310779294935082647620983739921757679480620774311179378836141745103985961946176927510026965052918330445777240050333752084821172009156624500559204762786621305529819823613521095856566374984434384650641708259494722180500289398414214932301303342074445013027054665985307985677019948271986472570720053998497533232908501545101808810439444669912842477424658061700796555167760728648691199111558548510322715211002859543290427191916011808784294573078851373462766024332566033245505966940506802649596423791019563859567160340117524754010540957387621513137229382966370682430311588447377440480897908722513300218427259039512299210487034234841300531577075419551629640190339391646739073553463610613145064342940486314987316355836052607660337741081866391758688158169960705851187212665163990258659441838089616455831974130766182206264388302460061892072155376394684152615529941293855378937375609316504013176865831819014524735316628399025235184035793052980807971793966716142375444476444596783824014126136147350184903469104581240477029467577163889122238812035909040540880611631983122027343334850879210439633731376391858450786164084160420491653944265195447569944170937055418333154783193079832483883429418679718048850484670315101760295897654666543780888768843008614131891898305079136200793871142397916196182197216795147927734636694379915916559543623075324941873211487193817667207500094730217757125123534736619854167862811499144717980979290096474878897085973285370856155475813369621432749144444597012245233952261714288230657378984833116643779744914134274011152309848102392422263527502367568970353941071330855959471810922395141240203574751709874983935250747725071668629753600857674372544775995746467617065094192910876562696719034996038644175703495471654591142635389594575358601395332399976442263551961942689566701184771547540458174040865194867323526095729221816848778719795256135564836627853229415667592864580325513112753221685698378886672980696990407478607391156132477652545095494295056791891487602886071544357971508913317494119011639449558305459953946271585828862081087364190720020797115579248524911957394363778484624794303751612475206618102245957855786424055913674405969812984196099533848825044142744623126533737354374238572490851251719211514711786430307922285227975605890912129813097657110900274870950162626956523163810530558857371508853852765568792154657815050381271045198431873758022130814688101634672572692467782811954956673604687384820664318951991173300348207103311647463083475426171145858534101357508026783562554028036243219957685516206401653107284334647217991802376049422635423362073433753536454963425422077602357625637943069722552371918139080487716441880882885882023478043991387613025951008712247137786224631458305147144424198560337441544252769948669938004439291953238244768589442021536238243251945270960914823272727740777525576400193448281972324456973179282283485506682128991873771262855117071911275930189273707586848126226448059563113995568892554286121349034948102759044353904323498900964031403979472918741220073729062006421559902370055139353763439326702217385636108966479327701434345583166257465187375065048472056547591952752680667319909651982714561600226885723185343215651192875913516087252928351221307631510296089441136497713623924442887547733152810916223534154212280082705911596438533185870899099015522173337471867588218678404452505314709613694061853960632251563734205142940560855719916532048859190291636787722315579056312982445239400954031743513028373475097441519375331363762802558796843992493605211426432753473183251054160650174044970106326421792212882437082396125378268827201716178354001393272526393797011607838108959195654137784962062434153002945456981066843964736161118180260240468299384562874791310569672202311391241285643964529705723654414237117739517999061991500798981637553763100059407060102801553404664211630720843923763748255805998220875314963298067209954934196549464718102954474730883745447795977261005864405615812444007903342985900061723791529433543035702083864952463596657258042342325638664039210726200734588004860293687029314582291961615911215484984641297208695157361790507451377043190747464883315040632320995565166794931425274753330458498822570760090323043578623090654548097882728753596247466322501474493944818512718646606727018697853921645947623641134769188426237400279621588392639975995347656425302550805136432385304276110766235321568594091293070751547888053298879389151420022742571755109552195176336227620538446207068039944800996506941378460457098494745203922542114225738921898200332805389228176331469595029374004192405726036767205279764124429709665297313204491627199423626271597719850819237208828907535065412246341962396577494826232716141254800768198981261939697396807326317495394256852867372547664121141264574709639725241388043422690546834626881783535737293981959007625113944077784709961339029486107962145986612754440401404500137892818263707011214184550864659599413230560084995295212275681839443102505687265732324660014020204715196591721285686609668225901076265991557282125869777834474185694275557798316983135639009820095060
def baseB (x : Box) (a : ℕ) :=
  let z := powers (whole a) 2 * x
  powers (whole a) 2 * (whole 4*powers z 2-whole 12*z+whole 3) *
    rapid (evBox x) (a^2)

def testB (x y : Box) (a : ℕ) :=
  let A := powers (whole a)
  let u := shrink (whole 5*x) 2 - y
  (shrink (whole 7) 2*A 2 +
    (-whole 15*u+x+shrink (whole 5) 2)*A 4 +
    (whole 20*x*u-(shrink (whole 19*powers x 2) 2+whole 15*x))*A 6 +
    (-whole 4*powers x 2*u-(shrink (whole 2*powers x 3) 3-whole 10*powers x 2))*A 8 +
    shrink (whole 2*powers x 4-whole 4*powers x 3) 3*A 10) *
    rapid (evBox x) (a^2)

lemma ev_power {b : Box} {s : ℝ} (hb : Fits b s) (hs : 2 ≤ s) (hs' : s ≤ 3) (a : ℕ) :
    Fits (rapid (evBox b) (a^2)) (exp (-((a:ℝ)^2*s))) := by
  have he := binary_ok (ev_ok hb hs hs') (a^2) (a^2) le_rfl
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

def leftS : Box := ⟨(a0-1:ℤ)*10^100,(a0-1:ℤ)*10^100⟩
def rightS : Box := ⟨(a0+2:ℤ)*10^100,(a0+2:ℤ)*10^100⟩
def betweenS : Box := ⟨leftS.lo,rightS.hi⟩
def leftQ : Box := ⟨(b0-1:ℤ)*10^110,(b0-1:ℤ)*10^110⟩
def rightQ : Box := ⟨(b0+2:ℤ)*10^110,(b0+2:ℤ)*10^110⟩

end Lattice
end
end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds
set_option maxRecDepth 200000 in
set_option maxHeartbeats 25000000 in
lemma sign_cert :
    (firstBoxes (baseB leftS) 86).hi < -(10^15) ∧
    10^15 < (firstBoxes (baseB rightS) 86).lo ∧
    10^15 < (firstBoxes (testB betweenS leftQ) 86).lo ∧
    (firstBoxes (testB betweenS rightQ) 86).hi < -(10^15) := by decide +kernel

set_option exponentiation.threshold 3000 in
lemma far_terms {s : ℝ} (hs : 8/3 ≤ s) (j : ℕ) :
    1000*(((j:ℝ)+87)^10*exp (-(((j:ℝ)+87)^2*s))) ≤ (1/(S:ℝ))*(1/2)^j := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_add, pow_zero, mul_one, le_div_iff₀ S_pos]
    have he := pow_le_pow_left₀ (by norm_num) exp_eight 2523
    rw [← exp_nat_mul] at he
    norm_num at he
    have ht : 1000*87^10*(S:ℝ) ≤ exp (87^2*s) := by
      refine le_trans ?_ (le_trans he (exp_le_exp.mpr (by linarith)))
      exact_mod_cast (show 1000*87^10*S ≤ 2900^2523 by decide +kernel)
    rw [exp_neg]
    have hp := exp_pos (87^2*s)
    field_simp
    linarith only [ht]
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℝ)+1+87 = j+87+1 by ring, pow_succ (1/2:ℝ), ← mul_assoc (1/(S:ℝ))]
    let a := (j:ℝ)+87
    have ha : 87 ≤ a := by simp [a]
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
    (hb : ∀ a : ℝ, 87 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*s))))
    (hg : ∀ a : ℕ, Fits (g a) (f a)) :
    Fits (firstBoxes g 86 + ⟨-2,2⟩) v := by
  have ht : HasSum (fun j : ℕ => f ((j:ℝ)+87)) (v-∑ j ∈ range 86, f ((j:ℝ)+1)) := by
    have he : HasSum (fun j : ℕ => f (((j+86 : ℕ):ℝ)+1)) (v-∑ j ∈ range 86, f ((j:ℝ)+1)) := by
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
  have hx (j : ℕ) : |f ((j:ℝ)+87)| ≤ 1/(S:ℝ)*(1/2)^j :=
    (hb _ (by simp)).trans (far_terms hs j)
  have hl := hasSum_le (fun j => (abs_le.mp (hx j)).1) hgeo.neg ht
  have hr := hasSum_le (fun j => (abs_le.mp (hx j)).2) ht hgeo
  have hh : Fits ⟨-2,2⟩ (v-∑ j ∈ range 86, f ((j:ℝ)+1)) := by
    norm_num [Fits]
    constructor
    · rw [← div_le_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hl ⊢
      linarith only [hl]
    · rw [← le_div_iff₀ S_pos]
      norm_num [div_eq_mul_inv] at hr ⊢
      linarith only [hr]
  simpa only [add_sub_cancel] using (first_ok hg 86).add hh

lemma base_eval {x : Box} {s : ℝ} (hx : Fits x s) (hs : 8/3 ≤ s) (hs' : s ≤ 11/4) :
    Fits (firstBoxes (baseB x) 86 + ⟨-2,2⟩) (-deriv heightDensity (√s)) := by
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
    Fits (firstBoxes (testB x y) 86 + ⟨-2,2⟩) ((-curvature s)*(shiftQ s-q)) := by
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
end
end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds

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
def guessRoot (n : ℕ) : ℕ → ℕ
  | 0 => let k := n.log2/2+1; (2^(k/64))^64 * 2^(k%64)
  | i+1 =>
    let x := guessRoot n i
    min x ((x+n/x)/2)

def Step.last (c : Step) := c.den-1

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*leftS.lo-M*S) 0 * (B:ℤ)

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*rightS.hi-M*S) 0 * (B:ℤ)

def bit (m mask k : ℕ) := ((mask >>> (k%m))%2 == 1)
def passes (k : ℕ) : Bool :=
  bit 64 144680414395695635 k &&
  bit 63 288872697407275667 k &&
  bit 65 20863489977805260307 k &&
  bit 11 571 k &&
  bit 17 107287 k &&
  bit 19 199411 k &&
  bit 23 340831 k &&
  bit 29 332473075 k &&
  bit 31 303908791 k

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  let r := guessRoot k 17
  !passes k || decide (k < A ∨ B < k ∨ r^2 < k ∧ k < (r+1)^2)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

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
    if c.last < A then scan c.next A j
    else if band A c.last c.num c.den c.inv then scan c.next (c.last+1) j
    else A

def after : ℕ → Step
  | 0 => initial
  | n+1 => (after n).next

def start : ℕ → ℕ
  | 0 => 103^2
  | n+1 => (after n).last+1


def limit := 18*(10^204)^10*10^7+1

lemma covered : 18*(10^249)^2*10 < limit := by decide +kernel
lemma deep : 18*(10^204)^10*10^7 < limit := by decide +kernel

lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true := by
  have hs := h ⟨L%m, Nat.mod_lt _ hm⟩
  unfold bit at hs ⊢
  rw [Nat.pow_mod L 2 m]
  exact hs

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
lemma square_ok (L : ℕ) : passes (L^2) = true := by
  unfold passes
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨bit_ok 64 144680414395695635 (by decide) (by decide +kernel) L,
    bit_ok 63 288872697407275667 (by decide) (by decide +kernel) L⟩,
    bit_ok 65 20863489977805260307 (by decide) (by decide +kernel) L⟩,
    bit_ok 11 571 (by decide) (by decide +kernel) L⟩,
    bit_ok 17 107287 (by decide) (by decide +kernel) L⟩,
    bit_ok 19 199411 (by decide) (by decide +kernel) L⟩,
    bit_ok 23 340831 (by decide) (by decide +kernel) L⟩,
    bit_ok 29 332473075 (by decide) (by decide +kernel) L⟩,
    bit_ok 31 303908791 (by decide) (by decide +kernel) L⟩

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
  unfold clearAt at he
  simp only [hval,square_ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at he
  rcases he with h|h|h
  · exact h.not_ge (hl)
  · exact h.not_ge hb
  · have hh : guessRoot (L^2) 17 < L := lt_of_not_ge (fun hle => h.1.not_ge (Nat.pow_le_pow_left hle 2))
    exact h.2.not_ge (Nat.pow_le_pow_left hh 2)

def Threat (s q : ℝ) (L : ℕ) : Prop :=
  ∃ n : ℕ, n ≤ L^2 ∧ 0 < (L:ℝ)^2-s*n-q ∧ 2*(L:ℝ)^2*((L:ℝ)^2-s*n-q) ≤ 1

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

lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N := by
  constructor
  · exact (mul_le_mul_of_nonpos_left hn (min_le_right a 0)).trans
      (mul_le_mul_of_nonneg_right ((min_le_left a 0).trans ha) hy)
  · exact (mul_le_mul_of_nonneg_right (hb.trans (le_max_left b 0)) hy).trans
      (mul_le_mul_of_nonneg_left hn (le_max_right b 0))

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hn.trans (hr)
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
        rcases le_or_gt (L^2) c.last with h|h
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

def Block (i j : ℕ) := start j ≤ scan (after i) (start i) (j-i)

instance (i j : ℕ) : Decidable (Block i j) := by unfold Block; infer_instance

def Safe (L i j : ℕ) : Prop := start i ≤ L^2 → L^2 < start j →
  ∀ s q : ℝ, Fits betweenS s → Fits ⟨leftQ.lo,rightQ.hi⟩ q → ¬ Threat s q L

lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j := by
  intro hl hr s q hs hq
  have hp : 0 < start i := by cases i <;> simp [start]
  exact scan_safe hs hq (after i) (start i) (j-i) L hp hl (hr.trans_le h)

lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k := by
  intro hl hr
  rcases lt_or_ge (L^2) (start j) with ht|ht
  · exact h hl ht
  · exact g ht hr

end Lattice
end
end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds

set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band0 : Block 0 300 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band300 : Block 300 600 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band600 : Block 600 900 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band900 : Block 900 1200 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band1200 : Block 1200 1500 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band1500 : Block 1500 1800 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band1800 : Block 1800 2100 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band2100 : Block 2100 2400 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band2400 : Block 2400 2700 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band2700 : Block 2700 3000 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band3000 : Block 3000 3300 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band3300 : Block 3300 3600 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band3600 : Block 3600 3900 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band3900 : Block 3900 4200 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band4200 : Block 4200 4500 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band4500 : Block 4500 4800 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band4800 : Block 4800 5100 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band5100 : Block 5100 5400 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band5400 : Block 5400 5700 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band5700 : Block 5700 6000 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band6000 : Block 6000 6300 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band6300 : Block 6300 6600 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band6600 : Block 6600 6900 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band6900 : Block 6900 7200 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band7200 : Block 7200 7500 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band7500 : Block 7500 7800 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma band7800 : Block 7800 8023 := by decide +kernel
set_option maxRecDepth 290000 in
set_option maxHeartbeats 25000000 in
lemma cover_end : (limit-1)^2 < start 8023 := by decide +kernel
end Lattice
end
end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < limit) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hk hm
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  have H : Safe (h+2) 0 8023 :=
    Safe.join (block_safe band0 (h+2)) (Safe.join (block_safe band300 (h+2)) (Safe.join (block_safe band600 (h+2)) (Safe.join (block_safe band900 (h+2)) (Safe.join (block_safe band1200 (h+2)) (Safe.join (block_safe band1500 (h+2)) (Safe.join (block_safe band1800 (h+2)) (Safe.join (block_safe band2100 (h+2)) (Safe.join (block_safe band2400 (h+2)) (Safe.join (block_safe band2700 (h+2)) (Safe.join (block_safe band3000 (h+2)) (Safe.join (block_safe band3300 (h+2)) (Safe.join (block_safe band3600 (h+2)) (Safe.join (block_safe band3900 (h+2)) (Safe.join (block_safe band4200 (h+2)) (Safe.join (block_safe band4500 (h+2)) (Safe.join (block_safe band4800 (h+2)) (Safe.join (block_safe band5100 (h+2)) (Safe.join (block_safe band5400 (h+2)) (Safe.join (block_safe band5700 (h+2)) (Safe.join (block_safe band6000 (h+2)) (Safe.join (block_safe band6300 (h+2)) (Safe.join (block_safe band6600 (h+2)) (Safe.join (block_safe band6900 (h+2)) (Safe.join (block_safe band7200 (h+2)) (Safe.join (block_safe band7500 (h+2)) (block_safe band7800 (h+2)))))))))))))))))))))))))))
  have hl' : start 0 ≤ (h+2)^2 := Nat.pow_le_pow_left hl 2
  have hu' := (Nat.pow_le_pow_left (by omega : h+2 ≤ limit-1) 2).trans_lt cover_end
  exact le_of_not_gt (fun ht => H hl' hu' _ _ hs hq (threat_of_small hk hm h hh ht))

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
      nlinarith only [hn',(scale_bounds hk hm).1,hq.1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega
set_option exponentiation.threshold 1200 in
theorem certified_1000 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^200)^5) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hk hm n hn ?_⟩
  have hh : (18:ℝ)*(10^249)^2*10 ≤ limit := by exact_mod_cast covered.le
  have hl : (n:ℝ) ≤ (10^200)^5 := by exact_mod_cast hu
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have h1 := pow_le_pow_left₀ (by norm_num) hh 2
  rw [Nat.cast_succ] at he ⊢

  have ht : (3:ℝ)*(10^200)^5+7 < (18*(10^249)^2*10)^2 := by norm_num
  have ht' := ht.trans_le (pow_le_pow_left₀ (by norm_num) hh 2)
  linarith only [ht',hl,he,hq.2]

set_option exponentiation.threshold 4500 in
theorem certified_4096 {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ (10^128)^32) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hk hm n hn ?_⟩
  have hh : (18:ℝ)*(10^204)^10*10^7 ≤ limit := by exact_mod_cast deep.le
  have hl : (n:ℝ) ≤ (10^128)^32 := by exact_mod_cast hu
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have h1 := pow_le_pow_left₀ (by norm_num) hh 2
  rw [Nat.cast_succ] at he ⊢

  have ht : (3:ℝ)*(10^128)^32+7 < (18*(10^204)^10*10^7)^2 := by norm_num
  have ht' := ht.trans_le (pow_le_pow_left₀ (by norm_num) hh 2)
  linarith only [ht',hl,he,hq.2]

end Lattice
end
end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real
namespace HeightSwitch.Wide
open Threshold

theorem through_1000 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^1000 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊Real.sqrt (K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine ⟨K,_,hk,hm,hs,fun n hn hu => (Local.pass_iff hn _).mpr ?_⟩
  have he : (10:ℕ)^1000 = (10^200)^5 := by rw [← pow_mul]
  exact (Lattice.certified_1000 hk hm n hn (hu.trans_eq he)).2

theorem through_4096 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^4096 → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        (m:ℤ) = ⌊√(K^2*n+q)-1⌋ ∧ Local.Left n m ∧ Local.Right n m := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  refine ⟨K,_,hk,hm,hs,fun n hn hu => (Local.pass_iff hn _).mpr ?_⟩
  have he : (10:ℕ)^4096 = (10^128)^32 := by rw [← pow_mul]
  exact (Lattice.certified_4096 hk hm n hn (hu.trans_eq he)).2

lemma power_limit : 18*10^2047 < Lattice.limit := by
  rw [show 18*10^2047 = 18*(10^204)^10*10^7 by rw [← pow_mul,mul_assoc 18,← pow_add]]
  exact Lattice.deep

set_option exponentiation.threshold 2100 in
theorem integer_test {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^2047 < h+2 →
      cutoff (-2) < grid (K^2) h ∧ (grid (K^2) h < cutoff 2 → lateTest (K^2) h) := by
  rw [Local.exact_gap hk hm]
  have hl : 18*10^99 ≤ (18:ℕ)*10^2047 :=
    Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) (by decide))
  constructor
  · exact fun ht h hh => ht h (hl.trans_lt hh)
  · intro ht h hh
    by_cases hu : 18*10^2047 < h+2
    · exact ht h hu
    have hg := Lattice.grid_prefix hk hm h (by omega) ((le_of_not_gt hu).trans_lt power_limit)
    have he := edge_bounds.1.trans_le hg
    exact ⟨by linarith only [he,width_cutoff],fun hf => (hf.not_ge he.le).elim⟩

end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.RationalTest

section
variable {F : Type} [Field F]

def lowerE (x : F) (k : ℕ) := (1+(-x)/k)^k
def upperE (x : F) (k : ℕ) := ((1+x/k)^k)⁻¹
def errorAt (F : Type) [Field F] (n : ℕ) : F := 2*(1/2)^n

def B (t z w : F) (n : ℕ) :=
  ∑ j ∈ range (20+n),
    let a := (j:F)+1
    (4*t^2*a^6+3*a^2)*z^((j+1)^2) - 12*t*a^4*w^((j+1)^2)

def C (u l v z w : F) (n : ℕ) :=
  ∑ j ∈ range (20+n),
    let a := (j:F)+1
    (7/2*a^2+(15*v+5/2)*a^4+81/2*u^2*a^6+(4*v+10)*u^2*a^8+2/3*u^4*a^10)*
      z^((j+1)^2) -
    (73/2*l*a^4+(20*v+15)*l*a^6+32/3*l^3*a^8+4/3*l^3*a^10)*w^((j+1)^2)
end

noncomputable section

lemma exp_pair {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) {k : ℕ} (hk : 4 ≤ k) :
    0 ≤ lowerE x k ∧ lowerE x k ≤ exp (-x) ∧ exp (-x) ≤ upperE x k := by
  have hp : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℝ) < k := by linarith
  have ha : 0 ≤ 1+(-x)/(k:ℝ) := by
    have hb : -(1:ℝ) ≤ (-x)/k := by rw [le_div_iff₀ hk']; linarith
    linarith
  refine ⟨pow_nonneg ha _,?_,?_⟩
  · unfold lowerE
    refine le_trans (pow_le_pow_left₀ ha ((add_comm _ _).le.trans (add_one_le_exp _)) k) ?_
    rw [← exp_nat_mul,mul_div_cancel₀ _ hk'.ne']
  · have hx : 0 < x := by linarith
    rw [upperE,exp_neg,inv_le_inv₀ (exp_pos _) (by positivity)]
    refine le_trans (pow_le_pow_left₀ (by positivity : 0 ≤ 1+x/(k:ℝ))
      ((add_comm _ _).le.trans (add_one_le_exp _)) k) ?_
    rw [← exp_nat_mul,mul_div_cancel₀ _ hk'.ne']

lemma lower_lim (x : ℝ) : Tendsto (lowerE x) atTop (𝓝 (exp (-x))) :=
  tendsto_one_add_div_pow_exp _

lemma upper_lim (x : ℝ) : Tendsto (upperE x) atTop (𝓝 (exp (-x))) := by
  rw [exp_neg]
  exact (tendsto_one_add_div_pow_exp x).inv₀ (exp_pos x).ne'

lemma error_lim : Tendsto (errorAt ℝ) atTop (𝓝 0) := by
  unfold errorAt
  simpa [errorAt] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul 2

lemma bmono {x z z' w w' : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : B x z w n ≤ B x z' w' n := by
  unfold B
  apply sum_le_sum
  intro j _
  dsimp only
  gcongr

lemma cmono {u l u' l' v z z' w w' : ℝ} (hu : 0 ≤ u) (hl : 0 ≤ l') (hv : 0 ≤ v)
    (hu' : u ≤ u') (hl' : l' ≤ l) (hz : 0 ≤ z) (hw : 0 ≤ w')
    (hz' : z ≤ z') (hw' : w' ≤ w) (n : ℕ) : C u l v z w n ≤ C u' l' v z' w' n := by
  have hl0 := hl.trans hl'
  unfold C
  apply sum_le_sum
  intro j _
  dsimp only
  gcongr

lemma bcont {T : Type} [TopologicalSpace T] {x z w : T → ℝ}
    (hx : Continuous x) (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => B (x t) (z t) (w t) n) := by
  unfold B
  fun_prop

lemma ccont {T : Type} [TopologicalSpace T] {u l v z w : T → ℝ}
    (hu : Continuous u) (hl : Continuous l) (hv : Continuous v)
    (hz : Continuous z) (hw : Continuous w) (n : ℕ) :
    Continuous (fun t => C (u t) (l t) (v t) (z t) (w t) n) := by
  unfold C
  fun_prop

lemma bfull (x : ℝ) (n : ℕ) :
    B x (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), baseTerm x (j+1) := by
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← exp_nat_mul,baseTerm,leading,pol]
  push_cast
  rw [show ((j:ℝ)+1)^2*(-x) = -(((j:ℝ)+1)^2*x) by ring]
  ring

lemma cfull (x v : ℝ) (n : ℕ) :
    C x x v (exp (-x)) (exp (-x)) n =
    ∑ j ∈ range (20+n), correctionTest x v (j+1) := by
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← exp_nat_mul,test_eq,polyTest]
  push_cast
  rw [show ((j:ℝ)+1)^2*(-x) = -(((j:ℝ)+1)^2*x) by ring]
  ring

def base (x : ℝ) := -deriv heightDensity (√x)
def correction (x v : ℝ) := (-curvature x)*(shiftQ x-v)

lemma bsum {x : ℝ} (hx : 0 < x) :
    HasSum (fun j : ℕ => baseTerm x (j+1)) (base x) := by
  have h := base_general (sqrt_pos_of_pos hx)
  rw [sq_sqrt hx.le] at h
  exact h

lemma csum {x : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4) (v : ℝ) :
    HasSum (fun j : ℕ => correctionTest x v (j+1)) (correction x v) := by
  have hx : 0 < x := by linarith
  have hc := (curvature_neg (show 2 ≤ x by linarith) (by linarith)).ne
  unfold correction
  rw [show -curvature x*(shiftQ x-v) = (5*x/2-v)*(-curvature x)-bias x by
    unfold shiftQ; field_simp; ring]
  exact ((slope_sum hx).mul_left (5*x/2-v)).sub (bias_sum hx)

lemma tail_est {x w : ℝ} {f : ℝ → ℝ} (hx : 8/3 ≤ x)
    (hs : HasSum (fun j : ℕ => f (j+1)) w)
    (hb : ∀ a : ℝ, 21 ≤ a → |f a| ≤ 1000*(a^10 * exp (-(a^2*x)))) (n : ℕ) :
    |w - ∑ j ∈ range (20+n), f ((j:ℝ)+1)| ≤ errorAt ℝ n := by
  have ht : HasSum (fun j : ℕ => f (((j+(20+n):ℕ):ℝ)+1))
      (w-∑ i ∈ range (20+n), f ((i:ℝ)+1)) := by
    rw [hasSum_nat_add_iff (f := fun j : ℕ => f ((j:ℝ)+1)),sub_add_cancel]
    exact hs
  have he : HasSum (fun j : ℕ => (1/2:ℝ)^n * (1/2:ℝ)^j) (errorAt ℝ n) := by
    convert! (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
      (by norm_num)).mul_left ((1/2:ℝ)^n) using 1
    unfold errorAt
    ring
  have ha (j : ℕ) : |f (((j+(20+n):ℕ):ℝ)+1)| ≤ (1/2:ℝ)^n * (1/2:ℝ)^j := by
    rw [← pow_add, show ((j+(20+n):ℕ):ℝ)+1 = ((n+j:ℕ):ℝ)+21 by push_cast; ring]
    refine (hb _ (by simp; positivity)).trans ((Lattice.far_terms hx (n+j)).trans ?_)
    have hS : (1:ℝ) ≤ Bounds.S := by norm_num [Bounds.S]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one Bounds.S_pos).mpr hS)
  exact abs_le.mpr ⟨hasSum_le (fun j => (abs_le.mp (ha j)).1) he.neg ht,
    hasSum_le (fun j => (abs_le.mp (ha j)).2) ht he⟩

lemma best {x : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (n : ℕ) :
    |base x - B x (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n := by
  rw [bfull]
  apply tail_est hx (bsum (by linarith : 0 < x)) _ n
  intro a ha
  have ha' : 1 ≤ a := by linarith
  have hu' := pow_le_pow_right₀ ha' (by decide : 6 ≤ 10)
  have hv := pow_le_pow_right₀ ha' (by decide : 4 ≤ 10)
  have hw := pow_le_pow_right₀ ha' (by decide : 2 ≤ 10)
  rw [baseTerm, leading, mul_comm (exp _), ← mul_assoc, abs_mul, abs_of_pos (exp_pos _),
    ← mul_assoc 1000]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  have h₁ : a^2*x ≤ 3*a^2 := by nlinarith
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have h₃ : 0 ≤ a^2*x := by positivity
  rw [pol, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg a), mul_nonneg (sq_nonneg a) h₃,
    mul_nonneg (sq_nonneg a) (sq_nonneg (a^2*x)), pow_nonneg (show 0 ≤ a by linarith) 4]

lemma cest {x v : ℝ} (hx : 8/3 ≤ x) (hu : x ≤ 11/4) (hv : 3 ≤ v) (hv' : v ≤ 4) (n : ℕ) :
    |correction x v - C x x v (exp (-x)) (exp (-x)) n| ≤ errorAt ℝ n := by
  rw [cfull]
  apply tail_est hx (csum hx hu v) _ n
  intro a ha
  rw [test_eq, abs_mul, abs_of_pos (exp_pos _), ← mul_assoc 1000]
  exact mul_le_mul_of_nonneg_right (poly_bound hx hu hv hv' (by linarith : 3 ≤ a)) (exp_pos _).le

lemma base_sign {K x : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hl : 8/3 ≤ x) (hu : x ≤ 11/4) :
    (base x < 0 ↔ x < K^2) ∧ (0 < base x ↔ K^2 < x) := by
  have hx : √x ∈ Set.Icc (√2) (√3) :=
    ⟨sqrt_le_sqrt (by linarith),sqrt_le_sqrt (by linarith)⟩
  have hh := scale_range hk hm
  have he := (hm.isLocalMax (Ioi_mem_nhds hk)).deriv_eq_zero
  unfold base
  rw [neg_lt_zero,neg_pos,← sqrt_lt' hk, ← lt_sqrt hk.le]
  constructor
  · rw [← he]
    exact slope_strict.lt_iff_gt hh hx
  · rw [← he]
    exact slope_strict.lt_iff_gt hx hh
end
end HeightSwitch.RationalTest

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.RationalTest

def Test {F : Type} [Field F] [LinearOrder F]
    (l u r v : F) (m n k : ℕ) : Prop :=
  8/3 ≤ l ∧ l ≤ 11/4 ∧ 8/3 ≤ u ∧ u ≤ 11/4 ∧
  3 ≤ r ∧ r ≤ 4 ∧ 3 ≤ v ∧ v ≤ 4 ∧ 4 ≤ k ∧
  B l (upperE l k) (lowerE l k) m + errorAt F m < 0 ∧
  errorAt F m < B u (lowerE u k) (upperE u k) m ∧
  errorAt F n < C l u r (lowerE u k) (upperE l k) n ∧
  C u l v (upperE l k) (lowerE u k) n + errorAt F n < 0

instance (l u r v : ℚ) (m n k : ℕ) : Decidable (Test l u r v m n k) := by
  unfold Test
  infer_instance

noncomputable section

lemma cast_test (l u r v : ℚ) (m n k : ℕ) :
    Test l u r v m n k ↔ Test (l:ℝ) u r v m n k := by
  have b (x z w : ℚ) : ((B x z w m : ℚ) : ℝ) = B (x:ℝ) z w m := by
    unfold B
    push_cast
    rfl
  have c (x y t z w : ℚ) : ((C x y t z w n : ℚ) : ℝ) = C (x:ℝ) y t z w n := by
    unfold C
    push_cast
    rfl
  have h₁ (x : ℚ) : ((lowerE x k : ℚ) : ℝ) = lowerE (x:ℝ) k := by unfold lowerE; push_cast; rfl
  have h₂ (x : ℚ) : ((upperE x k : ℚ) : ℝ) = upperE (x:ℝ) k := by unfold upperE; push_cast; rfl
  have h₃ (j : ℕ) : (errorAt ℚ j:ℝ) = errorAt ℝ j := by unfold errorAt; push_cast; rfl
  unfold Test
  simp only [← h₁,← h₂,← h₃,← b,← c]
  rw [← show ((8/3:ℚ):ℝ) = 8/3 by norm_num,← show ((11/4:ℚ):ℝ) = 11/4 by norm_num]
  norm_cast

lemma Test.correct {K l u r v : ℝ} {m n k : ℕ}
    (h : Test l u r v m n k) (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    l < K^2 ∧ K^2 < u ∧ r < shiftQ (K^2) ∧ shiftQ (K^2) < v := by
  obtain ⟨hl,hl',hu,hu',hr,hr',hv,hv',hk',bl,bu,cr,cv⟩ := h
  obtain ⟨el,fl,gl⟩ := exp_pair hl hl' hk'
  obtain ⟨eu,fu,gu⟩ := exp_pair hu hu' hk'
  have ls : l < K^2 := by
    rw [← (base_sign hk hm hl hl').1]
    have h1 := bmono (show 0 ≤ l by linarith) (exp_pos _).le el gl fl m
    linarith only [bl,h1,(abs_le.mp (best hl hl' m)).2]
  have su : K^2 < u := by
    rw [← (base_sign hk hm hu hu').2]
    have h1 := bmono (show 0 ≤ u by linarith) eu (exp_pos _).le fu gu m
    linarith only [bu,h1,(abs_le.mp (best hu hu' m)).1]
  have e₁ := fu.trans (exp_le_exp.mpr (neg_le_neg su.le))
  have e₂ := (exp_le_exp.mpr (neg_le_neg ls.le)).trans gl
  have hs := scale_refined hk hm
  have hc := neg_pos.mpr (scale_curv hk hm)
  refine ⟨ls,su,?_,?_⟩
  · have h1 := cmono (show 0 ≤ l by linarith) (sq_nonneg K) (show 0 ≤ r by linarith)
      ls.le su.le eu (exp_pos _).le e₁ e₂ n
    apply sub_pos.mp
    apply pos_of_mul_pos_right _ hc.le
    change 0 < correction (K^2) r
    linarith only [cr,h1,(abs_le.mp (cest hs.1 hs.2 hr hr' n)).1]
  · have h1 := cmono (sq_nonneg K) (show 0 ≤ l by linarith) (show 0 ≤ v by linarith)
      su.le ls.le (exp_pos _).le eu e₂ e₁ n
    apply sub_neg.mp
    apply neg_of_mul_neg_right _ hc.le
    change correction (K^2) v < 0
    linarith only [cv,h1,(abs_le.mp (cest hs.1 hs.2 hv hv' n)).2]

lemma b_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x : ℝ) (m : ℕ) :
    Tendsto (fun k => B x (z k) (w k) m) atTop (𝓝 (B x a b m)) :=
by
  have h : Continuous (fun p : ℝ × ℝ => B x p.1 p.2 m) :=
    bcont continuous_const continuous_fst continuous_snd m
  simpa only [Function.comp_def] using (h.tendsto (a,b)).comp (hz.prodMk_nhds hw)

lemma c_limit {z w : ℕ → ℝ} {a b : ℝ}
    (hz : Tendsto z atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 b)) (x y t : ℝ) (m : ℕ) :
    Tendsto (fun k => C x y t (z k) (w k) m) atTop (𝓝 (C x y t a b m)) :=
by
  have h : Continuous (fun p : ℝ × ℝ => C x y t p.1 p.2 m) :=
    ccont continuous_const continuous_const continuous_const continuous_fst continuous_snd m
  simpa only [Function.comp_def] using (h.tendsto (a,b)).comp (hz.prodMk_nhds hw)

lemma exp_stage {l u r v : ℝ} {m n : ℕ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4)
    (hu : 8/3 ≤ u) (hu' : u ≤ 11/4) (hr : 3 ≤ r) (hr' : r ≤ 4) (hv : 3 ≤ v) (hv' : v ≤ 4)
    (lb : B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0)
    (ub : errorAt ℝ m < B u (exp (-u)) (exp (-u)) m)
    (lc : errorAt ℝ n < C l u r (exp (-u)) (exp (-l)) n)
    (uc : C u l v (exp (-l)) (exp (-u)) n + errorAt ℝ n < 0) :
    ∃ k : ℕ, Test l u r v m n k := by
  have h₁ := (((b_limit (upper_lim l) (lower_lim l) l m).add_const (errorAt ℝ m)).eventually
    (gt_mem_nhds lb))
  have h₂ := (b_limit (lower_lim u) (upper_lim u) u m).eventually (lt_mem_nhds ub)
  have h₃ := (c_limit (lower_lim u) (upper_lim l) l u r n).eventually (lt_mem_nhds lc)
  have h₄ := ((c_limit (upper_lim l) (lower_lim u) u l v n).add_const (errorAt ℝ n)).eventually
    (gt_mem_nhds uc)
  obtain ⟨k,hk,h₁',h₂',h₃',h₄'⟩ :=
    ((eventually_ge_atTop 4).and (h₁.and (h₂.and (h₃.and h₄)))).exists
  exact ⟨k,hl,hl',hu,hu',hr,hr',hv,hv',hk,h₁',h₂',h₃',h₄'⟩

lemma base_stage {l u : ℝ} (hl : 8/3 ≤ l) (hl' : l ≤ 11/4) (hu : 8/3 ≤ u) (hu' : u ≤ 11/4)
    (h₁ : base l < 0) (h₂ : 0 < base u) :
    ∃ m : ℕ, B l (exp (-l)) (exp (-l)) m + errorAt ℝ m < 0 ∧
      errorAt ℝ m < B u (exp (-u)) (exp (-u)) m := by
  have he : 0 < min (-base l/2) (base u/2) := lt_min (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := (error_lim.eventually (gt_mem_nhds he)).exists
  have h := lt_min_iff.mp hm
  exact ⟨m,by linarith only [h.1,(abs_le.mp (best hl hl' m)).1],
    by linarith only [h.2,(abs_le.mp (best hu hu' m)).2]⟩

lemma nearby_rat {x a b : ℝ} (ha : a < x) (hb : x < b) (P : ℝ × ℝ → Prop)
    (h : ∀ᶠ y in 𝓝 (x,x), P y) :
    ∃ l u : ℚ, a < l ∧ (l:ℝ) < x ∧ x < u ∧ (u:ℝ) < b ∧ P (l,u) := by
  rw [nhds_prod_eq,eventually_prod_iff] at h
  obtain ⟨L,hL,U,hU,hp⟩ := h
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp (hL.and (lt_mem_nhds ha))
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (hU.and (gt_mem_nhds hb))
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (show x-δ < x by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show x < x+ε by linarith)
  have h₁ := @hδ (l:ℝ) (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  have h₂ := @hε (u:ℝ) (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  exact ⟨l,u,h₁.2,hl',hu,h₂.2,hp h₁.1 h₂.1⟩

lemma open_shift {x r v : ℝ} {n : ℕ}
    (h₁ : errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n)
    (h₂ : C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (x,x),
      errorAt ℝ n < C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n ∧
      C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n + errorAt ℝ n < 0 := by
  have ha : Continuous (fun y : ℝ × ℝ => C y.1 y.2 r (exp (-y.2)) (exp (-y.1)) n) :=
    ccont continuous_fst continuous_snd continuous_const (by fun_prop) (by fun_prop) n
  have hb : Continuous (fun y : ℝ × ℝ => C y.2 y.1 v (exp (-y.1)) (exp (-y.2)) n) :=
    ccont continuous_snd continuous_fst continuous_const (by fun_prop) (by fun_prop) n
  exact ((ha.tendsto (x,x)).eventually (lt_mem_nhds h₁)).and
    (((hb.tendsto (x,x)).add_const (errorAt ℝ n)).eventually (gt_mem_nhds h₂))

lemma shift_stage {x r v : ℝ} (hl : 8/3 ≤ x) (hu : x ≤ 11/4)
    (hr : 3 ≤ r) (hr' : r < shiftQ x) (hv : shiftQ x < v) (hv' : v ≤ 4) :
    ∃ n : ℕ, errorAt ℝ n < C x x r (exp (-x)) (exp (-x)) n ∧
      C x x v (exp (-x)) (exp (-x)) n + errorAt ℝ n < 0 := by
  have hc := neg_pos.mpr (curvature_neg (show 2 ≤ x by linarith) (by linarith))
  have hc₁ : 0 < correction x r := mul_pos hc (sub_pos.mpr hr')
  have hc₂ : correction x v < 0 := mul_neg_of_pos_of_neg hc (sub_neg.mpr hv)
  have he : 0 < min (correction x r/2) (-correction x v/2) := lt_min (by linarith) (by linarith)
  obtain ⟨m,hm⟩ := (error_lim.eventually (gt_mem_nhds he)).exists
  have h := lt_min_iff.mp hm
  refine ⟨m,?_,?_⟩
  · linarith only [h.1,(abs_le.mp (cest hl hu hr (by linarith) m)).2]
  · linarith only [h.2,(abs_le.mp (cest hl hu (by linarith) hv' m)).1]

theorem arbitrary_precision {K ε : ℝ} (hk : 0 < K)
    (hm : IsMaxOn heightDensity (Set.Ioi 0) K) (he : 0 < ε) :
    ∃ l u r v : ℚ, ∃ m n k : ℕ, Test l u r v m n k ∧
      K^2-ε < l ∧ (u:ℝ) < K^2+ε ∧ shiftQ (K^2)-ε < r ∧ (v:ℝ) < shiftQ (K^2)+ε := by
  obtain ⟨h₁,h₂⟩ := precise_scale hk hm
  obtain ⟨h₃,h₄⟩ := precise_shift hk hm
  unfold sLo at h₁
  unfold sHi at h₂
  unfold qLo at h₃
  unfold qHi at h₄
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show max 3 (shiftQ (K^2)-ε) < shiftQ (K^2)
    from max_lt (by linarith) (by linarith))
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (show shiftQ (K^2) < min 4 (shiftQ (K^2)+ε)
    from lt_min (by linarith) (by linarith))
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  obtain ⟨hv₁,hv₂⟩ := lt_min_iff.mp hv'
  have hs : 8/3 < K^2 := by linarith
  have ht : K^2 < 11/4 := by linarith
  obtain ⟨n,hc,hc'⟩ := shift_stage hs.le ht.le hr₁.le hr' hv hv₁.le
  obtain ⟨l,u,hl,hl',hu,hu',ha,hb⟩ :=
    nearby_rat (max_lt hs (show K^2-ε < K^2 by linarith))
      (lt_min ht (show K^2 < K^2+ε by linarith)) _ (open_shift hc hc')
  obtain ⟨hl₁,hl₂⟩ := max_lt_iff.mp hl
  obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hu'
  have bl := (base_sign hk hm hl₁.le (hl'.trans ht).le).1.mpr hl'
  have bu := (base_sign hk hm (hs.trans hu).le hu₁.le).2.mpr hu
  obtain ⟨m,h₅,h₆⟩ := base_stage hl₁.le (hl'.trans ht).le (hs.trans hu).le hu₁.le bl bu
  obtain ⟨k,hk'⟩ := exp_stage hl₁.le (hl'.trans ht).le (hs.trans hu).le hu₁.le
    hr₁.le (by linarith) (by linarith) hv₁.le h₅ h₆ ha hb
  exact ⟨l,u,r,v,m,n,k,(cast_test ..).mpr hk',hl₂,hu₂,hr₂,hv₂⟩
end
end HeightSwitch.RationalTest

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.RationalTest
open Threshold

def cutQ (i : ℤ) := ((Threshold.digits:ℚ)+i)/(10:ℚ)^160

def forbidden (h n : ℕ) (l u r v : ℚ) (a b k : ℕ) : Prop :=
  let X := ((h:ℚ)+2)^2
  let Y := X*(X-l*n-r)
  18*10^2047 < h+2 ∧ h < n ∧ n ≤ (h+2)^2 ∧
    Test l u r v a b k ∧ u*n+v < X ∧ Y < l*cutQ 2 ∧
    (Y < l*cutQ (-2) ∨ signTest n h < 0)

instance (h n : ℕ) (l u r v : ℚ) (a b k : ℕ) :
    Decidable (forbidden h n l u r v a b k) := by
  unfold forbidden
  infer_instance

noncomputable section

lemma cutQ_real (i : ℤ) : (cutQ i:ℝ) = cutoff i := by
  unfold cutQ cutoff
  push_cast
  rfl

lemma from_residual {K : ℝ} (hk : 0 < K) 
    {h n : ℕ} 
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff 2) :
    n = previous (K^2) h := by
  have hs := sq_pos_of_pos hk
  have he : residual (K^2) n h < K^2 := by
    have h2 : cutoff 2 < ((h:ℝ)+2)^2 := by nlinarith only [sq_nonneg (h:ℝ),edge_bounds.1,Nat.cast_nonneg (α := ℝ) h]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ ((h:ℝ)+2)^2 by positivity)
    linarith only [h₁,mul_lt_mul_of_pos_left h2 hs]
  have hl : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    rw [boundary_le hs]; exact h₀.not_ge
  have hu : boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by
    rw [boundary_le hs,Nat.cast_succ]
    unfold residual at he
    linarith
  unfold previous
  omega

lemma grid_cross {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} (hh : 2 ≤ h) (hn : n = previous (K^2) h) (c : ℝ) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*c ↔ grid (K^2) h < c := by
  rw [hn,(grid_facts hk hm h hh).2.2.2.1,grid,mul_left_comm,mul_lt_mul_iff_right₀ (sq_pos_of_pos hk)]

lemma transfer_upper {K l r t : ℝ} 
    (hl : l ≤ K^2) (hr : r ≤ shiftQ (K^2)) (ht : 0 ≤ t)
    {h n : ℕ} (hu : ((h:ℝ)+2)^2*(((h:ℝ)+2)^2-l*n-r) < l*t) :
    ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*t := by
  have he : residual (K^2) n h ≤ ((h:ℝ)+2)^2-l*n-r := by
    unfold residual
    linarith only [hr,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (hu.trans_le (mul_le_mul_of_nonneg_right hl ht))

lemma excludes {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {l u r v : ℚ} {a b k : ℕ} (hf : forbidden h n l u r v a b k) : ¬ H3 := by
  intro ht
  obtain ⟨hh,hn,_,hb,h₁,h₂,h₃⟩ := hf
  obtain ⟨hl,hu,hr,hv⟩ := ((cast_test ..).mp hb).correct hk hm
  have h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2 := by
    apply lt_trans (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hu.le
      (Nat.cast_nonneg (α := ℝ) n)) hv)
    exact_mod_cast h₁
  have hle (i : ℤ) (hi : 0 ≤ cutoff i)
      (he : ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i) :
      ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i := by
    apply transfer_upper hl.le hr.le hi
    rw [← cutQ_real]
    exact_mod_cast he
  have hp := Envelope.slope_bounds.1
  have hi := hle 2 (by linarith only [hp,width_cutoff]) h₂
  have he := from_residual hk h₀ hi
  have h2 : 2 ≤ h := by omega
  obtain ⟨hl',hu'⟩ := (Wide.integer_test hk hm).mp ht h hh
  rcases h₃ with hd|hd
  · exact hl'.not_ge ((grid_cross hk hm h2 he _).mp (hle (-2) hp.le hd)).le
  · have ha := hu' ((grid_cross hk hm h2 he _).mp hi)
    unfold lateTest at ha
    rw [← he] at ha
    exact hd.not_ge ha

lemma perturb {s q t N X : ℝ} (h₀ : s*N+q < X) (h₁ : X*(X-s*N-q)<s*t) :
    ∃ ε : ℝ, 0 < ε ∧ (s+ε)*N+(q+ε) < X ∧ X*(X-(s-ε)*N-(q-ε)) < (s-ε)*t := by
  have ha : Continuous (fun e : ℝ => (s+e)*N+(q+e)) := by fun_prop
  have hb : Continuous (fun e : ℝ => X*(X-(s-e)*N-(q-e))-(s-e)*t) := by fun_prop
  have ht : ∀ᶠ e : ℝ in 𝓝 0, (s+e)*N+(q+e) < X ∧ X*(X-(s-e)*N-(q-e)) < (s-e)*t := by
    have h := (ha.tendsto 0).eventually (gt_mem_nhds (show (s+0)*N+(q+0) < X by simpa))
    have h' := (hb.tendsto 0).eventually (gt_mem_nhds
      (show X*(X-(s-0)*N-(q-0))-(s-0)*t < 0 by simpa using sub_neg.mpr h₁))
    filter_upwards [h,h'] with e he he'
    exact ⟨he,sub_neg.mp he'⟩
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨ε,hε,hw⟩ := (hpos.and (ht.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε,hε,hw⟩

lemma rational_bounds {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h n : ℕ} {i : ℤ} (hi : 0 ≤ cutoff i)
    (h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2)
    (h₁ : ((h:ℝ)+2)^2 * residual (K^2) n h < K^2*cutoff i) :
    ∃ l u r v : ℚ, ∃ a b k : ℕ, Test l u r v a b k ∧
      u*n+v < ((h:ℚ)+2)^2 ∧
      ((h:ℚ)+2)^2*(((h:ℚ)+2)^2-l*n-r) < l*cutQ i := by
  obtain ⟨ε,he,hlo,hup⟩ := perturb h₀ h₁
  obtain ⟨l,u,r,v,a,b,k,hb,hl,hu,hr,hv⟩ := arbitrary_precision hk hm he
  refine ⟨l,u,r,v,a,b,k,hb,?_,?_⟩
  · have ht : (u:ℝ)*n+v < ((h:ℝ)+2)^2 :=
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg _)) hv).trans hlo
    exact_mod_cast ht
  · have hL : ((h:ℝ)+2)^2-l*n-r ≤ ((h:ℝ)+2)^2-(K^2-ε)*n-(shiftQ (K^2)-ε) := by
      linarith only [hr,mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α := ℝ) n)]
    have ht := (mul_le_mul_of_nonneg_left hL (sq_nonneg ((h:ℝ)+2))).trans_lt
      (hup.trans_le (mul_le_mul_of_nonneg_right hl.le hi))
    rw [← cutQ_real] at ht
    exact_mod_cast ht

def NoCounter : Prop :=
  ∀ (h n : ℕ) (l u r v : ℚ) (a b k : ℕ), ¬ forbidden h n l u r v a b k

set_option exponentiation.threshold 2100 in
lemma height_min {h : ℕ} (hh : 18*10^2047 < h+2) : 18*10^99 < h+2 :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) (by decide))) hh

lemma enough {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : NoCounter) {h : ℕ} (hh : 18*10^2047 < h+2) : lateTest (K^2) h := by
  have h99 := height_min hh
  have h100 : 100 < h := by omega
  have h2 : 2 ≤ h := by omega
  by_contra ht
  have hg : grid (K^2) h < cutoff 2 :=
    lt_of_not_ge (mt (sharp_late hk hm h99 tight_cert).2 ht)
  let n := previous (K^2) h
  have hn : h < n := (before_boundary hk hm h100).1
  obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm h h2
  have hy : 0 < residual (K^2) n h := hr.symm ▸ mul_pos (sq_pos_of_pos hk) hp
  have h₀ : K^2*n+shiftQ (K^2) < ((h:ℝ)+2)^2 := by
    unfold residual at hy
    linarith only [hy]
  have h₁ := (grid_cross hk hm h2 (show n = previous (K^2) h from rfl) _).mpr hg
  have hd : 0 ≤ cutoff 2 := by linarith only [Envelope.slope_bounds.1,width_cutoff]
  obtain ⟨l,u,r,v,a,b,k,hb,hu,hl⟩ := rational_bounds hk hm hd h₀ h₁
  have hn' : n ≤ (h+2)^2 := by
    have hn'' : (n:ℝ) ≤ ((h:ℝ)+2)^2 := by
      have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ) n)
      linarith only [he,h₀,(shift_range hk hm).1,Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hn''
  exact hc h n l u r v a b k ⟨hh,hn,hn',hb,hu,hl,.inr (lt_of_not_ge ht)⟩

theorem exact_certificate : H3 ↔ NoCounter := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  constructor
  · intro ht _ _ _ _ _ _ _ _ _ hf
    exact excludes hk hm hf ht
  · intro hc
    apply (Wide.integer_test hk hm).mpr
    intro h hh
    have hw := enough hk hm hc hh
    exact ⟨(sharp_late hk hm (height_min hh) tight_cert).1 hw,fun _ => hw⟩

end
end HeightSwitch.RationalTest

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Chords
noncomputable section

def low (n : ℕ) : ℕ := (modalHeight n + 1)^2
def high (n : ℕ) : ℕ := (modalHeight n + 2)^2
def chord (i j : ℕ) : ℚ := ((high j : ℚ)-low i)/(j-i:ℚ)

lemma low_cast (n : ℕ) : (low n : ℝ) = ((modalHeight n:ℝ)+1)^2 := by simp [low]
lemma high_cast (n : ℕ) : (high n : ℝ) = ((modalHeight n:ℝ)+2)^2 := by simp [high]
lemma chord_cast (i j : ℕ) : (chord i j : ℝ) = ((high j : ℝ)-low i)/(j-i:ℝ) := by
  unfold chord
  push_cast
  rfl

lemma square_between {n : ℕ} {L : ℕ} (h : (low n:ℝ) < (L:ℝ)^2) : (high n:ℝ) ≤ (L:ℝ)^2 := by
  have ht : low n < L^2 := by exact_mod_cast h
  have hh : modalHeight n+1 < L := by
    exact lt_of_not_ge (fun hf => ht.not_ge (Nat.pow_le_pow_left hf 2))
  exact_mod_cast (show high n ≤ L^2 from Nat.pow_le_pow_left hh 2)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

omit hk hm in
lemma low_eq (n : ℕ) : (low n:ℝ)-K^2*n-shiftQ (K^2) = Gaps.R (K^2) n := by
  rw [low_cast,Gaps.R,Gaps.A]
  push_cast
  rfl

lemma high_gt {n : ℕ} (hn : 1 ≤ n) : K^2*n+shiftQ (K^2) < (high n:ℝ) := by
  have hh := Envelope.lower_residual hk hm hn
  have hp := Envelope.slope_bounds.1.trans hh
  have hr := pos_of_mul_pos_right hp (by positivity : 0 ≤ (n:ℝ)+3)
  rw [high_cast]
  unfold residual at hr
  linarith only [hr]

lemma low_test {n : ℕ} (hn : 1 ≤ n) :
    (modalHeight n:ℤ) = guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2) := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have he : (modalHeight n:ℤ) ≤ guess (K^2) n ↔ (low n:ℝ) ≤ K^2*n+shiftQ (K^2) := by
    rw [guess,Int.le_floor,low_cast]
    push_cast
    rw [le_sub_iff_add_le,le_sqrt (by positivity) (by positivity)]
  exact ⟨fun h => he.mp h.le,fun h => le_antisymm (he.mpr h) (all_rows hk hm n hn).1⟩

lemma low_error {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*((low n:ℝ)-K^2*n-shiftQ (K^2)) < 0.105 := by
  by_cases he : (modalHeight n:ℤ) = guess (K^2) n
  · have hu : (low n:ℝ)-K^2*n-shiftQ (K^2) ≤ 0 := by linarith only [(low_test hk hm hn).mp he]
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu).trans_lt (by norm_num)
  rw [low_eq]
  exact (Gaps.bad_residual hk hm ⟨hn,mt (Local.pass_iff hn _).mp he⟩).2

lemma replicate {i : ℕ} (hi : 1 ≤ i) (he : K^2*i+shiftQ (K^2) < (low i:ℝ)) :
    ∃ j : ℕ, i < j ∧ (chord i j:ℝ) ≤ K^2 := by
  let δ := (low i:ℝ)-K^2*i-shiftQ (K^2)
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  rw [div_lt_iff₀ hd] at hN
  have hit : ∃ j a : ℕ, N+i < j ∧ shiftQ (K^2)+δ/2 < ((a:ℝ)+2)^2-K^2*j ∧
      ((a:ℝ)+2)^2-K^2*j ≤ shiftQ (K^2)+δ := by
    by_cases hs : Irrational (K^2)
    · obtain ⟨j,a,hj,ha,hb⟩ := gap_hits (sq_pos_of_pos hk) hs
        (show shiftQ (K^2)+δ/2 < shiftQ (K^2)+δ by linarith) (N+i+1)
      exact ⟨j,a,hj,ha,hb.le⟩
    · obtain ⟨j,a,hj,ha⟩ := rational_repeat (sq_pos_of_pos hk) hs i (modalHeight i-1) (N+i)
      rw [Nat.cast_sub (mode_spec i hi).1, Nat.cast_one] at ha
      have hw : ((a:ℝ)+2)^2-K^2*j = shiftQ (K^2)+δ := by
        unfold δ
        rw [low_cast]
        linarith only [ha]
      exact ⟨j,a,hj,by linarith,hw.le⟩
  obtain ⟨j,a,hj,ha,hb⟩ := hit
  have hij : i < j := by omega
  have hp : (N:ℝ) < j := by exact_mod_cast (show N < j by omega)
  have hw : (low j:ℝ) < ((a:ℝ)+2)^2 := by
    by_contra! h
    have hf : δ/2 < (low j:ℝ)-K^2*j-shiftQ (K^2) := by linarith only [ha,h]
    linarith only [low_error hk hm (by omega : 1 ≤ j), hN,
      mul_lt_mul_of_pos_right hp hd, mul_le_mul_of_nonneg_left hf.le (Nat.cast_nonneg (α := ℝ) j)]
  have ht := square_between (L := a+2) (n := j) (by push_cast; exact hw)
  push_cast at ht
  refine ⟨j,hij,?_⟩
  rw [chord_cast,div_le_iff₀ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast hij))]
  unfold δ at hb
  linarith only [ht,hb]

theorem strict_chords :
    H3 ↔ ∀ i j : ℕ, 1 ≤ i → i < j → K^2 < (chord i j:ℝ) := by
  rw [Envelope.exact_prediction hk hm]
  constructor
  · intro ht i j hi hij
    rw [chord_cast,lt_div_iff₀ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast hij))]
    linarith only [(low_test hk hm hi).mp (ht i hi),high_gt hk hm (hi.trans hij.le)]
  · intro ht i hi
    rw [low_test hk hm hi]
    by_contra! he
    obtain ⟨j,hj,h⟩ := replicate hk hm hi he
    exact (ht i j hi hj).not_ge h

lemma high_near (N : ℕ) : ∃ j : ℕ, N+1 < j ∧ (high j:ℝ) ≤ K^2*j+10 := by
  let h := N+4
  have hh : 1 ≤ h := by unfold h; omega
  let b := boundary (K^2) (shiftQ (K^2)) h
  let j := b-2
  have hs := sq_pos_of_pos hk
  have ht := shift_range hk hm
  have hb : h < b := boundary_above hs (scale_bounds hk hm).2 ht.2 _ hh
  have hj : N+1 < j := by unfold j h at *; omega
  have he : j+2 = b := by unfold h j at *; omega
  have hq : 0 < shiftQ (K^2) := by linarith
  have hl : ¬boundary (K^2) (shiftQ (K^2)) h ≤ j+1 := by change ¬b ≤ j+1; omega
  rw [floor_boundary hs _ _ (by positivity)] at hl
  change ¬ (h:ℤ) < guess (K^2) (j+1) at hl
  have hu := (all_rows hk hm j (by omega)).2
  have hm' : modalHeight j ≤ h := by omega
  have hw : (high j:ℝ) ≤ ((h:ℝ)+2)^2 := by rw [high_cast]; gcongr
  have ht' : ((h:ℝ)+2)^2 ≤ K^2*((j+2:ℕ):ℝ)+shiftQ (K^2) :=
    (boundary_le hs _ _).mp he.ge
  push_cast at ht'
  exact ⟨j,hj,by linarith only [hw,ht',ht.2,(scale_bounds hk hm).2]⟩

lemma anchored_gt {j : ℕ} (hj : 1 < j) : K^2 < (chord 1 j:ℝ) := by
  rw [chord_cast,lt_div_iff₀ (sub_pos.mpr (show ((1:ℕ):ℝ) < j by exact_mod_cast hj))]
  have hl := (low_test hk hm (le_refl 1)).mp (Lattice.certified_200 hk hm 1 le_rfl (by norm_num)).2
  linarith only [hl,high_gt hk hm hj.le]

lemma anchored_lt {x : ℚ} (hx : K^2 < (x:ℝ)) :
    ∃ j : ℕ, 1 < j ∧ chord 1 j < x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (14/((x:ℝ)-K^2))
  rw [div_lt_iff₀ (by linarith)] at hN
  obtain ⟨j,hj,hu⟩ := high_near hk hm N
  have hp : 1 < j := by omega
  have hv : (N:ℝ)+1 < j := by exact_mod_cast hj
  refine ⟨j,hp,?_⟩
  rw [← Rat.cast_lt (K := ℝ),chord_cast,div_lt_iff₀
    (sub_pos.mpr (show ((1:ℕ):ℝ) < j by exact_mod_cast hp))]
  rw [Nat.cast_one]
  linarith only [hN,hu,(scale_bounds hk hm).2,Nat.cast_nonneg (α := ℝ) (low 1),
    mul_lt_mul_of_pos_right hv (sub_pos.mpr hx)]

def Anchor : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → ∃ t : ℕ, 1 < t ∧ chord 1 t < chord i j

omit hk hm in
theorem anchor_criterion : H3 ↔ Anchor := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  rw [strict_chords hk hm]
  refine ⟨fun h i j hi hj => anchored_lt hk hm (h i j hi hj),?_⟩
  intro h i j hi hj
  obtain ⟨t,ht,he⟩ := h i j hi hj
  exact (anchored_gt hk hm ht).trans (by exact_mod_cast he)

lemma bounded_pairs {x : ℚ} (hx : (x:ℝ) < K^2) :
    ∃ N : ℕ, ∀ i j : ℕ, 1 ≤ i → i < j → chord i j ≤ x → i < N ∧ j < N := by
  let ε := K^2-(x:ℝ)
  have he : 0 < ε := sub_pos.mpr hx
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  rw [div_lt_iff₀ he] at hN
  refine ⟨2*N,?_⟩
  intro i j hi hij h
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hij)
  have ht : (chord i j:ℝ) ≤ (x:ℝ) := by exact_mod_cast h
  rw [chord_cast,div_le_iff₀ (by linarith)] at ht
  have hw : ((j:ℝ)-i)*ε < (low i:ℝ)-K^2*i-shiftQ (K^2) := by
    unfold ε
    linarith only [ht,high_gt hk hm (hi.trans hij.le)]
  have hprod : ((i:ℝ)*(j-i:ℝ))*ε < 1 := by
    linarith only [low_error hk hm hi,
      mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg (α := ℝ) i)]
  have hp : (i:ℝ)*(j-i:ℝ) < N := lt_of_mul_lt_mul_right (hprod.trans hN) he.le
  have h₁ : (i:ℝ) < N := lt_of_le_of_lt
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)) hp
  have h₂ : (j:ℝ)-i < N := lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) hi') hp
  constructor
  · exact_mod_cast (show (i:ℝ) < 2*N by linarith)
  · exact_mod_cast (show (j:ℝ) < 2*N by linarith)

def Improve : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → ∃ u v : ℕ, 1 ≤ u ∧ u < v ∧ chord u v < chord i j

omit hk hm in
theorem no_minimum : H3 ↔ Improve := by
  refine ⟨fun ht i j hi hj => ?_,?_⟩
  · obtain ⟨v,hv,h⟩ := anchor_criterion.mp ht i j hi hj
    exact ⟨1,v,le_rfl,hv,h⟩
  intro ht
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  rw [strict_chords hk hm]
  intro i j hi hj
  by_contra! h
  obtain ⟨a,b,ha,hb,hab⟩ := ht i j hi hj
  have he : (chord a b:ℝ) < K^2 :=
    lt_of_lt_of_le (by exact_mod_cast hab : (chord a b:ℝ) < (chord i j:ℝ)) h
  obtain ⟨N,hn⟩ := bounded_pairs hk hm he
  let T := ((range N) ×ˢ (range N)).filter
    (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ p.1 < p.2 ∧ chord p.1 p.2 ≤ chord a b)
  have mem (u v : ℕ) (hu : 1 ≤ u) (hv : u < v) (hh : chord u v ≤ chord a b) :
      (u,v) ∈ T := by
    obtain ⟨h₁,h₂⟩ := hn u v hu hv hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr h₁,mem_range.mpr h₂⟩,hu,hv,hh⟩
  obtain ⟨⟨u,v⟩,huv,hmin⟩ := T.exists_min_image (fun p => chord p.1 p.2)
    ⟨_,mem a b ha hb le_rfl⟩
  obtain ⟨hu,hv,hv'⟩ := (mem_filter.mp huv).2
  obtain ⟨x,y,hx,hy,hxy⟩ := ht u v hu hv
  exact hxy.not_ge (hmin (x,y) (mem x y hx hy (hxy.le.trans hv')))

end
end HeightSwitch.Chords

end

section
open OMA.S_oeis_a259899 Real
namespace HeightSwitch.Dual
open _root_.HeightSwitch.Wide.Bounds _root_.HeightSwitch.Wide.Lattice

def D : ℕ := (10^73)^7
def H : ℕ := (10^128)^16

structure Triple where
  m : ℤ
  p : ℤ
  b : ℤ
def V0 : Triple := ⟨59275562620642328033954316308213239398485303840068603878699555202685183127812283899328612049604334134868227079430642532789102854048253947346432177423997481474544469685588089789022474189580650925529808441257466990543746083328093479897828809705108060197455020913556738820006143864577015294618439203597125094345727579180054262045019999660171609587441020421327895435846325418993177535330071935520029600896994724701540371102984564568978161919271934147593761437349986216116060876317972769700579916223008658698320482480960409067899288083860161603734901594787023893735954461365870355099622885205524156469463964384315569356662181597418382382717537254833309923306984028965752881260501774140949287912937520253529994787435325475300541815082068194956278791440664178450380741001492384050374463805385083659990974782774867267497321275414001299701899903428544560949633919322434340682335741290091666129468059078675821277590453259581280192193104702420564553497485995014935973997773794433488103189382202204286685581182203023324241096202561244311363691419425814291848197372608493021512308909642707712613857758105665604138950960687054409392287672037279940092622726655702337032040460888879828097316779524953493131624554541451618133730935386280726781878679709992947264675981217888289026061784794442136901862213054467903304898789890394405989230102747527714244789253799870507961901841869948108431916033200083809578985425161560829836667127682317947930561375539871041208144837065198450024662429991041913708950147903499371912545275426036550777967786375924257835134201128179604472144991579882468656002981473433585363517630796717911778283113908059261413136689479114319989723044378653668599215259833941359654718312600638748872238149495479273159244674181169121485603167245993460509702984208065940777424428293794075339145195517711491669289903948082862114629649588341636995081917697395507992144202759423519210419742560525629080345292205730425282823526434303674889391913489700458137680816784703662756466286788571369522646076859027610717309567703068787457390571590421403024905491845,
  158856721229925187468215922958086444198600551482690326426199550976273242286421486435581720297679726604554654618637549688391928511393474605362798880109416959401301050477102054520735985563334932779551167008637913712387253292816667657513331453018517765228571770152333326112272772898124005750710453996131470068035233680655747047072712269306290628912996644884302797118201153236766631665136461652263578321360788649393895568321379987207169673658608154612826288120700847213617383784412554127922147659725978054758151161658971410098392089492697819585735671388668939044311528633789336253019293498224636173406343051036189429931073412802681005397445136999743475547850452738409624115855778050403322734681225540556199888528399393318793685786692546578122713189349797458745549258708882861444765111555715904676041720773559977183512821101028840942299596373353907362326765355782312273707717332819933746486757238060747189996780293315929584147608503225116886387725362482169676529692803744458213564982313670341713929668699731722418798366039803792916864464476617908118912775214498654714551749867229405668455020485688356074085655163932504609701807677371452499566668066458730506425425461924354829663611131531559667103541160786516731460751515839684961406711048926308789864162689432425886313616703197385889086560364923449405533673828888469172437899149671166986598884077215362592189514249719571863143441238135008393245575953633319495042495300471221054453092415724809430075470981233453815511908669707040267671773902465851104581457097444165891347677166802312368698204649009016512496149293968674490318094552799048869758433059004539845914803546150388628331250248376879931662445710302955986997964487878284493264690644113932660060119053662210016981510817996667493991107922584317011459718309085357480706564276110110544973990655721018534758153700439169584438893430302311818135406355303570561678516280167975437771111174282779655700093516832355695643749412919091748891567162332960250591257782304128447482028842168817384607182360632964180602934787530117155234230237260911381013512990093,
  852006727478046813219792726079355462210364092695576020225932778294933337360955048560579769565078802027726380178770553051667384002683595879699426809260925479195173778981713265693660021661607476978104851928835818281670540788629492892649999376897127476106271307634034694883959490640030859058232039245055906989916465892161638853415370036595578368796595694716361802545202047344106068095305513891553812459504784093584365453970494436860070454514376924914021442576209007526696707660440245291257924050711760532512584633216447155200419674406878736915776133083438361129241190026805029748378764996891440856668218578360465999200229335795574592445102168150890768497777396004165346982036396732994037458036573103911650796008569547539180725555367735241918022746717649452920210057406459961432734042037927514353396647985414012015086701737329864017183388166888131935182696704109497416928273323050163296999194669224583522421202506397301223805339407998548542517926172576244861560509524900547809115898256096595752718310181174741176713504002283516772880294365836087258609503689403139550111102176372328448681473287142556839771205815374293268459100041439420475366910043477404925790749877964894177429815277740198973934011402449530147815501576213160632515921245093662301926502280239040562761061002911702078083920521615762179845469843449134462676521397547246559301706793053335034680283888287991769872273080672425038998218297660662352055913571865179304129355169574526094085463290495064425946623391307862733044475911448193825685826564822144787280401811837619936051474331402006740607941174024344175991587689402112485561474194508889311361717937919339097966736968743548634241732327738002447714917163191433256466180122714191390515828656912775707593919456103683532207874216323074620880594343525585579876817489105456872083868262391349876151404923481677355154866700727774481463170220479642839343495365484355156917949621202434082863119361028058220092196109639303569362266433242045890606008765347349624150728080203130345813545784213332573374652816385460256149179025391542295895739169103⟩
def V1 : Triple := ⟨2409887503489065737543435948355320124533405793528774380394938460207722865615838351490680687125906018111801876029400356338725447838763438285025359134186822457467513864635411512845396705316433280331067939505976221769836841473485446623908469719368553573842253902869366527007982285243905861291384269571613116040300703924835352902187357712031329415961890856736291628231136459707046326825807135106362436224118298329563193233022581135537934575077278881499319767708428892284837786223683960107052104020638938040328585123497557091399109198743888441909542369974595512932224887408830662387424322929279818004834645491956340013741763464072112091344151669229029813236788376165301842079087742209668266488672818820228070560789654155975652372937298144273274419167406916416927508742264944503094114181627686595296438241884231296328162358473808159405776113191186377099563549501639246938124256191375904871255206676136135204491821339810925450366039680700256395793553546298313826993161925691061116207397482663156302757123720691475541577797935253771014196805579908751589215037801282102727136176300683291092341270569153806908854630355187132987293437649765377733042800992361488449680318281800413251903904697167064387649827544457778382517028820489809974323115886461749034560144895759940460189566244593755020943550118411736196643162839842433650143256591702658486222968287590246662431874882180967995356210818123532783211069577723183120199342746660754287784907649238761849090151648229606906053682009794282859268661078369300721582309807129138629249951233323573211354191476254933381592865154126162694748437154268996320757812806200350638090911969925343864564615397188267852966806620235366606111654586546548326771887849871715548245522604634564401476044949697792144780270694153932041400598375584256218779664278222088472826500623868464394740454634937472195068921327871950688335136359818560653739952639258561961207707631205409945665424588489480038681081217296086806948212150904168051337027717812813729598668447151141898933459494490850415017475391968227909983764113074611171649839173041,
  6458425874205467818846204971566505239120183615835700673776764279801600508448260662810217792622064478732949147388260330542158665623310478555940119223911848985868896162394751467325995094015176375615406137697236010674146211264444633751519263992075947159081058782331437516525281993037990381341514821487844132449794790744006640797965511172063486008230761729610482462550918869920817345303060772775516778430987144016041982584219154612517398780470838079638785027386226821569862146634179591556167547360538309628433754056092917609893773417034428206736817105452762805046658118663250662950242034348043113933935603670355558750291064329867243149464962927408859964489840503849942954342174175841110282045224410454336261420642086275288368094284493984969815093903560787218359547169494708358128248378674436198439935345084116429121785423572831556985548768785669770301761552446754731818696720466121725232781107703564998573019564508566554285407678413009389723044298902620736210982168123120074396071396085048413187338728139303147940929185330760546858223126446820280327684718205654798699514687316768561832496787002190354588280222474923434628538868847098343025396602068304068757912902336861993865819611419839095716911855863072722200665984072760516020070149490541633613279008665283145679494726298860369314240405288219210241530524023926266169857546988972396611518026911137976923351042929432285846592724094660925112854609984881489259313035494655941490086383297762207183451140641284734568196883015329668687071454847074316436551460194957135081564010974766403427955166022548144611104704327308331188343728138902283884330417423870002841301405069482864157212656150003441628556559754619049182081147987931909218360555809482410856935897521518726192370026226340974332691245477192492263906039076838143373565342316033910897046024774982015669885915175584192955044868400233686154123823132644280494763772892115138318219495784122057343077200413533587020065198891920449969054145679731050546629574556717440250594429980215123250984288614670605289238686803775739310266996281437342462153438233667,
  34638901339131810389855930357206575195590767887264057199740990297698225702996844570996450014752763031456168442787454648981183714941992241870617230143590131219315086479254939506312501867602744780507726217291874892243854652968139871360318262374314887590198279738830306880875461711995679073811440665931462487016911853162793917351045861468735520476276647201396244900972209917333899681479276474192914377538111003976146687769581537979857518181189697582867702988451071433628026552964554870104503958842888473844610942381905702568371181472631659092053442044910187973640250448892634343865322032137962475219411199635944412542957534609161088313459236388594225532899450197823011103913062438944532226003383348941698285421846291949249411911045254034688519295955882925271541300134928796711122457626132466338713962298338181274990630877281701864093902761054521753949557745131881921677439257103481401995253016283254460575606866036239674447487718313311835492090134907654823617451835523158758310331988004878820998086249552510976554330698531212549518833826304091136853282638849102318686028908805092234380740746064762454290093797472762063856103358584295195601864366587336475569055844663894555047196560150220432790131624731280698791809271810863395212253013014245729097413099955806557033459856192888142005596222374552813163643643356230258744415847150032225984144810187202451373715413120887546758163652646072710557818190836111144012450753273975960990467900563143992366105174963730453867129143373823955561580366189729266427975060651241401516817922753873908052667192125363025506768196466921761320776472919482777253467335273730035826874437117816118046027061081844635170365210245688361559235021522665415929304688872829511845337134574964902173626056915940158544601818499625044647642603663600313509202617337616815056715717504015592898140043591288949028160353321778240579285952218480629024798388169832057233985384217043037754562472660486942045279428728114231656060830837415803998713167371398774568985253315361711264989088515899962784425368863348240103545693943583122028401126668880⟩

def Checked (t : Triple) : Prop :=
  0 < t.m ∧ 100*t.m ≤ 34*H ∧
  -(61*S) ≤ 100*(D:ℤ)^3*(t.m*betweenS.lo-t.p*S) ∧
  100*(D:ℤ)^3*(t.m*betweenS.hi-t.p*S) ≤ 61*S ∧
  -(51*S) ≤ 100*D*(4*t.m*leftQ.lo-t.b*S) ∧
  100*D*(4*t.m*rightQ.hi-t.b*S) ≤ 51*S

instance (t : Triple) : Decidable (Checked t) := by unfold Checked; infer_instance

theorem triples :
    Checked V0 ∧ Checked V1 ∧ V1.m*V0.p < V0.m*V1.p ∧ V0.b*V1.p < V1.b*V0.p := by
  decide +kernel

noncomputable section
lemma largeD : (100:ℝ) ≤ D := by norm_num [D]
lemma largeH : (100:ℝ)*D ≤ H := by norm_num [H,D]
lemma dpos : (0:ℝ) < D := lt_of_lt_of_le (by norm_num) largeD
lemma hpos : (0:ℝ) < H := lt_of_lt_of_le (mul_pos (by norm_num) dpos) largeH

lemma use_box {t a b l u e w : ℝ} (h : l ≤ t*S ∧ t*S ≤ u)
    (ha : 0 ≤ a) (hw : 0 ≤ w)
    (hl : -(e*S) ≤ 100*w*(a*l-b*S)) (hr : 100*w*(a*u-b*S) ≤ e*S) :
    w*|a*t-b| ≤ e/100 := by
  rw [← abs_of_nonneg hw,← abs_mul,abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hl,mul_le_mul_of_nonneg_left h.1 (mul_nonneg hw ha)]
  · apply le_of_mul_le_mul_right _ S_pos
    linarith only [hr,mul_le_mul_of_nonneg_left h.2 (mul_nonneg hw ha)]

lemma approx {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {t : Triple} (h : Checked t) :
    0 ≤ (t.m:ℝ) ∧ (t.m:ℝ) ≤ 0.34*H ∧
    (D:ℝ)^3*|t.m*K^2-t.p| ≤ 0.61 ∧
    (D:ℝ)*|4*t.m*shiftQ (K^2)-t.b| ≤ 0.51 := by
  obtain ⟨hs,hq⟩ := fine_bounds hk hm
  obtain ⟨ht,h₁,h₂,h₃,h₄,h₅⟩ := h
  have ha : (0:ℝ) ≤ t.m := by exact_mod_cast ht.le
  have hb : 100*(t.m:ℝ) ≤ 34*H := by exact_mod_cast h₁
  refine ⟨ha,by linarith only [hb],?_,?_⟩
  · have hy := use_box (b := (t.p:ℝ)) (e := 61) (w := (D:ℝ)^3) hs ha (by positivity)
      (by exact_mod_cast h₂) (by exact_mod_cast h₃)
    linarith only [hy]
  · have hy := use_box (a := 4*t.m) (b := (t.b:ℝ)) (e := 51) (w := (D:ℝ)) hq
      (by positivity) (by positivity) (by exact_mod_cast h₄) (by exact_mod_cast h₅)
    linarith only [hy]

lemma z_bound {s q d z : ℝ} (hs : 8/3 ≤ s) (hq : 3 ≤ q) (hq' : q ≤ 4)
    (hd : 0 < d) (hd' : d ≤ D)
    (he : 2*(H:ℝ)*|d^3-4*d*q-s*z| ≤ 1) : |z| ≤ 0.4*(D:ℝ)^3 := by
  have hH : 1 ≤ 2*(H:ℝ) := by linarith only [largeD,largeH]
  have hf := abs_le.mp ((le_mul_of_one_le_left (abs_nonneg _) hH).trans he)
  have h₁ := pow_le_pow_left₀ hd.le hd' 3
  have h₂ : 4*d*q ≤ 16*D := by linarith only [hd',mul_le_mul_of_nonneg_left hq' hd.le]
  have h₃ : 100*(D:ℝ) ≤ (D:ℝ)^3 := by
    have h : 100 ≤ (D:ℝ)^2 := by nlinarith [largeD]
    linarith only [mul_le_mul_of_nonneg_left h dpos.le]
  have hz : |s*z| ≤ (8/3)*(0.4*(D:ℝ)^3) := by
    rw [abs_le]
    constructor <;> linarith only [hf,h₁,h₂,h₃,largeD,pow_pos hd 3,
      mul_pos hd (show 0 < q by linarith)]
  rw [abs_mul,abs_of_pos (by linarith : 0 < s)] at hz
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right hs (abs_nonneg z)).trans hz) (by norm_num : (0:ℝ)<8/3)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma integral {d z : ℤ} {t : Triple} (ht : Checked t)
    (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) :
    t.m*d^3-t.b*d-t.p*z = 0 := by
  obtain ⟨ha,hb,hc,hf⟩ := approx hk hm ht
  obtain ⟨hl,hu⟩ := shift_range hk hm
  have hz := z_bound (scale_refined hk hm).1 hl hu hd hd' he
  let e := (d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z
  let g := 4*(t.m:ℝ)*shiftQ (K^2)-t.b
  let f := t.m*K^2-(t.p:ℝ)
  have h₁ : |t.m*e| ≤ 0.17 := by
    rw [abs_mul,abs_of_nonneg ha]
    have he' : 2*(H:ℝ)*|e| ≤ 1 := he
    linarith only [he',mul_le_mul_of_nonneg_right hb (abs_nonneg e)]
  have h₂ : |(d:ℝ)*g| ≤ 0.51 := by
    rw [abs_mul,abs_of_pos hd]
    exact (mul_le_mul_of_nonneg_right hd' (abs_nonneg g)).trans hf
  have h₃ : |(z:ℝ)*f| ≤ 0.4*0.61 := by
    rw [abs_mul]
    have hv : (D:ℝ)^3 * |f| ≤ 0.61 := hc
    linarith only [mul_le_mul_of_nonneg_right hz (abs_nonneg f),hv]
  have hw : |(t.m:ℝ)*d^3-t.b*d-t.p*z| < 1 := by
    rw [show (t.m:ℝ)*d^3-t.b*d-t.p*z = t.m*e + d*g + z*f by unfold e f g; ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [h₁,h₂,h₃,abs_add_le ((t.m:ℝ)*e) (d*g)]
  have hw' : |t.m*d^3-t.b*d-t.p*z| < 1 := by exact_mod_cast hw
  rw [abs_lt] at hw'
  omega

lemma exclude {d z : ℤ} (hd : 0 < (d:ℝ)) (hd' : (d:ℝ) ≤ D)
    (he : 2*(H:ℝ)*|(d:ℝ)^3-4*d*shiftQ (K^2)-K^2*z| ≤ 1) : False := by
  obtain ⟨v,w,hp,hq⟩ := triples
  have ha := integral hk hm v hd hd' he
  have hb := integral hk hm w hd hd' he
  have hr : 0 < d := by exact_mod_cast hd
  have ht : (V0.m*V1.p-V1.m*V0.p)*d^3 + (V1.b*V0.p-V0.b*V1.p)*d = 0 := by
    linear_combination V1.p*ha - V0.p*hb
  exact (ne_of_gt (add_pos (mul_pos (sub_pos.mpr hp) (pow_pos hr 3))
    (mul_pos (sub_pos.mpr hq) hr))) ht

omit hk hm in
lemma two_terms {L d x y : ℝ} (hl : 1.8*H ≤ L) (hd : 0 < d) (hd' : d ≤ D)
    (hx : 0 < x ∧ L^2*x < 1/3) (hy : 0 < y ∧ (L+d)^2*y < 1/3) :
    2*(H:ℝ)*|(2*L+3*d)*x-(2*L-d)*y| ≤ 1 := by
  have hH := hpos
  have hp : 0 < L := lt_of_lt_of_le (mul_pos (by norm_num) hpos) hl
  have ht : 6*d ≤ L := by linarith only [largeH,hl,hd',hd]
  have ha : 2*(H:ℝ)*(2*L+3*d) ≤ 3*L^2 := by
    have h := mul_le_mul (show 2*(H:ℝ) ≤ 10/9*L by linarith) (show 2*L+3*d ≤ 5/2*L by linarith)
      (by positivity) (by positivity)
    linarith only [h,sq_nonneg L]
  have hb : 2*(H:ℝ)*(2*L-d) ≤ 3*(L+d)^2 := by
    nlinarith [mul_pos hpos hd]
  rw [← abs_of_nonneg (show 0 ≤ 2*(H:ℝ) by positivity),← abs_mul, abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb hy.1.le,hy.2,
      mul_pos (show 0 < 2*(H:ℝ)*(2*L+3*d) by positivity) hx.1]
  · linarith only [mul_le_mul_of_nonneg_right ha hx.1.le,hx.2,
      mul_nonneg (mul_nonneg (show 0 ≤ 2*(H:ℝ) by positivity)
        (show 0 ≤ 2*L-d by linarith)) hy.1.le]

def Close (s : ℝ) (n L : ℕ) : Prop :=
  1.8*H ≤ (L:ℝ) ∧ 0 < (L:ℝ)^2-s*n-shiftQ s ∧
    (L:ℝ)^2*((L:ℝ)^2-s*n-shiftQ s) < 1/3

lemma spacing {n m L J : ℕ} (hn : Close (K^2) n L)
    (hm' : Close (K^2) m J) (hle : L < J) : L + D < J := by
  by_contra! hh
  let d : ℤ := (J:ℤ)-L
  let z : ℤ := (2*L+3*d)*n-(2*L-d)*m
  have hd : 0 < (d:ℝ) := by
    have hf : 0 < d := by unfold d; omega
    exact_mod_cast hf
  have hu : (d:ℝ) ≤ D := by
    have hf : d ≤ D := by unfold d; omega
    exact_mod_cast hf
  have hj : (L:ℝ)+d = J := by unfold d; push_cast; ring
  have he := two_terms (L := L) (d := d) hn.1 hd hu hn.2
    (y := (J:ℝ)^2-K^2*m-shiftQ (K^2)) (by rw [hj]; exact hm'.2)
  apply exclude hk hm (z := z) hd hu
  convert! he using 3
  unfold z d
  push_cast
  ring

lemma close_of_bad {n : ℕ} (hn : Gaps.Bad (K^2) n) : Close (K^2) n (modalHeight n+1) := by
  let h := modalHeight n-1
  obtain ⟨⟨hh,_⟩,he⟩ := Isolation.miss_position hk hm hn.1 (mt (Local.pass_iff hn.1 _).mpr hn.2)
  change 18*10^99 < h+2 at hh
  change n = previous (K^2) h at he
  have hv : h+1 = modalHeight n := Nat.sub_add_cancel (mode_spec n hn.1).1
  have hu : grid (K^2) h < Threshold.cutoff 2 := by
    apply lt_of_not_ge
    intro hf
    have hl := (Threshold.sharp_late hk hm hh Threshold.tight_cert).2 hf
    rw [late_iff hk hm (by omega : 100 < h),← he,hv] at hl
    exact (mode_strict n h hn.1 (by omega) (by omega)).not_ge hl
  have hL : 18*(10^204)^10*10^7 < h+2 := by
    by_contra! hj
    have hb := grid_prefix hk hm h (by omega) (hj.trans_lt deep)
    exact hu.not_ge (Threshold.edge_bounds.1.le.trans hb)
  have hl : 1.8*H ≤ (↑(h+2:ℕ):ℝ) := by
    refine le_trans ?_ (Nat.cast_le.mpr hL.le)
    norm_num [H,D]
  have hr : 0 < residual (K^2) n h := by
    obtain ⟨_,hp,_,hr,_⟩ := grid_facts hk hm h (by omega)
    rw [he,hr]
    positivity
  have hy := (RationalTest.grid_cross hk hm (by omega : 2 ≤ h) he _).mpr hu
  rw [← hv]
  refine ⟨hl,?_,?_⟩
  · push_cast
    simpa only [add_assoc,one_add_one_eq_two,residual] using hr
  · have h' : K^2*Threshold.cutoff 2 < 1/3 := by
      linarith only [mul_le_mul_of_nonneg_left Threshold.edge_bounds.2.2.2.le (sq_nonneg K),
        (scale_bounds hk hm).2]
    push_cast
    simpa only [add_assoc,one_add_one_eq_two,residual] using hy.trans h'

theorem distinct_heights {n m : ℕ} (hn : Gaps.Bad (K^2) n)
    (hm' : Gaps.Bad (K^2) m) (hnm : n < m) :
    modalHeight n + 10^511 < modalHeight m := by
  have ht := mode_mono n m hn.1 hnm.le
  have hlt : modalHeight n < modalHeight m := by
    apply lt_of_le_of_ne ht
    intro h
    have hn' := (Isolation.miss_position hk hm hn.1 (mt (Local.pass_iff hn.1 _).mpr hn.2)).2
    have hm'' := (Isolation.miss_position hk hm hm'.1 (mt (Local.pass_iff hm'.1 _).mpr hm'.2)).2
    rw [h] at hn'
    exact hnm.ne (hn'.trans hm''.symm)
  have he := spacing hk hm (close_of_bad hk hm hn) (close_of_bad hk hm hm') (by omega)
  rw [show (10:ℕ)^511 = D by unfold D; rw [← pow_mul]]
  omega

end
end HeightSwitch.Dual

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.RowGap
open _root_.HeightSwitch.Wide.Bounds _root_.HeightSwitch.Wide.Lattice
open Chords

def T : ℕ := (10^128)^32
def P : ℕ := 28099879799872574329869622858056295590725956046461938662673927264019312959549301518855762843941878671817886823921346274270438619670018235484259678204078838663195063612439334007273595010928085183578978804144738944163834284344127396522094951352643782792343423572692769197862087125146541058990402220920993497473939259468045309157593023662795557427019563546672600697700487721890082214192828573099666584879634965133979838054621678713216196047564619526210922629206208197028907207652316193475163150455482200504982470771933019126879327866253707243726807904075341493511044590377423197908617839097265737894832057746062370032373875354480833578720971126801414268657314526828834454317811187818071502269890357034084492153180163947568679048535230404135859575596532430895219200292227619886075003961134103887311736745964522702234929137537544021563140820216326270215573964380731300414175645240260720516354697683124443999061916744695172655966219692636804840928086018123199982198366960056892160217743708540179226075251573043226708680701341834463669395150129624518649474933955475179535867788434986135714368716520247695795799956713688396339316286606765148550026256616611953218332711536203888938575731670597528934826652448709730420156267340853228156161078436909196262125607008187501012244193163691247574877673729412795043693352154077065643913203983385938371956776826209649966654612161609762002950154991574926094516053478591529693974201861044523856516538859080613647497536897473373408530256627650409270496840002793673501432009372625061973310382598039844949195762947219623280223709013662470480370335669060257789684199238748048126801122306178564683920120653651251094401373213212486912312458798734998165392949910444913577976274844446354078914210931197395214972860545937597361900058512473971022196154350514357967806194206145453856154280935302942779753833564191766203894186739724628117573224536526610382366547830530270756043323780058601321381837819698321837587172136551150279587861260138789497740475859842625154756067384360630612021355598282924555871432211475578284590259833956953787390233212303663004103963248011418208666474654212969832863232169738427909762314944756476105867981082838673241065709151509109459560914689364414954793707751583369644030753664604105557804677614455515224465167448982799754219419473216920724858086376721218528501476401102675046425025861325947746050511565261778038408084666616605516831686542661904122292754825148002090720573259029097059123308411052063226795288548038821226482728398129493615631958562755518468966397318752703142369167589148380855931222443470361821835725770750850669452601955842871993304810947283636199786152462841508551009111618920132193119903043422271100321061665891782435883602482766230290614067197010377558709605105602732308009183815768626172377131023911477370019559380243539963864448124311516384905497614394825266423104939677698437361938254049411954544939224076259880414842329430993045051969460697688371739820394768341093820894194615313730659680885108428293084198945016559943577553118945829175266520156797320915485172643237243069368639159043712455465577416722239067958363354544452328503827916291526293477592038687598251125689595807413069988634534064816223418431686826730972915746797764759654825958422952161243174635125143551683950218000816275508117063158986755392230620119212683299398281093154632142616916379509143637251530300938448539074375861449921990095642774753878055845510510454229264436252076368640952768752447170257339657166776943708232190499728520066189707909402079201464240454582707139922801845826609022155645973324586613351213184307856106528184554554189442927383003878759633352227733940737930202832892538954589258374594778996245775911686434347162109915474287094584361570384811064939529043920283449973679136478851072364042048844563132819922966204653645692338657960521406363315790260024868334051004136142697092443059597668664964316140094486974329828452774834950485326004560050936495232346699736988175982848021057355083352435225190205424260999271939663350492734824773923339721471577076013171601223187714882238234036636697173942065699126674363505722165244051907333179555476709
def M : ℕ := 10485147696703809204650777116787029015088485803160535422641505136177065692474515827948504001050868654257142826410884242395387073694542744854590569966833574358438785513874571334612568374315400462030660225913847886575328320046302937503777684040014575548779909866703093412040153784829904466198532984936452869280054469101947515729449312754876308462660403301221359494847007687113969163506484097486833807461798605506248320957899155575929819593312141493113239624441393626309775502413834004391593410526216465301461679851938450203233663644614379458263016237569074367567460766538086780206462570187219442917373406822709706524508136892138886408409622149392569323790803639603254314199667785711511624070421684111018484131512915616739855714439741502195918370398043100920420236784721259920164499074521623051985982108017331060468621986678080282022905447769915991868836247805267959172165677266154642911055716609275620456675754906375907937863476523684483077114450823270607689569283634376528244096998028603485965297246266207178246056662325303236570266979745932544840252392463210388988125440352463106590577363761286674355149912150149179946309763574979324484455201637035832631331514252912877242513464640850882231190543567551978468905326791376850307325253007571226492887851324495457361982952613924420079873850216643872920076255007816572374975371000466071747610226187797524411710106513472344570782039741152800646312105531208576883721361613059455354500931243849510368799046631998727972842024655748392593275782844755931328134250134412828283903830345058023957965714211587383125517257404634408149246467093893534368357040672935350676371267794488689397078341461749029145289403213024369058734853301750963355338669034269201678528712541015746952734581562787608297528323264004082544278189214343061966750732384416466970983768115153067601249778029376957657617700623929865333132528769789717567585059878048606071228977163687710223252819966688096731206289823128837302427981739598708500082778145379968851035320825264321544160496555197502000748582244624702927308448183077067877067129551289901594086521993867798509292268434750064927696700727123792657306721100682942162597035819089849372757205762806000233075938085398468435134290958953549228759091852936245790129748297691359447546228198610555932163951314553517137423617205888710632788171271185175078301458258090966934133571933866465119482360020564967096420685270117914374884315156617872588969465116624894686209784834349713212661433966487470924971527846829303781577792819935252778146143057607333181335560171171369147085867730338663541315049476580524656452243433627362919201405241163399419312219865682918152523541731091045626174424508294494306314926702719670322705583126838898712373095379030407663884891703783498927589447349706411432494341882075560471316732248166650191655967595597303423377407831980019434061872427026836057614166390015923533084079253438265657377004895293027235189963029959058534188086228557528697909449002156604925301917666816774597788839560972558040945050283717988887500590477743355680188172440959470736679917517173145921462814811497567265767552394754334302625416020484153532898958900114398333259499102532510270985245890683116571428508289516244207617554391345938824984530598607377359772563728652749699140647189759643395659294650613989853381410791985960378512777565572314933433754926805167507516783187591823041005097913139330745615637855044739394733733684007277314438447467672994747374578523627441261004182381405744869204017218953531572522926070467673515285140371453660100457943847455588710456693480735745538427696424515713617901133426683710104821241896087438609085831263850751242855942393374878446527301470190433542938736515262089371548051042210069642382658628633024731160685242976501162851512334360976414497027828822573647082133156976962087477179688062673986754380067646212353153944912314008947619624049913496646327818229135224749852005397916024876082397583459543999748983023611534273595552716206329142318331391081448582958668179429483370374993456464062013300858772754385450167519468204512957361012211438189457427152936947180983659745520606274777820603284172050358139316951

set_option maxRecDepth 200000 in
lemma good : T < M ∧ M < 2*T ∧ M.Coprime P ∧
    -(32*(S:ℤ)) < 100*(T:ℤ)*((M:ℤ)*betweenS.lo-P*S) ∧
    100*(T:ℤ)*((M:ℤ)*betweenS.hi-P*S) < 32*S := by decide +kernel

noncomputable section
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma bound : 100*(T:ℝ)*|(M:ℝ)*K^2-P| < 32 := by
  obtain ⟨hl,hr⟩ := (fine_bounds hk hm).1
  obtain ⟨_,_,_,h₁,h₂⟩ := good
  have h₃ : -(32*(S:ℝ)) < 100*(T:ℝ)*((M:ℝ)*betweenS.lo-P*S) := by exact_mod_cast h₁
  have h₄ : 100*(T:ℝ)*((M:ℝ)*betweenS.hi-P*S) < 32*S := by exact_mod_cast h₂
  rw [← abs_of_nonneg (by positivity : 0 ≤ 100*(T:ℝ)),← abs_mul,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [h₃,mul_le_mul_of_nonneg_left hl (show 0 ≤ (T:ℝ)*M by positivity)]
  · apply lt_of_mul_lt_mul_right _ S_pos.le
    linarith only [h₄,mul_le_mul_of_nonneg_left hr (show 0 ≤ (T:ℝ)*M by positivity)]

lemma lower_bound {d : ℕ} (hd : 0 < d) (hd' : d ≤ T) (z : ℤ) :
    0.3 < (T:ℝ)*|K^2*d-z| := by
  by_contra! he
  have h1 : (M:ℝ) < 2*T := by exact_mod_cast good.2.1
  have h2 : (d:ℝ) ≤ T := by exact_mod_cast hd'
  have h₃ : |(P:ℝ)*d-M*z| < 1 := by
    rw [show (P:ℝ)*d-M*z = M*(K^2*d-z)-d*(M*K^2-P) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) M),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    linarith only [he,bound hk hm,mul_le_mul_of_nonneg_right h1.le (abs_nonneg (K^2*d-z)),
      mul_le_mul_of_nonneg_right h2 (abs_nonneg (M*K^2-P))]
  have h₄ : |(P:ℤ)*d-M*z| < 1 := by exact_mod_cast h₃
  rw [abs_lt] at h₄
  have hv : M ∣ P*d := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul]
    exact ⟨z,by omega⟩
  have hu := Nat.le_of_dvd hd (good.2.2.1.dvd_of_dvd_mul_left hv)
  exact good.1.not_ge (hu.trans hd')

lemma small {i : ℕ} (hi : Gaps.Bad (K^2) i) :
    0 < (T:ℝ)*Gaps.R (K^2) i ∧ (T:ℝ)*Gaps.R (K^2) i < 0.105 := by
  have hT : T < i := by
    by_contra! h
    exact hi.2 ((Local.pass_iff hi.1 _).mpr (certified_4096 hk hm i hi.1 h).2)
  have h : (T:ℝ) < i := by exact_mod_cast hT
  obtain ⟨hl,hu⟩ := Gaps.bad_residual hk hm hi
  exact ⟨mul_pos (by unfold T; positivity) hl,(mul_lt_mul_of_pos_right h hl).trans hu⟩

theorem separation {i j : ℕ} (hi : Gaps.Bad (K^2) i) (hj : Gaps.Bad (K^2) j) (hij : i < j) :
    i + 10^4096 < j := by
  have ht : (10:ℕ)^4096 = T := by unfold T; rw [← pow_mul]
  rw [ht]
  by_contra! h
  have hl := lower_bound hk hm (by omega : 0 < j-i) (by omega) (Gaps.A j-Gaps.A i)
  rw [Nat.cast_sub hij.le, Int.cast_sub,
    show K^2*((j:ℝ)-i)-((Gaps.A j:ℝ)-Gaps.A i) = Gaps.R (K^2) i - Gaps.R (K^2) j by
      unfold Gaps.R; ring,← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) T),← abs_mul,lt_abs] at hl
  rcases hl with h₁|h₁ <;> linarith only [h₁,small hk hm hi,small hk hm hj]

theorem strict_short {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hu : j ≤ i+10^4096) :
    K^2 < (chord i j : ℝ) := by
  have ht : (10:ℕ)^4096 = T := by unfold T; rw [← pow_mul]
  rw [ht] at hu
  rw [chord_cast,lt_div_iff₀ (sub_pos.mpr (show (i:ℝ) < j by exact_mod_cast hij))]
  have hv := high_gt hk hm (hi.trans hij.le)
  by_contra! h
  have hw : (K^2*i+shiftQ (K^2)) < low i := by linarith only [hv,h]
  have hb : Gaps.Bad (K^2) i := ⟨hi,
    mt ((low_test hk hm hi).mp ∘ (Local.pass_iff hi _).mp) hw.not_ge⟩
  have hl := lower_bound hk hm (by omega : 0 < j-i) (by omega) ((high j:ℤ)-low i)
  rw [Nat.cast_sub hij.le,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    abs_of_nonneg (by linarith only [h])] at hl
  have hs := (small hk hm hb).2
  rw [← low_eq] at hs
  linarith only [hs,hl,mul_le_mul_of_nonneg_left hv.le (Nat.cast_nonneg (α := ℝ) T)]

end
end HeightSwitch.RowGap

end

section
open Filter Topology
namespace HeightSwitch.Repeat
noncomputable section

def pt (x : Circle) (n : ℕ) : Circle × Circle := (n • x, n^2 • x)

lemma joint_return (x : Circle) (N : ℕ) :
    (0 : Circle × Circle) ∈ closure {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y} := by
  let S := {y | ∃ m : ℕ, N ≤ m ∧ pt x m = y}
  obtain ⟨f,hf,ht⟩ := circle_return x
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq (fun n => f n ^ 2 • x)
  have hf' := hf.comp hφ.tendsto_atTop
  have hy' : ((0,y) : Circle × Circle) ∈ closure S := by
    apply isClosed_closure.mem_of_tendsto ((ht.comp hφ.tendsto_atTop).prodMk_nhds hy)
    filter_upwards [hf'.eventually (eventually_ge_atTop N)] with i hi
    exact subset_closure ⟨f (φ i), hi, rfl⟩
  have hadd : Set.MapsTo (fun a => a + (0,y)) S (closure S) := by
    rintro _ ⟨m,hm,rfl⟩
    have hlim := (ht.comp hφ.tendsto_atTop).const_smul (2*m)
    have hsum := ((tendsto_const_nhds (x := m^2 • x)).add hlim).add hy
    rw [smul_zero, add_zero] at hsum
    have hfst := (tendsto_const_nhds (x := m • x)).add (ht.comp hφ.tendsto_atTop)
    apply isClosed_closure.mem_of_tendsto (hfst.prodMk_nhds hsum)
    refine Eventually.of_forall fun i => subset_closure ⟨m+f (φ i), by omega, ?_⟩
    dsimp [Function.comp,pt]
    rw [add_sq, add_smul,add_smul,add_smul,mul_smul (2*m)]
  have hadd' (a : Circle × Circle) (ha : a ∈ closure S) : a+(0,y) ∈ closure S := by
    simpa only [closure_closure, Pi.add_apply, id_eq] using map_mem_closure
      (continuous_id.add (continuous_const (y := ((0,y):Circle × Circle)))) ha hadd
  have hn (k : ℕ) : ((0,(k+1) • y) : Circle × Circle) ∈ closure S := by
    induction k with
    | zero => simpa using hy'
    | succ k ih => simpa [add_smul] using hadd' _ ih
  obtain ⟨g,hg,hg'⟩ := circle_return y
  apply isClosed_closure.mem_of_tendsto ((tendsto_const_nhds (x := (0:Circle))).prodMk_nhds hg')
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with i hi
  simpa only [Nat.sub_add_cancel hi] using hn (g i-1)

lemma joint_tiny (α : ℝ) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ m : ℕ, N ≤ m ∧ ∃ z w : ℤ, |(m:ℝ)*α-z| < δ ∧ |(m:ℝ)^2*α-w| < δ := by
  obtain ⟨_,⟨m,hm,rfl⟩,h⟩ := Metric.mem_closure_iff.mp
    (joint_return (α : Circle) N) δ hd
  rw [Prod.dist_eq,max_lt_iff] at h
  simp only [pt,Prod.fst_zero,Prod.snd_zero,dist_zero_left, ← AddCircle.coe_nsmul,
    nsmul_eq_mul, AddCircle.norm_eq, Nat.cast_pow,inv_one, one_mul, mul_one] at h
  exact ⟨m,hm,_,_,h⟩

end
end HeightSwitch.Repeat

end

section
open Filter
namespace HeightSwitch.Repeat
noncomputable section

lemma steps {J r : ℝ} (hj : 1 ≤ J) (hl : 1 < 2*J*r) (hu : J*r < 1) (u : ℝ) :
    ∃ t : ℕ, (t:ℝ) ≤ 2*J ∧ |t*r - Int.fract u| < r := by
  have h : 0 < r := pos_of_mul_pos_right (by linarith only [hl] : 0 < 2*J*r) (by linarith)
  let t := ⌊Int.fract u/r⌋₊
  have h₁ : (t:ℝ) ≤ Int.fract u/r := Nat.floor_le (div_nonneg (Int.fract_nonneg _) h.le)
  have h₂ : Int.fract u/r < (t:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ h] at h₁
  rw [div_lt_iff₀ h] at h₂
  refine ⟨t,le_of_mul_le_mul_right ?_ h,?_⟩
  · linarith only [h₁,Int.fract_lt_one u,hl]
  · rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,h]

lemma forward {α : ℝ} (ha : Irrational α) {J M : ℝ} (hj : 1 ≤ J) (hm : 1 ≤ M) (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ ∃ p : ℤ, 1 < 2*J*(2*M*(k*α-p)) ∧ J*(2*M*(k*α-p)) < 1 := by
  have hj' : 0 < J := by linarith
  have hm' : 0 < M := by linarith
  obtain ⟨k,hk,p,hp⟩ := irrational_squares ha (3/(8*J*M)) (N+1)
    (show 0 < 1/(8*J*M) by positivity)
  rw [abs_lt] at hp
  have h₁ := hp.1
  have h₂ := hp.2
  field_simp at h₁ h₂
  refine ⟨k^2,by nlinarith,p,?_⟩
  push_cast
  constructor <;> linarith only [h₁,h₂]

lemma joint_phase {α : ℝ} (ha : Irrational α) (β : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ z w : ℤ, |(d:ℝ)*α-z| < ε ∧ |(d:ℝ)^2*α-w-β| < ε := by
  obtain ⟨J,hj⟩ := exists_nat_gt (4/ε+1)
  have hj' : (1:ℝ) ≤ J := by linarith [show 0 < 4/ε by positivity]
  have hj0 : (0:ℝ) < J := by linarith
  have hej : 4 < (J:ℝ)*ε := (div_lt_iff₀ he).mp (by linarith)
  obtain ⟨M,hM,z,w,hz,hw⟩ := joint_tiny α 1 (show 0 < ε/(16*(J:ℝ)^2) by positivity)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨k,hk,p,hl,hu⟩ := forward ha hj' hm N
  let r := 2*(M:ℝ)*(k*α-p)
  have hl' : 1 < 2*J*r := hl
  have hu' : J*r < 1 := hu
  have hr : 0 < r := pos_of_mul_pos_right (by linarith only [hl'] : 0 < 2*J*r) (by positivity)
  have hr' : 4*r < ε := lt_of_mul_lt_mul_left (a := (J:ℝ)) (by linarith only [hu',hej]) hj0.le
  have hp : 0 < k*α-p := pos_of_mul_pos_right hr (by positivity : (0:ℝ) ≤ 2*M)
  have hp' : |k*α-p| ≤ r := by
    rw [abs_of_pos hp]
    exact le_mul_of_one_le_left hp.le (by linarith : (1:ℝ) ≤ 2*M)
  let u := β - (k:ℝ)^2*α
  obtain ⟨t,ht,ht'⟩ := steps hj' hl' hu' u
  have bound {v a : ℝ} (hv : |v| < ε/(16*(J:ℝ)^2)) (ha : 0 ≤ a) (hb : a ≤ 4*J^2) :
      |a*v| ≤ ε/4 := by
    rw [abs_mul,abs_of_nonneg ha]
    rw [lt_div_iff₀ (by positivity)] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right hb (abs_nonneg v)]
  have h₁ := bound hz (Nat.cast_nonneg t) (by nlinarith)
  have h₂ := bound hw (sq_nonneg (t:ℝ)) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
  refine ⟨k+t*M,by omega,p+t*z,(t:ℤ)^2*w+2*t*M*p-⌊u⌋,?_,?_⟩
  · push_cast
    rw [show ((k:ℝ)+t*M)*α-(p+t*z) = (k*α-p)+t*(M*α-z) by ring]
    linarith only [abs_add_le (k*α-p) (t*(M*α-z)), hp',h₁,hr',he]
  · push_cast
    rw [show ((k:ℝ)+t*M)^2*α-((t:ℝ)^2*w+2*t*M*p-⌊u⌋)-β =
        (t*r - Int.fract u) + (t:ℝ)^2*((M:ℝ)^2*α-w) by unfold r Int.fract u; ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [h₂,ht',hr',he]

end
end HeightSwitch.Repeat

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Repeat
noncomputable section
open _root_.HeightSwitch.Dilation

def letter (L : ℕ) : ℤ := first (L+2) - 2*(first (L+1):ℤ) + first L

def Recurrent : Prop :=
  ∀ N M : ℕ, ∃ d : ℕ, M ≤ d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L

lemma translate (α : ℝ) (N M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, M ≤ d ∧ ∃ a b : ℤ, ∀ L : ℕ, L ≤ N →
      let r := 2*L*(d*α-a)+((d:ℝ)^2*α-b);
      -ε < r ∧ r ≤ 0 := by
  by_cases hi : Irrational α
  · obtain ⟨d,hd,a,b,ha,hb⟩ := joint_phase hi (-ε/2) M
      (show 0 < ε/(8*(N:ℝ)+4) by positivity)
    refine ⟨d,hd,a,b,fun L hl => ?_⟩
    dsimp
    have h : (L:ℝ) ≤ N := by exact_mod_cast hl
    rw [lt_div_iff₀ (by positivity)] at ha hb
    have hc := mul_le_mul_of_nonneg_right h (abs_nonneg ((d:ℝ)*α-a))
    have hu : |2*L*(d*α-a)| < ε/4 := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*L)]
      linarith only [ha,hc,abs_nonneg ((d:ℝ)*α-a)]
    have hv : |(d:ℝ)^2*α-b- - (ε/2)| < ε/4 := by
      rw [neg_div] at hb
      linarith only [hb,mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (abs_nonneg ((d:ℝ)^2*α-b- -(ε/2)))]
    rw [abs_lt] at hu hv
    constructor <;> linarith only [hu,hv]
  · obtain ⟨q,hq⟩ := Classical.not_not.mp hi
    let d := M*q.den
    have hd : M ≤ d := Nat.le_mul_of_pos_right _ q.den_pos
    have hh : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have heq : (d:ℝ)*α = ((M*q.num:ℤ):ℝ) := by
      rw [← hq,Rat.cast_def]
      dsimp [d]
      push_cast
      field_simp
    refine ⟨d,hd,M*q.num,d*(M*q.num),fun L _ => ?_⟩
    dsimp
    rw [pow_two,mul_assoc (d:ℝ) d α,heq,sub_self,Int.cast_mul (d:ℤ),Int.cast_natCast]
    simp [he]

lemma min_error {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → E L + ε ≤ 1 := by
  induction N with
  | zero => exact ⟨1,one_pos,by intros; omega⟩
  | succ n ih =>
    obtain ⟨ε,he,h'⟩ := ih
    by_cases hh : 3 ≤ n+1
    · refine ⟨min ε (1-E (n+1)),lt_min he (sub_pos.mpr (h _ hh)),?_⟩
      intro L hl hu
      rcases eq_or_lt_of_le hu with rfl|ht
      · linarith only [min_le_right ε (1-E (n+1))]
      · linarith only [min_le_left ε (1-E (n+1)),h' L hl (by omega)]
    · exact ⟨ε,he,by intros; omega⟩

lemma letters {N d : ℕ} {a b : ℤ}
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → (first (L+d):ℤ) - first L = a*L+b) :
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L := by
  intro L hl hu
  have h₁ := h L hl (by omega)
  have h₂ := h (L+1) (by omega) (by omega)
  have h₃ := h (L+2) (by omega) (by omega)
  push_cast at h₂ h₃
  unfold letter
  rw [show L+d+1=L+1+d by omega, show L+d+2=L+2+d by omega]
  linarith only [h₁,h₂,h₃]

def RepeatsThrough (N : ℕ) : Prop := ∀ M : ℕ, ∃ d : ℕ, M ≤ d ∧
    ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L

lemma local_recurrence {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (h : ∀ L : ℕ, 3 ≤ L → L ≤ N+2 → x (K^2) L ≤ first L) :
    RepeatsThrough N := by
  intro M
  let E := fun L : ℕ => (first L:ℝ) - x (K^2) L
  have ht (L : ℕ) (hl : 3 ≤ L) : E L < 1 := by
    unfold E
    linarith only [(first_bounds hk hm hl).2]
  obtain ⟨ε,he,h'⟩ := min_error ht (N+2)
  obtain ⟨m,hm'⟩ := eventually_atTop.mp (asymptotic_lower hk hm (half_pos he))
  obtain ⟨d,hd,a,b,hg⟩ := translate (1/K^2) (N+2) (m+M) (half_pos he)
  refine ⟨d,by omega,letters (a := 2*a) (b := b) (fun L hl hu => ?_)⟩
  have h₁ := h L hl hu
  have h₂ := hm' (L+d) (by omega)
  have h₃ := hg L hu
  dsimp at h₃
  have h₄ := h' L hl hu
  unfold E at h₄
  have e : x (K^2) (L+d) - x (K^2) L - (2*a*L+(b:ℝ)) =
      2*L*(d*(1/K^2)-a)+((d:ℝ)^2*(1/K^2)-b) := by
    unfold x
    push_cast
    ring
  have f : |(first (L+d):ℝ) - first L - (2*a*L+(b:ℝ))| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,e,(first_bounds hk hm (by omega : 3 ≤ L+d)).2]
  have g : |(first (L+d):ℤ) - first L - (2*a*L+b)| < 1 := by exact_mod_cast f
  rw [abs_lt] at g
  omega

theorem prefix_recurs {N : ℕ} (hN : N+2 < Wide.Lattice.limit) : RepeatsThrough N := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  apply local_recurrence hk hm
  intro L hl hu
  obtain ⟨ht,hw⟩ := first_spec hl
  rw [← Nat.ceil_le,← as_ceil _ hl]
  exact Wide.Lattice.known_prefix hk hm (by omega : 1 ≤ L-2) (by omega) ht hw

theorem of_formula (h : H3) : Recurrent := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  exact fun _ => local_recurrence hk hm (fun L hl _ => (h3_first hk hm).mp h L hl)

end
end HeightSwitch.Repeat

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Repeat
noncomputable section
open _root_.HeightSwitch.Dilation

def diff (s : ℝ) (L : ℕ) := (first L:ℝ)-x s L

lemma affine {N d : ℕ} (s : ℝ)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L) :
    ∃ a b : ℝ, ∀ L : ℕ, 3 ≤ L → L ≤ N → diff s (L+d) - diff s L = L*a+b := by
  let D := fun L => diff s (L+d) - diff s L
  let a := D 4 - D 3
  have h₁ (L : ℕ) (hl : 3 ≤ L) (hu : L ≤ N) : D (L+1)-D L = a := by
    induction L, hl using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      specialize ih (by omega)
      have h' := congrArg (fun z : ℤ => (z:ℝ)) (h n hn (by omega))
      unfold letter at h'
      push_cast at h'
      rw [show n+d+1=n+1+d by omega,show n+d+2=n+1+1+d by omega] at h'
      rw [← ih]
      unfold D diff x
      push_cast
      simp only [div_eq_mul_inv]
      rw [show n+2=n+1+1 by omega] at h'
      linarith only [h']
  refine ⟨a,D 3 - 3*a,?_⟩
  intro L hl hu
  change D L = _
  induction L, hl using Nat.le_induction with
  | base => push_cast; ring
  | succ n hn ih =>
    push_cast
    linarith only [ih (by omega),h₁ n hn (by omega)]

lemma near_top {E : ℕ → ℝ} (h : ∀ L, 3 ≤ L → E L < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ J : ℕ, 3 ≤ J ∧ ∀ L, 3 ≤ L → E L < E J + ε := by
  let S := E '' Set.Ici (3:ℕ)
  have hb : BddAbove S := ⟨1, by rintro _ ⟨L,hl,rfl⟩; exact (h L hl).le⟩
  have hn : S.Nonempty := ⟨_,3,by simp,rfl⟩
  obtain ⟨_,⟨J,hJ,rfl⟩,hu⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup S) he)
  refine ⟨J,hJ,fun L hl => ?_⟩
  exact lt_of_le_of_lt (le_csSup hb (show E L ∈ S from ⟨L,hl,rfl⟩)) (by linarith)

lemma flat {N i j : ℕ} {a b ε : ℝ} (he : 0 < ε) (hn : 4*((i:ℝ)+j) < (N-3:ℝ)*ε)
    (h : ∀ L : ℕ, 3 ≤ L → L ≤ N → |L*a+b| ≤ 2) :
    |(i*a+b)-(j*a+b)| < ε := by
  have hp : 0 < (N:ℝ)-3 := pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hn) he.le
  have hg : (3:ℝ) < N := by linarith
  have hN : 3 < N := by exact_mod_cast hg
  have ha : ((N:ℝ)-3)*|a| ≤ 4 := by
    have h₁ := abs_le.mp (h 3 le_rfl hN.le)
    have h₂ := abs_le.mp (h N hN.le le_rfl)
    push_cast at h₁
    rw [← abs_of_pos hp,← abs_mul,abs_le]
    constructor <;> linarith only [h₁,h₂]
  rw [show (i*a+b)-(j*a+b) = ((i:ℝ)-j)*a by ring,abs_mul]
  refine lt_of_mul_lt_mul_left (a := ((N:ℝ)-3)) ?_ hp.le
  have h₁ : |(i:ℝ)-j| ≤ (i:ℝ)+j := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  linarith only [hn,mul_le_mul_of_nonneg_right ha (abs_nonneg ((i:ℝ)-j)),h₁]

theorem of_recurrent (h : Recurrent) : H3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  rw [h3_first hk hm]
  intro i hi
  by_contra! hbad
  let E := diff (K^2)
  have hb (L : ℕ) (hl : 3 ≤ L) : -1 ≤ E L ∧ E L < 1 := by
    unfold E diff
    constructor <;> linarith only [first_bounds hk hm hl]
  let ε := -(E i)/5
  have he : 0 < ε := by unfold ε E diff; linarith
  obtain ⟨j,hj,hs⟩ := near_top (E := E) (fun l hl => (hb l hl).2) he
  obtain ⟨n,hn⟩ := exists_nat_gt (4*((i:ℝ)+j)/ε+3)
  let N := n+i+j
  have hN : 4*((i:ℝ)+j) < (N-3:ℝ)*ε := by
    rw [← div_lt_iff₀ he]
    unfold N
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨M,hM⟩ := eventually_atTop.mp (asymptotic_lower hk hm he)
  obtain ⟨d,hd,hp⟩ := h N M
  obtain ⟨a,b,ha⟩ := affine (K^2) hp
  have hf := flat he hN (a := a) (b := b) (fun L hl hu => by
    rw [← ha L hl hu,abs_le]
    change -2 ≤ E (L+d) - E L ∧ E (L+d) - E L ≤ 2
    constructor <;> linarith only [hb L hl,hb (L+d) (by omega)])
  rw [← ha i hi (by unfold N; omega),← ha j hj (by unfold N; omega),abs_lt] at hf
  have hl : -ε ≤ E (i+d) := by
    unfold E diff
    linarith only [hM (i+d) (by omega)]
  change _ ∧ E (i+d) - E i - (E (j+d) - E j) < ε at hf
  have heq : E i = -5*ε := by unfold ε; ring
  linarith only [heq,hl,hf.2,he,hs (j+d) (by omega)]

theorem recurrence_criterion : H3 ↔ Recurrent := ⟨of_formula,of_recurrent⟩

def Twice : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ, 3 ≤ L → L ≤ N → letter (L+d) = letter L

theorem twice_criterion : H3 ↔ Twice := by
  refine ⟨fun h N => of_formula h N 1,fun ht => of_recurrent ?_⟩
  intro N M
  induction M with
  | zero => exact ⟨0,le_rfl,by simp⟩
  | succ M ih =>
    obtain ⟨d,hd,hp⟩ := ih
    obtain ⟨e,he,hq⟩ := ht (N+d)
    refine ⟨d+e,by omega,?_⟩
    intro L hl hu
    rw [← add_assoc, hq (L+d) (by omega) (by omega),hp L hl hu]

end
end HeightSwitch.Repeat

end

section
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

structure Grade (B x : ℝ) (p : ℕ) (u v : ℝ) : Prop where
  base : 32 ≤ B
  pos : 0 ≤ x
  left : 2*|u| ≤ B^p
  right : 2*|v| ≤ B^p
  gap : |u-v| ≤ x*B^p

namespace Grade
variable {B x a b c d : ℝ} {p q : ℕ}

lemma fixed (hb : 32 ≤ B) (hx : 0 ≤ x) (ha : 2*|a| ≤ B^p) : Grade B x p a a := by
  have : 0 ≤ B := by linarith
  exact ⟨hb,hx,ha,ha,by simp only [sub_self,abs_zero]; positivity⟩

lemma whole (hb : 32 ≤ B) (hx : 0 ≤ x) (n : ℕ) (hn : n ≤ 14) :
    Grade B x 1 (n:ℝ) n := by
  refine fixed hb hx ?_
  rw [pow_one,abs_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  linarith only [hb,show (n:ℝ) ≤ 14 by exact_mod_cast hn]

lemma neg (h : Grade B x p a b) : Grade B x p (-a) (-b) := by
  refine ⟨h.base,h.pos,by simpa using h.left, by simpa using h.right,?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.gap

lemma div (h : Grade B x p a b) (n : ℕ) (hn : 0 < n) : Grade B x p (fdiv a n) (fdiv b n) := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' (u : ℝ) : |u/n| ≤ |u| := by
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_self (abs_nonneg _) ht
  unfold fdiv
  exact ⟨h.base,h.pos,by linarith only [h.left,h' a],by linarith only [h.right,h' b],
    by rw [← sub_div]; exact (h' _).trans h.gap⟩

lemma add (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a+c) (b+d) := by
  have hb : 1 ≤ B := by linarith only [h.base]
  have hs : B^p + B^q ≤ B^(max p q+1) := by
    rw [pow_succ]
    linarith only [pow_le_pow_right₀ hb (le_max_left p q),pow_le_pow_right₀ hb (le_max_right p q),
      mul_le_mul_of_nonneg_left (show 2 ≤ B by linarith only [h.base]) (one_le_pow₀ (n := max p q) hb |>.trans' zero_le_one)]
  refine ⟨h.base,h.pos,?_,?_,?_⟩
  · linarith only [h.left,g.left,hs,abs_add_le a c]
  · linarith only [h.right,g.right,hs,abs_add_le b d]
  · rw [show a+c-(b+d)=(a-b)+(c-d) by ring]
    linarith only [h.gap,g.gap,abs_add_le (a-b) (c-d),mul_le_mul_of_nonneg_left hs h.pos]

lemma sub (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (max p q+1) (a-c) (b-d) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma mul (h : Grade B x p a b) (g : Grade B x q c d) : Grade B x (p+q) (a*c) (b*d) := by
  have hb : 0 ≤ B := by linarith only [h.base]
  have hx := h.pos
  refine ⟨h.base,h.pos,?_,?_,?_⟩
  · rw [pow_add,abs_mul]
    linarith only [mul_le_mul h.left g.left (by positivity) (by positivity),
      mul_nonneg (abs_nonneg a) (abs_nonneg c)]
  · rw [pow_add,abs_mul]
    linarith only [mul_le_mul h.right g.right (by positivity) (by positivity),
      mul_nonneg (abs_nonneg b) (abs_nonneg d)]
  · rw [pow_add,show a*c-b*d=a*(c-d)+(a-b)*d by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul h.left g.gap (abs_nonneg _) (by positivity),
      mul_le_mul h.gap g.right (by positivity) (by positivity)]

end Grade

end
end HeightSwitch.Uniform

end

section
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

abbrev evalJet := compute Nat.cast fdiv

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16000 in
lemma eval_grade {B x z b b' D T T' e i j k : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hi : Grade B x 1 i i)
    (hj : Grade B x 1 j j)
    (hk : Grade B x 1 k k) :
    let v := evalJet z b D T x e i j k
    let w := evalJet z b' D T' 0 e i j k
    Grade B x 10 v.1 w.1 ∧ Grade B x 21 v.2.1 w.2.1 ∧ Grade B x 114 v.2.2 w.2.2 := by
  have hd := (hD.add (hx.mul hT))
  have hv := (hz.add (hb.mul hx))
  have hA0 := ((hb.neg).sub ((hz.mul hz).div 6 (by decide)))
  have hA1 := (((((((hb.mul (hv.add hz)).add hd).neg).div 6 (by decide)).add (hv.div 12 (by decide))).sub ((hv.mul ((hv.mul hv).add (((Grade.whole hz.base hx.pos 3 (by decide)).mul hx).mul hd))).div 15 (by decide))).add (hx.mul he))
  have hB1 := (((hv.neg).div 3 (by decide)).add (hx.mul (((Grade.whole hz.base hx.pos 1 (by decide)).div 12 (by decide)).sub ((((Grade.whole hz.base hx.pos 3 (by decide)).mul (hv.mul hv)).add (hx.mul hd)).div 15 (by decide)))))
  have hA := (hA0.add (hx.mul hA1))
  have hB := (((Grade.whole hz.base hx.pos 1 (by decide)).neg).add (hx.mul hB1))
  have hP := ((((Grade.whole hz.base hx.pos 4 (by decide)).mul (hz.mul hz)).sub ((Grade.whole hz.base hx.pos 12 (by decide)).mul hz)).add (Grade.whole hz.base hx.pos 3 (by decide)))
  have hE0 := (((((((Grade.whole hz.base hx.pos 8 (by decide)).mul hz).sub (Grade.whole hz.base hx.pos 12 (by decide))).mul hb).add ((Grade.whole hz.base hx.pos 4 (by decide)).mul hD)).add ((Grade.whole hz.base hx.pos 14 (by decide)).mul hz)).sub (Grade.whole hz.base hx.pos 6 (by decide)))
  have hE1 := (((((Grade.whole hz.base hx.pos 4 (by decide)).mul (hb.mul hb)).add ((Grade.whole hz.base hx.pos 4 (by decide)).mul hT)).add ((Grade.whole hz.base hx.pos 14 (by decide)).mul hb)).add ((Grade.whole hz.base hx.pos 9 (by decide)).div 4 (by decide)))
  have hE := (hE0.add (hx.mul hE1))
  have hO0 := (((Grade.whole hz.base hx.pos 8 (by decide)).mul hz).sub (Grade.whole hz.base hx.pos 12 (by decide)))
  have hO1 := (((Grade.whole hz.base hx.pos 8 (by decide)).mul hb).add (Grade.whole hz.base hx.pos 14 (by decide)))
  have hO := (hO0.add (hx.mul hO1))
  have hu := ((hx.mul hd).mul (hB.mul hB))
  have hF := (((hT.add ((hd.mul hB1).mul (hB.sub (Grade.whole hz.base hx.pos 1 (by decide))))).div 2 (by decide)).add ((((hd.mul hd).mul ((hB.mul hB).mul (hB.mul hB))).div 24 (by decide)).mul ((Grade.whole hz.base hx.pos 1 (by decide)).add ((hu.mul hi).div 30 (by decide)))))
  have hG := (((hd.mul (hB.mul hB)).div 6 (by decide)).mul ((Grade.whole hz.base hx.pos 1 (by decide)).add ((hu.mul hj).div 20 (by decide))))
  have hH := (hA1.add (((hA.mul hA).div 2 (by decide)).mul ((Grade.whole hz.base hx.pos 1 (by decide)).add (((hx.mul hA).mul hk).div 3 (by decide)))))
  have hM := ((hE0.add ((hP.mul hD).div 2 (by decide))).sub (hD.mul hO0))
  have hN := ((((hE1.add ((hE.mul hD).div 2 (by decide))).add ((hP.add (hx.mul hE)).mul hF)).sub (hT.mul hO0)).add (hd.mul (((hB1.mul hO).sub hO1).add ((hB.mul hO).mul hG))))
  have hR := ((hN.add (hA0.mul (hM.add (hx.mul hN)))).add (hH.mul (hP.add (hx.mul (hM.add (hx.mul hN))))))
  have hU := (hx.mul hA)
  exact ⟨hU, hu, hR⟩

def center (z b D T : ℝ) := (evalJet z b D T 0 0 0 0 0).2.2

set_option maxHeartbeats 2000000 in
lemma origin (z b D T e i j k : ℝ) :
    evalJet z b D T 0 e i j k = (0,0,center z b D T) := by
  simp only [center,evalJet,compute,zero_mul,mul_zero,add_zero]

def Precise (z b D T x e y tol : ℝ) : Prop :=
  ∀ i j k : ℝ, |i| ≤ 3 → |j| ≤ 3 → |k| ≤ 3 →
    let v := evalJet z b D T x e i j k
    |v.1| ≤ 1 ∧ v.2.1 ≤ 1 ∧ |v.2.2-y| ≤ tol

set_option maxHeartbeats 2000000 in
lemma accurate_pair {z b D T x e c y tol : ℝ}
    (h : Precise z b D T x e y tol) (hc : c^2 = x*(D+x*T)) :
    ∃ R : ℝ, |R-y| ≤ tol ∧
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
      evalJet z b D T x e i j k = (x*A,u,R i j k) := by
    simp only [evalJet,compute,fdiv,Nat.cast_ofNat,Nat.cast_one]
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


end
end HeightSwitch.Uniform

end

section
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

def base (a : ℝ) := 32*a^2
def bArg (a r w : ℝ) := a^2*w + r^2
def tArg (a r w : ℝ) := 4*(a^2*w)*r^2
def central (a r s w : ℝ) := center (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w)

lemma base_bound {a : ℝ} (ha : 1 ≤ a) : 32 ≤ base a := by unfold base; nlinarith

lemma assemble {B x z b b' D T T' e : ℝ}
    (hz : Grade B x 1 z z)
    (hb : Grade B x 1 b b')
    (hD : Grade B x 2 D D)
    (hT : Grade B x 2 T T')
    (hx : Grade B x 0 x 0)
    (he : Grade B x 4 e e)
    (hu : x*B^21 ≤ 1) : Precise z b D T x e (center z b' D T') (x*B^114) := by
  have hfix {u : ℝ} (h : |u| ≤ 3) : Grade B x 1 u u :=
    Grade.fixed hz.base hx.pos (by rw [pow_one]; linarith only [h,hz.base])
  intro i j k hi hj hk
  have h := eval_grade hz hb hD hT hx he (hfix hi) (hfix hj) (hfix hk)
  dsimp only at h ⊢
  rw [origin] at h
  have h₁ := h.1.gap
  have h₂ := h.2.1.gap
  dsimp only at h₁ h₂
  rw [sub_zero] at h₁ h₂
  exact ⟨h₁.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith only [hz.base] : 1 ≤ B) (by decide : 10 ≤ 21)) hx.pos).trans hu),
    (le_abs_self _).trans (h₂.trans hu),h.2.2.gap⟩

lemma inputs {a r s w W m e : ℝ}
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hs : 2 ≤ s) (hs' : s ≤ 3)
    (hw : |w| ≤ 8) (hW : |W| ≤ 8) (hd : |w-W| ≤ m⁻¹)
    (hm : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    Precise (a^2*s) (bArg a r w) (4*(a^2*s)*r^2) (tArg a r w) m⁻¹ e
      (central a r s W) (m⁻¹*(base a)^114) := by
  have hB := base_bound ha
  have hB1 : 1 ≤ base a := by linarith
  have hm' : 2 ≤ m := by
    have h := pow_le_pow_right₀ hB1 (by decide : 1 ≤ 21)
    rw [pow_one] at h
    linarith only [hm,h,hB]
  have hp : 0 < m := by linarith
  have hx : 0 ≤ m⁻¹ := by positivity
  have hq : r^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hr 2
  have h₂ : a^2*r^2 ≤ (a^2)^2 := by
    rw [pow_two (a^2)]
    gcongr
  have h₃ (v : ℝ) (hv : |v| ≤ 8) : 2*|bArg a r v| ≤ (base a)^1 := by
    unfold bArg base
    rw [pow_one]
    have h := abs_add_le (a^2*v) (r^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)] at h
    linarith only [h,hq,sq_nonneg a,mul_le_mul_of_nonneg_left hv (sq_nonneg a)]
  have h₄ (v : ℝ) (hv : |v| ≤ 8) : 2*|tArg a r v| ≤ (base a)^2 := by
    unfold tArg base
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg a),
      abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ a^2*r^2 by positivity),h₂,sq_nonneg (a^2)]
  apply assemble (b' := bArg a r W) (T' := tArg a r W)
  · apply Grade.fixed hB hx
    unfold base
    rw [pow_one,abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith : 0 ≤ s))]
    linarith only [mul_le_mul_of_nonneg_left hs' (sq_nonneg a),sq_nonneg a]
  · refine ⟨hB,hx,h₃ _ hw,h₃ _ hW,?_⟩
    unfold bArg base
    rw [pow_one, add_sub_add_right_eq_sub, ← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg a)]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg a),mul_nonneg hx (sq_nonneg a)]
  · apply Grade.fixed hB hx
    unfold base
    rw [abs_of_nonneg (by have : 0 ≤ s := (by linarith); positivity : 0 ≤ 4*(a^2*s)*r^2)]
    linarith only [mul_le_mul_of_nonneg_left hs' (show 0 ≤ a^2*r^2 by positivity),h₂,sq_nonneg (a^2)]
  · refine ⟨hB,hx,h₄ _ hw,h₄ _ hW,?_⟩
    unfold tArg base
    rw [← sub_mul,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<4),abs_of_nonneg (sq_nonneg a),abs_of_nonneg (sq_nonneg r)]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ a^2*r^2 by positivity),
      mul_le_mul_of_nonneg_left h₂ hx,mul_nonneg hx (sq_nonneg (a^2))]
  · refine ⟨hB,hx,?_,by simp,by simp [abs_of_nonneg hx]⟩
    rw [pow_zero,abs_of_nonneg hx,← div_eq_mul_inv,div_le_iff₀ hp]
    linarith
  · apply Grade.fixed hB hx
    unfold base
    linarith only [he,show 0 ≤ a^8 by positivity]
  · rw [inv_mul_le_iff₀ hp, mul_one]
    exact hm

end
end HeightSwitch.Uniform

end

section
open Real
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

def bias0 (s : ℝ) := shiftQ s - 5/2*s

structure State (s : ℝ) (n h : ℕ) : Prop where
  sharp : Sharp s (width n) (h+2)
  ref : |bias0 s| ≤ 8
  close : |scaled s n h| ≤ 1
  lo : 1 ≤ h
  hi : h < n

def centerVal (s a r : ℝ) := exp (-(a^2*s))/exp (-s)*central a r s (bias0 s)
def bound (s a : ℝ) := sharpWeight a/exp (-s)*(base a)^114

lemma sample_error {s m L a r e : ℝ}
    (h : Sharp s m L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*m)-bias0 s| ≤ m⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hm' : (base a)^21 ≤ m) (he : |e| ≤ (3*a^2)^4) :
    m * |normalizeAt s m*((sample m⁻¹ e (qarg m (a*L+r))+
        sample m⁻¹ e (qarg m (a*L-r)))/2-localApprox s m L a r)-centerVal s a r| ≤ bound s a := by
  have hm : 0 < m := by linarith [h.mmin]
  let z := a^2*s
  let b := bArg a r (L^2-s*m)
  let c := 2*a*L*r/m
  let D := 4*z*r^2
  let T := tArg a r (L^2-s*m)
  have hc : c^2 = m⁻¹*(D+m⁻¹*T) := by
    dsimp [c,D,T,z,tArg]
    field_simp
    ring
  obtain ⟨R,hR,hr'⟩ := accurate_pair (inputs ha hr h.sl h.sr h.near hw hd hm' he) hc
  have hp : qarg m (a*L+r) = z+b*m⁻¹+c := by
    unfold qarg
    dsimp [z,b,c,bArg]
    field_simp
    ring
  have hq : qarg m (a*L-r) = z+b*m⁻¹-c := by
    unfold qarg
    dsimp [z,b,c,bArg]
    field_simp
    ring
  have hlocal : localApprox s m L a r = localX z m⁻¹ b D := by
    unfold localApprox drift localTerm localX
    dsimp [D,b,z,bArg]
    ring
  rw [hp,hq,hlocal,hr',add_sub_cancel_left]
  have heq : normalizeAt s m * (exp (-z)*(m⁻¹)^2*R) - centerVal s a r =
      exp (-z)/exp (-s)*(R-central a r s (bias0 s)) := by
    unfold normalizeAt centerVal z
    field_simp
  rw [heq,abs_mul,abs_of_pos (by positivity : 0 < exp (-z)/exp (-s))]
  have hh : exp (-z)/exp (-s) ≤ sharpWeight a/exp (-s) := by
    gcongr
    exact h.weight
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hh hR (abs_nonneg _)
    (by unfold sharpWeight; positivity)) hm.le).trans ?_
  unfold bound
  apply le_of_eq
  field_simp

lemma pair_error {n k l : ℕ} {s L a r : ℝ}
    (h : Sharp s (width n) L) (hw : |bias0 s| ≤ 8) (hd : |(L^2-s*width n)-bias0 s| ≤ (width n)⁻¹)
    (ha : 1 ≤ a) (hr : |r| ≤ a) (hr' : 2 ≤ a ∨ r = 0) (hm : (base a)^21 ≤ width n)
    (hk : (k:ℝ) = a*L+r) (hl : (l:ℝ) = a*L-r) :
    width n * |normalizeAt s (width n)*((kernel n k+kernel n l)/2-
      localApprox s (width n) L a r)-centerVal s a r| ≤ bound s a := by
  have ha' : 36*(3*a^2) ≤ width n := by
    have hb := base_bound ha
    have hv := pow_le_pow_right₀ (by linarith : 1 ≤ base a) (by decide : 2 ≤ 21)
    unfold base at hb hv hm
    nlinarith only [hb,hv,hm]
  have hc : 3 ≤ 3*a^2 := by nlinarith
  have hp : 3 ≤ (3*a^2)^2 := by nlinarith
  have hs : 3 ≤ (3*a^2)^4 := by rw [show 4 = 2*2 by rfl, pow_mul]; nlinarith only [hp]
  have e1 := sample_error h hw hd ha hr hm (e := -(3*a^2)^4/20-1) (by rw [abs_le]; constructor <;> linarith)
  have e2 := sample_error h hw hd ha hr hm (e := (3*a^2)^2) (by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_right₀ (by linarith) (by decide))
  rw [← hk,← hl] at e1 e2
  have ht := real_pair_sandwich h rfl ha ha' hr hr' hk hl
  have hn := width_pos n
  have hu : 0 ≤ normalizeAt s (width n) := by unfold normalizeAt; positivity
  have aux {u v y t b : ℝ} (h₁ : width n*|normalizeAt s (width n)*(u-t)-b| ≤ bound s a)
      (h₂ : width n*|normalizeAt s (width n)*(v-t)-b| ≤ bound s a)
      (h₃ : u ≤ y ∧ y ≤ v) :
      width n*|normalizeAt s (width n)*(y-t)-b| ≤ bound s a := by
    rw [← abs_of_pos hn,← abs_mul,abs_le,abs_of_pos hn] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃.1 (mul_nonneg hn.le hu),
      mul_le_mul_of_nonneg_left h₃.2 (mul_nonneg hn.le hu)]
  exact ht.elim (aux e1 e2) (aux e2 e1)
end
end HeightSwitch.Uniform

end

section
open Real Finset
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds
variable {s : ℝ} {n h j r N H : ℕ}

lemma State.near (h₁ : State s n h) : |(((h:ℝ)+2)^2-s*width n)-bias0 s| ≤ (width n)⁻¹ := by
  rw [show (((h:ℝ)+2)^2-s*width n)-bias0 s = residual s n h by unfold bias0 residual width; ring]
  have hv := h₁.close
  rw [scaled,abs_mul,abs_of_pos (width_pos _)] at hv
  rwa [← one_div,le_div_iff₀ (width_pos _),mul_comm]

lemma State.piece_bound (h₁ : State s n h) (hr : r ≤ j)
    (hu : (base (j+1))^21 ≤ width n) :
    width n * |piece s n h j r - centerVal s (j+1) r| ≤ bound s (j+1) := by
  unfold piece
  rw [show (j:ℝ)+1 = ((j+1:ℕ):ℝ) by simp] at hu ⊢
  apply pair_error h₁.sharp h₁.ref h₁.near (by simp)
  · rw [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ))]
    exact_mod_cast (by omega : r ≤ j+1)
  · exact_mod_cast (by omega : 2 ≤ j+1 ∨ r = 0)
  · exact hu
  · push_cast; ring
  · have hh := Nat.le_mul_of_pos_right (j+1) (by omega : 0 < h+2)
    rw [Nat.cast_sub (by omega)]
    push_cast; ring

lemma small_block {M : ℝ} (h₁ : State s n h) (hM : 0 ≤ M) (hu : M ≤ (base (j+1))^21) :
    M*|measured s n h j| ≤ ((j:ℝ)+1)^2 * bound s (j+1) := by
  have hn := width_pos n
  let a := (j:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have hb := base_bound ha
  have hp : 0 < base a := by linarith
  have hr : M*(6000*(radius a)^6) ≤ (base a)^114 := by
    have hf : 6000 ≤ (base a)^3 :=
      le_trans (by norm_num : (6000:ℝ) ≤ 32^3) (pow_le_pow_left₀ (by norm_num) hb 3)
    have ht : radius a ≤ base a := by unfold base radius; nlinarith
    calc
      _ ≤ (base a)^21*((base a)^3*(base a)^6) := by
        have hv : 0 ≤ radius a := by unfold radius; positivity
        exact mul_le_mul hu (mul_le_mul hf (pow_le_pow_left₀ hv ht 6) (by positivity)
          (by positivity)) (by positivity) (by positivity)
      _ = (base a)^30 := by rw [← pow_add,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [measured,normalizeAt,abs_mul,abs_of_pos (by positivity : 0 < width n^2/exp (-s))]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sharp_block_estimate h₁.sharp)
    (by positivity)) hM).trans ?_
  change M*(width n^2/exp (-s)*(sharpCost a/width n^2)) ≤ a^2*bound s a
  unfold sharpCost bound
  field_simp
  have : 0 < sharpWeight a := exp_pos _
  linarith only [mul_le_mul_of_nonneg_right hr this.le]

lemma compare_block (h₁ : State s n h) (h₂ : State s N H) (hn : n ≤ N) (j : ℕ) :
    width n * |measured s n h j-measured s N H j| ≤ 2*((j:ℝ)+1)^2 * bound s (j+1) := by
  have hw : width n ≤ width N := by unfold width; gcongr
  have hp := width_pos n
  by_cases hb : (base (j+1))^21 ≤ width n
  · rw [measured_eq,measured_eq,← sum_sub_distrib]
    have he : 2*((j:ℝ)+1)^2 * bound s (j+1) =
        ∑ _u ∈ range (j+1), ∑ _v ∈ range (j+1), 2*bound s (j+1) := by
      simp only [sum_const, nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      ring
    rw [he]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    rw [← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hp.le).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have hr : u-v+(v-u) ≤ j := by have := mem_range.mp hu; have := mem_range.mp hv; omega
    let c := centerVal s (j+1) ((u-v+(v-u) : ℕ):ℝ)
    have h₃ := h₁.piece_bound hr hb
    have h₄ := (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans
      (h₂.piece_bound hr (hb.trans hw))
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ c _) hp.le).trans ?_
    rw [abs_sub_comm c]
    unfold c
    linarith only [h₃,h₄]
  · refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le).trans ?_
    linarith only [small_block h₁ hp.le (le_of_not_ge hb),small_block h₂ hp.le (le_of_not_ge hb)]

end
end HeightSwitch.Uniform

end

section
open Real Finset OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds

set_option exponentiation.threshold 400 in
lemma cost : (2:ℝ)*32^114*Nat.factorial 115*27 ≤ (10^185)^2 := by
  exact_mod_cast (show 2*32^114*Nat.factorial 115*27 ≤ (10^185)^2 by decide +kernel)

lemma decay {s : ℝ} (hs : s ≤ 3) (j : ℕ) :
    2*((j:ℝ)+1)^2 * bound s (j+1) ≤ (10^185:ℝ)^2*(1/2)^(j+1) := by
  let a := (j:ℝ)+1
  have ha : 1 ≤ a := by unfold a; simp
  have he : exp s ≤ 27 := by
    refine (exp_le_exp.mpr hs).trans ?_
    have h := pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 3
    rwa [← exp_nat_mul, Nat.cast_ofNat, mul_one,show (3:ℝ)^3=27 by norm_num] at h
  have hf : exp (s-(3/2)*a^2) ≤ 27*(1/2)^(j+1) := by
    have h₁ : exp (-a) ≤ (1/2)^(j+1) := by
      rw [show -a = (↑(j+1:ℕ):ℝ)*(-1) by unfold a; push_cast; ring,exp_nat_mul]
      apply pow_le_pow_left₀ (exp_pos _).le
      rw [exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp 1]
    refine le_trans ?_ (mul_le_mul he h₁ (exp_pos _).le (by norm_num))
    rw [← exp_add,exp_le_exp]
    nlinarith
  have hg := Real.pow_div_factorial_le_exp _ (sq_nonneg a) 115
  rw [div_le_iff₀ (by positivity)] at hg
  calc
    _ = 2*32^114*(a^2)^115*exp (s-5/2*a^2) := by
      change 2*a^2 * bound s a = _
      unfold bound base sharpWeight
      rw [← exp_sub,show -(5/2*a^2) - -s = s-5/2*a^2 by ring]
      rw [mul_pow, pow_succ (a^2) 114]; ac_rfl
    _ ≤ 2*32^114*(exp (a^2)*Nat.factorial 115)*exp (s-5/2*a^2) := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (exp_pos _).le
    _ = 2*32^114*Nat.factorial 115*exp (s-3/2*a^2) := by
      rw [show s-3/2*a^2 = a^2+(s-5/2*a^2) by ring, exp_add]
      ring
    _ ≤ 2*32^114*Nat.factorial 115*(27*(1/2)^(j+1)) := by exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr; exact cost

lemma compare {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {n h N H : ℕ} (h₁ : State (K^2) n h) (h₂ : State (K^2) N H) (hn : n ≤ N) :
    width n * |adjustment (K^2) n h - adjustment (K^2) N H| ≤ (10^185:ℝ)^2 := by
  have he := ((measured_sum hk hm h₁.lo h₁.hi).sub
    (measured_sum hk hm h₂.lo h₂.hi)).mul_left (width n)
  have hg := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num)
    (by norm_num)).mul_left ((10^185)^2/2)
  have hh (j : ℕ) :
      |width n * (measured (K^2) n h j-measured (K^2) N H j)| ≤
        (10^185:ℝ)^2/2*(1/2)^j := by
    rw [abs_mul,abs_of_pos (width_pos _)]
    refine (compare_block h₁ h₂ hn j).trans ((decay h₁.sharp.sr j).trans_eq ?_)
    rw [pow_succ]
    ring
  have hl := hasSum_le (fun j => (abs_le.mp (hh j)).1) hg.neg he
  have hr := hasSum_le (fun j => (abs_le.mp (hh j)).2) he hg
  rw [← abs_of_pos (width_pos n), ← abs_mul,abs_le]
  constructor <;> linarith only [hl,hr]

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds Chords
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma state_of_small {n h : ℕ} (hn : 10^6 ≤ n) (hr : 0 < residual (K^2) n h)
    (hu : scaled (K^2) n h ≤ 1) : State (K^2) n h := by
  have hp := width_pos n
  have hw := scale_bounds hk hm
  have hq := shift_range hk hm
  have hs : residual (K^2) n h < K^2 := by
    unfold scaled width at hu
    linarith only [hu,hw.1,hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr.le]
  have hb : n+1 = boundary (K^2) (shiftQ (K^2)) h := by
    have h₁ : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
      rw [boundary_le (sq_pos_of_pos hk)]
      unfold residual at hr
      linarith
    have h₂ : boundary (K^2) (shiftQ (K^2)) h ≤ n+1 := by
      rw [boundary_le (sq_pos_of_pos hk),Nat.cast_succ]
      unfold residual at hs
      linarith
    omega
  have hh : 100 < h := by
    by_contra! h'
    have hh' : (h:ℝ) ≤ 100 := by exact_mod_cast h'
    have h₁ : (10:ℝ)^6 ≤ n := by exact_mod_cast hn
    unfold residual at hr
    nlinarith only [h₁,hr,hq.1,mul_le_mul_of_nonneg_right hw.1 (Nat.cast_nonneg (α := ℝ) n),
      pow_le_pow_left₀ (by positivity) (show (h:ℝ)+2 ≤ 102 by linarith) 2]
  have hg := before_boundary hk hm hh
  refine ⟨(switch_estimates hk hm hh (.inr hb)).1,?_,?_,by omega,by omega⟩
  · unfold bias0; rw [abs_le]; constructor <;> linarith
  · rwa [abs_of_pos (show 0 < scaled (K^2) n h from mul_pos hp hr)]

def up (s : ℝ) (n : ℕ) := residual s n (modalHeight n)
def downR (s : ℝ) (n : ℕ) := Gaps.R s n

lemma down_scaled {n : ℕ} (hn : 1 ≤ n) :
    width n * downR (K^2) n < 0.105 := by
  have hh := (Envelope.upper_residual hk hm hn).trans_lt Envelope.slope_bounds.2.2.1
  by_cases he : 0 < Gaps.R (K^2) n
  · unfold width downR
    linarith
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (width_pos _).le (le_of_not_gt he))
    (by norm_num)

lemma up_scaled {n : ℕ} (hn : 1 ≤ n) :
    0.08 < width n * up (K^2) n := by
  have hg := Threshold.edge_bounds.2.2.1.trans (Envelope.lower_residual hk hm hn)
  have hv : 0 < residual (K^2) n (modalHeight n) :=
    pos_of_mul_pos_right (lt_trans (by norm_num) hg) (by positivity)
  unfold width up
  linarith only [hg,hv,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv.le]

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open _root_.HeightSwitch.Bounds Chords

def C : ℝ := (10^185)^2
lemma big : 10^7 < C := by norm_num [C]
lemma cpos : 0 < C := by norm_num [C]
lemma frac_pos (n : ℕ) : 0 < C/width n := div_pos cpos (width_pos n)

def Common (s c : ℝ) := 0.08 ≤ c ∧ c ≤ 0.105 ∧ ∀ n : ℕ, 1 ≤ n →
  width n * downR s n - C/width n ≤ c ∧ c ≤ width n * up s n + C/width n

lemma small_frac {n : ℕ} (hn : n < 10^6) : 1 ≤ C/width n := by
  rw [le_div_iff₀ (width_pos n)]
  have h : (n:ℝ) < 10^6 := by exact_mod_cast hn
  unfold width
  linarith only [h,big]

lemma down_eq {s : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    downR s n = residual s n (modalHeight n-1) := by
  unfold downR Gaps.R Gaps.A residual
  rw [Nat.cast_sub (mode_spec n hn).1]
  push_cast
  ring

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma spread {i j a b : ℕ} (h₁ : State (K^2) i a) (h₂ : State (K^2) j b) :
    adjustment (K^2) j b - adjustment (K^2) i a ≤ C/width i+C/width j := by
  refine (le_abs_self _).trans ?_
  rcases le_total i j with h|h
  · refine le_trans ?_ (le_add_of_nonneg_right (frac_pos j).le)
    rw [abs_sub_comm,le_div_iff₀ (width_pos _),mul_comm]
    exact compare hk hm h₁ h₂ h
  · refine le_trans ?_ (le_add_of_nonneg_left (frac_pos i).le)
    rw [le_div_iff₀ (width_pos _),mul_comm]
    exact compare hk hm h₂ h₁ h

lemma overlap {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    width i * downR (K^2) i - C/width i ≤ width j * up (K^2) j + C/width j := by
  have hl := down_scaled hk hm hi
  have hu := up_scaled hk hm hj
  have hp := frac_pos i
  have hq := frac_pos j
  by_contra! he
  have hi' : 10^6 ≤ i := by by_contra! hh; linarith only [he,hl,hu,small_frac hh,hq]
  have hj' : 10^6 ≤ j := by by_contra! hh; linarith only [he,hl,hu,small_frac hh,hp]
  rw [down_eq hi] at hl he
  unfold up at hu he
  have h₁ := state_of_small hk hm hi'
    (pos_of_mul_pos_right (by linarith only [he,hu,hp,hq] :
        0 < width i * residual (K^2) i (modalHeight i-1)) (width_pos _).le)
    (by unfold scaled; linarith only [hl])
  have h₂ := state_of_small hk hm hj'
    (pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ)<0.08) hu) (width_pos _).le)
    (by unfold scaled; linarith only [he,hl,hp,hq])
  have ha : observed (K^2) i (modalHeight i-1) < 0 := by
    rw [observed_sign,Nat.sub_add_cancel (mode_spec i hi).1]
    exact mode_strict i _ hi h₁.lo (by have := h₁.lo; omega)
  have hb : 0 ≤ observed (K^2) j (modalHeight j) := by
    rw [← not_lt,observed_sign,not_lt]
    exact (mode_spec j hj).2.2 _ (by omega) h₂.hi
  have hs := (slope_scale_bound h₁.sharp.smin h₁.sharp.smax).1
  have hf := spread hk hm h₁ h₂
  unfold adjustment scaled at hf
  have hv : 0 < width i * residual (K^2) i (modalHeight i-1) -
      width j * residual (K^2) j (modalHeight j) := by linarith only [he,hp,hq]
  linarith only [ha,hb,he,hf,hp,hq,mul_le_mul_of_nonneg_right hs hv.le]

theorem common : ∃ c : ℝ, Common (K^2) c := by
  let f := fun n => width n * downR (K^2) n - C/width n
  let S := insert (0.08:ℝ) (f '' Set.Ici 1)
  have hs : 0.08 ∈ S := Set.mem_insert _ _
  have hb : (0.105:ℝ) ∈ upperBounds S := by
    rintro _ (rfl | ⟨n,hn,rfl⟩)
    · norm_num
    · unfold f
      linarith only [down_scaled hk hm hn,frac_pos n]
  refine ⟨sSup S,le_csSup ⟨_,hb⟩ hs,csSup_le ⟨_,hs⟩ hb,?_⟩
  intro n hn
  refine ⟨le_csSup ⟨_,hb⟩ (show f n ∈ S from Set.mem_insert_of_mem _ ⟨n,hn,rfl⟩),?_⟩
  apply csSup_le ⟨_,hs⟩
  rintro _ (rfl | ⟨m,hm',rfl⟩)
  · linarith only [up_scaled hk hm hn,frac_pos n]
  · exact overlap hk hm hm' hn

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open Chords
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma violated {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    Gaps.Bad (K^2) i ∧ 0 < up (K^2) j := by
  have hg := up_scaled hk hm hj
  have hu : 0 < up (K^2) j := pos_of_mul_pos_right (lt_trans (by norm_num) hg) (width_pos _).le
  have hw : 0 < Gaps.R (K^2) i := hu.trans_le h
  rw [← low_eq] at hw
  refine ⟨⟨hi,fun hp => ?_⟩,hu⟩
  linarith only [(low_test hk hm hi).mp ((Local.pass_iff hi _).mp hp),hw]

omit hk hm in
lemma up_eq (s : ℝ) (j : ℕ) :
    up s j = (high j:ℝ)-s*j-shiftQ s := by rw [high_cast]; rfl

lemma nonlocal {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j ∨ j+RowGap.T < i := by
  obtain ⟨hv,hp⟩ := violated hk hm hi hj h
  have hu : (RowGap.T:ℝ)*downR (K^2) i < 0.105 := (RowGap.small hk hm hv).2
  have ht : 0 < (RowGap.T:ℝ) := by unfold RowGap.T; positivity
  have hy : 0 < RowGap.T * up (K^2) j := mul_pos ht hp
  have hh := mul_le_mul_of_nonneg_left h ht.le
  rw [up_eq] at h hy hh
  unfold downR at hu hh h
  rw [← low_eq] at hu hh h
  by_contra! hc
  rcases lt_trichotomy i j with h₁|rfl|h₁
  · have ha := RowGap.lower_bound hk hm (show 0 < j-i by omega) (by omega) ((high j:ℤ)-low i)
    rw [Nat.cast_sub h₁.le,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      abs_of_nonneg (by linarith only [h])] at ha
    linarith only [ha,hu,hy]
  · have hl : low i < high i := Nat.pow_lt_pow_left (by omega) (by decide)
    linarith only [h,show (low i:ℝ) < high i by exact_mod_cast hl]
  · have ha := RowGap.lower_bound hk hm (show 0 < i-j by omega) (by omega) ((low i:ℤ)-high j)
    rw [Nat.cast_sub h₁.le,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
      abs_of_nonpos (by linarith only [h])] at ha
    linarith only [ha,hu,hy]

lemma directed {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    i+RowGap.T < j := by
  rcases nonlocal hk hm hi hj h with h₁|h₁
  · exact h₁
  have hij : width j + RowGap.T < width i := by
    have h' : (j:ℝ)+RowGap.T < i := by exact_mod_cast h₁
    unfold width; linarith
  have ht : 0 < (RowGap.T:ℝ) := by unfold RowGap.T; positivity
  have hw := width_pos j
  have hp := width_pos i
  have hg := up_scaled hk hm hj
  have hh := overlap hk hm hi hj
  have h₂ : C / width i ≤ C / width j := div_le_div_of_nonneg_left cpos.le hw (by linarith)
  have h₃ : (width i-width j)*up (K^2) j ≤ 2*C/width j := by
    rw [mul_div_assoc]
    linarith only [h₂,hh,mul_le_mul_of_nonneg_left h hp.le]
  rw [le_div_iff₀ hw] at h₃
  have h₄ : (RowGap.T:ℝ)*0.08 < (width i-width j)*(width j*up (K^2) j) :=
    mul_lt_mul_of_pos_left hg ht |>.trans
      (mul_lt_mul_of_pos_right (by linarith) (by linarith))
  have h₅ : 2*C < (RowGap.T:ℝ)*0.08 := by norm_num [RowGap.T,C]
  linarith only [h₃,h₄,h₅]

theorem backwards {i j : ℕ} (hj : 1 ≤ j) (he : j ≤ i+10^4096) (hi : 1 ≤ i) :
    downR (K^2) i < up (K^2) j := by
  by_contra! h
  rw [show (10:ℕ)^4096 = RowGap.T by unfold RowGap.T; rw [← pow_mul]] at he
  exact (directed hk hm hi hj h).not_ge he

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open Chords

lemma near_height {s : ℝ} {L J i j : ℕ} (hi : Dual.Close s i L)
    (hj : 0 < (J:ℝ)^2-s*j-shiftQ s)
    (hij : (J:ℝ)^2-s*j-shiftQ s ≤ (L:ℝ)^2-s*i-shiftQ s)
    (hu : L < J) (hb : J ≤ L+Dual.D)
    (hr : (L:ℝ)^2*((L:ℝ)^2-s*i-shiftQ s) ≤ 0.29) : Dual.Close s j J := by
  have h₁ : (L:ℝ) < J := by exact_mod_cast hu
  have h₂ : (J:ℝ) ≤ (L:ℝ)+Dual.D := by exact_mod_cast hb
  have h₃ : (J:ℝ) ≤ 1.01*L := by linarith only [h₂,hi.1,Dual.largeH,Dual.dpos]
  have h₄ : (J:ℝ)^2 ≤ 1.1*(L:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) J) h₃ 2,sq_nonneg (L:ℝ)]
  exact ⟨hi.1.trans h₁.le,hj,by linarith only [mul_le_mul h₄ hij hj.le (by positivity),hr]⟩

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma distant {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    modalHeight i + Dual.D ≤ modalHeight j := by
  obtain ⟨hv,hp⟩ := violated hk hm hi hj h
  have h₁ := Dual.close_of_bad hk hm hv
  have h₂ := directed hk hm hi hj h
  have h₃ := mode_mono i j hi (by omega)
  have h₄ : downR (K^2) i = (↑(modalHeight i+1:ℕ):ℝ)^2-K^2*i-shiftQ (K^2) := by
    unfold downR Gaps.R Gaps.A; push_cast; rfl
  have h₅ : up (K^2) j = (↑(modalHeight j+2:ℕ):ℝ)^2-K^2*j-shiftQ (K^2) := by
    rw [up_eq,high_cast]; push_cast; rfl
  have ht := Envelope.upper_residual hk hm hi
  have hf : ((i:ℝ)+3)*downR (K^2) i < 0.105 := ht.trans_lt Envelope.slope_bounds.2.2.1
  have hu : (↑(modalHeight i+1:ℕ):ℝ)^2 ≤ 11/4*((i:ℝ)+3) := by
    have hq : 0 < downR (K^2) i := hp.trans_le h
    linarith only [h₄,hf,mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hq.le,
      mul_le_mul_of_nonneg_right (scale_refined hk hm).2 (Nat.cast_nonneg (α := ℝ) i),
      (shift_range hk hm).2]
  have hr : (↑(modalHeight i+1:ℕ):ℝ)^2*downR (K^2) i ≤ 0.29 := by
    linarith only [mul_le_mul_of_nonneg_right hu (hp.trans_le h).le,hf]
  rw [h₄] at h hr
  rw [h₅] at hp h
  by_contra! he
  have h' := near_height h₁ hp h (by omega) (by omega) hr
  have hh := Dual.spacing hk hm h₁ h' (by omega)
  omega

lemma onset {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : up (K^2) j ≤ downR (K^2) i) :
    RowGap.T < i := by
  have hv := (violated hk hm hi hj h).1
  by_contra! hu
  exact hv.2 ((Local.pass_iff hi _).mpr (Wide.Lattice.certified_4096 hk hm i hi hu).2)

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899
namespace HeightSwitch.Uniform
noncomputable section
open Chords

lemma fraction_bound {a b u v c : ℝ} (ha : (RowGap.T:ℝ) < a)
    (hb : (RowGap.T:ℝ) < b-a) (hc : c ≤ 0.105)
    (hu : a*u-C/a ≤ c) (hv : c ≤ b*v+C/b) :
    a*b*(u-v) < 0.106*(b-a) := by
  have ht : 10000*C < (RowGap.T:ℝ) := by norm_num [C,RowGap.T]
  have hp : 0 < a := by linarith only [ha,ht,cpos]
  have hq : 0 < b := by linarith only [hb,ht,hp,cpos]
  have hd : 0 < b-a := by linarith only [hb,ht,cpos]
  have h₁ : C/a < 0.0001 := by rw [div_lt_iff₀ hp]; linarith
  have h₂ : C/b ≤ C/a := div_le_div_of_nonneg_left cpos.le hp (by linarith)
  have h₃ : a*(C/a) = C := by field_simp
  have h₄ : b*(C/a) < 0.0001*(b-a) + C := by
    linarith only [mul_lt_mul_of_pos_left h₁ hd,h₃]
  linarith only [mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left hv hp.le,
    mul_le_mul_of_nonneg_left h₂ hp.le,mul_le_mul_of_nonneg_left hc hd.le,h₃,h₄,hb,ht,cpos]

lemma small_error {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (he : (chord i j:ℝ) ≤ K^2) :
    |K^2 - (chord i j:ℝ)| < 0.106/((i:ℝ)*j) := by
  have ha : 0 < (i:ℝ) := by exact_mod_cast hi
  have hb : (i:ℝ) < j := by exact_mod_cast hj
  have hd := sub_pos.mpr hb
  have hjp := ha.trans hb
  rw [abs_of_nonneg (sub_nonneg.mpr he),chord_cast]
  rw [chord_cast,div_le_iff₀ hd] at he
  have hv : up (K^2) j ≤ downR (K^2) i := by
    rw [up_eq,downR,← low_eq]
    linarith only [he]
  have h₁ : (RowGap.T:ℝ) < i := by exact_mod_cast onset hk hm hi (hi.trans hj.le) hv
  have h₂ : (i:ℝ)+RowGap.T < j := by exact_mod_cast directed hk hm hi (hi.trans hj.le) hv
  obtain ⟨c,_,hc,h⟩ := common hk hm
  have hf := fraction_bound (by unfold width; linarith only [h₁] : (RowGap.T:ℝ) < width i)
    (by unfold width; linarith only [h₂] : (RowGap.T:ℝ) < width j - width i)
    hc (h i hi).1 (h j (hi.trans hj.le)).2
  have hg : (i:ℝ)*j ≤ width i*width j := by
    unfold width
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hx := (mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hv)).trans_lt hf
  rw [up_eq,downR,← low_eq,width,width] at hx
  rw [← mul_div_cancel_right₀ (K^2) hd.ne',← sub_div,div_lt_div_iff₀ hd (by positivity)]
  linarith only [hx]

lemma denominator {i j : ℕ} (hj : i < j) : ((chord i j).den:ℝ) ≤ (j:ℝ)-i := by
  have hv := Rat.den_dvd ((high j:ℤ)-low i) ((j:ℤ)-i)
  rw [Rat.divInt_eq_div, Int.cast_sub, Int.cast_sub,Int.cast_natCast,Int.cast_natCast,
    Int.cast_natCast,Int.cast_natCast] at hv
  have h := Int.le_of_dvd (by omega : (0:ℤ)<j-(i:ℤ)) hv
  unfold chord
  exact_mod_cast h

theorem must_converge {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i < j) (hu : 2*j ≤ 13*i) (he : (chord i j:ℝ) ≤ K^2) :
    ∃ t : ℕ, chord i j = (K^2).convergent t := by
  apply Real.exists_rat_eq_convergent
  refine (small_error hk hm hi hj he).trans_le ?_
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  have hq : (i:ℝ) < j := by exact_mod_cast hj
  have hh : 2*(j:ℝ) ≤ 13*i := by exact_mod_cast hu
  have hjp := hp.trans hq
  have hd : (0:ℝ) < (chord i j).den := by exact_mod_cast (chord i j).den_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := pow_le_pow_left₀ hd.le (denominator hj) 2
  linarith only [h₁,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hq.le),
    mul_nonneg (sub_nonneg.mpr hh) hp.le,mul_pos hp (sub_pos.mpr hq),sq_nonneg (i:ℝ)]

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Uniform
noncomputable section
open Chords Threshold

def bot (c : ℝ) (n : ℕ) := max 0 ((c-2*C/width n)/width n)
def top (c : ℝ) (n : ℕ) := (c+C/width n)/width n

lemma top_bot {c : ℝ} (n : ℕ) : top c n - bot c n ≤ 3*C/(width n)^2 := by
  have h := width_pos n
  unfold top bot
  refine (sub_le_sub_left (le_max_right _ _) _).trans_eq ?_
  field_simp
  ring

lemma band {s c : ℝ} (hc : Common s c) {n : ℕ} (hn : 1 ≤ n) :
    downR s n ≤ top c n ∧ bot c n < up s n ∨ up s n ≤ 0 := by
  rcases le_or_gt (up s n) 0 with h|h
  · exact .inr h
  obtain ⟨hl,hu⟩ := hc.2.2 n hn
  unfold top bot
  rw [le_div_iff₀ (width_pos n),max_lt_iff,div_lt_iff₀ (width_pos n),mul_div_assoc]
  exact .inl ⟨by linarith, h,by linarith only [hu,frac_pos n]⟩

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma tight : ∃ c : ℝ, cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧ Common (K^2) c := by
  obtain ⟨c,hc⟩ := common hk hm
  obtain ⟨ha,hb,hd⟩ := hc
  obtain ⟨_,hl,hu,_⟩ := Envelope.slope_bounds
  refine ⟨min (cutoff 3) (max (cutoff (-2)) c),le_min hl.le (le_max_left _ _),
    min_le_left _ _,le_min (by linarith only [hl,edge_bounds.2.2.1])
      (ha.trans (le_max_right _ _)),(min_le_left _ _).trans hu.le,?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := hd n hn
  have hp := width_pos n
  refine ⟨le_min ?_ (h₁.trans (le_max_right _ _)),min_le_of_right_le (max_le ?_ h₂)⟩
  · have he := Envelope.upper_residual hk hm hn
    by_cases h : 0 ≤ downR (K^2) n
    · unfold downR width at *
      linarith only [he,h,show 0 < C/((n:ℝ)+5/2) from frac_pos n]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos hp.le (le_of_not_ge h),frac_pos n,hl,
        edge_bounds.2.2.1]
  · have hh := Envelope.lower_residual hk hm hn
    have hf : (0.08:ℝ) < width n*up (K^2) n := up_scaled hk hm hn
    by_cases h : 1 ≤ width n*up (K^2) n
    · linarith only [hl,hu,h,frac_pos n]
    · have ht : up (K^2) n ≤ C/width n := by
        rw [le_div_iff₀ hp]
        linarith only [le_of_not_ge h,big]
      unfold width up at hf ht ⊢
      linarith only [ht,hh,show 0 < C/((n:ℝ)+5/2) from frac_pos n]

lemma full_band {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    downR (K^2) n ≤ top c n ∧ bot c n < up (K^2) n := by
  have hp := pos_of_mul_pos_right (lt_trans (by norm_num : (0:ℝ)<0.08)
    (up_scaled hk hm hn)) (width_pos _).le
  exact (band hc hn).resolve_right hp.not_ge

def adjust (s e : ℝ) (n : ℕ) : ℤ := ⌊√(s*n+shiftQ s+e)-1⌋

theorem floors {c : ℝ} (hc : Common (K^2) c) {n : ℕ} (hn : 1 ≤ n) :
    adjust (K^2) (bot c n) n ≤ modalHeight n ∧
    (modalHeight n:ℤ) ≤ adjust (K^2) (top c n) n := by
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  obtain ⟨hu,hl⟩ := full_band hk hm hc hn
  have hp := width_pos n
  have ht : 0 < top c n := div_pos (add_pos (lt_of_lt_of_le (by norm_num) hc.1) (frac_pos _)) hp
  constructor
  · rw [adjust,← Int.lt_add_one_iff,Int.floor_lt]
    push_cast
    rw [sub_lt_iff_lt_add,sqrt_lt' (by positivity)]
    unfold up residual at hl
    linarith only [hl]
  · rw [adjust,Int.le_floor]
    push_cast
    rw [le_sub_iff_add_le,le_sqrt (by positivity) (by positivity)]
    unfold downR Gaps.R Gaps.A at hu
    push_cast at hu
    linarith only [hu]

end
end HeightSwitch.Uniform

end

section
open Real OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Uniform
noncomputable section
open Chords Threshold

def Safe (s c : ℝ) : Prop := ∀ n h : ℕ, 10^4096 < n → 1 ≤ h → h < n →
  0 < residual s n h → bot c n < residual s n h ∧ (residual s n h ≤ top c n → 0 ≤ signTest n h)

lemma after_mode {h n : ℕ} (hn : 1 ≤ n) (hh : modalHeight n ≤ h) (hu : h < n) :
    0 ≤ signTest n h := by
  obtain ⟨hl,_,hx⟩ := mode_spec n hn
  rw [← not_lt,sign_exact n h (hl.trans hh) hu,not_lt]
  have h₁ := hx (modalHeight n+1) (by omega) (by omega)
  rcases eq_or_lt_of_le hh with rfl|h'
  · exact h₁
  exact unimodal n _ _ hl h' hu h₁

lemma criterion {K c : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hc : Common (K^2) c) : H3 ↔ Safe (K^2) c := by
  rw [Envelope.exact_prediction hk hm]
  constructor
  · intro h n j hn hj hu hr
    have hn' : 1 ≤ n := by omega
    have hp := (low_test hk hm hn').mp (h n hn')
    rw [low_cast] at hp
    unfold residual at hr
    have hh : modalHeight n ≤ j := by
      by_contra! hh
      have hv : (j:ℝ)+2 ≤ (modalHeight n:ℝ)+1 := by
        have : (j:ℝ) < modalHeight n := by exact_mod_cast hh
        exact_mod_cast (by omega : j+2 ≤ modalHeight n+1)
      linarith only [pow_le_pow_left₀ (by positivity) hv 2,hr,hp]
    refine ⟨(full_band hk hm hc hn').2.trans_le ?_,fun _ => after_mode hn' hh hu⟩
    unfold up residual
    gcongr
  · intro h n hn
    rw [low_test hk hm hn]
    by_contra! he
    have hb : Gaps.Bad (K^2) n := ⟨hn,fun hg => he.not_ge
      ((low_test hk hm hn).mp ((Local.pass_iff hn _).mp hg))⟩
    have hu : 10^4096 < n := by
      by_contra! h'
      rw [show (10:ℕ)^4096 = RowGap.T by unfold RowGap.T; rw [← pow_mul]] at h'
      exact hb.2 ((Local.pass_iff hn _).mpr (Wide.Lattice.certified_4096 hk hm n hn h').2)
    have ha : 1 ≤ modalHeight n-1 := by
      have hv := (Dual.close_of_bad hk hm hb).1
      have hs : (100:ℝ) ≤ Dual.H := by linarith only [Dual.largeD,Dual.largeH]
      by_contra! hf
      have hy : (↑(modalHeight n+1:ℕ):ℝ) ≤ 2 := by exact_mod_cast (by omega : modalHeight n+1 ≤ 2)
      linarith
    have ht : modalHeight n-1 < n := by have := (mode_spec n hn).2.1; omega
    have hl : 0 < downR (K^2) n := by rw [downR,← low_eq]; linarith only [he]
    have hx := (full_band hk hm hc hn).1
    rw [down_eq hn] at hl hx
    have hz := (h n _ hu ha ht hl).2 hx
    rw [← not_lt,sign_exact _ _ ha ht,Nat.sub_add_cancel (mode_spec n hn).1] at hz
    exact hz (mode_strict n _ hn ha (by omega))

theorem sandwich :
    ∃ K q c : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      cutoff (-2) ≤ c ∧ c ≤ cutoff 3 ∧
      (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ⌊√(K^2*n+q+bot c n)-1⌋ ≤ (m:ℤ) ∧ (m:ℤ) ≤ ⌊√(K^2*n+q+top c n)-1⌋ ∧
        Local.Left n m ∧ Local.Right n m) ∧ (H3 ↔ Safe (K^2) c) := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  obtain ⟨c,hl,hu,hc⟩ := tight hk hm
  refine ⟨K,shiftQ (K^2),c,hk,hm,by linarith only [(shift_range hk hm).1],hl,hu,?_,criterion hk hm hc⟩
  intro n hn
  obtain ⟨m,h₁,h₂,he,h₃,h₄⟩ := (Local.pass_iff hn (modalHeight n)).mpr rfl
  obtain ⟨ha,hb⟩ := floors hk hm hc hn
  rw [← he] at ha hb
  exact ⟨m,h₁,h₂,ha,hb,h₃,h₄⟩

end
end HeightSwitch.Uniform

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Real
namespace HeightSwitch.Wide
noncomputable section
open Threshold

set_option exponentiation.threshold 2100 in
theorem prefix_4096 : Repeat.RepeatsThrough (10^2048) := by
  apply Repeat.prefix_recurs
  apply lt_trans _ power_limit
  rw [show (10:ℕ)^2048 = 10^2047*10 by rw [← pow_succ]]
  have h : (1:ℕ) ≤ 10^2047 := one_le_pow₀ (by decide)
  omega

end
end HeightSwitch.Wide

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation
def third (L d : ℕ) : ℤ :=
  (first (L+3*d):ℤ) - 3*first (L+2*d)+3*first (L+d)-first L

def Regular (s : ℝ) : Prop := ∀ L d : ℕ, 3 ≤ L → 1 ≤ d →
  third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/s) = z) → third L d = 0)

lemma joint {α : ℝ} (ha : Irrational α) (v w : ℝ) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ, |d*α-a-v| < ε ∧ |(d:ℝ)^2*α-b-w| < ε := by
  obtain ⟨t,_,z,hz⟩ := irrational_squares ha v 1 (half_pos he)
  let u := t^2
  have hz' : |u*α-z-v| < ε/2 := by unfold u; push_cast; exact hz
  obtain ⟨m,hm,p,q,hp,hq⟩ := Repeat.joint_phase ha (w-(u:ℝ)^2*α) N
    (show 0 < ε/(4*u+2) by positivity)
  rw [lt_div_iff₀ (by positivity)] at hp hq
  have hp' : |m*α-p| < ε/2 := by
    linarith only [hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) u) (abs_nonneg (m*α-p))]
  have hq' : |(m:ℝ)^2*α-q-(w-(u:ℝ)^2*α)| < ε/2 := by
    linarith only [hq,mul_nonneg (Nat.cast_nonneg (α := ℝ) u)
      (abs_nonneg ((m:ℝ)^2*α-q-(w-(u:ℝ)^2*α)))]
  refine ⟨m+u,by omega,p+z,q+2*u*p,?_,?_⟩
  · push_cast
    rw [show ((m:ℝ)+u)*α-(p+z)-v=(m*α-p)+(u*α-z-v) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    linarith only [hp',hz']
  · push_cast
    rw [show ((m:ℝ)+u)^2*α-(q+2*u*p)-w =
      2*u*(m*α-p)+((m:ℝ)^2*α-q-(w-(u:ℝ)^2*α)) by ring]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*u)]
    linarith only [hp,hq',abs_nonneg (m*α-p)]

lemma hit {α : ℝ} (ha : Irrational α) (L : ℕ) (hl : 3 ≤ L) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ d : ℕ, N ≤ d ∧ ∃ a b : ℤ,
      |2*L*d*α-a+21*δ/16| < δ/1024 ∧ |(d:ℝ)^2*α-b-6*δ/16| < δ/1024 := by
  have hp : (3:ℝ) ≤ L := by exact_mod_cast hl
  have hq : (0:ℝ) < L := by linarith
  obtain ⟨d,hu,a,b,h₁,h₂⟩ := joint ha (-21*δ/16/(2*L)) (6*δ/16) N
    (show 0 < δ/(2048*L) by positivity)
  refine ⟨d,hu,2*L*a,b,?_,h₂.trans_le (by gcongr; linarith)⟩
  push_cast
  rw [show 2*(L:ℝ)*d*α-2*L*a+21*δ/16 =
      2*L*(d*α-a- -21*δ/16/(2*L)) by field_simp; ring,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*L)]
  rw [lt_div_iff₀ (by positivity)] at h₁
  linarith only [h₁]

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

def offset (L : ℕ) (a b : ℤ) (k : ℕ) : ℤ := (first L:ℤ) + k*a + (k:ℤ)^2*b

lemma trip {L d : ℕ} {a b i j k : ℤ}
    (hi : (first (L+1*d):ℤ) = offset L a b 1+i)
    (hj : (first (L+2*d):ℤ) = offset L a b 2+j)
    (hk : (first (L+3*d):ℤ) = offset L a b 3+k) :
    third L d = k-3*j+3*i := by
  rw [one_mul] at hi
  rw [third,hi,hj,hk]
  unfold offset; push_cast; ring

lemma rem_eq (s : ℝ) (L d : ℕ) (a b : ℤ) (k : ℕ) :
    x s (L+k*d) - offset L a b k =
      (x s L-first L) + k*(2*L*d*(1/s)-a) + (k:ℝ)^2*((d:ℝ)^2*(1/s)-b) := by
  unfold x offset
  push_cast
  ring

lemma ceil_correct {L d k : ℕ} {s ε : ℝ} {a b z : ℤ}
    (hl : x s (L+k*d) - ε ≤ first (L+k*d)) (hu : (first (L+k*d):ℝ) < x s (L+k*d) + 1)
    (he : (z:ℝ)-1+ε < x s (L+k*d)-offset L a b k ∧
      x s (L+k*d)-offset L a b k ≤ z) :
    (first (L+k*d):ℤ) = offset L a b k + z := by
  have h : |(first (L+k*d):ℝ) - (offset L a b k + (z:ℝ))| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have h' : |(first (L+k*d):ℤ) - (offset L a b k + z)| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma jump {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ third L d = 4 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (show 0 < δ/64 by positivity))
  obtain ⟨d,hd',a,b,h₁,h₂⟩ := hit ha L hl (N+M+1) hd
  rw [abs_lt] at h₁ h₂
  have test (k : ℕ) (hh : N ≤ L+k*d) (z : ℤ)
      (hz : (z:ℝ)-1+δ/64 < δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ∧
        δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ≤ z) :
      (first (L+k*d):ℤ) = offset L a b k + z := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    exact hz
  refine ⟨d,by omega,?_⟩
  have t₁ := test 1 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₂ := test 2 (by omega) 0 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₃ := test 3 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  rw [trip t₁ t₂ t₃]
  norm_num

lemma echo {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ d : ℕ, M < d ∧ (∃ z : ℤ, (d:ℝ)*(1/K^2) = z) ∧ third L d = 1 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (half_pos hd))
  obtain ⟨q,hq⟩ := Classical.not_not.mp ha
  let d := (N+M+1)*q.den
  let z : ℤ := ↑(N+M+1)*q.num
  have hd' : N+M+1 ≤ d := Nat.le_mul_of_pos_right _ q.den_pos
  have he : (d:ℝ)*(1/K^2) = z := by
    have h : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← hq,Rat.cast_def]
    unfold d z
    push_cast
    field_simp
  have test (k : ℕ) (hh : N ≤ L+k*d) :
      (first (L+k*d):ℤ) = offset L (2*L*z) (d*z) k + 1 := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    push_cast
    rw [mul_assoc (2*(L:ℝ)) d, pow_two (d:ℝ), mul_assoc (d:ℝ) d, he]
    simp only [sub_self,mul_zero,add_zero,zero_add]
    exact ⟨by change δ/2 < δ; linarith,hu⟩
  refine ⟨d,by omega,⟨z,he⟩,?_⟩
  rw [trip (test 1 (by omega)) (test 2 (by omega)) (test 3 (by omega))]
  norm_num

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma limit_four {L d : ℕ} (hl : 3 ≤ L)
    (h : ∀ j : ℕ, L ≤ j → j ≤ L+3*d → x (K^2) j ≤ first j) :
    third L d ≤ 3 ∧ ((∃ z : ℤ, (d:ℝ)*(1/K^2) = z) → third L d = 0) := by
  have he (j : ℕ) (hj : L ≤ j) (hu : j ≤ L+3*d) :
      0 ≤ first j - x (K^2) j ∧ first j - x (K^2) j < 1 :=
    ⟨sub_nonneg.mpr (h _ hj hu),by linarith only [(first_bounds hk hm (by omega : 3 ≤ j)).2]⟩
  constructor
  · have hh : (third L d:ℝ) < 4 := by
      have hx : x (K^2) (L+3*d)-3*x (K^2) (L+2*d)+3*x (K^2) (L+d)-x (K^2) L = 0 := by
        unfold x; push_cast; ring
      unfold third
      push_cast
      linarith only [he L le_rfl (by omega),he (L+d) (by omega) (by omega),
        he (L+2*d) (by omega) (by omega),he (L+3*d) (by omega) le_rfl,hx]
    have hh' : third L d < 4 := by exact_mod_cast hh
    omega
  · rintro ⟨z,hz⟩
    have test (k : ℕ) (h₁ : L+k*d ≤ L+3*d) :
        (first (L+k*d):ℤ) = offset L (2*L*z) (d*z) k + 0 := by
      apply ceil_correct (ε := 0) (by rw [sub_zero]; exact h _ (by omega) h₁)
        (first_bounds hk hm (by omega)).2
      rw [rem_eq]
      push_cast
      rw [mul_assoc (2*(L:ℝ)) d,pow_two (d:ℝ),mul_assoc (d:ℝ) d,hz]
      simp only [sub_self,mul_zero,add_zero]
      constructor <;> linarith only [he L le_rfl (by omega)]
    rw [trip (test 1 (by omega)) (test 2 (by omega)) (test 3 (by omega))]
    norm_num

theorem progression_criterion : H3 ↔ Regular (K^2) := by
  rw [h3_first hk hm]
  refine ⟨fun h L d hl _ => limit_four hk hm hl (fun j hj _ => h _ (hl.trans hj)),?_⟩
  intro h L hl
  by_contra! hc
  by_cases ha : Irrational (1/K^2)
  · obtain ⟨d,hd,h'⟩ := jump hk hm hl hc ha 0
    have := (h L d hl hd).1
    omega
  · obtain ⟨d,hd,hv,h'⟩ := echo hk hm hl hc ha 0
    have := (h L d hl hd).2 hv
    omega

theorem irrational_criterion (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 3 ≤ L → 1 ≤ d → third L d ≤ 3 := by
  rw [progression_criterion hk hm]
  refine ⟨fun h L d hl hd => (h L d hl hd).1,fun h L d hl hd => ⟨h L d hl hd,?_⟩⟩
  rintro ⟨z,hz⟩
  have hi : Irrational (1/K^2) := by simpa using ha.inv
  exact ((hi.natCast_mul (by omega : d ≠ 0)).ne_int z hz).elim

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

def r (s : ℝ) (J : ℕ) := x s J - first J

lemma first_pos {J : ℕ} (h : 3 ≤ J) : 2 ≤ first J := by
  have := (first_spec h).1
  omega

lemma win_mode {J : ℕ} (h : 3 ≤ J) :
    J ≤ modalHeight (first J)+1 ∧ modalHeight (first J-1)+2 ≤ J := by
  obtain ⟨hl,hw⟩ := first_spec h
  constructor
  · have ha : 1 ≤ first J := by omega
    by_contra! he
    exact (after_mode ha (by omega : modalHeight (first J) ≤ J-2) hl).not_gt
      ((sign_exact _ _ (by omega) hl).mpr hw)
  · let n := first J-1
    have ht : 1 ≤ n := by unfold n; omega
    have hx : ¬ win J n := by rw [← first_le h]; unfold n; omega
    obtain ⟨ha,hb,hM⟩ := mode_spec n ht
    change modalHeight n+2 ≤ J
    by_contra! he
    have hh : 1 ≤ J-2 := by omega
    have hi : J-2 < n := by omega
    have h₁ : dyckHeightCount n (J-2+1) ≤ dyckHeightCount n (J-2) :=
      le_of_not_gt (fun hg => hx ⟨hi,hg⟩)
    have h₂ := mode_strict n (modalHeight n-1) ht (by omega) (by omega)
    by_cases h₃ : J-2 = modalHeight n-1
    · rw [h₃,Nat.sub_add_cancel ha] at h₁
      exact h₂.not_ge h₁
    · have h₄ := unimodal n (J-2) (modalHeight n-1) hh (by omega) (by omega) h₁
      rw [Nat.sub_add_cancel ha] at h₄
      exact h₂.not_ge h₄

lemma ends {s : ℝ} (hs : 0 < s) {J : ℕ} (h : 3 ≤ J) :
    s*r s J ≤ downR s (first J) ∧ up s (first J-1) ≤ s*(r s J+1) := by
  obtain ⟨hl,hu⟩ := win_mode h
  have h₁ : (J:ℝ) ≤ modalHeight (first J)+1 := by exact_mod_cast hl
  have h₂ : (modalHeight (first J-1):ℝ)+2 ≤ J := by exact_mod_cast hu
  have hf := first_pos h
  have he : s*r s J = (J:ℝ)^2 - s*first J - shiftQ s := by
    unfold r x; field_simp; ring
  constructor
  · unfold downR Gaps.R Gaps.A
    rw [he]
    push_cast
    gcongr
  · unfold up residual
    rw [Nat.cast_sub (by omega : 1 ≤ first J),Nat.cast_one,mul_add s,he]
    linarith only [pow_le_pow_left₀ (by positivity) h₂ 2]

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma forward_order {L J : ℕ} (hl : 3 ≤ L) (hj : 3 ≤ J) (he : r (K^2) J+1 ≤ r (K^2) L) :
    10^2048 ≤ L ∧ L+Dual.D < J := by
  have hp := sq_pos_of_pos hk
  have ha : 1 ≤ first L := by have := first_pos hl; omega
  have hb : 1 ≤ first J-1 := by have := first_pos hj; omega
  have hc := (ends hp hj).2.trans ((mul_le_mul_of_nonneg_left he hp.le).trans (ends hp hl).1)
  have h₁ := distant hk hm ha hb hc
  obtain ⟨h₂,_⟩ := win_mode hl
  obtain ⟨_,h₃⟩ := win_mode hj
  refine ⟨?_,by omega⟩
  have hh : 0 < r (K^2) J+1 := pos_of_mul_pos_right
    (lt_of_lt_of_le (violated hk hm ha hb hc).2 (ends hp hj).2) hp.le
  have hy := hh.trans_le he
  unfold r at hy
  rw [sub_pos] at hy
  by_contra! hu
  obtain ⟨hn,hw⟩ := first_spec hl
  have ht := Wide.Lattice.known_prefix hk hm (show 1 ≤ L-2 by omega)
    (show L-2+2 < Wide.Lattice.limit by
      have h' : 10^2048 ≤ (18:ℕ)*10^2047 := by
        rw [show (10:ℕ)^2048=10^2047*10 by rw [← pow_succ],mul_comm 18]
        exact Nat.mul_le_mul_left _ (by decide)
      have := Wide.power_limit; omega) hn hw
  rw [as_ceil _ hl,Nat.ceil_le] at ht
  exact hy.not_ge ht

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform
variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma lengths {J : ℕ} (h : 3 ≤ J) :
    (J:ℝ)^2 ≤ width (first J)*K^2 ∧ width (first J)*K^2 ≤ (J:ℝ)^2+10 := by
  obtain ⟨hs,ht⟩ := scale_refined hk hm
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  obtain ⟨hl,hu⟩ := first_bounds hk hm h
  rw [sub_le_iff_le_add,x,div_le_iff₀ (sq_pos_of_pos hk)] at hl
  rw [← sub_lt_iff_lt_add,x,lt_div_iff₀ (sq_pos_of_pos hk)] at hu
  unfold width
  constructor <;> linarith

lemma right_positive {J : ℕ} (h : 3 ≤ J) : 0 < r (K^2) J + 1 := by
  unfold r
  linarith only [(first_bounds hk hm h).2]

lemma left_small {J : ℕ} (h : 3 ≤ J) : (J:ℝ)^2*r (K^2) J < 0.105 := by
  by_cases he : 0 ≤ r (K^2) J
  · have ha := first_pos h
    have hh := (ends (sq_pos_of_pos hk) h).1
    linarith only [mul_le_mul_of_nonneg_left hh (width_pos (first J)).le,
      mul_le_mul_of_nonneg_right (lengths hk hm h).1 he,down_scaled hk hm (by omega : 1 ≤ first J)]
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (J:ℝ)) (le_of_not_ge he)).trans_lt (by norm_num)

def eps (L : ℝ) := 100*Uniform.C/L^2

lemma transport {J L : ℕ} (h : 3 ≤ L) (hj : L ≤ J) {c : ℝ} (hc : Common (K^2) c) :
    (J:ℝ)^2*r (K^2) J ≤ c+eps L ∧ c-eps L ≤ (J:ℝ)^2*(r (K^2) J + 1) := by
  have hp : (3:ℝ) ≤ L := by exact_mod_cast h
  have hp' : (0:ℝ) < L := by linarith
  have hv : (L:ℝ)^2 ≤ (J:ℝ)^2 := by gcongr
  have hh := h.trans hj
  have hi := first_pos hh
  have hm₁ := width_pos (first J)
  have hm₂ := width_pos (first J-1)
  have h₁ := lengths hk hm hh
  have h₂ : width (first J-1) = width (first J)-1 := by
    unfold width
    rw [Nat.cast_sub (by omega : 1 ≤ first J)]
    push_cast; ring
  have h₃ : (L:ℝ)^2 ≤ 6*width (first J-1) := by
    nlinarith only [h₁.1,h₂,hv,show (9:ℝ) ≤ (L:ℝ)^2 by nlinarith,
      mul_le_mul_of_nonneg_left (scale_bounds hk hm).2 hm₁.le]
  have hf {m : ℝ} (hm' : 0 < m) (hu : width (first J-1) ≤ m) :
      Uniform.C/m ≤ 6*Uniform.C/(L:ℝ)^2 := by
    rw [div_le_div_iff₀ hm' (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (show (L:ℝ)^2 ≤ 6*m by linarith) cpos.le]
  have ht : 6*Uniform.C/(L:ℝ)^2 ≤ eps L := by
    unfold eps; gcongr; all_goals try linarith only [cpos]
  obtain ⟨hx,hy⟩ := ends (sq_pos_of_pos hk) hh
  constructor
  · by_cases hr : 0 ≤ r (K^2) J
    · linarith only [ht,hf hm₁ (by linarith),mul_le_mul_of_nonneg_left hx hm₁.le,
        mul_le_mul_of_nonneg_right h₁.1 hr,(hc.2.2 (first J) (by omega)).1]
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hr)).trans
        (by have := cpos; have hc' := hc.1; unfold eps; have : 0 ≤ c := (by linarith); positivity)
  · by_contra! hh'
    have hs : 0 < eps L := by unfold eps; have := cpos; positivity
    have hr := right_positive hk hm hh
    have hu : (r (K^2) J + 1) ≤ 1/(L:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hh',hc.2.1,hs,mul_le_mul_of_nonneg_right hv hr.le]
    have hb : width (first J-1)*K^2 ≤ (J:ℝ)^2+10 := by
      rw [h₂,sub_mul]
      linarith only [h₁.2,sq_nonneg K]
    have h₄ : 10*(r (K^2) J+1) + Uniform.C/width (first J-1) ≤ eps L := by
      have : 10*(1/(L:ℝ)^2) + 6*Uniform.C/(L:ℝ)^2 ≤ eps L := by
        unfold eps
        rw [← mul_div_assoc,← add_div]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        linarith only [big]
      linarith only [this,hu,hf hm₂ le_rfl]
    linarith only [mul_le_mul_of_nonneg_left hy hm₂.le,
      mul_le_mul_of_nonneg_right hb hr.le,h₄,hh',(hc.2.2 (first J-1) (by omega)).2]

end
end HeightSwitch.Four

end

section
namespace HeightSwitch.Four
noncomputable section

lemma convex {A B D x y z c e : ℝ} (ha : 0 < A) (hb : A < B) (hd : B < D)
    (hx : c-e ≤ A*x) (hy : B*y ≤ c+e) (hz : c-e ≤ D*z)
    (he : (D-A)*y = (D-B)*x+(B-A)*z) :
    (c-e)*((B-A)*(D-B)) ≤ 2*e*(A*D) := by
  have hp : 0 < B := ha.trans hb
  have hq : 0 < D := hp.trans hd
  have ht : 0 < D-A := sub_pos.mpr (hb.trans hd)
  apply le_of_mul_le_mul_left _ ht
  have h₁ := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (D-B)*B*D from mul_nonneg (mul_nonneg (sub_nonneg.mpr hd.le) hp.le) hq.le)
  have h₂ := mul_le_mul_of_nonneg_left hy (show 0 ≤ (D-A)*A*D by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hz
    (show 0 ≤ (B-A)*A*B from mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le) ha.le) hp.le)
  linarith only [h₁,h₂,h₃,congrArg (fun t => t*A*B*D) he]

def huge : ℝ := (10^125)^4
lemma huge_pos : 0 < huge := by unfold huge; positivity

lemma strong {L d : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) :
    eps L < 0.01 ∧ 18*eps L*(L+d)^2 < 0.07*d^2 := by
  have hL := huge_pos.trans_le hl
  have hD := huge_pos.trans_le hd
  have hc := Uniform.cpos
  have h₁ : 100*Uniform.C < 0.01*huge^2 := by norm_num [Uniform.C,huge]
  have h₂ : 1800*Uniform.C < 0.07*(huge/2)^2 := by norm_num [Uniform.C,huge]
  have hh : huge/2*(L+d) ≤ L*d := by
    linarith only [mul_le_mul_of_nonneg_right hl hD.le,mul_le_mul_of_nonneg_left hd hL.le]
  unfold eps
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    linarith only [h₁,pow_le_pow_left₀ huge_pos.le hl 2]
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  have hh' := huge_pos
  linarith only [mul_lt_mul_of_pos_right h₂ (show 0 < (L+d)^2 by positivity),
    pow_le_pow_left₀ (by positivity) hh 2]

lemma curved {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ (L+d)^2*x) (hy : (L+2*d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+3*d)^2*z) :
    d*(4*y-3*x-z) - 2*(L+d)*(z-2*y+x) ≠ 0 := by
  intro h
  have hL := huge_pos.trans_le hl
  have hD := huge_pos.trans_le hd
  have h₁ : d*(L+d) ≤ (L+2*d)^2-(L+d)^2 := by nlinarith [mul_pos hL hD]
  have h₂ : d*(L+d) ≤ (L+3*d)^2-(L+2*d)^2 := by nlinarith [mul_pos hL hD]
  have hp : 0 < d*(L+d) := by positivity
  have h₃ : ((L+3*d)^2-(L+d)^2)*y =
      ((L+3*d)^2-(L+2*d)^2)*x+((L+2*d)^2-(L+d)^2)*z := by
    linear_combination d*h
  have h₄ := convex (by positivity : 0 < (L+d)^2)
    (by linarith only [hp,h₁] : (L+d)^2 < (L+2*d)^2)
    (by linarith only [hp,h₂] : (L+2*d)^2 < (L+3*d)^2) hx hy hz h₃
  obtain ⟨h₅,h₆⟩ := strong hl hd
  have h₇ := mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁)
  have h₈ : (L+d)^2*(L+3*d)^2 ≤ (L+d)^2*(3*(L+d))^2 := by gcongr; linarith
  have he : 0 < eps L := by unfold eps; have := Uniform.cpos; positivity
  linarith only [h₄,mul_le_mul (show 0.07 ≤ c-eps L by linarith) h₇
      (mul_pos hp hp).le (by linarith),
    mul_le_mul_of_nonneg_left h₈ he.le,mul_lt_mul_of_pos_right h₆ (show 0 < (L+d)^2 by positivity)]

end
end HeightSwitch.Four

end

section
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

lemma integer_area (s : ℝ) (L d : ℕ) :
    let a := r s (L+d)+1
    let b := r s (L+2*d)
    let c := r s (L+3*d)+1
    ∃ z : ℤ, (z:ℝ) = d*(4*b-3*a-c) - 2*(L+d:ℝ)*(c-2*b+a) := by
  let i : ℤ := 1-first (L+d)
  let j : ℤ := -(first (L+2*d):ℤ)
  let k : ℤ := 1-first (L+3*d)
  refine ⟨(d:ℤ)*(4*j-3*i-k)-2*((L:ℤ)+d)*(k-2*j+i),?_⟩
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma identity (s : ℝ) (L d : ℕ) :
    (third L d : ℝ) = r s L - 3*r s (L+d)+3*r s (L+2*d)-r s (L+3*d) := by
  unfold third r x
  push_cast
  ring

lemma small_area {L d u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hd' : 32*d ≤ L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < 1 := by
  have hL : 32 ≤ L := (by norm_num [huge] : (32:ℝ) ≤ huge).trans hl
  have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg L)
  have h₂ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) ha
  have h₃ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) hc
  have h₄ : |L^2*(4*b-3*a-c)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  have h₅ : |L^2*(c-2*b+a)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  apply lt_of_mul_lt_mul_left (a := L^2) _ (sq_nonneg _)
  rw [← abs_of_nonneg (sq_nonneg L),← abs_mul,abs_of_nonneg (sq_nonneg L),
    show L^2*(d*(4*b-3*a-c)-2*(L+d)*(c-2*b+a)) =
      d*(L^2*(4*b-3*a-c))-2*(L+d)*(L^2*(c-2*b+a)) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul (2*(L+d)),abs_of_nonneg hd,abs_of_nonneg (by linarith : 0 ≤ 2*(L+d))]
  nlinarith only [hd',hL,mul_le_mul_of_nonneg_left h₄ hd,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(L+d) by linarith)]

set_option exponentiation.threshold 2100 in
lemma size {L d : ℕ} (h : 10^2048 ≤ L) (ht : L+Dual.D < L+3*d) :
    huge ≤ (L:ℝ) ∧ huge ≤ (d:ℝ) := by
  have h₁ : 10^500 ≤ (10:ℕ)^2048 := Nat.pow_le_pow_right (by decide) (by decide)
  have h₂ : 3*10^500 ≤ Dual.D := by unfold Dual.D; rw [← pow_mul]; norm_num
  have hb : 10^500 ≤ d := by omega
  unfold huge
  rw [← pow_mul]
  exact ⟨by exact_mod_cast h₁.trans h,by exact_mod_cast hb⟩

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma ordered {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L d : ℕ} (hl : 3 ≤ L) (h : 4 ≤ third L d) :
    r (K^2) (L+3*d)+1 < r (K^2) L ∧
    3*(r (K^2) (L+d)+1)+(r (K^2) (L+3*d)+1) ≤ r (K^2) L+3*r (K^2) (L+2*d) := by
  have hr : r (K^2) (L+2*d) < r (K^2) (L+d)+1 := by
    by_contra! he
    have ht := (forward_order hk hm (by omega) (by omega) he).2
    omega
  have h' : (4:ℝ) ≤ third L d := by exact_mod_cast h
  rw [identity (K^2)] at h'
  constructor <;> linarith only [hr,h']

theorem moderate (L d : ℕ) (hl : 3 ≤ L) (hd : 32*d ≤ L^2) :
    third L d ≤ 3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! hh
  obtain ⟨he,ht⟩ := ordered hk hm hl (by omega : 4 ≤ third L d)
  obtain ⟨h₁,h₂⟩ := forward_order hk hm hl (by omega) he.le
  obtain ⟨hL,hD⟩ := size h₁ h₂
  have hu : (L:ℝ)^2 * r (K^2) (L+2*d) < 0.105 := by
    rcases le_total 0 (r (K^2) (L+2*d)) with h|h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) h)
        (left_small hk hm (by omega : 3 ≤ L+2*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt (by norm_num)
  have ha := small_area hL (Nat.cast_nonneg (α := ℝ) d) (by exact_mod_cast hd)
    (left_small hk hm hl) hu (right_positive hk hm (by omega : 3 ≤ L+d))
    (right_positive hk hm (by omega : 3 ≤ L+3*d)) ht
  obtain ⟨z,hz⟩ := integer_area (K^2) L d
  rw [← hz] at ha
  have hb : |z| < 1 := by exact_mod_cast ha
  rw [abs_lt] at hb
  have hf : z = 0 := by omega
  rw [hf,Int.cast_zero] at hz
  obtain ⟨c,hc⟩ := common hk hm
  have hx := (transport hk hm hl (by omega : L ≤ L+d) hc).2
  have hy := (transport hk hm hl (by omega : L ≤ L+2*d) hc).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+3*d) hc).2
  push_cast at hx hy h₃
  exact curved hL hD hc.1 hx hy h₃ hz.symm

theorem far_criterion {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (ha : Irrational (K^2)) :
    H3 ↔ ∀ L d : ℕ, 10^2048 ≤ L → L^2 < 32*d → third L d ≤ 3 := by
  rw [irrational_criterion hk hm ha]
  refine ⟨fun h L d hl hd => h L d (by omega) (by omega),?_⟩
  intro h L d hl hd
  rcases le_or_gt (32*d) (L^2) with hh|hh
  · exact moderate L d hl hh
  by_contra! ht
  have he := (ordered hk hm hl (by omega : 4 ≤ third L d)).1
  have hu := (forward_order hk hm hl (by omega) he.le).1
  exact ht.not_ge (h L d hu hh)

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma area0 (s : ℝ) (L d : ℕ) :
    let a := r s L+1
    let b := r s (L+d)
    let c := r s (L+2*d)+1
    ∃ z : ℤ, (z:ℝ) = d*(4*b-3*a-c) - 2*L*(c-2*b+a) := by
  let i : ℤ := 1-first L
  let j : ℤ := -(first (L+d):ℤ)
  let k : ℤ := 1-first (L+2*d)
  refine ⟨(d:ℤ)*(4*j-3*i-k)-2*(L:ℤ)*(k-2*j+i),?_⟩
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma area0_bound {L d a b c : ℝ}
    (hl : 0 ≤ L) (hd : huge ≤ d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : (L+d)^2*(a+3*c) < 0.42) (hv : (L+d)^2*b < 0.105) :
    |d*(4*b-3*a-c) - 2*L*(c-2*b+a)| < 1 := by
  have hD : 32 ≤ d := (by norm_num [huge] : (32:ℝ)≤huge).trans hd
  have hp : 0 < d := by linarith
  have hq : 0 < (L+d)^2 := by positivity
  have x := mul_pos hq ha
  have y := mul_pos hq hb
  have z := mul_pos hq hc
  have h₄ : |(L+d)^2*(4*b-3*a-c)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [x,y,z,hu,hv]
  have h₅ : |(L+d)^2*(c-2*b+a)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [x,y,z,hu,hv]
  apply lt_of_mul_lt_mul_left (a := (L+d)^2) _ hq.le
  rw [← abs_of_nonneg hq.le,← abs_mul,abs_of_nonneg hq.le,
    show (L+d)^2*(d*(4*b-3*a-c)-2*L*(c-2*b+a)) =
      d*((L+d)^2*(4*b-3*a-c))-2*L*((L+d)^2*(c-2*b+a)) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul (2*L),abs_of_pos hp,abs_of_nonneg (by linarith : 0 ≤ 2*L)]
  nlinarith only [show 32 ≤ L+d by linarith,mul_le_mul_of_nonneg_left h₄ hp.le,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*L by linarith)]

lemma first_lower {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {L : ℕ} (hl : 3 ≤ L) : 0.08 < ((L:ℝ)^2+10)*(r (K^2) L+1) := by
  have hh := first_pos hl
  have hh' : width (first L-1) ≤ width (first L) := by unfold width; gcongr; omega
  have ht := (mul_le_mul_of_nonneg_right hh' (sq_nonneg K)).trans (lengths hk hm hl).2
  have h₁ := up_scaled hk hm (by omega : 1 ≤ first L-1)
  have h₂ := mul_le_mul_of_nonneg_left (ends (sq_pos_of_pos hk) hl).2 (width_pos (first L-1)).le
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right ht (right_positive hk hm hl).le]

lemma curved0 {L d c x y z : ℝ} (hl : huge ≤ L) (hd : huge ≤ d) (hc : 0.08 ≤ c)
    (hx : c-eps L ≤ L^2*x) (hy : (L+d)^2*y ≤ c+eps L)
    (hz : c-eps L ≤ (L+2*d)^2*z) :
    d*(4*y-3*x-z) - 2*L*(z-2*y+x) ≠ 0 := by
  intro h
  have hL := huge_pos.trans_le hl
  have hD := huge_pos.trans_le hd
  have h₁ : d*(L+d) ≤ (L+d)^2-L^2 := by nlinarith [mul_pos hL hD]
  have h₂ : d*(L+d) ≤ (L+2*d)^2-(L+d)^2 := by nlinarith [mul_pos hL hD]
  have hp : 0 < d*(L+d) := by positivity
  have h₃ : ((L+2*d)^2-L^2)*y =
      ((L+2*d)^2-(L+d)^2)*x+((L+d)^2-L^2)*z := by
    linear_combination d*h
  have h₄ := convex (by positivity : 0 < L^2)
    (by linarith only [hp,h₁] : L^2 < (L+d)^2)
    (by linarith only [hp,h₂] : (L+d)^2 < (L+2*d)^2) hx hy hz h₃
  obtain ⟨h₅,h₆⟩ := strong hl hd
  have h₇ := mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁)
  have h₈ : L^2*(L+2*d)^2 ≤ (L+d)^2*(3*(L+d))^2 := by gcongr <;> linarith
  have he : 0 < eps L := by unfold eps; have := Uniform.cpos; positivity
  linarith only [h₄,mul_le_mul (show 0.07 ≤ c-eps L by linarith) h₇
      (mul_pos hp hp).le (by linarith),
    mul_le_mul_of_nonneg_left h₈ he.le,mul_lt_mul_of_pos_right h₆ (show 0 < (L+d)^2 by positivity)]

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Uniform
lemma large_first {L d a : ℝ} (h : (10^128)^16 ≤ L+d) (hl : 0 ≤ L) (_ha : 0 < a)
    (h₁ : 0.08 < (L^2+10)*a) (h₂ : (L+d)^2*a < 0.42) : huge ≤ L := by
  by_contra! he
  have hm : (0.42:ℝ)*(huge^2+10) < 0.08*((10^128)^16)^2 := by norm_num [huge]
  have hp := pow_le_pow_left₀ hl he.le 2
  have hq := pow_le_pow_left₀ (by positivity) h 2
  have hr := mul_lt_mul_of_pos_left h₁ (show 0 < (L+d)^2 by have : 0 < L+d := lt_of_lt_of_le (by positivity) h; positivity)
  have hs := mul_lt_mul_of_pos_left h₂ (show 0 < L^2+10 by positivity)
  linarith only [hm,hp,hq,hr,hs]

theorem lower (L d : ℕ) (hl : 3 ≤ L) : -3 ≤ third L d := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! he
  let a := r (K^2) L+1
  let b := r (K^2) (L+d)
  let c := r (K^2) (L+2*d)+1
  let u := r (K^2) (L+3*d)
  have hs : a+3*c ≤ 3*b+u := by
    have h' : (third L d:ℝ) ≤ -4 := by exact_mod_cast (by omega : third L d ≤ -4)
    rw [identity (K^2)] at h'
    unfold a b c u
    linarith
  have ha : 0 < a := right_positive hk hm hl
  have hc : 0 < c := right_positive hk hm (by omega)
  have hab : b < a := by
    by_contra! h
    have h' := (forward_order hk hm (by omega) (by omega) (show r (K^2) L+1 ≤ r (K^2) (L+d) from h)).2
    omega
  have hcu : u < c := by
    by_contra! h
    unfold c u at h
    have h' := (forward_order hk hm (by omega) (by omega) h).2
    omega
  have hb : c < b := by linarith only [hs,hab,hcu]
  have hbc : r (K^2) (L+2*d)+1 ≤ r (K^2) (L+d) := hb.le
  obtain ⟨hm₁,hm₂⟩ := forward_order hk hm (by omega) (by omega) hbc
  have hd := (size hm₁ (by omega : (L+d)+Dual.D < (L+d)+3*d)).2
  have hv : ((L:ℝ)+d)^2*b < 0.105 := by
    simpa only [Nat.cast_add,b] using left_small hk hm (by omega : 3 ≤ L+d)
  have hw : ((L:ℝ)+d)^2*u < 0.105 := by
    by_cases hu : 0 ≤ u
    · rw [← Nat.cast_add]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) hu)
        (left_small hk hm (by omega : 3 ≤ L+3*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_ge hu)).trans_lt (by norm_num)
  have ht : ((L:ℝ)+d)^2*(a+3*c) < 0.42 := by
    linarith only [hv,hw,mul_le_mul_of_nonneg_left hs (sq_nonneg ((L:ℝ)+d))]
  have hL := large_first (L := L) (d := d) (by
    rw [← Nat.cast_add,show ((10:ℝ)^128)^16 = 10^2048 by rw [← pow_mul]]
    exact_mod_cast hm₁) (Nat.cast_nonneg _) ha (first_lower hk hm hl) (by
      linarith only [ht,mul_nonneg (sq_nonneg ((L:ℝ)+d)) hc.le])
  have hg := area0_bound (Nat.cast_nonneg (α := ℝ) L) hd ha (hc.trans hb) hc ht hv
  obtain ⟨z,hz⟩ := area0 (K^2) L d
  have hh : |(z:ℝ)| < 1 := by rw [hz]; exact hg
  have hz' : |z| < 1 := by exact_mod_cast hh
  rw [abs_lt] at hz'
  rw [show z = 0 by omega,Int.cast_zero] at hz
  obtain ⟨t,hct⟩ := common hk hm
  have hx := (transport hk hm hl le_rfl hct).2
  have hy := (transport hk hm hl (by omega : L ≤ L+d) hct).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+2*d) hct).2
  push_cast at hy h₃
  exact curved0 hL hd hct.1 hx hy h₃ hz.symm

theorem upper (L d : ℕ) (hl : 3 ≤ L) : third L d ≤ 4 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! h
  have he : (5:ℝ) ≤ third L d := by exact_mod_cast (by omega : 5 ≤ third L d)
  rw [identity (K^2)] at he
  have aux (J : ℕ) (hh : 3 ≤ J) : r (K^2) J ≤ 0.105 := by
    have hp : (1:ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    by_contra! ht
    linarith only [ht,left_small hk hm hh,
      le_mul_of_one_le_left (show 0 ≤ r (K^2) J by linarith) (one_le_pow₀ hp (n := 2))]
  linarith only [he,aux L hl,aux (L+2*d) (by omega),right_positive hk hm (by omega : 3 ≤ L+d),
    right_positive hk hm (by omega : 3 ≤ L+3*d)]

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

def Aligned (d : ℕ) : Prop := ∃ z : ℤ, ∀ J : ℕ, 3 ≤ J →
  |(d:ℤ)*first J-z*J^2| ≤ 3*(d:ℤ)

def Avoid : Prop := ∀ L d : ℕ, 10^2048 ≤ L → L^2 < 32*d →
  third L d ≠ 4 ∧ (third L d = 1 → ¬ Aligned d)

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma width_bound {J : ℕ} (h : 3 ≤ J) :
    |(first J:ℝ) - 1/K^2 * (J:ℝ)^2| ≤ 3 := by
  obtain ⟨ha,hb⟩ := first_bounds hk hm h
  have hs := sq_pos_of_pos hk
  obtain ⟨hq,hq'⟩ := shift_range hk hm
  have h₁ : (J:ℝ)^2-shiftQ (K^2) ≤ (first J+1:ℝ)*K^2 := by
    rw [← div_le_iff₀ hs]
    unfold x at ha
    linarith
  have h₂ : ((first J:ℝ)-1)*K^2 < (J:ℝ)^2-shiftQ (K^2) := by
    rw [← lt_div_iff₀ hs]
    unfold x at hb
    linarith
  rw [abs_le]
  constructor <;> field_simp <;> linarith only [h₁,h₂,hq,hq',(scale_bounds hk hm).1]

lemma aligned_iff {d : ℕ} :
    Aligned d ↔ ∃ z : ℤ, (d:ℝ)*(1/K^2) = z := by
  have hw (J : ℕ) (h : 3 ≤ J) :
      |d*(first J:ℝ)-d*(1/K^2)*(J:ℝ)^2| ≤ 3*(d:ℝ) := by
    rw [mul_assoc (d:ℝ),← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
      mul_comm 3]
    exact mul_le_mul_of_nonneg_left (width_bound hk hm h) (Nat.cast_nonneg _)
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    by_contra h
    let e := |(d:ℝ)*(1/K^2)-z|
    have hp : 0 < e := abs_pos.mpr (sub_ne_zero.mpr h)
    obtain ⟨M,hM⟩ := exists_nat_gt (6*(d:ℝ)/e)
    let J := M+3
    have hj : 3 ≤ J := by unfold J; omega
    have h₁ : |d*(first J:ℝ)-z*(J:ℝ)^2| ≤ 3*(d:ℝ) := by exact_mod_cast hz J hj
    have ht : e*(J:ℝ)^2 ≤ 6*(d:ℝ) := by
      unfold e
      rw [← abs_of_nonneg (sq_nonneg (J:ℝ)),← abs_mul,sub_mul]
      refine (abs_sub_le _ (d*(first J:ℝ)) _).trans ?_
      rw [abs_sub_comm _ (d*(first J:ℝ))]
      linarith only [h₁,hw J hj]
    rw [div_lt_iff₀ hp] at hM
    have hm' : (M:ℝ) ≤ (J:ℝ)^2 := by unfold J; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
    linarith only [ht,hM,mul_le_mul_of_nonneg_left hm' hp.le]
  · rintro ⟨z,hz⟩
    refine ⟨z,fun J h => ?_⟩
    have hx := hw J h
    rw [hz] at hx
    exact_mod_cast hx

omit hk hm in
theorem integer_obstruction : H3 ↔ Avoid := by
  obtain ⟨X,hx,hM,_⟩ := scale_exists
  constructor
  · intro h L d hl hd
    have hh := (progression_criterion hx hM).mp h L d (by omega) (by omega)
    exact ⟨by omega,fun he ha => by have := hh.2 ((aligned_iff hx hM).mp ha); omega⟩
  · intro h
    rw [h3_first hx hM]
    intro L hl
    by_contra! he
    have hu : 10^2048 ≤ L := by
      by_contra! hL
      have h₁ : 10^2048 ≤ (18:ℕ)*10^2047 := by
        rw [show (10:ℕ)^2048=10^2047*10 by rw [← pow_succ],mul_comm 18]
        exact Nat.mul_le_mul_left _ (by decide)
      obtain ⟨ht,hw⟩ := first_spec hl
      have hh := Wide.Lattice.known_prefix hx hM (show 1 ≤ L-2 by omega)
        (show L-2+2 < Wide.Lattice.limit by have := Wide.power_limit; omega) ht hw
      rw [as_ceil _ hl,Nat.ceil_le] at hh
      exact he.not_ge hh
    by_cases ha : Irrational (1/X^2)
    · obtain ⟨d,hd,hd'⟩ := jump hx hM hl he ha (L^2)
      exact (h L d hu (by omega)).1 hd'
    · obtain ⟨d,hd,ha',hd'⟩ := echo hx hM hl he ha (L^2)
      exact (h L d hu (by omega)).2 hd' ((aligned_iff hx hM).mpr ha')

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation _root_.HeightSwitch.Uniform

lemma integral_multiple (s : ℝ) (L d g : ℕ) (gl : g ∣ L) (gd : g ∣ d) :
    let a := r s (L+d)+1
    let b := r s (L+2*d)
    let c := r s (L+3*d)+1
    ∃ z : ℤ, (g:ℝ)*z = d*(4*b-3*a-c) - 2*(L+d:ℝ)*(c-2*b+a) := by
  let i : ℤ := 1-first (L+d)
  let j : ℤ := -(first (L+2*d):ℤ)
  let k : ℤ := 1-first (L+3*d)
  obtain ⟨l,hl⟩ := gl
  obtain ⟨t,ht⟩ := gd
  refine ⟨(t:ℤ)*(4*j-3*i-k)-2*((l:ℤ)+t)*(k-2*j+i),?_⟩
  subst L d
  dsimp only [r,x,i,j,k]
  push_cast
  ring

lemma multiple_bound {L d g u a b c : ℝ}
    (hl : huge ≤ L) (hd : 0 ≤ d) (hg : 1 ≤ g) (hd' : 32*d ≤ g*L^2)
    (hu : L^2*u < 0.105) (hb : L^2*b < 0.105)
    (ha : 0 < a) (hc : 0 < c) (ht : 3*a+c ≤ u+3*b) :
    |d*(4*b-3*a-c) - 2*(L+d)*(c-2*b+a)| < g := by
  have hL : 32 ≤ L := (by norm_num [huge] : (32:ℝ) ≤ huge).trans hl
  have h₁ := mul_le_mul_of_nonneg_left ht (sq_nonneg L)
  have h₂ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) ha
  have h₃ := mul_pos (show 0 < L^2 by have : 0 < L := (by linarith); positivity) hc
  have h₄ : |L^2*(4*b-3*a-c)| ≤ 8 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  have h₅ : |L^2*(c-2*b+a)| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith only [hu,hb,h₁,h₂,h₃]
  apply lt_of_mul_lt_mul_left (a := L^2) _ (sq_nonneg _)
  rw [← abs_of_nonneg (sq_nonneg L),← abs_mul,abs_of_nonneg (sq_nonneg L),
    show L^2*(d*(4*b-3*a-c)-2*(L+d)*(c-2*b+a)) =
      d*(L^2*(4*b-3*a-c))-2*(L+d)*(L^2*(c-2*b+a)) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul (2*(L+d)),abs_of_nonneg hd,abs_of_nonneg (by linarith : 0 ≤ 2*(L+d))]
  have hh : 32*L ≤ g*L^2 := by
    have hf := mul_le_mul_of_nonneg_left hL (show 0 ≤ L by linarith)
    linarith only [hf,le_mul_of_one_le_left (sq_nonneg L) hg]
  linarith only [hd',hh,hL,mul_le_mul_of_nonneg_left h₄ hd,
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(L+d) by linarith)]

theorem common_step (L d g : ℕ) (hg : 1 ≤ g) (gl : g ∣ L) (gd : g ∣ d) (hl : 3 ≤ L) (hd : 32*d ≤ g*L^2) :
    third L d ≤ 3 := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  by_contra! hh
  obtain ⟨he,ht⟩ := ordered hk hm hl (by omega : 4 ≤ third L d)
  obtain ⟨h₁,h₂⟩ := forward_order hk hm hl (by omega) he.le
  obtain ⟨hL,hD⟩ := size h₁ h₂
  have hu : (L:ℝ)^2 * r (K^2) (L+2*d) < 0.105 := by
    rcases le_total 0 (r (K^2) (L+2*d)) with h|h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by gcongr; omega) h)
        (left_small hk hm (by omega : 3 ≤ L+2*d))
    exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt (by norm_num)
  have ha := multiple_bound hL (Nat.cast_nonneg (α := ℝ) d) (by exact_mod_cast hg : (1:ℝ) ≤ g) (by exact_mod_cast hd)
    (left_small hk hm hl) hu (right_positive hk hm (by omega : 3 ≤ L+d))
    (right_positive hk hm (by omega : 3 ≤ L+3*d)) ht
  obtain ⟨z,hz⟩ := integral_multiple (K^2) L d g gl gd
  rw [← hz] at ha
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)] at ha
  have hp : (0:ℝ) < g := by exact_mod_cast hg
  have ht' : |(z:ℝ)| < 1 := lt_of_mul_lt_mul_left (by rwa [mul_one]) hp.le
  have hb : |z| < 1 := by exact_mod_cast ht'
  rw [abs_lt] at hb
  have hf : z = 0 := by omega
  rw [hf,Int.cast_zero,mul_zero] at hz
  obtain ⟨c,hc⟩ := common hk hm
  have hx := (transport hk hm hl (by omega : L ≤ L+d) hc).2
  have hy := (transport hk hm hl (by omega : L ≤ L+2*d) hc).1
  have h₃ := (transport hk hm hl (by omega : L ≤ L+3*d) hc).2
  push_cast at hx hy h₃
  exact curved hL hD hc.1 hx hy h₃ hz.symm


theorem cubic {L t : ℕ} (hl : 3 ≤ L) (ht : 32*t ≤ L^2) : third L (t*L) ≤ 3 :=
  common_step L (t*L) L (by omega) dvd_rfl (dvd_mul_left L t) hl
    (by linarith only [Nat.mul_le_mul_left L ht])

end
end HeightSwitch.Four

end

section
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Four
noncomputable section
open _root_.HeightSwitch.Dilation

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma jump_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ third L (t*L) = 4 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (show 0 < δ/64 by positivity))
  have hα := ha.natCast_mul (pow_ne_zero 2 (by omega : L ≠ 0))
  rw [Nat.cast_pow] at hα
  obtain ⟨t,ht,A,b,ha',hb'⟩ := joint hα (-21*δ/32) (6*δ/16) (N+M+1)
    (show 0 < δ/2048 by positivity)
  let a : ℤ := 2*A
  let d := t*L
  have hd' : N+M+1 ≤ d := ht.trans (Nat.le_mul_of_pos_right t (by omega))
  have h₁ : |2*L*d*(1/K^2)-a+21*δ/16| < δ/1024 := by
    rw [abs_lt] at ha'
    unfold d a
    push_cast
    rw [abs_lt]
    constructor <;> linarith only [ha']
  have h₂ : |(d:ℝ)^2*(1/K^2)-b-6*δ/16| < δ/1024 := by
    unfold d
    push_cast
    rw [abs_lt] at hb' ⊢
    constructor <;> linarith only [hb',hd]
  rw [abs_lt] at h₁ h₂
  have test (k : ℕ) (hh : N ≤ L+k*d) (z : ℤ)
      (hz : (z:ℝ)-1+δ/64 < δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ∧
        δ+k*(2*L*d*(1/K^2)-a)+(k:ℝ)^2*((d:ℝ)^2*(1/K^2)-b) ≤ z) :
      (first (L+k*d):ℤ) = offset L a b k + z := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    exact hz
  refine ⟨t,by omega,?_⟩
  have t₁ := test 1 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₂ := test 2 (by omega) 0 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  have t₃ := test 3 (by omega) 1 (by push_cast; constructor <;> linarith only [h₁,h₂,hd,hu])
  rw [trip t₁ t₂ t₃]
  norm_num

lemma echo_multiple {L : ℕ} (hl : 3 ≤ L) (hc : (first L:ℝ) < x (K^2) L)
    (ha : ¬ Irrational (1/K^2)) (M : ℕ) :
    ∃ t : ℕ, M < t ∧ (∃ z : ℤ, (↑(t*L:ℕ):ℝ)*(1/K^2) = z) ∧ third L (t*L) = 1 := by
  let δ := x (K^2) L - first L
  have hd : 0 < δ := sub_pos.mpr hc
  have hu : δ ≤ 1 := by unfold δ; linarith only [(first_bounds hk hm hl).1]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (asymptotic_lower hk hm (half_pos hd))
  obtain ⟨q,hq⟩ := Classical.not_not.mp ha
  let t := (N+M+1)*q.den
  let d := t*L
  let z : ℤ := ↑(N+M+1)*q.num*L
  have ht : N+M+1 ≤ t := Nat.le_mul_of_pos_right _ q.den_pos
  have hd' : N+M+1 ≤ d := ht.trans (Nat.le_mul_of_pos_right t (by omega))
  have he : (d:ℝ)*(1/K^2) = z := by
    have h : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    rw [← hq,Rat.cast_def]
    unfold d z t
    push_cast
    field_simp
  have test (k : ℕ) (hh : N ≤ L+k*d) :
      (first (L+k*d):ℤ) = offset L (2*L*z) (d*z) k + 1 := by
    apply ceil_correct (hN _ hh) (first_bounds hk hm (by omega)).2
    rw [rem_eq]
    push_cast
    rw [mul_assoc (2*(L:ℝ)) d, pow_two (d:ℝ), mul_assoc (d:ℝ) d, he]
    simp only [sub_self,mul_zero,add_zero,zero_add]
    exact ⟨by change δ/2 < δ; linarith,hu⟩
  refine ⟨t,by omega,⟨z,he⟩,?_⟩
  rw [trip (test 1 (by omega)) (test 2 (by omega)) (test 3 (by omega))]
  norm_num

def Multiples : Prop := ∀ L t : ℕ, 10^2048 ≤ L → L^2 < 32*t →
  third L (t*L) ≠ 4 ∧ (third L (t*L) = 1 → ¬ Aligned (t*L))

omit hk hm in
theorem last_test : H3 ↔ Multiples := by
  obtain ⟨X,hx,hM,_⟩ := scale_exists
  constructor
  · intro h L t hl ht
    exact integer_obstruction.mp h L (t*L) hl
      (ht.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))))
  · intro h
    rw [h3_first hx hM]
    intro L hl
    by_contra! he
    have hu : 10^2048 ≤ L := by
      by_contra! hL
      have h₁ : 10^2048 ≤ (18:ℕ)*10^2047 := by
        rw [show (10:ℕ)^2048=10^2047*10 by rw [← pow_succ],mul_comm 18]
        exact Nat.mul_le_mul_left _ (by decide)
      obtain ⟨ht,hw⟩ := first_spec hl
      have hh := Wide.Lattice.known_prefix hx hM (show 1 ≤ L-2 by omega)
        (show L-2+2 < Wide.Lattice.limit by have := Wide.power_limit; omega) ht hw
      rw [as_ceil _ hl,Nat.ceil_le] at hh
      exact he.not_ge hh
    by_cases ha : Irrational (1/X^2)
    · obtain ⟨t,ht,ht'⟩ := jump_multiple hx hM hl he ha (L^2)
      exact (h L t hu (by omega)).1 ht'
    · obtain ⟨t,ht,ha',ht'⟩ := echo_multiple hx hM hl he ha (L^2)
      exact (h L t hu (by omega)).2 ht' ((aligned_iff hx hM).mpr ha')

end
end HeightSwitch.Four

end

section
open Filter OMA.S_oeis_a259899
namespace HeightSwitch.Variation
noncomputable section

lemma continuous_shift {u : ℝ} (hu : 2 ≤ u) (hu' : u ≤ 3) :
    ContinuousAt shiftQ u := by
  have hc (k : ℕ) : ContinuousAt (G k) u :=
    (G_deriv k (by linarith : 0 < u)).continuousAt
  have hf : ContinuousAt bias u := by
    unfold bias
    fun_prop (disch := aesop)
  have hg : ContinuousAt curvature u := by
    unfold curvature
    fun_prop (disch := aesop)
  exact ContinuousAt.add (by fun_prop : ContinuousAt (fun s : ℝ => 5*s/2) u)
    (hf.div hg (curvature_neg hu hu').ne)

lemma hit {u y : ℝ} {h n : ℕ} (hy : 0 < y) (hy' : y < 1)
    (he : (((h:ℝ)+2)^2-shiftQ u)/u = n+y/((h:ℝ)+2)^2) : grid u h = y := by
  have hp : 0 < y/((h:ℝ)+2)^2 := by positivity
  have hq : y/((h:ℝ)+2)^2 < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hb : boundary u (shiftQ u) h = n+1 := by
    rw [boundary,he,Nat.ceil_eq_iff (by omega)]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith
  rw [grid,remainder,hb,he,Nat.cast_add,Nat.cast_one]
  field_simp
  ring
end
end HeightSwitch.Variation

end

section
open Filter OMA.S_oeis_a259899
namespace HeightSwitch.Variation
noncomputable section

theorem interval {a b y : ℝ} (ha : 2 ≤ a) (hab : a < b) (hb : b ≤ 3)
    (hy : 0 < y) (hy' : y < 1) :
    ∀ᶠ h : ℕ in atTop, ∃ u ∈ Set.Icc a b, grid u h = y := by
  let R := (b*shiftQ a - a*shiftQ b + 2*a*b)/(b-a)
  obtain ⟨N,hN⟩ := exists_nat_gt (max R (shiftQ b))
  filter_upwards [eventually_ge_atTop N] with h hh
  let X := ((h:ℝ)+2)^2
  have hx : (N:ℝ) < X := by
    have hh' : (N:ℝ) ≤ h := by exact_mod_cast hh
    unfold X
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hf := (max_lt_iff.mp (hN.trans hx)).1
  have hg := (max_lt_iff.mp (hN.trans hx)).2
  unfold R at hf
  rw [div_lt_iff₀ (sub_pos.mpr hab)] at hf
  let f := fun u : ℝ => (X-shiftQ u)/u
  have ha' : 0 < a := by linarith
  have hb' := ha'.trans hab
  have hgap : f b + 2 < f a := by
    dsimp only [f]
    field_simp
    linarith
  let n := ⌈f b⌉₊
  have hn : (n:ℝ) < f b + 1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hg.le) hb'.le)
  have ht : 0 < y/X := by unfold X; positivity
  have ht' : y/X < 1 := by
    unfold X
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) h]
  have hv : n+y/X ∈ Set.Icc (f b) (f a) :=
    ⟨by linarith only [ht,show f b ≤ (n:ℝ) from Nat.le_ceil _],by linarith only [hn,ht',hgap]⟩
  have hc : ContinuousOn f (Set.Icc a b) := by
    intro u hu
    have h₁ := ha.trans hu.1
    have h₂ := hu.2.trans hb
    exact ((continuousAt_const.sub (continuous_shift h₁ h₂)).div continuousAt_id
      (by change u ≠ 0; linarith)).continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hab.le hc hv
  exact ⟨u,hu,hit hy hy' he⟩

theorem nearby {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∃ u : ℝ, K^2 < u ∧ u < K^2+ε ∧ grid u h < Threshold.cutoff (-2) := by
  let r := min (ε/3) (1/10)
  have h₁ : 0 < r := by unfold r; positivity
  have h₂ : r ≤ ε/3 := min_le_left _ _
  have h₃ : r ≤ 1/10 := min_le_right _ _
  obtain ⟨hs,hs'⟩ := sharp_scale hk hm
  filter_upwards [interval (a := K^2+r) (b := K^2+2*r) (by linarith) (by linarith)
    (by linarith) (by norm_num : (0:ℝ) < 1/20) (by norm_num)] with h hh
  obtain ⟨u,⟨hu,hu'⟩,ht⟩ := hh
  refine ⟨u,by linarith,by linarith,?_⟩
  rw [ht]
  norm_num [Threshold.cutoff,Threshold.digits]

end
end HeightSwitch.Variation

end
