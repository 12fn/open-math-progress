import Mathlib

/-!
# Random greedy colouring of trees: the path does not minimise the first two colour classes

The vertices of a graph arrive in some order. Each one gets the smallest of the colours 1, 2, 3, ... that none
of its earlier neighbours has. `total G` is the number of vertices with colour 1 or 2, summed over all `n!`
orders. The main theorem `exists_tree_lt_path`: for every `n ≥ 6` there is a tree `G` with `n` vertices and
`total G < total (pathGraph n)`.

The statement uses only `greedy`, `total` (both near the end) and notions of Mathlib. Plan of the proof:

* `F S f` is the expectation of `f` at time `t`, if the vertices of `S` arrive at independent uniform times
  in `[0, 1]`; here it is defined as a polynomial, from the sums over all orders of the subsets of `S`.
  `F_deriv` is its derivative and `F_mul` the independence of separated parts.
* `Split.step`: the recursion for the colour of one vertex from the separated parts at its neighbours.
* `path_P3`, `leg_P3`, `centre_P3`, `middle_P3`: the polynomials for all vertices of the path and the spider.
* `W_succ`, `J_W_succ`: what changes when the long leg gets one more vertex. `θ_pos`: the sign.
* `total_eq`: back from lists to permutations.
-/

open Polynomial Finset
namespace GreedyTrees

/-! ## Orders as lists (last arrival first) -/

/-- All orders of `S`. -/
noncomputable def orders (S : Finset ℕ) : Finset (List ℕ) := S.toList.permutations.toFinset

/-- Sum over all orders of `S`. -/
noncomputable def T (S : Finset ℕ) (f : List ℕ → ℚ) : ℚ := ∑ l ∈ orders S, f l

lemma mem_orders {S : Finset ℕ} {l : List ℕ} : l ∈ orders S ↔ l.Nodup ∧ l.toFinset = S := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    refine ⟨h.nodup_iff.2 S.nodup_toList, ?_⟩
    ext a; rw [List.mem_toFinset, h.mem_iff, mem_toList]
  · rintro ⟨hn, rfl⟩
    rw [List.perm_ext_iff_of_nodup hn (nodup_toList _)]
    intro a; simp

lemma T_empty (f) : T ∅ f = f [] := by
  have : orders ∅ = {[]} := by
    ext l; rw [mem_orders]; simp only [List.toFinset_eq_empty_iff, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; simp
  rw [T, this, sum_singleton]

lemma T_rec {S : Finset ℕ} (hS : S.Nonempty) (f) :
    T S f = ∑ v ∈ S, T (S.erase v) (fun l => f (v :: l)) := by
  unfold T
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ ?_
  · rintro ⟨v, l⟩ h
    rw [mem_sigma, mem_orders] at h
    rw [mem_orders]
    obtain ⟨hv, hn, hl⟩ := h
    simp only at hv hn hl ⊢
    refine ⟨List.nodup_cons.2 ⟨fun hh => ?_, hn⟩, ?_⟩
    · have := List.mem_toFinset.2 hh; rw [hl] at this; simp at this
    · rw [List.toFinset_cons, hl, insert_erase hv]
  · rintro ⟨v, l⟩ _ ⟨w, k⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  · intro l h
    rw [mem_orders] at h
    obtain ⟨hn, hl⟩ := h
    cases l with
    | nil => simp at hl; subst hl; simp at hS
    | cons v l =>
      refine ⟨⟨v, l⟩, ?_, rfl⟩
      rw [List.nodup_cons] at hn
      rw [mem_sigma, mem_orders]
      refine ⟨by simp [← hl], hn.2, ?_⟩
      simp only [← hl, List.toFinset_cons]
      rw [erase_insert]; simpa using hn.1
  · intros; rfl

lemma T_congr {S : Finset ℕ} {f g : List ℕ → ℚ} (h : ∀ l, l.Nodup → l.toFinset = S → f l = g l) :
    T S f = T S g :=
  Finset.sum_congr rfl fun l hl => h l (mem_orders.1 hl).1 (mem_orders.1 hl).2

/-! ## The state at time `t` -/

/-- Expectation of `f` (order so far) at time `X`, uniform independent arrival times. -/
noncomputable def F (S : Finset ℕ) (f : List ℕ → ℚ) : ℚ[X] :=
  ∑ W ∈ S.powerset, C (T W f / (W.card.factorial : ℚ)) * (X ^ W.card * (1 - X) ^ (S.card - W.card))

lemma F_congr {S : Finset ℕ} {f g : List ℕ → ℚ} (h : ∀ l, l.Nodup → l.toFinset ⊆ S → f l = g l) :
    F S f = F S g := by
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [T_congr (g := g)]
  intro l hl hW'
  exact h l hl (hW' ▸ mem_powerset.1 hW)

lemma F_add (S f g) : F S (fun l => f l + g l) = F S f + F S g := by
  unfold F T
  rw [← sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [sum_add_distrib, add_div, C_add]; ring

lemma F_smul (S f) (c : ℚ) : F S (fun l => c * f l) = C c * F S f := by
  unfold F T
  rw [mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [← mul_sum, mul_div_assoc, C_mul]; ring

lemma F_sub (S f g) : F S (fun l => f l - g l) = F S f - F S g := by
  have : F S (fun l => f l - g l) = F S (fun l => f l + (-1) * g l) := by
    congr 1; ext l; ring
  rw [this, F_add, F_smul]; simp; ring

lemma F_sum {ι} (s : Finset ι) (S) (f : ι → List ℕ → ℚ) :
    F S (fun l => ∑ i ∈ s, f i l) = ∑ i ∈ s, F S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [F, T]
  | insert a s ha ih => simp only [sum_insert ha]; rw [F_add, ih]

lemma F_zero (S) : F S (fun _ => 0) = 0 := by simp [F, T]

lemma F_empty (f) : F ∅ f = C (f []) := by simp [F, T_empty]

lemma F_eval_zero (S f) : (F S f).eval 0 = f [] := by
  unfold F
  rw [eval_finsetSum, Finset.sum_eq_single ∅]
  · simp [T_empty]
  · intro W _ hW
    simp [hW]
  · simp

lemma F_eval_one (S f) : (F S f).eval 1 = T S f / (S.card.factorial : ℚ) := by
  unfold F
  rw [eval_finsetSum, Finset.sum_eq_single S]
  · simp
  · intro W hW hne
    have : W.card < S.card := card_lt_card (lt_of_le_of_ne (mem_powerset.1 hW) hne)
    simp [Nat.sub_ne_zero_of_lt this]
  · simp

lemma F_deriv (S f) : derivative (F S f) =
    ∑ v ∈ S, (F (S.erase v) (fun l => f (v :: l)) - F (S.erase v) f) := by
  have hd : ∀ W ∈ S.powerset, derivative (C (T W f / (W.card.factorial : ℚ)) * (X ^ W.card * (1 - X) ^ (S.card - W.card)))
     = ∑ v ∈ W, C (T (W.erase v) (fun l => f (v :: l)) / ((W.erase v).card.factorial : ℚ)) * (X ^ (W.erase v).card * (1 - X) ^ (S.card - W.card))
       - ∑ v ∈ S \ W, C (T W f / (W.card.factorial : ℚ)) * (X ^ W.card * (1 - X) ^ (S.card - 1 - W.card)) := by
    intro W hW
    rw [mem_powerset] at hW
    rw [sum_const, card_sdiff_of_subset hW]
    have h1 : ∑ v ∈ W, C (T (W.erase v) (fun l => f (v :: l)) / ((W.erase v).card.factorial : ℚ)) * (X ^ (W.erase v).card * (1 - X) ^ (S.card - W.card))
        = C (T W f / (W.card.factorial : ℚ)) * (((W.card : ℕ) : ℚ[X]) * X ^ (W.card - 1) * (1 - X) ^ (S.card - W.card)) := by
      rcases W.eq_empty_or_nonempty with rfl | hne
      · simp
      rw [T_rec hne, Finset.sum_div, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [card_erase_of_mem hv]
      obtain ⟨k, hk⟩ : ∃ k, W.card = k + 1 := ⟨W.card - 1, by have := hne.card_pos; omega⟩
      rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]
      have : (T (W.erase v) fun l => f (v :: l)) / ((k.factorial : ℚ))
        = (T (W.erase v) fun l => f (v :: l)) / (((k+1) * k.factorial : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
        have : (k.factorial : ℚ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [this, C_mul]
      simp only [map_natCast]; ring
    rw [h1, derivative_C_mul, derivative_mul, derivative_X_pow, derivative_pow]
    have h2 : S.card - W.card - 1 = S.card - 1 - W.card := by omega
    rw [h2]
    simp only [derivative_sub, derivative_one, derivative_X, nsmul_eq_mul, map_natCast]
    ring
  unfold F
  rw [derivative_sum, Finset.sum_congr rfl hd, sum_sub_distrib, sum_sub_distrib]
  congr 1
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1.erase p.2⟩) (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨W, v⟩ h
      simp only [mem_sigma, mem_powerset] at h ⊢
      exact ⟨h.1 h.2, erase_subset_erase _ h.1⟩
    · rintro ⟨v, W⟩ h
      simp only [mem_sigma, mem_powerset] at h ⊢
      exact ⟨insert_subset h.1 (h.2.trans (erase_subset _ _)), mem_insert_self _ _⟩
    · rintro ⟨W, v⟩ h
      simp only [mem_sigma, mem_powerset] at h ⊢
      simp [insert_erase h.2]
    · rintro ⟨v, W⟩ h
      simp only [mem_sigma, mem_powerset] at h ⊢
      have : v ∉ W := fun hh => by simpa using h.2 hh
      simp [erase_insert this]
    · rintro ⟨W, v⟩ h
      simp only [mem_sigma, mem_powerset] at h ⊢
      have h1 := card_erase_of_mem h.2
      have h2 := card_erase_of_mem (h.1 h.2)
      have h3 : 0 < W.card := card_pos.2 ⟨v, h.2⟩
      have h4 : (S.erase v).card - (W.erase v).card = S.card - W.card := by omega
      rw [h4]
  · rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨W, v⟩ h
      simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
      exact ⟨h.2.1, fun a ha => mem_erase.2 ⟨fun hh => h.2.2 (hh ▸ ha), h.1 ha⟩⟩
    · rintro ⟨v, W⟩ h
      simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
      exact ⟨h.2.trans (erase_subset _ _), h.1, fun hh => by simpa using h.2 hh⟩
    · intros; rfl
    · intros; rfl
    · rintro ⟨W, v⟩ h
      simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
      rw [card_erase_of_mem h.2.1]

lemma poly_ext {p q : ℚ[X]} (h : derivative p = derivative q) (h0 : p.eval 0 = q.eval 0) : p = q := by
  have h1 : derivative (p - q) = 0 := by rw [derivative_sub, h, sub_self]
  have h2 := derivative_eq_zero.1 h1
  rw [natDegree_eq_zero] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 : (p - q).eval 0 = 0 := by rw [eval_sub, h0, sub_self]
  rw [← hc, eval_C] at h3
  rw [h3, C_0] at hc
  exact sub_eq_zero.1 hc.symm

lemma F_one (S) : F S (fun _ => 1) = 1 := by
  refine poly_ext ?_ (by simp [F_eval_zero])
  rw [F_deriv]; simp

/-- Independence of the orders on two disjoint sets. -/
lemma F_mul (k : ℕ) : ∀ (A B : Finset ℕ) (g h : List ℕ → ℚ), (A ∪ B).card = k → Disjoint A B →
    F (A ∪ B) (fun l => g (l.filter (· ∈ A)) * h (l.filter (· ∈ B))) = F A g * F B h := by
  induction k with
  | zero =>
    intro A B g h hk _
    rw [card_eq_zero, union_eq_empty] at hk
    obtain ⟨rfl, rfl⟩ := hk
    simp [F_empty]
  | succ k ih =>
    intro A B g h hk hAB
    refine poly_ext ?_ (by simp [F_eval_zero])
    rw [F_deriv, derivative_mul, F_deriv, F_deriv, sum_union hAB, sum_mul, mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvB : v ∉ B := Finset.disjoint_left.1 hAB hv
      have he : (A ∪ B).erase v = A.erase v ∪ B := by
        rw [erase_union_distrib, erase_eq_of_notMem hvB]
      have hc : (A.erase v ∪ B).card = k := by
        rw [← he, card_erase_of_mem (mem_union_left _ hv), hk]; rfl
      have hd : Disjoint (A.erase v) B := hAB.mono_left (erase_subset _ _)
      rw [sub_mul, ← ih _ _ _ _ hc hd, ← ih _ _ _ _ hc hd, he]
      have hfil : ∀ l : List ℕ, l.toFinset ⊆ A.erase v ∪ B →
          l.filter (· ∈ A) = l.filter (· ∈ A.erase v) := by
        intro l hl
        refine List.filter_congr fun a ha => ?_
        have h1 := hl (List.mem_toFinset.2 ha)
        have : a ≠ v := by
          rintro rfl; simp [hvB] at h1
        simp [this]
      congr 1 <;> refine F_congr fun l _ hl => ?_
      · simp only [List.filter_cons, hv, hvB, decide_true, decide_false, if_true]
        simp [hfil l hl]
      · rw [hfil l hl]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hvA : v ∉ A := Finset.disjoint_right.1 hAB hv
      have he : (A ∪ B).erase v = A ∪ B.erase v := by
        rw [erase_union_distrib, erase_eq_of_notMem hvA]
      have hc : (A ∪ B.erase v).card = k := by
        rw [← he, card_erase_of_mem (mem_union_right _ hv), hk]; rfl
      have hd : Disjoint A (B.erase v) := hAB.mono_right (erase_subset _ _)
      rw [mul_sub, ← ih _ _ _ _ hc hd, ← ih _ _ _ _ hc hd, he]
      have hfil : ∀ l : List ℕ, l.toFinset ⊆ A ∪ B.erase v →
          l.filter (· ∈ B) = l.filter (· ∈ B.erase v) := by
        intro l hl
        refine List.filter_congr fun a ha => ?_
        have h1 := hl (List.mem_toFinset.2 ha)
        have : a ≠ v := by
          rintro rfl; simp [hvA] at h1
        simp [this]
      congr 1 <;> refine F_congr fun l _ hl => ?_
      · simp only [List.filter_cons, hv, hvA, decide_true, decide_false, if_true]
        simp [hfil l hl]
      · rw [hfil l hl]

/-! ## The colouring along a list -/

/-- `1` if `p` holds, otherwise `0`. -/
def ind (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

/-- The colour of a new vertex `v`, if `l` is coloured by `c`; `3` stands for every colour `≥ 3`. -/
def newCol (G : ℕ → ℕ → Prop) [DecidableRel G] (c : ℕ → ℕ) (l : List ℕ) (v : ℕ) : ℕ :=
  if ∃ u ∈ l, G u v ∧ c u = 1 then (if ∃ u ∈ l, G u v ∧ c u = 2 then 3 else 2) else 1

/-- Greedy colours along a list (last arrival first); `0` is not coloured, `3` is third or later. -/
def col (G : ℕ → ℕ → Prop) [DecidableRel G] : List ℕ → ℕ → ℕ
  | [] => fun _ => 0
  | v :: l => Function.update (col G l) v (newCol G (col G l) l v)

section
variable (G : ℕ → ℕ → Prop) [DecidableRel G]

lemma col_cons_self (v l) : col G (v :: l) v = newCol G (col G l) l v := by simp [col]

lemma col_cons_ne {u v : ℕ} (l) (h : u ≠ v) : col G (v :: l) u = col G l u := by simp [col, h]

lemma newCol_ne_zero (c l v) : newCol G c l v ≠ 0 := by
  unfold newCol; split_ifs <;> simp

lemma col_eq_zero {l : List ℕ} {u : ℕ} (h : u ∉ l) : col G l u = 0 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [col_cons_ne G l h.1, ih h.2]

/-- Colours inside `A` do not depend on vertices without edges to `A`. -/
lemma col_filter (A : Finset ℕ) (l : List ℕ) (h : ∀ a ∈ A, ∀ b ∈ l, b ∉ A → ¬ G b a) :
    ∀ a ∈ A, col G l a = col G (l.filter (· ∈ A)) a := by
  induction l with
  | nil => intro a _; rfl
  | cons v l ih =>
    have h' : ∀ a ∈ A, ∀ b ∈ l, b ∉ A → ¬ G b a := fun a ha b hb => h a ha b (List.mem_cons_of_mem _ hb)
    have ih' := ih h'
    intro a ha
    by_cases hv : v ∈ A
    · have hf : (v :: l).filter (· ∈ A) = v :: l.filter (· ∈ A) := by simp [hv]
      rw [hf]
      by_cases hav : a = v
      · subst hav
        rw [col_cons_self, col_cons_self]
        have key : ∀ c, (∃ u ∈ l, G u a ∧ col G l u = c) ↔
            ∃ u ∈ l.filter (· ∈ A), G u a ∧ col G (l.filter (· ∈ A)) u = c := by
          intro c
          constructor
          · rintro ⟨u, hu, hG, hc⟩
            have huA : u ∈ A := by
              by_contra hh; exact h' a ha u hu hh hG
            exact ⟨u, by simp [hu, huA], hG, by rw [← ih' u huA, hc]⟩
          · rintro ⟨u, hu, hG, hc⟩
            simp only [List.mem_filter, decide_eq_true_eq] at hu
            exact ⟨u, hu.1, hG, by rw [ih' u hu.2, hc]⟩
        unfold newCol
        simp only [key]
      · rw [col_cons_ne G _ hav, col_cons_ne G _ hav, ih' a ha]
    · have hf : (v :: l).filter (· ∈ A) = l.filter (· ∈ A) := by simp [hv]
      have hav : a ≠ v := by rintro rfl; exact hv ha
      rw [hf, col_cons_ne G _ hav, ih' a ha]

/-- The colour of one vertex changes only when this vertex arrives. -/
lemma deriv_col {S : Finset ℕ} {v c : ℕ} (hv : v ∈ S) (hc : c ≠ 0) :
    derivative (F S fun l => ind (col G l v = c)) =
      F (S.erase v) fun l => ind (newCol G (col G l) l v = c) := by
  rw [F_deriv, Finset.sum_eq_single v]
  · have : F (S.erase v) (fun l => ind (col G l v = c)) = 0 := by
      rw [← F_zero (S.erase v)]
      refine F_congr fun l _ hl => ?_
      have : v ∉ l := fun h => by simpa using hl (List.mem_toFinset.2 h)
      rw [col_eq_zero G this]; simp [ind, hc.symm]
    rw [this, sub_zero]; simp only [col_cons_self]
  · intro w _ hw
    simp only [col_cons_ne G _ hw.symm, sub_self]
  · exact fun h => absurd hv h

/-- The chances that the vertex `r` of the part `S` has colour 1 or colour 2 at time `X`. -/
def Arm (S : Finset ℕ) (r : ℕ) (A B : ℚ[X]) : Prop :=
  F S (fun l => ind (col G l r = 1)) = A ∧ F S (fun l => ind (col G l r = 2)) = B

lemma arm_empty (r) : Arm G ∅ r 0 0 := by
  constructor <;> rw [F_empty] <;> simp [col, ind]

/-- `S` is `v` together with three separated parts; `r i` is the only neighbour of `v` in part `i`
(if the part is not empty). -/
structure Split (S : Finset ℕ) (v : ℕ) (S₁ : Finset ℕ) (r₁ : ℕ) (S₂ : Finset ℕ) (r₂ : ℕ)
    (S₃ : Finset ℕ) (r₃ : ℕ) : Prop where
  mem : v ∈ S
  eq : S.erase v = (S₁ ∪ S₂) ∪ S₃
  d12 : Disjoint S₁ S₂
  d3 : Disjoint (S₁ ∪ S₂) S₃
  s12 : ∀ a ∈ S₁, ∀ b ∈ S₂, ¬ G a b ∧ ¬ G b a
  s13 : ∀ a ∈ S₁, ∀ b ∈ S₃, ¬ G a b ∧ ¬ G b a
  s23 : ∀ a ∈ S₂, ∀ b ∈ S₃, ¬ G a b ∧ ¬ G b a
  n1 : ∀ u ∈ S₁, G u v ↔ u = r₁
  n2 : ∀ u ∈ S₂, G u v ↔ u = r₂
  n3 : ∀ u ∈ S₃, G u v ↔ u = r₃

end

lemma F_mul3 {S₁ S₂ S₃ : Finset ℕ} (d12 : Disjoint S₁ S₂) (d3 : Disjoint (S₁ ∪ S₂) S₃)
    (g₁ g₂ g₃ : List ℕ → ℚ) :
    F ((S₁ ∪ S₂) ∪ S₃) (fun l => g₁ (l.filter (· ∈ S₁)) * g₂ (l.filter (· ∈ S₂)) * g₃ (l.filter (· ∈ S₃)))
      = F S₁ g₁ * F S₂ g₂ * F S₃ g₃ := by
  rw [← F_mul _ S₁ S₂ g₁ g₂ rfl d12, ← F_mul _ (S₁ ∪ S₂) S₃ _ g₃ rfl d3]
  congr 1; ext l
  simp only [List.filter_filter]
  congr 2 <;> congr 1 <;> refine List.filter_congr fun a _ => ?_ <;> simp <;> tauto

section
variable {G : ℕ → ℕ → Prop} [DecidableRel G]
variable {S S₁ S₂ S₃ : Finset ℕ} {v r₁ r₂ r₃ : ℕ} {A₁ B₁ A₂ B₂ A₃ B₃ : ℚ[X]}

lemma Split.nb (h : Split G S v S₁ r₁ S₂ r₂ S₃ r₃) {l : List ℕ} (hl : l.toFinset ⊆ S.erase v)
    {c : ℕ} (hc : c ≠ 0) :
    (∃ u ∈ l, G u v ∧ col G l u = c) ↔ (col G (l.filter (· ∈ S₁)) r₁ = c ∨
      col G (l.filter (· ∈ S₂)) r₂ = c ∨ col G (l.filter (· ∈ S₃)) r₃ = c) := by
  have hmem : ∀ u ∈ l, u ∈ S₁ ∨ u ∈ S₂ ∨ u ∈ S₃ := by
    intro u hu
    have := hl (List.mem_toFinset.2 hu)
    rw [h.eq] at this
    simpa [or_assoc] using this
  have f1 := col_filter G S₁ l (by
    intro a ha b hb hbA
    rcases hmem b hb with h1 | h1 | h1
    · exact absurd h1 hbA
    · exact (h.s12 a ha b h1).2
    · exact (h.s13 a ha b h1).2)
  have f2 := col_filter G S₂ l (by
    intro a ha b hb hbA
    rcases hmem b hb with h1 | h1 | h1
    · exact (h.s12 b h1 a ha).1
    · exact absurd h1 hbA
    · exact (h.s23 a ha b h1).2)
  have f3 := col_filter G S₃ l (by
    intro a ha b hb hbA
    rcases hmem b hb with h1 | h1 | h1
    · exact (h.s13 b h1 a ha).1
    · exact (h.s23 b h1 a ha).1
    · exact absurd h1 hbA)
  have back : ∀ (A : Finset ℕ) (r : ℕ), (∀ u ∈ A, G u v ↔ u = r) →
      (∀ a ∈ A, col G l a = col G (l.filter (· ∈ A)) a) → col G (l.filter (· ∈ A)) r = c →
      ∃ u ∈ l, G u v ∧ col G l u = c := by
    intro A r hn hf hh
    have hr : r ∈ l.filter (· ∈ A) := by
      by_contra hr; rw [col_eq_zero G hr] at hh; exact hc hh.symm
    simp only [List.mem_filter, decide_eq_true_eq] at hr
    exact ⟨r, hr.1, (hn r hr.2).2 rfl, by rw [hf r hr.2, hh]⟩
  constructor
  · rintro ⟨u, hu, hG, hcu⟩
    rcases hmem u hu with h1 | h1 | h1
    · left; rw [← (h.n1 u h1).1 hG, ← f1 u h1, hcu]
    · right; left; rw [← (h.n2 u h1).1 hG, ← f2 u h1, hcu]
    · right; right; rw [← (h.n3 u h1).1 hG, ← f3 u h1, hcu]
  · rintro (hh | hh | hh)
    · exact back S₁ r₁ h.n1 f1 hh
    · exact back S₂ r₂ h.n2 f2 hh
    · exact back S₃ r₃ h.n3 f3 hh

lemma Arm.one (h : Arm G S₁ r₁ A₁ B₁) : F S₁ (fun l => 1 - ind (col G l r₁ = 1)) = 1 - A₁ := by
  rw [F_sub, F_one, h.1]

lemma Arm.two (h : Arm G S₁ r₁ A₁ B₁) : F S₁ (fun l => 1 - ind (col G l r₁ = 2)) = 1 - B₁ := by
  rw [F_sub, F_one, h.2]

lemma Arm.both (h : Arm G S₁ r₁ A₁ B₁) :
    F S₁ (fun l => 1 - ind (col G l r₁ = 1) - ind (col G l r₁ = 2)) = 1 - A₁ - B₁ := by
  rw [F_sub, F_sub, F_one, h.1, h.2]

/-- The recursion: the chances for the colour of `v` at the moment when it arrives. -/
theorem Split.step (h : Split G S v S₁ r₁ S₂ r₂ S₃ r₃) (a₁ : Arm G S₁ r₁ A₁ B₁)
    (a₂ : Arm G S₂ r₂ A₂ B₂) (a₃ : Arm G S₃ r₃ A₃ B₃) :
    derivative (F S fun l => ind (col G l v = 1)) = (1 - A₁) * (1 - A₂) * (1 - A₃) ∧
    derivative (F S fun l => ind (col G l v = 2)) =
      (1 - B₁) * (1 - B₂) * (1 - B₃) - (1 - A₁ - B₁) * (1 - A₂ - B₂) * (1 - A₃ - B₃) ∧
    derivative (F S fun l => ind (col G l v = 3)) =
      1 - (1 - A₁) * (1 - A₂) * (1 - A₃) - (1 - B₁) * (1 - B₂) * (1 - B₃)
        + (1 - A₁ - B₁) * (1 - A₂ - B₂) * (1 - A₃ - B₃) := by
  rw [deriv_col G h.mem one_ne_zero, deriv_col G h.mem two_ne_zero, deriv_col G h.mem three_ne_zero,
    ← a₁.both, ← a₂.both, ← a₃.both, ← a₁.one, ← a₂.one, ← a₃.one, ← a₁.two, ← a₂.two, ← a₃.two,
    ← F_mul3 h.d12 h.d3, ← F_mul3 h.d12 h.d3, ← F_mul3 h.d12 h.d3, ← h.eq,
    ← F_sub, ← F_one (S.erase v), ← F_sub, ← F_sub, ← F_add]
  refine ⟨F_congr fun l _ hl => ?_, F_congr fun l _ hl => ?_, F_congr fun l _ hl => ?_⟩ <;>
  · have h1 := h.nb hl one_ne_zero
    have h2 := h.nb hl two_ne_zero
    unfold newCol
    simp only [h1, h2]
    generalize col G (l.filter (· ∈ S₁)) r₁ = x
    generalize col G (l.filter (· ∈ S₂)) r₂ = y
    generalize col G (l.filter (· ∈ S₃)) r₃ = z
    by_cases x1 : x = 1 <;> by_cases x2 : x = 2 <;> by_cases y1 : y = 1 <;> by_cases y2 : y = 2 <;>
    by_cases z1 : z = 1 <;> by_cases z2 : z = 2 <;> first | omega | simp [ind, x1, x2, y1, y2, z1, z2]

lemma eval_zero_ind {c : ℕ} (hc : c ≠ 0) : (F S fun l => ind (col G l v = c)).eval 0 = 0 := by
  rw [F_eval_zero]; simp [col, ind, hc.symm]

/-- A new arm from its derivatives. -/
theorem Split.arm (h : Split G S v S₁ r₁ S₂ r₂ S₃ r₃) (a₁ : Arm G S₁ r₁ A₁ B₁)
    (a₂ : Arm G S₂ r₂ A₂ B₂) (a₃ : Arm G S₃ r₃ A₃ B₃) {A B : ℚ[X]} (hA0 : A.eval 0 = 0)
    (hB0 : B.eval 0 = 0) (hA : derivative A = (1 - A₁) * (1 - A₂) * (1 - A₃))
    (hB : derivative B =
      (1 - B₁) * (1 - B₂) * (1 - B₃) - (1 - A₁ - B₁) * (1 - A₂ - B₂) * (1 - A₃ - B₃)) :
    Arm G S v A B := by
  obtain ⟨s1, s2, -⟩ := h.step a₁ a₂ a₃
  exact ⟨poly_ext (s1.trans hA.symm) (by rw [eval_zero_ind one_ne_zero, hA0]),
    poly_ext (s2.trans hB.symm) (by rw [eval_zero_ind two_ne_zero, hB0])⟩

end

/-! ## The polynomials -/

/-- `X ^ k / k!` -/
noncomputable def u (k : ℕ) : ℚ[X] := C (1 / (k.factorial : ℚ)) * X ^ k

lemma u_zero : u 0 = 1 := by simp [u]
lemma u_one : u 1 = X := by simp [u]

lemma u_deriv (k) : derivative (u (k + 1)) = u k := by
  have h : (k.factorial : ℚ) ≠ 0 := by positivity
  have h' : ((k : ℚ) + 1) ≠ 0 := by positivity
  rw [u, u, derivative_C_mul, derivative_X_pow, Nat.factorial_succ, Nat.add_sub_cancel, ← mul_assoc, ← C_mul]
  congr 2; push_cast; field_simp

lemma u_eval_zero (k) : (u (k + 1)).eval 0 = 0 := by simp [u]

/-- Chance that the end of a path with `k` vertices has colour 1. -/
noncomputable def A (k : ℕ) : ℚ[X] := ∑ i ∈ range k, (-1) ^ i * u (i + 1)

/-- Chance that the end of a path with `k` vertices has colour 2. -/
noncomputable def B (k : ℕ) : ℚ[X] := if k = 0 then 0 else X - A k

lemma A_zero : A 0 = 0 := by simp [A]
lemma B_zero : B 0 = 0 := by simp [B]
lemma A_succ (k) : A (k + 1) = A k + (-1) ^ k * u (k + 1) := by rw [A, sum_range_succ, ← A]
lemma B_succ (k) : B (k + 1) = X - A (k + 1) := by simp [B]
lemma B_pos {k} (h : k ≠ 0) : B k = X - A k := by simp [B, h]
lemma A_one : A 1 = X := by simp [A, u_one]
lemma B_one : B 1 = 0 := by rw [B_succ, A_one, sub_self]

lemma neg_one_pow_deriv (k : ℕ) (p : ℚ[X]) : derivative ((-1) ^ k * p) = (-1) ^ k * derivative p := by
  rcases neg_one_pow_eq_or ℚ[X] k with h | h <;> simp [h]

lemma A_eval_zero (k) : (A k).eval 0 = 0 := by
  rw [A, eval_finsetSum]
  exact Finset.sum_eq_zero fun i _ => by rw [eval_mul, u_eval_zero, mul_zero]

lemma B_eval_zero (k) : (B k).eval 0 = 0 := by
  unfold B; split_ifs <;> simp [A_eval_zero]

lemma A_deriv (k) : derivative (A (k + 1)) = 1 - A k := by
  induction k with
  | zero => simp [A_one, A_zero]
  | succ k ih =>
    rw [A_succ (k + 1), derivative_add, ih, neg_one_pow_deriv, u_deriv, A_succ k]; ring

lemma B_deriv (k) : derivative (B (k + 1)) = A k := by
  rw [B_succ, derivative_sub, A_deriv, derivative_X]; ring

/-- Difference between spider and path at distance `j` from the centre. -/
noncomputable def d (j : ℕ) : ℚ[X] := (-1) ^ j * (-u (j + 2) + 2 * u (j + 3) - 2 * u (j + 4))

lemma d_deriv (j) : derivative (d (j + 1)) = - d j := by
  unfold d
  rw [neg_one_pow_deriv]
  have h2 : (2 : ℚ[X]) = C 2 := rfl
  rw [derivative_sub, derivative_add, derivative_neg, h2, derivative_C_mul, derivative_C_mul]
  rw [show j + 1 + 2 = (j + 2) + 1 by ring, show j + 1 + 3 = (j + 3) + 1 by ring,
    show j + 1 + 4 = (j + 4) + 1 by ring, u_deriv, u_deriv, u_deriv]
  ring

lemma d_eval_zero (j) : (d j).eval 0 = 0 := by
  unfold d; simp [u]

/-- Chances for the vertex at distance `j` from the centre, seen from the far side of the long leg. -/
noncomputable def A' (j : ℕ) : ℚ[X] := A (j + 4) + d j
noncomputable def B' (j : ℕ) : ℚ[X] := if j = 0 then B 4 - d 0 - 3 * u 4 else X - A' j

/-! ## The two graphs -/

/-- The path 0 - 1 - 2 - ... -/
def pG (i j : ℕ) : Prop := i = j + 1 ∨ j = i + 1
instance : DecidableRel pG := fun i j => by unfold pG; infer_instance

/-- The spider with centre 3 and the legs 0; 2 - 1; 4 - 5 - 6 - ... -/
def sG (i j : ℕ) : Prop :=
  (i = j + 1 ∧ j ≠ 0) ∨ (j = i + 1 ∧ i ≠ 0) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
instance : DecidableRel sG := fun i j => by unfold sG; infer_instance

/-- decides the conditions on edges and sets -/
macro "splt" : tactic => `(tactic| (constructor <;> (try simp only [Finset.disjoint_left, Finset.ext_iff]) <;>
  simp only [mem_erase, mem_union, mem_range, mem_Ico, mem_insert, mem_singleton, notMem_empty, sG, pG, or_false, false_or, or_true, true_or, and_true, true_and,
    iff_false,
    IsEmpty.forall_iff, implies_true, not_false_eq_true] <;>
  (intros; first | omega | tauto)))

section
variable {G : ℕ → ℕ → Prop} [DecidableRel G]

lemma right_arm (hG : ∀ i j, 1 ≤ i → 1 ≤ j → (G i j ↔ i = j + 1 ∨ j = i + 1)) (k : ℕ) :
    ∀ a, 1 ≤ a → Arm G (Ico a (a + k)) a (A k) (B k) := by
  induction k with
  | zero => intro a _; simpa [A_zero, B_zero] using arm_empty G a
  | succ k ih =>
    intro a ha
    have hs : Split G (Ico a (a + (k + 1))) a (Ico (a + 1) (a + 1 + k)) (a + 1) ∅ 0 ∅ 0 := by
      constructor
      case n1 =>
        intro w hw; rw [mem_Ico] at hw; rw [hG w a (by omega) ha]; omega
      all_goals (try simp only [Finset.disjoint_left, Finset.ext_iff])
      all_goals simp only [mem_erase, mem_union, mem_Ico, notMem_empty, or_false,
        IsEmpty.forall_iff, implies_true, not_false_eq_true]
      all_goals (intros; omega)
    refine hs.arm (ih (a + 1) (by omega)) (arm_empty G 0) (arm_empty G 0) (A_eval_zero _) (B_eval_zero _) ?_ ?_
    · rw [A_deriv]; ring
    · rw [B_deriv]; ring
end

lemma pG_std : ∀ i j, 1 ≤ i → 1 ≤ j → (pG i j ↔ i = j + 1 ∨ j = i + 1) := fun _ _ _ _ => Iff.rfl
lemma sG_std : ∀ i j, 1 ≤ i → 1 ≤ j → (sG i j ↔ i = j + 1 ∨ j = i + 1) := by
  intro i j _ _; unfold sG; omega

lemma left_arm (k : ℕ) : Arm pG (range k) (k - 1) (A k) (B k) := by
  induction k with
  | zero => simpa [A_zero, B_zero] using arm_empty pG 0
  | succ k ih =>
    have hs : Split pG (range (k + 1)) k (range k) (k - 1) ∅ 0 ∅ 0 := by splt
    refine hs.arm ih (arm_empty pG 0) (arm_empty pG 0) (A_eval_zero _) (B_eval_zero _) ?_ ?_
    · rw [A_deriv]; ring
    · rw [B_deriv]; ring

lemma arm_leaf : Arm sG {0} 0 X 0 := by
  have hs : Split sG {0} 0 ∅ 0 ∅ 0 ∅ 0 := by splt
  exact hs.arm (arm_empty _ 0) (arm_empty _ 0) (arm_empty _ 0) (by simp) (by simp) (by simp) (by simp)

lemma arm_leaf1 : Arm sG {1} 1 X 0 := by
  have hs : Split sG {1} 1 ∅ 0 ∅ 0 ∅ 0 := by splt
  exact hs.arm (arm_empty _ 0) (arm_empty _ 0) (arm_empty _ 0) (by simp) (by simp) (by simp) (by simp)

lemma arm_two : Arm sG {1, 2} 2 (A 2) (B 2) := by
  have hs : Split sG {1, 2} 2 {1} 1 ∅ 0 ∅ 0 := by splt
  refine hs.arm arm_leaf1 (arm_empty _ 0) (arm_empty _ 0) (A_eval_zero _) (B_eval_zero _) ?_ ?_
  · rw [A_deriv, A_one]; ring
  · rw [B_deriv, A_one]; ring

lemma A2 : A 2 = X - u 2 := by rw [A_succ, A_one]; ring
lemma B2 : B 2 = u 2 := by rw [B_succ, A2]; ring
lemma A4 : A 4 = X - u 2 + u 3 - u 4 := by rw [A_succ, A_succ, A2]; ring
lemma B4 : B 4 = u 2 - u 3 + u 4 := by rw [B_succ, A4]; ring

lemma A'0 : A' 0 = X - 2 * u 2 + 3 * u 3 - 3 * u 4 := by unfold A' d; rw [A4]; ring
lemma B'0 : B' 0 = 2 * u 2 - 3 * u 3 := by simp only [B', if_true]; unfold d; rw [B4]; ring

lemma two_eq : (2 : ℚ[X]) = C 2 := rfl
lemma three_eq : (3 : ℚ[X]) = C 3 := rfl

lemma Xu (k : ℕ) : X * u k = ((k : ℚ[X]) + 1) * u (k + 1) := by
  have h : (k.factorial : ℚ) ≠ 0 := by positivity
  have h' : ((k : ℚ) + 1) ≠ 0 := by positivity
  have : ((k : ℚ[X]) + 1) = C ((k : ℚ) + 1) := by simp
  rw [this, u, u, ← mul_assoc (C ((k : ℚ) + 1)), ← C_mul, Nat.factorial_succ, pow_succ]
  have : ((k : ℚ) + 1) * (1 / (((k + 1) * k.factorial : ℕ) : ℚ)) = 1 / (k.factorial : ℚ) := by
    push_cast; field_simp
  rw [this]; ring

lemma XX : X * X = 2 * u 2 := by rw [← u_one]; nth_rw 1 [u_one]; rw [Xu]; norm_num

lemma u_deriv' (k) (h : k ≠ 0) : derivative (u k) = u (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h; exact u_deriv j

lemma spider_arm (j : ℕ) : Arm sG (range (4 + j)) (3 + j) (A' j) (B' j) := by
  induction j with
  | zero =>
    have hs : Split sG (range 4) 3 {0} 0 {1, 2} 2 ∅ 0 := by splt
    have h2 := XX
    have h3 : X * u 2 = 3 * u 3 := by rw [Xu]; norm_num
    refine hs.arm arm_leaf arm_two (arm_empty _ 0) ?_ ?_ ?_ ?_
    · rw [A'0]; simp [u]
    · rw [B'0]; simp [u]
    · rw [A'0, A2, two_eq, three_eq]
      simp only [derivative_add, derivative_sub, derivative_C_mul, u_deriv' 2 two_ne_zero, u_deriv' 3 three_ne_zero, u_deriv' 4 four_ne_zero, derivative_X]
      rw [← two_eq, ← three_eq]
      norm_num [u_one]
      linear_combination (-1 : ℚ[X]) * h2 + h3
    · rw [B'0, A2, B2, two_eq, three_eq]
      simp only [derivative_sub, derivative_C_mul, u_deriv' 2 two_ne_zero, u_deriv' 3 three_ne_zero]
      rw [← two_eq, ← three_eq]
      norm_num [u_one]
      linear_combination h2
  | succ j ih =>
    have hs : Split sG (range (4 + (j + 1))) (3 + (j + 1)) (range (4 + j)) (3 + j) ∅ 0 ∅ 0 := by splt
    have hA : derivative (A' (j + 1)) = 1 - A' j := by
      unfold A'; rw [derivative_add, d_deriv, show j + 1 + 4 = (j + 4) + 1 by ring, A_deriv]; ring
    have e0 : (A' (j + 1)).eval 0 = 0 := by unfold A'; rw [eval_add, A_eval_zero, d_eval_zero, add_zero]
    refine hs.arm ih (arm_empty _ 0) (arm_empty _ 0) e0 ?_ ?_ ?_
    · simp [B', e0]
    · rw [hA]; ring
    · simp only [B', if_neg (Nat.succ_ne_zero j)]
      rw [derivative_sub, hA, derivative_X]; ring

/-! ## The third colour, vertex by vertex -/

/-- Chance that `v` has a colour `≥ 3` at time `X`. -/
noncomputable def P3 (G : ℕ → ℕ → Prop) [DecidableRel G] (n v : ℕ) : ℚ[X] :=
  F (range n) fun l => ind (col G l v = 3)

lemma path_P3 {n v : ℕ} (hv : v < n) :
    derivative (P3 pG n v) = A v * B (n - 1 - v) + B v * A (n - 1 - v) := by
  have hs : Split pG (range n) v (range v) (v - 1) (Ico (v + 1) (v + 1 + (n - 1 - v))) (v + 1) ∅ 0 := by splt
  rw [P3, (hs.step (left_arm v) (right_arm pG_std _ (v + 1) (by omega)) (arm_empty _ 0)).2.2]; ring

lemma leg_P3 {m j : ℕ} (hj : j < m) :
    derivative (P3 sG (4 + m) (4 + j)) = A' j * B (m - 1 - j) + B' j * A (m - 1 - j) := by
  have hs : Split sG (range (4 + m)) (4 + j) (range (4 + j)) (3 + j)
    (Ico (4 + j + 1) (4 + j + 1 + (m - 1 - j))) (4 + j + 1) ∅ 0 := by splt
  rw [P3, (hs.step (spider_arm j) (right_arm sG_std _ (4 + j + 1) (by omega)) (arm_empty _ 0)).2.2]; ring

lemma centre_P3 (m : ℕ) : derivative (P3 sG (4 + m) 3) =
    1 - (1 - X) * (1 - A 2) * (1 - A m) - (1 - B 2) * (1 - B m) + (1 - X) * (1 - A 2 - B 2) * (1 - A m - B m) := by
  have hs : Split sG (range (4 + m)) 3 {0} 0 {1, 2} 2 (Ico 4 (4 + m)) 4 := by splt
  rw [P3, (hs.step arm_leaf arm_two (right_arm sG_std m 4 (by omega))).2.2]; ring

lemma leaf0_P3 (m : ℕ) : derivative (P3 sG (4 + m) 0) = 0 := by
  have hs : Split sG (range (4 + m)) 0 (Ico 1 (4 + m)) 3 ∅ 0 ∅ 0 := by splt
  rw [P3, (hs.step ⟨rfl, rfl⟩ (arm_empty _ 0) (arm_empty _ 0)).2.2]; ring

lemma leaf1_P3 (m : ℕ) : derivative (P3 sG (4 + m) 1) = 0 := by
  have hs : Split sG (range (4 + m)) 1 ({0} ∪ Ico 2 (4 + m)) 2 ∅ 0 ∅ 0 := by splt
  rw [P3, (hs.step ⟨rfl, rfl⟩ (arm_empty _ 0) (arm_empty _ 0)).2.2]; ring

lemma middle_P3 {m : ℕ} (hm : m ≠ 0) : derivative (P3 sG (4 + m) 2) =
    X * (u 2 - 2 * u 3 + B (m + 1)) := by
  have hs : Split sG (range (4 + m)) 2 {1} 1 ({0} ∪ Ico 3 (4 + m)) 3 ∅ 0 := by splt
  have ht : Split sG ({0} ∪ Ico 3 (4 + m)) 3 {0} 0 (Ico 4 (4 + m)) 4 ∅ 0 := by splt
  have hB := (ht.step arm_leaf (right_arm sG_std m 4 (by omega)) (arm_empty _ 0)).2.1
  have hB' : F ({0} ∪ Ico 3 (4 + m)) (fun l => ind (col sG l 3 = 2)) = u 2 - 2 * u 3 + B (m + 1) := by
    refine poly_ext ?_ ?_
    · rw [hB, two_eq]
      simp only [derivative_add, derivative_sub, derivative_C_mul, u_deriv' 2 two_ne_zero, u_deriv' 3 three_ne_zero, B_deriv]
      rw [← two_eq, B_pos hm]
      norm_num [u_one]
      linear_combination (-1 : ℚ[X]) * XX
    · rw [eval_zero_ind two_ne_zero]; simp [u, B_eval_zero]
  rw [P3, (hs.step arm_leaf1 ⟨rfl, hB'⟩ (arm_empty _ 0)).2.2]; ring

/-! ## The integral from 0 to 1, and the difference between spider and path -/

/-- The integral from 0 to 1. -/
noncomputable def J : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun k => (1 / ((k : ℚ) + 1)) • LinearMap.id

lemma J_monomial (k : ℕ) (c : ℚ) : J (C c * X ^ k) = c / (k + 1) := by
  rw [J, lsum_apply, C_mul_X_pow_eq_monomial, sum_monomial_index _ _ (by simp)]; simp; ring

lemma J_deriv (p : ℚ[X]) : J (derivative p) = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, map_add, hp, hq, eval_add, eval_add]; ring
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, derivative_C_mul, derivative_X_pow]
    cases k with
    | zero => simp
    | succ k =>
      have h' : ((k : ℚ) + 1) ≠ 0 := by positivity
      have : C c * (C ((k + 1 : ℕ) : ℚ) * X ^ (k + 1 - 1)) = C (c * (k + 1)) * X ^ k := by
        rw [← mul_assoc, ← C_mul]; simp
      rw [this, J_monomial]; simp; field_simp

lemma J_uu (a b : ℕ) : J (u a * u b) = 1 / (a.factorial * b.factorial * (a + b + 1) : ℚ) := by
  have : u a * u b = C (1 / (a.factorial : ℚ) * (1 / (b.factorial : ℚ))) * X ^ (a + b) := by
    rw [u, u, C_mul, pow_add]; ring
  rw [this, J_monomial]; push_cast
  have h1 : (a.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (b.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((a : ℚ) + b + 1) ≠ 0 := by positivity
  field_simp

lemma J_u (a : ℕ) : J (u a) = 1 / (a.factorial * (a + 1) : ℚ) := by
  have := J_uu a 0; rw [u_zero, mul_one] at this; simpa using this

lemma conv (N : ℕ) : ∑ i ∈ range (N + 1), u i * u (N - i) = 2 ^ N * u N := by
  have h : ∀ i ∈ range (N + 1), u i * u (N - i) = (N.choose i : ℚ[X]) * u N := by
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hc : ((N.choose i : ℕ) : ℚ[X]) = C (N.choose i : ℚ) := by simp
    rw [u, u, u, hc, Nat.cast_choose ℚ hi']
    have h1 : (i.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((N - i).factorial : ℚ) ≠ 0 := by positivity
    have h3 : (N.factorial : ℚ) ≠ 0 := by positivity
    calc _ = C (1 / (i.factorial : ℚ) * (1 / ((N - i).factorial : ℚ))) * X ^ (i + (N - i)) := by
          rw [C_mul, pow_add]; ring
      _ = _ := by
          rw [← mul_assoc, ← C_mul, Nat.add_sub_cancel' hi']
          congr 2; field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; simp

/-- Sum of the arrival densities of third colours in the path with `m + 4` vertices. -/
noncomputable def WP (m : ℕ) : ℚ[X] := ∑ v ∈ range (m + 4), (A v * B (m + 3 - v) + B v * A (m + 3 - v))

/-- The same for the spider with the legs 1, 2, `m`. -/
noncomputable def WS (m : ℕ) : ℚ[X] :=
  ∑ j ∈ range m, (A' j * B (m - 1 - j) + B' j * A (m - 1 - j)) +
  (1 - (1 - X) * (1 - A 2) * (1 - A m) - (1 - B 2) * (1 - B m) + (1 - X) * (1 - A 2 - B 2) * (1 - A m - B m)) +
  X * (u 2 - 2 * u 3 + B (m + 1))

noncomputable def Z (i : ℕ) : ℚ[X] := B i - A i

lemma Z_succ_succ (i) : Z (i + 2) = Z (i + 1) + 2 * (-1) ^ i * u (i + 2) := by
  unfold Z; rw [B_succ, B_succ, A_succ (i + 1)]; ring
lemma Z_zero : Z 0 = 0 := by simp [Z, A_zero, B_zero]
lemma Z_one : Z 1 = - u 1 := by simp [Z, A_one, B_one, u_one]

noncomputable def SS (m : ℕ) : ℚ[X] := ∑ j ∈ range m, d j * Z (m - 1 - j)

lemma leg_sum (m : ℕ) : ∑ j ∈ range (m + 1), (A' j * B (m + 1 - 1 - j) + B' j * A (m + 1 - 1 - j))
    - ∑ j ∈ range (m + 1), (A (j + 4) * B (m + 1 - 1 - j) + B (j + 4) * A (m + 1 - 1 - j))
    = SS (m + 1) - 3 * u 4 * A m := by
  rw [← sum_sub_distrib, sum_range_succ', SS, sum_range_succ' (fun j => d j * Z (m + 1 - 1 - j))]
  have : ∀ j ∈ range m, A' (j + 1) * B (m + 1 - 1 - (j + 1)) + B' (j + 1) * A (m + 1 - 1 - (j + 1)) -
      (A (j + 1 + 4) * B (m + 1 - 1 - (j + 1)) + B (j + 1 + 4) * A (m + 1 - 1 - (j + 1)))
      = d (j + 1) * Z (m + 1 - 1 - (j + 1)) := by
    intro j _
    simp only [B', if_neg (Nat.succ_ne_zero j), A', Z]
    rw [B_succ (j + 1 + 3)]; ring
  rw [Finset.sum_congr rfl this]
  simp only [B', if_true, A', Z]
  simp only [Nat.add_sub_cancel, Nat.sub_zero, zero_add]
  ring

lemma sig2 (k : ℕ) : ∑ j ∈ range (k + 1), u (j + 2) * u (k + 1 - j) =
    2 ^ (k + 3) * u (k + 3) - 2 * u (k + 3) - u 1 * u (k + 2) := by
  have h := conv (k + 3)
  rw [sum_range_succ, sum_range_succ', sum_range_succ'] at h
  have e : ∀ j, k + 3 - (j + 1 + 1) = k + 1 - j := fun j => by omega
  simp only [e, Nat.sub_self, Nat.sub_zero, u_zero] at h
  rw [show k + 3 - (0 + 1) = k + 2 by omega] at h
  simp only [zero_add, add_assoc, Nat.reduceAdd] at h ⊢
  linear_combination h

lemma sig3 (k : ℕ) : ∑ j ∈ range (k + 1), u (j + 3) * u (k + 1 - j) =
    2 ^ (k + 4) * u (k + 4) - 2 * u (k + 4) - u 1 * u (k + 3) - u 2 * u (k + 2) := by
  have h := conv (k + 4)
  rw [sum_range_succ, sum_range_succ', sum_range_succ', sum_range_succ'] at h
  have e : ∀ j, k + 4 - (j + 1 + 1 + 1) = k + 1 - j := fun j => by omega
  simp only [e, Nat.sub_self, Nat.sub_zero, u_zero] at h
  rw [show k + 4 - (0 + 1) = k + 3 by omega, show k + 4 - (0 + 1 + 1) = k + 2 by omega] at h
  simp only [zero_add, add_assoc, Nat.reduceAdd] at h ⊢
  linear_combination h

lemma sig4 (k : ℕ) : ∑ j ∈ range (k + 1), u (j + 4) * u (k + 1 - j) =
    2 ^ (k + 5) * u (k + 5) - 2 * u (k + 5) - u 1 * u (k + 4) - u 2 * u (k + 3) - u 3 * u (k + 2) := by
  have h := conv (k + 5)
  rw [sum_range_succ, sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ'] at h
  have e : ∀ j, k + 5 - (j + 1 + 1 + 1 + 1) = k + 1 - j := fun j => by omega
  simp only [e, Nat.sub_self, Nat.sub_zero, u_zero] at h
  rw [show k + 5 - (0 + 1) = k + 4 by omega, show k + 5 - (0 + 1 + 1) = k + 3 by omega,
    show k + 5 - (0 + 1 + 1 + 1) = k + 2 by omega] at h
  simp only [zero_add, add_assoc, Nat.reduceAdd] at h ⊢
  linear_combination h

lemma sgn (j k : ℕ) (h : j ≤ k) : (-1 : ℚ[X]) ^ j * (-1) ^ (k - j) = (-1) ^ k := by
  rw [← pow_add, Nat.add_sub_cancel' h]

lemma SS_succ (k : ℕ) : SS (k + 2) - SS (k + 1) =
    (-1) ^ k * (2 * (∑ j ∈ range (k + 1), u (j + 2) * u (k + 1 - j))
      - 4 * (∑ j ∈ range (k + 1), u (j + 3) * u (k + 1 - j))
      + 4 * (∑ j ∈ range (k + 1), u (j + 4) * u (k + 1 - j)))
      + d k * u 1 := by
  have h1 : SS (k + 2) = ∑ j ∈ range (k + 1), d j * Z (k + 1 - j) := by
    rw [SS, sum_range_succ]; simp [Z_zero]
  have h2 : ∀ j ∈ range (k + 1), d j * Z (k + 1 - j) - d j * Z (k + 1 - 1 - j) =
      (-1) ^ k * (2 * (u (j + 2) * u (k + 1 - j)) - 4 * (u (j + 3) * u (k + 1 - j))
        + 4 * (u (j + 4) * u (k + 1 - j))) + if j = k then d k * u 1 else 0 := by
    intro j hj
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rcases eq_or_lt_of_le hj' with rfl | hlt
    · simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.sub_self, Z_zero, Z_one, if_true, d]
      ring
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      rw [if_neg (by omega), show j + i + 1 + 1 - j = i + 2 by omega,
        show j + i + 1 + 1 - 1 - j = i + 1 by omega, Z_succ_succ, d,
        show (-1 : ℚ[X]) ^ (j + i + 1) = (-1) ^ j * (-1) ^ i * (-1) by rw [pow_succ, pow_add]]
      ring
  rw [h1, SS, ← sum_sub_distrib, Finset.sum_congr rfl h2, sum_add_distrib, ← mul_sum, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  simp

/-- Difference of the densities, spider minus path. -/
noncomputable def W (m : ℕ) : ℚ[X] := WS m - WP m

lemma WP_split (m : ℕ) : WP m = ∑ j ∈ range m, (A (j + 4) * B (m - 1 - j) + B (j + 4) * A (m - 1 - j))
    + (A 3 * B m + B 3 * A m) + (A 2 * B (m + 1) + B 2 * A (m + 1)) + (A 1 * B (m + 2) + B 1 * A (m + 2)) := by
  rw [WP, sum_range_succ', sum_range_succ', sum_range_succ', sum_range_succ']
  have e : ∀ j, m + 3 - (j + 1 + 1 + 1 + 1) = m - 1 - j := fun j => by omega
  simp only [e, zero_add, Nat.reduceAdd, A_zero, B_zero, Nat.sub_zero, add_assoc]
  rw [show m + 3 - 3 = m by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega]
  ring

lemma A3 : A 3 = u 1 - u 2 + u 3 := by rw [A_succ, A2, u_one]; ring
lemma B3 : B 3 = u 2 - u 3 := by rw [B_succ, A3, u_one]; ring

/-- The step from the leg `k + 1` to the leg `k + 2`. -/
lemma W_succ (k : ℕ) : W (k + 2) - W (k + 1) = (-1) ^ k * (
      2 * (2 ^ (k + 3) * u (k + 3) - 2 * u (k + 3) - u 1 * u (k + 2))
      - 4 * (2 ^ (k + 4) * u (k + 4) - 2 * u (k + 4) - u 1 * u (k + 3) - u 2 * u (k + 2))
      + 4 * (2 ^ (k + 5) * u (k + 5) - 2 * u (k + 5) - u 1 * u (k + 4) - u 2 * u (k + 3) - u 3 * u (k + 2))
      + (- (u 1 * u (k + 2)) + 2 * (u 1 * u (k + 3)) - 2 * (u 1 * u (k + 4)))
      - 3 * (u 4 * u (k + 1))
      + (2 * (u 1 * u (k + 2)) - 4 * (u 2 * u (k + 2)) + 3 * (u 3 * u (k + 2)))
      - u 1 * u (k + 3)
      + (- (u 1 * u (k + 2)) + 2 * (u 2 * u (k + 2)) - 2 * (u 3 * u (k + 2)))
      + (u 1 * u (k + 3) - 2 * (u 2 * u (k + 3)))
      - u 1 * u (k + 4)) := by
  have h1 := leg_sum (k + 1)
  have h2 := leg_sum k
  have h3 := SS_succ k
  rw [sig2, sig3, sig4] at h3
  have hX : (X : ℚ[X]) = u 1 := u_one.symm
  have h11 : u 1 * u 1 = 2 * u 2 := by rw [u_one, XX]
  have h12 : u 1 * u 2 = 3 * u 3 := by rw [u_one, Xu]; norm_num
  unfold W WS
  rw [WP_split, WP_split, A3, B3, B2, A2, A_one, B_one, B_succ (k + 2 + 1), B_succ (k + 2),
    B_succ (k + 1), B_succ k, A_succ (k + 2 + 1), A_succ (k + 2), A_succ (k + 1), hX]
  rw [d] at h3
  simp only [show k + 1 + 1 = k + 2 by ring, show k + 1 + 2 = k + 3 by ring,
    show k + 3 + 1 = k + 4 by ring] at h1 h2 h3 ⊢
  linear_combination h1 - h2 + h3 - (-1) ^ k * u (k + 2) * h11 + (-1) ^ k * u (k + 2) * h12
    - 3 * u 4 * A_succ k

lemma W_one : W 1 = 0 := by
  have hB1 : B (1 + 1) = u 2 := B2
  have hB2 : B (1 + 2) = u 2 - u 3 := B3
  have hA1 : A (1 + 1) = X - u 2 := A2
  have hA2 : A (1 + 2) = u 1 - u 2 + u 3 := A3
  rw [W, WS, WP_split]
  simp only [sum_range_one, Nat.sub_self, zero_add, hB1, hB2, hA1, hA2, A_one, B_one, A_zero, B_zero, u_one]
  linear_combination (- u 2) * XX

lemma J_C (c : ℚ) (p : ℚ[X]) : J (C c * p) = c * J p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma J_sign (k : ℕ) (p : ℚ[X]) : J ((-1) ^ k * p) = (-1) ^ k * J p := by
  rcases Nat.even_or_odd k with h | h <;> simp [h.neg_one_pow]

/-- The change of the expected number when the long leg gets one more vertex; `n` vertices in all. -/
noncomputable def δ (n : ℕ) : ℚ :=
  (-1) ^ n * (2 * ((n : ℚ) ^ 2 - 5 * n + 8) * 2 ^ n - (n ^ 4 + 2 * n ^ 3 - 5 * n ^ 2 - 22 * n + 56)) / (8 * n.factorial)

lemma J_W_succ (k : ℕ) : J (W (k + 2)) = J (W (k + 1)) + δ (k + 6) := by
  have h := congrArg J (W_succ k)
  rw [map_sub, J_sign] at h
  have four : (4 : ℚ[X]) = C 4 := rfl
  simp only [two_eq, three_eq, four, ← C_pow, map_add, map_sub, map_neg, J_C, J_uu, J_u] at h
  rw [eq_add_of_sub_eq h, add_comm]
  congr 1
  unfold δ
  have h0 : (k.factorial : ℚ) ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.factorial_zero, show k + 6 = (((((k + 1) + 1) + 1) + 1) + 1) + 1 by ring,
    show k + 5 = (((k + 1) + 1) + 1) + 1 + 1 by ring, show k + 4 = ((k + 1) + 1) + 1 + 1 by ring,
    show k + 3 = ((k + 1) + 1) + 1 by ring, show k + 2 = (k + 1) + 1 by ring,
    show (4 : ℕ) = 3 + 1 by rfl, show (3 : ℕ) = 2 + 1 by rfl, show (2 : ℕ) = 1 + 1 by rfl]
  push_cast
  field_simp
  ring

/-! ## The sign -/

/-- `θ m`: expected number of third colours, spider with legs 1, 2, `m` minus path. -/
noncomputable def θ (m : ℕ) : ℚ := J (W m)

lemma θ_one : θ 1 = 0 := by rw [θ, W_one, map_zero]

lemma θ_succ (k : ℕ) : θ (k + 2) = θ (k + 1) + δ (k + 6) := J_W_succ k

lemma θ_two : θ 2 = 1 / 18 := by
  rw [θ_succ 0, θ_one, δ]; norm_num [Nat.factorial]
lemma θ_four : θ 4 = 163 / 8064 := by
  rw [θ_succ 2, θ_succ 1, θ_two, δ, δ]; norm_num [Nat.factorial]
lemma θ_five : θ 5 = 293 / 40320 := by
  rw [θ_succ 3, θ_four, δ]; norm_num [Nat.factorial]
lemma θ_six : θ 6 = 13267 / 1209600 := by
  rw [θ_succ 4, θ_five, δ]; norm_num [Nat.factorial]

lemma fact_bound (k : ℕ) : (k + 11) ^ 2 * 4 ^ (k + 11) ≤ 16 * (k + 11).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 11 = (k + 11) + 1 by ring, Nat.factorial_succ, pow_succ 4]
    have h1 : 4 * (k + 11 + 1) ^ 2 ≤ (k + 11 + 1) * (k + 11) ^ 2 := by nlinarith
    calc (k + 11 + 1) ^ 2 * (4 ^ (k + 11) * 4) = (4 * (k + 11 + 1) ^ 2) * 4 ^ (k + 11) := by ring
      _ ≤ ((k + 11 + 1) * (k + 11) ^ 2) * 4 ^ (k + 11) := Nat.mul_le_mul_right _ h1
      _ = (k + 11 + 1) * ((k + 11) ^ 2 * 4 ^ (k + 11)) := by ring
      _ ≤ (k + 11 + 1) * (16 * (k + 11).factorial) := Nat.mul_le_mul_left _ ih
      _ = 16 * ((k + 11 + 1) * (k + 11).factorial) := by ring

lemma sq_le_two_pow (k : ℕ) : (k + 11) ^ 2 ≤ 2 ^ (k + 11) := by
  induction k with
  | zero => decide
  | succ k ih => 
    have h : (k + 1 + 11) ^ 2 ≤ (k + 11) ^ 2 * 2 := by
      rw [show (k + 11) ^ 2 * 2 = (k + 1 + 11) ^ 2 + (k ^ 2 + 20 * k + 98) by ring]
      exact Nat.le_add_right _ _
    rw [show 2 ^ (k + 1 + 11) = 2 ^ (k + 11) * 2 by ring]
    exact h.trans (Nat.mul_le_mul_right 2 ih)

lemma δ_bound (k : ℕ) : |δ (k + 11)| ≤ 4 / 2 ^ (k + 11) := by
  have h1 : (((k + 11 : ℕ) : ℚ)) ^ 2 * 4 ^ (k + 11) ≤ 16 * (k + 11).factorial := by
    exact_mod_cast fact_bound k
  have h2 : (((k + 11 : ℕ) : ℚ)) ^ 2 ≤ 2 ^ (k + 11) := by exact_mod_cast sq_le_two_pow k
  have h3 : (11 : ℚ) ≤ ((k + 11 : ℕ) : ℚ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
  have h4 : (4 : ℚ) ^ (k + 11) = 2 ^ (k + 11) * 2 ^ (k + 11) := by rw [← mul_pow]; norm_num
  unfold δ
  generalize ((k + 11 : ℕ) : ℚ) = n at *
  have hp : (0 : ℚ) < 2 ^ (k + 11) := by positivity
  generalize (2 : ℚ) ^ (k + 11) = p at *
  have hf : (0 : ℚ) < (k + 11).factorial := by positivity
  generalize ((k + 11).factorial : ℚ) = f at *
  have hn2 : 0 ≤ n ^ 2 := by positivity
  have a1 : 0 ≤ 2 * (n ^ 2 - 5 * n + 8) * p := by
    have : 0 ≤ n ^ 2 - 5 * n + 8 := by nlinarith
    positivity
  have a2 : 2 * (n ^ 2 - 5 * n + 8) * p ≤ 2 * n ^ 2 * p := by
    have : n ^ 2 - 5 * n + 8 ≤ n ^ 2 := by linarith
    nlinarith
  have n3 : 11 * n ^ 2 ≤ n ^ 3 := by nlinarith
  have n4 : 11 * n ^ 3 ≤ n ^ 4 := by nlinarith [mul_nonneg hn2 (by linarith : (0 : ℚ) ≤ n)]
  have a3 : 0 ≤ n ^ 4 + 2 * n ^ 3 - 5 * n ^ 2 - 22 * n + 56 := by nlinarith
  have a4 : n ^ 4 + 2 * n ^ 3 - 5 * n ^ 2 - 22 * n + 56 ≤ 2 * n ^ 2 * p := by
    have : n ^ 2 * n ^ 2 ≤ n ^ 2 * p := mul_le_mul_of_nonneg_left h2 hn2
    nlinarith
  have a5 : |2 * (n ^ 2 - 5 * n + 8) * p - (n ^ 4 + 2 * n ^ 3 - 5 * n ^ 2 - 22 * n + 56)| ≤ 2 * n ^ 2 * p := by
    rw [abs_le]; constructor <;> linarith
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity : 0 < 8 * f)]
  rw [div_le_div_iff₀ (by positivity) hp]
  calc _ ≤ 2 * n ^ 2 * p * p := mul_le_mul_of_nonneg_right a5 hp.le
    _ = 2 * (n ^ 2 * (p * p)) := by ring
    _ ≤ 2 * (16 * f) := by rw [← h4]; linarith
    _ = 4 * (8 * f) := by ring

lemma θ_tail (k : ℕ) : 4 / 2 ^ (k + 10) ≤ θ (k + 6) := by
  induction k with
  | zero => rw [θ_six]; norm_num
  | succ k ih =>
    rw [show k + 1 + 6 = (k + 5) + 2 by ring, θ_succ]
    have h := (abs_le.1 (δ_bound k)).1
    have e : (4 : ℚ) / 2 ^ (k + 10) = 2 * (4 / 2 ^ (k + 11)) := by rw [pow_succ 2 (k + 10)]; field_simp
    rw [show k + 1 + 10 = k + 11 by ring]
    rw [show k + 5 + 6 = k + 11 by ring, show k + 5 + 1 = k + 6 by ring]
    linarith

/-- The spider with legs 1, 2, `m` has more third colours than the path, except for `m = 3`. -/
theorem θ_pos {m : ℕ} (h2 : 2 ≤ m) (h3 : m ≠ 3) : 0 < θ m := by
  rcases lt_or_ge m 6 with h | h
  · interval_cases m
    · rw [θ_two]; norm_num
    · omega
    · rw [θ_four]; norm_num
    · rw [θ_five]; norm_num
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact lt_of_lt_of_le (by positivity) (θ_tail k)

/-! ## Back to orders of `range n` -/

/-- Number of vertices with a colour `≥ 3`, summed over all orders of 0, ..., n - 1. -/
noncomputable def N3 (G : ℕ → ℕ → Prop) [DecidableRel G] (n : ℕ) : ℚ :=
  T (range n) fun l => ∑ v ∈ range n, ind (col G l v = 3)

lemma N3_eq (G : ℕ → ℕ → Prop) [DecidableRel G] (n : ℕ) :
    N3 G n / n.factorial = J (∑ v ∈ range n, derivative (P3 G n v)) := by
  have h : ∀ v, J (derivative (P3 G n v)) = T (range n) (fun l => ind (col G l v = 3)) / n.factorial := by
    intro v
    rw [J_deriv, P3, F_eval_one, eval_zero_ind three_ne_zero, card_range, sub_zero]
  rw [map_sum, Finset.sum_congr rfl fun v _ => h v, ← Finset.sum_div, N3]
  congr 1
  unfold T; rw [sum_comm]

lemma N3_path (m : ℕ) : N3 pG (4 + m) / (4 + m).factorial = J (WP m) := by
  rw [N3_eq, WP, add_comm 4 m]
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [path_P3 (mem_range.1 hv)]
  rfl

lemma N3_spider {m : ℕ} (hm : m ≠ 0) : N3 sG (4 + m) / (4 + m).factorial = J (WS m) := by
  rw [N3_eq, sum_range_add]
  have h4 : ∑ v ∈ range 4, derivative (P3 sG (4 + m) v) =
      derivative (P3 sG (4 + m) 0) + derivative (P3 sG (4 + m) 1) + derivative (P3 sG (4 + m) 2)
        + derivative (P3 sG (4 + m) 3) := by
    simp [sum_range_succ]
  rw [h4, leaf0_P3, leaf1_P3, middle_P3 hm, centre_P3, Finset.sum_congr rfl fun j hj => leg_P3 (mem_range.1 hj)]
  refine congrArg J ?_
  rw [WS]; ring

theorem N3_lt {m : ℕ} (h2 : 2 ≤ m) (h3 : m ≠ 3) : N3 pG (4 + m) < N3 sG (4 + m) := by
  have h := θ_pos h2 h3
  rw [θ, W, map_sub, ← N3_spider (by omega), ← N3_path, ← sub_div] at h
  have hf : (0 : ℚ) < (4 + m).factorial := by positivity
  have := (div_pos_iff_of_pos_right hf).1 h
  linarith

/-! ## Seven vertices: the spider with the legs 2, 2, 2 -/

/-- Centre 3, legs 2 - 1, 4 - 5 and 0 - 6. -/
def tG (i j : ℕ) : Prop :=
  (i = j + 1 ∧ 1 ≤ j ∧ j ≤ 4) ∨ (j = i + 1 ∧ 1 ≤ i ∧ i ≤ 4) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
    ∨ (i = 0 ∧ j = 6) ∨ (i = 6 ∧ j = 0)
instance : DecidableRel tG := fun i j => by unfold tG; infer_instance

/-- `splt` for `tG` -/
macro "splt'" : tactic => `(tactic| (constructor <;> (try simp only [Finset.disjoint_left, Finset.ext_iff]) <;>
  simp only [mem_erase, mem_union, mem_range, mem_Ico, mem_insert, mem_singleton, notMem_empty, tG, or_false, false_or,
    or_true, true_or, and_true, true_and, iff_false,
    IsEmpty.forall_iff, implies_true, not_false_eq_true] <;>
  (intros; first | omega | tauto)))

lemma t_leaf (v : ℕ) : Arm tG {v} v X 0 := by
  have hs : Split tG {v} v ∅ 0 ∅ 0 ∅ 0 := by splt'
  exact hs.arm (arm_empty _ 0) (arm_empty _ 0) (arm_empty _ 0) (by simp) (by simp) (by simp) (by simp)

lemma t_two {S : Finset ℕ} {v w : ℕ} (hs : Split tG S v {w} w ∅ 0 ∅ 0) : Arm tG S v (A 2) (B 2) := by
  refine hs.arm (t_leaf w) (arm_empty _ 0) (arm_empty _ 0) (A_eval_zero _) (B_eval_zero _) ?_ ?_
  · rw [A_deriv, A_one]; ring
  · rw [B_deriv, A_one]; ring

lemma t12 : Arm tG {1, 2} 2 (A 2) (B 2) := t_two (w := 1) (by splt')
lemma t45 : Arm tG {4, 5} 4 (A 2) (B 2) := t_two (w := 5) (by splt')
lemma t06 : Arm tG {0, 6} 0 (A 2) (B 2) := t_two (w := 6) (by splt')

lemma Xpow (k : ℕ) : (X : ℚ[X]) ^ k = (k.factorial : ℚ[X]) * u k := by
  have h : (k.factorial : ℚ) ≠ 0 := by positivity
  have e : ((k.factorial : ℕ) : ℚ[X]) = C (k.factorial : ℚ) := by simp
  rw [u, e, ← mul_assoc, ← C_mul, mul_one_div_cancel h]; simp

/-- `∫ (1 - B 2)² - (1 - X)²` -/
noncomputable def M : ℚ[X] := 2 * u 2 - 4 * u 3 + 6 * u 5

lemma M_deriv : derivative M = (1 - B 2) * (1 - B 2) - (1 - X) * (1 - X) := by
  have h2 := XX
  have h4 : u 2 * u 2 = 6 * u 4 := by
    have a := Xpow 4
    have b := Xpow 2
    have c : (4 : ℚ[X]) * (u 2 * u 2) = 4 * (6 * u 4) := by
      norm_num [Nat.factorial] at a b
      linear_combination a - (X ^ 2 + 2 * u 2) * b
    exact mul_left_cancel₀ (by norm_num) c
  have six : (6 : ℚ[X]) = C 6 := rfl
  have four : (4 : ℚ[X]) = C 4 := rfl
  rw [M, B2, two_eq, six, four]
  simp only [derivative_add, derivative_sub, derivative_C_mul, u_deriv' 2 two_ne_zero, u_deriv' 3 three_ne_zero, u_deriv' 5 (by norm_num)]
  rw [← two_eq, ← six, ← four]
  norm_num [u_one]
  linear_combination h2 - h4

lemma t_big {S S₁ S₂ : Finset ℕ} {r₁ r₂ : ℕ} (hs : Split tG S 3 S₁ r₁ S₂ r₂ ∅ 0) (h1 : Arm tG S₁ r₁ (A 2) (B 2))
    (h2 : Arm tG S₂ r₂ (A 2) (B 2)) : F S (fun l => ind (col tG l 3 = 2)) = M := by
  refine poly_ext ?_ ?_
  · rw [(hs.step h1 h2 (arm_empty _ 0)).2.1, M_deriv, B2, A2]; ring
  · rw [eval_zero_ind two_ne_zero]; simp [M, u]

lemma t_middle {S S' : Finset ℕ} {v w : ℕ} (hs : Split tG S v {w} w S' 3 ∅ 0)
    (h : F S' (fun l => ind (col tG l 3 = 2)) = M) :
    derivative (F S fun l => ind (col tG l v = 3)) = u 1 * M := by
  rw [(hs.step (t_leaf w) ⟨rfl, h⟩ (arm_empty _ 0)).2.2, u_one]; ring

lemma t_end {S S' : Finset ℕ} {v w : ℕ} (hs : Split tG S v S' w ∅ 0 ∅ 0) :
    derivative (F S fun l => ind (col tG l v = 3)) = 0 := by
  rw [(hs.step ⟨rfl, rfl⟩ (arm_empty _ 0) (arm_empty _ 0)).2.2]; ring

lemma t0 : derivative (P3 tG 7 0) = u 1 * M :=
  t_middle (w := 6) (S' := {1, 2} ∪ {3, 4, 5}) (by splt') (t_big (S₁ := {1, 2}) (S₂ := {4, 5}) (by splt') t12 t45)
lemma t2 : derivative (P3 tG 7 2) = u 1 * M :=
  t_middle (w := 1) (S' := {0, 6} ∪ {3, 4, 5}) (by splt') (t_big (S₁ := {0, 6}) (S₂ := {4, 5}) (by splt') t06 t45)
lemma t4 : derivative (P3 tG 7 4) = u 1 * M :=
  t_middle (w := 5) (S' := {0, 6} ∪ {1, 2, 3}) (by splt') (t_big (S₁ := {0, 6}) (S₂ := {1, 2}) (by splt') t06 t12)
lemma t1 : derivative (P3 tG 7 1) = 0 := t_end (S' := {0, 2, 3, 4, 5, 6}) (w := 2) (by splt')
lemma t5 : derivative (P3 tG 7 5) = 0 := t_end (S' := {0, 1, 2, 3, 4, 6}) (w := 4) (by splt')
lemma t6 : derivative (P3 tG 7 6) = 0 := t_end (S' := {0, 1, 2, 3, 4, 5}) (w := 0) (by splt')

lemma t3 : derivative (P3 tG 7 3) = 3 * X ^ 3 - 3 * X ^ 4 + C (3 / 4) * X ^ 5 := by
  have hs : Split tG (range 7) 3 {1, 2} 2 {4, 5} 4 {0, 6} 0 := by splt'
  rw [P3, (hs.step t12 t45 t06).2.2, B2, A2]
  have h2 : u 2 = C (1 / 2) * X ^ 2 := by simp [u]
  have e1 : (C (1 / 2) : ℚ[X]) = 2 * C (1 / 4) := by rw [two_eq, ← C_mul]; norm_num
  have e2 : (C (3 / 4) : ℚ[X]) = 3 * C (1 / 4) := by rw [three_eq, ← C_mul]; norm_num
  have e3 : 4 * (C (1 / 4) : ℚ[X]) = 1 := by
    rw [show (4 : ℚ[X]) = C 4 from rfl, ← C_mul]; norm_num
  rw [h2, e1, e2]
  generalize (C (1 / 4) : ℚ[X]) = c at e3
  linear_combination (3 * X ^ 3 - 6 * c * X ^ 4 - 3 * X ^ 4 + 3 * c * X ^ 5) * e3

lemma t_value : N3 tG 7 / (7 : ℕ).factorial = 181 / 280 := by
  rw [N3_eq]
  simp only [sum_range_succ, sum_range_zero, t0, t1, t2, t3, t4, t5, t6]
  have four : (4 : ℚ[X]) = C 4 := rfl
  have six : (6 : ℚ[X]) = C 6 := rfl
  have m1 : ∀ k : ℕ, J (X ^ k) = 1 / ((k : ℚ) + 1) := fun k => by simpa using J_monomial k 1
  simp only [M, mul_add, mul_sub, mul_left_comm (u 1), two_eq, three_eq, four, six, map_add, map_sub, map_zero, J_C, J_uu, m1]
  norm_num [Nat.factorial]

lemma path7_value : N3 pG 7 / (7 : ℕ).factorial = 37 / 60 := by
  have h := N3_path 3
  rw [show 4 + 3 = 7 by rfl] at h
  rw [h, WP]
  have a4 : A 4 = u 1 - u 2 + u 3 - u 4 := by rw [A4, u_one]
  have a5 : A 5 = u 1 - u 2 + u 3 - u 4 + u 5 := by rw [A_succ, a4]; ring
  have b5 : B 5 = u 2 - u 3 + u 4 - u 5 := by rw [B_succ, a5, u_one]; ring
  have a2 : A 2 = u 1 - u 2 := by rw [A2, u_one]
  have a1 : A 1 = u 1 := by rw [A_one, u_one]
  simp only [sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, A_zero, B_zero, B_one, a1, a2, B2, A3, B3, a4, B4, a5, b5]
  simp only [mul_add, mul_sub, add_mul, sub_mul, map_add, map_sub, map_zero, J_uu, mul_zero, zero_mul]
  norm_num [Nat.factorial]

/-! ## The statement: greedy colouring of a graph on `Fin n` -/

/-- Greedy colouring. `σ v` is the arrival time of the vertex `v`. Every vertex gets the smallest of the
colours 1, 2, 3, ... that none of its earlier neighbours has. -/
noncomputable def greedy {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) (v : Fin n) : ℕ :=
  sInf {c | 1 ≤ c ∧ ∀ u, σ u < σ v → G.Adj u v → greedy G σ u ≠ c}
termination_by (σ v).val

/-- The number of vertices with colour 1 or 2, summed over all `n!` orders. -/
noncomputable def total {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), #{v : Fin n | greedy G σ v = 1 ∨ greedy G σ v = 2}

section
variable {n : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n))

lemma greedy_mem (v : Fin n) :
    1 ≤ greedy G σ v ∧ ∀ u, σ u < σ v → G.Adj u v → greedy G σ u ≠ greedy G σ v := by
  have hne : {c | 1 ≤ c ∧ ∀ u, σ u < σ v → G.Adj u v → greedy G σ u ≠ c}.Nonempty := by
    refine ⟨1 + ∑ u, greedy G σ u, by omega, fun u _ _ => ?_⟩
    have : greedy G σ u ≤ ∑ u, greedy G σ u :=
      Finset.single_le_sum (f := fun u => greedy G σ u) (fun _ _ => Nat.zero_le _) (mem_univ u)
    omega
  have := Nat.sInf_mem hne
  rw [← greedy] at this
  exact this

lemma greedy_min (v : Fin n) {c : ℕ} (hc : 1 ≤ c) (h : c < greedy G σ v) :
    ∃ u, σ u < σ v ∧ G.Adj u v ∧ greedy G σ u = c := by
  rw [greedy] at h
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, not_and, not_forall, not_not] at this
  obtain ⟨u, h1, h2, h3⟩ := this hc
  exact ⟨u, h1, h2, h3⟩

variable (G' : ℕ → ℕ → Prop) [DecidableRel G'] (hG : ∀ u v : Fin n, G.Adj u v ↔ G' u v)
include hG

lemma col_eq_greedy (L : List (Fin n)) (hp : L.Pairwise fun a b => σ b < σ a)
    (hc : ∀ a ∈ L, ∀ b, σ b < σ a → b ∈ L) :
    ∀ v ∈ L, col G' (L.map Fin.val) v = min 3 (greedy G σ v) := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.pairwise_cons] at hp
    have hc' : ∀ a ∈ L, ∀ b, σ b < σ a → b ∈ L := by
      intro a ha b hb
      rcases List.mem_cons.1 (hc a (List.mem_cons_of_mem _ ha) b hb) with rfl | h
      · exact absurd (hp.1 a ha) (not_lt.2 hb.le)
      · exact h
    have ih' := ih hp.2 hc'
    intro v hv
    rw [List.map_cons]
    by_cases hvw : v = w
    · subst hvw
      rw [col_cons_self]
      have key : ∀ c, (∃ x ∈ L.map Fin.val, G' x v ∧ col G' (L.map Fin.val) x = c) ↔
          ∃ x, σ x < σ v ∧ G.Adj x v ∧ min 3 (greedy G σ x) = c := by
        intro c
        constructor
        · rintro ⟨x, hx, h1, h2⟩
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact ⟨y, hp.1 y hy, (hG y v).2 h1, by rw [← ih' y hy, h2]⟩
        · rintro ⟨y, h0, h1, h2⟩
          have hy : y ∈ L := by
            rcases List.mem_cons.1 (hc v List.mem_cons_self y h0) with rfl | h
            · exact absurd h0 (lt_irrefl _)
            · exact h
          exact ⟨y, List.mem_map_of_mem hy, (hG y v).1 h1, by rw [ih' y hy, h2]⟩
      obtain ⟨g1, g2⟩ := greedy_mem G σ v
      unfold newCol
      classical
      simp only [key]
      split_ifs with k1 k2
      · obtain ⟨x, a1, a2, a3⟩ := k1
        obtain ⟨y, b1, b2, b3⟩ := k2
        have h1 := g2 x a1 a2
        have h2 := g2 y b1 b2
        omega
      · obtain ⟨x, a1, a2, a3⟩ := k1
        have h1 := g2 x a1 a2
        have h2 : ¬ 2 < greedy G σ v := fun h => by
          obtain ⟨y, b1, b2, b3⟩ := greedy_min G σ v (by norm_num) h
          exact k2 ⟨y, b1, b2, by rw [b3]; rfl⟩
        omega
      · have h2 : ¬ 1 < greedy G σ v := fun h => by
          obtain ⟨y, b1, b2, b3⟩ := greedy_min G σ v le_rfl h
          exact k1 ⟨y, b1, b2, by rw [b3]; rfl⟩
        omega
    · have hvL : v ∈ L := by simpa [hvw] using hv
      rw [col_cons_ne G' _ (fun h => hvw (Fin.ext h)), ih' v hvL]
omit hG

/-- The vertices in the order given by `σ`, last arrival first. -/
def lst (σ : Equiv.Perm (Fin n)) : List (Fin n) := (List.ofFn σ.symm).reverse

lemma mem_lst (v : Fin n) : v ∈ lst σ := by
  rw [lst, List.mem_reverse, List.mem_ofFn]; exact ⟨σ v, by simp⟩

lemma lst_pairwise : (lst σ).Pairwise fun a b => σ b < σ a := by
  rw [lst, List.pairwise_reverse, List.pairwise_ofFn]
  intro i j h; simpa using h

lemma lst_mem_orders : (lst σ).map Fin.val ∈ orders (range n) := by
  rw [mem_orders]
  constructor
  · refine List.Nodup.map Fin.val_injective ?_
    rw [lst, List.nodup_reverse, List.nodup_ofFn]; exact σ.symm.injective
  · ext a
    simp only [List.mem_toFinset, List.mem_map, mem_range]
    exact ⟨fun ⟨v, _, h⟩ => h ▸ v.2, fun h => ⟨⟨a, h⟩, mem_lst σ _, rfl⟩⟩

lemma lst_injective : Function.Injective fun σ : Equiv.Perm (Fin n) => (lst σ).map Fin.val := by
  intro σ τ h
  have h1 := List.map_injective_iff.2 Fin.val_injective h
  rw [lst, lst, List.reverse_inj, List.ofFn_inj] at h1
  exact Equiv.symm_bijective.injective (DFunLike.coe_injective h1)

lemma card_orders (S : Finset ℕ) : #(orders S) = S.card.factorial := by
  have h := F_eval_one S fun _ => 1
  rw [F_one, eval_one, T, sum_const, nsmul_eq_mul, mul_one, eq_div_iff (by positivity), one_mul] at h
  exact_mod_cast h.symm

lemma T_range (f : List ℕ → ℚ) : T (range n) f = ∑ σ : Equiv.Perm (Fin n), f ((lst σ).map Fin.val) := by
  have h : orders (range n) = univ.image fun σ : Equiv.Perm (Fin n) => (lst σ).map Fin.val := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro l hl
      obtain ⟨σ, _, rfl⟩ := mem_image.1 hl
      exact lst_mem_orders σ
    · rw [card_orders, card_image_of_injective _ lst_injective, card_univ, Fintype.card_perm]; simp
  rw [T, h, sum_image fun _ _ _ _ h => lst_injective h]

include hG in
lemma total_eq : (total G : ℚ) = n * n.factorial - N3 G' n := by
  rw [N3, T_range, total, Nat.cast_sum]
  have h : ∀ σ : Equiv.Perm (Fin n), ((#{v : Fin n | greedy G σ v = 1 ∨ greedy G σ v = 2} : ℕ) : ℚ) =
      n - ∑ v ∈ range n, ind (col G' ((lst σ).map Fin.val) v = 3) := by
    intro σ
    rw [← Fin.sum_univ_eq_sum_range fun v => ind (col G' ((lst σ).map Fin.val) v = 3)]
    rw [Finset.card_filter, Nat.cast_sum, eq_sub_iff_add_eq, ← sum_add_distrib]
    have : ∀ v : Fin n, (((if greedy G σ v = 1 ∨ greedy G σ v = 2 then 1 else 0 : ℕ) : ℚ)) +
        ind (col G' ((lst σ).map Fin.val) v = 3) = 1 := by
      intro v
      rw [col_eq_greedy G σ G' hG (lst σ) (lst_pairwise σ) (fun _ _ b _ => mem_lst σ b) v (mem_lst σ v)]
      have := (greedy_mem G σ v).1
      by_cases h : greedy G σ v = 1 ∨ greedy G σ v = 2
      · rw [if_pos h, ind, if_neg (by omega)]; norm_num
      · rw [if_neg h, ind, if_pos (by omega)]; norm_num
    rw [Finset.sum_congr rfl fun v _ => this v]; simp
  rw [Finset.sum_congr rfl fun σ _ => h σ, sum_sub_distrib]
  simp [Fintype.card_perm]; ring

end

/-! ## The trees -/

/-- A graph in which every vertex except `r` has a parent, and all edges lead to parents, is a tree. -/
lemma isTree_of_parent {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (p : Fin n → Fin n) (ρ : Fin n → ℕ)
    (h1 : ∀ v, v ≠ r → G.Adj v (p v) ∧ ρ (p v) < ρ v)
    (h2 : ∀ a b, G.Adj a b → (a ≠ r ∧ b = p a) ∨ (b ≠ r ∧ a = p b)) : G.IsTree := by
  classical
  have hr : ∀ k v, ρ v = k → G.Reachable v r := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro v hv
      by_cases h : v = r
      · rw [h]
      · obtain ⟨a, b⟩ := h1 v h
        exact a.reachable.trans (ih _ (hv ▸ b) _ rfl)
  have hconn : G.Connected := by
    have : Nonempty (Fin n) := ⟨r⟩
    exact SimpleGraph.Connected.mk fun a b => (hr _ a rfl).trans (hr _ b rfl).symm
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, le_antisymm ?_ hconn.card_vert_le_card_edgeSet_add_one⟩
  have hsub : G.edgeFinset ⊆ (univ.erase r).image fun v => s(v, p v) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro he
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases h2 a b he with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact mem_image.2 ⟨a, by simp [h], rfl⟩
      · exact mem_image.2 ⟨b, by simp [h], Sym2.eq_swap⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin] at hc
  have hn : 0 < n := Fin.pos r
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- The spider with the legs 1, 2, `n - 4`: centre 3, legs 0; 2 - 1; 4 - 5 - ... -/
def spider (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := sG a b
  symm := ⟨fun a b h => by unfold sG at *; omega⟩
  loopless := ⟨fun a h => by unfold sG at h; omega⟩

/-- The spider with the legs 2, 2, 2: centre 3, legs 2 - 1, 4 - 5, 0 - 6. -/
def spider222 : SimpleGraph (Fin 7) where
  Adj a b := tG a b
  symm := ⟨fun a b h => by unfold tG at *; omega⟩
  loopless := ⟨fun a h => by unfold tG at h; omega⟩

lemma spider_isTree {n : ℕ} (hn : 4 ≤ n) : (spider n).IsTree := by
  refine isTree_of_parent _ ⟨3, by omega⟩
    (fun v => ⟨if v.1 = 0 then 3 else if v.1 < 3 then v.1 + 1 else v.1 - 1, by split_ifs <;> omega⟩)
    (fun v => if v.1 = 0 then 1 else if v.1 ≤ 3 then 3 - v.1 else v.1 - 3) ?_ ?_
  · intro v hv
    have hv' : v.1 ≠ 3 := fun h => hv (Fin.ext h)
    refine ⟨?_, ?_⟩
    · have h : ∀ x : ℕ, x ≠ 3 → sG x (if x = 0 then 3 else if x < 3 then x + 1 else x - 1) := by
        intro x hx; unfold sG; split_ifs <;> omega
      exact h v.1 hv'
    · have h : ∀ x y : ℕ, x ≠ 3 → y = (if x = 0 then 3 else if x < 3 then x + 1 else x - 1) →
          (if y = 0 then 1 else if y ≤ 3 then 3 - y else y - 3) < if x = 0 then 1 else if x ≤ 3 then 3 - x else x - 3 := by
        intro x y hx hy
        split_ifs at hy <;> subst hy <;> split_ifs <;> first | omega | contradiction
      exact h v.1 _ hv' rfl
  · intro a b h
    have h' : sG a b := h
    unfold sG at h'
    rw [ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    dsimp only
    split_ifs <;> omega

lemma spider222_isTree : spider222.IsTree := by
  refine isTree_of_parent _ 3 ![3, 2, 3, 3, 3, 4, 0] ![1, 2, 1, 0, 1, 2, 2] ?_ ?_
  · unfold spider222; decide
  · unfold spider222; decide

lemma total_path (n : ℕ) :
    (total (SimpleGraph.pathGraph n) : ℚ) = n * n.factorial - N3 pG n :=
  total_eq _ pG fun a b => by rw [SimpleGraph.pathGraph_adj]; unfold pG; omega

lemma total_spider (n : ℕ) : (total (spider n) : ℚ) = n * n.factorial - N3 sG n :=
  total_eq _ sG fun _ _ => Iff.rfl

lemma total_spider222 : (total spider222 : ℚ) = (7 : ℕ) * (7 : ℕ).factorial - N3 tG 7 :=
  total_eq _ tG fun _ _ => Iff.rfl

/-- `D n` is the difference of the expected numbers of vertices with colour 1 or 2, spider with the legs
1, 2, `n - 4` minus path. -/
noncomputable def D (n : ℕ) : ℚ :=
  ((total (spider n) : ℚ) - total (SimpleGraph.pathGraph n)) / n.factorial

lemma D_eq {m : ℕ} (hm : m ≠ 0) : D (4 + m) = - θ m := by
  rw [D, total_spider, total_path, θ, W, map_sub, ← N3_spider hm, ← N3_path]; ring

/-- For five vertices the two trees have the same number. -/
theorem D_five : D 5 = 0 := by rw [show 5 = 4 + 1 by rfl, D_eq one_ne_zero, θ_one, neg_zero]

/-- The exact difference: `D 5 = 0` and this step determine `D n` for all `n ≥ 5`. -/
theorem D_step (n : ℕ) (hn : 6 ≤ n) : D n - D (n - 1) =
    (-1) ^ n * (((n : ℚ) ^ 4 + 2 * n ^ 3 - 5 * n ^ 2 - 22 * n + 56) - 2 * (n ^ 2 - 5 * n + 8) * 2 ^ n)
      / (8 * n.factorial) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 6 = 4 + (k + 2) by ring, D_eq (by omega), show 4 + (k + 2) - 1 = 4 + (k + 1) by omega,
    D_eq (by omega), θ_succ, δ, show 4 + (k + 2) = k + 6 by ring]
  ring

/-- For `n = 6` and all `n ≥ 8` the spider with the legs 1, 2, `n - 4` has a smaller number than the path. -/
theorem total_spider_lt (n : ℕ) (hn : 6 ≤ n) (h7 : n ≠ 7) :
    total (spider n) < total (SimpleGraph.pathGraph n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
  have := N3_lt (m := m) (by omega) (by omega)
  have h : (total (spider (4 + m)) : ℚ) < total (SimpleGraph.pathGraph (4 + m)) := by
    rw [total_spider, total_path]; linarith
  exact_mod_cast h

/-- For `n = 7` the spider with the legs 2, 2, 2 has a smaller number than the path. The means are
32022 / 5040 = 1779 / 280 and 32172 / 5040 = 383 / 60. -/
theorem total_seven : total spider222 = 32022 ∧ total (SimpleGraph.pathGraph 7) = 32172 := by
  have h1 := t_value
  have h2 := path7_value
  rw [div_eq_iff (by positivity)] at h1 h2
  have h3 := total_spider222
  have h4 := total_path 7
  rw [h1] at h3
  rw [h2] at h4
  rw [show (7 : ℕ).factorial = 5040 by rfl] at h3 h4
  constructor
  · have h : (total spider222 : ℚ) = (32022 : ℕ) := by rw [h3]; norm_num
    exact_mod_cast h
  · have h : (total (SimpleGraph.pathGraph 7) : ℚ) = (32172 : ℕ) := by rw [h4]; norm_num
    exact_mod_cast h

/-- **Theorem.** For every `n ≥ 6` there is a tree with `n` vertices for which the number of vertices with
colour 1 or 2, summed over all orders, is smaller than for the path with `n` vertices. -/
theorem exists_tree_lt_path (n : ℕ) (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.IsTree ∧ total G < total (SimpleGraph.pathGraph n) := by
  by_cases h7 : n = 7
  · subst h7
    exact ⟨spider222, spider222_isTree, by rw [total_seven.1, total_seven.2]; norm_num⟩
  · exact ⟨spider n, spider_isTree (by omega), total_spider_lt n hn h7⟩

end GreedyTrees

#print axioms GreedyTrees.exists_tree_lt_path
#print axioms GreedyTrees.total_spider_lt
#print axioms GreedyTrees.total_seven
#print axioms GreedyTrees.D_five
#print axioms GreedyTrees.D_step
