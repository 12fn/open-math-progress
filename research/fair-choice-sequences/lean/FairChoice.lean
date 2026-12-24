import Mathlib

/-!
# Fair choice sequences: Conjectures 10 and 16 of Keith and Grindatti are false

W. J. Keith and S. Grindatti, *Fair choice sequences*, Involve 12 (2019), 13-30.

Luis and Rita share `N` items. A policy is a word in `L` and `R`. At each letter that player takes
the item with the highest own value among those that are left. Luis gives the items the values
`1, ..., N`. Rita's values are a permutation of these, and all permutations are equally likely.
-/

open Finset

namespace FairChoice

/-- Whose turn it is: `L` for Luis, `R` for Rita. -/
inductive Turn | L | R
  deriving DecidableEq

open Turn

/-! ## The game -/

section game
variable {ι : Type*} [DecidableEq ι]

/-- The item in `A` with the largest value `v`. -/
noncomputable def favourite (v : ι → ℕ) (A : Finset ι) (h : A.Nonempty) : ι :=
  (A.exists_max_image v h).choose

/-- The two totals. The choices are made by the values `a` (Luis) and `b` (Rita). An item `i`
counts `f i` for Luis and `g i` for Rita. In the game itself `f = a` and `g = b`; the proof needs
the general form. -/
noncomputable def play (a b f g : ι → ℕ) : List Turn → Finset ι → ℕ × ℕ
  | [], _ => (0, 0)
  | L :: w, A => if h : A.Nonempty then
      let i := favourite a A h
      let t := play a b f g w (A.erase i)
      (f i + t.1, t.2) else (0, 0)
  | R :: w, A => if h : A.Nonempty then
      let i := favourite b A h
      let t := play a b f g w (A.erase i)
      (t.1, g i + t.2) else (0, 0)

end game

/-- Luis's value of item `i` (the items are numbered from 0). -/
def luisValue {N : ℕ} (i : Fin N) : ℕ := i + 1

/-- Rita's value of item `i`, if Rita's ranking is `π`. -/
def ritaValue {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) : ℕ := π i + 1

/-- The two totals for the policy `w` and the ranking `π`. There are as many items as turns. -/
noncomputable def outcome (w : List Turn) (π : Equiv.Perm (Fin w.length)) : ℕ × ℕ :=
  play luisValue (ritaValue π) luisValue (ritaValue π) w univ

/-- Luis's expected total: the average over all rankings of Rita. -/
noncomputable def luis (w : List Turn) : ℚ :=
  (∑ π : Equiv.Perm (Fin w.length), ((outcome w π).1 : ℚ)) / (w.length.factorial : ℚ)

/-- Rita's expected total. -/
noncomputable def rita (w : List Turn) : ℚ :=
  (∑ π : Equiv.Perm (Fin w.length), ((outcome w π).2 : ℚ)) / (w.length.factorial : ℚ)

/-- Luis's advantage. -/
noncomputable def adv (w : List Turn) : ℚ := luis w - rita w

/-! ## The recursion (Lemma 4 of the paper, due to Kalinowski, Narodytska and Walsh) -/

section lemmas
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
lemma favourite_mem (v : ι → ℕ) (A : Finset ι) (h : A.Nonempty) : favourite v A h ∈ A :=
  (A.exists_max_image v h).choose_spec.1

omit [DecidableEq ι] in
lemma favourite_eq {v : ι → ℕ} (hv : v.Injective) {A : Finset ι} (h : A.Nonempty) {i : ι}
    (hi : i ∈ A) (hm : ∀ j ∈ A, v j ≤ v i) : favourite v A h = i :=
  hv (le_antisymm (hm _ (favourite_mem v A h)) ((A.exists_max_image v h).choose_spec.2 i hi))

/-- Items may be renamed, and only the order of the values matters for the choices. -/
lemma play_map (e : κ ↪ ι) {a b : ι → ℕ} {a' b' : κ → ℕ} (f g : ι → ℕ)
    (ha : a.Injective) (hb : b.Injective) (ha' : a'.Injective) (hb' : b'.Injective)
    (hoa : ∀ i j, a' i ≤ a' j → a (e i) ≤ a (e j)) (hob : ∀ i j, b' i ≤ b' j → b (e i) ≤ b (e j))
    (w : List Turn) (A : Finset κ) :
    play a b f g w (A.map e) = play a' b' (f ∘ e) (g ∘ e) w A := by
  induction w generalizing A with
  | nil => rfl
  | cons t w ih =>
    by_cases h : A.Nonempty
    · have h' : (A.map e).Nonempty := h.map
      have key : ∀ (v : ι → ℕ) (v' : κ → ℕ), v.Injective → v'.Injective →
          (∀ i j, v' i ≤ v' j → v (e i) ≤ v (e j)) →
          favourite v (A.map e) h' = e (favourite v' A h) := by
        intro v v' hv hv' ho
        apply favourite_eq hv
        · exact mem_map_of_mem e (favourite_mem v' A h)
        · intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_map.1 hj
          exact ho _ _ ((A.exists_max_image v' h).choose_spec.2 k hk)
      cases t <;> simp only [play, h, h', dite_true]
      · rw [key a a' ha ha' hoa, ← map_erase, ih]; rfl
      · rw [key b b' hb hb' hob, ← map_erase, ih]; rfl
    · have h' : ¬ (A.map e).Nonempty := by simpa using h
      cases t <;> simp only [play, h, h', dite_false]

/-- The choices do not depend on what the items count, so Rita's total is additive. -/
lemma play_sum {J : Type*} (s : Finset J) (a b f : ι → ℕ) (g : J → ι → ℕ) (w : List Turn)
    (A : Finset ι) :
    ∑ j ∈ s, (play a b f (g j) w A).2 = (play a b f (fun i => ∑ j ∈ s, g j i) w A).2 := by
  induction w generalizing A with
  | nil => simp [play]
  | cons t w ih =>
    by_cases h : A.Nonempty
    · cases t <;> simp only [play, h, dite_true]
      · exact ih _
      · rw [sum_add_distrib, ih]
    · cases t <;> simp [play, h]

lemma play_smul (c : ℕ) (a b f g : ι → ℕ) (w : List Turn) (A : Finset ι) :
    (play a b f (fun i => c * g i) w A).2 = c * (play a b f g w A).2 := by
  induction w generalizing A with
  | nil => simp [play]
  | cons t w ih =>
    by_cases h : A.Nonempty
    · cases t <;> simp only [play, h, dite_true]
      · exact ih _
      · rw [ih, mul_add]
    · cases t <;> simp [play, h]

/-- Luis's total does not depend on what the items count for Rita. -/
lemma play_fst (a b f g g' : ι → ℕ) (w : List Turn) (A : Finset ι) :
    (play a b f g w A).1 = (play a b f g' w A).1 := by
  induction w generalizing A with
  | nil => rfl
  | cons t w ih =>
    by_cases h : A.Nonempty
    · cases t <;> simp only [play, h, dite_true]
      · rw [ih]
      · exact ih _
    · cases t <;> simp [play, h]

end lemmas

/-- The other player. -/
def Turn.other : Turn → Turn
  | L => R
  | R => L

lemma play_swap {ι : Type*} [DecidableEq ι] (a b f g : ι → ℕ) (w : List Turn) (A : Finset ι) :
    play b a g f (w.map Turn.other) A = (play a b f g w A).swap := by
  induction w generalizing A with
  | nil => rfl
  | cons t w ih =>
    by_cases h : A.Nonempty
    · cases t <;> simp only [List.map, Turn.other, play, h, dite_true, ih] <;> rfl
    · cases t <;> simp [Turn.other, play, h]

/-- The ranking of `n + 1` items in which the last item has the value `j`, and the others are
ordered as in `π`. -/
def insertLast {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  finSuccEquivLast.trans ((Equiv.optionCongr p.2).trans (finSuccEquiv' p.1).symm)

lemma insertLast_last {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) :
    insertLast p (Fin.last n) = p.1 := by simp [insertLast]

lemma insertLast_castSucc {n : ℕ} (p : Fin (n + 1) × Equiv.Perm (Fin n)) (i : Fin n) :
    insertLast p i.castSucc = p.1.succAbove (p.2 i) := by simp [insertLast]

lemma insertLast_bijective (n : ℕ) : Function.Bijective (insertLast (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p q h
    have h1 : p.1 = q.1 := by rw [← insertLast_last p, ← insertLast_last q, h]
    refine Prod.ext h1 (Equiv.ext fun i => ?_)
    have h2 := congrArg (fun σ => σ i.castSucc) h
    simp only [insertLast_castSucc, h1] at h2
    exact Fin.succAbove_right_injective h2
  · simp [Fintype.card_perm, Nat.factorial_succ]

/-- The two totals of a policy with `n` turns, for `n` items. -/
noncomputable def out (n : ℕ) (w : List Turn) (π : Equiv.Perm (Fin n)) : ℕ × ℕ :=
  play luisValue (ritaValue π) luisValue (ritaValue π) w univ

lemma luisValue_injective {n : ℕ} : (luisValue (N := n)).Injective := by
  intro i j h; exact Fin.ext (by simpa [luisValue] using h)

lemma ritaValue_injective {n : ℕ} (π : Equiv.Perm (Fin n)) : (ritaValue π).Injective := by
  intro i j h; exact π.injective (Fin.ext (by simpa [ritaValue] using h))

/-- If Luis has the first turn, Luis takes the last item, and the game goes on with the others. -/
lemma out_cons (n : ℕ) (w : List Turn) (p : Fin (n + 1) × Equiv.Perm (Fin n)) :
    out (n + 1) (L :: w) (insertLast p) =
      (n + 1 + (out n w p.2).1,
        (play luisValue (ritaValue p.2) luisValue
          (fun i => (p.1.succAbove (p.2 i) : ℕ) + 1) w univ).2) := by
  have hne : (univ : Finset (Fin (n + 1))).Nonempty := univ_nonempty
  have hf : favourite luisValue univ hne = Fin.last n :=
    favourite_eq luisValue_injective hne (mem_univ _) fun j _ => by
      simp only [luisValue]; exact Nat.succ_le_succ (Fin.le_last j)
  have he : (univ : Finset (Fin (n + 1))).erase (Fin.last n) = univ.map Fin.castSuccEmb := by
    ext i; simp only [mem_erase, mem_univ, and_true, mem_map, true_and, Fin.coe_castSuccEmb]
    constructor
    · intro h; exact ⟨i.castPred h, by simp⟩
    · rintro ⟨j, rfl⟩; exact (Fin.castSucc_lt_last j).ne
  have hm := play_map (Fin.castSuccEmb (n := n)) (a := luisValue)
    (b := ritaValue (insertLast p)) (a' := luisValue) (b' := ritaValue p.2)
    luisValue (ritaValue (insertLast p)) luisValue_injective (ritaValue_injective _)
    luisValue_injective (ritaValue_injective _)
    (by intro i j h; simpa [luisValue] using h)
    (by
      intro i j h
      simp only [ritaValue, Fin.coe_castSuccEmb, insertLast_castSucc] at h ⊢
      have : p.2 i ≤ p.2 j := by simpa using h
      have := (Fin.strictMono_succAbove p.1).monotone this
      simpa using this) w univ
  simp only [out, play, hne, dite_true, hf, he, hm]
  refine Prod.ext ?_ ?_
  · simp only [luisValue, Fin.val_last]
    congr 1
    rw [show ((luisValue (N := n + 1)) ∘ (Fin.castSuccEmb (n := n))) = luisValue from rfl]
    exact play_fst _ _ _ _ _ _ _
  · simp only
    congr 2
    funext i
    simp [ritaValue, insertLast_castSucc]

lemma sum_succAbove (n : ℕ) (y : Fin n) :
    ∑ j : Fin (n + 1), ((j.succAbove y : ℕ) + 1) = (n + 2) * ((y : ℕ) + 1) := by
  have h : ∀ j : Fin (n + 1), ((j.succAbove y : ℕ) + 1)
      = (y + 1) + if (j : ℕ) ≤ y then 1 else 0 := by
    intro j
    by_cases hj : (j : ℕ) ≤ y
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using hj)]; simp [hj]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hj)]; simp [hj]
  rw [sum_congr rfl fun j _ => h j, sum_add_distrib, Fin.sum_univ_eq_sum_range
    (fun j => if j ≤ (y : ℕ) then 1 else 0)]
  have : ((range (n + 1)).filter fun j => j ≤ (y : ℕ)) = range (y + 1) := by
    ext j; simp; omega
  rw [← card_filter, this]
  simp; ring

/-- The totals over all rankings. -/
noncomputable def tot (n : ℕ) (w : List Turn) : ℕ × ℕ :=
  (∑ π : Equiv.Perm (Fin n), (out n w π).1, ∑ π : Equiv.Perm (Fin n), (out n w π).2)

lemma tot_L (n : ℕ) (w : List Turn) : tot (n + 1) (L :: w) =
    ((n + 1) * ((n + 1).factorial + (tot n w).1), (n + 2) * (tot n w).2) := by
  have hs : ∀ F : Equiv.Perm (Fin (n + 1)) → ℕ,
      ∑ π, F π = ∑ π' : Equiv.Perm (Fin n), ∑ j : Fin (n + 1), F (insertLast (j, π')) := by
    intro F
    rw [← (insertLast_bijective n).sum_comp F, Fintype.sum_prod_type_right]
  refine Prod.ext ?_ ?_
  · simp only [tot]
    rw [hs]
    simp only [out_cons, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_sum, sum_add_distrib]
    simp [Fintype.card_perm, Nat.factorial_succ]; ring
  · simp only [tot]
    rw [hs, mul_sum]
    refine sum_congr rfl fun π' _ => ?_
    simp only [out_cons]
    rw [play_sum]
    simp only [sum_succAbove]
    rw [play_smul]; rfl

lemma tot_swap (n : ℕ) (w : List Turn) : tot n (w.map Turn.other) = (tot n w).swap := by
  have h : ∀ π : Equiv.Perm (Fin n), out n (w.map Turn.other) π = (out n w π⁻¹).swap := by
    intro π
    unfold out
    rw [play_swap]
    congr 1
    have h1 : (univ : Finset (Fin n)) = univ.map (π⁻¹).toEmbedding := by simp
    have h2 := play_map ((π⁻¹).toEmbedding) (a := ritaValue π) (b := luisValue)
      (a' := luisValue) (b' := ritaValue π⁻¹) (ritaValue π) luisValue
      (ritaValue_injective _) luisValue_injective luisValue_injective (ritaValue_injective _)
      (by intro i j h; simpa [ritaValue, luisValue] using h)
      (by intro i j h; simpa [ritaValue, luisValue] using h) w univ
    rw [← h1] at h2
    rw [h2]
    congr 1
    funext i
    simp [ritaValue, luisValue]
  refine Prod.ext ?_ ?_
  · simp only [tot, h, Prod.fst_swap]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun π => (out n w π).2
  · simp only [tot, h, Prod.snd_swap]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n))) fun π => (out n w π).1

lemma tot_R (n : ℕ) (w : List Turn) : tot (n + 1) (R :: w) =
    ((n + 2) * (tot n w).1, (n + 1) * ((n + 1).factorial + (tot n w).2)) := by
  have hi : (R :: w) = (L :: w.map Turn.other).map Turn.other := by
    have : Turn.other ∘ Turn.other = id := by funext t; cases t <;> rfl
    simp [Turn.other, this]
  rw [hi, tot_swap, tot_L, tot_swap]; rfl

lemma luis_eq (w : List Turn) : luis w = ((tot w.length w).1 : ℚ) / (w.length.factorial : ℚ) := by
  simp [luis, tot, out, outcome]

lemma rita_eq (w : List Turn) : rita w = ((tot w.length w).2 : ℚ) / (w.length.factorial : ℚ) := by
  simp [rita, tot, out, outcome]

lemma fac_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero

/-- **Lemma 4**, for the player who has the first turn, and for the other one. Here `p` is the
number of turns of the whole policy. -/
theorem lemma4_luis_first (w : List Turn) (p : ℕ) (hp : p = w.length + 1) :
    luis (L :: w) = p + luis w ∧ rita (L :: w) = (p + 1) / p * rita w := by
  subst hp
  simp only [luis_eq, rita_eq, List.length_cons, tot_L, Nat.factorial_succ]
  have := fac_ne w.length
  have h2 : (w.length : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  constructor
  · field_simp
  · field_simp; ring

theorem lemma4_rita_first (w : List Turn) (p : ℕ) (hp : p = w.length + 1) :
    luis (R :: w) = (p + 1) / p * luis w ∧ rita (R :: w) = p + rita w := by
  subst hp
  simp only [luis_eq, rita_eq, List.length_cons, tot_R, Nat.factorial_succ]
  have := fac_ne w.length
  have h2 : (w.length : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  constructor
  · field_simp; ring
  · field_simp

lemma luis_nil : luis [] = 0 := by simp [luis_eq, tot, out, play]
lemma rita_nil : rita [] = 0 := by simp [rita_eq, tot, out, play]

/-! ## Conjecture 10 -/

/-- A policy for `2n` items: `n` turns for each player. -/
def IsPolicy (n : ℕ) (w : List Turn) : Prop := w.count L = n ∧ w.count R = n

/-- The partition of a policy, that is the rows of its Ferrers diagram: start in the upper right
corner of the box, go one step to the left for `L` and one step down for `R`. The row that belongs
to an `R` has as many squares as there are letters `L` after it. -/
def rows : List Turn → List ℕ
  | [] => []
  | L :: w => rows w
  | R :: w => w.count L :: rows w

/-- The rank of a policy is the number of squares of its partition. -/
def rank (w : List Turn) : ℕ := (rows w).sum

/-- Dominance: each sum of the first `k` rows of `S₁` is at least the one of `S₂`. -/
def Dominates (S₁ S₂ : List Turn) : Prop :=
  ∀ k, ((rows S₂).take k).sum ≤ ((rows S₁).take k).sum

/-- Conjecture 10 for `2n` items: "Among choice sequences of the same rank, if S₁ dominates S₂,
then S₁ has higher average advantage for Luis than S₂." -/
def Conjecture10At (n : ℕ) : Prop :=
  ∀ S₁ S₂, IsPolicy n S₁ → IsPolicy n S₂ → S₁ ≠ S₂ → rank S₁ = rank S₂ → Dominates S₁ S₂ →
    adv S₂ < adv S₁

/-- Conjecture 10. -/
def Conjecture10 : Prop := ∀ n, Conjecture10At n

/-- The examples of the paper (page 18) for the partition of a word. -/
example : rows [L, R, L, R, R, L, R, L] = [3, 2, 2, 1] ∧ rows [L, R, R, L, R, L, R, L] = [3, 3, 2, 1]
    ∧ rows [L, L, R, R, L, R, L, R] = [2, 2, 1, 0] := by decide

/-- A common first part that ends with turns of Luis changes nothing for Luis in the difference,
and multiplies the difference for Rita. -/
lemma prefix_L (j : ℕ) (u v : List Turn) (h : u.length = v.length) :
    luis (List.replicate j L ++ u) - luis (List.replicate j L ++ v) = luis u - luis v ∧
    rita (List.replicate j L ++ u) - rita (List.replicate j L ++ v)
      = (u.length + j + 1) / (u.length + 1) * (rita u - rita v) := by
  induction j with
  | zero => have : (u.length : ℚ) + 1 ≠ 0 := by positivity
            simp [this]
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    obtain ⟨a, b⟩ := lemma4_luis_first (List.replicate j L ++ u) (u.length + j + 1) (by simp; ring)
    obtain ⟨c, d⟩ := lemma4_luis_first (List.replicate j L ++ v) (u.length + j + 1) (by simp [h]; ring)
    rw [a, b, c, d]
    refine ⟨by linear_combination ih.1, ?_⟩
    rw [← mul_sub, ih.2]
    push_cast
    have : (u.length : ℚ) + 1 ≠ 0 := by positivity
    have : (u.length : ℚ) + j + 1 ≠ 0 := by positivity
    field_simp; ring

lemma prefix_R (j : ℕ) (u v : List Turn) (h : u.length = v.length) :
    rita (List.replicate j R ++ u) - rita (List.replicate j R ++ v) = rita u - rita v ∧
    luis (List.replicate j R ++ u) - luis (List.replicate j R ++ v)
      = (u.length + j + 1) / (u.length + 1) * (luis u - luis v) := by
  induction j with
  | zero => have : (u.length : ℚ) + 1 ≠ 0 := by positivity
            simp [this]
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append]
    obtain ⟨a, b⟩ := lemma4_rita_first (List.replicate j R ++ u) (u.length + j + 1) (by simp; ring)
    obtain ⟨c, d⟩ := lemma4_rita_first (List.replicate j R ++ v) (u.length + j + 1) (by simp [h]; ring)
    rw [a, b, c, d]
    refine ⟨by linear_combination ih.1, ?_⟩
    rw [← mul_sub, ih.2]
    push_cast
    have : (u.length : ℚ) + 1 ≠ 0 := by positivity
    have : (u.length : ℚ) + j + 1 ≠ 0 := by positivity
    field_simp; ring

/-- The last eleven turns of the two policies. -/
def end₁ : List Turn := [R, L, L, L, R, R, R, R, R, R, R]
def end₂ : List Turn := [L, R, L, R, L, R, R, R, R, R, R]

/-- `S₁ = L^(n-3) R^(n-8) RLLLR R^6`. -/
def S₁ (n : ℕ) : List Turn := List.replicate (n - 3) L ++ (List.replicate (n - 8) R ++ end₁)
/-- `S₂ = L^(n-3) R^(n-8) LRLRL R^6`. -/
def S₂ (n : ℕ) : List Turn := List.replicate (n - 3) L ++ (List.replicate (n - 8) R ++ end₂)

lemma step_L (w : List Turn) (p : ℕ) (x y : ℚ) (hp : p = w.length + 1)
    (hx : luis w = x) (hy : rita w = y) :
    luis (L :: w) = p + x ∧ rita (L :: w) = (p + 1) / p * y := by
  subst hx hy; exact lemma4_luis_first w p hp

lemma step_R (w : List Turn) (p : ℕ) (x y : ℚ) (hp : p = w.length + 1)
    (hx : luis w = x) (hy : rita w = y) :
    luis (R :: w) = (p + 1) / p * x ∧ rita (R :: w) = p + y := by
  subst hx hy; exact lemma4_rita_first w p hp

lemma tail_values : luis [R, R, R, R, R, R] = 0 ∧ rita [R, R, R, R, R, R] = 21 := by
  have h1 := step_R [] 1 0 0 rfl luis_nil rita_nil
  have h2 := step_R _ 2 _ _ rfl h1.1 h1.2
  have h3 := step_R _ 3 _ _ rfl h2.1 h2.2
  have h4 := step_R _ 4 _ _ rfl h3.1 h3.2
  have h5 := step_R _ 5 _ _ rfl h4.1 h4.2
  have h6 := step_R _ 6 _ _ rfl h5.1 h5.2
  rw [h6.1, h6.2]; norm_num

lemma end₁_values : luis end₁ = 324 / 11 ∧ rita end₁ = 99 / 2 := by
  have h1 := step_R _ 7 _ _ rfl tail_values.1 tail_values.2
  have h2 := step_L _ 8 _ _ rfl h1.1 h1.2
  have h3 := step_L _ 9 _ _ rfl h2.1 h2.2
  have h4 := step_L _ 10 _ _ rfl h3.1 h3.2
  have h5 := step_R _ 11 _ _ rfl h4.1 h4.2
  rw [end₁, h5.1, h5.2]; norm_num

lemma end₂_values : luis end₂ = 473 / 16 ∧ rita end₂ = 1640 / 33 := by
  have h1 := step_L _ 7 _ _ rfl tail_values.1 tail_values.2
  have h2 := step_R _ 8 _ _ rfl h1.1 h1.2
  have h3 := step_L _ 9 _ _ rfl h2.1 h2.2
  have h4 := step_R _ 10 _ _ rfl h3.1 h3.2
  have h5 := step_L _ 11 _ _ rfl h4.1 h4.2
  rw [end₂, h5.1, h5.2]; norm_num

/-- The exact difference of the advantages, for every `n ≥ 8`. -/
theorem adv_difference (n : ℕ) (hn : 8 ≤ n) :
    adv (S₁ n) - adv (S₂ n) = 13 / 66 * ((2 * n + 1) / (n + 4)) - 19 / 176 * ((n + 4) / 12) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hR := prefix_R (8 + m - 8) end₁ end₂ rfl
  have hL := prefix_L (8 + m - 3) (List.replicate (8 + m - 8) R ++ end₁)
    (List.replicate (8 + m - 8) R ++ end₂) (by simp [end₁, end₂])
  rw [hR.1, hR.2] at hL
  rw [end₁_values.1, end₁_values.2, end₂_values.1, end₂_values.2] at hL
  have e1 : (8 + m - 8 : ℕ) = m := by omega
  have e2 : (8 + m - 3 : ℕ) = m + 5 := by omega
  have e3 : end₁.length = 11 := rfl
  have key : adv (S₁ (8 + m)) - adv (S₂ (8 + m)) =
      (luis (S₁ (8 + m)) - luis (S₂ (8 + m))) - (rita (S₁ (8 + m)) - rita (S₂ (8 + m))) := by
    unfold adv; ring
  rw [key]
  unfold S₁ S₂
  rw [hL.1, hL.2]
  simp only [e1, e2, e3, List.length_append, List.length_replicate]
  push_cast
  have : (m : ℚ) + 11 + 1 ≠ 0 := by positivity
  have : (8 : ℚ) + m + 4 ≠ 0 := by positivity
  field_simp
  ring

/-- The example with 72 items: Luis's advantage is smaller by 1/2640. -/
theorem adv_difference_36 : adv (S₁ 36) - adv (S₂ 36) = -1 / 2640 := by
  rw [adv_difference 36 (by norm_num)]; norm_num

lemma rows_L (j : ℕ) (w : List Turn) : rows (List.replicate j L ++ w) = rows w := by
  induction j with
  | zero => rfl
  | succ j ih => simpa [List.replicate_succ, rows] using ih

lemma rows_R (j : ℕ) (w : List Turn) :
    rows (List.replicate j R ++ w) = List.replicate j (w.count L) ++ rows w := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, rows, ih, List.count_replicate]

lemma rows_S₁ (n : ℕ) : rows (S₁ n) = List.replicate (n - 8) 3 ++ [3, 0, 0, 0, 0, 0, 0, 0] := by
  rw [S₁, rows_L, rows_R]; rfl

lemma rows_S₂ (n : ℕ) : rows (S₂ n) = List.replicate (n - 8) 3 ++ [2, 1, 0, 0, 0, 0, 0, 0] := by
  rw [S₂, rows_L, rows_R]; rfl

lemma S₁_dominates (n : ℕ) : Dominates (S₁ n) (S₂ n) := by
  intro k
  rw [rows_S₁, rows_S₂, List.take_append, List.take_append, List.sum_append, List.sum_append]
  refine Nat.add_le_add_left ?_ _
  generalize k - (List.replicate (n - 8) 3).length = i
  rcases i with _ | _ | _ | i <;> simp [List.take_succ_cons]
  omega

/-- **Conjecture 10 is false for every even number of items from 72 on.** -/
theorem not_conjecture10At (n : ℕ) (hn : 36 ≤ n) : ¬ Conjecture10At n := by
  intro h
  have h1 : IsPolicy n (S₁ n) := by
    constructor <;> simp [S₁, end₁, List.count_replicate] <;> omega
  have h2 : IsPolicy n (S₂ n) := by
    constructor <;> simp [S₂, end₂, List.count_replicate] <;> omega
  have hne : S₁ n ≠ S₂ n := by
    intro he
    have := congrArg rows he
    rw [rows_S₁, rows_S₂] at this
    simp at this
  have hr : rank (S₁ n) = rank (S₂ n) := by
    rw [rank, rank, rows_S₁, rows_S₂]; simp
  have h3 := h _ _ h1 h2 hne hr (S₁_dominates n)
  have h4 := adv_difference n (by omega)
  have h5 : 13 / 66 * ((2 * (n : ℚ) + 1) / (n + 4)) - 19 / 176 * ((n + 4) / 12) < 0 := by
    have hq : (36 : ℚ) ≤ n := by exact_mod_cast hn
    have hp : (0 : ℚ) < n + 4 := by linarith
    rw [sub_neg, ← mul_div_assoc, div_lt_iff₀ hp]
    nlinarith
  linarith

/-- **Conjecture 10 is false.** -/
theorem not_conjecture10 : ¬ Conjecture10 := fun h => not_conjecture10At 36 le_rfl (h 36)

/-! ## Conjecture 16 -/

/-- The Boolean set for `2n` items: words that consist of `n` pairs `LR` or `RL`. -/
def InBooleanSet : ℕ → List Turn → Prop
  | 0, w => w = []
  | n + 1, w => ∃ v, InBooleanSet n v ∧ (w = L :: R :: v ∨ w = R :: L :: v)

/-- The expected total of the player who is worse off. -/
noncomputable def worse (w : List Turn) : ℚ := min (luis w) (rita w)

/-- `w` is a fairest policy of the Boolean set: `|adv w|` is smallest. -/
def FairestInBooleanSet (n : ℕ) (w : List Turn) : Prop :=
  InBooleanSet n w ∧ ∀ v, InBooleanSet n v → |adv w| ≤ |adv v|

/-- `w` is min-max optimal: the player who is worse off gets as much as possible. -/
def MinMaxOptimal (n : ℕ) (w : List Turn) : Prop :=
  IsPolicy n w ∧ ∀ v, IsPolicy n v → worse v ≤ worse w

/-- Conjecture 16 for `2n` items: "The fairest policy among those in the Boolean set is the min-max
optimal policy." There are at least two fairest policies, since the players can be exchanged. The
weak form asks only that one of them is min-max optimal. -/
def Conjecture16At (n : ℕ) : Prop := ∃ w, FairestInBooleanSet n w ∧ MinMaxOptimal n w

/-- Conjecture 16. -/
def Conjecture16 : Prop := ∀ n, 0 < n → Conjecture16At n

/-- One turn more at the front, for `(p, p!, Luis, Rita)`. -/
def addL (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (s.1 + 1, (s.1 + 1) * s.2.1, (s.1 + 1) * ((s.1 + 1) * s.2.1 + s.2.2.1), (s.1 + 2) * s.2.2.2)
def addR (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (s.1 + 1, (s.1 + 1) * s.2.1, (s.1 + 2) * s.2.2.1, (s.1 + 1) * ((s.1 + 1) * s.2.1 + s.2.2.2))

/-- The totals over all rankings as whole numbers, by the recursion. -/
def totals : List Turn → ℕ × ℕ × ℕ × ℕ
  | [] => (0, 1, 0, 0)
  | L :: w => addL (totals w)
  | R :: w => addR (totals w)

lemma totals_eq (w : List Turn) :
    totals w = (w.length, w.length.factorial, (tot w.length w).1, (tot w.length w).2) := by
  induction w with
  | nil => simp [totals, tot, out, play]
  | cons t w ih => cases t <;> simp [totals, addL, addR, ih, tot_L, tot_R, Nat.factorial_succ]

/-- The totals of all words of the Boolean set. -/
def booleanTotals : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0 => [(0, 1, 0, 0)]
  | n + 1 => (booleanTotals n).flatMap fun s => [addL (addR s), addR (addL s)]

lemma mem_booleanTotals (n : ℕ) (w : List Turn) (h : InBooleanSet n w) :
    totals w ∈ booleanTotals n := by
  induction n generalizing w with
  | zero => obtain rfl : w = [] := h; simp [totals, booleanTotals]
  | succ n ih =>
    obtain ⟨v, hv, rfl | rfl⟩ := h <;>
    · simp only [booleanTotals, List.mem_flatMap]
      exact ⟨_, ih v hv, by simp [totals]⟩

lemma length_of_mem (n : ℕ) (w : List Turn) (h : InBooleanSet n w) : w.length = 2 * n := by
  induction n generalizing w with
  | zero => obtain rfl : w = [] := h; rfl
  | succ n ih => obtain ⟨v, hv, rfl | rfl⟩ := h <;> simp [ih v hv] <;> ring

lemma policy_of_mem (n : ℕ) (w : List Turn) (h : InBooleanSet n w) : IsPolicy n w := by
  induction n generalizing w with
  | zero => obtain rfl : w = [] := h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨v, hv, rfl | rfl⟩ := h <;> obtain ⟨a, b⟩ := ih v hv <;> constructor <;> simp [a, b]

lemma values_of_totals {w : List Turn} {p q a b : ℕ} (h : totals w = (p, q, a, b)) :
    luis w = a / q ∧ rita w = b / q := by
  rw [totals_eq] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨-, h2, h3, h4⟩ := h
  rw [luis_eq, rita_eq, h2, h3, h4]
  exact ⟨rfl, rfl⟩

/-- 18 items: `LRLRRLRLRLRLLRRLLR`, a fairest policy of the Boolean set. -/
def F18 : List Turn := [L, R, L, R, R, L, R, L, R, L, R, L, L, R, R, L, L, R]
/-- 18 items: `LRLRLRLRLRRLLRRLRL`, in the Boolean set, with a better minimum. -/
def W18 : List Turn := [L, R, L, R, L, R, L, R, L, R, R, L, L, R, R, L, R, L]
/-- 26 items: `LRLLRRRLLRLRLRLRLRRLRLRLRL`, not in the Boolean set. -/
def W26 : List Turn :=
  [L, R, L, L, R, R, R, L, L, R, L, R, L, R, L, R, L, R, R, L, R, L, R, L, R, L]

lemma F18_mem : InBooleanSet 9 F18 := by
  simp [InBooleanSet, F18]
lemma W18_mem : InBooleanSet 9 W18 := by
  simp [InBooleanSet, W18]

lemma F18_values : luis F18 = 529917 / 4760 ∧ rita F18 = 41262281 / 370656 := by
  have h := values_of_totals (by decide +kernel :
    totals F18 = (18, 6402373705728000, 712757703155097600, 712727010793728000))
  rw [h.1, h.2]; norm_num

lemma W18_values : luis W18 = 270750 / 2431 ∧ rita W18 = 32318411 / 290304 := by
  have h := values_of_totals (by decide +kernel :
    totals W18 = (18, 6402373705728000, 713057458176000000, 712751270383152000))
  rw [h.1, h.2]; norm_num

lemma W26_values : luis W26 = 10757393 / 46750 ∧ rita W26 = 9483975 / 41216 := by
  have h := values_of_totals (by decide +kernel :
    totals W26 = (26, 403291461126605635584000000, 92799245794291327871483904000,
      92799061894366257830400000000))
  rw [h.1, h.2]; norm_num

/-- All 512 words with 18 letters: less fair than `F18`, or a minimum below the one of `W18`. -/
lemma check18 : ∀ s ∈ booleanTotals 9,
    s.2.2.1 + 30692361369600 < s.2.2.2 ∨ s.2.2.2 + 30692361369600 < s.2.2.1 ∨
    s.2.2.1 < 712751270383152000 ∨ s.2.2.2 < 712751270383152000 := by decide +kernel

/-- `P` holds after `k` more pairs `LR` or `RL` at the front, whatever they are. -/
def allAfter (P : ℕ × ℕ × ℕ × ℕ → Bool) : ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, s => P s
  | k + 1, s => allAfter P k (addL (addR s)) && allAfter P k (addR (addL s))

lemma allAfter_sound (P : ℕ × ℕ × ℕ × ℕ → Bool) (k m : ℕ)
    (h : ∀ s ∈ booleanTotals m, allAfter P k s = true) :
    ∀ s ∈ booleanTotals (m + k), P s = true := by
  induction k generalizing m with
  | zero => exact h
  | succ k ih =>
    rw [show m + (k + 1) = m + 1 + k by ring]
    refine ih (m + 1) fun s hs => ?_
    simp only [booleanTotals, List.mem_flatMap] at hs
    obtain ⟨t, ht, hs⟩ := hs
    have := h t ht
    simp only [allAfter, Bool.and_eq_true] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact this.1
    · exact this.2

/-- All 8192 words with 26 letters: a minimum below the one of `W26`. -/
lemma check26 : ∀ s ∈ booleanTotals 13,
    s.2.2.1 < 92799061894366257830400000000 ∨ s.2.2.2 < 92799061894366257830400000000 := by
  have h : allAfter (fun s => decide (s.2.2.1 < 92799061894366257830400000000) ||
      decide (s.2.2.2 < 92799061894366257830400000000)) 13 (0, 1, 0, 0) = true := by
    decide +kernel
  intro s hs
  have := allAfter_sound _ 13 0 (by simpa [booleanTotals] using h) s (by simpa using hs)
  simpa using this

/-- **18 items.** In every fairest policy of the Boolean set the player who is worse off gets less
than in `W18`, which is in the Boolean set, too. -/
theorem fairest18_worse (w : List Turn) (h : FairestInBooleanSet 9 w) : worse w < worse W18 := by
  have h1 := h.2 F18 F18_mem
  have h2 := check18 _ (mem_booleanTotals 9 w h.1)
  have hl := length_of_mem 9 w h.1
  have hv := values_of_totals (totals_eq w)
  rw [totals_eq] at h2
  simp only [hl] at h2 hv
  have hq : (((2 * 9 : ℕ).factorial : ℕ) : ℚ) = 6402373705728000 := by norm_num [Nat.factorial]
  rw [hq] at hv
  have hW : worse W18 = 32318411 / 290304 := by
    rw [worse, W18_values.1, W18_values.2]; norm_num
  have hF : |adv F18| = 1057249 / 220540320 := by
    rw [adv, F18_values.1, F18_values.2, abs_of_pos] <;> norm_num
  rw [hF, abs_le, adv, hv.1, hv.2, div_sub_div_same, le_div_iff₀ (by norm_num),
    div_le_iff₀ (by norm_num)] at h1
  rw [hW, worse, min_lt_iff, hv.1, hv.2, div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  generalize (tot (2 * 9) w).1 = a at *
  generalize (tot (2 * 9) w).2 = b at *
  rcases h2 with h2 | h2 | h2 | h2
  · have : (a : ℚ) + 30692361369600 < b := by exact_mod_cast h2
    linarith [h1.1]
  · have : (b : ℚ) + 30692361369600 < a := by exact_mod_cast h2
    linarith [h1.2]
  · have : (a : ℚ) < 712751270383152000 := by exact_mod_cast h2
    left; linarith
  · have : (b : ℚ) < 712751270383152000 := by exact_mod_cast h2
    right; linarith

/-- **26 items.** No policy of the Boolean set is min-max optimal: `W26` is better than all. -/
theorem boolean26_worse (w : List Turn) (h : InBooleanSet 13 w) : worse w < worse W26 := by
  have h2 := check26 _ (mem_booleanTotals 13 w h)
  have hl := length_of_mem 13 w h
  have hv := values_of_totals (totals_eq w)
  rw [totals_eq] at h2
  simp only [hl] at h2 hv
  have hq : (((2 * 13 : ℕ).factorial : ℕ) : ℚ) = 403291461126605635584000000 := by
    norm_num [Nat.factorial]
  rw [hq] at hv
  have hW : worse W26 = 9483975 / 41216 := by
    rw [worse, W26_values.1, W26_values.2]; norm_num
  rw [hW, worse, min_lt_iff, hv.1, hv.2, div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  generalize (tot (2 * 13) w).1 = a at *
  generalize (tot (2 * 13) w).2 = b at *
  rcases h2 with h2 | h2
  · have : (a : ℚ) < 92799061894366257830400000000 := by exact_mod_cast h2
    left; linarith
  · have : (b : ℚ) < 92799061894366257830400000000 := by exact_mod_cast h2
    right; linarith

/-- For 18 items no fairest policy of the Boolean set is min-max optimal. -/
theorem not_conjecture16At_9 : ¬ Conjecture16At 9 := by
  rintro ⟨w, hf, ho⟩
  exact absurd (ho.2 W18 (policy_of_mem 9 _ W18_mem)) (not_le.2 (fairest18_worse w hf))

/-- The same if "min-max optimal" is meant only among the policies of the Boolean set. -/
theorem not_optimal_in_set_9 : ¬ ∃ w, FairestInBooleanSet 9 w ∧
    ∀ v, InBooleanSet 9 v → worse v ≤ worse w := by
  rintro ⟨w, hf, ho⟩
  exact absurd (ho W18 W18_mem) (not_le.2 (fairest18_worse w hf))

/-- For 26 items there is no min-max optimal policy in the Boolean set at all. -/
theorem no_optimal_in_set_13 : ¬ ∃ w, InBooleanSet 13 w ∧ MinMaxOptimal 13 w := by
  rintro ⟨w, hw, ho⟩
  exact absurd (ho.2 W26 (by constructor <;> decide)) (not_le.2 (boolean26_worse w hw))

/-- **Conjecture 16 is false.** -/
theorem not_conjecture16 : ¬ Conjecture16 :=
  fun h => not_conjecture16At_9 (h 9 (by norm_num))

end FairChoice

#print axioms FairChoice.lemma4_luis_first
#print axioms FairChoice.lemma4_rita_first
#print axioms FairChoice.adv_difference
#print axioms FairChoice.adv_difference_36
#print axioms FairChoice.not_conjecture10At
#print axioms FairChoice.not_conjecture10
#print axioms FairChoice.fairest18_worse
#print axioms FairChoice.boolean26_worse
#print axioms FairChoice.not_conjecture16At_9
#print axioms FairChoice.not_optimal_in_set_9
#print axioms FairChoice.no_optimal_in_set_13
#print axioms FairChoice.not_conjecture16
