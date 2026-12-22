import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Bold
structure Game where
  r : ℚ
  a : ℚ
  w : ℚ

def valid (g : Game) (f s : ℚ) : Prop :=
  0 < g.a ∧ g.a < g.r ∧ g.r < 1 ∧ 1/2 < g.w ∧ g.w < 1/(1+g.r) ∧
  0 < s ∧ s < f ∧ f < 1 ∧ f < (1+g.a-f)/g.r

instance (g : Game) (f s : ℚ) : Decidable (valid g f s) := by unfold valid; infer_instance

def bold (g : Game) (x : ℚ) := min x ((1+g.a-x)/g.r)
def mix (g : Game) (x s : ℚ) (V : ℚ → ℚ) :=
  g.w * V ((x+g.r*s)/(1+g.a)) + (1-g.w) * V ((x-s)/(1+g.a))

def tree (g : Game) (credit : ℚ) : ℕ → ℚ → ℚ
  | 0, x => if x ≥ 1 then 1 else if x ≤ 0 then 0 else credit
  | n+1, x => if x ≥ 1 then 1 else if x ≤ 0 then 0 else mix g x (bold g x) (tree g credit n)

def A : Game := ⟨3/4,1/6,57/100⟩
def B : Game := ⟨7/10,7/50,587/1000⟩
def xA : ℚ := 199/300
def sA : ℚ := 1/2
def xB : ℚ := 1234971593784/1885747578125
def sB : ℚ := 1173402364743/3771495156250

theorem first : valid A xA sA ∧ tree A 1 15 xA < mix A xA sA (tree A 0 6) := by
  decide +kernel
theorem second : valid B xB sB ∧ tree B 1 15 xB < mix B xB sB (tree B 0 6) := by
  decide +kernel

/- A real fortune and real stakes. Only a subclass of strategies is needed to
   refute optimality. The first policy uses one rule at time zero and then
   switches permanently to the second rule. -/
noncomputable section
abbrev Rule := ℝ → ℝ
def legal (S : Rule) : Prop := ∀ x : ℝ, 0 ≤ x → 0 ≤ S x ∧ S x ≤ x ∧ (1 ≤ x → S x = 0)
def playBold (g : Game) : Rule := fun x =>
  if 1 ≤ x then 0 else min x ((1+(g.a : ℝ)-x)/g.r)
def change (g : Game) (f s : ℚ) : Rule := fun x =>
  if x = f then (s : ℝ) else playBold g x

def step (g : Game) (S V : Rule) (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else if x ≤ 0 then 0 else
   (g.w : ℝ) * V ((x+g.r*S x)/(1+g.a)) + (1-(g.w : ℝ)) * V ((x-S x)/(1+g.a))

def hit (g : Game) : ℕ → Rule → Rule
  | 0, _ => fun x => if 1 ≤ x then 1 else 0
  | n+1, S => step g S (hit g n (playBold g))

noncomputable def eventual (g : Game) (S : Rule) (x : ℝ) :=
  sSup (Set.range fun n => hit g n S x)

variable {g : Game} {f s : ℚ}

lemma admissible (h : valid g f s) : legal (playBold g) ∧ legal (change g f s) := by
  obtain ⟨ha,hr,_,_,_,hs,hsf,hf,_⟩ := h
  have ha' : 0 < (g.a : ℝ) := Rat.cast_pos.mpr ha
  have hr' : 0 < (g.r : ℝ) := Rat.cast_pos.mpr (ha.trans hr)
  have hb : legal (playBold g) := by
    intro x hx
    unfold playBold
    split
    · simp [hx]
    · rename_i h
      exact ⟨le_min hx (div_nonneg (by linarith) hr'.le), min_le_left _ _, fun hy => (h hy).elim⟩
  refine ⟨hb, ?_⟩
  intro x hx
  unfold change
  split
  · subst x
    have hf' : (f : ℝ) < 1 := by exact_mod_cast hf
    exact ⟨(Rat.cast_pos.mpr hs).le, Rat.cast_le.mpr hsf.le, fun h => (not_le.mpr hf' h).elim⟩
  · exact hb x hx

def prob (g : Game) := 0 ≤ (g.w : ℝ) ∧ 0 ≤ 1-(g.w : ℝ)

lemma probabilities (h : valid g f s) : prob g := by
  obtain ⟨ha,hr,_,hw,hu,_⟩ := h
  have hw1 : g.w < 1 := hu.trans (by rw [div_lt_iff₀ (by linarith : 0 < 1+g.r)]; linarith)
  have h1 : (g.w : ℝ) < 1 := by exact_mod_cast hw1
  exact ⟨Rat.cast_nonneg.mpr (by linarith), by linarith⟩

lemma hit_unit (hp : prob g) (n : ℕ) (S : Rule) (x : ℝ) :
    0 ≤ hit g n S x ∧ hit g n S x ≤ 1 := by
  induction n generalizing S x with
  | zero => simp only [hit]; split <;> simp
  | succ n ih =>
    rw [hit, step]
    split
    · simp
    split
    · simp
    have l := ih (playBold g) ((x+g.r*S x)/(1+g.a))
    have m := ih (playBold g) ((x-S x)/(1+g.a))
    exact ⟨add_nonneg (mul_nonneg hp.1 l.1) (mul_nonneg hp.2 m.1),
      (add_le_add (mul_le_mul_of_nonneg_left l.2 hp.1)
        (mul_le_mul_of_nonneg_left m.2 hp.2)).trans (by linarith)⟩

lemma tree_upper (hp : prob g) (k n : ℕ) (x : ℚ) :
    hit g n (playBold g) x ≤ (tree g 1 k x : ℝ) := by
  induction k generalizing n x with
  | zero =>
    rw [tree]
    split
    · simpa using (hit_unit hp n (playBold g) x).2
    split
    · rename_i hx hx0
      have h1 : ¬ (1 : ℝ) ≤ x := by exact_mod_cast hx
      have h0 : (x : ℝ) ≤ 0 := by exact_mod_cast hx0
      cases n <;> simp [hit, step, h1, h0]
    · simpa using (hit_unit hp n (playBold g) x).2
  | succ k ih =>
    rw [tree]
    split
    · simpa using (hit_unit hp n (playBold g) x).2
    rename_i hx
    have h1 : ¬ (1 : ℝ) ≤ x := by exact_mod_cast hx
    split
    · rename_i hx0
      have h0 : (x : ℝ) ≤ 0 := by exact_mod_cast hx0
      cases n <;> simp [hit, step, h1, h0]
    rename_i hx0
    have h0 : ¬ (x : ℝ) ≤ 0 := by exact_mod_cast hx0
    have aux (m : ℕ) : hit g (m+1) (playBold g) x ≤
        (mix g x (bold g x) (tree g 1 k) : ℝ) := by
      have h := add_le_add
        (mul_le_mul_of_nonneg_left (ih m ((x+g.r*bold g x)/(1+g.a))) hp.1)
        (mul_le_mul_of_nonneg_left (ih m ((x-bold g x)/(1+g.a))) hp.2)
      simp only [hit, step, h1, h0, if_false, playBold, mix, bold, Rat.cast_add, Rat.cast_sub,
        Rat.cast_div, Rat.cast_mul, Rat.cast_one, Rat.cast_min] at h ⊢
      exact h
    cases n with
    | zero =>
      simp only [hit, if_neg h1]
      exact (hit_unit hp 1 (playBold g) x).1.trans (aux 0)
    | succ n => exact aux n

lemma tree_exact (k : ℕ) (x : ℚ) :
    hit g k (playBold g) x = (tree g 0 k x : ℝ) := by
  induction k generalizing x with
  | zero =>
    have hx : (1 : ℝ) ≤ x ↔ 1 ≤ x := by exact_mod_cast Iff.rfl
    simp [hit, tree, apply_ite, hx, ge_iff_le]
  | succ k ih =>
    have hx : (1 : ℝ) ≤ x ↔ 1 ≤ x := by exact_mod_cast Iff.rfl
    have e : playBold g x = if 1 ≤ x then (0:ℝ) else (bold g x : ℝ) := by
      simp [playBold, bold, Rat.cast_min, hx]
    rw [hit, step, tree, e]
    simp only [mix, apply_ite Rat.cast, Rat.cast_zero, Rat.cast_one, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_add, ← ih, Rat.cast_div, hx, Rat.cast_nonpos, ge_iff_le]
    split <;> simp_all only [if_false, if_true]

theorem defeat (h : valid g f s)
    (gap : tree g 1 15 f < mix g f s (tree g 0 6)) :
    legal (playBold g) ∧ legal (change g f s) ∧
    eventual g (playBold g) f < eventual g (change g f s) f := by
  have hp := probabilities h
  refine ⟨(admissible h).1, (admissible h).2, ?_⟩
  have hf : (f : ℝ) < 1 := by exact_mod_cast h.2.2.2.2.2.2.2.1
  have hf0 : 0 < (f : ℝ) := Rat.cast_pos.mpr (h.2.2.2.2.2.1.trans h.2.2.2.2.2.2.1)
  have he : hit g 7 (change g f s) f = (mix g f s (tree g 0 6) : ℝ) := by
    rw [hit, step, if_neg (not_le.mpr hf), if_neg (not_le.mpr hf0)]
    simp only [change, if_true, mix, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one,
      ← tree_exact, Rat.cast_div]
  unfold eventual
  refine lt_of_le_of_lt (b := (tree g 1 15 f : ℝ)) ?_ ?_
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n,rfl⟩
    exact tree_upper hp 15 n f
  · refine lt_of_lt_of_le (Rat.cast_lt.mpr gap) ?_
    rw [← he]
    refine le_csSup ?_ (Set.mem_range_self 7)
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hit_unit hp n _ _).2

theorem exampleA : legal (playBold A) ∧ legal (change A xA sA) ∧ eventual A (playBold A) xA < eventual A (change A xA sA) xA := defeat first.1 first.2
theorem exampleB : legal (playBold B) ∧ legal (change B xB sB) ∧ eventual B (playBold B) xB < eventual B (change B xB sB) xB := defeat second.1 second.2
#print axioms exampleA
#print axioms exampleB
end
end Bold
