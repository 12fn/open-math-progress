import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Obstruction
import Cyclic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal

namespace History
open Qubit Obstruction

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Mat (V : Type) := Matrix V V ℂ

lemma diagonal_commute (U W : Mat V) (inv : W * U = 1) (d e : V → ℂ) :
    (U * Matrix.diagonal d * W) * (U * Matrix.diagonal e * W) =
    (U * Matrix.diagonal e * W) * (U * Matrix.diagonal d * W) := by
  have expand (f g : V → ℂ) :
      (U * Matrix.diagonal f * W) * (U * Matrix.diagonal g * W) =
        U * Matrix.diagonal (fun k => f k * g k) * W := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ W U, inv, Matrix.mul_one,
        Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  rw [expand,expand]
  simp only [mul_comm]

lemma extract (D T A B : Mat V) {t v : ℂ} (ht : t ≠ 0) (hv : v ≠ 0)
    (hD : D = 1 + t • A) (hT : T = D + v • B) (eq : D*T = T*D) :
    A * B = B * A := by
  rw [hT, Matrix.add_mul _ _ D, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul] at eq
  have c : D * B = B * D := by
    ext r s
    have h := congrArg (fun M : Mat V => M r s) (add_left_cancel eq)
    exact mul_left_cancel₀ hv h
  rw [hD, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul] at c
  ext r s
  have h := congrArg (fun M : Mat V => M r s) (add_left_cancel c)
  exact mul_left_cancel₀ ht h

variable {P : Type} (matchings : P → V → V)

/-- Compression rule on a step from one to two nonscalar factors.
Directions and strengths may vary freely from step to step. -/
def Two (i j : P) (D T : Mat V) :=
  ∃ (x : Frame (matchings i)) (y : Frame (matchings j))
    (u : Rest (matchings i) (matchings j)) (t : ℝ) (v : ℂ),
    0 < t ∧ t ≤ 1 ∧ v ≠ 0 ∧
    D = 1 + (t : ℂ) • Matrix.of (A x y u) ∧
    T = D + v • Matrix.of (B x y u t)

theorem no_step {i j : P} (l : Long (matchings i) (matchings j))
    {D T : Mat V} (h : Two matchings i j D T) (eq : D*T = T*D) : False := by
  obtain ⟨x,y,u,t,v,ht,top,hv,hd,hT⟩ := h
  have ab := extract D T _ _ (Complex.ofReal_ne_zero.mpr ht.ne') hv hd hT eq
  apply long_cycle x y u t l ht.le top
  intro r s
  exact congrArg (fun M : Mat V => M r s) ab

/-- Necessary conditions on one nonzero refined root-to-leaf history
of exact discrimination, padded with idle steps at the end. -/
structure ReadPath (matchings : P → V → V) where
  active : ℕ → P → Prop
  effect : ℕ → Mat V
  who : ℕ → P
  initial : ∀ i, ¬ active 0 i
  step : ∀ k i, i ≠ who k → (active (k+1) i ↔ active k i)
  formula : ∀ k i, i ≠ who k → (∀ r, active k r ↔ r = i) →
    active (k+1) (who k) → Two matchings i (who k) (effect k) (effect (k+1))
  final : ∃ k i j, i ≠ j ∧ active k i ∧ active k j
  U : Mat V
  W : Mat V
  inv : W * U = 1
  diag : ∀ k, ∃ d : V → ℂ, effect k = U * Matrix.diagonal d * W

theorem impossible (good : ∀ i j, i ≠ j → Long (matchings i) (matchings j)) :
    IsEmpty (ReadPath matchings) := by
  constructor
  intro p
  have never (k : ℕ) : ∀ i j, p.active k i → p.active k j → i = j := by
    induction k with
    | zero => exact fun i _ h => (p.initial i h).elim
    | succ k ih =>
      have stuck (i : P) (ne : i ≠ p.who k) (hi : p.active (k+1) i)
          (hj : p.active (k+1) (p.who k)) : False := by
        have old := (p.step k i ne).mp hi
        have alone : ∀ r, p.active k r ↔ r = i :=
          fun r => ⟨fun hr => ih r i hr old, fun h => h.symm ▸ old⟩
        apply no_step matchings (good i (p.who k) ne) (p.formula k i ne alone hj)
        obtain ⟨d,hd⟩ := p.diag k
        obtain ⟨e,he⟩ := p.diag (k+1)
        rw [hd,he]
        exact diagonal_commute p.U p.W p.inv d e
      intro i j hi hj
      by_cases a : i = p.who k
      · by_cases b : j = p.who k
        · exact a.trans b.symm
        · exact (stuck j b hj (a ▸ hi)).elim
      by_cases b : j = p.who k
      · exact (stuck i a hi (b ▸ hj)).elim
      exact ih i j ((p.step k i a).mp hi) ((p.step k j b).mp hj)
  obtain ⟨k,i,j,ne,hi,hj⟩ := p.final
  exact ne (never k i j hi hj)

theorem cyclic {n : ℕ} [NeZero n] (odd : Odd n) (size : 5 ≤ n) :
    IsEmpty (ReadPath (@Circle.mate n)) := by
  apply impossible
  intro a b ne
  exact ⟨Circle.pairing a, Circle.pairing b, Circle.fixed_free odd a, Circle.fixed_free odd b,
    Circle.different odd ne, Circle.long_exists odd size ne⟩

#print axioms cyclic
#print axioms impossible
end History

namespace ProductPath
open Obstruction History Qubit Finset
open scoped ComplexConjugate

variable {V P : Type} [Fintype P] [DecidableEq P] [DecidableEq V]
variable {m : P → V → V}
abbrev Frames (m : P → V → V) := ∀ i, Frame (m i)

def compress (f : Frames m) (t : P → ℝ) : Mat V :=
  Matrix.of fun r s => ∏ i, (f i).E (t i) r s

def Covers (m : P → V → V) : Prop :=
  ∀ r s, s ≠ r → ∃ k, m k r = s

variable (good : ∀ i j, i ≠ j → Long (m i) (m j)) (covers : Covers m)

def others (i j : P) := ((univ : Finset P).erase i).erase j

def rest (l : ∀ i j, i ≠ j → Long (m i) (m j)) (c : Covers m)
    (f : Frames m) (i j : P) : Rest (m i) (m j) where
  h := fun r s => ∏ k ∈ others i j, (f k).G r s
  diag := by intro r; simp [Frame.Gd]
  symm := by
    intro r s
    rw [map_prod]
    apply prod_congr rfl
    intro k _
    simp [Frame.G,Frame.P,Frame.Q,mul_comm]
  first := by
    intro r
    apply prod_ne_zero_iff.mpr
    intro k hk
    have ni := (mem_erase.mp (mem_erase.mp hk).2).1
    exact (f k).other r _ ((l k i ni).dis r).symm
  second := by
    intro r
    apply prod_ne_zero_iff.mpr
    intro k hk
    have nj := (mem_erase.mp hk).1
    exact (f k).other r _ ((l k j nj).dis r).symm
  vanish := by
    intro r s ne ni nj
    obtain ⟨k,eq⟩ := c r s ne
    have hi : k ≠ i := by intro e; subst k; exact ni eq.symm
    have hj : k ≠ j := by intro e; subst k; exact nj eq.symm
    apply prod_eq_zero (i := k) (by simp [others,hi,hj])
    rw [← eq]
    exact (f k).orth r

lemma isolate (f : P → ℂ) {i j : P} (ne : i ≠ j) :
    ∏ k, f k = f i * f j * ∏ k ∈ others i j, f k := by
  rw [mul_assoc,others, mul_prod_erase _ _ (by simp [ne.symm]),mul_prod_erase _ _ (mem_univ _)]

include good covers in
lemma identity_entry (f : Frames m) {i j : P} (ne : i ≠ j) (r s : V) :
    (f i).G r s * (f j).G r s * (rest good covers f i j).h r s = (1 : Mat V) r s := by
  change _ * _ * (∏ k ∈ others i j, (f k).G r s) = _
  rw [← isolate (fun k => (f k).G r s) ne]
  by_cases e : s = r
  · subst s; simp [Frame.Gd]
  obtain ⟨k,hk⟩ := covers r s e
  rw [Matrix.one_apply_ne (Ne.symm e)]
  apply prod_eq_zero (mem_univ k)
  rw [← hk]
  exact (f k).orth r

include good covers in
lemma tensor_two (f g : Frames m) (p q : P → ℝ) {i j : P} (ne : i ≠ j)
    (same : ∀ k, k ≠ j → g k = f k ∧ q k = p k)
    (gram : ∀ r s, (g j).G r s = (f j).G r s)
    (hp : ∀ k, p k ≠ 0 ↔ k = i) (pos : 0 < p i) (top : p i ≤ 1) (hq : q j ≠ 0) :
    Two m i j (compress f p) (compress g q) := by
  let u := rest good covers g i j
  have tail (r s : V) : ∏ k ∈ others i j, (g k).E (q k) r s = u.h r s := by
    apply prod_congr rfl
    intro k hk
    obtain ⟨nj,mem⟩ := mem_erase.mp hk
    have ni := (mem_erase.mp mem).1
    have z : q k = 0 := (same k nj).2.trans (by by_contra h; exact ni ((hp k).mp h))
    simp [Frame.E,z]
  have parent (r s : V) :
      compress f p r s = (g i).E (p i) r s * (g j).G r s * u.h r s := by
    change ∏ k, (f k).E (p k) r s = _
    rw [isolate _ ne,(same i ne).1,gram]
    have zj : p j = 0 := by by_contra h; exact ne ((hp j).mp h).symm
    have idj : (f j).E (p j) r s = (f j).G r s := by simp [Frame.E,zj]
    rw [idj,← tail]
    congr 1
    apply prod_congr rfl
    intro k hk
    have h := same k (mem_erase.mp hk).1
    rw [h.1,h.2]
  refine ⟨g i,g j,u,p i,q j,pos,top,Complex.ofReal_ne_zero.mpr hq,?_,?_⟩
  · ext r s
    rw [parent,Matrix.add_apply,← identity_entry good covers g ne]
    change _ = _ + (p i : ℂ) * ((g i).Z r s * (g j).G r s * u.h r s)
    unfold Frame.E
    dsimp [u]
    ring
  · ext r s
    rw [Matrix.add_apply,parent]
    change (∏ k, (g k).E (q k) r s) = _ + (q j : ℂ) * B (g i) (g j) u (p i) r s
    rw [isolate _ ne,tail,(same i ne).2]
    unfold B Frame.E
    ring


variable [Fintype V]

/-- Each step is a table of one-qubit coordinates in the local effect's
eigenframe. It can rotate at the acting party, keeping the Gram fixed. -/
structure Path (m : P → V → V) where
  f : ℕ → Frames m
  t : ℕ → P → ℝ
  range : ∀ k i, 0 ≤ t k i ∧ t k i ≤ 1
  root : ∀ i, t 0 i = 0
  who : ℕ → P
  unchanged : ∀ k i, i ≠ who k → f (k+1) i = f k i ∧ t (k+1) i = t k i
  gram : ∀ k r s, (f (k+1) (who k)).G r s = (f k (who k)).G r s
  leaf : ∃ k i j, i ≠ j ∧ t k i ≠ 0 ∧ t k j ≠ 0
  U : Mat V
  W : Mat V
  inv : W * U = 1
  diag : ∀ k, ∃ d : V → ℂ, compress (f k) (t k) = U * Matrix.diagonal d * W

include good covers in
theorem no_path : IsEmpty (Path m) := by
  constructor
  intro p
  apply (History.impossible m good).false
  refine { active := fun k i => p.t k i ≠ 0
           effect := fun k => compress (p.f k) (p.t k)
           who := p.who
           initial := fun i h => h (p.root i)
           step := fun k i h => by rw [(p.unchanged k i h).2]
           formula := ?_
           final := p.leaf
           U := p.U
           W := p.W
           inv := p.inv
           diag := p.diag }
  intro k i ne hp hq
  have pi : 0 < p.t k i := lt_of_le_of_ne (p.range k i).1 (((hp i).mpr rfl).symm)
  exact tensor_two good covers _ _ _ _ ne (p.unchanged k) (p.gram k) hp pi (p.range k i).2 hq

theorem circle_cover {n : ℕ} [NeZero n] (odd : Odd n) : Covers (@Circle.mate n) := by
  intro r s ne
  let fn : ZMod n → {v : Option (ZMod n) // v ≠ r} :=
    fun i => ⟨Circle.mate i r,Circle.fixed_free odd i r⟩
  have b : Function.Bijective fn := by
    apply (Fintype.bijective_iff_injective_and_card fn).mpr
    constructor
    · intro i j h
      by_contra e
      exact Circle.different odd e r (congrArg Subtype.val h)
    · rw [Fintype.card_subtype_compl (fun v => v = r)]
      simp
  obtain ⟨i,h⟩ := b.2 ⟨s,ne⟩
  exact ⟨i,congrArg Subtype.val h⟩

theorem circle_no_path {n : ℕ} [NeZero n] (odd : Odd n) (size : 5 ≤ n) :
    IsEmpty (Path (@Circle.mate n)) := by
  apply no_path _ (circle_cover odd)
  intro a b ne
  exact ⟨Circle.pairing a, Circle.pairing b, Circle.fixed_free odd a, Circle.fixed_free odd b,
    Circle.different odd ne, Circle.long_exists odd size ne⟩

#print axioms circle_no_path

omit [DecidableEq P] in
/-- Rotate each local frame so the proposed extending product uses the
first coordinate at every site. At least one overlap survives. -/
theorem no_extension (inv : ∀ i, Function.Involutive (m i))
    (size : Fintype.card P < Fintype.card V) (f : Frames m) :
    ∃ r, ∏ i, (f i).a r ≠ 0 := by
  classical
  by_contra fail
  have blocked (r : V) : ∃ i, (f i).a r = 0 := by
    by_contra h
    apply fail
    refine ⟨r,prod_ne_zero_iff.mpr ?_⟩
    exact fun i _ e => h ⟨i,e⟩
  choose site h using blocked
  have inj : Function.Injective site := by
    intro r s same
    by_contra ne
    exact ((f (site r)).no_repeat (inv (site r)) r s (Ne.symm ne)).1 (h r)
      (by rw [same]; exact h s)
  exact (not_le.mpr size) (Fintype.card_le_of_injective site inj)

theorem circle_unextendible {n : ℕ} [NeZero n] (f : Frames (@Circle.mate n)) :
    ∃ r, ∏ i, (f i).a r ≠ 0 := by
  exact no_extension Circle.pairing (by simp) f

#print axioms circle_unextendible
end ProductPath
