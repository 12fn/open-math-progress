import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Index zero denotes the first marginal. At index j+1 use
   the j-th free cumulative probability (numbering from zero). -/
namespace Grid
noncomputable section

def mix (q a b : ℝ) := (1-q)*b + q*a

lemma between {q a b : ℝ} (h : b ≤ a) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    b ≤ mix q a b ∧ mix q a b ≤ a := by
  unfold mix
  constructor <;> nlinarith

lemma stable {q Q a A b B e t : ℝ}
    (ha : a ≤ A ∧ A ≤ a+e) (hb : b ≤ B ∧ B ≤ b+e)
    (hg : 0 ≤ a-b ∧ a-b ≤ 1)
    (hp : 0 ≤ q ∧ q ≤ Q ∧ Q ≤ 1 ∧ Q ≤ q+t) :
    mix q a b ≤ mix Q A B ∧ mix Q A B ≤ mix q a b + (e+t) := by
  obtain ⟨ha, ha'⟩ := ha
  obtain ⟨hb, hb'⟩ := hb
  obtain ⟨hg, hg'⟩ := hg
  obtain ⟨hq, hQ, h1, h2⟩ := hp
  have hz : 0 ≤ Q := hq.trans hQ
  have hy := sub_nonneg.mpr h1
  have hl := mul_nonneg (sub_nonneg.mpr hQ) hg
  have hu := mul_le_mul_of_nonneg_left hg' (sub_nonneg.mpr hQ)
  unfold mix
  constructor
  · linarith [mul_le_mul_of_nonneg_left ha hz, mul_le_mul_of_nonneg_left hb hy]
  · linarith [mul_le_mul_of_nonneg_left ha' hz, mul_le_mul_of_nonneg_left hb' hy]

abbrev Row := ℕ → ℝ

def Ordered (a : Row) :=
  (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ ∀ i, a (i+1) ≤ a i

def step (a q : Row) : Row
  | 0 => 1
  | i+1 => mix (q i) (a i) (a (i+1))

def seed : Row
  | 0 => 1
  | _+1 => 0

lemma ordered {a q : Row} (ha : Ordered a) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    Ordered (step a q) := by
  have h (i) := between (ha.2 i) (hq i).1 (hq i).2
  constructor
  · intro i
    cases i with
    | zero => simp [step]
    | succ i => exact ⟨(ha.1 _).1.trans (h i).1, (h i).2.trans (ha.1 _).2⟩
  · intro i
    cases i with
    | zero => exact (h 0).2.trans (ha.1 0).2
    | succ i => exact (h (i+1)).2.trans (h i).1

def Raises (t : ℝ) (q Q : Row) :=
  ∀ i, 0 ≤ q i ∧ q i ≤ Q i ∧ Q i ≤ 1 ∧ Q i ≤ q i+t

def Close (e : ℝ) (a A : Row) := ∀ i, a i ≤ A i ∧ A i ≤ a i+e

lemma path {qs Qs : List Row} {t : ℝ} (ht : 0 ≤ t)
    (h : List.Forall₂ (Raises t) qs Qs)
    {a A : Row} {e : ℝ} (ha : Ordered a) (he : 0 ≤ e) (hc : Close e a A) :
    Close (e+qs.length*t) (qs.foldl step a) (Qs.foldl step A) := by
  induction h generalizing a A e with
  | nil => simpa
  | @cons q Q qs Qs hp _ ih =>
    have hq (i) : 0 ≤ q i ∧ q i ≤ 1 :=
      ⟨(hp i).1, (hp i).2.1.trans (hp i).2.2.1⟩
    have hnext : Close (e+t) (step a q) (step A Q) := by
      intro i
      cases i with
      | zero => simp [step, add_nonneg he ht]
      | succ i =>
        exact stable (hc i) (hc (i+1)) ⟨sub_nonneg.mpr (ha.2 i),
          by linarith [(ha.1 i).2, (ha.1 (i+1)).1]⟩ (hp i)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one,
      show e+(qs.length+1:ℝ)*t = (e+t)+qs.length*t by ring]
    exact ih (ordered ha hq) (add_nonneg he ht) hnext

theorem online {qs Qs : List Row} {t : ℝ} (ht : 0 ≤ t)
    (h : List.Forall₂ (Raises t) qs Qs) (k : ℕ) :
    (∑ i ∈ Finset.range k, Qs.foldl step seed i) ≤
    (∑ i ∈ Finset.range k, qs.foldl step seed i) + k*(qs.length*t) := by
  have ho : Ordered seed := by
    constructor <;> intro i <;> cases i <;> simp [seed]
  have hh := path ht h ho (le_refl (0 : ℝ)) (A := seed) (by intro i; simp)
  simp only [zero_add] at hh
  have hsum := Finset.sum_le_sum (s := Finset.range k) fun i _ => (hh i).2
  simpa [Finset.sum_add_distrib] using hsum

/-- A raised draw cannot have a later label in the common uniform coupling. -/
theorem label {q Q a A : Row} {u e : ℝ} {i j : ℕ}
    (hr : ∀ n, q n ≤ Q n) (hi : u ≤ q i) (hj : ∀ n < j, Q n < u)
    (ha : Ordered a) (hc : Close e a A) : a i ≤ A j := by
  have hji : j ≤ i := le_of_not_gt fun h => (hj i h).not_ge (hi.trans (hr i))
  exact ((antitone_nat_of_succ_le ha.2) hji).trans (hc j).1

/-- Local rounding to adjacent thresholds l,h keeps the Bellman
    increment at any threshold outside the open interval. -/
theorem endpoints {l h b p : ℝ} (hl : l ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : b ≤ l ∨ h ≤ b) :
    max (mix p h l - b) 0 = mix p (max (h-b) 0) (max (l-b) 0) := by
  obtain ⟨hx, hy⟩ := between hl hp hp'
  cases hb with
  | inl hbl =>
    rw [max_eq_left (sub_nonneg.mpr (hbl.trans hx)),
        max_eq_left (sub_nonneg.mpr (hbl.trans hl)), max_eq_left (sub_nonneg.mpr hbl)]
    unfold mix
    ring
  | inr hhb =>
    rw [max_eq_right (sub_nonpos.mpr (hy.trans hhb)),
        max_eq_right (sub_nonpos.mpr hhb), max_eq_right (sub_nonpos.mpr (hl.trans hhb))]
    simp [mix]

theorem offline_endpoints (l h b : ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    max (mix p h l) b ≤ mix p (max h b) (max l b) := by
  have h1 := sub_nonneg.mpr hp'
  unfold mix
  refine max_le ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
  · linarith [mul_le_mul_of_nonneg_left (le_max_right h b) hp,
      mul_le_mul_of_nonneg_left (le_max_right l b) h1]

theorem grid_bound {A D A' D' d : ℝ} (ha : 0 ≤ A) (hd : 1 ≤ D)
    (hd' : D ≤ D') (ha' : A' ≤ A+d) (he : 0 ≤ d) :
    A'/D' ≤ A/D+d := by
  have h : 0 < D := by linarith
  have h' := h.trans_le hd'
  calc
    _ ≤ (A+d)/D := ((div_le_div_of_nonneg_right ha' h'.le).trans (div_le_div_of_nonneg_left (add_nonneg ha he) h hd'))
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add le_rfl (div_le_self he hd)

/-- j is the terminal probability, s is the expected displaced offer. -/
theorem finite_bound {A D P s j : ℝ}
    (ha : 0 ≤ A) (hp : 0 < P) (h : A ≤ P) (hd : 1 ≤ D)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hj : 0 ≤ j) (he : P = D - j*s) :
    A/D ≤ A/P ∧ A/P ≤ A/D+j := by
  have hz : 0 < D := by linarith
  constructor
  · exact div_le_div_of_nonneg_left ha hp (by nlinarith)
  · have hsj : j*s ≤ j := by nlinarith
    have aux := mul_le_mul_of_nonneg_left hd (mul_nonneg hp.le hj)
    have h1 := mul_le_mul_of_nonneg_left hsj hp.le
    have h2 := mul_le_mul_of_nonneg_right h (mul_nonneg hj hs)
    field_simp
    linarith [congrArg (fun x => A*x) he]

theorem enclosure {e r b g w d j : ℝ}
    (h1 : r ≤ b) (h2 : b ≤ r+3*e/8) (h3 : g-d ≤ b) (h4 : b ≤ g)
    (h5 : g ≤ w) (h6 : w ≤ g+j) (hd : d ≤ e/4) (hj : j ≤ e/4) (hr : 0 ≤ r) :
    max 0 (g-d-3*e/8) ≤ r ∧ r ≤ w ∧ w-max 0 (g-d-3*e/8) ≤ 7*e/8 := by
  refine ⟨max_le hr (by linarith), by linarith, ?_⟩
  linarith [le_max_right (0:ℝ) (g-d-3*e/8)]

#print axioms online
#print axioms label
#print axioms endpoints
#print axioms offline_endpoints
#print axioms grid_bound
#print axioms finite_bound
#print axioms enclosure
end
end Grid
