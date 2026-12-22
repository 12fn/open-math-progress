import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Filter Topology

namespace Match
/- A first-step bound on P / (1-u)^s, where s is the number of sampled copies. -/
def Bound (P : ℝ → ℝ) (s : ℕ) (A K : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → u < 1 →
    A ≤ P u / (1-u)^s ∧ P u / (1-u)^s ≤ A + K*(1-u)^2

/- A law on events after conditioning on no sampled mutation.
   I indexes the locus and position in a group. J indexes all parental
   gamete-locus copies. Only elementary finite probability properties are used. -/
structure Step (Ω I J : Type) (q A R : ℝ) where
  prob : Set Ω → ℝ
  mono : ∀ E F, E ⊆ F → prob E ≤ prob F
  union_le : ∀ E F, prob (E ∪ F) ≤ prob E + prob F
  left : Ω → I → J
  right : Ω → I → J
  allowed : (I → I) → Prop
  allele : Ω → J → ℕ
  old : Ω → J → Prop
  fresh : ∀ w a b, a ≠ b → allele w a = allele w b → old w a
  cost : ∀ a b, prob {w | a ≠ b ∧ old w a ∧ old w b} ≤ q^2
  immediate : prob {w | ∃ f, allowed f ∧ ∀ i, left w i = right w (f i)} = A
  observed : prob {w | ∃ f, allowed f ∧ ∀ i,
              allele w (left w i) = allele w (right w (f i))} = R

theorem reduce {Ω I J : Type} {q A R : ℝ} (s : Step Ω I J q A R)
    (pairs : List (J × J)) (all : ∀ a b, (a,b) ∈ pairs) :
    A ≤ R ∧ R ≤ A + pairs.length*q^2 := by
  let E : Set Ω := {w | ∃ f, s.allowed f ∧ ∀ i, s.left w i = s.right w (f i)}
  let F : Set Ω := {w | ∃ f, s.allowed f ∧ ∀ i,
              s.allele w (s.left w i) = s.allele w (s.right w (f i))}
  let B := fun (p : J × J) => {w | p.1 ≠ p.2 ∧ s.old w p.1 ∧ s.old w p.2}
  let cover := fun l : List (J × J) => {w | w ∈ E ∨ ∃ p ∈ l, w ∈ B p}
  have upper : ∀ l : List (J × J), s.prob (cover l) ≤ A + l.length*q^2 := by
    intro l
    induction l with
    | nil =>
      have e : cover [] = E := by ext; simp [cover]
      rw [e, show s.prob E = A from s.immediate]
      simp
    | cons p l ih =>
      have e : cover (p::l) ⊆ cover l ∪ B p := by
        intro w hw
        rcases hw with he | ⟨z,hz,hb⟩
        · exact Or.inl (Or.inl he)
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr hb
        · exact Or.inl (Or.inr ⟨_,hz,hb⟩)
      refine (s.mono _ _ e).trans ((s.union_le _ _).trans ?_)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact add_le_add ih (s.cost p.1 p.2)
  have ef : E ⊆ F := by
    rintro w ⟨f,hf,h⟩
    exact ⟨f,hf,fun i => congrArg (s.allele w) (h i)⟩
  have fc : F ⊆ cover pairs := by
    rintro w ⟨f,hf,h⟩
    by_cases e : ∀ i, s.left w i = s.right w (f i)
    · exact Or.inl ⟨f,hf,e⟩
    obtain ⟨i,hi⟩ := not_forall.mp e
    exact Or.inr ⟨_,all (s.left w i) (s.right w (f i)),hi,
      s.fresh w _ _ hi (h i), s.fresh w _ _ (Ne.symm hi) (h i).symm⟩
  exact ⟨s.immediate.ge.trans ((s.mono _ _ ef).trans s.observed.le),
    s.observed.ge.trans ((s.mono _ _ fc).trans (upper pairs))⟩

theorem modelBound {Ω I J : Type} {P : ℝ → ℝ} {s : ℕ} {A : ℝ}
    (pairs : List (J × J)) (all : ∀ a b, (a,b) ∈ pairs)
    (step : ∀ u : ℝ, 0 < u → u < 1 →
      Step Ω I J (1-u) A (P u / (1-u)^s)) : Bound P s A pairs.length :=
  fun u h h' => reduce (step u h h') pairs all

theorem squeeze {P : ℝ → ℝ} {s : ℕ} {A K : ℝ} (h : Bound P s A K) :
    Tendsto (fun u => P u / (1-u)^s) (𝓝[<] (1:ℝ)) (𝓝 A) := by
  have upper : Tendsto (fun u : ℝ => A + K*(1-u)^2) (𝓝[<] (1:ℝ)) (𝓝 A) := by
    have t : Tendsto (fun u : ℝ => u) (𝓝[<] (1:ℝ)) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := A)).add
      ((tendsto_const_nhds (x := K)).mul (((tendsto_const_nhds (x := (1:ℝ))).sub t).pow 2))
  have e : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < u ∧ u < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))).and
      self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (e.mono fun u hu => (h u hu.1 hu.2).1) (e.mono fun u hu => (h u hu.1 hu.2).2)

theorem ratio {M U : ℝ → ℝ} {s : ℕ} {A B K J : ℝ}
    (hm : Bound M s A K) (hu : Bound U s B J) (hb : 0 < B) :
    Tendsto (fun u => M u / U u) (𝓝[<] (1:ℝ)) (𝓝 (A/B)) := by
  apply ((squeeze hm).div (squeeze hu) hb.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with u h
  have h1 : u < (1:ℝ) := h
  exact div_div_div_cancel_right₀ (pow_ne_zero s (sub_pos.mpr h1).ne') (M u) (U u)

noncomputable section
def hu (d : ℝ) := (d+3)/(4*d^2)
def hm (d : ℝ) := 1/(2*d)
def poly (d : ℝ) := 2*d^4 + 11*d^3 + 28*d^2 - 30*d + 5
def gu (d : ℝ) := poly d / (16*d^6)
def gm (d : ℝ) := (4*d+1)/(8*d^3)

def kernel (d : ℝ) :=
  let s := d*(d+3)
  let same := 2*s^2-((d+1)^4+d-1)
  let diff := s^2+(3*d)^2-(2*(d+1)^2+d-2)
  (d*same+2*d*(d-1)*diff)/(16*d^8)

theorem kernel_eq (d : ℝ) (hd : 0 < d) : kernel d = gu d := by
  unfold kernel gu poly
  dsimp
  field_simp
  ring

theorem h_limit (d : ℝ) (hd : 2 ≤ d) {M U : ℝ → ℝ} {K J : ℝ}
    (m : Bound M 4 (hm d) K) (u : Bound U 4 (hu d) J) :
    Tendsto (fun x => M x / U x) (𝓝[<] (1:ℝ)) (𝓝 (2*d/(d+3))) ∧
    2*d/(d+3) < 2 := by
  have h : 0 < d := by linarith
  have e : hm d / hu d = 2*d/(d+3) := by unfold hm hu; field_simp; norm_num
  exact ⟨e ▸ ratio m u (by unfold hu; positivity), (div_lt_iff₀ (by positivity)).2 (by linarith)⟩

theorem g_limit (d : ℝ) (hd : 4 ≤ d) {M U : ℝ → ℝ} {K J : ℝ}
    (m : Bound M 8 (gm d) K) (u : Bound U 8 (kernel d) J) :
    Tendsto (fun x => M x / U x) (𝓝[<] (1:ℝ)) (𝓝 (2*d^3*(4*d+1)/poly d)) ∧
    2*d^3*(4*d+1)/poly d < 4 := by
  have h : 0 < d := by linarith
  have h2 : 4*d ≤ d^2 := by nlinarith
  have h3 : 0 < d^3 := by positivity
  have gap : 2*d^3*(4*d+1) < 4*poly d := by unfold poly; linarith
  have hp : 0 < poly d := by linarith [show 0 < 2*d^3*(4*d+1) by positivity]
  rw [kernel_eq d h] at u
  have e : gm d / gu d = 2*d^3*(4*d+1)/poly d := by unfold gm gu; field_simp; norm_num
  exact ⟨e ▸ ratio m u (by unfold gu; positivity), (div_lt_iff₀ hp).2 gap⟩

theorem witnesses :
    hm 20000 / hu 20000 = 40000/20003 ∧
    gm 20000 / gu 20000 = 85334400000000000/21339200746626667 := by
  norm_num [hm, hu, gm, gu, poly]
#print axioms modelBound
#print axioms h_limit
#print axioms g_limit
#print axioms witnesses
end
end Match
