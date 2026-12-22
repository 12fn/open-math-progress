import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace ChannelOrder
noncomputable section

def M (p x y : ℝ) := (1-p)*x+p*y

lemma mono {t x y z w : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : x ≤ z) (j : y ≤ w) : M t x y ≤ M t z w :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left j ht)

def Conv (f : ℝ → ℝ) : Prop :=
  ∀ l p t : ℝ, 0 ≤ l → l ≤ p → p ≤ 1 → 0 ≤ t → t ≤ 1 →
    f (M t l p) ≤ M t (f l) (f p)

def Chord (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → M t (f 0 - c) (f 1) ≤ f t

lemma inner {u v : ℝ} (_hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hne : u ≠ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ v = M t u 1 := by
  have ha : 0 < 1-u := sub_pos.mpr (lt_of_le_of_ne (huv.trans hv) hne)
  refine ⟨(v-u)/(1-u), div_nonneg (by linarith) ha.le,
    (div_le_one ha).mpr (by linarith), ?_⟩
  unfold M
  field_simp
  ring

theorem chord_subinterval {f : ℝ → ℝ} {c l p t : ℝ}
    (hf : Conv f) (hc : Chord c f) (hl : 0 ≤ l) (hlp : l ≤ p)
    (hp : p ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    M t (f l - c) (f p) ≤ f (M t l p) := by
  let m := M t l p
  have hm : 0 ≤ m := by unfold m M; nlinarith
  have hmp : m ≤ p := by unfold m M; nlinarith
  let g := fun x : ℝ => f x - M x (f 0 - c) (f 1)
  have hgm : 0 ≤ g m := sub_nonneg.mpr (hc _ hm (hmp.trans hp))
  have hgl : g l ≤ c := by
    have h := hf 0 1 l le_rfl zero_le_one le_rfl hl (hlp.trans hp)
    simp only [M, mul_zero, mul_one, zero_add] at h
    have hz := hc 0 le_rfl zero_le_one
    unfold M at hz
    unfold g M
    nlinarith
  have hgp : g p ≤ g m := by
    by_cases e : m = 1
    · have ep : p = m := by linarith
      rw [ep]
    obtain ⟨s,hs,hs',eq⟩ := inner hm hmp hp e
    have h := hf m 1 s hm (hmp.trans hp) le_rfl hs hs'
    rw [← eq] at h
    have h' : g p ≤ (1-s)*g m := by
      unfold g
      rw [eq] at h ⊢
      unfold M at h ⊢
      linarith
    nlinarith
  have H := mono ht ht' (show g l - c ≤ g m by linarith) hgp
  unfold g m M at H
  unfold M
  linarith

theorem exchange {f g : ℝ → ℝ} {p q : ℝ} (hf : Conv f) (hg : Conv g)
    (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (he : M q (f 1) (g 1) ≤ g q) :
    M q (f p) (g p) ≤ M p (f q) (g q) := by
  by_cases e : q = 1
  · have ep : p = q := by linarith
    rw [ep]
  obtain ⟨t,ht,ht',eq⟩ := inner hq hqp hp e
  have hq' := hqp.trans hp
  rw [eq]
  refine (mono hq hq' (hf q 1 t hq hq' le_rfl ht ht')
    (hg q 1 t hq hq' le_rfl ht ht')).trans ?_
  have h := mul_le_mul_of_nonneg_left he ht
  unfold M at h ⊢
  linarith

theorem wait_endpoint {k c β u s f0 g0 f1 g1 fu gu fs gs : ℝ}
    (hk : c ≤ k) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hK : f1 = g0 - c) (h0 : g0-f0 ≤ k) (h1 : g1-f1 ≤ k)
    (hf : f0 ≤ fu) (hg : g0 ≤ gu) (hj : fs ≤ f1) (hi : gs ≤ g1) :
    c ≤ k*(1-β*(s-u)) + β*(M s fu gu - M u fs gs) := by
  have h := mono hs hs' (show g0-k ≤ fu by linarith) hg
  have h' := mono hu hu' hj (show gs ≤ f1+k by linarith)
  rw [hK] at h'
  have hh := mul_le_mul_of_nonneg_left (sub_le_sub h h') hb
  have he := mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hk)
  unfold M at hh ⊢
  linarith

theorem closure {f g : ℝ → ℝ} {c : ℝ}
    (hg : Chord c g) (hK : f 1 = g 0 - c)
    (hS : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → M t (f 0) (g 0) - c ≤ f t) :
    Chord c f ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 → M q (f 1) (g 1) ≤ g q := by
  constructor
  · intro t ht ht'
    rw [hK]
    have h := hS t ht ht'
    unfold M at h ⊢
    linarith
  · intro q hq hq'
    rw [hK]
    exact hg q hq hq'

theorem wait_chord {f g : ℝ → ℝ} {c β l p u r : ℝ}
    (hf : Conv f) (hg : Conv g) (hfc : Chord c f) (hgc : Chord c g)
    (hc : 0 ≤ c) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hl : 0 ≤ l) (hlp : l ≤ p) (hp : p ≤ 1) :
    Chord c (fun t => r + β * M u (f (M t l p)) (g (M t l p))) := by
  intro t ht ht'
  have H := mono hu hu' (chord_subinterval hf hfc hl hlp hp ht ht')
    (chord_subinterval hg hgc hl hlp hp ht ht')
  have H' := mul_le_mul_of_nonneg_left H hb
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hb')) hc
  have h0 : M 0 l p = l := by unfold M; ring
  have h1 : M 1 l p = p := by unfold M; ring
  simp only [h0, h1]
  unfold M at H' ⊢
  linarith

/-- Rows index the other hidden beliefs. A row whose bad value at
one exceeds direct probing must choose a positive competing probe q.
T denotes the row after that q has been replaced by a zero. -/
theorem endpoint_max {α : Type} {f g : α → ℝ → ℝ} {c : ℝ}
    (hc : ∀ S, Chord c (g S))
    (direct : ∀ S, g S 0 - c ≤ f S 1)
    (alt : ∀ S, g S 0 - c < f S 1 → ∃ (T : α) (q : ℝ), 0 < q ∧ q ≤ 1 ∧
      g S 0 = g T q ∧ f S 1 ≤ M q (f T 1) (g T 1) - c)
    (att : ∃ S, ∀ T, f T 1 - g T 0 ≤ f S 1 - g S 0) :
    ∀ S, f S 1 = g S 0 - c := by
  obtain ⟨S, top⟩ := att
  have h : f S 1 ≤ g S 0 - c := by
    by_contra! H
    obtain ⟨T, q, hq, le, eq, hT⟩ := alt S H
    have hc' := hc T q hq.le le
    have h1 := mul_le_mul_of_nonneg_left (top T) (sub_nonneg.mpr le)
    have h2 := mul_pos hq (sub_pos.mpr H)
    unfold M at hc' hT
    linarith
  exact fun T => le_antisymm (by linarith [top T]) (direct T)

theorem best_destination {α : Type} {f g : α → ℝ → ℝ} {c : ℝ}
    (hf : ∀ T, Conv (f T)) (hg : ∀ T, Conv (g T))
    (hc : ∀ T, Chord c (g T))
    (direct : ∀ S, g S 0 - c ≤ f S 1)
    (alt : ∀ S, g S 0 - c < f S 1 → ∃ (T : α) (q : ℝ), 0 < q ∧ q ≤ 1 ∧
      g S 0 = g T q ∧ f S 1 ≤ M q (f T 1) (g T 1) - c)
    (att : ∃ S, ∀ T, f T 1 - g T 0 ≤ f S 1 - g S 0)
    (T : α) {p q : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) :
    M q (f T p) (g T p) ≤ M p (f T q) (g T q) := by
  apply exchange (hf T) (hg T) hq hqp hp
  rw [endpoint_max hc direct alt att T]
  exact hc T q hq (hqp.trans hp)

#print axioms endpoint_max
#print axioms best_destination
#print axioms wait_chord
#print axioms chord_subinterval
#print axioms exchange
#print axioms wait_endpoint
#print axioms closure
end
end ChannelOrder
