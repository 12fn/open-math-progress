import Sides
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}

inductive ZigLine (E : Finset ℕ) (U i : ℕ) : ℕ → ℕ → Prop
  | first (h : UpCut U i) (he : joint i ∉ E) : ZigLine E U i 0 i
  | more {j k n v : ℕ} (earlier : ZigLine E U i n j) (step : Zig E U j v k) :
      ZigLine E U i (n+1) k

lemma ZigLine.ends (h : ZigLine E U i n k) :
    UpCut U i ∧ joint i ∉ E ∧ i ≤ k ∧ UpCut U k := by
  induction h with
  | first h he => exact ⟨h,he,le_rfl,h⟩
  | more _ s ih =>
    exact ⟨ih.1,ih.2.1,ih.2.2.1.trans (s.lt.trans s.gt).le,s.right⟩

lemma CutWalk.line_to (h : CutWalk X Y U t u) (hs : SafeSweep E U t u)
    (hk : t < k) (hku : k < u) (hup : UpCut U k)
    (hb : ∀ i, t < i → i < k → UpCut U i → joint (i+1) ∈ E) :
    ∃ i n, t < i ∧ ZigLine E U i n k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases he : joint k ∈ E
    · obtain ⟨j,v,hj,hz⟩ := h.extend hs hk hku hup he hb
      have hjk := hz.lt.trans hz.gt
      obtain ⟨i,n,hi,hline⟩ := ih j hjk hj (hjk.trans hku) hz.left
        (fun x ht hx => hb x ht (hx.trans hjk))
      exact ⟨i,n+1,hi,.more hline hz⟩
    exact ⟨k,0,hk,.first hup he⟩

structure CrossingLine (E : Finset ℕ) (U t u i n k : ℕ) : Prop where
  start : t < i
  stop : k < u
  line : ZigLine E U i n k
  final : joint (k+1) ∉ E

lemma CutWalk.line (h : CutWalk X Y U t u) (hs : SafeSweep E U t u) :
    ∃ i n k, CrossingLine E U t u i n k := by
  classical
  have hx := h.last_clean hs
  obtain ⟨hk,hku,hup,hc⟩ := Nat.find_spec hx
  have hb (i : ℕ) (hi : t < i) (hik : i < Nat.find hx) (hu : UpCut U i) :
      joint (i+1) ∈ E := by
    by_contra he
    exact hik.not_ge (Nat.find_min' hx ⟨hi,hik.trans hku,hu,he⟩)
  obtain ⟨i,n,hi,hl⟩ := h.line_to hs hk hku hup hb
  exact ⟨i,n,_,hi,hku,hl,hc⟩

lemma ZigLine.last (h : ZigLine E U i (n+1) k) :
    ∃ j v, ZigLine E U i n j ∧ Zig E U j v k := by
  cases h with
  | more h s => exact ⟨_,_,h,s⟩

lemma ZigLine.direct (h : ZigLine E U i 0 k) : i = k := by cases h; rfl

#print axioms CutWalk.line

lemma ZigLine.head (h : ZigLine E U i (n+1) k) :
    ∃ j v, Zig E U i v j ∧ j ≤ k := by
  induction n generalizing k with
  | zero =>
    obtain ⟨j,v,hj,hv⟩ := h.last
    rw [hj.direct]
    exact ⟨_,_,hv,le_rfl⟩
  | succ n ih =>
    obtain ⟨j,v,hj,hv⟩ := h.last
    obtain ⟨z,w,hz,hzj⟩ := ih hj
    exact ⟨z,w,hz,hzj.trans (hv.lt.trans hv.gt).le⟩

lemma UpCut.range (h : UpCut U i) (w : Ramp joint H₁ B)
    (hv : B ≤ V) (hvu : H₁ V ≤ U) :
    V < joint i ∧ joint (i+1) ≤ H₁ U ∧ joint (i+1) ≤ H₁ (joint i) := by
  have hj := joint_spec h.1
  have aux (x : ℕ) (hx : B ≤ x) (hle : joint i ≤ x) : joint (i+1) ≤ H₁ x := by
    have hu := w.bound _ hx i h.1 _ hj.2.1 hj.2.2.1 hle
    rw [h.2.2.2] at hu
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hu)
  have hg := lt_of_not_ge (fun he => h.2.2.1.not_ge ((aux V hv he).trans hvu))
  exact ⟨hg,aux U (hv.trans ((w.grows V).trans hvu)) h.2.1,aux _ (hv.trans hg.le) le_rfl⟩

lemma Zig.range (h : Zig E U i j k) (w : Ramp joint H₁ B)
    (hv : B ≤ V) (hvu : H₁ V ≤ U) :
    V < joint (j+1) ∧ joint (j+1) ≤ U ∧ U < joint j ∧ joint j ≤ H₁ U := by
  refine ⟨?_,h.center.2.2.1,h.center.2.1,?_⟩
  · rw [h.low _ le_rfl h.gt]
    exact (h.right.range w hv hvu).1
  rw [h.high _ h.lt le_rfl]
  exact (h.left.range w hv hvu).2.1

lemma Zig.order {i' j' k' : ℕ} (h : Zig E U i j k) (h' : Zig E U i' j' k')
    (ht : k < i') :
    (joint j = joint j' → joint (j+1) < joint i' ∧ joint (j+1) < joint (j'+1)) ∧
    (joint (j+1) = joint (j'+1) → joint (k+1) < joint j' ∧ joint (k+1) < joint (k'+1)) := by
  have h1 := h.gt
  have h2 := h'.lt
  have h3 := h'.gt
  constructor
  · intro he
    have hj := h.center.1
    have ha := joint_spec hj
    have hdp : joint j ∣ a (i'+1) := by
      rw [he,h'.high _ h'.lt le_rfl,h'.left.2.2.2]; exact dvd_mul_left _ _
    have hdq := ((joint_spec h'.center.1).2.2.2 : joint j' ∣ a (j'+1))
    rw [← he] at hdq
    have hu := (later_ge hj (by omega) ha.2.1 ha.2.2.1 hdp).lt_of_ne
      (a_ne_of_lt (Nat.succ_pos j) (by omega))
    have hv := (later_ge hj (by omega) ha.2.1 ha.2.2.1 hdq).lt_of_ne
      (a_ne_of_lt (Nat.succ_pos j) (by omega))
    rw [h.center.2.2.2,h'.left.2.2.2,← h'.high _ h'.lt le_rfl,← he,mul_comm (joint i')] at hu
    rw [h.center.2.2.2,h'.center.2.2.2,← he] at hv
    exact ⟨Nat.lt_of_mul_lt_mul_left hu,Nat.lt_of_mul_lt_mul_left hv⟩
  intro he
  rw [h.low _ le_rfl h.gt,h'.low _ le_rfl h'.gt] at he
  have hk := h.right.1
  have ha := joint_spec hk
  have hdp : joint k ∣ a (j'+1) := by
    rw [he,← h'.low _ le_rfl h'.gt,h'.center.2.2.2]; exact dvd_mul_left _ _
  have hdq := ((joint_spec h'.right.1).2.2.2 : joint k' ∣ a (k'+1))
  rw [← he] at hdq
  have hu := (later_ge hk (by omega) ha.2.1 ha.2.2.1 hdp).lt_of_ne
    (a_ne_of_lt (Nat.succ_pos k) (by omega))
  have hv := (later_ge hk (by omega) ha.2.1 ha.2.2.1 hdq).lt_of_ne
    (a_ne_of_lt (Nat.succ_pos k) (by omega))
  rw [h.right.2.2.2,h'.center.2.2.2,h'.low _ le_rfl h'.gt,← he,mul_comm (joint j')] at hu
  rw [h.right.2.2.2,h'.right.2.2.2,← he] at hv
  exact ⟨Nat.lt_of_mul_lt_mul_left hu,Nat.lt_of_mul_lt_mul_left hv⟩

#print axioms Zig.order
