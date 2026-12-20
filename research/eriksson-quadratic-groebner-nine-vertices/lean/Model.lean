import Comb
import Fork
import Split
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finsupp.Multiset

namespace Nine

abbrev Word9 := Fin 512
abbrev Raw := Multiset Word9

inductive Shape where
  | comb
  | fork
  | split
deriving DecidableEq

def cfg : Shape → List L
  | .comb => Comb.config
  | .fork => Fork.config
  | .split => Split.config

def edge (w : Word9) (parent child : ℕ) : V :=
  match w.val.testBit (8-parent), w.val.testBit (8-child) with
  | false, false => (1,0,0,0)
  | false, true  => (0,1,0,0)
  | true,  false => (0,0,1,0)
  | true,  true  => (0,0,0,1)

def column (T : Shape) (w : Word9) : V :=
  let p := match T with | .comb | .fork => 3 | .split => 2
  let q := match T with | .comb => 5 | .fork => 4 | .split => 3
  edge w 0 1 + edge w 0 2 + edge w 1 3 + edge w 1 4 + edge w p 5 +
    edge w p 6 + edge w q 7 + edge w q 8

def code (T : Shape) (w : Word9) : L :=
  ((cfg T).find? fun x => x.1 == column T w).getD ((0,0,0,0),0)

def rep (T : Shape) (x : L) : Word9 :=
  ((List.finRange 512).find? fun w => column T w == x.1).getD 0

def correct (T : Shape) : Bool :=
  ((List.finRange 512).all fun w => decide
    (code T w ∈ cfg T ∧ (code T w).1 = column T w ∧ 0 < (code T w).2)) &&
  ((cfg T).all fun x => code T (rep T x) == x)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem correct_all (T : Shape) : correct T = true := by
  cases T <;> decide +kernel

theorem code_info (T : Shape) (w : Word9) :
    code T w ∈ cfg T ∧ (code T w).1 = column T w ∧ 0 < (code T w).2 := by
  have h := (Bool.and_eq_true_iff.mp (correct_all T)).1
  exact of_decide_eq_true (List.all_eq_true.mp h w (List.mem_finRange w))

theorem code_rep (T : Shape) {x : L} (hx : x ∈ cfg T) : code T (rep T x) = x := by
  have h := (Bool.and_eq_true_iff.mp (correct_all T)).2
  exact beq_iff_eq.mp (List.all_eq_true.mp h x hx)

def exponent (T : Shape) (s : Raw) : V := (s.map (column T)).sum

def surcharge (T : Shape) (w : Word9) : ℤ := if rep T (code T w) = w then 0 else 1

def wt (T : Shape) (s : Raw) : ℤ :=
  weight (s.map (code T)) + (s.map (surcharge T)).sum

theorem code_image (T : Shape) (s : Raw) :
    image (s.map (code T)) = exponent T s := by
  unfold image exponent
  rw [Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun w _ => (code_info T w).2.1)

theorem mem_cfg (T : Shape) (s : Raw) : within (s.map (code T)) (cfg T) := by
  intro x hx
  obtain ⟨w,_,rfl⟩ := Multiset.mem_map.mp hx
  exact (code_info T w).1

theorem wt_add (T : Shape) (s t : Raw) : wt T (s+t) = wt T s + wt T t := by
  simp only [wt, Multiset.map_add, Multiset.sum_add, weight_add]
  ring

theorem base_le (T : Shape) (s : Raw) :
    weight (s.map (code T)) ≤ wt T s := by
  suffices 0 ≤ (s.map (surcharge T)).sum from le_add_of_nonneg_right this
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact add_nonneg (by unfold surcharge; split <;> decide) ih

theorem wt_nonneg (T : Shape) (s : Raw) : 0 ≤ wt T s := by
  apply le_trans _ (base_le T s)
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons w s ih =>
    rw [Multiset.map_cons, weight_cons]
    exact add_nonneg (code_info T w).2.2.le ih

def Canonical (T : Shape) (s : Raw) := ∀ w ∈ s, rep T (code T w) = w

theorem canon_weight {T : Shape} {s : Raw} (h : Canonical T s) :
    wt T s = weight (s.map (code T)) := by
  unfold wt
  suffices (s.map (surcharge T)).sum = 0 by rw [this,add_zero]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    unfold Canonical at h
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.map_cons, Multiset.sum_cons, ih h.2]
    simp [surcharge,h.1]

theorem canon_of_le {T : Shape} {s : Raw} (le : wt T s ≤ weight (s.map (code T))) :
    Canonical T s := by
  intro w hw
  obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem hw
  change wt T ({w}+r) ≤ _ at le
  rw [wt_add, Multiset.map_cons,weight_cons] at le
  by_contra h
  have he : wt T {w} = (code T w).2 + 1 := by simp [wt,weight,surcharge,h]
  have := base_le T r
  omega

theorem decode {T : Shape} {s : Raw} (h : Canonical T s) :
    (s.map (code T)).map (rep T) = s := by
  rw [Multiset.map_map]
  exact (Multiset.map_congr (g:=id) rfl h).trans (Multiset.map_id _)

theorem canon_rep (T : Shape) {x : L} (h : x ∈ cfg T) :
    wt T {rep T x} = x.2 ∧ exponent T {rep T x} = x.1 := by
  rw [← code_image]
  simp [wt, weight, image, surcharge, code_rep T h]

theorem min_all {T : Shape} {s : M} (h : within s (cfg T)) (hn : Normal (cfg T) s) :
    Minimum (cfg T) s := by
  cases T
  · exact Comb.normal_min h hn
  · exact Fork.normal_min h hn
  · exact Split.normal_min h hn

/-- The small leading divisor in the original 512-variable ring. -/
def HasMove (T : Shape) (s : Raw) :=
  ∃ u v : Raw, u ≤ s ∧ (u.card = 1 ∨ u.card = 2) ∧ v.card = u.card ∧
    exponent T u = exponent T v ∧ wt T v < wt T u

theorem has_move {T : Shape} {s t : Raw} (e : exponent T t = exponent T s)
    (le : wt T t ≤ wt T s) (ne : t ≠ s) : HasMove T s := by
  by_cases hs : Canonical T s
  · by_cases hn : Normal (cfg T) (s.map (code T))
    · rw [canon_weight hs] at le
      have eq := min_all (T:=T) (mem_cfg T s) hn _ (mem_cfg T t)
        (by rw [code_image,code_image,e]) ((base_le T t).trans le)
      have ht : Canonical T t := canon_of_le (by rw [eq]; exact le)
      exact (ne (by rw [← decode ht, ← decode hs, eq])).elim
    · unfold Normal at hn
      push Not at hn
      obtain ⟨x,y,sub,a,ha,b,hb,eq,lt⟩ := hn
      have hx := mem_cfg T s x (Multiset.mem_of_le sub (by simp))
      have hy := mem_cfg T s y (Multiset.mem_of_le sub (by simp))
      have sub' := Multiset.map_le_map (f:=rep T) sub
      rw [decode hs, Multiset.map_add, Multiset.map_singleton, Multiset.map_singleton] at sub'
      refine ⟨{rep T x}+{rep T y}, {rep T a}+{rep T b}, sub', by simp, by simp, ?_, ?_⟩
      · rw [← code_image, ← code_image]
        simp [code_rep T ha,code_rep T hb,code_rep T hx,code_rep T hy,image,eq]
      · rw [wt_add,wt_add,(canon_rep T ha).1,(canon_rep T hb).1,
            (canon_rep T hx).1,(canon_rep T hy).1]
        exact lt
  · unfold Canonical at hs
    push Not at hs
    obtain ⟨w,hw,he⟩ := hs
    refine ⟨{w},{rep T (code T w)}, Multiset.singleton_le.mpr hw,by simp,by simp,?_,?_⟩
    · rw [(canon_rep T (code_info T w).1).2,(code_info T w).2.1]
      simp [exponent]
    · rw [(canon_rep T (code_info T w).1).1]
      simp [wt,weight,surcharge,he]

end Nine
