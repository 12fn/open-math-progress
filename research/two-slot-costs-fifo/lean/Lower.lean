import Base
import Mathlib.Data.Fintype.Basic

abbrev Name := Fin 3
abbrev Entry := Cache Name × Pot
abbrev Row := List Entry × ℕ × ℕ
abbrev Graph := List Row

def turn (a : Bool) : Name → Name :=
  fun i => if a then (if i=0 then 0 else if i=1 then 2 else 1) else (if i=0 then 2 else if i=1 then 1 else 0)
def pairMap {α β : Type} (f : α → β) (p : Cache α) : Cache β := (f p.1,f p.2)
def edge (t : Test) (ban a : Bool) (e f : Entry) (b : Bool) : Bool :=
  let d := bill e.1 2 b
  ( !ban || d != some true ) &&
    (act e.1 2 b == pairMap (turn a) f.1) &&
    bounds true t (some a) d e.2 f.2

def row (g : Graph) (i : ℕ) : Row := g.getD i ([],0,0)
def destination (r : Row) (a : Bool) := if a then r.2.2 else r.2.1
def allowed (ban : Bool) (m : ℕ) (word : ℕ → Bool) (i : ℕ) (a : Bool) := !ban || a == word (i%m)
def checkL (g : Graph) (t : Test) (ban : Bool) (m : ℕ) (word : ℕ → Bool) : Bool :=
  (0 < g.length) && (List.range g.length).all fun i =>
    let r := row g i
    (!r.1.isEmpty && r.1.all (fun e => e.1.1 != e.1.2)) &&
      [false,true].all fun a =>
        let j := destination r a
        !allowed ban m word i a || ((decide (j < g.length) && (!ban || (j%m == (i%m+1)%m))) &&
          (row g j).1.all fun f => r.1.any fun e => [false,true].any (edge t ban a e f))

theorem turn_inj (a : Bool) : Function.Injective (turn a) := by
  have h : ∀ i, turn a (turn a i) = i := by cases a <;> decide +kernel
  exact Function.LeftInverse.injective h

def cacheOf (l : Name → ℕ) : Cache ℕ := (l 0,l 1)
theorem next_cache (l : Name → ℕ) (hl : Function.Injective l) (a : Bool) :
    act (cacheOf l) (l 2) a = cacheOf (l ∘ turn a) := by
  have h : miss (cacheOf l) (l 2) = true := by
    simp [cacheOf,miss,hl.eq_iff]
  rw [act,if_pos h]
  cases a <;> rfl

theorem lift_step (l : Name → ℕ) (hl : Function.Injective l) (p : Cache Name) (b : Bool) :
    act (pairMap l p) (l 2) b = pairMap l (act p 2 b) ∧
    bill (pairMap l p) (l 2) b = bill p 2 b := by
  have h : miss (pairMap l p) (l 2) = miss p 2 := by simp [miss,pairMap,hl.eq_iff]
  unfold act bill
  rw [h]
  cases b <;> cases miss p 2 <;> exact ⟨rfl,rfl⟩

def InPhase {σ : Type} (A : Rule σ) (ban : Bool) (m : ℕ) (word : ℕ → Bool) (i : ℕ) (s : σ) :=
  ban = true → ∃ f : ℕ → σ, s = f (i%m) ∧
    ∀ k p x, miss p x = true → A (f k) p x = (word k, f ((k+1)%m))

variable {σ : Type} {A : Rule σ} {g : Graph} {m : ℕ} {word : ℕ → Bool} {t : Test} {ban : Bool}
  {w r : ℝ} {P : Pot → ℝ}

theorem force (ok : checkL g t ban m word = true) (fit : Sound t w r P true ban)
    (hw : 1 ≤ w) (n : ℕ) {i : ℕ} (hi : i < g.length) {s : σ} (hs : InPhase A ban m word i s)
    (l : Name → ℕ) (hl : Function.Injective l) :
    ∃ xs e c, e ∈ (row g i).1 ∧ Run w (pairMap l e.1) xs c ∧
    (n:ℝ) ≤ cost w A s (cacheOf l) xs ∧ r*c - cost w A s (cacheOf l) xs ≤ P e.2 := by
  induction n generalizing i s l with
  | zero =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)
    have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    obtain ⟨e,hEvidence⟩ : ∃ e, e ∈ (row g i).1 := by
      cases hEvidence : (row g i).1 with
      | nil => simp [hEvidence] at hn
      | cons e _ => exact ⟨e,by simp⟩
    exact ⟨[],e,0,hEvidence,.nil _,by simp [cost],by simpa [cost] using fit.1 e.2⟩
  | succ n ih =>
    let a := (A s (cacheOf l) (l 2)).1
    let s' := (A s (cacheOf l) (l 2)).2
    let j := destination (row g i) a
    have hm : miss (cacheOf l) (l 2) = true := by simp [cacheOf,miss,hl.eq_iff]
    have ha : allowed ban m word i a = true := by
      cases hb : ban
      · simp [allowed]
      obtain ⟨f,hf,h⟩ := hs hb
      simp [allowed,a,hf,h _ _ _ hm]
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)
    have hEvidence := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a (by cases a <;> simp)
    simp only [ha,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hEvidence
    have hj : j < g.length := hEvidence.1.1
    have hs' : InPhase A ban m word j s' := by
      intro hb
      obtain ⟨f,hf,h⟩ := hs hb
      have hj' : j%m = (i%m+1)%m := by simpa [hb,j] using hEvidence.1.2
      exact ⟨f,by simp [s',hf,h _ _ _ hm,hj'],h⟩
    obtain ⟨xs,z,c,hz,hc,hn,hr⟩ := ih hj hs' (l ∘ turn a) (hl.comp (turn_inj a))
    obtain ⟨e,ein,ee⟩ := List.any_eq_true.mp (List.all_eq_true.mp hEvidence.2 z hz)
    obtain ⟨b,_,eb⟩ := List.any_eq_true.mp ee
    simp only [edge,Bool.and_eq_true,beq_iff_eq] at eb
    have hd : ban = true → bill e.1 2 b ≠ some true := by
      intro hb
      simpa [hb] using eb.1.1
    have hp := fit.2 _ _ _ _ hd eb.2
    simp only [if_true] at hp
    obtain ⟨hmv,hbill⟩ := lift_step l hl e.1 b
    rw [eb.1.2] at hmv
    have hc' : Run w (act (pairMap l e.1) (l 2) b) xs c := by rw [hmv]; exact hc
    have ho : cost w A s (cacheOf l) (l 2 :: xs) =
        price w (some a) + cost w A s' (cacheOf (l ∘ turn a)) xs := by
      rw [cost,next_cache l hl,bill,if_pos hm]
    have h1 : 1 ≤ price w (some a) := by cases a <;> simp [price,hw]
    refine ⟨_,e,_,ein,Run.step b hc',?_,?_⟩
    · rw [ho,Nat.cast_succ]
      linarith
    · rw [ho,hbill]
      linarith

theorem bounded_pot {α : Type} (l : List α) (f : α → ℝ) :
    ∃ C : ℝ, ∀ a ∈ l, f a ≤ C := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨max (f a) C,?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · exact le_max_left _ _
    · exact le_trans (h b hm) (le_max_right _ _)

def triple (p : Cache ℕ) (i : Name) : ℕ :=
  if i=0 then p.1 else if i=1 then p.2 else p.1+p.2+1

theorem triple_inj {p : Cache ℕ} (hp : p.1 ≠ p.2) : Function.Injective (triple p) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [triple] <;> omega

theorem lower_bound (ok : checkL g t ban m word = true) (fit : Sound t w r P true ban)
    (hw : 1 ≤ w) {s : σ} {i : ℕ} (hi : i < g.length) (hs : InPhase A ban m word i s)
    {p : Cache ℕ} (hp : p.1 ≠ p.2) {z : ℝ} (comp : Comp w z A s p) : r ≤ z := by
  obtain ⟨hz,K,hK⟩ := comp
  obtain ⟨C,hC⟩ := bounded_pot (row g i).1 (fun e => P e.2)
  by_contra! h
  have hr : 0 < r := lt_of_le_of_lt hz h
  obtain ⟨n,hn⟩ := exists_nat_gt ((z*C+r*K)/(r-z))
  have hbig := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  obtain ⟨xs,e,c,hEvidence,hc,hlen,hgap⟩ := force ok fit hw n hi hs _ (triple_inj hp)
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i (List.mem_range.mpr hi)
  have hd := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2 e hEvidence
  have hd' : (pairMap (triple p) e.1).1 ≠ (pairMap (triple p) e.1).2 :=
    (triple_inj hp).ne (by simpa using hd)
  change (n:ℝ) ≤ cost w A s p xs at hlen
  change r*c - cost w A s p xs ≤ P e.2 at hgap
  have h1 := mul_le_mul_of_nonneg_left (hK _ _ _ hd' hc) hr.le
  have h2 := mul_le_mul_of_nonneg_left (le_trans hgap (hC e hEvidence)) hz
  have h3 := mul_le_mul_of_nonneg_left hlen (sub_nonneg.mpr h.le)
  linarith only [hbig,h1,h2,h3]
