import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic

namespace Nuts
open Matrix
variable {n : ℕ}
abbrev Rows (n : ℕ) := Fin n → List (Fin n)
abbrev ChemicalRows (G : Rows n) : Prop :=
  2 ≤ n ∧ ∀ i, (G i).Nodup ∧ i ∉ G i ∧ (G i).length ≤ 3 ∧ ∀ j ∈ G i, i ∈ G j

def Connected (G : Rows n) : Prop :=
  ∀ S : Fin n → Prop, (∃ i, S i) → (∀ i, S i → ∀ j ∈ G i, S j) → ∀ i, S i

noncomputable def A (G : Rows n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ∈ G i then 1 else 0

def Nut (G : Rows n) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, x i ≠ 0) ∧ (A G).mulVec x = 0 ∧
    ∀ z, (A G).mulVec z = 0 → ∃ c : ℝ, z = c • x

-- Integral witnesses for a spanning vector and the scaled left inverse
-- of A with one diagonal entry changed from 0 to 1.
abbrev LinearTest (G : Rows n) (x : Fin n → ℤ) (r : Fin n)
    (d : ℤ) (R : Fin n → Fin n → ℤ) : Prop :=
  d ≠ 0 ∧ ∀ i, x i ≠ 0 ∧ ((G i).map x).sum = 0 ∧
    ∀ j, ((G j).map (R i)).sum + (if j = r then R i r else 0) = if i = j then d else 0

theorem sparse (l : List (Fin n)) (h : l.Nodup) (f : Fin n → ℝ) :
    (∑ j, if j ∈ l then f j else 0) = (l.map f).sum := by
  rw [← Finset.sum_filter, ← List.sum_toFinset f h]
  congr 1
  ext
  simp

theorem row (G : Rows n) (h : ChemicalRows G) (y : Fin n → ℝ) (i : Fin n) :
    (A G).mulVec y i = ((G i).map y).sum := by
  simp only [mulVec, dotProduct, A, ite_mul, one_mul, zero_mul]
  exact sparse _ (h.2 i).1 _

theorem symmetric {G : Rows n} (h : ChemicalRows G) (i j : Fin n) :
    j ∈ G i ↔ i ∈ G j :=
  ⟨(h.2 i).2.2.2 j, (h.2 j).2.2.2 i⟩

theorem linear_sound (G : Rows n) (x : Fin n → ℤ) (r : Fin n)
    (d : ℤ) (R : Fin n → Fin n → ℤ) (h : ChemicalRows G)
    (p : LinearTest G x r d R) : Nut G := by
  let v : Fin n → ℝ := fun i => (x i : ℝ)
  have full (i) : v i ≠ 0 := Int.cast_ne_zero.mpr (p.2 i).1
  have null : (A G).mulVec v = 0 := by
    funext i
    rw [row G h]
    have q := congrArg (Int.cast : ℤ → ℝ) (p.2 i).2.1
    simpa [v, List.map_map, Function.comp_def] using q
  let B : Matrix (Fin n) (Fin n) ℝ := fun i j => (R i j : ℝ)
  let E : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = r ∧ j = r then 1 else 0
  have inv : B * (A G + E) = (d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [mul_add]
    ext i j
    have col : (B * A G) i j = ((G j).map (fun k => (R i k : ℝ))).sum := by
      rw [mul_apply, ← sparse _ (h.2 j).1]
      apply Finset.sum_congr rfl
      intro k _
      simp only [A, B, symmetric h k j, mul_ite, mul_one, mul_zero]
    have extra : (B * E) i j = if j = r then (R i r : ℝ) else 0 := by
      rw [mul_apply]
      by_cases hj : j = r <;> simp [E, B, hj]
    rw [Matrix.add_apply, col, extra, Matrix.smul_apply, Matrix.one_apply]
    have q := congrArg (Int.cast : ℤ → ℝ) ((p.2 i).2.2 j)
    simpa [List.map_map, Function.comp_def, smul_eq_mul, mul_ite, apply_ite Int.cast] using q
  refine ⟨v, full, null, ?_⟩
  intro z hz
  let c := z r / v r
  let w := z - c • v
  have wr : w r = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (z r) (full r)).symm
  have zero : (A G + E).mulVec w = 0 := by
    rw [add_mulVec]
    have aw : (A G).mulVec w = 0 := by
      simp [w, mulVec_sub, mulVec_smul, hz, null]
    rw [aw, zero_add]
    funext i
    by_cases hi : i = r <;> simp [mulVec, dotProduct, E, hi, wr]
  have cancel : (d : ℝ) • w = 0 := by
    have q := congrArg B.mulVec zero
    rwa [mulVec_mulVec, inv, smul_mulVec, one_mulVec, mulVec_zero] at q
  exact ⟨c, sub_eq_zero.mp ((smul_eq_zero.mp cancel).resolve_left (Int.cast_ne_zero.mpr p.1))⟩

theorem connected_of_nut {G : Rows n} (h : ChemicalRows G) (p : Nut G) : Connected G := by
  classical
  obtain ⟨x,full,null,unique⟩ := p
  intro S nonempty closed j
  obtain ⟨i,hi⟩ := nonempty
  let w : Fin n → ℝ := fun k => if S k then x k else 0
  have hzero : (A G).mulVec w = 0 := by
    funext k
    rw [row G h]
    by_cases hk : S k
    · have same : (G k).map w = (G k).map x :=
        List.map_congr_left (fun a ha => if_pos (closed k hk a ha))
      rw [same, ← row G h, null]
    · have same : (G k).map w = (G k).map (fun _ => (0:ℝ)) := by
        apply List.map_congr_left
        intro a ha
        exact if_neg (fun sat => hk (closed a sat k ((symmetric h k a).mp ha)))
      rw [same, List.sum_map_zero]
      rfl
  obtain ⟨c,hc⟩ := unique w hzero
  have hx := congrFun hc i
  simp [w,hi] at hx
  have hc1 : c = 1 := mul_right_cancel₀ (full i) (hx.symm.trans (one_mul _).symm)
  by_contra bad
  have hj := congrFun hc j
  simp [w,bad,hc1] at hj
  exact full j hj.symm

def next {k : ℕ} (i : Fin k) : Fin k :=
  if p : i.val+1 < k then ⟨i.val+1,p⟩ else ⟨0, Nat.zero_lt_of_lt i.isLt⟩

abbrev Circuit (G : Rows n) (k : ℕ) (c : Fin k → Fin n) : Prop :=
  3 ≤ k ∧ (∀ i, c (next i) ∈ G (c i)) ∧ ∀ i j, c i = c j → i = j

def Girth (G : Rows n) (s : ℕ) : Prop :=
  (∃ c, Circuit G s c) ∧ ∀ k c, Circuit G k c → s ≤ k

-- In G - u give a lower bound for the distances from v to every
-- other neighbour of u by a potential increasing at most one per step.
abbrev Potential (G : Rows n) (s : ℕ) (D : Fin n → Fin n → Fin n → ℕ) : Prop :=
  ∀ u, ∀ v ∈ G u, D u v v = 0 ∧ (∀ w ∈ G u, v ≠ w → s ≤ D u v w + 2) ∧
    ∀ a, a ≠ u → ∀ b ∈ G a, b ≠ u → D u v b ≤ D u v a + 1

theorem potential_sound {G : Rows n} (h : ChemicalRows G) {s : ℕ}
    {D : Fin n → Fin n → Fin n → ℕ} (p : Potential G s D) (k) (c) (cy : Circuit G k c) :
    s ≤ k := by
  obtain ⟨hk,step,inj⟩ := cy
  let x : Fin k := ⟨0,by omega⟩
  let y : Fin k := ⟨1,by omega⟩
  let z : Fin k := ⟨k-1,by omega⟩
  have first : next x = y := by simp [next,x,y,show 1 < k by omega]
  have last : next z = x := by simp [next,z,x,show k-1+1=k by omega]
  have start := step x
  have finish := step z
  rw [first] at start
  rw [last] at finish
  obtain ⟨base,bound,lip⟩ := p (c x) (c y) start
  have away (i : Fin k) (hi : 1 ≤ i.val) : c i ≠ c x :=
    fun e => by have := congrArg Fin.val (inj i x e); dsimp [x] at this; omega
  have path (m : ℕ) (hm : m+1 < k) :
      D (c x) (c y) (c ⟨m+1,hm⟩) ≤ m := by
    induction m with
    | zero => exact le_of_eq base
    | succ m ih =>
      let a : Fin k := ⟨m+1,by omega⟩
      let b : Fin k := ⟨m+2,hm⟩
      have edge := step a
      have e : next a = b := by simp [a,b,next,hm]
      rw [e] at edge
      exact (lip (c a) (away a (by simp [a])) (c b) edge
        (away b (by simp [b]))).trans (Nat.add_le_add_right (ih (by omega)) 1)
  have distinct : c y ≠ c z := by
    intro e
    have eq := congrArg Fin.val (inj y z e)
    dsimp [y,z] at eq
    omega
  have lower := bound (c z) ((symmetric h (c z) (c x)).mp finish) distinct
  have upper := path (k-2) (by omega)
  have idx : (⟨k-2+1,by omega⟩ : Fin k) = z := Fin.ext (by dsimp [z]; omega)
  rw [idx] at upper
  omega

def Iso (G H : Rows n) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i j, j ∈ G i ↔ e j ∈ H (e i)

-- A short isomorphism invariant. No converse implication is used.
def colour (G : Rows n) : ℕ → Fin n → ℕ
| 0, _ => 1
| k+1, i => (23 * colour G k i + ((G i).map (fun j => (colour G k j)^2)).sum) % 1000000007

def tag (G : Rows n) : ℕ :=
  ((List.finRange n).map (fun i => (colour G 4 i)^2)).sum

theorem tag_iso {G H : Rows n} (g : ChemicalRows G) (h : ChemicalRows H) (p : Iso G H) :
    tag G = tag H := by
  obtain ⟨e,he⟩ := p
  have invariant (k) (i) : colour G k i = colour H k (e i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [colour, colour, ih i, ← List.sum_toFinset _ (g.2 i).1,
        ← List.sum_toFinset _ (h.2 (e i)).1]
      congr 2
      exact Finset.sum_equiv e (by simpa only [List.mem_toFinset] using he i)
        (by intro j _; rw [ih])
  unfold tag
  rw [← List.sum_toFinset _ (List.nodup_finRange n), ← List.sum_toFinset _ (List.nodup_finRange n)]
  exact Finset.sum_equiv e (by simp) (by intro i _; rw [invariant])

def Good (s : ℕ) (G : Rows n) : Prop :=
  ChemicalRows G ∧ Connected G ∧ Nut G ∧ Girth G s

theorem certified {G : Rows n} {s : ℕ} {x : Fin n → ℤ} {r : Fin n}
    {d : ℤ} {R : Fin n → Fin n → ℤ} {D : Fin n → Fin n → Fin n → ℕ} {c : Fin s → Fin n}
    (h : ChemicalRows G) (p : LinearTest G x r d R) (q : Potential G s D)
    (cycle : Circuit G s c) : Good s G := by
  have nut := linear_sound G x r d R h p
  exact ⟨h, connected_of_nut h nut, nut, ⟨c, cycle⟩, potential_sound h q⟩

def AtLeast (n s count : ℕ) : Prop :=
  ∃ L : List (Rows n), L.length = count ∧ (∀ G ∈ L, Good s G) ∧
    L.Pairwise (fun G H => ¬ Iso G H)

theorem lower {L : List (Rows n)} {s count : ℕ} (len : L.length = count)
    (all : ∀ G ∈ L, Good s G) (unique : (L.map tag).Nodup) : AtLeast n s count := by
  refine ⟨L,len,all,?_⟩
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at unique
  exact unique.imp_of_mem fun {_ _} hg hh ne iso =>
    ne (tag_iso (all _ hg).1 (all _ hh).1 iso)

-- Lower bounds in the cumulative convention of the House of Graphs.
def Threshold (n s count : ℕ) : Prop :=
  ∃ L : List (Rows n), L.length = count ∧
    (∀ G ∈ L, ∃ k, s ≤ k ∧ Good k G) ∧ L.Pairwise (fun G H => ¬ Iso G H)

theorem cumulative {s t a b : ℕ} (lt : s < t)
    (p : AtLeast n s a) (q : AtLeast n t b) :
    Threshold n s (a + b) ∧ Threshold n t b := by
  obtain ⟨L,hl,gl,pl⟩ := p
  obtain ⟨M,hm,gm,pm⟩ := q
  refine ⟨⟨L ++ M, by rw [List.length_append,hl,hm], ?_, ?_⟩,
    M,hm,fun G h => ⟨t,le_rfl,gm G h⟩,pm⟩
  · intro G h
    rcases List.mem_append.mp h with h|h
    · exact ⟨s,le_rfl,gl G h⟩
    · exact ⟨t,lt.le,gm G h⟩
  · apply List.pairwise_append.mpr
    refine ⟨pl,pm,?_⟩
    intro G h H k iso
    obtain ⟨e,adj⟩ := iso
    obtain ⟨c,len,step,inj⟩ := (gl G h).2.2.2.1
    have mapped : Circuit H s (e ∘ c) :=
      ⟨len, fun i => (adj _ _).mp (step i), fun i j eq => inj i j (e.injective eq)⟩
    exact (Nat.not_le_of_lt lt) ((gm H k).2.2.2.2 s _ mapped)

end Nuts
