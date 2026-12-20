import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Allocation inequalities for balls with two destinations and a skip option. -/
open Filter Topology
namespace Allocation
variable {I : Type} [DecidableEq I]
abbrev Load (I : Type) := I → ℕ
abbrev W (I : Type) := Load I → ℝ
abbrev Boxes (I : Type) := List (I × I)

def bump (i : I) (x : Load I) : Load I := fun j => if i = j then x j + 1 else x j
@[simp] lemma bump_self (i : I) (x : Load I) : bump i x i = x i + 1 := by simp [bump]
@[simp] lemma bump_ne {i j : I} (h : i ≠ j) (x : Load I) : bump i x j = x j := by simp [bump,h]

def S (i : I) (f : W I) : W I := fun x => f (bump i x)
def A (p : I × I) (f : W I) : W I := f + S p.1 f + S p.2 f
lemma ss (i j : I) (f : W I) : S i (S j f) = S j (S i f) := by
  funext x
  apply congrArg f
  funext u
  by_cases h : i = u <;> by_cases g : j = u <;> simp [bump,h,g]

lemma sa (i : I) (p : I × I) (f : W I) : S i (A p f) = A p (S i f) := by
  unfold A
  rw [ss p.1 i, ss p.2 i]
  rfl

lemma aa (p q : I × I) (f : W I) : A p (A q f) = A q (A p f) := by
  change A q f + S p.1 (A q f) + S p.2 (A q f) = _
  rw [sa,sa]
  funext x
  simp only [A,S,Pi.add_apply]
  ring

def Z : Boxes I → W I → ℝ
| [], f => f 0
| p::l, f => Z l (A p f)

lemma za (l : Boxes I) (p : I × I) (f : W I) :
    Z l (A p f) = Z l f + Z l (S p.1 f) + Z l (S p.2 f) := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih => rw [Z, aa, ih, Z, Z, Z, sa, sa]

lemma zadd (l : Boxes I) (f g : W I) : Z l (f + g) = Z l f + Z l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons p l ih =>
    have e : A p (f + g) = A p f + A p g := by
      funext x
      simp only [A,S,Pi.add_apply]
      ring
    rw [Z,e,ih]; rfl

lemma zscale (l : Boxes I) (c : ℝ) (f : W I) : Z l (c • f) = c * Z l f := by
  induction l generalizing f with
  | nil => rfl
  | cons p l ih =>
    have e : A p (c • f) = c • (A p f) := by
      funext x
      simp only [A,S,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [Z,e,ih]; rfl

lemma zmono (l : Boxes I) (f g : W I)
    (h : ∀ x : Load I, (∀ i, x i ≤ l.length) → f x ≤ g x) : Z l f ≤ Z l g := by
  induction l generalizing f g with
  | nil => exact h 0 (fun _ => Nat.zero_le _)
  | cons p l ih =>
    rw [Z,Z]
    apply ih
    intro x hx
    have b (i j : I) : bump i x j ≤ (p::l).length := by
      specialize hx j
      simp only [bump,List.length_cons]
      split <;> omega
    exact add_le_add (add_le_add (h x (fun i => Nat.le_succ_of_le (hx i))) (h _ (b _))) (h _ (b _))

lemma znonneg (l : Boxes I) {f : W I} (h : ∀ x, 0 ≤ f x) : 0 ≤ Z l f := by
  have e := zmono l ((0:ℝ) • f) f (fun x _ => by simpa using h x)
  rwa [zscale,zero_mul] at e

def Good (f : W I) : Prop := (∀ x, 0 < f x) ∧
  ∀ i, ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Antitone r ∧ ∀ x, S i f x = r (x i) * f x

def NC (l : Boxes I) (f : W I) : Prop :=
  ∀ i j, Z l (S j (S i f)) * Z l f ≤ Z l (S i f) * Z l (S j f)

def cut (i : I) (k : ℕ) (f : W I) : W I := fun x => if x i = k then f x else 0

def taper (i : I) (k : ℕ) (f : W I) (t : ℝ) : W I :=
  fun x => f x * t ^ ((k - x i) + (x i - k))

lemma good_taper {f : W I} (hf : Good f) (i : I) (k : ℕ) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    Good (taper i k f t) := by
  refine ⟨fun x => mul_pos (hf.1 x) (pow_pos ht _), ?_⟩
  intro j
  obtain ⟨r,hr,ha,hs⟩ := hf.2 j
  by_cases h : j = i
  · subst j
    let b : ℕ → ℝ := fun n => if n < k then t⁻¹ else t
    have bp : ∀ n, 0 < b n := fun n => by dsimp [b]; split <;> positivity
    have ba : Antitone b := by
      intro m n h
      simp only [b]
      split <;> split <;> first | exact le_rfl | omega | exact hu.trans (one_le_inv₀ ht |>.mpr hu)
    refine ⟨fun n => r n * b n, fun n => mul_pos (hr n) (bp n),
      fun m n h => mul_le_mul (ha h) (ba h) (bp _).le (hr _).le, ?_⟩
    intro x
    have he : f (bump i x) = r (x i) * f x := hs x
    simp only [S,taper,bump_self,he,b]
    split
    · have ee : k - x i + (x i - k) = k - (x i+1) + (x i+1-k) + 1 := by omega
      rw [ee,pow_succ]
      field_simp
    · have ee : k - (x i+1) + (x i+1-k) = k - x i + (x i-k) + 1 := by omega
      rw [ee,pow_succ]
      ring
  · refine ⟨r,hr,ha, fun x => ?_⟩
    have he : f (bump j x) = r (x j) * f x := hs x
    simp only [S,taper, bump_ne h, he,mul_assoc]

lemma zcont (l : Boxes I) (g : ℝ → W I) (h : ∀ x, Continuous (fun t => g t x)) :
    Continuous (fun t => Z l (g t)) := by
  induction l generalizing g with
  | nil => exact h 0
  | cons p l ih => exact ih (fun t => A p (g t)) (fun x => ((h x).add (h _)).add (h _))

lemma nc_cut {l : Boxes I} (ih : ∀ g : W I, Good g → NC l g)
    {f : W I} (hf : Good f) (i : I) (k : ℕ) : NC l (cut i k f) := by
  have h0 : taper i k f 0 = cut i k f := by
    funext x
    by_cases h : x i = k
    · simp [taper,cut,h]
    · have hh : k - x i + (x i - k) ≠ 0 := by omega
      simp [taper,cut, h,zero_pow hh]
  rw [← h0]
  intro a b
  have hc (x : Load I) : Continuous (fun t => taper i k f t x) :=
    continuous_const.mul (continuous_id.pow _)
  have ct (g : ℝ → W I) (ch : ∀ x, Continuous (fun t => g t x)) :
      Tendsto (fun t => Z l (g t)) (𝓝[>] (0:ℝ)) (𝓝 (Z l (g 0))) :=
    (zcont l g ch).continuousWithinAt
  apply le_of_tendsto_of_tendsto
    ((ct (fun t => S b (S a (taper i k f t))) (fun _ => hc _)).mul (ct _ hc))
    ((ct (fun t => S a (taper i k f t)) (fun _ => hc _)).mul
     (ct (fun t => S b (taper i k f t)) (fun _ => hc _)))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
  exact ih _ (good_taper hf i k ht (le_of_lt hu)) a b

def D (i : I) : Boxes I → List (Boxes I)
| [] => []
| p::l => (if p.1 = i then [l] else []) ++ (if p.2 = i then [l] else []) ++
           (D i l).map (p :: ·)

lemma dmem {l m : Boxes I} {i : I} (h : m ∈ D i l) :
    m.length < l.length ∧ ∃ p, ∀ f, Z l f = Z m (A p f) := by
  induction l generalizing m with
  | nil => simp [D] at h
  | cons p l ih =>
    have h0 : m = l ∨ ∃ r ∈ D i l, p::r = m := by
      simp only [D,List.mem_append,List.mem_map] at h
      split at h <;> split at h <;> simp_all only [List.mem_singleton,List.not_mem_nil, or_self,
        false_or,or_false] ; tauto
    rcases h0 with rfl|⟨r,hr,rfl⟩
    · exact ⟨by simp, p, fun _ => rfl⟩
    obtain ⟨hl,q,hq⟩ := ih hr
    exact ⟨by simpa using hl,q,fun f => by rw [Z,Z,hq,aa]⟩

def mark (i : I) (f : W I) : W I := fun x => (x i : ℝ) * f x

lemma mark_shift (i j : I) (f : W I) :
    S j (mark i f) = mark i (S j f) + (if j = i then S i f else 0) := by
  funext x
  by_cases h : j = i
  · subst j
    simp [S,mark,add_mul]
  · simp [S,mark,h]

lemma zzero (l : Boxes I) : Z l 0 = 0 := by
  simpa using zscale l 0 0

lemma marking (i : I) (l : Boxes I) (f : W I) :
    Z l (mark i f) = ((D i l).map (fun m => Z m (S i f))).sum := by
  induction l generalizing f with
  | nil => simp [mark,Z,D]
  | cons p l ih =>
    have e : A p (mark i f) = (if p.1 = i then S i f else 0) +
        (if p.2 = i then S i f else 0) + mark i (A p f) := by
      unfold A
      rw [mark_shift,mark_shift]
      funext x
      simp only [Pi.add_apply,mark]
      ring
    rw [Z,e,zadd,zadd,ih,sa]
    simp only [D,List.map_append,List.sum_append,List.map_map,Function.comp_def,Z]
    split <;> split <;> simp [zzero]

omit [DecidableEq I] in
lemma mark_cut (i : I) (k : ℕ) (f : W I) : mark i (cut i k f) = (k:ℝ) • cut i k f := by
  funext x
  simp only [mark,cut,Pi.smul_apply,smul_eq_mul]
  split <;> simp_all

lemma s_cut {i : I} {f : W I} {r : ℕ → ℝ} (h : ∀ x, S i f x = r (x i) * f x) (k : ℕ) :
    S i (cut i (k+1) f) = r k • cut i k f := by
  funext x
  have e : f (bump i x) = r (x i) * f x := h x
  simp only [S,cut,Pi.smul_apply,smul_eq_mul,bump_self,Nat.succ.injEq,e]
  split <;> simp_all

lemma count_marked {i : I} {f : W I} {r : ℕ → ℝ} (h : ∀ x, S i f x = r (x i) * f x)
    (l : Boxes I) (k : ℕ) :
    ((k:ℝ)+1)*Z l (cut i (k+1) f) =
    r k * ((D i l).map (fun m => Z m (cut i k f))).sum := by
  have e := marking i l (cut i (k+1) f)
  simp only [mark_cut,zscale,Nat.cast_add,Nat.cast_one,s_cut h,List.sum_map_mul_left] at e
  exact e

lemma count_aug {i : I} {f : W I} {r : ℕ → ℝ} (h : ∀ x, S i f x = r (x i) * f x)
    (hp : ∀ x, 0 < f x) (l : Boxes I) (j : I) (k : ℕ) :
    r k * ((D i l).map (fun m => Z m (S j (cut i k f)))).sum ≤
    ((k:ℝ)+1)*Z l (S j (cut i (k+1) f)) := by
    have e : Z l (mark i (S j (cut i (k+1) f))) ≤ Z l (S j (mark i (cut i (k+1) f))) := by
      rw [mark_shift,zadd]
      apply le_add_of_nonneg_right
      split
      · exact znonneg _ (fun x => by unfold S cut; split; exact (hp _).le; exact le_rfl)
      · exact (zzero _).symm.le
    rw [marking,mark_cut] at e
    have sm (c : ℝ) (g : W I) : S j (c • g) = c • S j g := rfl
    simp only [ss i j,s_cut h,sm,zscale,List.sum_map_mul_left,Nat.cast_add,Nat.cast_one] at e
    exact e



lemma side {l m : Boxes I} {i : I} (hm : m ∈ D i l)
    {g : W I} (h : NC m g) (j : I) :
    Z l (S j g) * Z m g ≤ Z m (S j g) * Z l g := by
  obtain ⟨_,p,hp⟩ := dmem hm
  rw [hp,hp,za,za,add_mul,add_mul,mul_add,mul_add]
  exact add_le_add (add_le_add le_rfl (h j p.1)) (h j p.2)

lemma cup {f : W I} (hf : Good f) (i : I) (k : ℕ) (x : Load I) : 0 ≤ cut i k f x := by
  unfold cut
  split
  · exact (hf.1 _).le
  · exact le_rfl

lemma supported {f : W I} (hf : Good f) (l : Boxes I) (i : I) (k : ℕ)
    (h : Z l (cut i k f) ≤ 0) : Z l (cut i (k+1) f) ≤ 0 := by
  obtain ⟨r,hr,_,hs⟩ := hf.2 i
  apply nonpos_of_mul_nonpos_right _ (show 0 < (k:ℝ)+1 by positivity)
  rw [count_marked hs]
  apply mul_nonpos_of_nonneg_of_nonpos (hr k).le
  have e : ((D i l).map (fun m => Z m (cut i k f))).sum ≤
      ((D i l).map (fun _ => (0:ℝ))).sum := by
    apply List.sum_le_sum
    intro m hm
    obtain ⟨_,p,hp⟩ := dmem hm
    rw [hp,za] at h
    exact le_trans (le_add_of_nonneg_right
      (znonneg _ (f := S p.1 (cut i k f)) (fun _ => cup hf _ _ _))) <|
      le_trans (le_add_of_nonneg_right
        (znonneg _ (f := S p.2 (cut i k f)) (fun _ => cup hf _ _ _))) h
  simpa using e

lemma adjacent {l : Boxes I} (ih : ∀ m : Boxes I, m.length < l.length →
    ∀ g, Good g → NC m g) {f : W I} (hf : Good f) (i j : I) (k : ℕ) :
    Z l (S j (cut i k f)) * Z l (cut i (k+1) f) ≤
    Z l (S j (cut i (k+1) f)) * Z l (cut i k f) := by
  obtain ⟨r,hr,_,hs⟩ := hf.2 i
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  rw [mul_left_comm, count_marked hs, ← mul_assoc ((k:ℝ)+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (count_aug hs hf.1 l j k) (znonneg _ (cup hf i k)))
  rw [mul_left_comm, mul_assoc (r k)]
  apply mul_le_mul_of_nonneg_left _ (hr _).le
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_right]
  apply List.sum_le_sum
  intro m hm
  exact side hm (nc_cut (ih m (dmem hm).1) hf i k) j

lemma ordered {l : Boxes I} (ih : ∀ m : Boxes I, m.length < l.length →
    ∀ g, Good g → NC m g) {f : W I} (hf : Good f) (i j : I) {k t : ℕ} (h : k ≤ t) :
    Z l (S j (cut i k f)) * Z l (cut i t f) ≤ Z l (S j (cut i t f)) * Z l (cut i k f) := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ht =>
    have p (a : ℕ) := znonneg l (cup hf i a)
    have q (a : ℕ) := znonneg l (f := S j (cut i a f)) (fun _ => cup hf _ _ _)
    rcases lt_or_ge 0 (Z l (cut i t f)) with h|h
    · apply le_of_mul_le_mul_right _ h
      have u := mul_le_mul_of_nonneg_right ht (p (t+1))
      have v := mul_le_mul_of_nonneg_right (adjacent ih hf i j t) (p k)
      linarith only [u,v]
    · exact (mul_nonpos_of_nonneg_of_nonpos (q _) (supported hf _ _ _ h)).trans (mul_nonneg (q _) (p _))

open Finset
lemma zsum (l : Boxes I) (s : Finset ℕ) (g : ℕ → W I) :
    Z l (fun x => ∑ k ∈ s, g k x) = ∑ k ∈ s, Z l (g k) := by
  induction s using Finset.induction_on with
  | empty => simp; exact zzero _
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (zadd l (g a) (fun x => ∑ k ∈ s, g k x)).trans (by rw [ih])

lemma zext (l : Boxes I) (f g : W I)
    (h : ∀ x : Load I, (∀ i, x i ≤ l.length) → f x = g x) : Z l f = Z l g :=
  le_antisymm (zmono _ _ _ (fun x hx => (h x hx).le)) (zmono _ _ _ (fun x hx => (h x hx).symm.le))

lemma zsplit (l : Boxes I) (i : I) (u : Load I → Load I)
    (hu : ∀ x j, u x j ≤ x j + 1) (f : W I) (r : ℕ → ℝ) :
    Z l (fun x => r (u x i) * f (u x)) =
    ∑ k ∈ range (l.length+2), r k * Z l (fun x => cut i k f (u x)) := by
  let g : ℕ → W I := fun k x => r k * cut i k f (u x)
  refine Eq.trans (b := Z l (fun x => ∑ k ∈ range (l.length+2), g k x)) ?_ ?_
  · apply zext
    intro x hx
    have h : u x i ∈ range (l.length+2) := mem_range.mpr (by have := hu x i; specialize hx i; omega)
    simp [g,cut,mul_ite,h]
  · rw [zsum]
    exact sum_congr rfl (fun k _ => zscale l (r k) (fun x => cut i k f (u x)))

lemma weighted (s : Finset ℕ) (p q r : ℕ → ℝ) (ha : Antitone r)
    (h : ∀ {k t}, k ≤ t → q k * p t ≤ q t * p k) :
    (∑ k ∈ s, r k * q k) * (∑ k ∈ s, p k) ≤ (∑ k ∈ s, r k * p k) * (∑ k ∈ s, q k) := by
  have aux (k t : ℕ) (hk : k ≤ t) :
      r k * q k * p t + r t * q t * p k ≤ r k * p k * q t + r t * p t * q k := by
    linarith only [mul_nonneg (sub_nonneg.mpr (ha hk)) (sub_nonneg.mpr (h hk))]
  have a (k t : ℕ) :
      r k * q k * p t + r t * q t * p k ≤ r k * p k * q t + r t * p t * q k := by
    rcases le_total k t with u|u
    · exact aux k t u
    · rw [add_comm,add_comm (r k * p k * q t)]
      exact aux t k u
  have e := sum_le_sum (s := s) fun k _ => sum_le_sum (s := s) fun t _ => a k t
  simp only [sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at e
  linarith only [e]

theorem allocation (l : Boxes I) (f : W I) (hf : Good f) : NC l f := by
  induction l using WellFounded.induction (measure (fun l : Boxes I => l.length)).wf generalizing f with
  | h l ih =>
    intro i j
    obtain ⟨r,_,ha,hs⟩ := hf.2 i
    have idb (x : Load I) (u : I) : id x u ≤ x u + 1 := Nat.le_succ _
    have jb (x : Load I) (u : I) : bump j x u ≤ x u + 1 := by unfold bump; split <;> omega
    have a := zsplit l i id idb f (fun _ => 1)
    have b := zsplit l i (bump j) jb f (fun _ => 1)
    have c := zsplit l i id idb f r
    have d := zsplit l i (bump j) jb f r
    simp only [id_eq,one_mul,← hs] at a b c d
    change Z l (fun x => S i f (bump j x)) * Z l f ≤ Z l (S i f) * Z l (fun x => f (bump j x))
    rw [d,a,c,b]
    exact weighted _ (fun k => Z l (cut i k f)) (fun k => Z l (S j (cut i k f))) r ha
      (fun h => ordered ih hf i j h)
#print axioms allocation
end Allocation
