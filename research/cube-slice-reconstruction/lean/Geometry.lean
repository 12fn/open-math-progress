import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-! From a covering list of feasible points to the poset of all real exposed faces. -/

noncomputable section
namespace Cube

variable {X : Type} [AddCommGroup X] [Module ℝ X] {U I : Type}

def mix (t : ℝ) (x y : X) : X := (1-t) • x + t • y

def LinearOnLines (f : X → ℝ) : Prop :=
  ∀ (t : ℝ) (x y : X), f (mix t x y) = (1-t)*f x + t*f y

def Exposes (S : Set X) (f : X → ℝ) (F : Set X) :=
  LinearOnLines f ∧ (∀ x ∈ S, 0 ≤ f x) ∧ ∀ x, x ∈ F ↔ x ∈ S ∧ f x = 0

abbrev Faces (S : Set X) := {F : Set X // ∃ f, Exposes S f F}

def region (L : U → X → ℝ) := {x | ∀ u, 0 ≤ L u x}

def ClosedRows (R : U → I → Prop) (s : Set I) :=
  ∀ i, (∀ u, (∀ j ∈ s, R u j) → R u i) → i ∈ s

abbrev Cells (R : U → I → Prop) := {s : Set I // ClosedRows R s}

structure Cover (L : U → X → ℝ) (v : I → X) (R : U → I → Prop) : Prop where
  lin : ∀ u, LinearOnLines (L u)
  bounded : ∀ x y, x ≠ y → ∃ u, L u x < L u y
  feasible : ∀ i, v i ∈ region L
  records : ∀ u i, R u i ↔ L u (v i) = 0
  nonzero : ∀ i, ∃ u, ¬ R u i
  covers : ∀ x ∈ region L, ∃ i, ∀ u, L u x = 0 → L u (v i) = 0

omit [AddCommGroup X] [Module ℝ X] in
theorem minNat {s : Set X} (h : s.Nonempty) (f : X → ℕ) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  classical
  have e : ∃ n, ∃ x ∈ s, f x = n := ⟨_, h.choose, h.choose_spec, rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec e
  exact ⟨x,hx,fun y hy => he ▸ Nat.find_min' e ⟨y,hy,rfl⟩⟩

variable {L : U → X → ℝ} {v : I → X} {R : U → I → Prop} [Fintype U]

noncomputable def supp (L : U → X → ℝ) (x : X) : Finset U :=
  Finset.univ.filter (fun u => L u x ≠ 0)

omit [AddCommGroup X] [Module ℝ X] in
@[simp] theorem mem_supp {x : X} {u : U} : u ∈ supp L x ↔ L u x ≠ 0 := by
  simp [supp]

namespace Cover
variable (C : Cover L v R)
include C

/-- Extend from y past x until a new inequality becomes tight. -/
theorem extendRay {x y : X} (hx : x ∈ region L) (hne : x ≠ y)
    (hs : ∀ u, L u x = 0 → L u y = 0) :
    ∃ t : ℝ, 0 < t ∧ mix (-t) x y ∈ region L ∧
      (supp L (mix (-t) x y)).card < (supp L x).card := by
  let D := Finset.univ.filter (fun u => L u x < L u y)
  let ratio (u : U) := L u x / (L u y - L u x)
  have hd (u : U) : u ∈ D ↔ L u x < L u y := by simp [D]
  obtain ⟨r,hr⟩ := C.bounded x y hne
  obtain ⟨m,hm,hmin⟩ := D.exists_min_image ratio ⟨r,(hd r).mpr hr⟩
  have hlt := (hd m).mp hm
  have hp : 0 < L m x := lt_of_le_of_ne (hx m) (by
    intro he
    have := hs m he.symm
    linarith)
  have ht : 0 < ratio m := div_pos hp (sub_pos.mpr hlt)
  refine ⟨ratio m, ht, ?_, ?_⟩
  · intro u
    rw [C.lin u]
    have h : ratio m * (L u y - L u x) ≤ L u x := by
      by_cases H : L u x < L u y
      · exact (le_div_iff₀ (sub_pos.mpr H)).mp (hmin u ((hd u).mpr H))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith)) (hx u)
    linarith
  · apply Finset.card_lt_card
    refine Finset.ssubset_def.mpr ⟨?_, ?_⟩
    · intro u hu
      rw [mem_supp, C.lin u] at hu
      rw [mem_supp]
      intro hz
      exact hu (by rw [hs u hz, hz]; ring)
    · intro h
      have hbad := mem_supp.mp (h (mem_supp.mpr hp.ne'))
      rw [C.lin m] at hbad
      have eq : ratio m * (L m y - L m x) = L m x :=
        div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
      exact hbad (by linarith)

omit [Fintype U] in
theorem faceConvex {F : Set X} {f} (hf : Exposes (region L) f F) : Convex ℝ F := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1,h2⟩ := (hf.2.2 x).mp hx
  obtain ⟨h3,h4⟩ := (hf.2.2 y).mp hy
  have he : a • x + b • y = mix b x y := by unfold mix; rw [show 1-b=a by linarith]
  rw [he, hf.2.2, hf.1, h2, h4]
  refine ⟨?_, by ring⟩
  intro u
  rw [C.lin u]
  exact add_nonneg (mul_nonneg (by linarith) (h1 u)) (mul_nonneg hb (h3 u))

theorem faceHull {F : Set X} {f} (hf : Exposes (region L) f F) :
    F = convexHull ℝ (Set.range v ∩ F) := by
  classical
  let T := convexHull ℝ (Set.range v ∩ F)
  apply Set.Subset.antisymm _ (convexHull_min Set.inter_subset_right (C.faceConvex hf))
  intro w hw
  by_contra hbad
  obtain ⟨x,⟨hx,hout⟩,hm⟩ := minNat (s := F \ T) ⟨w,hw,hbad⟩ (fun z => (supp L z).card)
  obtain ⟨hr,hz⟩ := (hf.2.2 x).mp hx
  obtain ⟨i,hi⟩ := C.covers x hr
  have hne : x ≠ v i := by
    intro he
    exact hout (subset_convexHull ℝ _ ⟨⟨i,he.symm⟩,hx⟩)
  obtain ⟨t,ht,hq,hs⟩ := C.extendRay hr hne hi
  have hqf := hf.2.1 _ hq
  rw [hf.1, hz, mul_zero, zero_add, neg_mul] at hqf
  have hi0 : f (v i) = 0 := by
    have hnn := hf.2.1 _ (C.feasible i)
    by_contra hh
    have := mul_pos ht (lt_of_le_of_ne hnn (Ne.symm hh))
    linarith
  have hv : v i ∈ T := subset_convexHull ℝ _
    ⟨⟨i,rfl⟩,(hf.2.2 _).mpr ⟨C.feasible i,hi0⟩⟩
  have hqT : mix (-t) x (v i) ∈ T := by
    by_contra ho
    exact hs.not_ge (hm _ ⟨(hf.2.2 _).mpr ⟨hq, by rw [hf.1, hz, hi0]; ring⟩,ho⟩)
  have ht1 : 0 < 1+t := by linarith
  have hm1 : (1/(1+t)) + t/(1+t) = 1 := by rw [← add_div, div_self ht1.ne']
  have hlin : (1/(1+t)) • mix (-t) x (v i) + (t/(1+t)) • v i = x := by
    unfold mix
    rw [smul_add, smul_smul, smul_smul, sub_neg_eq_add, one_div, inv_mul_cancel₀ ht1.ne',
        one_smul, mul_neg, neg_smul, ← div_eq_inv_mul, add_assoc, neg_add_cancel, add_zero]
  exact hout (hlin ▸ convex_convexHull ℝ _ hqT hv (div_nonneg zero_le_one ht1.le)
    (div_nonneg ht.le ht1.le) hm1 : x ∈ T)

theorem hull : region L = convexHull ℝ (Set.range v) := by
  have h : Exposes (region L) (fun _ => 0) (region L) :=
    ⟨by intros t x y; ring, fun _ _ => le_rfl, by simp⟩
  have hs : Set.range v ⊆ region L := by rintro _ ⟨i,rfl⟩; exact C.feasible i
  simpa only [Set.inter_eq_left.mpr hs] using C.faceHull h

/-- A point of a nonempty face with the fewest tight rows has
    precisely the rows tight throughout the face. -/
theorem commonTight {F : Set X} {f} (hf : Exposes (region L) f F)
    (hne : F.Nonempty) : ∃ x ∈ F, ∀ u, L u x = 0 → ∀ y ∈ F, L u y = 0 := by
  let Z (x : X) := Finset.univ.filter fun u => L u x = 0
  have hz (x : X) (u) : u ∈ Z x ↔ L u x = 0 := by simp [Z]
  obtain ⟨x,hx,hm⟩ := minNat hne (fun x => (Z x).card)
  refine ⟨x,hx,?_⟩
  intro u hu y hy
  let m := mix (1/2) x y
  have hmf : m ∈ F := C.faceConvex hf hx hy (by norm_num : (0:ℝ) ≤ 1-1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have both (k) (hk : k ∈ Z m) : L k x = 0 ∧ L k y = 0 := by
    rw [hz, show m = _ from (rfl : m = mix (1/2) x y), C.lin k] at hk
    have := ((hf.2.2 x).mp hx).1 k
    have := ((hf.2.2 y).mp hy).1 k
    constructor <;> linarith
  by_contra h
  apply (hm m hmf).not_gt
  apply Finset.card_lt_card
  refine Finset.ssubset_def.mpr ⟨fun k hk => (hz x k).mpr (both k hk).1, ?_⟩
  exact fun hs => h (both u (hs ((hz x u).mpr hu))).2

theorem traceClosed (F : Faces (region L)) : ClosedRows R (v ⁻¹' F.val) := by
  obtain ⟨f,hf⟩ := F.property
  intro i hi
  by_cases he : F.val.Nonempty
  · obtain ⟨x,hx,ht⟩ := C.commonTight hf he
    obtain ⟨hr,hz⟩ := (hf.2.2 _).mp hx
    by_cases h : x = v i
    · exact (show v i ∈ F.val by rwa [← h])
    have hs : ∀ u, L u x = 0 → L u (v i) = 0 := by
      intro u hu
      exact (C.records u i).mp (hi u (fun j hj => (C.records u j).mpr (ht u hu _ hj)))
    obtain ⟨t,ht',hq,_⟩ := C.extendRay hr h hs
    have hqf := hf.2.1 _ hq
    rw [hf.1, hz, mul_zero, zero_add, neg_mul] at hqf
    refine (hf.2.2 _).mpr ⟨C.feasible i, ?_⟩
    by_contra hn
    have := mul_pos ht' (lt_of_le_of_ne (hf.2.1 _ (C.feasible i)) (Ne.symm hn))
    linarith
  · obtain ⟨u,hu⟩ := C.nonzero i
    exact (hu (hi u fun j hj => (he ⟨v j,hj⟩).elim)).elim

def trace (C : Cover L v R) (F : Faces (region L)) : Cells R :=
  ⟨v ⁻¹' F.val, C.traceClosed F⟩

theorem traceLE (F G : Faces (region L)) : C.trace F ≤ C.trace G ↔ F ≤ G := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := F.property
    obtain ⟨g,hg⟩ := G.property
    change F.val ⊆ G.val
    rw [C.faceHull hf]
    apply convexHull_min _ (C.faceConvex hg)
    rintro _ ⟨⟨i,rfl⟩,hi⟩
    exact (show v i ∈ G.val from @h i hi)
  · intro h i hi
    exact h (show v i ∈ F.val from hi)

theorem traceOnto : Function.Surjective C.trace := by
  classical
  intro T
  let J := Finset.univ.filter (fun u => ∀ i ∈ T.val, R u i)
  let f : X → ℝ := fun x => ∑ u ∈ J, L u x
  let F := {x | x ∈ region L ∧ f x = 0}
  have hf : Exposes (region L) f F := by
    refine ⟨?_,fun x hx => Finset.sum_nonneg fun u _ => hx u, fun _ => Iff.rfl⟩
    intro t x y
    simp only [f, fun u => C.lin u t x y, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨⟨F, f, hf⟩, Subtype.ext ?_⟩
  ext i
  change (v i ∈ region L ∧ (∑ u ∈ J, L u (v i)) = 0) ↔ i ∈ T.val
  rw [and_iff_right (C.feasible i), Finset.sum_eq_zero_iff_of_nonneg (fun u _ => C.feasible i u)]
  constructor
  · intro h
    apply T.property
    intro u hu
    exact (C.records u i).mpr (h u (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩))
  · intro hi u hu
    exact (C.records u i).mp ((Finset.mem_filter.mp hu).2 i hi)

def iso (C : Cover L v R) : Faces (region L) ≃o Cells R :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff C.trace C.traceLE) C.traceOnto

end Cover
end Cube
