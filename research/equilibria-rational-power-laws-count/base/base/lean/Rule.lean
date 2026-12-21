import Volume

noncomputable section
namespace Cel
open Set MeasureTheory Matrix

variable {K J : Type}
def Tie (f : K → D) := ∃ a b, a ≠ b ∧ f a = f b ∧ ∀ c, (f a).1 ≤ (f c).1
def Sharp (f : K → D) := ∃ a b, a ≠ b ∧ f a = f b ∧
  ∀ c, c ≠ a → c ≠ b → (f a).1 < (f c).1

lemma Sharp.tie {f : K → D} (h : Sharp f) : Tie f := by
  obtain ⟨a,b,ne,e,p⟩ := h
  refine ⟨a,b,ne,e,fun c => ?_⟩
  by_cases ca : c = a
  · rw [ca]
  by_cases cb : c = b
  · rw [cb,e]
  exact (p c ca cb).le

lemma tie_pair {f : K → D} {a b : K} (ne : a ≠ b) (e : (f a).1 = (f b).1)
    (l : ∀ c, c ≠ a → c ≠ b → (f a).1 < (f c).1) :
    Tie f ↔ (f b).2 = (f a).2 := by
  constructor
  · rintro ⟨i,j,n,p,h⟩
    have mem (k : K) (hk : (f k).1 ≤ (f a).1) : k = a ∨ k = b := by
      by_contra! hc
      exact (l k hc.1 hc.2).not_ge hk
    rcases mem i (h a) with rfl|rfl <;>
      rcases mem j (by rw [← p] <;> exact h _) with rfl|rfl
    · contradiction
    · rw [p]
    · rw [p]
    · contradiction
  exact fun eq => Sharp.tie ⟨a,b,ne,Prod.ext e eq.symm,l⟩

abbrev Term (J : Type) := (J → ℤ) × ℝ
abbrev Slope (J : Type) [Fintype J] := V J →ₗ[ℝ] ℝ
variable [Fintype J] [DecidableEq J]
def eval (u : Slope J) (z : J → Circle1) (p : Term J) : D :=
  (u (liftZ p.1) + p.2, actZ p.1 z)

def raised (d : ℝ) (p : Term J) : V J × ℝ := (d • liftZ p.1,d * p.2)
omit [DecidableEq J] in
lemma eval_cost (d : ℝ) (u : Slope J) (z : J → Circle1) (p : Term J) :
    cost u (raised d p) = d * (eval u z p).1 := by
  simp [cost_eval,raised,eval,mul_add]

omit [DecidableEq J] in
lemma low_range {R : K → Term J} {d : ℝ} (hd : 0 < d) (u : Slope J) (z : J → Circle1)
    (a : K) (l : ∀ b, (eval u z (R a)).1 ≤ (eval u z (R b)).1) :
    low u (range (raised d ∘ R)) =
      (raised d ∘ R) '' {b | (eval u z (R b)).1 = (eval u z (R a)).1} := by
  ext p
  constructor
  · rintro ⟨⟨b,rfl⟩,m⟩
    refine ⟨b,le_antisymm ?_ (l b),rfl⟩
    have e := m _ (mem_range_self a)
    simp only [Function.comp_apply,eval_cost d u z] at e
    exact le_of_mul_le_mul_left e hd
  · rintro ⟨b,h,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    rintro _ ⟨c,rfl⟩
    simp only [Function.comp_apply,eval_cost d u z]
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq h) (l c)) hd.le

omit [DecidableEq J] in
lemma low_pair {R : K → Term J} {d : ℝ} (hd : 0 < d) (u : Slope J) (z : J → Circle1)
    {a b : K} (e : eval u z (R a) = eval u z (R b))
    (l : ∀ c, c ≠ a → c ≠ b → (eval u z (R a)).1 < (eval u z (R c)).1) :
    Prod.fst '' low u (range (raised d ∘ R)) = {d • liftZ (R a).1,d • liftZ (R b).1} := by
  have m (c : K) : (eval u z (R a)).1 ≤ (eval u z (R c)).1 := by
    by_cases ca : c = a
    · rw [ca]
    by_cases cb : c = b
    · rw [cb,e]
    exact (l c ca cb).le
  have h : {c | (eval u z (R c)).1 = (eval u z (R a)).1} = {a,b} := by
    ext c
    simp only [mem_ofPred,mem_insert_iff,mem_singleton_iff]
    constructor
    · intro p
      by_contra! n
      exact (l c n.1 n.2).ne' p
    rintro (rfl|rfl)
    · rfl
    rw [e]
  rw [low_range hd u z a m,h,image_insert_eq,image_singleton,image_insert_eq,image_singleton]
  rfl

omit [DecidableEq J] in
lemma low_single [Fintype K] [Nonempty K] {R : K → Term J} {d : ℝ}
    (hd : 0 < d) (u : Slope J) (h : ¬Tie (fun k => eval u 0 (R k))) :
    ∃ p, Prod.fst '' low u (range (raised d ∘ R)) = {p} := by
  obtain ⟨a,_,m⟩ := Finset.exists_min_image Finset.univ
    (fun k => (eval u 0 (R k)).1) Finset.univ_nonempty
  have l (k : K) := m k (Finset.mem_univ k)
  have e : {b | (eval u 0 (R b)).1 = (eval u 0 (R a)).1} = {a} := by
    ext b
    constructor
    · intro eq
      change b = a
      by_contra ne
      exact h ⟨a,b,Ne.symm ne,Prod.ext (Eq.symm eq) (by simp [eval,actZ]),l⟩
    rintro rfl; rfl
  rw [low_range hd u 0 a l,e,image_singleton,image_singleton]
  exact ⟨_,rfl⟩

variable {A : J → Type} (R : ∀ i, A i → Term J) (d : J → ℝ)

def supp (i : J) := range (raised (d i) ∘ R i)
def Fits (u : Slope J) (z : J → Circle1) := ∀ i, Tie (fun k => eval u z (R i k))
abbrev AllFits := {p : Slope J × (J → Circle1) // Fits R p.1 p.2}

omit [DecidableEq J] in
lemma finite_at [Finite (AllFits R)] (u : Slope J) : Finite {z // Fits R u z} :=
  Finite.of_injective (fun z => (⟨(u,z.val),z.property⟩ : AllFits R))
    (by intro p q h; exact Subtype.ext (congrArg (fun m : AllFits R => m.val.2) h))

omit [DecidableEq J] in
lemma eval_diff (u : Slope J) (z : J → Circle1) (p q : Term J) :
    (eval u z q).2 = (eval u z p).2 ↔ actZ (q.1-p.1) z = 0 := by
  simp only [eval,actZ,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib,sub_eq_zero]

lemma mv_at [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Finite (AllFits R)]
    (hd : ∀ i, 0 < d i) (u : Slope J)
    (clean : Fits R u 0 → ∀ i, Sharp (fun k => eval u 0 (R i k))) :
    mv (flat (face (supp R d) u)) =
      (∏ i, d i) * (Nat.card {z // Fits R u z} : ℝ) := by
  classical
  by_cases h : Fits R u 0
  · choose a b ne e l using clean h
    let M : Matrix J J ℤ := Matrix.of fun i => (R i (b i)).1 - (R i (a i)).1
    have eq : {z | Fits R u z} = {z | ∀ i, actZ (M i) z = 0} := by
      ext z
      apply forall_congr'
      intro i
      exact (tie_pair (f:=fun k => eval u z (R i k)) (ne i)
        (by have hh := congrArg Prod.fst (e i); exact hh) (l i)).trans (eval_diff u z _ _)
    have ee : {z // Fits R u z} = Phase M := congrArg (fun a : Set (J → Circle1) => ↥a) eq
    have ff : Finite (Phase M) := ee ▸ finite_at R u
    rw [ee,phase_index]
    let va := fun i => d i • liftZ (R i (a i)).1
    let vb := fun i => d i • liftZ (R i (b i)).1
    have row (i : J) : flat (face (supp R d) u) i = {va i,vb i} :=
      low_pair (R:=R i) (hd i) u 0 (e i) (l i)
    have mat : (Matrix.of fun i => vb i - va i) =
        Matrix.of (fun i j => d i * (M.map (Int.cast : ℤ → ℝ)) i j) := by
      ext i j
      simp [M,va,vb,liftZ,mul_sub]
    rw [mv_edges va vb row,mat,Matrix.det_mul_column,← Int.cast_det,abs_mul,
      abs_of_nonneg (Finset.prod_nonneg fun i _ => (hd i).le)]
    simp
  · have emp : IsEmpty {z // Fits R u z} := by
      constructor
      rintro ⟨z,hz⟩
      apply h
      intro i
      obtain ⟨a,b,ne,e,l⟩ := hz i
      exact ⟨a,b,ne,Prod.ext (by have hh := congrArg Prod.fst e; exact hh) (by simp [eval,actZ]),l⟩
    unfold Fits at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨p,hp⟩ := low_single (R:=R i) (hd i) u hi
    rw [mv_single i p hp]
    simp


def newton (j : J) := range (fun k => d j • liftZ (R j k).1)

theorem rule [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Finite (AllFits R)]
    (hd : ∀ i, 0 < d i)
    (clean : ∀ u, Fits R u 0 → ∀ i, Sharp (fun k => eval u 0 (R i k))) :
    mv (newton R d) = (∏ i, d i) * (Nat.card (AllFits R) : ℝ) := by
  classical
  have flat_eq : newton R d = flat (supp R d) := by
    funext i
    unfold flat supp newton
    rw [← Set.range_comp]; rfl
  have h (i : J) : (supp R d i).Finite := finite_range _
  obtain ⟨W,hw⟩ := representatives h
  let U := fun p : AllFits R => p.val.1
  let B := W ∪ (finite_range U).toFinset
  have mem (p : AllFits R) : U p ∈ B := Finset.mem_union_right _
    ((finite_range U).mem_toFinset.mpr (mem_range_self _))
  have cover (u) : ∃ v ∈ B, face (supp R d) u = face (supp R d) v := by
    obtain ⟨v,a,b⟩ := hw u; exact ⟨v,Finset.mem_union_left _ a,b⟩
  let Z := fun u : ↥B => {z // Fits R u.val z}
  have fz (u : ↥B) : Finite (Z u) := finite_at R _
  let e : (Σ u, Z u) ≃ AllFits R := {
    toFun := fun p => ⟨(p.1.val,p.2.val),p.2.property⟩
    invFun := fun p => ⟨⟨U p,mem p⟩,⟨p.val.2,p.property⟩⟩
    left_inv := by rintro ⟨⟨u,h⟩,⟨z,hz⟩⟩; rfl
    right_inv := fun _ => rfl }
  rw [flat_eq,mv_dissect h cover,← Nat.card_congr e,Nat.card_sigma,Nat.cast_sum,
     Finset.mul_sum,Finset.sum_subtype B (p:=fun u => u ∈ B) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun u _ => mv_at R d hd u.val (clean u.val)

#print axioms rule
end Cel
