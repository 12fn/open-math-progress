import Part
noncomputable section
namespace GCA
set_option linter.unusedSectionVars false
variable {ι J G : Type} [Finite ι] [Finite J] [Group G] [Finite G] {p : ℕ}
abbrev Space (ι : Type) := ι → ℤ
abbrev Config (ι G : Type) := Space ι → G
-- Locality in addition to the global group homomorphism in the type of F.
def LocalRule (F : Config ι G →* Config ι G) (v : J → Space ι) : Prop :=
  ∃ φ : (J → G) → G, ∀ c i, F c i = φ (fun j => c (i + v j))

lemma localized {F : Config ι G →* Config ι G} {v : J → Space ι}
    (hv : Function.Injective v) (h : LocalRule F v) :
    ∃ φ : (J → G) →* G, ∀ c i, F c i = φ (fun j => c (i + v j)) := by
  classical
  obtain ⟨φ,hφ⟩ := h
  let ext (x : J → G) := Function.extend v x (fun _ => 1)
  have ex (x : J → G) (j : J) : ext x (v j) = x j := hv.extend_apply _ _ _
  have on : φ 1 = 1 := (hφ 1 0).symm.trans (congrFun (map_one F) 0)
  have mul (x y : J → G) : φ (x*y) = φ x * φ y := by
    have e := congrFun (map_mul F (ext x) (ext y)) 0
    simp only [Pi.mul_apply,hφ, zero_add, ex] at e
    exact e
  exact ⟨⟨⟨φ,on⟩,mul⟩,hφ⟩


-- Decompose the finite direct product into its commuting coordinate factors.
lemma separate (φ : (J → G) →* G) :
    ∃ (j : List J) (h : J → G →* G), j.Pairwise (Cross h) ∧
      ∀ u : J → G, φ u = (j.map (fun i => h i (u i))).prod := by
  classical
  obtain ⟨l,hl,all⟩ := Finite.exists_univ_list J
  let s := MonoidHom.mulSingle (fun _ : J => G)
  refine ⟨l,fun i => φ.comp (s i),?_,?_⟩
  · apply (List.nodup_iff_pairwise_ne.mp hl).imp
    intro i j ne x y
    exact (Pi.mulSingle_commute (f:=fun _ : J => G) ne x y).map φ
  intro u
  have aux (k : List J) (hk : k.Nodup) (a : J) :
      (k.map (fun i => s i (u i))).prod a = if a ∈ k then u a else 1 := by
    induction k with
    | nil => simp
    | cons i k ih =>
      obtain ⟨hi,hk⟩ := List.nodup_cons.mp hk
      rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih hk]
      change Pi.mulSingle (M:=fun _ : J => G) i (u i) a * _ = _
      by_cases e : a = i
      · subst a; simp [hi]
      · simp [e]
  have e : (l.map (fun i => s i (u i))).prod = u :=
    funext fun a => (aux l hl a).trans (if_pos (all a))
  conv => lhs; rw [← e, map_list_prod, List.map_map]
  rfl

def coords (t : ℤ) (i : Space ι) : L ι
  | none => t
  | some a => i a
def space (x : L ι) : Space ι := fun i => x (some i)
-- Extend the diagram by the identity for negative times.
def full (F : Config ι G →* Config ι G) (c : Config ι G) (x : L ι) :=
  if x none < 0 then 1 else F^[(x none).toNat] c (space x)
def initial (c : Config ι G) (x : L ι) := if x none = 0 then c (space x) else 1
def FinSupp (c : Config ι G) := {i | c i ≠ 1}.Finite
lemma finite_initial {c : Config ι G} (hc : FinSupp c) :
    {x | initial c x ≠ 1}.Finite := by
  refine (hc.image (coords 0)).subset ?_
  intro x hx
  change initial c x ≠ 1 at hx
  unfold initial at hx
  split at hx
  next e =>
    refine ⟨space x, hx, ?_⟩
    ext i
    cases i with
    | none => exact e.symm
    | some i => rfl
  next => contradiction

lemma full_eq {F : Config ι G →* Config ι G} (c : Config ι G) (v : J → Space ι)
    (φ : (J → G) →* G) (h : ∀ c i, F c i = φ (fun j => c (i + v j))) (x : L ι) :
    full F c x = initial c x * φ (fun j => full F c (x + coords (-1) (v j))) := by
  by_cases le : x none ≤ 0
  · have z : (fun j => full F c (x + coords (-1) (v j))) = 1 := by
      ext j
      apply if_pos
      simp only [Pi.add_apply,coords]; omega
    rw [z, map_one, mul_one]
    rcases le.lt_or_eq with l|e
    · simp [full,initial,l,l.ne]
    · simp [full,initial,e]
  have pos : 0 < x none := by omega
  have s : (x none).toNat = (x none + -1).toNat + 1 := by omega
  rw [full, if_neg (by omega),initial,if_neg pos.ne',one_mul,s,
    Function.iterate_succ_apply',h]
  congr 1
  funext j
  rw [full, if_neg (by simp only [Pi.add_apply,coords]; omega)]
  rfl

-- Project by a fixed power. In the recurrence the initial term is supported
-- at time zero, where all the predecessor cells are identity.
theorem full_auto (hp : Nat.Prime p) (F : Config ι G →* Config ι G) {v : J → Space ι}
    (hv : Function.Injective v) (hl : LocalRule F v) (c : Config ι G) (hc : FinSupp c) :
    Auto p (fun x => part hp (full F c x)) := by
  obtain ⟨φ,hφ⟩ := localized hv hl
  obtain ⟨j,h,hcross,fac⟩ := separate φ
  let D := fun x => part hp (full F c x)
  let B := fun x => part hp (initial c x)
  have hd : Past 1 D := fun x hx => by simp [D,full,hx,part_one]
  have hb : Auto p B := (auto_finsupp hp.two_le _ _ (finite_initial hc)).map (part hp)
  refine observe hp D B hd _ (fun x =>
    ((uniform (G:=G) hp).choose_spec.choose_spec (full F c x)).1) hb j
    (fun i => coords (-1) (v i)) (by intro; exact neg_one_lt_zero) h hcross ?_
  intro x
  let U (i : J) := full F c (x + coords (-1) (v i))
  let e := (uniform (G:=G) hp).choose
  have eq : full F c x ^ e = initial c x ^ e * φ (U ^ e) := by
    rw [full_eq c v φ hφ, map_pow]
    by_cases hz : x none = 0
    · have z : U = 1 := by
        funext i
        apply if_pos
        simp [coords,hz]
      change (initial c x * φ U)^e = _
      simp [z]
    · simp [initial,hz,U]
  rw [fac] at eq
  exact eq

end GCA
