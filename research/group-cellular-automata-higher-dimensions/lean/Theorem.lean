import Space
noncomputable section
namespace GCA
set_option linter.unusedSectionVars false
variable {ι A J G : Type} [Finite ι] [Finite J] [Group G] [Finite G] {p : ℕ}

def slope (ρ : ℕ) (x : L ι) : L ι := coords (x none) (fun i => x (some i) - ρ * x none)

lemma Auto.slope (hp : 2 ≤ p) {f : L ι → A} (hf : Auto p f) (ρ : ℕ) :
    Auto p (fun x => f (GCA.slope ρ x)) := by
  obtain ⟨S,sf,s,ho,hs⟩ := hf
  refine ⟨Box ι (ρ+1) → S,inferInstance,fun x => buf s (ρ+1) (GCA.slope ρ x),
    fun _ _ e => ho _ _ (unbuf e), ?_⟩
  intro d hd x y e
  have st (x : L ι) :
      GCA.slope ρ (step p d x) = step p (GCA.slope ρ d) (GCA.slope ρ x) := by
    ext i
    cases i with
    | none => rfl
    | some i => simp only [GCA.slope,coords,step]; ring
  dsimp only
  rw [st, st]
  apply carry hp hs e
  intro i
  have := hd none
  cases i with
  | none =>
    simp only [GCA.slope,coords, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith
  | some i =>
    have := hd (some i)
    simp only [GCA.slope,coords,Nat.cast_add,Nat.cast_one]
    constructor <;> nlinarith

abbrev Alphabet (ι : Type) (p : ℕ) := Option ι → Fin p
abbrev Index (ι : Type) := Option ι → ℕ

def appendDigit (x : Index ι) (d : Alphabet ι p) : Index ι :=
  fun i => p * x i + (d i).val

-- Evaluate words most significant digit first, allowing arbitrary leading zero columns.
def Automatic (p : ℕ) (a : Index ι → A) : Prop :=
  ∃ (S : Type) (_ : Finite S) (init : S) (δ : S → Alphabet ι p → S) (out : S → A),
    ∀ w : List (Alphabet ι p), out (w.foldl δ init) = a (w.foldl appendDigit 0)

def castIndex (x : Index ι) : L ι := fun i => x i

lemma dfa {f : L ι → A} (hf : Auto p f) : Automatic p (fun x => f (castIndex x)) := by
  classical
  obtain ⟨S,sf,s,ho,hs⟩ := hf
  let rep (u : S) := if e : ∃ x, s x = u then e.choose else 0
  have rs (x : L ι) : s (rep (s x)) = s x := by
    have e : ∃ y, s y = s x := ⟨x,rfl⟩
    simp only [rep,dif_pos e]
    exact e.choose_spec
  let dig (d : Alphabet ι p) : L ι := fun i => (d i).val
  let δ (u : S) (d : Alphabet ι p) := s (step p (dig d) (rep u))
  have transition (x : Index ι) (d : Alphabet ι p) :
      δ (s (castIndex x)) d = s (castIndex (appendDigit x d)) := by
    have hd : Digit p (dig d) := fun i =>
      ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (d i).isLt⟩
    have e : castIndex (appendDigit x d) = step p (dig d) (castIndex x) := by
      ext; simp [castIndex,appendDigit,step,dig]
    rw [e]
    exact hs _ hd _ _ (rs _)
  have run (w : List (Alphabet ι p)) (x : Index ι) :
      w.foldl δ (s (castIndex x)) = s (castIndex (w.foldl appendDigit x)) := by
    induction w generalizing x with
    | nil => rfl
    | cons d w ih => simp only [List.foldl_cons,transition,ih]
  refine ⟨S,sf,s (castIndex 0),δ,fun u => f (rep u),?_⟩
  intro w
  rw [run]
  exact ho _ _ (rs _)

def shearedPart (hp : Nat.Prime p) (F : Config ι G →* Config ι G)
    (c : Config ι G) (ρ r : ℕ) (x : Index ι) : G :=
  part hp (F^[x none] c (fun i => (x (some i) : ℤ) - ((ρ:ℤ) * x none + r)))

-- Every shear gives a DFAO, even if the chosen window misses some support.
theorem higher_dimensions (hp : Nat.Prime p) (F : Config ι G →* Config ι G)
    {v : J → Space ι} (hv : Function.Injective v) (hl : LocalRule F v)
    (c : Config ι G) (hc : FinSupp c) (ρ r : ℕ) :
    Automatic p (shearedPart hp F c ρ r) := by
  have a := ((full_auto hp F hv hl c hc).shift hp.two_le
    (coords 0 (fun _ => -(r:ℤ)))).slope hp.two_le ρ
  have b := dfa a
  convert b using 1
  funext x
  simp only [shearedPart, full, slope, coords, Pi.add_apply, castIndex, add_zero,
    Int.natCast_nonneg, not_lt_of_ge, ↓reduceIte, Int.toNat_natCast]
  apply congrArg (part hp)
  apply congrArg (F^[x none] c)
  funext i
  simp [space,coords,sub_eq_add_neg,add_assoc,add_comm]


def Within (r : ℕ) (i : Space ι) := ∀ a, -(r : ℤ) ≤ i a ∧ i a ≤ r
def Cone (F : Config ι G →* Config ι G) (c : Config ι G) (ρ r : ℕ) :=
  ∀ t : ℕ, ∀ i, F^[t] c i ≠ 1 → Within (ρ*t+r) i

lemma box_exists {α : Type} [Finite α] (i : α → Space ι) :
    ∃ r, ∀ a, Within r (i a) := by
  obtain ⟨r,h⟩ := bounded (fun a => coords 0 (i a))
  exact ⟨r,fun a b => h a (some b)⟩

theorem cone (F : Config ι G →* Config ι G) {v : J → Space ι}
    (hl : LocalRule F v) (c : Config ι G) (hc : FinSupp c) :
    ∃ ρ r, Cone F c ρ r := by
  have : Finite {i // c i ≠ 1} := Set.Finite.to_subtype hc
  obtain ⟨r,hr⟩ := box_exists (fun a : {i // c i ≠ 1} => a.val)
  obtain ⟨ρ,hρ⟩ := box_exists v
  obtain ⟨φ,hφ⟩ := hl
  refine ⟨ρ,r,?_⟩
  intro t
  induction t with
  | zero =>
    intro i h
    simpa using hr ⟨i,h⟩
  | succ t ih =>
    intro i h
    have w : ∃ j, F^[t] c (i+v j) ≠ 1 := by
      by_contra! hh
      apply h
      rw [Function.iterate_succ_apply', hφ]
      have eq : (fun j => F^[t] c (i+v j)) = 1 := funext hh
      rw [eq]
      exact (hφ 1 i).symm.trans (congrFun (map_one F) i)
    obtain ⟨j,hj⟩ := w
    intro a
    have hb := ih _ hj a
    have ha := hρ j a
    rw [Nat.mul_succ]
    simp only [Pi.add_apply] at hb
    omega

lemma words (hp : 2 ≤ p) (x : Index ι) :
    ∃ w : List (Alphabet ι p), w.foldl appendDigit 0 = x := by
  obtain ⟨n,h⟩ := (Set.finite_range x).bddAbove
  have hx : ∀ i, x i ≤ n := fun i => h ⟨i,rfl⟩
  clear h
  induction n generalizing x with
  | zero => exact ⟨[],funext fun i => (Nat.eq_zero_of_le_zero (hx i)).symm⟩
  | succ n ih =>
    let y (i : Option ι) := x i / p
    let d : Alphabet ι p := fun i => ⟨x i % p, Nat.mod_lt _ (by omega)⟩
    have hy (i) : y i ≤ n := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
      have := hx i
      nlinarith
    obtain ⟨w,hw⟩ := ih y hy
    refine ⟨w ++ [d], ?_⟩
    rw [List.foldl_append,hw]
    funext i
    exact Nat.div_add_mod (x i) p


def encoded (ρ r t : ℕ) (i : Space ι) : Index ι
  | none => t
  | some a => (i a + ((ρ:ℤ)*t + r)).toNat

-- A cone-covering shear recovers the entire space-time diagram of the p-parts.
theorem answer (hp : Nat.Prime p) (F : Config ι G →* Config ι G)
    {v : J → Space ι} (hv : Function.Injective v) (hl : LocalRule F v)
    (c : Config ι G) (hc : FinSupp c) :
    ∃ ρ r, Cone F c ρ r ∧ Automatic p (shearedPart hp F c ρ r) ∧
      ∀ (t : ℕ) (i : Space ι),
        (Within (ρ*t+r) i → shearedPart hp F c ρ r (encoded ρ r t i) =
          part hp (F^[t] c i)) ∧
        (¬ Within (ρ*t+r) i → part hp (F^[t] c i) = 1) := by
  obtain ⟨ρ,r,h⟩ := cone F hl c hc
  refine ⟨ρ,r,h,higher_dimensions hp F hv hl c hc ρ r,fun t i => ⟨?_,?_⟩⟩
  · intro hi
    simp only [shearedPart,encoded]
    apply congrArg (part hp)
    apply congrArg (F^[t] c)
    funext a
    have e := hi a
    push_cast at e
    omega
  · intro hi
    have eq : F^[t] c i = 1 := by_contra fun ne => hi (h t i ne)
    rw [eq,part_one]

#print axioms answer
#print axioms higher_dimensions
#print axioms part_spec
#print axioms cone
#print axioms words

end GCA
