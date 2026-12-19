import Linear
noncomputable section
namespace GCA
set_option linter.unusedSectionVars false
variable {ι J G : Type} [Finite ι] [Group G] [Finite G] {p : ℕ}

-- The discrepancy between two arrays after a strict delay is automatic.
def Edge (p : ℕ) (f g : L ι → G) : Prop :=
  ∃ v : L ι, v none < 0 ∧ Auto p (fun x => f x * (g (x+v))⁻¹)

lemma Edge.trans (hp : 2 ≤ p) {f g h : L ι → G} (a : Edge p f g) (b : Edge p g h) :
    Edge p f h := by
  obtain ⟨v,hv,ha⟩ := a
  obtain ⟨w,hw,hb⟩ := b
  refine ⟨v+w, by simp only [Pi.add_apply]; omega, ?_⟩
  exact (ha.pair (hb.shift hp v) (· * ·)).congr fun x => by simp [mul_assoc, add_assoc]

lemma Edge.done (hp : 2 ≤ p) {f g : L ι → G} (a : Edge p f g) (b : Auto p g) :
    Auto p f := by
  obtain ⟨v,_,ha⟩ := a
  exact (ha.pair (b.shift hp v) (· * ·)).congr fun x => by simp

-- A nonautomatic array would lead to a cycle of nonautomatic arrays.
lemma deterministic [Finite J] (hp : 2 ≤ p) {X : J → L ι → G} (hx : ∀ j, Past 1 (X j))
    (h : ∀ i, Auto p (X i) ∨ ∃ j, Edge p (X i) (X j)) : ∀ i, Auto p (X i) := by
  classical
  intro i
  by_contra bad
  let B := {i // ¬Auto p (X i)}
  have nex (i : B) : ∃ j : B, Edge p (X i.val) (X j.val) := by
    obtain ⟨j,hj⟩ := (h i.val).resolve_left i.property
    exact ⟨⟨j, fun a => i.property (hj.done hp a)⟩, hj⟩
  choose s hs using nex
  let u (n : ℕ) := s^[n] (⟨i,bad⟩ : B)
  have adj (n : ℕ) : Edge p (X (u n).val) (X (u (n+1)).val) := by
    unfold u
    rw [Function.iterate_succ_apply']
    apply hs
  have reach (n m : ℕ) (hlt : n < m) : Edge p (X (u n).val) (X (u m).val) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases e : n = m
      · subst m; exact adj n
      · exact (ih (by omega)).trans hp (adj m)
  obtain ⟨n,m,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite u
  have loop (a b : ℕ) (hlt : a < b) (e : u a = u b) : False := by
    have r := reach a b hlt
    rw [e] at r
    obtain ⟨v,hv,hv'⟩ := r
    exact (u b).property (det_solve hp hv (hx _) hv')
  rcases lt_or_gt_of_ne ne with l|l
  · exact loop n m l e
  · exact loop m n l e.symm


def factors (j : List J) (v : J → L ι) (h : J → G →* G) (D : L ι → G) (x : L ι) :=
  (j.map (fun i => h i (D (x+v i)))).prod

def Cross (h : J → G →* G) (i j : J) := ∀ a b, Commute (h i a) (h j b)

lemma factors_auto (hp : 2 ≤ p) (j : List J) (v : J → L ι) (h : J → G →* G)
    (D : L ι → G) (ha : ∀ i ∈ j, Auto p (fun x => h i (D x))) :
    Auto p (factors j v h D) := by
  induction j with
  | nil => exact const_auto _ 1
  | cons i l ih =>
    have r := ih fun k hk => ha k (List.mem_cons_of_mem i hk)
    exact (((ha i (by simp)).shift hp (v i)).pair r (· * ·)).congr
      (by intro; simp [factors])

lemma left_auto {a b c : L ι → G} (ha : Auto p a) (hb : Edge p b c) :
    Edge p (fun x => a x * b x) c := by
  obtain ⟨v,hv,h⟩ := hb
  exact ⟨v,hv,(ha.pair h (· * ·)).congr (by intro; simp [mul_assoc])⟩

-- All endomorphisms whose images are contained in H.
abbrev Obs (H : Subgroup G) := {u : G →* G // u.range ≤ H}
instance finiteObs (H : Subgroup G) : Finite (Obs H) :=
  Finite.of_injective (fun u x => u.val x)
    fun _ _ e => Subtype.ext (MonoidHom.ext fun x => congrFun e x)

-- Among commuting input images, at most one can fill nonabelian H.
lemma oneTerm (hp : 2 ≤ p) (H : Subgroup G) (hn : ¬ ∀ x y : H, x*y = y*x)
    (D : L ι → G) (ih : ∀ u : G →* G, u.range < H → Auto p (fun x => u (D x)))
    (j : List J) (v : J → L ι) (hv : ∀ i, v i none < 0)
    (h : J → G →* G) (hr : ∀ i, (h i).range ≤ H)
    (hc : j.Pairwise (Cross h)) :
    Auto p (factors j v h D) ∨
      ∃ u : Obs H, Edge p (factors j v h D) (fun x => u.val (D x)) := by
  induction j with
  | nil => exact .inl (const_auto _ 1)
  | cons i l ind =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hc
    have e : factors (i::l) v h D =
        fun x => h i (D (x+v i)) * factors l v h D x := by
      funext; simp [factors]
    rw [e]
    rcases (hr i).lt_or_eq with lt|eq
    · have ai := (ih _ lt).shift hp (v i)
      rcases ind hl with r|⟨u,r⟩
      · exact .inl (ai.pair r (· * ·))
      · exact .inr ⟨u,left_auto ai r⟩
    · have tail : Auto p (factors l v h D) := by
        apply factors_auto hp
        intro k hk
        apply ih
        apply lt_of_le_of_ne (hr k)
        intro ek
        apply hn
        intro a b
        have ma : a.val ∈ (h i).range := eq.symm ▸ a.property
        have mb : b.val ∈ (h k).range := ek.symm ▸ b.property
        obtain ⟨x,hx⟩ := MonoidHom.mem_range.mp ma
        obtain ⟨y,hy⟩ := MonoidHom.mem_range.mp mb
        exact Subtype.ext (by change a.val * b.val = b.val * a.val
                              rw [← hx, ← hy]; exact hi k hk x y)
      refine .inr ⟨⟨h i,hr i⟩,v i,hv i,tail.congr ?_⟩
      intro x
      have comm : Commute (h i (D (x+v i))) (factors l v h D x) := by
        apply Commute.list_prod_right
        intro a ha
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
        exact hi k hk _ _
      change _ = h i (D (x+v i)) * _ * (h i (D (x+v i)))⁻¹
      rw [comm.eq, mul_inv_cancel_right]


def readH {H : Subgroup G} (D : L ι → G) (u : Obs H) (x : L ι) : Additive H :=
  Additive.ofMul ⟨u.val (D x),u.property (MonoidHom.mem_range.mpr ⟨_,rfl⟩)⟩

def back (H : Subgroup G) (x : Additive H) := x.toMul.val
lemma back_inj (H : Subgroup G) : Function.Injective (back H) :=
  fun _ _ e => Additive.toMul.injective (Subtype.ext e)

lemma commutative (hp : Nat.Prime p) (H : Subgroup G) (hc : ∀ x y : H, x*y = y*x)
    (D B : L ι → G) (hd : Past 1 D) (n : ℕ) (he : ∀ x, D x ^ (p^n) = 1)
    (hb : Auto p B) (j : List J) (v : J → L ι) (hv : ∀ i, v i none < 0)
    (h : J → G →* G) (eq : ∀ x, D x = B x * factors j v h D x) :
    ∀ u : Obs H, Auto p (fun x => u.val (D x)) := by
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hc }
  have : Finite (Additive H) := Finite.of_injective _ (back_inj H)
  let X : Obs H → L ι → Additive H := readH D
  have hx (u : Obs H) : Past 0 (X u) := by
    intro x e
    apply back_inj H
    change u.val (D x) = 1
    rw [hd x e, map_one]
  have ex (u : Obs H) (x : L ι) : p^n • X u x = 0 := by
    apply back_inj H
    change (u.val (D x))^(p^n) = 1
    rw [← map_pow, he, map_one]
  have sys (u : Obs H) : Raw p X (X u) := by
    let w (i : J) : Obs H := ⟨u.val.comp (h i),fun _ hm => by
      obtain ⟨b,rfl⟩ := MonoidHom.mem_range.mp hm
      exact u.property (MonoidHom.mem_range.mpr ⟨h i b,rfl⟩)⟩
    have aux (l : List J) :
        ∃ f, Raw p X f ∧ ∀ x, back H (f x) = u.val (factors l v h D x) := by
      induction l with
      | nil => exact ⟨0, .base (const_auto _ _), by intro; simp [factors]; rfl⟩
      | cons i l ih =>
        obtain ⟨f,hf,ef⟩ := ih
        refine ⟨_, (Raw.term (p:=p) (X:=X) (w i) (v i) (hv i)).plus hf, ?_⟩
        intro x
        change u.val (h i (D (x+v i))) * back H (f x) = _
        rw [ef]
        simp [factors]
    obtain ⟨f,hf,ef⟩ := aux j
    have zb : Auto p (readH B u) :=
      (hb.map u.val).reflect (back H) (back_inj H) (fun _ => rfl)
    have ue : X u = readH B u + f := by
      funext x
      apply back_inj H
      change u.val (D x) = u.val (B x) * back H (f x)
      rw [ef, ← map_mul, ← eq]
    rw [ue]
    exact (Raw.base zb).plus hf
  intro u
  exact (abelian hp n hx ex sys u).map (back H)

-- Induct on a bound H for the image, keeping the original group as domain.
lemma observe (hp : Nat.Prime p)
    (D B : L ι → G) (hd : Past 1 D) (n : ℕ) (he : ∀ x, D x ^ (p^n) = 1)
    (hb : Auto p B) (j : List J) (v : J → L ι) (hv : ∀ i, v i none < 0)
    (h : J → G →* G) (hc : j.Pairwise (Cross h))
    (eq : ∀ x, D x = B x * factors j v h D x) : Auto p D := by
  suffices ∀ H : Subgroup G, ∀ u : Obs H, Auto p (fun x => u.val (D x)) from
    this ⊤ ⟨MonoidHom.id _, le_top⟩
  intro H
  induction H using (measure (fun K : Subgroup G => (K : Set G).ncard)).wf.induction with
  | h H ih =>
    by_cases ha : ∀ x y : H, x*y = y*x
    · exact commutative hp H ha D B hd n he hb j v hv h eq
    let X (u : Obs H) (x : L ι) := u.val (D x)
    refine deterministic hp.two_le (X:=X) (fun u x e => by simp [X,hd x e]) ?_
    intro u
    let k (i : J) := u.val.comp (h i)
    have kr (i : J) : (k i).range ≤ H := by
      intro a hm
      obtain ⟨b,rfl⟩ := MonoidHom.mem_range.mp hm
      exact u.property (MonoidHom.mem_range.mpr ⟨h i b,rfl⟩)
    have kc : j.Pairwise (Cross k) :=
      hc.imp fun {_ _} c a b => (c a b).map u.val
    have ux : X u = fun x => u.val (B x) * factors j v k D x := by
      funext x
      change u.val (D x) = _
      conv => lhs; rw [eq]
      simp [factors, map_list_prod, k, Function.comp_def]
    rw [ux]
    have sm (a : G →* G) (lt : a.range < H) := ih a.range (Set.ncard_lt_ncard lt) ⟨a, le_rfl⟩
    rcases oneTerm hp.two_le H ha D sm j v hv k kr kc with r|⟨w,r⟩
    · exact .inl ((hb.map u.val).pair r (· * ·))
    · exact .inr ⟨w,left_auto (hb.map u.val) r⟩

end GCA
