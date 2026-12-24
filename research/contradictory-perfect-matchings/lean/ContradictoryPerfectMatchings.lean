import Mathlib

/-!
# Contradictory sets of perfect matchings: a conjecture of C. H. C. Little and F. Rendl (1991) is false

The graph `NT n` has the vertices `w1`, `w2`, `u_i`, `v_i` (`i` modulo `n`) and the edges `w1 v_i`, `w2 v_i`, `u_i v_i`,
`u_i u_(i+1)`. For odd `n` it is the graph `G(k, ∅)`, `n = 2k + 1`, of S. Norine and R. Thomas (2008).
For every odd `n >= 3` its only intractable set of perfect matchings is the set of all `2n` perfect matchings
(`intractable_iff`, `card_of_intractable`). So the graph is not Pfaffian, and for `n = 5` the conjecture that some
intractable set always has 6 members is false (`conjecture1_false`). No other bound holds (`no_bound`).

The statements use only `IsPerfectMatching`, `IsOrientation`, `Lists`, `HasSign`, `IsPfaffian`, `EvenCover`,
`Intractable`, `Conjecture1`, the graph (`Vtx`, `Arc`, `NT`) and notions of Mathlib.
Three tests of the definitions: the sign does not depend on the listing (`HasSign.unique`), every perfect matching has
a listing (`exists_lists`), and property (b) does not depend on the orientation (`intractable_change`).
-/

namespace MatchingSigns
open Finset Equiv
open scoped Classical

variable {V : Type*}

/-- A perfect matching (1-factor) of `G`, as a set of edges: every vertex lies in exactly one of them. -/
def IsPerfectMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ x, ∃! e, e ∈ M ∧ x ∈ e

/-- An orientation of `G`: every edge gets exactly one of its two directions. -/
def IsOrientation (G : SimpleGraph V) (D : V → V → Prop) : Prop :=
  ∀ x y, G.Adj x y → (D x y ↔ ¬ D y x)

/-- `l` lists the edges of the perfect matching `M` one after the other, each one from tail to head:
the edge number `k` goes from `l (k, false)` to `l (k, true)`. -/
def Lists (D : V → V → Prop) (M : Finset (Sym2 V)) {m : ℕ} (l : Fin m × Bool ≃ V) : Prop :=
  ∀ k, s(l (k, false), l (k, true)) ∈ M ∧ D (l (k, false)) (l (k, true))

/-- The sign of `M` relative to a fixed listing `l₀` of all vertices is the sign of the permutation
that takes `l₀` to a listing of `M`. -/
def HasSign [Fintype V] (D : V → V → Prop) {m : ℕ} (l₀ : Fin m × Bool ≃ V) (M : Finset (Sym2 V)) (z : ℤˣ) : Prop :=
  ∃ l : Fin m × Bool ≃ V, Lists D M l ∧ Perm.sign (l₀.symm.trans l) = z

/-- `G` is Pfaffian: for some orientation all perfect matchings have the same sign. -/
def IsPfaffian [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ D, IsOrientation G D ∧ ∀ M M', IsPerfectMatching G M → IsPerfectMatching G M' →
    ∀ (m : ℕ) (l l' : Fin m × Bool ≃ V), Lists D M l → Lists D M' l' → Perm.sign (l.symm.trans l') = 1

/-- Every edge lies in an even number of members of `S`. -/
def EvenCover (S : Finset (Finset (Sym2 V))) : Prop := ∀ e, Even #{M ∈ S | e ∈ M}

/-- Intractable sets of 1-factors (Little and Rendl 1991): (a) every edge lies in an even number of members,
(b) an odd number of members has a minus sign. -/
def Intractable [Fintype V] (G : SimpleGraph V) (D : V → V → Prop) {m : ℕ} (l₀ : Fin m × Bool ≃ V)
    (S : Finset (Finset (Sym2 V))) : Prop :=
  (∀ M ∈ S, IsPerfectMatching G M) ∧ EvenCover S ∧ Odd #{M ∈ S | HasSign D l₀ M (-1)}

/-! ## Signs in general -/

variable {G : SimpleGraph V} {D D' : V → V → Prop} {M M' : Finset (Sym2 V)}

lemma IsPerfectMatching.uniq (h : IsPerfectMatching G M) {e e' : Sym2 V} (x : V) (he : e ∈ M) (he' : e' ∈ M)
    (hx : x ∈ e) (hx' : x ∈ e') : e = e' := (h.2 x).unique ⟨he, hx⟩ ⟨he', hx'⟩

lemma IsPerfectMatching.eq_of_subset (h : IsPerfectMatching G M) (h' : IsPerfectMatching G M') (hs : M ⊆ M') : M = M' := by
  refine Subset.antisymm hs fun e he => ?_
  induction e with | _ a b =>
  obtain ⟨f, ⟨hf, haf⟩, -⟩ := h.2 a
  rwa [h'.uniq a he (hs hf) (Sym2.mem_mk_left a b) haf]

variable [Fintype V]

/-- The sign does not depend on the order in which the edges are listed. -/
lemma sign_eq_one (hD : IsOrientation G D) (h : IsPerfectMatching G M) {m : ℕ} {l l' : Fin m × Bool ≃ V}
    (hl : Lists D M l) (hl' : Lists D M l') : Perm.sign (l.symm.trans l') = 1 := by
  have key : ∀ k, ∃ j, l (j, false) = l' (k, false) ∧ l (j, true) = l' (k, true) := by
    intro k
    obtain ⟨⟨j, b⟩, hj⟩ := l.surjective (l' (k, false))
    refine ⟨j, ?_⟩
    have he : s(l (j, false), l (j, true)) = s(l' (k, false), l' (k, true)) :=
      h.uniq (l' (k, false)) (hl j).1 (hl' k).1 (by rw [← hj]; cases b <;> simp) (Sym2.mem_mk_left _ _)
    rcases Sym2.eq_iff.1 he with h1 | h1
    · exact h1
    · exfalso
      have h2 := (hl j).2
      have h3 := (hl' k).2
      rw [h1.1, h1.2] at h2
      exact (hD _ _ (h.1 _ (hl' k).1)).1 h3 h2
  choose p hp using key
  have hinj : Function.Injective p := by
    intro a b hab
    have h1 := (hp a).1
    rw [hab, (hp b).1] at h1
    exact ((Prod.ext_iff.1 (l'.injective h1)).1).symm
  let π : Perm (Fin m) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hinj)
  have h1 : l'.trans l.symm = prodCongrLeft (fun _ : Bool => π) := by
    ext1 ⟨k, b⟩
    rw [Equiv.trans_apply, Equiv.symm_apply_eq]
    cases b
    · exact (hp k).1.symm
    · exact (hp k).2.symm
  have h2 : l.symm.trans l' = (l.symm.trans (l'.trans l.symm)).trans l := by
    ext x; simp
  rw [h2, Perm.sign_symm_trans_trans, h1, Perm.sign_prodCongrLeft]
  simp

lemma HasSign.unique (hD : IsOrientation G D) (h : IsPerfectMatching G M) {m : ℕ} {l₀ : Fin m × Bool ≃ V} {z z' : ℤˣ}
    (hz : HasSign D l₀ M z) (hz' : HasSign D l₀ M z') : z = z' := by
  obtain ⟨l, hl, rfl⟩ := hz
  obtain ⟨l', hl', rfl⟩ := hz'
  have h1 : l₀.symm.trans l' = (l₀.symm.trans l).trans (l.symm.trans l') := by ext x; simp
  rw [h1, Perm.sign_trans, sign_eq_one hD h hl hl', one_mul]

omit [Fintype V] in
/-- Every perfect matching can be listed, so it has a sign. -/
lemma exists_lists (hD : IsOrientation G D) (h : IsPerfectMatching G M) {m : ℕ} (l₀ : Fin m × Bool ≃ V) :
    ∃ l : Fin m × Bool ≃ V, Lists D M l := by
  have h1 : ∀ e : M, ∃ a b, e.1 = s(a, b) ∧ D a b := by
    rintro ⟨e, he⟩
    induction e with | _ a b =>
    by_cases hab : D a b
    · exact ⟨a, b, rfl, hab⟩
    · exact ⟨b, a, Sym2.eq_swap, by by_contra hba; exact hab ((hD a b (h.1 _ he)).2 hba)⟩
  choose t q hq hDq using h1
  let f : M × Bool → V := fun p => cond p.2 (q p.1) (t p.1)
  have hmem : ∀ p, f p ∈ p.1.1 := by
    rintro ⟨e, b⟩
    rw [hq e]; cases b <;> simp [f]
  have hne : ∀ e, t e ≠ q e := by
    intro e he
    have := h.1 _ e.2
    rw [hq e, he] at this
    exact G.loopless.irrefl _ this
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨e, b⟩ ⟨e', b'⟩ hee
      have h2 : e = e' := Subtype.ext (h.uniq (f (e, b)) e.2 e'.2 (hmem (e, b)) (hee ▸ hmem (e', b')))
      subst h2
      have h3 := hne e
      cases b <;> cases b'
      · rfl
      · exact absurd hee h3
      · exact absurd hee.symm h3
      · rfl
    · intro x
      obtain ⟨e, ⟨he, hx⟩, -⟩ := h.2 x
      rw [show e = s(t ⟨e, he⟩, q ⟨e, he⟩) from hq ⟨e, he⟩, Sym2.mem_iff] at hx
      rcases hx with hx | hx
      · exact ⟨(⟨e, he⟩, false), hx.symm⟩
      · exact ⟨(⟨e, he⟩, true), hx.symm⟩
  let F := Equiv.ofBijective f hf
  have hcard : Fintype.card M = Fintype.card (Fin m) := by
    have := Fintype.card_congr (F.trans l₀.symm)
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  let c := Fintype.equivOfCardEq hcard
  refine ⟨(Equiv.prodCongr c.symm (Equiv.refl Bool)).trans F, fun k => ⟨?_, hDq (c.symm k)⟩⟩
  have := (c.symm k).2
  rw [hq (c.symm k)] at this
  exact this

/-- Comparison of two orientations: `+1` on the edges with the same direction in both, `-1` on the others. -/
noncomputable def agree (D D' : V → V → Prop) (e : Sym2 V) : ℤˣ :=
  if ∃ a b, e = s(a, b) ∧ D a b ∧ D' a b then 1 else -1

lemma agree_mk (hD : IsOrientation G D) {a b : V} (hab : G.Adj a b) (h : D a b) :
    agree D D' s(a, b) = if D' a b then 1 else -1 := by
  unfold agree
  refine if_congr ⟨?_, fun h' => ⟨a, b, rfl, h, h'⟩⟩ rfl rfl
  rintro ⟨x, y, hxy, h1, h2⟩
  rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact absurd h1 ((hD _ _ hab).1 h)

/-- If the orientation changes, the sign of `M` changes by the product of `agree` over the edges of `M`. -/
lemma HasSign.change (hD : IsOrientation G D) (hD' : IsOrientation G D') (h : IsPerfectMatching G M) {m : ℕ}
    {l₀ : Fin m × Bool ≃ V} {z : ℤˣ} (hz : HasSign D l₀ M z) : HasSign D' l₀ M (z * ∏ e ∈ M, agree D D' e) := by
  obtain ⟨l, hl, rfl⟩ := hz
  let φ : Fin m → Perm Bool := fun k => if D' (l (k, false)) (l (k, true)) then 1 else swap false true
  refine ⟨(prodCongrRight φ).trans l, fun k => ?_, ?_⟩
  · by_cases hk : D' (l (k, false)) (l (k, true))
    · simpa [φ, hk] using (hl k).1
    · have h1 : D' (l (k, true)) (l (k, false)) := by
        by_contra h2; exact hk ((hD' _ _ (h.1 _ (hl k).1)).2 h2)
      have h2 := (hl k).1
      rw [Sym2.eq_swap] at h2
      simpa [φ, hk, h1] using h2
  · have h1 : l₀.symm.trans ((prodCongrRight φ).trans l) =
        (l₀.symm.trans l).trans ((l.symm.trans (prodCongrRight φ)).trans l) := by ext x; simp
    rw [h1, Perm.sign_trans, Perm.sign_symm_trans_trans, Perm.sign_prodCongrRight, mul_comm]
    congr 1
    refine (Finset.prod_bij (fun k _ => s(l (k, false), l (k, true))) (fun k _ => (hl k).1) ?_ ?_ ?_)
    · intro a _ b _ hab
      rcases Sym2.eq_iff.1 hab with h2 | h2
      · exact (Prod.ext_iff.1 (l.injective h2.1)).1
      · exact (Prod.ext_iff.1 (l.injective h2.1)).1
    · intro e he
      induction e with | _ a b =>
      obtain ⟨⟨k, c⟩, hk⟩ := l.surjective a
      exact ⟨k, mem_univ _, h.uniq a (hl k).1 he (by rw [← hk]; cases c <;> simp) (Sym2.mem_mk_left _ _)⟩
    · intro k _
      rw [agree_mk hD (h.1 _ (hl k).1) (hl k).2]
      by_cases hk : D' (l (k, false)) (l (k, true)) <;> simp [φ, hk]

lemma prod_units {α : Type*} (S : Finset α) (f : α → ℤˣ) : ∏ x ∈ S, f x = (-1) ^ #{x ∈ S | f x = -1} := by
  rw [← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ => ?_
  rcases Int.units_eq_one_or (f x) with h | h <;> simp [h]

lemma odd_iff_prod {α : Type*} (S : Finset α) (f : α → ℤˣ) : Odd #{x ∈ S | f x = -1} ↔ ∏ x ∈ S, f x = -1 := by
  rw [prod_units]
  constructor
  · intro h; exact h.neg_one_pow
  · intro h
    by_contra h2
    rw [Nat.not_odd_iff_even] at h2
    rw [h2.neg_one_pow] at h
    exact absurd h (by decide)

/-- With a sign function `z`, property (b) says that the product of the signs is `-1`. -/
lemma odd_minus_iff (hD : IsOrientation G D) {m : ℕ} {l₀ : Fin m × Bool ≃ V} {S : Finset (Finset (Sym2 V))}
    (hS : ∀ M ∈ S, IsPerfectMatching G M) (z : Finset (Sym2 V) → ℤˣ) (hz : ∀ M ∈ S, HasSign D l₀ M (z M)) :
    Odd #{M ∈ S | HasSign D l₀ M (-1)} ↔ ∏ M ∈ S, z M = -1 := by
  rw [← odd_iff_prod]
  refine iff_of_eq (congrArg (fun T : Finset _ => Odd #T) (Finset.filter_congr fun M hM => ?_))
  exact ⟨fun h => (hz M hM).unique hD (hS M hM) h, fun h => h ▸ hz M hM⟩

/-- Property (b) does not depend on the orientation, if (a) holds. -/
theorem intractable_change (hD : IsOrientation G D) (hD' : IsOrientation G D') {m : ℕ} {l₀ : Fin m × Bool ≃ V}
    {S : Finset (Finset (Sym2 V))} (h : Intractable G D l₀ S) : Intractable G D' l₀ S := by
  obtain ⟨hS, hE, hO⟩ := h
  refine ⟨hS, hE, ?_⟩
  have h1 : ∀ M, ∃ z, M ∈ S → HasSign D l₀ M z := by
    intro M
    by_cases hM : M ∈ S
    · obtain ⟨l, hl⟩ := exists_lists hD (hS M hM) l₀
      exact ⟨_, fun _ => ⟨l, hl, rfl⟩⟩
    · exact ⟨1, fun h => absurd h hM⟩
  choose z hz using h1
  rw [odd_minus_iff hD hS z hz] at hO
  rw [odd_minus_iff hD' hS (fun M => z M * ∏ e ∈ M, agree D D' e) (fun M hM => (hz M hM).change hD hD' (hS M hM)),
    Finset.prod_mul_distrib, hO]
  have h2 : ∏ M ∈ S, ∏ e ∈ M, agree D D' e = ∏ e, ∏ M ∈ S with e ∈ M, agree D D' e := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun M _ => ?_
    rw [← Finset.prod_filter]; congr 1; ext e; simp
  rw [h2, Finset.prod_eq_one, mul_one]
  intro e _
  rw [Finset.prod_const]
  obtain ⟨r, hr⟩ := hE e
  rw [hr, pow_add, ← mul_pow, Int.units_mul_self, one_pow]

/-- A set with property (a) has an even number of members: count them by their edge at the vertex `x`. -/
lemma even_card {S : Finset (Finset (Sym2 V))} (hS : ∀ M ∈ S, IsPerfectMatching G M) (hE : EvenCover S) (x : V) :
    Even #S := by
  have h1 : #S = ∑ e with x ∈ e, #{M ∈ S | e ∈ M} := by
    have h2 : ∀ M ∈ S, 1 = #{e | x ∈ e ∧ e ∈ M} := by
      intro M hM
      obtain ⟨e, ⟨he, hx⟩, hu⟩ := (hS M hM).2 x
      symm
      rw [Finset.card_eq_one]
      refine ⟨e, ?_⟩
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hu f ⟨h.2, h.1⟩, fun h => h ▸ ⟨hx, he⟩⟩
    rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl h2]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : x ∈ e <;> simp [h]
  rw [h1]
  exact Finset.even_sum _ fun e _ => hE e

/-- An intractable set shows that the graph is not Pfaffian. -/
theorem not_isPfaffian_of_intractable (hD : IsOrientation G D) {m : ℕ} {l₀ : Fin m × Bool ≃ V}
    {S : Finset (Finset (Sym2 V))} (h : Intractable G D l₀ S) : ¬ IsPfaffian G := by
  rintro ⟨D', hD', hP⟩
  obtain ⟨hS, hE, hO⟩ := intractable_change hD hD' h
  obtain ⟨M, hM⟩ : ({M ∈ S | HasSign D' l₀ M (-1)} : Finset _).Nonempty := Finset.card_pos.1 hO.pos
  rw [Finset.mem_filter] at hM
  obtain ⟨hMS, l, hl, hs⟩ := hM
  have h1 : ({M ∈ S | HasSign D' l₀ M (-1)} : Finset _) = S := by
    refine Finset.filter_true_of_mem fun M' hM' => ?_
    obtain ⟨l', hl'⟩ := exists_lists hD' (hS M' hM') l₀
    refine ⟨l', hl', ?_⟩
    have h2 : l₀.symm.trans l' = (l₀.symm.trans l).trans (l.symm.trans l') := by ext x; simp
    rw [h2, Perm.sign_trans, hP M M' (hS M hMS) (hS M' hM') m l l' hl hl', hs, one_mul]
  rw [h1] at hO
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · exfalso
      have h3 : l₀.symm.trans l = 1 := by
        ext x; exact (l₀.symm x).1.elim0
      rw [h3] at hs; simp at hs
    · exact h0
  exact (Nat.not_even_iff_odd.2 hO) (even_card hS hE (l₀ (⟨0, hm⟩, false)))

/-! ## The graph -/

/-- The vertices `w1`, `w2` (here `w false`, `w true`), `u_i` and `v_i`, with `i` modulo `n`. -/
inductive Vtx (n : ℕ)
  | w (b : Bool)
  | u (i : ZMod n)
  | v (i : ZMod n)

open Vtx

/-- The edges `w1 v_i`, `w2 v_i`, `u_i v_i`, `u_i u_(i+1)`, with one direction for each. -/
inductive Arc (n : ℕ) : Vtx n → Vtx n → Prop
  | wv (b : Bool) (i : ZMod n) : Arc n (w b) (v i)
  | uv (i : ZMod n) : Arc n (u i) (v i)
  | uu (i : ZMod n) : Arc n (u i) (u (i + 1))

/-- The graph `G(k, ∅)` of Norine and Thomas, with `n = 2k + 1`. -/
def NT (n : ℕ) : SimpleGraph (Vtx n) := SimpleGraph.fromRel (Arc n)

def vtxEquiv (n : ℕ) : Vtx n ≃ Bool ⊕ ZMod n ⊕ ZMod n where
  toFun x := match x with
    | w b => .inl b
    | u i => .inr (.inl i)
    | v i => .inr (.inr i)
  invFun x := match x with
    | .inl b => w b
    | .inr (.inl i) => u i
    | .inr (.inr i) => v i
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with b | i | i <;> rfl

noncomputable instance (n : ℕ) [NeZero n] : Fintype (Vtx n) := Fintype.ofEquiv _ (vtxEquiv n).symm

lemma card_vtx (n : ℕ) [NeZero n] : Fintype.card (Vtx n) = 2 * n + 2 := by
  rw [Fintype.card_congr (vtxEquiv n)]
  simp [ZMod.card]; omega

section Family
variable {n : ℕ}

lemma one_ne (h3 : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 1 n).1 (by simpa using h)
  have := Nat.le_of_dvd one_pos this
  omega

lemma two_ne (h3 : 3 ≤ n) : (1 + 1 : ZMod n) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 n).1 (by push_cast; rw [← h]; norm_num)
  have := Nat.le_of_dvd two_pos this
  omega

lemma add_ne (h3 : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h; exact one_ne h3 (by simpa using h)

lemma add_add_ne (h3 : 3 ≤ n) (i : ZMod n) : i + 1 + 1 ≠ i := by
  intro h; rw [add_assoc] at h; exact two_ne h3 (by simpa using h)

lemma adj_iff (h3 : 3 ≤ n) (a b : Vtx n) : (NT n).Adj a b ↔ Arc n a b ∨ Arc n b a := by
  unfold NT
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rcases h with h | h <;>
  · obtain ⟨x, y, hx, hy, h'⟩ : ∃ x y, a = x ∧ a = y ∧ Arc n x y := ⟨a, a, rfl, rfl, h⟩
    cases h' with
    | wv b i => rw [hx] at hy; cases hy
    | uv i => rw [hx] at hy; cases hy
    | uu i => rw [hx, u.injEq] at hy; exact add_ne h3 i hy.symm

lemma arc_isOrientation (h3 : 3 ≤ n) : IsOrientation (NT n) (Arc n) := by
  intro a b hab
  rw [adj_iff h3] at hab
  constructor
  · rintro (_ | _ | _) h
    · cases h
    · cases h
    · rename_i i
      generalize hx : u (i + 1) = x at h
      generalize hy : u i = y at h
      cases h
      · cases hx
      · cases hy
      · simp only [u.injEq] at hx hy
        rw [← hx] at hy
        exact add_add_ne h3 i hy.symm
  · intro h; exact hab.resolve_right h

variable [NeZero n]

/-- The perfect matchings: `w1`, `w2` go to `v_i`, `v_(i+1)` in one of the two orders (`s`), `u_i` to `u_(i+1)`,
and every other `u_j` to `v_j`. -/
noncomputable def mat (i : ZMod n) (s : Bool) : Finset (Sym2 (Vtx n)) :=
  {s(w s, v i), s(w (!s), v (i + 1)), s(u i, u (i + 1))} ∪
    ({j | j ≠ i ∧ j ≠ i + 1} : Finset (ZMod n)).image fun j => s(u j, v j)

lemma wv_mem {i j : ZMod n} {s b : Bool} : s(w b, v j) ∈ mat i s ↔ (b = s ∧ j = i) ∨ (b = !s ∧ j = i + 1) := by
  simp [mat]

lemma uv_mem {i j : ZMod n} {s : Bool} : s(u j, v j) ∈ mat i s ↔ j ≠ i ∧ j ≠ i + 1 := by
  simp [mat]

lemma uu_mem (h3 : 3 ≤ n) {i j : ZMod n} {s : Bool} : s(u j, u (j + 1)) ∈ mat i s ↔ j = i := by
  simp only [mat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ((h | h | h) | ⟨_, _, h⟩)
    · simp at h
    · simp at h
    · simp only [u.injEq] at h
      rcases h with h | h
      · exact h.1
      · exfalso; have := h.2; rw [h.1] at this; exact add_add_ne h3 i this
    · simp at h
  · rintro rfl; simp

lemma mem_mat {i : ZMod n} {s : Bool} {e : Sym2 (Vtx n)} (h : e ∈ mat i s) :
    e = s(w s, v i) ∨ e = s(w (!s), v (i + 1)) ∨ e = s(u i, u (i + 1)) ∨ ∃ j, (j ≠ i ∧ j ≠ i + 1) ∧ e = s(u j, v j) := by
  simp only [mat, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at h
  rcases h with (h | h | h) | ⟨j, hj, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨j, hj, h.symm⟩))

lemma mat_isPerfectMatching (h3 : 3 ≤ n) (i : ZMod n) (s : Bool) : IsPerfectMatching (NT n) (mat i s) := by
  constructor
  · intro e he
    rcases mem_mat he with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> rw [SimpleGraph.mem_edgeSet, adj_iff h3] <;> left
    · exact .wv _ _
    · exact .wv _ _
    · exact .uu _
    · exact .uv _
  · have h1 := add_ne h3 i
    rintro (b | j | j)
    · by_cases hb : b = s
      · subst hb
        refine ⟨s(w b, v i), ⟨wv_mem.2 (.inl ⟨rfl, rfl⟩), by simp⟩, ?_⟩
        rintro e ⟨he, hx⟩
        rcases mem_mat he with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> simp at hx ⊢
      · have hb : b = !s := by revert hb; cases b <;> cases s <;> decide
        subst hb
        refine ⟨s(w (!s), v (i + 1)), ⟨wv_mem.2 (.inr ⟨rfl, rfl⟩), by simp⟩, ?_⟩
        rintro e ⟨he, hx⟩
        rcases mem_mat he with rfl | rfl | rfl | ⟨j, -, rfl⟩ <;> simp at hx ⊢
    · by_cases hj : j = i ∨ j = i + 1
      · refine ⟨s(u i, u (i + 1)), ⟨(uu_mem h3).2 rfl, by simpa using hj⟩, ?_⟩
        rintro e ⟨he, hx⟩
        rcases mem_mat he with rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;> simp at hx ⊢
        subst hx; exact absurd hj (by simpa using hk)
      · rw [not_or] at hj
        refine ⟨s(u j, v j), ⟨uv_mem.2 hj, by simp⟩, ?_⟩
        rintro e ⟨he, hx⟩
        rcases mem_mat he with rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;> simp at hx ⊢
        · exact absurd hx (by simpa using hj)
        · exact hx.symm
    · by_cases hj : j = i
      · subst hj
        refine ⟨s(w s, v j), ⟨wv_mem.2 (.inl ⟨rfl, rfl⟩), by simp⟩, ?_⟩
        rintro e ⟨he, hx⟩
        rcases mem_mat he with rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;> simp at hx ⊢
        · exact absurd hx (by simpa using h1)
        · exact absurd hx.symm hk.1
      · by_cases hj' : j = i + 1
        · subst hj'
          refine ⟨s(w (!s), v (i + 1)), ⟨wv_mem.2 (.inr ⟨rfl, rfl⟩), by simp⟩, ?_⟩
          rintro e ⟨he, hx⟩
          rcases mem_mat he with rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;> simp at hx ⊢
          · exact absurd hx (by simpa using h1)
          · exact absurd hx.symm hk.2
        · refine ⟨s(u j, v j), ⟨uv_mem.2 ⟨hj, hj'⟩, by simp⟩, ?_⟩
          rintro e ⟨he, hx⟩
          rcases mem_mat he with rfl | rfl | rfl | ⟨k, hk, rfl⟩ <;> simp at hx ⊢
          · exact hj hx
          · exact hj' hx
          · exact hx.symm

omit [NeZero n] in
/-- The possible edges at `v j`. -/
lemma at_v (h3 : 3 ≤ n) {M : Finset (Sym2 (Vtx n))} (hM : IsPerfectMatching (NT n) M) (j : ZMod n) :
    s(u j, v j) ∈ M ∨ ∃ b, s(w b, v j) ∈ M := by
  obtain ⟨e, ⟨he, hx⟩, -⟩ := hM.2 (v j)
  obtain ⟨y, rfl⟩ := hx
  have := hM.1 _ he
  rw [SimpleGraph.mem_edgeSet, adj_iff h3] at this
  rw [Sym2.eq_swap] at he
  rcases this with h | h
  · cases h
  · cases h
    · exact .inr ⟨_, he⟩
    · exact .inl he

omit [NeZero n] in
lemma at_w (h3 : 3 ≤ n) {M : Finset (Sym2 (Vtx n))} (hM : IsPerfectMatching (NT n) M) (b : Bool) :
    ∃ j, s(w b, v j) ∈ M := by
  obtain ⟨e, ⟨he, hx⟩, -⟩ := hM.2 (w b)
  obtain ⟨y, rfl⟩ := hx
  have := hM.1 _ he
  rw [SimpleGraph.mem_edgeSet, adj_iff h3] at this
  rcases this with h | h
  · cases h; exact ⟨_, he⟩
  · cases h

omit [NeZero n] in
lemma at_u (h3 : 3 ≤ n) {M : Finset (Sym2 (Vtx n))} (hM : IsPerfectMatching (NT n) M) (j : ZMod n) :
    s(u j, v j) ∈ M ∨ s(u j, u (j + 1)) ∈ M ∨ ∃ i, j = i + 1 ∧ s(u i, u (i + 1)) ∈ M := by
  obtain ⟨e, ⟨he, hx⟩, -⟩ := hM.2 (u j)
  obtain ⟨y, rfl⟩ := hx
  have := hM.1 _ he
  rw [SimpleGraph.mem_edgeSet, adj_iff h3] at this
  rcases this with h | h
  · cases h
    · exact .inl he
    · exact .inr (.inl he)
  · generalize hz : u j = z at h
    cases h
    · cases hz
    · cases hz
    · rename_i i
      simp only [u.injEq] at hz
      subst hz
      exact .inr (.inr ⟨i, rfl, by rwa [Sym2.eq_swap] at he⟩)

/-- Two edges determine the perfect matching. -/
lemma eq_mat (h3 : 3 ≤ n) {M : Finset (Sym2 (Vtx n))} (hM : IsPerfectMatching (NT n) M) {i : ZMod n} {s : Bool}
    (h1 : s(w s, v i) ∈ M) (h2 : s(w (!s), v (i + 1)) ∈ M) (h4 : s(u i, u (i + 1)) ∈ M) : M = mat i s := by
  refine ((mat_isPerfectMatching h3 i s).eq_of_subset hM fun e he => ?_).symm
  rcases mem_mat he with rfl | rfl | rfl | ⟨j, hj, rfl⟩
  · exact h1
  · exact h2
  · exact h4
  · rcases at_v h3 hM j with h | ⟨b, h⟩
    · exact h
    · exfalso
      by_cases hb : b = s
      · subst hb
        have := hM.uniq (w b) h h1 (by simp) (by simp)
        simp at this; exact hj.1 this
      · have hb : b = !s := by revert hb; cases b <;> cases s <;> decide
        subst hb
        have := hM.uniq (w (!s)) h h2 (by simp) (by simp)
        simp at this; exact hj.2 this

/-- The perfect matchings of the graph are exactly the `2n` sets `mat i s`. -/
theorem isPerfectMatching_iff (h3 : 3 ≤ n) (M : Finset (Sym2 (Vtx n))) :
    IsPerfectMatching (NT n) M ↔ ∃ i s, M = mat i s := by
  refine ⟨fun hM => ?_, fun ⟨i, s, h⟩ => h ▸ mat_isPerfectMatching h3 i s⟩
  obtain ⟨a, ha⟩ := at_w h3 hM false
  -- the edge at `w` with a given vertex `v c`, where `u c` goes to another `u`
  have key : ∀ c, c ≠ a → s(u c, v c) ∉ M → s(w true, v c) ∈ M := by
    intro c hc hcM
    rcases at_v h3 hM c with h | ⟨b, h⟩
    · exact absurd h hcM
    · cases b
      · have := hM.uniq (w false) h ha (by simp) (by simp)
        simp at this; exact absurd this hc
      · exact h
  rcases at_u h3 hM a with h | h | ⟨i, rfl, h⟩
  · have := hM.uniq (v a) h ha (by simp) (by simp)
    simp at this
  · refine ⟨a, false, eq_mat h3 hM ha (key _ (add_ne h3 a) fun h' => ?_) h⟩
    have := hM.uniq (u (a + 1)) h' h (by simp) (by simp)
    simp at this
  · refine ⟨i, true, eq_mat h3 hM (key _ (add_ne h3 i).symm fun h' => ?_) ha h⟩
    have := hM.uniq (u i) h' h (by simp) (by simp)
    simp at this

lemma mat_injective (h3 : 3 ≤ n) : Function.Injective fun p : ZMod n × Bool => mat p.1 p.2 := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  simp only at h
  have h1 : i = j := (uu_mem h3 (s := t)).1 (h ▸ (uu_mem h3).2 rfl)
  subst h1
  have h2 : s(w s, v i) ∈ mat i t := h ▸ wv_mem.2 (.inl ⟨rfl, rfl⟩)
  rcases wv_mem.1 h2 with h2 | h2
  · rw [h2.1]
  · exact absurd h2.2.symm (add_ne h3 i)

/-- The set of all perfect matchings. -/
noncomputable def allMat (n : ℕ) [NeZero n] : Finset (Finset (Sym2 (Vtx n))) :=
  Finset.univ.image fun p : ZMod n × Bool => mat p.1 p.2

lemma mem_allMat (h3 : 3 ≤ n) (M : Finset (Sym2 (Vtx n))) : M ∈ allMat n ↔ IsPerfectMatching (NT n) M := by
  rw [isPerfectMatching_iff h3]
  simp only [allMat, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, s, h⟩ => ⟨i, s, h.symm⟩, fun ⟨i, s, h⟩ => ⟨i, s, h.symm⟩⟩

lemma card_allMat (h3 : 3 ≤ n) : #(allMat n) = 2 * n := by
  rw [allMat, Finset.card_image_of_injective _ (mat_injective h3)]
  simp [ZMod.card, mul_comm]

/-! ## Sets with property (a) -/

omit [NeZero n] in
lemma mem_iff_of_even {S : Finset (Finset (Sym2 (Vtx n)))} {e : Sym2 (Vtx n)} {A B : Finset (Sym2 (Vtx n))}
    (hE : EvenCover S) (hA : e ∈ A) (hB : e ∈ B) (h : ∀ M ∈ S, e ∈ M → M = A ∨ M = B) : A ∈ S ↔ B ∈ S := by
  have h1 := hE e
  by_contra h2
  have h3 : ∃ C, ({M ∈ S | e ∈ M} : Finset _) = {C} := by
    by_cases hAS : A ∈ S
    · have hBS : B ∉ S := fun hBS => h2 ⟨fun _ => hBS, fun _ => hAS⟩
      refine ⟨A, Finset.ext fun M => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hM => (h M hM.1 hM.2).resolve_right fun h' => hBS (h' ▸ hM.1), fun hM => hM ▸ ⟨hAS, hA⟩⟩
    · have hBS : B ∈ S := by by_contra hBS; exact h2 ⟨fun h => absurd h hAS, fun h => absurd h hBS⟩
      refine ⟨B, Finset.ext fun M => ?_⟩
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hM => (h M hM.1 hM.2).resolve_left fun h' => hAS (h' ▸ hM.1), fun hM => hM ▸ ⟨hBS, hB⟩⟩
  obtain ⟨C, hC⟩ := h3
  rw [hC, Finset.card_singleton] at h1
  exact absurd h1 (by decide)

/-- A set of perfect matchings that covers every edge an even number of times is empty or contains all of them. -/
theorem evenCover_eq (h3 : 3 ≤ n) {S : Finset (Finset (Sym2 (Vtx n)))} (hS : ∀ M ∈ S, IsPerfectMatching (NT n) M)
    (hE : EvenCover S) (hne : S.Nonempty) : S = allMat n := by
  have hS' : ∀ M ∈ S, ∃ i s, M = mat i s := fun M hM => (isPerfectMatching_iff h3 M).1 (hS M hM)
  -- the edge `u_i u_(i+1)`
  have h1 : ∀ i, mat i false ∈ S ↔ mat i true ∈ S := by
    intro i
    refine mem_iff_of_even hE ((uu_mem h3).2 rfl) ((uu_mem h3).2 rfl) ?_
    intro M hM he
    obtain ⟨j, s, rfl⟩ := hS' M hM
    obtain rfl := (uu_mem h3).1 he
    cases s
    · exact .inl rfl
    · exact .inr rfl
  -- the edge `w2 v_(i+1)`
  have h2 : ∀ i, mat i false ∈ S ↔ mat (i + 1) true ∈ S := by
    intro i
    refine mem_iff_of_even (e := s(w true, v (i + 1))) hE (wv_mem.2 (.inr ⟨rfl, rfl⟩)) (wv_mem.2 (.inl ⟨rfl, rfl⟩)) ?_
    intro M hM he
    obtain ⟨j, s, rfl⟩ := hS' M hM
    rcases wv_mem.1 he with ⟨rfl, rfl⟩ | ⟨h, h'⟩
    · exact .inr rfl
    · obtain rfl := add_right_cancel h'
      cases s
      · exact .inl rfl
      · simp at h
  have h4 : ∀ i, mat i false ∈ S → ∀ k : ℕ, mat (i + (k : ZMod n)) false ∈ S := by
    intro i hi k
    induction k with
    | zero => simpa using hi
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact (h1 _).2 ((h2 _).1 ih)
  obtain ⟨M, hM⟩ := hne
  obtain ⟨i, s, rfl⟩ := hS' M hM
  have hi : mat i false ∈ S := by cases s; exacts [hM, (h1 i).2 hM]
  have h5 : ∀ j, mat j false ∈ S := by
    intro j
    have := h4 i hi (j - i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  ext M
  rw [mem_allMat h3]
  refine ⟨hS M, fun h => ?_⟩
  obtain ⟨j, t, rfl⟩ := (isPerfectMatching_iff h3 M).1 h
  cases t
  · exact h5 j
  · exact (h1 j).1 (h5 j)

lemma even_filter (e : Sym2 (Vtx n)) (h3 : 3 ≤ n) (g : ZMod n × Bool → ZMod n × Bool) (hg : ∀ p, (g p).2 = !p.2)
    (hgg : ∀ p, g (g p) = p) (h : ∀ p, e ∈ mat p.1 p.2 → e ∈ mat (g p).1 (g p).2) : Even #{M ∈ allMat n | e ∈ M} := by
  have h1 : #{M ∈ allMat n | e ∈ M} = #{p : ZMod n × Bool | e ∈ mat p.1 p.2} := by
    rw [allMat, Finset.filter_image, Finset.card_image_of_injective _ (mat_injective h3)]
  rw [h1]
  have h2 : ∑ p : ZMod n × Bool with e ∈ mat p.1 p.2, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun p _ => g p) (fun _ _ => by decide) ?_ ?_ (fun p _ => hgg p)
    · intro p _ _ hp
      have := hg p; rw [hp] at this; revert this; cases p.2 <;> decide
    · intro p hp
      simpa using h p (by simpa using hp)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  exact even_iff_two_dvd.2 ((ZMod.natCast_eq_zero_iff _ 2).1 h2)

/-- The set of all perfect matchings covers every edge an even number of times. -/
theorem allMat_evenCover (h3 : 3 ≤ n) : EvenCover (allMat n) := by
  intro e
  by_cases hw : ∃ b j, e = s(w b, v j)
  · obtain ⟨b, j, rfl⟩ := hw
    refine even_filter _ h3 (fun p => (if p.2 = b then p.1 - 1 else p.1 + 1, !p.2)) (fun _ => rfl) ?_ ?_
    · rintro ⟨i, s⟩
      cases s <;> cases b <;> simp
    · rintro ⟨i, s⟩ h
      simp only [wv_mem] at h ⊢
      cases s <;> cases b <;> simp_all
  · refine even_filter _ h3 (fun p => (p.1, !p.2)) (fun _ => rfl) (fun _ => by simp) ?_
    rintro ⟨i, s⟩ h
    rcases mem_mat h with rfl | rfl | rfl | ⟨j, hj, rfl⟩
    · exact absurd ⟨_, _, rfl⟩ hw
    · exact absurd ⟨_, _, rfl⟩ hw
    · exact (uu_mem h3).2 rfl
    · exact uv_mem.2 hj

/-! ## The signs -/

omit [NeZero n] in
lemma swap_wv (i : ZMod n) (b : Bool) : swap (v i) (v (i + 1)) (w b) = w b :=
  swap_apply_of_ne_of_ne (by simp) (by simp)

omit [NeZero n] in
lemma swap_u (i j : ZMod n) : swap (v i) (v (i + 1)) (u j) = u j :=
  swap_apply_of_ne_of_ne (by simp) (by simp)

/-- Exchange `v_i` and `v_(i+1)`: a listing of `mat i false` becomes a listing of `mat i true`. -/
lemma lists_swap (h3 : 3 ≤ n) (i : ZMod n) {m : ℕ} {l : Fin m × Bool ≃ Vtx n} (hl : Lists (Arc n) (mat i false) l) :
    Lists (Arc n) (mat i true) (l.trans (swap (v i) (v (i + 1)))) := by
  intro k
  obtain ⟨h1, h2⟩ := hl k
  simp only [Equiv.trans_apply]
  generalize l (k, false) = a at h1 h2 ⊢
  generalize l (k, true) = b at h1 h2 ⊢
  cases h2 with
  | wv b j =>
    rw [swap_wv]
    rcases wv_mem.1 h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [swap_apply_left]; exact ⟨wv_mem.2 (.inr ⟨rfl, rfl⟩), .wv _ _⟩
    · rw [swap_apply_right]; exact ⟨wv_mem.2 (.inl ⟨rfl, rfl⟩), .wv _ _⟩
  | uv j =>
    have hj := uv_mem.1 h1
    rw [swap_u, swap_apply_of_ne_of_ne (by simpa using hj.1) (by simpa using hj.2)]
    exact ⟨uv_mem.2 hj, .uv _⟩
  | uu j =>
    rw [swap_u, swap_u]
    exact ⟨(uu_mem h3).2 ((uu_mem h3).1 h1), .uu _⟩

/-- For odd `n >= 3` the set of all perfect matchings is intractable, for every orientation and every first listing. -/
theorem allMat_intractable (h3 : 3 ≤ n) (hn : Odd n) {D : Vtx n → Vtx n → Prop} (hD : IsOrientation (NT n) D) {m : ℕ}
    (l₀ : Fin m × Bool ≃ Vtx n) : Intractable (NT n) D l₀ (allMat n) := by
  have hA := arc_isOrientation h3
  refine intractable_change hA hD ⟨fun M hM => (mem_allMat h3 M).1 hM, allMat_evenCover h3, ?_⟩
  have h1 : ∀ i : ZMod n, ∃ z : ℤˣ, HasSign (Arc n) l₀ (mat i false) z ∧ HasSign (Arc n) l₀ (mat i true) (-z) := by
    intro i
    obtain ⟨l, hl⟩ := exists_lists hA (mat_isPerfectMatching h3 i false) l₀
    refine ⟨_, ⟨l, hl, rfl⟩, ⟨_, lists_swap h3 i hl, ?_⟩⟩
    rw [← Equiv.trans_assoc, Perm.sign_trans, Perm.sign_swap (by simpa using (add_ne h3 i).symm), neg_one_mul]
  choose z hz hz' using h1
  have h2 : ∀ M, ∃ y, ∀ p : ZMod n × Bool, mat p.1 p.2 = M → y = if p.2 then -z p.1 else z p.1 := by
    intro M
    by_cases hM : ∃ p : ZMod n × Bool, mat p.1 p.2 = M
    · obtain ⟨p, rfl⟩ := hM
      exact ⟨_, fun q hq => by rw [mat_injective h3 hq]⟩
    · exact ⟨1, fun p hp => absurd ⟨p, hp⟩ hM⟩
  choose y hy using h2
  rw [odd_minus_iff hA (fun M hM => (mem_allMat h3 M).1 hM) y, allMat,
    Finset.prod_image fun a _ b _ h => mat_injective h3 h, Fintype.prod_prod_type]
  · have h4 : ∀ i : ZMod n, ∏ s : Bool, y (mat i s) = -1 := by
      intro i
      rw [Fintype.prod_bool, hy _ (i, true) rfl, hy _ (i, false) rfl]
      simp [Int.units_mul_self]
    simp only [h4, Finset.prod_const, Finset.card_univ, ZMod.card]
    exact hn.neg_one_pow
  · intro M hM
    obtain ⟨⟨i, s⟩, -, rfl⟩ := Finset.mem_image.1 hM
    rw [hy _ (i, s) rfl]
    cases s
    · exact hz i
    · exact hz' i

/-! ## Results -/

/-- **Theorem.** For odd `n >= 3`, every orientation and every first listing: a set of perfect matchings is
intractable exactly if it is the set of all `2n` perfect matchings. -/
theorem intractable_iff (h3 : 3 ≤ n) (hn : Odd n) {D : Vtx n → Vtx n → Prop} (hD : IsOrientation (NT n) D) {m : ℕ}
    (l₀ : Fin m × Bool ≃ Vtx n) (S : Finset (Finset (Sym2 (Vtx n)))) :
    Intractable (NT n) D l₀ S ↔ ∀ M, M ∈ S ↔ IsPerfectMatching (NT n) M := by
  constructor
  · intro h M
    rw [evenCover_eq h3 h.1 h.2.1 ((Finset.card_pos.1 h.2.2.pos).mono (Finset.filter_subset _ _)), mem_allMat h3]
  · intro h
    have : S = allMat n := Finset.ext fun M => (h M).trans (mem_allMat h3 M).symm
    rw [this]; exact allMat_intractable h3 hn hD l₀

/-- The number of members is `2n`. -/
theorem card_of_intractable (h3 : 3 ≤ n) (hn : Odd n) {D : Vtx n → Vtx n → Prop} (hD : IsOrientation (NT n) D) {m : ℕ}
    (l₀ : Fin m × Bool ≃ Vtx n) (S : Finset (Finset (Sym2 (Vtx n)))) (h : Intractable (NT n) D l₀ S) : #S = 2 * n := by
  have : S = allMat n := Finset.ext fun M => ((intractable_iff h3 hn hD l₀ S).1 h M).trans (mem_allMat h3 M).symm
  rw [this, card_allMat h3]

lemma exists_listing (n : ℕ) [NeZero n] : Nonempty (Fin (n + 1) × Bool ≃ Vtx n) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [card_vtx]; simp; omega

theorem not_isPfaffian (h3 : 3 ≤ n) (hn : Odd n) : ¬ IsPfaffian (NT n) := by
  obtain ⟨l₀⟩ := exists_listing n
  exact not_isPfaffian_of_intractable (arc_isOrientation h3) (allMat_intractable h3 hn (arc_isOrientation h3) l₀)

end Family

/-- Conjecture 1 of Little and Rendl (1991): in any non-Pfaffian graph the smallest intractable set of 1-factors has 6 members. -/
def Conjecture1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ IsPfaffian G →
    ∀ D, IsOrientation G D → ∀ (m : ℕ) (l₀ : Fin m × Bool ≃ V),
      IsLeast {k | ∃ S, Intractable G D l₀ S ∧ #S = k} 6

/-- **Conjecture 1 is false.** -/
theorem conjecture1_false : ¬ Conjecture1 := by
  intro h
  have h5 : (3 : ℕ) ≤ 5 := by norm_num
  have ho : Odd 5 := by decide
  obtain ⟨l₀⟩ := exists_listing 5
  obtain ⟨S, hS, h6⟩ := (h (Vtx 5) (NT 5) (not_isPfaffian h5 ho) (Arc 5) (arc_isOrientation h5) _ l₀).1
  have := card_of_intractable h5 ho (arc_isOrientation h5) l₀ S hS
  omega

/-- No bound holds: for every `N` there is a non-Pfaffian graph in which every intractable set of 1-factors has more than `N`
members, and there is one. -/
theorem no_bound (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), ¬ IsPfaffian G ∧
    ∀ D, IsOrientation G D → ∀ (m : ℕ) (l₀ : Fin m × Bool ≃ V),
      (∃ S, Intractable G D l₀ S) ∧ ∀ S, Intractable G D l₀ S → N < #S := by
  have h3 : 3 ≤ 2 * N + 3 := by omega
  have ho : Odd (2 * N + 3) := ⟨N + 1, by ring⟩
  refine ⟨Vtx (2 * N + 3), inferInstance, NT (2 * N + 3), not_isPfaffian h3 ho, fun D hD m l₀ =>
    ⟨⟨_, allMat_intractable h3 ho hD l₀⟩, fun S hS => ?_⟩⟩
  rw [card_of_intractable h3 ho hD l₀ S hS]; omega

end MatchingSigns

#print axioms MatchingSigns.intractable_iff
#print axioms MatchingSigns.card_of_intractable
#print axioms MatchingSigns.not_isPfaffian
#print axioms MatchingSigns.conjecture1_false
#print axioms MatchingSigns.no_bound
#print axioms MatchingSigns.intractable_change
