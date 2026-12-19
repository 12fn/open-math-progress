import Mathlib

/-!
# 2(3P₂ ∨ O₂) has no local antimagic labelling with at most three induced colours

Counterexample to Conjecture 4.1 of Lau–Shiu, arXiv:2410.17674 (case r = s = 1, m = 2).
This file: the arithmetic core, on an explicit edge type.
-/

namespace Antimagic

/-- Sum of `n` distinct positive naturals is at least `n(n+1)/2`. -/
theorem finset_min_sum : ∀ (n : ℕ) (s : Finset ℕ), s.card = n → (∀ x ∈ s, 1 ≤ x) →
    n * (n + 1) ≤ 2 * ∑ x ∈ s, x := by
  intro n
  induction n with
  | zero => intro s _ _; simp
  | succ k ih =>
    intro s hs hpos
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    have hMs : s.max' hne ∈ s := Finset.max'_mem s hne
    have hsub : s ⊆ Finset.Icc 1 (s.max' hne) := by
      intro x hx; rw [Finset.mem_Icc]; exact ⟨hpos x hx, Finset.le_max' s x hx⟩
    have hcard : k + 1 ≤ s.max' hne := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc, hs] at this; omega
    have h1 := ih (s.erase (s.max' hne)) (by rw [Finset.card_erase_of_mem hMs, hs]; rfl)
      (fun x hx => hpos x (Finset.mem_of_mem_erase hx))
    have h2 : ∑ x ∈ s, x = s.max' hne + ∑ x ∈ s.erase (s.max' hne), x :=
      (Finset.add_sum_erase s (fun x => x) hMs).symm
    rw [h2]; nlinarith

theorem inj_min_sum {α : Type*} [Fintype α] [DecidableEq α] (h : α → ℕ)
    (hinj : Function.Injective h) (hpos : ∀ a, 1 ≤ h a) :
    Fintype.card α * (Fintype.card α + 1) ≤ 2 * ∑ a, h a := by
  have := finset_min_sum (Fintype.card α) (Finset.univ.image h)
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ])
    (by intro x hx; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx; exact hpos a)
  rwa [Finset.sum_image (fun a _ b _ hab => hinj hab)] at this

/-- Edges of `2(3P₂ ∨ O₂)`: copy `c`, and either the path edge `u_i v_i` (`inl i`) or the spoke from
`u_i` (`s = false`) / `v_i` (`s = true`) to `x_j` (`inr (i, s, j)`). -/
abbrev E := Fin 2 × (Fin 3 ⊕ (Fin 3 × Bool × Fin 2))

/-- induced colour of `u_i` (`s = false`) or `v_i` (`s = true`) in copy `c` -/
def su (g : E → ℕ) (c : Fin 2) (i : Fin 3) (s : Bool) : ℕ :=
  g (c, Sum.inl i) + g (c, Sum.inr (i, s, 0)) + g (c, Sum.inr (i, s, 1))

/-- induced colour of `x_j` in copy `c` -/
def sx (g : E → ℕ) (c : Fin 2) (j : Fin 2) : ℕ :=
  ∑ i : Fin 3, (g (c, Sum.inr (i, false, j)) + g (c, Sum.inr (i, true, j)))

/-- One path edge `u v` and one `x`: three pairwise different colours from `{A,B,C}`. -/
theorem tri (A B C p a a' x : ℕ)
    (h : p + a = A ∨ p + a = B ∨ p + a = C) (h' : p + a' = A ∨ p + a' = B ∨ p + a' = C)
    (hx : x = A ∨ x = B ∨ x = C) (n : p + a ≠ p + a') (m : p + a ≠ x) (m' : p + a' ≠ x)
    (g : 3 ≤ a) (g' : 3 ≤ a') :
    (A ≠ B ∧ A ≠ C ∧ B ≠ C) ∧ (p + a) + (p + a') + x = A + B + C ∧
    (A ≠ x → p + 3 ≤ A) ∧ (B ≠ x → p + 3 ≤ B) ∧ (C ≠ x → p + 3 ≤ C) := by
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> intro hne <;> omega

theorem same (A B C u v x x1 : ℕ) (hu : u = A ∨ u = B ∨ u = C) (hv : v = A ∨ v = B ∨ v = C)
    (hx : x = A ∨ x = B ∨ x = C) (hx1 : x1 = A ∨ x1 = B ∨ x1 = C)
    (n : u ≠ v) (m : u ≠ x) (m' : v ≠ x) (k : u ≠ x1) (k' : v ≠ x1) : x1 = x := by
  omega

/-- One copy: abstract arithmetic. `p i` path labels, `a i` / `a' i` spoke-pair sums at `u_i` / `v_i`. -/
theorem copy_lemma (A B C p0 p1 p2 a0 a0' a1 a1' a2 a2' x0 x1 : ℕ)
    (h0 : p0 + a0 = A ∨ p0 + a0 = B ∨ p0 + a0 = C) (h0' : p0 + a0' = A ∨ p0 + a0' = B ∨ p0 + a0' = C)
    (h1 : p1 + a1 = A ∨ p1 + a1 = B ∨ p1 + a1 = C) (h1' : p1 + a1' = A ∨ p1 + a1' = B ∨ p1 + a1' = C)
    (h2 : p2 + a2 = A ∨ p2 + a2 = B ∨ p2 + a2 = C) (h2' : p2 + a2' = A ∨ p2 + a2' = B ∨ p2 + a2' = C)
    (hx0 : x0 = A ∨ x0 = B ∨ x0 = C) (hx1 : x1 = A ∨ x1 = B ∨ x1 = C)
    (n0 : p0 + a0 ≠ p0 + a0') (n1 : p1 + a1 ≠ p1 + a1') (n2 : p2 + a2 ≠ p2 + a2')
    (m0 : p0 + a0 ≠ x0) (m0' : p0 + a0' ≠ x0) (m1 : p1 + a1 ≠ x0) (m1' : p1 + a1' ≠ x0)
    (m2 : p2 + a2 ≠ x0) (m2' : p2 + a2' ≠ x0) (k0 : p0 + a0 ≠ x1) (k0' : p0 + a0' ≠ x1)
    (g0 : 3 ≤ a0) (g0' : 3 ≤ a0') (g1 : 3 ≤ a1) (g1' : 3 ≤ a1') (g2 : 3 ≤ a2) (g2' : 3 ≤ a2')
    (hs : x0 + x1 = a0 + a0' + a1 + a1' + a2 + a2') :
    (A ≠ B ∧ A ≠ C ∧ B ≠ C) ∧ 2 * (p0 + p1 + p2) + 5 * x0 = 3 * (A + B + C) ∧
    a0 + a0' + a1 + a1' + a2 + a2' = 2 * x0 ∧
    (A ≠ x0 → p0 + p1 + p2 + 9 ≤ 3 * A) ∧ (B ≠ x0 → p0 + p1 + p2 + 9 ≤ 3 * B) ∧
    (C ≠ x0 → p0 + p1 + p2 + 9 ≤ 3 * C) := by
  obtain ⟨hd, s0, wA0, wB0, wC0⟩ := tri A B C p0 a0 a0' x0 h0 h0' hx0 n0 m0 m0' g0 g0'
  obtain ⟨-, s1, wA1, wB1, wC1⟩ := tri A B C p1 a1 a1' x0 h1 h1' hx0 n1 m1 m1' g1 g1'
  obtain ⟨-, s2, wA2, wB2, wC2⟩ := tri A B C p2 a2 a2' x0 h2 h2' hx0 n2 m2 m2' g2 g2'
  have e1 : x1 = x0 := same A B C _ _ x0 x1 h0 h0' hx0 hx1 n0 m0 m0' k0 k0'
  clear h0 h0' h1 h1' h2 h2' hx0 hx1 n0 n1 n2 m0 m0' m1 m1' m2 m2' k0 k0'
  refine ⟨hd, by omega, by omega, ?_, ?_, ?_⟩
  · intro h; have := wA0 h; have := wA1 h; have := wA2 h; omega
  · intro h; have := wB0 h; have := wB1 h; have := wB2 h; omega
  · intro h; have := wC0 h; have := wC1 h; have := wC2 h; omega

set_option maxHeartbeats 3200000 in
/-- **Core theorem.** No injective labelling of the 30 edges of `2(3P₂ ∨ O₂)` by `1..30` makes adjacent
vertices receive different sums while all vertex sums lie in a set `{A, B, C}`. -/
theorem core (g : E → ℕ) (hinj : Function.Injective g) (hr : ∀ e, 1 ≤ g e ∧ g e ≤ 30) (A B C : ℕ)
    (hU : ∀ c i s, su g c i s = A ∨ su g c i s = B ∨ su g c i s = C)
    (hX : ∀ c j, sx g c j = A ∨ sx g c j = B ∨ sx g c j = C)
    (hUV : ∀ c i, su g c i false ≠ su g c i true)
    (hUX : ∀ c i s j, su g c i s ≠ sx g c j) : False := by
  -- total of all labels is 465
  have himg : Finset.univ.image g = Finset.Icc 1 30 := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr (hr e)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]; simp [Fintype.card_prod, Fintype.card_sum]
  have htot : ∑ e, g e = 465 := by
    rw [← Finset.sum_image (f := fun x => x) (fun a _ b _ hab => hinj hab), himg]; decide
  -- the 24 spoke labels sum to at least 300
  have hsp := inj_min_sum (fun t : Fin 2 × (Fin 3 × Bool × Fin 2) => g (t.1, Sum.inr t.2))
    (fun a b hab => by
      have := hinj hab
      simp only [Prod.mk.injEq, Sum.inr.injEq] at this
      exact Prod.ext this.1 this.2)
    (fun a => (hr _).1)
  -- spoke pairs at a vertex are two distinct positive labels
  have hpair : ∀ c i s, 3 ≤ g (c, Sum.inr (i, s, 0)) + g (c, Sum.inr (i, s, 1)) := by
    intro c i s
    have h1 := (hr (c, Sum.inr (i, s, 0))).1
    have h2 := (hr (c, Sum.inr (i, s, 1))).1
    have h3 : g (c, Sum.inr (i, s, 0)) ≠ g (c, Sum.inr (i, s, 1)) := fun h => by
      have := hinj h; simp at this
    omega
  have L := fun c : Fin 2 => copy_lemma A B C
    (g (c, Sum.inl 0)) (g (c, Sum.inl 1)) (g (c, Sum.inl 2))
    (g (c, Sum.inr (0, false, 0)) + g (c, Sum.inr (0, false, 1)))
    (g (c, Sum.inr (0, true, 0)) + g (c, Sum.inr (0, true, 1)))
    (g (c, Sum.inr (1, false, 0)) + g (c, Sum.inr (1, false, 1)))
    (g (c, Sum.inr (1, true, 0)) + g (c, Sum.inr (1, true, 1)))
    (g (c, Sum.inr (2, false, 0)) + g (c, Sum.inr (2, false, 1)))
    (g (c, Sum.inr (2, true, 0)) + g (c, Sum.inr (2, true, 1)))
    (sx g c 0) (sx g c 1)
    (by have := hU c 0 false; simp only [su] at this; omega)
    (by have := hU c 0 true; simp only [su] at this; omega)
    (by have := hU c 1 false; simp only [su] at this; omega)
    (by have := hU c 1 true; simp only [su] at this; omega)
    (by have := hU c 2 false; simp only [su] at this; omega)
    (by have := hU c 2 true; simp only [su] at this; omega)
    (hX c 0) (hX c 1)
    (by have := hUV c 0; simp only [su] at this; omega)
    (by have := hUV c 1; simp only [su] at this; omega)
    (by have := hUV c 2; simp only [su] at this; omega)
    (by have := hUX c 0 false 0; simp only [su] at this; omega)
    (by have := hUX c 0 true 0; simp only [su] at this; omega)
    (by have := hUX c 1 false 0; simp only [su] at this; omega)
    (by have := hUX c 1 true 0; simp only [su] at this; omega)
    (by have := hUX c 2 false 0; simp only [su] at this; omega)
    (by have := hUX c 2 true 0; simp only [su] at this; omega)
    (by have := hUX c 0 false 1; simp only [su] at this; omega)
    (by have := hUX c 0 true 1; simp only [su] at this; omega)
    (hpair c 0 false) (hpair c 0 true) (hpair c 1 false) (hpair c 1 true) (hpair c 2 false)
    (hpair c 2 true)
    (by simp only [sx, Fin.sum_univ_three]; omega)
  obtain ⟨hd, e0, f0, wA0, wB0, wC0⟩ := L 0
  obtain ⟨-, e1, f1, wA1, wB1, wC1⟩ := L 1
  have hx0 := hX 0 0
  have hx1 := hX 1 0
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Fintype.sum_bool] at htot
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three, Fintype.sum_bool] at hsp
  rcases hx0 with h0 | h0 | h0 <;> rcases hx1 with h1 | h1 | h1 <;> omega

/-! ## The statement for the graph `2(3P₂ ∨ O₂)` as a Mathlib `SimpleGraph` -/

/-- Vertices: copy `c : Fin 2`; `inl (i, false) = u_i`, `inl (i, true) = v_i`, `inr j = x_j`. -/
abbrev V := Fin 2 × ((Fin 3 × Bool) ⊕ Fin 2)

/-- Adjacency inside one copy of `3P₂ ∨ O₂`: `u_i ~ v_i`, and every `u_i, v_i` is joined to every `x_j`. -/
def adjB : (Fin 3 × Bool) ⊕ Fin 2 → (Fin 3 × Bool) ⊕ Fin 2 → Bool
  | .inl (i, s), .inl (i', s') => i = i' && s != s'
  | .inl _, .inr _ => true
  | .inr _, .inl _ => true
  | .inr _, .inr _ => false

/-- The graph `2(3P₂ ∨ O₂)`: two disjoint copies of the join of `3P₂` with the empty graph `O₂`. -/
def G : SimpleGraph V where
  Adj p q := p.1 = q.1 ∧ adjB p.2 q.2 = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun p q => by unfold G; exact inferInstanceAs (Decidable (_ ∧ _))

/-- Induced vertex colour `f⁺(v)`: the sum of the labels of the edges at `v`. -/
def vsum (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ w ∈ H.neighborFinset v, f s(v, w)

/-- `f` is a local antimagic labelling of `H` (Lau–Shiu, Section 1): a bijection from the edge set onto
`{1, …, |E|}` such that adjacent vertices get different induced colours. -/
def IsLocalAntimagic (H : SimpleGraph V) [DecidableRel H.Adj] (f : Sym2 V → ℕ) : Prop :=
  Set.BijOn f H.edgeSet (Set.Icc 1 H.edgeFinset.card) ∧ ∀ v w, H.Adj v w → vsum H f v ≠ vsum H f w

theorem G_card_edges : G.edgeFinset.card = 30 := by decide

/-- the edge of `G` named by `e : E` -/
def emb : E → Sym2 V
  | (c, .inl i) => s((c, .inl (i, false)), (c, .inl (i, true)))
  | (c, .inr (i, s, j)) => s((c, .inl (i, s)), (c, .inr j))

theorem emb_mem : ∀ e, emb e ∈ G.edgeSet := by decide
theorem emb_inj : Function.Injective emb := by unfold Function.Injective; decide

theorem nb_u : ∀ c i s, G.neighborFinset (c, .inl (i, s)) =
    {(c, .inl (i, !s)), (c, .inr 0), (c, .inr 1)} := by decide
theorem nb_x : ∀ c j, G.neighborFinset (c, .inr j) =
    {(c, .inl (0, false)), (c, .inl (0, true)), (c, .inl (1, false)), (c, .inl (1, true)),
     (c, .inl (2, false)), (c, .inl (2, true))} := by decide

theorem vsum_u (f : Sym2 V → ℕ) : ∀ c i s, vsum G f (c, .inl (i, s)) = su (f ∘ emb) c i s := by
  intro c i s
  rw [vsum, nb_u, Finset.sum_insert (by decide +revert), Finset.sum_pair (by decide +revert)]
  cases s
  · simp [su, emb, add_assoc]
  · simp [su, emb, add_assoc]
    exact congrArg f Sym2.eq_swap

theorem vsum_x (f : Sym2 V → ℕ) : ∀ c j, vsum G f (c, .inr j) = sx (f ∘ emb) c j := by
  intro c j
  rw [vsum, nb_x]
  repeat rw [Finset.sum_insert (by decide +revert)]
  rw [Finset.sum_singleton]
  simp [sx, emb, Fin.sum_univ_three, Sym2.eq_swap]
  ring

theorem three_colours (s : Finset ℕ) (h : s.card ≤ 3) : ∃ A B C, ∀ x ∈ s, x = A ∨ x = B ∨ x = C := by
  have h' : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases h' with h | h | h | h
  · exact ⟨0, 0, 0, by simp [Finset.card_eq_zero.mp h]⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
    exact ⟨a, a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h
    exact ⟨a, b, b, by simp⟩
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := Finset.card_eq_three.mp h
    exact ⟨a, b, c, by simp⟩

/-- **Main theorem.** `2(3P₂ ∨ O₂)` has no local antimagic labelling with at most 3 induced colours.
Hence `χ_la(2(3P₂ ∨ O₂)) ≥ 4`, contradicting Conjecture 4.1 of arXiv:2410.17674 at `r = s = 1`, `m = 2`. -/
theorem no_local_antimagic_3_colouring :
    ¬ ∃ f : Sym2 V → ℕ, IsLocalAntimagic G f ∧ (Finset.univ.image (vsum G f)).card ≤ 3 := by
  rintro ⟨f, ⟨hbij, hadj⟩, hcard⟩
  obtain ⟨A, B, C, hABC⟩ := three_colours _ hcard
  have hcol : ∀ v, vsum G f v = A ∨ vsum G f v = B ∨ vsum G f v = C := fun v =>
    hABC _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  refine core (f ∘ emb) ?_ ?_ A B C ?_ ?_ ?_ ?_
  · intro a b hab
    exact emb_inj (hbij.injOn (emb_mem a) (emb_mem b) hab)
  · intro e
    have := hbij.mapsTo (emb_mem e)
    rw [G_card_edges] at this
    exact this
  · intro c i s; rw [← vsum_u]; exact hcol _
  · intro c j; rw [← vsum_x]; exact hcol _
  · intro c i; rw [← vsum_u, ← vsum_u]
    exact hadj _ _ (by revert c i; decide)
  · intro c i s j; rw [← vsum_u, ← vsum_x]
    exact hadj _ _ (by revert c i s j; decide)

end Antimagic

#print axioms Antimagic.core
#print axioms Antimagic.no_local_antimagic_3_colouring
