import Line
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}

structure CleanTurn (E : Finset ℕ) (U i : ℕ) : Prop where
  up : UpCut U i
  source : joint i ∉ E
  dest : joint (i+1) ∉ E

structure Hook (E : Finset ℕ) (U i j k : ℕ) : Prop extends Zig E U i j k where
  source : joint i ∉ E

lemma CutWalk.branch (h : CutWalk X Y U t u) (hs : SafeSweep E U t u) :
    ∃ i, t < i ∧ i < u ∧
      (CleanTurn E U i ∨ ∃ j k, k < u ∧ Hook E U i j k) := by
  obtain ⟨i,n,k,hi,hk,hl,hf⟩ := h.line hs
  obtain ⟨hu,he,hik,_⟩ := hl.ends
  refine ⟨i,hi,hik.trans_lt hk,?_⟩
  cases n with
  | zero =>
    have heq := hl.direct
    subst k
    exact Or.inl ⟨hu,he,hf⟩
  | succ n =>
    obtain ⟨j,v,hz,hjk⟩ := hl.head
    exact Or.inr ⟨v,j,hjk.trans_lt hk,hz,he⟩

structure Walks (X Y U : ℕ) (S : Finset ℕ) (t₁ t₂ : ℕ → ℕ) : Prop where
  walk : ∀ z ∈ S, CutWalk X Y U (t₁ z) (t₂ z)
  sep : ∀ z ∈ S, ∀ w ∈ S, z < w → t₂ z < t₁ w

lemma Walks.sub (h : Walks X Y U S t₁ t₂) (ht : T₁ ⊆ S) :
    Walks X Y U T₁ t₁ t₂ :=
  ⟨fun _ hi => h.walk _ (ht hi),fun _ hi _ hj => h.sep _ (ht hi) _ (ht hj)⟩

structure Turns (X Y U : ℕ) (E S : Finset ℕ) (t₁ t₂ f : ℕ → ℕ) : Prop
    extends Walks X Y U S t₁ t₂ where
  step : ∀ z ∈ S, t₁ z < f z ∧ f z < t₂ z ∧ CleanTurn E U (f z)

structure Hooks (X Y U : ℕ) (E S : Finset ℕ) (t₁ t₂ f g Q : ℕ → ℕ) : Prop
    extends Walks X Y U S t₁ t₂ where
  step : ∀ z ∈ S, t₁ z < f z ∧ Q z < t₂ z ∧ Hook E U (f z) (g z) (Q z)

lemma Walks.divide (h : Walks X Y U S t₁ t₂) (hs : K ≤ S.card) (he : 2*E.card < K) :
    (∃ T₁ f, K < 4*T₁.card ∧ Turns X Y U E T₁ t₁ t₂ f) ∨
    (∃ T₁ f g Q, K < 4*T₁.card ∧ Hooks X Y U E T₁ t₁ t₂ f g Q) := by
  classical
  obtain ⟨D,hd,hb,hg⟩ := choose_safe S E U h.sep
  have hw := h.sub hd
  choose! f hf using fun z hz => (hw.walk z hz).branch (hg z hz)
  let P (z : ℕ) := CleanTurn E U (f z)
  have hc := Finset.card_filter_add_card_filter_not (s := D) P
  by_cases hx : K < 4*(D.filter P).card
  · exact Or.inl ⟨_,f,hx,hw.sub (Finset.filter_subset _ _),fun z hz =>
      ⟨(hf z (Finset.mem_filter.mp hz).1).1,(hf z (Finset.mem_filter.mp hz).1).2.1,
        (Finset.mem_filter.mp hz).2⟩⟩
  let T := D.filter fun z => ¬P z
  have hex (z : ℕ) (hz : z ∈ T) : ∃ j k, k < t₂ z ∧ Hook E U (f z) j k :=
    (hf z (Finset.mem_filter.mp hz).1).2.2.resolve_left (Finset.mem_filter.mp hz).2
  choose! g Q hQ using hex
  exact Or.inr ⟨T,f,g,Q,by unfold T; omega,hw.sub (Finset.filter_subset _ _),
    fun z hz => ⟨(hf z (Finset.mem_filter.mp hz).1).1,hQ z hz⟩⟩

#print axioms Walks.divide

lemma SweepBand.walks (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hx : B ≤ X) (hu : H₁ X ≤ U) (hy : H₁ U ≤ Y) :
    ∃ S t₁ t₂, K ≤ S.card ∧ Walks X Y U S t₁ t₂ := by
  have hxy := ((w'.grows X).trans hu).trans ((w'.grows U).trans hy)
  obtain ⟨S,hs,t₁,t₂,m,hrows⟩ := h.rows w w' hx (show H₁^[0] X ≤ Y from hxy)
  exact ⟨S,t₁,t₂,hs,fun z hz => h.cut w he hp w' hx hu hy (hrows.row z hz).toSweep,
    hrows.sep⟩

lemma Hooks.sub (h : Hooks X Y U E S t₁ t₂ f g Q) (ht : T₁ ⊆ S) :
    Hooks X Y U E T₁ t₁ t₂ f g Q :=
  ⟨h.toWalks.sub ht,fun _ hi => h.step _ (ht hi)⟩

lemma Hooks.chronology (h : Hooks X Y U E S t₁ t₂ f g Q)
    (hi : i ∈ S) (hj : j ∈ S) (hlt : i < j) : Q i < f j :=
  (h.step _ hi).2.1.trans ((h.sep _ hi _ hj hlt).trans (h.step _ hj).1)

lemma Hooks.limits (h : Hooks X Y U E S t₁ t₂ f g Q) (hi : i ∈ S) :
    t₁ i < f i ∧ f i < g i ∧ g i < Q i ∧ Q i < t₂ i :=
  ⟨(h.step _ hi).1,(h.step _ hi).2.2.lt,(h.step _ hi).2.2.gt,(h.step _ hi).2.1⟩

lemma CutWalk.next (h : CutWalk X Y U t u) (hi : t < i) (hi' : i < u)
    (hup : UpCut U i) :
    ∃ j, i < j ∧ j < u ∧ joint j = joint (i+1) ∧ joint j ≠ joint (j+1) := by
  have hx := ((h.wall i hi hi' hup).trans_lt h.high).ne
  have hlt : i+1 < u := lt_of_le_of_ne hi' (fun h => hx (congrArg joint h))
  let P (j : ℕ) := i+1 < j ∧ joint j ≠ joint (i+1)
  have hu : P u := ⟨hlt,hx.symm⟩
  have hex : ∃ j, P j := ⟨u,hu⟩
  obtain ⟨hij,hne⟩ := Nat.find_spec hex
  have hju := Nat.find_min' hex hu
  set j := Nat.find hex
  have he : joint (j-1) = joint (i+1) := by
    rcases (show i+1 ≤ j-1 by omega).eq_or_lt with he|he
    · rw [← he]
    by_contra hn
    have := Nat.find_min' hex (show P (j-1) from ⟨he,hn⟩)
    omega
  exact ⟨j-1,by omega,by omega,he,by rw [he,Nat.sub_add_cancel (by omega)]; exact hne.symm⟩

#print axioms CutWalk.next
