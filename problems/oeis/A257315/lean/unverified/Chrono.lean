import Tagged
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

structure ChronoPath (X Y t u N : ℕ) (f : ℕ → ℕ) : Prop where
  simple : Set.InjOn (joint ∘ f) (Set.Iic N)
  time : ∀ j ≤ N, t < f j ∧ f j < u
  step : ∀ j < N, f j < f (j+1) ∧ joint (f j+1) = joint (f (j+1))
  high : ∀ j < N, JHigh X (f j) ∧ joint (f j) ≤ Y ∧ topPair (f j) ≤ Y
  last : X < joint (f N) ∧ joint (f N) ≤ Y

lemma Regime.follow (hr : Regime l B) (hb : B ≤ X) (hi : 2 ≤ i) (hle : joint i ≤ X) :
    joint (i+1) ≤ X^l := by
  have hp := joint_spec hi
  have hq := joint_spec (Nat.le_succ_of_le hi)
  exact (Nat.le_of_dvd ((by decide : 0 < 35).trans_le (a_odd_and_ge_35 hq.1).2)
      hq.2.2.1).trans ((hr.2.2.1 X hb).2 _ hi _ hp.2.1 hp.2.2.1 hle)

lemma Sweep.chrono (h : Sweep X (X^(l^(N+1))) t u)
    (hr : Regime l B) (hx : B ≤ X) :
    ∃ f, ChronoPath X (X^(l^(N+1))) t u N f := by
  have ht := h.start
  have hl := hr.1
  have hb := hr.2.1
  have hx' : 0 < X := by omega
  have hl' : 0 < l := by omega
  obtain ⟨m,f,h0,hm,hinj,hbnd,hstep⟩ := trace_loop (G := joint) (show t+1 ≤ u from h.lt)
  have hg (j : ℕ) (hj : j ≤ m) : joint (f j) ≤ X^(l^(j+1)) := by
    induction j with
    | zero => rw [h0,pow_one]; exact hr.follow hx ht h.low
    | succ j ih =>
      have hu := (hbnd j (by omega)).1
      rw [← (hstep j hj).2,pow_succ l (j+1),pow_mul]
      exact hr.follow (hx.trans (Nat.le_self_pow (pow_ne_zero _ hl'.ne') _))
        (by omega) (ih (by omega))
  have hp (j : ℕ) (hj : j ≤ N) : X^(l^(j+1)) ≤ X^(l^(N+1)) :=
    Nat.pow_le_pow_right hx' (Nat.pow_le_pow_right hl' (Nat.succ_le_succ hj))
  have hmn : N < m := by
    by_contra! hle
    have hh := (hg m le_rfl).trans (hp m hle)
    rw [hm] at hh
    exact h.high.not_ge hh
  have htime (j : ℕ) (hj : j ≤ N) : t < f j ∧ f j < u := by
    obtain ⟨ha,hu⟩ := hbnd j (by omega)
    exact ⟨ha,hu.lt_of_ne fun he => h.high.not_ge (he ▸
        ((hg j (by omega)).trans (hp j hj)))⟩
  have hmid (j : ℕ) (hj : j ≤ N) :=
    h.mid _ (htime j hj).1 (htime j hj).2
  refine ⟨f,hinj.mono (Set.Iic_subset_Iic.mpr hmn.le),htime,
    fun j hj => hstep j (hj.trans hmn),?_,hmid N le_rfl⟩
  intro j hj
  have htj := (htime j hj.le).1
  have hi : 2 ≤ f j := by omega
  have hs := (hstep j (hj.trans hmn)).2
  have hne : joint (f j) ≠ joint (f j+1) := by
    intro he
    exact (Nat.ne_of_lt (Nat.lt_succ_self j)) (hinj (show j ≤ m by omega)
      (show j+1 ≤ m by omega) (he.trans hs))
  obtain ⟨h1,h2⟩ := hmid j hj.le
  refine ⟨⟨⟨hi,hne⟩,h1,hs.symm ▸ (hmid (j+1) hj).1⟩,h2,?_⟩
  refine (pair_upper hr (hx.trans h1.le) (joint_spec hi)).trans ?_
  have hle := Nat.pow_le_pow_left (hg j (by omega)) l
  rw [← pow_mul,← pow_succ] at hle
  exact hle.trans (hp (j+1) hj)

#print axioms Sweep.chrono

structure Timed (X Y n : ℕ) (I : Finset (ℕ × ℕ)) (Z₁ : ℕ × ℕ → ℕ → ℕ) : Prop where
  simple : ∀ x ∈ I, Set.InjOn (joint ∘ Z₁ x) (Set.Iic n)
  step : ∀ x ∈ I, ∀ j < n, Z₁ x j < Z₁ x (j+1) ∧ joint (Z₁ x j+1) = joint (Z₁ x (j+1))
  high : ∀ x ∈ I, ∀ j < n, JHigh X (Z₁ x j) ∧ joint (Z₁ x j) ≤ Y ∧ topPair (Z₁ x j) ≤ Y
  vertex : ∀ x ∈ I, ∀ j ≤ n, X < joint (Z₁ x j) ∧ joint (Z₁ x j) ≤ Y
  unique : ∀ x ∈ I, ∀ y ∈ I, ∀ i < n, ∀ j < n, Z₁ x i = Z₁ y j → x = y ∧ i = j

lemma ChronoPath.vertex (h : ChronoPath X Y t u N f) (hi : i ≤ N) :
    X < joint (f i) ∧ joint (f i) ≤ Y := by
  rcases hi.eq_or_lt with rfl|hlt
  · exact h.last
  exact ⟨(h.high _ hlt).1.2.1,(h.high _ hlt).2.1⟩

lemma timed_blocks (h : ∀ i ∈ S, ChronoPath X Y (t₁ i) (t₂ i) (L*n) (P₁ i))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → t₂ i < t₁ j)
    (hI : I ⊆ S ×ˢ Finset.range L) :
    Timed X Y n I (chunk P₁ n) := by
  have hm (x : ℕ × ℕ) (hx : x ∈ I) : x.1 ∈ S ∧ x.2 < L :=
    ⟨(Finset.mem_product.mp (hI hx)).1,
      Finset.mem_range.mp (Finset.mem_product.mp (hI hx)).2⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x hx i hi j hj he
    obtain ⟨hs,hl⟩ := hm x hx
    exact Nat.add_left_cancel ((h _ hs).simple (chunk_le hl hi) (chunk_le hl hj) he)
  · intro x hx j hj
    obtain ⟨hs,hl⟩ := hm x hx
    exact (h _ hs).step _ (chunk_lt hl hj)
  · intro x hx j hj
    obtain ⟨hs,hl⟩ := hm x hx
    exact (h _ hs).high _ (chunk_lt hl hj)
  · intro x hx j hj
    obtain ⟨hs,hl⟩ := hm x hx
    exact (h _ hs).vertex (chunk_le hl hj)
  rintro ⟨x,k⟩ hx ⟨y,l⟩ hy i hi j hj he
  obtain ⟨hxs,hk⟩ : x ∈ S ∧ k < L := hm _ hx
  obtain ⟨hys,hl⟩ : y ∈ S ∧ l < L := hm _ hy
  change P₁ x (k*n+i) = P₁ y (l*n+j) at he
  have hi' := chunk_le hk hi.le
  have hj' := chunk_le hl hj.le
  obtain ⟨hu,hv⟩ := (h x hxs).time _ hi'
  obtain ⟨hu',hv'⟩ := (h y hys).time _ hj'
  have hxy : x = y := by
    rcases lt_trichotomy x y with hh|hh|hh
    · have := hs _ hxs _ hys hh; omega
    · exact hh
    have := hs _ hys _ hxs hh
    omega
  subst y
  obtain ⟨rfl,rfl⟩ := chunk_eq hi hj ((h x hxs).simple hi' hj' (congrArg joint he))
  exact ⟨rfl,rfl⟩

#print axioms timed_blocks
