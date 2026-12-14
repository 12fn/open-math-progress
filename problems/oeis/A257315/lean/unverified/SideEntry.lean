import OtherFactor
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}

structure ExtraStep (A R₁ q p r c v : ℕ) : Prop where
  prime : c.Prime
  lower : A < c
  upper : c ≤ R₁
  ok : (v-32).Prime
  bound : v < p*r
  side : (v = p*c ∧ c < r ∧ LeastOther p q c) ∨
    (v = q*c ∧ p < c ∧ ¬(p-32).Prime ∧ LeastMultiplier p q ∧
      ∀ t ≥ 2, t ≤ c → (q*t-32).Prime → A < t ∧ t.Prime)

lemma ExtraStep.dvd (h : ExtraStep A R₁ q p r c v) : c ∣ v := by
  rcases h.side with ⟨he,_⟩|⟨he,_⟩ <;> rw [he] <;> exact dvd_mul_left _ _

lemma PureRegion.reached (h : PureRegion k b A X Y R₁)
    (hx : X < q) (hy : q ≤ Y) (hc : c ≤ R₁) (hs : Shared q i) (he : a (i+1) = q*c)
    (ht : 2 ≤ t) (hle : t ≤ c) (hok : (q*t-32).Prime) : A < t ∧ t.Prime := by
  have he' : q*t-32+32 = q*t := by have := hok.two_le; omega
  obtain ⟨j,hj,hj'⟩ := saturated_incl hs.1 hs.2.1 hs.2.2.1 hok
    (by rw [he']; exact dvd_mul_right _ _)
    (by rw [he',he]; exact Nat.mul_le_mul_left _ hle)
  exact h.all q hs.2.1 hx hy t ht (hle.trans hc) ⟨j,hj,hj'.trans he'⟩

lemma ConsecutiveBirths.extra (h : ConsecutiveBirths q p r j m) (ha : AfterBirth p j u)
    (hu : u < m) (hreg : PureRegion k b A X Y R₁) (w : Ramp joint F C)
    (hc : C ≤ A) (hq : X < q) (hqu : q ≤ U) (hfu : F U ≤ Y)
    (he : PureEdge A Y p r) :
    ∃ c, ExtraStep A R₁ q p r c (a u) := by
  have hj := h.left.late
  have hu' := ha.time
  have hok := sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ u))
  have hlt := ((h.order ha).2.lt_of_ne (a_ne_of_lt (by omega) hu)).trans_eq h.exit
  by_cases hd : p ∣ a u
  · obtain ⟨c,hev,ho⟩ := h.left.other h.entry ha hd
    have hcr := Nat.lt_of_mul_lt_mul_left (hev.ge.trans_lt hlt)
    obtain ⟨hl,hcp⟩ := he.test c ho.two hcr.le ho.ok
    exact ⟨c,hcp,hl,hcr.le.trans (he.top.trans hreg.hi),hok,hlt,Or.inl ⟨hev,hcr,ho⟩⟩
  obtain ⟨heq,hno,hs,hl,hl'⟩ := h.left.stays h.entry ha hd
  subst u
  obtain ⟨c,hev⟩ := hs.2.2.2
  have hpc := Nat.lt_of_mul_lt_mul_left ((h.entry.ge.trans_lt hl').trans_eq hev)
  have hle := w.bound U (hc.trans (hreg.lo.trans (hq.le.trans hqu))) _ hs.1 _ hs.2.1 hs.2.2.1 hqu
  rw [hev] at hle
  have hup := (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hle)).trans (hfu.trans hreg.hi)
  have ht (t : ℕ) := hreg.reached (t := t) hq (hqu.trans ((w.grows _).trans hfu)) hup hs hev
  obtain ⟨hlo,hpr⟩ := ht c (he.source.two_le.trans hpc.le) le_rfl (by rw [← hev]; exact hok)
  exact ⟨c,hpr,hlo,hup,hok,hlt,Or.inr ⟨hev,hpc,hno,hl,ht⟩⟩

#print axioms ConsecutiveBirths.extra


def BirthTurn (Q T : ℕ → ℕ) (A R₁ i : ℕ) : Prop :=
  (AfterBirth (Q (i+1)) (T (i+1)) (T (i+2)) ∧
    LeastOther (Q (i+1)) (Q i) (Q (i+2))) ∨
  ∃ u c, AfterBirth (Q (i+1)) (T (i+1)) u ∧ u < T (i+2) ∧
    ExtraStep A R₁ (Q i) (Q (i+1)) (Q (i+2)) c (a u) ∧
    ∀ t ≥ i+2, c ≠ Q t

lemma FirstRay.turn (h : FirstRay Arrives Q T) (hr : PureRegion k b A X Y R₁)
    (w : Ramp joint F C) (hc : C ≤ A)
    (hx : X < Q i) (hqu : Q i ≤ U) (hfu : F U ≤ Y)
    (h1 : a (T (i+1)) = Q i * Q (i+1)) (h2 : a (T (i+2)) = Q (i+1) * Q (i+2))
    (he : PureEdge A Y (Q (i+1)) (Q (i+2))) : BirthTurn Q T A R₁ i := by
  have hs : ConsecutiveBirths (Q i) (Q (i+1)) (Q (i+2)) (T (i+1)) (T (i+2)) :=
    ⟨h.birth i,h.birth (i+1),(h.inj occurrences_arrives).ne (by omega),h.strict (by omega),h1,h2⟩
  obtain ⟨u,hu⟩ := after_exists (Q (i+1)) (T (i+1))
  rcases (hs.order hu).1.eq_or_lt with rfl|hlt
  · exact Or.inl ⟨hu,hs.direct hu⟩
  obtain ⟨c,he'⟩ := hs.extra hu hlt hr w hc hx hqu hfu he
  refine Or.inr ⟨u,c,hu,hlt,he',fun t ht heq => ?_⟩
  have hpos := (h.atTime (i+1)).pos.trans hu.time.1.le
  exact (h.atTime t).fresh u hpos (hlt.trans_le (h.strict.monotone ht)) (heq ▸ he'.dvd)

def LastOption (A R₁ p r j : ℕ) : Prop :=
  Final p (j-1) ∨ ∃ i ≥ j, Final p i ∧ ∃ c, r < c ∧ c ≤ R₁ ∧ c.Prime ∧
    a (i+1) = p*c ∧ (p*c-32).Prime ∧
    ∀ t ≥ 2, t ≤ c → (p*t-32).Prime → A < t ∧ t.Prime

lemma Birth.last_option (h : Birth p r j) (hnp : ¬Perm) (he : a j = p*r)
    (hreg : PureRegion k b A X Y R₁) (w : Ramp joint F C)
    (hc : C ≤ A) (hp : X < p) (hpu : p ≤ U) (hfu : F U ≤ Y) : LastOption A R₁ p r j := by
  obtain ⟨i,hi,hf⟩ := has_final hnp h.shared
  rcases hi.eq_or_lt with rfl | hl
  · exact Or.inl hf
  have hj := h.late
  have hs := hf.1
  obtain ⟨c,hev⟩ := hs.2.2.2
  have hpc := Nat.lt_of_mul_lt_mul_left ((he.ge.trans_lt
    (h.later (by omega : j < i+1) hs.2.2.2)).trans_eq hev)
  have hle := w.bound U (hc.trans (hreg.lo.trans (hp.le.trans hpu))) _ hs.1 _ hs.2.1 hs.2.2.1 hpu
  rw [hev] at hle
  have hup := (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hle)).trans (hfu.trans hreg.hi)
  have ht (t : ℕ) := hreg.reached (t := t) hp (hpu.trans ((w.grows _).trans hfu)) hup hs hev
  have hok : (p*c-32).Prime := by rw [← hev]; exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos i))
  exact Or.inr ⟨i,by omega,hf,c,hpc,hup,(ht c (h.prime.two_le.trans hpc.le) le_rfl hok).2,hev,hok,ht⟩

#print axioms Birth.last_option
#print axioms FirstRay.turn

