import RichFamilies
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

lemma PureEdge.clear (h : PureEdge A Y p r) (hb : b ≤ A) : ClearTo b p (p*r) := by
  rintro z hz ⟨c,hc⟩ hle ⟨q,hq,hqb,hqd⟩
  have hpq := h.lo
  rw [hc] at hqd hle
  rcases hq.dvd_mul.mp hqd with hd|hd
  · have := (Nat.prime_dvd_prime_iff_eq hq h.source).mp hd
    omega
  have hc2 : 2 ≤ c := by
    have h0 : 0 < c := Nat.pos_of_ne_zero (by intro hh; rw [hh,mul_zero] at hc; omega)
    exact hq.two_le.trans (Nat.le_of_dvd h0 hd)
  obtain ⟨hl,hp⟩ := h.test c hc2 (Nat.le_of_mul_le_mul_left hle h.source.pos)
    (by rw [← hc,Nat.add_sub_cancel]; exact hz)
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
  omega

lemma simple_products (h : Set.InjOn f (Set.Iic N))
    (hp : ∀ j ≤ N, (f j).Prime) (hi : i < N) (hj : j < N)
    (he : f i*f (i+1) = f j*f (j+1)) : i = j := by
  have hd : f i ∣ f j*f (j+1) := he ▸ dvd_mul_right _ _
  have hpr := hp i hi.le
  rcases hpr.dvd_mul.mp hd with h1|h1
  · exact h hi.le hj.le ((Nat.prime_dvd_prime_iff_eq hpr (hp j hj.le)).mp h1)
  have hij := h hi.le (show j+1 ≤ N from hj)
    ((Nat.prime_dvd_prime_iff_eq hpr (hp (j+1) hj)).mp h1)
  rw [← hij,mul_comm (f j)] at he
  have hji := h (show i+1 ≤ N from hi) hj.le (Nat.eq_of_mul_eq_mul_left hpr.pos he)
  omega

lemma pure_blocks (hb : b ≤ A) (hf : Function.Injective f)
    (hp : ∀ j ≤ L*n, A < f j ∧ f j ≤ R₁ ∧ (f j).Prime)
    (he : ∀ j < L*n, PureEdge A Y (f j) (f (j+1))) (hl : 0 < L) (d : ℕ) :
    RichTracks b A R₁ d n ({0} ×ˢ Finset.range L) (chunk (fun _ => f) n) := by
  have hm (x : ℕ × ℕ) (hx : x ∈ ({0} : Finset ℕ) ×ˢ Finset.range L) :
      x.1 = 0 ∧ x.2 < L :=
    ⟨Finset.mem_singleton.mp (Finset.mem_product.mp hx).1, Finset.mem_range.mp (Finset.mem_product.mp hx).2⟩
  refine ⟨⟨?_,?_,?_,?_⟩,⟨(0,0),by simp [hl]⟩,?_⟩
  · intro x _ i _ j _ heq
    exact Nat.add_left_cancel (hf heq)
  · exact fun x hx j hj => hp _ (chunk_le (hm x hx).2 hj)
  · intro x hx j hj
    have h := he _ (chunk_lt (hm x hx).2 hj)
    exact ⟨h.product,h.clear hb⟩
  · intro x hx y hy i hi j hj heq
    have hxy := simple_products (hf.injOn (s := Set.Iic (L*n))) (fun j hj => (hp j hj).2.2)
      (chunk_lt (hm x hx).2 hi) (chunk_lt (hm y hy).2 hj) heq
    obtain ⟨h2,hij⟩ := chunk_eq hi hj hxy
    exact ⟨Prod.ext ((hm x hx).1.trans (hm y hy).1.symm) h2,hij⟩
  intro x hx j hj y hy i hi _
  have heq : (defects A (chunk (fun _ => f) n y i) (chunk (fun _ => f) n y (i+1))).card = 0 :=
    (he _ (chunk_lt (hm y hy).2 hi)).no_defects
  rw [heq,mul_zero]
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

#print axioms pure_blocks


lemma CommonRegions.tracks (h : CommonRegions k) (hnp : ¬Perm) : WideTracks k := by
  obtain ⟨l,B,hr⟩ := exists_regime hnp
  obtain ⟨Q,T,hf⟩ := occurrences_arrives.ray hnp hr
  obtain ⟨_,_,hh⟩ := h
  intro b n d M D
  obtain ⟨A,ha,X,Y,R₁,hreg,_,hd⟩ := hh ((M+1)*n) (max D b)
  obtain ⟨i,hp,_,_⟩ := hd Q T hf
  let f (j : ℕ) := Q (i+1+j)
  have hi : Function.Injective f := fun _ _ h => Nat.add_left_cancel (hf.inj occurrences_arrives h)
  have he (j : ℕ) (hj : j ≤ (M+1)*n) : PureEdge A Y (f j) (f (j+1)) :=
    (hp.2.2 j (by omega)).2
  have hv (j : ℕ) (hj : j ≤ (M+1)*n) : A < f j ∧ f j ≤ R₁ ∧ (f j).Prime :=
    ⟨(he _ hj).lo,(he _ hj).hi.trans hreg.hi,(he _ hj).source⟩
  refine ⟨A,by omega,hreg.base,R₁,hreg.narrow,_,_,?_,
    pure_blocks (by omega : b ≤ A) hi hv (fun j hj => he j hj.le) (by omega) d⟩
  simp

theorem SlowJoint.tracks (hs : SlowJoint) (hnp : ¬Perm) (hk : 4 ≤ k) : WideTracks k := by
  by_cases h : RareFalls k
  · exact (h.common hs hk hnp).tracks hnp
  exact wide_tracks hnp hs hk h

lemma slow_of_limits (hnp : ¬Perm) (h : ∀ d ≥ 3, ∃ b ≥ 3, ¬LargeGaps b d) :
    SlowJoint := by
  intro d hd
  obtain ⟨b,hb,hg⟩ := h d hd
  obtain ⟨T,ht⟩ := limit_of_no_gaps hb hg
  obtain ⟨N,hN,hreg⟩ := regular_tail hnp b
  obtain ⟨M,hM,hgt⟩ := tail hnp T
  have hl : LateBound (2*d) (max N M) := by
    intro i hi p hp hd'
    have hle := hgt (i+1) (by omega)
    have hpos := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    have hy := hle.trans_le (Nat.minFac_le (by omega))
    have hq := ht p _ hp ((a_odd_and_ge_35 (by omega : 2 ≤ i)).1.of_dvd_nat hd') hy
      (hreg i (by omega) p hp hd')
    rw [mul_comm 2 d,pow_mul]
    exact (Nat.pow_le_pow_left hq 2).trans_eq
      (by rw [← pow_mul]; congr 1; ring)
  exact hl.ramp hnp hd le_rfl

def ControlFailure : Prop :=
  (∃ d ≥ 3, ∀ b ≥ 3, LargeGaps b d) ∧
  (∃ L ≥ 2, ∀ l ≥ L, Numerous l ∨ DenseHigh l ∨ ThinHigh l)

lemma high_of_fast (hnp : ¬Perm) (h : ¬SlowJoint) : ControlFailure := by
  constructor
  · by_contra! hh
    exact h (slow_of_limits hnp hh)
  obtain ⟨L,hL,hh⟩ := late_alternative hnp
  by_contra! hn
  apply h
  intro d hd
  obtain ⟨l,hl,ht1,ht2,ht3⟩ := hn (max L (2*d)) (by omega)
  obtain ⟨N,_,hb⟩ := (((hh l (by omega)).resolve_left ht1).resolve_left ht2).resolve_left ht3
  exact hb.ramp hnp hd (by omega)

theorem tracks_alternative (hnp : ¬Perm) :
    ControlFailure ∨ ∀ k ≥ 4, WideTracks k ∧
      ((CommonRegions k ∧ ThreeRays k) ∨ ManySweeps k) := by
  by_cases hs : SlowJoint
  · refine Or.inr fun k hk => ⟨hs.tracks hnp hk,?_⟩
    by_cases h : RareFalls k
    · have hc := h.common hs hk hnp
      exact Or.inl ⟨hc,hc.three hnp⟩
    exact Or.inr (many_sweeps hs hk h)
  exact Or.inl (high_of_fast hnp hs)

#print axioms tracks_alternative

