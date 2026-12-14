import Singleton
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
variable {P₂ Q₂ X₂ Y₂ : ℕ → ℕ}

structure ProductWindow (H : ℕ → ℕ) (B X Y Z : ℕ) : Prop where
  ramp : Ramp joint H B
  start : B ≤ X
  lower : (H (H X)+1)^2 ≤ Z
  upper : Z < X*Y

lemma ProductWindow.low (h : ProductWindow H₁ B X Y Z) :
    X*(H₁ X+1) ≤ Z ∧ H₁ X*(H₁ (H₁ X)+1) ≤ Z := by
  have h1 := h.ramp.grows X
  have h2 := h.ramp.grows (H₁ X)
  have h3 := h.lower
  rw [sq] at h3
  exact ⟨(Nat.mul_le_mul (by omega : X ≤ H₁ (H₁ X)+1) (by omega)).trans h3,
    (Nat.mul_le_mul_right _ (by omega : H₁ X ≤ H₁ (H₁ X)+1)).trans h3⟩

lemma ProductWindow.space (h : ProductWindow H₁ B X Y Z) : H₁ X < Y :=
  (Nat.lt_succ_self _).trans (Nat.lt_of_mul_lt_mul_left (h.low.1.trans_lt h.upper))

lemma ProductWindow.high_factor (h : ProductWindow H₁ B X Y Z)
    (hi : 2 ≤ i) (hy : Z < a (i+1)) (hp : p.Prime) (hd : p ∣ a i) :
    H₁ X < p := by
  by_contra! hle
  have hr := h.ramp
  have hu := hr.bound _ (h.start.trans (hr.grows X)) i hi p hp hd hle
  exact hy.not_ge (hu.le.trans ((Nat.mul_le_mul_right _ hle).trans h.low.2))

structure ProductCross (t u Z i : ℕ) : Prop where
  lo : t+1 < i
  hi : i < u
  before : ∀ j, t < j → j ≤ i → a j ≤ Z
  after : Z < a (i+1)

lemma ProductWindow.hit (h : ProductWindow H₁ B X Y Z)
    (s : Sweep X Y t u) : ∃ i, ProductCross t u Z i := by
  have ht := s.start
  have hl := s.lt
  have hb := h.ramp.bound _ h.start _ ht _ (joint_spec ht).2.1 (joint_spec ht).2.2.1 s.low
  have hlow := (hb.le.trans (Nat.mul_le_mul_right _ s.low)).trans h.low.1
  have hf := h.ramp.follow h.start ht s.low
  have hhy := h.space
  have hh := s.high
  have hu : t+1 < u := lt_of_le_of_ne (by omega) (by rintro he; rw [he] at hf; omega)
  have hhigh : Z < a u := by
    obtain ⟨h1,h2⟩ := s.mid (u-1) (by omega) (by omega)
    have hc : JChange (u-1) := ⟨by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]; omega⟩
    have hd := hc.product
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hd
    have hy := (a_odd_and_ge_35 (by omega : 2 ≤ u)).2
    exact h.upper.trans_le ((Nat.mul_le_mul h1.le hh.le).trans (Nat.le_of_dvd (by omega) hd))
  have hex : ∃ i : ℕ, t ≤ i ∧ Z < a (i+1) :=
    ⟨u-1,by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)]⟩
  let i := Nat.find hex
  obtain ⟨hi,hy⟩ := (show t ≤ i ∧ Z < a (i+1) from Nat.find_spec hex)
  have hiu : i ≤ u-1 := Nat.find_min' hex
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)]⟩
  have hti : t < i := lt_of_le_of_ne hi (by intro he; rw [← he] at hy; omega)
  have hp := joint_spec (by omega : 2 ≤ i)
  have hg := h.high_factor hp.1 hy hp.2.1 hp.2.2.1
  have hne : t+1 ≠ i := by intro he; rw [he] at hf; omega
  refine ⟨i,by omega,by omega,fun j hj hji => ?_,hy⟩
  by_contra! hgt
  have hmin : i ≤ j-1 := Nat.find_min' hex
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]⟩
  omega

#print axioms ProductWindow.hit

lemma SimpleStep.with_factor (h : SimpleStep A R₁ i)
    (hi : 2 ≤ i) (hlo : A < joint i) (hhi : joint i ≤ R₁)
    (hp : p.Prime) (hd : p ∣ a (i+1)) (hne : a (i+1) ≠ p) :
    ∃ q : ℕ, q.Prime ∧ A < q ∧ q ≤ R₁ ∧ a (i+1) = p*q := by
  have hj := (joint_spec hi).2.1
  rcases h with he|⟨q,hq,hq',hqpr,he⟩
  · rw [he] at hd
    exact (hne (he.trans ((Nat.prime_dvd_prime_iff_eq hp hj).mp hd).symm)).elim
  rw [he] at hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hj).mp hd
    exact ⟨q,hqpr,hq,hq',he⟩
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd
  exact ⟨_,hj,hlo,hhi,he.trans (mul_comm _ _)⟩

lemma ProductCross.value (h : ProductCross t u Z i) (ht : 2 ≤ t) : ValueUp Z i :=
  ⟨by have := h.lo; omega,h.before i (by have := h.lo; omega) le_rfl,h.after⟩

structure ProductRegion (A X Y R : ℕ) (E : Finset ℕ) : Prop where
  ax : 35 ≤ A ∧ A ≤ X ∧ X ≤ Y ∧ Y ≤ R
  prime : ∀ p ∈ E, Nat.Prime p
  simple : ∀ {t u i : ℕ}, Sweep X Y t u → t < i → i < u → SimpleStep A R i
  all_pure : ∀ {p : ℕ}, X < p → p ≤ Y → p.Prime → p ∉ E → AllUsedPure A R p

lemma SweepBand.region_data (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ U, F U ^ e ≤ U^(e+1)) :
    ProductRegion A X Y R₁ (badPrimes F A X Y R₁) :=
  ⟨⟨w.low.trans (h.ax w).1,(h.ax w).2⟩,fun _ hm => (mem_badPrimes.mp hm).2.2.1,
    fun {_ _ _} => h.simple w he hp,fun {_} => h.all_pure w he hp⟩

lemma ProductRegion.pair_before (h : ProductRegion A X Y R₁ E) (s : Sweep X Y t u)
    (hi : t+1 < i) (hi' : i ≤ u)
    (hpr : p.Prime) (hd : p ∣ a i) (hne : a i ≠ p) :
    ∃ q : ℕ, q.Prime ∧ A < q ∧ q ≤ R₁ ∧ a i = p*q := by
  have ht := s.start
  obtain ⟨_,ha,_,hy⟩ := h.ax
  obtain ⟨h1,h2⟩ := s.mid (i-1) (by omega) (by omega)
  have hh := h.simple s (by omega : t < i-1) (by omega)
  have hh' := hh.with_factor (by omega) (ha.trans_lt h1) (h2.trans hy) hpr
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh'
  exact hh' hd hne
#print axioms ProductRegion.pair_before

lemma ProductRegion.entry_pair (h : ProductRegion A X Y R₁ E) (s : Sweep X Y t u)
    (hv : ProductWindow H₁ B X Y Z) (hc : ProductCross t u Z i) :
    ∃ q : ℕ, q.Prime ∧ A < q ∧ q ≤ R₁ ∧ joint i*q ≤ Z ∧
      (a i = joint i*q ∨ a i = joint i ∧ a (i-1) = joint i*q) := by
  have hi := hc.lo
  have hu := hc.hi
  have ht := s.start
  have hj := joint_spec (by omega : 2 ≤ i)
  by_cases hs : a i = joint i
  · have hpr : (a i).Prime := by rw [hs]; exact hj.2.1
    have hd := (prime_neighbors (by omega) hpr).1
    rw [hs] at hd
    have hprev := (entering (by omega : 3 ≤ i)).2
    rw [hs] at hprev
    have heq := (Nat.prime_dvd_prime_iff_eq (entering (by omega : 3 ≤ i)).1 hj.2.1).mp hprev
    have hgt := hv.high_factor hj.1 hc.after hj.2.1 hj.2.2.1
    have hf := hv.ramp.follow hv.start ht s.low
    have hx : t+1 ≠ i-1 := by intro he; rw [he,heq] at hf; omega
    have hne : a (i-1) ≠ joint i := fun he =>
      a_ne_of_lt (by omega : 1 ≤ i-1) (by omega : i-1 < i) (he.trans hs.symm)
    obtain ⟨q,hq,hqa,hqr,hh⟩ := h.pair_before s (by omega : t+1 < i-1)
      (by omega) hj.2.1 hd hne
    exact ⟨q,hq,hqa,hqr,hh.ge.trans (hc.before _ (by omega) (by omega)),Or.inr ⟨hs,hh⟩⟩
  obtain ⟨q,hq,hqa,hqr,hh⟩ := h.pair_before s hi hu.le hj.2.1 hj.2.2.1 hs
  exact ⟨q,hq,hqa,hqr,hh.ge.trans (hc.before _ (by omega) le_rfl),Or.inl hh⟩

lemma ProductRegion.exit_pair (h : ProductRegion A X Y R₁ E) (s : Sweep X Y t u)
    (hc : ProductCross t u Z i) :
    ∃ r : ℕ, r.Prime ∧ A < r ∧ r ≤ R₁ ∧ a (i+1) = joint i*r := by
  have hi := hc.lo
  have ht := s.start
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hh := joint_spec (by omega : 2 ≤ i)
  have hle := Nat.le_of_dvd (by omega : 0 < a i) hh.2.2.1
  rcases h.simple s (by omega : t < i) hc.hi with he|⟨r,h1,h2,h3,h4⟩
  · exact (hc.after.not_ge (he.le.trans (hle.trans (hc.value ht).2.1))).elim
  exact ⟨_,h3,h1,h2,h4⟩
#print axioms ProductRegion.entry_pair
#print axioms ProductRegion.exit_pair
