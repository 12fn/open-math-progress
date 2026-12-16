import PureRegion
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}

def Leaves (p r i : ℕ) : Prop := 3 ≤ i ∧ Shared p (i-1) ∧ r.Prime ∧ p ≠ r ∧ r ∣ a i

structure ChargePath (Q T : ℕ → ℕ) : Prop where
  inj : Function.Injective Q
  mono : StrictMono T
  leave : ∀ i, Leaves (Q i) (Q (i+1)) (T i)

lemma FirstRay.path (h : FirstRay P Q T) (hp : Occurrences P) :
    ChargePath Q (fun i => T (i+1)) :=
  ⟨h.inj hp,fun _ _ hj => h.strict (Nat.succ_lt_succ hj),fun i =>
    ⟨(h.step i).2.1,h.parent i,(hp.valid (h.atTime _)).1,
      (h.inj hp).ne (Nat.ne_of_lt (Nat.lt_succ_self _)), (hp.valid (h.atTime _)).2.2⟩⟩

structure FinalRay (Q T : ℕ → ℕ) : Prop where
  strict : StrictMono T
  last : ∀ i, Final (Q i) (T i)
  next : ∀ i, Shared (Q (i+1)) (T i+1)

lemma final_ray (hnp : ¬Perm) : ∃ Q T, FinalRay Q T := by
  obtain ⟨Q,T,h1,h2,h3⟩ := final_path hnp
  exact ⟨Q,T,h1,h2,h3⟩

lemma FinalRay.inj (h : FinalRay Q T) : Function.Injective Q := by
  intro i j he
  exact h.strict.injective (le_antisymm ((h.last j).2 _ (he ▸ (h.last i).1))
    ((h.last i).2 _ (he.symm ▸ (h.last j).1)))

lemma FinalRay.path (h : FinalRay Q T) : ChargePath Q (fun i => T i+1) :=
  ⟨h.inj,fun _ _ hj => Nat.succ_lt_succ (h.strict hj),fun i =>
    ⟨Nat.succ_le_succ (h.last i).1.1,(h.last i).1,(h.next i).2.1,
      h.inj.ne (Nat.ne_of_lt (Nat.lt_succ_self _)),(h.next i).2.2.1⟩⟩

lemma Leaves.spec (h : Leaves p r j) :
    p.Prime ∧ p ∣ a j ∧ p*r ∣ a j := by
  have hj := h.1
  have hd := h.2.1.2.2.2
  rw [Nat.sub_add_cancel (by omega)] at hd
  have hp := h.2.1.2.1
  exact ⟨hp,hd,((Nat.coprime_primes hp h.2.2.1).mpr h.2.2.2.1).mul_dvd_of_dvd_of_dvd
    hd h.2.2.2.2⟩

lemma Leaves.step (h : Leaves p r j) (w : Ramp joint F C) (hu : C ≤ U) (hp : p ≤ U) :
    r ≤ F U ∧ ∃ c ≤ F U, a j = p*c ∧ r ∣ c := by
  have hj := h.1
  obtain ⟨s,hs⟩ := h.spec.2.2
  have ha := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
  have hpos : 0 < s := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hs; omega)
  have hlt := w.bound U hu _ h.2.1.1 p h.spec.1 h.2.1.2.2.1 hp
  rw [Nat.sub_add_cancel (by omega),hs,mul_assoc] at hlt
  have hle := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlt)
  exact ⟨(Nat.le_mul_of_pos_right _ hpos).trans hle,r*s,hle,hs.trans (mul_assoc _ _ _),dvd_mul_right _ _⟩

#print axioms FinalRay.path
#print axioms Leaves.step


structure PureEdge (A Y p r : ℕ) : Prop where
  source : p.Prime
  target : r.Prime
  ne : p ≠ r
  product : (p*r-32).Prime
  lo : A < p
  hi : p ≤ Y
  dst : A < r
  top : r ≤ Y
  test : ∀ c ≥ 2, c ≤ r → (p*c-32).Prime → A < c ∧ c.Prime

lemma Leaves.clean (h : Leaves p r j) (w : Ramp joint F C) (hu : C ≤ U) (hp : p ≤ U)
    (hreg : PureRegion k b A X Y R₁) (hpx : X < p) (hy : F U ≤ Y) :
    a j = p*r ∧ PureEdge A Y p r := by
  have hj := h.1
  have hpr := h.spec.1
  have hpy := (hp.trans (w.grows _)).trans hy
  have hrd := h.2.2.1
  obtain ⟨hr,c,hc,he,hd⟩ := h.step w hu hp
  have hc2 : 2 ≤ c := by
    have hge := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have h0 : 0 < c := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
    exact hrd.two_le.trans (Nat.le_of_dvd h0 hd)
  obtain ⟨hgt,hcp⟩ := hreg.all p hpr hpx hpy c hc2 ((hc.trans hy).trans hreg.hi) ⟨j,by omega,he⟩
  have heq := (Nat.prime_dvd_prime_iff_eq hrd hcp).mp hd
  subst c
  refine ⟨he,hpr,hrd,h.2.2.2.1,?_,hreg.lo.trans_lt hpx,hpy,hgt,hr.trans hy,?_⟩
  · rw [← he]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega))
  intro c h2 hcr hc'
  have he' : p*c-32+32 = p*c := by have := hc'.two_le; omega
  obtain ⟨i,hi,hi'⟩ := saturated_incl h.2.1.1 hpr h.2.1.2.2.1 hc' (by rw [he']; exact dvd_mul_right _ _)
    (by rw [he',Nat.sub_add_cancel (by omega),he]; exact Nat.mul_le_mul_left _ hcr)
  exact hreg.all p hpr hpx hpy c h2 (hcr.trans ((hr.trans hy).trans hreg.hi)) ⟨i,hi,hi'.trans he'⟩

def RayPass (Q T : ℕ → ℕ) (A X Y n i : ℕ) : Prop :=
  Q i ≤ X ∧ (∀ j > i, X < Q j) ∧ ∀ j < n,
    a (T (i+1+j)) = Q (i+1+j) * Q (i+1+j+1) ∧ PureEdge A Y (Q (i+1+j)) (Q (i+1+j+1))

lemma ChargePath.grows (h : ChargePath Q T) (w : Ramp joint F C) (hx : C ≤ X)
    (hi : Q i ≤ X) (j : ℕ) : Q (i+j) ≤ F^[j] X := by
  induction j with
  | zero => exact hi
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ((h.leave (i+j)).step w (hx.trans (w.iter_le X j)) ih).1

lemma ChargePath.pass (h : ChargePath Q T) (w : Ramp joint F C) (hc : C ≤ A)
    (hreg : PureRegion k b A X Y R₁) (hr : F^[n+1] X ≤ Y) (hQ : Q 0 ≤ A) :
    ∃ i, RayPass Q T A X Y n i := by
  obtain ⟨i,hi,hgt⟩ := last_small h.inj (hQ.trans hreg.lo)
  have hx := hc.trans hreg.lo
  refine ⟨i,hi,hgt,fun j hj => ?_⟩
  have hmono : Monotone (fun t => F^[t] X) :=
    monotone_nat_of_le_succ fun t => by rw [Function.iterate_succ_apply']; exact w.grows _
  have hq : Q (i+1+j) ≤ F^[j+1] X := by
    rw [show i+1+j = i+(j+1) by omega]; exact h.grows w hx hi _
  apply (h.leave _).clean w (hx.trans (w.iter_le X (j+1))) hq hreg (hgt _ (by omega))
  rw [← Function.iterate_succ_apply' F (j+1) X]
  exact (hmono (show j+1+1 ≤ n+1 by omega)).trans hr

#print axioms ChargePath.pass

