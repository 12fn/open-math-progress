import ProductWindow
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

def PureThrough (A R p y : ℕ) := ∀ c ≥ 2, c ≤ R → p*c ≤ y →
  (p*c-32).Prime → A < c ∧ c.Prime

lemma AllUsedPure.through (h : AllUsedPure A R₁ p)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) :
    PureThrough A R₁ p (a (i+1)) := by
  intro c hc hb hle hpr
  have hh : p*c-32+32 = p*c := by have := hpr.two_le; omega
  obtain ⟨k,hk,he⟩ := saturated_incl hi hp hd hpr
    (by rw [hh]; exact dvd_mul_right _ _) (by rwa [hh])
  exact h c hc hb ⟨k,hk,he.trans hh⟩

structure ProductPoint (A X Y R₁ Z p q r : ℕ) : Prop where
  common : p.Prime
  left : q.Prime
  right : r.Prime
  range : X < p ∧ p ≤ Y ∧ A < q ∧ q ≤ R₁ ∧ A < r ∧ r ≤ R₁
  before : p*q ≤ Z
  after : Z < p*r
  first : (p*q-32).Prime
  second : (p*r-32).Prime
  pure : PureThrough A R₁ p (p*r)
  extra : (X < q ∧ q ≤ Y ∧ PureThrough A R₁ q (p*r)) ∨ FirstTwo p q r

def Untainted (E : Finset ℕ) (i : ℕ) : Prop := ∀ p ∈ E, ¬ p ∣ a i

lemma ProductRegion.point (h : ProductRegion A X Y R₁ E) (s : Sweep X Y t u)
    (hv : ProductWindow H₁ B X Y Z) (hc : ProductCross t u Z i)
    (ht : Untainted (E) i) :
    ∃ q r, ProductPoint A X Y R₁ Z (joint i) q r := by
  have hi := hc.lo
  have hu := hc.hi
  have ht' := s.start
  obtain ⟨hx,hy⟩ := s.mid i (by omega) hu
  obtain ⟨hca,hax,_,_⟩ := h.ax
  
  have hpr := joint_spec (by omega : 2 ≤ i)
  have hgood := h.all_pure hx hy hpr.2.1
    (fun hmem => ht _ hmem hpr.2.2.1)
  have hthrough := hgood.through hpr.1 hpr.2.1 hpr.2.2.1
  obtain ⟨q,hq,hqa,hqr,hqz,hh⟩ := h.entry_pair s hv hc
  obtain ⟨r,hr,hra,hrr,hy'⟩ := h.exit_pair s hc
  rw [hy'] at hthrough
  have hz := hc.after.trans_eq hy'
  have hqr' := Nat.lt_of_mul_lt_mul_left (hqz.trans_lt hz)
  have hpri : (joint i*q-32).Prime := by
    rcases hh with heq|⟨_,heq⟩
    · rw [← heq]; exact sub_32_mapsTo (show 1 ≤ i by omega)
    rw [← heq]; exact sub_32_mapsTo (show 1 ≤ i-1 by omega)
  refine ⟨q,r,hpr.2.1,hq,hr,⟨hx,hy,hqa,hqr,hra,hrr⟩,hqz,hz,hpri,
    by rw [← hy']; exact sub_32_mapsTo (show 1 ≤ i+1 by omega),hthrough,?_⟩
  rcases hh with hh|⟨hh,hw⟩
  · have hd : q ∣ a i := by rw [hh]; exact dvd_mul_left _ _
    have h1 := (hv.ramp.grows _).trans_lt (hv.high_factor hpr.1 hc.after hq hd)
    have h2 := (Nat.lt_of_mul_lt_mul_left
      ((Nat.mul_le_mul_right q hx.le).trans_lt (hqz.trans_lt hv.upper))).le
    have hd' := h.all_pure h1 h2 hq (fun hmem => ht _ hmem hd)
    exact Or.inl ⟨h1,h2,hy' ▸ hd'.through hpr.1 hq hd⟩
  exact Or.inr (singleton_first_two hpr.2.1 (by omega) hpr.1 hh hw hy' hq hr hqr'
    (fun c hc hcr hprime => (hthrough c hc (hcr.trans hrr)
      (Nat.mul_le_mul_left _ hcr) hprime).2))
#print axioms ProductRegion.point

lemma value_prune (h : ∀ i ∈ S, ValueUp Z i) (he : ∀ p ∈ E, Nat.Prime p) :
    ∃ T ⊆ S, S.card ≤ T.card + E.card ∧ ∀ i ∈ T, Untainted E i := by
  classical
  let T := S.filter (Untainted E)
  let W := S.filter (fun i => ¬Untainted E i)
  have hex : ∀ i ∈ W, ∃ p ∈ E, p ∣ a i := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    unfold Untainted at hn
    push Not at hn
    exact hn
  choose! f hf using hex
  have hle : W.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn f (fun i hi => (hf i hi).1)
    intro i hi j hj heq
    exact (h _ (Finset.mem_filter.mp hi).1).separated (h _ (Finset.mem_filter.mp hj).1)
      (he _ (hf _ hi).1) (hf _ hi).2 (by rw [heq]; exact (hf _ hj).2)
  have hcard : T.card + W.card = S.card := Finset.card_filter_add_card_filter_not _
  exact ⟨T,Finset.filter_subset _ _,by omega,fun _ hi => (Finset.mem_filter.mp hi).2⟩

def ProductPoints (A X Y R₁ Z p : ℕ) : Prop :=
  ∃ q r, ProductPoint A X Y R₁ Z p q r

def ProductSet (A X Y R₁ Z K : ℕ) : Prop :=
  ∃ S : Finset ℕ, K < 2*S.card ∧ ∀ p ∈ S, ProductPoints A X Y R₁ Z p

lemma product_count (h : ProductRegion A X Y R₁ E) (hfew : 2*E.card < K)
    (hv : ProductWindow H₁ B X Y Z)
    (hs : K ≤ S.card) (hh : ∀ i ∈ S, ∃ t u, Sweep X Y t u ∧ ProductCross t u Z i) :
    ProductSet A X Y R₁ Z K := by
  have hu : ∀ i ∈ S, ValueUp Z i := by
    intro i hi
    obtain ⟨_,_,s,hh⟩ := hh i hi
    exact hh.value s.start
  obtain ⟨T,ht,hc,hT⟩ := value_prune hu (E := E)
    h.prime
  have hsep : Set.InjOn joint T := by
    intro i hi j hj heq
    have h1 := hu i (ht hi)
    have h2 := hu j (ht hj)
    have hp := joint_spec (by have := h1.1; omega : 2 ≤ i)
    exact h1.separated h2 hp.2.1 hp.2.2.1
      (by rw [heq]; exact (joint_spec (by have := h2.1; omega : 2 ≤ j)).2.2.1)
  refine ⟨T.image joint,?_,fun p hp' => ?_⟩
  · rw [Finset.card_image_of_injOn hsep]
    omega
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp'
  obtain ⟨_,_,s,hs'⟩ := hh _ (ht hi)
  exact h.point s hv hs' (hT _ hi)

#print axioms product_count
