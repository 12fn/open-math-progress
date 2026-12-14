import RayCuts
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

def fPays (l p i : ℕ) := p.Prime ∧ p ∣ a i ∧ a i ≤ p^l

open scoped Classical in
noncomputable def fFee (hnp : ¬Perm) (l U p : ℕ) : ℕ :=
  ((f_finite hnp U).toFinset.filter (fPays l p)).card

lemma fFee_total (hnp : ¬Perm) (l U : ℕ) (S : Finset ℕ) :
    ∑ p ∈ S, fFee hnp l U p ≤ l*fCount U := by
  classical
  let T := (f_finite hnp U).toFinset
  have he (p : ℕ) : fFee hnp l U p = ∑ i ∈ T, if fPays l p i then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]; rfl
  simp_rw [he]
  rw [Finset.sum_comm]
  apply le_trans (b := ∑ _i ∈ T, l)
  · apply Finset.sum_le_sum
    intro i hi
    have hh : FDown U i := (f_finite hnp U).mem_toFinset.mp hi
    have hpos := (incoming_bounds hh.1).1.trans_le (incoming_bounds hh.1).2.1
    rw [Finset.sum_boole,Nat.cast_id]
    exact count_big_divisors (m := a i) (by omega) _ fun _ hx => (Finset.mem_filter.mp hx).2
  rw [Finset.sum_const,smul_eq_mul,mul_comm,fCount,Set.ncard_eq_toFinset_card _ (f_finite hnp U)]

lemma fdown_of_term (hr : Regime l B) (ha : B ≤ A) (hk : 1 ≤ k)
    (hp : p.Prime) (hd : p ∣ a k) (hgt : A^l < p) (hs : Small A (a k)) :
    FDown (A^l) k := by
  have hbase := hr.2.1.trans (ha.trans (hr.2.2.1 A ha).1)
  obtain ⟨z,hz,hza,hzd⟩ := hs
  have hpos : 0 < a k := by
    by_cases h : k = 1
    · rw [h]; exact (by decide : 0 < a 1)
    exact (by decide : 0 < 35).trans_le (a_odd_and_ge_35 (by omega)).2
  have hbig := hbase.trans_lt (hgt.trans_le (Nat.le_of_dvd hpos hd))
  have hk3 : 3 ≤ k := by
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact hbig.not_ge (by decide : a 1 ≤ 35)
    exact hbig.not_ge le_rfl
  have hu := (hr.2.2.1 A ha).2 k (by omega) z hz hzd hza
  exact ⟨hk3,hgt.trans_le (prime_le_face hpos (entering hk3).1 (entering hk3).2 hp hd),
    (incoming_bounds (Nat.le_succ_of_le hk3)).2.1.trans hu⟩

lemma small_fFee (hnp : ¬Perm) (hr : Regime l B) (ha : B ≤ A)
    (hi : 2 ≤ i) (hp : p.Prime) (hd : p ∣ a i) (hgt : A^l < p) :
    (smallSet A p (a (i+1))).card ≤ fFee hnp l (A^l) p := by
  classical
  let T := (f_finite hnp (A^l)).toFinset.filter (fPays l p)
  have hle := (hr.2.2.1 _ (ha.trans ((hr.2.2.1 _ ha).1.trans hgt.le))).2 i hi p hp hd le_rfl
  have hs : smallSet A p (a (i+1)) ⊆ T.image a := by
    intro m hm
    obtain ⟨hm',hdiv,hpr,hsm⟩ := Finset.mem_filter.mp hm
    have hmy := Nat.le_of_lt_succ (Finset.mem_range.mp hm')
    have := hpr.two_le
    have he : m-32+32 = m := by omega
    obtain ⟨k,hk,hke⟩ := saturated_incl hi hp hd hpr (by rwa [he]) (by rwa [he])
    rw [he] at hke
    have hdown := fdown_of_term hr ha hk hp (by rwa [hke]) hgt (by rwa [hke])
    exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨(f_finite hnp _).mem_toFinset.mpr
      hdown,hp,by rwa [hke],hke.le.trans (hmy.trans hle)⟩,hke⟩
  exact (Finset.card_le_card hs).trans Finset.card_image_le

#print axioms small_fFee
#print axioms fFee_total

lemma fmin_power (l M : ℕ) : ∃ A ≥ M, ∀ V ≥ A, fCount (A^l) ≤ fCount (V^l) := by
  let Z := {m | ∃ V ≥ M, fCount (V^l) = m}
  obtain ⟨A,hA,he⟩ := Nat.sInf_mem (show Z.Nonempty from ⟨_,M,le_rfl,rfl⟩)
  exact ⟨A,hA,fun V hv => he.le.trans
    (Nat.sInf_le (show fCount (V^l) ∈ Z from ⟨V,hA.trans hv,rfl⟩))⟩

lemma fFee_split (hnp : ¬Perm) (l A : ℕ) (h1 : X ≤ V) (h2 : V ≤ Y) :
    ∑ p ∈ Finset.Ioc X Y, fFee hnp l A p = (∑ p ∈ Finset.Ioc X V, fFee hnp l A p) +
      ∑ p ∈ Finset.Ioc V Y, fFee hnp l A p := by
  have he : Finset.Ioc X Y = Finset.Ioc X V ∪ Finset.Ioc V Y := by
    ext i
    simp only [Finset.mem_union,Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Ioc X V) (Finset.Ioc V Y) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_Ioc] at hi hj
    omega
  rw [he,Finset.sum_union hd]

def levelF (l S j : ℕ) := S^(l^j)

lemma levelF_step (l S j : ℕ) : levelF l S (j+1) = (levelF l S j)^l := by
  unfold levelF
  rw [pow_succ,pow_mul]

lemma levelF_mono (hl : 2 ≤ l) (S : ℕ) : Monotone (levelF l S) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [levelF_step]
  exact Nat.le_self_pow (by omega) _

lemma fFee_required (hnp : ¬Perm) (hl : 2 ≤ l) (S : ℕ)
    (h : ∀ j < n, K ≤ d * ∑ p ∈ Finset.Ioc (levelF l S j) (levelF l S (j+1)), fFee hnp l S p) :
    n*K ≤ d * ∑ p ∈ Finset.Ioc S (levelF l S n), fFee hnp l S p := by
  have hmono := levelF_mono hl S
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih fun j hj => h j (by omega)
    have h2 := h n (by omega)
    have hs : S ≤ levelF l S n := by simpa [levelF] using hmono (Nat.zero_le n)
    rw [fFee_split hnp l S hs (hmono (Nat.le_succ n)),Nat.succ_mul,mul_add]
    exact Nat.add_le_add h1 h2

def riseDepth (l d : ℕ) := (4*(d+1)+1)*l+1

lemma cheap_flevel (hnp : ¬Perm) (hl : 2 ≤ l) (S d : ℕ) :
    ∃ V ≥ S, V ≤ levelF l S (riseDepth l d) ∧
    (4*(d+1)+1)*(∑ p ∈ Finset.Ioc V (V^l), fFee hnp l S p) < fCount S+1 := by
  let n := riseDepth l d
  have hex : ∃ j < n, (4*(d+1)+1)*(∑ p ∈ Finset.Ioc (levelF l S j)
      (levelF l S (j+1)), fFee hnp l S p) < fCount S+1 := by
    by_contra! h
    have hb := (fFee_required hnp hl S h).trans
      (Nat.mul_le_mul_left _ (fFee_total hnp _ _ _))
    unfold n riseDepth at hb
    nlinarith
  obtain ⟨j,hj,hc⟩ := hex
  rw [levelF_step] at hc
  have hmono := levelF_mono hl S
  exact ⟨_,by simpa [levelF] using hmono (Nat.zero_le j),hmono hj.le,hc⟩

#print axioms cheap_flevel
