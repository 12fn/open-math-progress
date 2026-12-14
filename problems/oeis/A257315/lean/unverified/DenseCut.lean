import CleanTurns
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

noncomputable def incident (g : ℕ → ℕ) (z _ : ℕ) : Finset ℕ :=
  {joint (g z),joint (g z+1)}

noncomputable def chargeAt (F : ℕ → ℕ) (A R₁ p : ℕ) := toll F A R₁ p + 1

noncomputable def cutCost (F : ℕ → ℕ) (A R₁ : ℕ) (E : Finset ℕ) (V W : ℕ) :=
  ∑ p ∈ E ∩ Finset.Ioc V W, chargeAt F A R₁ p

lemma Hooks.cost (h : Hooks X Y U E S t₁ t₂ f g Q)
    (w : Ramp joint H₁ B) (hv : B ≤ V) (hu : H₁ V ≤ U) (F : ℕ → ℕ) (A R₁ : ℕ) :
    totalFee (incident g) (chargeAt F A R₁) S 1 ≤ cutCost F A R₁ E V (H₁ U) := by
  simp only [totalFee,Finset.sum_range_one,layerFee,cutCost]
  apply Finset.sum_le_sum_of_subset
  intro p hp
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp hp
  have hz := (h.step _ hi).2.2
  obtain ⟨h1,h2,h3,h4⟩ := hz.range w hv hu
  simp only [incident,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl
  · exact Finset.mem_inter.mpr ⟨hz.first,Finset.mem_Ioc.mpr ⟨by omega,h4⟩⟩
  exact Finset.mem_inter.mpr ⟨hz.second,Finset.mem_Ioc.mpr ⟨h1,by omega⟩⟩

lemma Hooks.thick (h : Hooks X Y U E S t₁ t₂ f g Q)
    (w : Ramp joint H₁ B) (hv : B ≤ V) (hu : H₁ V ≤ U)
    (hc : (d+1)*cutCost F A R₁ E V (H₁ U) < S.card) :
    ∃ T₁, T₁.Nonempty ∧ Hooks X Y U E T₁ t₁ t₂ f g Q ∧
      ∀ i ∈ T₁, ∀ p ∈ incident g i 0, d * chargeAt F A R₁ p <
        (T₁.filter fun j => p ∈ incident g j 0).card := by
  have hh := (Nat.mul_le_mul_left (d+1) (h.cost w hv hu F A R₁)).trans_lt hc
  obtain ⟨T,ht,hcard,hgood⟩ := prune_features hh
  exact ⟨T,Finset.card_pos.mp ((Nat.sub_pos_of_lt hh).trans_le hcard),
    h.sub ht,fun i hi => hgood i hi 0 (by decide)⟩

structure CrossQuad (A R₁ V U W q r p s : ℕ) : Prop where
  clean : PureEdge A R₁ q r
  lower : V < q ∧ q ≤ U ∧ V < p ∧ p ≤ U
  upper : U < r ∧ r ≤ W ∧ U < s ∧ s ≤ W
  distinct : q ≠ p ∧ r ≠ s
  loPrime : p.Prime
  hiPrime : s.Prime
  middle : (r*p-32).Prime
  last : (p*s-32).Prime

structure CutCore (A R₁ V U W d : ℕ) (S : Finset ℕ) (f g Q T Z₀ : ℕ → ℕ) : Prop where
  positive : S.Nonempty
  hit : ∀ i ∈ S, CrossQuad A R₁ V U W (f i) (g i) (Q i) (T i)
  order : ∀ i ∈ S, ∀ j ∈ S, i < j →
    (g i = g j → Q i < f j ∧ Q i < Q j) ∧ (Q i = Q j → T i < g j ∧ T i < T j)
  degree : ∀ i ∈ S, ∀ p ∈ ({g i, Q i} : Finset ℕ),
    d * (Z₀ p + 1) < (S.filter fun j => p ∈ ({g j,Q j} : Finset ℕ)).card
  defects_left : ∀ i ∈ S, (defects A (g i) (Q i)).card ≤ Z₀ (g i)
  defects_right : ∀ i ∈ S, (defects A (Q i) (T i)).card ≤ Z₀ (Q i)

def DenseCut (A R₁ V U W d : ℕ) := ∃ S f g Q T Z₀, CutCore A R₁ V U W d S f g Q T Z₀

#print axioms Hooks.thick

lemma Hook.quad (h : Hook (badPrimes F A X Y R₁) U i j k)
    (hb : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hv : B ≤ V) (hv' : H₁ V ≤ U)
    (hs : CutWalk X Y U t u) (hi : t < i) (hk : k < u) :
    CrossQuad A R₁ V U (H₁ U) (joint i) (joint j) (joint (j+1)) (joint (k+1)) := by
  have hij := h.lt
  have hjk := h.gt
  obtain ⟨h1,h2,h3,h4⟩ := h.range w' hv hv'
  have hleft := h.left
  have hright := h.right
  have hx := hleft.range w' hv hv'
  have hy := hright.range w' hv hv'
  refine ⟨?_,⟨hx.1,hleft.2.1,h1,h2⟩,⟨h3,h4,hright.2.2.1,hy.2.1⟩,?_,
    (joint_spec (Nat.le_succ_of_le h.center.1)).2.1,
    (joint_spec (Nat.le_succ_of_le hright.1)).2.1,?_,?_⟩
  · rw [h.high j hij le_rfl]
    exact hb.clean_change w he hp hs hi (by omega)
      (hleft.2.1.trans_lt hleft.2.2.1).ne h.source
  · refine ⟨fun he => h.source (he.symm ▸ h.second),fun he => ?_⟩
    apply a_ne_of_lt (Nat.succ_pos j) (Nat.succ_lt_succ hjk)
    rw [h.center.2.2.2,hright.2.2.2,he,h.low _ le_rfl hjk,mul_comm]
  · rw [← h.center.2.2.2]
    exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos j))
  rw [h.low _ le_rfl hjk,← hright.2.2.2]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (Nat.succ_pos k))

lemma Hooks.dense (h : Hooks X Y U (badPrimes F A X Y R₁) S t₁ t₂ f g Q)
    (hb : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hv : B ≤ V) (hv' : H₁ V ≤ U) (hy : H₁ U ≤ Y)
    (hc : (d+1)*cutCost F A R₁ (badPrimes F A X Y R₁) V (H₁ U) < S.card) :
    DenseCut A R₁ V U (H₁ U) d := by
  obtain ⟨T,ht,hw,hd⟩ := h.thick w' hv hv' hc
  refine ⟨T,fun i => joint (f i),fun i => joint (g i),fun i => joint (g i+1),
    fun i => joint (Q i+1),toll F A R₁,ht,?_,?_,hd,?_,?_⟩
  · intro i hi
    obtain ⟨h1,h2,hz⟩ := hw.step i hi
    exact hz.quad hb w he hp w' hv hv' (hw.walk i hi) h1 h2
  · intro i hi j hj hij
    exact (hw.step _ hi).2.2.toZig.order (hw.step _ hj).2.2.toZig
      (hw.chronology hi hj hij)
  · intro i hi
    have hz := (hw.step _ hi).2.2
    have hm := mem_badPrimes.mp hz.first
    have hl := mem_badPrimes.mp hz.second
    exact hb.defects_le w he hp (joint_spec hz.center.1) hm.1 hz.center.2.2.2
      (hl.2.1.trans (hb.ax w).2.2.2)
  intro i hi
  have hz := (hw.step _ hi).2.2
  have hl := mem_badPrimes.mp hz.second
  rw [hz.low _ le_rfl hz.gt] at hl ⊢
  exact hb.defects_le w he hp (joint_spec hz.right.1) hl.1 hz.right.2.2.2
    (((hz.right.range w' hv hv').2.1.trans hy).trans (hb.ax w).2.2.2)

#print axioms Hooks.dense
