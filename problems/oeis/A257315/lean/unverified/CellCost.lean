import DenseCut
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

lemma cutCost_mono (h1 : X ≤ V) (h2 : W ≤ Y) :
    cutCost F A R₁ E V W ≤ cutCost F A R₁ E X Y := by
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simpa only [Finset.mem_inter,Finset.mem_Ioc] using (show i ∈ E ∧ X < i ∧ i ≤ Y from by
    simp only [Finset.mem_inter,Finset.mem_Ioc] at hi
    exact ⟨hi.1,h1.trans_lt hi.2.1,hi.2.2.trans h2⟩)

lemma cutCost_split (h1 : X ≤ V) (h2 : V ≤ Y) :
    cutCost F A R₁ E X Y = cutCost F A R₁ E X V + cutCost F A R₁ E V Y := by
  have he : E ∩ Finset.Ioc X Y = (E ∩ Finset.Ioc X V) ∪ (E ∩ Finset.Ioc V Y) := by
    ext i
    simp only [Finset.mem_inter,Finset.mem_union,Finset.mem_Ioc]
    grind
  have hd : Disjoint (E ∩ Finset.Ioc X V) (E ∩ Finset.Ioc V Y) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [Finset.mem_inter,Finset.mem_Ioc] at hi hj
    omega
  unfold cutCost
  rw [he,Finset.sum_union hd]

lemma cutCost_bound (w : Ramp joint F C) (ha : C ≤ A) (hx : A ≤ X)
    (hn : R₁^4 ≤ A^5) (hk : Nat.card (Falls joint F A) = K) (Y : ℕ) :
    cutCost F A R₁ (badPrimes F A X Y R₁) X Y ≤ 4*K := by
  let E := badPrimes F A X Y R₁
  have hb : E.card ≤ 2*K := hk ▸ w.bad_bound ha hn hx Y
  have hc := w.cost_le ha hn (S := E) (fun _ hi =>
    ⟨hx.trans_lt (mem_badPrimes.mp hi).1,(mem_badPrimes.mp hi).2.2.1⟩)
  rw [hk] at hc
  unfold cutCost
  apply (Finset.sum_le_sum_of_subset (Finset.inter_subset_left :
    E ∩ Finset.Ioc X Y ⊆ E)).trans
  simp only [chargeAt,toll,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
  omega

lemma SweepBand.cost (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (hk : Nat.card (Falls joint F A) = K) :
    cutCost F A R₁ (badPrimes F A X Y R₁) X Y ≤ 3*K := by
  let E := badPrimes F A X Y R₁
  obtain ⟨ha,hx,_⟩ := h.ax w
  have hc := w.cost_le ha h.narrow (S := E) (fun _ hi =>
    ⟨hx.trans_lt (mem_badPrimes.mp hi).1,(mem_badPrimes.mp hi).2.2.1⟩)
  have hf : 2*E.card < K := h.few
  rw [hk] at hc
  unfold cutCost
  apply (Finset.sum_le_sum_of_subset (Finset.inter_subset_left :
    E ∩ Finset.Ioc X Y ⊆ E)).trans
  simp only [chargeAt,toll,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
  omega

#print axioms SweepBand.cost

lemma cutCost_lower (o : Outer H₁ J₁ b)
    (h : ∀ j < n, K ≤ d*cutCost F A R₁ E (J₁^[j] X) (J₁^[j+1] X)) :
    n*K ≤ d*cutCost F A R₁ E X (J₁^[n] X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [cutCost_split (show X ≤ J₁^[n] X from o.iter (Nat.zero_le n))
      (o.iter (Nat.le_succ n)),Nat.succ_mul,mul_add]
    exact Nat.add_le_add h1 h2

def cells (d : ℕ) := 12*(d+1)+1

lemma SweepBand.light (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (hk : Nat.card (Falls joint F A) = K)
    (o : Outer H₁ J₁ b) (hw : J₁^[cells d] X ≤ Y) :
    ∃ L ≥ X, J₁ L ≤ Y ∧ 4*(d+1)*cutCost F A R₁ (badPrimes F A X Y R₁) L (J₁ L) < K := by
  let E := badPrimes F A X Y R₁
  have hbound := (cutCost_mono le_rfl hw).trans (h.cost w hk)
  have he : ∃ j < cells d,
      4*(d+1)*cutCost F A R₁ E (J₁^[j] X) (J₁^[j+1] X) < K := by
    by_contra! hn
    have hle := (cutCost_lower o hn).trans (Nat.mul_le_mul_left _ hbound)
    have := h.few
    unfold cells at hle
    nlinarith
  obtain ⟨j,hj,hj'⟩ := he
  rw [Function.iterate_succ_apply'] at hj'
  refine ⟨_,o.iter (Nat.zero_le j),?_,hj'⟩
  rw [← Function.iterate_succ_apply' J₁ j X]
  exact (o.iter hj).trans hw

def CutResult (A R₁ V U W K d : ℕ) :=
  DirectSet A R₁ V U W K ∨ DenseCut A R₁ V U W d

lemma SweepBand.all_cuts (h : SweepBand F C A X Y R₁ K) (w : Ramp joint F C)
    (he : 1 ≤ e) (hp : ∀ x, F x ^ e ≤ x^(e+1))
    (w' : Ramp joint H₁ B) (hx : B ≤ X)
    (hu : H₁ X ≤ U) (hv : B ≤ V) (hvu : H₁ V ≤ U) (hy : H₁ U ≤ Y)
    (hb : 4*(d+1)*cutCost F A R₁ (badPrimes F A X Y R₁) V (H₁ U) < K) :
    CutResult A R₁ V U (H₁ U) K d := by
  obtain ⟨S,t₁,t₂,hs,hg⟩ := h.walks w he hp w' hx hu hy
  rcases hg.divide hs h.few with ⟨T,f,hc,ht⟩|⟨T,f,g,Q,hc,ht⟩
  · exact Or.inl (ht.project h w he hp w' hv hvu hc)
  rw [mul_assoc] at hb
  exact Or.inr (ht.dense h w he hp w' hv hvu hy (by omega))

#print axioms SweepBand.all_cuts
