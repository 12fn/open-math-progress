import ExtraRise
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
variable {w : ℕ → ℕ}

noncomputable def riseTags (i _j : ℕ) : Finset (Fin 4 × ℕ) :=
  insert (0,joint i) (insert (1,joint (i-1)) (insert (2,(a i).minFac)
    ((a i).primeFactors.image fun s => (3,s))))

lemma rise_out : (0,p) ∈ riseTags i j ↔ joint i = p := by
  simp +decide [riseTags,eq_comm]

lemma rise_in : (1,p) ∈ riseTags i j ↔ joint (i-1) = p := by
  simp +decide [riseTags,eq_comm]

lemma rise_min : (2,p) ∈ riseTags i j ↔ (a i).minFac = p := by
  simp +decide [riseTags,eq_comm]

lemma rise_fac : (3,p) ∈ riseTags i j ↔ p ∈ (a i).primeFactors := by
  simp +decide [riseTags,eq_comm]

lemma FUp.rise_factor (h : FUp U i) {z : Fin 4 × ℕ} (hz : z ∈ riseTags i j) :
    z.2.Prime ∧ z.2 ∣ a i := by
  have hi := h.1
  have hp := joint_spec (by omega : 2 ≤ i)
  have hx := (a_odd_and_ge_35 hp.1).2
  simp only [riseTags,Finset.mem_insert,Finset.mem_image] at hz
  rcases hz with rfl|rfl|rfl|⟨s,hs,rfl⟩
  · exact ⟨hp.2.1,hp.2.2.1⟩
  · exact entering hi
  · exact ⟨Nat.minFac_prime (by dsimp; omega),Nat.minFac_dvd _⟩
  · exact ⟨(Nat.mem_primeFactors.mp hs).1,(Nat.mem_primeFactors.mp hs).2.1⟩


def riseWeight (w : ℕ → ℕ) (z : Fin 4 × ℕ) := w z.2

lemma rise_cost (hr : Regime l B) (hv : B ≤ V)
    (hS : ∀ i ∈ S, FUp (V^l) i) (w : ℕ → ℕ) :
    totalFee riseTags (riseWeight w) S 1 ≤ 4 * ∑ p ∈ Finset.Ioc V (V^l), w p := by
  have hin : S.biUnion (fun i => riseTags i 0) ⊆ Finset.univ ×ˢ Finset.Ioc V (V^l) := by
    intro z hz
    obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp hz
    have hf := (hS i hi).rise_factor ht
    have hm := (hS i hi).source hr hv hf.1 hf.2
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_Ioc.mpr ⟨hm.1,hm.2.1⟩⟩
  simp only [totalFee,Finset.sum_range_one,layerFee]
  refine (Finset.sum_le_sum_of_subset hin).trans ?_
  rw [Finset.sum_product]
  simp [riseWeight]

lemma tiny_tags (hr : Regime l B) (hv : B ≤ V)
    (hS : ∀ i ∈ S, FUp (V^l) i)
    (h : 4*(d+1)*(∑ p ∈ Finset.Ioc V (V^l), w p) < S.card) :
    ∃ E ⊆ S, E.Nonempty ∧ ∀ i ∈ E, ∀ z ∈ riseTags i 0,
      d*w z.2 < (E.filter fun j => z ∈ riseTags j 0).card := by
  rw [mul_comm 4,mul_assoc] at h
  have hh := (Nat.mul_le_mul_left (d+1) (rise_cost hr hv hS w)).trans_lt h
  obtain ⟨E,he,hE,ht⟩ := prune_features hh
  exact ⟨E,he,Finset.card_pos.mp ((Nat.sub_pos_of_lt hh).trans_le hE),
    fun i hi => ht i hi 0 (by decide)⟩
#print axioms tiny_tags

lemma simple_cost (hr : Regime l B) (hv : B ≤ V)
    (hS : ∀ i ∈ S, SimpleRise (V^l) i)
    (hw : ∀ i ∈ S, 0 < w (joint i)) :
    S.card ≤ ∑ p ∈ Finset.Ioc V (V^l), w p := by
  have hin : S.image joint ⊆ Finset.Ioc V (V^l) := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    have hh := (hS i hi).1.own hr hv
    exact Finset.mem_Ioc.mpr ⟨hh.1,hh.2.1⟩
  have hinj : Set.InjOn joint S := fun _ hi _ hj => (hS _ hi).unique (hS _ hj)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hin)
  rw [Finset.sum_image hinj]
  simpa using Finset.sum_le_sum (show ∀ i ∈ S, 1 ≤ w (joint i) from hw)

lemma extra_tags (hr : Regime l B) (hv : B ≤ V)
    (hS : ∀ i ∈ S, FUp (V^l) i) (hw : ∀ i ∈ S, 0 < w (joint i))
    (h : (4*(d+1)+1)*(∑ p ∈ Finset.Ioc V (V^l), w p) < S.card) :
    ∃ E ⊆ S, E.Nonempty ∧ (∀ i ∈ E, ExtraRise (V^l) i) ∧
      ∀ i ∈ E, ∀ z ∈ riseTags i 0,
        d*w z.2 < (E.filter fun j => z ∈ riseTags j 0).card := by
  classical
  let P := fun i => a i ≤ joint i*(V^l)
  have hp := simple_cost hr hv (S := S.filter P)
    (fun i hi => ⟨hS i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
    (w := w) (fun i hi => hw i (Finset.mem_filter.mp hi).1)
  let T := S.filter (fun i => ¬P i)
  have hn : (S.filter P).card + T.card = S.card := Finset.card_filter_add_card_filter_not P
  have hs : T ⊆ S := Finset.filter_subset _ _
  rw [add_mul,one_mul] at h
  obtain ⟨E,he,hE,ht⟩ := tiny_tags hr hv (fun i hi => hS i (hs hi)) (w := w) (d := d) (by omega)
  exact ⟨E,he.trans hs,hE,fun i hi => ⟨hS i (hs (he hi)),
    lt_of_not_ge (Finset.mem_filter.mp (he hi)).2⟩,ht⟩
#print axioms extra_tags
