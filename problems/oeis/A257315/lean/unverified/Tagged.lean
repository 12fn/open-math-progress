import Feature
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

noncomputable def tagFee (hnp : ¬Perm) (l W U : ℕ) (p : Bool × ℕ) : ℕ :=
  fees hnp l W U p.2

lemma tagFee_sum (hnp : ¬Perm) (l W U : ℕ) (T : Finset (Bool × ℕ)) :
    ∑ p ∈ T, tagFee hnp l W U p ≤ 2*l*jumps W U := by
  have hs : T ⊆ Finset.univ ×ˢ T.image Prod.snd := by
    intro x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩
  refine (Finset.sum_le_sum_of_subset hs).trans ?_
  rw [Finset.sum_product]
  simp only [tagFee, Finset.sum_const, Finset.card_univ, Fintype.card_bool, smul_eq_mul]
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (sum_fees hnp l W U _)

noncomputable def tags (Z₁ : ℕ × ℕ → ℕ → ℕ) (x : ℕ × ℕ) (j : ℕ) : Finset (Bool × ℕ) :=
  insert (false,joint (Z₁ x j)) ((a (Z₁ x j+1)).primeFactors.image (fun p => (true,p)))

lemma source_tag (z : ℕ × ℕ) : (false,p) ∈ tags Z₁ z j ↔ joint (Z₁ z j) = p := by
  simp [tags,eq_comm]

lemma divisor_tag (z : ℕ × ℕ) :
    (true,p) ∈ tags Z₁ z j ↔ p ∈ (a (Z₁ z j+1)).primeFactors := by
  simp [tags]

lemma fee_total (hnp : ¬Perm) (l W U n : ℕ) (I : Finset (ℕ × ℕ)) (Z₁ : ℕ × ℕ → ℕ → ℕ) :
    totalFee (tags Z₁) (tagFee hnp l W U) I n ≤ n*(2*l*jumps W U) :=
  totalFee_le fun _ _ => tagFee_sum hnp l W U _

#print axioms fee_total


def blockCount (l n d : ℕ) := 2*(d+1)*n*l+2

lemma tag_prune (hnp : ¬Perm) (l W U n d : ℕ) (Z₁ : ℕ × ℕ → ℕ → ℕ)
    (hpos : 0 < S.card) (hsize : jumps W U ≤ S.card) :
    ∃ T ⊆ S ×ˢ Finset.range (blockCount l n d), S.card < T.card ∧
      ∀ i ∈ T, ∀ j < n, ∀ p ∈ tags Z₁ i j,
        d*fees hnp l W U p.2 < (T.filter fun x => p ∈ tags Z₁ x j).card := by
  let I := S ×ˢ Finset.range (blockCount l n d)
  let w := tagFee hnp l W U
  have hu : (d+1)*totalFee (tags Z₁) w I n ≤ 2*(d+1)*n*l*S.card := by
    refine (Nat.mul_le_mul_left _ (fee_total hnp l W U n I Z₁)).trans ?_
    rw [show (d+1)*(n*(2*l*jumps W U)) = 2*(d+1)*n*l*jumps W U by ring]
    exact Nat.mul_le_mul_left _ hsize
  have he : I.card = 2*(d+1)*n*l*S.card+2*S.card := by
    simp only [I,Finset.card_product,Finset.card_range,blockCount]
    ring
  obtain ⟨T,ht,hc,hg⟩ := prune_features
    (show (d+1)*totalFee (tags Z₁) w I n < I.card by omega)
  exact ⟨T,ht,by omega,hg⟩

#print axioms tag_prune
