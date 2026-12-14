import R71
namespace A239428.Near
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order depth order_tends)
open scoped Classical

noncomputable def total (L R : Finset ℕ) := ∑ i ∈ L ×ˢ R, (ends (i.1+i.2)).card
noncomputable def mass (N h : ℕ) (L R : Finset ℕ) :=
  ∑ c : Color, (labels N h L R c).card

theorem close_total {N h j w : ℕ} {L R : Finset ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) (hw : 0 < w) (b : ℕ) :
    b * mass N h L R * w ≤ 20*N*b^2 + 8*(tickets L R j).card*w := by
  have aux (c : Color) (_ : c ∈ univ) :
      b * (labels N h L R c).card * w ≤ 5*N*b^2 + 2*(tickets L R j).card*w := by
    apply (lower (X := labels N h L R c) (N := N)
      (fun _ h => (witness hf h).1) hw (by omega) b).trans
    have ht := close_bound c hf hh hn
    unfold tickets
    rw [card_sigma]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 ht)) _
  have ht := sum_le_sum aux
  rw [← sum_mul,← mul_sum,sum_const,smul_eq_mul,
    show (univ : Finset Color).card=4 by decide] at ht
  unfold mass
  linarith only [ht]

theorem concentration {N h j w B : ℕ} {L R : Finset ℕ}
    (hf : fits N L R) (hh : j+w ≤ h) (hn : h ≤ N) (hw : 0 < w)
    (hp : total L R ≤ 2 * mass N h L R)
    (hu : ∀ i ∈ L ×ˢ R, (ordered (i.1+i.2-j+1)).card ≤ B*(ends (i.1+i.2)).card) :
    total L R * w ≤ 20*N*(16*B+2)^2 := by
  have hc : (tickets L R j).card ≤ B*total L R := by
    rw [tickets,card_sigma,total,mul_sum]
    exact sum_le_sum hu
  have ht := close_total hf hh hn hw (16*B+2)
  linarith only [ht,Nat.mul_le_mul_right w hc,Nat.mul_le_mul_right ((8*B+1)*w) hp]

theorem minor {N h l r : ℕ} :
    (ends (l+r)).card ≤ (rows N h ∅ l r).card +
      (thin (l+r) h).card + 2*depth (order N) := by
  have h₀ : ends (l+r) ⊆ thick (l+r) h ∪ thin (l+r) h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₁ := (card_le_card h₀).trans (card_union_le ..)
  have h₂ := le_card_sdiff (discard N ∅ l r) (thick (l+r) h)
  have h₃ : (discard N ∅ l r).card ≤ 2*depth (order N) := by
    unfold Grid.discard
    simp only [biUnion_empty,union_empty]
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (le_refl _) (show (Triple.reflectAt (l+r)
      (range (depth (order N)))).card ≤ (range (depth (order N))).card from card_image_le)).trans
    rw [card_range]
    omega
  unfold rows
  omega
end A239428.Near
