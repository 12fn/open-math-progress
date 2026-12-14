import R80
namespace A239428.Valley
open A239428.Grid A239428.Ramp OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends depth)
open scoped Classical

def shifts (R : Finset ℕ) (q : ℕ) := R.image (·+(q-1))

noncomputable def poles (A : ℝ) (N q : ℕ) :=
  (Ioc N (2*N)).filter fun t => (N:ℝ) < 2*A*(order N:ℝ)^2 *
    (len (order N):ℝ)^3*(ends t).card ∧ a (t+q) ≤ 1

def rectangleAt (A : ℝ) (N q : ℕ) (L R : Finset ℕ) :=
  ∀ l ∈ L, ∀ r ∈ R, l+r ∈ poles A N q

theorem endpoints {A : ℝ} {N q : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : rectangleAt A N q L R) (hi : i ∈ L ×ˢ R) :
    (N < i.1+i.2 ∧ i.1+i.2 ≤ 2*N) ∧ (N:ℝ) < 2*A*(order N:ℝ)^2 *
    (len (order N):ℝ)^3*(ends (i.1+i.2)).card ∧ a (i.1+i.2+q) ≤ 1 := by
  have hh := mem_filter.mp (hf _ (mem_product.mp hi).1 _ (mem_product.mp hi).2)
  exact ⟨mem_Ioc.mp hh.1,hh.2⟩

theorem remaining {A : ℝ} {N h q : ℕ} {L R : Finset ℕ} {i : Cell}
    (hf : rectangleAt A N q L R) (hq : 0 < q) (hr : R.card = h) (hi : i ∈ L ×ˢ R) :
    (ends (i.1+i.2)).card ≤ (rows N h (shifts R q) i.1 i.2).card +
      (thin (i.1+i.2) h).card + (2*depth (order N) + 2*h) := by
  let t := i.1+i.2
  let T := shifts R q
  have he (j) (hj : j ∈ T) : (ordered (i.1+j+1)).card ≤ 2 := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
    rw [show i.1+(r+(q-1))+1=i.1+r+q by omega]
    exact ordered_small (mem_filter.mp (hf _ (mem_product.mp hi).1 r hr)).2.2
  have ht : (T.biUnion (fun j => ordered (i.1+j+1))).card ≤ 2*h := by
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_card_nsmul T _ 2 he)
    rw [smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ (card_image_le.trans hr.le)
  let I := range (depth (order N))
  have hd : (Grid.discard N T i.1 i.2).card ≤ 2*depth (order N)+2*h := by
    apply le_trans (card_union_le ..)
    apply Nat.add_le_add _ ht
    apply le_trans (card_union_le ..)
    have : (Triple.reflectAt t I).card ≤ depth (order N) := card_image_le.trans (card_range _).le
    change I.card+(Triple.reflectAt t I).card ≤ _
    unfold I at *
    rw [card_range]
    omega
  have hh : ends t ⊆ thick t h ∪ thin t h := by
    intro x hx
    simp only [thick,thin,mem_union,mem_filter,hx,true_and]
    tauto
  have h₁ := (card_le_card hh).trans (card_union_le ..)
  have h₂ := le_card_sdiff (Grid.discard N T i.1 i.2) (thick t h)
  change (ends t).card ≤ (thick t h \ Grid.discard N T i.1 i.2).card + (thin t h).card + _
  omega
end A239428.Valley
