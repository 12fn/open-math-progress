import Bundle2
namespace A239428.Fan
open A239428.Ramp OMA.S_oeis_a239428
open Finset
open scoped Classical

abbrev Index := Σ _ : ℕ, Σ _ : ℕ, ℕ

def basket (n d : ℕ) (F : ℕ → Finset ℕ) : Finset Index :=
  (Icc 1 d).sigma (fun i => (range (d+1-i)).sigma (fun _ => F (n-i)))

def value (z : Index) := z.2.2-z.2.1

def weighted (n d : ℕ) (F : ℕ → Finset ℕ) :=
  ∑ i ∈ Icc 1 d, (d+1-i)*(F (n-i)).card

theorem basket_size (n d : ℕ) (F : ℕ → Finset ℕ) :
    (basket n d F).card = weighted n d F := by
  simp [basket,card_sigma,weighted]

noncomputable def profile (n d : ℕ) := weighted n d ends
noncomputable def cost (n d : ℕ) := weighted n d (fun m => thin m d)

theorem upper {n d : ℕ} (hd : d ≤ n) :
    (ordered (n-d)).card ≤ (d+1)*(ordered n).card + profile n d := by
  have he : (Valley.extended (n-d) d).card ≤ (d+1)*(ordered n).card := by
    unfold Valley.extended
    rw [Nat.sub_add_cancel hd]
    apply le_trans card_biUnion_le
    apply le_trans (sum_le_sum (fun i _ => card_image_le (s := ordered n) (f := fun x : ℕ => x-i)))
    rw [sum_const,smul_eq_mul,card_range]
  have hs : ordered (n-d) ⊆ Valley.extended (n-d) d ∪ (basket n d ends).image value := by
    intro x hx
    rcases mem_union.mp (Valley.cover (n-d) d hx) with h|h
    · exact mem_union_left _ h
    obtain ⟨⟨a,b⟩,hab,h⟩ := mem_biUnion.mp h
    have ht : a+b<d := (mem_filter.mp hab).2
    obtain ⟨y,hy,hx⟩ := mem_image.mp h
    apply mem_union_right
    let i := d-(a+b)
    refine mem_image.mpr ⟨⟨i,a,y⟩,mem_sigma.mpr ⟨mem_Icc.mpr
      ⟨by change 1 ≤ i;unfold i;omega,by change i ≤ d;unfold i;omega⟩,
      mem_sigma.mpr ⟨mem_range.mpr ?_,?_⟩⟩,hx⟩
    · change a < d+1-i
      unfold i
      omega
    · change y ∈ ends (n-i)
      rw [show n-i=n-d+a+b by unfold i;omega]
      exact hy
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add he (card_image_le.trans (basket_size ..).le)))

theorem criterion (h : ∀ n > 1000001, ∃ d ≤ n,
    2*(d+1)+profile n d < (ordered (n-d)).card) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  obtain ⟨d,hd,he⟩ := h n hi
  by_contra! hc
  have ht := upper hd
  linarith only [ht,he,Nat.mul_le_mul_left (d+1) (ordered_small hc)]
end A239428.Fan
