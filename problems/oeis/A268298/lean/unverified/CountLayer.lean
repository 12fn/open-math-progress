import TuneRatio
open Finset OMA.S_oeis_a268298
namespace A268298


lemma count_layer {α : Type*} [Nonempty α] {S : Finset ℕ} {U V : ℝ}
    (p : α → ℕ → Prop) (hv : 0 ≤ V)
    (hc : ∀ n ∈ S, ∃ i, p i n)
    (hi : ∀ I : Finset α, (∀ i ∈ I, ∃ n, p i n) → (I.card:ℝ) ≤ U)
    (hb : ∀ i, ∀ T : Finset ℕ, (∀ n ∈ T, p i n) → (T.card:ℝ) ≤ V) :
    (S.card:ℝ) ≤ U*V := by
  classical
  choose! f hf using hc
  let I := S.image f
  have hu : (I.card:ℝ) ≤ U := by
    apply hi
    intro i h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact ⟨n,hf n hn⟩
  let B := fun i => S.filter (p i)
  have hs : S ⊆ I.biUnion B := fun n hn =>
    mem_biUnion.mpr ⟨f n,mem_image_of_mem _ hn,mem_filter.mpr ⟨hn,hf n hn⟩⟩
  have hh := (card_le_card hs).trans card_biUnion_le
  apply (Nat.cast_le.mpr hh : (S.card:ℝ) ≤ ↑(∑ i ∈ I,(B i).card)).trans
  rw [Nat.cast_sum]
  have hm := sum_le_sum (s:=I) (f:=fun i => ((B i).card:ℝ)) (g:=fun _ => V)
    (fun i _ => hb i _ fun n hn => (mem_filter.mp hn).2)
  rw [sum_const,nsmul_eq_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hu hv)

lemma count_split {S : Finset ℕ} {A B : ℝ} (p q : ℕ → Prop)
    (hc : ∀ n ∈ S, p n ∨ q n)
    (hp : ∀ T : Finset ℕ, (∀ n ∈ T, p n) → (T.card:ℝ) ≤ A)
    (hq : ∀ T : Finset ℕ, (∀ n ∈ T, q n) → (T.card:ℝ) ≤ B) :
    (S.card:ℝ) ≤ A+B := by
  classical
  rw [← card_filter_add_card_filter_not (s:=S) p,Nat.cast_add]
  exact add_le_add (hp _ fun _ h => (mem_filter.mp h).2)
    (hq _ fun _ h => (hc _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)

lemma count_ident {S : Finset ℕ} {Z : ℕ} (hc : ∀ n ∈ S, 3*n=Z) :
    (S.card:ℝ) ≤ 1 := by
  exact_mod_cast card_le_one.mpr (fun n hn m hm => Nat.eq_of_mul_eq_mul_left
    (by decide : 0<3) ((hc n hn).trans (hc m hm).symm))

