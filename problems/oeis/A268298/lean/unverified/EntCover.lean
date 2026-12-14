import EntVertical
open Finset OMA.S_oeis_a268298
namespace A268298


lemma ent_cover {S : Finset ℕ} (I : Finset ℕ) (p : ℕ → ℕ → Prop) (cost : ℕ → ℝ)
    (hc : ∀ n ∈ S, ∃ i ∈ I, p i n)
    (hb : ∀ i ∈ I, ∀ T : Finset ℕ, (∀ n ∈ T, p i n) → (T.card:ℝ) ≤ cost i) :
    (S.card:ℝ) ≤ ∑ i ∈ I, cost i := by
  classical
  let V := fun i => S.filter (p i)
  have hs : S ⊆ I.biUnion V := by
    intro n hn
    obtain ⟨i,hi,h⟩ := hc n hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have h := (card_le_card hs).trans (card_biUnion_le)
  apply (Nat.cast_le.mpr h : (S.card:ℝ) ≤ ↑(∑ i ∈ I, (V i).card)).trans
  rw [Nat.cast_sum]
  exact sum_le_sum (fun i hi => hb i hi _ (fun n hn => (mem_filter.mp hn).2))

lemma ent_card_size {S : Finset ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → (j:ℝ) ≤ i+a) :
    (S.card:ℝ) ≤ a+1 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp;linarith
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image id hne
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id hne
  have hij : i ≤ j := hmin j hj
  have hsub : S ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨hmin x hx,hmax x hx⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : S.card + i ≤ j+1 := by omega
  have hc'' : (S.card:ℝ)+i ≤ j+1 := by exact_mod_cast hc'
  linarith [h i hi j hj hij]

lemma ent_card_image {S : Finset ℕ} (p : ℕ → Prop) (f : ℕ → ℕ) (a : ℝ)
    (hc : ∀ n ∈ S, ∃ i, p i ∧ 3*n=f i)
    (hb : ∀ T : Finset ℕ, (∀ i ∈ T, p i) → (T.card:ℝ) ≤ a) :
    (S.card:ℝ) ≤ a := by
  classical
  choose! j hj using hc
  have hi : Set.InjOn j S := by
    intro n hn m hm h
    have e := (hj n hn).2
    rw [h,← (hj m hm).2] at e
    omega
  rw [← card_image_of_injOn hi]
  apply hb
  intro i hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  exact (hj n hn).1

