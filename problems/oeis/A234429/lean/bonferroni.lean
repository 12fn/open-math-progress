import divisor_count

open Finset
namespace A234429

def smallSets (S : Finset ℕ) (r : ℕ) := S.powerset.filter (fun T => T.card≤r)
lemma mem_smallSets {S T : Finset ℕ} {r : ℕ} :
    T∈smallSets S r ↔ T⊆S ∧ T.card≤r := by simp [smallSets]

lemma slice_sum (S : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) :
    ∑ T ∈ smallSets S r, f T.card = ∑ j ∈ range (r+1), (S.card.choose j:ℝ)*f j := by
  have h := sum_fiberwise_of_maps_to (s := smallSets S r) (t := range (r+1))
    (g := fun T : Finset ℕ => T.card)
    (fun T hT => mem_range.mpr (by have := (mem_smallSets.mp hT).2; omega)) (fun T => f T.card)
  rw [← h]
  apply sum_congr rfl
  intro j hj
  have H : (smallSets S r).filter (fun T => T.card=j) = S.powersetCard j := by
    ext T
    simp only [mem_filter,mem_smallSets,mem_powersetCard]
    have := mem_range.mp hj
    grind
  rw [H]
  calc
    _ = ∑ _T ∈ S.powersetCard j, f j := sum_congr rfl (fun T hT => congrArg f (mem_powersetCard.mp hT).2)
    _ = _ := by simp [card_powersetCard]

lemma smallSets_card_bound (S : Finset ℕ) (r z : ℕ) (hs : S.card≤z) (hz : 1≤z) :
    (smallSets S r).card ≤ (r+1)*z^r := by
  have h := slice_sum S r (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have he : ((smallSets S r).card:ℝ) ≤ (r+1:ℕ)*((z^r:ℕ):ℝ) := calc
    _ = _ := h
    _ ≤ ∑ _j ∈ range (r+1), ((z^r:ℕ):ℝ) := by
      apply sum_le_sum
      intro j hj
      exact_mod_cast (Nat.choose_le_pow S.card j).trans
        ((Nat.pow_le_pow_left hs j).trans (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hj; omega)))
    _ = _ := by simp
  exact_mod_cast he

def rowProduct (T : Finset ℕ) := ∏ p∈T, p

lemma rowProduct_dvd (T : Finset ℕ) (m : ℕ) (hpr : ∀ p∈T, Nat.Prime p) :
    rowProduct T∣m ↔ ∀ p∈T, p∣m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rowProduct]
  | @insert p T hp ih =>
    have hP := hpr p (mem_insert_self ..)
    have hT (q : ℕ) (hq : q∈T) := hpr q (mem_insert_of_mem hq)
    have hc : p.Coprime (rowProduct T) := hP.coprime_iff_not_dvd.mpr (by
      intro hd
      obtain ⟨q,hq,he⟩ := (hP.prime.dvd_finsetProd_iff id).mp hd
      exact hp (((Nat.prime_dvd_prime_iff_eq hP (hT q hq)).mp he) ▸ hq))
    rw [show rowProduct (insert p T)=p*rowProduct T by simp [rowProduct,hp]]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact (dvd_mul_right _ _).trans h
      · exact (ih hT).1 ((dvd_mul_left _ _).trans h) q hq
    · intro hh
      exact hc.mul_dvd_of_dvd_of_dvd (hh p (mem_insert_self ..))
        ((ih hT).2 (fun q hq => hh q (mem_insert_of_mem hq)))

lemma bonferroni_row (S : Finset ℕ) (r m : ℕ) (hpr : ∀ p∈S, Nat.Prime p) (hr : Odd r) :
    (∑ T ∈ smallSets S r, if rowProduct T∣m then (-1:ℝ)^T.card else 0) ≤
      if ∀ p∈S, ¬p∣m then (1:ℝ) else 0 := by
  classical
  let H := S.filter (fun p => p∣m)
  have hset : (smallSets S r).filter (fun T => rowProduct T∣m)=smallSets H r := by
    ext T
    simp only [mem_filter,mem_smallSets]
    constructor
    · rintro ⟨⟨hS,hc⟩,hd⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hS hp,(rowProduct_dvd T m
        (fun p hp => hpr p (hS hp))).1 hd p hp⟩,hc⟩
    · rintro ⟨hH,hc⟩
      have hS : T⊆S := hH.trans (filter_subset ..)
      exact ⟨⟨hS,hc⟩,(rowProduct_dvd T m (fun p hp => hpr p (hS hp))).2
        (fun p hp => (mem_filter.mp (hH hp)).2)⟩
  rw [← sum_filter,hset]
  by_cases hem : ∀ p∈S, ¬p∣m
  · have he : H=∅ := filter_eq_empty_iff.mpr hem
    rw [if_pos hem,he]
    have hz : smallSets ∅ r={∅} := by ext T; simp [mem_smallSets]; aesop
    simp [hz]
  · rw [if_neg hem,slice_sum]
    have hnon : H.Nonempty := by
      push Not at hem
      obtain ⟨p,hp,hd⟩ := hem
      exact ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hnon)
    rw [hn]
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := r)
    rw [hr.neg_one_pow] at h
    have he : (∑ j ∈ range (r+1), ((n+1).choose j:ℝ)*(-1:ℝ)^j)= -((n.choose r:ℕ):ℝ) := by
      simp only [neg_one_mul] at h
      calc
        _ = ∑ j ∈ range (r+1), (-1:ℝ)^j*((n+1).choose j:ℝ) := sum_congr rfl (fun j _ => mul_comm ..)
        _ = _ := by exact_mod_cast h
    rw [he]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
end A234429
