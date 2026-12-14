import TzTail
open Finset OMA.S_oeis_a268298
namespace A268298

lemma tz_leader {α : Type*} [DecidableEq α] {P K : ℕ} (V : Finset α) (hK : 0<K) (hv : V.card≤K) (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) (hne : S.Nonempty) (hinj : Set.InjOn z ↑S)
    (hpos : ∀ i ∈ S, 0 < z i ∧ z i ≤ P ∧ 0 < |w i|)
    (hmag : ∀ i ∈ S, 18*(z i)^2 ≤ P → |w i| = (mag P (z i) : ℤ))
    (hout : ∀ i ∈ S, (∀ j ∈ S, |w j|≤|w i|) → ∀ j, j∉V → 4*(P:ℤ)*|w j| < |w i|)
    (hsize : S.card ≤ P)
    (he : ∑ i ∈ S, w i = 0) :
    ∃ i ∈ S, ∃ j ∈ S, i∈V ∧ j∈V ∧ i ≠ j ∧ P < 18*(max (z i) (z j))^2 ∧
      |w j| ≤ |w i| ∧ |w i| ≤ 4*K*|w j| := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => |w i|) hne
  obtain ⟨hip,hiz,hwi⟩ := hpos i hi
  have hp : 0 < (P:ℤ) := by omega
  let T := (S.erase i).filter (fun j => 18*(max (z i) (z j))^2 ≤ P)
  have hsmall : 2*(∑ j ∈ T, |w j|) ≤ |w i| := by
    by_cases ht : 18*(z i)^2 ≤ P
    · have ht' (j : α) (hj : j ∈ T) : 18*(z j)^2 ≤ P :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans (mem_filter.mp hj).2
      have hs : T.image z ⊆ Finset.Ico 1 (z i) := by
        intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        obtain ⟨hji,hj'⟩ := mem_erase.mp (mem_filter.mp hj).1
        refine mem_Ico.mpr ⟨(hpos j hj').1,?_⟩
        by_contra! hn
        have h := mag_asc hip (hn.lt_of_ne (fun h => hji (hinj hi hj' h).symm)) (ht' j hj)
        have h' := hm j hj'
        rw [hmag i hi ht,hmag j hj' (ht' j hj)] at h'
        omega
      have h1 := sum_le_sum_of_subset_of_nonneg (f:=mag P) hs (fun _ _ _ => Nat.zero_le _)
      rw [sum_image (hinj.mono (show (T:Set α) ⊆ ↑S from fun _ h => mem_of_mem_erase (mem_filter.mp h).1))] at h1
      have h2 := mag_total_four hip ht
      rw [hmag i hi ht,sum_congr (s₂:=T) (g:=fun j => (mag P (z j):ℤ)) rfl
        (fun j hj => hmag j (mem_of_mem_erase (mem_filter.mp hj).1) (ht' j hj)),← Nat.cast_sum]
      omega
    have ht' : T=∅ := eq_empty_of_forall_notMem fun j hj => ht
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)).trans (mem_filter.mp hj).2)
    rw [ht',sum_empty];omega
  have hi' : i∈V := by
    by_contra h
    nlinarith [hout i hi hm i h]
  let A := S.erase i \ T
  let R := A.filter (fun j => j∈V)
  let W := A \ R
  have hr : R⊆A := filter_subset _ _
  have ht : T⊆S.erase i := filter_subset _ _
  have h1 : (∑ j ∈ W, |w j|)+(∑ j ∈ R, |w j|)=∑ j ∈ A, |w j| := sum_sdiff hr
  have h2 : (∑ j ∈ A, |w j|)+(∑ j ∈ T, |w j|)=∑ j ∈ S.erase i, |w j| := sum_sdiff ht
  have hW : 4*(∑ j ∈ W, |w j|) ≤ |w i| := by
    have h3 : W.card≤P := (Finset.card_le_card (show W ⊆ S from
      fun j hj => mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hj).1).1)).trans hsize
    have h4 : ∀ j ∈ W, 4*(P:ℤ)*|w j|≤|w i| := by
      intro j hj
      obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hj
      exact (hout i hi hm j fun hf => hb (mem_filter.mpr ⟨ha,hf⟩)).le
    have h5 := sum_le_sum h4
    rw [←mul_sum,sum_const,nsmul_eq_mul] at h5
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h5,mul_le_mul_of_nonneg_right (show (W.card:ℤ)≤P by exact_mod_cast h3) hwi.le]
  have ha := abs_sum_le_sum_abs w (S.erase i)
  have hh := sum_erase_add S w hi
  rw [he] at hh
  rw [eq_neg_of_add_eq_zero_left hh,abs_neg] at ha
  have hR : |w i|≤4*(∑ j ∈ R, |w j|) := by omega
  by_contra! hn
  have h3 : R.card ≤ K := (Finset.card_le_card (show R ⊆ V from fun j hj => (mem_filter.mp hj).2)).trans hv
  have h4 : ∀ j ∈ R, 4*(K:ℤ)*|w j|≤|w i|-1 := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    obtain ⟨hc,hd⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hne',hj'⟩ := mem_erase.mp hc
    have hx : P < 18*(max (z i) (z j))^2 := lt_of_not_ge fun h => hd (mem_filter.mpr ⟨hc,h⟩)
    have hh := hn i hi j hj' hi' hb hne'.symm hx (hm j hj')
    omega
  have h5 := sum_le_sum h4
  rw [←mul_sum,sum_const,nsmul_eq_mul] at h5
  have hk : (0:ℤ)<K := by exact_mod_cast hK
  linarith only [hk,h5,mul_le_mul_of_nonneg_left hR hk.le,
    mul_le_mul_of_nonneg_right (show (R.card:ℤ)≤K by exact_mod_cast h3) (show 0≤|w i|-1 by omega)]
