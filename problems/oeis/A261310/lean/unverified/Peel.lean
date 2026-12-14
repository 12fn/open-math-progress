import PairSum

open Finset
namespace ZeroSpacing.Word
variable {m i s A R t c d B : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem linear_peel (hm : 0 < m) (h0 : A*m ≤ A^(2^i)) (ha : 40*(s+1)^2 ≤ A)
    (hi : i+S.card ≤ s) (hs : ∀ r ∈ S, 1 < r) :
    ∃ M : ℕ, 0 < M ∧ A*M ≤ A^(2^s) ∧ m ∣ M ∧
      ∃ V : Finset ℕ, V ⊆ S ∧ (∀ r ∈ S, r ∣ M ∨ r ∈ V) ∧ ∀ r ∈ V, A*M ≤ r := by
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ha
  induction len : S.card using Nat.strong_induction_on generalizing S m i with
  | h len ih =>
    by_cases he : ∃ r ∈ S, r < A*m
    · obtain ⟨r,hr,hl⟩ := he
      have he := card_erase_of_mem hr
      have hv := card_pos.mpr ⟨r,hr⟩
      have ht := hs r hr
      have h1 : A*(m*r) ≤ A^(2^(i+1)) := by
        calc
          _ = (A*m)*r := (Nat.mul_assoc _ _ _).symm
          _ ≤ (A^(2^i))*(A^(2^i)) := Nat.mul_le_mul h0 (hl.le.trans h0)
          _ = A^(2^(i+1)) := by rw [pow_succ 2, pow_mul, sq]
      obtain ⟨M,h2,h3,h4,V,h5,h6,h7⟩ := ih (S.erase r).card (by omega) (S := S.erase r)
        (Nat.mul_pos hm (by omega)) h1 (by omega) (fun t ht => hs t (mem_erase.mp ht).2) rfl
      refine ⟨M,h2,h3,(dvd_mul_right m r).trans h4,V,h5.trans (erase_subset _ _),?_,h7⟩
      intro t ht
      by_cases hrt : t = r
      · subst t; exact .inl ((dvd_mul_left r m).trans h4)
      · exact h6 t (mem_erase.mpr ⟨hrt,ht⟩)
    · refine ⟨m,hm,h0.trans (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega))),dvd_refl _,S,Subset.rfl,fun _ hr => .inr hr,?_⟩
      exact fun r hr => le_of_not_gt (fun h => he ⟨r,hr,h⟩)



theorem small_shift (h : Word c l) (hp : 0 < R) (hr : R ∈ S)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ R) (hl : ∀ r ∈ l, r ∈ S)
    (ha : 40*(S.card+1)^2 ≤ A) : distance l ≤ A^(2^(S.card-1))*R := by
  have ha1 : 40 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (S.card+1)^2)).trans ha
  have ha0 : 0 < A := by omega
  obtain ⟨m,hm,h0,_,V,hv,h1,h2⟩ := linear_peel (i := 0) (m := 1) (S := S.erase R)
    (s:=S.card-1) (A:=A) (by decide) (by simp)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans ha)
    (by rw [card_erase_of_mem hr]; omega) (fun r hr => (hs r (mem_erase.mp hr).2).1)
  apply le_trans _ (Nat.mul_le_mul_right R h0)
  have hu : m ≤ A*m := Nat.le_mul_of_pos_left m ha0
  by_cases hR : R < A*m
  · have hm' : ∀ x ∈ l, x ∣ m*R := by
      intro x hx
      by_cases hxr : x = R
      · subst x; exact dvd_mul_left _ _
      rcases h1 x (mem_erase.mpr ⟨hxr,hl x hx⟩) with hh|hh
      · exact dvd_mul_of_dvd_left hh _
      · have := h2 x hh
        have := (hs x (hl x hx)).2
        omega
    exact (h.under hm' (Nat.mul_pos hm hp)).le.trans (Nat.mul_le_mul_right _ hu)
  let U := insert R V
  have hv' : U ⊆ S := insert_subset hr (hv.trans (erase_subset _ _))
  have hn : 40*(U.card+1)^2 ≤ A := le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_card hv') _) _)) ha
  have h1' (x : ℕ) (hx : x ∈ l) : x ∣ m ∨ x ∈ U := by
    by_cases he : x=R
    · subst x; exact Or.inr (mem_insert_self _ _)
    exact (h1 x (mem_erase.mpr ⟨he,hl x hx⟩)).imp_right (fun hv => mem_insert_of_mem hv)
  have h2' (x : ℕ) (hx : x ∈ U) : A*m ≤ x ∧ x ≤ R := by
    refine ⟨?_,(hs x (hv' hx)).2⟩
    rcases mem_insert.mp hx with h|h
    · omega
    · exact h2 _ h
  have hx := h.linear_separation hm h1' h2' hu
    (Nat.mul_le_mul_right _ (by nlinarith only [hn,Nat.zero_le U.card]))
  apply hx.trans
  have hle : 6+4*U.card^2 ≤ A := by nlinarith only [hn,Nat.zero_le U.card]
  have h3 := Nat.le_mul_of_pos_right m hp
  have h4 := Nat.le_mul_of_pos_left R hm
  nlinarith only [Nat.mul_le_mul_right (m*R) hle,h3,h4]

theorem size_sharp (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, 1 < x) (ha : 40*(S.card+1)^2 ≤ A) :
    l.length+1 ≤ A^(2^S.card+S.card) := by
  have hp : 40 ≤ A := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) ha
  have ha0 : 0 < A := by omega
  induction idx : S.card using Nat.strong_induction_on generalizing S l c with
  | h idx ih =>
    rw [← idx]
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem S he
      have hR := hs R hr
      have h1 : l.count R < A^(2^(S.card-1)+1) := by
        let C := A^(2^(S.card-1))
        have h2 : distance l ≤ C*R := h.small_shift (by omega) hr
          (fun r h => ⟨hs _ h,le_max' S r h⟩) hl ha
        have h3 := (count_distance l R).trans h2
        have h4 : l.count R ≤ 2*C := by
          apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < R-1)
          apply h3.trans
          rw [mul_comm 2, mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ A (2^(S.card-1)), mul_comm]
        exact h4.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < A) (by positivity))
      have h5 : (S.erase R).card+1=S.card := by
        rw [card_erase_of_mem hr]
        have := card_pos.mpr he; omega
      have h6 : l.length+1 ≤ (l.count R+1)*A^(2^(S.card-1)+(S.card-1)) := by
        apply h.divide_at hl
        intro d u hw hu
        rw [← card_erase_of_mem hr]
        apply ih (S.erase R).card (by omega) hw hu
          (fun x hx => hs _ (mem_erase.mp hx).2) _ rfl
        rw [h5]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans ha
      apply h6.trans
      calc
        _ ≤ A^(2^(S.card-1)+1)*A^(2^(S.card-1)+(S.card-1)) := Nat.mul_le_mul_right _ h1
        _ = A^(2^(S.card-1)+1+(2^(S.card-1)+(S.card-1))) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right ha0 (by
          have : 0 < S.card := card_pos.mpr he
          have heq : 2^S.card = 2^(S.card-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel this]
          omega)
    · cases l with
      | nil => exact Nat.one_le_pow _ _ ha0
      | cons x l => exact False.elim (he ⟨x,hl _ (by simp)⟩)

end ZeroSpacing.Word

namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem count_sharp : K b n+1 ≤ (40*((sizes b n).card+1)^2)^(2^(sizes b n).card+(sizes b n).card) := by
  obtain ⟨l,hw,he,hi⟩ := h.word h.lt le_rfl
  rw [← he]
  apply hw.size_sharp _ _ le_rfl
  · intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hi r hr
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩)
  · intro r hr
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hr
    exact (mem_events.mp h1).2

end ZeroSpacing.Cycle

