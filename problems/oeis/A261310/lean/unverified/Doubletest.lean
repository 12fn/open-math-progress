import Pairs

open Finset
namespace ZeroSpacing.Word
variable {m i s A R t c d B : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem peel (hm : 0 < m) (h0 : m ≤ A^(4^i)) (ha : 40*(s+1)^2 ≤ A)
    (hi : i+S.card ≤ s) (hs : ∀ r ∈ S, 1 < r) :
    ∃ M : ℕ, 0 < M ∧ M ≤ A^(4^s) ∧ m ∣ M ∧
      ∃ V : Finset ℕ, V ⊆ S ∧ (∀ r ∈ S, r ∣ M ∨ r ∈ V) ∧ ∀ r ∈ V, A*M^2 ≤ r := by
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ha
  induction len : S.card using Nat.strong_induction_on generalizing S m i with
  | h len ih =>
    by_cases he : ∃ r ∈ S, r < A*m^2
    · obtain ⟨r,hr,hl⟩ := he
      have he := card_erase_of_mem hr
      have hv := card_pos.mpr ⟨r,hr⟩
      have ht := hs r hr
      have h1 : m*r ≤ A^(4^(i+1)) := by
        calc
          _ ≤ m*(A*m^2) := Nat.mul_le_mul_left _ hl.le
          _ = A*m^3 := by ring
          _ ≤ A*(A^(4^i))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 _)
          _ = A^(1+4^i*3) := by rw [← pow_mul,pow_add,pow_one]
          _ ≤ _ := Nat.pow_le_pow_right hp (by rw [pow_succ]; have := Nat.one_le_pow i 4 (by omega); omega)
      obtain ⟨M,h2,h3,h4,V,h5,h6,h7⟩ := ih (S.erase r).card (by omega) (S := S.erase r)
        (Nat.mul_pos hm (by omega)) h1 (by omega) (fun t ht => hs t (mem_erase.mp ht).2) rfl
      refine ⟨M,h2,h3,(dvd_mul_right m r).trans h4,V,h5.trans (erase_subset _ _),?_,h7⟩
      intro t ht
      by_cases hrt : t = r
      · subst t; exact .inl ((dvd_mul_left r m).trans h4)
      · exact h6 t (mem_erase.mpr ⟨hrt,ht⟩)
    · refine ⟨m,hm,h0.trans (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right (by decide : 0 < 4)
        (by omega))),dvd_refl _,S,Subset.rfl,fun _ hr => .inr hr,?_⟩
      exact fun r hr => le_of_not_gt (fun h => he ⟨r,hr,h⟩)


theorem bounded_shift (h : Word c l) (hp : 0 < R)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ R) (hl : ∀ r ∈ l, r ∈ S)
    (ha : 40*(S.card+1)^2 ≤ A) : distance l ≤ A^(4^S.card+1)*R := by
  have ha1 : 40 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (S.card+1)^2)).trans ha
  have ha0 : 0 < A := by omega
  obtain ⟨m,hm,h0,_,V,hv,h1,h2⟩ := peel (i := 0) (m := 1) (S := S) (by decide)
    (by simp; omega) ha (by omega) (fun r hr => (hs r hr).1)
  have hn : 40*(V.card+1)^2 ≤ A := le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_card hv) _) _)) ha
  have hu : m ≤ A*m^2 := by
    have := Nat.le_mul_of_pos_left (m^2) ha0
    nlinarith
  have hx := h.separated_bound hm (fun r hr => h1 _ (hl r hr))
    (fun r hr => ⟨h2 _ hr,(hs r (hv hr)).2⟩) hu
    (Nat.mul_le_mul_right _ (by nlinarith only [hn,Nat.zero_le V.card]))
  apply hx.trans
  rw [pow_succ A,mul_comm _ A]
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.mul_le_mul_left A h0))
  have hle : 6+4*V.card^2 ≤ A := by nlinarith only [hn,Nat.zero_le V.card]
  have h3 := Nat.le_mul_of_pos_right m hp
  have h4 := Nat.le_mul_of_pos_left R hm
  nlinarith only [Nat.mul_le_mul_right (m*R) hle,h3,h4]

theorem count_distance (l : List ℕ) (r : ℕ) : l.count r*(r-1) ≤ distance l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x=r
    · subst x; rw [List.count_cons_self, Nat.add_mul, one_mul,distance_cons]; omega
    · rw [List.count_cons_of_ne hx,distance_cons]; omega

theorem divide_at (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B := by
  induction len : l.length using Nat.strong_induction_on generalizing c l with
  | h len ih =>
    rw [← len]
    by_cases hm : R ∈ l
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      rw [List.length_append,List.length_cons] at len ⊢
      obtain ⟨hu,hv⟩ := h.split
      have hl1 := ih u.length (by omega) hu (fun x hx => hl _ (by simp [hx])) rfl
      have hl2 := ih v.length (by omega) hv.next (fun x hx => hl _ (by simp [hx])) rfl
      rw [List.count_append,List.count_cons_self,
        show u.count R + (v.count R+1)+1 = (u.count R+1)+(v.count R+1) by omega,Nat.add_mul]
      omega
    · rw [List.count_eq_zero_of_not_mem hm,zero_add,one_mul]
      exact hb h (fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hm hx,hl x hx⟩)



theorem double_exp (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, 1 < x) (ha : 40*(S.card+1)^2 ≤ A) :
    l.length+1 ≤ A^(4^(S.card+1)) := by
  have hp : 40 ≤ A := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) ha
  have ha0 : 0 < A := by omega
  induction idx : S.card using Nat.strong_induction_on generalizing S l c with
  | h idx ih =>
    rw [← idx]
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem S he
      have hR := hs R hr
      have h1 : l.count R < A^(4^S.card+2) := by
        let C := A^(4^S.card+1)
        have h2 : distance l ≤ C*R := h.bounded_shift (by omega)
          (fun r h => ⟨hs _ h,le_max' S r h⟩) hl ha
        have h3 := (count_distance l R).trans h2
        have h4 : l.count R ≤ 2*C := by
          apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < R-1)
          apply h3.trans
          rw [mul_comm 2, mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ A (4^S.card+1), mul_comm]
        exact h4.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < A) (by positivity))
      have h5 : (S.erase R).card+1=S.card := by
        rw [card_erase_of_mem hr]
        have := card_pos.mpr he; omega
      have h6 : l.length+1 ≤ (l.count R+1)*A^(4^S.card) := by
        apply h.divide_at hl
        intro d u hw hu
        rw [← h5]
        apply ih (S.erase R).card (by omega) hw hu
          (fun x hx => hs _ (mem_erase.mp hx).2) _ rfl
        rw [h5]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans ha
      apply h6.trans
      calc
        _ ≤ A^(4^S.card+2)*A^(4^S.card) := Nat.mul_le_mul_right _ h1
        _ = A^(4^S.card+2+4^S.card) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right ha0 (by
          rw [pow_succ 4]; have := Nat.one_le_pow S.card 4 (by omega); omega)
    · cases l with
      | nil => exact Nat.one_le_pow _ _ ha0
      | cons x l => exact False.elim (he ⟨x,hl _ (by simp)⟩)

end ZeroSpacing.Word

namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem double_count : K b n+1 ≤ (40*((sizes b n).card+1)^2)^(4^((sizes b n).card+1)) := by
  obtain ⟨l,hw,he,hi⟩ := h.word h.lt le_rfl
  rw [← he]
  apply hw.double_exp _ _ le_rfl
  · intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hi r hr
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩)
  · intro r hr
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hr
    exact (mem_events.mp h1).2

theorem size_upper (hc : ¬(X n).Prime) :
    X b ≤ 1728*(2^(sizes b n).card*(K b n+1))^2 := by
  have hp : 0 < X b := by unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have hsq := Nat.sqrt_le (11*X b+10)
    have := h.pos
    rw [sq]; unfold B X at *; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← sq]
  apply (Nat.pow_le_pow_left (h.size_bound hc) 2).trans
  rw [mul_pow]
  exact le_trans (Nat.mul_le_mul_left _ hs) (by ring_nf; exact le_rfl)

end ZeroSpacing.Cycle

#print axioms ZeroSpacing.Cycle.double_count
