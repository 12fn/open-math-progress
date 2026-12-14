import Segments
open Finset
namespace ZeroSpacing.Word
variable {l u : List ℕ} {c L W A R i B : ℕ} {S : Finset ℕ}

def shortSmall (l : List ℕ) (W L : ℕ) : Prop :=
  ∀ u, segmentOf u l → (∀ x ∈ u, x ≤ W) → u.length < L

theorem shortSmall.inside (h : shortSmall l W L) (hu : segmentOf u l) :
    shortSmall u W L := fun v hv => h v (hv.trans hu)

theorem threshold (S : Finset ℕ) (i : ℕ) (ha : 0 < A) :
    ∃ j ≤ i+S.card, i ≤ j ∧ ∀ x ∈ S, x ≤ A^j ∨ A^(j+1) ≤ x := by
  induction cnt : S.card using Nat.strong_induction_on generalizing i S with
  | h cnt ih =>
    by_cases hh : ∃ r ∈ S, r < A^(i+1)
    · obtain ⟨r,hr,hr'⟩ := hh
      have hc := card_erase_of_mem hr
      have hp := card_pos.mpr (show S.Nonempty from ⟨r,hr⟩)
      obtain ⟨j,h1,h2,h3⟩ := ih (S.erase r).card (by omega) (S.erase r) (i+1) rfl
      refine ⟨j,by omega,by omega,?_⟩
      intro x hx
      by_cases he : x=r
      · subst x
        exact Or.inl (hr'.le.trans (Nat.pow_le_pow_right ha h2))
      · exact h3 x (mem_erase.mpr ⟨he,hx⟩)
    · exact ⟨i,by omega,le_rfl,fun x hx => .inr (le_of_not_gt fun ht => hh ⟨x,hx,ht⟩)⟩

theorem distance_size (hl : ∀ x ∈ l, x ≤ W) : distance l ≤ l.length * W := by
  induction l with
  | nil => simp [distance]
  | cons x l ih =>
    have hh := ih (fun y hy => hl y (by simp [hy]))
    have := hl x (by simp)
    simp only [distance,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega


theorem guarded_shift (h : Word c l) (hg : shortSmall l W L) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, x ≤ R) (hr : 0 < R) (hp : 0 < L)
    (ha : 40*(S.card+1)^2*L ≤ A) (hw : A^S.card ≤ W) :
    distance l ≤ A^(S.card+1)*R := by
  have ha0 : 0 < A := lt_of_lt_of_le (by positivity) ha
  obtain ⟨j,hj,_,hh⟩ := threshold S 0 ha0
  rw [zero_add] at hj
  let V := S.filter (fun x => A^(j+1) ≤ x)
  let m := L*A^j
  have hm : 0 < m := by unfold m;positivity
  have hv : V.card ≤ S.card := card_le_card (filter_subset _ _)
  have hu : 40*(V.card+1)^2*m ≤ A^(j+1) := by
    rw [pow_succ' A j,show 40*(V.card+1)^2*m = 40*(V.card+1)^2*L*A^j by unfold m;ring]
    apply Nat.mul_le_mul_right
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))).trans ha
  have hs' : ∀ t ∈ V, A^(j+1) ≤ t ∧ t ≤ R :=
    fun t ht => ⟨(mem_filter.mp ht).2,hs t (mem_filter.mp ht).1⟩
  have hoff : smallOffsets V m l := by
    intro u he hn
    have h2 (x : ℕ) (hx : x ∈ u) : x ≤ A^j := by
      have hh' := hl x (he.subset hx)
      exact (hh x hh').resolve_right fun hh => hn _ hx (mem_filter.mpr ⟨hh',hh⟩)
    have h3 := hg u he (fun x hx =>
      (h2 x hx).trans ((Nat.pow_le_pow_right ha0 hj).trans hw))
    exact (distance_size h2).trans_lt (Nat.mul_lt_mul_of_pos_right h3 (by positivity))
  have h4 : m ≤ A^(j+1) :=
    (Nat.le_mul_of_pos_left _ (show 0 < 40*(V.card+1)^2 by positivity)).trans hu
  apply (h.segment_separation hm hoff hs' h4
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _))).trans hu)).trans
  have h5 : 6+4*V.card^2 ≤ 40*(V.card+1)^2 := by nlinarith
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.pow_le_pow_right ha0 (Nat.succ_le_succ hj)))
  have h6 := Nat.le_mul_of_pos_left R hm
  have h7 := Nat.le_mul_of_pos_right m hr
  change _ ≤ A^(j+1)*R
  linarith only [Nat.mul_le_mul_right (m*R) h5,Nat.mul_le_mul_right R hu,h6,h7]

theorem divide_small (h : Word c l) (hg : shortSmall l W L) (hl : ∀ x ∈ l, x ∈ S)
    (hb : ∀ {d u}, Word d u → shortSmall u W L → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B := by
  induction len : l.length using Nat.strong_induction_on generalizing c l with
  | h len ih =>
    rw [← len]
    by_cases hm : R ∈ l
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      rw [List.length_append,List.length_cons] at len ⊢
      obtain ⟨hu,hv⟩ := h.split
      have hl1 := ih u.length (by omega) hu (hg.inside (segmentOf.left _ _)) (fun x hx => hl _ (by simp [hx])) rfl
      have hl2 := ih v.length (by omega) hv.next (hg.inside (segmentOf.right _ _ _)) (fun x hx => hl _ (by simp [hx])) rfl
      rw [List.count_append,List.count_cons_self,
        show u.count R + (v.count R+1)+1 = (u.count R+1)+(v.count R+1) by omega,Nat.add_mul]
      omega
    · rw [List.count_eq_zero_of_not_mem hm,zero_add,one_mul]
      exact hb h hg (fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hm hx,hl x hx⟩)



theorem guarded_count (h : Word c l) (hg : shortSmall l W L)
    (hl : ∀ x ∈ l, x ∈ S) (hs : ∀ x ∈ S, 1 < x) (hp : 0 < L)
    (ha : 40*(S.card+1)^2*L ≤ A) (hw : A^S.card ≤ W) :
    l.length+1 ≤ A^(S.card*(S.card+2)) := by
  have ha1 : 40 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (S.card+1)^2)).trans
    ((Nat.le_mul_of_pos_right _ hp).trans ha)
  have ha0 : 0 < A := by omega
  induction idx : S.card using Nat.strong_induction_on generalizing S l c with
  | h idx ih =>
    rw [← idx]
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem S he
      have hR := hs R hr
      have h1 : l.count R < A^(S.card+2) := by
        let C := A^(S.card+1)
        have h2 : distance l ≤ C*R := h.guarded_shift hg hl
          (fun r h => le_max' S r h) (by omega) hp ha hw
        have h3 := (count_distance l R).trans h2
        have h4 : l.count R ≤ 2*C := by
          apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < R-1)
          apply h3.trans
          rw [mul_comm 2,mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ' A (S.card+1)]
        exact h4.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < A) (by positivity))
      have h5 : (S.erase R).card+1=S.card := by
        rw [card_erase_of_mem hr]
        have := card_pos.mpr he; omega
      let k := (S.erase R).card
      have h6 : l.length+1 ≤ (l.count R+1)*A^(k*(k+2)) := by
        apply h.divide_small hg hl
        intro d u hu hv ht
        exact ih (S.erase R).card (by omega) hu hv ht (fun x hx => hs _ (mem_erase.mp hx).2)
          ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by omega) _))).trans ha)
          ((Nat.pow_le_pow_right ha0 (by omega)).trans hw) rfl
      apply h6.trans
      apply (Nat.mul_le_mul_right _ (show l.count R+1 ≤ A^(S.card+2) from h1)).trans
      rw [←pow_add]
      apply Nat.pow_le_pow_right ha0
      rw [show S.card=k+1 from h5.symm]
      nlinarith
    · cases l with
      | nil => exact Nat.one_le_pow _ _ ha0
      | cons x l => exact False.elim (he ⟨x,hl _ (by simp)⟩)

end ZeroSpacing.Word

