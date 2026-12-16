import Scaled
open Finset OMA.S_oeis_a268298
namespace A268298

lemma separated_sum {α : Type*} (S : Finset α) (w : α → ℤ) {R : ℕ} (hr : S.card ≤ R)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      2*(R:ℤ)*|w x| < |w y| ∨ 2*(R:ℤ)*|w y| < |w x|) {i : α} (hi : i ∈ S) :
    |w i| ≤ 2*|∑ j ∈ S, w j| := by
  classical
  obtain ⟨m,hm,hmax⟩ := exists_max_image S (fun j => |w j|) ⟨i,hi⟩
  have hr0 : (0:ℤ) < R := by
    exact_mod_cast (card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)).trans_le hr
  have h1 : 2*(R:ℤ)*(∑ j ∈ S.erase m, |w j|) ≤ R*|w m| := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ S.erase m, |w m| := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        rcases hs j hj' m hm hne with h|h
        · exact h.le
        have h' := hmax j hj'
        nlinarith [abs_nonneg (w m)]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_card (erase_subset m S)).trans hr) (abs_nonneg _)
  have h2 : 2*(∑ j ∈ S.erase m, |w j|) ≤ |w m| := by
    apply (mul_le_mul_iff_right₀ hr0).mp
    linarith only [h1]
  have h3 := abs_sum_le_sum_abs w (S.erase m)
  have h4 := abs_sub (∑ j ∈ S, w j) (∑ j ∈ S.erase m, w j)
  rw [sum_erase_eq_sub hm,sub_sub_cancel] at h4
  rw [sum_erase_eq_sub hm] at h3
  have := hmax i hi
  omega

def scaledRegion (t b D R : ℕ) :=
  R.divisorsAntidiagonal.filter (fun z => b < min (t*(z.2*D)) (z.1*D))

lemma scaled_sum {t b D R : ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hd : rateLimit (t*R) R < D) {z : ℕ × ℕ} (hz : z ∈ scaledRegion t b D R) :
    |scaledG t D z| ≤ 2*|∑ y ∈ scaledRegion t b D R, scaledG t D y| := by
  have hsub : scaledRegion t b D R ⊆ R.divisorsAntidiagonal := filter_subset _ _
  exact separated_sum _ _ ((card_le_card hsub).trans (card_anti_le R))
    (fun _ hx _ hy hne => scaled_separate h3 ht ht3 (hsub hx) (hsub hy) hne hd) hz

def commonScale (t M b D : ℕ) : Prop :=
  ∀ x y : ℕ, x*y=M → b < min (t*y) x → D ∣ x ∧ D ∣ y

lemma above_scaled {t b D R : ℕ} (hd : 0 < D) (hc : commonScale t (R*D^2) b D) :
    (∑ z ∈ (R*D^2).divisorsAntidiagonal, above t b z.1 z.2) =
    ∑ z ∈ scaledRegion t b D R, scaledG t D z := by
  have h : (∑ z ∈ (R*D^2).divisorsAntidiagonal, above t b z.1 z.2) =
      ∑ z ∈ (R*D^2).divisorsAntidiagonal.filter (fun z => b < min (t*z.2) z.1), G (t*z.2) z.1 := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    unfold above;split_ifs <;> omega
  rw [h]
  symm
  refine sum_bij (fun z _ => (z.1*D,z.2*D)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨he,hr⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
      dsimp;rw [mul_mul_mul_comm,he,sq],by positivity⟩,hb⟩
  · intro z _ y _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨he,hr⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    dsimp only at he hb
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hc x y he hb
    rw [mul_comm D] at hu hv
    subst x y
    rw [mul_mul_mul_comm,← sq] at he
    have hu' := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < D^2) he
    exact ⟨(u,v),mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨hu',left_ne_zero_of_mul hr⟩,hb⟩,rfl⟩
#print axioms above_scaled
