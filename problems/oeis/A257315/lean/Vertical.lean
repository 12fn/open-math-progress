import Face
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}

noncomputable def vertical (i : ℕ) : ℝ :=
  max (min (height (incoming (i+1))) (height (face (joint i) (a i))) -
    height (incoming i)) 0

noncomputable def horizontal (i : ℕ) : ℝ :=
  max (height (incoming (i+1)) - height (face (joint i) (a i))) 0

lemma vertical_le (i : ℕ) : vertical i ≤ climb i := by
  unfold vertical climb
  exact max_le_max (sub_le_sub (min_le_left _ _) le_rfl) le_rfl

lemma climb_split (i : ℕ) : climb i ≤ horizontal i + vertical i := by
  unfold climb horizontal vertical
  apply max_le
  · rcases le_total (height (incoming (i+1))) (height (face (joint i) (a i))) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_of_le (le_max_right _ _) (le_max_left _ _)
    rw [min_eq_right h]
    exact (by linarith : height (incoming (i+1)) - height (incoming i) ≤
      height (incoming (i+1)) - height (face (joint i) (a i)) +
      (height (face (joint i) (a i)) - height (incoming i))).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  exact add_nonneg (le_max_right _ _) (le_max_right _ _)

lemma vertical_turn (hr : Regime l B) (hi : 3 ≤ i) (hv : 0 < vertical i)
    (hb : B^l < joint i) : Turn l (joint i) i := by
  apply turn_of_switch hr hi (hv.trans_le (vertical_le _)) _ hb
  have hh := sub_pos.mp ((lt_max_iff.mp hv).resolve_right (lt_irrefl _))
  by_contra hno
  have hs := joint_spec (by omega : 2 ≤ i)
  have hh' := height_mono (hs.2.1.one_lt.trans_le (face_lo _ _)) (le_of_not_gt hno)
  exact hh.not_ge ((min_le_right _ _).trans hh')

lemma horizontal_spec (hh : 0 < horizontal i) :
    horizontal i = height (incoming (i+1)) - height (face (joint i) (a i)) :=
  max_eq_left ((lt_max_iff.mp hh).resolve_right (lt_irrefl _)).le


lemma horizontal_total_aux (S : Finset ℕ) (hp : p.Prime) (hpY : p ≤ Y)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ joint i = p ∧ incoming (i+1) ≤ Y ∧ 0 < horizontal i) :
    ∑ i ∈ S, horizontal i ≤ height Y - height p := by
  classical
  induction S using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty]
      exact sub_nonneg.mpr (height_mono hp.one_lt hpY)
    let j := S.max' h
    have hj : j ∈ S := S.max'_mem h
    obtain ⟨hj3,hjp,hjY,hhor⟩ := hh j hj
    have hs' := joint_spec (by omega : 2 ≤ j)
    have hdp : p ∣ a j := hjp ▸ hs'.2.2.1
    have hsum := ih (S.erase j) (Finset.erase_ssubset hj)
      (face_lo p (a j)) (by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        have hij := lt_of_le_of_ne (show i ≤ j from S.le_max' i hm) hne
        obtain ⟨hi3,he,_,hg⟩ := hh i hm
        have hs := joint_spec (by omega : 2 ≤ i)
        refine ⟨hi3,he,?_,hg⟩
        rw [incoming_next,he]
        exact face_mono p (later_ge hs.1 hij hp (he ▸ hs.2.2.1) hdp))
    rw [← Finset.sum_erase_add _ _ hj,horizontal_spec hhor,hjp]
    have := height_mono (incoming_bounds (by omega : 3 ≤ j+1)).1 hjY
    linarith

lemma horizontal_total (hl : 2 ≤ l) (S : Finset ℕ) (hp : p.Prime)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ joint i = p ∧ a (i+1) ≤ p^l) :
    ∑ i ∈ S, horizontal i ≤ Real.log l := by
  let T := S.filter (fun i => 0 < horizontal i)
  have he : ∑ i ∈ T, horizontal i = ∑ i ∈ S, horizontal i :=
    Finset.sum_filter_of_ne (fun i _ h => lt_of_le_of_ne (le_max_right _ _) (Ne.symm h))
  have hsum := horizontal_total_aux T hp (Nat.le_self_pow (by omega : l ≠ 0) _) (by
    intro i hi
    obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi3,hp',hy⟩ := hh i hi
    exact ⟨hi3,hp',(incoming_bounds (by omega : 3 ≤ i+1)).2.1.trans hy,hg⟩)
  rw [he,height_power hp.one_lt (by omega)] at hsum
  linarith


lemma deep_fall (hi : 3 ≤ i) (he : 0 < e)
    (hpow : (a (i+1)^2)^e ≤ a i) : Real.log e ≤ fall i := by
  obtain ⟨h1,h2,h3⟩ := incoming_bounds hi
  obtain ⟨hg,hg',_⟩ := incoming_bounds (by omega : 3 ≤ i+1)
  have hle : (incoming (i+1)^e)^2 ≤ incoming i ^ 2 := by
    rw [← pow_mul,mul_comm e, pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hg' _) _).trans (hpow.trans h3)
  have hh := height_mono (one_lt_pow₀ hg he.ne')
    ((Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hle)
  rw [height_power hg he] at hh
  unfold fall
  exact le_max_of_le_left (by linarith)

lemma fall_loss_compare (hi : 3 ≤ i) :
    loss i ≤ fall i + 2 * Real.log 2 := by
  obtain ⟨hx,hx',hx''⟩ := incoming_bounds hi
  have hi' : 3 ≤ i+1 := by omega
  obtain ⟨hy,hy',_⟩ := incoming_bounds hi'
  have hb := height_mono hy (hy'.trans (adjusted_bounds hi').1)
  have ha := height_mono (adjusted_ge hi)
    ((adjusted_bounds hi).2.trans (Nat.pow_le_pow_left hx'' 2))
  rw [height_power (one_lt_pow₀ hx (by decide : 2 ≠ 0)) (by decide : 1 ≤ 2),
    height_power hx (by decide : 1 ≤ 2),Nat.cast_ofNat] at ha
  have hf : height (incoming i) - height (incoming (i+1)) ≤ fall i := le_max_left _ _
  have hpos := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  apply max_le
  · linarith
  linarith [fall_nonneg i]


lemma early_loss (hi : i < 3) : loss i = 0 := by
  have h34 : a 0 = 34 := rfl
  have h1 : a 1 = 34 := rfl
  have h2 : a 2 = 35 := rfl
  have h0' : adjusted 0 = 34 := (adjusted_eq (by rw [h34]; decide)).trans h34
  have h1' : adjusted 1 = 34 := (adjusted_eq (by rw [h1]; decide)).trans h1
  have h2' : adjusted 2 = 35 := (adjusted_eq (by rw [h2]; decide)).trans h2
  have hh : 1 < adjusted i ∧ adjusted i ≤ adjusted (i+1) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · rw [h0',show 0+1 = 1 by rfl,h1']; decide
    · rw [h1',show 1+1 = 2 by rfl,h2']; decide
    rw [h2']
    exact ⟨by decide,(a_odd_and_ge_35 (by decide : 2 ≤ 2+1)).2.trans
      (adjusted_bounds (by decide : 3 ≤ 2+1)).1⟩
  exact max_eq_right (sub_nonpos.mpr (height_mono hh.1 hh.2))

lemma large_loss_fall (hl : 2 ≤ l) (h : (orderCost l K : ℝ) * Real.log l ≤ loss i) :
    (orderCost l K : ℝ) * Real.log l ≤ 2 * fall i := by
  by_cases hi : 3 ≤ i
  · have h4 : 4 ≤ orderCost l K :=
      (by omega : 4 ≤ 2*l).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have hlog := Real.log_le_log (by norm_num) (by exact_mod_cast hl : (2:ℝ) ≤ l)
    have hb := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ orderCost l K by exact_mod_cast h4)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l))
    linarith [fall_loss_compare hi]
  rw [early_loss (by omega)] at h
  exact h.trans (by have := fall_nonneg i; linarith)


lemma lossValues_fall (hl : 2 ≤ l) :
    ((lossValues l K N).card : ℝ) * ((orderCost l K : ℝ) * Real.log l) ≤
      2 * ∑ i ∈ Finset.range (N+1), fall i := by
  classical
  let S := (Finset.range (N+1)).filter
    (fun k => 0 < a k ∧ (orderCost l K : ℝ) * Real.log l ≤ loss k)
  have hle : (lossValues l K N).card ≤ S.card := Finset.card_image_le
  have hpos := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  apply (mul_le_mul_of_nonneg_right (show ((lossValues l K N).card : ℝ) ≤ S.card by
    exact_mod_cast hle) (by positivity : 0 ≤ (orderCost l K : ℝ) * Real.log l)).trans
  rw [← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ Finset.range (N+1) from
    Finset.filter_subset _ _) (fun i _ _ => mul_nonneg (by norm_num) (fall_nonneg i)))
  exact Finset.sum_le_sum (fun k hk => large_loss_fall hl (Finset.mem_filter.mp hk).2.2)

lemma allowance_fall (hr : Regime l B) (P : Finset ℕ) (Y : ℕ → ℕ)
    (h : ∀ p ∈ P, B^(depth l K) < p ∧ Reaches N p (Y p) ∧ Y p ≤ p^l) :
    ∑ p ∈ P, allowance l K (dirty (depth l K) p (Y p)).card ≤
      ∑ i ∈ Finset.range (N+1), fall i := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  have hl := hr.1
  have hpos := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ l) : (1:ℝ) ≤ l)
  have hle : ∑ p ∈ P, ((dirty (depth l K) p (Y p)).card : ℝ) ≤
      (l:ℝ) * (lossValues l K N).card := by exact_mod_cast count_dirty hr P Y h
  unfold allowance
  rw [← Finset.mul_sum]
  apply le_trans _ (lossValues_fall (K := K) hl)
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((K:ℝ)+1) * Real.log l))
    (by norm_num : (0:ℝ) ≤ 2))
  unfold orderCost
  push_cast
  exact le_of_eq (by ring)

