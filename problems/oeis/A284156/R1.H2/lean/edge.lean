import Base
namespace EvenAliquot
open Filter Finset OMA.S_oeis_a284156 OMA.R_oeis_a284156_R1

lemma regular_close {f g h : ℕ → ℝ} (hf : RegularWeight f)
    (hh : Tendsto (meanAt h) atTop (nhds 0)) (he : ∀ i, |g i - f i| ≤ h i) :
    RegularWeight g := by
  intro T hT j hj
  obtain ⟨c,hc⟩ := hf T hT j hj
  have hz : Tendsto (fun x => meanAt (fun i => if i%T = j then g i else 0) x -
      meanAt (fun i => if i%T = j then f i else 0) x) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hh.eventually_lt_const hε] with x hx
    rw [Real.dist_eq, sub_zero]
    unfold meanAt at hx ⊢
    rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity)) hx
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    split
    · exact he i
    · rw [sub_self, abs_zero]
      exact (abs_nonneg _).trans (he i)
  exact ⟨c, by simpa only [sub_add_cancel, zero_add] using hz.add hc⟩

noncomputable def mask (T j y : ℕ) : ℝ :=
  if 0 < y ∧ Even y ∧ (y-1)%T = j then 1 else 0

noncomputable def edgeWeight (k T j i : ℕ) := mark k i * mask T j (s (i+1))

lemma edge_regular {k T j : ℕ} (hreg : RegularWeight (mark k))
    (hT : 0 < T) (hj : j < T) : RegularWeight (edgeWeight k T j) := by
  let w (i : ℕ) : ℝ := if T ∣ j+1+(i+1) then 1 else 0
  have hw : Function.Periodic w T := by
    intro i
    simp only [w, show j+1+(i+T+1) = j+1+(i+1)+T by omega,
      ← Nat.dvd_add_iff_left (dvd_refl T)]
  apply regular_close (regular_mul hreg hT hw) (mod_sparse (2*T) (by omega))
  intro i
  by_cases hc : i+1 ∈ chains k (i+1)
  case neg =>
    simp only [edgeWeight, mark, if_neg hc, zero_mul, sub_zero, abs_zero, badMod]
    split <;> norm_num
  have he := (chains_sub _ _ hc).2.1
  have hp : 0 < s (i+1) := by have := even_bound he; omega
  unfold badMod
  split
  next hh =>
    have hsig : 2*T ∣ s (i+1) + (i+1) := by
      unfold sig at hh
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hh
      exact hh
    have he' : Even (s (i+1)) := by
      have h2 := (dvd_mul_right 2 T).trans hsig
      rw [even_iff_two_dvd] at he ⊢
      exact (Nat.dvd_add_iff_left he).mpr h2
    have hz := Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left T 2).trans hsig)
    have hiff : (s (i+1)-1)%T = j ↔ T ∣ j+1+(i+1) := by
      rw [← Nat.modEq_zero_iff_dvd]
      constructor
      · intro h
        have hh : Nat.ModEq T (s (i+1)-1) j := by
          rw [Nat.ModEq, h, Nat.mod_eq_of_lt hj]
        have hh' := (hh.add_right 1).add_right (i+1)
        rw [Nat.sub_add_cancel hp] at hh'
        exact hh'.symm.trans hz
      · intro h
        have hh := Nat.ModEq.add_right_cancel (Nat.ModEq.refl (i+1)) (hz.trans h.symm)
        rw [← Nat.sub_add_cancel hp] at hh
        have h' := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hh
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hj] at h'
    simp only [edgeWeight, mask, hp, he', true_and, hiff, w, sub_self, abs_zero, le_refl]
  next =>
    simp only [edgeWeight, mark, if_pos hc, one_mul, mask, w]
    split <;> split <;> norm_num

lemma sum_by_mark (k x : ℕ) (g : ℕ → ℝ) (hg : g 0 = 0) :
    ∑ y ∈ chains k x, g y = ∑ i ∈ range x, mark k i * g (i+1) := by
  have he : chains k x = (range (x+1)).filter (fun y => y ∈ chains k y) := by
    ext y
    rw [mem_filter, mem_range, Nat.lt_succ_iff]
    constructor
    · intro h
      have hy := (chains_sub _ _ h).1
      exact ⟨hy, (chains_cutoff _ _ _ _ hy le_rfl).mp h⟩
    · rintro ⟨hy,h⟩
      exact (chains_cutoff _ _ _ _ hy le_rfl).mpr h
  rw [he, sum_filter, sum_range_succ']
  simp only [hg, ite_self, add_zero, mark, ite_mul, one_mul, zero_mul]

noncomputable def rowMean (T j x : ℕ) (g : ℕ → ℝ) : ℝ :=
  (∑ m ∈ chains 0 x, g m * mask T j m) / x

lemma edge_identity (k T j x : ℕ) :
    rowMean T j x (incoming k x ·) =
      2 * arriving (edgeWeight k T j) aliSlope (2*x) := by
  have he : ∑ m ∈ chains 0 x, (incoming k x m : ℝ) * mask T j m =
      ∑ y ∈ (chains k (2*x)).filter (fun y => s y ∈ chains 0 x), mask T j (s y) := by
    rw [← sum_fiberwise_eq_sum_filter]
    apply sum_congr rfl
    intro m _
    rw [← nsmul_eq_mul, incoming, ← sum_const]
    apply sum_congr rfl
    intro y hy
    rw [(mem_filter.mp hy).2]
  unfold rowMean arriving meanAt
  rw [he, sum_filter, sum_by_mark k (2*x) _ (by simp [s, mask]), Nat.cast_mul,
    Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases hi : i+1 ∈ chains k (i+1)
  · have hev := (chains_sub _ _ hi).2.1
    have hmul : ((i+1:ℕ):ℝ) * aliSlope i = ((2*s (i+1):ℕ):ℝ) := by
      rw [aliSlope, if_pos hev, Nat.cast_mul, Nat.cast_ofNat]
      have hp : ((i+1:ℕ):ℝ) ≠ 0 := by positivity
      field_simp
    simp only [edgeWeight, mark, if_pos hi, one_mul, hmul, Nat.cast_mul, Nat.cast_ofNat,
      mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), Nat.cast_le, mem_chains_zero]
    by_cases h : Even (s (i+1))
    · simp [h]
    · simp [h,mask]
  · simp [edgeWeight, mark, hi]

lemma edge_limit {k T j : ℕ} (hreg : RegularWeight (mark k)) (hT : 0 < T) (hj : j < T) :
    Converges (fun x => rowMean T j x (incoming k x ·)) := by
  have hw := edge_regular hreg hT hj
  have hb (i : ℕ) : 0 ≤ edgeWeight k T j i ∧ edgeWeight k T j i ≤ 1 := by
    unfold edgeWeight mark mask
    split <;> split <;> norm_num
  obtain ⟨d,hd⟩ := inv_mean_limit hw hb ali_approx
  have ht := (aliquot_transfer hw hb).add hd
  simp only [sub_add_cancel, zero_add] at ht
  refine ⟨2*d, ((ht.comp twice_top).const_mul (2:ℝ)).congr ?_⟩
  intro x
  exact (edge_identity k T j x).symm

def excess (k x m : ℕ) : ℕ := incoming k x m - 1

def ExcessLimits (k : ℕ) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ j < T,
    Converges (fun x => rowMean T j x (excess k x ·))

lemma row_identity (k T j x : ℕ) :
    meanAt (fun i => if i%T = j then mark (k+1) i else 0) x =
      rowMean T j x (incoming k x ·) - rowMean T j x (excess k x ·) := by
  have hc : ∑ y ∈ chains (k+1) x, mask T j y =
      ∑ i ∈ range x, if i%T = j then mark (k+1) i else 0 := by
    rw [sum_by_mark _ _ _ (by simp [mask])]
    apply sum_congr rfl
    intro i _
    by_cases hi : i+1 ∈ chains (k+1) (i+1)
    · have he := (chains_sub _ _ hi).2.1
      simp [mask,mark,hi,he]
    · simp [mark,hi]
  unfold meanAt rowMean
  rw [← hc, chains_by_count, sum_filter, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro m _
  simp only [excess]
  rw [← sub_mul]
  by_cases h : 0 < incoming k x m
  · rw [if_pos h, Nat.cast_sub (show 1 ≤ incoming k x m from h), Nat.cast_one, sub_sub_cancel, one_mul]
  · simp [Nat.eq_zero_of_not_pos h]

lemma regular_next {k : ℕ} (h : RegularWeight (mark k)) (he : ExcessLimits k) :
    RegularWeight (mark (k+1)) := by
  intro T hT j hj
  obtain ⟨a,ha⟩ := edge_limit h hT (mem_range.mp hj)
  obtain ⟨b,hb⟩ := he T hT j (mem_range.mp hj)
  exact ⟨a-b, (ha.sub hb).congr fun x => (row_identity k T j x).symm⟩

lemma regular_count {k : ℕ} (h : RegularWeight (mark k)) :
    Converges (fun x => ((chains k x).card : ℝ) / x) := by
  obtain ⟨a,ha⟩ := h 1 Nat.one_pos 0 (by simp)
  simp only [Nat.mod_one, if_true] at ha
  have hz (k x : ℕ) : 0 ∈ chains k x := by
    induction k generalizing x with
    | zero => simp [mem_chains_zero]
    | succ k ih =>
      exact mem_chains_succ.mpr ⟨Nat.zero_le _, by simp, 0, ih _, by simp [s]⟩
  have hh := ha.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  rw [add_zero] at hh
  refine ⟨a, hh.congr ?_⟩
  intro x
  have he := sum_by_mark k x (fun y => if y = 0 then (0:ℝ) else 1) (by simp)
  simp only [Nat.succ_ne_zero, if_false, mul_one] at he
  have hsize : (∑ y ∈ chains k x, if y = 0 then (0:ℝ) else 1) + 1 =
      ((chains k x).card:ℝ) := by
    have h1 : ∑ y ∈ chains k x, (if y = 0 then (1:ℝ) else 0) = 1 := by simp [hz]
    calc
      _ = (∑ y ∈ chains k x, if y = 0 then (0:ℝ) else 1) +
            (∑ y ∈ chains k x, if y = 0 then (1:ℝ) else 0) := by rw [h1]
      _ = ∑ _ ∈ chains k x, (1:ℝ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        split <;> simp
      _ = _ := by simp
  rw [meanAt, ← add_div, ← he, hsize]

theorem density_of_excess (he : ∀ k < 4, ExcessLimits k) : H2 := by
  have h (k : ℕ) (hk : k ≤ 4) : RegularWeight (mark k) := by
    induction k with
    | zero => exact regular_mark_zero
    | succ k ih => exact regular_next (ih (by omega)) (he k hk)
  obtain ⟨a,ha⟩ := regular_count (h 3 (by decide))
  obtain ⟨b,hb⟩ := regular_count (h 4 le_rfl)
  apply density_iff_finite.mpr
  refine ⟨a-b, (ha.sub hb).congr ?_⟩
  intro x
  rw [layer_count, sub_div]
#print axioms density_of_excess
