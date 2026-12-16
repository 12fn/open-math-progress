import Mathlib
namespace EvenAliquot

open Filter Finset

noncomputable def meanAt (f : ℕ → ℝ) (x : ℕ) : ℝ := (∑ i ∈ range x, f i) / x

def RegularWeight (f : ℕ → ℝ) : Prop :=
  ∀ T : ℕ, 0 < T → ∀ j ∈ range T, ∃ c : ℝ,
    Tendsto (meanAt (fun i => if i%T = j then f i else 0)) atTop (nhds c)

noncomputable def arriving (f b : ℕ → ℝ) (x : ℕ) :=
  meanAt (fun i => if ((i+1:ℕ):ℝ) * b i ≤ x then f i else 0) x

noncomputable def inverseMean (f b : ℕ → ℝ) := meanAt (fun i => f i / b i)

lemma constant_cutoff {f : ℕ → ℝ} {c d : ℝ} (hc : 1 ≤ c)
    (hf : Tendsto (meanAt f) atTop (nhds d)) :
    Tendsto (arriving f (fun _ => c)) atTop (nhds (d/c)) := by
  have hc' : 0 < c := by linarith
  have hcast : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd := hcast.atTop_div_const hc'
  have hs := hf.comp (tendsto_nat_floor_atTop.comp hd)
  have ht := hs.mul (tendsto_nat_floor_div_atTop.comp hd)
  rw [mul_one] at ht
  apply (ht.div_const c).congr'
  filter_upwards [(tendsto_nat_floor_atTop.comp hd).eventually (eventually_gt_atTop 0)]
    with x hx
  let y := ⌊(x:ℝ)/c⌋₊
  have hy : 0 < y := hx
  have hn : y ≤ x := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact (Nat.floor_le (by positivity : 0 ≤ (x:ℝ)/c)).trans
      (div_le_self (by positivity) hc)
  have hset : (range x).filter (fun i => ((i+1:ℕ):ℝ) * c ≤ x) = range y := by
    ext i
    have hi : i < y ↔ ((i+1:ℕ):ℝ) * c ≤ x := by
      change i+1 ≤ ⌊(x:ℝ)/c⌋₊ ↔ _
      rw [Nat.le_floor_iff (by positivity : 0 ≤ (x:ℝ)/c), le_div_iff₀ hc']
    rw [mem_filter, mem_range, mem_range, ← hi]
    exact and_iff_right_of_imp (fun h => h.trans_le hn)
  change meanAt f y * ((y : ℝ)/((x:ℝ)/c)) / c = _
  unfold arriving meanAt
  rw [← sum_filter, hset]
  have hx' : (0:ℝ) < x := by exact_mod_cast hy.trans_le hn
  have hy' : (0:ℝ) < y := by positivity
  field_simp

lemma periodic_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hb : ∀ i, 1 ≤ b i) {T : ℕ} (hT : 0 < T) (hp : Function.Periodic b T) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0) := by
  let g (j i : ℕ) := if i%T = j then f i else 0
  let H (j x : ℕ) := arriving (g j) (fun _ => b j) x - meanAt (g j) x / b j
  have hH (j : ℕ) (hj : j ∈ range T) : Tendsto (H j) atTop (nhds 0) := by
    obtain ⟨d, hd⟩ := hf T hT j hj
    simpa only [sub_self] using (constant_cutoff (hb j) hd).sub (hd.div_const (b j))
  have hh := tendsto_finsetSum (range T) hH
  rw [sum_const_zero] at hh
  apply hh.congr
  intro x
  simp only [H, arriving, inverseMean, meanAt, div_right_comm _ (x:ℝ) (b _)]
  rw [sum_sub_distrib]
  congr 1
  · rw [← sum_div, sum_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (i%T) (mem_range.mpr (Nat.mod_lt _ hT))]
    · simp [g, hp.map_mod_nat i]
    · intro j _ hj
      simp [g, Ne.symm hj]
  · rw [← sum_div]
    congr 1
    simp_rw [sum_div]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (i%T) (mem_range.mpr (Nat.mod_lt _ hT))]
    · simp [g, hp.map_mod_nat i]
    · intro j _ hj
      simp [g, Ne.symm hj]

lemma inv_cost {a b t : ℝ} (ha : 1 ≤ a) (hb : a ≤ b) (ht : t ≤ 1) :
    t/a - t/b ≤ b-a := by
  have ha' : 0 < a := by linarith
  have hb' := ha'.trans_le hb
  rw [div_sub_div _ _ ha'.ne' hb'.ne', div_le_iff₀ (mul_pos ha' hb')]
  have ht' : t ≤ a*b := ht.trans (one_le_mul_of_one_le_of_one_le ha (ha.trans hb))
  nlinarith [mul_le_mul_of_nonneg_left ht' (sub_nonneg.mpr hb)]

noncomputable def deviation (t a v x : ℝ) := (if v*a ≤ x then t else 0) - t/a

lemma deviation_upper {a b t v : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) :
    deviation t b v x ≤ deviation t a v x + (b-a) := by
  unfold deviation
  have hi := inv_cost ha hb ht'
  have hm := mul_le_mul_of_nonneg_left hb hv
  split <;> split <;> linarith

lemma deviation_lower {a b t v δ : ℝ} (x : ℝ) (ha : 1 ≤ a) (hb : a ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hv : 0 ≤ v) (hδ : 0 < δ) :
    deviation t (a+δ) v x - δ - (b-a)/δ ≤ deviation t b v x := by
  have hc : t/b ≤ t/a := div_le_div_of_nonneg_left ht (by linarith) hb
  have hi := inv_cost ha (show a ≤ a+δ by linarith) ht'
  have he := div_nonneg (sub_nonneg.mpr hb) hδ.le
  unfold deviation
  by_cases h : b ≤ a+δ
  · have hm := mul_le_mul_of_nonneg_left h hv
    split <;> split <;> linarith
  · have hl : 1 ≤ (b-a)/δ := (le_div_iff₀ hδ).mpr (by linarith)
    split <;> split <;> linarith

lemma arrival_bounds {a b f : ℕ → ℝ} (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, a i ≤ b i)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {δ : ℝ} (hδ : 0 < δ) {x : ℕ} (hx : 0 < x) :
    arriving f (fun i => a i + δ) x - inverseMean f (fun i => a i + δ) x - δ -
      meanAt (fun i => b i - a i) x / δ ≤ arriving f b x - inverseMean f b x ∧
    arriving f b x - inverseMean f b x ≤
      arriving f a x - inverseMean f a x + meanAt (fun i => b i - a i) x := by
  have hx' : (0:ℝ) < x := by positivity
  have hlo := sum_le_sum (s := range x) fun i _ =>
    deviation_lower (x:ℝ) (ha i) (hb i) (hf i).1 (hf i).2
      (by positivity : (0:ℝ) ≤ ((i+1:ℕ):ℝ)) hδ
  have hup := sum_le_sum (s := range x) fun i _ =>
    deviation_upper (x:ℝ) (ha i) (hb i) (hf i).1 (hf i).2
      (by positivity : (0:ℝ) ≤ ((i+1:ℕ):ℝ))
  unfold arriving inverseMean meanAt
  simp only [deviation, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← sum_div] at hlo hup
  constructor
  · rw [div_right_comm _ (x:ℝ) δ, ← sub_div, div_sub' hx'.ne', ← sub_div, ← sub_div,
      div_le_div_iff_of_pos_right hx']
    simpa only [sum_sub_distrib] using hlo
  · rw [← sub_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hx']
    simpa only [sum_sub_distrib] using hup

def ApproxSlope (b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (a : ℕ → ℝ) (T : ℕ), 0 < T ∧ Function.Periodic a T ∧
    (∀ i, 1 ≤ a i) ∧ (∀ i, a i ≤ b i) ∧
    ∀ᶠ x in atTop, meanAt (fun i => b i - a i) x < ε

theorem weight_transfer {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Tendsto (fun x => arriving f b x - inverseMean f b x) atTop (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨a,T,hT,hp,ha,hb',herr⟩ := hb (min δ (δ*δ)) (by positivity)
  have h1 := periodic_transfer hf ha hT hp
  have h2 := periodic_transfer (b := fun i => a i + δ) hf (fun i => by
    simpa only using (show 1 ≤ a i + δ by linarith [ha i])) hT
    (fun i => by dsimp; rw [hp i])
  filter_upwards [h1.eventually_lt_const hδ, h2.eventually_const_lt (neg_lt_zero.mpr hδ),
    herr, eventually_gt_atTop 0] with x hhi hlo he hx
  obtain ⟨hl, hu⟩ := arrival_bounds ha hb' hf' hδ hx
  obtain ⟨h3, h4⟩ := lt_min_iff.mp he
  have h5 := (div_lt_iff₀ hδ).mpr h4
  rw [Real.dist_eq, sub_zero, abs_lt]
  have hd : ε = 4*δ := by unfold δ; ring
  constructor <;> linarith

def Converges (g : ℕ → ℝ) : Prop := ∃ d, Tendsto g atTop (nhds d)

lemma converges_approx {g : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε →
    ∃ z : ℕ → ℝ, Converges z ∧ ∀ᶠ x in atTop, |g x - z x| < ε) : Converges g := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨z,⟨d,hd⟩,he'⟩ := h (ε/3) he
  obtain ⟨N,hN⟩ := eventually_atTop.1 he'
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hd.cauchySeq (ε/3) he
  refine ⟨N+M, fun m hm n hn => ?_⟩
  have h1 := hN m (by omega)
  have h2 := hN n (by omega)
  have h3 := hM m (by omega) n (by omega)
  rw [Real.dist_eq] at h3 ⊢
  rw [abs_lt] at h1 h2 h3 ⊢
  constructor <;> linarith

lemma periodic_weight {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    Converges (meanAt (fun i => f i * w i)) := by
  classical
  choose! c hc using hf T hT
  refine ⟨_, (tendsto_finsetSum (range T) (fun j hj => (hc j hj).mul_const (w j))).congr ?_⟩
  intro x
  simp only [meanAt, div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single_of_mem (i%T) (mem_range.mpr (Nat.mod_lt _ hT))]
  · simp [hp.map_mod_nat i]
  · intro j _ h
    simp [Ne.symm h]

lemma regular_mul {f w : ℕ → ℝ} (hf : RegularWeight f)
    {T : ℕ} (hT : 0 < T) (hp : Function.Periodic w T) :
    RegularWeight (fun i => f i * w i) := by
  intro M hM j _
  let v (i : ℕ) := if i%M = j then w i else 0
  have hv : Function.Periodic v (M*T) := by
    intro i
    have hper : w (i+M*T) = w i := by simpa using hp.nat_mul M i
    simp [v, Nat.add_mul_mod_self_left, hper]
  simpa only [v, mul_ite, mul_zero] using periodic_weight hf (Nat.mul_pos hM hT) hv

lemma inv_mean_limit {f b : ℕ → ℝ} (hf : RegularWeight f)
    (hf' : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hb : ApproxSlope b) :
    Converges (inverseMean f b) := by
  apply converges_approx
  intro ε hε
  obtain ⟨a,T,hT,hp,ha,hab,he⟩ := hb ε hε
  have hw : Function.Periodic (fun i => (a i)⁻¹) T := fun i => by simp [hp i]
  refine ⟨inverseMean f a, ?_, ?_⟩
  · simpa only [inverseMean, div_eq_mul_inv] using periodic_weight hf hT hw
  filter_upwards [he] with x hx
  rw [abs_sub_comm]
  unfold inverseMean meanAt
  rw [← sub_div, abs_div, Nat.abs_cast, ← sum_sub_distrib]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (by positivity)) hx
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  have hle := div_le_div_of_nonneg_left (hf' i).1 (by linarith [ha i] : 0 < a i) (hab i)
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact inv_cost (ha i) (hab i) (hf' i).2
