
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
  simpa only [Converges, v, mul_ite, mul_zero] using periodic_weight hf (Nat.mul_pos hM hT) hv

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
