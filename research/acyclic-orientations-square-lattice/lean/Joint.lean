import Limit
namespace Grid
noncomputable section
open Filter Topology Real

theorem cost_nonpos (m n) : cost m n ≤ 0 := by
  cases m <;> cases n <;> simp only [cost] <;> try exact le_rfl
  rename_i m n
  apply neg_nonpos.mpr
  exact log_nonneg (by exact_mod_cast (show 1 ≤ a0 m n 0 0 from positive m n))

theorem cover (i j m n : ℕ) :
    cost m n ≤ (↑(m/i) : ℝ) * (↑(n/j) * cost i j) := by
  have one (a b z : ℕ) : cost a b ≤ (↑(b/z) : ℝ) * cost a z := by
    have u := (sub a).apply_mul_add_le (b/z) z (b%z)
    rw [Nat.mul_comm, Nat.div_add_mod] at u
    exact le_trans u (add_le_of_nonpos_right (cost_nonpos a (b%z)))
  rw [transpose m n]
  apply le_trans (one n m i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [transpose n i]
  exact one i n j

theorem floor_ratio (i : ℕ) (hi : 0 < i) :
    Tendsto (fun m : ℕ => ((m/i : ℕ) : ℝ) / m) atTop (𝓝 (1/(i:ℝ))) := by
  have z : Tendsto (fun m : ℕ => ((m%i : ℕ) : ℝ) / m) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ((tendsto_const_nhds (x:=(i:ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
    · exact Eventually.of_forall fun m => by positivity
    · exact Eventually.of_forall fun m =>
        div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt m hi).le) (by positivity)
  have t := ((tendsto_const_nhds (x:=(1:ℝ))).sub z).div_const (i:ℝ)
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have decomp : (i:ℝ)*((m/i:ℕ):ℝ) + ((m%i:ℕ):ℝ) = m := by
    exact_mod_cast Nat.div_add_mod m i
  field_simp
  linarith

theorem infimum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    bulk ≤ cost m n / n / m := by
  have neg := neg_nonpos.mpr (log_nonneg (by norm_num : (1:ℝ) ≤ 79))
  have b (i : ℕ) := below (mul_nonpos_of_nonpos_of_nonneg neg
    (show (0:ℝ) ≤ i by positivity)) (lower i)
  have c : ∀ i : ℕ, -log 79 * i ≤ line i := fun i =>
    ge_of_tendsto (stripLimit i) (Eventually.of_forall (b i))
  have t : BddBelow (Set.range fun k : ℕ => line k / k) := by
    refine ⟨-log 79, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact below neg c k
  apply le_trans (subline.lim_le_div t hm.ne')
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sub m).lim_le_div _ hn.ne'
  refine ⟨-log 79 * m, ?_⟩
  rintro _ ⟨k,rfl⟩
  exact b m k

variable {ι : Type*} {l : Filter ι} {f g : ι → ℕ}

theorem cost_joint (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun a => cost (f a) (g a) / g a / f a) l (𝓝 bulk) := by
  apply tendsto_order.2
  constructor
  · intro r hr
    filter_upwards [hf.eventually (eventually_gt_atTop 0),
      hg.eventually (eventually_gt_atTop 0)] with a ha hb
    exact hr.trans_le (infimum ha hb)
  intro r hr
  obtain ⟨i,ei,hi⟩ := ((bulkLimit.eventually (gt_mem_nhds hr)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨j,ej,hj⟩ := ((((stripLimit i).div_const (i:ℝ)).eventually
    (gt_mem_nhds ei)).and (eventually_gt_atTop 0)).exists
  have t := ((floor_ratio i hi).comp hf).mul
    (((floor_ratio j hj).comp hg).mul_const (cost i j))
  rw [show 1/(i:ℝ) * (1/(j:ℝ) * cost i j) = cost i j / j / i by ring] at t
  filter_upwards [t.eventually (gt_mem_nhds ej)] with a ha
  apply lt_of_le_of_lt _ ha
  simp only [Function.comp_apply]
  rw [show (↑(f a / i) : ℝ) / f a * (↑(g a / j) / g a * cost i j) =
    ↑(f a/i) * (↑(g a/j) * cost i j) / g a / f a by ring]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (cover i j _ _) (by positivity)) (by positivity)

theorem joint (hf : Tendsto f l atTop) (hg : Tendsto g l atTop) :
    Tendsto (fun a => rate (f a) (g a) 0 0) l (𝓝 alpha0) := by
  have t := cost_joint ((tendsto_add_atTop_nat 1).comp hf)
    ((tendsto_add_atTop_nat 1).comp hg)
  apply (Real.continuous_exp.continuousAt.tendsto.comp t.neg :
    Tendsto _ _ (𝓝 alpha0)).congr'
  apply Eventually.of_forall
  intro x
  simp only [Function.comp_apply, cost, rate,
    Real.rpow_def_of_pos (by exact_mod_cast positive (f x) (g x) :
      (0:ℝ) < a0 (f x) (g x) 0 0), Nat.cast_mul]
  congr 1
  ring

#print axioms Grid.joint
end
end Grid
