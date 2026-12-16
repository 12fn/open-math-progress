import Split
namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

def limited (t : ℕ) := ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧
    constant (big j) ≤ (magnify t:ℝ)

lemma eventually_limited : ∀ᶠ t : ℕ in atTop, limited t := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ i ∈ range depth,
      (constant (order i)+constant (big i))))] with t h
  intro j hj
  have ha (k) : 0 < constant k := Real.exp_pos _
  have hh : constant (order j) + constant (big j) ≤ (magnify t:ℝ) :=
    le_trans (single_le_sum (f := fun i => constant (order i)+constant (big i))
      (fun i _ => add_nonneg (ha _).le (ha _).le) hj)
      (h.trans (by exact_mod_cast magnify_ge t))
  constructor <;> linarith [ha (order j),ha (big j)]

lemma avoid_one {t N : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t)
    (hN : magnify t^1600 ≤ N) (hc : limited t)
    (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) (j : ℕ) (hj : j ∈ range depth) :
    ∃ s : Finset ℕ, s.card * magnify t^400 ≤ 36*N ∧ ∀ n < N, n ∉ s →
      |∑ q ∈ piece t j v, coeffMean n q| ≤ 1/(320*penalty (t^400)) := by
  let p := piece t j v
  let a := p.filter (fun q => q ≤ mid t j)
  let b := p.filter (fun q => ¬ q ≤ mid t j)
  have ht0 : 0 < t := by omega
  have hr : 0 < magnify t := ht0.trans_le (magnify_ge _)
  have hn0 : 0 < N := (pow_pos hr _).trans_le hN
  have ha : a ⊆ Icc (level t j) (mid t j) := by
    intro q h
    exact mem_Icc.mpr ⟨(mem_Ioc.mp (mem_inter.mp (mem_filter.mp h).1).2).1.le,(mem_filter.mp h).2⟩
  have hb : b ⊆ Icc (mid t j) (level t (j+1)) := by
    intro q h
    exact mem_Icc.mpr ⟨le_of_not_ge (mem_filter.mp h).2,
      (mem_Ioc.mp (mem_inter.mp (mem_filter.mp h).1).2).2⟩
  obtain ⟨h1,h2,h3,h4⟩ := main_exponents (mem_range.mp hj) t
  obtain ⟨_,ho,hb'⟩ := ids (mem_range.mp hj)
  have hr1 : (1:ℝ) ≤ magnify t := by exact_mod_cast hr
  have ha1 := loud_bound ht hw hn0 (by unfold level;positivity)
    (Even.mul_right (by decide : Even (6:ℕ)) (2^(39-j))) hb' (hc j hj).2
    (h3.le.trans ((Nat.pow_le_pow_right hr (by decide)).trans hN))
    ((pow_le_pow_right₀ hr1 (by decide)).trans h1.ge) ha
    (fun q h => hn q (mem_inter.mp (mem_filter.mp h).1).1)
  have hb1 := loud_bound ht hw hn0 (by unfold mid;positivity) (order_even j) (ho.trans hb')
    (hc j hj).1 (h4.le.trans hN) h2.ge hb
    (fun q h => hn q (mem_inter.mp (mem_filter.mp h).1).1)
  refine ⟨loud t N a ∪ loud t N b,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul]
    omega
  intro n hn' h
  have hh (w) (hw : n ∉ loud t N w) :
      |∑ q ∈ w, coeffMean n q| ≤ 1/(640*penalty (t^400)) :=
    le_of_not_gt fun h => hw (mem_filter.mpr ⟨mem_range.mpr hn',h.le⟩)
  have he : (∑ q ∈ a, coeffMean n q) + ∑ q ∈ b, coeffMean n q =
      ∑ q ∈ piece t j v, coeffMean n q := sum_filter_add_sum_filter_not .. 
  rw [←he]
  apply (abs_add_le ..).trans
  apply (add_le_add (hh a fun hw => h (mem_union_left _ hw))
    (hh b fun hw => h (mem_union_right _ hw))).trans
  exact le_of_eq (by ring)


lemma avoid_all {t N : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t)
    (hN : magnify t^1600 ≤ N) (hc : limited t)
    (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) (hv : v ⊆ Ioc (t^400) (magnify t^400)) :
    ∃ s : Finset ℕ, s.card * magnify t^400 ≤ 1440*N ∧ ∀ n < N, n ∉ s →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400)) := by
  choose! s hs hh using avoid_one ht hw hN hc v hn
  refine ⟨(range depth).biUnion s,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum hs).trans
    rw [sum_const,card_range,smul_eq_mul,←mul_assoc,show depth*36=1440 by decide]
  intro n hn' h
  have hx (j : ℕ) (hj : j ∈ range depth) :
      |∑ q ∈ piece t j v, coeffMean n q| ≤ 1/(320*penalty (t^400)) :=
    hh j hj n hn' fun h' => h (mem_biUnion.mpr ⟨j,hj,h'⟩)
  exact (partition_abs (by omega) hv hx).trans_eq (by ring)

def stable (t : ℕ) := ∀ N : ℕ, magnify t^1600 ≤ N → N ≤ magnify t^2020 →
    ∃ s : Finset ℕ, s.card * magnify t^400 ≤ 1440*N ∧
      ∀ n < N, n ∉ s → 1/(4*penalty (t^400)) ≤ ∑ q ∈ Icc 1 (magnify t^400), coeffMean n q

theorem stable_of {t : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t) (hc : limited t)
    (ha : ∀ n < magnify t^2020, ∀ v ⊆ Icc (t^400) (magnify t^400), (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400))) :
    stable t := by
  classical
  intro N hN hN'
  have ht0 : 0 < t := by omega
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hp := penalty_pos hb
  obtain ⟨u,hu,hu',hu''⟩ := uniform_major hb
  let S := Icc 1 (magnify t^400)
  have hs : u ⊆ S := hu'.trans (Icc_subset_Icc le_rfl (support_lt ht0))
  let v := (S \ u).filter fun q => ¬thin q
  let w := (S \ u).filter thin
  have hsu : S \ u ⊆ Ioc (t^400) (magnify t^400) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun he => h2 (hu (mem_Icc.mpr ⟨(mem_Icc.mp h1).1,he⟩)),
      (mem_Icc.mp h1).2⟩
  obtain ⟨s,hsc,hsv⟩ := avoid_all ht hw hN hc v (fun _ h => (mem_filter.mp h).2)
    ((filter_subset ..).trans hsu)
  refine ⟨s,hsc,?_⟩
  intro n hn hs'
  have hw' := ha n (hn.trans_le hN') w ((filter_subset ..).trans (hsu.trans Ioc_subset_Icc_self))
    (fun _ h => (mem_filter.mp h).2)
  have he : ∑ q ∈ S, coeffMean n q = (∑ q ∈ u, coeffMean n q) +
      ((∑ q ∈ w, coeffMean n q) + ∑ q ∈ v, coeffMean n q) := by
    rw [add_comm]
    exact ((congrArg (· + ∑ q ∈ u, coeffMean n q)
      (sum_filter_add_sum_filter_not (S \ u) thin (coeffMean n))).trans (sum_sdiff hs)).symm
  rw [he]
  exact combine hp le_rfl (hu'' n) hw' (hsv n hn hs')

theorem stable_large : ∀ᶠ T : ℕ in atTop, stable (T^100) := by
  have ht : Tendsto (fun T : ℕ => T^100) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [thin_uniform, ht.eventually eventually_limited,
      ht.eventually small_penalty,ht.eventually (eventually_ge_atTop 640)] with T ha hc hw ht'
  exact stable_of ht' hw hc ha

end
end A270706.Fourier
