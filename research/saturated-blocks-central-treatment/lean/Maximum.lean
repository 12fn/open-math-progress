import Model
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! Attainment and comparison of the worst normalized contrast variances. -/

noncomputable section
namespace Centre
open Finset
variable {b k v : ℕ} {D S : Layout b k v} {ρ : ℕ → ℝ} {L : ℝ}

def units (v : ℕ) : Set (Fin v → ℝ) :=
  {m | ∑ t, m t = 0 ∧ ∑ t, (m t)^2 = 1}

lemma unitsNonempty (hv : 2 ≤ v) : (units v).Nonempty := by
  let u : Fin v := ⟨0,by omega⟩
  let w : Fin v := ⟨1,by omega⟩
  have ne : u ≠ w := by simp [u,w]
  let r := Real.sqrt (1/2)
  refine ⟨fun t => pivot u r t - pivot w r t, ?_,?_⟩
  · rw [sum_sub_distrib,pivotSum,pivotSum,sub_self]
  · have e (t : Fin v) : (pivot u r t - pivot w r t)^2 =
        pivot u (r^2) t + pivot w (r^2) t := by
      by_cases a : t = u
      · simp [pivot,a,ne]
      by_cases b : t = w <;> simp [pivot,a,b,Ne.symm ne]
    simp_rw [e]
    rw [sum_add_distrib,pivotSum,pivotSum,show r^2 = 1/2 from Real.sq_sqrt (by norm_num)]
    norm_num

lemma unitsCompact (v : ℕ) : IsCompact (units v) := by
  have closed : IsClosed (units v) := by
    have a : Continuous (fun m : Fin v → ℝ => ∑ t, m t) := by fun_prop
    have b : Continuous (fun m : Fin v → ℝ => ∑ t, (m t)^2) := by fun_prop
    exact (isClosed_eq a continuous_const).inter (isClosed_eq b continuous_const)
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := fun _ : Fin v => (-1:ℝ)) (b := fun _ => 1)) closed
  intro m hm
  have sq (t : Fin v) : (m t)^2 ≤ 1 :=
    (single_le_sum (f := fun j => (m j)^2) (fun j _ => sq_nonneg _) (mem_univ t)).trans hm.2.le
  constructor
  · intro i
    change -1 ≤ m i
    nlinarith only [sq i, sq_nonneg (m i + 1)]
  · intro i
    change m i ≤ 1
    nlinarith only [sq i, sq_nonneg (m i - 1)]

/-- The set of variances for unit treatment contrasts. In a connected saturated
layout every contrast has exactly one balanced estimator. -/
def variances (D : Layout b k v) (ρ : ℕ → ℝ) : Set ℝ :=
  {a | ∃ x : Weights b k, Balanced x ∧ contrast D x ∈ units v ∧ ∑ p, Q ρ (x p) = a}

def EValue (D : Layout b k v) (ρ : ℕ → ℝ) := sSup (variances D ρ)

lemma estimateMap (h : Saturated D) (hv : 0 < v) :
    ∃ f : (Fin v → ℝ) → Weights b k, Continuous f ∧
      ∀ m ∈ units v, Balanced (f m) ∧ contrast D (f m) = m := by
  let u : Fin v := ⟨0,hv⟩
  let e := LinearEquiv.ofBijective (augmented D u)
    ⟨augInjective h u, (augSquare h.1 D u).mp (augInjective h u)⟩
  have ce : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  refine ⟨fun m => (e.symm (0,m)).1, ?_, ?_⟩
  · exact (ce.comp (continuous_const.prodMk continuous_id)).fst
  intro m hm
  obtain ⟨x,hx,hc⟩ := sat_connected h hv m hm.1
  have he : e (x,0) = (0,m) := by
    change (blockTotals x, contrast D x + pivot u 0) = (0,m)
    exact Prod.ext (funext hx) (by funext t; simp [hc,pivot])
  have ee : e.symm (0,m) = (x,0) := by rw [← he,e.symm_apply_apply]
  dsimp only
  rw [ee]
  exact ⟨hx,hc⟩

lemma varianceMaximum (ρ : ℕ → ℝ) (h : Saturated D) (hv : 2 ≤ v) :
    IsGreatest (variances D ρ) (EValue D ρ) := by
  obtain ⟨f,hf,he⟩ := estimateMap h (by omega)
  let V := fun m => ∑ p, Q ρ (f m p)
  have cont : Continuous V := by unfold V Q; fun_prop
  obtain ⟨m,hm,maximal⟩ := (unitsCompact v).exists_isMaxOn (unitsNonempty hv) cont.continuousOn
  have great : IsGreatest (variances D ρ) (V m) := by
    refine ⟨⟨f m,(he m hm).1,by rwa [(he m hm).2],rfl⟩,?_⟩
    rintro a ⟨x,hx,hu,rfl⟩
    have eq : f (contrast D x) = x :=
      weights_unique h (by omega) (he _ hu).1 hx (he _ hu).2
    have win : V (contrast D x) ≤ V m := maximal hu
    unfold V at win
    rwa [eq] at win
  unfold EValue
  rw [great.csSup_eq]
  exact great

theorem jin_morgan_max (hb : 2 ≤ b) (hk : 2 ≤ k) (size : b*k+1 = b+v)
    (ord : ∀ a b : ℕ, a ≤ b → b < k → ρ b ≤ ρ a) (hp : BlockPSD ρ k)
    {c : Fin b → Fin k} {u : Fin v} (hs : Star S c u) (hc : ∀ p, Middle (c p)) :
    Connected S ∧ IsGreatest (variances S ρ) (EValue S ρ) ∧
      ∀ D : Layout b k v, Connected D →
        IsGreatest (variances D ρ) (EValue D ρ) ∧ EValue S ρ ≤ EValue D ρ := by
  have hv : 2 ≤ v := by
    have := Nat.mul_le_mul_left b hk
    omega
  have h := jin_morgan_contrasts hb hk size ord hp hs hc
  have sat := starSat hs size
  have top := varianceMaximum ρ sat hv
  refine ⟨h.1,top,?_⟩
  intro D hd
  have td := varianceMaximum ρ (connected_sat hd size (by omega) (by omega)) hv
  refine ⟨td,?_⟩
  have pos : 0 ≤ EValue D ρ := by
    obtain ⟨x,_,_,hx⟩ := td.1
    rw [← hx]; exact sum_nonneg (fun p _ => hp (x p))
  have bound : UnitBound D ρ (EValue D ρ) := by
    intro m hm hu
    obtain ⟨x,hx,e⟩ := hd m hm
    exact ⟨x,hx,e,td.2 ⟨x,hx,by rw [e]; exact ⟨hm,hu⟩,rfl⟩⟩
  obtain ⟨x,hx,hu,ex⟩ := top.1
  obtain ⟨y,hy,ey,vy⟩ := h.2 D hd _ pos bound _ hu.1 hu.2
  rw [weights_unique sat (by omega) hy hx ey,ex] at vy
  exact vy

#print axioms Centre.jin_morgan_max
end Centre
