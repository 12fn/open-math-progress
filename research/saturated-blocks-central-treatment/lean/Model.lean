import General
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Real.Sqrt

/-! Relate the trivial-kernel definition of a saturated design to estimation of arbitrary contrasts. -/

noncomputable section
namespace Centre
open Finset
variable {b k v : ℕ} {D S : Layout b k v} {ρ : ℕ → ℝ} {L : ℝ}

def Connected (D : Layout b k v) :=
  ∀ m : Fin v → ℝ, ∑ t, m t = 0 → ∃ x : Weights b k, Balanced x ∧ contrast D x = m

def blockTotals (x : Weights b k) (p : Fin b) := ∑ i, x p i

lemma totalContrast (D : Layout b k v) (x : Weights b k) :
    ∑ t, contrast D x t = ∑ p, blockTotals x p := by
  simpa only [mul_one, blockTotals] using dualContrast D x (fun _ => 1)

lemma contrast_add (D : Layout b k v) (x y : Weights b k) :
    contrast D (x+y) = contrast D x + contrast D y := by
  funext t
  simp only [contrast,mass,Pi.add_apply,ite_add_zero,sum_add_distrib]

lemma contrast_scale (D : Layout b k v) (x : Weights b k) (r : ℝ) :
    contrast D (r • x) = r • contrast D x := by
  funext t
  simp only [contrast,mass,Pi.smul_apply,smul_eq_mul,mul_sum,mul_ite,mul_zero]

def pivot (u : Fin v) (a : ℝ) (t : Fin v) := if t = u then a else 0

lemma pivotSum (u : Fin v) (a : ℝ) : ∑ t, pivot u a t = a := by simp [pivot]

/-- Appending one variable at a pivot label absorbs the single linear relation
between the two families of totals. -/
def augmented (D : Layout b k v) (u : Fin v) :
    (Weights b k × ℝ) →ₗ[ℝ] ((Fin b → ℝ) × (Fin v → ℝ)) where
  toFun z := (blockTotals z.1, contrast D z.1 + pivot u z.2)
  map_add' x y := by
    apply Prod.ext
    · funext p; simp [blockTotals,sum_add_distrib]
    · simp only [Prod.fst_add,Prod.snd_add,contrast_add]
      funext t
      simp only [Pi.add_apply,pivot]
      split <;> ring
  map_smul' r x := by
    apply Prod.ext
    · funext p; simp [blockTotals,mul_sum]
    · simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,contrast_scale]
      funext t; simp [pivot,mul_add]

lemma augSquare (size : b*k+1 = b+v) (D : Layout b k v) (u : Fin v) :
    Function.Injective (augmented D u) ↔ Function.Surjective (augmented D u) := by
  apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  simp [Weights,Module.finrank_prod,Module.finrank_pi_fintype,size]

lemma augOnto (h : Connected D) (i : Fin k) (u : Fin v) :
    Function.Surjective (augmented D u) := by
  rintro ⟨s,m⟩
  let x : Weights b k := fun p j => if j = i then s p else 0
  have hx (p) : blockTotals x p = s p := by simp [blockTotals,x]
  let a := (∑ t, m t) - ∑ p, s p
  have zero : ∑ t, (m - contrast D x - pivot u a) t = 0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,totalContrast,hx,pivotSum,a,sub_self]
  obtain ⟨y,hy,he⟩ := h _ zero
  refine ⟨(x+y,a),?_⟩
  change (blockTotals (x+y), contrast D (x+y) + pivot u a) = (s,m)
  apply Prod.ext
  · funext p
    change ∑ j, (x p j + y p j) = s p
    rw [sum_add_distrib,hy p,add_zero]
    exact hx p
  · change contrast D (x+y) + pivot u a = m
    rw [contrast_add,he]
    funext t; simp only [Pi.add_apply,Pi.sub_apply]; ring

lemma connected_sat (h : Connected D) (size : b*k+1 = b+v) (hk : 0 < k) (hv : 0 < v) :
    Saturated D := by
  let u : Fin v := ⟨0,hv⟩
  have inj := (augSquare size D u).mpr (augOnto h ⟨0,hk⟩ u)
  refine ⟨size,?_⟩
  intro x hx hz p i
  have e : augmented D u (x,0) = augmented D u 0 := by
    rw [map_zero]
    apply Prod.ext
    · exact funext hx
    · change contrast D x + pivot u 0 = 0
      funext t; simp [pivot,hz]
  exact congrArg (fun z : Weights b k × ℝ => z.1 p i) (inj e)

lemma augInjective (h : Saturated D) (u : Fin v) : Function.Injective (augmented D u) := by
  rw [← LinearMap.ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,r⟩ e
  change (blockTotals x, contrast D x + pivot u r) = (0,0) at e
  obtain ⟨s,t⟩ := Prod.mk.inj e
  have hr : r = 0 := by
    have a := congrArg (fun w : Fin v → ℝ => ∑ t, w t) t
    simpa only [Pi.add_apply, sum_add_distrib, totalContrast, s, Pi.zero_apply,
      pivotSum,sum_const_zero,zero_add] using a
  have hx := h.2 x (fun p => congrFun s p) (by
    intro j; simpa [pivot,hr] using congrFun t j)
  exact Prod.ext (funext fun p => funext (hx p)) hr

lemma sat_connected (h : Saturated D) (hv : 0 < v) : Connected D := by
  intro m hm
  let u : Fin v := ⟨0,hv⟩
  obtain ⟨⟨x,r⟩,e⟩ := (augSquare h.1 D u).mp (augInjective h u) (0,m)
  change (blockTotals x, contrast D x + pivot u r) = (0,m) at e
  obtain ⟨s,t⟩ := Prod.mk.inj e
  have hr : r = 0 := by
    have a := congrArg (fun w : Fin v → ℝ => ∑ t, w t) t
    simpa only [Pi.add_apply,sum_add_distrib,totalContrast,s,Pi.zero_apply,hm,
      pivotSum,sum_const_zero,zero_add] using a
  refine ⟨x,fun p => congrFun s p,?_⟩
  funext j; simpa [pivot,hr] using congrFun t j

lemma weights_unique (h : Saturated D) (hv : 0 < v) {x y : Weights b k}
    (hx : Balanced x) (hy : Balanced y) (e : contrast D x = contrast D y) : x = y := by
  let u : Fin v := ⟨0,hv⟩
  have a : augmented D u (x,0) = augmented D u (y,0) := by
    change (blockTotals x, contrast D x + pivot u 0) =
      (blockTotals y, contrast D y + pivot u 0)
    rw [e]
    exact Prod.ext (funext fun p => (hx p).trans (hy p).symm) rfl
  exact congrArg Prod.fst (augInjective h u a)

/-- Every unit treatment contrast has a linear unbiased estimator of variance
at most L, in units of the common variance factor. -/
def UnitBound (D : Layout b k v) (ρ : ℕ → ℝ) (L : ℝ) :=
  ∀ m : Fin v → ℝ, ∑ t, m t = 0 → ∑ t, (m t)^2 = 1 →
    ∃ x : Weights b k, Balanced x ∧ contrast D x = m ∧ ∑ p, Q ρ (x p) ≤ L

lemma unit_of_bound (h : Saturated D) (hv : 0 < v) (u : Bound D ρ L) :
    UnitBound D ρ L := by
  intro m hm hm'
  obtain ⟨x,hx,e⟩ := sat_connected h hv m hm
  exact ⟨x,hx,e,by simpa only [e,hm',mul_one] using u x hx⟩

lemma bound_of_unit (h : Saturated D) (hv : 0 < v) (u : UnitBound D ρ L) :
    Bound D ρ L := by
  intro x hx
  let m := contrast D x
  have hm : ∑ t, m t = 0 := by
    rw [totalContrast]
    exact sum_eq_zero (fun p _ => hx p)
  by_cases zero : ∀ t, m t = 0
  · have hx0 : x = 0 := funext fun p => funext (h.2 x hx zero p)
    simp [hx0,Q,contrast,mass]
  push Not at zero
  obtain ⟨t,ht⟩ := zero
  let n := ∑ t, (m t)^2
  have hn : 0 < n := sum_pos' (fun i _ => sq_nonneg _) ⟨t,mem_univ _,sq_pos_of_ne_zero ht⟩
  let r := (Real.sqrt n)⁻¹
  have hr : r^2 = n⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hn.le]
  have zm : ∑ i, (r • m) i = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hm,mul_zero]
  have un : ∑ i, ((r • m) i)^2 = 1 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,hr]
    exact inv_mul_cancel₀ hn.ne'
  obtain ⟨y,hy,ey,vy⟩ := u _ zm un
  have hx' : Balanced (r • x) := by
    intro p; simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hx p,mul_zero]
  have sy := weights_unique h hv hy hx' (ey.trans (contrast_scale D x r).symm)
  rw [sy] at vy
  change ∑ p, Q ρ (fun i => r * x p i) ≤ L at vy
  simp only [scaleQ,← mul_sum,hr] at vy
  rw [inv_mul_le_iff₀ hn] at vy
  rw [mul_comm L]
  exact vy

lemma finite_order (hk : 0 < k) (ord : ∀ a b : ℕ, a ≤ b → b < k → ρ b ≤ ρ a) :
    ∃ f : ℕ → ℝ, Antitone f ∧ ∀ z : Fin k → ℝ, Q f z = Q ρ z := by
  refine ⟨fun i => ρ (min i (k-1)),fun a b hab => ord _ _ (min_le_min_right _ hab) (by omega),?_⟩
  intro z
  unfold Q K
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  dsimp only
  rw [min_eq_left (show Nat.dist i.val j.val ≤ k-1 by unfold Nat.dist; omega)]

/-- Estimability and unit-contrast version of the full conjecture.
Only entries at lags below k must be ordered. -/
theorem jin_morgan_contrasts (hb : 2 ≤ b) (hk : 2 ≤ k) (size : b*k+1 = b+v)
    (ord : ∀ a b : ℕ, a ≤ b → b < k → ρ b ≤ ρ a) (hp : BlockPSD ρ k)
    {c : Fin b → Fin k} {u : Fin v} (hs : Star S c u) (hc : ∀ p, Middle (c p)) :
    Connected S ∧ ∀ D : Layout b k v, Connected D →
      ∀ L : ℝ, 0 ≤ L → UnitBound D ρ L → UnitBound S ρ L := by
  have hv : 0 < v := by
    have := Nat.mul_le_mul_left b hk
    omega
  obtain ⟨f,hf,eq⟩ := finite_order (k := k) (by omega) ord
  have pos : BlockPSD f k := fun z => (eq z).symm ▸ hp z
  have opt := jin_morgan hb size hf pos hs hc
  refine ⟨sat_connected opt.1 hv,?_⟩
  intro D hd L hL h
  have sat := connected_sat hd size (by omega) hv
  have h' : Bound D f L := by
    intro x hx; simp_rw [eq]; exact bound_of_unit sat hv h x hx
  apply unit_of_bound opt.1 hv
  intro x hx
  have win := opt.2 D sat L hL h' x hx
  simpa only [eq] using win

#print axioms Centre.jin_morgan_contrasts
end Centre
