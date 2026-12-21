import Formula
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

noncomputable section
namespace Cel
open Matrix
variable {J : Type} [Fintype J] [DecidableEq J]

def wrap (x : J → ℝ) : J → Circle1 := fun j => (x j : Circle1)
def liftZ (x : J → ℤ) : J → ℝ := fun j => (x j : ℝ)

omit [Fintype J] [DecidableEq J] in
lemma wrap_surj : Function.Surjective (wrap (J:=J)) := by
  intro z
  have h (j : J) : ∃ a : ℝ, (a : Circle1) = z j := QuotientAddGroup.mk_surjective (z j)
  choose a ha using h
  exact ⟨a,funext ha⟩

omit [Fintype J] [DecidableEq J] in
lemma wrap_zero (x : J → ℝ) : wrap x = 0 ↔ ∃ z, liftZ z = x := by
  simp only [funext_iff,wrap,Pi.zero_apply,AddCircle.coe_eq_zero_iff,zsmul_eq_mul,mul_one,liftZ]
  exact Classical.skolem

omit [Fintype J] [DecidableEq J] in
lemma wrap_eq (x y : J → ℝ) : wrap x = wrap y ↔ ∃ z, liftZ z = x-y := by
  rw [← wrap_zero,← sub_eq_zero]
  have h : wrap (x-y) = wrap x - wrap y := by ext; simp [wrap]
  rw [h]

def actZ (p : J → ℤ) (z : J → Circle1) := ∑ j, p j • z j
def Phase (M : Matrix J J ℤ) := {z : J → Circle1 // ∀ i, actZ (M i) z = 0}

def realMap (M : Matrix J J ℤ) := toLin' (M.map (Int.cast : ℤ → ℝ))

lemma wrap_act (M : Matrix J J ℤ) (x : J → ℝ) (i : J) :
    actZ (M i) (wrap x) = wrap (realMap M x) i := by
  let π : ℝ →+ Circle1 := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change (∑ j, M i j • π (x j)) = π (∑ j, (M i j : ℝ) * x j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [← map_zsmul, zsmul_eq_mul])

lemma lift_act (M : Matrix J J ℤ) (x : J → ℤ) :
    realMap M (liftZ x) = liftZ (toLin' M x) := by
  funext i
  change (∑ j, (M i j:ℝ) * (x j:ℝ)) = ((∑ j, M i j * x j : ℤ):ℝ)
  push_cast
  rfl

lemma phase_injective (M : Matrix J J ℤ) [Finite (Phase M)] :
    Function.Injective (realMap M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  by_contra ne
  obtain ⟨j,h⟩ : ∃ j, v j ≠ 0 := by
    by_contra! p
    exact ne (funext p)
  have sur : Function.Surjective (fun p : Phase M => p.val j) := by
    intro z
    obtain ⟨t,ht⟩ : ∃ t : ℝ, (t : Circle1) = z := QuotientAddGroup.mk_surjective z
    refine ⟨⟨wrap ((t/v j) • v),fun i => ?_⟩,?_⟩
    · rw [wrap_act,map_smul,hv,smul_zero]
      simp [wrap]
    · simpa [wrap,smul_eq_mul,h] using ht
  have := Finite.of_surjective _ sur
  let n := Nat.card Circle1 + 1
  have e := rootsEquiv (show 0 < n by exact Nat.succ_pos _)
  have l := Nat.card_le_card_of_injective (fun i => (e i).val)
    (Subtype.val_injective.comp e.injective)
  rw [Nat.card_fin] at l
  exact Nat.not_succ_le_self _ l

omit [Fintype J] [DecidableEq J] in
lemma liftZ_inj : Function.Injective (liftZ (J:=J)) := by
  intro a b h
  exact funext fun i => Int.cast_injective (congrFun h i : (a i:ℝ) = b i)

-- Cardinality via the cokernel on the integer lattice.
theorem phase_index (M : Matrix J J ℤ) [Finite (Phase M)] :
    Nat.card (Phase M) = M.det.natAbs := by
  let f := realMap M
  let L := toLin' M
  have inj : Function.Injective f := phase_injective M
  have injZ : Function.Injective L := by
    intro a b h
    exact liftZ_inj (inj (by rw [show f = _ from (rfl : f = realMap M),lift_act,lift_act,h]))
  let N := LinearMap.range L
  let e := LinearEquiv.ofInjective L injZ
  have det := Submodule.natAbs_det_equiv N e
  change (LinearMap.det (toLin' M)).natAbs = _ at det
  rw [LinearMap.det_toLin'] at det
  rw [det]
  have wit (p : Phase M) : ∃ x z, wrap x = p.val ∧ f x = liftZ z := by
    obtain ⟨x,hx⟩ := wrap_surj p.val
    have h : wrap (realMap M x) = 0 := by
      funext i
      rw [← wrap_act,hx]; exact p.property i
    obtain ⟨z,hz⟩ := (wrap_zero _).mp h
    exact ⟨x,z,hx,hz.symm⟩
  choose x z hx hz using wit
  let g : Phase M → ((J → ℤ) ⧸ N) := fun p => Submodule.Quotient.mk (z p)
  have equiv (a b : J → ℝ) (u v : J → ℤ) (ha : f a = liftZ u) (hb : f b = liftZ v) :
      wrap a = wrap b ↔ (Submodule.Quotient.mk u : (J → ℤ) ⧸ N) = Submodule.Quotient.mk v := by
    rw [wrap_eq,Submodule.Quotient.eq]
    have h : f (a-b) = liftZ (u-v) := by rw [map_sub,ha,hb]; ext; simp [liftZ]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t,liftZ_inj ((lift_act M t).symm.trans ((congrArg f ht).trans h))⟩
    · rintro ⟨t,ht⟩
      exact ⟨t,inj ((lift_act M t).trans ((congrArg liftZ ht).trans h.symm))⟩
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro p q h
    apply Subtype.ext
    rw [← hx p,← hx q]
    exact (equiv _ _ _ _ (hz p) (hz q)).mpr h
  · intro q
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨a,ha⟩ := LinearMap.surjective_of_injective inj (liftZ u)
    have wa : wrap (realMap M a) = 0 := (wrap_zero _).mpr ⟨u,ha.symm⟩
    let p : Phase M := ⟨wrap a, fun i => by rw [wrap_act,wa]; rfl⟩
    exact ⟨p,(equiv _ _ _ _ (hz p) ha).mp (hx p)⟩

end Cel
