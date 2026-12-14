import D116
namespace A239428.Point
open OMA.S_oeis_a239428 Finset Lag Scale Explicit
open Triple (order)
open scoped Classical
variable {n : ℕ}

def Previous (n : ℕ) := ∀ m, 53 ≤ m → m < n → 1 < a m

structure Tests (n : ℕ) : Prop where
  ratio : ∃ i ≤ order n, Explicit.jump n i ∧
    ∃ z ∈ shell n i, 3*(ordered (z+2^i)).card ≤ 2*(ordered z).card ∧ 0 < (ordered z).card
  margin : ∃ i ≤ order n, 9*F n i+bonus (order n)*2^i < 4*F n (i+1) ∧
    ∃ z ∈ shell n i, 5*(ordered (z+2^i)).card + bonus (order n) < 4*(ordered z).card
  scale : abrupt n
  triangle : 127 ≤ order n →
    ∃ h ≤ n, 0 < h ∧ Triangle.surge n h ∧
      5*(Triangle.S h n)^2 + 2*((n:ℤ)+1)*h^2 < 4*((n:ℤ)+1)*Triangle.U h n ∧
      ∃ d ∈ ({h,2*h} : Finset ℕ),
        5*Triangle.T h n + 4*(h:ℤ)^2 < 3*Triangle.T h (n-d)
  past : Runs.Shape n (Runs.residual n)
  bends : ∀ D : Finset ℕ, (∀ d ∈ D, 0 < d) → ∑ t ∈ D, |Runs.bend (Runs.residual n) t| ≤ 6
  size : ∀ D, (pool n D).card ≤ 2
  aligned : ∀ d, 1 ≤ d → d+53 ≤ n →
    2*(opposite n d).card ≤ (same n d).card+1 ∧
    (4 < (ordered (n-d)).card + (ordered (n+d)).card →
      2*(opposite n d).card < (same n d).card)

theorem constraints (hn : 8389969 < n) (hp : Previous n) (ha : a n ≤ 1) : Tests n := by
  obtain ⟨i,hi,hj⟩ := necessary hn ha
  obtain ⟨k,hk,hl⟩ := sharp hn ha
  refine ⟨⟨i,hi,hj,strict_drop hj⟩,⟨k,hk,hl,sharp_drop hl⟩,
    ⟨ratio211_jump (by omega) ha,fun h => triple_jump h ha⟩,fun h => Triangle.wide_jump h ha,
    Runs.shape ha,fun D _ => Runs.rare_bends ha D,
    fun D => (card_le_card (pool_sub n D)).trans (ordered_small ha),?_⟩
  intro d hd hu
  have hh := lag_diff (by omega : d ≤ n)
  have hx := ordered_large (hp (n-d) (by omega) (by omega))
  have hy := ordered_small ha
  omega

theorem one_extra (hn : 8389969 < n) (hp : Previous n) (ha : a n ≤ 1) :
    Basis.defect n = 1 := by
  have hh := (Basis.zero_extra (by omega : 53 ≤ n-4)).mpr (hp _ (by omega) (by omega))
  have hx := Basis.add_extra (x:=4) (by decide) hh
  rw [Nat.sub_add_cancel (by omega)] at hx
  have hu := Basis.defect_le hx
  have ht : Basis.defect n ≠ 0 := fun h => ha.not_gt ((Basis.defect_zero (by omega)).mp h)
  omega

end A239428.Point
