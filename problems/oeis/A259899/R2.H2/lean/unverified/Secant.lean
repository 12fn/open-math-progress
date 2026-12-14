import FilterTest
import Parity
namespace HeightSwitch.Secant
open OMA.S_oeis_a259899 Discrete Periods Endpoints
noncomputable section

def slope (i j u v : ℕ) : ℚ :=
  ((v:ℚ)-u-1)/(((j:ℚ)+2)^2-((i:ℚ)+2)^2)

def Upper (s : ℝ) : Prop :=
  ∀ i j u v : ℕ, 1000 ≤ i → i < j → Cross i u → Cross j v → (slope i j u v:ℝ) < 1/s

def Extend : Prop :=
  ∀ i j u v : ℕ, 1000 ≤ i → i < j → Cross i u → Cross j v →
    ∃ k w : ℕ, j < k ∧ Cross k w ∧ slope i j u v < slope j k v w

variable {K : ℝ} {i j u v : ℕ}

lemma slope_cast (i j u v : ℕ) : (slope i j u v:ℝ) =
    ((v:ℝ)-u-1)/(X j-X i) := by unfold slope X; push_cast; rfl

lemma below_iff {s : ℝ} (hij : i < j) :
    (slope i j u v:ℝ) < 1/s ↔ (v:ℝ)-u-1 < x s j - x s i := by
  rw [slope_cast,div_lt_iff₀ (sub_pos.mpr (Xmono hij))]
  have he : 1/s*(X j-X i) = x s j - x s i := by unfold x; simp only [div_eq_mul_inv]; ring
  rw [he]

lemma recover (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hu : Upper (K^2)) (hi : 1000 ≤ i) (hc : Cross i u) :
    x (K^2) i ≤ (u:ℝ)+1 := by
  by_contra! hf
  let δ := x (K^2) i - ((u:ℝ)+1)
  have hd : 0 < δ := sub_pos.mpr hf
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ (N+1)
    (show 0 < (δ/2)/(2*((i:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((i:ℝ)+2) by linarith)
  have ha := drift_bounds (by positivity : 0 < δ/2) (le_refl i) (by omega : 1 ≤ i) hlo hhi
  rw [← drift_eq,one_mul] at ha
  obtain ⟨v,hv⟩ := cross_exists hk hm (show 100 < i+t by omega)
  have hx : (N:ℝ) ≤ X (i+t) := by
    have he : (N:ℝ) ≤ (i+t:ℕ) := by exact_mod_cast (show N ≤ i+t by omega)
    unfold X
    nlinarith
  have hδ : 1 < X (i+t)*δ := (div_lt_iff₀ hd).mp (hN.trans_le hx)
  have hp : x (K^2) (i+t)-((v:ℝ)+1) < δ/2 := by
    apply lt_of_mul_lt_mul_right _ (Xpos (i+t)).le
    linarith only [hδ,upper_gap hk hm (by omega) hv]
  have he := (below_iff (by omega : i < i+t)).mp (hu i (i+t) u v hi (by omega) hc hv)
  have hl : (u:ℤ)+Periods.step a b i 1 < v := by
    have h : (u:ℝ)+Periods.step a b i 1 < v := by unfold δ at *; linarith only [ha.1,hp]
    exact_mod_cast h
  have hh : (v:ℤ) < (u:ℤ)+Periods.step a b i 1+1 := by
    have h : (v:ℝ) < (u:ℝ)+Periods.step a b i 1+1 := by linarith only [he,ha.2]
    exact_mod_cast h
  omega

theorem upper_iff_h2 (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    OMA.R_oeis_a259899_R2.H2 ↔ Upper (K^2) := by
  rw [← law_iff_h2]
  constructor
  · intro hl i j u v hi hij hc hd
    have hu := rounded hk hm hl (by omega) hc
    have hv := rounded hk hm hl (by omega) hd
    exact (below_iff hij).mpr (by linarith)
  · intro hr
    apply (law_iff_late hk hm).mpr
    intro h hh
    rcases le_or_gt 1000 h with hh'|hh'
    · obtain ⟨n,hc⟩ := cross_exists hk hm hh
      have hb := (upper_iff hk h n).mp (recover hk hm hr hh' hc)
      have hv := (before_boundary hk hm hh).2
      have he := cross_region hk hm hh hc
      have hprev : previous (K^2) h = n := by unfold SwitchRow at he; omega
      unfold lateTest
      rw [hprev]
      exact hc.2.1
    · apply (late_bounds hk hm hh).2
      exact Lattice.grid_prefix hk hm h hh ((by omega : h+2 ≤ 18*10^99).trans_lt Lattice.covered)


lemma near (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (hi : 1000 ≤ i) (hij : i < j) (hc : Cross i u) (he : Cross j v)
    {δ : ℝ} (hd : 0 < δ) (hj : 3/δ < j) :
    |(slope i j u v:ℝ) - 1/K^2| < δ := by
  have hs : (j:ℝ) ≤ X j-X i := by
    have ht : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    unfold X
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hd' := (div_lt_iff₀ hd).mp (hj.trans_le hs)
  have h := abs_le.mp (cross_coarse hk hm (by omega) hc)
  have h' := abs_le.mp (cross_coarse hk hm (by omega) he)
  have hp := sub_pos.mpr (Xmono hij)
  have hx : 1/K^2*(X j-X i) = x (K^2) j - x (K^2) i := by
    unfold x
    simp only [div_eq_mul_inv]; ring
  rw [slope_cast,abs_lt,lt_sub_iff_add_lt,lt_div_iff₀ hp,sub_lt_iff_lt_add,div_lt_iff₀ hp]
  constructor <;> linarith only [h.1,h.2,h'.1,h'.2,hx,hd']

lemma chain (hr : Extend) (hi : 1000 ≤ i) (hij : i < j) (hc : Cross i u) (he : Cross j v)
    (N : ℕ) : ∃ a b c d : ℕ, 1000 ≤ a ∧ a < b ∧ Cross a c ∧ Cross b d ∧
      N ≤ b ∧ slope i j u v ≤ slope a b c d := by
  induction N with
  | zero => exact ⟨i,j,u,v,hi,hij,hc,he,Nat.zero_le _,le_rfl⟩
  | succ N ih =>
    obtain ⟨a,b,c,d,ha,hb,hc',hd',hn,hs⟩ := ih
    obtain ⟨k,w,hk,hw,ht⟩ := hr a b c d ha hb hc' hd'
    exact ⟨b,k,d,w,by omega,hk,hd',hw,by omega,hs.trans ht.le⟩

theorem h2_iff_extend : OMA.R_oeis_a259899_R2.H2 ↔ Extend := by
  obtain ⟨K,⟨hk,hm⟩,_⟩ := scale_unique
  rw [upper_iff_h2 hk hm]
  constructor
  · intro hu i j u v hi hij hc he
    have hd := sub_pos.mpr (hu i j u v hi hij hc he)
    obtain ⟨N,hN⟩ := exists_nat_gt (3/(1/K^2-(slope i j u v:ℝ)))
    let k := N+j+1
    have hjk : j < k := by unfold k; omega
    obtain ⟨w,hw⟩ := cross_exists hk hm (show 100 < k by omega)
    have h := near hk hm (by omega) hjk he hw hd
      (hN.trans_le (by exact_mod_cast (show N ≤ k by unfold k; omega)))
    have h' : (slope i j u v:ℝ) < slope j k v w := by linarith only [(abs_lt.mp h).1]
    exact ⟨k,w,hjk,hw,by exact_mod_cast h'⟩
  · intro hr i j u v hi hij hc he
    by_contra! hf
    obtain ⟨k,w,hk',hw,ht⟩ := hr i j u v hi hij hc he
    have hd := sub_pos.mpr (hf.trans_lt (show (slope i j u v:ℝ) < slope j k v w by exact_mod_cast ht))
    obtain ⟨N,hN⟩ := exists_nat_gt (3/((slope j k v w:ℝ)-1/K^2))
    obtain ⟨a,b,c,d,ha,hb,hc',hd',hn,hs⟩ := chain hr (by omega) hk' he hw N
    have h := near hk hm ha hb hc' hd' hd (hN.trans_le (by exact_mod_cast hn))
    have h' : (slope j k v w:ℝ) ≤ slope a b c d := by exact_mod_cast hs
    linarith only [h',(abs_lt.mp h).2]

end
end HeightSwitch.Secant
