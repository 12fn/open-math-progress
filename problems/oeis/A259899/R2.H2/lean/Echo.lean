import Orbit
namespace HeightSwitch.Periods
open Filter Topology OMA.S_oeis_a259899 Discrete Endpoints
noncomputable section

def step (a b : ℤ) (h j : ℕ) := 2*((h:ℤ)+2)*j*a+(j:ℤ)^2*b

def Repeats : Prop :=
  ∀ H N : ℕ, ∃ t ≥ N, ∃ a b : ℤ, ∀ h j n m : ℕ, 100 < h → h ≤ H → j ≤ H →
    Cross h n → Cross (h+j*t) m → (m:ℤ) = (n:ℤ)+step a b h j

variable {K : ℝ} {h H j n m : ℕ}

lemma rounded (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (law : Law) (hh : 100 < h) (hc : Cross h n) :
    n < x (K^2) h ∧ x (K^2) h ≤ (n:ℝ)+1 := by
  obtain ⟨hn,hl,hr⟩ := hc
  have hs := (law_iff_switches hk hm).mp law
  have hu := (win_iff hs (n+1) h (by omega) (by omega)).mp
    ((sign_exact (n+1) h (by omega) (by omega)).mp hr)
  have hv : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    intro he
    exact hl.not_gt ((sign_exact n h (by omega) hn).mpr
      ((win_iff hs n h (by omega) hn).mpr he))
  refine ⟨?_,(upper_iff hk h n).mpr hu⟩
  rw [boundary_le (sq_pos_of_pos hk),not_le] at hv
  rw [x,X,lt_div_iff₀ (sq_pos_of_pos hk)]
  linarith

lemma buffer (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (H : ℕ) : ∃ δ > (0:ℝ), ∀ h n : ℕ, 100 < h → h ≤ H → Cross h n →
      n + δ ≤ x (K^2) h := by
  have aux {h : ℕ} (hh : 100 < h) :
      (previous (K^2) h : ℝ) < x (K^2) h := by
    have he := (before_boundary hk hm hh).2
    have ht : ¬ boundary (K^2) (shiftQ (K^2)) h ≤ previous (K^2) h := by omega
    rw [boundary_le (sq_pos_of_pos hk),not_le] at ht
    rw [x,X,lt_div_iff₀ (sq_pos_of_pos hk)]
    linarith
  induction H with
  | zero => exact ⟨1,one_pos,fun h n hh hu => by omega⟩
  | succ H ih =>
    obtain ⟨δ,hδ,he⟩ := ih
    by_cases hh : 100 < H+1
    · refine ⟨min δ (x (K^2) (H+1) - previous (K^2) (H+1)),
        lt_min hδ (sub_pos.mpr (aux hh)),?_⟩
      intro h n hl hu hc
      rcases Nat.eq_or_lt_of_le hu with rfl|hlt
      · have hf := cross_region hk hm hl hc
        have hnf : n ≤ previous (K^2) (H+1) := by unfold SwitchRow at hf; unfold previous; omega
        have hg : (n:ℝ) ≤ previous (K^2) (H+1) := by exact_mod_cast hnf
        linarith only [hg,min_le_right δ (x (K^2) (H+1) - previous (K^2) (H+1))]
      · exact (add_le_add le_rfl (min_le_left _ _)).trans (he h n hl (by omega) hc)
    · exact ⟨1,one_pos,fun h n hl hu => by omega⟩

lemma drift_bounds {δ u v : ℝ} (_hδ : 0 < δ) (hh : h ≤ H) (hj : j ≤ H)
    (hl : -(δ/(2*((H:ℝ)+1)^2)) < v) (hu : v ≤ -(2*((H:ℝ)+2)*|u|)) :
    -δ < 2*((h:ℝ)+2)*j*u+(j:ℝ)^2*v ∧ 2*((h:ℝ)+2)*j*u+(j:ℝ)^2*v ≤ 0 := by
  have ha : 2*((h:ℝ)+2)*j*|u| ≤ 2*((H:ℝ)+2)*|u| *(j:ℝ)^2 := by
    rw [mul_right_comm _ |u|]
    have hx : (j:ℝ) ≤ (j:ℝ)^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) j
    gcongr
  have hb := mul_le_mul_of_nonneg_right hu (sq_nonneg (j:ℝ))
  have he : -(2*((h:ℝ)+2)*j*|u|) ≤ 2*((h:ℝ)+2)*j*u ∧
      2*((h:ℝ)+2)*j*u ≤ 2*((h:ℝ)+2)*j*|u| := by
    rw [← abs_le,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*((h:ℝ)+2)*j)]
  have hv : v ≤ 0 := hu.trans (neg_nonpos.mpr (by positivity))
  have hf := (neg_lt.mp hl)
  rw [lt_div_iff₀ (by positivity)] at hf
  have hr : (j:ℝ)^2 ≤ ((H:ℝ)+1)^2 := by
    have hj' : (j:ℝ) ≤ H := by exact_mod_cast hj
    gcongr
    linarith
  constructor <;> linarith only [ha,hb,he.1,he.2,hf,mul_le_mul_of_nonpos_right hr hv]

lemma drift_eq (s : ℝ) (h j t : ℕ) (a b : ℤ) :
    x s (h+j*t) - x s h - step a b h j =
      2*((h:ℝ)+2)*j*(t*s⁻¹-a)+(j:ℝ)^2*((t:ℝ)^2*s⁻¹-b) := by
  unfold x X step
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem repeats_of_law (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (law : Law) : Repeats := by
  intro H N
  obtain ⟨δ,hδ,hbuf⟩ := buffer hk hm H
  obtain ⟨t,ht,a,b,hlo,hhi⟩ := simultaneous (K^2)⁻¹ N
    (show 0 < δ/(2*((H:ℝ)+1)^2) by positivity) (show 1 ≤ 2*((H:ℝ)+2) by linarith)
  refine ⟨t,ht,a,b,?_⟩
  intro h j n m hh hH hj hc hd
  have ha := drift_bounds hδ hH hj hlo hhi
  rw [← drift_eq] at ha
  obtain ⟨_,hb⟩ := rounded hk hm law hh hc
  obtain ⟨hl,hu⟩ := rounded hk hm law (by omega : 100 < h+j*t) hd
  have h₁ : (m:ℤ) < (n:ℤ)+step a b h j+1 := by
    have he : (m:ℝ) < (n:ℝ)+step a b h j+1 := by linarith only [ha.2,hb,hl]
    exact_mod_cast he
  have h₂ : (n:ℤ)+step a b h j < (m:ℤ)+1 := by
    have he : (n:ℝ)+step a b h j < (m:ℝ)+1 := by
      linarith only [ha.1,hu,hbuf h n hh hH hc]
    exact_mod_cast he
  omega

end
end HeightSwitch.Periods
