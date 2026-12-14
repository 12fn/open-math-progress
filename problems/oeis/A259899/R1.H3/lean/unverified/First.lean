import Bridge
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Filter
namespace HeightSwitch.Dilation
noncomputable section

def win (L n : ℕ) : Prop := L-2 < n ∧
  dyckHeightCount n (L-2) < dyckHeightCount n (L-2+1)

def first (L : ℕ) := sInf {n : ℕ | win L n}

lemma first_spec {L : ℕ} (h : 3 ≤ L) : win L (first L) := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hh : 1 ≤ L-2 := by omega
  exact Nat.sInf_mem (s := {n : ℕ | win L n}) ⟨_,
    boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 _ hh,
    all_timely hk hm _ hh⟩

lemma first_le {L n : ℕ} (h : 3 ≤ L) : first L ≤ n ↔ win L n := by
  refine ⟨fun hn => ?_, fun hw => Nat.sInf_le (s := {n : ℕ | win L n}) hw⟩
  obtain ⟨hl,hw⟩ := first_spec h
  exact ⟨hl.trans_le hn,higher_later _ _ _ (by omega) hl hn hw⟩

def x (s : ℝ) (L : ℕ) := ((L:ℝ)^2-shiftQ s)/s

lemma as_ceil (s : ℝ) {L : ℕ} (h : 3 ≤ L) :
    boundary s (shiftQ s) (L-2) = ⌈x s L⌉₊ := by
  simp only [boundary,x,Nat.cast_sub (by omega : 2 ≤ L),Nat.cast_ofNat,sub_add_cancel]

variable {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
include hk hm

lemma first_bounds {L : ℕ} (h : 3 ≤ L) :
    x (K^2) L - 1 ≤ first L ∧ (first L : ℝ) < x (K^2) L + 1 := by
  have hh : 1 ≤ L-2 := by omega
  have ht := boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 _ hh
  have hu := (first_le h).mpr ⟨ht,all_timely hk hm _ hh⟩
  obtain ⟨hl,hw⟩ := first_spec h
  have he := le_of_not_gt (mt (column_bounds hk hm _ _ hh hl).2 hw.not_ge)
  rw [as_ceil _ h] at hu he ht
  have hp : 0 < x (K^2) L := Nat.ceil_pos.mp (by omega)
  have h1 : x (K^2) L ≤ ((first L + 1 : ℕ) : ℝ) := Nat.ceil_le.mp he
  have h2 := Nat.ceil_lt_add_one hp.le
  have h3 : (first L : ℝ) ≤ ⌈x (K^2) L⌉₊ := by exact_mod_cast hu
  push_cast at h1
  constructor <;> linarith

lemma asymptotic_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, x (K^2) L - ε ≤ first L := by
  have hp := sq_pos_of_pos hk
  let δ := min (K^2*ε) (1/4)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (stable_comparisons hk hm hd (min_le_right _ _))
  filter_upwards [eventually_ge_atTop (N+3)] with L hL
  obtain ⟨hl,hw⟩ := first_spec (by omega : 3 ≤ L)
  have h1 := le_of_not_gt (mt (hN (L-2) (by omega) _ hl).2 hw.not_ge)
  rw [residual,Nat.cast_sub (by omega : 2 ≤ L),Nat.cast_ofNat,sub_add_cancel] at h1
  rw [sub_le_iff_le_add,x,div_le_iff₀ hp]
  linarith only [h1,show δ ≤ K^2*ε from min_le_left _ _]

theorem h3_first : H3 ↔ ∀ L : ℕ, 3 ≤ L → x (K^2) L ≤ first L := by
  rw [Local.h3_iff_law, law_iff_switches hk hm]
  constructor
  · intro ht L hL
    obtain ⟨hl,hw⟩ := first_spec hL
    rw [← Nat.ceil_le, ← as_ceil _ hL]
    exact (win_iff ht _ _ (by omega) hl).mp hw
  · intro ht h hh
    refine ⟨boundary_above (sq_pos_of_pos hk) (scale_bounds hk hm).2 (shift_range hk hm).2 _ hh,
      all_timely hk hm h hh, ?_⟩
    intro hn
    apply le_of_not_gt
    intro hw
    have he := Nat.ceil_le.mpr (ht (h+2) (by omega))
    rw [← as_ceil _ (by omega : 3 ≤ h+2),Nat.add_sub_cancel] at he
    have hf := (first_le (n := boundary (K^2) (shiftQ (K^2)) h - 1) (by omega : 3 ≤ h+2)).mpr
      (by rw [win,Nat.add_sub_cancel]; exact ⟨by omega,hw⟩)
    omega

lemma on_law (ht : H3) {L : ℕ} (hL : 3 ≤ L) :
    0 ≤ (first L:ℝ)-x (K^2) L ∧ (first L:ℝ)-x (K^2) L < 1 :=
  ⟨sub_nonneg.mpr ((h3_first hk hm).mp ht L hL),by linarith [(first_bounds hk hm hL).2]⟩

end
end HeightSwitch.Dilation
