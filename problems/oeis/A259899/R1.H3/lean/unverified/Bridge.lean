import Old
import Spectrum
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1
namespace HeightSwitch
namespace Local
noncomputable section

def F (n h : ℕ) : ℝ :=
  2 / ((h:ℝ)+2) * ∑ j ∈ Finset.range (h+1),
    let θ := Real.pi * ((j:ℝ)+1) / ((h:ℝ)+2)
    (Real.sin θ)^2 * (2 * Real.cos θ)^(2*n)

def Left (n m : ℕ) :=
  ∀ k : ℕ, k+2 = m → 2 * F n (k+1) < F n k + F n (k+2)

def Right (n m : ℕ) :=
  ∀ k : ℕ, k+1 = m → m < n → F n k + F n (k+2) ≤ 2 * F n (k+1)

def Pass (n : ℕ) (v : ℤ) := ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
  (m:ℤ) = v ∧ Left n m ∧ Right n m

lemma comparison {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    2 * F n (k+1) < F n k + F n (k+2) ↔
    dyckHeightCount n (k+1) < dyckHeightCount n (k+2) := by
  have h (i : ℕ) : (dyckHeightCount n (i+1) : ℝ) = F n (i+1) - F n i :=
    spectralH1 n hn i
  rw [← Nat.cast_lt (α := ℝ), h, h]
  constructor <;> intro <;> linarith

lemma pass_iff {n : ℕ} (hn : 1 ≤ n) (v : ℤ) :
    Pass n v ↔ (modalHeight n : ℤ) = v := by
  constructor
  · rintro ⟨m,hm,hu,rfl,hl,hr⟩
    suffices modalHeight n = m by rw [this]
    apply least_peak hm hu (unimodal n)
    · exact fun k hk => (comparison hn k).mp (hl k hk)
    · intro k hk hmn
      exact le_of_not_gt (mt (comparison hn k).mpr (hr k hk hmn).not_gt)
  · rintro rfl
    obtain ⟨hl,hu,hmax⟩ := mode_spec n hn
    refine ⟨_,hl,hu,rfl,?_,?_⟩
    · intro k hk
      apply (comparison hn k).mpr
      rw [hk]
      exact mode_strict n _ hn (by omega) (by omega)
    · intro k hk hmn
      apply le_of_not_gt
      exact mt (comparison hn k).mp (by rw [hk]; exact (hmax _ (by omega) (by omega)).not_gt)

lemma h3_iff_law : H3 ↔ Law := by
  constructor
  · rintro ⟨K,q,hk,hm,hq,h⟩
    refine ⟨K,q,-1,hk,hm,fun n hn => ⟨by positivity,?_⟩⟩
    rw [← sub_eq_add_neg]
    exact (pass_iff hn _).mp (h n hn)
  · rintro ⟨K,q,r,hk,hm,hf⟩
    have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
    exact ⟨K,shiftQ (K^2),hk,hm,hs,fun n hn =>
      (pass_iff hn _).mpr (forced_prediction hk hm hf n hn)⟩

theorem exact_gap {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K) :
    H3 ↔ ∀ h : ℕ, 18*10^99 < h+2 →
      Threshold.cutoff (-2) < grid (K^2) h ∧
      (grid (K^2) h < Threshold.cutoff 2 → lateTest (K^2) h) :=
  h3_iff_law.trans (Threshold.exact_test hk hm)

theorem prefix200 :
    ∃ K q : ℝ, 0 < K ∧ IsMaxOn heightDensity (Set.Ioi 0) K ∧ 0 < q ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 10^200 → Pass n ⌊Real.sqrt (K^2*n+q)-1⌋ := by
  obtain ⟨K,hk,hm,_⟩ := scale_exists
  have hs : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  exact ⟨K,_,hk,hm,hs,fun n hn hu =>
    (pass_iff hn _).mpr (Lattice.certified_200 hk hm n hn hu).2⟩

lemma left_always {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (m:ℤ) = guess (K^2) n ∧ Left n m := by
  have hs := sq_pos_of_pos hk
  have hq : 0 < shiftQ (K^2) := by linarith [(shift_range hk hm).1]
  have hp : (0:ℤ) < guess (K^2) n := by
    unfold guess
    rw [← Int.natCast_zero,← floor_boundary hs n 0 (by positivity),boundary_le hs]
    have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    nlinarith [(scale_bounds hk hm).1,(shift_range hk hm).1]
  let m := (guess (K^2) n).toNat
  have hv : (m:ℤ) = guess (K^2) n := Int.toNat_of_nonneg hp.le
  have hu := (all_rows hk hm n hn).1
  have hmn := (mode_spec n hn).2.1
  refine ⟨m,by omega,by omega,hv,?_⟩
  intro k he
  apply (comparison hn k).mpr
  apply (column_bounds hk hm n (k+1) (by omega) (by omega)).1
  rw [floor_boundary hs _ _ (by positivity)]
  change ((k+1:ℕ):ℤ) < guess (K^2) n
  omega
end
end Local
end HeightSwitch
