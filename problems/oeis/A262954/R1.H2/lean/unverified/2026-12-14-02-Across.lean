import MeshPrefix
namespace A262954.Window
open Finset Sift DivSum LogBound Local
open Arc (char2 kernelL series series_pos series_abs series_diff)
open Wide (shallow)
open Spectrum (bits)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ} {u v t z ε δ : ℝ}
open Wide (height grid transition start)
open Majority (spanT)
variable {w B N : ℕ}
open Typical (tilt drift tilt_le tilt_eq)
variable {l t₀ r₀ K F : ℕ} {S : Finset ℕ}

theorem across (hi : i≤K) (hB : 0<B) (hp : 2≤2^i) (hd : B∣2^i)
    (hr : ∀ j ∈ Ico i K, regular B (2^j) n) (ha : 2^i≤a) (hb : b≤2^K) (hab : a≤b) :
    |drift (part a b) n| ≤ (K:ℝ)*(10/B) := by
  induction K,hi using Nat.le_induction generalizing b with
  | base =>
    have he : b=a := by omega
    simp [he,drift,part]
    positivity
  | succ K hk ih =>
    have ht := hr K (mem_Ico.mpr ⟨hk,K.lt_succ_self⟩)
    have h₁ := hp.trans (Nat.pow_le_pow_right (by decide) hk)
    have h₂ := hd.trans (pow_dvd_pow 2 hk)
    have hsub : ∀ j ∈ Ico i K, regular B (2^j) n := (fun j hj => hr j (mem_Ico.mpr
      ⟨(mem_Ico.mp hj).1,(mem_Ico.mp hj).2.trans K.lt_succ_self⟩))
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [pow_succ'] at hb
    rcases le_total b (2^K) with h|h
    · exact (ih hsub h hab).trans (le_add_of_nonneg_right (by positivity))
    rcases le_total (2^K) a with he|he
    · exact (ht.interval hB h₁ h₂ he hab hb).trans (le_add_of_nonneg_left (by positivity))
    rw [part_add he h]
    exact (abs_add_le ..).trans (add_le_add (ih hsub le_rfl he) (ht.interval hB h₁ h₂ le_rfl h hb))

theorem from_regular (hi : i≤K) (hB : 0<B) (hp : 2≤2^i) (hd : B∣2^i)
    (hr : ∀ j ∈ Ico i K, regular B (2^j) n) (ht : (K:ℝ)*(10/B) ≤ δ) :
    calm n (2^i) (2^K) δ := by
  intro a b ha hb
  rcases le_or_gt a b with hab|hab
  · rw [show (Ioc a b).filter Nat.Prime = part a b from rfl, part_drift (hp.trans ha)]
    exact (across hi hB hp hd hr ha hb hab).trans ht
  simp only [Ioc_eq_empty_of_le hab.le,filter_empty,sum_empty,abs_zero]
  exact le_trans (by positivity) ht

def meshSize (w : ℕ) := 2^(404*w)

theorem mesh_slack (hw : 64≤w) (hb : b≤2^w) (hk : K≤b) : (K:ℝ)*(10/meshSize w) ≤ slack w := by
  have hh : K*10 ≤ 2^(4*w) := by
    apply le_trans (Nat.mul_le_mul (hk.trans hb) (by decide : 10≤2^4))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [slack,meshSize,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast (Nat.mul_le_mul_right (2^(400*w)) hh).trans (by rw [← pow_add];ring_nf;exact le_rfl)

end
end A262954.Window
