import Table
namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

def bot := 1/(Sift.unit:ℝ)
def delta := 1/(10:ℝ)^50
def tol (i : ℕ) := 2001/(1000*(i:ℝ))
lemma bot_pos : 0 < bot := by unfold bot Sift.unit;positivity
lemma delta_pos : 0 < delta := by unfold delta;positivity

lemma tolerances {i : ℕ} (hi : 50 ≤ i) : 0 ≤ tol i ∧ tol i < 1 := by
  have h : (50:ℝ) ≤ i := by exact_mod_cast hi
  rw [tol]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma step_error {i a b d : ℕ} (h : 50 ≤ i) (hh : i < 2400) (ha : a < 2^64)
    (hs : (1000*i-2001)*a > 1000*i*b+2001*d) {c : ℝ} (hc : bot ≤ c) :
    (c+delta)*b + tol i*((c+delta)*d) ≤ (1-tol i)*(c*a) := by
  have hc0 := bot_pos.trans_le hc
  have h1 : (50:ℝ) ≤ i := by exact_mod_cast h
  have h2 : (i:ℝ) ≤ 2400 := by exact_mod_cast hh.le
  have h3 : (a:ℝ) ≤ 2^64 := by exact_mod_cast ha.le
  have h4 : 1000*(i:ℝ)*b + 2001*d+1 ≤ (1000*(i:ℝ)-2001)*a := by
    have hp := Nat.succ_le_iff.mpr hs
    have hf := Nat.cast_le (α := ℝ) |>.mpr hp
    rw [Nat.cast_mul,Nat.cast_sub (by omega)] at hf
    push_cast at hf
    exact hf
  have hb : 1000*(i:ℝ)*b + 2001*d ≤ (1000*2400:ℝ)*2^64 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 1000*(i:ℝ)-2001 ≤ 1000*2400 by linarith) (by positivity : (0:ℝ) ≤ 2^64))
    apply le_trans _ (mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1000*(i:ℝ)-2001))
    linarith
  have hd : delta*(1000*(i:ℝ)*b+2001*d) ≤ c := by
    apply (mul_le_mul_of_nonneg_left hb delta_pos.le).trans
    exact le_trans (by norm_num [delta,bot,Sift.unit]) hc
  unfold tol
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_left h4 hc0.le]

lemma steps {i : ℕ} (h : 50 ≤ i) (hh : i < 2400) {c : ℝ} (hc : bot ≤ c) :
    (c+delta)*hi (i+1) + tol i*((c+delta)*lo (i-40)) ≤ (1-tol i)*(c*hi i) ∧
    (lo i = Sift.unit ∨ (90 ≤ i ∧ (c+delta)*lo (i+1) + tol i*((c+delta)*hi (i-40))
      ≤ (1-tol i)*(c*lo i))) ∧ (i < 90 → lo (i-40) = Sift.unit) := by
  have ht := table (⟨i-50,by omega⟩ : Fin 2350)
  rw [show (⟨i-50,by omega⟩ : Fin 2350).val + 50 = i by dsimp;omega] at ht
  refine ⟨step_error h hh (by unfold hi;exact Nat.mod_lt _ (by positivity)) ht.1 hc,?_,ht.2.2⟩
  rcases ht.2.1 with e|⟨h1,h2⟩
  · exact Or.inl e
  · exact Or.inr ⟨h1,step_error h hh (by unfold lo;exact Nat.mod_lt _ (by positivity)) h2 hc⟩


lemma cut {i : ℕ} (hi : 50 ≤ i) (hh : i < 2400) (m : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∃ b : ℕ, m ≤ b ∧ 1 < b ∧ b ≤ B ∧
      ((i:ℝ)+1)*log b ≤ (i:ℝ)*log B ∧
      2*(Sift.V B-Sift.V b) ≤ tol i * log b := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hl.eventually (eventually_ge_atTop 1000000000))
  let k := max a (m+2)
  filter_upwards [eventually_ge_atTop (k^(i+1))] with B hB
  have hk : 2 ≤ k := by unfold k;omega
  have hB0 : 1 < B := lt_of_lt_of_le (by omega : 1 < k)
    ((Nat.le_self_pow (by omega) _).trans hB)
  have hex : ∃ z : ℕ, B^i < z^(i+1) := ⟨B^i+1, (Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow (by omega) _)⟩
  let b := Nat.find hex - 1
  have h1 : k ≤ b := by
    have h : k < Nat.find hex := lt_of_not_ge fun he => (Nat.find_spec hex).not_ge
      ((Nat.pow_le_pow_left he _).trans (hB.trans (Nat.le_self_pow (by omega) _)))
    unfold b;omega
  have hb : 1 < b := by omega
  have h2 : b^(i+1) ≤ B^i := le_of_not_gt (Nat.find_min hex (by unfold b at *;omega : b < Nat.find hex))
  have h3 : B^i ≤ (2*b)^(i+1) := (Nat.find_spec hex).le.trans
    (Nat.pow_le_pow_left (by unfold b at *;omega) _)
  have h4 : b ≤ B := by
    apply (Nat.pow_le_pow_iff_left (by omega : i+1 ≠ 0)).mp
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 := Real.log_le_log (by positivity : (0:ℝ)<↑(b^(i+1):ℕ)) (Nat.cast_le (α := ℝ) |>.mpr h2)
  have h6 := Real.log_le_log (by positivity : (0:ℝ)<↑(B^i:ℕ)) (Nat.cast_le (α := ℝ) |>.mpr h3)
  simp only [Nat.cast_pow,Nat.cast_succ,Nat.cast_mul,Real.log_pow] at h5 h6
  rw [Real.log_mul (by norm_num) (by positivity)] at h6
  norm_num at h6
  refine ⟨b,by unfold k at h1;omega,hb,h4,h5,?_⟩
  have h7 : 1000000000 ≤ log b := ha b (by unfold k at h1;omega)
  have h8 : (50:ℝ) ≤ i := by exact_mod_cast hi
  have h9 : (i:ℝ) ≤ 2400 := by exact_mod_cast hh.le
  have h10 := abs_le.mp (estimate (show 0 < b by omega))
  have h11 := abs_le.mp (estimate (show 0 < B by omega))
  have h12 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold tol
  field_simp
  nlinarith

end
end A270706.Grid
