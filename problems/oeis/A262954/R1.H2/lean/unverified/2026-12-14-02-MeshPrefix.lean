import HalfScale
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

def markAt (B P l : ℕ) := P+l*(P/B)
def regular (B P n : ℕ) := ∀ l≤B, |drift (part P (markAt B P l)) n| < 1/(B:ℝ)

theorem drift_short (hp : 2≤P) (ha : P≤a) (hb : b-a≤P/B) (hB : 0<B) (n : ℕ) :
    |drift (part a b) n| ≤ 4/(B:ℝ) := by
  have hv : 0<P := by omega
  have hc : (part a b).card*B ≤ P := by
    apply le_trans _ (Nat.div_mul_le_self P B)
    exact Nat.mul_le_mul_right _ ((card_le_card (show part a b ⊆ Ioc a b from
      filter_subset _ _)).trans (by rwa [Nat.card_Ioc]))
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ _p ∈ part a b,(4:ℝ)/P)
  · refine sum_le_sum fun p h => ?_
    have hh := (part_mem.mp h).1.1
    exact (tilt_le (part_primes (hp.trans ha) le_rfl h) n).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha.trans hh.le))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : ((part a b).card:ℝ)*B≤P := by exact_mod_cast hc
  linarith

theorem mark_close (hB : 0<B) (hp : 0<P) (hd : B∣P) (ha : P≤a) (hb : a≤2*P) :
    ∃ l≤B, markAt B P l ≤ a ∧ a-markAt B P l ≤ P/B := by
  have hh : 0 < P/B := Nat.div_pos (Nat.le_of_dvd hp hd) hB
  let l := (a-P)/(P/B)
  have ht := Nat.div_mul_le_self (a-P) (P/B)
  have hu := Nat.lt_mul_div_succ (a-P) hh
  refine ⟨l,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hh
    rw [Nat.mul_div_cancel' hd]
    exact ht.trans (by omega)
  · unfold markAt l;omega
  · rw [mul_add,mul_one,mul_comm (P/B)] at hu
    unfold markAt l;omega

theorem regular.prefix (h : regular B P n) (hB : 0<B) (hp : 2≤P) (hd : B∣P)
    (ha : P≤a) (hb : a≤2*P) : |drift (part P a) n| ≤ 5/(B:ℝ) := by
  obtain ⟨l,hl,h₁,h₂⟩ := mark_close hB (by omega) hd ha hb
  have hm : P ≤ markAt B P l := Nat.le_add_right .. 
  rw [part_add hm h₁]
  apply (abs_add_le ..).trans
  exact (add_le_add (h l hl).le (drift_short hp hm h₂ hB n)).trans_eq (by ring)

theorem regular.interval (h : regular B P n) (hB : 0<B) (hp : 2≤P) (hd : B∣P)
    (ha : P≤a) (hab : a≤b) (hb : b≤2*P) : |drift (part a b) n| ≤ 10/(B:ℝ) := by
  rw [eq_sub_of_add_eq' (part_add ha hab n).symm]
  exact (abs_sub ..).trans ((add_le_add (h.prefix hB hp hd (ha.trans hab) hb)
    (h.prefix hB hp hd ha (hab.trans hb))).trans_eq (by ring))

end
end A262954.Window
