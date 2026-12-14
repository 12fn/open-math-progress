import TzEntropy
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_approx {k n B C U p : ℕ} {r : TmRow k n} {i : Fin n}
    (hp : p.Prime) (hu : U≤C*p) (he : 3^(k+1)*r.M=U*p) (hi : i∈tzGood p B r) :
    |Real.log (r.W i).natAbs + Real.log p/2 - binEntropy (r.x i) (r.y i)| ≤
       5*↑(B*C+2*B:ℕ)+11 := by
  have hu' := (tz_index hp hu he hi).1
  have hd := (mem_filter.mp hi).2
  obtain ⟨hx,hy,h1,h2⟩ := tz_mag r i
  have hd1 : p≤B*r.x i := hd.trans (Nat.mul_le_mul_left B (by unfold tzM;omega))
  have hd2 : p≤B*(2*(r.y i-r.x i)) := hd.trans (Nat.mul_le_mul_left B (by unfold tzM;omega))
  rw [←mul_assoc,mul_comm B 2] at hd2
  have h3 := abs_le.mp (tz_entropy (H:=B*C+2*B) hx hy hp.pos
    (hu'.trans (Nat.mul_le_mul_right _ (by omega))) (hd1.trans (Nat.mul_le_mul_right _ (by omega)))
    (hd2.trans (Nat.mul_le_mul_right _ (by omega))))
  have h4 : (r.y i).choose (r.x i-1) ≤ (r.W i).natAbs := by zify; exact h1
  have h5 : (r.W i).natAbs ≤ 2*(r.y i).choose (r.x i-1) := by zify; exact h2
  have h6 := Nat.choose_pos (by omega : r.x i-1≤r.y i)
  have h7 := Real.log_le_log (by positivity : (0:ℝ)<(r.y i).choose (r.x i-1))
    (Nat.cast_le.mpr h4)
  have h8 := tz_log_upper (h6.trans_le h4) h5
  norm_num only [Nat.cast_ofNat] at h8
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma tz_score {k n B C U p : ℕ} {r : TmRow k n} {i j : Fin n}
    (hp : p.Prime) (hu : U≤C*p) (he : 3^(k+1)*r.M=U*p)
    (hi : i∈tzGood p B r) (hj : j∈tzGood p B r)
    (hh : |r.W i|≤8*((B*C:ℕ)+1:ℤ)*|r.W j|) :
    binEntropy (r.x i) (r.y i) - binEntropy (r.x j) (r.y j) ≤
      20*↑(B*C+2*B:ℕ)+30 := by
  have h := tz_large r i
  have h1 : 0 < (r.W i).natAbs := by
    have h2 : 0 < |r.W i| := lt_of_lt_of_le (by positivity) h
    zify; exact h2
  have h2 : (r.W i).natAbs ≤ 8*(B*C+1)*(r.W j).natAbs := by
    zify
    simpa only [Int.natCast_natAbs,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using hh
  have h3 := tz_log_upper h1 h2
  have h4 := abs_le.mp (tz_approx hp hu he hi)
  have h5 := abs_le.mp (tz_approx hp hu he hj)
  push_cast at h3 h4 h5 ⊢
  nlinarith
