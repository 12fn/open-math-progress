import FourSum
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {s t x y w : Multiset ℕ} {u v δ : ℝ} {k j : ℕ}

lemma Quartet.left (h : Quartet (s+t)) : Quartet s :=
  fun i hi => h i (Multiset.mem_add.mpr (.inl hi))

lemma Quartet.right (h : Quartet (s+t)) : Quartet t :=
  fun i hi => h i (Multiset.mem_add.mpr (.inr hi))

lemma Quartet.add (h : Quartet s) (g : Quartet t) : Quartet (s+t) := by
  intro i hi
  rcases Multiset.mem_add.mp hi with hi|hi
  · exact h i hi
  · exact g i hi

lemma Quartet.length (h : Quartet s) (hd : 400*(k+1) ≤ s.sum) :
    100*(k+1) ≤ s.card := by
  have hw := sum_parts (s := s) (a := 4) (fun i hi => (h i hi).2)
  omega

lemma Quartet.gap (hx : Quartet x) (hy : Quartet y) (hd : x.sum=y.sum) (hn : x≠y)
    (hv : 0 ≤ v) (hle : (sigPolyVal x 4 : ℝ)*v ≤ sigPolyVal y 4*v+δ)
    (hge : (sigPolyVal y 4 : ℝ)*v ≤ sigPolyVal x 4*v+δ) :
    (sigPolyVal x 4 : ℝ)*v ≤ (4:ℝ)^x.sum*δ := by
  have hne : sigPolyVal x 4 ≠ sigPolyVal y 4 := fun he => hn (hx.injective hy hd he)
  have hh : v ≤ δ := by
    rcases lt_or_gt_of_ne hne with h|h
    · have ht : (sigPolyVal x 4 : ℝ)+1 ≤ sigPolyVal y 4 := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right ht hv]
    · have ht : (sigPolyVal y 4 : ℝ)+1 ≤ sigPolyVal x 4 := by exact_mod_cast h
      linarith [mul_le_mul_of_nonneg_right ht hv]
  exact mul_le_mul (by exact_mod_cast hx.vfour) hh hv (by positivity)

lemma cancel_four_power (r : ℕ) (c : ℝ) (j : ℕ) :
    (4:ℝ)^r * (c * (1/2:ℝ)^(2*r+j)) = c*(1/2:ℝ)^j := by
  rw [pow_add,pow_mul,show (4:ℝ)^r * (c * (((1/2:ℝ)^2)^r * (1/2:ℝ)^j)) =
    (4 * (1/2:ℝ)^2)^r * c * (1/2:ℝ)^j by rw [mul_pow]; ring]
  norm_num

lemma split_rate (w x : Multiset ℕ) (u : ℝ) :
    rayRate (w+x) u 3 = sigPolyVal x 4 * rayRate w u 3 := by
  unfold rayRate
  rw [sigPolyVal_add,Nat.cast_mul,mul_comm (sigPolyVal w _ : ℝ),mul_assoc]

lemma MatchAt.four_linear (h : MatchAt (w+x) (w+y) u)
    (hs : Quartet (w+x)) (ht : Quartet (w+y)) :
    (w+x).sum < 400*(2*x.sum+7) := by
  by_contra! hc
  let k := 2*x.sum+6
  have hk : 6 ≤ k := by unfold k; omega
  have hl : 400*(k+1) ≤ (w+x).sum := hc
  have ha := hs.length hl
  have hb := ht.length (hl.trans h.hd.le)
  have hd := h.hd
  rw [Multiset.sum_add,Multiset.sum_add] at hd
  have he := h.four_error ht (by omega) hb
  have hf := h.flip.four_error hs (by omega) ha
  have hg := h.four_lower hs hk ha
  rw [split_rate,split_rate] at he hf
  rw [split_rate] at hg
  have hm := hs.right.gap ht.right (by omega) (fun hxy => h.ne (by rw [hxy]))
    (rayRate_pos w h.hu 3).le he hf
  unfold k at hm
  rw [cancel_four_power] at hm
  linarith

end
end Granvik
