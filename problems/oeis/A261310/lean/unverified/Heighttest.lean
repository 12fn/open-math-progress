import Neighbor
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem denom_clean (i : ℕ) : (denom i).Coprime 10 :=
  (x_coprime i).of_dvd_left ⟨_,denom_eq i⟩

theorem height_clean (i : ℕ) : (heightAfter i).Coprime 10 := by
  rw [heightAfter,Nat.coprime_add_mul_left_left]
  exact denom_clean i

theorem height_before_clean (i : ℕ) : (heightBefore i).Coprime 10 := by
  rw [heightBefore,Nat.coprime_add_self_left]
  exact height_clean i

theorem pre_coprime {i s : ℕ} (hv : a i=s*g i) : (denom i).Coprime s := by
  have hg : Nat.gcd (s*g i) (denom i*g i) = g i := by
    rw [←hv,←denom_eq];rfl
  rw [Nat.gcd_mul_right] at hg
  exact Nat.Coprime.symm (Nat.eq_of_mul_eq_mul_right (g_positive i) (hg.trans (one_mul _).symm))


def postFactor (i : ℕ) := Nat.gcd (denom i) (postNum i)

theorem height_factor (i : ℕ) : Nat.gcd (denom i) (heightAfter i) = postFactor i := by
  rw [heightAfter,add_comm (denom i),Nat.gcd_add_self_right,Nat.gcd_comm,
    (denom_clean i).symm.gcd_mul_left_cancel,Nat.gcd_comm]
  rfl

theorem det_common {u v d r a : ℕ} (he : u*a=v+d*r) (hr : r.Coprime u) :
    Nat.gcd d u = Nat.gcd v u := by
  have hh : Nat.gcd d u = Nat.gcd (d*r) u := (hr.gcd_mul_right_cancel _).symm
  rw [hh]
  have hd := Nat.gcd_dvd_right (d*r) u
  have hv := Nat.gcd_dvd_right v u
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ hd
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_left (d*r) u)).mpr
      (he ▸ dvd_mul_of_dvd_left hd a)
  · apply Nat.dvd_gcd _ hv
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_left v u)).mpr
      (he ▸ dvd_mul_of_dvd_left hv a)

theorem common_ten {a b m n : ℕ} (ha : a.Coprime 10)
    (he : a*m+10=b*n) : a.Coprime b := by
  have hh := Nat.gcd_dvd_left a b
  have hg := Nat.gcd_dvd_right a b
  have hd : Nat.gcd a b ∣ 10 :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hh m)).mpr (he.symm ▸ dvd_mul_of_dvd_left hg n)
  exact (ha.of_dvd_left hh).eq_one_of_dvd hd


namespace Cycle
variable {b n j : ℕ} (h : Cycle b n)
include h

theorem neighbor_product (hj : j ∈ events b n) :
    let i := prevJump b n j
    heightAfter i * g i + 10 = heightBefore j * g j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  obtain ⟨hi,hij⟩ := previousAt_bound (events b n) hl
  dsimp only [prevJump]
  rw [← h.candidate_post hi (hij.trans hn),← h.candidate_pre hl hn]
  exact (h.previous_candidate hl hn.le).2

theorem neighbor_factors (hj : j ∈ events b n) :
    let i := prevJump b n j
    (heightAfter i).Coprime (heightBefore j) ∧
      (g j).Coprime (heightAfter i) ∧ (g i).Coprime (heightBefore j) := by
  have hh := h.neighbor_product hj
  dsimp only at hh ⊢
  have hg (t : ℕ) : (g t).Coprime 10 := (x_coprime t).of_dvd_left (Nat.gcd_dvd_right _ _)
  refine ⟨common_ten (height_clean _) hh,?_,?_⟩
  · rw [mul_comm (heightBefore j)] at hh
    exact (common_ten (height_clean _) hh).symm
  · rw [mul_comm (heightAfter _)] at hh
    exact common_ten (hg _) hh

theorem height_before_reduced (hj : j ∈ events b n) :
    (denom j).Coprime (heightBefore j) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  rw [heightBefore,heightAfter,add_assoc,show 10*postNum j +10=10*(postNum j+1) by omega,
    add_comm (denom j),Nat.coprime_add_self_right]
  exact (denom_clean j).mul_right (pre_coprime (h.pre_eq hl hn))

theorem det_heights (hj : j ∈ events b n) :
    let i := prevJump b n j
    (detGap i j).gcd (heightAfter i) = postFactor i ∧
       (detGap i j).Coprime (heightBefore j) := by
  obtain ⟨_,h1,h2⟩ := h.neighbor_equations hj
  obtain ⟨_,h3,h4⟩ := h.neighbor_factors hj
  dsimp only
  exact ⟨(det_common h1 h3).trans (height_factor _),
    (det_common h2 h4).trans (h.height_before_reduced hj).gcd_eq_one⟩

end Cycle
end ZeroSpacing

