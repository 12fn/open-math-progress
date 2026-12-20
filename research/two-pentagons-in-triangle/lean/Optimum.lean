import Rows
namespace Pent
open Role Sector
noncomputable section
variable {q : ℝ}

theorem Root.identity (h : Root q) : ev q side * K q = target q := by
  unfold K
  rw [← mul_div_assoc, ← h.ev_mul]
  have id : side*tenK = (⟨-38,-11,11,3⟩ : P) := rfl
  rw [id]
  norm_num [target,ev]; ring

theorem Root.upper (h : Root q) {v : ℝ} (hv : Feasible q v) : v ≤ target q := by
  obtain ⟨s,u,z,w,t,x,y,p,r,hz,hw,ht,_,hx,_,_,hp,hr,ord,budget,rfl⟩ := hv
  obtain ⟨lt,ut,_,sidePos,k1⟩ := h.params
  obtain ⟨e,j,hj,tj⟩ : ∃ (e : Zone) (j : ℝ), unit j ∧ t = time q e j := by
    rcases le_total t (ev q cut) with h1|h1
    · obtain ⟨j,hj,eq⟩ := mix_ex ht.1 h1
      exact ⟨.L,j,hj,by simpa [time,left,right] using eq⟩
    · obtain ⟨j,hj,eq⟩ := mix_ex h1 ht.2
      exact ⟨.H,j,hj,by simpa [time,left,right] using eq⟩
  subst t
  have ha : 1+(d q z-K q)*line q e j ≤ p := h.support A s e hz hj p hp
  have hb : d q w * line q e j ≤ r := h.support B u e hw hj r hr
  have dw := h.dpos w
  have rp := lt_of_lt_of_le (mul_pos dw (h.line_pos e hj)) hb
  have dk := (h.dle hz).trans k1.le
  rw [← h.identity]
  apply mul_le_mul_of_nonneg_left _ sidePos.le
  apply le_of_mul_le_mul_left _ rp
  have h1 := mul_le_mul_of_nonneg_right budget dw.le
  have h2 := mul_le_mul_of_nonneg_right ord (sub_nonneg.mpr hx)
  have h3 := mul_le_mul_of_nonneg_right ha dw.le
  have h4 := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr dk)
  linarith only [h1,h2,h3,h4]

theorem Root.small (h : Root q) :
    (1+ev q cut)/2 ≤ ev q atCut*(q/2) ∧
    (K q-q/2)*ev q atCut = (1-ev q cut)/2 := by
  have t := h.sound (atCut*X - (num 1+cut)) (by decide +kernel)
  norm_num [h.ev_mul] at t
  have eq : (tenK-times 5 X)*atCut = times 5 (num 1-cut) := rfl
  have u := congrArg (ev q) eq
  norm_num [h.ev_mul] at u
  unfold K
  constructor <;> linarith

theorem Root.placeA (h : Root q) : Costs q A s2 (1/2) (ev q cut) ((1+ev q cut)/2) := by
  intro i
  have t := h.sound (times 4 (num 1+cut) - pt A s2 4 cut i) (by cases i <;> decide +kernel)
  norm_num [h.pt_ok,Z] at t
  linarith

theorem Root.placeB (h : Root q) : Costs q B s1 0 (ev q cut) (ev q atCut) := by
  intro i
  have t := h.sound (times 8 atCut - pt B s1 0 cut i) (by cases i <;> decide +kernel)
  norm_num [h.pt_ok,Z] at t
  linarith

theorem Root.attain (h : Root q) : Feasible q (target q) := by
  obtain ⟨lt,ut,rp,_,k⟩ := h.params
  have ha : d q (1/2) = q/2 := by
    unfold d
    rw [show sq q (1/2) = (q/2)^2 by unfold sq; ring, Real.sqrt_sq (by linarith [h.qpos])]
  have hb : d q 0 = 1 := by norm_num [d,sq]
  have hq : q/2 ≤ 1 := by rw [← ha]; exact h.dle (by constructor <;> norm_num)
  obtain ⟨ord,contact⟩ := h.small
  refine ⟨s2,s1,1/2,0,ev q cut,1,K q-q/2,(1+ev q cut)/2,ev q atCut,
    by constructor <;> norm_num,by constructor <;> norm_num,⟨lt.le,ut.le⟩,one_pos,le_rfl,
    by linarith,?_,h.placeA,h.placeB,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ rp
    linarith [mul_le_mul_of_nonneg_left hq rp.le]
  · rw [ha,hb,mul_one]; exact ord
  · linarith
  · rw [ha,hb,← h.identity]; ring

theorem optimum (q : ℝ) (h : Root q) : IsGreatest {v | Feasible q v} (target q) :=
  ⟨h.attain, fun _ hv => h.upper hv⟩

theorem decimal (q : ℝ) (h : Root q) :
    50395116314516816939 / 10^20 < target q ∧ target q < 50395116314516816940 / 10^20 := by
  have t := h.sound (times (10^23) (side*tenK) - num 503951163145168169390001) (by decide +kernel)
  have u := h.sound (num 503951163145168169399999 - times (10^23) (side*tenK)) (by decide +kernel)
  norm_num [h.ev_mul] at t u
  rw [← h.identity]
  unfold K
  constructor <;> linarith

#print axioms exists_root
#print axioms optimum
#print axioms decimal
end
end Pent
