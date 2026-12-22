import GrowthBW
namespace BW
noncomputable section
set_option maxHeartbeats 800000

def residual (x : ℝ) (l n : ℕ) : ℝ :=
  (x-(2*l+1)-4/((↑(n+l):ℝ)-1))*b x (n+l+1)

lemma shift {x : ℝ} {l : ℕ} (hx : 0 < x) (hl : 3 ≤ l) :
    Summable (residual x l) ∧
    D x l = (x+1-l)*b x l + ∑' n, residual x l n := by
  have hk : 2 ≤ l := by omega
  let v := fun n : ℕ => ((↑(n+(l+1)):ℝ)-(2*l-1))*b x (n+(l+1))
  let w := fun n : ℕ => x*b x (n+l)
  have hv : Summable v := ssum hx (by omega) _
  have hw : Summable w := (bsum hx hk).mul_left _
  have hz := (summable_nat_add_iff 1).mpr hw
  have he : residual x l = fun n => v n + w (n+1) - w n := by
    funext n
    have hp : (2:ℝ) ≤ ↑(n+l) := by exact_mod_cast (show 2 ≤ n+l by omega)
    have hp' : (0:ℝ) < ↑(n+l)-1 := by linarith
    dsimp [residual, v, w]
    rw [show n+(l+1)=n+l+1 by omega, show n+1+l=n+l+1 by omega, brec hx (by omega)]
    rw [Nat.cast_add (n+l), Nat.cast_one]
    field_simp
    ring
  rw [he]
  refine ⟨(hv.add hz).sub hw, ?_⟩
  rw [(hv.add hz).tsum_sub hw, hv.tsum_add hz, hw.tsum_eq_zero_add]
  unfold D bonus
  rw [if_neg (by omega : l ≠ 2), series_step hx hk]
  change _ + (∑' n, v n) - 0 = _
  simp only [show w 0 = x*b x l by simp [w]]
  ring

lemma large {l : ℕ} (hl : 28 ≤ l) :
    D (2*l+1) l < 0 ∧ 0 < D (2*l+1+1) l := by
  have hp : (28:ℝ) ≤ l := by exact_mod_cast hl
  have hn (i : ℕ) : (28:ℝ) ≤ ↑(i+l) := hp.trans (by simp)
  have hj : 3 ≤ l := by omega
  constructor
  · let x := 2*(l:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    obtain ⟨hs,he⟩ := shift hx hj
    rw [he]
    have hr (i : ℕ) : residual x l i ≤ 0 := by
      have ht : 0 < (↑(i+l):ℝ)-1 := by linarith [hn i]
      unfold residual
      rw [show x-(2*l+1)=0 by unfold x; ring, zero_sub]
      exact mul_nonpos_of_nonpos_of_nonneg (by simpa using
        (show 0 ≤ (4:ℝ)/(↑(i+l)-1) by positivity)) (bpos hx (by omega)).le
    have hu := hs.neg.le_tsum (l-1) (fun i _ => neg_nonneg.mpr (hr i))
    simp only [tsum_neg] at hu
    have hg : residual x l (l-1) = -(4/(2*(l:ℝ)-2))*b x (2*l) := by
      unfold residual
      rw [show l-1+l+1=2*l by omega, show (↑(l-1+l):ℝ)-1 = 2*l-2 by
        push_cast [Nat.cast_sub (show 1 ≤ l by omega)]; ring]
      unfold x
      ring
    change (x+1-l)*b x l + (∑' n, residual x l n) < 0
    have hv : (l+2:ℝ)*b x l < (4/(2*(l:ℝ)-2))*b x (2*l) := boundary hl
    rw [show x+1-l=l+2 by unfold x; ring]
    linarith only [hu,hg,hv]
  · let x := 2*(l:ℝ)+1+1
    have hx : 0 < x := by unfold x; positivity
    rw [(shift hx hj).2]
    apply add_pos_of_pos_of_nonneg (mul_pos (by unfold x; linarith) (bpos hx (by omega)))
    apply tsum_nonneg
    intro i
    unfold residual
    apply mul_nonneg _ (bpos hx (by omega)).le
    have ht : 0 < (↑(i+l):ℝ)-1 := by linarith [hn i]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ ht]
    linarith [hn i]
