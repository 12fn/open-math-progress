
end Cycle

def cost (b n : ℕ) := 20+11*(n-(b+1))+K b n*B b
def Bounded (b n W k z : ℕ) := ∀ t, b < t → t ≤ n → G b t ≤ k → W*H t ≤ z*X b

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem new_anchor {i j Q W : ℕ}
    (hw : W*cost b n ≤ X b) (hq : Q ≤ W)
    (hi : b < i) (hij : i < j) (hj : j < n) (hgj : X b ≤ Q*g j) :
    g i ≤ (Q+1) * (H j + 10 - H (i+1)) := by
  have hs := (h.hstep hi (hij.trans hj)).1
  have he : H j + 10 - H (i+1) = H j - (H i + g i) := by omega
  have hp := h.pos_g (hi.trans hij) hj
  have hqpos : 0 < Q := by
    by_contra! hu
    rw [show Q=0 by omega, zero_mul] at hgj
    unfold X at hgj
    omega
  have hm := Nat.le_of_mul_le_mul_left
    (((Nat.mul_le_mul_right (cost b n) hq).trans hw).trans hgj) hqpos
  have hc : X i ≤ g j * (Q+1) := by
    rw [mul_add, mul_one, mul_comm (g j)]
    unfold cost X at *
    omega
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [mul_comm (g j) (g i), ← mul_assoc]
  exact (h.separation hi hij hj).trans (Nat.mul_le_mul_right _ hc)


set_option maxHeartbeats 600000 in
theorem anchor_back {u j Q W : ℕ}
    (hw : W*cost b n ≤ X b) (hq : Q ≤ W)
    (hu : b < u) (huj : u ≤ j) (hj : j < n) (hgj : X b ≤ Q*g j) :
    H j + 10 - H u ≤ (Q+2)^(L b j - L b u) *
      (10+11*(j-u)+(J j-J u)*B b) := by
  induction huj using Nat.decreasingInduction with
  | self => simp
  | of_succ i hi ih =>
    specialize ih (by omega)
    have hs := (h.hstep hu (hi.trans hj)).1
    have hm := h.new_anchor hw hq hu hi hj hgj
    have hji := jmono (show i+1 ≤ j by omega)
    have hli := mono_L b (show i+1 ≤ j by omega)
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    have ht := Nat.one_le_pow (L b j - L b (i+1)) (Q+2) (by omega)
    by_cases hg : B b < g i
    · have hle : H j+10-H i ≤ (Q+2)*(H j+10-H (i+1))+10 := by
        rw [show Q+2 = Q+1+1 by omega, Nat.add_mul, one_mul]
        omega
      have he : L b j - L b i = L b j - L b (i+1) + 1 := by
        rw [L, if_pos hg] at hli ⊢
        omega
      rw [he, pow_succ']
      have ht' : 1 ≤ (Q+2) * (Q+2)^(L b j - L b (i+1)) := by
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hh := Nat.mul_le_mul_right (B b) (Nat.sub_le_sub_left (jmono (show i ≤ i+1 by omega)) (J j))
      have hd : (10+11*(j-(i+1))+(J j-J (i+1))*B b)+10 ≤ 10+11*(j-i)+(J j-J i)*B b := by omega
      apply hle.trans
      apply le_trans _ (Nat.mul_le_mul_left _ hd)
      rw [Nat.mul_add, mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (by omega)
    · rw [show L b j-L b i = L b j-L b (i+1) by rw [L, if_neg hg, Nat.add_zero]]
      have hd : (10+11*(j-(i+1))+(J j-J (i+1))*B b)+(g i+10) ≤
          10+11*(j-i)+(J j-J i)*B b := by
        by_cases hc : 1 < g i
        · rw [show J j-J i = J j-J (i+1)+1 by rw [J, if_pos hc] at hji ⊢; omega,
              Nat.add_mul, one_mul]
          omega
        · rw [J, if_neg hc, Nat.add_zero (J i)]; omega
      apply le_trans _ (Nat.mul_le_mul_left _ hd)
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_right (g i+10) ht
      omega




omit h in
theorem cost_interval {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    20+11*(v-u)+(J v-J u)*B b ≤ cost b n := by
  have hv' := jmono hv
  have hu' := jmono (show b+1 ≤ u from hu)
  have hsub : J v-J u ≤ K b n := by unfold K; omega
  have := Nat.mul_le_mul_right (B b) hsub
  unfold cost
  omega

theorem end_bound {u t Q W S m : ℕ} (hw : W*cost b n ≤ X b)
    (hp : 0 < Q) (hs : W ≤ Q*S)
    (hu : b < u) (hut : u ≤ t) (ht : t ≤ n) (hl : L b t-L b u ≤ m)
    (hn : ∀ i, u ≤ i → i < t → ¬ Heavy b Q 1 i) :
    W*(H t+20) ≤ W*H u + (1+m*S)*X b := by
  have hc := cost_interval hu hut ht
  have hd := h.heavy_no_large hu hut ht hn
  rw [pow_one] at hd
  have he : Q*(H t+20) ≤ Q*(H u + cost b n)+m*X b := by
    nlinarith only [hd, Nat.mul_le_mul_left Q hc, Nat.mul_le_mul_right (X b) hl]
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = W*(Q*(H t+20)) := by ring
    _ ≤ W*(Q*(H u + cost b n)+m*X b) := Nat.mul_le_mul_left _ he
    _ = Q*(W*H u) + Q*(W*cost b n) + W*(m*X b) := by ring
    _ ≤ Q*(W*H u) + Q*X b + Q*S*(m*X b) := Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left Q hw) _) (Nat.mul_le_mul_right _ hs)
    _ = _ := by ring

omit h in
theorem split_at_count {r m : ℕ} (hn : b+1 ≤ n) (hr : G b n ≤ r+m) :
    ∃ t, b+1 ≤ t ∧ t ≤ n ∧ G b t ≤ r ∧ L b n - L b t ≤ m := by
  let f := fun t => L b t ≤ L b (b+1) + r
  let t := Nat.findGreatest f n
  have hs : f (b+1) := Nat.le_add_right _ _
  have ht : b+1 ≤ t := Nat.le_findGreatest hn hs
  have htn : t ≤ n := Nat.findGreatest_le _
  have hlt : L b t ≤ L b (b+1) + r := Nat.findGreatest_spec (P := f) hn hs
  unfold G at *
  refine ⟨t, ht, htn, by omega, ?_⟩
  by_cases he : t = n
  · rw [he, Nat.sub_self]; omega
  have hx : ¬ f (t+1) := Nat.findGreatest_is_greatest (P := f) (Nat.lt_succ_self t) (by omega)
  unfold f at hx
  rw [L] at hx
  split at hx <;> omega


theorem interior_bound {u j Q W m : ℕ} (hw : W*cost b n ≤ X b) (hq : Q ≤ W)
    (hu : b < u) (huj : u ≤ j) (hj : j < n) (hl : L b j-L b u < m)
    (hg : Heavy b Q 1 j) :
    W*H (j+1) ≤ 2*(W*H u) + 2*(Q+2)^(m-1)*X b := by
  have hgj := hg.2
  rw [pow_one] at hgj
  have hh := h.anchor_back hw hq hu huj hj hgj
  have hc := cost_interval hu huj hj.le
  have h1 := hh.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by omega : 0 < Q+2) (show L b j-L b u ≤ m-1 by omega))
    (show 10+11*(j-u)+(J j-J u)*B b ≤ cost b n by omega))
  have hs := h.hstep (hu.trans_le huj) hj
  have h2 : H (j+1) ≤ 2*H u + 2*(Q+2)^(m-1)*cost b n := by
    rw [mul_assoc 2]; omega
  refine (Nat.mul_le_mul_left W h2).trans ?_
  rw [Nat.mul_add, mul_left_comm W 2, mul_left_comm W _ (cost b n)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _


theorem heavy_group {k z W : ℕ} (c : Bounded b n W k z) (hw : W*cost b n ≤ X b)
    (m Q S E : ℕ) (hp : 0 < Q) (hq : Q ≤ W) (hs : W ≤ Q*S)
    (he : 2*(Q+2)^(m-1)+1+m*S ≤ E) : Bounded b n W (k+m) (2*z+E) := by
  classical
  intro t ht htn hgt
  obtain ⟨u,hu,hut,hgu,hlu⟩ := split_at_count ht hgt
  have hzu := c u hu (hut.trans htn) hgu
  have hfin : ∃ i, u ≤ i ∧ i ≤ t ∧ W*H i ≤ 2*(W*H u)+2*(Q+2)^(m-1)*X b ∧
      ∀ j, i ≤ j → j < t → ¬ Heavy b Q 1 j := by
    by_cases hex : ∃ j, u ≤ j ∧ j < t ∧ Heavy b Q 1 j
    · obtain ⟨v,hv,hvt,hgv⟩ := hex
      let j := Nat.findGreatest (Heavy b Q 1) (t-1)
      have huv : v ≤ j := Nat.le_findGreatest (show v ≤ t-1 by omega) hgv
      have hj : j ≤ t-1 := Nat.findGreatest_le _
      have hgj : Heavy b Q 1 j := Nat.findGreatest_spec (P := Heavy b Q 1)
        (show v ≤ t-1 by omega) hgv
      have hl := mono_L b (show j+1 ≤ t by omega)
      rw [L, if_pos hgj.1] at hl
      have hlu' := mono_L b (hv.trans huv)
      refine ⟨j+1, by omega, by omega,
        h.interior_bound hw hq hu (hv.trans huv) (by omega) (by omega) hgj, ?_⟩
      exact fun i hi hit => Nat.findGreatest_is_greatest (P := Heavy b Q 1) hi (by omega)
    · exact ⟨u, le_rfl, hut, by omega, fun j hju hjt hj => hex ⟨j,hju,hjt,hj⟩⟩
  obtain ⟨i,hui,hit,hwi,hni⟩ := hfin
  have hl := mono_L b hui
  have hend := h.end_bound (m := m) hw hp hs (hu.trans hui) hit htn (by omega) hni
  have hh := Nat.mul_le_mul_right (X b) he
  rw [Nat.add_mul, Nat.add_mul, one_mul] at hh
  rw [Nat.mul_add, Nat.add_mul, one_mul] at hend
  rw [Nat.add_mul, mul_assoc]
  omega


theorem start_group {W : ℕ} (hw : W*cost b n ≤ X b) : Bounded b n W 0 1 := by
  intro t ht htn hg
  have hnone : ∀ i, b+1 ≤ i → i < t → ¬ Heavy b 1 1 i := by
    intro i hi hit he
    have := mono_L b hi
    have hl := mono_L b (show i+1 ≤ t from hit)
    rw [L, if_pos he.1] at hl
    unfold G at hg
    omega
  have hs := h.end_bound hw (by decide : 0 < 1) (Nat.le_refl W |>.trans (one_mul W).symm.le)
    (show b < b+1 by omega) ht htn hg hnone
  rw [show H (b+1) = 10 by rw [H, reset h.pos h.start]; unfold X; omega] at hs
  rw [Nat.mul_add, zero_mul, Nat.add_zero, one_mul] at hs
  rw [one_mul]
  omega

theorem finish_group {W k z : ℕ} (c : Bounded b n W k z) (hz : z < W) :
    k < G b n := by
  by_contra! hle
  have hh := c n h.lt le_rfl hle
  have hx : X b ≤ H n := by
    rw [H, h.stop]
    have := h.lt
    unfold X
    omega
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hz (show 0 < X b by unfold X; omega)))
    ((Nat.mul_le_mul_left W hx).trans hh)


theorem cost_bound (hc : ¬ (X n).Prime) :
    cost b n ≤ (12*K b n+31)*B b := by
  have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  unfold cost
  nlinarith only [ht,hb]

theorem scale_cost {W : ℕ} (hc : ¬ (X n).Prime)
    (hs : 12*(W*(12*K b n+31))^2 ≤ X b) : W * cost b n ≤ X b := by
  have hb : 10 ≤ X b := by have := h.pos; unfold X; omega
  apply (Nat.mul_le_mul_left W (h.cost_bound hc)).trans
  rw [← mul_assoc]
  have hsq : B b ^ 2 ≤ 12 * X b :=
    by rw [sq]; exact (Nat.sqrt_le _).trans (by omega)
  have hh := Nat.mul_le_mul hs hsq
  by_contra! hbad
  nlinarith only [hh, Nat.mul_lt_mul_of_lt_of_lt hbad hbad]
end Cycle


