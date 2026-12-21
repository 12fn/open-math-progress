import Rules
open Finset Filter Topology
noncomputable section
namespace Moran.Net
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (g : Net V) (bd : Bool) (S : ℝ) (h : Mat V)

def slopeDrift (s : ℝ) (x : State V) :=
  drift (g.extra bd s) (F (g.w bd S)) x + drift (g.rate bd s) (H h) x

def candidate (s : ℝ) (x : State V) :=
  (F (g.w bd S) x + s * H h x) / ∑ i, g.w bd S i

structure Cert (z : ℝ) : Prop where
  valid : g.Valid
  pos : 0 < S
  diag : ∀ i, h i i = 0
  sym : ∀ i j, h i j = h j i
  strict : ∀ i j, i ≠ j → 0 < z * E (g.q bd) h (g.a bd S) i j

variable {g bd S h} {z : ℝ}
namespace Cert
variable (c : g.Cert bd S h z)
include c

lemma Wpos : 0 < ∑ i, g.w bd S i := by
  apply sum_pos _ univ_nonempty
  intro i _
  apply mul_pos c.pos
  apply Nat.cast_pos.mpr
  unfold wt
  split
  · exact c.valid.fpos i
  · exact c.valid.dpos i

lemma atZero (x : State V) (mx : mixed x) : 0 < z * g.slopeDrift bd S h 0 x := by
  have e : g.rate bd 0 = (fun _ => g.q bd) := by
    funext y v u
    simp [rate]
  rw [slopeDrift, source bd c.valid, e, pair_eq _ _ _ c.diag c.sym]
  exact strict_pair _ _ _ mx c.strict

lemma connected : g.Connected := by
  intro x m
  by_contra! n
  have mz (i j : V) (a : g.adj i j = true) : move x i j = x := by
    simp [move, ← n i j a]
  have zero (R : Rates V) (f : State V → ℝ)
      (zr : ∀ i j, g.adj i j = false → R x i j = 0) : drift R f x = 0 := by
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      cases e : g.adj i j
      · simp [zr i j e]
      · simp [mz i j e]
  have u := c.atZero x m
  rw [slopeDrift, zero _ _ (by intros; simp_all only [extra,q,Q,edge]; aesop),
      zero _ _ (by intros; simp_all only [rate,q,Q,edge]; aesop)] at u
  simp at u

lemma factor {s : ℝ} (hs : 0 < s) (x : State V) :
    drift (g.rate bd s) (g.candidate bd S h s) x =
      s * g.slopeDrift bd S h s x / ∑ i, g.w bd S i := by
  have eq (v u : V) : g.rate bd s x v u = g.q bd v u + s * g.extra bd s x v u := by
    have b : 0 ≤ g.bias bd x v := by
      unfold bias
      split
      · exact le_rfl
      · apply div_nonneg _ (by positivity)
        exact sum_nonneg fun i _ => mul_nonneg (by positivity)
          (by unfold bit; split <;> simp)
    have den : 1+s*g.bias bd x v ≠ 0 := by positivity
    unfold rate extra
    field_simp
    ring
  conv_rhs => rw [← zero_add (s * _), ← stationary (g.q bd) (g.w bd S)
    (balance bd c.valid S) x]
  simp only [slopeDrift, drift, candidate, ← sub_div, ← mul_div_assoc,
    mul_add, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [eq v u]
  ring

lemma local_bound :
    ∀ᶠ s : ℝ in 𝓝 0, 0 < s →
    z * ((1+s*((∑ i, ∑ j, h i j)/(∑ i, g.w bd S i))) / Fintype.card V) ≤
      z * g.rho bd (1+s) := by
  have eventual : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x, mixed x → 0 < z * g.slopeDrift bd S h s x := by
    rw [eventually_all]
    intro x
    by_cases m : mixed x
    · have hc : ContinuousAt (fun s => z * g.slopeDrift bd S h s x) 0 := by
        unfold slopeDrift drift extra rate
        fun_prop (disch := norm_num)
      filter_upwards [hc.eventually (lt_mem_nhds (c.atZero x m))] with s h₁
      exact fun _ => h₁
    · exact Eventually.of_forall fun _ h₁ => (m h₁).elim
  filter_upwards [eventual] with s localPos
  intro hs
  have lim (x : State V) : z * g.candidate bd S h s x ≤
      z * fixProb (g.rate bd s) x := by
    apply compareDrift (good bd c.valid hs)
    · intro b
      cases b
      · simp [candidate,F,H,X,bit]
      · simp [candidate,F,H,X,bit,c.Wpos.ne']
    · intro y my
      rw [c.factor hs, ← mul_div_assoc, mul_left_comm]
      exact div_pos (mul_pos hs (localPos y my)) c.Wpos
  have ev : Avg (g.candidate bd S h s) =
      (1+s*((∑ i, ∑ j, h i j)/(∑ i, g.w bd S i))) / Fintype.card V := by
    unfold Avg candidate
    rw [← sum_div,seeds _ h c.diag,add_div,div_self c.Wpos.ne',
      mul_div_assoc]
  rw [← ev,rho,add_sub_cancel_left]
  simp only [Avg, ← mul_div_assoc, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => lim (seed i)) (by positivity)
end Cert

theorem amplify {k : Net V} {S' : ℝ} {h' : Mat V}
    (lo : g.Cert bd S h 1) (hi : k.Cert bd S' h' (-1))
    (gap : (∑ i, ∑ j, h' i j)/(∑ i, k.w bd S' i) < (∑ i, ∑ j, h i j)/(∑ i, g.w bd S i)) :
    ∀ᶠ r : ℝ in 𝓝 1, 1 < r → k.rho bd r < g.rho bd r := by
  have t : Tendsto (fun r : ℝ => r-1) (𝓝 1) (𝓝 0) := by
    simpa using (continuousAt_id (x := (1:ℝ))).sub_const 1
  filter_upwards [t.eventually lo.local_bound,t.eventually hi.local_bound] with r l u
  intro hr
  specialize l (sub_pos.mpr hr)
  specialize u (sub_pos.mpr hr)
  simp only [add_sub_cancel,one_mul,neg_one_mul,neg_le_neg_iff] at l u
  exact u.trans_lt ((div_lt_div_of_pos_right
    (add_lt_add_right (mul_lt_mul_of_pos_left gap (sub_pos.mpr hr)) 1)
    (by positivity : (0:ℝ) < Fintype.card V)).trans_le l)
end Moran.Net
