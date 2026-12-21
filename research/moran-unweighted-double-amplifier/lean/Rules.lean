import Pair

open Finset Filter Topology
noncomputable section
namespace Moran
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

structure Net (V : Type) where
  adj : V → V → Bool
  fac : V → ℕ
  scale : ℕ

namespace Net
variable (g : Net V)
def edge (i j : V) : ℕ := if g.adj i j then 1 else 0
def deg (i : V) := ∑ j, g.edge i j
structure Valid : Prop where
  sym : ∀ i j, g.adj i j = g.adj j i
  loopless : ∀ i, g.adj i i = false
  pos : 0 < g.scale
  unit : ∀ i, g.fac i * g.deg i = g.scale

-- Every two-colouring using both colours has a crossing edge.
def Connected := ∀ x : State V, mixed x → ∃ i j, g.adj i j = true ∧ x i ≠ x j

variable (bd : Bool)
def wt (i : V) := if bd then g.fac i else g.deg i
def Q (v u : V) := g.edge v u * (if bd then g.fac u else g.fac v)
def A (i j : V) := if bd then g.wt bd j * g.Q bd j i
  else ∑ k, g.Q bd k i * g.edge k j
def q (v u : V) : ℝ := g.Q bd v u
def w (S : ℝ) (i : V) := S * g.wt bd i
def a (S : ℝ) (i j : V) := S * g.A bd i j
def bias (x : State V) (v : V) : ℝ := if bd then 0
  else (∑ u, (g.edge v u : ℝ) * bit x u) / (g.deg v : ℝ)
def rate (s : ℝ) (x : State V) (v u : V) :=
  g.q bd v u * (1+s*bit x u) / (1+s*g.bias bd x v)
def extra (s : ℝ) (x : State V) (v u : V) :=
  g.q bd v u * (bit x u - g.bias bd x v) / (1+s*g.bias bd x v)
def rho (r : ℝ) := Avg (fixProb (g.rate bd (r-1)))

variable {g}
theorem Valid.fpos (hg : g.Valid) (v : V) : 0 < g.fac v :=
  Nat.pos_of_ne_zero fun e => by have := hg.unit v; rw [e,zero_mul] at this; exact hg.pos.ne this
theorem Valid.dpos (hg : g.Valid) (v : V) : 0 < g.deg v :=
  Nat.pos_of_ne_zero fun e => by have := hg.unit v; rw [e,mul_zero] at this; exact hg.pos.ne this

theorem balance (hg : g.Valid) (S : ℝ) (i j : V) :
    g.w bd S i * g.q bd i j = g.w bd S j * g.q bd j i := by
  have ie : g.edge j i = g.edge i j := by rw [edge,edge,hg.sym j i]
  cases bd
  · simp only [w,wt,q,Q, Bool.false_eq_true, if_false, ie]
    have e : (g.fac i : ℝ) * g.deg i = (g.fac j : ℝ) * g.deg j := by
      exact_mod_cast (hg.unit i).trans (hg.unit j).symm
    push_cast
    linear_combination S * (g.edge i j : ℝ) * e
  · simp only [w,wt,q,Q,if_true,ie]
    push_cast
    ring

lemma good (hg : g.Valid) {s : ℝ} (hs : 0 < s) : Good (g.rate bd s) := by
  have bp (x : State V) (i : V) : 0 ≤ bit x i := by unfold bit; split <;> simp
  have dp (x : State V) (v : V) : 0 < 1 + s*g.bias bd x v := by
    have a : 0 ≤ g.bias bd x v := by
      unfold bias
      split
      · exact le_rfl
      · exact div_nonneg (sum_nonneg fun u _ => mul_nonneg (by positivity) (bp x u))
          (by positivity)
    positivity
  have nn (x : State V) (v u : V) : 0 ≤ g.rate bd s x v u := by
    have := bp x u
    exact div_nonneg (by unfold q; positivity) (dp x v).le
  refine ⟨nn,fun x => ?_⟩
  apply sum_pos _ univ_nonempty
  intro v _
  obtain ⟨u,hu⟩ : ∃ u, g.adj v u = true := by
    by_contra! n
    have hh := hg.dpos v
    simp [deg,edge,n] at hh
  refine sum_pos' (fun u _ => nn x v u) ⟨u,mem_univ _,?_⟩
  have := bp x u
  have posQ : 0 < g.q bd v u := by
    simp [q,Q,edge,hu]
    split <;> exact_mod_cast hg.fpos _
  exact div_pos (by positivity) (dp x v)

lemma bit_id (x : State V) (u v : V) :
    bit x u * (bit x u - bit x v) = X x u v := by
  cases e : x u <;> simp [bit,X,e]

lemma source (hg : g.Valid) (S : ℝ) (x : State V) :
    drift (g.extra bd 0) (F (g.w bd S)) x = H (g.a bd S) x := by
  cases bd
  · have e (v : V) : (∑ u, g.q false v u * (bit x u - g.bias false x v)) = 0 := by
      have dp : (g.deg v : ℝ) ≠ 0 := by exact_mod_cast (hg.dpos v).ne'
      simp only [q,Q,Bool.false_eq_true,if_false,Nat.cast_mul]
      simp_rw [mul_comm (g.edge v _ : ℝ) (g.fac v : ℝ), mul_assoc]
      rw [← mul_sum]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [← Nat.cast_sum, ← mul_sub]
      change (g.fac v : ℝ) * (_ - (g.deg v : ℝ) * _) = 0
      simp [bias, mul_div_cancel₀ _ dp]
    have t (v : V) : (∑ u, g.extra false 0 x v u *
        (F (g.w false S) (move x v u) - F (g.w false S) x)) =
        ∑ i, ∑ j, S * (g.Q false v i : ℝ) * (g.edge v j : ℝ) * X x i j := by
      have p : (∑ j, (g.edge v j : ℝ) * (1 - bit x j)) =
          (g.deg v : ℝ) * (1 - g.bias false x v) := by
        simp only [bias,Bool.false_eq_true,if_false,mul_sub,mul_one,sum_sub_distrib]
        rw [← Nat.cast_sum, mul_div_cancel₀ _ (by exact_mod_cast (hg.dpos v).ne')]
        rfl
      conv_rhs => rw [← sub_zero (∑ i, ∑ j, _), ← mul_zero (g.w false S v * bit x v), ← e v, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have y : (∑ j, S * (g.Q false v i : ℝ) * (g.edge v j : ℝ) * X x i j) =
          S * g.q false v i * bit x i * ((g.deg v : ℝ) * (1 - g.bias false x v)) := by
        rw [← p, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        unfold X q
        ring
      rw [y, dF]
      simp only [extra,zero_mul,add_zero,div_one,w,wt,Bool.false_eq_true,if_false]
      cases hi : x i <;> simp only [bit,hi,if_true,Bool.false_eq_true,if_false] <;> ring
    simp only [drift,t,H,a,A,Bool.false_eq_true,if_false,Nat.cast_sum,Nat.cast_mul,
      mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    ring
  · unfold drift H
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [dF, show X x i j = _ from (bit_id x i j).symm]
    simp [extra,bias,q,w,a,A]
    ring
end Net
end Moran
