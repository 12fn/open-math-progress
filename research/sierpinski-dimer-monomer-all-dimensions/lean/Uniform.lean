import Strict
import Rate
open Filter Topology Real
namespace Gasket
noncomputable section

/-- The output of the analytic estimate for one triple, after dividing
the three transformed integrals by their common zeroth moment. -/
def PairEstimate (n x y z : ℝ) : Prop :=
  ∃ r l t b Q : ℝ, 0 < l ∧ b < 0 ∧ t^2-b ≤ Q ∧
    n^2 * l^2 * Q < (r+l*t)^2 ∧
    y = x * (r+l*t) ∧ z = x * (r^2 + 2*r*l*t + l^2*b)

lemma local_drop {n x y z : ℝ} (hx : 0 < x) (h : PairEstimate n x y z) :
    x*z < y*y ∧ n^2*(y*y-x*z) < y*y := by
  obtain ⟨r,l,t,b,Q,hl,hb,ht,hq,rfl,rfl⟩ := h
  have id : (x*(r+l*t))*(x*(r+l*t))-x*(x*(r^2+2*r*l*t+l^2*b)) =
      x^2 * (l^2 * (t^2-b)) := by ring
  constructor
  · apply sub_pos.mp
    rw [id]
    have hp : 0 < t^2-b := sub_pos.mpr (lt_of_lt_of_le hb (sq_nonneg t))
    positivity
  · rw [id]
    have est := (mul_le_mul_of_nonneg_left ht (show 0 ≤ n^2*l^2 by positivity)).trans_lt hq
    linarith only [mul_lt_mul_of_pos_left est (sq_pos_of_pos hx)]

variable {N : ℕ} {v : Row}

def Analytic (N : ℕ) (v : Row) : Prop :=
  (∀ k ≤ N, 0 < v k) ∧
  ∀ k, k+2 ≤ N → PairEstimate N (v k) (v (k+1)) (v (k+2))

lemma start_uniform (hn : 2 ≤ N) (hv : Analytic N v) :
    Strict N v ∧ spreadRatio N v ≤ 1/4 := by
  have h : 0 < N := by omega
  have hp : 0 < (N:ℝ) := by positivity
  have drop (k : ℕ) (hk : k+2 ≤ N) := local_drop (hv.1 k (by omega)) (hv.2 k hk)
  have lc : LC N v := ⟨hv.1,fun k hk => (drop k hk).1.le⟩
  refine ⟨⟨lc,(drop 0 hn).1⟩,?_⟩
  let r := ratio N v
  have a0 : r 0 = alpha v := ratio_eq _ h
  have step (k : ℕ) (hk : k+2 ≤ N) :
      (N:ℝ)^2*(r k - r (k+1)) ≤ alpha v := by
    have big : r k ≤ alpha v := (ratio_anti lc (Nat.zero_le k)).trans_eq a0
    apply le_trans _ big
    unfold r
    rw [ratio_eq _ (by omega),ratio_eq _ (by omega)]
    have x := hv.1 k (by omega)
    have y := hv.1 (k+1) (by omega)
    field_simp
    linarith only [(drop k hk).2]
  have chain (k : ℕ) (hk : k < N) :
      (N:ℝ)^2*(alpha v - r k) ≤ k*alpha v := by
    induction k with
    | zero => simp [a0]
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith only [ih (by omega),step k hk]
  have g : r (N-1) = gamma N v := by
    unfold r gamma
    rw [ratio_eq _ (by omega),Nat.sub_add_cancel h]
  have fin := chain (N-1) (by omega)
  rw [g,Nat.cast_sub h,Nat.cast_one] at fin
  have pos := pos_g lc
  have e : (N-1:ℝ)*(alpha v - gamma N v) ≤ gamma N v := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [fin,pos_a h lc]
  unfold spreadRatio
  rw [div_le_iff₀ (by positivity)]
  linarith only [e]

/-- Conditional only on the input to the recursion. The analytic branch
is used at N >= 20 and the finite branch at 3 <= N <= 19. -/
theorem all_stages (hn : 3 ≤ N)
    (hv : Analytic N v ∨ (Strict N v ∧ spreadRatio N v ≤ 1/4)) :
    let w := stages N v
    ∃ z : ℝ, Tendsto (fun n => log (total N (w n)) /
        ((N:ℝ)/2 * ((N:ℝ)^(n+1) + 1))) atTop (𝓝 z) ∧
      ∀ m : ℕ, 1 ≤ m →
      let u := w (m-1)
      (2*log (u 0) + N*log (1+2*(u N / u (N-1)))) / (N:ℝ)^(m+1) < z ∧
      z < (2*log (u 0) + N*log (1+2*(u 1 / u 0))) / (N:ℝ)^(m+1) ∧
      upper N v (m-1) - lower N v (m-1) ≤
      4*(1/4:ℝ)^(2^(m-1)) / ((N-1:ℝ)*N^m) := by
  obtain ⟨hs,hq⟩ := hv.elim (start_uniform (by omega)) id
  refine ⟨_,converge (by omega) hs.1,?_⟩
  intro m hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have e := strict_sandwich (by omega) hs n
  exact ⟨e.1,e.2,gap (by omega) hs.1 hq n⟩

#print axioms local_drop
#print axioms start_uniform
#print axioms all_stages
end
end Gasket
