import Entropy
open Allocation Real Finset
noncomputable section
namespace Gasket
variable {N : ℕ} {v : Row}

lemma moment (h : 0 < N) (hv : LC N v) (k : ℕ) (hk : k+2 ≤ N)
    {c : ℝ} (hc : c = gamma N v ∨ c = alpha v) :
    c * glue N v (k+1) + c * glue N v (k+1) ≤
    glue N v (k+2) + c^2 * glue N v k := by
  let T := initial N k
  let i : Site N := ⟨k,by omega⟩
  let j : Site N := ⟨k+1,by omega⟩
  have hij : i < j := by simp [i,j,Fin.lt_def]
  have hi : i ∉ T := by simp [T,i,initial]
  have hj : j ∉ T := by simp [T,j,initial]
  have hj' : j ∉ insert i T := by simp [hj,hij.ne']
  have ht : T.card = k := initial_card _ (by omega)
  let a := liftRow N v
  let f := weight a T
  have eq (U : Pattern N) : Z (pairs N) (weight a U) = glue N v U.card :=
    (glue_eq _ _).symm.trans (glue_lift hv _).symm
  have si (x) : S i f x = ratio N v (x i) * f x := by simpa [hi] using lift_shift (v := v) T i x
  have sj (x) : S j f x = ratio N v (x j) * f x := by simpa [hj] using lift_shift (v := v) T j x
  have sb (x) : S j (S i f) x = ratio N v (x i) * (ratio N v (x j) * f x) := by
    change S i f (bump j x) = _
    rw [si,bump_ne hij.ne']
    exact congrArg _ (sj x)
  have r (n : ℕ) : gamma N v ≤ ratio N v n ∧ ratio N v n ≤ alpha v := by
    have hh : ratio N v (N-1) = gamma N v := by
      unfold gamma
      rw [ratio_eq _ (by omega), Nat.sub_add_cancel h]
    have e : ratio N v (min n (N-1)) = ratio N v n := by simp [ratio]
    rw [← hh,show alpha v = ratio N v 0 from (ratio_eq _ h).symm]
    exact ⟨(ratio_anti hv (min_le_right _ _)).trans_eq e,ratio_anti hv (Nat.zero_le n)⟩
  have e : Z (pairs N) (c • S i f + c • S j f) ≤ Z (pairs N) (S j (S i f) + (c^2) • f) := by
    apply zmono
    intro x _
    have ep : 0 ≤ (ratio N v (x i)-c)*(ratio N v (x j)-c) := by
      rcases hc with rfl|rfl
      · exact mul_nonneg (sub_nonneg.mpr (r _).1) (sub_nonneg.mpr (r _).1)
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (r _).2) (sub_nonpos.mpr (r _).2)
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sb,si,sj]
    have pos : 0 < f x := (good_weight h hv T).1 x
    linarith only [mul_nonneg ep pos.le]
  unfold f at e
  rw [zadd,zadd,zscale,zscale,zscale,← insert_eq _ hi,← insert_eq _ hj',← insert_eq _ hj,
      eq,eq,eq,eq,card_insert_of_notMem hj',card_insert_of_notMem hi,card_insert_of_notMem hj,ht] at e
  exact e

lemma quad {b x y g a : ℝ} (hb : 0 < b) (hx : 0 < x) (hg : 0 < g)
    (hl : g ≤ x / b) (hu : x / b ≤ a)
    (eg : g*x + g*x ≤ y+g^2*b) (ea : a*x + a*x ≤ y+a^2*b) :
    x/b - y/x ≤ (a-g)^2 / (4*g) := by
  have e : 4*(x^2 - b*y) ≤ (a-g)^2*b^2 := by
    rw [le_div_iff₀ hb] at hl
    rw [div_le_iff₀ hb] at hu
    rcases le_total (x-g*b) (a*b-x) with h|h
    · have he : 2*(x-g*b) ≤ (a-g)*b := by linarith
      have sq := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(x-g*b)) he 2
      linarith only [sq,mul_le_mul_of_nonneg_left eg hb.le]
    · have he : 2*(a*b-x) ≤ (a-g)*b := by linarith
      have sq := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(a*b-x)) he 2
      linarith only [sq,mul_le_mul_of_nonneg_left ea hb.le]
  rw [le_div_iff₀ hb] at hl
  field_simp
  linarith only [mul_le_mul_of_nonneg_left e hg.le,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (a-g)^2*b by positivity)]

lemma spread (h : 0 < N) (hv : LC N v) :
    alpha (glue N v) - gamma N (glue N v) ≤ (N-1:ℝ)*(alpha v - gamma N v)^2 / (4*gamma N v) := by
  let u := glue N v
  let r := fun k => u (k+1) / u k
  let D := (alpha v - gamma N v)^2 / (4 * gamma N v)
  have e (k : ℕ) (hk : k < N) : r 0 - r k ≤ (k:ℝ)*D := by
    induction k with
    | zero => simp
    | succ k ih =>
      have est : r k - r (k+1) ≤ D :=
        quad (glue_pos h hv _) (glue_pos h hv _) (pos_g hv)
          (nested h hv k (by omega)).1 (nested h hv k (by omega)).2
          (moment h hv k hk (.inl rfl)) (moment h hv k hk (.inr rfl))
      rw [Nat.cast_succ,add_mul,one_mul]
      exact le_trans (le_of_eq (by ring : r 0 - r (k+1) = r 0 - r k + (r k - r (k+1))))
        (add_le_add (ih (by omega)) est)
  have hh := e (N-1) (by omega)
  have eq : r (N-1) = gamma N u := by unfold r gamma; rw [Nat.sub_add_cancel h]
  rwa [eq,Nat.cast_sub h,Nat.cast_one,show D = _ from rfl,← mul_div_assoc] at hh

def spreadRatio (N : ℕ) (v : Row) := (N-1:ℝ)*(alpha v - gamma N v) / (4 * gamma N v)

lemma squaring (h : 1 < N) (hv : LC N v) :
    spreadRatio N (glue N v) ≤ (spreadRatio N v)^2 := by
  have hn : 0 < N := by omega
  have hh : (0:ℝ) < N-1 := sub_pos.mpr (by exact_mod_cast h)
  have g := pos_g hv
  have l := glue_lc hn hv
  have d := sub_nonneg.mpr (g_le_a hn l)
  have pos := pos_g l
  unfold spreadRatio
  apply le_trans (b := (N-1:ℝ)*(alpha (glue N v) - gamma N (glue N v)) / (4 * gamma N v))
  · exact div_le_div_of_nonneg_left (mul_nonneg hh.le d) (by positivity)
      (mul_le_mul_of_nonneg_left (next_g hn hv) (by norm_num))
  · have e := mul_le_mul_of_nonneg_left (spread hn hv) hh.le
    apply le_trans (div_le_div_of_nonneg_right e (show 0 ≤ 4 * gamma N v by positivity))
    exact le_of_eq (by ring)

lemma fast (h : 1 < N) (hv : LC N v) (hb : spreadRatio N v ≤ 1/4) (n : ℕ) :
    spreadRatio N (stages N v n) ≤ (1/4:ℝ)^(2^n) := by
  induction n with
  | zero => simpa [stages] using hb
  | succ n ih =>
    have hn : 0 < N := by omega
    have hh : (0:ℝ) < N-1 := sub_pos.mpr (by exact_mod_cast h)
    have hw := all_lc hn hv n
    have g := pos_g hw
    have d := sub_nonneg.mpr (g_le_a hn hw)
    have hp : 0 ≤ spreadRatio N (stages N v n) :=
      div_nonneg (mul_nonneg hh.le d) (by positivity)
    rw [pow_succ 2, pow_mul]
    exact (squaring h hw).trans (pow_le_pow_left₀ hp ih 2)

theorem gap (h : 1 < N) (hv : LC N v) (hb : spreadRatio N v ≤ 1/4) (n : ℕ) :
    upper N v n - lower N v n ≤ 4*(1/4:ℝ)^(2^n) / ((N-1:ℝ)*N^(n+1)) := by
  have hn : 0 < N := by omega
  have hh : (0:ℝ) < N-1 := sub_pos.mpr (by exact_mod_cast h)
  have hN : (0:ℝ) < N := by positivity
  have hw := all_lc hn hv n
  let w := stages N v n
  let a := alpha w
  let g := gamma N w
  have hg : 0 < g := pos_g hw
  have ha : 0 < a := pos_a hn hw
  have ag : g ≤ a := g_le_a hn hw
  have hl : log (1+2*a) - log (1+2*g) ≤ (a-g)/g := by
    rw [← log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  have q : log (1+2*a) - log (1+2*g) ≤ 4*(1/4:ℝ)^(2^n)/(N-1:ℝ) := by
    apply hl.trans
    have hf : (N-1:ℝ)*(a-g)/(4*g) ≤ (1/4:ℝ)^(2^n) := fast h hv hb n
    field_simp at hf ⊢
    linarith
  unfold upper lower endpoint
  rw [← sub_div,add_sub_add_left_eq_sub,← mul_sub,pow_succ _ (n+1)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left q hN.le)
    (by positivity : (0:ℝ) ≤ (N:ℝ)^(n+1)*N))
  exact le_of_eq (by field_simp)

#print axioms gap
end Gasket
