import Gasket
open Allocation Filter Topology Finset Real
noncomputable section
namespace Gasket
variable {N : ℕ} {v : Row}
lemma pos_a (h : 0 < N) (hv : LC N v) : 0 < alpha v :=
  div_pos (hv.1 _ h) (hv.1 0 (Nat.zero_le _))
lemma pos_g (hv : LC N v) : 0 < gamma N v :=
  div_pos (hv.1 _ le_rfl) (hv.1 _ (by omega))

lemma nested (h : 0 < N) (hv : LC N v) (k : ℕ) (hk : k < N) :
    gamma N v ≤ glue N v (k+1) / glue N v k ∧ glue N v (k+1) / glue N v k ≤ alpha v := by
  let T := initial N k
  let f := weight (liftRow N v) T
  let i : Site N := ⟨k,hk⟩
  have hi : i ∉ T := by simp [i,T,initial]
  have ht : T.card = k := initial_card _ hk.le
  have eq : glue N v (k+1) = Z (pairs N) (S i f) := by
    unfold f
    rw [← insert_eq _ hi, ← glue_eq, card_insert_of_notMem hi,ht,glue_lift hv]
  have hr (n : ℕ) : gamma N v ≤ ratio N v n ∧ ratio N v n ≤ alpha v := by
    have hh : ratio N v (N-1) = gamma N v := by
      unfold gamma
      rw [ratio_eq _ (by omega), Nat.sub_add_cancel h]
    have e : ratio N v (min n (N-1)) = ratio N v n := by simp [ratio]
    rw [← hh,show alpha v = ratio N v 0 from (ratio_eq _ h).symm]
    exact ⟨(ratio_anti hv (min_le_right _ _)).trans_eq e,ratio_anti hv (Nat.zero_le n)⟩
  rw [le_div_iff₀ (glue_pos h hv _),div_le_iff₀ (glue_pos h hv _),eq,glue_lift hv k]
  change gamma N v * Z _ f ≤ _ ∧ _ ≤ alpha v * Z _ f
  rw [← zscale,← zscale]
  constructor
  · apply zmono
    intro x _
    rw [Pi.smul_apply,smul_eq_mul,lift_shift]
    exact mul_le_mul_of_nonneg_right (hr _).1 ((good_weight h hv T).1 x).le
  · apply zmono
    intro x _
    rw [Pi.smul_apply,smul_eq_mul,lift_shift]
    exact mul_le_mul_of_nonneg_right (hr _).2 ((good_weight h hv T).1 x).le

lemma next_g (h : 0 < N) (hv : LC N v) : gamma N v ≤ gamma N (glue N v) := by
  have e := (nested h hv (N-1) (by omega)).1
  rwa [Nat.sub_add_cancel h] at e

lemma next_a (h : 0 < N) (hv : LC N v) : alpha (glue N v) ≤ alpha v :=
  (nested h hv 0 h).2

def amp (N : ℕ) (a r : ℝ) := a^N * (1+2*r)^(N.choose 2)

lemma amp_bounds (h : 0 < N) (hv : LC N v) :
    amp N (v 0) (gamma N v) ≤ glue N v 0 ∧ glue N v 0 ≤ amp N (v 0) (alpha v) := by
  have hp := hv.1 0 (Nat.zero_le _)
  have hg := pos_g hv
  have l := glue_mono (v := v) (u := geom (v 0) (gamma N v)) (N := N)
    (fun k _ => (mul_pos hp (pow_pos hg k)).le) (fun k hk => (bounds h hv k hk).1) 0
  have u := glue_mono (u := v) (v := geom (v 0) (alpha v)) (N := N)
    (fun k hk => (hv.1 _ hk).le) (fun k hk => (bounds h hv k hk).2) 0
  rw [glue_geom _ _ _ (Nat.zero_le _)] at l u
  simpa [geom,amp] using And.intro l u

def endpoint (N m : ℕ) (a r : ℝ) := (2 * log a + N * log (1+2*r)) / (N:ℝ)^(m+1)

lemma invariant (h : 0 < N) (m : ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    endpoint N (m+1) (amp N a r) r = endpoint N m a r := by
  have e : N * (N-1) = N.choose 2 * 2 := by
    simpa [Nat.sub_add_cancel h] using Nat.add_one_mul_choose_eq (N-1) 1
  have er : (N:ℝ) * (N-1) = (N.choose 2 : ℝ) * 2 := by
    have ec := congrArg Nat.cast (α := ℕ) (β := ℝ) e
    simpa [Nat.cast_sub h] using ec
  have hn : (0:ℝ) < N := by positivity
  unfold endpoint amp
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,pow_succ _ (m+1)]
  field_simp
  linear_combination -log (1+2*r) * er

lemma end_mono (N m : ℕ) {a b r s : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hab : a ≤ b) (hrs : r ≤ s) : endpoint N m a r ≤ endpoint N m b s := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_left (log_le_log ha hab) (by norm_num))
    (mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) (by positivity))

/-- Index n means stage n+1. -/
def stages (N : ℕ) (v : Row) : ℕ → Row
| 0 => v
| n+1 => glue N (stages N v n)

lemma all_lc (h : 0 < N) (hv : LC N v) (n : ℕ) : LC N (stages N v n) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact glue_lc h ih

def lower (N : ℕ) (v : Row) (n : ℕ) :=
  endpoint N (n+1) (stages N v n 0) (gamma N (stages N v n))
def upper (N : ℕ) (v : Row) (n : ℕ) :=
  endpoint N (n+1) (stages N v n 0) (alpha (stages N v n))

lemma lo_mono (h : 0 < N) (hv : LC N v) : Monotone (lower N v) := by
  apply monotone_nat_of_le_succ
  intro n
  have hw := all_lc h hv n
  have hp := hw.1 0 (Nat.zero_le _)
  have hg := pos_g hw
  unfold lower
  rw [← invariant h _ hp hg]
  exact end_mono _ _ (by unfold amp; positivity) hg (amp_bounds h hw).1 (next_g h hw)

lemma up_anti (h : 0 < N) (hv : LC N v) : Antitone (upper N v) := by
  apply antitone_nat_of_succ_le
  intro n
  have hw := all_lc h hv n
  have hp := hw.1 0 (Nat.zero_le _)
  have ha := pos_a h hw
  unfold upper
  rw [← invariant h _ hp ha]
  exact end_mono _ _ (glue_pos h hw _) (pos_a h (glue_lc h hw)) (amp_bounds h hw).2 (next_a h hw)

lemma g_le_a (h : 0 < N) (hv : LC N v) : gamma N v ≤ alpha v := by
  have e := ratio_anti hv (Nat.zero_le (N-1))
  rw [ratio_eq _ (by omega),ratio_eq _ h,Nat.sub_add_cancel h] at e
  exact e

lemma compare (h : 0 < N) (hv : LC N v) (n m : ℕ) : lower N v n ≤ upper N v m := by
  let k := max n m
  have hw := all_lc h hv k
  exact (lo_mono h hv (le_max_left n m)).trans <|
    (end_mono N (k+1) (hw.1 0 (Nat.zero_le _)) (pos_g hw) le_rfl (g_le_a h hw)).trans
    (up_anti h hv (le_max_right n m))

def entropy (N : ℕ) (v : Row) := ⨆ n, lower N v n

theorem sandwich (h : 0 < N) (hv : LC N v) (n : ℕ) :
    lower N v n ≤ entropy N v ∧ entropy N v ≤ upper N v n :=
  ⟨le_ciSup (f := lower N v) ⟨upper N v n,by rintro _ ⟨m,rfl⟩; exact compare h hv m n⟩ n,
    ciSup_le (fun m => compare h hv m n)⟩

def total (N : ℕ) (v : Row) : ℝ := ∑ T : Pattern N, v T.card
def mass (N : ℕ) (r : ℝ) : ℝ := ∑ T : Pattern N, r^T.card
def density (N : ℕ) (v : Row) (n : ℕ) :=
  log (total N (stages N v n)) / ((N:ℝ)/2 * ((N:ℝ)^(n+1) + 1))

lemma a_bound (h : 0 < N) (hv : LC N v) (n : ℕ) : alpha (stages N v n) ≤ alpha v := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (next_a h (all_lc h hv n)).trans ih

lemma total_bounds (h : 0 < N) (hv : LC N v) (n : ℕ) :
    stages N v n 0 ≤ total N (stages N v n) ∧
    total N (stages N v n) ≤ stages N v n 0 * mass N (alpha v) := by
  have hw := all_lc h hv n
  have hc (T : Pattern N) : T.card ≤ N := by simpa using T.card_le_univ
  constructor
  · have e := single_le_sum (f := fun T : Pattern N => stages N v n T.card)
      (fun T _ => (hw.1 _ (hc T)).le) (mem_univ ∅)
    simpa [total] using e
  · unfold total mass
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro T _
    exact (bounds h hw _ (hc T)).2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (pos_a h hw).le (a_bound h hv n) _) (hw.1 0 (Nat.zero_le _)).le)

lemma to_zero (h : 1 < N) (c : ℝ) :
    Tendsto (fun n : ℕ => c / (N:ℝ)^(n+1+1)) atTop (𝓝 0) := by
  have he := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast h : (1:ℝ) < N)
  exact (he.comp (tendsto_add_atTop_nat 2)).const_div_atTop c

lemma converge (hN : 1 < N) (hv : LC N v) :
    Tendsto (density N v) atTop (𝓝 (entropy N v)) := by
  have h : 0 < N := by omega
  have hn : (0:ℝ) < N := by positivity
  have hl : Tendsto (lower N v) atTop (𝓝 (entropy N v)) :=
    tendsto_atTop_ciSup (lo_mono h hv) ⟨upper N v 0, by rintro _ ⟨m,rfl⟩; exact compare h hv m 0⟩
  let C : ℝ := N * log (1+2*alpha v)
  let D : ℝ := 2 * log (mass N (alpha v))
  let a : ℕ → ℝ := fun n => 2 * log (total N (stages N v n)) / (N:ℝ)^(n+1+1)
  have low (n : ℕ) : lower N v n - C / (N:ℝ)^(n+1+1) ≤ a n := by
    have hw := all_lc h hv n
    have e := log_le_log (hw.1 0 (Nat.zero_le _)) (total_bounds h hv n).1
    have b := (g_le_a h hw).trans (a_bound h hv n)
    have g := pos_g hw
    have r := mul_le_mul_of_nonneg_left (log_le_log
      (show 0 < 1+2*gamma N (stages N v n) by positivity)
      (show 1+2*gamma N (stages N v n) ≤ 1+2*alpha v by linarith only [b])) hn.le
    unfold lower endpoint C a
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [e,r]
  have high (n : ℕ) : a n ≤ lower N v n + D / (N:ℝ)^(n+1+1) := by
    have hw := all_lc h hv n
    have hp := hw.1 0 (Nat.zero_le _)
    obtain ⟨l,u⟩ := total_bounds h hv n
    have hm := pos_of_mul_pos_right ((hp.trans_le l).trans_le u) hp.le
    have e := log_le_log (hp.trans_le l) u
    rw [log_mul hp.ne' hm.ne'] at e
    have g := pos_g hw
    have r := mul_nonneg hn.le (log_nonneg
      (show 1 ≤ 1+2*gamma N (stages N v n) by linarith only [g]))
    unfold lower endpoint D a
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [e,r]
  have ha : Tendsto a atTop (𝓝 (entropy N v)) := by
    have s := hl.sub (to_zero hN C)
    have t := hl.add (to_zero hN D)
    rw [sub_zero] at s
    rw [add_zero] at t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le s t low high
  have hd := tendsto_const_nhds (x := (1:ℝ)) |>.add (to_zero hN N)
  rw [add_zero] at hd
  have ht := ha.div hd one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [Pi.div_apply,a,density]
  rw [pow_succ _ (n+1)]
  field_simp

#print axioms converge
#print axioms sandwich
end Gasket
