import Mathlib
/-! Feldman's bandit with m arms: always playing the arm most likely to be the good one maximises
E phi(total) for every horizon, under condition (1.4) of Chen-Lin-Zhang (arXiv 2206.00821).
Finite outcome set. `s = 1`: special arm is good. `s = -1`: special arm is bad. -/
open Finset
namespace Feldman
variable {ι κ X M : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [Fintype X] [AddCommMonoid M]

/-- weights after an observation from arm `i`; `p` = likelihood under the special law, `q` under the other -/
def upd (p q : ℝ) (i : ι) (w : ι → ℝ) : ι → ℝ := fun j => if j = i then w j * p else w j * q

section
variable (f g : X → ℝ) (h : κ → X → ℝ) (v : X → M) (φ : M → ℝ)

/-- optimal value (unnormalised), by dynamic programming -/
noncomputable def V : ℕ → (ι → ℝ) → (κ → ℝ) → M → ℝ
  | 0, w, z, u => (∑ j, w j + ∑ k, z k) * φ u
  | n+1, w, z, u => univ.sup' univ_nonempty (fun i : ι =>
      ∑ x, V n (upd (f x) (g x) i w) (fun k => z k * h k x) (u + v x))

/-- value of playing `i` now with `n+1` plays left, then optimally -/
noncomputable def U (n : ℕ) (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) : ℝ :=
  ∑ x, V f g h v φ n (upd (f x) (g x) i w) (fun k => z k * h k x) (u + v x)

/-- regret of arm `i` with `n+1` plays left -/
noncomputable def R (n : ℕ) (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) : ℝ :=
  V f g h v φ (n+1) w z u - U f g h v φ n i w z u

omit [Nonempty ι] [Fintype ι] in
lemma upd_perm (p q : ℝ) (i : ι) (w : ι → ℝ) (σ : Equiv.Perm ι) :
    upd p q i (w ∘ σ) = (upd p q (σ i) w) ∘ σ := by
  funext j; simp [upd]

lemma V_perm (n : ℕ) : ∀ (w : ι → ℝ) (z : κ → ℝ) (u : M) (σ : Equiv.Perm ι),
    V f g h v φ n (w ∘ σ) z u = V f g h v φ n w z u := by
  induction n with
  | zero => intro w z u σ; simp only [V, Function.comp]; rw [Equiv.sum_comp σ w]
  | succ n ih =>
    intro w z u σ
    simp only [V, upd_perm, ih]
    apply le_antisymm
    · refine sup'_le _ _ fun i _ => ?_
      exact le_sup' (fun i : ι => ∑ x, V f g h v φ n (upd (f x) (g x) i w) (fun k => z k * h k x) (u + v x)) (mem_univ (σ i))
    · refine sup'_le _ _ fun i _ => ?_
      have := le_sup' (fun i : ι => ∑ x, V f g h v φ n (upd (f x) (g x) (σ i) w) (fun k => z k * h k x) (u + v x)) (mem_univ (σ.symm i))
      simp only [Equiv.apply_symm_apply] at this; exact this

lemma U_perm (n : ℕ) (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) (σ : Equiv.Perm ι) :
    U f g h v φ n i (w ∘ σ) z u = U f g h v φ n (σ i) w z u := by
  simp only [U, upd_perm, V_perm]

lemma R_perm (n : ℕ) (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) (σ : Equiv.Perm ι) :
    R f g h v φ n i (w ∘ σ) z u = R f g h v φ n (σ i) w z u := by
  simp only [R, U_perm, V_perm]

lemma U_le_V (n : ℕ) (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) :
    U f g h v φ n i w z u ≤ V f g h v φ (n+1) w z u := by
  simp only [U, V]
  exact le_sup' (fun i : ι => ∑ x, V f g h v φ n (upd (f x) (g x) i w) (fun k => z k * h k x) (u + v x)) (mem_univ i)

lemma V_eq_U (n : ℕ) (w : ι → ℝ) (z : κ → ℝ) (u : M) :
    ∃ i, V f g h v φ (n+1) w z u = U f g h v φ n i w z u := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι))
    (fun i : ι => ∑ x, V f g h v φ n (upd (f x) (g x) i w) (fun k => z k * h k x) (u + v x))
  exact ⟨i, by simp only [V, U]; exact hi⟩

lemma R_nonneg (n : ℕ) (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) : 0 ≤ R f g h v φ n i w z u :=
  sub_nonneg.2 (U_le_V f g h v φ n i w z u)

omit [Nonempty ι] [Fintype ι] in
lemma upd_comm (i j : ι) (p q p' q' : ℝ) (w : ι → ℝ) :
    upd p q i (upd p' q' j w) = upd p' q' j (upd p q i w) := by
  funext l; simp only [upd]; split_ifs <;> ring

/-- playing i then j is worth the same as j then i -/
lemma swap_plays (n : ℕ) {i j : ι} (hij : i ≠ j) (w : ι → ℝ) (z : κ → ℝ) (u : M) :
    ∑ x, U f g h v φ n i (upd (f x) (g x) j w) (fun k => z k * h k x) (u + v x)
      = ∑ x, U f g h v φ n j (upd (f x) (g x) i w) (fun k => z k * h k x) (u + v x) := by
  simp only [U]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [upd_comm i j]
  congr 1
  · funext k; ring
  · abel

lemma U_sub (n : ℕ) {i j : ι} (hij : i ≠ j) (w : ι → ℝ) (z : κ → ℝ) (u : M) :
    U f g h v φ (n+1) j w z u - U f g h v φ (n+1) i w z u
      = ∑ x, (R f g h v φ n i (upd (f x) (g x) j w) (fun k => z k * h k x) (u + v x)
        - R f g h v φ n i ((upd (f x) (g x) i w) ∘ Equiv.swap i j) (fun k => z k * h k x) (u + v x)) := by
  simp only [R_perm, Equiv.swap_apply_left]
  have := swap_plays f g h v φ n hij w z u
  simp only [R, sum_sub_distrib]
  rw [this]; simp only [U]; ring
end

/-- `a ≼ b`: the usual order for `s = 1`, the reversed one for `s = -1` -/
def le' (s a b : ℝ) : Prop := s * a ≤ s * b

section order
variable {s : ℝ}
lemma le'_refl (a : ℝ) : le' s a a := le_refl _
lemma le'_trans {a b c : ℝ} (h1 : le' s a b) (h2 : le' s b c) : le' s a c := le_trans h1 h2
lemma le'_total (a b : ℝ) : le' s a b ∨ le' s b a := le_total _ _
lemma le'_mul {a b p : ℝ} (hp : 0 ≤ p) (h1 : le' s a b) : le' s (a * p) (b * p) := by
  unfold le' at *; nlinarith [mul_le_mul_of_nonneg_right h1 hp]
omit [DecidableEq ι] in
lemma exists_leader (s : ℝ) (w : ι → ℝ) : ∃ k, ∀ j, le' s (w j) (w k) := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun j => s * w j) (univ_nonempty (α := ι))
  exact ⟨k, fun j => hk j (mem_univ j)⟩
end order

section main
variable (f g : X → ℝ) (h : κ → X → ℝ) (v : X → M) (φ : M → ℝ) (s : ℝ)

def Mono (n : ℕ) : Prop := ∀ (i : ι) (w w' : ι → ℝ) (z : κ → ℝ) (u : M), le' s (w' i) (w i) →
  (∀ j, j ≠ i → le' s (w j) (w' j)) → R f g h v φ n i w z u ≤ R f g h v φ n i w' z u

def Rule (n : ℕ) : Prop := ∀ (i : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M), (∀ j, le' s (w j) (w i)) →
  R f g h v φ n i w z u = 0

/-- `a, a'` differ from `b, b'` (resp.) only at `i, k`; from `a` to `a'` only the other weights grow. -/
def Cross (n : ℕ) : Prop := ∀ (i k : ι) (a b a' b' : ι → ℝ) (z : κ → ℝ) (u : M), i ≠ k →
  a' i = a i → a' k = a k → b' i = b i → b' k = b k →
  (∀ j, j ≠ i → j ≠ k → b j = a j ∧ b' j = a' j ∧ le' s (a j) (a' j) ∧ le' s (a' j) (b i)) →
  le' s (a i) (b i) → le' s (b k) (a k) →
  R f g h v φ n i a z u - R f g h v φ n i b z u ≤ R f g h v φ n i a' z u - R f g h v φ n i b' z u

variable {f g h v φ s}

lemma R_eq_of_leader {n : ℕ} (hr : Rule (ι := ι) f g h v φ s n) (i k : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M)
    (hk : ∀ j, le' s (w j) (w k)) :
    R f g h v φ n i w z u = U f g h v φ n k w z u - U f g h v φ n i w z u := by
  have := hr k w z u hk
  unfold R at *; linarith

/-- the case where the rival already leads the own arm, or not: common reduction of `Cross` -/
lemma cross_of {n : ℕ} (hr : Rule (ι := ι) f g h v φ s n) (hm : Mono (ι := ι) f g h v φ s n)
    (H : ∀ (i k : ι) (a b a' b' : ι → ℝ) (z : κ → ℝ) (u : M), i ≠ k →
      a' i = a i → a' k = a k → b' i = b i → b' k = b k →
      (∀ j, j ≠ i → j ≠ k → b j = a j ∧ b' j = a' j ∧ le' s (a j) (a' j) ∧ le' s (a' j) (b i)) →
      le' s (a i) (b i) → le' s (b k) (a k) →
      (∀ j, le' s (a j) (a k)) → (∀ j, le' s (b j) (b k)) → (∀ j, le' s (a' j) (a' k)) →
      (∀ j, le' s (b' j) (b' k)) →
      R f g h v φ n i a z u - R f g h v φ n i b z u ≤ R f g h v φ n i a' z u - R f g h v φ n i b' z u) :
    Cross (ι := ι) f g h v φ s n := by
  intro i k a b a' b' z u hik e1 e2 e3 e4 ho hab hba
  rcases le'_total (s := s) (b k) (b i) with hc | hc
  · have h1 : R f g h v φ n i b z u = 0 := hr i b z u fun j => by
      by_cases hj : j = i
      · subst hj; exact le'_refl _
      by_cases hj2 : j = k
      · subst hj2; exact hc
      obtain ⟨q1, -, q3, q4⟩ := ho j hj hj2
      rw [q1]; exact le'_trans q3 q4
    have h2 : R f g h v φ n i b' z u = 0 := hr i b' z u fun j => by
      by_cases hj : j = i
      · subst hj; exact le'_refl _
      by_cases hj2 : j = k
      · subst hj2; rw [e3, e4]; exact hc
      obtain ⟨-, q2, -, q4⟩ := ho j hj hj2
      rw [q2, e3]; exact q4
    rw [h1, h2]
    have := hm i a a' z u (by rw [e1]; exact le'_refl _) fun j hj => by
      by_cases hj2 : j = k
      · subst hj2; rw [e2]; exact le'_refl _
      exact (ho j hj hj2).2.2.1
    linarith
  · have hak : le' s (b i) (a k) := le'_trans hc hba
    apply H i k a b a' b' z u hik e1 e2 e3 e4 ho hab hba <;> intro j
    all_goals
      by_cases hj : j = i
      · subst hj
        first
          | exact hc
          | exact le'_trans hab hak
          | (rw [e1, e2]; exact le'_trans hab hak)
          | (rw [e3, e4]; exact hc)
      by_cases hj2 : j = k
      · subst hj2; exact le'_refl _
      obtain ⟨q1, q2, q3, q4⟩ := ho j hj hj2
      first
        | exact le'_trans (le'_trans q3 q4) hak
        | (rw [q1]; exact le'_trans (le'_trans q3 q4) hc)
        | (rw [e2]; exact le'_trans q4 hak)
        | (rw [q2, e4]; exact le'_trans q4 hc)

variable (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hc : ∀ u, 0 ≤ s * ∑ x, (f x - g x) * φ (u + v x))

omit [Nonempty ι] in
lemma sum_upd (p q : ℝ) (i : ι) (w : ι → ℝ) : ∑ j, upd p q i w j = w i * (p - q) + (∑ j, w j) * q := by
  have : ∀ j, upd p q i w j = (if j = i then w j * (p - q) else 0) + w j * q := by
    intro j; unfold upd; split_ifs <;> ring
  simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_mul]

omit [Nonempty ι] in
lemma U0_sub [Nonempty ι] (i j : ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) :
    U f g h v φ 0 j w z u - U f g h v φ 0 i w z u = (w j - w i) * ∑ x, (f x - g x) * φ (u + v x) := by
  simp only [U, V, sum_upd]
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun x _ => by ring

include hc in
lemma rule0 (hs : s * s = 1) : Rule (ι := ι) f g h v φ s 0 := by
  intro i w z u hi
  obtain ⟨k, hk⟩ := V_eq_U f g h v φ 0 w z u
  apply le_antisymm _ (R_nonneg ..)
  unfold R; rw [hk, U0_sub]
  have h1 := hi k; have h2 := hc u; unfold le' at h1
  set c := ∑ x, (f x - g x) * φ (u + v x)
  have : (w k - w i) * c = (s * w k - s * w i) * (s * c) := by linear_combination (-(w k - w i) * c) * hs
  rw [this]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h2

include hc in
lemma mono0 (hs : s * s = 1) : Mono (ι := ι) f g h v φ s 0 := by
  intro i w w' z u h1 h2
  obtain ⟨k, hk⟩ := exists_leader s w
  rw [R_eq_of_leader (rule0 hc hs) i k w z u hk]
  by_cases hki : k = i
  · subst hki; simpa using R_nonneg f g h v φ 0 k w' z u
  have h3 := h2 k hki
  have h4 := U_le_V f g h v φ 0 k w' z u
  have h5 := U0_sub (f := f) (g := g) (h := h) (v := v) (φ := φ) i k w z u
  have h6 := U0_sub (f := f) (g := g) (h := h) (v := v) (φ := φ) i k w' z u
  have h7 := hc u
  set c := ∑ x, (f x - g x) * φ (u + v x)
  have : (w' k - w' i) * c - (w k - w i) * c = ((s * w' k - s * w k) + (s * w i - s * w' i)) * (s * c) := by
    linear_combination (-((w' k - w' i) - (w k - w i)) * c) * hs
  have h8 : 0 ≤ ((s * w' k - s * w k) + (s * w i - s * w' i)) * (s * c) := by
    unfold le' at h1 h3; exact mul_nonneg (by linarith) h7
  unfold R; linarith

include hc in
lemma cross0 (hs : s * s = 1) : Cross (ι := ι) f g h v φ s 0 := by
  have hr := rule0 (ι := ι) (h := h) hc hs
  refine cross_of hr (mono0 hc hs) ?_
  intro i k a b a' b' z u _ e1 e2 e3 e4 _ _ _ l1 l2 l3 l4
  rw [R_eq_of_leader hr i k a z u l1, R_eq_of_leader hr i k b z u l2, R_eq_of_leader hr i k a' z u l3,
    R_eq_of_leader hr i k b' z u l4]
  simp only [U0_sub, e1, e2, e3, e4]; exact le_refl _

omit [Nonempty ι] [Fintype ι] in
lemma upd_self (p q : ℝ) (i : ι) (w : ι → ℝ) : upd p q i w i = w i * p := by simp [upd]
omit [Nonempty ι] [Fintype ι] in
lemma upd_ne (p q : ℝ) {i j : ι} (hj : j ≠ i) (w : ι → ℝ) : upd p q i w j = w j * q := by simp [upd, hj]
omit [Nonempty ι] [Fintype ι] in
lemma sw_i (p q : ℝ) {i k : ι} (hik : i ≠ k) (w : ι → ℝ) :
    ((upd p q i w) ∘ Equiv.swap i k) i = w k * q := by simp [upd, hik.symm]
omit [Nonempty ι] [Fintype ι] in
lemma sw_k (p q : ℝ) (i k : ι) (w : ι → ℝ) :
    ((upd p q i w) ∘ Equiv.swap i k) k = w i * p := by simp [upd]
omit [Nonempty ι] [Fintype ι] in
lemma sw_o (p q : ℝ) {i k j : ι} (h1 : j ≠ i) (h2 : j ≠ k) (w : ι → ℝ) :
    ((upd p q i w) ∘ Equiv.swap i k) j = w j * q := by
  simp [upd, Equiv.swap_apply_of_ne_of_ne h1 h2, h1]

include hf hg in
lemma rule_succ {n : ℕ} (hm : Mono (ι := ι) f g h v φ s n) : Rule (ι := ι) f g h v φ s (n+1) := by
  intro i w z u hi
  obtain ⟨k, hk⟩ := V_eq_U f g h v φ (n+1) w z u
  apply le_antisymm _ (R_nonneg ..)
  unfold R; rw [hk]
  by_cases hki : k = i
  · subst hki; simp
  rw [U_sub f g h v φ n (Ne.symm hki)]
  refine sum_nonpos fun x _ => sub_nonpos.2 (hm i _ _ _ _ ?_ ?_)
  · rw [sw_i _ _ (Ne.symm hki), upd_ne _ _ (Ne.symm hki)]; exact le'_mul (hg x) (hi k)
  · intro j hj
    by_cases hj2 : j = k
    · subst hj2; rw [sw_k, upd_self]; exact le'_mul (hf x) (hi j)
    · rw [sw_o _ _ hj hj2, upd_ne _ _ hj2]; exact le'_refl _

include hf hg in
/-- monotonicity when the same arm `k` leads before and after -/
lemma mono_same {n : ℕ} (hm : Mono (ι := ι) f g h v φ s n) (hx : Cross (ι := ι) f g h v φ s n)
    {i k : ι} (hik : i ≠ k) (w w' : ι → ℝ) (z : κ → ℝ) (u : M)
    (hk : ∀ j, le' s (w j) (w k)) (hk' : ∀ j, le' s (w' j) (w' k))
    (h1 : le' s (w' i) (w i)) (h2 : ∀ j, j ≠ i → le' s (w j) (w' j)) :
    R f g h v φ (n+1) i w z u ≤ R f g h v φ (n+1) i w' z u := by
  have hr := rule_succ hf hg hm
  rw [R_eq_of_leader hr i k w z u hk, R_eq_of_leader hr i k w' z u hk', U_sub f g h v φ n hik,
    U_sub f g h v φ n hik]
  refine sum_le_sum fun x _ => ?_
  -- first move weights i, k; then the others
  set y : ι → ℝ := fun j => if j = i ∨ j = k then w' j else w j with hy
  have yi : y i = w' i := by simp [hy]
  have yk : y k = w' k := by simp [hy]
  have yo : ∀ j, j ≠ i → j ≠ k → y j = w j := fun j a b => by simp [hy, a, b]
  have A : R f g h v φ n i (upd (f x) (g x) k w) (fun k => z k * h k x) (u + v x)
      ≤ R f g h v φ n i (upd (f x) (g x) k y) (fun k => z k * h k x) (u + v x) := by
    refine hm i _ _ _ _ ?_ ?_
    · rw [upd_ne _ _ hik, upd_ne _ _ hik, yi]; exact le'_mul (hg x) h1
    · intro j hj
      by_cases hj2 : j = k
      · subst hj2; rw [upd_self, upd_self, yk]; exact le'_mul (hf x) (h2 j hj)
      · rw [upd_ne _ _ hj2, upd_ne _ _ hj2, yo j hj hj2]; exact le'_refl _
  have B : R f g h v φ n i ((upd (f x) (g x) i y) ∘ Equiv.swap i k) (fun k => z k * h k x) (u + v x)
      ≤ R f g h v φ n i ((upd (f x) (g x) i w) ∘ Equiv.swap i k) (fun k => z k * h k x) (u + v x) := by
    refine hm i _ _ _ _ ?_ ?_
    · rw [sw_i _ _ hik, sw_i _ _ hik, yk]; exact le'_mul (hg x) (h2 k (Ne.symm hik))
    · intro j hj
      by_cases hj2 : j = k
      · subst hj2; rw [sw_k, sw_k, yi]; exact le'_mul (hf x) h1
      · rw [sw_o _ _ hj hj2, sw_o _ _ hj hj2, yo j hj hj2]; exact le'_refl _
  have C := hx i k (upd (f x) (g x) k y) ((upd (f x) (g x) i y) ∘ Equiv.swap i k)
    (upd (f x) (g x) k w') ((upd (f x) (g x) i w') ∘ Equiv.swap i k) (fun k => z k * h k x) (u + v x) hik
    (by rw [upd_ne _ _ hik, upd_ne _ _ hik, yi]) (by rw [upd_self, upd_self, yk])
    (by rw [sw_i _ _ hik, sw_i _ _ hik, yk]) (by rw [sw_k, sw_k, yi])
    (fun j hj hj2 => by
      rw [sw_o _ _ hj hj2, sw_o _ _ hj hj2, upd_ne _ _ hj2, upd_ne _ _ hj2, sw_i _ _ hik, yk, yo j hj hj2]
      exact ⟨rfl, rfl, le'_mul (hg x) (h2 j hj), le'_mul (hg x) (hk' j)⟩)
    (by rw [upd_ne _ _ hik, sw_i _ _ hik, yi, yk]; exact le'_mul (hg x) (hk' i))
    (by rw [upd_self, sw_k, yi, yk]; exact le'_mul (hf x) (hk' i))
  linarith

include hf hg in
lemma mono_succ {n : ℕ} (hm : Mono (ι := ι) f g h v φ s n) (hx : Cross (ι := ι) f g h v φ s n) :
    Mono (ι := ι) f g h v φ s (n+1) := by
  intro i w w' z u h1 h2
  have hr := rule_succ hf hg hm
  obtain ⟨k, hk⟩ := exists_leader s w
  obtain ⟨l, hl⟩ := exists_leader s w'
  by_cases hki : k = i
  · subst hki; rw [hr k w z u hk]; exact R_nonneg ..
  by_cases hli : l = i
  · subst hli
    rw [hr l w z u fun j => ?_]; · exact R_nonneg ..
    by_cases hj : j = l
    · subst hj; exact le'_refl _
    exact le'_trans (h2 j hj) (le'_trans (hl j) h1)
  set y : ι → ℝ := Function.update w l (w k) with hy
  have yl : y l = w k := by simp [hy]
  have yo : ∀ j, j ≠ l → y j = w j := fun j hj => by simp [hy, hj]
  have yk : y k = w k := by by_cases e : k = l; (· rw [e, yl, e]); exact yo k e
  have yle : ∀ j, le' s (y j) (w k) := fun j => by
    by_cases e : j = l
    · subst e; rw [yl]; exact le'_refl _
    · rw [yo j e]; exact hk j
  have yi : y i = w i := yo i (Ne.symm hli)
  refine le_trans (mono_same hf hg hm hx (Ne.symm hki) w y z u hk (by rw [yk]; exact yle)
    (by rw [yi]; exact le'_refl _) fun j hj => ?_)
    (mono_same hf hg hm hx (Ne.symm hli) y w' z u (by rw [yl]; exact yle) hl (by rw [yi]; exact h1) fun j hj => ?_)
  · by_cases e : j = l
    · subst e; rw [yl]; exact hk j
    · rw [yo j e]; exact le'_refl _
  · by_cases e : j = l
    · subst e; rw [yl]; exact le'_trans (h2 k hki) (hl k)
    · rw [yo j e]; exact h2 j hj

include hf hg in
lemma cross_succ {n : ℕ} (hm : Mono (ι := ι) f g h v φ s n) (hx : Cross (ι := ι) f g h v φ s n) :
    Cross (ι := ι) f g h v φ s (n+1) := by
  have hr := rule_succ hf hg hm
  refine cross_of hr (mono_succ hf hg hm hx) ?_
  intro i k a b a' b' z u hik e1 e2 e3 e4 ho hab hba l1 l2 l3 l4
  rw [R_eq_of_leader hr i k a z u l1, R_eq_of_leader hr i k b z u l2, R_eq_of_leader hr i k a' z u l3,
    R_eq_of_leader hr i k b' z u l4]
  simp only [U_sub f g h v φ n hik]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hik' := Ne.symm hik
  have A := hx i k (upd (f x) (g x) k a) (upd (f x) (g x) k b) (upd (f x) (g x) k a') (upd (f x) (g x) k b')
    (fun k => z k * h k x) (u + v x) hik
    (by rw [upd_ne _ _ hik, upd_ne _ _ hik, e1]) (by rw [upd_self, upd_self, e2])
    (by rw [upd_ne _ _ hik, upd_ne _ _ hik, e3]) (by rw [upd_self, upd_self, e4])
    (fun j hj hj2 => by
      obtain ⟨q1, q2, q3, q4⟩ := ho j hj hj2
      simp only [upd_ne _ _ hj2, upd_ne _ _ hik, q1, q2]
      exact ⟨trivial, trivial, le'_mul (hg x) q3, le'_mul (hg x) q4⟩)
    (by simp only [upd_ne _ _ hik]; exact le'_mul (hg x) hab)
    (by simp only [upd_self]; exact le'_mul (hf x) hba)
  have B := hx i k ((upd (f x) (g x) i b) ∘ Equiv.swap i k) ((upd (f x) (g x) i a) ∘ Equiv.swap i k)
    ((upd (f x) (g x) i b') ∘ Equiv.swap i k) ((upd (f x) (g x) i a') ∘ Equiv.swap i k)
    (fun k => z k * h k x) (u + v x) hik
    (by simp only [sw_i _ _ hik, e4]) (by simp only [sw_k, e3])
    (by simp only [sw_i _ _ hik, e2]) (by simp only [sw_k, e1])
    (fun j hj hj2 => by
      obtain ⟨q1, q2, q3, q4⟩ := ho j hj hj2
      simp only [sw_o _ _ hj hj2, sw_i _ _ hik, q1, q2]
      exact ⟨trivial, trivial, le'_mul (hg x) q3, le'_mul (hg x) (le'_trans q4 (le'_trans (l2 i) hba))⟩)
    (by simp only [sw_i _ _ hik]; exact le'_mul (hg x) hba)
    (by simp only [sw_k]; exact le'_mul (hf x) hab)
  linarith

include hf hg hc in
theorem all_n (hs : s * s = 1) (n : ℕ) :
    Rule (ι := ι) f g h v φ s n ∧ Mono (ι := ι) f g h v φ s n ∧ Cross (ι := ι) f g h v φ s n := by
  induction n with
  | zero => exact ⟨rule0 hc hs, mono0 hc hs, cross0 hc hs⟩
  | succ n ih => exact ⟨rule_succ hf hg ih.2.1, mono_succ hf hg ih.2.1 ih.2.2, cross_succ hf hg ih.2.1 ih.2.2⟩
end main

/-! ### Strategies, from the definition -/

/-- Expected utility of strategy `π` (history, oldest first, to arm) over `n` plays when arm `i` has law `law i`. -/
noncomputable def EU (v : X → M) (φ : M → ℝ) (law : ι → X → ℝ) : ℕ → (List X → ι) → M → ℝ
  | 0, _, u => φ u
  | n+1, π, u => ∑ x, law (π []) x * EU v φ law n (fun l => π (x :: l)) (u + v x)

/-- Bayes value: with weight `w j`, arm `j` has law `f` and all others `g`;
with weight `z k` no arm is special and all have law `h k`. -/
noncomputable def BV (f g : X → ℝ) (h : κ → X → ℝ) (v : X → M) (φ : M → ℝ) (n : ℕ) (π : List X → ι)
    (w : ι → ℝ) (z : κ → ℝ) (u : M) : ℝ :=
  ∑ j, w j * EU v φ (fun i => if i = j then f else g) n π u + ∑ k, z k * EU v φ (fun _ : ι => h k) n π u

/-- Unnormalised posterior weights of the arms after history `l`. -/
def post (f g : X → ℝ) (π : List X → ι) (w : ι → ℝ) : List X → ι → ℝ
  | [] => w
  | x :: l => post f g (fun l => π (x :: l)) (upd (f x) (g x) (π []) w) l

/-- `π` always plays an arm whose posterior weight is largest (`s = 1`) or smallest (`s = -1`). -/
def Greedy (s : ℝ) (f g : X → ℝ) (n : ℕ) (π : List X → ι) (w : ι → ℝ) : Prop :=
  ∀ l : List X, l.length < n → ∀ j, s * post f g π w l j ≤ s * post f g π w l (π l)

section final
variable {f g : X → ℝ} {h : κ → X → ℝ} {v : X → M} {φ : M → ℝ} {s : ℝ}

lemma BV_succ (n : ℕ) (π : List X → ι) (w : ι → ℝ) (z : κ → ℝ) (u : M) :
    BV f g h v φ (n+1) π w z u = ∑ x, BV f g h v φ n (fun l => π (x :: l)) (upd (f x) (g x) (π []) w)
      (fun k => z k * h k x) (u + v x) := by
  simp only [BV, EU, sum_add_distrib, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun j _ => ?_
    unfold upd
    by_cases e : j = π []
    · simp [e]; ring
    · simp [e, Ne.symm e]; ring
  · rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun k _ => by ring

lemma BV_le_V (n : ℕ) : ∀ (π : List X → ι) (w : ι → ℝ) (z : κ → ℝ) (u : M),
    BV f g h v φ n π w z u ≤ V f g h v φ n w z u := by
  induction n with
  | zero => intro π w z u; simp [BV, EU, V, sum_mul, add_mul]
  | succ n ih =>
    intro π w z u
    rw [BV_succ]
    exact le_trans (sum_le_sum fun x _ => ih _ _ _ _) (U_le_V f g h v φ n (π []) w z u)

lemma BV_greedy (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hs : s * s = 1)
    (hc : ∀ u, 0 ≤ s * ∑ x, (f x - g x) * φ (u + v x)) (n : ℕ) :
    ∀ (π : List X → ι) (w : ι → ℝ) (z : κ → ℝ) (u : M), Greedy s f g n π w →
    BV f g h v φ n π w z u = V f g h v φ n w z u := by
  induction n with
  | zero => intro π w z u _; simp [BV, EU, V, sum_mul, add_mul]
  | succ n ih =>
    intro π w z u hπ
    have h0 := (all_n (ι := ι) (h := h) hf hg hc hs n).1 (π []) w z u (fun j => hπ [] (by simp) j)
    rw [BV_succ, eq_of_sub_eq_zero h0]
    exact sum_congr rfl fun x _ => ih _ _ _ _ fun l hl j => hπ (x :: l) (by simpa using hl) j

/-- **Main theorem.** Any number of arms, any horizon `n`, any prior, any finite pay-off laws,
any utility with condition (1.4) (`s = 1`), or its reverse (`s = -1`). -/
theorem greedy_optimal (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hs : s = 1 ∨ s = -1)
    (hc : ∀ u, 0 ≤ s * ∑ x, (f x - g x) * φ (u + v x)) (n : ℕ) (π π' : List X → ι)
    (w : ι → ℝ) (z : κ → ℝ) (u : M) (hπ : Greedy s f g n π w) :
    BV f g h v φ n π' w z u ≤ BV f g h v φ n π w z u := by
  have hs' : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [BV_greedy hf hg hs' hc n π w z u hπ]; exact BV_le_V n π' w z u
end final

/-! ### The conjecture of Nouiehed and Ross -/

/-- win probability `p` as a law on `Bool` -/
def bern (p : ℝ) : Bool → ℝ := fun x => if x then p else 1 - p

/-- P(at least `k` wins in `n` plays) under strategy `π` when arm `j` is special with probability `w j`. -/
noncomputable def pWins (α β : ℝ) (k n : ℕ) (π : List Bool → ι) (w : ι → ℝ) : ℝ :=
  ∑ j, w j * EU (fun x : Bool => if x then 1 else 0) (fun t : ℕ => if k ≤ t then (1:ℝ) else 0)
    (fun i => if i = j then bern α else bern β) n π 0

lemma pWins_eq (α β : ℝ) (k n : ℕ) (π : List Bool → ι) (w : ι → ℝ) :
    pWins α β k n π w = BV (κ := Empty) (bern α) (bern β) (fun e => e.elim)
      (fun x : Bool => if x then 1 else 0) (fun t : ℕ => if k ≤ t then (1:ℝ) else 0) n π w (fun e => e.elim) 0 := by
  simp [pWins, BV]

/-- One good arm (`β ≤ α`): the arm most likely to be special maximises P(at least k wins) for all k, n. -/
theorem one_good_arm {α β : ℝ} (hβ : 0 ≤ β) (hαβ : β ≤ α) (hα : α ≤ 1) (k n : ℕ) (π π' : List Bool → ι)
    (w : ι → ℝ) (hπ : Greedy 1 (bern α) (bern β) n π w) : pWins α β k n π' w ≤ pWins α β k n π w := by
  rw [pWins_eq, pWins_eq]
  refine greedy_optimal (s := 1) ?_ ?_ (Or.inl rfl) ?_ n π π' w _ 0 hπ
  · intro x; cases x <;> simp [bern] <;> linarith
  · intro x; cases x <;> simp [bern] <;> linarith
  · intro u; simp only [Fintype.sum_bool, bern]; simp
    split_ifs <;> first | (exfalso; omega) | nlinarith

/-- One bad arm (`α ≤ β`): the arm least likely to be special maximises P(at least k wins) for all k, n. -/
theorem one_bad_arm {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) (k n : ℕ) (π π' : List Bool → ι)
    (w : ι → ℝ) (hπ : Greedy (-1) (bern α) (bern β) n π w) : pWins α β k n π' w ≤ pWins α β k n π w := by
  rw [pWins_eq, pWins_eq]
  refine greedy_optimal (s := -1) ?_ ?_ (Or.inr rfl) ?_ n π π' w _ 0 hπ
  · intro x; cases x <;> simp [bern] <;> linarith
  · intro x; cases x <;> simp [bern] <;> linarith
  · intro u; simp only [Fintype.sum_bool, bern]; simp
    split_ifs <;> first | (exfalso; omega) | nlinarith

#print axioms greedy_optimal
#print axioms one_good_arm
#print axioms one_bad_arm
end Feldman
