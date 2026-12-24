import Mathlib
/-! Theorem B. Arms are good or bad; prior weight of "exactly the arms in S are good" is
`c |S| * ∏ j ∈ S, w j` with any `c ≥ 0` (w = odds). This covers independent arms (c = 1) and arms that are
independent conditional on the number of good ones. Good arms have law `f`, bad arms law `g > 0`.
If `E φ(u+X)` under f is at least that under g for all u, playing an arm with the largest odds is optimal
for every horizon. -/
open Finset
namespace FeldmanOdds
variable {ι X M : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype X] [AddCommMonoid M]

/-- odds after an observation with likelihood ratio `ρ` from arm `i` -/
def upd (ρ : ℝ) (i : ι) (w : ι → ℝ) : ι → ℝ := fun j => if j = i then w j * ρ else w j

/-- total prior weight -/
noncomputable def E (c : ℕ → ℝ) (w : ι → ℝ) : ℝ := ∑ S : Finset ι, c S.card * ∏ j ∈ S, w j

section algebra
variable (c : ℕ → ℝ)
/-- the coefficient of `w i` in `E` -/
noncomputable def dE (i : ι) (w : ι → ℝ) : ℝ := ∑ S ∈ (univ.erase i).powerset, c (S.card + 1) * ∏ j ∈ S, w j
noncomputable def E1 (i k : ι) (w : ι → ℝ) : ℝ :=
  ∑ S ∈ ((univ.erase i).erase k).powerset, c (S.card + 1) * ∏ j ∈ S, w j
noncomputable def E2 (i k : ι) (w : ι → ℝ) : ℝ :=
  ∑ S ∈ ((univ.erase i).erase k).powerset, c (S.card + 2) * ∏ j ∈ S, w j

omit [Nonempty ι] in
lemma E_split (i : ι) (w : ι → ℝ) :
    E c w = ∑ S ∈ (univ.erase i).powerset, c S.card * ∏ j ∈ S, w j + w i * dE c i w := by
  have h1 : (univ : Finset (Finset ι)) = (insert i (univ.erase i)).powerset := by
    rw [insert_erase (mem_univ i), powerset_univ]
  unfold E dE
  rw [h1, sum_powerset_insert (notMem_erase i univ), mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hi : i ∉ S := fun h => by have := mem_powerset.1 hS h; simp at this
  rw [card_insert_of_notMem hi, prod_insert hi]; ring

omit [Nonempty ι] in
lemma dE_split {i k : ι} (hik : i ≠ k) (w : ι → ℝ) : dE c i w = E1 c i k w + w k * E2 c i k w := by
  have hk : k ∈ univ.erase i := mem_erase.2 ⟨Ne.symm hik, mem_univ k⟩
  unfold dE E1 E2
  conv_lhs => rw [← insert_erase hk]
  rw [sum_powerset_insert (notMem_erase k _), mul_sum]
  congr 1
  refine sum_congr rfl fun S hS => ?_
  have hi : k ∉ S := fun h => by have := mem_powerset.1 hS h; simp at this
  rw [card_insert_of_notMem hi, prod_insert hi]; ring

omit [Nonempty ι] in
lemma E1_symm (i k : ι) (w : ι → ℝ) : E1 c i k w = E1 c k i w := by unfold E1; rw [erase_right_comm]
omit [Nonempty ι] in
lemma E2_symm (i k : ι) (w : ι → ℝ) : E2 c i k w = E2 c k i w := by unfold E2; rw [erase_right_comm]

omit [Nonempty ι] in
lemma E_upd (ρ : ℝ) (i : ι) (w : ι → ℝ) : E c (upd ρ i w) = E c w + (ρ - 1) * (w i * dE c i w) := by
  have h : ∀ S ∈ (univ.erase i).powerset, ∏ j ∈ S, upd ρ i w j = ∏ j ∈ S, w j := fun S hS =>
    prod_congr rfl fun j hj => by
      have := mem_powerset.1 hS hj
      simp only [upd, if_neg (mem_erase.1 this).1]
  have h2 : dE c i (upd ρ i w) = dE c i w := by
    unfold dE; exact sum_congr rfl fun S hS => by rw [h S hS]
  rw [E_split c i, E_split c i w, h2, sum_congr rfl fun S hS => by rw [h S hS]]
  simp only [upd, if_true]; ring

omit [Nonempty ι] in
lemma dE_sub {i k : ι} (hik : i ≠ k) (w : ι → ℝ) :
    w k * dE c k w - w i * dE c i w = (w k - w i) * E1 c i k w := by
  rw [dE_split c hik, dE_split c (Ne.symm hik), E1_symm c k i, E2_symm c k i]; ring

variable {c}
omit [Nonempty ι] in
lemma E1_nonneg (hc : ∀ r, 0 ≤ c r) (i k : ι) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) : 0 ≤ E1 c i k w :=
  sum_nonneg fun _ _ => mul_nonneg (hc _) (prod_nonneg fun j _ => hw j)
omit [Nonempty ι] in
lemma E1_mono (hc : ∀ r, 0 ≤ c r) (i k : ι) {w w' : ι → ℝ} (hw : ∀ j, 0 ≤ w j)
    (h : ∀ j, j ≠ i → j ≠ k → w j ≤ w' j) : E1 c i k w ≤ E1 c i k w' :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => hw j) fun j hj => by
    have := mem_powerset.1 hS hj
    simp only [mem_erase, mem_univ, and_true] at this
    exact h j this.2 this.1) (hc _)
omit [Nonempty ι] in
lemma E1_congr (i k : ι) {w w' : ι → ℝ} (h : ∀ j, j ≠ i → j ≠ k → w j = w' j) : E1 c i k w = E1 c i k w' :=
  sum_congr rfl fun S hS => by
    rw [prod_congr rfl fun j hj => ?_]
    have := mem_powerset.1 hS hj
    simp only [mem_erase, mem_univ, and_true] at this
    exact h j this.2 this.1
omit [Nonempty ι] in
lemma E_perm (w : ι → ℝ) (σ : Equiv.Perm ι) : E c (w ∘ σ) = E c w := by
  unfold E
  refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun S => ?_
  simp [Equiv.finsetCongr]
end algebra

section
variable (c : ℕ → ℝ) (f g : X → ℝ) (v : X → M) (φ : M → ℝ)

noncomputable def V : ℕ → (ι → ℝ) → M → ℝ
  | 0, w, u => E c w * φ u
  | n+1, w, u => univ.sup' univ_nonempty (fun i : ι => ∑ x, g x * V n (upd (f x / g x) i w) (u + v x))

noncomputable def U (n : ℕ) (i : ι) (w : ι → ℝ) (u : M) : ℝ :=
  ∑ x, g x * V c f g v φ n (upd (f x / g x) i w) (u + v x)

noncomputable def R (n : ℕ) (i : ι) (w : ι → ℝ) (u : M) : ℝ := V c f g v φ (n+1) w u - U c f g v φ n i w u

omit [Nonempty ι] [Fintype ι] in
lemma upd_perm (ρ : ℝ) (i : ι) (w : ι → ℝ) (σ : Equiv.Perm ι) :
    upd ρ i (w ∘ σ) = (upd ρ (σ i) w) ∘ σ := by funext j; simp [upd]

lemma V_perm (n : ℕ) : ∀ (w : ι → ℝ) (u : M) (σ : Equiv.Perm ι),
    V c f g v φ n (w ∘ σ) u = V c f g v φ n w u := by
  induction n with
  | zero => intro w u σ; simp only [V, E_perm]
  | succ n ih =>
    intro w u σ
    simp only [V, upd_perm, ih]
    apply le_antisymm
    · refine sup'_le _ _ fun i _ => ?_
      exact le_sup' (fun i : ι => ∑ x, g x * V c f g v φ n (upd (f x / g x) i w) (u + v x)) (mem_univ (σ i))
    · refine sup'_le _ _ fun i _ => ?_
      have := le_sup' (fun i : ι => ∑ x, g x * V c f g v φ n (upd (f x / g x) (σ i) w) (u + v x)) (mem_univ (σ.symm i))
      simp only [Equiv.apply_symm_apply] at this; exact this

lemma U_perm (n : ℕ) (i : ι) (w : ι → ℝ) (u : M) (σ : Equiv.Perm ι) :
    U c f g v φ n i (w ∘ σ) u = U c f g v φ n (σ i) w u := by simp only [U, upd_perm, V_perm]

lemma R_perm (n : ℕ) (i : ι) (w : ι → ℝ) (u : M) (σ : Equiv.Perm ι) :
    R c f g v φ n i (w ∘ σ) u = R c f g v φ n (σ i) w u := by simp only [R, U_perm, V_perm]

lemma U_le_V (n : ℕ) (i : ι) (w : ι → ℝ) (u : M) : U c f g v φ n i w u ≤ V c f g v φ (n+1) w u := by
  simp only [U, V]
  exact le_sup' (fun i : ι => ∑ x, g x * V c f g v φ n (upd (f x / g x) i w) (u + v x)) (mem_univ i)

lemma V_eq_U (n : ℕ) (w : ι → ℝ) (u : M) : ∃ i, V c f g v φ (n+1) w u = U c f g v φ n i w u := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι))
    (fun i : ι => ∑ x, g x * V c f g v φ n (upd (f x / g x) i w) (u + v x))
  exact ⟨i, by simp only [V, U]; exact hi⟩

lemma R_nonneg (n : ℕ) (i : ι) (w : ι → ℝ) (u : M) : 0 ≤ R c f g v φ n i w u :=
  sub_nonneg.2 (U_le_V c f g v φ n i w u)

omit [Nonempty ι] [Fintype ι] in
lemma upd_comm (i j : ι) (ρ ρ' : ℝ) (w : ι → ℝ) : upd ρ i (upd ρ' j w) = upd ρ' j (upd ρ i w) := by
  funext l; simp only [upd]; split_ifs <;> ring

lemma swap_plays (n : ℕ) (i j : ι) (w : ι → ℝ) (u : M) :
    ∑ x, g x * U c f g v φ n i (upd (f x / g x) j w) (u + v x)
      = ∑ x, g x * U c f g v φ n j (upd (f x / g x) i w) (u + v x) := by
  simp only [U, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [upd_comm i j, add_right_comm]; ring

lemma U_sub (n : ℕ) (i j : ι) (w : ι → ℝ) (u : M) :
    U c f g v φ (n+1) j w u - U c f g v φ (n+1) i w u
      = ∑ x, g x * (R c f g v φ n i (upd (f x / g x) j w) (u + v x)
        - R c f g v φ n i ((upd (f x / g x) i w) ∘ Equiv.swap i j) (u + v x)) := by
  simp only [R_perm, Equiv.swap_apply_left]
  have := swap_plays c f g v φ n i j w u
  simp only [R, mul_sub, sum_sub_distrib]
  rw [this]; simp only [U]; ring

def Mono (n : ℕ) : Prop := ∀ (i : ι) (w w' : ι → ℝ) (u : M), (∀ j, 0 ≤ w j) → (∀ j, 0 ≤ w' j) → w' i ≤ w i →
  (∀ j, j ≠ i → w j ≤ w' j) → R c f g v φ n i w u ≤ R c f g v φ n i w' u

def Rule (n : ℕ) : Prop := ∀ (i : ι) (w : ι → ℝ) (u : M), (∀ j, 0 ≤ w j) → (∀ j, w j ≤ w i) →
  R c f g v φ n i w u = 0

def Cross (n : ℕ) : Prop := ∀ (i k : ι) (a b a' b' : ι → ℝ) (u : M), i ≠ k →
  (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ b j) → (∀ j, 0 ≤ a' j) → (∀ j, 0 ≤ b' j) →
  a' i = a i → a' k = a k → b' i = b i → b' k = b k →
  (∀ j, j ≠ i → j ≠ k → b j = a j ∧ b' j = a' j ∧ a j ≤ a' j ∧ a' j ≤ b i) →
  a i ≤ b i → b k ≤ a k →
  R c f g v φ n i a u - R c f g v φ n i b u ≤ R c f g v φ n i a' u - R c f g v φ n i b' u
end

section main
variable {c : ℕ → ℝ} {f g : X → ℝ} {v : X → M} {φ : M → ℝ}

omit [DecidableEq ι] in
lemma exists_leader (w : ι → ℝ) : ∃ k, ∀ j, w j ≤ w k := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ w (univ_nonempty (α := ι))
  exact ⟨k, fun j => hk j (mem_univ j)⟩

lemma R_eq_of_leader {n : ℕ} (hr : Rule (ι := ι) c f g v φ n) (i k : ι) (w : ι → ℝ) (u : M)
    (h0 : ∀ j, 0 ≤ w j) (hk : ∀ j, w j ≤ w k) :
    R c f g v φ n i w u = U c f g v φ n k w u - U c f g v φ n i w u := by
  have := hr k w u h0 hk
  unfold R at *; linarith

lemma cross_of {n : ℕ} (hr : Rule (ι := ι) c f g v φ n) (hm : Mono (ι := ι) c f g v φ n)
    (H : ∀ (i k : ι) (a b a' b' : ι → ℝ) (u : M), i ≠ k →
      (∀ j, 0 ≤ a j) → (∀ j, 0 ≤ b j) → (∀ j, 0 ≤ a' j) → (∀ j, 0 ≤ b' j) →
      a' i = a i → a' k = a k → b' i = b i → b' k = b k →
      (∀ j, j ≠ i → j ≠ k → b j = a j ∧ b' j = a' j ∧ a j ≤ a' j ∧ a' j ≤ b i) →
      a i ≤ b i → b k ≤ a k →
      (∀ j, a j ≤ a k) → (∀ j, b j ≤ b k) → (∀ j, a' j ≤ a' k) → (∀ j, b' j ≤ b' k) →
      R c f g v φ n i a u - R c f g v φ n i b u ≤ R c f g v φ n i a' u - R c f g v φ n i b' u) :
    Cross (ι := ι) c f g v φ n := by
  intro i k a b a' b' u hik pa pb pa' pb' e1 e2 e3 e4 ho hab hba
  rcases le_total (b k) (b i) with hc | hc
  · have h1 : R c f g v φ n i b u = 0 := hr i b u pb fun j => by
      by_cases hj : j = i
      · rw [hj]
      by_cases hj2 : j = k
      · rw [hj2]; exact hc
      obtain ⟨q1, -, q3, q4⟩ := ho j hj hj2
      linarith
    have h2 : R c f g v φ n i b' u = 0 := hr i b' u pb' fun j => by
      by_cases hj : j = i
      · rw [hj]
      by_cases hj2 : j = k
      · rw [hj2, e3, e4]; exact hc
      obtain ⟨-, q2, -, q4⟩ := ho j hj hj2
      linarith
    rw [h1, h2]
    have := hm i a a' u pa pa' e1.le fun j hj => by
      by_cases hj2 : j = k
      · rw [hj2, e2]
      exact (ho j hj hj2).2.2.1
    linarith
  · apply H i k a b a' b' u hik pa pb pa' pb' e1 e2 e3 e4 ho hab hba <;> intro j
    all_goals
      by_cases hj : j = i
      · rw [hj]; linarith
      by_cases hj2 : j = k
      · rw [hj2]
      obtain ⟨q1, q2, q3, q4⟩ := ho j hj hj2
      linarith

variable (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < g x) (hc : ∀ r, 0 ≤ c r)
  (hφ : ∀ u, 0 ≤ ∑ x, (f x - g x) * φ (u + v x))

include hg in
lemma U0_sub {i k : ι} (hik : i ≠ k) (w : ι → ℝ) (u : M) :
    U c f g v φ 0 k w u - U c f g v φ 0 i w u
      = (w k - w i) * E1 c i k w * ∑ x, (f x - g x) * φ (u + v x) := by
  simp only [U, V, E_upd]
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have := (hg x).ne'
  rw [← dE_sub c hik]; field_simp; ring

include hg hc hφ in
lemma rule0 : Rule (ι := ι) c f g v φ 0 := by
  intro i w u h0 hi
  obtain ⟨k, hk⟩ := V_eq_U c f g v φ 0 w u
  apply le_antisymm _ (R_nonneg ..)
  unfold R; rw [hk]
  by_cases hki : i = k
  · rw [hki, sub_self]
  rw [U0_sub hg hki]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [hi k]) (E1_nonneg hc _ _ h0)) (hφ u)

include hg hc hφ in
lemma mono0 : Mono (ι := ι) c f g v φ 0 := by
  intro i w w' u h0 h0' h1 h2
  obtain ⟨k, hk⟩ := exists_leader w
  by_cases hki : k = i
  · subst hki; rw [rule0 hg hc hφ k w u h0 hk]; exact R_nonneg ..
  have hik := Ne.symm hki
  rw [R_eq_of_leader (rule0 hg hc hφ) i k w u h0 hk]
  have h4 := U_le_V c f g v φ 0 k w' u
  have h5 := U0_sub (c := c) (v := v) (φ := φ) (f := f) hg hik w u
  have h6 := U0_sub (c := c) (v := v) (φ := φ) (f := f) hg hik w' u
  have h7 : (w k - w i) * E1 c i k w * ∑ x, (f x - g x) * φ (u + v x)
      ≤ (w' k - w' i) * E1 c i k w' * ∑ x, (f x - g x) * φ (u + v x) := by
    refine mul_le_mul_of_nonneg_right ?_ (hφ u)
    refine mul_le_mul ?_ (E1_mono hc i k h0 fun j a _ => h2 j a) (E1_nonneg hc i k h0) ?_
    · linarith [h2 k hki]
    · linarith [h2 k hki, hk i]
  unfold R; linarith

include hg hc hφ in
lemma cross0 : Cross (ι := ι) c f g v φ 0 := by
  have hr := rule0 (ι := ι) hg hc hφ
  refine cross_of hr (mono0 hg hc hφ) ?_
  intro i k a b a' b' u hik pa pb pa' pb' e1 e2 e3 e4 ho hab hba l1 l2 l3 l4
  rw [R_eq_of_leader hr i k a u pa l1, R_eq_of_leader hr i k b u pb l2, R_eq_of_leader hr i k a' u pa' l3,
    R_eq_of_leader hr i k b' u pb' l4]
  simp only [U0_sub hg hik, e1, e2, e3, e4]
  rw [E1_congr (c := c) i k (w := b) (w' := a) fun j x y => (ho j x y).1,
    E1_congr (c := c) i k (w := b') (w' := a') fun j x y => (ho j x y).2.1]
  have q := E1_mono hc i k pa fun j x y => (ho j x y).2.2.1
  have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ (a k - b k) + (b i - a i)) (sub_nonneg.2 q)) (hφ u)
  linarith

omit [Nonempty ι] [Fintype ι] in
lemma upd_self (ρ : ℝ) (i : ι) (w : ι → ℝ) : upd ρ i w i = w i * ρ := by simp [upd]
omit [Nonempty ι] [Fintype ι] in
lemma upd_ne (ρ : ℝ) {i j : ι} (hj : j ≠ i) (w : ι → ℝ) : upd ρ i w j = w j := by simp [upd, hj]
omit [Nonempty ι] [Fintype ι] in
lemma upd_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (i : ι) {w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (j : ι) : 0 ≤ upd ρ i w j := by
  unfold upd; split_ifs; exacts [mul_nonneg (hw j) hρ, hw j]
omit [Nonempty ι] [Fintype ι] in
lemma sw_i (ρ : ℝ) {i k : ι} (hik : i ≠ k) (w : ι → ℝ) :
    ((upd ρ i w) ∘ Equiv.swap i k) i = w k := by simp [upd, hik.symm]
omit [Nonempty ι] [Fintype ι] in
lemma sw_k (ρ : ℝ) (i k : ι) (w : ι → ℝ) : ((upd ρ i w) ∘ Equiv.swap i k) k = w i * ρ := by simp [upd]
omit [Nonempty ι] [Fintype ι] in
lemma sw_o (ρ : ℝ) {i k j : ι} (h1 : j ≠ i) (h2 : j ≠ k) (w : ι → ℝ) :
    ((upd ρ i w) ∘ Equiv.swap i k) j = w j := by simp [upd, Equiv.swap_apply_of_ne_of_ne h1 h2, h1]

include hf hg in
lemma rho_nonneg (x : X) : 0 ≤ f x / g x := div_nonneg (hf x) (hg x).le

include hf hg in
lemma rule_succ {n : ℕ} (hm : Mono (ι := ι) c f g v φ n) : Rule (ι := ι) c f g v φ (n+1) := by
  intro i w u h0 hi
  obtain ⟨k, hk⟩ := V_eq_U c f g v φ (n+1) w u
  apply le_antisymm _ (R_nonneg ..)
  unfold R; rw [hk]
  by_cases hki : k = i
  · subst hki; simp
  rw [U_sub c f g v φ n i k]
  have hik := Ne.symm hki
  refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (hg x).le (sub_nonpos.2 ?_)
  have hρ := rho_nonneg hf hg x
  refine hm i _ _ _ (upd_nonneg hρ _ h0) (fun j => upd_nonneg hρ _ h0 _) ?_ ?_
  · rw [sw_i _ hik, upd_ne _ hik]; exact hi k
  · intro j hj
    by_cases hj2 : j = k
    · subst hj2; rw [sw_k, upd_self]; exact mul_le_mul_of_nonneg_right (hi j) hρ
    · rw [sw_o _ hj hj2, upd_ne _ hj2]

include hf hg in
lemma mono_same {n : ℕ} (hm : Mono (ι := ι) c f g v φ n) (hx : Cross (ι := ι) c f g v φ n)
    {i k : ι} (hik : i ≠ k) (w w' : ι → ℝ) (u : M) (h0 : ∀ j, 0 ≤ w j) (h0' : ∀ j, 0 ≤ w' j)
    (hk : ∀ j, w j ≤ w k) (hk' : ∀ j, w' j ≤ w' k)
    (h1 : w' i ≤ w i) (h2 : ∀ j, j ≠ i → w j ≤ w' j) :
    R c f g v φ (n+1) i w u ≤ R c f g v φ (n+1) i w' u := by
  have hr := rule_succ hf hg hm
  rw [R_eq_of_leader hr i k w u h0 hk, R_eq_of_leader hr i k w' u h0' hk', U_sub, U_sub]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hg x).le
  have hρ := rho_nonneg hf hg x
  set ρ := f x / g x
  set y : ι → ℝ := fun j => if j = i ∨ j = k then w' j else w j with hy
  have yi : y i = w' i := by simp [hy]
  have yk : y k = w' k := by simp [hy]
  have yo : ∀ j, j ≠ i → j ≠ k → y j = w j := fun j a b => by simp [hy, a, b]
  have y0 : ∀ j, 0 ≤ y j := fun j => by simp only [hy]; split_ifs; exacts [h0' j, h0 j]
  have A : R c f g v φ n i (upd ρ k w) (u + v x) ≤ R c f g v φ n i (upd ρ k y) (u + v x) := by
    refine hm i _ _ _ (upd_nonneg hρ _ h0) (upd_nonneg hρ _ y0) ?_ ?_
    · rw [upd_ne _ hik, upd_ne _ hik, yi]; exact h1
    · intro j hj
      by_cases hj2 : j = k
      · subst hj2; rw [upd_self, upd_self, yk]; exact mul_le_mul_of_nonneg_right (h2 j hj) hρ
      · rw [upd_ne _ hj2, upd_ne _ hj2, yo j hj hj2]
  have B : R c f g v φ n i ((upd ρ i y) ∘ Equiv.swap i k) (u + v x)
      ≤ R c f g v φ n i ((upd ρ i w) ∘ Equiv.swap i k) (u + v x) := by
    refine hm i _ _ _ (fun j => upd_nonneg hρ _ y0 _) (fun j => upd_nonneg hρ _ h0 _) ?_ ?_
    · rw [sw_i _ hik, sw_i _ hik, yk]; exact h2 k (Ne.symm hik)
    · intro j hj
      by_cases hj2 : j = k
      · subst hj2; rw [sw_k, sw_k, yi]; exact mul_le_mul_of_nonneg_right h1 hρ
      · rw [sw_o _ hj hj2, sw_o _ hj hj2, yo j hj hj2]
  have C := hx i k (upd ρ k y) ((upd ρ i y) ∘ Equiv.swap i k)
    (upd ρ k w') ((upd ρ i w') ∘ Equiv.swap i k) (u + v x) hik
    (upd_nonneg hρ _ y0) (fun j => upd_nonneg hρ _ y0 _) (upd_nonneg hρ _ h0') (fun j => upd_nonneg hρ _ h0' _)
    (by rw [upd_ne _ hik, upd_ne _ hik, yi]) (by rw [upd_self, upd_self, yk])
    (by rw [sw_i _ hik, sw_i _ hik, yk]) (by rw [sw_k, sw_k, yi])
    (fun j hj hj2 => by
      rw [sw_o _ hj hj2, sw_o _ hj hj2, upd_ne _ hj2, upd_ne _ hj2, sw_i _ hik, yk, yo j hj hj2]
      exact ⟨rfl, rfl, h2 j hj, hk' j⟩)
    (by rw [upd_ne _ hik, sw_i _ hik, yi, yk]; exact hk' i)
    (by rw [upd_self, sw_k, yi, yk]; exact mul_le_mul_of_nonneg_right (hk' i) hρ)
  linarith

include hf hg in
lemma mono_succ {n : ℕ} (hm : Mono (ι := ι) c f g v φ n) (hx : Cross (ι := ι) c f g v φ n) :
    Mono (ι := ι) c f g v φ (n+1) := by
  intro i w w' u h0 h0' h1 h2
  have hr := rule_succ hf hg hm
  obtain ⟨k, hk⟩ := exists_leader w
  obtain ⟨l, hl⟩ := exists_leader w'
  by_cases hki : k = i
  · subst hki; rw [hr k w u h0 hk]; exact R_nonneg ..
  by_cases hli : l = i
  · subst hli
    rw [hr l w u h0 fun j => ?_]; · exact R_nonneg ..
    by_cases hj : j = l
    · rw [hj]
    exact (h2 j hj).trans ((hl j).trans h1)
  set y : ι → ℝ := Function.update w l (w k) with hy
  have yl : y l = w k := by simp [hy]
  have yo : ∀ j, j ≠ l → y j = w j := fun j hj => by simp [hy, hj]
  have yk : y k = w k := by by_cases e : k = l; (· rw [e, yl, e]); exact yo k e
  have yle : ∀ j, y j ≤ w k := fun j => by
    by_cases e : j = l
    · rw [e, yl]
    · rw [yo j e]; exact hk j
  have y0 : ∀ j, 0 ≤ y j := fun j => by
    by_cases e : j = l
    · rw [e, yl]; exact h0 k
    · rw [yo j e]; exact h0 j
  have yi : y i = w i := yo i (Ne.symm hli)
  refine le_trans (mono_same hf hg hm hx (Ne.symm hki) w y u h0 y0 hk (by rw [yk]; exact yle)
    yi.le fun j hj => ?_)
    (mono_same hf hg hm hx (Ne.symm hli) y w' u y0 h0' (by rw [yl]; exact yle) hl (by rw [yi]; exact h1) fun j hj => ?_)
  · by_cases e : j = l
    · rw [e, yl]; exact hk l
    · rw [yo j e]
  · by_cases e : j = l
    · rw [e, yl]; exact (h2 k hki).trans (hl k)
    · rw [yo j e]; exact h2 j hj

include hf hg in
lemma cross_succ {n : ℕ} (hm : Mono (ι := ι) c f g v φ n) (hx : Cross (ι := ι) c f g v φ n) :
    Cross (ι := ι) c f g v φ (n+1) := by
  have hr := rule_succ hf hg hm
  refine cross_of hr (mono_succ hf hg hm hx) ?_
  intro i k a b a' b' u hik pa pb pa' pb' e1 e2 e3 e4 ho hab hba l1 l2 l3 l4
  rw [R_eq_of_leader hr i k a u pa l1, R_eq_of_leader hr i k b u pb l2, R_eq_of_leader hr i k a' u pa' l3,
    R_eq_of_leader hr i k b' u pb' l4]
  simp only [U_sub c f g v φ n i k]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  have hρ := rho_nonneg hf hg x
  set ρ := f x / g x
  have A := hx i k (upd ρ k a) (upd ρ k b) (upd ρ k a') (upd ρ k b') (u + v x) hik
    (upd_nonneg hρ _ pa) (upd_nonneg hρ _ pb) (upd_nonneg hρ _ pa') (upd_nonneg hρ _ pb')
    (by rw [upd_ne _ hik, upd_ne _ hik, e1]) (by rw [upd_self, upd_self, e2])
    (by rw [upd_ne _ hik, upd_ne _ hik, e3]) (by rw [upd_self, upd_self, e4])
    (fun j hj hj2 => by
      simp only [upd_ne _ hj2, upd_ne _ hik]; exact ho j hj hj2)
    (by simp only [upd_ne _ hik]; exact hab)
    (by simp only [upd_self]; exact mul_le_mul_of_nonneg_right hba hρ)
  have B := hx i k ((upd ρ i b) ∘ Equiv.swap i k) ((upd ρ i a) ∘ Equiv.swap i k)
    ((upd ρ i b') ∘ Equiv.swap i k) ((upd ρ i a') ∘ Equiv.swap i k) (u + v x) hik
    (fun j => upd_nonneg hρ _ pb _) (fun j => upd_nonneg hρ _ pa _)
    (fun j => upd_nonneg hρ _ pb' _) (fun j => upd_nonneg hρ _ pa' _)
    (by simp only [sw_i _ hik, e4]) (by simp only [sw_k, e3])
    (by simp only [sw_i _ hik, e2]) (by simp only [sw_k, e1])
    (fun j hj hj2 => by
      obtain ⟨q1, q2, q3, q4⟩ := ho j hj hj2
      simp only [sw_o _ hj hj2, sw_i _ hik, q1, q2]
      exact ⟨trivial, trivial, q3, q4.trans ((l2 i).trans hba)⟩)
    (by simp only [sw_i _ hik]; exact hba)
    (by simp only [sw_k]; exact mul_le_mul_of_nonneg_right hab hρ)
  rw [← mul_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by linarith) (hg x).le

include hf hg hc hφ in
theorem all_n (n : ℕ) :
    Rule (ι := ι) c f g v φ n ∧ Mono (ι := ι) c f g v φ n ∧ Cross (ι := ι) c f g v φ n := by
  induction n with
  | zero => exact ⟨rule0 hg hc hφ, mono0 hg hc hφ, cross0 hg hc hφ⟩
  | succ n ih => exact ⟨rule_succ hf hg ih.2.1, mono_succ hf hg ih.2.1 ih.2.2, cross_succ hf hg ih.2.1 ih.2.2⟩
end main

/-- Expected utility of strategy `π` (history, oldest first, to arm) when arm `i` has law `law i`. -/
noncomputable def EU (v : X → M) (φ : M → ℝ) (law : ι → X → ℝ) : ℕ → (List X → ι) → M → ℝ
  | 0, _, u => φ u
  | n+1, π, u => ∑ x, law (π []) x * EU v φ law n (fun l => π (x :: l)) (u + v x)

/-- Bayes value (unnormalised): the good arms are exactly `S` with weight `c |S| * ∏ j ∈ S, w j`. -/
noncomputable def BV (c : ℕ → ℝ) (f g : X → ℝ) (v : X → M) (φ : M → ℝ) (n : ℕ) (π : List X → ι)
    (w : ι → ℝ) (u : M) : ℝ :=
  ∑ S : Finset ι, (c S.card * ∏ j ∈ S, w j) * EU v φ (fun i => if i ∈ S then f else g) n π u

/-- odds after history `l` -/
noncomputable def post (f g : X → ℝ) (π : List X → ι) (w : ι → ℝ) : List X → ι → ℝ
  | [] => w
  | x :: l => post f g (fun l => π (x :: l)) (upd (f x / g x) (π []) w) l

def Greedy (f g : X → ℝ) (n : ℕ) (π : List X → ι) (w : ι → ℝ) : Prop :=
  ∀ l : List X, l.length < n → ∀ j, post f g π w l j ≤ post f g π w l (π l)

variable {c : ℕ → ℝ} {f g : X → ℝ} {v : X → M} {φ : M → ℝ}

omit [Nonempty ι] in
lemma BV_succ (hg : ∀ x, 0 < g x) (n : ℕ) (π : List X → ι) (w : ι → ℝ) (u : M) :
    BV c f g v φ (n+1) π w u = ∑ x, g x * BV c f g v φ n (fun l => π (x :: l)) (upd (f x / g x) (π []) w) (u + v x) := by
  simp only [BV, EU, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun S _ => ?_
  have hx := (hg x).ne'
  by_cases e : π [] ∈ S
  · have h1 : ∏ j ∈ S, upd (f x / g x) (π []) w j = (∏ j ∈ S, w j) * (f x / g x) := by
      rw [← mul_prod_erase S _ e, ← mul_prod_erase S w e, upd_self,
        prod_congr rfl fun j hj => upd_ne _ (mem_erase.1 hj).1 w]; ring
    rw [h1, if_pos e]; field_simp
  · have h1 : ∏ j ∈ S, upd (f x / g x) (π []) w j = ∏ j ∈ S, w j :=
      prod_congr rfl fun j hj => upd_ne _ (fun h : j = π [] => e (by rw [← h]; exact hj)) w
    rw [h1, if_neg e]; ring

lemma BV_le_V (hg : ∀ x, 0 < g x) (n : ℕ) : ∀ (π : List X → ι) (w : ι → ℝ) (u : M),
    BV c f g v φ n π w u ≤ V c f g v φ n w u := by
  induction n with
  | zero => intro π w u; simp [BV, EU, V, E, sum_mul]
  | succ n ih =>
    intro π w u
    rw [BV_succ hg]
    exact le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih _ _ _) (hg x).le) (U_le_V c f g v φ n (π []) w u)

lemma BV_greedy (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < g x) (hc : ∀ r, 0 ≤ c r)
    (hφ : ∀ u, 0 ≤ ∑ x, (f x - g x) * φ (u + v x)) (n : ℕ) :
    ∀ (π : List X → ι) (w : ι → ℝ) (u : M), (∀ j, 0 ≤ w j) → Greedy f g n π w →
    BV c f g v φ n π w u = V c f g v φ n w u := by
  induction n with
  | zero => intro π w u _ _; simp [BV, EU, V, E, sum_mul]
  | succ n ih =>
    intro π w u h0 hπ
    have h1 := (all_n (ι := ι) hf hg hc hφ n).1 (π []) w u h0 (fun j => hπ [] (by simp) j)
    rw [BV_succ hg, eq_of_sub_eq_zero h1]
    refine sum_congr rfl fun x _ => ?_
    rw [ih _ _ _ (upd_nonneg (rho_nonneg hf hg x) _ h0) fun l hl j => hπ (x :: l) (by simpa using hl) j]

/-- **Theorem B.** -/
theorem greedy_optimal (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 < g x) (hc : ∀ r, 0 ≤ c r)
    (hφ : ∀ u, 0 ≤ ∑ x, (f x - g x) * φ (u + v x)) (n : ℕ) (π π' : List X → ι) (w : ι → ℝ) (u : M)
    (h0 : ∀ j, 0 ≤ w j) (hπ : Greedy f g n π w) : BV c f g v φ n π' w u ≤ BV c f g v φ n π w u := by
  rw [BV_greedy hf hg hc hφ n π w u h0 hπ]; exact BV_le_V hg n π' w u

#print axioms greedy_optimal
end FeldmanOdds
