import Bound
noncomputable section
namespace Randic
open Limb Filter
variable {r t : ℝ}

def sprig := fork (line tip) (line tip)
def spine : ℕ → Limb
  | 0 => sprig
  | k+1 => fan sprig sprig (spine k)
def pad : ℕ → Limb → Limb
  | 0, a => a
  | m+1, a => line (pad m a)

lemma pad_spec (m : ℕ) (a : Limb) (t : ℝ) :
    edges (pad m a) = edges a + m ∧ (branched (pad m a) ↔ branched a) ∧
    X t (pad m a) 1 = X t a 1 := by
  induction m with
  | zero => simp [pad]
  | succ m ih => simp [pad, edges, branched, X_line, ih, Nat.add_assoc]

lemma spine_edges (k : ℕ) : edges (spine k) = 5 + 11*k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [spine, edges, ih, show edges sprig = 5 from rfl]; omega

lemma sprig_gain (t : ℝ) : X t sprig (V t) = A t := by
  simp [sprig, X_fork, X_line, X_tip]

lemma spine_gain (k : ℕ) (t : ℝ) : X t (spine k) (V t) = k * F t + A t := by
  induction k with
  | zero => simp [spine, sprig_gain]
  | succ k ih =>
    rw [spine, X_fan, ih, sprig_gain, F_eq]; push_cast; ring

def family (k m : ℕ) := line (pad m (spine (k+1)))

lemma family_spec (k m : ℕ) (t : ℝ) :
    edges (family k m) + 1 = 18 + 11*k + m ∧ branched (family k m) ∧
    X t (family k m) (U t) = (k+1:ℝ)*F t + A t - (1-V t)^2 := by
  obtain ⟨he,hb,hx⟩ := pad_spec m (spine (k+1)) t
  unfold family
  refine ⟨?_,?_,?_⟩
  · rw [edges, he, spine_edges]; omega
  · rw [branched,hb,spine,branched]; trivial
  · rw [X_line, hx, spine, X_fan, sprig_gain, spine_gain, F_eq]; ring

theorem eventual_win (hr : Root r) (hlt : r < t) :
    ∀ᶠ n : ℕ in atTop, ∃ a, edges a + 1 = n ∧ branched a ∧ 0 < X t a (U t) := by
  have hf := hr.right hlt
  obtain ⟨k,hk⟩ := exists_nat_gt (((1-V t)^2 - A t) / F t)
  rw [div_lt_iff₀ hf] at hk
  filter_upwards [eventually_ge_atTop (18+11*k)] with n hn
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨he,hb,hx⟩ := family_spec k m t
  refine ⟨family k m, he.trans hm.symm, hb, ?_⟩
  rw [hx]; linarith

/-- A double fork on ten vertices, extended along an arm. -/
def pair (m : ℕ) := line (pad m (fork (line tip) sprig))

lemma pair_spec (m : ℕ) (t : ℝ) :
    edges (pair m) + 1 = 10 + m ∧ branched (pair m) ∧
    X t (pair m) (U t) = 2*U t + 4*W t + (4/9:ℝ)^t - 7 := by
  obtain ⟨he,hb,hx⟩ := pad_spec m (fork (line tip) sprig) t
  unfold pair
  refine ⟨?_,?_,?_⟩
  · rw [edges, he, show edges (fork (line tip) sprig) = 8 from rfl]; omega
  · rw [branched,hb,branched]; trivial
  · have h := C_eq t
    unfold C at h
    rw [X_line, hx, X_fork, sprig, X_fork]
    simp only [X_line, X_tip, A_eq]
    linarith

lemma pair_win (n : ℕ) (hn : 10 ≤ n) :
    ∃ a, edges a + 1 = n ∧ branched a ∧ 0 < X 1 a (U 1) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨he,hb,hx⟩ := pair_spec m 1
  exact ⟨pair m, he.trans hm.symm, hb, by rw [hx]; norm_num [U,W]⟩

end Randic
