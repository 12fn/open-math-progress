import Mathlib
namespace OMA.A198014Work

/-- Number of first-pentagon positions admitted by the five-side inequalities. -/
def pentWays (a b c d : ℕ) : ℕ :=
  if c ≤ a then
    min a (min (a+b+1-d) (b+c)) - max (a-c-d) (b-d) +
      if b ≤ a+d ∧ d ≤ b ∧ a+1 ≤ b+c then 1 else 0
  else 0

theorem pentWays_zero {a b c d : ℕ} (h : a < c) : pentWays a b c d = 0 := by
  simp [pentWays, Nat.not_le.mpr h]

theorem pentWays_shell (a b d : ℕ) (ha : a ≤ b+1) (hd : d ≤ b) :
    pentWays (a+1) (b+2) (b+2) (d+2) +
      pentWays (b+1) (b+2) (d+1) (a+2) +
      pentWays (b+1) (d+1) (a+1) (b+2) +
      pentWays d (a+1) (b+1) (b+2) = a+d+3 := by
  unfold pentWays
  split_ifs <;> omega

def fiveValid (a b c d e : ℕ) : Prop :=
  a ≤ c+d ∧ b ≤ d+e ∧ c ≤ e+a ∧ d ≤ a+b ∧ e ≤ b+c

instance (a b c d e : ℕ) : Decidable (fiveValid a b c d e) := by
  unfold fiveValid
  infer_instance

theorem pentWays_count (a b c d : ℕ) (hb : 0<b) (hd : 0<d) :
    pentWays a b c d =
      ((Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1))).card +
        if fiveValid 0 (b-1) c (d-1) a then 1 else 0 := by
  by_cases hc : c ≤ a
  · have hi : (Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1)) =
        Finset.Ico (max (a-c-d) (b-d)) (min a (min (a+b+1-d) (b+c))) := by
      ext i
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
      unfold fiveValid
      omega
    have he : fiveValid 0 (b-1) c (d-1) a ↔
        b ≤ a+d ∧ d ≤ b ∧ a+1 ≤ b+c := by unfold fiveValid; omega
    rw [hi, Nat.card_Ico]
    simp only [pentWays,if_pos hc]
    split_ifs <;> unfold fiveValid at * <;> omega
  · have hi : (Finset.range a).filter (fun i => fiveValid (a-1-i) b c (d-1) (i+1)) = ∅ := by
      ext i
      rw [Finset.mem_filter,Finset.mem_range]
      simp only [Finset.notMem_empty,iff_false]
      unfold fiveValid
      omega
    have he : ¬ fiveValid 0 (b-1) c (d-1) a := by unfold fiveValid; omega
    simp [pentWays,hc,hi,he]

structure QuadRecurrence (Q : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  rotate : ∀ a b c d, Q a b c d = Q b c d a
  reflect : ∀ a b c d, Q a b c d = Q d c b a
  zero : ∀ b c, Q 0 b c 0 = 0
  peel : ∀ a b c d, 0 < b → 0 < d →
    Q a b c d = Q (a+1) (b-1) c (d-1) + pentWays a b c d

namespace QuadRecurrence
variable {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : QuadRecurrence Q)
include h

theorem peel1 (a b c d : ℕ) (ha : 0<a) (hc : 0<c) :
    Q a b c d = Q (a-1) (b+1) (c-1) d + pentWays b c d a := by
  rw [h.rotate a b c d, h.peel b c d a hc ha,
    ← h.rotate (a-1) (b+1) (c-1) d]

theorem peel2 (a b c d : ℕ) (hb : 0<b) (hd : 0<d) :
    Q a b c d = Q a (b-1) (c+1) (d-1) + pentWays c d a b := by
  rw [h.rotate a b c d, h.rotate b c d a, h.peel c d a b hd hb,
    ← h.rotate (b-1) (c+1) (d-1) a, ← h.rotate a (b-1) (c+1) (d-1)]

theorem peel3 (a b c d : ℕ) (ha : 0<a) (hc : 0<c) :
    Q a b c d = Q (a-1) b (c-1) (d+1) + pentWays d a b c := by
  rw [← h.rotate d a b c, h.peel d a b c ha hc,
    h.rotate (d+1) (a-1) b (c-1)]

theorem shell (a b d : ℕ) (ha : a ≤ b+1) (hd : d ≤ b) :
    Q (a+1) (b+2) (b+2) (d+2) = Q a (b+1) (b+1) (d+1) + (a+d+3) := by
  have h0 := h.peel (a+1) (b+2) (b+2) (d+2) (by omega) (by omega)
  have h1 := h.peel1 (a+2) (b+1) (b+2) (d+1) (by omega) (by omega)
  have h2 := h.peel2 (a+1) (b+2) (b+1) (d+1) (by omega) (by omega)
  have h3 := h.peel3 (a+1) (b+1) (b+2) d (by omega) (by omega)
  have hp := pentWays_shell a b d ha hd
  simp [Nat.add_assoc] at h0 h1 h2 h3
  omega

theorem shrink_long_of_pos (a b d : ℕ) (ha : a ≤ b) (hd : d+1 ≤ b) :
    Q a (b+1) (b+1) (d+1) = Q a b b (d+1) := by
  have h0 := h.peel a (b+1) (b+1) (d+1) (by omega) (by omega)
  have h3 := h.peel3 (a+1) b (b+1) d (by omega) (by omega)
  rw [pentWays_zero (by omega : a < b+1)] at h0
  rw [pentWays_zero (by omega : d < b)] at h3
  simp at h0 h3
  omega

theorem shrink_long (a b d : ℕ) (ha : a ≤ b) (hd : d ≤ b) :
    Q a (b+1) (b+1) d = Q a b b d := by
  cases d with
  | succ d => exact h.shrink_long_of_pos a b d ha hd
  | zero =>
    cases a with
    | zero => simp [h.zero]
    | succ a =>
      rw [h.reflect, h.reflect (a+1) b b 0]
      exact h.shrink_long_of_pos 0 b a (by omega) ha

theorem long_eq_max (a d L : ℕ) (ha : a ≤ L) (hd : d ≤ L) :
    Q a L L d = Q a (max a d) (max a d) d := by
  have hm : max a d ≤ L := max_le ha hd
  induction L, hm using Nat.le_induction with
  | base => rfl
  | succ L hL ih =>
    rw [h.shrink_long a L d (by omega) (by omega)]
    exact ih (by omega) (by omega)

theorem edge_step (d : ℕ) :
    Q 0 (d+3) (d+3) (d+3) = Q 0 d d d + (d+3) := by
  have h0 := h.peel 0 (d+3) (d+3) (d+3) (by omega) (by omega)
  have h1 := h.peel1 1 (d+2) (d+3) (d+2) (by omega) (by omega)
  have h2 := h.peel2 0 (d+3) (d+2) (d+2) (by omega) (by omega)
  have h3 := h.peel 0 (d+2) (d+3) (d+1) (by omega) (by omega)
  have h4 := h.peel1 1 (d+1) (d+3) d (by omega) (by omega)
  have h5 := h.long_eq_max 0 d (d+2) (by omega) (by omega)
  have hp : pentWays 0 (d+3) (d+3) (d+3) +
      pentWays (d+2) (d+3) (d+2) 1 +
      pentWays (d+2) (d+2) 0 (d+3) +
      pentWays 0 (d+2) (d+3) (d+1) +
      pentWays (d+1) (d+3) d 1 = d+3 := by
    unfold pentWays
    split_ifs <;> omega
  simp [Nat.add_assoc] at h0 h1 h2 h3 h4 h5
  omega

theorem edge_one : Q 0 1 1 1 = 1 := by
  have h0 := h.peel 0 1 1 1 (by decide) (by decide)
  have h1 := h.peel1 1 0 1 0 (by decide) (by decide)
  norm_num [pentWays,h.zero] at h0 h1
  omega

theorem edge_two : Q 0 2 2 2 = 2 := by
  have h0 := h.peel 0 2 2 2 (by decide) (by decide)
  have h1 := h.peel1 1 1 2 1 (by decide) (by decide)
  have h2 := h.peel2 0 2 1 1 (by decide) (by decide)
  norm_num [pentWays,h.zero] at h0 h1 h2
  omega

theorem edge_formula (d : ℕ) : Q 0 d d d = (d+1)*(d+2)/6 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d<3
    · interval_cases d
      · simp [h.zero]
      · simpa using h.edge_one
      · simpa using h.edge_two
    · obtain ⟨k,rfl⟩ : ∃ k, d=k+3 := ⟨d-3,by omega⟩
      rw [h.edge_step, ih k (by omega)]
      have hp : (k+3+1)*(k+3+2) = (k+1)*(k+2)+6*(k+3) := by ring
      omega

theorem unit_square : Q 1 1 1 1 = 2 := by
  have h0 := h.peel 1 1 1 1 (by decide) (by decide)
  have h1 := h.peel1 2 0 1 0 (by decide) (by decide)
  have hz : Q 1 1 0 0 = 0 := by rw [← h.rotate 0 1 1 0]; exact h.zero _ _
  norm_num [pentWays,h.zero,hz] at h0 h1
  omega

theorem equal_long_formula_le (a d L : ℕ) (had : a ≤ d) (hdL : d ≤ L) :
    Q a L L d = (a^2+4*a*d+d^2+3*a+3*d+2)/6 := by
  induction a generalizing d L with
  | zero =>
    rw [h.long_eq_max 0 d L (by omega) hdL]
    simp only [zero_pow (by decide : 2≠0), mul_zero, zero_mul, zero_add, max_eq_right (Nat.zero_le d)]
    rw [h.edge_formula]
    congr 1
    ring
  | succ a ih =>
    by_cases hd : d<2
    · have ha : a=0 := by omega
      have hd : d=1 := by omega
      subst a d
      rw [h.long_eq_max 1 1 L (by omega) (by omega)]
      norm_num [h.unit_square]
    · obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
      obtain ⟨b,rfl⟩ : ∃ b, L=b+2 := ⟨L-2,by omega⟩
      rw [h.shell a b k (by omega) (by omega), ih (k+1) (b+1) (by omega) (by omega)]
      have hp : (a+1)^2+4*(a+1)*(k+2)+(k+2)^2+3*(a+1)+3*(k+2)+2 =
          (a^2+4*a*(k+1)+(k+1)^2+3*a+3*(k+1)+2)+6*(a+k+3) := by ring
      omega

theorem equal_long_formula (a d L : ℕ) (ha : a ≤ L) (hd : d ≤ L) :
    Q a L L d = (a^2+4*a*d+d^2+3*a+3*d+2)/6 := by
  by_cases had : a ≤ d
  · exact h.equal_long_formula_le a d L had hd
  · rw [h.reflect, h.equal_long_formula_le d a L (by omega) ha]
    congr 1
    ring

theorem first_side_formula (a d L : ℕ) (hd : 0<d) (hL : a+d ≤ L) :
    Q a (L+1) L d = ((a+1)^2+4*(a+1)*(d-1)+(d-1)^2+3*(a+1)+3*(d-1)+2)/6 := by
  have hp := h.peel a (L+1) L d (by omega) hd
  rw [pentWays_zero (by omega : a<L)] at hp
  simpa using hp.trans (by
    simpa using h.equal_long_formula (a+1) (d-1) L (by omega) (by omega))

theorem second_corner_formula (n : ℕ) (hn : 0<n) :
    Q 0 (n-1) n n = (n*(n+1))/6 := by
  by_cases hs : n<2
  · have : n=1 := by omega
    subst n
    have hh : Q 0 0 1 1 = 0 := by rw [h.rotate]; exact h.zero _ _
    simpa using hh
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have h0 := h.peel 0 (k+1) (k+2) (k+2) (by omega) (by omega)
    have h1 := h.peel1 1 k (k+2) (k+1) (by omega) (by omega)
    have he := h.edge_formula (k+1)
    rw [pentWays_zero (by omega : 0<k+2)] at h0
    rw [pentWays_zero (by omega : k<k+1)] at h1
    simp [Nat.add_assoc] at h0 h1 he ⊢
    omega

theorem third_corner_formula (n : ℕ) (hn : 0<n) :
    Q 0 (n-1) n (n-1) = ((n-1)*n)/6 := by
  by_cases hs : n<2
  · have : n=1 := by omega
    subst n
    simpa using h.zero 0 1
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    have h0 := h.peel 0 (k+1) (k+2) (k+1) (by omega) (by omega)
    have h1 := h.peel1 1 k (k+2) k (by omega) (by omega)
    have he := h.equal_long_formula 0 k (k+1) (by omega) (by omega)
    rw [pentWays_zero (by omega : 0<k+2)] at h0
    have hp : pentWays k (k+2) k 1 = 0 := by unfold pentWays; split_ifs <;> omega
    rw [hp] at h1
    have hh : (k+1)*(k+2) = k^2+3*k+2 := by ring
    simp [Nat.add_assoc] at h0 h1 he ⊢
    omega

end QuadRecurrence
end OMA.A198014Work
