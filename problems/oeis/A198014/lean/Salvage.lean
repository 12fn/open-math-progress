import OMAStatements.S_oeis_a198014

-- Quadrilateral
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

-- RowArithmetic
namespace OMA.A198014Work

def quadValue (a d : ℕ) : ℕ := (a^2+4*a*d+d^2+3*a+3*d+2)/6

theorem quadValue_symm (a d : ℕ) : quadValue a d = quadValue d a := by
  unfold quadValue
  congr 1
  ring

theorem quadValue_succ (a d : ℕ) :
    quadValue (a+1) (d+1) = quadValue a d + a+d+2 := by
  have hp : (a+1)^2+4*(a+1)*(d+1)+(d+1)^2+3*(a+1)+3*(d+1)+2 =
      (a^2+4*a*d+d^2+3*a+3*d+2)+6*(a+d+2) := by ring
  unfold quadValue
  omega

def rowSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n+1), quadValue (n-i) i

theorem rowSum_step (n : ℕ) :
    rowSum (n+2) = rowSum n + (n+1)*(n+2) + 2*quadValue 0 (n+2) := by
  unfold rowSum
  rw [show n+2+1=(n+1)+1+1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ']
  have hm : (∑ i ∈ Finset.range (n+1), quadValue (n+2-(i+1)) (i+1)) =
      (∑ i ∈ Finset.range (n+1), quadValue (n-i) i) + (n+1)*(n+2) := by
    calc
      _ = ∑ i ∈ Finset.range (n+1), (quadValue (n-i) i + (n+2)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi : i ≤ n := by simpa using Finset.mem_range.mp hi
        rw [show n+2-(i+1)=n-i+1 by omega,quadValue_succ]
        omega
      _ = _ := by simp [Finset.sum_add_distrib, mul_comm]
  rw [hm]
  simp only [Nat.sub_self, Nat.sub_zero, quadValue_symm (n+2) 0]
  ring

def predictedRow (n : ℕ) : ℕ := (2*(n+1)^3+2)/9

theorem predictedRow_step (n : ℕ) :
    predictedRow (n+2) = predictedRow n + (n+1)*(n+2) + 2*quadValue 0 (n+2) := by
  let k := n/6
  let r := n%6
  have hn : n=6*k+r := by dsimp [k,r]; omega
  have hr : r<6 := Nat.mod_lt _ (by decide)
  rw [hn]
  interval_cases r <;> norm_num [predictedRow,quadValue] <;> ring_nf <;> omega

theorem rowSum_formula (n : ℕ) : rowSum n = (2*(n+1)^3+2)/9 := by
  change rowSum n = predictedRow n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<2
    · interval_cases n <;> norm_num [rowSum,quadValue,predictedRow]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
      rw [rowSum_step, ih k (by omega), predictedRow_step]

theorem marked_arithmetic (n : ℕ) (hn : 0<n) :
    2*rowSum n + rowSum (n-1) =
      (2*n*(n+1)^2+1)/3 + (2*n+2)/3 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
  simp only [Nat.add_sub_cancel, rowSum_formula]
  let k := m/6
  let r := m%6
  have hm : m=6*k+r := by dsimp [k,r]; omega
  have hr : r<6 := Nat.mod_lt _ (by decide)
  rw [hm]
  interval_cases r <;> norm_num <;> ring_nf <;> omega

theorem edge_difference (n : ℕ) (hn : 0<n) :
    quadValue 0 n = quadValue 0 (n-2) + (2*n+2)/3 := by
  by_cases hs : n<2
  · have : n=1 := by omega
    subst n
    norm_num [quadValue]
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    simp only [Nat.add_sub_cancel]
    let k := m/6
    let r := m%6
    have hm : m=6*k+r := by dsimp [k,r]; omega
    have hr : r<6 := Nat.mod_lt _ (by decide)
    rw [hm]
    interval_cases r <;> norm_num [quadValue] <;> ring_nf <;> omega

end OMA.A198014Work

-- ShellCount
namespace OMA.A198014Work

def shellCount (Q : ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  ((∑ i ∈ Finset.range n, Q (n-1-i) (n+1) n (i+1)) + Q 0 n n n) +
  ((∑ i ∈ Finset.range n, Q (n-1-i) n n (i+1)) + Q 0 (n-1) n n) +
  ((∑ i ∈ Finset.range (n-1), Q (n-2-i) n n (i+1)) + Q 0 (n-1) n (n-1))

theorem quadValue_zero (d : ℕ) : quadValue 0 d = (d+1)*(d+2)/6 := by
  unfold quadValue
  congr 1
  ring

namespace QuadRecurrence
variable {Q : ℕ → ℕ → ℕ → ℕ → ℕ} (h : QuadRecurrence Q)
include h

theorem second_corner_quad (n : ℕ) (hn : 0<n) :
    Q 0 (n-1) n n = quadValue 0 (n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1 := ⟨n-1,by omega⟩
  simpa [quadValue_zero] using h.second_corner_formula (k+1) (by omega)

theorem third_corner_quad (n : ℕ) (hn : 0<n) :
    Q 0 (n-1) n (n-1) = quadValue 0 (n-2) := by
  by_cases hs : n<2
  · have : n=1 := by omega
    subst n
    simpa [quadValue] using h.zero 0 1
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
    simpa [quadValue_zero, Nat.add_assoc] using h.third_corner_formula (k+2) (by omega)

theorem first_shell_row (n : ℕ) :
    (∑ i ∈ Finset.range n, Q (n-1-i) (n+1) n (i+1)) + Q 0 n n n = rowSum n := by
  have hi : (∑ i ∈ Finset.range n, Q (n-1-i) (n+1) n (i+1)) =
      ∑ i ∈ Finset.range n, quadValue (n-i) i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i<n := Finset.mem_range.mp hi
    have hh := h.first_side_formula (n-1-i) (i+1) n (by omega) (by omega)
    simpa [quadValue, show n-1-i+1=n-i by omega] using hh
  rw [hi,h.equal_long_formula 0 n n (by omega) (by omega)]
  unfold rowSum
  rw [Finset.sum_range_succ]
  simp [quadValue]

theorem second_shell_row (n : ℕ) (hn : 0<n) :
    ((∑ i ∈ Finset.range n, Q (n-1-i) n n (i+1)) + Q 0 (n-1) n n) + quadValue 0 n =
      rowSum n + quadValue 0 (n-1) := by
  have hi : (∑ i ∈ Finset.range n, Q (n-1-i) n n (i+1)) =
      ∑ i ∈ Finset.range n, quadValue (n-(i+1)) (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i<n := Finset.mem_range.mp hi
    have hh := h.equal_long_formula (n-1-i) (i+1) n (by omega) (by omega)
    simpa [quadValue, Nat.sub_sub, Nat.add_comm] using hh
  rw [hi,h.second_corner_quad n hn]
  unfold rowSum
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,quadValue_symm n 0]
  omega

theorem third_shell_row (n : ℕ) (hn : 0<n) :
    ((∑ i ∈ Finset.range (n-1), Q (n-2-i) n n (i+1)) + Q 0 (n-1) n (n-1)) +
        quadValue 0 (n-1) = rowSum (n-1) + quadValue 0 (n-2) := by
  have hi : (∑ i ∈ Finset.range (n-1), Q (n-2-i) n n (i+1)) =
      ∑ i ∈ Finset.range (n-1), quadValue (n-1-(i+1)) (i+1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi : i<n-1 := Finset.mem_range.mp hi
    have hh := h.equal_long_formula (n-2-i) (i+1) n (by omega) (by omega)
    simpa [quadValue, show n-2-i=n-1-(i+1) by omega] using hh
  rw [hi,h.third_corner_quad n hn]
  unfold rowSum
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero,quadValue_symm (n-1) 0]
  omega

theorem shellCount_formula (n : ℕ) (hn : 0<n) :
    shellCount Q n = (2*n*(n+1)^2+1)/3 := by
  have h1 := h.first_shell_row n
  have h2 := h.second_shell_row n hn
  have h3 := h.third_shell_row n hn
  have he := edge_difference n hn
  have hm := marked_arithmetic n hn
  unfold shellCount
  omega

end QuadRecurrence
end OMA.A198014Work

-- Pentagonal
namespace OMA.A198014Work

def sixValid (a b c d e f : ℕ) : Prop :=
  2*a+b+f = c+2*d+e ∧ a+2*b+c = d+2*e+f
instance (a b c d e f : ℕ) : Decidable (sixValid a b c d e f) := by
  unfold sixValid
  infer_instance

def fiveWays (a b c d e : ℕ) : ℕ :=
  ((Finset.range a).filter (fun i => sixValid (a-1-i) b c d (e-1) (i+1))).card +
  if sixValid 0 (b-1) c d (e-1) a then 1 else 0

theorem sixValid_insert (a b c d e i : ℕ) (hb : 0<b) (he : 0<e) (hi : i<a) :
    sixValid (a-1-i) b c d (e-1) (i+1) ↔ a=c+d ∧ b+c=e+i := by
  unfold sixValid
  omega

theorem sixValid_end (a b c d e : ℕ) (hb : 0<b) (he : 0<e) :
    sixValid 0 (b-1) c d (e-1) a ↔ a=c+d ∧ b=d+e := by
  unfold sixValid
  omega

theorem fiveWays_formula (a b c d e : ℕ) (hb : 0<b) (he : 0<e) :
    fiveWays a b c d e = if a=c+d ∧ b≤d+e ∧ e≤b+c then 1 else 0 := by
  have hi : (Finset.range a).filter (fun i => sixValid (a-1-i) b c d (e-1) (i+1)) =
      if a=c+d ∧ b<d+e ∧ e≤b+c then {b+c-e} else ∅ := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range]
    by_cases h : a=c+d ∧ b<d+e ∧ e≤b+c
    · rw [if_pos h,Finset.mem_singleton]
      constructor
      · rintro ⟨hi,hv⟩
        have := (sixValid_insert a b c d e i hb he hi).mp hv
        omega
      · intro hi
        have hia : i<a := by omega
        exact ⟨hia,(sixValid_insert a b c d e i hb he hia).mpr (by omega)⟩
    · rw [if_neg h]
      simp only [Finset.notMem_empty,iff_false,not_and]
      intro hi hv
      have := (sixValid_insert a b c d e i hb he hi).mp hv
      omega
  unfold fiveWays
  rw [hi]
  split_ifs <;> simp_all [sixValid] <;> omega

theorem fiveValid_rotate (a b c d e : ℕ) :
    fiveValid a b c d e ↔ fiveValid b c d e a := by
  unfold fiveValid
  omega

theorem fiveValid_peel (a b c d e : ℕ) (hb : 0<b) (he : 0<e) :
    (if fiveValid a b c d e then 1 else 0) =
      (if fiveValid (a+1) (b-1) c d (e-1) then 1 else 0) + fiveWays a b c d e := by
  rw [fiveWays_formula a b c d e hb he]
  by_cases h0 : fiveValid a b c d e <;>
    by_cases h1 : fiveValid (a+1) (b-1) c d (e-1) <;>
    simp only [h0,h1,if_true,if_false] <;>
    split_ifs <;> unfold fiveValid at * <;> omega

def fiveMoves (a b c d e : ℕ) : Prop :=
  (0<b ∧ 0<e) ∨ (0<c ∧ 0<a) ∨ (0<d ∧ 0<b) ∨ (0<e ∧ 0<c) ∨ (0<a ∧ 0<d)

theorem fiveValid_stalled (a b c d e : ℕ) (hm : ¬ fiveMoves a b c d e) :
    fiveValid a b c d e ↔ a+b+c+d+e=0 := by
  unfold fiveValid fiveMoves at *
  omega

structure FiveRecurrence (Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  rotate : ∀ a b c d e, Q a b c d e = Q b c d e a
  stalled : ∀ a b c d e, ¬ fiveMoves a b c d e →
    Q a b c d e = if a+b+c+d+e=0 then 1 else 0
  peel : ∀ a b c d e, 0<b → 0<e →
    Q a b c d e = Q (a+1) (b-1) c d (e-1) + fiveWays a b c d e

namespace FiveRecurrence
variable {Q : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} (h : FiveRecurrence Q)
include h

theorem formula (a b c d e : ℕ) : Q a b c d e = if fiveValid a b c d e then 1 else 0 := by
  suffices main : ∀ N a b c d e, a+b+c+d+e=N →
      Q a b c d e = if fiveValid a b c d e then 1 else 0 by
    exact main _ a b c d e rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have step (a b c d e : ℕ) (hn : a+b+c+d+e=N) (hb : 0<b) (he : 0<e) :
        Q a b c d e = if fiveValid a b c d e then 1 else 0 := by
      rw [h.peel a b c d e hb he,
        ih ((a+1)+(b-1)+c+d+(e-1)) (by omega) (a+1) (b-1) c d (e-1) rfl]
      exact (fiveValid_peel a b c d e hb he).symm
    intro a b c d e hn
    by_cases hm : fiveMoves a b c d e
    · rcases hm with hm | hm | hm | hm | hm
      · exact step a b c d e hn hm.1 hm.2
      · simp only [h.rotate a b c d e, fiveValid_rotate a b c d e]
        exact step b c d e a (by omega) hm.1 hm.2
      · simp only [h.rotate a b c d e,h.rotate b c d e a,
          fiveValid_rotate a b c d e,fiveValid_rotate b c d e a]
        exact step c d e a b (by omega) hm.1 hm.2
      · simp only [h.rotate a b c d e,h.rotate b c d e a,h.rotate c d e a b,
          fiveValid_rotate a b c d e,fiveValid_rotate b c d e a,fiveValid_rotate c d e a b]
        exact step d e a b c (by omega) hm.1 hm.2
      · simp only [h.rotate a b c d e,h.rotate b c d e a,h.rotate c d e a b,h.rotate d e a b c,
          fiveValid_rotate a b c d e,fiveValid_rotate b c d e a,
          fiveValid_rotate c d e a b,fiveValid_rotate d e a b c]
        exact step e a b c d (by omega) hm.1 hm.2
    · simp only [h.stalled a b c d e hm, fiveValid_stalled a b c d e hm]

end FiveRecurrence
end OMA.A198014Work

-- Structure
namespace OMA.A198014Work
open OMA.S_oeis_a198014

@[simp] theorem length_side (n : ℕ) : (side n).length = 2*n+1 := by
  simp [side, List.length_flatten, List.sum_replicate, Nat.mul_comm]

@[simp] theorem length_boundary (n : ℕ) : (boundary n).length = 6*n+7 := by
  simp [boundary]
  omega

@[simp] theorem boundaryWord_length (M : MapData) (d : Fin M.size) :
    (boundaryWord M d).length = (outside M).card := by
  simp [boundaryWord]

theorem outside_card {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (outside M).card = w.length := by
  obtain ⟨d,hd,hw⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  rcases hw with hw | hw
  · simpa using congrArg List.length hw
  · simpa using congrArg List.length hw

theorem outside_card_boundary {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    (outside M).card = 6*n+7 := by
  simpa using outside_card h

@[simp] theorem mem_orbit {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
    b ∈ orbit r a ↔ r.SameCycle a b := by simp [orbit]

@[simp] theorem self_mem_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    a ∈ orbit r a := by simp [Equiv.Perm.SameCycle.refl]

theorem orbit_eq_iff {k : ℕ} {r : Equiv.Perm (Fin k)} {a b : Fin k} :
    orbit r a = orbit r b ↔ r.SameCycle a b := by
  constructor
  · intro h
    exact mem_orbit.mp (h ▸ self_mem_orbit r b)
  · intro h
    ext c
    simp only [mem_orbit]
    exact ⟨fun hc => h.symm.trans hc, fun hc => h.trans hc⟩

theorem orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    orbit r a ∈ orbits r := by simp [orbits]

theorem orbits_disjoint {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r : Set (Finset (Fin k))).PairwiseDisjoint id := by
  intro A hA B hB hne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hB
  apply Finset.disjoint_left.mpr
  intro d hdA hdB
  exact hne (orbit_eq_iff.mpr ((mem_orbit.mp hdA).trans (mem_orbit.mp hdB).symm))

theorem orbits_cover {k : ℕ} (r : Equiv.Perm (Fin k)) :
    (orbits r).biUnion id = Finset.univ := by
  ext d
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  exact ⟨orbit r d, orbit_mem_orbits r d, self_mem_orbit r d⟩

theorem sum_orbits_card {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k := by
  have hc := Finset.card_biUnion (orbits_disjoint r)
  simpa [orbits_cover] using hc.symm

def hexagons (M : MapData) : ℕ :=
  ((inside M).filter fun F => F.card = 6).card

theorem inside_card_and_sum {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (inside M).card = hexagons M + 3 ∧
      ∑ F ∈ inside M, F.card = 6 * hexagons M + 15 := by
  have hfaces := h.2.2.2.2.2.2.2.2.2.1
  have hp := h.2.2.2.2.2.2.2.2.2.2.1
  have he : (inside M).filter (fun F => ¬ F.card = 5) =
      (inside M).filter (fun F => F.card = 6) := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hF,hne⟩
      exact ⟨hF,(hfaces F hF).resolve_left hne⟩
    · rintro ⟨hF,h6⟩
      exact ⟨hF,by omega⟩
  have hc := Finset.card_filter_add_card_filter_not (s := inside M) (p := fun F => F.card = 5)
  rw [he,hp] at hc
  constructor
  · dsimp [hexagons]
    omega
  · calc
      ∑ F ∈ inside M, F.card =
          ∑ F ∈ inside M, if F.card = 5 then 5 else 6 := by
        apply Finset.sum_congr rfl
        intro F hF
        rcases hfaces F hF with h5 | h6 <;> simp [*]
      _ = 6 * hexagons M + 15 := by
        rw [Finset.sum_ite]
        simp [he, hp, hexagons, mul_comm, add_comm]

theorem face_card {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (orbits (face M)).card = hexagons M + 4 := by
  have ho : outside M ∈ orbits (face M) := orbit_mem_orbits _ _
  have hc := Finset.card_erase_add_one ho
  change (inside M).card + 1 = _ at hc
  rw [(inside_card_and_sum h).1] at hc
  omega

theorem size_from_hexagons {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    M.size = 6 * hexagons M + 6*n+22 := by
  have hs := Finset.sum_erase_add (s := orbits (face M))
    (f := fun F => F.card) (orbit_mem_orbits (face M) M.root)
  change (∑ F ∈ inside M, F.card) + (outside M).card = _ at hs
  rw [(inside_card_and_sum h).2, outside_card_boundary h, sum_orbits_card] at hs
  omega

theorem vertices_from_hexagons {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    (orbits M.turn).card = 2 * hexagons M + 3*n+9 := by
  have he := h.2.2.2.2.2.2.1
  rw [face_card h] at he
  have hs := size_from_hexagons h
  omega

theorem boundary_vertices_le {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (outside M).card ≤ (orbits M.turn).card := by
  have hf := h.2.2.2.2.2.2.2.1
  apply Finset.card_le_card_of_injOn (fun d => orbit M.turn d)
  · intro d hd
    exact orbit_mem_orbits _ _
  · intro a ha b hb he
    apply hf a b
    · exact (mem_orbit.mp ha).symm.trans (mem_orbit.mp hb)
    · exact orbit_eq_iff.mp he

theorem hexagons_lower_bound {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    3*n ≤ 2 * hexagons M + 2 := by
  have hb := boundary_vertices_le h
  rw [outside_card_boundary h, vertices_from_hexagons h] at hb
  omega

theorem isomorphic_size {M N : MapData} (h : Isomorphic M N) : M.size = N.size := by
  obtain ⟨e,he⟩ := h
  simpa using Fintype.card_congr e

def classSize (w : List ℕ) : Classes w → ℕ :=
  Quot.lift (fun M : {M : MapData // IsPatch w M} => M.val.size)
    (fun _ _ h => isomorphic_size h)

instance bounded_maps_finite (B : ℕ) : Finite {M : MapData // M.size ≤ B} := by
  let A := Σ k : Fin (B+1), Equiv.Perm (Fin k) × Equiv.Perm (Fin k) × Fin k
  let f : A → {M : MapData // M.size ≤ B} := fun ⟨k,fl,tr,rt⟩ =>
    ⟨⟨k,fl,tr,rt⟩, by change k.val ≤ B; omega⟩
  apply Finite.of_surjective f
  rintro ⟨⟨k,fl,tr,rt⟩,hk⟩
  change k ≤ B at hk
  exact ⟨⟨⟨k,by omega⟩,fl,tr,rt⟩,rfl⟩

theorem finite_classes_of_size_bound (w : List ℕ) (B : ℕ)
    (hb : ∀ M, IsPatch w M → M.size ≤ B) : Finite (Classes w) := by
  have : Finite {M : MapData // IsPatch w M} := by
    apply Finite.of_injective (fun M : {M : MapData // IsPatch w M} =>
      (⟨M.val,hb M.val M.property⟩ : {M : MapData // M.size ≤ B}))
    intro a b hab
    exact Subtype.ext (congrArg (fun x : {M : MapData // M.size ≤ B} => x.val) hab)
  unfold Classes
  infer_instance

theorem finite_classes_iff_size_bound (w : List ℕ) : Finite (Classes w) ↔
    ∃ B : ℕ, ∀ M, IsPatch w M → M.size ≤ B := by
  constructor
  · intro h
    classical
    letI := h
    letI := Fintype.ofFinite (Classes w)
    refine ⟨Finset.univ.sup (classSize w), ?_⟩
    intro M hM
    exact Finset.le_sup (f := classSize w)
      (Finset.mem_univ (α := Classes w) (Quot.mk _ (⟨M,hM⟩ : {M : MapData // IsPatch w M})))
  · rintro ⟨B,hB⟩
    exact finite_classes_of_size_bound w B hB

theorem finite_classes_iff_hexagon_bound (n : ℕ) : Finite (Classes (boundary n)) ↔
    ∃ H : ℕ, ∀ M, IsPatch (boundary n) M → hexagons M ≤ H := by
  rw [finite_classes_iff_size_bound]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B,fun M hM => ?_⟩
    have hs := size_from_hexagons hM
    have hb := hB M hM
    omega
  · rintro ⟨H,hH⟩
    refine ⟨6*H+6*n+22,fun M hM => ?_⟩
    have hs := size_from_hexagons hM
    have hb := hH M hM
    omega

end OMA.A198014Work

-- LocalGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem orbit_isCycleOn {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    r.IsCycleOn (orbit r a) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro b hb
    exact mem_orbit.mpr (mem_orbit.mp hb).apply_right
  · intro b hb c hc hbc
    exact r.injective hbc
  · intro b hb
    refine ⟨r.symm b, ?_, r.apply_symm_apply b⟩
    exact mem_orbit.mpr (mem_orbit.mp hb).symm_apply_right
  · intro b hb c hc
    exact (mem_orbit.mp hb).symm.trans (mem_orbit.mp hc)

theorem pow_orbit_card {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    (r ^ (orbit r a).card) a = a :=
  (orbit_isCycleOn r a).pow_card_apply (self_mem_orbit r a)

theorem pow_eq_self_iff_degree_dvd (M : MapData) (d : Fin M.size) (j : ℕ) :
    (M.turn ^ j) d = d ↔ degree M d ∣ j := by
  exact (orbit_isCycleOn M.turn d).pow_apply_eq (self_mem_orbit M.turn d)

theorem turn_sq_of_degree_two {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn (M.turn d) = d := by
  have hh := pow_orbit_card M.turn d
  change (M.turn ^ degree M d) d = d at hh
  simpa [hd,pow_two,Equiv.Perm.mul_apply] using hh

theorem turn_inverse_of_degree_two {M : MapData} {d : Fin M.size} (hd : degree M d = 2) :
    M.turn.symm d = M.turn d := by
  apply M.turn.injective
  rw [M.turn.apply_symm_apply, turn_sq_of_degree_two hd]

theorem inner_face_step_at_degree_two {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) {d : Fin M.size} (hd : degree M d = 2) :
    face M (M.flip d) = M.flip ((face M).symm d) := by
  have he : M.turn (M.flip ((face M).symm d)) = d :=
    (face M).apply_symm_apply d
  have hi : M.flip ((face M).symm d) = M.turn.symm d := by
    apply M.turn.injective
    rw [he,M.turn.apply_symm_apply]
  rw [hi,turn_inverse_of_degree_two hd]
  simp [face,Equiv.Perm.mul_apply,hf]

theorem inner_face_sameCycle_at_degree_two {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) {d : Fin M.size} (hd : degree M d = 2) :
    (face M).SameCycle (M.flip d) (M.flip ((face M).symm d)) := by
  rw [← inner_face_step_at_degree_two hf hd]
  exact (Equiv.Perm.SameCycle.refl _ _).apply_right

theorem orbit_pow_injective {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    Function.Injective (fun i : Fin (orbit r a).card => (r ^ i.val) a) := by
  intro i j hij
  have hh := ((orbit_isCycleOn r a).pow_apply_eq_pow_apply (self_mem_orbit r a)).mp hij
  apply Fin.ext
  simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hh

noncomputable def orbitEquiv {k : ℕ} (r : Equiv.Perm (Fin k)) (a : Fin k) :
    Fin (orbit r a).card ≃ {d // d ∈ orbit r a} :=
  Equiv.ofBijective
    (fun i => ⟨(r ^ i.val) a, mem_orbit.mpr (Equiv.Perm.SameCycle.refl r a).pow_right⟩)
    ⟨fun _ _ h => orbit_pow_injective r a (congrArg Subtype.val h), by
      intro d
      obtain ⟨i,hi,he⟩ := (orbit_isCycleOn r a).exists_pow_eq (self_mem_orbit r a) d.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩⟩

theorem reverse_boundary_chain {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) (k : ℕ)
    (hd : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) :
    (face M ^ k) (M.flip ((face M ^ k) d)) = M.flip d := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := inner_face_step_at_degree_two hf (hd (k+1) (by omega) (by omega))
    have he : (face M).symm ((face M ^ (k+1)) d) = (face M ^ k) d := by
      rw [pow_succ',Equiv.Perm.mul_apply,Equiv.symm_apply_apply]
    rw [he] at hh
    nth_rw 1 [pow_succ]
    rw [Equiv.Perm.mul_apply,hh]
    exact ih (fun j hj hk => hd j hj (by omega))

theorem same_inner_face_along_boundary_chain {M : MapData}
    (hf : ∀ d, M.flip (M.flip d) = d) (d : Fin M.size) (k : ℕ)
    (hd : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) :
    (face M).SameCycle (M.flip d) (M.flip ((face M ^ k) d)) := by
  have hh := reverse_boundary_chain hf d k hd
  have hc := (Equiv.Perm.SameCycle.refl (face M) (M.flip ((face M ^ k) d))).pow_right (n := k)
  rw [hh] at hc
  exact hc.symm

end OMA.A198014Work

-- FaceGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem degree_one_of_turn_fixed {M : MapData} {d : Fin M.size} (hd : M.turn d = d) :
    degree M d = 1 := by
  have hh : orbit M.turn d = {d} := by
    ext e
    rw [mem_orbit,Finset.mem_singleton]
    constructor
    · intro h
      exact (h.eq_of_left hd).symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.refl _ _
  simp [degree,hh]

theorem turn_ne_self {M : MapData} {w : List ℕ} (h : IsPatch w M) (d : Fin M.size) :
    M.turn d ≠ d := by
  intro hd
  have h1 := degree_one_of_turn_fixed hd
  have h23 := h.2.2.2.2.2.2.2.2.1 d
  omega

theorem edge_faces_distinct {M : MapData} {w : List ℕ} (h : IsPatch w M) (d : Fin M.size) :
    ¬ (face M).SameCycle d (M.flip d) := by
  intro hc
  have hc' : (face M).SameCycle d (M.turn d) := by
    simpa only [face,Equiv.Perm.mul_apply,(h.1 d).1] using hc.apply_right
  have hh := h.2.2.2.2.2.2.2.1 d (M.turn d) hc'
    (Equiv.Perm.SameCycle.refl M.turn d).apply_right
  exact turn_ne_self h d hh.symm

theorem opposite_exterior_face_inside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) : orbit (face M) (M.flip d) ∈ inside M := by
  apply Finset.mem_erase.mpr
  refine ⟨?_,orbit_mem_orbits _ _⟩
  intro he
  have hc : (face M).SameCycle M.root (M.flip d) := by
    apply mem_orbit.mp
    change M.flip d ∈ outside M
    rw [← he]
    exact self_mem_orbit _ _
  exact edge_faces_distinct h d ((mem_orbit.mp hd).symm.trans hc)

theorem outer_chain_inner_face_bound {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) (k : ℕ) (hk : k < (outside M).card)
    (hdeg : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) :
    k+1 ≤ (orbit (face M) (M.flip d)).card := by
  have hc : orbit (face M) d = outside M := by
    exact orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  let f : Fin (k+1) → {e // e ∈ orbit (face M) (M.flip d)} := fun i =>
    ⟨M.flip ((face M ^ i.val) d), mem_orbit.mpr
      (same_inner_face_along_boundary_chain (fun d => (h.1 d).1) d i.val
        (fun j hj hij => hdeg j hj (by omega)))⟩
  have hf : Function.Injective f := by
    intro i j hij
    have hh : ((face M)^i.val) d = ((face M)^j.val) d :=
      M.flip.injective (congrArg Subtype.val hij)
    have hcard : (orbit (face M) d).card = (outside M).card := congrArg Finset.card hc
    have hhi := orbit_pow_injective (face M) d
      (a₁ := ⟨i.val,by omega⟩) (a₂ := ⟨j.val,by omega⟩) hh
    have heq : i.val = j.val := congrArg (fun x : Fin (orbit (face M) d).card => x.val) hhi
    exact Fin.ext heq
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem outer_degree_two_chain_le_five {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) (k : ℕ) (hk : k < (outside M).card)
    (hdeg : ∀ j, 0<j → j≤k → degree M ((face M ^ j) d) = 2) : k ≤ 5 := by
  have hb := outer_chain_inner_face_bound h hd k hk hdeg
  have hs := h.2.2.2.2.2.2.2.2.2.1 _ (opposite_exterior_face_inside h hd)
  omega

end OMA.A198014Work

-- ChordGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem degree_three_turn_cube {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn (M.turn (M.turn d)) = d := by
  have hh := pow_orbit_card M.turn d
  change (M.turn^degree M d) d=d at hh
  simpa [hd,pow_succ,Equiv.Perm.mul_apply] using hh

theorem degree_three_inverse {M : MapData} {d : Fin M.size} (hd : degree M d=3) :
    M.turn.symm d = M.turn (M.turn d) := by
  apply M.turn.injective
  rw [M.turn.apply_symm_apply,degree_three_turn_cube hd]

theorem degree_two_of_turn_square {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hs : M.turn (M.turn d)=d) : degree M d=2 := by
  have h23 := h.2.2.2.2.2.2.2.2.1 d
  rcases h23 with h3 | h2
  · have hh := degree_three_turn_cube h3
    rw [hs] at hh
    exact False.elim (turn_ne_self h d hh)
  · exact h2.1

theorem turn_outside_not_outside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.turn d ∉ outside M := by
  intro ht
  have hh := h.2.2.2.2.2.2.2.1 d (M.turn d)
    ((mem_orbit.mp hd).symm.trans (mem_orbit.mp ht))
    (Equiv.Perm.SameCycle.refl M.turn d).apply_right
  exact turn_ne_self h d hh.symm

theorem outside_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    face M d ∈ outside M := mem_orbit.mpr (mem_orbit.mp hd).apply_right

theorem outside_symm_apply {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    (face M).symm d ∈ outside M := mem_orbit.mpr (mem_orbit.mp hd).symm_apply_right

theorem outside_vertex_unique {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hv : M.turn.SameCycle d e) : d=e :=
  h.2.2.2.2.2.2.2.1 d e ((mem_orbit.mp hd).symm.trans (mem_orbit.mp he)) hv

theorem flip_before_face {M : MapData} (d : Fin M.size) :
    M.flip d = M.turn.symm (face M d) := by simp [face,Equiv.Perm.mul_apply]

theorem flip_before_inverse {M : MapData} (d : Fin M.size) :
    M.flip ((face M).symm d) = M.turn.symm d := by
  rw [flip_before_face,(face M).apply_symm_apply]

theorem chord_step {M : MapData} {w : List ℕ} (h : IsPatch w M)
    (h33 : ∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2)
    (h222 : ∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hd3 : degree M d=3) (he3 : degree M e=3)
    (hch : M.flip (M.turn d) = M.turn e) :
    degree M (face M (face M d)) = 3 ∧
      degree M ((face M).symm ((face M).symm e)) = 3 ∧
      M.flip (M.turn (face M (face M d))) =
        M.turn ((face M).symm ((face M).symm e)) := by
  let f := face M
  let a := f d
  let b := f.symm e
  let p := f a
  let c := f.symm b
  let s := M.turn d
  have ha : a ∈ outside M := outside_apply hd
  have hb : b ∈ outside M := outside_symm_apply he
  have hp : p ∈ outside M := outside_apply ha
  have hc : c ∈ outside M := outside_symm_apply hb
  have ha2 : degree M a=2 := h33 d hd hd3
  have hb2 : degree M b=2 := by
    rcases h.2.2.2.2.2.2.2.2.1 b with h3 | h2
    · have hh := h33 b hb h3
      have hbe : f b=e := f.apply_symm_apply e
      change degree M (f b)=2 at hh
      rw [hbe,he3] at hh
      omega
    · exact h2.1
  have hf (x : Fin M.size) : M.flip (M.flip x)=x := (h.1 x).1
  have hs1 : f s = M.flip b := by
    change M.turn (M.flip (M.turn d)) = M.flip (f.symm e)
    rw [hch,flip_before_inverse,degree_three_inverse he3]
  have hs2 : f (f s) = M.flip c := by
    rw [hs1]
    change face M (M.flip b) = M.flip ((face M).symm b)
    exact inner_face_step_at_degree_two hf hb2
  have hback : f (f (M.flip a)) = s := by
    have hh := inner_face_step_at_degree_two hf ha2
    have had : f.symm a=d := f.symm_apply_apply d
    change f (M.flip a)=M.flip (f.symm a) at hh
    rw [hh,had]
    change M.turn (M.flip (M.flip d))=M.turn d
    rw [hf]
  have hsinside : orbit f s ∈ inside M := by
    apply Finset.mem_erase.mpr
    refine ⟨?_,orbit_mem_orbits _ _⟩
    intro hh
    have hh' : s ∈ outside M := by rw [← hh]; exact self_mem_orbit _ _
    exact turn_outside_not_outside h hd hh'
  have hsize := h.2.2.2.2.2.2.2.2.2.1 _ hsinside
  have hperiod := pow_orbit_card f s
  have hp2impossible (hp2 : degree M p=2) (hct : M.turn c = M.flip p) : False := by
    have hcp : c=f p := by
      apply outside_vertex_unique h hc (outside_apply hp)
      have h1 := (Equiv.Perm.SameCycle.refl M.turn c).apply_right
      rw [hct,flip_before_face] at h1
      exact h1.trans ((Equiv.Perm.SameCycle.refl M.turn (f p)).symm_apply_right).symm
    have hc2 : degree M c=2 := by
      apply degree_two_of_turn_square h
      rw [hct,flip_before_face,← hcp,M.turn.apply_symm_apply]
    have hh := h222 a ha ha2 hp2
    change degree M (f p) ≠ 2 at hh
    exact hh (hcp ▸ hc2)
  rcases hsize with h5 | h6
  · rw [h5] at hperiod
    have heq : M.turn c = M.flip a := by
      apply (f^2).injective
      have hpow : (f^2) (M.turn c) = (f^5) s := by
        change f (f (M.turn c)) = _
        rw [show M.turn c=f (M.flip c) by change M.turn c=M.turn (M.flip (M.flip c)); rw [hf],← hs2]
        simp [pow_succ,Equiv.Perm.mul_apply]
      rw [hpow,hperiod]
      exact hback.symm
    have hcp : c=p := by
      apply outside_vertex_unique h hc hp
      have h1 := (Equiv.Perm.SameCycle.refl M.turn c).apply_right
      rw [heq,flip_before_face] at h1
      exact h1.trans ((Equiv.Perm.SameCycle.refl M.turn p).symm_apply_right).symm
    have hp2 : degree M p=2 := by
      apply degree_two_of_turn_square h
      rw [← hcp,heq,flip_before_face]
      change M.turn (M.turn.symm p)=c
      rw [M.turn.apply_symm_apply,hcp]
    have hb_eq : f p=b := by rw [← hcp]; exact f.apply_symm_apply b
    have hh := h222 a ha ha2 hp2
    exact False.elim (hh (by change degree M (f p)=2; rw [hb_eq,hb2]))
  · rw [h6] at hperiod
    have heq : M.flip (M.turn c) = M.turn.symm (M.turn.symm p) := by
      have hfc : f (M.turn c)=M.flip a := by
        apply (f^2).injective
        have hpow : (f^2) (f (M.turn c))=(f^6) s := by
          change f (f (f (M.turn c)))=_
          rw [show M.turn c=f (M.flip c) by change M.turn c=M.turn (M.flip (M.flip c)); rw [hf],← hs2]
          simp [pow_succ,Equiv.Perm.mul_apply]
        rw [hpow,hperiod]
        exact hback.symm
      apply M.turn.injective
      rw [M.turn.apply_symm_apply]
      change f (M.turn c)=M.turn.symm p
      rw [hfc,flip_before_face]
    have hp3 : degree M p=3 := by
      rcases h.2.2.2.2.2.2.2.2.1 p with h3 | h2
      · exact h3
      · have hi : M.turn.symm (M.turn.symm p)=p := by
          rw [turn_inverse_of_degree_two h2.1,M.turn.symm_apply_apply]
        rw [hi] at heq
        have hct : M.turn c=M.flip p := by rw [← heq,hf]
        exact False.elim (hp2impossible h2.1 hct)
    have hi : M.turn.symm (M.turn.symm p)=M.turn p := by
      rw [degree_three_inverse hp3,M.turn.symm_apply_apply]
    rw [hi] at heq
    have hc3 : degree M c=3 := by
      rcases h.2.2.2.2.2.2.2.2.1 c with h3 | h2
      · exact h3
      · have hh : M.flip (M.turn c)=f.symm c := by
          rw [← turn_inverse_of_degree_two h2.1,← flip_before_inverse,hf]
        rw [hh] at heq
        exact False.elim (turn_outside_not_outside h hp (heq ▸ outside_symm_apply hc))
    refine ⟨hp3,hc3,?_⟩
    change M.flip (M.turn p)=M.turn c
    rw [← heq,hf]

theorem no_chord_of_odd_boundary {M : MapData} {w : List ℕ} (h : IsPatch w M)
    (h33 : ∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2)
    (h222 : ∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2)
    (hodd : Odd (outside M).card)
    (h2 : ∃ z ∈ outside M, degree M z=2)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hd3 : degree M d=3) (he3 : degree M e=3) :
    M.flip (M.turn d) ≠ M.turn e := by
  intro hch
  let f := face M
  have hop (a : Fin M.size) (ha : a ∈ outside M) (k : ℕ) : (f^k) a ∈ outside M :=
    mem_orbit.mpr (mem_orbit.mp ha).pow_right
  have hoi (a : Fin M.size) (ha : a ∈ outside M) (k : ℕ) : (f.symm^k) a ∈ outside M :=
    mem_orbit.mpr (mem_orbit.mp ha).inv.pow_right.of_inv
  have hh : ∀ k : ℕ, degree M ((f^(2*k)) d)=3 ∧ degree M ((f.symm^(2*k)) e)=3 ∧
      M.flip (M.turn ((f^(2*k)) d))=M.turn ((f.symm^(2*k)) e) := by
    intro k
    induction k with
    | zero => simpa using And.intro hd3 (And.intro he3 hch)
    | succ k ih =>
      have hs := chord_step h h33 h222 (hop d hd (2*k)) (hoi e he (2*k)) ih.1 ih.2.1 ih.2.2
      have heq : 2*(k+1)=2+2*k := by omega
      simpa only [heq,pow_add,pow_two,Equiv.Perm.mul_apply] using hs
  obtain ⟨z,hz,hz2⟩ := h2
  have hdz := (mem_orbit.mp hd).symm.trans (mem_orbit.mp hz)
  obtain ⟨j,hj⟩ := hdz.exists_nat_pow_eq
  have hL : (orbit f d).card=(outside M).card :=
    congrArg Finset.card (orbit_eq_iff.mpr (mem_orbit.mp hd).symm)
  have hp : (f^(outside M).card) d=d := by rw [← hL]; exact pow_orbit_card f d
  have hpk : ∀ k : ℕ, (f^((outside M).card*k)) d=d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ,pow_add,Equiv.Perm.mul_apply,hp,ih]
  obtain ⟨t,ht⟩ := hodd
  have heq : 2*(j*(t+1))=j+(outside M).card*j := by rw [ht]; ring
  have hdj := (hh (j*(t+1))).1
  rw [heq,pow_add,Equiv.Perm.mul_apply,hpk] at hdj
  change degree M ((face M^j) d)=3 at hdj
  rw [hj,hz2] at hdj
  omega

end OMA.A198014Work

-- BoundaryPattern
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem alternating_get (n i : ℕ) (hi : i<2*n) :
    ((List.replicate n [2,3]).flatten)[i]'(by simpa [Nat.mul_comm] using hi) = if i%2=0 then 2 else 3 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [List.replicate_succ]
    | succ i =>
      cases i with
      | zero => simp [List.replicate_succ]
      | succ i =>
        have hii : i<2*n := by omega
        simpa [List.replicate_succ,show (i+1+1)%2=i%2 by omega] using ih i hii

theorem side_get (n i : ℕ) (hi : i<2*n+1) :
    (side n)[i]'(by rw [length_side]; omega) = if i=0 ∨ i%2=1 then 2 else 3 := by
  cases i with
  | zero => simp [side]
  | succ i =>
    have hii : i<2*n := by omega
    simp only [side,List.getElem_cons_succ]
    rw [alternating_get n i hii]
    have hm : i%2<2 := Nat.mod_lt _ (by decide)
    simp only [Nat.succ_ne_zero,false_or]
    split_ifs <;> omega

def boundaryThree (n i : ℕ) : Prop :=
  (0 < i ∧ i ≤ 2*n ∧ i%2=0) ∨
  (2*n+1 < i ∧ i ≤ 4*n+3 ∧ i%2=1) ∨
  (4*n+4 < i ∧ i < 6*n+7 ∧ i%2=0)

instance (n i : ℕ) : Decidable (boundaryThree n i) := by unfold boundaryThree; infer_instance

theorem boundary_get (n i : ℕ) (hi : i<6*n+7) :
    (boundary n)[i]'(by rw [length_boundary]; exact hi) =
      if boundaryThree n i then 3 else 2 := by
  unfold boundary
  by_cases h1 : i<2*n+1
  · rw [List.getElem_append_left (by rw [List.length_append,length_side,length_side]; omega),
      List.getElem_append_left (by rw [length_side]; omega),side_get n i h1]
    by_cases h3 : boundaryThree n i <;> simp only [h3,if_true,if_false] <;>
      unfold boundaryThree at h3 <;> split_ifs <;> omega
  · by_cases h2 : i<4*n+4
    · rw [List.getElem_append_left (by rw [List.length_append,length_side,length_side]; omega),
        List.getElem_append_right (by rw [length_side]; omega)]
      simp only [length_side]
      rw [side_get (n+1) (i-(2*n+1)) (by omega)]
      by_cases h3 : boundaryThree n i <;> simp only [h3,if_true,if_false] <;>
        unfold boundaryThree at h3 <;> split_ifs <;> omega
    · rw [List.getElem_append_right (by rw [List.length_append,length_side,length_side]; omega)]
      simp only [List.length_append,length_side]
      rw [side_get (n+1) (i-(2*n+1+(2*(n+1)+1))) (by omega)]
      by_cases h3 : boundaryThree n i <;> simp only [h3,if_true,if_false] <;>
        unfold boundaryThree at h3 <;> split_ifs <;> omega

theorem boundary_mod_step (n i k : ℕ) (hi : i<6*n+7) (hk : k≤2) :
    (i+k)%(6*n+7) = if i+k<6*n+7 then i+k else i+k-(6*n+7) := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem boundaryThree_no_adjacent (n i : ℕ) (hi : i<6*n+7) :
    boundaryThree n i → ¬ boundaryThree n ((i+1)%(6*n+7)) := by
  rw [boundary_mod_step n i 1 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryThree_no_three_twos (n i : ℕ) (hn : 0<n) (hi : i<6*n+7) :
    ¬ boundaryThree n i → ¬ boundaryThree n ((i+1)%(6*n+7)) →
      boundaryThree n ((i+2)%(6*n+7)) := by
  rw [boundary_mod_step n i 1 hi (by omega),boundary_mod_step n i 2 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryThree_reverse_no_adjacent (n i : ℕ) (hi : i<6*n+7) :
    boundaryThree n (6*n+6-i) → ¬ boundaryThree n (6*n+6-((i+1)%(6*n+7))) := by
  rw [boundary_mod_step n i 1 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryThree_reverse_no_three_twos (n i : ℕ) (hn : 0<n) (hi : i<6*n+7) :
    ¬ boundaryThree n (6*n+6-i) → ¬ boundaryThree n (6*n+6-((i+1)%(6*n+7))) →
      boundaryThree n (6*n+6-((i+2)%(6*n+7))) := by
  rw [boundary_mod_step n i 1 hi (by omega),boundary_mod_step n i 2 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundaryWord_get_degree {M : MapData} (d : Fin M.size) (i : ℕ)
    (hi : i<(outside M).card) : (boundaryWord M d)[i]! = degree M ((face M^i) d) := by
  rw [getElem!_pos _ _ (by rw [boundaryWord_length]; exact hi)]
  simp [boundaryWord]

theorem outside_pow_mod {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) (i : ℕ) :
    (face M^(i%(outside M).card)) d=(face M^i) d := by
  apply (orbit_isCycleOn (face M) d).pow_apply_eq_pow_apply (self_mem_orbit _ _) |>.mpr
  have he : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  simp only [Nat.ModEq,he,Nat.mod_mod]

theorem patch_boundary_coordinate {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    ∃ d ∈ outside M, (∀ i : ℕ, degree M ((face M^i) d) =
        if boundaryThree n (i%(6*n+7)) then 3 else 2) ∨
      (∀ i : ℕ, degree M ((face M^i) d) =
        if boundaryThree n (6*n+6-i%(6*n+7)) then 3 else 2) := by
  obtain ⟨d,hd,hw⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨d,hd,?_⟩
  have hL := outside_card_boundary h
  have hm (i : ℕ) : i%(6*n+7)<6*n+7 := Nat.mod_lt _ (by omega)
  have hg (i : ℕ) : degree M ((face M^i) d)=(boundaryWord M d)[i%(6*n+7)]! := by
    rw [← outside_pow_mod hd i,hL]
    exact (boundaryWord_get_degree d _ (by rw [hL]; exact hm i)).symm
  rcases hw with hw | hw
  · left
    intro i
    rw [hg,hw,getElem!_pos _ _ (by rw [length_boundary]; exact hm i)]
    exact boundary_get n _ (hm i)
  · right
    intro i
    rw [hg,hw,getElem!_pos _ _ (by rw [List.length_reverse,length_boundary]; exact hm i),
      List.getElem_reverse]
    simp only [length_boundary]
    rw [boundary_get]
    congr 2
    omega

theorem local_pattern_of_coordinates {M : MapData} (d₀ : Fin M.size)
    (hd₀ : d₀ ∈ outside M) (P : ℕ → Prop) [DecidablePred P]
    (hcoord : ∀ i, degree M ((face M^i) d₀) = if P i then 3 else 2)
    (hP : ∀ i, P i → ¬ P (i+1))
    (hQ : ∀ i, ¬ P i → ¬ P (i+1) → P (i+2)) :
    (∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2) ∧
    (∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2) := by
  have coord (d : Fin M.size) (hd : d ∈ outside M) :
      ∃ j, (face M^j) d₀=d :=
    ((mem_orbit.mp hd₀).symm.trans (mem_orbit.mp hd)).exists_nat_pow_eq
  constructor
  · intro d hd h3
    obtain ⟨j,rfl⟩ := coord d hd
    have hj : P j := by
      by_contra hj
      rw [hcoord,if_neg hj] at h3
      omega
    have hh := hcoord (j+1)
    rw [if_neg (hP j hj)] at hh
    simpa [pow_succ',Equiv.Perm.mul_apply] using hh
  · intro d hd h2 h2' heq
    obtain ⟨j,rfl⟩ := coord d hd
    have hj : ¬ P j := by
      intro hj
      rw [hcoord,if_pos hj] at h2
      omega
    have hj' : ¬ P (j+1) := by
      intro hj'
      have hh := hcoord (j+1)
      rw [if_pos hj'] at hh
      have ht : degree M ((face M^(j+1)) d₀)=2 := by
        simpa [pow_succ',Equiv.Perm.mul_apply] using h2'
      omega
    have hh := hcoord (j+2)
    rw [if_pos (hQ j hj hj')] at hh
    have ht : degree M ((face M^(j+2)) d₀)=2 := by
      simpa [show j+2=(j+1)+1 by omega,pow_succ',Equiv.Perm.mul_apply] using heq
    omega

theorem patch_boundary_pattern {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) :
    (∀ d ∈ outside M, degree M d=3 → degree M (face M d)=2) ∧
    (∀ d ∈ outside M, degree M d=2 → degree M (face M d)=2 →
      degree M (face M (face M d)) ≠ 2) ∧
    (∃ d ∈ outside M, degree M d=2) := by
  obtain ⟨d,hd,hc⟩ := patch_boundary_coordinate h
  rcases hc with hc | hc
  · have hp := local_pattern_of_coordinates d hd
      (fun i => boundaryThree n (i%(6*n+7))) hc
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_no_adjacent n (i%(6*n+7)) (Nat.mod_lt _ (by omega)))
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_no_three_twos n (i%(6*n+7)) hn (Nat.mod_lt _ (by omega)))
    refine ⟨hp.1,hp.2,d,hd,?_⟩
    have hh := hc 0
    simpa [boundaryThree] using hh
  · have hp := local_pattern_of_coordinates d hd
      (fun i => boundaryThree n (6*n+6-i%(6*n+7))) hc
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_reverse_no_adjacent n (i%(6*n+7)) (Nat.mod_lt _ (by omega)))
      (fun i => by
        simpa only [Nat.add_mod,Nat.mod_mod] using
          boundaryThree_reverse_no_three_twos n (i%(6*n+7)) hn (Nat.mod_lt _ (by omega)))
    refine ⟨hp.1,hp.2,face M d,mem_orbit.mpr (mem_orbit.mp hd).apply_right,?_⟩
    have hh := hc 1
    have ht : ¬ boundaryThree n (6*n+6-1) := by unfold boundaryThree; omega
    simpa only [pow_one,Nat.mod_eq_of_lt (show 1<6*n+7 by omega),if_neg ht] using hh

end OMA.A198014Work

-- NoChords
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem patch_no_chord {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hd3 : degree M d=3) (he3 : degree M e=3) :
    M.flip (M.turn d) ≠ M.turn e := by
  obtain ⟨h33,h222,h2⟩ := patch_boundary_pattern h hn
  apply no_chord_of_odd_boundary h h33 h222 _ h2 hd he hd3 he3
  rw [outside_card_boundary h]
  exact ⟨3*n+3,by omega⟩

theorem spoke_endpoint_on_boundary {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M) (hd3 : degree M d=3)
    (hv : M.turn.SameCycle e (M.flip (M.turn d))) :
    degree M e=3 ∧ M.flip (M.turn d)=M.turn e := by
  have hnot0 : M.flip (M.turn d) ≠ e := by
    intro hh
    have hfl : M.flip e=M.turn d := by rw [← hh,(h.1 (M.turn d)).1]
    have hfe : face M e=M.turn (M.turn d) := by simp only [face,Equiv.Perm.mul_apply,hfl]
    have hde : d=face M e := by
      apply outside_vertex_unique h hd (outside_apply he)
      rw [hfe]
      exact ((Equiv.Perm.SameCycle.refl M.turn d).apply_right).apply_right
    have hd2 := degree_two_of_turn_square h (hfe.symm.trans hde.symm)
    omega
  have hnotlast : M.flip (M.turn d) ≠ M.turn.symm e := by
    intro hh
    have hf : face M (M.turn d)=e := by
      change M.turn (M.flip (M.turn d))=e
      rw [hh,M.turn.apply_symm_apply]
    have hdo : M.turn d ∈ outside M := by
      rw [← (face M).symm_apply_apply (M.turn d),hf]
      exact outside_symm_apply he
    exact turn_outside_not_outside h hd hdo
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn M.turn e).exists_pow_eq
    (self_mem_orbit _ _) (mem_orbit.mpr hv)
  change i<degree M e at hi
  rcases h.2.2.2.2.2.2.2.2.1 e with he3 | he2
  · rw [he3] at hi
    interval_cases i
    · exact False.elim (hnot0 hie.symm)
    · exact ⟨he3,hie.symm⟩
    · have hh : M.turn.symm e=M.flip (M.turn d) := by
        rw [degree_three_inverse he3]
        exact hie
      exact False.elim (hnotlast hh.symm)
  · rw [he2.1] at hi
    interval_cases i
    · exact False.elim (hnot0 hie.symm)
    · have hh : M.turn.symm e=M.flip (M.turn d) := by
        rw [turn_inverse_of_degree_two he2.1]
        exact hie
      exact False.elim (hnotlast hh.symm)

theorem patch_spoke_ends_interior {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) {d : Fin M.size} (hd : d ∈ outside M) (hd3 : degree M d=3) :
    ∀ e ∈ outside M, ¬ M.turn.SameCycle (M.flip (M.turn d)) e := by
  intro e he hv
  obtain ⟨he3,hch⟩ := spoke_endpoint_on_boundary h hd he hd3 hv.symm
  exact patch_no_chord h hn hd he hd3 he3 hch

end OMA.A198014Work

-- CornerGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem corner_face_shape {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M)
    (h1 : degree M (face M d)=2) (h2 : degree M (face M (face M d))=2)
    (h3 : degree M (face M (face M (face M d)))=3) :
    ((orbit (face M) (M.turn d)).card=5 ∧
      face M (M.turn d)=M.flip (M.turn (face M (face M (face M d))))) ∨
    ((orbit (face M) (M.turn d)).card=6 ∧
      face M (face M (M.turn d))=M.flip (M.turn (face M (face M (face M d))))) := by
  let f := face M
  let e := f (f (f d))
  let z := M.flip (M.turn e)
  let s := M.turn d
  have hflip (a : Fin M.size) : M.flip (M.flip a)=a := (h.1 a).1
  have hz1 : f z=M.flip (f (f d)) := by
    change M.turn (M.flip (M.flip (M.turn e)))=M.flip (f (f d))
    rw [hflip,flip_before_face]
    exact (degree_three_inverse h3).symm
  have hz2 : f (f z)=M.flip (f d) := by
    rw [hz1]
    have hh := inner_face_step_at_degree_two hflip h2
    simpa only [Equiv.symm_apply_apply] using hh
  have hz3 : f (f (f z))=M.flip d := by
    rw [hz2]
    have hh := inner_face_step_at_degree_two hflip h1
    simpa only [Equiv.symm_apply_apply] using hh
  have hz4 : (f^4) z=s := by
    change f (f (f (f z)))=s
    rw [hz3]
    change M.turn (M.flip (M.flip d))=M.turn d
    rw [hflip]
  have hsinside : orbit f s ∈ inside M := by
    apply Finset.mem_erase.mpr
    refine ⟨?_,orbit_mem_orbits _ _⟩
    intro hh
    apply turn_outside_not_outside h hd
    rw [← hh]
    exact self_mem_orbit _ _
  have hsize := h.2.2.2.2.2.2.2.2.2.1 _ hsinside
  have hperiod := pow_orbit_card f s
  rcases hsize with h5 | h6
  · refine Or.inl ⟨h5,?_⟩
    change f s=z
    apply (f^4).injective
    rw [hz4]
    have hp : (f^4) (f s)=(f^5) s := by simp [pow_succ,Equiv.Perm.mul_apply]
    rw [hp,← h5]
    exact hperiod
  · refine Or.inr ⟨h6,?_⟩
    change f (f s)=z
    apply (f^4).injective
    rw [hz4]
    have hp : (f^4) (f (f s))=(f^6) s := by simp [pow_succ,Equiv.Perm.mul_apply]
    rw [hp,← h6]
    exact hperiod

theorem patch_corner_exists {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) : ∃ d ∈ outside M, degree M d=3 ∧ degree M (face M d)=2 ∧
      degree M (face M (face M d))=2 ∧ degree M (face M (face M (face M d)))=3 := by
  obtain ⟨d,hd,hc⟩ := patch_boundary_coordinate h
  have hout (i : ℕ) : (face M^i) d ∈ outside M :=
    mem_orbit.mpr (mem_orbit.mp hd).pow_right
  have hplus (i j : ℕ) : (face M^j) ((face M^i) d)=(face M^(i+j)) d := by
    rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_comm]
  rcases hc with hc | hc
  · refine ⟨(face M^(6*n+6)) d,hout _,?_,?_,?_,?_⟩
    · rw [hc]
      have ht : boundaryThree n ((6*n+6)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_pos ht]
    · have heq : face M ((face M^(6*n+6)) d)=(face M^(6*n+7)) d := by
        simpa using hplus (6*n+6) 1
      rw [heq,hc]
      simp [boundaryThree]
    · have heq : face M (face M ((face M^(6*n+6)) d))=(face M^(6*n+8)) d := by
        simpa [pow_two,Equiv.Perm.mul_apply] using hplus (6*n+6) 2
      rw [heq,hc]
      have ht : ¬ boundaryThree n ((6*n+8)%(6*n+7)) := by
        rw [show 6*n+8=(6*n+7)+1 by omega,Nat.add_mod]
        simp only [Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 1<6*n+7 by omega)]
        unfold boundaryThree
        omega
      simp only [if_neg ht]
    · have heq : face M (face M (face M ((face M^(6*n+6)) d)))=(face M^(6*n+9)) d := by
        simpa [pow_succ,Equiv.Perm.mul_apply] using hplus (6*n+6) 3
      rw [heq,hc]
      have ht : boundaryThree n ((6*n+9)%(6*n+7)) := by
        rw [show 6*n+9=(6*n+7)+2 by omega,Nat.add_mod]
        simp only [Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 2<6*n+7 by omega)]
        unfold boundaryThree
        omega
      simp only [if_pos ht]
  · refine ⟨(face M^(6*n+4)) d,hout _,?_,?_,?_,?_⟩
    · rw [hc]
      have ht : boundaryThree n (6*n+6-(6*n+4)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_pos ht]
    · have heq : face M ((face M^(6*n+4)) d)=(face M^(6*n+5)) d := by
        simpa using hplus (6*n+4) 1
      rw [heq,hc]
      have ht : ¬ boundaryThree n (6*n+6-(6*n+5)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_neg ht]
    · have heq : face M (face M ((face M^(6*n+4)) d))=(face M^(6*n+6)) d := by
        simpa [pow_two,Equiv.Perm.mul_apply] using hplus (6*n+4) 2
      rw [heq,hc]
      have ht : ¬ boundaryThree n (6*n+6-(6*n+6)%(6*n+7)) := by
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold boundaryThree
        omega
      simp only [if_neg ht]
    · have heq : face M (face M (face M ((face M^(6*n+4)) d)))=(face M^(6*n+7)) d := by
        simpa [pow_succ,Equiv.Perm.mul_apply] using hplus (6*n+4) 3
      rw [heq,hc]
      have ht : boundaryThree n (6*n+6-(6*n+7)%(6*n+7)) := by
        rw [Nat.mod_self,Nat.sub_zero]
        unfold boundaryThree
        omega
      simp only [if_pos ht]

end OMA.A198014Work

-- Rigidity
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem commuting_nat_pow {α β : Type*} (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α → β) (hh : ∀ d, h (r d) = s (h d)) (n : ℕ) (d : α) :
    h ((r^n) d) = (s^n) (h d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hh,ih]

theorem commuting_sameCycle {α β : Type*} [Finite α] (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α → β) (hh : ∀ d, h (r d) = s (h d)) {d e : α} (hc : r.SameCycle d e) :
    s.SameCycle (h d) (h e) := by
  obtain ⟨n,rfl⟩ := hc.exists_nat_pow_eq
  rw [commuting_nat_pow r s h hh]
  exact (Equiv.Perm.SameCycle.refl s (h d)).pow_right

theorem map_ext_of_connected {M : MapData} {β : Type*} (f g : Fin M.size → β)
    (r : Equiv.Perm β) (s : β → β)
    (hfturn : ∀ d, f (M.turn d) = r (f d))
    (hgturn : ∀ d, g (M.turn d) = r (g d))
    (hfflip : ∀ d, f (M.flip d) = s (f d))
    (hgflip : ∀ d, g (M.flip d) = s (g d))
    (hc : ∀ d e, Relation.ReflTransGen (adjacent M) d e)
    (d : Fin M.size) (hd : f d = g d) : f = g := by
  have step {a b : Fin M.size} (hab : adjacent M a b) (ha : f a = g a) : f b = g b := by
    rcases hab with hab | rfl
    · obtain ⟨n,rfl⟩ := hab.exists_nat_pow_eq
      rw [commuting_nat_pow M.turn r f hfturn,commuting_nat_pow M.turn r g hgturn,ha]
    · rw [hfflip,hgflip,ha]
  funext e
  induction hc d e with
  | refl => exact hd
  | tail h hab ih => exact step hab ih

theorem oriented_map_ext {w : List ℕ} {M N : MapData} (hM : IsPatch w M)
    (f g : Fin M.size ≃ Fin N.size)
    (hfturn : ∀ d, f (M.turn d) = N.turn (f d))
    (hgturn : ∀ d, g (M.turn d) = N.turn (g d))
    (hfflip : ∀ d, f (M.flip d) = N.flip (f d))
    (hgflip : ∀ d, g (M.flip d) = N.flip (g d))
    (d : Fin M.size) (hd : f d = g d) : f = g := by
  apply Equiv.ext
  exact congrFun (map_ext_of_connected f g N.turn N.flip hfturn hgturn hfflip hgflip hM.2.2.2.1 d hd)

end OMA.A198014Work

-- Isomorphism
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem commuting_inverse {α β : Type*} (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α → β) (hh : ∀ d, h (r d) = s (h d)) (d : α) :
    h (r.symm d) = s.symm (h d) := by
  apply s.injective
  rw [← hh,r.apply_symm_apply,s.apply_symm_apply]

theorem inverse_commuting {α β : Type*} (r : Equiv.Perm α) (s : Equiv.Perm β)
    (h : α ≃ β) (hh : ∀ d, h (r d) = s (h d)) (d : β) :
    h.symm (s d) = r (h.symm d) := by
  apply h.injective
  rw [h.apply_symm_apply,hh,h.apply_symm_apply]

theorem face_cycle_preserving {M N : MapData} (h : Fin M.size → Fin N.size)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : ∀ d, h (M.turn d) = N.turn (h d))
    {d e : Fin M.size} (he : (face M).SameCycle d e) :
    (face N).SameCycle (h d) (h e) := by
  apply commuting_sameCycle (face M) (face N) h _ he
  intro d
  simp only [face,Equiv.Perm.mul_apply,ht,hf]

theorem face_cycle_reversing {M N : MapData} (h : Fin M.size → Fin N.size)
    (hMf : ∀ d, M.flip (M.flip d) = d)
    (hf : ∀ d, h (M.flip d) = N.flip (h d))
    (ht : ∀ d, h (M.turn d) = N.turn.symm (h d))
    {d e : Fin M.size} (he : (face M).SameCycle d e) :
    (face N).SameCycle (N.flip (h d)) (N.flip (h e)) := by
  have hstep : ∀ d, N.flip (h (face M d)) = (face N).symm (N.flip (h d)) := by
    intro d
    apply (face N).injective
    have hff : N.flip (N.flip (h d)) = h d := by rw [← hf,← hf,hMf]
    have hff' : N.flip (N.flip (h (face M d))) = h (face M d) := by rw [← hf,← hf,hMf]
    change N.turn (N.flip (N.flip (h (face M d)))) = _
    rw [hff',Equiv.apply_symm_apply]
    change N.turn (h (M.turn (M.flip d))) = N.flip (h d)
    rw [ht,N.turn.apply_symm_apply,hf]
  exact (commuting_sameCycle (face M) (face N).symm (fun d => N.flip (h d)) hstep he).of_inv

theorem isomorphic_refl (M : MapData) : Isomorphic M M := by
  exact ⟨Equiv.refl _,fun _ => rfl,Or.inl ⟨fun _ => rfl,Equiv.Perm.SameCycle.refl _ _⟩⟩

theorem isomorphic_trans {M N P : MapData}
    (hNf : ∀ d, N.flip (N.flip d) = d)
    (hPf : ∀ d, P.flip (P.flip d) = d)
    (hMN : Isomorphic M N) (hNP : Isomorphic N P) : Isomorphic M P := by
  obtain ⟨f,hff,htf⟩ := hMN
  obtain ⟨g,hgf,htg⟩ := hNP
  refine ⟨f.trans g,?_,?_⟩
  · intro d
    change g (f (M.flip d)) = P.flip (g (f d))
    rw [hff,hgf]
  · rcases htf with ⟨hft,hrf⟩ | ⟨hft,hrf⟩ <;>
      rcases htg with ⟨hgt,hrg⟩ | ⟨hgt,hrg⟩
    · left
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn (g (f d))
        rw [hft,hgt]
      · exact (face_cycle_preserving g hgf hgt hrf).trans hrg
    · right
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn.symm (g (f d))
        rw [hft,hgt]
      · exact (face_cycle_reversing g hNf hgf hgt hrf).trans hrg
    · right
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn.symm (g (f d))
        rw [hft,commuting_inverse N.turn P.turn g hgt]
      · have hh := face_cycle_preserving g hgf hgt hrf
        rw [hgf] at hh
        exact hh.trans hrg
    · left
      constructor
      · intro d
        change g (f (M.turn d)) = P.turn (g (f d))
        rw [hft,commuting_inverse N.turn P.turn.symm g hgt]
        rfl
      · have hh := face_cycle_reversing g hNf hgf hgt hrf
        rw [hgf,hPf] at hh
        exact hh.trans hrg

theorem isomorphic_symm {M N : MapData}
    (hNf : ∀ d, N.flip (N.flip d) = d)
    (h : Isomorphic M N) : Isomorphic N M := by
  obtain ⟨f,hf,ht⟩ := h
  have hif := inverse_commuting M.flip N.flip f hf
  refine ⟨f.symm,hif,?_⟩
  rcases ht with ⟨ht,hr⟩ | ⟨ht,hr⟩
  · have hit := inverse_commuting M.turn N.turn f ht
    exact Or.inl ⟨hit,by simpa using (face_cycle_preserving f.symm hif hit hr).symm⟩
  · have hit : ∀ d, f.symm (N.turn d) = M.turn.symm (f.symm d) := by
      intro d
      have hh := inverse_commuting M.turn N.turn.symm f ht
      simpa using commuting_inverse N.turn.symm M.turn f.symm hh d
    refine Or.inr ⟨hit,?_⟩
    have hh := face_cycle_reversing f.symm hNf hif hit hr
    rw [hif,f.symm_apply_apply] at hh
    have hMf (d : Fin M.size) : M.flip (M.flip d) = d := by
      apply f.injective
      rw [hf,hf,hNf]
    rw [hMf] at hh
    exact hh.symm

theorem patch_isomorphic_equivalence (w : List ℕ) : Equivalence
    (fun P Q : {M : MapData // IsPatch w M} => Isomorphic P.val Q.val) := by
  refine ⟨fun M => isomorphic_refl M.val,?_,?_⟩
  · intro M N h
    exact isomorphic_symm (fun d => (N.property.1 d).1) h
  · intro M N P hMN hNP
    exact isomorphic_trans (fun d => (N.property.1 d).1) (fun d => (P.property.1 d).1) hMN hNP

end OMA.A198014Work

-- CanonicalRoot
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem boundary_breaks (n i : ℕ) (hn : 0<n) (hi : i<6*n+7) :
    (¬ boundaryThree n i ∧ ¬ boundaryThree n ((i+1)%(6*n+7))) ↔
      i=0 ∨ i=2*n+1 ∨ i=4*n+4 := by
  rw [boundary_mod_step n i 1 hi (by omega)]
  unfold boundaryThree
  split_ifs <;> omega

theorem boundary_short_corner (n i : ℕ) (hn : 0<n) (hi : i<6*n+7)
    (hi0 : ¬ boundaryThree n i) (hi1 : ¬ boundaryThree n ((i+1)%(6*n+7)))
    (hj0 : ¬ boundaryThree n ((i+(2*n+1))%(6*n+7)))
    (hj1 : ¬ boundaryThree n ((i+(2*n+2))%(6*n+7))) : i=0 := by
  have hA := (boundary_breaks n i hn hi).mp ⟨hi0,hi1⟩
  have hB : (i+(2*n+1))%(6*n+7)=0 ∨
      (i+(2*n+1))%(6*n+7)=2*n+1 ∨ (i+(2*n+1))%(6*n+7)=4*n+4 := by
    apply (boundary_breaks n _ hn (Nat.mod_lt _ (by omega))).mp
    refine ⟨hj0,?_⟩
    have heq : (((i+(2*n+1))%(6*n+7))+1)%(6*n+7)=(i+(2*n+2))%(6*n+7) := by
      rw [Nat.mod_add_mod]
      congr 1
    rw [heq]
    exact hj1
  rcases hA with hA | hA | hA
  · exact hA
  · rw [hA,Nat.mod_eq_of_lt (by omega)] at hB
    omega
  · rw [hA,Nat.mod_eq_of_lt (by omega)] at hB
    omega

theorem boundary_reflection (n i : ℕ) (hi : i<6*n+7) :
    boundaryThree n (6*n+6-((4*n+4+i)%(6*n+7))) ↔ boundaryThree n i := by
  have hm : (4*n+4+i)%(6*n+7)=
      if 4*n+4+i<6*n+7 then 4*n+4+i else 4*n+4+i-(6*n+7) := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  unfold boundaryThree
  split_ifs <;> omega

theorem degree_from_boundaryWord {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) (i : ℕ) :
    degree M ((face M^i) d)=if boundaryThree n (i%(6*n+7)) then 3 else 2 := by
  have hL := outside_card_boundary h
  have hm : i%(6*n+7)<6*n+7 := Nat.mod_lt _ (by omega)
  have hg : degree M ((face M^i) d)=(boundaryWord M d)[i%(6*n+7)]! := by
    rw [← outside_pow_mod hd i,hL]
    exact (boundaryWord_get_degree d _ (by rw [hL]; exact hm)).symm
  rw [hg,hw,getElem!_pos _ _ (by rw [length_boundary]; exact hm)]
  exact boundary_get n _ hm

theorem canonical_start_unique {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) {d e : Fin M.size} (hd : d ∈ outside M) (he : e ∈ outside M)
    (hdw : boundaryWord M d=boundary n) (hew : boundaryWord M e=boundary n) : d=e := by
  obtain ⟨j,hj,hje⟩ := (orbit_isCycleOn (face M) M.root).exists_pow_eq hd he
  change j<(outside M).card at hj
  rw [outside_card_boundary h] at hj
  have ht (k : ℕ) (hk : k=0 ∨ k=1 ∨ k=2*n+1 ∨ k=2*n+2) :
      ¬ boundaryThree n ((j+k)%(6*n+7)) := by
    have he2 : degree M ((face M^k) e)=2 := by
      rw [degree_from_boundaryWord h he hew]
      have hkL : k<6*n+7 := by omega
      rw [Nat.mod_eq_of_lt hkL]
      have hnT : ¬ boundaryThree n k := by unfold boundaryThree; omega
      rw [if_neg hnT]
    have heq : (face M^(j+k)) d=(face M^k) e := by
      rw [Nat.add_comm,pow_add,Equiv.Perm.mul_apply,hje]
    rw [← heq,degree_from_boundaryWord h hd hdw] at he2
    intro hT
    rw [if_pos hT] at he2
    omega
  have hj0 : j=0 := boundary_short_corner n j hn hj
    (by simpa only [Nat.add_zero,Nat.mod_eq_of_lt hj] using ht 0 (Or.inl rfl))
    (ht 1 (Or.inr (Or.inl rfl)))
    (ht (2*n+1) (Or.inr (Or.inr (Or.inl rfl))))
    (ht (2*n+2) (Or.inr (Or.inr (Or.inr rfl))))
  simpa [hj0] using hje

theorem boundaryWord_of_coordinates {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (d : Fin M.size) (hc : ∀ i, i<6*n+7 → degree M ((face M^i) d)=
      if boundaryThree n i then 3 else 2) : boundaryWord M d=boundary n := by
  apply List.ext_getElem (by rw [boundaryWord_length,outside_card_boundary h,length_boundary])
  intro i hi hi'
  have hiL : i<6*n+7 := by simpa [length_boundary] using hi'
  have hg := boundaryWord_get_degree d i (by rw [outside_card_boundary h]; exact hiL)
  rw [getElem!_pos (boundaryWord M d) i hi] at hg
  exact hg.trans ((hc i hiL).trans (boundary_get n i hiL).symm)

theorem canonical_start_exists {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) :
    ∃ d ∈ outside M, boundaryWord M d=boundary n := by
  obtain ⟨d,hd,hc⟩ := patch_boundary_coordinate h
  rcases hc with hc | hc
  · refine ⟨d,hd,boundaryWord_of_coordinates h d ?_⟩
    intro i hi
    rw [hc,Nat.mod_eq_of_lt hi]
  · let d' := (face M^(4*n+4)) d
    refine ⟨d',mem_orbit.mpr (mem_orbit.mp hd).pow_right,boundaryWord_of_coordinates h d' ?_⟩
    intro i hi
    have heq : (face M^i) d'=(face M^(4*n+4+i)) d := by
      dsimp only [d']
      rw [← Equiv.Perm.mul_apply,← pow_add,Nat.add_comm]
    rw [heq,hc]
    simp only [boundary_reflection n i hi]

theorem orbit_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : Fin k ≃ Fin l) (hh : ∀ d, h (r d)=s (h d)) (d : Fin k) :
    orbit s (h d)=(orbit r d).image h := by
  ext e
  rw [mem_orbit,Finset.mem_image]
  constructor
  · intro he
    refine ⟨h.symm e,?_,h.apply_symm_apply e⟩
    apply mem_orbit.mpr
    have hc := commuting_sameCycle s r h.symm (inverse_commuting r s h hh) he
    simpa using hc
  · rintro ⟨x,hx,rfl⟩
    exact commuting_sameCycle r s h hh (mem_orbit.mp hx)

theorem degree_preserved {M N : MapData} (h : Fin M.size ≃ Fin N.size)
    (ht : ∀ d, h (M.turn d)=N.turn (h d)) (d : Fin M.size) :
    degree N (h d)=degree M d := by
  unfold degree
  rw [orbit_image_of_commuting M.turn N.turn h ht,Finset.card_image_of_injective _ h.injective]

theorem boundaryWord_preserved {M N : MapData} (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d)=N.flip (h d))
    (ht : ∀ d, h (M.turn d)=N.turn (h d))
    (hc : (outside N).card=(outside M).card) (d : Fin M.size) :
    boundaryWord N (h d)=boundaryWord M d := by
  have hface (d : Fin M.size) : h (face M d)=face N (h d) := by
    simp only [face,Equiv.Perm.mul_apply,ht,hf]
  unfold boundaryWord
  rw [hc]
  apply List.map_congr_left
  intro i hi
  rw [← commuting_nat_pow (face M) (face N) h hface]
  exact degree_preserved h ht _

theorem oriented_automorphism_trivial {M : MapData} {n : ℕ} (hM : IsPatch (boundary n) M)
    (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ d, h (M.flip d)=M.flip (h d))
    (ht : ∀ d, h (M.turn d)=M.turn (h d))
    (hr : (face M).SameCycle (h M.root) M.root) : h=1 := by
  obtain ⟨d,hd,hw⟩ := canonical_start_exists hM
  have hhd : h d ∈ outside M := mem_orbit.mpr
    (hr.symm.trans (face_cycle_preserving h hf ht (mem_orbit.mp hd)))
  have hhw : boundaryWord M (h d)=boundary n := (boundaryWord_preserved h hf ht rfl d).trans hw
  have hd' : h d=d := canonical_start_unique hM hn hhd hd hhw hw
  exact oriented_map_ext hM h (Equiv.refl _) ht (fun _ => rfl) hf (fun _ => rfl) d hd'

end OMA.A198014Work

-- Mirror
namespace OMA.A198014Work
open OMA.S_oeis_a198014

abbrev mirror (M : MapData) : MapData := ⟨M.size,M.flip,M.turn.symm,M.flip M.root⟩

theorem orbit_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r.symm d=orbit r d := by
  ext e
  rw [mem_orbit,mem_orbit]
  change (r⁻¹).SameCycle d e ↔ r.SameCycle d e
  exact Equiv.Perm.sameCycle_inv

theorem orbits_inverse {k : ℕ} (r : Equiv.Perm (Fin k)) : orbits r.symm=orbits r := by
  unfold orbits
  congr 1
  funext d
  exact orbit_inverse r d

theorem orbits_image_of_commuting {k l : ℕ} (r : Equiv.Perm (Fin k)) (s : Equiv.Perm (Fin l))
    (h : Fin k ≃ Fin l) (hh : ∀ d, h (r d)=s (h d)) :
    orbits s=(orbits r).image (fun F => F.image h) := by
  ext F
  constructor
  · intro hF
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hF
    refine Finset.mem_image.mpr ⟨orbit r (h.symm d),orbit_mem_orbits _ _,?_⟩
    rw [← orbit_image_of_commuting r s h hh,h.apply_symm_apply]
  · intro hF
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hG
    rw [← orbit_image_of_commuting r s h hh]
    exact orbit_mem_orbits _ _

theorem mirror_face_commute {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d : Fin M.size) :
    M.turn (face (mirror M) d)=(face M).symm (M.turn d) := by
  apply (face M).injective
  rw [(face M).apply_symm_apply]
  change M.turn (M.flip (M.turn (M.turn.symm (M.flip d))))=M.turn d
  rw [M.turn.apply_symm_apply,hf]

theorem mirror_face_cycle {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d e : Fin M.size) :
    (face (mirror M)).SameCycle d e ↔ (face M).SameCycle (M.turn d) (M.turn e) := by
  constructor
  · intro hh
    exact (commuting_sameCycle (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf) hh).of_inv
  · intro hh
    have hi := inverse_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf)
    have hc := commuting_sameCycle (face M).symm (face (mirror M)) M.turn.symm hi hh.inv
    simpa using hc

theorem mirror_orbits {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) :
    orbits (face (mirror M))=(orbits (face M)).image (fun F => F.image M.turn.symm) := by
  have hi := inverse_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf)
  rw [orbits_image_of_commuting (face M).symm (face (mirror M)) M.turn.symm hi,orbits_inverse]

theorem mirror_outside_mem {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d : Fin M.size) :
    d ∈ outside (mirror M) ↔ M.turn d ∈ outside M := by
  change (d ∈ orbit (face (mirror M)) (M.flip M.root)) ↔ M.turn d ∈ orbit (face M) M.root
  rw [mem_orbit,mirror_face_cycle hf,mem_orbit]
  have hr := (Equiv.Perm.SameCycle.refl (face M) M.root).apply_right
  change (face M).SameCycle (face M M.root) (M.turn d) ↔ (face M).SameCycle M.root (M.turn d)
  exact ⟨fun hh => hr.trans hh,fun hh => hr.symm.trans hh⟩

theorem mirror_outside {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) :
    outside (mirror M)=(outside M).image M.turn.symm := by
  ext d
  rw [mirror_outside_mem hf,Finset.mem_image]
  constructor
  · intro hd
    exact ⟨M.turn d,hd,M.turn.symm_apply_apply d⟩
  · rintro ⟨e,he,rfl⟩
    simpa using he

theorem mirror_inside {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) :
    inside (mirror M)=(inside M).image (fun F => F.image M.turn.symm) := by
  unfold inside
  rw [mirror_orbits hf,mirror_outside hf,Finset.image_erase (Finset.image_injective M.turn.symm.injective)]

theorem mirror_degree (M : MapData) (d : Fin M.size) : degree (mirror M) d=degree M d := by
  unfold degree
  exact congrArg Finset.card (orbit_inverse M.turn d)

theorem degree_sameCycle {M : MapData} {d e : Fin M.size} (h : M.turn.SameCycle d e) :
    degree M d=degree M e := congrArg Finset.card (orbit_eq_iff.mpr h)

theorem mirror_boundaryWord {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d)
    {d : Fin M.size} (hd : d ∈ outside M) :
    boundaryWord (mirror M) (M.turn.symm ((face M^((outside M).card-1)) d))=
      (boundaryWord M d).reverse := by
  let L := (outside M).card
  have hcard : (outside (mirror M)).card=L := by
    rw [mirror_outside hf,Finset.card_image_of_injective _ M.turn.symm.injective]
  have hi := inverse_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf)
  have hpow (i : ℕ) (hil : i<L) :
      ((face M).symm^i) ((face M^(L-1)) d)=(face M^(L-1-i)) d := by
    have heq : L-1=i+(L-1-i) := by omega
    nth_rw 1 [heq]
    rw [pow_add,Equiv.Perm.mul_apply]
    change (((face M)⁻¹^i)*(face M^i)) ((face M^(L-1-i)) d)=(face M^(L-1-i)) d
    rw [inv_pow,inv_mul_cancel]
    rfl
  apply List.ext_getElem (by simp only [boundaryWord_length,List.length_reverse,hcard]; rfl)
  intro i hi₁ hi₂
  have hil : i<L := by simpa only [List.length_reverse,boundaryWord_length] using hi₂
  simp only [boundaryWord,List.getElem_map,List.getElem_range,List.getElem_reverse,
    List.length_map,List.length_range]
  rw [← commuting_nat_pow (face M).symm (face (mirror M)) M.turn.symm hi,hpow i hil,mirror_degree]
  exact degree_sameCycle ((Equiv.Perm.SameCycle.refl M.turn _).symm_apply_left)

theorem orbit_family_closed {k : ℕ} (r : Equiv.Perm (Fin k)) {F : Finset (Fin k)}
    (hF : F ∈ orbits r) {d : Fin k} (hd : d ∈ F) : r d ∈ F := by
  obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hF
  exact mem_orbit.mpr (mem_orbit.mp hd).apply_right

theorem mirror_isPatch {M : MapData} {w : List ℕ} (h : IsPatch w M) : IsPatch w (mirror M) := by
  have hf (d : Fin M.size) : M.flip (M.flip d)=d := (h.1 d).1
  have ht : orbits (mirror M).turn=orbits M.turn := orbits_inverse M.turn
  have hi : Function.Injective (fun F : Finset (Fin M.size) => F.image M.turn.symm) :=
    Finset.image_injective M.turn.symm.injective
  have hcard (F : Finset (Fin M.size)) : (F.image M.turn.symm).card=F.card :=
    Finset.card_image_of_injective _ M.turn.symm.injective
  have ha : adjacent (mirror M)=adjacent M := by
    funext d e
    apply propext
    change ((M.turn⁻¹).SameCycle d e ∨ M.flip d=e) ↔ (M.turn.SameCycle d e ∨ M.flip d=e)
    rw [Equiv.Perm.sameCycle_inv]
  refine ⟨h.1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro d hc
    exact h.2.1 d hc.of_inv
  · intro d e hc hc'
    exact h.2.2.1 d e hc.of_inv hc'.of_inv
  · rw [ha]
    exact h.2.2.2.1
  · rw [ht]
    exact h.2.2.2.2.1
  · intro v d e hd he
    have hav : avoiding (mirror M) v=avoiding M v := by
      funext a b
      apply propext
      change (¬ (M.turn⁻¹).SameCycle v a ∧ ¬ (M.turn⁻¹).SameCycle v b ∧ adjacent (mirror M) a b) ↔ _
      rw [Equiv.Perm.sameCycle_inv,Equiv.Perm.sameCycle_inv,ha]
      rfl
    rw [hav]
    exact h.2.2.2.2.2.1 v d e (fun hh => hd hh.inv) (fun hh => he hh.inv)
  · rw [ht,mirror_orbits hf,Finset.card_image_of_injective _ hi]
    exact h.2.2.2.2.2.2.1
  · intro d e hc hv
    apply M.turn.injective
    exact h.2.2.2.2.2.2.2.1 _ _ ((mirror_face_cycle hf d e).mp hc)
      hv.of_inv.apply_left.apply_right
  · intro d
    rw [mirror_degree]
    rcases h.2.2.2.2.2.2.2.2.1 d with hh | ⟨hh,e,he,hve⟩
    · exact Or.inl hh
    · refine Or.inr ⟨hh,M.turn.symm e,?_,hve.symm_apply_right.inv⟩
      rw [mirror_outside_mem hf,M.turn.apply_symm_apply]
      exact he
  · intro F hF
    rw [mirror_inside hf] at hF
    obtain ⟨G,hG,rfl⟩ := Finset.mem_image.mp hF
    rw [hcard]
    exact h.2.2.2.2.2.2.2.2.2.1 G hG
  · rw [mirror_inside hf,Finset.filter_image]
    simp only [hcard]
    rw [Finset.card_image_of_injective _ hi]
    exact h.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨d,hd,F,hF,hF5,hFd⟩ := h.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨M.flip d,?_,F.image M.turn.symm,?_,hcard F |>.trans hF5,?_⟩
    · rw [mirror_outside_mem hf]
      exact mem_orbit.mpr (mem_orbit.mp hd).apply_right
    · rw [mirror_inside hf]
      exact Finset.mem_image.mpr ⟨F,hF,rfl⟩
    · change M.flip (M.flip d) ∈ F.image M.turn.symm
      rw [hf]
      apply Finset.mem_image.mpr
      refine ⟨M.turn d,?_,M.turn.symm_apply_apply d⟩
      have hh := orbit_family_closed (face M) (Finset.mem_of_mem_erase hF) hFd
      simpa only [face,Equiv.Perm.mul_apply,hf] using hh
  · obtain ⟨d,hd,hw⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2
    let d' := M.turn.symm ((face M^((outside M).card-1)) d)
    refine ⟨d',?_,?_⟩
    · rw [mirror_outside_mem hf]
      change M.turn (M.turn.symm _) ∈ outside M
      rw [M.turn.apply_symm_apply]
      exact mem_orbit.mpr (mem_orbit.mp hd).pow_right
    · have hb : boundaryWord (mirror M) d'=(boundaryWord M d).reverse := mirror_boundaryWord hf hd
      rcases hw with hw | hw
      · exact Or.inr (hb.trans (congrArg List.reverse hw))
      · exact Or.inl (by rw [hb,hw,List.reverse_reverse])

theorem mirror_mirror {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) : mirror (mirror M)=M := by
  cases M with
  | mk sz fl tr rt =>
    change MapData.mk sz fl tr (fl (fl rt))=MapData.mk sz fl tr rt
    rw [hf]

theorem mirror_isomorphic (M : MapData) : Isomorphic M (mirror M) := by
  refine ⟨Equiv.refl _,fun _ => rfl,Or.inr ⟨fun _ => rfl,?_⟩⟩
  exact Equiv.Perm.SameCycle.refl _ _

end OMA.A198014Work

-- Oriented
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def OrientedIso (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d)=N.flip (h d)) ∧
    (∀ d, h (M.turn d)=N.turn (h d)) ∧ (face N).SameCycle (h M.root) N.root

theorem OrientedIso.toIso {M N : MapData} (h : OrientedIso M N) : Isomorphic M N := by
  obtain ⟨f,hf,ht,hr⟩ := h
  exact ⟨f,hf,Or.inl ⟨ht,hr⟩⟩

theorem OrientedIso.refl (M : MapData) : OrientedIso M M :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,Equiv.Perm.SameCycle.refl _ _⟩

theorem OrientedIso.symm {M N : MapData} (h : OrientedIso M N) : OrientedIso N M := by
  obtain ⟨f,hf,ht,hr⟩ := h
  have hif := inverse_commuting M.flip N.flip f hf
  have hit := inverse_commuting M.turn N.turn f ht
  exact ⟨f.symm,hif,hit,by simpa using (face_cycle_preserving f.symm hif hit hr).symm⟩

theorem OrientedIso.trans {M N P : MapData} (h : OrientedIso M N) (k : OrientedIso N P) :
    OrientedIso M P := by
  obtain ⟨f,hf,ht,hr⟩ := h
  obtain ⟨g,kf,kt,kr⟩ := k
  exact ⟨f.trans g,fun d => by change g (f (M.flip d))=P.flip (g (f d)); rw [hf,kf],
    fun d => by change g (f (M.turn d))=P.turn (g (f d)); rw [ht,kt],
    (face_cycle_preserving g kf kt hr).trans kr⟩

theorem negative_face_iff {N : MapData} (hf : ∀ d, N.flip (N.flip d)=d) (d : Fin N.size) :
    (face N).SameCycle (N.flip d) N.root ↔
      (face (mirror N)).SameCycle d (mirror N).root := by
  rw [mirror_face_cycle hf]
  have hd : face N (N.flip d)=N.turn d := by simp [face,Equiv.Perm.mul_apply,hf]
  change (face N).SameCycle (N.flip d) N.root ↔
    (face N).SameCycle (N.turn d) (face N N.root)
  rw [← hd]
  constructor
  · exact fun hh => hh.apply_left.apply_right
  · intro hh
    simpa using hh.symm_apply_left.symm_apply_right

theorem isomorphic_iff_oriented_or_mirror {M N : MapData}
    (hf : ∀ d, N.flip (N.flip d)=d) :
    Isomorphic M N ↔ OrientedIso M N ∨ OrientedIso M (mirror N) := by
  constructor
  · rintro ⟨f,hf',ht⟩
    rcases ht with ⟨ht,hr⟩ | ⟨ht,hr⟩
    · exact Or.inl ⟨f,hf',ht,hr⟩
    · exact Or.inr ⟨f,hf',ht,(negative_face_iff hf _).mp hr⟩
  · rintro (h | h)
    · exact h.toIso
    · obtain ⟨f,hf',ht,hr⟩ := h
      exact ⟨f,hf',Or.inr ⟨ht,(negative_face_iff hf _).mpr hr⟩⟩

theorem OrientedIso.mirror {M N : MapData} (hfN : ∀ d, N.flip (N.flip d)=d)
    (h : OrientedIso M N) : OrientedIso (mirror M) (mirror N) := by
  obtain ⟨f,hf,ht,hr⟩ := h
  refine ⟨f,hf,commuting_inverse M.turn N.turn f ht,?_⟩
  rw [mirror_face_cycle hfN]
  have hh := hr.apply_left.apply_right
  change (face N).SameCycle (N.turn (f (M.flip M.root))) (N.turn (N.flip N.root))
  rw [hf]
  exact hh

abbrev Patch (w : List ℕ) := {M : MapData // IsPatch w M}

def orientedSetoid (w : List ℕ) : Setoid (Patch w) where
  r P Q := OrientedIso P.val Q.val
  iseqv := ⟨fun P => OrientedIso.refl P.val,fun h => h.symm,fun h k => h.trans k⟩

def OrientedClasses (w : List ℕ) := Quotient (orientedSetoid w)

def patchMirror {w : List ℕ} (P : Patch w) : Patch w := ⟨mirror P.val,mirror_isPatch P.property⟩

theorem patchMirror_involutive (w : List ℕ) : Function.Involutive (@patchMirror w) := by
  intro P
  apply Subtype.ext
  exact mirror_mirror (fun d => (P.property.1 d).1)

def reflectClass (w : List ℕ) : OrientedClasses w → OrientedClasses w :=
  Quotient.map patchMirror (fun P Q h => h.mirror (fun d => (Q.property.1 d).1))

theorem reflectClass_involutive (w : List ℕ) : Function.Involutive (reflectClass w) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro P
  change Quotient.mk (orientedSetoid w) (patchMirror (patchMirror P))=Quotient.mk _ P
  rw [patchMirror_involutive w]

def forgetOrientation (w : List ℕ) : OrientedClasses w → Classes w :=
  Quotient.lift (fun P => Quot.mk _ P) (fun P Q h => Quot.sound h.toIso)

theorem forgetOrientation_reflect (w : List ℕ) (c : OrientedClasses w) :
    forgetOrientation w (reflectClass w c)=forgetOrientation w c := by
  refine Quotient.inductionOn c ?_
  intro P
  exact (Quot.sound (r := fun P Q : Patch w => Isomorphic P.val Q.val) (mirror_isomorphic P.val)).symm

end OMA.A198014Work

-- SmallMaps
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem connected_of_descent {α : Type*} (r : α → α → Prop) (S : α → Prop)
    (root : α) (parent : α → α) (height : α → ℕ)
    (symm : ∀ a b, r a b → r b a)
    (desc : ∀ a, S a → a = root ∨
      (S (parent a) ∧ r a (parent a) ∧ height (parent a) < height a)) :
    ∀ a b, S a → S b → Relation.ReflTransGen r a b := by
  have reaches : ∀ k a, height a = k → S a → Relation.ReflTransGen r a root := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro a ha hs
      rcases desc a hs with hr | ⟨hp,he,hd⟩
      · rw [hr]
      · exact (Relation.ReflTransGen.single he).trans
          (ih (height (parent a)) (by omega) (parent a) rfl hp)
  intro a b ha hb
  exact (reaches _ a rfl ha).trans (Relation.ReflTransGen.mono (fun x y h => symm y x h) root b (reaches _ b rfl hb).swap)

theorem adjacent_symm (M : MapData) (hf : ∀ d, M.flip (M.flip d) = d)
    (a b : Fin M.size) (h : adjacent M a b) : adjacent M b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [← h, hf])

theorem avoiding_symm (M : MapData) (hf : ∀ d, M.flip (M.flip d) = d)
    (v a b : Fin M.size) (h : avoiding M v a b) : avoiding M v b a := by
  exact ⟨h.2.1,h.1,adjacent_symm M hf a b h.2.2⟩

def patchOne : MapData where
  size := 40
  flip := {
    toFun := ![39, 38, 32, 31, 30, 26, 25, 24, 20, 19, 15, 14, 13, 12, 11, 10, 18, 34, 16, 9, 8, 23, 35, 21, 7, 6, 5, 29, 36, 27, 4, 3, 2, 37, 17, 22, 28, 33, 1, 0]
    invFun := ![39, 38, 32, 31, 30, 26, 25, 24, 20, 19, 15, 14, 13, 12, 11, 10, 18, 34, 16, 9, 8, 23, 35, 21, 7, 6, 5, 29, 36, 27, 4, 3, 2, 37, 17, 22, 28, 33, 1, 0]
    left_inv := by decide
    right_inv := by decide }
  turn := {
    toFun := ![34, 39, 33, 32, 31, 27, 26, 25, 21, 20, 16, 15, 14, 0, 12, 11, 19, 35, 17, 10, 9, 24, 36, 22, 8, 7, 6, 30, 37, 28, 5, 4, 3, 38, 13, 18, 23, 29, 2, 1]
    invFun := ![13, 39, 38, 32, 31, 30, 26, 25, 24, 20, 19, 15, 14, 34, 12, 11, 10, 18, 35, 16, 9, 8, 23, 36, 21, 7, 6, 5, 29, 37, 27, 4, 3, 2, 0, 17, 22, 28, 33, 1]
    left_inv := by decide
    right_inv := by decide }
  root := 0

theorem patchOne_flip : ∀ d, patchOne.flip (patchOne.flip d) = d ∧ patchOne.flip d ≠ d := by decide
theorem patchOne_no_loops : ∀ d, ¬ patchOne.turn.SameCycle d (patchOne.flip d) := by decide
theorem patchOne_simple : ∀ d e, patchOne.turn.SameCycle d e → patchOne.turn.SameCycle (patchOne.flip d) (patchOne.flip e) → d = e := by decide
end OMA.A198014Work

-- CycleCertificate
namespace OMA.A198014Work

theorem sameCycle_iff_color {α β : Type*} [Finite α] (r : Equiv.Perm α)
    (color : α → β) (root : β → α) (steps : α → ℕ)
    (hc : ∀ a, color (r a) = color a)
    (hs : ∀ a, (r ^ steps a) a = root (color a)) (a b : α) :
    r.SameCycle a b ↔ color a = color b := by
  have hp : ∀ n a, color ((r ^ n) a) = color a := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]
  have hr (a : α) : r.SameCycle a (root (color a)) := by
    rw [← hs a]
    exact (Equiv.Perm.SameCycle.refl r a).pow_right
  constructor
  · intro h
    obtain ⟨n,rfl⟩ := h.exists_nat_pow_eq
    exact (hp n a).symm
  · intro h
    exact (hr a).trans (by simpa [h] using (hr b).symm)

open OMA.S_oeis_a198014

theorem orbit_eq_color_fiber {n m : ℕ} (r : Equiv.Perm (Fin n))
    (color : Fin n → Fin m) (hc : ∀ a b, r.SameCycle a b ↔ color a = color b)
    (a : Fin n) : orbit r a = Finset.univ.filter (fun d => color d = color a) := by
  ext d
  rw [orbit,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and,hc]
  exact eq_comm

theorem orbits_eq_color_image {n m : ℕ} (r : Equiv.Perm (Fin n))
    (color : Fin n → Fin m) (hc : ∀ a b, r.SameCycle a b ↔ color a = color b)
    (hs : Function.Surjective color) :
    orbits r = Finset.univ.image (fun i : Fin m => Finset.univ.filter (fun d => color d = i)) := by
  have ho (a : Fin n) : orbit r a = Finset.univ.filter (fun d => color d = color a) := by
    ext d
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, hc]
    exact eq_comm
  ext F
  simp only [orbits,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨color a,(ho a).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨a,ha⟩ := hs i
    exact ⟨a,by rw [ho,ha]⟩

theorem card_orbits_eq_of_color {n m : ℕ} (r : Equiv.Perm (Fin n))
    (color : Fin n → Fin m) (hc : ∀ a b, r.SameCycle a b ↔ color a = color b)
    (hs : Function.Surjective color) : (orbits r).card = m := by
  rw [orbits_eq_color_image r color hc hs]
  have hi : Function.Injective (fun i : Fin m => Finset.univ.filter (fun d => color d = i)) := by
    intro i j hij
    obtain ⟨a,ha⟩ := hs i
    have hm : a ∈ Finset.univ.filter (fun d => color d = i) := by simp [ha]
    dsimp only at hij
    rw [hij] at hm
    simpa [ha] using hm
  rw [Finset.card_image_of_injective _ hi]
  simp

end OMA.A198014Work

-- ExampleBase
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def vertexOne : Fin 40 → Fin 16 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 12, 11, 10, 13, 13, 10, 9, 8, 14, 14, 8, 7, 6, 5, 15, 15, 5, 4, 3, 2, 0, 13, 14, 15, 2, 1]
def faceOne : Fin 40 → Fin 6 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5]
def cycleOneRoot : Fin 16 → Fin 40 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 17, 22, 28]
def cycleOneSteps : Fin 40 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 1, 1]
theorem cycleOne (d e : Fin 40) :
    (patchOne.turn).SameCycle d e ↔ vertexOne d = vertexOne e := by
  apply sameCycle_iff_color (patchOne.turn) vertexOne cycleOneRoot cycleOneSteps
  · change ∀ a : Fin 40, _
    unfold patchOne
    decide
  · change ∀ a : Fin 40, @Eq (Fin 40) _ _
    unfold patchOne
    decide

def faceCycleOneRoot : Fin 6 → Fin 40 := ![0, 13, 18, 23, 29, 34]
def faceCycleOneSteps : Fin 40 → ℕ := ![0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1]
theorem faceCycleOne (d e : Fin 40) :
    (face patchOne).SameCycle d e ↔ faceOne d = faceOne e := by
  apply sameCycle_iff_color (face patchOne) faceOne faceCycleOneRoot faceCycleOneSteps
  · change ∀ a : Fin 40, _
    unfold patchOne
    decide
  · change ∀ a : Fin 40, @Eq (Fin 40) _ _
    unfold patchOne
    decide

def rootOne : Fin 17 → Fin 40 := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def parentOne : Fin 17 → Fin 40 → Fin 40 := ![![0, 39, 38, 32, 31, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 1, 38, 32, 31, 27, 26, 24, 21, 20, 16, 15, 14, 13, 11, 10, 18, 35, 35, 16, 8, 23, 36, 36, 21, 6, 5, 29, 37, 37, 27, 3, 2, 38, 34, 22, 28, 33, 1, 1], ![0, 1, 33, 32, 30, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 28, 27, 4, 2, 37, 0, 17, 22, 28, 33, 39], ![0, 39, 2, 31, 30, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 28, 27, 4, 3, 33, 0, 17, 22, 28, 38, 0], ![0, 39, 38, 3, 30, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 4, 32, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 4, 27, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 31, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 5, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 6, 27, 36, 37, 30, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 6, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 26, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 7, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 25, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 25, 8, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 21, 35, 22, 24, 6, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 9, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 20, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 20, 10, 14, 13, 0, 12, 11, 16, 34, 17, 19, 8, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 19, 16, 11, 13, 0, 12, 15, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 25, 24, 21, 19, 16, 15, 12, 0, 14, 10, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 5, 29, 36, 37, 27, 3, 2, 38, 0, 17, 22, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 24, 20, 19, 15, 14, 13, 0, 12, 11, 10, 17, 18, 10, 9, 23, 36, 36, 21, 6, 5, 29, 37, 37, 27, 3, 2, 38, 0, 35, 28, 33, 1, 0], ![0, 39, 38, 32, 31, 27, 26, 24, 20, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 8, 22, 23, 8, 7, 5, 29, 37, 37, 27, 3, 2, 38, 0, 17, 36, 33, 1, 0], ![0, 39, 38, 32, 31, 30, 25, 24, 21, 19, 16, 14, 13, 0, 12, 11, 18, 34, 17, 16, 9, 23, 35, 22, 21, 7, 6, 30, 28, 29, 4, 3, 2, 38, 0, 17, 22, 37, 1, 0]]
def heightOne : Fin 17 → Fin 40 → ℕ := ![![0, 2, 4, 6, 8, 8, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 0, 2, 4, 6, 6, 8, 9, 8, 10, 10, 12, 14, 0, 13, 11, 9, 8, 8, 10, 9, 7, 6, 6, 8, 9, 7, 5, 4, 4, 6, 5, 3, 2, 0, 7, 5, 3, 1, 1], ![0, 0, 9, 11, 10, 9, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 10, 8, 6, 7, 9, 11, 10, 8, 1, 3, 5, 7, 9, 0], ![0, 2, 0, 12, 10, 9, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 10, 8, 6, 7, 9, 11, 13, 0, 1, 3, 5, 7, 0, 1], ![0, 2, 4, 0, 9, 8, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 10, 0, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 0, 8, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 0, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 0, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 11, 0, 6, 6, 0, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 0, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 0, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 0, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 0, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 12, 0, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 0, 4, 5, 0, 11, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 0, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 0, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 9, 0, 4, 2, 1, 3, 5, 0, 2, 3, 0, 8, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 6, 5, 0, 2, 1, 3, 0, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 8, 7, 6, 5, 7, 0, 1, 0, 6, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 11, 10, 8, 6, 4, 2, 1, 3, 5, 7, 0, 0, 7, 9, 9, 8, 8, 10, 11, 9, 7, 6, 6, 8, 7, 5, 4, 1, 0, 7, 5, 3, 1], ![0, 2, 4, 6, 8, 8, 10, 10, 8, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 9, 0, 0, 9, 11, 9, 7, 6, 6, 8, 7, 5, 4, 1, 3, 0, 5, 3, 1], ![0, 2, 4, 6, 8, 10, 10, 8, 7, 6, 5, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 11, 10, 0, 0, 9, 7, 5, 4, 1, 3, 5, 0, 3, 1]]

def allowedOne (v : Fin 17) (d : Fin 40) : Prop :=
  v.val = 0 ∨ (vertexOne d).val + 1 ≠ v.val

theorem descentOne : ∀ v d, allowedOne v d → d = rootOne v ∨
    (allowedOne v (parentOne v d) ∧ adjacent patchOne d (parentOne v d) ∧
      heightOne v (parentOne v d) < heightOne v d) := by
  simp only [allowedOne, adjacent, cycleOne]
  unfold patchOne
  decide

theorem connectedOne (d e : Fin 40) : Relation.ReflTransGen (adjacent patchOne) d e := by
  exact connected_of_descent (adjacent patchOne) (allowedOne 0) (rootOne 0)
    (parentOne 0) (heightOne 0)
    (adjacent_symm patchOne (fun d => (patchOne_flip d).1))
    (descentOne 0) d e (Or.inl rfl) (Or.inl rfl)

theorem biconnectedOne (v d e : Fin 40)
    (hd : ¬ patchOne.turn.SameCycle v d) (he : ¬ patchOne.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchOne v) d e := by
  let mode : Fin 17 := ⟨(vertexOne v).val+1, by omega⟩
  have allowed (a : Fin 40) : allowedOne mode a ↔ ¬ patchOne.turn.SameCycle v a := by
    simp only [allowedOne, cycleOne, mode]
    simp [Fin.ext_iff, eq_comm]
  apply connected_of_descent (avoiding patchOne v) (allowedOne mode) (rootOne mode)
    (parentOne mode) (heightOne mode)
    (avoiding_symm patchOne (fun d => (patchOne_flip d).1) v) _ d e
    ((allowed d).mpr hd) ((allowed e).mpr he)
  intro a ha
  rcases descentOne mode a ha with hh | ⟨hp,hs,hlt⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hp,⟨(allowed a).mp ha,(allowed _).mp hp,hs⟩,hlt⟩

theorem vertexOne_surj : Function.Surjective vertexOne := by
  have hh : ∀ i, vertexOne (cycleOneRoot i) = i := by decide
  exact fun i => ⟨cycleOneRoot i,hh i⟩

theorem faceOne_surj : Function.Surjective faceOne := by
  have hh : ∀ i, faceOne (faceCycleOneRoot i) = i := by decide
  exact fun i => ⟨faceCycleOneRoot i,hh i⟩

theorem patchOne_vertex_count : (orbits patchOne.turn).card = 16 :=
  card_orbits_eq_of_color patchOne.turn vertexOne cycleOne vertexOne_surj

theorem patchOne_face_count : (orbits (face patchOne)).card = 6 :=
  card_orbits_eq_of_color (face patchOne) faceOne faceCycleOne faceOne_surj

theorem patchOne_orbits : orbits (face patchOne) =
    Finset.univ.image (fun i : Fin 6 => Finset.univ.filter (fun d => faceOne d = i)) :=
  orbits_eq_color_image (face patchOne) faceOne faceCycleOne faceOne_surj


end OMA.A198014Work

-- ExampleProperties
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem orbitOne (d : Fin 40) : orbit patchOne.turn d =
    Finset.univ.filter (fun e => vertexOne e = vertexOne d) :=
  orbit_eq_color_fiber _ _ cycleOne d

theorem faceOrbitOne (d : Fin 40) : orbit (face patchOne) d =
    Finset.univ.filter (fun e => faceOne e = faceOne d) :=
  orbit_eq_color_fiber _ _ faceCycleOne d

theorem outsideOne : outside patchOne = Finset.univ.filter (fun e => faceOne e = 0) := by
  exact faceOrbitOne patchOne.root

theorem degreeOne (d : Fin 40) : degree patchOne d =
    (Finset.univ.filter (fun e => vertexOne e = vertexOne d)).card := by
  exact congrArg Finset.card (orbitOne d)

theorem insideOne : inside patchOne =
    (Finset.univ.image (fun i : Fin 6 => Finset.univ.filter (fun d => faceOne d = i))).erase
      (Finset.univ.filter (fun d => faceOne d = 0)) := by
  rw [inside,patchOne_orbits,outsideOne]
  rfl

theorem patchOne_vertices : 3 ≤ (orbits patchOne.turn).card := by
  rw [patchOne_vertex_count]
  decide

theorem patchOne_euler : (orbits patchOne.turn).card + (orbits (face patchOne)).card =
    patchOne.size / 2 + 2 := by
  rw [patchOne_vertex_count,patchOne_face_count]
  decide

theorem patchOne_face_simple : ∀ d e, (face patchOne).SameCycle d e →
    patchOne.turn.SameCycle d e → d = e := by
  have h : ∀ d e : Fin 40, faceOne d = faceOne e → vertexOne d = vertexOne e → d=e := by decide
  intro d e hf hv
  exact h d e ((faceCycleOne d e).mp hf) ((cycleOne d e).mp hv)

theorem patchOne_degrees : ∀ d, degree patchOne d = 3 ∨
    (degree patchOne d = 2 ∧ ∃ e ∈ outside patchOne, patchOne.turn.SameCycle d e) := by
  intro d
  rw [degreeOne d, outsideOne]
  have h : ∀ d : Fin 40,
      (Finset.univ.filter (fun e => vertexOne e = vertexOne d)).card = 3 ∨
      ((Finset.univ.filter (fun e => vertexOne e = vertexOne d)).card = 2 ∧
        ∃ e ∈ Finset.univ.filter (fun e => faceOne e = 0), vertexOne d = vertexOne e) := by decide
  rcases h d with hh | ⟨hh,e,he,hv⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hh,e,he,(cycleOne d e).mpr hv⟩

theorem patchOne_face_sizes : ∀ F ∈ inside patchOne, F.card = 5 ∨ F.card = 6 := by
  intro F hF
  rw [insideOne] at hF
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hF)
  have hi : i ≠ 0 := by
    intro hi
    subst i
    exact (Finset.ne_of_mem_erase hF) rfl
  fin_cases i <;> first | contradiction | decide

theorem patchOne_pentagons : ((inside patchOne).filter (fun F => F.card = 5)).card = 3 := by
  rw [insideOne]
  unfold patchOne
  decide

theorem patchOne_rim : ∃ d ∈ outside patchOne, ∃ F ∈ inside patchOne,
    F.card = 5 ∧ patchOne.flip d ∈ F := by
  let F : Finset (Fin 40) := Finset.univ.filter (fun d : Fin 40 => faceOne d = (1 : Fin 6))
  rw [outsideOne,insideOne]
  refine ⟨(10 : Fin 40), by unfold patchOne; decide, F, ?_, ?_, ?_⟩
  · unfold patchOne
    decide
  · decide
  · unfold patchOne
    decide

theorem patchOne_boundary : ∃ d ∈ outside patchOne,
    boundaryWord patchOne d = boundary 1 ∨ boundaryWord patchOne d = (boundary 1).reverse := by
  refine ⟨(3 : Fin 40),?_,Or.inl ?_⟩
  · rw [outsideOne]
    unfold patchOne
    decide
  · unfold boundaryWord
    rw [outsideOne]
    have hh : ∀ j : ℕ, degree patchOne (((face patchOne)^j) (3 : Fin 40)) =
        (Finset.univ.filter (fun e => vertexOne e = vertexOne (((face patchOne)^j) (3 : Fin 40)))).card :=
      fun j => degreeOne _
    simp_rw [hh]
    unfold patchOne
    decide

theorem isPatchOne : IsPatch (boundary 1) patchOne :=
  ⟨patchOne_flip, patchOne_no_loops, patchOne_simple, connectedOne, patchOne_vertices,
    biconnectedOne, patchOne_euler, patchOne_face_simple, patchOne_degrees,
    patchOne_face_sizes, patchOne_pentagons, patchOne_rim, patchOne_boundary⟩

end OMA.A198014Work

-- SmallMapsTwo
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def patchTwo : MapData where
  size := 46
  flip := {
    toFun := ![45, 44, 43, 26, 25, 33, 32, 31, 39, 38, 37, 14, 13, 12, 11, 36, 18, 40, 16, 35, 29, 23, 41, 21, 28, 4, 3, 42, 24, 20, 34, 7, 6, 5, 30, 19, 15, 10, 9, 8, 17, 22, 27, 2, 1, 0]
    invFun := ![45, 44, 43, 26, 25, 33, 32, 31, 39, 38, 37, 14, 13, 12, 11, 36, 18, 40, 16, 35, 29, 23, 41, 21, 28, 4, 3, 42, 24, 20, 34, 7, 6, 5, 30, 19, 15, 10, 9, 8, 17, 22, 27, 2, 1, 0]
    left_inv := by decide
    right_inv := by decide }
  turn := {
    toFun := ![40, 45, 44, 27, 26, 28, 33, 32, 34, 39, 38, 15, 14, 0, 12, 37, 19, 41, 17, 36, 30, 24, 42, 22, 29, 5, 4, 43, 25, 21, 35, 8, 7, 6, 31, 20, 16, 11, 10, 9, 13, 18, 23, 3, 2, 1]
    invFun := ![13, 45, 44, 43, 26, 25, 33, 32, 31, 39, 38, 37, 14, 40, 12, 11, 36, 18, 41, 16, 35, 29, 23, 42, 21, 28, 4, 3, 5, 24, 20, 34, 7, 6, 8, 30, 19, 15, 10, 9, 0, 17, 22, 27, 2, 1]
    left_inv := by decide
    right_inv := by decide }
  root := 0

theorem patchTwo_flip : ∀ d, patchTwo.flip (patchTwo.flip d) = d ∧ patchTwo.flip d ≠ d := by decide
theorem patchTwo_no_loops : ∀ d, ¬ patchTwo.turn.SameCycle d (patchTwo.flip d) := by decide
theorem patchTwo_simple : ∀ d e, patchTwo.turn.SameCycle d e → patchTwo.turn.SameCycle (patchTwo.flip d) (patchTwo.flip e) → d = e := by decide
end OMA.A198014Work

-- ExampleBaseTwo
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def vertexTwo : Fin 46 → Fin 18 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0, 12, 11, 13, 14, 14, 13, 15, 16, 17, 17, 16, 5, 4, 3, 5, 16, 15, 8, 7, 6, 8, 15, 13, 11, 10, 9, 0, 14, 17, 3, 2, 1]
def faceTwo : Fin 46 → Fin 7 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6]
def cycleTwoRoot : Fin 18 → Fin 46 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 20, 21, 22]
def cycleTwoSteps : Fin 46 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 2, 0, 0, 0, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1]
theorem cycleTwo (d e : Fin 46) :
    (patchTwo.turn).SameCycle d e ↔ vertexTwo d = vertexTwo e := by
  apply sameCycle_iff_color (patchTwo.turn) vertexTwo cycleTwoRoot cycleTwoSteps
  · change ∀ a : Fin 46, _
    unfold patchTwo
    decide
  · change ∀ a : Fin 46, @Eq (Fin 46) _ _
    unfold patchTwo
    decide

def faceCycleTwoRoot : Fin 7 → Fin 46 := ![0, 13, 18, 23, 28, 34, 40]
def faceCycleTwoSteps : Fin 46 → ℕ := ![0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1]
theorem faceCycleTwo (d e : Fin 46) :
    (face patchTwo).SameCycle d e ↔ faceTwo d = faceTwo e := by
  apply sameCycle_iff_color (face patchTwo) faceTwo faceCycleTwoRoot faceCycleTwoSteps
  · change ∀ a : Fin 46, _
    unfold patchTwo
    decide
  · change ∀ a : Fin 46, @Eq (Fin 46) _ _
    unfold patchTwo
    decide

def rootTwo : Fin 19 → Fin 46 := ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def parentTwo : Fin 19 → Fin 46 → Fin 46 := ![![0, 45, 44, 43, 26, 28, 33, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 1, 44, 43, 26, 25, 33, 32, 34, 39, 37, 15, 14, 13, 11, 36, 18, 41, 41, 16, 29, 23, 42, 42, 21, 4, 3, 43, 25, 21, 20, 34, 6, 5, 30, 20, 16, 15, 10, 8, 40, 22, 27, 2, 1, 1], ![0, 1, 43, 27, 26, 28, 33, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 27, 2, 45], ![0, 45, 2, 27, 26, 28, 33, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 27, 44, 0], ![0, 45, 44, 3, 25, 28, 33, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 4, 27, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 43, 1, 0], ![0, 45, 44, 43, 4, 28, 33, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 26, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 5, 32, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 25, 3, 42, 28, 21, 35, 34, 7, 6, 30, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 6, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 33, 30, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 7, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 32, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 32, 8, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 31, 6, 5, 34, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 31, 34, 9, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 10, 39, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 31, 34, 39, 10, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 11, 38, 8, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 31, 34, 39, 38, 11, 13, 0, 12, 15, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 37, 9, 8, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 31, 34, 38, 37, 15, 12, 0, 14, 36, 18, 40, 17, 16, 35, 23, 41, 22, 21, 28, 3, 42, 24, 21, 35, 34, 7, 5, 30, 19, 16, 15, 10, 8, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 31, 39, 38, 37, 14, 13, 0, 12, 11, 16, 40, 17, 19, 29, 23, 41, 22, 21, 28, 3, 42, 24, 21, 20, 8, 6, 5, 30, 20, 36, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 25, 33, 31, 39, 38, 37, 14, 13, 0, 12, 11, 36, 17, 18, 36, 35, 23, 42, 42, 21, 4, 3, 43, 25, 20, 35, 34, 7, 5, 30, 19, 15, 11, 10, 9, 0, 41, 27, 2, 1, 0], ![0, 45, 44, 43, 26, 28, 33, 31, 39, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 20, 23, 41, 22, 21, 28, 3, 42, 24, 21, 30, 8, 6, 5, 8, 35, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 25, 32, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 21, 41, 22, 24, 4, 3, 42, 25, 29, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 22, 2, 1, 0], ![0, 45, 44, 43, 26, 25, 32, 31, 34, 38, 37, 14, 13, 0, 12, 11, 18, 40, 17, 16, 35, 29, 22, 23, 29, 4, 3, 43, 24, 20, 35, 34, 7, 5, 30, 19, 16, 11, 10, 9, 0, 17, 42, 2, 1, 0]]
def heightTwo : Fin 19 → Fin 46 → ℕ := ![![0, 2, 4, 6, 8, 9, 11, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 0, 2, 4, 6, 8, 10, 12, 12, 14, 13, 12, 14, 0, 13, 11, 9, 8, 8, 10, 9, 7, 6, 6, 8, 7, 5, 4, 8, 8, 10, 12, 11, 9, 11, 10, 10, 12, 14, 13, 0, 7, 5, 3, 1, 1], ![0, 0, 8, 7, 9, 9, 11, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 8, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 7, 9, 1, 3, 5, 7, 9, 0], ![0, 2, 0, 7, 9, 9, 11, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 8, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 7, 9, 1, 3, 5, 7, 0, 1], ![0, 2, 4, 0, 10, 9, 11, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 11, 0, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 7, 9, 1, 3, 5, 0, 3, 1], ![0, 2, 4, 6, 0, 9, 11, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 0, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 0, 12, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 0, 7, 6, 0, 7, 7, 9, 11, 13, 8, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 0, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 11, 0, 8, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 0, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 0, 10, 8, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 13, 0, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 0, 12, 10, 0, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 10, 9, 0, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 7, 0, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 10, 9, 11, 0, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 5, 0, 10, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 10, 9, 11, 13, 0, 2, 1, 3, 0, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 0, 12, 10, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 10, 9, 10, 8, 7, 0, 1, 0, 6, 4, 2, 3, 5, 7, 6, 4, 5, 7, 9, 7, 6, 8, 7, 7, 9, 11, 10, 8, 6, 5, 7, 9, 10, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 12, 10, 8, 6, 4, 2, 1, 3, 5, 0, 2, 3, 0, 8, 6, 4, 5, 7, 9, 7, 6, 8, 7, 9, 11, 12, 10, 10, 9, 0, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 10, 12, 12, 10, 8, 6, 4, 2, 1, 3, 5, 7, 0, 0, 7, 9, 9, 8, 8, 10, 9, 7, 6, 10, 10, 9, 11, 13, 11, 10, 8, 6, 5, 7, 9, 1, 0, 7, 5, 3, 1], ![0, 2, 4, 6, 8, 9, 11, 12, 10, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 0, 6, 4, 5, 7, 9, 7, 6, 8, 7, 0, 11, 12, 10, 11, 0, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 10, 12, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 0, 4, 5, 0, 9, 7, 6, 10, 0, 7, 9, 11, 11, 8, 6, 5, 5, 7, 9, 1, 3, 5, 5, 3, 1], ![0, 2, 4, 6, 8, 10, 12, 10, 9, 8, 6, 4, 2, 1, 3, 5, 4, 2, 3, 5, 7, 9, 0, 0, 9, 9, 7, 6, 10, 8, 7, 9, 11, 11, 8, 6, 5, 5, 7, 9, 1, 3, 0, 5, 3, 1]]

def allowedTwo (v : Fin 19) (d : Fin 46) : Prop :=
  v.val = 0 ∨ (vertexTwo d).val + 1 ≠ v.val

theorem descentTwo : ∀ v d, allowedTwo v d → d = rootTwo v ∨
    (allowedTwo v (parentTwo v d) ∧ adjacent patchTwo d (parentTwo v d) ∧
      heightTwo v (parentTwo v d) < heightTwo v d) := by
  simp only [allowedTwo, adjacent, cycleTwo]
  unfold patchTwo
  decide

theorem connectedTwo (d e : Fin 46) : Relation.ReflTransGen (adjacent patchTwo) d e := by
  exact connected_of_descent (adjacent patchTwo) (allowedTwo 0) (rootTwo 0)
    (parentTwo 0) (heightTwo 0)
    (adjacent_symm patchTwo (fun d => (patchTwo_flip d).1))
    (descentTwo 0) d e (Or.inl rfl) (Or.inl rfl)

theorem biconnectedTwo (v d e : Fin 46)
    (hd : ¬ patchTwo.turn.SameCycle v d) (he : ¬ patchTwo.turn.SameCycle v e) :
    Relation.ReflTransGen (avoiding patchTwo v) d e := by
  let mode : Fin 19 := ⟨(vertexTwo v).val+1, by omega⟩
  have allowed (a : Fin 46) : allowedTwo mode a ↔ ¬ patchTwo.turn.SameCycle v a := by
    simp only [allowedTwo, cycleTwo, mode]
    simp [Fin.ext_iff, eq_comm]
  apply connected_of_descent (avoiding patchTwo v) (allowedTwo mode) (rootTwo mode)
    (parentTwo mode) (heightTwo mode)
    (avoiding_symm patchTwo (fun d => (patchTwo_flip d).1) v) _ d e
    ((allowed d).mpr hd) ((allowed e).mpr he)
  intro a ha
  rcases descentTwo mode a ha with hh | ⟨hp,hs,hlt⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hp,⟨(allowed a).mp ha,(allowed _).mp hp,hs⟩,hlt⟩

theorem vertexTwo_surj : Function.Surjective vertexTwo := by
  have hh : ∀ i, vertexTwo (cycleTwoRoot i) = i := by decide
  exact fun i => ⟨cycleTwoRoot i,hh i⟩

theorem faceTwo_surj : Function.Surjective faceTwo := by
  have hh : ∀ i, faceTwo (faceCycleTwoRoot i) = i := by decide
  exact fun i => ⟨faceCycleTwoRoot i,hh i⟩

theorem patchTwo_vertex_count : (orbits patchTwo.turn).card = 18 :=
  card_orbits_eq_of_color patchTwo.turn vertexTwo cycleTwo vertexTwo_surj

theorem patchTwo_face_count : (orbits (face patchTwo)).card = 7 :=
  card_orbits_eq_of_color (face patchTwo) faceTwo faceCycleTwo faceTwo_surj

theorem patchTwo_orbits : orbits (face patchTwo) =
    Finset.univ.image (fun i : Fin 7 => Finset.univ.filter (fun d => faceTwo d = i)) :=
  orbits_eq_color_image (face patchTwo) faceTwo faceCycleTwo faceTwo_surj


end OMA.A198014Work

-- ExamplePropertiesTwo
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem orbitTwo (d : Fin 46) : orbit patchTwo.turn d =
    Finset.univ.filter (fun e => vertexTwo e = vertexTwo d) :=
  orbit_eq_color_fiber _ _ cycleTwo d

theorem faceOrbitTwo (d : Fin 46) : orbit (face patchTwo) d =
    Finset.univ.filter (fun e => faceTwo e = faceTwo d) :=
  orbit_eq_color_fiber _ _ faceCycleTwo d

theorem outsideTwo : outside patchTwo = Finset.univ.filter (fun e => faceTwo e = 0) := by
  exact faceOrbitTwo patchTwo.root

theorem degreeTwo (d : Fin 46) : degree patchTwo d =
    (Finset.univ.filter (fun e => vertexTwo e = vertexTwo d)).card := by
  exact congrArg Finset.card (orbitTwo d)

theorem insideTwo : inside patchTwo =
    (Finset.univ.image (fun i : Fin 7 => Finset.univ.filter (fun d => faceTwo d = i))).erase
      (Finset.univ.filter (fun d => faceTwo d = 0)) := by
  rw [inside,patchTwo_orbits,outsideTwo]
  rfl

theorem patchTwo_vertices : 3 ≤ (orbits patchTwo.turn).card := by
  rw [patchTwo_vertex_count]
  decide

theorem patchTwo_euler : (orbits patchTwo.turn).card + (orbits (face patchTwo)).card =
    patchTwo.size / 2 + 2 := by
  rw [patchTwo_vertex_count,patchTwo_face_count]
  decide

theorem patchTwo_face_simple : ∀ d e, (face patchTwo).SameCycle d e →
    patchTwo.turn.SameCycle d e → d = e := by
  have h : ∀ d e : Fin 46, faceTwo d = faceTwo e → vertexTwo d = vertexTwo e → d=e := by decide
  intro d e hf hv
  exact h d e ((faceCycleTwo d e).mp hf) ((cycleTwo d e).mp hv)

theorem patchTwo_degrees : ∀ d, degree patchTwo d = 3 ∨
    (degree patchTwo d = 2 ∧ ∃ e ∈ outside patchTwo, patchTwo.turn.SameCycle d e) := by
  intro d
  rw [degreeTwo d, outsideTwo]
  have h : ∀ d : Fin 46,
      (Finset.univ.filter (fun e => vertexTwo e = vertexTwo d)).card = 3 ∨
      ((Finset.univ.filter (fun e => vertexTwo e = vertexTwo d)).card = 2 ∧
        ∃ e ∈ Finset.univ.filter (fun e => faceTwo e = 0), vertexTwo d = vertexTwo e) := by decide
  rcases h d with hh | ⟨hh,e,he,hv⟩
  · exact Or.inl hh
  · exact Or.inr ⟨hh,e,he,(cycleTwo d e).mpr hv⟩

theorem patchTwo_face_sizes : ∀ F ∈ inside patchTwo, F.card = 5 ∨ F.card = 6 := by
  intro F hF
  rw [insideTwo] at hF
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hF)
  have hi : i ≠ 0 := by
    intro hi
    subst i
    exact (Finset.ne_of_mem_erase hF) rfl
  fin_cases i <;> first | contradiction | decide

theorem patchTwo_pentagons : ((inside patchTwo).filter (fun F => F.card = 5)).card = 3 := by
  rw [insideTwo]
  unfold patchTwo
  decide

theorem patchTwo_rim : ∃ d ∈ outside patchTwo, ∃ F ∈ inside patchTwo,
    F.card = 5 ∧ patchTwo.flip d ∈ F := by
  let F : Finset (Fin 46) := Finset.univ.filter (fun d : Fin 46 => faceTwo d = (1 : Fin 7))
  rw [outsideTwo,insideTwo]
  refine ⟨(11 : Fin 46), by unfold patchTwo; decide, F, ?_, ?_, ?_⟩
  · unfold patchTwo
    decide
  · decide
  · unfold patchTwo
    decide

theorem patchTwo_boundary : ∃ d ∈ outside patchTwo,
    boundaryWord patchTwo d = boundary 1 ∨ boundaryWord patchTwo d = (boundary 1).reverse := by
  refine ⟨(6 : Fin 46),?_,Or.inl ?_⟩
  · rw [outsideTwo]
    unfold patchTwo
    decide
  · unfold boundaryWord
    rw [outsideTwo]
    have hh : ∀ j : ℕ, degree patchTwo (((face patchTwo)^j) (6 : Fin 46)) =
        (Finset.univ.filter (fun e => vertexTwo e = vertexTwo (((face patchTwo)^j) (6 : Fin 46)))).card :=
      fun j => degreeTwo _
    simp_rw [hh]
    unfold patchTwo
    decide

theorem isPatchTwo : IsPatch (boundary 1) patchTwo :=
  ⟨patchTwo_flip, patchTwo_no_loops, patchTwo_simple, connectedTwo, patchTwo_vertices,
    biconnectedTwo, patchTwo_euler, patchTwo_face_simple, patchTwo_degrees,
    patchTwo_face_sizes, patchTwo_pentagons, patchTwo_rim, patchTwo_boundary⟩

end OMA.A198014Work

-- TwoClasses
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def firstClass : Classes (boundary 1) := Quot.mk _ ⟨patchOne,isPatchOne⟩
def secondClass : Classes (boundary 1) := Quot.mk _ ⟨patchTwo,isPatchTwo⟩

theorem firstClass_ne_secondClass : firstClass ≠ secondClass := by
  intro hh
  have hc := congrArg (classSize (boundary 1)) hh
  have h40 : classSize (boundary 1) firstClass = 40 := rfl
  have h46 : classSize (boundary 1) secondClass = 46 := rfl
  omega

instance first_classes_nontrivial : Nontrivial (Classes (boundary 1)) :=
  ⟨⟨firstClass,secondClass,firstClass_ne_secondClass⟩⟩

theorem first_count_lower_bound [Finite (Classes (boundary 1))] :
    2 ≤ Nat.card (Classes (boundary 1)) := by
  let f : Fin 2 → Classes (boundary 1) := fun i => if i=0 then firstClass else secondClass
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f,firstClass_ne_secondClass,Ne.symm firstClass_ne_secondClass]
  simpa using Nat.card_le_card_of_injective f hf

end OMA.A198014Work

-- Chirality
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option allowUnsafeReducibility true in
attribute [local reducible] patchOne patchTwo
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem canonical_start_preserved {M N : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hN : IsPatch (boundary n) N) (hn : 0<n)
    (h : Fin M.size ≃ Fin N.size)
    (hf : ∀ d, h (M.flip d)=N.flip (h d))
    (ht : ∀ d, h (M.turn d)=N.turn (h d))
    (hr : (face N).SameCycle (h M.root) N.root)
    {d : Fin M.size} {e : Fin N.size}
    (hd : d ∈ outside M) (he : e ∈ outside N)
    (hdw : boundaryWord M d=boundary n) (hew : boundaryWord N e=boundary n) : h d=e := by
  apply canonical_start_unique hN hn _ he _ hew
  · exact mem_orbit.mpr (hr.symm.trans (face_cycle_preserving h hf ht (mem_orbit.mp hd)))
  · exact (boundaryWord_preserved h hf ht
      ((outside_card_boundary hN).trans (outside_card_boundary hM).symm) d).trans hdw

theorem mirror_face_card {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (d : Fin M.size) :
    (orbit (face (mirror M)) d).card=(orbit (face M) (M.turn d)).card := by
  rw [← orbit_inverse (face M) (M.turn d),
    orbit_image_of_commuting (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf),
    Finset.card_image_of_injective _ M.turn.injective]

theorem patchOne_start : (3 : Fin 40) ∈ outside patchOne ∧
    boundaryWord patchOne 3=boundary 1 := by
  constructor
  · rw [outsideOne]
    unfold patchOne
    decide
  · unfold boundaryWord
    rw [outsideOne]
    simp_rw [degreeOne]
    unfold patchOne
    decide

theorem mirrorOne_start : (25 : Fin 40) ∈ outside (mirror patchOne) ∧
    boundaryWord (mirror patchOne) 25=boundary 1 := by
  constructor
  · rw [mirror_outside_mem (fun d => (patchOne_flip d).1),outsideOne]
    unfold patchOne
    decide
  · unfold boundaryWord
    rw [mirror_outside (fun d => (patchOne_flip d).1),Finset.card_image_of_injective _ patchOne.turn.symm.injective,outsideOne]
    simp_rw [mirror_degree,degreeOne]
    unfold patchOne
    decide

theorem patchOne_chiral : ¬ OrientedIso patchOne (mirror patchOne) := by
  rintro ⟨h,hf,ht,hr⟩
  have hd : h 3=25 := canonical_start_preserved isPatchOne (mirror_isPatch isPatchOne)
    (by decide) h hf ht hr patchOne_start.1 mirrorOne_start.1 patchOne_start.2 mirrorOne_start.2
  have hface (d : Fin 40) : h (face patchOne d)=face (mirror patchOne) (h d) := by
    simp only [face,Equiv.Perm.mul_apply,ht,hf]
  have hc := congrArg Finset.card
    (orbit_image_of_commuting (face patchOne) (face (mirror patchOne)) h hface (patchOne.flip 3))
  rw [hf,hd,Finset.card_image_of_injective _ h.injective,
    mirror_face_card (fun d => (patchOne_flip d).1),faceOrbitOne,faceOrbitOne] at hc
  have h5 : (Finset.univ.filter (fun e => faceOne e=faceOne (patchOne.flip 3))).card=5 := by
    unfold patchOne
    decide
  have h6 : (Finset.univ.filter (fun e => faceOne e=faceOne (patchOne.turn (patchOne.flip 25)))).card=6 := by
    unfold patchOne
    decide
  rw [h5,h6] at hc
  omega

def reflectionTwo : Equiv.Perm (Fin 46) where
  toFun := ![43, 44, 45, 13, 14, 37, 38, 39, 31, 32, 33, 25, 26, 3, 4, 28, 21, 42, 23, 29, 35, 16, 41, 18, 36, 11, 12, 40, 15, 19, 30, 8, 9, 10, 34, 20, 24, 5, 6, 7, 27, 22, 17, 0, 1, 2]
  invFun := ![43, 44, 45, 13, 14, 37, 38, 39, 31, 32, 33, 25, 26, 3, 4, 28, 21, 42, 23, 29, 35, 16, 41, 18, 36, 11, 12, 40, 15, 19, 30, 8, 9, 10, 34, 20, 24, 5, 6, 7, 27, 22, 17, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

theorem patchTwo_symmetric : OrientedIso patchTwo (mirror patchTwo) := by
  refine ⟨reflectionTwo,?_,?_,?_⟩
  · unfold patchTwo reflectionTwo
    decide
  · unfold patchTwo reflectionTwo
    decide
  · rw [mirror_face_cycle (fun d => (patchTwo_flip d).1),faceCycleTwo]
    unfold patchTwo reflectionTwo
    decide

end OMA.A198014Work

-- InvolutionCount
namespace OMA.A198014Work

def involutionSetoid {α : Type*} (f : α → α) (hf : Function.Involutive f) : Setoid α where
  r a b := a=b ∨ a=f b
  iseqv := by
    constructor
    · exact fun a => Or.inl rfl
    · intro a b h
      rcases h with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h,hf])
    · intro a b c hab hbc
      rcases hab with hab | hab <;> rcases hbc with hbc | hbc
      · exact Or.inl (hab.trans hbc)
      · exact Or.inr (hab.trans hbc)
      · exact Or.inr (by rw [hab,hbc])
      · exact Or.inl (by rw [hab,hbc,hf])

abbrev flipGroup := Equiv.Perm (Fin 2)
def flipSwap : flipGroup := Equiv.swap 0 1

theorem flipGroup_cases (g : flipGroup) : g=1 ∨ g=flipSwap := by
  have hh : ∀ g : flipGroup, g=1 ∨ g=flipSwap := by decide
  exact hh g

@[instance_reducible] def involutionAction {α : Type*} (f : α → α) (hf : Function.Involutive f) : MulAction flipGroup α where
  smul g x := if g=1 then x else f x
  one_smul x := by
    change (if (1 : flipGroup)=1 then x else f x)=x
    simp
  mul_smul g h x := by
    change (if g*h=1 then x else f x)=
      (if g=1 then (if h=1 then x else f x) else f (if h=1 then x else f x))
    rcases flipGroup_cases g with rfl | rfl <;> rcases flipGroup_cases h with rfl | rfl
    all_goals simp [flipSwap,show (Equiv.swap (0 : Fin 2) 1) ≠ 1 by decide]
    exact (hf x).symm

theorem involution_orbitRel {α : Type*} (f : α → α) (hf : Function.Involutive f) (a b : α) :
    letI := involutionAction f hf
    (MulAction.orbitRel flipGroup α) a b ↔ (involutionSetoid f hf) a b := by
  letI := involutionAction f hf
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  change (∃ g : flipGroup, (if g=1 then b else f b)=a) ↔ (a=b ∨ a=f b)
  constructor
  · rintro ⟨g,hg⟩
    rcases flipGroup_cases g with rfl | rfl
    · exact Or.inl (by simpa using hg.symm)
    · exact Or.inr (by simpa [show flipSwap ≠ 1 by decide] using hg.symm)
  · rintro (h | h)
    · exact ⟨1,by simp [h]⟩
    · exact ⟨flipSwap,by simp [h,show flipSwap ≠ 1 by decide]⟩

theorem involution_quotient_count {α : Type*} [Finite α] (f : α → α) (hf : Function.Involutive f) :
    Nat.card α + Nat.card {a : α // f a=a} = 2*Nat.card (Quotient (involutionSetoid f hf)) := by
  classical
  letI := Fintype.ofFinite α
  letI := involutionAction f hf
  letI := Fintype.ofFinite (Quotient (MulAction.orbitRel flipGroup α))
  let (g : flipGroup) := Fintype.ofFinite (MulAction.fixedBy α g)
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group flipGroup α
  have hG : (Finset.univ : Finset flipGroup)={1,flipSwap} := by decide
  have hne : (1 : flipGroup) ∉ ({flipSwap} : Finset flipGroup) := by decide
  have hOne : MulAction.fixedBy α (1 : flipGroup)=Set.univ := by ext x; simp
  have hSwap : MulAction.fixedBy α flipSwap={a | f a=a} := by
    ext a
    change (if flipSwap=1 then a else f a)=a ↔ f a=a
    simp [show flipSwap ≠ 1 by decide]
  have hQ : Nat.card (Quotient (MulAction.orbitRel flipGroup α))=
      Nat.card (Quotient (involutionSetoid f hf)) :=
    Nat.card_congr (Quotient.congrRight (involution_orbitRel f hf))
  rw [hG,Finset.sum_insert hne,Finset.sum_singleton] at hB
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [hOne,hSwap,hQ] at hB
  have htwo : Nat.card flipGroup=2 := by simp [Nat.card_eq_fintype_card,Fintype.card_perm]
  rw [htwo] at hB
  have hu : Nat.card (↑(Set.univ : Set α))=Nat.card α := Nat.card_congr (Equiv.Set.univ α)
  rw [hu] at hB
  have hfix : Nat.card (↑({a : α | f a=a} : Set α))=Nat.card {a : α // f a=a} := by
    exact Nat.card_congr {
      toFun := fun x => ⟨x.val,x.property⟩
      invFun := fun x => ⟨x.val,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [hfix] at hB
  omega

end OMA.A198014Work

-- Algebra

namespace OMA.A198014Work
open PowerSeries OMA.S_oeis_a198014

def predicted (n : ℕ) : ℕ :=
  let k := n / 6
  match n % 6 with
  | 0 => 72*k^3 + 24*k^2 + 8*k
  | 1 => 72*k^3 + 60*k^2 + 19*k + 2
  | 2 => 72*k^3 + 96*k^2 + 48*k + 8
  | 3 => 72*k^3 + 132*k^2 + 83*k + 18
  | 4 => 72*k^3 + 168*k^2 + 136*k + 37
  | _ => 72*k^3 + 204*k^2 + 195*k + 63

@[simp] theorem predicted_zero : predicted 0 = 0 := by norm_num [predicted]

theorem predicted_pos {n : ℕ} (hn : 0 < n) : 0 < predicted n := by
  have hm : n % 6 < 6 := Nat.mod_lt _ (by decide)
  have hd := Nat.mod_add_div n 6
  generalize hk : n / 6 = k at *
  generalize hr : n % 6 = r at *
  unfold predicted
  rw [hk, hr]
  interval_cases r <;> simp only
  · have : 0 < k := by omega
    positivity
  all_goals positivity

theorem predicted_rec (n : ℕ) :
    (predicted (n+8) : ℤ) - predicted (n+7) - 2*predicted (n+6) +
      predicted (n+5) + 2*predicted (n+4) + predicted (n+3) -
      2*predicted (n+2) - predicted (n+1) + predicted n = 0 := by
  let k := n / 6
  let j := n % 6
  have hn : n = 6*k+j := by dsimp [k,j]; omega
  have hj : j < 6 := Nat.mod_lt _ (by decide)
  rw [hn]
  interval_cases j <;>
    norm_num [predicted, Nat.add_assoc, Nat.mul_add_mod, Nat.mul_add_div,
      Nat.mul_div_right, Nat.mul_mod_right] <;> ring

noncomputable def predictedSeries : PowerSeries ℚ :=
  PowerSeries.mk fun n => (predicted n : ℚ)

theorem predicted_series_identity :
    predictedSeries * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) =
      (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X := by
  have den : ((1-X)^4 * (1+X)^2 * (1+X+X^2) : PowerSeries ℚ) =
      1-X-2*X^2+X^3+2*X^4+X^5-2*X^6-X^7+X^8 := by ring
  have num : ((3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X : PowerSeries ℚ) =
      (2:ℕ) • X + (6:ℕ) • X^2 + (6:ℕ) • X^3 + (5:ℕ) • X^4 +
        (2:ℕ) • X^5 + (3:ℕ) • X^6 := by simp [nsmul_eq_mul]; ring
  have expand : predictedSeries * (1-X-2*X^2+X^3+2*X^4+X^5-2*X^6-X^7+X^8) =
      predictedSeries-predictedSeries*X-(2:ℕ)•(predictedSeries*X^2)+
        predictedSeries*X^3+(2:ℕ)•(predictedSeries*X^4)+predictedSeries*X^5-
        (2:ℕ)•(predictedSeries*X^6)-predictedSeries*X^7+predictedSeries*X^8 := by
    simp [nsmul_eq_mul]; ring
  have h0 (j : ℕ) : coeff j predictedSeries = (predicted j : ℚ) := by
    simp [predictedSeries]
  have h1 (j : ℕ) : coeff j (predictedSeries*X) =
      if 1≤j then coeff (j-1) predictedSeries else 0 := by
    simpa using coeff_mul_X_pow' predictedSeries 1 j
  rw [den, num, expand]
  ext k
  simp only [map_add, map_sub, map_nsmul, h1, coeff_mul_X_pow', h0,
    coeff_X, coeff_X_pow]
  by_cases hk : k < 8
  · interval_cases k <;> norm_num [predicted]
  · obtain ⟨n,rfl⟩ : ∃ n, k=n+8 := ⟨k-8,by omega⟩
    have hr : (predicted (n+8) : ℚ) - predicted (n+7) - 2*predicted (n+6) +
        predicted (n+5) + 2*predicted (n+4) + predicted (n+3) -
        2*predicted (n+2) - predicted (n+1) + predicted n = 0 := by
      exact_mod_cast predicted_rec n
    simpa [show 1≤n+8 by omega, show 2≤n+8 by omega, show 3≤n+8 by omega,
      show 4≤n+8 by omega, show 5≤n+8 by omega, show 6≤n+8 by omega,
      show 7≤n+8 by omega, show 8≤n+8 by omega,
      show 1≠n+8 by omega, show 2≠n+8 by omega, show 3≠n+8 by omega,
      show 4≠n+8 by omega, show 5≠n+8 by omega, show 6≠n+8 by omega,
      show n+8≠1 by omega, show n+8≠2 by omega, show n+8≠3 by omega,
      show n+8≠4 by omega, show n+8≠5 by omega, show n+8≠6 by omega,
      nsmul_eq_mul] using hr

theorem series_eq_predicted_iff : series = predictedSeries ↔
    ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n := by
  constructor
  · intro h n hn
    have hc := congrArg (coeff n) h
    simpa [series, predictedSeries, Nat.ne_of_gt hn] using hc
  · intro hc
    ext n
    by_cases hn : n = 0
    · simp [hn, series, predictedSeries]
    · simpa [series, predictedSeries, hn] using
        congrArg (fun k : ℕ => (k : ℚ)) (hc n (Nat.pos_of_ne_zero hn))

theorem finite_of_count_formula
    (h : ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n)
    (n : ℕ) (hn : 0 < n) : Finite (Classes (boundary n)) := by
  exact (Nat.card_pos_iff.mp (h n hn ▸ predicted_pos hn)).2

theorem identity_iff_count_formula :
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) =
      (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X ↔
    ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n := by
  rw [← series_eq_predicted_iff]
  constructor
  · intro h
    have hd : ((1-X)^4 * (1+X)^2 * (1+X+X^2) : PowerSeries ℚ) ≠ 0 := by
      intro hz
      have hh := congrArg (constantCoeff (R := ℚ)) hz
      norm_num at hh
    exact mul_right_cancel₀ hd (h.trans predicted_series_identity.symm)
  · intro h
    rw [h]
    exact predicted_series_identity

theorem target_iff_count_formula :
    ((∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
      series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) =
        (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X) ↔
    ∀ n : ℕ, 0 < n → Nat.card (Classes (boundary n)) = predicted n := by
  constructor
  · exact fun h => identity_iff_count_formula.mp h.2
  · intro h
    exact ⟨finite_of_count_formula h, identity_iff_count_formula.mpr h⟩

end OMA.A198014Work

-- ReflectionArithmetic
namespace OMA.A198014Work

def markedCount (n : ℕ) : ℕ := (2*n*(n+1)^2+1)/3

def reflectedCount (n : ℕ) : ℕ :=
  match n%6 with
  | 0 => 12*(n/6)
  | 1 => 6*(n/6)+1
  | 2 => 12*(n/6)+4
  | 3 => 6*(n/6)+4
  | 4 => 12*(n/6)+7
  | _ => 6*(n/6)+6

theorem reflectedCount_even (n : ℕ) (h : n%2=0) :
    reflectedCount n = n + (n+1)/3 + (2*n)/3 := by
  have hn : n=6*(n/6)+n%6 := by omega
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize hk : n/6=k at *
  generalize hj : n%6=j at *
  rw [hn] at *
  interval_cases j <;> norm_num [reflectedCount,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] at * <;> omega

theorem reflectedCount_odd (n : ℕ) (h : n%2=1) :
    reflectedCount n = (n+1)/2 + (n+1)/3 + (n+3)/6 := by
  have hn : n=6*(n/6)+n%6 := by omega
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize hk : n/6=k at *
  generalize hj : n%6=j at *
  rw [hn] at *
  interval_cases j <;> norm_num [reflectedCount,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] at * <;> omega

/-- Candidate parameter sets for the observed reflection-axis families. -/
def ReflectionCode (n : ℕ) : Type :=
  if n%2=0 then
    (Fin (n/2) ⊕ Fin ((n+1)/3)) ⊕ (Fin (n/2) ⊕ Fin ((2*n)/3))
  else (Fin ((n+1)/2) ⊕ Fin ((n+1)/3)) ⊕ Fin ((n+3)/6)

instance (n : ℕ) : Finite (ReflectionCode n) := by
  unfold ReflectionCode
  split <;> infer_instance

theorem card_ReflectionCode (n : ℕ) : Nat.card (ReflectionCode n) = reflectedCount n := by
  unfold ReflectionCode
  split_ifs with h
  · rw [reflectedCount_even n h]
    simp only [Nat.card_sum,Nat.card_fin]
    omega
  · have ho : n%2=1 := by omega
    rw [reflectedCount_odd n ho]
    simp only [Nat.card_sum,Nat.card_fin]

theorem predicted_double (n : ℕ) : 2*predicted n = markedCount n + reflectedCount n := by
  have hn : n=6*(n/6)+n%6 := by omega
  have hm : n%6<6 := Nat.mod_lt _ (by decide)
  generalize hk : n/6=k at *
  generalize hj : n%6=j at *
  rw [hn]
  interval_cases j <;> norm_num [predicted,markedCount,reflectedCount,Nat.add_assoc,Nat.mul_add_mod,Nat.mul_add_div] <;>
    ring_nf <;> omega

end OMA.A198014Work

-- CountReduction
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def MirrorClasses (w : List ℕ) := Quotient (involutionSetoid (reflectClass w) (reflectClass_involutive w))

def mirrorClassesToClasses (w : List ℕ) : MirrorClasses w → Classes w :=
  Quotient.lift (forgetOrientation w) (by
    intro a b h
    rcases h with h | h
    · exact congrArg (forgetOrientation w) h
    · rw [h,forgetOrientation_reflect])

def classesToMirrorClasses (w : List ℕ) : Classes w → MirrorClasses w :=
  Quot.lift (fun P => Quotient.mk _ (Quotient.mk (orientedSetoid w) P)) (by
    intro P Q h
    apply Quotient.sound
    rcases (isomorphic_iff_oriented_or_mirror (fun d => (Q.property.1 d).1)).mp h with hp | hn
    · exact Or.inl (Quotient.sound hp)
    · exact Or.inr (Quotient.sound hn))

def classesEquivMirrorClasses (w : List ℕ) : Classes w ≃ MirrorClasses w where
  toFun := classesToMirrorClasses w
  invFun := mirrorClassesToClasses w
  left_inv q := by
    refine Quot.inductionOn q ?_
    intro P
    rfl
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro c
    refine Quotient.inductionOn c ?_
    intro P
    rfl

theorem forgetOrientation_surjective (w : List ℕ) : Function.Surjective (forgetOrientation w) := by
  intro q
  refine Quot.inductionOn q ?_
  intro P
  exact ⟨Quotient.mk (orientedSetoid w) P,rfl⟩

theorem classes_finite_of_oriented (w : List ℕ) [Finite (OrientedClasses w)] : Finite (Classes w) :=
  Finite.of_surjective (forgetOrientation w) (forgetOrientation_surjective w)

theorem count_by_reflection (w : List ℕ) [Finite (OrientedClasses w)] :
    Nat.card (OrientedClasses w) + Nat.card {c : OrientedClasses w // reflectClass w c=c} =
      2*Nat.card (Classes w) := by
  have hh := involution_quotient_count (reflectClass w) (reflectClass_involutive w)
  have heq := Nat.card_congr (classesEquivMirrorClasses w)
  change Nat.card (OrientedClasses w) + Nat.card {c : OrientedClasses w // reflectClass w c=c} =
    2*Nat.card (MirrorClasses w) at hh
  rw [← heq] at hh
  exact hh

theorem markedCount_pos {n : ℕ} (hn : 0<n) : 0 < markedCount n := by
  unfold markedCount
  apply Nat.div_pos
  · nlinarith [sq_nonneg n]
  · decide

theorem target_of_oriented_and_reflection_counts
    (hm : ∀ n : ℕ, 0<n → Nat.card (OrientedClasses (boundary n))=markedCount n)
    (hr : ∀ n : ℕ, 0<n →
      Nat.card {c : OrientedClasses (boundary n) // reflectClass (boundary n) c=c}=reflectedCount n) :
    (∀ n : ℕ, 0<n → Finite (Classes (boundary n))) ∧
      series * ((1-PowerSeries.X)^4*(1+PowerSeries.X)^2*(1+PowerSeries.X+PowerSeries.X^2)) =
        (3*PowerSeries.X^5+2*PowerSeries.X^4+5*PowerSeries.X^3+6*PowerSeries.X^2+6*PowerSeries.X+2)*PowerSeries.X := by
  apply target_iff_count_formula.mpr
  intro n hn
  letI : Finite (OrientedClasses (boundary n)) :=
    (Nat.card_pos_iff.mp ((hm n hn).symm ▸ markedCount_pos hn)).2
  have hh := count_by_reflection (boundary n)
  rw [hm n hn,hr n hn] at hh
  have hp := predicted_double n
  omega

end OMA.A198014Work

-- ThreeOriented
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def firstOriented : OrientedClasses (boundary 1) := Quotient.mk _ ⟨patchOne,isPatchOne⟩
def secondOriented : OrientedClasses (boundary 1) := Quotient.mk _ ⟨patchTwo,isPatchTwo⟩

theorem firstOriented_chiral : firstOriented ≠ reflectClass (boundary 1) firstOriented := by
  intro hh
  exact patchOne_chiral (Quotient.exact hh)

theorem firstOriented_ne_second : firstOriented ≠ secondOriented := by
  intro hh
  exact firstClass_ne_secondClass (congrArg (forgetOrientation (boundary 1)) hh)

theorem reflectedFirst_ne_second : reflectClass (boundary 1) firstOriented ≠ secondOriented := by
  intro hh
  have hh' := congrArg (forgetOrientation (boundary 1)) hh
  rw [forgetOrientation_reflect] at hh'
  exact firstClass_ne_secondClass hh'

theorem secondOriented_fixed : reflectClass (boundary 1) secondOriented=secondOriented :=
  Quotient.sound patchTwo_symmetric.symm

theorem first_oriented_count_lower_bound [Finite (OrientedClasses (boundary 1))] :
    3 ≤ Nat.card (OrientedClasses (boundary 1)) := by
  let f : Fin 3 → OrientedClasses (boundary 1) :=
    ![firstOriented,reflectClass (boundary 1) firstOriented,secondOriented]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [f,firstOriented_chiral,Ne.symm firstOriented_chiral,
        firstOriented_ne_second,Ne.symm firstOriented_ne_second,
        reflectedFirst_ne_second,Ne.symm reflectedFirst_ne_second]
  simpa using Nat.card_le_card_of_injective f hf

theorem first_reflection_count_lower_bound [Finite (OrientedClasses (boundary 1))] :
    1 ≤ Nat.card {c : OrientedClasses (boundary 1) // reflectClass (boundary 1) c=c} := by
  letI : Nonempty {c : OrientedClasses (boundary 1) // reflectClass (boundary 1) c=c} :=
    ⟨⟨secondOriented,secondOriented_fixed⟩⟩
  exact Nat.card_pos

end OMA.A198014Work

-- BoundaryEdges
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def OnBoundary (M : MapData) (d : Fin M.size) : Prop :=
  ∃ e ∈ outside M, M.turn.SameCycle d e

theorem boundary_vertex_dart {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hv : M.turn.SameCycle e d) :
    d=e ∨ d=M.turn.symm e ∨ (degree M e=3 ∧ d=M.turn e) := by
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn M.turn e).exists_pow_eq
    (self_mem_orbit _ _) (mem_orbit.mpr hv)
  change i<degree M e at hi
  rcases h.2.2.2.2.2.2.2.2.1 e with h3 | ⟨h2,_⟩
  · rw [h3] at hi
    interval_cases i
    · exact Or.inl hie.symm
    · exact Or.inr (Or.inr ⟨h3,hie.symm⟩)
    · exact Or.inr (Or.inl ((degree_three_inverse h3).trans hie).symm)
  · rw [h2] at hi
    interval_cases i
    · exact Or.inl hie.symm
    · exact Or.inr (Or.inl ((turn_inverse_of_degree_two h2).trans hie).symm)

theorem flip_turn_inverse {M : MapData} (hf : ∀ d, M.flip (M.flip d)=d) (e : Fin M.size) :
    M.flip (M.turn.symm e)=(face M).symm e := by
  apply (face M).injective
  simp only [Equiv.apply_symm_apply,face,Equiv.Perm.mul_apply,hf]

theorem edge_between_boundary_vertices {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) {d : Fin M.size} (hd : OnBoundary M d) (he : OnBoundary M (M.flip d)) :
    d ∈ outside M ∨ M.flip d ∈ outside M := by
  obtain ⟨e,he,hve⟩ := hd
  rcases boundary_vertex_dart h hve.symm with rfl | hd | ⟨h3,rfl⟩
  · exact Or.inl he
  · right
    rw [hd,flip_turn_inverse (fun d => (h.1 d).1)]
    exact outside_symm_apply he
  · obtain ⟨f,hf,hvf⟩ := he
    exact False.elim (patch_spoke_ends_interior h hn he h3 f hf hvf)

theorem onBoundary_of_outside {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) : OnBoundary M d :=
  ⟨d,hd,Equiv.Perm.SameCycle.refl _ _⟩

theorem onBoundary_sameCycle {M : MapData} {d e : Fin M.size}
    (hd : OnBoundary M d) (he : M.turn.SameCycle d e) : OnBoundary M e := by
  obtain ⟨f,hf,hdf⟩ := hd
  exact ⟨f,hf,he.symm.trans hdf⟩

theorem inside_face_not_outside {M : MapData} {d : Fin M.size}
    (hd : orbit (face M) d ∈ inside M) : d ∉ outside M := by
  intro ho
  have he : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp ho).symm
  exact (Finset.ne_of_mem_erase hd) he

theorem boundary_face_edge_at_vertex {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : orbit (face M) d ∈ inside M) (hb : OnBoundary M d) :
    M.flip d ∈ outside M ∨ M.flip ((face M).symm d) ∈ outside M := by
  obtain ⟨e,he,hve⟩ := hb
  rcases boundary_vertex_dart h hve.symm with rfl | hd' | ⟨h3,rfl⟩
  · exact False.elim (inside_face_not_outside hd he)
  · left
    rw [hd',flip_turn_inverse (fun d => (h.1 d).1)]
    exact outside_symm_apply he
  · right
    have hh : (face M).symm (M.turn e)=M.flip e := by
      apply (face M).injective
      simp only [Equiv.apply_symm_apply,face,Equiv.Perm.mul_apply,(h.1 e).1]
    rw [hh,(h.1 e).1]
    exact he

end OMA.A198014Work

-- RimGeometry
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def RimEdge (M : MapData) (d : Fin M.size) : Prop := M.flip d ∈ outside M

instance (M : MapData) (d : Fin M.size) : Decidable (RimEdge M d) := inferInstanceAs (Decidable (_ ∈ outside M))

theorem rim_onBoundary {M : MapData} {w : List ℕ} (h : IsPatch w M) {d : Fin M.size}
    (hd : RimEdge M d) : OnBoundary M d := by
  refine ⟨face M (M.flip d),outside_apply hd,?_⟩
  have hh : face M (M.flip d)=M.turn d := by simp only [face,Equiv.Perm.mul_apply,(h.1 d).1]
  rw [hh]
  exact (Equiv.Perm.SameCycle.refl M.turn d).apply_right

theorem rim_no_single_gap {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d : Fin M.size} (hi : orbit (face M) d ∈ inside M)
    (hp : RimEdge M ((face M).symm d)) (hs : RimEdge M (face M d)) : RimEdge M d := by
  have hd : OnBoundary M d := by
    have hh := onBoundary_of_outside hp
    have hv := onBoundary_sameCycle hh (Equiv.Perm.SameCycle.refl M.turn (M.flip ((face M).symm d))).apply_right
    have heq : M.turn (M.flip ((face M).symm d))=d := (face M).apply_symm_apply d
    rwa [heq] at hv
  have hfd : OnBoundary M (M.flip d) := by
    have hv : M.turn.SameCycle (face M d) (M.flip d) :=
      (Equiv.Perm.SameCycle.refl M.turn (M.flip d)).apply_left
    exact onBoundary_sameCycle (rim_onBoundary h hs) hv
  rcases edge_between_boundary_vertices h hn hd hfd with ho | ho
  · exact False.elim (inside_face_not_outside hi ho)
  · exact ho

theorem rim_no_single_edge {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d : Fin M.size} (hd : RimEdge M d) :
    RimEdge M ((face M).symm d) ∨ RimEdge M (face M d) := by
  obtain ⟨h33,_,_⟩ := patch_boundary_pattern h hn
  have hf (a : Fin M.size) := (h.1 a).1
  have he : M.flip d ∈ outside M := hd
  have h2 : degree M (M.flip d)=2 ∨ degree M (face M (M.flip d))=2 := by
    have hA := h.2.2.2.2.2.2.2.2.1 (M.flip d)
    have hB := h.2.2.2.2.2.2.2.2.1 (face M (M.flip d))
    have hh := h33 (M.flip d) he
    omega
  rcases h2 with h2 | h2
  · right
    change M.flip (face M d) ∈ outside M
    have heq : face M d=M.turn (M.flip d) := rfl
    rw [heq,← turn_inverse_of_degree_two h2,flip_turn_inverse hf]
    exact outside_symm_apply he
  · left
    have hh := inner_face_step_at_degree_two hf h2
    have heq : (face M).symm d=M.flip (face M (M.flip d)) := by
      apply (face M).injective
      rw [(face M).apply_symm_apply]
      simpa only [Equiv.symm_apply_apply,hf] using hh.symm
    change M.flip ((face M).symm d) ∈ outside M
    rw [heq,hf]
    exact outside_apply he

theorem consecutive_rim_edges {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : RimEdge M d) (he : RimEdge M (face M d)) :
    degree M (M.flip d)=2 ∧ face M (M.flip (face M d))=M.flip d := by
  have hh : face M (M.flip (face M d))=M.turn (M.turn (M.flip d)) := by
    simp only [face,Equiv.Perm.mul_apply,fun a => (h.1 a).1]
  have hv : M.flip d=face M (M.flip (face M d)) := by
    apply outside_vertex_unique h hd (outside_apply he)
    rw [hh]
    exact ((Equiv.Perm.SameCycle.refl M.turn (M.flip d)).apply_right).apply_right
  exact ⟨degree_two_of_turn_square h (hh.symm.trans hv.symm),hv.symm⟩

theorem rim_no_four {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    (d : Fin M.size) (h0 : RimEdge M d) (h1 : RimEdge M (face M d))
    (h2 : RimEdge M (face M (face M d))) : ¬ RimEdge M (face M (face M (face M d))) := by
  intro h3
  obtain ⟨a,ha⟩ := consecutive_rim_edges h h0 h1
  obtain ⟨b,hb⟩ := consecutive_rim_edges h h1 h2
  obtain ⟨c,hc⟩ := consecutive_rim_edges h h2 h3
  obtain ⟨_,h222,_⟩ := patch_boundary_pattern h hn
  have hh := h222 (M.flip (face M (face M d))) h2 c
  rw [hb,ha] at hh
  exact hh b a

end OMA.A198014Work

-- BinaryRim
namespace OMA.A198014Work
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def BinaryRimPattern {k : ℕ} [NeZero k] (b : Fin k → Bool) : Prop :=
  (∀ i, b i=true → b (i+1)=true ∨ b (i-1)=true) ∧
  (∀ i, b i=true → b (i+2)=true → b (i+1)=true) ∧
  (∀ i, ¬ (b i=true ∧ b (i+1)=true ∧ b (i+2)=true ∧ b (i+3)=true))

def BinaryRimArc {k : ℕ} [NeZero k] (b : Fin k → Bool) : Prop :=
  ∃ i, (∀ j, b j=true ↔ j=i ∨ j=i+1) ∨
    (∀ j, b j=true ↔ j=i ∨ j=i+1 ∨ j=i+2)

instance {k : ℕ} [NeZero k] (b : Fin k → Bool) : Decidable (BinaryRimPattern b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance {k : ℕ} [NeZero k] (b : Fin k → Bool) : Decidable (BinaryRimArc b) :=
  inferInstanceAs (Decidable (∃ i, _))

theorem binary_rim_five : ∀ b : Fin 5 → Bool,
    BinaryRimPattern b → (∃ i,b i=true) → BinaryRimArc b := by decide

theorem binary_rim_six : ∀ b : Fin 6 → Bool,
    BinaryRimPattern b → (∃ i,b i=true) → BinaryRimArc b := by decide

end OMA.A198014Work

-- RimArc
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem fin56_one_add_one {k : ℕ} [NeZero k] (hk : k=5 ∨ k=6) : (1:Fin k)+1=2 := by
  rcases hk with rfl | rfl <;> rfl

theorem fin56_two_add_one {k : ℕ} [NeZero k] (hk : k=5 ∨ k=6) : (2:Fin k)+1=3 := by
  rcases hk with rfl | rfl <;> rfl

theorem orbit_pow_mod {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s) (i : ℕ) :
    (r^(i%(orbit r d).card)) d=(r^i) d := by
  apply (orbit_isCycleOn r d).pow_apply_eq_pow_apply (self_mem_orbit _ _) |>.mpr
  simp only [Nat.ModEq,Nat.mod_mod]

theorem cycle_coordinate_step {s k : ℕ} [NeZero k] (r : Equiv.Perm (Fin s)) (d : Fin s)
    (hk : 1<k) (hc : (orbit r d).card=k) (i : Fin k) :
    (r^(i+1).val) d=r ((r^i.val) d) := by
  change (r^((i.val+(1%k))%k)) d=r ((r^i.val) d)
  have hm := orbit_pow_mod r d (i.val+1)
  rw [hc] at hm
  rw [Nat.mod_eq_of_lt hk,hm]
  simp only [pow_succ',Equiv.Perm.mul_apply]

theorem rim_arc_coordinates {M : MapData} {n k : ℕ} [NeZero k]
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size}
    (hi : orbit (face M) d ∈ inside M) (hr : RimEdge M d)
    (hc : (orbit (face M) d).card=k) (hk : k=5 ∨ k=6) :
    BinaryRimArc (fun i : Fin k => decide (RimEdge M ((face M^i.val) d))) := by
  let p (i : Fin k) := (face M^i.val) d
  let b (i : Fin k) := decide (RimEdge M (p i))
  have hs (i : Fin k) : p (i+1)=face M (p i) := cycle_coordinate_step _ _ (by omega) hc i
  have hs2 (i : Fin k) : p (i+2)=face M (face M (p i)) := by
    rw [show i+2=(i+1)+1 by rw [add_assoc,fin56_one_add_one hk],hs,hs]
  have hs3 (i : Fin k) : p (i+3)=face M (face M (face M (p i))) := by
    rw [show i+3=(i+2)+1 by rw [add_assoc,fin56_two_add_one hk],hs,hs2]
  have hp (i : Fin k) : p (i-1)=(face M).symm (p i) := by
    apply (face M).injective
    rw [(face M).apply_symm_apply,← hs,sub_add_cancel]
  have hinside (i : Fin k) : orbit (face M) (p i) ∈ inside M := by
    have heq : orbit (face M) (p i)=orbit (face M) d :=
      orbit_eq_iff.mpr ((Equiv.Perm.SameCycle.refl (face M) d).pow_right).symm
    rwa [heq]
  have hb : BinaryRimPattern b := by
    constructor
    · intro i hi'
      simp only [b,decide_eq_true_eq] at hi' ⊢
      rw [hs,hp]
      exact (rim_no_single_edge h hn hi').symm
    constructor
    · intro i hi' hi2
      simp only [b,decide_eq_true_eq] at hi' hi2 ⊢
      rw [hs2] at hi2
      apply rim_no_single_gap h hn (hinside (i+1))
      · rw [hs,(face M).symm_apply_apply]
        exact hi'
      · rw [hs]
        exact hi2
    · intro i
      simp only [b,decide_eq_true_eq,hs,hs2,hs3]
      rintro ⟨h0,h1,h2,h3⟩
      exact rim_no_four h hn (p i) h0 h1 h2 h3
  have hex : ∃ i,b i=true := ⟨0,by simpa only [b,p,Fin.val_zero,pow_zero,Equiv.Perm.one_apply,decide_eq_true_eq] using hr⟩
  rcases hk with rfl | rfl
  · exact binary_rim_five b hb hex
  · exact binary_rim_six b hb hex

theorem filter_orbit_image {s : ℕ} (r : Equiv.Perm (Fin s)) (d : Fin s)
    (P : Fin s → Prop) [DecidablePred P] :
    (orbit r d).filter P =
      (Finset.univ.filter (fun i : Fin (orbit r d).card => P ((r^i.val) d))).image
        (fun i => (r^i.val) d) := by
  ext e
  simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨he,hP⟩
    obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn r d).exists_pow_eq (self_mem_orbit _ _) he
    exact ⟨⟨i,hi⟩,hie ▸ hP,hie⟩
  · rintro ⟨i,hP,rfl⟩
    exact ⟨mem_orbit.mpr (Equiv.Perm.SameCycle.refl r d).pow_right,hP⟩

theorem inner_face_rim_arc {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size}
    (hi : orbit (face M) d ∈ inside M) (hr : RimEdge M d) :
    ∃ s : Fin M.size,
      ((orbit (face M) d).filter (RimEdge M)={s,face M s}) ∨
      ((orbit (face M) d).filter (RimEdge M)={s,face M s,face M (face M s)}) := by
  let k := (orbit (face M) d).card
  have hk : k=5 ∨ k=6 := h.2.2.2.2.2.2.2.2.2.1 _ hi
  have hkpos : k≠0 := by omega
  letI : NeZero k := ⟨hkpos⟩
  let p (i : Fin k) := (face M^i.val) d
  have hs (i : Fin k) : p (i+1)=face M (p i) := cycle_coordinate_step _ _ (by omega) rfl i
  have hs2 (i : Fin k) : p (i+2)=face M (face M (p i)) := by
    rw [show i+2=(i+1)+1 by rw [add_assoc,fin56_one_add_one hk],hs,hs]
  obtain ⟨i,ha | ha⟩ := rim_arc_coordinates h hn hi hr rfl hk
  · refine ⟨p i,Or.inl ?_⟩
    have he : (Finset.univ.filter (fun j : Fin k => RimEdge M (p j)))={i,i+1} := by
      ext j
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
        decide_eq_true_eq] using ha j
    rw [filter_orbit_image]
    change (Finset.univ.filter (fun j : Fin k => RimEdge M (p j))).image p= _
    rw [he,Finset.image_insert,Finset.image_singleton,hs]
  · refine ⟨p i,Or.inr ?_⟩
    have he : (Finset.univ.filter (fun j : Fin k => RimEdge M (p j)))={i,i+1,i+2} := by
      ext j
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton,
        decide_eq_true_eq] using ha j
    rw [filter_orbit_image]
    change (Finset.univ.filter (fun j : Fin k => RimEdge M (p j))).image p= _
    rw [he,Finset.image_insert,Finset.image_insert,Finset.image_singleton,hs,hs2]

end OMA.A198014Work

-- RimCard
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem fin56_arc_card {k : ℕ} [NeZero k] (hk : k=5 ∨ k=6) (b : Fin k → Bool)
    (hb : BinaryRimArc b) :
    (Finset.univ.filter (fun i => b i=true)).card=2 ∨
    (Finset.univ.filter (fun i => b i=true)).card=3 := by
  obtain ⟨i,ha | ha⟩ := hb
  · have he : (Finset.univ.filter (fun j => b j=true))={i,i+1} := by
      ext j
      simpa using ha j
    rw [he]
    left
    have hi : i≠i+1 := by
      intro hh
      have h1 : (0:Fin k)=1 := add_left_cancel (show i+0=i+1 by simpa using hh)
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h1 <;> norm_num at hv
    simp [hi]
  · have he : (Finset.univ.filter (fun j => b j=true))={i,i+1,i+2} := by
      ext j
      simpa using ha j
    rw [he]
    right
    have h01 : i≠i+1 := by
      intro hh
      have h1 : (0:Fin k)=1 := add_left_cancel (show i+0=i+1 by simpa using hh)
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h1 <;> norm_num at hv
    have h02 : i≠i+2 := by
      intro hh
      have h2 : (0:Fin k)=2 := add_left_cancel (show i+0=i+2 by simpa using hh)
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h2 <;> norm_num at hv
    have h12 : i+1≠i+2 := by
      intro hh
      have h2 : (1:Fin k)=2 := add_left_cancel hh
      rcases hk with rfl | rfl <;> have hv := congrArg Fin.val h2 <;> norm_num at hv
    simp [h01,h02,h12]

theorem inner_face_rim_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size}
    (hi : orbit (face M) d ∈ inside M) (hr : RimEdge M d) :
    ((orbit (face M) d).filter (RimEdge M)).card=2 ∨
    ((orbit (face M) d).filter (RimEdge M)).card=3 := by
  let k := (orbit (face M) d).card
  have hk : k=5 ∨ k=6 := h.2.2.2.2.2.2.2.2.2.1 _ hi
  letI : NeZero k := ⟨by omega⟩
  have hh := fin56_arc_card hk _ (rim_arc_coordinates h hn hi hr rfl hk)
  simp only [decide_eq_true_eq] at hh
  rw [filter_orbit_image,Finset.card_image_of_injective _ (orbit_pow_injective (face M) d)]
  exact hh

end OMA.A198014Work

-- BoundaryCorners
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def boundaryCorners (M : MapData) := (outside M).filter
  (fun d => degree M d=2 ∧ degree M (face M d)=2)

theorem ite_three_two_eq_two (P : Prop) [Decidable P] :
    (if P then (3:ℕ) else 2)=2 ↔ ¬P := by split_ifs <;> simp_all

theorem boundary_corners_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    (hn : 0<n) : (boundaryCorners M).card=3 := by
  obtain ⟨d,hd,hw⟩ := canonical_start_exists h
  have ho : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  have hc : (orbit (face M) d).card=6*n+7 := ho ▸ outside_card_boundary h
  unfold boundaryCorners
  rw [← ho,filter_orbit_image,Finset.card_image_of_injective _ (orbit_pow_injective (face M) d)]
  rw [hc]
  let a : Fin (6*n+7) := ⟨0,by omega⟩
  let b : Fin (6*n+7) := ⟨2*n+1,by omega⟩
  let c : Fin (6*n+7) := ⟨4*n+4,by omega⟩
  have he : (Finset.univ.filter (fun i : Fin (6*n+7) =>
      degree M ((face M^i.val) d)=2 ∧ degree M (face M ((face M^i.val) d))=2))={a,b,c} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    have hs : face M ((face M^i.val) d)=(face M^(i.val+1)) d := by
      rw [pow_succ',Equiv.Perm.mul_apply]
    rw [hs,degree_from_boundaryWord h hd hw,degree_from_boundaryWord h hd hw,
      Nat.mod_eq_of_lt i.isLt,ite_three_two_eq_two,ite_three_two_eq_two,boundary_breaks n i.val hn i.isLt]
    simp only [Fin.ext_iff,a,b,c]
  rw [he]
  have hab : a≠b := by intro he; have hv := congrArg Fin.val he; dsimp [a,b] at hv; omega
  have hac : a≠c := by intro he; have hv := congrArg Fin.val he; dsimp [a,c] at hv; omega
  have hbc : b≠c := by intro he; have hv := congrArg Fin.val he; dsimp [b,c] at hv; omega
  simp [hab,hac,hbc]

end OMA.A198014Work

-- RimCounting
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem inner_face_eq_of_mem {M : MapData} {F : Finset (Fin M.size)}
    (hF : F ∈ inside M) {d : Fin M.size} (hd : d ∈ F) : orbit (face M) d=F := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hF)
  exact orbit_eq_iff.mpr (mem_orbit.mp hd).symm

theorem inner_face_rim_card_cases {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {F : Finset (Fin M.size)} (hF : F ∈ inside M) :
    (F.filter (RimEdge M)).card=0 ∨ (F.filter (RimEdge M)).card=2 ∨
      (F.filter (RimEdge M)).card=3 := by
  by_cases he : (F.filter (RimEdge M)).Nonempty
  · obtain ⟨d,hd⟩ := he
    have ho := inner_face_eq_of_mem hF (Finset.mem_filter.mp hd).1
    right
    rw [← ho]
    exact inner_face_rim_card h hn (ho ▸ hF) (Finset.mem_filter.mp hd).2
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he))

theorem rim_union {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    (inside M).biUnion (fun F => F.filter (RimEdge M))=(outside M).image M.flip := by
  ext d
  simp only [Finset.mem_biUnion,Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨F,hF,hd,hr⟩
    exact ⟨M.flip d,hr,(h.1 d).1⟩
  · rintro ⟨e,he,rfl⟩
    exact ⟨orbit (face M) (M.flip e),opposite_exterior_face_inside h he,
      self_mem_orbit _ _,by change M.flip (M.flip e) ∈ outside M; rwa [(h.1 e).1]⟩

theorem sum_rim_card {M : MapData} {w : List ℕ} (h : IsPatch w M) :
    ∑ F ∈ inside M, (F.filter (RimEdge M)).card=(outside M).card := by
  have hd : (inside M : Set (Finset (Fin M.size))).PairwiseDisjoint
      (fun F => F.filter (RimEdge M)) := by
    intro F hF G hG hne
    exact Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
      (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
        (orbits_disjoint (face M) (Finset.mem_of_mem_erase hF) (Finset.mem_of_mem_erase hG) hne))
  have hh := Finset.card_biUnion hd
  rw [rim_union h,Finset.card_image_of_injective _ M.flip.injective] at hh
  exact hh.symm

theorem exists_corner_of_three_rim {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {F : Finset (Fin M.size)}
    (hF : F ∈ inside M) (h3 : (F.filter (RimEdge M)).card=3) :
    ∃ e ∈ boundaryCorners M, orbit (face M) (M.flip e)=F := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0<(F.filter (RimEdge M)).card by omega)
  have ho := inner_face_eq_of_mem hF (Finset.mem_filter.mp hd).1
  obtain ⟨s,ha | ha⟩ := inner_face_rim_arc h hn (ho ▸ hF) (Finset.mem_filter.mp hd).2
  · rw [ho] at ha
    rw [ha] at h3
    have hh := Finset.card_insert_le s ({face M s} : Finset (Fin M.size))
    simp only [Finset.card_singleton] at hh
    omega
  · rw [ho] at ha
    have h0 : s ∈ F.filter (RimEdge M) := by rw [ha]; simp
    have h1 : face M s ∈ F.filter (RimEdge M) := by rw [ha]; simp
    have h2 : face M (face M s) ∈ F.filter (RimEdge M) := by rw [ha]; simp
    obtain ⟨hA,heA⟩ := consecutive_rim_edges h (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    obtain ⟨hB,_⟩ := consecutive_rim_edges h (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    refine ⟨M.flip (face M s),Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).2,hB,?_⟩,?_⟩
    · rwa [heA]
    · rw [(h.1 (face M s)).1]
      exact inner_face_eq_of_mem hF (Finset.mem_filter.mp h1).1

def threeRimFaces (M : MapData) := (inside M).filter
  (fun F => (F.filter (RimEdge M)).card=3)

theorem three_rim_faces_le_three {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (threeRimFaces M).card≤3 := by
  classical
  have hex : ∀ F : {F // F ∈ threeRimFaces M},
      ∃ e ∈ boundaryCorners M, orbit (face M) (M.flip e)=F.val := by
    intro F
    exact exists_corner_of_three_rim h hn (Finset.mem_filter.mp F.property).1
      (Finset.mem_filter.mp F.property).2
  let f : {F // F ∈ threeRimFaces M} → {e // e ∈ boundaryCorners M} :=
    fun F => ⟨Classical.choose (hex F),(Classical.choose_spec (hex F)).1⟩
  have hf : Function.Injective f := by
    intro F G hh
    have he := congrArg Subtype.val hh
    have hF := (Classical.choose_spec (hex F)).2
    have hG := (Classical.choose_spec (hex G)).2
    apply Subtype.ext
    exact hF.symm.trans ((congrArg (fun e => orbit (face M) (M.flip e)) he).trans hG)
  have hh := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe,boundary_corners_card h hn] using hh

theorem hexagons_rim_lower_bound {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : 3*n≤hexagons M+1 := by
  have hb : ∑ F ∈ inside M, (F.filter (RimEdge M)).card ≤
      2*(inside M).card+(threeRimFaces M).card := by
    calc
      _ ≤ ∑ F ∈ inside M, (2 + if (F.filter (RimEdge M)).card=3 then 1 else 0) := by
        apply Finset.sum_le_sum
        intro F hF
        have hc := inner_face_rim_card_cases h hn hF
        split_ifs <;> omega
      _ = _ := by simp [Finset.sum_add_distrib,threeRimFaces,mul_comm]
  rw [sum_rim_card h,outside_card_boundary h,(inside_card_and_sum h).1] at hb
  have h3 := three_rim_faces_le_three h hn
  omega

end OMA.A198014Work

-- RimExact
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem outside_pow_ne {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) {j : ℕ} (hj : 0<j) (hjL : j<6*n+7) :
    (face M^j) d≠d := by
  intro hh
  have hdiv := (orbit_isCycleOn (face M) M.root).pow_apply_eq hd |>.mp hh
  change (outside M).card ∣ j at hdiv
  rw [outside_card_boundary h] at hdiv
  have hle := Nat.le_of_dvd hj hdiv
  omega

theorem corner_face_edges {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {e : Fin M.size} (he : e ∈ boundaryCorners M) :
    ((orbit (face M) (M.flip e)).filter (RimEdge M))=
      {M.flip (face M e),M.flip e,M.flip ((face M).symm e)} := by
  obtain ⟨heo,he2,he12⟩ := Finset.mem_filter.mp he
  have hf (d : Fin M.size) := (h.1 d).1
  have ha : face M (M.flip (face M e))=M.flip e := by
    simpa only [Equiv.symm_apply_apply] using inner_face_step_at_degree_two hf he12
  have hb : face M (M.flip e)=M.flip ((face M).symm e) := inner_face_step_at_degree_two hf he2
  have hsub : ({M.flip (face M e),M.flip e,M.flip ((face M).symm e)} : Finset (Fin M.size)) ⊆
      (orbit (face M) (M.flip e)).filter (RimEdge M) := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · apply Finset.mem_filter.mpr
      refine ⟨mem_orbit.mpr ?_,?_⟩
      · have hh := (Equiv.Perm.SameCycle.refl (face M) (M.flip (face M e))).apply_left
        rwa [ha] at hh
      · change M.flip (M.flip (face M e)) ∈ outside M
        rw [hf]
        exact outside_apply heo
    · exact Finset.mem_filter.mpr ⟨self_mem_orbit _ _,by change M.flip (M.flip e) ∈ outside M; rwa [hf]⟩
    · apply Finset.mem_filter.mpr
      refine ⟨mem_orbit.mpr ?_,?_⟩
      · rw [← hb]
        exact (Equiv.Perm.SameCycle.refl _ _).apply_right
      · change M.flip (M.flip ((face M).symm e)) ∈ outside M
        rw [hf]
        exact outside_symm_apply heo
  have h01 : M.flip (face M e)≠M.flip e := by
    intro hh
    exact outside_pow_ne h heo (by decide : 0<1) (by omega) (M.flip.injective hh)
  have h12 : M.flip e≠M.flip ((face M).symm e) := by
    intro hh
    have hhe := congrArg (face M) (M.flip.injective hh)
    rw [(face M).apply_symm_apply] at hhe
    exact outside_pow_ne h heo (by decide : 0<1) (by omega) hhe
  have h02 : M.flip (face M e)≠M.flip ((face M).symm e) := by
    intro hh
    have hhe := congrArg (face M) (M.flip.injective hh)
    rw [(face M).apply_symm_apply] at hhe
    exact outside_pow_ne h heo (by decide : 0<2) (by omega) hhe
  have hcard : ({M.flip (face M e),M.flip e,M.flip ((face M).symm e)} : Finset (Fin M.size)).card=3 := by
    simp [h01,h12,h02]
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  have hc := inner_face_rim_card h hn (opposite_exterior_face_inside h heo)
    (show RimEdge M (M.flip e) by change M.flip (M.flip e) ∈ outside M; rwa [hf])
  omega

theorem corner_face_unique {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {e g : Fin M.size}
    (he : e ∈ boundaryCorners M) (hg : g ∈ boundaryCorners M)
    (hF : orbit (face M) (M.flip e)=orbit (face M) (M.flip g)) : e=g := by
  have hge : M.flip g ∈ (orbit (face M) (M.flip e)).filter (RimEdge M) := by
    rw [hF]
    exact Finset.mem_filter.mpr ⟨self_mem_orbit _ _,by
      change M.flip (M.flip g) ∈ outside M
      rw [(h.1 g).1]
      exact (Finset.mem_filter.mp hg).1⟩
  rw [corner_face_edges h hn he] at hge
  simp only [Finset.mem_insert,Finset.mem_singleton,M.flip.injective.eq_iff] at hge
  obtain ⟨heo,he0,he1⟩ := Finset.mem_filter.mp he
  obtain ⟨hgo,hg0,hg1⟩ := Finset.mem_filter.mp hg
  obtain ⟨_,h222,_⟩ := patch_boundary_pattern h hn
  rcases hge with rfl | hh | hh
  · exact False.elim (h222 e heo he0 he1 hg1)
  · exact hh.symm
  · have hfe : face M g=e := by rw [hh,(face M).apply_symm_apply]
    have hh' := h222 g hgo hg0 hg1
    rw [hfe] at hh'
    exact False.elim (hh' he1)

theorem corner_face_three {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {e : Fin M.size} (he : e ∈ boundaryCorners M) :
    orbit (face M) (M.flip e) ∈ threeRimFaces M := by
  apply Finset.mem_filter.mpr
  refine ⟨opposite_exterior_face_inside h (Finset.mem_filter.mp he).1,?_⟩
  have ha := corner_face_edges h hn he
  have hc := inner_face_rim_card h hn (opposite_exterior_face_inside h (Finset.mem_filter.mp he).1)
    (show RimEdge M (M.flip e) by change M.flip (M.flip e) ∈ outside M; rw [(h.1 e).1]; exact (Finset.mem_filter.mp he).1)
  have h01 : face M e≠e := outside_pow_ne h (Finset.mem_filter.mp he).1 (by decide : 0<1) (by omega)
  have h12 : e≠(face M).symm e := by intro hh; apply h01; simpa using congrArg (face M) hh
  have h02 : face M e≠(face M).symm e := by
    intro hh
    apply outside_pow_ne h (Finset.mem_filter.mp he).1 (by decide : 0<2) (by omega)
    simpa only [pow_two,Equiv.Perm.mul_apply,Equiv.apply_symm_apply] using congrArg (face M) hh
  rw [ha]
  simp [M.flip.injective.eq_iff,h01,h12,h02]

theorem three_rim_faces_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (threeRimFaces M).card=3 := by
  let f : {e // e ∈ boundaryCorners M} → {F // F ∈ threeRimFaces M} :=
    fun e => ⟨orbit (face M) (M.flip e.val),corner_face_three h hn e.property⟩
  have hf : Function.Injective f := by
    intro e g hh
    apply Subtype.ext
    exact corner_face_unique h hn e.property g.property (congrArg Subtype.val hh)
  have hh := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe,boundary_corners_card h hn] at hh
  exact Nat.le_antisymm (three_rim_faces_le_three h hn) hh

def rimFaces (M : MapData) := (inside M).filter
  (fun F => 0<(F.filter (RimEdge M)).card)

theorem rim_faces_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (rimFaces M).card=3*n+2 := by
  have hs : ∑ F ∈ inside M, (F.filter (RimEdge M)).card =
      2*(rimFaces M).card+(threeRimFaces M).card := by
    calc
      _ = ∑ F ∈ inside M, ((if 0<(F.filter (RimEdge M)).card then 2 else 0) +
          if (F.filter (RimEdge M)).card=3 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro F hF
        have hc := inner_face_rim_card_cases h hn hF
        rcases hc with hc | hc | hc <;> simp [hc]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [← Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul]
        simp [rimFaces,threeRimFaces,mul_comm]
  rw [sum_rim_card h,outside_card_boundary h,three_rim_faces_card h hn] at hs
  omega

theorem rim_faces_hexagon_bound {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) : (rimFaces M).card≤hexagons M+3 := by
  rw [← (inside_card_and_sum h).1]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end OMA.A198014Work

-- OrientationFinite
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem finite_of_finite_involution_quotient {α : Type*} (f : α → α) (hf : Function.Involutive f)
    [Finite (Quotient (involutionSetoid f hf))] : Finite α := by
  classical
  let q := Quotient.mk (involutionSetoid f hf)
  have hall : (Set.univ : Set α).Finite := by
    apply Set.Finite.of_finite_fibers q (Set.toFinite _)
    intro c hc
    obtain ⟨a,ha,hac⟩ := hc
    subst c
    apply (Set.toFinite ({a,f a} : Set α)).subset
    intro b hb
    have hh : q b=q a := hb.2
    have hr := Quotient.exact hh
    rcases hr with hr | hr
    · exact Or.inl hr
    · exact Or.inr hr
  exact Set.finite_univ_iff.mp hall

theorem oriented_finite_iff (w : List ℕ) : Finite (OrientedClasses w) ↔ Finite (Classes w) := by
  constructor
  · intro h
    letI := h
    exact classes_finite_of_oriented w
  · intro h
    letI := h
    letI : Finite (Quotient (involutionSetoid (reflectClass w) (reflectClass_involutive w))) := Finite.of_equiv (Classes w) (classesEquivMirrorClasses w)
    exact finite_of_finite_involution_quotient (reflectClass w) (reflectClass_involutive w)

end OMA.A198014Work

-- ReflectionRigidity
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem reversing_automorphism_involutive {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ d, h (M.flip d)=M.flip (h d))
    (ht : ∀ d, h (M.turn d)=M.turn.symm (h d))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root) : Function.Involutive h := by
  have hff (d : Fin M.size) := (hM.1 d).1
  have h2f (d : Fin M.size) : (h.trans h) (M.flip d)=M.flip ((h.trans h) d) := by
    change h (h (M.flip d))=M.flip (h (h d))
    rw [hf,hf]
  have h2t (d : Fin M.size) : (h.trans h) (M.turn d)=M.turn ((h.trans h) d) := by
    change h (h (M.turn d))=M.turn (h (h d))
    rw [ht,commuting_inverse M.turn M.turn.symm h ht]
    rfl
  have h2r : (face M).SameCycle ((h.trans h) M.root) M.root := by
    have hh := face_cycle_reversing h hff hf ht hr
    rw [hf,hff] at hh
    exact hh.trans hr
  have heq := oriented_automorphism_trivial hM hn (h.trans h) h2f h2t h2r
  intro d
  exact congrArg (fun q : Equiv.Perm (Fin M.size) => q d) heq

theorem reversing_automorphism_unique {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h g : Equiv.Perm (Fin M.size))
    (hf : ∀ d, h (M.flip d)=M.flip (h d))
    (ht : ∀ d, h (M.turn d)=M.turn.symm (h d))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    (gf : ∀ d, g (M.flip d)=M.flip (g d))
    (gt : ∀ d, g (M.turn d)=M.turn.symm (g d))
    (gr : (face M).SameCycle (M.flip (g M.root)) M.root) : h=g := by
  have hff (d : Fin M.size) := (hM.1 d).1
  have h2f (d : Fin M.size) : (h.trans g) (M.flip d)=M.flip ((h.trans g) d) := by
    change g (h (M.flip d))=M.flip (g (h d))
    rw [hf,gf]
  have h2t (d : Fin M.size) : (h.trans g) (M.turn d)=M.turn ((h.trans g) d) := by
    change g (h (M.turn d))=M.turn (g (h d))
    rw [ht,commuting_inverse M.turn M.turn.symm g gt]
    rfl
  have h2r : (face M).SameCycle ((h.trans g) M.root) M.root := by
    have hh := face_cycle_reversing g hff gf gt hr
    rw [gf,hff] at hh
    exact hh.trans gr
  have heq := oriented_automorphism_trivial hM hn (h.trans g) h2f h2t h2r
  have hg := reversing_automorphism_involutive hM hn g gf gt gr
  apply Equiv.ext
  intro d
  apply g.injective
  exact (congrArg (fun q : Equiv.Perm (Fin M.size) => q d) heq).trans (hg d).symm

end OMA.A198014Work

-- MirrorCanonical
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem reverse_index_sum (n i : ℕ) (hi : i<6*n+7) :
    (i+(6*n+6-((4*n+4+i)%(6*n+7))))%(6*n+7)=2*n+2 := by
  have hm : (4*n+4+i)%(6*n+7)=
      if 4*n+4+i<6*n+7 then 4*n+4+i else 4*n+4+i-(6*n+7) := by
    split_ifs with hh
    · exact Nat.mod_eq_of_lt hh
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [hm]
  split_ifs with hh
  · have he : i+(6*n+6-(4*n+4+i))=2*n+2 := by omega
    rw [he,Nat.mod_eq_of_lt (by omega)]
  · have he : i+(6*n+6-(4*n+4+i-(6*n+7)))=(6*n+7)+(2*n+2) := by omega
    rw [he,Nat.add_mod]
    simp only [Nat.mod_self,zero_add,Nat.mod_eq_of_lt (show 2*n+2<6*n+7 by omega)]

theorem mirror_canonical_start {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    M.turn.symm ((face M^(2*n+2)) d) ∈ outside (mirror M) ∧
      boundaryWord (mirror M) (M.turn.symm ((face M^(2*n+2)) d))=boundary n := by
  have hf (x : Fin M.size) := (h.1 x).1
  have ho : orbit (face M) d=outside M := orbit_eq_iff.mpr (mem_orbit.mp hd).symm
  have hc : (orbit (face M) d).card=6*n+7 := ho ▸ outside_card_boundary h
  constructor
  · rw [mirror_outside_mem hf,M.turn.apply_symm_apply]
    exact mem_orbit.mpr (mem_orbit.mp hd).pow_right
  · apply boundaryWord_of_coordinates (mirror_isPatch h)
    intro i hi
    let j := 6*n+6-((4*n+4+i)%(6*n+7))
    have hj : j<6*n+7 := by dsimp [j]; omega
    have hp : ((face M).symm^i) ((face M^(2*n+2)) d)=(face M^j) d := by
      apply (face M^i).injective
      have hcancel : (face M^i) (((face M).symm^i) ((face M^(2*n+2)) d))=(face M^(2*n+2)) d := by
        change ((face M^i)*((face M)⁻¹^i)) ((face M^(2*n+2)) d)=(face M^(2*n+2)) d
        rw [inv_pow,mul_inv_cancel]
        rfl
      rw [hcancel,← Equiv.Perm.mul_apply,← pow_add]
      apply (orbit_isCycleOn (face M) d).pow_apply_eq_pow_apply (self_mem_orbit _ _) |>.mpr
      change (2*n+2)%(orbit (face M) d).card=(i+j)%(orbit (face M) d).card
      rw [hc,Nat.mod_eq_of_lt (show 2*n+2<6*n+7 by omega)]
      exact (reverse_index_sum n i hi).symm
    rw [mirror_degree]
    have hv := degree_sameCycle (M := M)
      (Equiv.Perm.SameCycle.refl M.turn (((face (mirror M))^i) (M.turn.symm ((face M^(2*n+2)) d)))).apply_right
    rw [hv,commuting_nat_pow (face (mirror M)) (face M).symm M.turn (mirror_face_commute hf),
      M.turn.apply_symm_apply,hp,degree_from_boundaryWord h hd hw,Nat.mod_eq_of_lt hj]
    simp only [j,boundary_reflection n i hi]

theorem reversing_canonical_image {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    M.turn (h d)=(face M^(2*n+2)) d := by
  have hm := mirror_canonical_start hM hd hw
  have he := canonical_start_preserved hM (mirror_isPatch hM) hn h hf ht
    ((negative_face_iff (fun x => (hM.1 x).1) _).mp hr) hd hm.1 hw hm.2
  rw [he,M.turn.apply_symm_apply]

theorem reversing_boundary_step {M : MapData} (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, M.flip (M.flip x)=x)
    (hflip : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x)) (d : Fin M.size) :
    M.turn (h (face M d))=(face M).symm (M.turn (h d)) := by
  apply (face M).injective
  rw [(face M).apply_symm_apply]
  change M.turn (M.flip (M.turn (h (M.turn (M.flip d)))))=M.turn (h d)
  rw [ht,M.turn.apply_symm_apply,hflip,hf]

theorem reversing_fixed_boundary_vertex {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    M.turn (h ((face M^(n+1)) d))=(face M^(n+1)) d := by
  have hp := commuting_nat_pow (face M) (face M).symm (fun x => M.turn (h x))
    (reversing_boundary_step h (fun x => (hM.1 x).1) hf ht) (n+1) d
  rw [hp,reversing_canonical_image hM hn h hf ht hr hd hw]
  have he : face M^(2*n+2)=face M^(n+1)*face M^(n+1) := by
    rw [← pow_add]
    congr 1 <;> omega
  rw [he,Equiv.Perm.mul_apply]
  change (((face M)⁻¹^(n+1))*(face M^(n+1))) ((face M^(n+1)) d)=(face M^(n+1)) d
  rw [inv_pow,inv_mul_cancel]
  rfl

end OMA.A198014Work

-- ReflectionBoundary
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem reflection_index_unique (n i : ℕ) (hi : i<6*n+7)
    (hh : (i+i)%(6*n+7)=2*n+2) : i=n+1 := by
  by_cases hs : i+i<6*n+7
  · rw [Nat.mod_eq_of_lt hs] at hh
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hh
    omega

theorem reversing_fixed_boundary_vertex_unique {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d e : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n)
    (he : e ∈ outside M) (hefix : M.turn (h e)=e) : e=(face M^(n+1)) d := by
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn (face M) M.root).exists_pow_eq hd he
  change i<(outside M).card at hi
  rw [outside_card_boundary hM] at hi
  have hp := commuting_nat_pow (face M) (face M).symm (fun x => M.turn (h x))
    (reversing_boundary_step h (fun x => (hM.1 x).1) hf ht) i d
  rw [hie,hefix,reversing_canonical_image hM hn h hf ht hr hd hw] at hp
  have hpow : (face M^(i+i)) d=(face M^(2*n+2)) d := by
    calc
      _ = (face M^i) e := by rw [pow_add,Equiv.Perm.mul_apply,hie]
      _ = (face M^i) (((face M).symm^i) ((face M^(2*n+2)) d)) := congrArg (face M^i) hp
      _ = _ := by
        change ((face M^i)*((face M)⁻¹^i)) ((face M^(2*n+2)) d)=(face M^(2*n+2)) d
        rw [inv_pow,mul_inv_cancel]
        rfl
  have hm := (orbit_isCycleOn (face M) M.root).pow_apply_eq_pow_apply hd |>.mp hpow
  change (i+i)%(outside M).card=(2*n+2)%(outside M).card at hm
  rw [outside_card_boundary hM,Nat.mod_eq_of_lt (show 2*n+2<6*n+7 by omega)] at hm
  rw [reflection_index_unique n i hi hm] at hie
  exact hie.symm

theorem axis_vertex_degree {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    degree M ((face M^(n+1)) d)=if n%2=1 then 3 else 2 := by
  rw [degree_from_boundaryWord hM hd hw,Nat.mod_eq_of_lt (show n+1<6*n+7 by omega)]
  have hh : boundaryThree n (n+1) ↔ n%2=1 := by unfold boundaryThree; omega
  simp only [hh]

theorem reversing_fixed_boundary_edge {M : MapData} {n : ℕ}
    (hM : IsPatch (boundary n) M) (hn : 0<n) (h : Equiv.Perm (Fin M.size))
    (hf : ∀ x, h (M.flip x)=M.flip (h x))
    (ht : ∀ x, h (M.turn x)=M.turn.symm (h x))
    (hr : (face M).SameCycle (M.flip (h M.root)) M.root)
    {d : Fin M.size} (hd : d ∈ outside M) (hw : boundaryWord M d=boundary n) :
    h ((face M^(4*n+4)) d)=M.flip ((face M^(4*n+4)) d) := by
  apply M.turn.injective
  change M.turn (h ((face M^(4*n+4)) d))=face M ((face M^(4*n+4)) d)
  have hp := commuting_nat_pow (face M) (face M).symm (fun x => M.turn (h x))
    (reversing_boundary_step h (fun x => (hM.1 x).1) hf ht) (4*n+4) d
  rw [hp,reversing_canonical_image hM hn h hf ht hr hd hw]
  apply (face M^(4*n+4)).injective
  have hcancel : (face M^(4*n+4)) (((face M).symm^(4*n+4)) ((face M^(2*n+2)) d))=
      (face M^(2*n+2)) d := by
    change ((face M^(4*n+4))*((face M)⁻¹^(4*n+4))) ((face M^(2*n+2)) d)=(face M^(2*n+2)) d
    rw [inv_pow,mul_inv_cancel]
    rfl
  rw [hcancel]
  have heq : (face M^(4*n+4)) (face M ((face M^(4*n+4)) d))=(face M^(8*n+9)) d := by
    change ((face M^(4*n+4))*((face M)*(face M^(4*n+4)))) d=(face M^(8*n+9)) d
    rw [← pow_succ',← pow_add,show (4*n+4)+(4*n+4+1)=8*n+9 by omega]
  rw [heq]
  apply (orbit_isCycleOn (face M) M.root).pow_apply_eq_pow_apply hd |>.mpr
  change (2*n+2)%(outside M).card=(8*n+9)%(outside M).card
  rw [outside_card_boundary hM]
  have he : 8*n+9=(6*n+7)+(2*n+2) := by omega
  rw [he,Nat.add_mod]
  simp

end OMA.A198014Work

-- DeleteDart
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def deleteCyclePoint {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x : α) : Equiv.Perm α :=
  Equiv.swap x (p x)*p

theorem deleteCyclePoint_fixed {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x : α) :
    deleteCyclePoint p x x=x := by simp [deleteCyclePoint]

theorem deleteCyclePoint_apply {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α)
    (hy : y≠x) : deleteCyclePoint p x y=if p y=x then p x else p y := by
  by_cases hpy : p y=x
  · simp [deleteCyclePoint,hpy]
  · simp only [deleteCyclePoint,Equiv.Perm.mul_apply,if_neg hpy]
    exact Equiv.swap_apply_of_ne_of_ne hpy (p.injective.ne hy)

def collapseCyclePoint {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α) : α :=
  if y=x then p x else y

theorem collapsed_step_sameCycle {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
    (deleteCyclePoint p x).SameCycle (collapseCyclePoint p x y) (collapseCyclePoint p x (p y)) := by
  by_cases hy : y=x
  · subst y
    by_cases hp : p x=x <;> simp [collapseCyclePoint,hp,Equiv.Perm.SameCycle.refl]
  · have hh := (Equiv.Perm.SameCycle.refl (deleteCyclePoint p x) y).apply_right
    rw [deleteCyclePoint_apply p x y hy] at hh
    simpa only [collapseCyclePoint,if_neg hy] using hh

theorem delete_step_sameCycle {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x y : α) :
    p.SameCycle y (deleteCyclePoint p x y) := by
  by_cases hy : y=x
  · subst y
    rw [deleteCyclePoint_fixed]
  · rw [deleteCyclePoint_apply p x y hy]
    split_ifs with hh
    · have hc := ((Equiv.Perm.SameCycle.refl p y).apply_right).apply_right
      rwa [hh] at hc
    · exact (Equiv.Perm.SameCycle.refl p y).apply_right

theorem deleteCyclePoint_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s)
    {y z : Fin s} (hy : y≠x) (hz : z≠x) :
    (deleteCyclePoint p x).SameCycle y z ↔ p.SameCycle y z := by
  constructor
  · intro hh
    obtain ⟨j,hj,hje⟩ := (orbit_isCycleOn (deleteCyclePoint p x) y).exists_pow_eq
      (self_mem_orbit _ _) (mem_orbit.mpr hh)
    have hpow : ∀ k : ℕ, p.SameCycle y ((deleteCyclePoint p x^k) y) := by
      intro k
      induction k with
      | zero => exact Equiv.Perm.SameCycle.refl _ _
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact ih.trans (delete_step_sameCycle p x _)
    simpa only [hje] using hpow j
  · intro hh
    obtain ⟨j,hj,hje⟩ := (orbit_isCycleOn p y).exists_pow_eq
      (self_mem_orbit _ _) (mem_orbit.mpr hh)
    have hpow : ∀ k : ℕ, (deleteCyclePoint p x).SameCycle y
        (collapseCyclePoint p x ((p^k) y)) := by
      intro k
      induction k with
      | zero => simpa [collapseCyclePoint,hy] using Equiv.Perm.SameCycle.refl (deleteCyclePoint p x) y
      | succ k ih =>
        rw [pow_succ',Equiv.Perm.mul_apply]
        exact ih.trans (collapsed_step_sameCycle p x _)
    simpa only [hje,collapseCyclePoint,if_neg hz] using hpow j

def deleteCyclePointRestrict {α : Type*} [DecidableEq α] (p : Equiv.Perm α) (x : α) :
    Equiv.Perm {y : α // y≠x} :=
  (deleteCyclePoint p x).subtypePerm (by
    intro y
    have hh : deleteCyclePoint p x y=x ↔ y=x := by
      simpa only [deleteCyclePoint_fixed] using
        (show deleteCyclePoint p x y=deleteCyclePoint p x x ↔ y=x from
          (deleteCyclePoint p x).injective.eq_iff)
    exact not_congr hh)

theorem deleteCyclePointRestrict_sameCycle {s : ℕ} (p : Equiv.Perm (Fin s)) (x : Fin s)
    (y z : {y : Fin s // y≠x}) :
    (deleteCyclePointRestrict p x).SameCycle y z ↔ p.SameCycle y.val z.val := by
  rw [deleteCyclePointRestrict,Equiv.Perm.sameCycle_subtypePerm]
  exact deleteCyclePoint_sameCycle p x y.property z.property

end OMA.A198014Work

-- DeleteDarts
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def deleteCyclePoints {α : Type*} [DecidableEq α] : List α → Equiv.Perm α → Equiv.Perm α
  | [],p => p
  | x::xs,p => deleteCyclePoints xs (deleteCyclePoint p x)

theorem deleteCyclePoint_preserves_fixed {α : Type*} [DecidableEq α]
    (p : Equiv.Perm α) (x y : α) (hy : p y=y) : deleteCyclePoint p x y=y := by
  by_cases hh : y=x
  · subst y
    exact deleteCyclePoint_fixed p x
  · rw [deleteCyclePoint_apply p x y hh,hy,if_neg hh]

theorem deleteCyclePoints_preserves_fixed {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) (y : α) (hy : p y=y) : deleteCyclePoints xs p y=y := by
  induction xs generalizing p with
  | nil => exact hy
  | cons x xs ih => exact ih _ (deleteCyclePoint_preserves_fixed p x y hy)

theorem deleteCyclePoints_fixed {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) {y : α} (hy : y ∈ xs) : deleteCyclePoints xs p y=y := by
  induction xs generalizing p with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact deleteCyclePoints_preserves_fixed xs _ _ (deleteCyclePoint_fixed p y)
    · exact ih _ hy

theorem deleteCyclePoints_mem_iff {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) (y : α) : deleteCyclePoints xs p y ∈ xs ↔ y ∈ xs := by
  constructor
  · intro hh
    have heq : deleteCyclePoints xs p y=y := (deleteCyclePoints xs p).injective
      (deleteCyclePoints_fixed xs p hh)
    rwa [heq] at hh
  · intro hh
    rwa [deleteCyclePoints_fixed xs p hh]

theorem deleteCyclePoints_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s))
    {y z : Fin s} (hy : y ∉ xs) (hz : z ∉ xs) :
    (deleteCyclePoints xs p).SameCycle y z ↔ p.SameCycle y z := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hyx : y≠x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
    have hzx : z≠x := fun hh => hz (List.mem_cons.mpr (Or.inl hh))
    have hys : y∉xs := fun hh => hy (List.mem_cons.mpr (Or.inr hh))
    have hzs : z∉xs := fun hh => hz (List.mem_cons.mpr (Or.inr hh))
    exact (ih _ hys hzs).trans (deleteCyclePoint_sameCycle p x hyx hzx)

def deleteCyclePointsRestrict {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) : Equiv.Perm {y : α // y∉xs} :=
  (deleteCyclePoints xs p).subtypePerm (fun y => not_congr (deleteCyclePoints_mem_iff xs p y))

theorem deleteCyclePointsRestrict_sameCycle {s : ℕ} (xs : List (Fin s)) (p : Equiv.Perm (Fin s))
    (y z : {y : Fin s // y∉xs}) :
    (deleteCyclePointsRestrict xs p).SameCycle y z ↔ p.SameCycle y.val z.val := by
  rw [deleteCyclePointsRestrict,Equiv.Perm.sameCycle_subtypePerm]
  exact deleteCyclePoints_sameCycle xs p y.property z.property

theorem deleteCyclePoints_apply_of_retained {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) {y : α} (hy : y∉xs) (hpy : p y∉xs) :
    deleteCyclePoints xs p y=p y := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    have hyx : y≠x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
    have hpx : p y≠x := fun hh => hpy (List.mem_cons.mpr (Or.inl hh))
    have heq : deleteCyclePoint p x y=p y := by rw [deleteCyclePoint_apply p x y hyx,if_neg hpx]
    change deleteCyclePoints xs (deleteCyclePoint p x) y=p y
    rw [ih (deleteCyclePoint p x) (fun hh => hy (List.mem_cons.mpr (Or.inr hh)))
      (by rw [heq]; exact fun hh => hpy (List.mem_cons.mpr (Or.inr hh))),heq]

theorem deleteCyclePoints_skip_one {α : Type*} [DecidableEq α]
    (xs : List α) (p : Equiv.Perm α) {y : α} (hy : y∉xs) (hpy : p y∈xs) (hppy : p (p y)∉xs) :
    deleteCyclePoints xs p y=p (p y) := by
  induction xs generalizing p with
  | nil => simp at hpy
  | cons x xs ih =>
    have hyx : y≠x := fun hh => hy (List.mem_cons.mpr (Or.inl hh))
    have hppx : p (p y)≠x := fun hh => hppy (List.mem_cons.mpr (Or.inl hh))
    have hys : y∉xs := fun hh => hy (List.mem_cons.mpr (Or.inr hh))
    have hpps : p (p y)∉xs := fun hh => hppy (List.mem_cons.mpr (Or.inr hh))
    by_cases hpx : p y=x
    · have heq : deleteCyclePoint p x y=p (p y) := by
        rw [deleteCyclePoint_apply p x y hyx,if_pos hpx,hpx]
      exact (deleteCyclePoints_apply_of_retained xs (deleteCyclePoint p x) hys
        (heq ▸ hpps)).trans heq
    · have heq : deleteCyclePoint p x y=p y := by rw [deleteCyclePoint_apply p x y hyx,if_neg hpx]
      have heq2 : deleteCyclePoint p x (deleteCyclePoint p x y)=p (p y) := by
        rw [heq,deleteCyclePoint_apply p x (p y) hpx,if_neg hppx]
      have hps : deleteCyclePoint p x y∈xs := by
        rw [heq]
        exact (List.mem_cons.mp hpy).resolve_left hpx
      exact (ih (deleteCyclePoint p x) hys hps (heq2 ▸ hpps)).trans heq2

end OMA.A198014Work

-- TrimMap
namespace OMA.A198014Work
open OMA.S_oeis_a198014

abbrev RetainedDarts (M : MapData) (xs : List (Fin M.size)) := {d : Fin M.size // d∉xs}

noncomputable def retainedEquiv (M : MapData) (xs : List (Fin M.size)) :
    RetainedDarts M xs ≃ Fin (Fintype.card (RetainedDarts M xs)) := Fintype.equivFin _

noncomputable abbrev trimMap (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) : MapData where
  size := Fintype.card (RetainedDarts M xs)
  flip := (retainedEquiv M xs).symm.trans
    ((M.flip.subtypePerm (fun d => not_congr (hf d))).trans (retainedEquiv M xs))
  turn := (retainedEquiv M xs).symm.trans
    ((deleteCyclePointsRestrict xs M.turn).trans (retainedEquiv M xs))
  root := retainedEquiv M xs r

noncomputable def trimDart (M : MapData) (xs : List (Fin M.size))
    (d : Fin (Fintype.card (RetainedDarts M xs))) : Fin M.size :=
  ((retainedEquiv M xs).symm d).val

theorem trimDart_injective (M : MapData) (xs : List (Fin M.size)) : Function.Injective (trimDart M xs) := by
  intro d e hde
  exact (retainedEquiv M xs).symm.injective (Subtype.ext hde)

theorem trimDart_retained (M : MapData) (xs : List (Fin M.size))
    (d : Fin (Fintype.card (RetainedDarts M xs))) : trimDart M xs d ∉ xs :=
  ((retainedEquiv M xs).symm d).property

theorem trimDart_flip (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    trimDart M xs ((trimMap M xs hf r).flip d)=M.flip (trimDart M xs d) := by
  simp only [trimDart,trimMap,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.Perm.subtypePerm_apply]

theorem conjugated_sameCycle {α β : Type*} [Finite α] [Finite β]
    (e : α ≃ β) (p : Equiv.Perm α) (a b : β) :
    Equiv.Perm.SameCycle (e.symm.trans (p.trans e)) a b ↔ p.SameCycle (e.symm a) (e.symm b) := by
  constructor
  · apply commuting_sameCycle _ _ e.symm
    intro d
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  · intro hh
    have hs := commuting_sameCycle p (e.symm.trans (p.trans e)) e
      (fun d => by simp only [Equiv.trans_apply,Equiv.symm_apply_apply]) hh
    simpa only [Equiv.apply_symm_apply] using hs

theorem trimDart_turn_cycle (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d e : Fin (trimMap M xs hf r).size) :
    (trimMap M xs hf r).turn.SameCycle d e ↔ M.turn.SameCycle (trimDart M xs d) (trimDart M xs e) := by
  rw [conjugated_sameCycle,deleteCyclePointsRestrict_sameCycle]
  rfl

theorem trimMap_flip {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (xs : List (Fin M.size)) (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    ∀ d, (trimMap M xs hf r).flip ((trimMap M xs hf r).flip d)=d ∧ (trimMap M xs hf r).flip d≠d := by
  intro d
  constructor
  · apply trimDart_injective M xs
    rw [trimDart_flip,trimDart_flip,(hM.1 (trimDart M xs d)).1]
  · intro hh
    have he := congrArg (trimDart M xs) hh
    rw [trimDart_flip] at he
    exact (hM.1 _).2 he

theorem trimMap_no_loops {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (xs : List (Fin M.size)) (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    ∀ d, ¬(trimMap M xs hf r).turn.SameCycle d ((trimMap M xs hf r).flip d) := by
  intro d hh
  rw [trimDart_turn_cycle,trimDart_flip] at hh
  exact hM.2.1 _ hh

theorem trimMap_simple {M : MapData} {w : List ℕ} (hM : IsPatch w M)
    (xs : List (Fin M.size)) (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    ∀ d e, (trimMap M xs hf r).turn.SameCycle d e →
      (trimMap M xs hf r).turn.SameCycle ((trimMap M xs hf r).flip d) ((trimMap M xs hf r).flip e) → d=e := by
  intro d e hv he
  rw [trimDart_turn_cycle] at hv
  rw [trimDart_turn_cycle,trimDart_flip,trimDart_flip] at he
  exact trimDart_injective M xs (hM.2.2.1 _ _ hv he)

theorem trimMap_degree_le (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) : degree (trimMap M xs hf r) d≤degree M (trimDart M xs d) := by
  unfold degree
  apply Finset.card_le_card_of_injOn (trimDart M xs)
  · intro e he
    change e ∈ orbit (trimMap M xs hf r).turn d at he
    change trimDart M xs e ∈ orbit M.turn (trimDart M xs d)
    rw [mem_orbit] at he ⊢
    exact (trimDart_turn_cycle M xs hf r d e).mp he
  · exact (trimDart_injective M xs).injOn

theorem trimMap_adjacent (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d e : Fin (trimMap M xs hf r).size) :
    adjacent (trimMap M xs hf r) d e ↔ adjacent M (trimDart M xs d) (trimDart M xs e) := by
  unfold adjacent
  rw [trimDart_turn_cycle]
  have hh : (trimMap M xs hf r).flip d=e ↔ M.flip (trimDart M xs d)=trimDart M xs e := by
    rw [← trimDart_flip M xs hf r d]
    exact (trimDart_injective M xs).eq_iff.symm
  rw [hh]

theorem trimMap_avoiding (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (v d e : Fin (trimMap M xs hf r).size) :
    avoiding (trimMap M xs hf r) v d e ↔ avoiding M (trimDart M xs v) (trimDart M xs d) (trimDart M xs e) := by
  unfold avoiding
  rw [trimDart_turn_cycle,trimDart_turn_cycle,trimMap_adjacent]

theorem trimMap_orbit_image (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    (orbit (trimMap M xs hf r).turn d).image (trimDart M xs)=
      (orbit M.turn (trimDart M xs d)).filter (fun e => e∉xs) := by
  ext e
  rw [Finset.mem_image,Finset.mem_filter,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨(trimDart_turn_cycle M xs hf r d a).mp (mem_orbit.mp ha),trimDart_retained M xs a⟩
  · rintro ⟨he,hkeep⟩
    let a := retainedEquiv M xs ⟨e,hkeep⟩
    have ha : trimDart M xs a=e := by simp only [trimDart,a,Equiv.symm_apply_apply]
    refine ⟨a,mem_orbit.mpr ((trimDart_turn_cycle M xs hf r d a).mpr ?_),ha⟩
    rwa [ha]

theorem trimMap_degree (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    degree (trimMap M xs hf r) d=
      ((orbit M.turn (trimDart M xs d)).filter (fun e => e∉xs)).card := by
  rw [← trimMap_orbit_image M xs hf r d,Finset.card_image_of_injective _ (trimDart_injective M xs)]
  rfl

theorem trimMap_size (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs) :
    (trimMap M xs hf r).size=M.size-xs.toFinset.card := by
  change Fintype.card {d : Fin M.size // d∉xs}=M.size-xs.toFinset.card
  rw [Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_subtype]
  congr 1
  congr 1
  ext d
  simp

end OMA.A198014Work

-- CornerDeletion
namespace OMA.A198014Work
open OMA.S_oeis_a198014

def cornerBoundaryEdges (M : MapData) (d : Fin M.size) : Finset (Fin M.size) := {d,face M d,face M (face M d)}
noncomputable def cornerDeleted (M : MapData) (d : Fin M.size) : List (Fin M.size) :=
  ((cornerBoundaryEdges M d) ∪ (cornerBoundaryEdges M d).image M.flip).toList

theorem outside_flip_not_outside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d : Fin M.size} (hd : d ∈ outside M) : M.flip d ∉ outside M := by
  intro he
  exact edge_faces_distinct h d ((mem_orbit.mp hd).symm.trans (mem_orbit.mp he))

theorem corner_edges_outside {M : MapData} {d : Fin M.size} (hd : d ∈ outside M) :
    cornerBoundaryEdges M d ⊆ outside M := by
  intro e he
  simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact hd
  · exact outside_apply hd
  · exact outside_apply (outside_apply hd)

theorem corner_deleted_flip {M : MapData} (hf : ∀ e, M.flip (M.flip e)=e) (d e : Fin M.size) :
    M.flip e ∈ cornerDeleted M d ↔ e ∈ cornerDeleted M d := by
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (he | ⟨a,ha,he⟩)
    · exact Or.inr ⟨M.flip e,he,hf e⟩
    · exact Or.inl (M.flip.injective he ▸ ha)
  · rintro (he | ⟨a,ha,rfl⟩)
    · exact Or.inr ⟨e,he,rfl⟩
    · exact Or.inl (by rwa [hf])

theorem corner_edges_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (cornerBoundaryEdges M d).card=3 := by
  have h01 : d≠face M d := (outside_pow_ne h hd (by decide : 0<1) (by omega)).symm
  have h02 : d≠face M (face M d) := (outside_pow_ne h hd (by decide : 0<2) (by omega)).symm
  have h12 : face M d≠face M (face M d) := fun hh => h01 ((face M).injective hh)
  simp [cornerBoundaryEdges,h01,h02,h12]

theorem corner_deleted_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (cornerDeleted M d).toFinset.card=6 := by
  have hdis : Disjoint (cornerBoundaryEdges M d) ((cornerBoundaryEdges M d).image M.flip) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hf
    exact outside_flip_not_outside h (corner_edges_outside hd ha) (corner_edges_outside hd he)
  simp only [cornerDeleted,Finset.toList_toFinset,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ M.flip.injective,corner_edges_card h hd]

theorem corner_deleted_root_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (face M^3) d ∉ cornerDeleted M d := by
  intro hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at hh
  rcases hh with hh | hh
  · simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · exact outside_pow_ne h hd (by decide : 0<3) (by omega) hh
    · have hhe : (face M^2) d=d := by
        apply (face M).injective
        exact hh
      exact outside_pow_ne h hd (by decide : 0<2) (by omega) hhe
    · have hhe : face M d=d := by
        apply (face M^2).injective
        exact hh
      exact outside_pow_ne h hd (by decide : 0<1) (by omega) hhe
  · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hh
    exact outside_flip_not_outside h (corner_edges_outside hd he)
      (heq ▸ mem_orbit.mpr (mem_orbit.mp hd).pow_right)

noncomputable def deleteCornerMap {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : MapData :=
  trimMap M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d)
    ⟨(face M^3) d,corner_deleted_root_retained h hd⟩

theorem deleteCornerMap_size {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) : (deleteCornerMap h hd).size=M.size-6 := by
  rw [deleteCornerMap,trimMap_size,corner_deleted_card h hd]

end OMA.A198014Work

-- TrimFaces
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem trimDart_turn (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) :
    trimDart M xs ((trimMap M xs hf r).turn d)=deleteCyclePoints xs M.turn (trimDart M xs d) := by
  simp only [trimDart,trimMap,Equiv.trans_apply,Equiv.symm_apply_apply,
    deleteCyclePointsRestrict,Equiv.Perm.subtypePerm_apply]

theorem trimDart_face_of_retained (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size) (hkeep : face M (trimDart M xs d)∉xs) :
    trimDart M xs (face (trimMap M xs hf r) d)=face M (trimDart M xs d) := by
  change trimDart M xs ((trimMap M xs hf r).turn ((trimMap M xs hf r).flip d))=face M (trimDart M xs d)
  rw [trimDart_turn,trimDart_flip]
  apply deleteCyclePoints_apply_of_retained xs M.turn
  · exact fun hh => trimDart_retained M xs d ((hf _).mp hh)
  · exact hkeep

theorem trimDart_face_pow (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ e ∈ orbit (face M) (trimDart M xs d), e∉xs) (k : ℕ) :
    trimDart M xs ((face (trimMap M xs hf r)^k) d)=(face M^k) (trimDart M xs d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    have hh : face M (trimDart M xs ((face (trimMap M xs hf r)^k) d))∉xs := by
      rw [ih]
      exact hkeep _ (mem_orbit.mpr ((Equiv.Perm.SameCycle.refl (face M) _).pow_right).apply_right)
    rw [trimDart_face_of_retained M xs hf r _ hh,ih,pow_succ',Equiv.Perm.mul_apply]

theorem trimDart_face_cycle_of_retained (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d e : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ a ∈ orbit (face M) (trimDart M xs d), a∉xs) :
    (face (trimMap M xs hf r)).SameCycle d e ↔ (face M).SameCycle (trimDart M xs d) (trimDart M xs e) := by
  constructor
  · intro hh
    obtain ⟨k,hke⟩ := hh.exists_nat_pow_eq
    rw [← hke,trimDart_face_pow M xs hf r d hkeep]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right
  · intro hh
    obtain ⟨k,hke⟩ := hh.exists_nat_pow_eq
    have heq : (face (trimMap M xs hf r)^k) d=e := by
      apply trimDart_injective M xs
      rw [trimDart_face_pow M xs hf r d hkeep,hke]
    rw [← heq]
    exact (Equiv.Perm.SameCycle.refl _ _).pow_right

theorem trimMap_face_orbit_image (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ a ∈ orbit (face M) (trimDart M xs d), a∉xs) :
    (orbit (face (trimMap M xs hf r)) d).image (trimDart M xs)=orbit (face M) (trimDart M xs d) := by
  ext e
  rw [Finset.mem_image,mem_orbit]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact (trimDart_face_cycle_of_retained M xs hf r d a hkeep).mp (mem_orbit.mp ha)
  · intro he
    have hret := hkeep e (mem_orbit.mpr he)
    let a := retainedEquiv M xs ⟨e,hret⟩
    have ha : trimDart M xs a=e := by simp only [trimDart,a,Equiv.symm_apply_apply]
    refine ⟨a,mem_orbit.mpr ((trimDart_face_cycle_of_retained M xs hf r d a hkeep).mpr ?_),ha⟩
    rwa [ha]

theorem trimMap_face_card (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hkeep : ∀ a ∈ orbit (face M) (trimDart M xs d), a∉xs) :
    (orbit (face (trimMap M xs hf r)) d).card=(orbit (face M) (trimDart M xs d)).card := by
  rw [← trimMap_face_orbit_image M xs hf r d hkeep,
    Finset.card_image_of_injective _ (trimDart_injective M xs)]

theorem trimDart_face_skip_one (M : MapData) (xs : List (Fin M.size))
    (hf : ∀ d, M.flip d ∈ xs ↔ d ∈ xs) (r : RetainedDarts M xs)
    (d : Fin (trimMap M xs hf r).size)
    (hdel : face M (trimDart M xs d)∈xs) (hkeep : M.turn (face M (trimDart M xs d))∉xs) :
    trimDart M xs (face (trimMap M xs hf r) d)=M.turn (face M (trimDart M xs d)) := by
  change trimDart M xs ((trimMap M xs hf r).turn ((trimMap M xs hf r).flip d))=M.turn (face M (trimDart M xs d))
  rw [trimDart_turn,trimDart_flip]
  apply deleteCyclePoints_skip_one xs M.turn
  · exact fun hh => trimDart_retained M xs d ((hf _).mp hh)
  · exact hdel
  · exact hkeep

end OMA.A198014Work

-- CornerFaces
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem corner_deleted_faces {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) {e : Fin M.size} (he : e∈cornerDeleted M d) :
    e ∈ outside M ∨ e ∈ orbit (face M) (M.flip d) := by
  have hf (x : Fin M.size) := (h.1 x).1
  have ha : face M (M.flip (face M d))=M.flip d := by
    simpa only [Equiv.symm_apply_apply] using inner_face_step_at_degree_two hf h1
  have hb : face M (M.flip (face M (face M d)))=M.flip (face M d) := by
    simpa only [Equiv.symm_apply_apply] using inner_face_step_at_degree_two hf h2
  have hB : (face M).SameCycle (M.flip d) (M.flip (face M d)) := by
    have hh := (Equiv.Perm.SameCycle.refl (face M) (M.flip (face M d))).apply_left
    rwa [ha] at hh
  have hC : (face M).SameCycle (M.flip d) (M.flip (face M (face M d))) := by
    apply hB.trans
    have hh := (Equiv.Perm.SameCycle.refl (face M) (M.flip (face M (face M d)))).apply_left
    rwa [hb] at hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at he
  rcases he with he | he
  · exact Or.inl (corner_edges_outside hd he)
  · right
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact self_mem_orbit _ _
    · exact mem_orbit.mpr hB
    · exact mem_orbit.mpr hC

theorem corner_other_face_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) {F : Finset (Fin M.size)}
    (hF : F∈inside M) (hne : F≠orbit (face M) (M.flip d)) {e : Fin M.size} (he : e∈F) :
    e∉cornerDeleted M d := by
  intro hdel
  rcases corner_deleted_faces h hd h1 h2 hdel with ho | ho
  · have hdis := orbits_disjoint (face M) (Finset.mem_of_mem_erase hF)
      (orbit_mem_orbits (face M) M.root) (Finset.ne_of_mem_erase hF)
    exact Finset.disjoint_left.mp hdis he ho
  · have hdis := orbits_disjoint (face M) (Finset.mem_of_mem_erase hF)
      (orbit_mem_orbits (face M) (M.flip d)) hne
    exact Finset.disjoint_left.mp hdis he ho

theorem deleteCornerMap_other_face_card {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d ∈ outside M) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2)
    (e : Fin (deleteCornerMap h hd).size)
    (hF : orbit (face M) (trimDart M (cornerDeleted M d) e)∈inside M)
    (hne : orbit (face M) (trimDart M (cornerDeleted M d) e)≠orbit (face M) (M.flip d)) :
    (orbit (face (deleteCornerMap h hd)) e).card=
      (orbit (face M) (trimDart M (cornerDeleted M d) e)).card := by
  unfold deleteCornerMap
  apply trimMap_face_card
  exact fun a ha => corner_other_face_retained h hd h1 h2 hF hne ha

end OMA.A198014Work

-- CornerJunctions
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem corner_deleted_neither_outside {M : MapData} {w : List ℕ} (h : IsPatch w M)
    {d e : Fin M.size} (hd : d∈outside M) (he : e∉outside M) (hef : M.flip e∉outside M) :
    e∉cornerDeleted M d := by
  intro hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at hh
  rcases hh with hh | hh
  · exact he (corner_edges_outside hd hh)
  · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hh
    rw [(h.1 a).1] at hef
    exact hef (corner_edges_outside hd ha)

theorem corner_spokes_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M) (hn : 0<n)
    {d e : Fin M.size} (hd : d∈outside M) (he : e∈outside M) (he3 : degree M e=3) :
    M.turn e∉cornerDeleted M d ∧ M.flip (M.turn e)∉cornerDeleted M d := by
  have hs : M.turn e∉outside M := turn_outside_not_outside h he
  have hsf : M.flip (M.turn e)∉outside M := by
    intro hh
    exact patch_spoke_ends_interior h hn he he3 _ hh (Equiv.Perm.SameCycle.refl _ _)
  exact ⟨corner_deleted_neither_outside h hd hs hsf,
    corner_deleted_neither_outside h hd hsf (by rwa [(h.1 (M.turn e)).1])⟩

theorem deleteCornerMap_first_junction {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (hd3 : degree M d=3) (z : Fin (deleteCornerMap h hd).size)
    (hz : face M (trimDart M (cornerDeleted M d) z)=d) :
    trimDart M (cornerDeleted M d) (face (deleteCornerMap h hd) z)=M.turn d := by
  have hdel : face M (trimDart M (cornerDeleted M d) z)∈cornerDeleted M d := by
    rw [hz]
    simp [cornerDeleted,cornerBoundaryEdges]
  have hkeep : M.turn (face M (trimDart M (cornerDeleted M d) z))∉cornerDeleted M d := by
    rw [hz]
    exact (corner_spokes_retained h hn hd hd hd3).1
  unfold deleteCornerMap
  rw [trimDart_face_skip_one M (cornerDeleted M d) _ _ z hdel hkeep,hz]

theorem deleteCornerMap_second_junction {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) {d : Fin M.size} (hd : d∈outside M)
    (he3 : degree M ((face M^3) d)=3) (z : Fin (deleteCornerMap h hd).size)
    (hz : trimDart M (cornerDeleted M d) z=M.flip (M.turn ((face M^3) d))) :
    trimDart M (cornerDeleted M d) (face (deleteCornerMap h hd) z)=(face M^3) d := by
  have hf (a : Fin M.size) := (h.1 a).1
  have heq : face M (trimDart M (cornerDeleted M d) z)=M.flip (face M (face M d)) := by
    rw [hz]
    change M.turn (M.flip (M.flip (M.turn ((face M^3) d))))=M.flip (face M (face M d))
    rw [hf,← degree_three_inverse he3,flip_before_face]
    rfl
  have hdel : face M (trimDart M (cornerDeleted M d) z)∈cornerDeleted M d := by
    rw [heq]
    apply List.mem_toFinset.mp
    simp only [cornerDeleted,Finset.toList_toFinset,Finset.mem_union]
    right
    exact Finset.mem_image.mpr ⟨face M (face M d),by simp [cornerBoundaryEdges],rfl⟩
  have hnext : M.turn (face M (trimDart M (cornerDeleted M d) z))=(face M^3) d := by
    rw [heq]
    rfl
  have hkeep : M.turn (face M (trimDart M (cornerDeleted M d) z))∉cornerDeleted M d := by
    rw [hnext]
    exact corner_deleted_root_retained h hd
  unfold deleteCornerMap
  rw [trimDart_face_skip_one M (cornerDeleted M d) _ _ z hdel hkeep,hnext]

end OMA.A198014Work

-- CornerBoundary
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem face_apply_pow (M : MapData) (d : Fin M.size) (i : ℕ) :
    face M ((face M^i) d)=(face M^(i+1)) d := by
  rw [pow_succ' (face M) i,Equiv.Perm.mul_apply]

theorem outside_powers_injective_nat {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) {i j : ℕ} (hi : i<6*n+7) (hj : j<6*n+7)
    (he : (face M^i) d=(face M^j) d) : i=j := by
  have hh := (orbit_isCycleOn (face M) M.root).pow_apply_eq_pow_apply hd |>.mp he
  change i%(outside M).card=j%(outside M).card at hh
  rwa [outside_card_boundary h,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at hh

theorem corner_outer_retained {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) {i : ℕ} (hi : 3 ≤ i) (hiL : i<6*n+7) :
    (face M^i) d∉cornerDeleted M d := by
  intro hh
  simp only [cornerDeleted,Finset.mem_toList,Finset.mem_union] at hh
  rcases hh with hh | hh
  · simp only [cornerBoundaryEdges,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh
    · have he := outside_powers_injective_nat h hd hiL (show 0<6*n+7 by omega) hh
      omega
    · have he := outside_powers_injective_nat h hd hiL (show 1<6*n+7 by omega) hh
      omega
    · have he := outside_powers_injective_nat h hd hiL (show 2<6*n+7 by omega) hh
      omega
  · obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hh
    exact outside_flip_not_outside h (corner_edges_outside hd he)
      (heq ▸ mem_orbit.mpr (mem_orbit.mp hd).pow_right)

theorem deleteCornerMap_root_embed {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) :
    trimDart M (cornerDeleted M d) (deleteCornerMap h hd).root=(face M^3) d := by
  simp only [deleteCornerMap,trimMap,trimDart,Equiv.symm_apply_apply]

theorem deleteCornerMap_outer_walk {M : MapData} {n : ℕ} (h : IsPatch (boundary n) M)
    {d : Fin M.size} (hd : d∈outside M) : ∀ i : ℕ, i≤6*n+3 →
    trimDart M (cornerDeleted M d) ((face (deleteCornerMap h hd)^i) (deleteCornerMap h hd).root)=
      (face M^(i+3)) d := by
  intro i
  induction i with
  | zero => intro hi; exact deleteCornerMap_root_embed h hd
  | succ i ih =>
    intro hi
    have hp := ih (by omega)
    rw [pow_succ',Equiv.Perm.mul_apply]
    have hkeep : face M (trimDart M (cornerDeleted M d)
        ((face (deleteCornerMap h hd)^i) (deleteCornerMap h hd).root))∉cornerDeleted M d := by
      rw [hp]
      have heq : face M ((face M^(i+3)) d)=(face M^(i+4)) d := by rw [face_apply_pow,show i+3+1=i+4 by omega]
      rw [heq]
      exact corner_outer_retained h hd (by omega) (by omega)
    change trimDart M (cornerDeleted M d)
      (face (trimMap M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩) ((face (deleteCornerMap h hd)^i) (deleteCornerMap h hd).root))= _
    rw [trimDart_face_of_retained M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩ _ hkeep,hp]
    rw [face_apply_pow,show i+3+1=i+1+3 by omega]

theorem deleteCornerMap_pentagonal_walk {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5) :
    trimDart M (cornerDeleted M d) ((face (deleteCornerMap h hd)^(6*n+4)) (deleteCornerMap h hd).root)=M.turn d ∧
    trimDart M (cornerDeleted M d) ((face (deleteCornerMap h hd)^(6*n+5)) (deleteCornerMap h hd).root)=M.flip (M.turn ((face M^3) d)) ∧
    (face (deleteCornerMap h hd)^(6*n+6)) (deleteCornerMap h hd).root=(deleteCornerMap h hd).root ∧
    (∀ j : ℕ, 0<j → j<6*n+6 →
      (face (deleteCornerMap h hd)^j) (deleteCornerMap h hd).root≠(deleteCornerMap h hd).root) := by
  let N := deleteCornerMap h hd
  let embed := trimDart M (cornerDeleted M d)
  let s := M.turn d
  let a := M.flip (M.turn ((face M^3) d))
  have hs : face M s=a := by
    rcases corner_face_shape h hd h1 h2 h3 with hc | hc
    · exact hc.2
    · omega
  have has : a∉cornerDeleted M d :=
    (corner_spokes_retained h hn hd (mem_orbit.mpr (mem_orbit.mp hd).pow_right) h3).2
  have hwalk : ∀ i, i≤6*n+3 → embed ((face N^i) N.root)=(face M^(i+3)) d :=
    deleteCornerMap_outer_walk h hd
  have hroot : embed N.root=(face M^3) d := deleteCornerMap_root_embed h hd
  have hlast : face M (embed ((face N^(6*n+3)) N.root))=d := by
    rw [hwalk _ (by omega)]
    have heq : face M ((face M^(6*n+3+3)) d)=(face M^(6*n+7)) d := by
      rw [face_apply_pow,show 6*n+3+3+1=6*n+7 by omega]
    rw [heq,← outside_card_boundary h]
    exact (orbit_isCycleOn (face M) M.root).pow_card_apply hd
  have hS : embed ((face N^(6*n+4)) N.root)=s := by
    rw [show 6*n+4=(6*n+3)+1 by omega,pow_succ',Equiv.Perm.mul_apply]
    exact deleteCornerMap_first_junction h hn hd h0 _ hlast
  have hA : embed ((face N^(6*n+5)) N.root)=a := by
    rw [show 6*n+5=(6*n+4)+1 by omega,pow_succ',Equiv.Perm.mul_apply]
    have hkeep : face M (embed ((face N^(6*n+4)) N.root))∉cornerDeleted M d := by rw [hS,hs]; exact has
    change trimDart M (cornerDeleted M d) (face (trimMap M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩) _)=a
    rw [trimDart_face_of_retained M (cornerDeleted M d) (corner_deleted_flip (fun e => (h.1 e).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩ _ hkeep]
    change face M (embed ((face N^(6*n+4)) N.root))=a
    rw [hS,hs]
  refine ⟨hS,hA,?_,?_⟩
  · apply trimDart_injective M (cornerDeleted M d)
    rw [show 6*n+6=(6*n+5)+1 by omega,pow_succ',Equiv.Perm.mul_apply]
    exact (deleteCornerMap_second_junction h hd h3 _ hA).trans hroot.symm
  · intro j hj hjL hh
    have he := congrArg embed hh
    rw [hroot] at he
    by_cases hj0 : j≤6*n+3
    · rw [hwalk j hj0] at he
      have hh' := outside_powers_injective_nat h hd (by omega) (show 3<6*n+7 by omega) he
      omega
    · have horoot : (face M^3) d∈outside M := mem_orbit.mpr (mem_orbit.mp hd).pow_right
      have hcases : j=6*n+4 ∨ j=6*n+5 := by omega
      rcases hcases with rfl | rfl
      · rw [hS] at he
        have hso : s∈outside M := by rw [he]; exact horoot
        exact turn_outside_not_outside h hd hso
      · rw [hA] at he
        have hao : a∈outside M := by rw [he]; exact horoot
        exact patch_spoke_ends_interior h hn
          (mem_orbit.mpr (mem_orbit.mp hd).pow_right) h3 a hao (Equiv.Perm.SameCycle.refl _ _)

theorem deleteCornerMap_pentagonal_period {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5) :
    (face (deleteCornerMap h hd)^(6*n+6)) (deleteCornerMap h hd).root=(deleteCornerMap h hd).root ∧
    (∀ j : ℕ, 0<j → j<6*n+6 →
      (face (deleteCornerMap h hd)^j) (deleteCornerMap h hd).root≠(deleteCornerMap h hd).root) :=
  (deleteCornerMap_pentagonal_walk h hn hd h0 h1 h2 h3 h5).2.2

theorem deleteCornerMap_pentagonal_outside_card {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5) :
    (outside (deleteCornerMap h hd)).card=6*n+6 := by
  let N := deleteCornerMap h hd
  obtain ⟨hp,hnp⟩ := deleteCornerMap_pentagonal_period h hn hd h0 h1 h2 h3 h5
  have hpos : 0<(outside N).card := Finset.card_pos.mpr ⟨N.root,self_mem_orbit _ _⟩
  have hdiv := (orbit_isCycleOn (face N) N.root).pow_apply_eq (self_mem_orbit _ _) |>.mp hp
  change (outside N).card∣6*n+6 at hdiv
  have hle : (outside N).card≤6*n+6 := Nat.le_of_dvd (by omega) hdiv
  by_contra hh
  change (outside N).card≠6*n+6 at hh
  exact hnp (outside N).card hpos (by omega) (pow_orbit_card (face N) N.root)

end OMA.A198014Work

-- CornerBoundarySimple
namespace OMA.A198014Work
open OMA.S_oeis_a198014

theorem deleteCornerMap_outside_cases {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5)
    {e : Fin (deleteCornerMap h hd).size} (he : e∈outside (deleteCornerMap h hd)) :
    trimDart M (cornerDeleted M d) e∈outside M ∨
      trimDart M (cornerDeleted M d) e=M.turn d ∨
      trimDart M (cornerDeleted M d) e=M.flip (M.turn ((face M^3) d)) := by
  let N := deleteCornerMap h hd
  obtain ⟨i,hi,hie⟩ := (orbit_isCycleOn (face N) N.root).exists_pow_eq (self_mem_orbit _ _) he
  change i<(outside N).card at hi
  rw [deleteCornerMap_pentagonal_outside_card h hn hd h0 h1 h2 h3 h5] at hi
  by_cases hi0 : i≤6*n+3
  · left
    rw [← hie,deleteCornerMap_outer_walk h hd i hi0]
    exact mem_orbit.mpr (mem_orbit.mp hd).pow_right
  · have hc : i=6*n+4 ∨ i=6*n+5 := by omega
    obtain ⟨hS,hA,_⟩ := deleteCornerMap_pentagonal_walk h hn hd h0 h1 h2 h3 h5
    rcases hc with rfl | rfl
    · exact Or.inr (Or.inl (by rw [← hie]; exact hS))
    · exact Or.inr (Or.inr (by rw [← hie]; exact hA))

theorem deleteCornerMap_outside_vertex_unique {M : MapData} {n : ℕ}
    (h : IsPatch (boundary n) M) (hn : 0<n) {d : Fin M.size} (hd : d∈outside M)
    (h0 : degree M d=3) (h1 : degree M (face M d)=2)
    (h2 : degree M (face M (face M d))=2) (h3 : degree M ((face M^3) d)=3)
    (h5 : (orbit (face M) (M.turn d)).card=5)
    {e f : Fin (deleteCornerMap h hd).size}
    (he : e∈outside (deleteCornerMap h hd)) (hf : f∈outside (deleteCornerMap h hd))
    (hv : (deleteCornerMap h hd).turn.SameCycle e f) : e=f := by
  let embed := trimDart M (cornerDeleted M d)
  let s := M.turn d
  let a := M.flip (M.turn ((face M^3) d))
  have hdel : d∈cornerDeleted M d := by simp [cornerDeleted,cornerBoundaryEdges]
  have hds : M.turn.SameCycle d s := (Equiv.Perm.SameCycle.refl M.turn d).apply_right
  have hA : ∀ x∈outside M, ¬M.turn.SameCycle a x :=
    patch_spoke_ends_interior h hn (mem_orbit.mpr (mem_orbit.mp hd).pow_right) h3
  have hS : ∀ z : Fin (deleteCornerMap h hd).size, embed z∈outside M → ¬M.turn.SameCycle s (embed z) := by
    intro z hz hsz
    have heq : d=embed z := outside_vertex_unique h hd hz (hds.trans hsz)
    exact trimDart_retained M (cornerDeleted M d) z
      ((congrArg (fun x => x∈cornerDeleted M d) heq).mp hdel)
  have hsa : ¬M.turn.SameCycle s a := by
    intro hsa
    exact hA d hd (hds.trans hsa).symm
  have hv' : M.turn.SameCycle (embed e) (embed f) :=
    (trimDart_turn_cycle M (cornerDeleted M d) (corner_deleted_flip (fun x => (h.1 x).1) d) ⟨(face M^3) d,corner_deleted_root_retained h hd⟩ e f).mp hv
  apply trimDart_injective M (cornerDeleted M d)
  change embed e=embed f
  have hec := deleteCornerMap_outside_cases h hn hd h0 h1 h2 h3 h5 he
  have hfc := deleteCornerMap_outside_cases h hn hd h0 h1 h2 h3 h5 hf
  change embed e∈outside M ∨ embed e=s ∨ embed e=a at hec
  change embed f∈outside M ∨ embed f=s ∨ embed f=a at hfc
  rcases hec with hec | hec | hec <;> rcases hfc with hfc | hfc | hfc
  · exact outside_vertex_unique h hec hfc hv'
  · exact False.elim (hS e hec (hfc ▸ hv'.symm))
  · exact False.elim (hA (embed e) hec (hfc ▸ hv'.symm))
  · exact False.elim (hS f hfc (hec ▸ hv'))
  · exact hec.trans hfc.symm
  · exact False.elim (hsa (hec ▸ hfc ▸ hv'))
  · exact False.elim (hA (embed f) hfc (hec ▸ hv'))
  · exact False.elim (hsa (hfc ▸ hec ▸ hv'.symm))
  · exact hec.trans hfc.symm

end OMA.A198014Work

-- ZeroSide
namespace OMA.A198014Work
open OMA.S_oeis_a198014
set_option allowUnsafeReducibility true in
attribute [local reducible] patchOne deleteCornerMap
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem patchOne_two_outside : (2:Fin 40)∈outside patchOne := by
  rw [outsideOne]
  decide

noncomputable abbrev cutOne := deleteCornerMap isPatchOne patchOne_two_outside

theorem cutOne_three_degree_twos : degree cutOne cutOne.root=2 ∧
    degree cutOne (face cutOne cutOne.root)=2 ∧
    degree cutOne (face cutOne (face cutOne cutOne.root))=2 := by
  have hh (j : Fin 3) : degree cutOne ((face cutOne^j.val) cutOne.root)=2 := by
    have hw := deleteCornerMap_outer_walk isPatchOne patchOne_two_outside j.val (by omega)
    change degree (trimMap patchOne (cornerDeleted patchOne (2:Fin 40))
      (corner_deleted_flip (fun e => (patchOne_flip e).1) (2:Fin 40))
      ⟨(face patchOne^3) (2:Fin 40),corner_deleted_root_retained isPatchOne patchOne_two_outside⟩) _=2
    rw [trimMap_degree,hw,orbitOne]
    simp only [cornerDeleted,Finset.mem_toList]
    fin_cases j <;> unfold patchOne <;> decide
  exact ⟨hh 0,hh 1,hh 2⟩

theorem cutOne_not_strict_boundary_pattern :
    ¬ (∀ d∈outside cutOne, degree cutOne d=2 → degree cutOne (face cutOne d)=2 →
      degree cutOne (face cutOne (face cutOne d))≠2) := by
  intro hh
  exact hh cutOne.root (self_mem_orbit _ _) cutOne_three_degree_twos.1
    cutOne_three_degree_twos.2.1 cutOne_three_degree_twos.2.2

end OMA.A198014Work

