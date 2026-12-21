import Prices

open Finset
namespace OrdinalSched
variable {m : ℕ}

-- The first job has index zero here.
def work (a : ℕ → Fin m) (n : ℕ) (p : ℕ → ℝ) (i : Fin m) :=
  ∑ j ∈ range n, if a j = i then p j else 0

def competitive (a : ℕ → Fin m) (R : ℝ) : Prop :=
  ∀ (n : ℕ) (p : ℕ → ℝ), (∀ j < n, 0 ≤ p j) →
    (∀ j k, j ≤ k → k < n → p k ≤ p j) →
    ∀ (b : ℕ → Fin m) (M : ℝ), 0 < M → (∀ i, work b n p i ≤ M) →
    ∀ i, work a n p i ≤ R*M

def profile (a : ℕ → Fin m) : Schedule m where
  c i n := ∑ j ∈ range n, if a j = i then 1 else 0
  mono i := monotone_nat_of_le_succ (by intro n; rw [sum_range_succ]; omega)
  total n := by rw [sum_comm]; simp

theorem word (s : Schedule m) : ∃ a : ℕ → Fin m, profile a = s := by
  have step (n : ℕ) : ∃ j, ∀ i, s.c i (n+1) = s.c i n + if j = i then 1 else 0 := by
    obtain ⟨j,hj⟩ : ∃ i, s.c i n < s.c i (n+1) := by
      by_contra! h
      have := sum_le_sum (s := univ) (fun i _ => h i)
      simp [s.total] at this
    have h (i : Fin m) : s.c i n + (if j = i then 1 else 0) ≤ s.c i (n+1) := by
      split
      · subst j; exact hj
      · exact s.mono _ (Nat.le_succ _)
    have hsum : ∑ i, (s.c i n + if j = i then 1 else 0) = ∑ i, s.c i (n+1) := by
      simp [sum_add_distrib,s.total]
    refine ⟨j,fun i => ?_⟩
    by_contra e
    have := sum_lt_sum (s := univ) (fun i _ => h i)
      ⟨i,mem_univ _, lt_of_le_of_ne (h i) (Ne.symm e)⟩
    omega
  choose a ha using step
  have eq : (profile a).c = s.c := by
    funext i n
    induction n with
    | zero =>
      have h := s.total 0
      rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
      simp [profile,h i (mem_univ _)]
    | succ n ih =>
      rw [ha n i, ← ih]
      simp only [profile,sum_range_succ]
  refine ⟨a, ?_⟩
  cases s
  generalize profile a = b at *
  cases b
  simp only at eq
  subst_vars
  rfl

def ends (X : Input) (n : ℕ) : Prop := ∀ a ∈ X, a.1 ≤ n

theorem finiteEnds (X : Input) : ∃ n, ends X n := by
  induction X with
  | nil => exact ⟨0,by simp [ends]⟩
  | cons b X ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨max n b.1,fun a h => ?_⟩
    rcases List.mem_cons.mp h with rfl|e
    · exact le_max_right _ _
    · exact (hn a e).trans (le_max_left _ _)

theorem byJob (a : ℕ → Fin m) (X : Input) (n : ℕ) (endX : ends X n) (i : Fin m) :
    load (profile a) X i = work a n (fun j => price X (j+1)) i := by
  induction X with
  | nil => simp [load,ev,work,price]
  | cons b X ih =>
    have hb : b.1 ≤ n := endX b (by simp)
    have hX : ends X n := fun x h => endX x (List.mem_cons_of_mem b h)
    have e : b.2 * rc (profile a) i b.1 =
        ∑ j ∈ range n, if a j = i then b.2 * unitAt (j+1) b.1 else 0 := by
      rw [← sum_subset (range_mono hb)]
      · simp only [rc,profile,Nat.cast_sum,mul_sum]
        apply sum_congr rfl
        intro j hj
        simp [unitAt,show j+1 ≤ b.1 from mem_range.mp hj]
      · intro j _ hj
        simp [unitAt,show ¬ j+1 ≤ b.1 by simpa [Nat.succ_le_iff] using hj]
    change b.2 * rc (profile a) i b.1 + load (profile a) X i = _
    rw [e,ih hX]
    unfold work
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases he : a j = i
    · simp only [he,if_true]; rfl
    · simp [he]

theorem represent (n : ℕ) (p : ℕ → ℝ) (pos : ∀ j < n, 0 ≤ p j)
    (dec : ∀ j k, j ≤ k → k < n → p k ≤ p j) :
    ∃ X, Good X ∧ ends X n ∧ ∀ j < n, price X (j+1) = p j := by
  induction n generalizing p with
  | zero => exact ⟨[],by simp [Good],by simp [ends],by simp⟩
  | succ n ih =>
    obtain ⟨X,g,e,h⟩ := ih (fun j => p j - p n)
      (fun j hj => sub_nonneg.mpr (dec j n (by omega) (by omega)))
      (fun j k le hk => sub_le_sub (dec j k le (by omega)) le_rfl)
    refine ⟨(n+1,p n)::X,?_,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hx
      · exact pos n (by omega)
      · exact g b hx
    · intro b hb
      rcases List.mem_cons.mp hb with rfl|hx
      · exact le_rfl
      · exact Nat.le_succ_of_le (e b hx)
    · intro j hj
      change p n * unitAt (j+1) (n+1) + price X (j+1) = p j
      rw [show unitAt (j+1) (n+1) = 1 from if_pos hj, mul_one]
      by_cases hlt : j < n
      · rw [h j hlt]; ring
      have eq : j = n := by omega
      subst j
      have hz : price X (n+1) = 0 := by
        change (X.map (fun a => a.2 * unitAt (n+1) a.1)).sum = 0
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
        have := e b hb
        simp [unitAt,show ¬ n+1 ≤ b.1 by omega]
      rw [hz,add_zero]

theorem equivalence (a : ℕ → Fin m) (R : ℝ) :
    competitive a R ↔ achieves (profile a) R := by
  constructor
  · intro ok X g t f i
    obtain ⟨b,rfl⟩ := word t
    obtain ⟨n,e⟩ := finiteEnds X
    have nonneg (j : ℕ) (_ : j < n) : 0 ≤ price X (j+1) := by
      rw [← (ev X).map_zero]
      apply eval_mono g
      intro k
      simp [unitAt]; split <;> norm_num
    have dec (j k : ℕ) (h : j ≤ k) (_ : k < n) :
        price X (k+1) ≤ price X (j+1) := ordered g (by omega)
    have h := ok n _ nonneg dec b 1 one_pos (fun l => by rw [← byJob b X n e l]; exact f l) i
    rwa [← byJob a X n e i,mul_one] at h
  · intro ok n p hp hd b M pos f i
    obtain ⟨X,g,e,h⟩ := represent n (fun j => p j/M)
      (fun j hj => div_nonneg (hp j hj) pos.le)
      (fun j k hj hk => div_le_div_of_nonneg_right (hd j k hj hk) pos.le)
    have eq (u : ℕ → Fin m) (l) : load (profile u) X l = work u n p l / M := by
      rw [byJob u X n e]
      unfold work
      rw [div_eq_mul_inv,sum_mul]
      apply sum_congr rfl
      intro j hj
      by_cases q : u j = l <;> simp [q,h j (mem_range.mp hj),div_eq_mul_inv]
    have fit : fits (profile b) X := by
      intro j
      rw [eq,div_le_iff₀ pos,one_mul]
      exact f j
    have hh := ok X g (profile b) fit i
    rwa [eq,div_le_iff₀ pos] at hh

theorem feasible (m : ℕ) :
    {r : ℝ | ∃ a : ℕ → Fin m, competitive a r} =
    {r : ℝ | ∃ s : Schedule m, achieves s r} := by
  ext r
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,(equivalence a r).mp h⟩
  · rintro ⟨s,h⟩
    obtain ⟨a,rfl⟩ := word s
    exact ⟨a,(equivalence a r).mpr h⟩
end OrdinalSched
