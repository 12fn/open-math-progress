
def gate (m : ℕ) : Prop :=
  m = 1 ∨ (3 ≤ m ∧ (2*(m/2)+1).Prime)

def phase (v : ℕ) : Prop := v = 2 ∨ (3 ≤ v ∧ v%2 = 1)

def event (k : ℕ) : Prop :=
  2 ≤ k ∧ (k.Prime ↔ ¬ (2*k-1).Prime) ∧
  gate (min (intervalCount (k-1)) (intervalCount k))

instance (k : ℕ) : Decidable (gate k) := by unfold gate; infer_instance
instance (k : ℕ) : Decidable (phase k) := by unfold phase; infer_instance
instance (k : ℕ) : Decidable (event k) := by unfold event; infer_instance

theorem gate_spec (m : ℕ) :
    gate m ↔ (m.Prime ↔ ¬ (m+1).Prime) := by
  by_cases h : 3 ≤ m
  · have hm : m ≠ 1 := by omega
    simp only [gate, h, hm, false_or, true_and]
    rcases (show m%2=0 ∨ m%2=1 by omega) with he | he
    · have hn : ¬ m.Prime := by
        intro hp
        have := hp.eq_two_or_odd
        omega
      rw [show 2*(m/2)+1 = m+1 by omega]
      tauto
    · have hn : ¬ (m+1).Prime := by
        intro hp
        have := hp.eq_two_or_odd
        omega
      rw [show 2*(m/2)+1 = m by omega]
      tauto
  · interval_cases m <;> decide

theorem phase_spec (m : ℕ) (hg : gate m) :
    (phase m ↔ m.Prime) ∧ (phase (m+1) ↔ (m+1).Prime) := by
  have h := (gate_spec m).mp hg
  unfold phase
  have h1 : m.Prime → m = 2 ∨ m%2 = 1 := fun hp => hp.eq_two_or_odd
  have h2 : (m+1).Prime → m+1 = 2 ∨ (m+1)%2 = 1 := fun hp => hp.eq_two_or_odd
  rcases hg with h' | ⟨h', _⟩
  · subst m
    decide
  · by_cases hp : m.Prime
    · have := h1 hp
      have hn := h.mp hp
      simp [hp, hn]
      omega
    · have hq : (m+1).Prime := by tauto
      have := h2 hq
      simp [hp,hq]
      omega

theorem event_step {k : ℕ} (hk : 2 ≤ k) :
    intervalCount k + (if k.Prime then 1 else 0) =
      intervalCount (k-1) + (if (2*k-1).Prime then 1 else 0) := by
  have h := step_eq (k-1) (by omega)
  rwa [show k-1+1=k by omega, show 2*(k-1)+1=2*k-1 by omega] at h

theorem reversal (k : ℕ) : event k ↔ (rise k ∨ fall k) := by
  by_cases hk : 2 ≤ k
  · have he := event_step hk
    unfold event rise fall
    by_cases ha : k.Prime ↔ ¬ (2*k-1).Prime
    · have h : intervalCount k = intervalCount (k-1)+1 ∨
          intervalCount (k-1) = intervalCount k+1 := by
        split_ifs at he <;> tauto
      rw [gate_spec]
      rcases h with h | h
      · rw [h, min_eq_left (by omega)]
        tauto
      · rw [h, min_eq_right (by omega)]
        tauto
    · have h : intervalCount k = intervalCount (k-1) := by
        split_ifs at he <;> first | omega | tauto
      rw [h]
      tauto
  · interval_cases k <;> decide

theorem event_phase {k : ℕ} (h : event k) :
    phase (intervalCount k) ↔ (intervalCount k).Prime := by
  obtain ⟨hk,ha,hg⟩ := h
  have he := event_step hk
  have hh : intervalCount k = intervalCount (k-1)+1 ∨
      intervalCount (k-1) = intervalCount k+1 := by
    split_ifs at he <;> tauto
  rcases hh with ht | ht
  · rw [min_eq_left (by omega)] at hg
    rw [ht]
    exact (phase_spec _ hg).2
  · rw [min_eq_right (by omega)] at hg
    exact (phase_spec _ hg).1

def aligned (n : ℕ) := (range (n+3)).filter fun x =>
  event x ∧ event (n+2-x) ∧ (phase (intervalCount x) ↔ phase (intervalCount (n+2-x)))

def opposed (n : ℕ) := (range (n+3)).filter fun x =>
  event x ∧ event (n+2-x) ∧ ¬ (phase (intervalCount x) ↔ phase (intervalCount (n+2-x)))

theorem aligned_eq (n : ℕ) : aligned n = like n := by
  apply filter_congr
  intro x _
  by_cases hx : event x
  · by_cases hy : event (n+2-x)
    · rw [event_phase hx, event_phase hy, reversal, reversal]
      unfold rise fall
      tauto
    · rw [reversal] at hy
      rw [reversal, reversal]
      tauto
  · rw [reversal] at hx
    rw [reversal, reversal]
    tauto

theorem opposed_card (n : ℕ) : (opposed n).card = 2*(mixed n).card := by
  have hs : ((opposed n).card : ℤ) = conv U V (n+2) + conv V U (n+2) := by
    unfold opposed conv
    rw [← sum_boole, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have haux (k : ℕ) : (event k ∧ phase (intervalCount k) ↔ rise k) ∧
        (event k ∧ ¬ phase (intervalCount k) ↔ fall k) := by
      by_cases h : event k
      · rw [event_phase h]
        rw [reversal] at h
        rw [reversal]
        unfold rise fall at *
        tauto
      · rw [reversal] at h
        rw [reversal]
        tauto
    have h₁ := haux x
    have h₂ := haux (n+2-x)
    unfold U V
    simp only [← h₁.1, ← h₁.2, ← h₂.1, ← h₂.2]
    by_cases hx : event x <;> by_cases hy : event (n+2-x) <;>
      simp [hx,hy]
    by_cases hx' : phase (intervalCount x) <;> by_cases hy' : phase (intervalCount (n+2-x)) <;> simp [hx',hy']
  rw [conv_comm V U, mixed_eq] at hs
  omega

theorem event_equations {n x : ℕ} (hx : event x) (hy : event (n+2-x)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = n+2) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q = 2*n+2) ∨
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*p+q = 2*n+3) := by
  obtain ⟨hx₁,hx₂,_⟩ := hx
  obtain ⟨hy₁,hy₂,_⟩ := hy
  by_cases h₁ : x.Prime
  · by_cases h₂ : (n+2-x).Prime
    · exact Or.inl ⟨_,_,h₁,h₂,by omega⟩
    · exact Or.inr (Or.inr ⟨_,_,h₁,not_not.mp (mt hy₂.mpr h₂),by omega⟩)
  · have hp := not_not.mp (mt hx₂.mpr h₁)
    by_cases h₂ : (n+2-x).Prime
    · exact Or.inr (Or.inr ⟨_,_,h₂,hp,by omega⟩)
    · exact Or.inr (Or.inl ⟨_,_,hp,not_not.mp (mt hy₂.mpr h₂),by omega⟩)

theorem phase_obstruction {B i : ℕ} (hb : 1 < a B) (hbi : B < i) (hi : a i ≤ 1) :
    ∃ n ≥ B, (opposed n).card ≤ 4 ∧ (opposed n).card < (aligned n).card := by
  obtain ⟨n,hn,h₁,h₂⟩ := obstruction hb hbi hi
  exact ⟨n, hn, by rw [opposed_card]; omega, by rw [aligned_eq, opposed_card]; exact h₂⟩
