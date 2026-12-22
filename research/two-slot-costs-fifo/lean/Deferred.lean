import Base

noncomputable def gap (w : ℝ) (p q : Cache ℕ) : ℝ :=
  (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else w)

variable {w : ℝ} {p q : Cache ℕ} {x : ℕ} {xs ys : List ℕ} {c : ℝ}

theorem gap_nonneg (hw : 1 ≤ w) (p q : Cache ℕ) : 0 ≤ gap w p q := by
  unfold gap
  split_ifs <;> linarith

theorem skip_step (hw : 1 ≤ w) (p q : Cache ℕ) (x : ℕ) (b : Bool) :
    gap w p (act q x b) ≤ price w (bill q x b) + gap w p q := by
  unfold act bill
  cases h : miss q x
  · simp [price]
  cases b <;> simp [price,put,gap] <;> split_ifs <;> linarith

theorem follow_step (hw : 1 ≤ w) (p q : Cache ℕ) (x : ℕ) (b : Bool) :
    ∃ a, price w (bill p x a) + gap w (act p x a) (act q x b) ≤
      price w (bill q x b) + gap w p q := by
  by_cases h : miss p x = true
  · have hm : x ≠ p.1 ∧ x ≠ p.2 := of_decide_eq_true h
    by_cases g : miss q x = true
    · refine ⟨b,?_⟩
      cases b <;> simp [act,bill,h,g,put,gap,price] <;> split_ifs <;> linarith
    · have hh : x = q.1 ∨ x = q.2 := by simp [miss] at g; tauto
      rcases hh with rfl|rfl
      · exact ⟨false,by simp [act,bill,h,g,put,gap,price,Ne.symm hm.1]⟩
      · exact ⟨true,by simp [act,bill,h,g,put,gap,price,Ne.symm hm.2,add_comm]⟩
  · exact ⟨b,by simpa [bill,act,h,price] using skip_step hw p q x b⟩

theorem defer (hw : 1 ≤ w) (sub : ys.Sublist xs) (run : Run w q xs c) (p : Cache ℕ) :
    ∃ d, Run w p ys d ∧ d ≤ c + gap w p q := by
  induction sub generalizing p q c with
  | slnil =>
    cases run
    exact ⟨0,.nil _,by simpa using gap_nonneg hw p q⟩
  | @cons xs ys x h ih =>
    cases run with
    | step b tail =>
      obtain ⟨d,hd,le⟩ := ih tail p
      exact ⟨d,hd,by linarith [skip_step hw p q x b]⟩
  | @cons_cons xs ys x h ih =>
    cases run with
    | step b tail =>
      obtain ⟨a,ha⟩ := follow_step hw p q x b
      obtain ⟨d,hd,le⟩ := ih tail (act p x a)
      exact ⟨_,Run.step a hd,by linarith⟩

theorem fixed_start {σ : Type} {A : Rule σ} {s : σ} {r : ℝ}
    (hw : 1 ≤ w) (hq : q.1 ≠ q.2) :
    Comp w r A s p ↔ 0 ≤ r ∧ ∃ K : ℝ, ∀ (xs : List ℕ) (c : ℝ),
      Run w q xs c → cost w A s p xs ≤ r*c + K := by
  constructor
  · rintro ⟨hr,K,h⟩
    exact ⟨hr,K,fun xs d => h q xs d hq⟩
  rintro ⟨hr,K,h⟩
  refine ⟨hr,K+r*(1+w),?_⟩
  intro q' xs d _ hd
  obtain ⟨e,hEvidence,le⟩ := defer hw (List.Sublist.refl xs) hd q
  have hg : gap w q q' ≤ 1+w := by unfold gap; split_ifs <;> linarith
  have hle : e ≤ d + (1+w) := by linarith
  linarith [h xs e hEvidence,mul_le_mul_of_nonneg_left hle hr]
#print axioms defer
#print axioms fixed_start

def misses (word : ℕ → Bool) (m i : ℕ) (p : Cache ℕ) : List ℕ → List ℕ
  | [] => []
  | x::xs => if miss p x then x :: misses word m ((i+1)%m) (put p x (word i)) xs
              else misses word m i p xs

theorem filter_hits (word : ℕ → Bool) (m i : ℕ) (p : Cache ℕ) (xs : List ℕ) :
    (misses word m i p xs).Sublist xs ∧
    cost w (cycleRule word m) i p (misses word m i p xs) = cost w (cycleRule word m) i p xs := by
  induction xs generalizing p i with
  | nil => exact ⟨.slnil,rfl⟩
  | cons x xs ih =>
    by_cases h : miss p x = true
    · rw [misses,if_pos h]
      obtain ⟨hs,hc⟩ := ih ((i+1)%m) (put p x (word i))
      exact ⟨.cons_cons x hs, by simp [cost,act,cycleRule,h] at hc ⊢; exact hc⟩
    · rw [misses,if_neg h]
      obtain ⟨hs,hc⟩ := ih i p
      refine ⟨.cons x hs,?_⟩
      rw [hc,cost]
      simp [cycleRule,bill,act,h,price]
#print axioms filter_hits
