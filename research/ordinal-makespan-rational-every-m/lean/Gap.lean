import Bounds
import Sparse

open Finset
namespace OrdinalSched
variable {m H : ℕ} {r u v : ℝ} {i : Fin m} {X : Input} {s t : Schedule m}

def reindex (X : Input) (f : ℕ → ℕ) : Input := X.map fun a => (f a.1,a.2)

theorem reGood (g : Good X) (f : ℕ → ℕ) : Good (reindex X f) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact g x hx

theorem reEnds {f : ℕ → ℕ} (b : ∀ k, f k ≤ H) : ends (reindex X f) H := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact b x.1

theorem reEv (X : Input) (f : ℕ → ℕ) (p : ℕ → ℝ) :
    ev (reindex X f) p = ev X (p ∘ f) := by
  simp [ev,reindex,Function.comp_def]

theorem reFit (g : Good X) (fit : fits t X) {f : ℕ → ℕ} (b : ∀ k, f k ≤ k) :
    fits t (reindex X f) := by
  intro j
  unfold load
  rw [reEv]
  apply le_trans _ (fit j)
  exact eval_mono g (fun k => Nat.cast_le.mpr (t.mono _ (b k)))

theorem eval_on (g : Good X) {p q : ℕ → ℝ} (h : ∀ x ∈ X, p x.1 ≤ q x.1) :
    ev X p ≤ ev X q := by
  induction X with
  | nil => exact le_rfl
  | cons a X ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (g a (by simp)))
      (ih (fun b hb => g b (List.mem_cons_of_mem a hb)) (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem zeroRank (s : Schedule m) (i : Fin m) : rc s i 0 = 0 := by
  have h := s.total 0
  rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h
  simp [rc,h i (mem_univ _)]

theorem gapCharge (g : Good X) (fit : fits t X) (ok : LocalRate s i r u H)
    (small : ∀ x ∈ X, H < x.1 → rc s i x.1 ≤ u * x.1) :
    load s X i + u * (m - volume X) ≤ r := by
  let f := fun k => if k ≤ H then k else 0
  have hf (k) : f k ≤ H := by simp [f]; split <;> omega
  have le (k) : f k ≤ k := by simp [f]; split <;> omega
  have head := ok _ (reGood g f) (reEnds hf) t (reFit g fit le)
  have pay : ev X (rc s i - u • rank) ≤ ev X ((rc s i - u • rank) ∘ f) := by
    apply eval_on g
    intro a ha
    by_cases l : a.1 ≤ H
    · simp [f,l]
    simpa [f,l,rank,zeroRank] using sub_nonpos.mpr (small a ha (by omega))
  rw [← reEv, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at pay
  unfold load volume at *
  linarith

def leftOver (X : Input) (k : ℕ) := (X.filter (fun x => decide (k < x.1))).length

theorem fewer {N : ℕ} (a : ℕ × ℝ) (ha : a ∈ X) (l : H < a.1) (b : a.1 ≤ N) :
    leftOver X N < leftOver X H := by
  have mono (Y : Input) : leftOver Y N ≤ leftOver Y H := by
    induction Y with
    | nil => exact le_rfl
    | cons x Y ih =>
      simp only [leftOver,List.filter_cons,decide_eq_true_eq] at *
      split_ifs <;> (try simp only [List.length_cons]) <;> omega
  induction X with
  | nil => simp at ha
  | cons x X ih =>
    rcases List.mem_cons.mp ha with h|h
    · subst x
      simpa [leftOver,List.filter_cons,l,not_lt.mpr b,Nat.lt_succ_iff] using mono X
    specialize ih h
    simp only [leftOver,List.filter_cons,decide_eq_true_eq] at *
    split_ifs <;> (try simp only [List.length_cons]) <;> omega

-- Each successive threshold accounts for one more possible nonempty interval.
theorem gapInd (h : achieves s r)
    (none : ∀ H, ∃ v > topRate s i r, LocalRate s i r v H)
    (n H : ℕ) : ∃ v > topRate s i r, ∀ X : Input, Good X → leftOver X H ≤ n →
      ∀ t : Schedule m, fits t X → load s X i + v * (m - volume X) ≤ r := by
  induction n generalizing H with
  | zero =>
    obtain ⟨v,hv,ok⟩ := none H
    refine ⟨v,hv,fun X g little t f => ok X g ?_ t f⟩
    intro a ha
    by_contra! l
    have e : a ∈ X.filter (fun x => decide (H < x.1)) := List.mem_filter.mpr ⟨ha,by simp [l]⟩
    exact (List.length_pos_of_mem e).not_ge little
  | succ n ih =>
    obtain ⟨v,hv,ok⟩ := none H
    obtain ⟨N,b⟩ := eventuallyBelow h hv
    obtain ⟨w,hw,small⟩ := ih N
    refine ⟨min v w,lt_min hv hw,fun X g little t f => ?_⟩
    by_cases e : ∃ a ∈ X, H < a.1 ∧ a.1 ≤ N
    · obtain ⟨a,ha,l,u⟩ := e
      have lt := fewer a ha l u
      exact le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr (bulk f))))
        (small X g (by omega) t f)
    push Not at e
    exact le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (bulk f))))
      (gapCharge g f ok (fun a ha l => b _ (e a ha l)))

theorem finiteTop (h : achieves s r) (i : Fin m) :
    ∃ H, ∀ v > topRate s i r, ¬ LocalRate s i r v H := by
  by_contra! none
  obtain ⟨v,hv,short⟩ := gapInd h none (m+2) 0
  apply hv.not_ge
  apply Rate.le
  intro X g t f
  obtain ⟨Y,gy,small,vol,loadi,bins⟩ := sparse s t i g
  rw [← vol,← loadi]
  exact short Y gy ((List.length_filter_le _ _).trans small) t
    (fun b => (bins b).le.trans (f b))

#print axioms finiteTop
end OrdinalSched
