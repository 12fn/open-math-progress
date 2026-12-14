import Mathlib
namespace OMA.S_oeis_a347943

def allowed : Finset ℕ := {0,1,2,4,6}

def runCheck (cutoff x c : ℕ) : List ℕ → Bool
  | [] => decide (x ≤ cutoff ∨ c ∈ allowed)
  | y :: ys => if y = x then runCheck cutoff x (c+1) ys
    else decide (x ≤ cutoff ∨ c ∈ allowed) && runCheck cutoff y 1 ys

lemma count_cons_normal (n x : ℕ) (xs : List ℕ) :
    (x::xs).count n = xs.count n + (if n=x then 1 else 0) := by
  simp only [List.count_cons, beq_iff_eq, eq_comm (a := x) (b := n)]

lemma runCheck_sound {cutoff x c : ℕ} {xs : List ℕ}
    (hs : (x :: xs).Pairwise (· ≤ ·)) (hc : runCheck cutoff x c xs = true) :
    ∀ n, cutoff < n → xs.count n + (if n = x then c else 0) ∈ allowed := by
  induction xs generalizing x c with
  | nil =>
    intro n hn
    simp only [runCheck, decide_eq_true_eq] at hc
    by_cases he : n = x
    · simp only [List.count_nil, he, if_pos rfl, zero_add]
      exact hc.resolve_left (by omega)
    · simp [he, allowed]
  | cons y ys ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hs
    have hxy : x ≤ y := hfirst y (by simp)
    by_cases he : y = x
    · subst y
      simp only [runCheck, if_pos rfl] at hc
      have hi := ih htail hc
      intro n hn
      have h := hi n hn
      by_cases hn' : n = x <;> simp_all [count_cons_normal, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [runCheck, if_neg he, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hi := ih htail hc.2
      intro n hn
      by_cases hn' : n = x
      · subst n
        have hnot : x ∉ y :: ys := by
          intro hm
          rcases List.mem_cons.mp hm with heq | hm
          · exact he heq.symm
          · have hyz := (List.pairwise_cons.mp htail).1 x hm
            omega
        have hz := List.count_eq_zero.mpr hnot
        simp only [hz, if_pos rfl, zero_add]
        exact hc.1.resolve_left (by omega)
      · have h := hi n hn
        simpa [count_cons_normal, hn', Nat.add_comm] using h

def countsCheck (cutoff : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => runCheck cutoff x 1 xs

lemma countsCheck_sound {cutoff : ℕ} {xs : List ℕ}
    (hs : xs.Pairwise (· ≤ ·)) (hc : countsCheck cutoff xs = true) :
    ∀ n, cutoff < n → xs.count n ∈ allowed := by
  cases xs with
  | nil => simp [allowed]
  | cons x xs =>
    intro n hn
    have h := runCheck_sound hs hc n hn
    simpa [count_cons_normal, Nat.add_comm] using h

def allSums (v : ℕ → ℕ) (B : ℕ) : List ℕ :=
  (List.range B).flatMap (fun i => (List.range B).map (fun j => v i + v j))

lemma count_map_eq_sum (v : ℕ → ℕ) (xs : List ℕ) (n : ℕ) :
    (xs.map v).count n = (xs.map (fun i => if v i = n then 1 else 0)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.count_cons, Nat.add_comm]

lemma allSums_count (v : ℕ → ℕ) (B n : ℕ) :
    (allSums v B).count n =
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card := by
  have hc : (((Finset.range B) ×ˢ (Finset.range B)).filter
      (fun ij => v ij.1+v ij.2=n)).card =
      ∑ ij ∈ (Finset.range B) ×ˢ (Finset.range B), if v ij.1+v ij.2=n then 1 else 0 := by
    symm
    exact Finset.sum_boole _ _
  rw [hc, Finset.sum_product]
  simp only [allSums, List.count_flatMap, Function.comp_def, count_map_eq_sum]
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]

lemma sorted_sums_check_sound (v : ℕ → ℕ) (B cutoff : ℕ)
    (hc : countsCheck cutoff ((allSums v B).mergeSort (fun x y => decide (x ≤ y))) = true) :
    ∀ n, cutoff < n →
      (((Finset.range B) ×ˢ (Finset.range B)).filter (fun ij => v ij.1+v ij.2=n)).card ∈ allowed := by
  intro n hn
  have hs := List.pairwise_mergeSort' (· ≤ ·) (allSums v B)
  have hh := countsCheck_sound hs hc n hn
  have hp := (List.mergeSort_perm (allSums v B) (fun x y => decide (x ≤ y))).count_eq n
  rw [hp, allSums_count] at hh
  exact hh

end OMA.S_oeis_a347943
