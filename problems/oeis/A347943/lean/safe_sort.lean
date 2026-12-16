import Mathlib
namespace OMA.S_oeis_a347943

def mergeSafe : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | d+1, x::xs, y::ys => if x ≤ y then x :: mergeSafe d xs (y::ys)
    else y :: mergeSafe d (x::xs) ys

lemma mergeSafe_eq (d : ℕ) (xs ys : List ℕ) (hd : xs.length+ys.length ≤ d) :
    mergeSafe d xs ys = xs.merge ys (fun x y => decide (x ≤ y)) := by
  induction d generalizing xs ys with
  | zero =>
    have hx : xs = [] := by simpa using (show xs.length = 0 by omega)
    have hy : ys = [] := by simpa using (show ys.length = 0 by omega)
    subst xs; subst ys
    simp [mergeSafe, List.merge]
  | succ d ih =>
    cases xs with
    | nil => simp [mergeSafe, List.merge]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeSafe, List.merge]
      | cons y ys =>
        simp only [List.length_cons] at hd
        simp only [mergeSafe, List.merge, decide_eq_true_eq]
        split_ifs
        · congr 1; apply ih; simp; omega
        · congr 1; apply ih; simp; omega

def sortSafe : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | d+1, xs => if xs.length ≤ 1 then xs else
    mergeSafe xs.length (sortSafe d (xs.take (xs.length/2))) (sortSafe d (xs.drop (xs.length/2)))

lemma sortSafe_perm (d : ℕ) (xs : List ℕ) : (sortSafe d xs).Perm xs := by
  induction d generalizing xs with
  | zero => simp [sortSafe]
  | succ d ih =>
    simp only [sortSafe]
    split_ifs
    · exact List.Perm.refl _
    · have hl := ih (xs.take (xs.length/2))
      have hr := ih (xs.drop (xs.length/2))
      have hlen : (sortSafe d (xs.take (xs.length/2))).length +
          (sortSafe d (xs.drop (xs.length/2))).length ≤ xs.length := by
        rw [hl.length_eq, hr.length_eq, List.length_take, List.length_drop]
        omega
      rw [mergeSafe_eq _ _ _ hlen]
      apply (List.merge_perm_append _).trans
      simpa only [List.take_append_drop] using hl.append hr

private lemma sorted_of_length_le_one (xs : List ℕ) (h : xs.length ≤ 1) :
    xs.Pairwise (· ≤ ·) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys => simp at h

lemma sortSafe_sorted (d : ℕ) (xs : List ℕ) (hd : xs.length ≤ 2^d) :
    (sortSafe d xs).Pairwise (· ≤ ·) := by
  induction d generalizing xs with
  | zero => exact sorted_of_length_le_one xs (by simpa using hd)
  | succ d ih =>
    simp only [sortSafe]
    split_ifs with hs
    · exact sorted_of_length_le_one xs hs
    · have hl := sortSafe_perm d (xs.take (xs.length/2))
      have hr := sortSafe_perm d (xs.drop (xs.length/2))
      have hlen : (sortSafe d (xs.take (xs.length/2))).length +
          (sortSafe d (xs.drop (xs.length/2))).length ≤ xs.length := by
        rw [hl.length_eq, hr.length_eq, List.length_take, List.length_drop]
        omega
      rw [mergeSafe_eq _ _ _ hlen]
      simp only [pow_succ] at hd
      have hsl := ih (xs.take (xs.length/2)) (by simp only [List.length_take]; omega)
      have hsr := ih (xs.drop (xs.length/2)) (by simp only [List.length_drop]; omega)
      have hh := List.pairwise_merge (le := fun a b : ℕ => decide (a ≤ b))
        (by intros; simp_all; omega) (by intros; simp; omega)
        _ _ (by simpa using hsl) (by simpa using hsr)
      simpa only [decide_eq_true_eq] using hh

example : sortSafe 4 [9,5,1,6,3] = [1,3,5,6,9] := by decide +kernel

end OMA.S_oeis_a347943
