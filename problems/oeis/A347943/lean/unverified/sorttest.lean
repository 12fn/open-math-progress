module
public import Mathlib
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
@[expose] public section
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



def qArray : Array ℕ := #[1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130, 29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698, 111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856, 376256, 409174, 444793, 483330, 525016, 570078, 618784, 671418, 728260, 789640, 855906, 927406, 1004544, 1087744, 1177438, 1274118, 1378304, 1490528, 1611388, 1741521, 1881578, 2032290, 2194432, 2368800, 2556284, 2757826, 2974400, 3207086, 3457027, 3725410, 4013544, 4322816, 4654670, 5010688, 5392550, 5802008, 6240974, 6711480, 7215644, 7755776, 8334326, 8953856, 9617150, 10327156, 11086968, 11899934, 12769602, 13699699, 14694244, 15757502, 16893952, 18108418, 19406016, 20792120, 22272512, 23853318, 25540982, 27342421, 29264960, 31316314, 33504746, 35839008, 38328320, 40982540, 43812110, 46828032, 50042056, 53466624, 57114844, 61000704, 65139008, 69545358, 74236384, 79229676, 84543782, 90198446, 96214550, 102614114, 109420549, 116658616, 124354422, 132535702, 141231780, 150473568, 160293888, 170727424, 181810744, 193582642, 206084096, 219358315, 233451098, 248410816, 264288462, 281138048, 299016608, 317984256, 338104630, 359444904, 382075868, 406072422, 431513602, 458482688, 487067746]

def qArrayValue (n : ℕ) : ℕ := qArray[n]?.getD 0


example : allSums qArrayValue 2 = [2,2,2,2] := by decide +kernel
example : countsCheck 29696 [2,2,2,2] = true := by decide +kernel
example : ([2,1] : List ℕ).mergeSort (fun x y => decide (x ≤ y)) = [1,2] := by decide +kernel
example : countsCheck 29696 ((allSums qArrayValue 5).mergeSort (fun x y => decide (x ≤ y))) = true := by
  rw [List.MergeSort.Internal.mergeSort_eq_mergeSortTR₂]
  decide +kernel
#reduce ([2,1] : List ℕ).mergeSort (fun x y => decide (x ≤ y))
end OMA.S_oeis_a347943
