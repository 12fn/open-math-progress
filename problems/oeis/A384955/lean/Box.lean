import Half

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def fit (s h v x : ℕ) : Prop :=
  2*x ≤ v ∧ v+x ≤ h ∧ 2*h ≤ s+2*v ∧ 3*v ≤ s+3*x ∧ 7*v+5*x ≤ s+4*h ∧
  2*h+6*v ≤ 3*s+9*x ∧ 7*h+3*v ≤ 6*s ∧ 2*h+3*v+30*x ≤ 6*s

theorem fits_digits (ds : List ℕ) (hd : ∀ d ∈ ds, d < 10) :
    fit ds.sum (total delta ds) (total threes ds) (total sevens ds) := by
  induction ds with
  | nil => simp [total,fit]
  | cons d ds ih =>
    have h := ih fun _ hx => hd _ (List.mem_cons_of_mem _ hx)
    have hc : fit d (delta d) (threes d) (sevens d) := by
      have := hd d List.mem_cons_self
      unfold fit
      interval_cases d <;> decide +kernel
    simp only [total, List.map_cons, List.sum_cons, fit] at h hc ⊢
    omega

def chunkSum (r : ℕ) := r - 9*(r/10+r/100)

theorem chunk_sum_step (n : ℕ) : decimalSum n = chunkSum (n%1000) + decimalSum (n/1000) := by
  rw [decimalSum_step n, decimalSum_step (n/10), decimalSum_step (n/10/10),
    show n/10/10/10 = n/1000 by omega]
  unfold chunkSum
  omega

def exceedsSum : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, n, s =>
    let c := chunkSum (n%1000)
    if s < c then true else exceedsSum k (n/1000) (s-c)

theorem exceedsSum_sound (k n s : ℕ) (h : exceedsSum k n s = true) : s < decimalSum n := by
  induction k generalizing n s with
  | zero => cases h
  | succ k ih =>
    rw [exceedsSum] at h
    rw [chunk_sum_step]
    split at h
    · omega
    · have := ih _ _ h
      omega

def doubleSweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, n => exceedsSum (s+1) n s && doubleSweep s k (2*n)

theorem doubleSweep_sound (s k n j : ℕ) (hj : j < k) (hc : doubleSweep s k n = true) :
    s < decimalSum (n*2^j) := by
  induction k generalizing j n with
  | zero => omega
  | succ k ih =>
    simp only [doubleSweep, Bool.and_eq_true] at hc
    obtain ⟨hh,ht⟩ := hc
    cases j with
    | zero => simpa using exceedsSum_sound _ _ _ hh
    | succ j =>
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ih (2*n) j (by omega) ht

def lowerH (s v x : ℕ) := max (v+x) ((7*v+5*x+3-s)/4)

def upperH (s v x : ℕ) :=
  min (3*s/4) (min ((s+2*v)/2)
    (min ((3*s+9*x-6*v)/2) (min ((6*s-3*v)/7) ((6*s-3*v-30*x)/2))))

theorem fit_interval {s h v x : ℕ} (hf : fit s h v x) (_hh : 4*h ≤ 3*s) :
    lowerH s v x ≤ h ∧ h ≤ upperH s v x := by
  unfold fit at hf
  simp only [lowerH, upperH, max_le_iff, le_min_iff]
  omega

def boxRow (s u x v : ℕ) : Bool :=
  if v < 2*x || s+3*x < 3*v then true else
    let lo := lowerH s v x
    let hi := upperH s v x
    if hi < lo then true else
      doubleSweep s (hi-lo+1) (u * 2^(3*s/4-hi) * 3^(4*s/9-v) * 7^(s/7-x))

def boxTable (s u : ℕ) : Bool :=
  (List.range (s/7+1)).all fun x => (List.range (4*s/9+1)).all (boxRow s u x)

theorem boxTable_sound {s u h v x : ℕ} (hc : boxTable s u = true)
    (hh : 4*h ≤ 3*s) (hv : 9*v ≤ 4*s) (hx : 7*x ≤ s) (hf : fit s h v x) :
    s < decimalSum (u*2^(3*s/4-h)*3^(4*s/9-v)*7^(s/7-x)) := by
  have row := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega : x < s/7+1))
  have cell := List.all_eq_true.mp row v (List.mem_range.mpr (by omega : v < 4*s/9+1))
  obtain ⟨hl,hu⟩ := fit_interval hf hh
  unfold fit at hf
  simp only [boxRow, decide_eq_false (by omega : ¬v < 2*x), decide_eq_false (by omega : ¬s+3*x < 3*v),
    Bool.or_self, Bool.false_eq_true, if_false, if_neg (by omega : ¬upperH s v x < lowerH s v x)] at cell
  have hhi : upperH s v x ≤ 3*s/4 := min_le_left _ _
  have q := doubleSweep_sound _ _ _ (upperH s v x-h) (by omega) cell
  convert q using 2
  rw [show 3*s/4-h = (3*s/4-upperH s v x)+(upperH s v x-h) by omega, pow_add]
  ring

def excluded (s : ℕ) := ∀ n, decimalSum n = s → a n ≠ n

theorem elimination (s c u : ℕ)
    (he : u * (10^c*2^(3*s/4)*3^(4*s/9)*7^(s/7)) = s.factorial)
    (ht : boxTable s u = true) : excluded s := by
  intro n hs hn
  let ds := Nat.digits 10 n
  change ds.sum = s at hs
  let g := 10^c*2^(3*s/4)*3^(4*s/9)*7^(s/7)
  have hg : g ∣ s.factorial := ⟨u, by rw [← he]; exact Nat.mul_comm _ _⟩
  have hu : s.factorial/g = u := by rw [← he]; exact Nat.mul_div_cancel _ (by positivity)
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  obtain ⟨hH,hV,hX,_⟩ := signature_bounds ds hd
  have hf := fits_digits ds hd
  rw [hs] at hH hV hX hf
  have heq := scaled_candidate n c (3*s/4) (4*s/9) (s/7) hn
    (by change total delta ds ≤ _; omega) (by change total threes ds ≤ _; omega)
    (by change total sevens ds ≤ _; omega) (by change g ∣ ds.sum.factorial; rw [hs]; exact hg)
  change 10^c*(ds.sum.factorial/g * 2^(3*s/4-total delta ds) * 3^(4*s/9-total threes ds) *
    7^(s/7-total sevens ds)) = 10^(total fives ds)*n at heq
  rw [hs,hu] at heq
  have h := congrArg (fun z => total id (Nat.digits 10 z)) heq
  rw [total_shift id rfl, total_shift id rfl] at h
  simp only [total, List.map_id] at h
  have bad := boxTable_sound ht hH hV hX hf
  exact bad.not_ge ((h.trans hs).le)

end OMA.DecimalMultinomial
