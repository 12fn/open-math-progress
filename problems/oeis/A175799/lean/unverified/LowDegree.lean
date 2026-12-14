import Graeffe

namespace PiPrefix.Coeffs

def atoms : List (List ℤ) := [
  [-1,1], [1,1], [1,1,1], [1,0,1], [1,-1,1],
  [1,1,1,1,1], [1,0,0,0,1], [1,-1,1,-1,1], [1,0,-1,0,1]]

theorem atom_root {l : List ℤ} (hl : l ∈ atoms) {z : ℂ} (hz : value z l = 0) : z^120 = 1 := by
  simp only [atoms, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [value] at hz
  · have h : z^1 = 1 := by linear_combination (1)*hz
    rw [show 120 = 1 * 120 by decide, pow_mul, h, one_pow]
  · have h : z^2 = 1 := by linear_combination (z-1)*hz
    rw [show 120 = 2 * 60 by decide, pow_mul, h, one_pow]
  · have h : z^3 = 1 := by linear_combination (z-1)*hz
    rw [show 120 = 3 * 40 by decide, pow_mul, h, one_pow]
  · have h : z^4 = 1 := by linear_combination (z^2-1)*hz
    rw [show 120 = 4 * 30 by decide, pow_mul, h, one_pow]
  · have h : z^6 = 1 := by linear_combination ((z+1)*(z^3-1))*hz
    rw [show 120 = 6 * 20 by decide, pow_mul, h, one_pow]
  · have h : z^5 = 1 := by linear_combination (z-1)*hz
    rw [show 120 = 5 * 24 by decide, pow_mul, h, one_pow]
  · have h : z^8 = 1 := by linear_combination (z^4-1)*hz
    rw [show 120 = 8 * 15 by decide, pow_mul, h, one_pow]
  · have h : z^10 = 1 := by linear_combination ((z+1)*(z^5-1))*hz
    rw [show 120 = 10 * 12 by decide, pow_mul, h, one_pow]
  · have h : z^12 = 1 := by linear_combination ((z^2+1)*(z^6-1))*hz
    rw [show 120 = 12 * 10 by decide, pow_mul, h, one_pow]

def cycloProducts : ℕ → List (List ℤ)
  | 0 => [[1]]
  | k+1 => [[1]] ++ atoms.flatMap (fun a =>
      ((cycloProducts k).filter (fun b => a.length + b.length ≤ k+3)).map (mul a))

theorem products_root {k : ℕ} {l : List ℤ} {z : ℂ} (hl : l ∈ cycloProducts k)
    (hz : value z l = 0) : z^120 = 1 := by
  induction k generalizing l with
  | zero => simp [cycloProducts] at hl; subst l; simp [value] at hz
  | succ k ih =>
    simp only [cycloProducts, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_map,
      List.mem_filter] at hl
    rcases hl with rfl | ⟨a,ha,b,⟨hb,_⟩,rfl⟩
    · simp [value] at hz
    · rw [value_mul, mul_eq_zero] at hz
      exact hz.elim (atom_root ha) (ih hb)

def passes (d : ℕ) (l : List ℤ) : Bool :=
  (List.range 7).all (fun j =>
    let g := squareIter j l
    (atInt (-1) g).natAbs ≤ 3^d && (atInt 1 g).natAbs ≤ 3^d)

def choices (d i : ℕ) : List ℤ :=
  if i = d then [1] else if i = 0 then [-1,1] else
    let m := d.choose i
    (List.range (2*m+1)).map (fun j : ℕ => (j : ℤ) - m)

def boxCheck (d : ℕ) (p : List ℤ → Bool) : ℕ → List ℤ → Bool
  | 0, tail => p tail
  | k+1, tail => (choices d k).all (fun x => boxCheck d p k (x::tail))

theorem boxCheck_spec (d : ℕ) (p : List ℤ → Bool) (k : ℕ) (tail : List ℤ) (f : ℕ → ℤ)
    (hu : boxCheck d p k tail = true) (hf : ∀ i < k, f i ∈ choices d i) :
    p (((List.range k).map f) ++ tail) = true := by
  induction k generalizing tail with
  | zero => simpa [boxCheck] using hu
  | succ k ih =>
    change (choices d k).all _ = true at hu
    have how := List.all_eq_true.mp hu (f k) (hf k (by omega))
    simpa [List.range_succ] using ih (f k :: tail) how (fun i hi => hf i (by omega))

def allowedOrLarge (d : ℕ) (l : List ℤ) : Bool :=
  !passes d l || (cycloProducts d).contains l

theorem good_of_box {d : ℕ} (hbox : boxCheck d (allowedOrLarge d) (d+1) [] = true)
    (G : Polynomial ℤ) (hdeg : G.natDegree = d) (hm : G.Monic)
    (hroots : ∀ w : ℂ, (G.map (Int.castRingHom ℂ)).IsRoot w → ‖w‖ < 100/99)
    (hchoices : ∀ i ≤ d, G.coeff i ∈ choices d i) {z : ℂ}
    (hz : (G.map (Int.castRingHom ℂ)).IsRoot z) : z^120 = 1 := by
  have hg := boxCheck_spec _ _ _ _ G.coeff hbox (fun i hi => hchoices i (by omega))
  have htest : allowedOrLarge d (coeffList G) = true := by simpa [coeffList, hdeg] using hg
  have hp : passes d (coeffList G) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hj' : j ≤ 6 := by have := List.mem_range.mp hj; omega
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [← hdeg]
    exact ⟨graeffe_bound hm j hj' hroots (by decide), graeffe_bound hm j hj' hroots (by decide)⟩
  have hl : coeffList G ∈ cycloProducts d := by simpa [allowedOrLarge, hp] using htest
  exact products_root hl (by rwa [value_coeffList])

theorem actual_choices {n : ℕ} (hn : 1 ≤ n) {H : Polynomial ℤ} (hd : H*H ∣ integerPrefix n)
    (hd5 : H.natDegree ≤ 5) {i : ℕ} (hi : i ≤ H.natDegree) :
    (normalizedReverse H).coeff i ∈ choices H.natDegree i := by
  have hc := square_factor_constant hd
  have dg := normalizedReverse_degree (by omega : H.coeff 0 ≠ 0)
  by_cases hiD : i = H.natDegree
  · subst i; rw [choices, if_pos rfl, List.mem_singleton, ← dg, Polynomial.coeff_natDegree]
    exact normalizedReverse_monic hc
  by_cases hi0 : i = 0
  · subst i
    have hh := small_degree_square_factor_leading hn hd (by omega)
    have hpre : ((normalizedReverse H).coeff 0).natAbs = 1 := by
      simp only [normalizedReverse, Polynomial.coeff_C_mul, Polynomial.coeff_zero_reverse,
        Int.natAbs_mul, hc, hh, one_mul]
    simp [choices, hiD]
    omega
  · rw [choices, if_neg hiD, if_neg hi0, List.mem_map]
    let m := H.natDegree.choose i
    let x := (normalizedReverse H).coeff i
    have hsmall : (x.natAbs : ℚ) < m+1 := by
      apply (square_factor_coefficient_bound hn hd i).trans_lt
      have aux : ∀ d k : Fin 6, (100/99 : ℚ)^(d.val-k.val)*d.val.choose k.val <
          (d.val.choose k.val : ℚ)+1 := by decide +kernel
      exact aux ⟨H.natDegree, Nat.lt_succ_of_le hd5⟩ ⟨i, Nat.lt_succ_of_le (hi.trans hd5)⟩
    have hx : x.natAbs < m+1 := by exact_mod_cast hsmall
    refine ⟨(x+m).toNat, List.mem_range.mpr (by omega), ?_⟩
    change (((x + m).toNat : ℤ) - m) = x
    omega

end PiPrefix.Coeffs
