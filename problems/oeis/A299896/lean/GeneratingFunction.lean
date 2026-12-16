import OMAStatements.S_oeis_a299896
import Mathlib


/-! The integer tables describe the published Systre bar net, second orbit.
The argument certifies distances on every vertex with local Bellman checks
and sums the layers with finite cone parametrizations. Source: OEIS A299896. -/

/-! Counting vertices by distance in a finite collection of charts with free
nonnegative integer coordinates. A coordinate of cost `d` contributes `d*k`
to the graph distance when its value is `k`. -/
namespace OpenMath.A299896.ChartCount

/- Increment of the distance along the free directions of a chart. -/
def weight (ds : List ℕ) (k : Fin ds.length → ℕ) : ℕ :=
  ∑ i, ds.get i * k i

/- Number of lattice points contributed by one chart to the sphere of radius `n`. -/
noncomputable def shell (ds : List ℕ) (base n : ℕ) : ℕ :=
  Nat.card {k : Fin ds.length → ℕ // base + weight ds k = n}

/- Positive costs bound every coordinate in the sphere by its radius. -/
theorem finiteShell (ds : List ℕ) (base n : ℕ) (hpos : ∀ d ∈ ds, 0 < d) :
    Finite {k : Fin ds.length → ℕ // base + weight ds k = n} := by
  let f : {k : Fin ds.length → ℕ // base + weight ds k = n} → (Fin ds.length → Fin (n+1)) :=
    fun k i => ⟨k.val i, by
      have hle := Nat.le_mul_of_pos_left (k.val i) (hpos _ (ds.get_mem i))
      have hweight : ds.get i * k.val i ≤ weight ds k.val :=
        Finset.single_le_sum (f := fun j => ds.get j * k.val j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hk := k.property
      omega⟩
  apply Finite.of_injective f
  intro x y eq
  apply Subtype.ext
  funext i
  exact congrArg (fun q : Fin (n+1) => q.val) (congrFun eq i)

variable {A V : Type*} (ds : A → List ℕ) (base : A → ℕ)

private def sigmaFiber {α : Type*} (B : α → Type*) (P : ∀ a, B a → Prop) :
    {y : Σ a, B a // P y.1 y.2} ≃ Σ a, {b : B a // P a b} where
  toFun y := ⟨y.val.1, ⟨y.val.2, y.property⟩⟩
  invFun y := ⟨⟨y.1, y.2.val⟩, y.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/- Restricting a chart bijection to a sphere gives the disjoint union of
the lattice-point fibers of its charts. -/
def sphereEquiv (e : V ≃ Σ a, (Fin (ds a).length → ℕ)) (distance : V → ℕ)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V // distance x = n} ≃
      Σ a, {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
  (e.subtypeEquiv (q := fun y => base y.1 + weight (ds y.1) y.2 = n)
    (fun x => by rw [h x])).trans
    (sigmaFiber (fun a => Fin (ds a).length → ℕ) (fun a k => base a + weight (ds a) k = n))

/- Sphere counts are the sum of the independent chart counts, including a
zero-dimensional chart when its unique point is at the specified distance. -/
theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n := by
  let _ : ∀ a, Finite {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
    fun a => finiteShell _ _ _ (hpos a)
  change Nat.card {x : V // distance x = n} = _
  exact (Nat.card_congr (sphereEquiv ds base e distance h n)).trans Nat.card_sigma

/- Version for the extended graph distance used in the upstream statement. -/
theorem ncard_edist [Fintype A] (G : SimpleGraph V) (root : V)
    (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, G.edist root x = ↑(base (e x).1 + weight (ds (e x).1) (e x).2)) (n : ℕ) :
    {x : V | G.edist root x = ↑n}.ncard = ∑ a, shell (ds a) (base a) n := by
  convert ncard_sphere ds base e (fun x => base (e x).1 + weight (ds (e x).1) (e x).2)
    hpos (fun _ => rfl) n using 1
  congr 1
  ext x
  change G.edist root x = ↑n ↔ _
  rw [h]
  exact ENat.natCast_inj

/- Collect a sum over anchors by a finite bin index. Its multiplicity is the
number of anchors having that index. -/
theorem sum_by_class {B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (f : B → ℕ) :
    ∑ a, f (label a) =
      ∑ b, (Finset.univ.filter (fun a => label a = b)).card * f b := by
  rw [← Finset.sum_fiberwise Finset.univ label (fun a => f (label a))]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ _a ∈ Finset.univ.filter (fun a => label a = b), f b := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := by simp

end OpenMath.A299896.ChartCount

namespace OpenMath.A299896.GeneratingFunction

open scoped PowerSeries
abbrev Series := PowerSeries ℤ

/- Evaluate a finite integer coefficient list at the formal variable. -/
noncomputable def poly : List ℤ → Series
  | [] => 0
  | a :: t => PowerSeries.C a + PowerSeries.X * poly t

theorem coeff_poly (p : List ℤ) (n : ℕ) :
    PowerSeries.coeff n (poly p) = p.getD n 0 := by
  induction p generalizing n with
  | nil => simp [poly, List.getD]
  | cons a t ih =>
    cases n with
    | zero => simp [poly, List.getD]
    | succ n =>
      rw [show poly (a :: t) = PowerSeries.C a + PowerSeries.X * poly t by rfl, map_add,
        PowerSeries.coeff_C, PowerSeries.coeff_succ_X_mul, ih]
      simp [List.getD]

def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | a :: p, b :: q => (a+b) :: add p q

theorem poly_add (p q : List ℤ) : poly (add p q) = poly p + poly q := by
  induction p generalizing q with
  | nil => simp [add, poly]
  | cons a p ih =>
    cases q with
    | nil => simp [add, poly]
    | cons b q => simp only [add, poly, map_add, ih]; ring

theorem poly_scale (c : ℤ) (p : List ℤ) :
    poly (p.map (c * ·)) = PowerSeries.C c * poly p := by
  induction p with
  | nil => simp [poly]
  | cons a p ih => simp only [List.map_cons, poly, map_mul, ih]; ring

def mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => add (q.map (a * ·)) (0 :: mul p q)

theorem poly_mul (p q : List ℤ) : poly (mul p q) = poly p * poly q := by
  induction p with
  | nil => simp [mul, poly]
  | cons a p ih => simp only [mul, poly_add, poly_scale, poly, map_zero, zero_add, ih]; ring

theorem poly_shift (d : ℕ) (p : List ℤ) :
    poly (List.replicate d 0 ++ p) = PowerSeries.X ^ d * poly p := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.replicate_succ, poly, ih, pow_succ']; ring

/- Multiplication by 1-X^d as an operation on coefficient lists. -/
def difference (d : ℕ) (p : List ℤ) :=
  add p (List.replicate d 0 ++ p.map ((-1 : ℤ) * ·))

theorem poly_difference (d : ℕ) (p : List ℤ) :
    poly (difference d p) = (1-PowerSeries.X^d) * poly p := by
  simp only [difference, poly_add, poly_shift, poly_scale, map_neg, map_one]; ring

def applyFactors (ds : List ℕ) (p : List ℤ) := ds.foldr difference p

noncomputable def factors (ds : List ℕ) : Series :=
  (ds.map fun d => 1 - PowerSeries.X^d).prod

theorem poly_factors (ds : List ℕ) (p : List ℤ) :
    poly (applyFactors ds p) = factors ds * poly p := by
  induction ds with
  | nil => simp [applyFactors, factors]
  | cons d ds ih =>
    change poly (difference d (applyFactors ds p)) = _ 
    rw [poly_difference, ih]; simp [factors, mul_assoc]

def trim : List ℤ → List ℤ
  | [] => []
  | a :: t => let u := trim t; if a=0 ∧ u=[] then [] else a :: u

theorem poly_trim (p : List ℤ) : poly (trim p) = poly p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [trim]
    split
    · rename_i h
      rw [h.2] at ih; simp [poly, ← ih, h.1]
    · simp [poly, ih]

/- Coefficients turn the formal series product into the finite convolution used in the statement. -/
theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0 := by
  have h' := congrArg (PowerSeries.coeff (R := ℤ) n) h
  rw [PowerSeries.coeff_mul] at h'
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (poly q) * PowerSeries.coeff j (PowerSeries.mk a)) n] at h'
  simpa only [coeff_poly, PowerSeries.coeff_mk] using h'


/- 1 + X^d + X^(2d) + …, expressed using its coefficients. -/
noncomputable def geometric (d : ℕ) : Series :=
  PowerSeries.mk fun n => if d ∣ n then 1 else 0

theorem geometric_identity (d : ℕ) (hd : 0 < d) :
    (1 - PowerSeries.X^d) * geometric d = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  simp only [geometric, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst n; simp [Nat.not_le_of_lt hd]
  · rw [if_neg hn]
    by_cases hdn : d ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
      simp
    · simp [hdn, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) (Nat.lt_of_not_ge hdn)]

noncomputable def geometricProduct (ds : List ℕ) : Series := (ds.map geometric).prod

theorem cancel_geometric (ds : List ℕ) (h : ∀ d ∈ ds, 0 < d) :
    factors ds * geometricProduct ds = 1 := by
  induction ds with
  | nil => simp [factors, geometricProduct]
  | cons d t ih =>
    have h₁ := geometric_identity d (h d (by simp))
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    change ((1 - PowerSeries.X^d) * factors t) * (geometric d * geometricProduct t) = 1
    rw [mul_mul_mul_comm, h₁, h₂, one_mul]

abbrev Group := List ℕ × List ℤ

/- The denominator that clears every group of equal ray lengths. -/
def allLengths : List ℕ := [8,12,14,14,14,26,26]

def complement (ds : List ℕ) := allLengths.diff ds

def clearedGroup (g : Group) := applyFactors (complement g.1) g.2

def cleared : List Group → List ℤ
  | [] => []
  | g :: t => add (clearedGroup g) (cleared t)

noncomputable def contribution (g : Group) := poly g.2 * geometricProduct g.1
noncomputable def series (gs : List Group) : Series := (gs.map contribution).sum

theorem clear_groups (gs : List Group) (hs : ∀ g ∈ gs,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d) :
    factors allLengths * series gs = poly (cleared gs) := by
  induction gs with
  | nil => simp [series, cleared, poly]
  | cons g t ih =>
    have hg := hs g (by simp)
    have ht := ih (fun z hz => hs z (by simp [hz]))
    have he : factors g.1 * factors (complement g.1) = factors allLengths := by
      simpa [factors] using (hg.1.map (fun (d : ℕ) => 1 - (PowerSeries.X : Series)^d)).prod_eq
    change factors allLengths * (contribution g + series t) = poly (add (clearedGroup g) (cleared t))
    rw [mul_add, ht, poly_add, clearedGroup, poly_factors]
    congr 1
    rw [← he, contribution]
    calc
      _ = (factors g.1 * geometricProduct g.1) * (factors (complement g.1) * poly g.2) := by ring
      _ = _ := by rw [cancel_geometric _ hg.2, one_mul]

/- The 18 numerators from the certified cone-distance histogram, grouped by their
positive ray lengths. The zero prefix in each row is the least distance in that group. -/
def histogramGroups : List Group :=
 [
  ([], List.replicate 0 0 ++ [1, 4, 8, 14, 21, 34, 53, 71, 90, 108, 133, 159, 190, 222, 231, 242, 269, 305, 365, 433, 503,
     578, 607, 622, 669, 681, 676, 595, 534, 495, 500, 511, 600, 686, 774, 831, 868, 910, 932,
     942, 924, 820, 738, 598, 566, 557, 532, 563, 557, 534, 523, 445, 371, 269, 175, 109, 80,
     36, 0, 17, 44, 82, 139, 190, 232, 254, 236, 189, 132, 72, 33, 12]),
  ([8], List.replicate 11 0 ++ [2, 8, 26, 55, 75, 80, 90, 81, 75, 64, 20, 0, 0, 0, 16, 72, 158, 248, 340, 356, 348, 298, 234,
     178, 56, 0, 10, 38, 86, 168, 257, 312, 365, 342, 277, 216, 135, 76, 22, 0, 22, 94, 180,
     254, 346, 372, 368, 310, 196, 122, 40]),
  ([8, 14], List.replicate 39 0 ++ [16, 72, 158, 248, 340, 356, 348, 298, 234, 178, 56, 0, 0, 0, 24, 104, 202, 272, 330, 336, 330,
     288, 222, 152, 44, 0, 22, 94, 180, 254, 346, 372, 368, 310, 196, 122, 40]),
  ([8, 14, 14], List.replicate 67 0 ++ [12, 52, 101, 136, 165, 168, 165, 144, 111, 76, 22]),
  ([8, 14, 26], List.replicate 91 0 ++ [22, 94, 180, 254, 346, 372, 368, 310, 196, 122, 40]),
  ([8, 26], List.replicate 63 0 ++ [10, 38, 74, 116, 156, 176, 200, 174, 112, 72, 24, 0, 0, 0, 22, 94, 180, 254, 346, 372, 368,
     310, 196, 122, 40]),
  ([12], List.replicate 19 0 ++ [4, 10, 16, 26, 34, 46, 54, 64, 76, 90, 126, 160, 192, 200, 161, 108, 83, 69, 55, 55, 51, 51,
     48, 61, 94, 110, 147, 194, 211, 261, 331, 353, 329, 287, 244, 227, 230, 250, 274, 258,
     212, 144, 104, 106, 110, 110, 102, 74, 48, 46, 24, 0, 17, 44, 65, 95, 125, 137, 129, 99,
     60, 33, 12]),
  ([12, 14], List.replicate 47 0 ++ [7, 12, 19, 41, 55, 55, 51, 51, 48, 61, 94, 110, 110, 102, 74, 48, 46, 24, 0, 0, 0, 0, 0, 0, 0,
     0, 14, 24, 38, 82, 110, 110, 102, 74, 48, 46, 24]),
  ([12, 14, 26], List.replicate 80 0 ++ [14, 24, 38, 82, 110, 110, 102, 74, 48, 46, 24, 0, 0, 0, 0, 0, 0, 0, 0, 14, 24, 38, 82, 110,
     110, 102, 74, 48, 46, 24]),
  ([12, 26], List.replicate 52 0 ++ [20, 48, 72, 118, 160, 192, 200, 154, 96, 64, 28, 0, 0, 0, 14, 24, 38, 82, 110, 164, 238, 276,
     356, 456, 490, 458, 420, 392, 390, 432, 500, 548, 516, 410, 264, 170, 130, 110, 110, 102,
     74, 48, 46, 24, 0, 34, 88, 130, 190, 250, 274, 258, 198, 120, 66, 24]),
  ([12, 26, 26], List.replicate 97 0 ++ [17, 44, 65, 95, 125, 137, 129, 133, 148, 163, 202, 250, 274, 258, 198, 120, 66, 24, 0, 0, 0,
     0, 0, 0, 0, 0, 17, 44, 65, 95, 125, 137, 129, 99, 60, 33, 12]),
  ([14], List.replicate 23 0 ++ [4, 22, 48, 82, 146, 171, 170, 189, 235, 277, 347, 401, 505, 530, 532, 564, 553, 505, 419, 413,
     459, 504, 516, 624, 630, 642, 663, 645, 678, 723, 768, 809, 698, 629, 470, 416, 349, 322,
     356, 393, 403, 404, 320, 234, 140, 76, 49, 47, 24, 0, 0, 0, 17, 44, 65, 95, 125, 137, 129,
     99, 60, 33, 12]),
  ([14, 14], List.replicate 44 0 ++ [12, 72, 99, 146, 153, 176, 159, 158, 147, 161, 142, 155, 174, 167, 158, 125, 138, 127, 136,
     165, 168, 177, 216, 210, 226, 175, 180, 153, 150, 99, 72, 12]),
  ([14, 14, 14], List.replicate 58 0 ++ [4, 24, 33, 50, 51, 60, 51, 50, 33, 24, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 24, 33, 50, 51, 60,
     51, 50, 33, 24, 4]),
  ([14, 26], List.replicate 68 0 ++ [60, 188, 294, 446, 598, 652, 626, 546, 471, 467, 484, 572, 644, 630, 548, 377, 299, 262, 250,
     344, 393, 403, 404, 320, 234, 140, 76, 49, 47, 24, 0, 0, 0, 34, 88, 130, 190, 250, 274,
     258, 198, 120, 66, 24]),
  ([14, 26, 26], List.replicate 94 0 ++ [34, 88, 130, 190, 250, 274, 258, 215, 164, 131, 119, 125, 137, 129, 99, 60, 33, 12, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 44, 65, 95, 125, 137, 129, 99, 60, 33, 12]),
  ([26], List.replicate 40 0 ++ [12, 42, 68, 112, 154, 184, 202, 204, 227, 263, 316, 390, 446, 460, 454, 451, 481, 578, 712,
     852, 938, 944, 957, 997, 1022, 1052, 1068, 1024, 940, 809, 799, 810, 766, 774, 721, 665,
     642, 570, 508, 398, 274, 169, 113, 48, 0, 34, 88, 164, 278, 380, 464, 508, 472, 378, 264,
     144, 66, 24]),
  ([26, 26], List.replicate 73 0 ++ [17, 44, 65, 95, 125, 137, 129, 133, 148, 163, 202, 250, 291, 302, 280, 259, 256, 256, 254,
     270, 277, 262, 262, 283, 286, 258, 215, 164, 131, 119, 125, 137, 129, 99, 60, 33, 12, 0,
     17, 44, 82, 139, 190, 232, 254, 236, 189, 132, 72, 33, 12])]

/- Ratio of the common denominator to the reduced denominator. -/
def multiplier : List ℤ :=
  [1, 1, -2, -3, 0, 3, 3, 1, -2, -5, -3, 3, 5, 3, 0, -5, -6, 0, 6, 5, 0, -3, -5, -3, 3, 5, 1, -2,
     -1, 0, 0, 0, -1, -2, 1, 5, 3, -3, -5, -3, 0, 5, 6, 0, -6, -5, 0, 3, 5, 3, -3, -5, -2, 1,
     3, 3, 0, -3, -2, 1, 1]

open OMA.S_oeis_a299896

private theorem lengths_valid : ∀ g ∈ histogramGroups,
    (g.1 ++ complement g.1).Perm allLengths ∧ ∀ d ∈ g.1, 0 < d := by
  decide +kernel

private theorem check_denominator :
    trim (mul multiplier denominator) = trim (applyFactors allLengths [1]) := by
  decide +kernel

private theorem check_numerator :
    trim (cleared histogramGroups) = trim (mul multiplier numerator) := by
  decide +kernel

/- Exact simplification of the complete histogram into the reduced rational function. -/
theorem histogram_identity : poly denominator * series histogramGroups = poly numerator := by
  have hD := congrArg poly check_denominator
  have hP := congrArg poly check_numerator
  simp only [poly_trim, poly_mul, poly_factors] at hD hP
  have hOne : poly [1] = 1 := by simp [poly]
  rw [hOne, mul_one] at hD
  have hH : poly multiplier ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.coeff (R := ℤ) 0) h
    rw [coeff_poly] at hc
    norm_num [multiplier, List.getD] at hc
  apply mul_left_cancel₀ hH
  rw [← mul_assoc, hD, clear_groups _ lengths_valid, hP]

/- The remaining geometric hypothesis identifies the graph sphere series with its cone
histogram. The reduced denominator and the official coefficient formula then follow. -/
theorem shell_recurrence_of_histogram
    (h : PowerSeries.mk (fun n => (coordination n : ℤ)) = series histogramGroups) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0 := by
  apply coefficients_of_series numerator denominator (fun n => (coordination n : ℤ))
  rw [h]
  exact histogram_identity

end OpenMath.A299896.GeneratingFunction

namespace OpenMath.A299896.GeneratingFunction

open ChartCount

open scoped PowerSeries

private noncomputable def admissible (ds : List ℕ) (n : ℕ) :
    Finset (Fin ds.length →₀ ℕ) := by
  classical
  exact (Finset.finsuppAntidiag Finset.univ n).filter (fun l => ∀ i, ds.get i ∣ l i)

private noncomputable def weightedEquiv (ds : List ℕ) (base n : ℕ) (hb : base ≤ n)
    (hds : ∀ d ∈ ds, 0 < d) :
    {k : Fin ds.length → ℕ // base + weight ds k = n} ≃ ↥(admissible ds (n-base)) := by
  classical
  refine
    { toFun := fun k => ⟨Finsupp.equivFunOnFinite.symm (fun i => ds.get i * k.val i), ?_⟩
      invFun := fun l => ⟨fun i => l.val i / ds.get i, ?_⟩
      left_inv := fun k => ?_
      right_inv := fun l => ?_ }
  · have hk := k.property
    unfold weight at hk
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
    · change ∑ i, ds.get i * k.val i = n-base
      omega
    · intro i
      exact Nat.dvd_mul_right _ _
  · have hl := Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t => ∀ j, ds.get j ∣ t j) from
      l.property)
    have hsum := (Finset.mem_finsuppAntidiag.mp hl.1).1
    change base + ∑ i, ds.get i * (l.val i / ds.get i) = n
    simp_rw [Nat.mul_div_cancel' (hl.2 _)]
    rw [hsum]
    omega
  · apply Subtype.ext
    funext i
    exact Nat.mul_div_cancel_left _ (hds _ (List.get_mem ds i))
  · apply Subtype.ext
    ext i
    have hl := (Finset.mem_filter.mp (show l.val ∈
      (Finset.finsuppAntidiag Finset.univ (n-base)).filter (fun t => ∀ j, ds.get j ∣ t j) from
      l.property)).2
    exact Nat.mul_div_cancel' (hl i)

theorem weighted_shell_coefficient (ds : List ℕ) (base n : ℕ)
    (hds : ∀ d ∈ ds, 0 < d) :
    (shell ds base n : ℤ) = PowerSeries.coeff n (PowerSeries.X^base * geometricProduct ds) := by
  classical
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hb : base ≤ n
  · rw [if_pos hb]
    have hprod : geometricProduct ds = ∏ i : Fin ds.length, geometric (ds.get i) := by
      rw [geometricProduct, ← Fin.prod_ofFn]
      congr 1
      exact (List.ofFn_getElem_eq_map ds geometric).symm
    rw [hprod, PowerSeries.coeff_prod]
    simp only [geometric, PowerSeries.coeff_mk, Fintype.prod_boole]
    calc
      _ = ((admissible ds (n-base)).card : ℤ) := by
        exact_mod_cast (Nat.card_congr (weightedEquiv ds base n hb hds)).trans
          (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
      _ = _ := by
        convert! (Finset.sum_boole (R := ℤ) (fun t : Fin ds.length →₀ ℕ => ∀ i, ds.get i ∣ t i)
          (Finset.finsuppAntidiag Finset.univ (n-base))).symm using 3
  · rw [if_neg hb]
    have : IsEmpty {k : Fin ds.length → ℕ // base + weight ds k = n} :=
      ⟨fun k => hb (k.property ▸ Nat.le_add_right _ _)⟩
    simp [shell]

end OpenMath.A299896.GeneratingFunction

/-! Collect the disjoint chart contributions by their lists of ray costs
and their base distances. -/
namespace OpenMath.A299896.ChartAssembly

open ChartCount GeneratingFunction

variable {A V : Type*} [Fintype A]

/- The polynomial attached to one group records its counts of base vertices. -/
theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a := by
  ext d
  rw [coeff_poly, h, map_sum]
  simp only [PowerSeries.coeff_X_pow, eq_comm (a := d), Finset.sum_boole, Finset.filter_filter]

/- Grouping the individual monomials times their geometric series gives
exactly the histogram expression with aggregated polynomial numerators. -/
theorem sum_by_histogram (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    (∑ a, (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1) =
      series gs := by
  have hlist : series gs = ∑ j : Fin gs.length, contribution (gs.get j) := by
    change (gs.map contribution).sum = _
    conv_lhs => rw [← List.ofFn_get gs, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hlist, ← Finset.sum_fiberwise Finset.univ label
    (fun a => (PowerSeries.X : Series) ^ base a * geometricProduct (gs.get (label a)).1)]
  apply Finset.sum_congr rfl
  intro j _
  rw [contribution, base_polynomial gs label base h j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [(Finset.mem_filter.mp ha).2]

/- A chart parametrization, its distance formula, and the histogram of bases
suffice to identify the sphere generating function at every coefficient. -/
theorem sphere_series_of_histogram (G : SimpleGraph V) (root : V)
    (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (e : V ≃ Σ a, (Fin (gs.get (label a)).1.length → ℕ))
    (hpos : ∀ a d, d ∈ (gs.get (label a)).1 → 0 < d)
    (hdist : ∀ x, G.edist root x =
      ↑(base (e x).1 + weight (gs.get (label (e x).1)).1 (e x).2))
    (hcount : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    PowerSeries.mk (fun n => ({x : V | G.edist root x = ↑n}.ncard : ℤ)) = series gs := by
  rw [← sum_by_histogram gs label base hcount]
  ext n
  rw [PowerSeries.coeff_mk, ncard_edist _ base G root e hpos hdist, Nat.cast_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => weighted_shell_coefficient _ _ _ (hpos a)

open OMA.S_oeis_a299896

private theorem histogram_weights_positive (j : Fin histogramGroups.length)
    (d : ℕ) (hd : d ∈ (histogramGroups.get j).1) : 0 < d := by
  have valid : ∀ i : Fin histogramGroups.length,
      (histogramGroups.get i).1.all (fun w => decide (0 < w)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (valid j) d hd)

/- The published A299896 coefficient identity follows from a parametrization
of the actual vertices, the distance formula on each chart, and the exact
finite table of chart base distances. -/
theorem recurrence_of_distance_charts (label : A → Fin histogramGroups.length) (base : A → ℕ)
    (e : Vertex ≃ Σ a, (Fin (histogramGroups.get (label a)).1.length → ℕ))
    (hdist : ∀ v, bar.edist origin v =
      ↑(base (e v).1 + weight (histogramGroups.get (label (e v).1)).1 (e v).2))
    (hcount : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0 := by
  apply shell_recurrence_of_histogram
  exact sphere_series_of_histogram bar origin histogramGroups label base e
    (fun a => histogram_weights_positive (label a)) hdist hcount

end OpenMath.A299896.ChartAssembly

#print axioms OpenMath.A299896.ChartAssembly.recurrence_of_distance_charts
