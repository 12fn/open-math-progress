import OMAStatements.S_oeis_a299896
import Mathlib

-- Source: https://github.com/Vioano/open-math-agents/blob/ed8fd5c638ca11686a8a6fd194eb06e3da72e667/proofs/oeis-a299896.lean
-- Finite scans are factored through checked packed point lists.

namespace OpenMath.A299896.ChartCount

def weight (ds : List ℕ) (k : Fin ds.length → ℕ) : ℕ :=
  ∑ i, ds.get i * k i

noncomputable def shell (ds : List ℕ) (base n : ℕ) : ℕ :=
  Nat.card {k : Fin ds.length → ℕ // base + weight ds k = n}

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

def sphereEquiv (e : V ≃ Σ a, (Fin (ds a).length → ℕ)) (distance : V → ℕ)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V // distance x = n} ≃
      Σ a, {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
  (e.subtypeEquiv (q := fun y => base y.1 + weight (ds y.1) y.2 = n)
    (fun x => by rw [h x])).trans
    (sigmaFiber (fun a => Fin (ds a).length → ℕ) (fun a k => base a + weight (ds a) k = n))

theorem ncard_sphere [Fintype A] (e : V ≃ Σ a, (Fin (ds a).length → ℕ))
    (distance : V → ℕ) (hpos : ∀ a d, d ∈ ds a → 0 < d)
    (h : ∀ x, distance x = base (e x).1 + weight (ds (e x).1) (e x).2) (n : ℕ) :
    {x : V | distance x = n}.ncard = ∑ a, shell (ds a) (base a) n := by
  let _ : ∀ a, Finite {k : Fin (ds a).length → ℕ // base a + weight (ds a) k = n} :=
    fun a => finiteShell _ _ _ (hpos a)
  change Nat.card {x : V // distance x = n} = _
  exact (Nat.card_congr (sphereEquiv ds base e distance h n)).trans Nat.card_sigma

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

theorem coefficients_of_series (p q : List ℤ) (a : ℕ → ℤ)
    (h : poly q * PowerSeries.mk a = poly p) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), q.getD j 0 * a (n-j)) = p.getD n 0 := by
  have h' := congrArg (PowerSeries.coeff (R := ℤ) n) h
  rw [PowerSeries.coeff_mul] at h'
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (poly q) * PowerSeries.coeff j (PowerSeries.mk a)) n] at h'
  simpa only [coeff_poly, PowerSeries.coeff_mk] using h'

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

namespace OpenMath.A299896.ChartAssembly

open ChartCount GeneratingFunction

variable {A V : Type*} [Fintype A]

theorem base_polynomial (gs : List Group) (label : A → Fin gs.length) (base : A → ℕ)
    (h : ∀ j d, (gs.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a => label a = j ∧ base a = d)).card) (j : Fin gs.length) :
    poly (gs.get j).2 =
      ∑ a ∈ Finset.univ.filter (fun a => label a = j), (PowerSeries.X : Series) ^ base a := by
  ext d
  rw [coeff_poly, h, map_sum]
  simp only [PowerSeries.coeff_X_pow, eq_comm (a := d), Finset.sum_boole, Finset.filter_filter]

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

namespace OpenMath.A299896

variable {I C P S : Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]

structure ConeRows (I C P : Type*) [Fintype I] [DecidableEq I] [AddCommGroup P] where
  ray : I → P
  active : C → Finset I
  row : C → I → P →+ ℚ
  inactive : ∀ c i, i ∉ active c → row c i = 0
  dual : ∀ c i, i ∈ active c → ∀ j, row c j (ray i) = if i = j then 1 else 0
  chart : P → C
  covers : ∀ p i, 0 ≤ row (chart p) i p

structure RationalFan (I C P : Type*) [Fintype I] [DecidableEq I] [AddCommGroup P]
    extends ConeRows I C P where
  agree : ∀ c d p, (∀ i, 0 ≤ row c i p) → (∀ i, 0 ≤ row d i p) →
    ∀ i, row c i p = row d i p

namespace ConeRows

variable (F : ConeRows I C P)

def RowExpansion : Prop := ∀ c d i p, F.row d i p =
  ∑ j ∈ F.active c, F.row c j p * F.row d i (F.ray j)

abbrev Lattice3 := ℤ × ℤ × ℤ

def axis : Fin 3 → Lattice3 := ![(1,0,0), (0,1,0), (0,0,1)]

private theorem lattice3_ext {f g : Lattice3 →+ ℚ}
    (h : ∀ j, f (axis j) = g (axis j)) (p : Lattice3) : f p = g p := by
  obtain ⟨x,y,z⟩ := p
  have he : (x,y,z) = x • axis 0 + y • axis 1 + z • axis 2 := by
    ext <;> simp [axis]
  rw [he]
  simp only [map_add, map_zsmul, h]

theorem rowExpansion_of_axes (F : ConeRows I C Lattice3)
    (check : ∀ c d i a, F.row d i (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * F.row d i (F.ray j)) :
    F.RowExpansion := by
  intro c d i p
  let r : Lattice3 →+ ℚ := ∑ j ∈ F.active c, F.row d i (F.ray j) • F.row c j
  have hr (q : Lattice3) : r q = ∑ j ∈ F.active c, F.row c j q * F.row d i (F.ray j) := by
    simp [r, mul_comm]
  exact (lattice3_ext (f := F.row d i) (g := r) (fun a => (check c d i a).trans (hr _).symm) p).trans
    (hr p)

def entry (k : Fin 3) (p : Lattice3) : ℚ := ![(p.1 : ℚ), (p.2.1 : ℚ), (p.2.2 : ℚ)] k

private theorem eval_on_axes (f : Lattice3 →+ ℚ) (p : Lattice3) :
    f p = ∑ k, entry k p * f (axis k) := by
  obtain ⟨x,y,z⟩ := p
  have he : (x,y,z) = x • axis 0 + y • axis 1 + z • axis 2 := by
    ext <;> simp [axis]
  conv_lhs => rw [he]
  simp only [map_add, map_zsmul]
  simp [Fin.sum_univ_three, entry, zsmul_eq_mul]

theorem rowExpansion_of_inverse (F : ConeRows I C Lattice3)
    (check : ∀ c a k, entry k (axis a) =
      ∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) :
    F.RowExpansion := by
  apply F.rowExpansion_of_axes
  intro c d i a
  let f := F.row d i
  change f (axis a) = ∑ j ∈ F.active c, F.row c j (axis a) * f (F.ray j)
  calc
    f (axis a) = ∑ k, entry k (axis a) * f (axis k) := eval_on_axes f _
    _ = ∑ k, (∑ j ∈ F.active c, F.row c j (axis a) * entry k (F.ray j)) * f (axis k) := by
      simp_rw [← check c a]
    _ = ∑ j ∈ F.active c, F.row c j (axis a) * (∑ k, entry k (F.ray j) * f (axis k)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ j ∈ F.active c, F.row c j (axis a) * f (F.ray j) := by simp_rw [← eval_on_axes]

def Sandwiches : Prop := ∀ c d i, ∃ k : C,
  (∀ j ∈ F.active c, F.row c i (F.ray j) ≤ F.row k i (F.ray j)) ∧
  (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ F.row d i (F.ray j))

theorem sandwiches_of_active
    (check : ∀ c i, i ∈ F.active c → ∀ d, ∃ k : C,
      (∀ j ∈ F.active c, (if j = i then (1 : ℚ) else 0) ≤ F.row k i (F.ray j)) ∧
      (∀ j ∈ F.active d, F.row k i (F.ray j) ≤ (if j = i then (1 : ℚ) else 0))) :
    F.Sandwiches := by
  intro c d i
  by_cases hi : i ∈ F.active c
  · obtain ⟨k, hc, hd⟩ := check c i hi d
    exact ⟨k, fun j hj => (F.dual c j hj i) ▸ hc j hj,
      fun j hj => (F.dual d j hj i) ▸ hd j hj⟩
  · refine ⟨c, fun _ _ => le_rfl, ?_⟩
    intro j hj
    rw [F.inactive c i hi, F.dual d j hj i]
    split_ifs <;> norm_num

theorem compare_on_cone (expand : F.RowExpansion) {c d k : C} {i : I} {p : P}
    (hp : ∀ j, 0 ≤ F.row c j p)
    (hr : ∀ j ∈ F.active c, F.row d i (F.ray j) ≤ F.row k i (F.ray j)) :
    F.row d i p ≤ F.row k i p := by
  rw [expand c d i p, expand c k i p]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hr j hj) (hp j)

theorem sandwich_endpoints (expand : F.RowExpansion) (sand : F.Sandwiches)
    {c d : C} {p q : P} (hp : ∀ j, 0 ≤ F.row c j p) (hq : ∀ j, 0 ≤ F.row d j q)
    (i : I) : ∃ k : C, F.row c i p ≤ F.row k i p ∧ F.row k i q ≤ F.row d i q := by
  obtain ⟨k, hc, hd⟩ := sand c d i
  exact ⟨k, F.compare_on_cone expand hp hc, F.compare_on_cone expand hq hd⟩

def toFan (expand : F.RowExpansion) (sand : F.Sandwiches) : RationalFan I C P where
  toConeRows := F
  agree c d p hc hd i := by
    obtain ⟨_, a, b⟩ := F.sandwich_endpoints expand sand hc hd i
    obtain ⟨_, a', b'⟩ := F.sandwich_endpoints expand sand hd hc i
    exact le_antisymm (a.trans b) (a'.trans b')

theorem edge_drop_le (expand : F.RowExpansion) (sand : F.Sandwiches)
    (p q : P) (i : I) (δ : ℚ) (grad : ∀ k, F.row k i (p - q) ≤ δ) :
    F.row (F.chart p) i p - F.row (F.chart q) i q ≤ δ := by
  obtain ⟨k, a, b⟩ := F.sandwich_endpoints expand sand (F.covers p) (F.covers q) i
  have hk := grad k
  rw [map_sub] at hk
  linarith

end ConeRows

namespace RationalFan

variable (F : RationalFan I C P)

def coord (p : P) (i : I) : ℚ := F.row (F.chart p) i p

theorem coord_eq_row {c : C} {p : P} (hin : ∀ j, 0 ≤ F.row c j p) (i : I) :
    F.coord p i = F.row c i p := F.agree _ _ p (F.covers p) hin i

@[simp] theorem coord_zero (i : I) : F.coord 0 i = 0 := by simp [coord]

theorem coord_sub_ray {p : P} {i : I} (h : 1 ≤ F.coord p i) (j : I) :
    F.coord (p - F.ray i) j = F.coord p j - (if i = j then 1 else 0) := by
  let c := F.chart p
  have pos : 0 < F.row c i p := by change 0 < F.coord p i; linarith
  have mem : i ∈ F.active c := by
    by_contra hi
    rw [F.inactive c i hi] at pos
    simp at pos
  have ex (k : I) : F.row c k (p - F.ray i) =
      F.coord p k - (if i = k then 1 else 0) := by
    rw [map_sub, F.dual c i mem]; rfl
  apply (F.coord_eq_row (c := c) ?_ j).trans (ex j)
  intro k
  rw [ex]
  split_ifs with hk
  · subst k; linarith
  · simpa [coord] using F.covers p k

def excess (K : ℕ) (p : P) (i : I) : ℕ := ⌈F.coord p i⌉₊ - K

def anchor (K : ℕ) (p : P) : P := p - ∑ i, F.excess K p i • F.ray i

def value (K : ℕ) (cost : I → ℕ) (base : S → P → ℕ) (s : S) (p : P) : ℕ :=
  base s (F.anchor K p) + ∑ i, F.excess K p i * cost i

def rank (p : P) : ℕ := ∑ i, ⌈F.coord p i⌉₊

private theorem succ_ceil {p : P} {i : I} (h : 1 ≤ F.coord p i)
    (j : I) : ⌈F.coord p j⌉₊ = ⌈F.coord (p - F.ray i) j⌉₊ + (if i = j then 1 else 0) := by
  rw [F.coord_sub_ray h]
  split_ifs with hj
  · subst j
    have hc : 0 < ⌈F.coord p i⌉₊ := Nat.lt_ceil.mpr (by norm_num; linarith)
    rw [Nat.ceil_sub_one]; omega
  · simp

theorem excess_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i)
    (j : I) : F.excess K p j = F.excess K (p - F.ray i) j + (if i = j then 1 else 0) := by
  have h' := F.succ_ceil h₁ j
  unfold excess
  split_ifs at * with hj
  · subst j
    have hc : K < ⌈F.coord p i⌉₊ := Nat.lt_ceil.mpr (by linarith)
    omega
  · omega

theorem anchor_sub_ray {K : ℕ} {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i) :
    F.anchor K (p - F.ray i) = F.anchor K p := by
  unfold anchor
  conv_rhs => enter [2, 2, j]; rw [F.excess_sub_ray h₁ h j, add_nsmul]
  rw [Finset.sum_add_distrib]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  abel

theorem value_sub_ray {K : ℕ} (cost : I → ℕ) (base : S → P → ℕ) (s : S)
    {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) (h : (K : ℚ) < F.coord p i) :
    F.value K cost base s p = F.value K cost base s (p - F.ray i) + cost i := by
  unfold value
  rw [F.anchor_sub_ray h₁ h]
  conv_lhs => enter [2, 2, j]; rw [F.excess_sub_ray h₁ h j, add_mul]
  rw [Finset.sum_add_distrib]
  simp [ite_mul, add_assoc]

theorem rank_sub_ray {p : P} {i : I} (h₁ : 1 ≤ F.coord p i) :
    F.rank (p - F.ray i) < F.rank p := by
  unfold rank
  conv_rhs => enter [2, j]; rw [F.succ_ceil h₁ j]
  rw [Finset.sum_add_distrib]
  simp

def core (K : ℕ) (δ : I → ℚ) (p : P) : Prop :=
  ∀ i, F.coord p i ≤ K + (1 : ℚ) + δ i

def coreAt (L : ℕ) (δ : I → ℚ) (p : P) : Prop :=
  ∀ i, F.coord p i ≤ (L : ℚ) + δ i

def shift (v : P) : S × P ≃ S × P where
  toFun x := (x.1, x.2 - v)
  invFun x := (x.1, x.2 + v)
  left_inv x := by simp
  right_inv x := by simp

theorem periodic_fromRel (R : S → S → P → Prop) (x y : S × P) (v : P) :
    (SimpleGraph.fromRel fun a b : S × P => R a.1 b.1 (b.2 - a.2)).Adj x y ↔
    (SimpleGraph.fromRel fun a b : S × P => R a.1 b.1 (b.2 - a.2)).Adj
      (shift v x) (shift v y) := by
  simp only [SimpleGraph.fromRel_adj]
  change _ ↔ _ ∧ (R x.1 y.1 (y.2 - v - (x.2 - v)) ∨ R y.1 x.1 (x.2 - v - (y.2 - v)))
  have cancel (a b : P) : a - v - (b - v) = a - b := by abel
  have neq : (shift v x ≠ shift v y) ↔ x ≠ y := not_congr (shift v).injective.eq_iff
  rw [cancel, cancel, neq]

theorem reduce_outside_coreAt (G : SimpleGraph (S × P)) (s₀ : S) (K L : ℕ) (hK : K ≤ L) (hL : 1 ≤ L)
    (δ : I → ℚ) (hδ : ∀ i, 0 ≤ δ i) (cost : I → ℕ) (base : S → P → ℕ)
    (periodic : ∀ x y : S × P, ∀ v : P, G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation : ∀ x y : S × P, G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x : S × P) (outside : ¬ F.coreAt L δ x.2) :
    ∃ (T : S × P ≃ S × P) (k : ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀, 0) ∧
      F.value K cost base x.1 x.2 = F.value K cost base (T x).1 (T x).2 + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y, G.Adj x y →
        F.value K cost base y.1 y.2 = F.value K cost base (T y).1 (T y).2 + k) := by
  unfold coreAt at outside
  push Not at outside
  obtain ⟨i, hi⟩ := outside
  have hK' : (K : ℚ) ≤ L := by exact_mod_cast hK
  have hL' : (1 : ℚ) ≤ L := by exact_mod_cast hL
  have hlarge : (L : ℚ) < F.coord x.2 i := by have := hδ i; linarith
  have h₁ : 1 ≤ F.coord x.2 i := hL'.trans hlarge.le
  refine ⟨shift (F.ray i), cost i, F.rank_sub_ray h₁, ?_,
    F.value_sub_ray cost base x.1 h₁ (hK'.trans_lt hlarge), fun y => periodic x y (F.ray i), ?_⟩
  · intro hr
    have hz : x.2 - F.ray i = 0 := congrArg Prod.snd hr
    have hc := F.coord_sub_ray h₁ i
    rw [hz, F.coord_zero] at hc
    simp only [if_true] at hc
    linarith
  · intro y adj
    have hy : (L : ℚ) < F.coord y.2 i := by have := variation x y adj i; linarith
    exact F.value_sub_ray cost base y.1 (hL'.trans hy.le) (hK'.trans_lt hy)

theorem reduce_outside_core (G : SimpleGraph (S × P)) (s₀ : S) (K : ℕ)
    (δ : I → ℚ) (hδ : ∀ i, 0 ≤ δ i) (cost : I → ℕ) (base : S → P → ℕ)
    (periodic : ∀ x y : S × P, ∀ v : P, G.Adj x y ↔ G.Adj (shift v x) (shift v y))
    (variation : ∀ x y : S × P, G.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ δ i)
    (x : S × P) (outside : ¬ F.core K δ x.2) :
    ∃ (T : S × P ≃ S × P) (k : ℕ),
      F.rank (T x).2 < F.rank x.2 ∧ T x ≠ (s₀, 0) ∧
      F.value K cost base x.1 x.2 = F.value K cost base (T x).1 (T x).2 + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (T x) (T y)) ∧
      (∀ y, G.Adj x y →
        F.value K cost base y.1 y.2 = F.value K cost base (T y).1 (T y).2 + k) := by
  apply F.reduce_outside_coreAt G s₀ K (K+1) (by omega) (by omega) δ hδ cost base periodic variation x
  simpa only [coreAt, core, Nat.cast_add, Nat.cast_one] using outside

end RationalFan

end OpenMath.A299896

namespace OpenMath.A299896.RationalFan

variable {I C P S : Type*} [Fintype I] [DecidableEq I] [AddCommGroup P]
variable (F : RationalFan I C P)

abbrev AnchorCell := {p : P // ∀ i, F.coord p i ≤ 2}

abbrev Free (a : F.AnchorCell) := {i : I // 1 < F.coord a.val i}

private theorem clip (x : ℚ) (hn : 0 ≤ x) :
    0 ≤ x - (↑(⌈x⌉₊ - 2) : ℚ) ∧ x - (↑(⌈x⌉₊ - 2) : ℚ) ≤ 2 ∧
      (0 < ⌈x⌉₊ - 2 → 1 < x - (↑(⌈x⌉₊ - 2) : ℚ)) := by
  have lo := Nat.le_ceil x
  have hi := Nat.ceil_lt_add_one hn
  by_cases h : ⌈x⌉₊ ≤ 2
  · have hx : x ≤ 2 := by exact_mod_cast Nat.ceil_le.mp h
    simp [Nat.sub_eq_zero_of_le h, hn, hx]
  · rw [Nat.cast_sub (by omega : 2 ≤ ⌈x⌉₊)]
    push_cast
    constructor
    · linarith
    constructor
    · linarith
    · intro _
      linarith

private theorem active_of_pos {p : P} {i : I} (hp : 0 < F.coord p i) : i ∈ F.active (F.chart p) := by
  by_contra hh
  rw [coord, F.inactive _ _ hh] at hp
  simp at hp

private theorem row_steps (c : C) (steps : I → ℕ) (valid : ∀ i, steps i ≠ 0 → i ∈ F.active c)
    (j : I) : F.row c j (∑ i, steps i • F.ray i) = (steps j : ℚ) := by
  rw [map_sum]
  have each (i : I) : F.row c j (steps i • F.ray i) = if i=j then (steps i : ℚ) else 0 := by
    by_cases hz : steps i=0
    · simp [hz]
    · simp only [map_nsmul, F.dual c i (valid i hz) j]
      split_ifs <;> simp
  simp_rw [each]
  simp

theorem coord_anchor_two (p : P) (i : I) :
    F.coord (F.anchor 2 p) i = F.coord p i - ↑(F.excess 2 p i) := by
  have ok (j : I) (hj : F.excess 2 p j ≠ 0) : j ∈ F.active (F.chart p) := by
    apply F.active_of_pos
    have hs : 0 < ⌈F.coord p j⌉₊ := by unfold excess at hj; omega
    exact Nat.ceil_pos.mp hs
  have hrow (j : I) : F.row (F.chart p) j (F.anchor 2 p) =
      F.coord p j - ↑(F.excess 2 p j) := by
    rw [anchor, map_sub, F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c := F.chart p) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact (clip _ (F.covers p j)).1

def cell (p : P) : F.AnchorCell :=
  ⟨F.anchor 2 p, fun i => by rw [F.coord_anchor_two]; exact (clip _ (F.covers p i)).2.1⟩

theorem excess_free {p : P} {i : I} (hi : F.excess 2 p i ≠ 0) : 1 < F.coord (F.cell p).val i := by
  change 1 < F.coord (F.anchor 2 p) i
  rw [F.coord_anchor_two]
  exact (clip _ (F.covers p i)).2.2 (Nat.pos_of_ne_zero hi)

noncomputable def spread (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) : ℕ :=
  if h : 1 < F.coord a.val i then k ⟨i,h⟩ else 0

noncomputable def lift (a : F.AnchorCell) (k : F.Free a → ℕ) : P :=
  a.val + ∑ i, F.spread a k i • F.ray i

theorem coord_lift (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) :
    F.coord (F.lift a k) i = F.coord a.val i + ↑(F.spread a k i) := by
  have ok (j : I) (hj : F.spread a k j ≠ 0) : j ∈ F.active (F.chart a.val) := by
    unfold spread at hj
    split at hj <;> rename_i hh
    · apply F.active_of_pos; linarith
    · contradiction
  have hrow (j : I) : F.row (F.chart a.val) j (F.lift a k) =
      F.coord a.val j + ↑(F.spread a k j) := by
    rw [lift, map_add, F.row_steps _ _ ok]; rfl
  refine (F.coord_eq_row (c := F.chart a.val) ?_ i).trans (hrow i)
  intro j
  rw [hrow]
  exact add_nonneg (F.covers a.val j) (Nat.cast_nonneg _)

theorem excess_lift (a : F.AnchorCell) (k : F.Free a → ℕ) (i : I) :
    F.excess 2 (F.lift a k) i = F.spread a k i := by
  have nonneg : 0 ≤ F.coord a.val i := F.covers a.val i
  rw [excess, F.coord_lift, Nat.ceil_add_natCast nonneg]
  have hi : ⌈F.coord a.val i⌉₊ ≤ 2 := Nat.ceil_le.mpr (by exact_mod_cast a.property i)
  by_cases hf : 1 < F.coord a.val i
  · have hb : 1 < ⌈F.coord a.val i⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hf)
    omega
  · simp [spread, hf, Nat.sub_eq_zero_of_le hi]

theorem cell_lift (a : F.AnchorCell) (k : F.Free a → ℕ) : F.cell (F.lift a k) = a := by
  apply Subtype.ext
  change F.lift a k - ∑ i, F.excess 2 (F.lift a k) i • F.ray i = _
  simp_rw [F.excess_lift]
  simp [lift]

private theorem congr_free_val {a b : F.AnchorCell} (e : a = b) {i : F.Free a} {j : F.Free b}
    (h : HEq i j) : i.val = j.val := by
  subst b
  exact congrArg Subtype.val (eq_of_heq h)

noncomputable def chartEquiv : P ≃ Σ a : F.AnchorCell, (F.Free a → ℕ) where
  toFun p := ⟨F.cell p, fun i => F.excess 2 p i.val⟩
  invFun y := F.lift y.1 y.2
  left_inv p := by
    change F.anchor 2 p + ∑ i, F.spread (F.cell p) _ i • F.ray i = p
    have hs (i : I) : F.spread (F.cell p) (fun j => F.excess 2 p j.val) i = F.excess 2 p i := by
      by_cases h : 1 < F.coord (F.cell p).val i
      · simp [spread,h]
      · have hz : F.excess 2 p i = 0 := by by_contra hh; exact h (F.excess_free hh)
        simp [spread,h,hz]
    simp_rw [hs]
    simp [anchor]
  right_inv := by
    rintro ⟨a,k⟩
    have he := F.cell_lift a k
    apply Sigma.ext he
    apply Function.hfunext
    · exact congrArg (fun b => F.Free b) he
    · intro i j hij
      have hv : i.val = j.val := F.congr_free_val he hij
      apply heq_of_eq
      change F.excess 2 (F.lift a k) i.val = k j
      rw [hv, F.excess_lift]
      rw [spread, dif_pos j.property]

private def packLabel {A B : Type*} (f : A → Type*) :
    B × (Σ a, f a) ≃ Σ ab : B × A, f ab.2 where
  toFun x := ⟨(x.1,x.2.1),x.2.2⟩
  invFun x := (x.1.1,⟨x.1.2,x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def labeled (ds : S × F.AnchorCell → List ℕ)
    (axes : ∀ a, Fin (ds a).length ≃ F.Free a.2) :
    S × P ≃ Σ a, (Fin (ds a).length → ℕ) :=
  ((Equiv.refl S).prodCongr F.chartEquiv).trans <|
    (packLabel (fun a : F.AnchorCell => F.Free a → ℕ)).trans <|
      Equiv.sigmaCongrRight (fun a => (axes a).symm.arrowCongr (Equiv.refl ℕ))

theorem value_eq_weight (cost : I → ℕ) (base : S → P → ℕ)
    (ds : S × F.AnchorCell → List ℕ) (axes : ∀ a, Fin (ds a).length ≃ F.Free a.2)
    (hcost : ∀ a j, cost (axes a j).val = (ds a).get j) (x : S × P) :
    F.value 2 cost base x.1 x.2 =
      base (F.labeled ds axes x).1.1 (F.labeled ds axes x).1.2.val +
      ChartCount.weight (ds (F.labeled ds axes x).1) (F.labeled ds axes x).2 := by
  let a : S × F.AnchorCell := (x.1, F.cell x.2)
  let f : I → ℕ := fun i => F.excess 2 x.2 i * cost i
  let p : I → Prop := fun i => 1 < F.coord (F.cell x.2).val i
  classical
  have hs : ∑ i, f i = ∑ i ∈ Finset.univ.filter p, f i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hh : F.excess 2 x.2 i = 0 := by
      by_contra bad
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,F.excess_free bad⟩)
    simp [f,hh]
  have hf : ∑ i ∈ Finset.univ.filter p, f i = ∑ i : F.Free a.2, f i.val :=
    Finset.sum_subtype _ (by intro i; simp [p, a]) f
  change _ + ∑ i, f i = _ + ∑ j : Fin (ds a).length, (ds a).get j * F.excess 2 x.2 (axes a j).val
  congr 1
  rw [hs,hf,←(axes a).sum_comp (fun j => f j.val)]
  exact Finset.sum_congr rfl fun j _ => by simp [f,hcost,mul_comm]

end OpenMath.A299896.RationalFan

namespace OpenMath.A299896.BarData

abbrev Vec := ℤ × ℤ × ℤ
abbrev Three (α : Type) := α × α × α

def pick {α : Type} (data : Three α) (j : Fin 3) : α :=
  if j.val = 0 then data.1 else if j.val = 1 then data.2.1 else data.2.2

def dot (a b : Vec) : ℤ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

structure RayEntry where
  vector : Vec
  cost : ℕ
  delta : ℕ
  deriving Inhabited

structure ConeEntry where
  rays : Three (Fin 66)
  rows : Three Vec
  support : Vec
  
  facets : Three (Fin 128 × ℕ × ℕ)
  deriving Inhabited

def rayTable : Array RayEntry := #[
  ⟨(-4, 1, 1), 26, 1⟩,
  ⟨(-4, 1, 3), 26, 1⟩,
  ⟨(-4, 3, 1), 26, 1⟩,
  ⟨(-4, 3, 3), 26, 1⟩,
  ⟨(-2, -1, -1), 26, 1⟩,
  ⟨(-2, -1, 3), 26, 1⟩,
  ⟨(-2, 0, 1), 14, 2⟩,
  ⟨(-2, 1, 0), 14, 2⟩,
  ⟨(-2, 1, 1), 12, 2⟩,
  ⟨(-2, 1, 2), 14, 2⟩,
  ⟨(-2, 2, 1), 14, 2⟩,
  ⟨(-2, 3, -1), 26, 1⟩,
  ⟨(-2, 3, 3), 26, 1⟩,
  ⟨(-1, -1, 0), 14, 2⟩,
  ⟨(-1, -1, 1), 14, 1⟩,
  ⟨(-1, 0, -1), 14, 2⟩,
  ⟨(-1, 0, 0), 8, 3⟩,
  ⟨(-1, 0, 1), 8, 3⟩,
  ⟨(-1, 0, 2), 14, 1⟩,
  ⟨(-1, 1, -1), 14, 1⟩,
  ⟨(-1, 1, 0), 8, 3⟩,
  ⟨(-1, 1, 1), 8, 3⟩,
  ⟨(-1, 1, 2), 14, 2⟩,
  ⟨(-1, 2, 0), 14, 1⟩,
  ⟨(-1, 2, 1), 14, 2⟩,
  ⟨(0, -3, -1), 26, 1⟩,
  ⟨(0, -3, 1), 26, 1⟩,
  ⟨(0, -1, -3), 26, 1⟩,
  ⟨(0, -1, -1), 12, 2⟩,
  ⟨(0, -1, 0), 8, 3⟩,
  ⟨(0, -1, 1), 12, 2⟩,
  ⟨(0, -1, 3), 26, 1⟩,
  ⟨(0, 0, -1), 8, 3⟩,
  ⟨(0, 0, 1), 8, 3⟩,
  ⟨(0, 1, -3), 26, 1⟩,
  ⟨(0, 1, -1), 12, 2⟩,
  ⟨(0, 1, 0), 8, 3⟩,
  ⟨(0, 1, 1), 12, 2⟩,
  ⟨(0, 1, 3), 26, 1⟩,
  ⟨(0, 3, -1), 26, 1⟩,
  ⟨(0, 3, 1), 26, 1⟩,
  ⟨(1, -2, -1), 14, 2⟩,
  ⟨(1, -2, 0), 14, 1⟩,
  ⟨(1, -1, -2), 14, 2⟩,
  ⟨(1, -1, -1), 8, 3⟩,
  ⟨(1, -1, 0), 8, 3⟩,
  ⟨(1, -1, 1), 14, 1⟩,
  ⟨(1, 0, -2), 14, 2⟩,
  ⟨(1, 0, -1), 8, 3⟩,
  ⟨(1, 0, 0), 8, 3⟩,
  ⟨(1, 0, 1), 14, 2⟩,
  ⟨(1, 1, -1), 14, 2⟩,
  ⟨(1, 1, 0), 14, 1⟩,
  ⟨(2, -3, -3), 26, 1⟩,
  ⟨(2, -3, 1), 26, 1⟩,
  ⟨(2, -2, -1), 14, 2⟩,
  ⟨(2, -1, -2), 14, 2⟩,
  ⟨(2, -1, -1), 12, 2⟩,
  ⟨(2, -1, 0), 14, 2⟩,
  ⟨(2, 0, -1), 14, 2⟩,
  ⟨(2, 1, -3), 26, 1⟩,
  ⟨(2, 1, 1), 26, 1⟩,
  ⟨(4, -3, -3), 26, 1⟩,
  ⟨(4, -3, -1), 26, 1⟩,
  ⟨(4, -1, -3), 26, 1⟩,
  ⟨(4, -1, -1), 26, 1⟩]

def coneTable : Array ConeEntry := #[
  ⟨(44, 55, 41), ((0, 4, -8), (4, 0, 4), (-4, -4, 0)), (0, -1504, -494), ((57, 245, 4), (4, 126, 1), (3, 126, 1))⟩,
  ⟨(15, 7, 19), ((-2, -4, -2), (-2, 0, 2), (2, 4, -2)), (-1753, -4, -1749), ((66, 249, 2), (2, 249, 2), (26, 245, 2))⟩,
  ⟨(15, 19, 32), ((-4, -4, 0), (0, 4, 0), (4, 0, -4)), (-1504, -4, -1998), ((62, 128, 1), (8, 125, 1), (1, 249, 4))⟩,
  ⟨(62, 55, 44), ((4, 4, 0), (0, -4, 4), (-12, -8, -8)), (504, -1000, -494), ((0, 126, 1), (61, 253, 2), (53, 247, 4))⟩,
  ⟨(53, 44, 41), ((-4, 0, -4), (12, 4, 4), (0, -4, 4)), (-504, -1504, -998), ((0, 126, 1), (40, 247, 4), (5, 253, 2))⟩,
  ⟨(53, 43, 44), ((-4, -4, 0), (0, 4, -4), (12, 4, 4)), (-504, -998, -1504), ((60, 126, 1), (4, 253, 2), (49, 247, 4))⟩,
  ⟨(3, 21, 10), ((-4, -4, 0), (12, 8, 8), (0, 4, -4)), (-504, 996, 498), ((74, 127, 1), (44, 249, 4), (45, 249, 2))⟩,
  ⟨(27, 32, 43), ((-4, -4, 0), (4, 12, -4), (4, 0, 0)), (-998, -504, -1998), ((9, 126, 1), (49, 247, 4), (8, 253, 2))⟩,
  ⟨(27, 15, 32), ((0, -4, 0), (-4, 0, 0), (4, 12, -4)), (-1504, -504, -1998), ((2, 125, 1), (7, 253, 2), (51, 247, 4))⟩,
  ⟨(47, 43, 32), ((4, 4, 0), (0, -4, 0), (-8, 0, -4)), (-494, 0, -1998), ((7, 126, 1), (20, 127, 1), (19, 247, 4))⟩,
  ⟨(46, 50, 33), ((0, -4, 0), (4, 4, 0), (-4, 0, 4)), (1504, 4, 1998), ((38, 125, 1), (29, 128, 1), (11, 249, 4))⟩,
  ⟨(46, 58, 50), ((-2, -4, 2), (2, 0, -2), (2, 4, 2)), (1753, 4, 1749), ((58, 245, 2), (10, 249, 2), (13, 249, 2))⟩,
  ⟨(46, 54, 45), ((4, 4, 4), (-4, -4, 0), (8, 4, -4)), (996, -1002, 1500), ((15, 249, 2), (13, 127, 1), (112, 62, 1))⟩,
  ⟨(46, 45, 58), ((0, 0, 4), (-4, -8, -4), (4, 4, 0)), (1504, -494, 1500), ((56, 125, 1), (11, 249, 4), (12, 127, 1))⟩,
  ⟨(63, 45, 55), ((4, 4, 0), (-4, -8, 8), (-4, -4, -4)), (998, -1000, 494), ((16, 125, 1), (53, 247, 4), (56, 253, 2))⟩,
  ⟨(42, 45, 54), ((-4, -4, -4), (8, 4, -4), (0, 0, 4)), (498, -1500, 1002), ((12, 249, 2), (117, 62, 1), (16, 127, 1))⟩,
  ⟨(42, 55, 45), ((-4, -4, 0), (0, 0, -4), (8, 4, 8)), (498, -1500, 494), ((14, 125, 1), (15, 127, 1), (57, 249, 4))⟩,
  ⟨(49, 58, 65), ((4, 8, 8), (0, -4, 4), (0, 0, -4)), (1998, 494, 1000), ((54, 247, 4), (79, 253, 2), (58, 126, 1))⟩,
  ⟨(52, 61, 49), ((0, 4, -4), (0, 0, 4), (4, -4, -4)), (1998, 1500, 1006), ((59, 249, 2), (80, 128, 1), (64, 62, 1))⟩,
  ⟨(56, 43, 47), ((4, 0, 2), (-4, -4, -2), (0, 4, -2)), (0, 0, -1751), ((9, 247, 2), (21, 247, 2), (60, 247, 2))⟩,
  ⟨(34, 47, 32), ((0, 4, 0), (4, 0, 0), (-8, -12, -4)), (-494, 508, -1998), ((9, 127, 1), (62, 249, 2), (90, 123, 2))⟩,
  ⟨(48, 56, 47), ((8, 8, 4), (0, -4, 0), (-4, 0, -4)), (494, 494, -1504), ((19, 247, 4), (34, 126, 1), (107, 126, 1))⟩,
  ⟨(20, 2, 10), ((4, 8, -8), (-4, -4, 0), (4, 4, 4)), (-1002, 996, -498), ((44, 249, 4), (67, 126, 1), (65, 251, 2))⟩,
  ⟨(11, 19, 20), ((4, 4, 0), (-4, -4, -4), (-8, -4, 4)), (-992, 1006, -1500), ((66, 128, 1), (68, 247, 2), (83, 62, 1))⟩,
  ⟨(36, 40, 52), ((-4, 4, -12), (0, 0, 4), (4, 0, 0)), (1500, 1998, 508), ((63, 62, 1), (28, 128, 1), (32, 249, 2))⟩,
  ⟨(36, 39, 23), ((8, 4, 12), (0, 0, -4), (-4, 0, 0)), (498, 1998, -508), ((85, 62, 1), (31, 128, 1), (27, 249, 2))⟩,
  ⟨(16, 7, 15), ((-4, -8, 4), (0, 4, 0), (0, 0, -4)), (-1998, -494, -1504), ((1, 245, 4), (69, 126, 1), (98, 126, 1))⟩,
  ⟨(51, 39, 36), ((4, 0, 0), (-4, 0, -4), (8, 4, 12)), (996, 1998, -508), ((25, 249, 2), (28, 126, 1), (88, 123, 2))⟩,
  ⟨(51, 36, 52), ((0, 0, -4), (-4, 4, 0), (4, 0, 4)), (1500, 1998, -4), ((24, 128, 1), (81, 249, 4), (27, 126, 1))⟩,
  ⟨(31, 46, 33), ((-4, -4, 0), (4, 0, 0), (8, 12, 4)), (992, -508, 1998), ((10, 128, 1), (92, 247, 2), (113, 123, 2))⟩,
  ⟨(24, 23, 10), ((4, 2, 4), (0, 2, -4), (-4, -2, 0)), (4, 1751, 4), ((67, 251, 2), (74, 247, 2), (31, 247, 2))⟩,
  ⟨(24, 36, 23), ((0, 0, 4), (8, 4, 0), (-4, 0, -4)), (498, 1998, 4), ((25, 128, 1), (30, 247, 4), (32, 126, 1))⟩,
  ⟨(24, 40, 36), ((-4, 0, 0), (4, 0, 4), (-4, 4, -12)), (1002, 1998, 508), ((24, 249, 2), (31, 126, 1), (122, 123, 2))⟩,
  ⟨(60, 51, 48), ((-4, 0, -4), (4, 4, 4), (8, -4, 4)), (1000, 1504, -998), ((82, 126, 1), (34, 253, 2), (88, 62, 1))⟩,
  ⟨(60, 48, 47), ((0, 4, 0), (8, -4, 4), (-4, -4, -4)), (494, 998, -1504), ((21, 126, 1), (90, 62, 1), (33, 253, 2))⟩,
  ⟨(14, 29, 26), ((-4, 0, 0), (-8, -4, -12), (4, 0, 4)), (-992, -1998, 508), ((77, 247, 2), (119, 123, 2), (93, 128, 1))⟩,
  ⟨(5, 18, 17), ((0, -4, 0), (4, 4, 4), (-8, 4, -4)), (-498, -1006, 1500), ((91, 127, 1), (108, 247, 2), (115, 123, 2))⟩,
  ⟨(38, 22, 33), ((4, 4, 0), (-4, 0, 0), (-4, -12, 4)), (998, 504, 1998), ((109, 125, 1), (38, 253, 2), (124, 247, 4))⟩,
  ⟨(38, 33, 50), ((0, 4, 0), (-4, -12, 4), (4, 0, 0)), (1504, 504, 1998), ((10, 125, 1), (126, 62, 1), (37, 253, 2))⟩,
  ⟨(53, 25, 28), ((2, 0, 0), (0, -2, 2), (-6, 2, -6)), (-1254, -1748, -1254), ((46, 247, 1), (48, 247, 1), (40, 3, 2))⟩,
  ⟨(53, 41, 25), ((-1, 1, -3), (6, -2, 6), (-3, -1, -1)), (-1245, -1751, -1245), ((76, 247, 1), (39, 3, 2), (4, 247, 1))⟩,
  ⟨(3, 8, 1), ((2, 2, 2), (-6, 0, -8), (0, -2, 2)), (-1254, 0, 494), ((100, 247, 1), (42, 1, 2), (43, 247, 1))⟩,
  ⟨(3, 1, 9), ((-1, 2, -2), (-3, -2, -2), (6, 0, 8)), (-1251, 0, 498), ((72, 249, 1), (45, 249, 1), (41, 1, 2))⟩,
  ⟨(3, 2, 8), ((2, 2, 2), (0, 2, -2), (-6, -8, 0)), (-1254, 494, 0), ((96, 247, 1), (41, 247, 1), (44, 1, 2))⟩,
  ⟨(3, 10, 2), ((-1, -2, 2), (6, 8, 0), (-3, -2, -2)), (-1251, 498, 0), ((22, 249, 1), (43, 1, 2), (6, 249, 1))⟩,
  ⟨(3, 9, 21), ((-4, 0, -4), (0, -4, 4), (12, 8, 8)), (-504, 498, 996), ((111, 127, 1), (6, 249, 2), (42, 249, 4))⟩,
  ⟨(4, 28, 25), ((-2, 0, 0), (2, 2, -6), (0, -2, 2)), (-1748, -1748, -1254), ((39, 247, 1), (47, 3, 2), (50, 247, 1))⟩,
  ⟨(4, 25, 13), ((-1, 1, -3), (1, -1, -1), (-2, -2, 6)), (-1751, -1751, -1245), ((78, 247, 1), (70, 247, 1), (46, 3, 2))⟩,
  ⟨(27, 53, 28), ((0, 2, -2), (2, 0, 0), (-6, -6, 2)), (-1254, -1254, -1748), ((39, 247, 1), (50, 247, 1), (49, 3, 2))⟩,
  ⟨(27, 43, 53), ((-3, -1, -1), (6, 6, -2), (-1, -3, 1)), (-1245, -1245, -1751), ((5, 247, 1), (48, 3, 2), (7, 247, 1))⟩,
  ⟨(27, 28, 4), ((0, 2, -2), (2, -6, 2), (-2, 0, 0)), (-1748, -1254, -1748), ((46, 247, 1), (51, 3, 2), (48, 247, 1))⟩,
  ⟨(27, 4, 15), ((1, -1, -1), (-1, -3, 1), (-2, 6, -2)), (-1751, -1245, -1751), ((69, 247, 1), (8, 247, 1), (50, 3, 2))⟩,
  ⟨(63, 62, 57), ((0, -2, 2), (-2, -2, -2), (6, 8, 0)), (1254, -494, 0), ((105, 247, 1), (55, 247, 1), (53, 3, 2))⟩,
  ⟨(63, 55, 62), ((3, 2, 2), (-6, -8, 0), (1, 2, -2)), (1245, -506, 0), ((3, 247, 1), (52, 3, 2), (14, 247, 1))⟩,
  ⟨(63, 65, 58), ((-1, -2, -2), (1, 2, -2), (2, 0, 8)), (1751, 0, 506), ((17, 247, 1), (56, 247, 1), (55, 3, 2))⟩,
  ⟨(63, 57, 65), ((0, -2, 2), (-2, 0, -8), (2, 2, 2)), (1748, 0, 494), ((102, 247, 1), (54, 3, 2), (52, 247, 1))⟩,
  ⟨(63, 58, 45), ((0, 0, -4), (4, 4, 4), (-4, -8, 8)), (1504, -494, 1000), ((13, 125, 1), (14, 253, 2), (54, 247, 4))⟩,
  ⟨(42, 41, 55), ((0, -2, 4), (-4, -2, -4), (4, 2, 0)), (0, -1749, -4), ((0, 245, 2), (16, 249, 2), (75, 249, 2))⟩,
  ⟨(49, 50, 58), ((4, 8, -4), (0, 0, 4), (0, -4, 0)), (1998, 494, 1504), ((11, 245, 4), (17, 126, 1), (59, 127, 1))⟩,
  ⟨(49, 61, 50), ((4, -4, -4), (0, 4, 0), (0, -4, 4)), (1998, 1002, 1504), ((126, 123, 2), (58, 127, 1), (18, 249, 2))⟩,
  ⟨(56, 44, 43), ((4, 4, 0), (0, -8, 4), (-4, 0, -4)), (0, -494, -1504), ((5, 126, 1), (19, 247, 4), (61, 126, 1))⟩,
  ⟨(56, 62, 44), ((0, 4, -4), (4, 0, 4), (-12, -8, -8)), (504, -494, -1000), ((3, 253, 2), (60, 126, 1), (106, 247, 4))⟩,
  ⟨(34, 32, 19), ((4, 4, 0), (-8, -12, -4), (-4, 0, 0)), (-992, 508, -1998), ((2, 128, 1), (84, 62, 1), (20, 249, 2))⟩,
  ⟨(37, 52, 40), ((2, -2, 6), (4, 0, 0), (-2, 2, -2)), (1748, 1750, 1252), ((24, 124, 1), (121, 247, 2), (64, 1, 1))⟩,
  ⟨(37, 61, 52), ((-2, 2, 2), (2, -2, 2), (0, 4, -4)), (1750, 1748, 1254), ((18, 124, 1), (63, 1, 1), (127, 247, 2))⟩,
  ⟨(20, 7, 2), ((4, 8, -8), (-4, -4, -4), (0, 0, 4)), (-1504, 494, -1000), ((97, 247, 4), (22, 251, 2), (66, 125, 1))⟩,
  ⟨(20, 19, 7), ((4, 8, 4), (0, 0, -4), (-4, -4, 0)), (-1504, 494, -1500), ((1, 249, 4), (65, 125, 1), (23, 128, 1))⟩,
  ⟨(23, 20, 10), ((4, 4, 0), (-8, -4, -8), (0, 0, 4)), (-498, 1500, -498), ((22, 126, 1), (30, 251, 4), (68, 127, 1))⟩,
  ⟨(23, 11, 20), ((4, 4, 4), (0, 0, -4), (-8, -4, 4)), (-498, 1500, -1006), ((23, 247, 2), (67, 127, 1), (86, 62, 1))⟩,
  ⟨(16, 15, 4), ((-4, 4, 4), (0, 4, -4), (0, -4, 0)), (-1998, -998, -1504), ((51, 247, 4), (70, 253, 2), (26, 126, 1))⟩,
  ⟨(16, 4, 13), ((-4, 4, 4), (0, 0, -4), (0, -4, 4)), (-1998, -1504, -998), ((47, 247, 4), (71, 126, 1), (69, 253, 2))⟩,
  ⟨(16, 13, 6), ((-4, 4, -8), (0, -4, 0), (0, 0, 4)), (-1998, -1504, -494), ((94, 245, 4), (101, 126, 1), (70, 126, 1))⟩,
  ⟨(17, 9, 1), ((4, -8, 8), (4, 4, 4), (-4, 0, -4)), (-1002, -498, 996), ((42, 249, 4), (73, 251, 2), (91, 126, 1))⟩,
  ⟨(17, 1, 6), ((4, -8, 8), (0, 4, 0), (-4, -4, -4)), (-1504, -1000, 494), ((99, 247, 4), (95, 125, 1), (72, 251, 2))⟩,
  ⟨(24, 10, 21), ((4, 4, 0), (-4, 0, -4), (0, -4, 8)), (4, 1504, 498), ((6, 127, 1), (123, 125, 1), (30, 247, 4))⟩,
  ⟨(29, 41, 42), ((-8, -4, 0), (0, 0, -4), (4, 0, 4)), (-498, -1998, -4), ((57, 249, 4), (77, 128, 1), (76, 125, 1))⟩,
  ⟨(29, 25, 41), ((4, -4, 12), (-4, 0, -4), (4, 0, 0)), (-998, -1998, -504), ((40, 247, 4), (75, 125, 1), (78, 253, 2))⟩,
  ⟨(29, 42, 26), ((-8, -4, -12), (4, 0, 0), (0, 0, 4)), (-498, -1998, 508), ((116, 123, 2), (35, 247, 2), (75, 128, 1))⟩,
  ⟨(29, 13, 25), ((4, -4, 12), (-4, 0, 0), (0, 0, -4)), (-1504, -1998, -504), ((47, 247, 4), (76, 253, 2), (93, 125, 1))⟩,
  ⟨(59, 49, 65), ((0, 4, -4), (4, 8, 8), (0, -4, 0)), (1998, 1000, 494), ((17, 253, 2), (103, 247, 4), (80, 125, 1))⟩,
  ⟨(59, 52, 49), ((0, 0, -4), (0, 4, 0), (4, -4, 8)), (1998, 1500, 494), ((18, 128, 1), (79, 125, 1), (81, 249, 4))⟩,
  ⟨(59, 51, 52), ((2, -2, 0), (-2, 2, -4), (2, 2, 4)), (1749, 1749, -4), ((28, 249, 2), (80, 249, 2), (82, 245, 2))⟩,
  ⟨(59, 48, 51), ((4, 0, 4), (-4, -4, -8), (0, 4, 0)), (1504, 1504, -494), ((33, 126, 1), (81, 245, 4), (104, 126, 1))⟩,
  ⟨(35, 19, 11), ((4, 2, -2), (-4, -4, -4), (0, 2, 2)), (-496, 1254, -1748), ((23, 124, 1), (86, 247, 2), (84, 1, 1))⟩,
  ⟨(35, 34, 19), ((4, 6, 2), (0, -2, -2), (-4, 0, 0)), (-496, 1252, -1750), ((62, 124, 1), (83, 1, 1), (89, 247, 2))⟩,
  ⟨(35, 23, 39), ((-4, -2, -6), (-4, 0, 0), (4, 2, 2)), (2, 1750, -1252), ((25, 124, 1), (87, 247, 2), (86, 1, 1))⟩,
  ⟨(35, 11, 23), ((4, 2, -2), (-4, -2, -2), (4, 4, 4)), (-2, 1748, -1254), ((68, 124, 1), (85, 1, 1), (83, 247, 2))⟩,
  ⟨(60, 35, 39), ((2, 0, 0), (-8, -2, -6), (2, 2, 2)), (496, 1750, -1252), ((85, 247, 1), (88, 1, 1), (89, 249, 1))⟩,
  ⟨(60, 39, 51), ((-2, -1, -3), (-2, 1, -1), (8, 2, 6)), (504, 1752, -1246), ((27, 246, 1), (33, 248, 1), (87, 1, 1))⟩,
  ⟨(60, 34, 35), ((2, 0, 0), (-2, -2, -2), (0, 6, 2)), (-2, 1252, -1750), ((84, 247, 1), (87, 249, 1), (90, 1, 1))⟩,
  ⟨(60, 47, 34), ((2, 3, 1), (0, -6, -2), (-2, 1, -1)), (-2, 1246, -1752), ((20, 246, 1), (89, 1, 1), (34, 248, 1))⟩,
  ⟨(18, 9, 17), ((4, 0, 4), (0, 4, 0), (-8, -8, -4)), (-498, -498, 1500), ((72, 126, 1), (36, 127, 1), (110, 251, 4))⟩,
  ⟨(18, 31, 33), ((-4, 0, 0), (0, -4, 0), (8, 12, 4)), (498, -508, 1998), ((29, 247, 2), (109, 128, 1), (114, 123, 2))⟩,
  ⟨(14, 13, 29), ((0, 0, 4), (-4, 0, -4), (4, -4, 0)), (-1504, -1998, -4), ((78, 125, 1), (35, 128, 1), (94, 249, 4))⟩,
  ⟨(14, 6, 13), ((2, -2, 4), (-2, 2, 0), (-2, -2, -4)), (-1753, -1749, -4), ((71, 245, 2), (93, 249, 2), (95, 249, 2))⟩,
  ⟨(14, 17, 6), ((0, -4, 0), (4, 4, 8), (-4, 0, -4)), (-1504, -1500, 494), ((73, 125, 1), (94, 249, 4), (108, 128, 1))⟩,
  ⟨(0, 8, 2), ((-2, -2, -2), (2, 0, 8), (0, 2, -2)), (-1748, 0, -494), ((43, 247, 1), (97, 3, 2), (100, 247, 1))⟩,
  ⟨(0, 2, 7), ((-1, -2, 2), (1, 2, 2), (-2, 0, -8)), (-1751, 0, -506), ((65, 247, 1), (98, 247, 1), (96, 3, 2))⟩,
  ⟨(0, 7, 16), ((0, 0, 4), (0, 4, -4), (-4, -8, -8)), (-1998, -494, -1000), ((26, 126, 1), (101, 253, 2), (97, 247, 4))⟩,
  ⟨(0, 6, 1), ((-1, 2, -2), (-2, -8, 0), (1, 2, 2)), (-1751, -506, 0), ((73, 247, 1), (100, 3, 2), (101, 247, 1))⟩,
  ⟨(0, 1, 8), ((-2, -2, -2), (0, -2, 2), (2, 8, 0)), (-1748, -494, 0), ((41, 247, 1), (96, 247, 1), (99, 3, 2))⟩,
  ⟨(0, 16, 6), ((0, 4, 0), (-4, -8, -8), (0, -4, 4)), (-1998, -1000, -494), ((71, 126, 1), (99, 247, 4), (98, 253, 2))⟩,
  ⟨(64, 65, 57), ((0, 2, -2), (2, 2, 2), (-2, -8, 0)), (1748, 494, 0), ((55, 247, 1), (105, 247, 1), (103, 3, 2))⟩,
  ⟨(64, 59, 65), ((-1, -2, -2), (2, 8, 0), (1, -2, 2)), (1751, 506, 0), ((79, 247, 1), (102, 3, 2), (104, 247, 1))⟩,
  ⟨(64, 48, 59), ((0, -4, 0), (-4, 8, -8), (4, 4, 4)), (1504, 1000, -494), ((82, 126, 1), (103, 247, 4), (107, 253, 2))⟩,
  ⟨(64, 57, 62), ((0, 2, -2), (6, 0, 8), (-2, -2, -2)), (1254, 0, -494), ((52, 247, 1), (106, 3, 2), (102, 247, 1))⟩,
  ⟨(64, 62, 56), ((3, 2, 2), (1, -2, 2), (-6, 0, -8)), (1245, 0, -506), ((61, 247, 1), (107, 247, 1), (105, 3, 2))⟩,
  ⟨(64, 56, 48), ((4, 0, 4), (-4, -4, -4), (-4, 8, -8)), (998, 494, -1000), ((21, 126, 1), (104, 253, 2), (106, 247, 4))⟩,
  ⟨(5, 17, 14), ((4, 0, 4), (-8, 4, -4), (-4, -4, -4)), (-992, -1500, 1006), ((95, 128, 1), (118, 123, 2), (36, 247, 2))⟩,
  ⟨(22, 18, 33), ((0, 4, 0), (-4, -4, 0), (8, 0, 4)), (498, 4, 1998), ((92, 128, 1), (37, 125, 1), (110, 247, 4))⟩,
  ⟨(22, 9, 18), ((4, 4, 2), (-4, 0, -2), (0, -4, 2)), (4, 4, 1751), ((91, 251, 2), (109, 247, 2), (111, 247, 2))⟩,
  ⟨(22, 21, 9), ((4, 0, 4), (0, 8, -4), (-4, -4, 0)), (4, 498, 1504), ((45, 127, 1), (110, 247, 4), (120, 125, 1))⟩,
  ⟨(30, 54, 46), ((-4, -2, 2), (0, -2, -2), (4, 4, 4)), (500, -1250, 1748), ((12, 124, 1), (113, 2, 1), (117, 249, 2))⟩,
  ⟨(30, 46, 31), ((-4, -6, -2), (4, 0, 0), (0, 2, 2)), (500, -1246, 1752), ((29, 123, 1), (114, 247, 2), (112, 2, 1))⟩,
  ⟨(30, 31, 18), ((-4, -6, -2), (4, 2, 2), (-4, 0, 0)), (6, -1246, 1752), ((92, 123, 1), (115, 3, 1), (113, 247, 2))⟩,
  ⟨(30, 18, 5), ((4, -2, 2), (4, 4, 4), (-4, -2, -2)), (-6, -1252, 1746), ((36, 123, 1), (118, 247, 2), (114, 3, 1))⟩,
  ⟨(30, 26, 42), ((4, 2, 6), (-4, -2, -2), (4, 0, 0)), (-6, -1752, 1246), ((77, 123, 1), (117, 2, 1), (119, 247, 2))⟩,
  ⟨(30, 42, 54), ((-4, -2, 2), (-4, -4, -4), (4, 2, 2)), (2, -1748, 1250), ((15, 124, 1), (112, 249, 2), (116, 2, 1))⟩,
  ⟨(30, 5, 14), ((4, -2, 2), (0, 2, 2), (-4, -4, -4)), (-500, -1746, 1252), ((108, 123, 1), (119, 3, 1), (115, 247, 2))⟩,
  ⟨(30, 14, 26), ((4, 2, 6), (-4, 0, 0), (0, -2, -2)), (-500, -1752, 1246), ((35, 123, 1), (116, 247, 2), (118, 3, 1))⟩,
  ⟨(12, 21, 22), ((4, 4, 0), (-12, -4, -4), (0, -4, 4)), (504, 998, 1504), ((111, 125, 1), (124, 247, 4), (123, 253, 2))⟩,
  ⟨(12, 37, 40), ((-2, 0, 0), (6, -2, 6), (0, 2, -2)), (1254, 1750, 1252), ((63, 247, 1), (122, 1, 1), (125, 248, 1))⟩,
  ⟨(12, 40, 24), ((1, -1, 3), (3, 1, 1), (-6, 2, -6)), (1248, 1752, 1246), ((32, 246, 1), (123, 248, 1), (121, 1, 1))⟩,
  ⟨(12, 24, 21), ((4, 0, 4), (0, 4, -4), (-12, -4, -4)), (504, 1504, 998), ((74, 125, 1), (120, 253, 2), (122, 62, 1))⟩,
  ⟨(38, 12, 22), ((3, 1, 1), (1, 3, -1), (-6, -6, 2)), (1245, 1245, 1751), ((120, 247, 1), (37, 247, 1), (125, 3, 2))⟩,
  ⟨(38, 37, 12), ((0, -2, 2), (6, 6, -2), (-2, 0, 0)), (1254, 1254, 1748), ((121, 248, 1), (124, 3, 2), (127, 248, 1))⟩,
  ⟨(38, 50, 61), ((-1, 1, 1), (2, -6, 2), (1, 3, -1)), (1752, 1248, 1750), ((59, 246, 1), (127, 1, 1), (38, 248, 1))⟩,
  ⟨(38, 61, 37), ((0, -2, 2), (2, 0, 0), (-2, 6, -2)), (1750, 1254, 1748), ((64, 247, 1), (125, 248, 1), (126, 1, 1))⟩]

def ray (i : Fin 66) : Vec := (rayTable[i.val]!).vector
def length (i : Fin 66) : ℕ := (rayTable[i.val]!).cost
def variation (i : Fin 66) : ℕ := (rayTable[i.val]!).delta
def activeRay (c : Fin 128) (j : Fin 3) : Fin 66 := pick (coneTable[c.val]!).rays j
def row4 (c : Fin 128) (j : Fin 3) : Vec := pick (coneTable[c.val]!).rows j
def support (c : Fin 128) : Vec := (coneTable[c.val]!).support
def facet (c : Fin 128) (j : Fin 3) : Fin 128 × ℕ × ℕ := pick (coneTable[c.val]!).facets j

def hasPoint (c : Fin 128) (p : Vec) : Bool :=
  decide (0 ≤ dot (row4 c 0) p) && decide (0 ≤ dot (row4 c 1) p) &&
  decide (0 ≤ dot (row4 c 2) p)

def chart (p : Vec) : Fin 128 :=
  ((List.finRange 128).find? (fun c => hasPoint c p)).getD 0

def shiftCount (u : ℤ) : ℕ := ((u+3)/4 - 2).toNat

def shiftVector (v : Vec) (n : ℕ) : Vec :=
  ((n : ℤ)*v.1, (n : ℤ)*v.2.1, (n : ℤ)*v.2.2)

def foldIn (c : Fin 128) (p : Vec) : Vec × ℕ × Bool :=
  let i := activeRay c
  let u := fun j => dot (row4 c j) p
  let n := fun j => shiftCount (u j)
  let step := fun j => shiftVector (ray (i j)) (n j)
  let cost := fun j => n j * length (i j)
  let inside := fun j => decide (u j ≤ 4*(3 + (variation (i j) : ℤ)))
  (p - step 0 - step 1 - step 2, cost 0 + cost 1 + cost 2, inside 0 && inside 1 && inside 2)

def fold (p : Vec) : Vec × ℕ × Bool := foldIn (chart p) p

end OpenMath.A299896.BarData

namespace OpenMath.A299896.FastBarTable

open BarData

private def offsetsBlock0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x443333555553335555522244444244424441333131302221
  | 2 => 0x555666420206660042266642020531151135311424242333
  | 3 => 0x555666420316661043266642020531252135311424242333
  | 4 => 0x111000246460006624400024646135515531355242424333
  | 5 => 0x111001246461006624400024646135515531355242424333
  | 6 => 0x111010246460006624401024646135515531355242424333
  | _ => 0x111000246460106624400124646135515531355242424333

private def offsetsBlock1 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x600533764642113011012111300465522112121453232433
  | 1 => 0x653777531316661043246621100642252135121534242433
  | 2 => 0x635777531316641021066643120642252115321534242433
  | 3 => 0x655777531316661043266643120642252135321534242433
  | 4 => 0x822766764645433011035411300665542114121554242433
  | 5 => 0x822766764645533011035511300665542114121554242433
  | 6 => 0x833777753536643021046621300664452115121554242433
  | _ => 0x833777764646643021046621300665552115121554242433

private def offsetsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x853777753536663043246621300664452135121554242433
  | 1 => 0x835777753536643021066643320664452115321554242433
  | 2 => 0x855777753536663043266643320664452135321554242433
  | 3 => 0x511422677771006524301024635366615431354352424433
  | 4 => 0x511422677771006624401024635366615531354352424433
  | 5 => 0x511422677771006524301024646366615431355352424433
  | 6 => 0x60112100133354476611210013211245562112324532343
  | _ => 0x563666420317771153346620011531262245112425342343

private def offsetsBlock3 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x365466200117771153366642031511262245312425342343
  | 1 => 0x565666420317771153366642031531262245312425342343
  | 2 => 0x282345100136674476634510013411265564112425542343
  | 3 => 0x282355100136674476635510013411265564112425542343
  | 4 => 0x383466200137773375546620013511264465112425542343
  | 5 => 0x583666420337773375546620013531264465112425542343
  | 6 => 0x383466200137774476646620013511265565112425542343
  | _ => 0x385466200137773375566642033511264465312425542343

private def offsetsBlock4 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x585666420337773375566642033531264465312425542343
  | 1 => 0x151001235462247767700123546134536661345243524343
  | 2 => 0x151001246462247767700123546135536661345243524343
  | 3 => 0x151001235462247767700124646134536661355243524343
  | 4 => 0x610534764753224122112111300465633222121454332443
  | 5 => 0x160223211244355477611210013322346562112434532443
  | 6 => 0x660534753664356376512210202464545462111454532443
  | _ => 0x660534764774356376512211302465645462121454532443

private def offsetsBlock5 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x660534753664357477612210213464546562112454532443
  | 1 => 0x662767531427672154335510000642363244111535342443
  | 2 => 0x662767531427672154335511100642363244121535342443
  | 3 => 0x663777531427772154346621100642363245121535342443
  | 4 => 0x662767531427672154335510011642363244112535342443
  | 5 => 0x663777531427772154346620011642363245112535342443
  | 6 => 0x862767753647674154335510200664563244111555342443
  | _ => 0x831756764755444122124301300665653223121555342443

private def offsetsBlock6 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x851756764755464144324301300665653243121555342443
  | 1 => 0x861756764756574154324401300665663243121555342443
  | 2 => 0x832766764755444122135411300665653224121555342443
  | 3 => 0x862767753647674154335511300664563244121555342443
  | 4 => 0x862767764757674154335511300665663244121555342443
  | 5 => 0x863777753647774154346621300664563245121555342443
  | 6 => 0x863777764757774154346621300665663245121555342443
  | _ => 0x682767531447674376535510002642365464111535542443

private def offsetsBlock7 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x381445211246575477623400013522366563112535542443
  | 1 => 0x581645431446575477623400013542366563112535542443
  | 2 => 0x681756531446575477624400013642366563112535542443
  | 3 => 0x682767531447674376535510013642365464112535542443
  | 4 => 0x382445211246675477634510013522366564112535542443
  | 5 => 0x682767531447675477635510013642366564112535542443
  | 6 => 0x683777531447774376546620013642365465112535542443
  | _ => 0x683777531447775477646620013642366565112535542443

private def offsetsBlock8 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x882767753667676376535510202664565464111555542443
  | 1 => 0x871756764775466366524301302665655463121555542443
  | 2 => 0x881756764776576376524401302665665463121555542443
  | 3 => 0x882767764777676376535511302665665464121555542443
  | 4 => 0x781645653666577477623400213564566563112555542443
  | 5 => 0x881756753666577477624400213664566563112555542443
  | 6 => 0x882767753667677477635510213664566564112555542443
  | _ => 0x221112357572117735500024646246626641355353524443

private def offsetsBlock9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x421312577772117735500024646266626641355353524443
  | 1 => 0x521423677772117735501024646366626641355353524443
  | 2 => 0x241112357572137757700024646246626661355353524443
  | 3 => 0x441312577772137757700024646266626661355353524443
  | 4 => 0x251112357573247767700124646246636661355353524443
  | 5 => 0x536666431206640120177753131532151216422424253334
  | 6 => 0x356466211006660142377753131512151236422424253334
  | _ => 0x556666431206660142377753131532151236422424253334

private def offsetsBlock10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x115010246350105623442267777135414533666242435334
  | 1 => 0x115010246460105623442267777135514533666242435334
  | 2 => 0x115010246350106624442267777135415533666242435334
  | 3 => 0x115010246460106624442267777135515533666242435334
  | 4 => 0x6121113001210310153376464212121214655323245334
  | 5 => 0x338466213006640320177775353512151216644424255334
  | 6 => 0x538666433206640320177775353532151216644424255334
  | _ => 0x358466213006660342377775353512151236644424255334

private def offsetsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x558666433206660342377775353532151236644424255334
  | 1 => 0x228354113004530310176676464412141216655424255334
  | 2 => 0x228355113005530310176676464412141216655424255334
  | 3 => 0x338466213006640320177776464512151216655424255334
  | 4 => 0x601543775642113011023222411466522113232453243434
  | 5 => 0x626776542315530010077654231643241116432534253434
  | 6 => 0x626776542315531011077654231643242116432534253434
  | _ => 0x636777542316641021077754231643252116432534253434

private def offsetsBlock12 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x626776542315530110177654231643241216432534253434
  | 1 => 0x636777542316640120177754231643251216432534253434
  | 2 => 0x813765775644323001045422411666532115232554253434
  | 3 => 0x823766775645433011045422411666542115232554253434
  | 4 => 0x815765775644323001065444431666532115432554253434
  | 5 => 0x816765764534422000076554431665431116432554253434
  | 6 => 0x826776764535532010077654431665441116432554253434
  | _ => 0x816765775644423001076554431666532116432554253434

private def offsetsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x826776764535533011077654431665442116432554253434
  | 1 => 0x826776775645433011076554431666542116432554253434
  | 2 => 0x826776775645533011077654431666542116432554253434
  | 3 => 0x836777764536643021077754431665452116432554253434
  | 4 => 0x836777764646643021077754431665552116432554253434
  | 5 => 0x836777775646643021077754431666552116432554253434
  | 6 => 0x212121357570006624412135757246615532466352435434
  | _ => 0x412321577770006624412135757266615532466352435434

private def offsetsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x512432677771006624412135757366615532466352435434
  | 1 => 0x214121357570006624432157777246615532666352435434
  | 2 => 0x414321577770006624432157777266615532666352435434
  | 3 => 0x514432677771006624432157777366615532666352435434
  | 4 => 0x215121357570106624443267777246615533666352435434
  | 5 => 0x106232224111210310154377564323221214665433245434
  | 6 => 0x606543777642213201054376653466522114654453245434
  | _ => 0x706654777643213211054376653566522114654453245434

private def offsetsBlock15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x606543766532212310154377764465421214665453245434
  | 1 => 0x628776544315530210077676453643241116654534255434
  | 2 => 0x628776544315530310177676453643241216654534255434
  | 3 => 0x638777544316640320177776453643251216654534255434
  | 4 => 0x318454224113420300176577564523231216665534255434
  | 5 => 0x518654444313420300176577564543231216665534255434
  | 6 => 0x618765544314420300176577564643231216665534255434
  | _ => 0x328454224114530310176677564523241216665534255434

private def offsetsBlock16 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x628776544315530310177677564643241216665534255434
  | 1 => 0x638777544316640320177777564643251216665534255434
  | 2 => 0x817765777644323201065466653666532115654554255434
  | 3 => 0x818765766534422200076576653665431116654554255434
  | 4 => 0x828776766535532210077676653665441116654554255434
  | 5 => 0x818765777644423201076576653666532116654554255434
  | 6 => 0x828776777645433211076576653666542116654554255434
  | _ => 0x828776777645533211077676653666542116654554255434

private def offsetsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x718654666533422300176577764565431216665554255434
  | 1 => 0x818765766534422300176577764665431216665554255434
  | 2 => 0x828776766535532310177677764665441216665554255434
  | 3 => 0x61112100133454576722321124211245663223324543344
  | 4 => 0x266355100006771253476753142411162346423425353344
  | 5 => 0x266355111006771253476753142412162346423425353344
  | 6 => 0x366466211007771253477753142512162346423425353344
  | _ => 0x266355100116771253476753142411262346423425353344

private def offsetsBlock18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x366466200117771253477753142511262346423425353344
  | 1 => 0x183234000135674576744521124311265665223425553344
  | 2 => 0x283345100136674576744521124411265665223425553344
  | 3 => 0x185234000135674576764543144311265665423425553344
  | 4 => 0x186244000025673475675653144311164566423425553344
  | 5 => 0x286355100026773475676753144411164566423425553344
  | 6 => 0x286355100136773475676753144411264566423425553344
  | _ => 0x386466200137773475677753144511264566423425553344

private def offsetsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x386466200137774476677753144511265566423425553344
  | 1 => 0x186244000135674576775653144311265666423425553344
  | 2 => 0x286345100136774576775653144411265666423425553344
  | 3 => 0x286355100136774576776753144411265666423425553344
  | 4 => 0x386466200137774576777753144511265666423425553344
  | 5 => 0x122000246461217735511235757135526642466243535344
  | 6 => 0x142000246461237757711235757135526662466243535344
  | _ => 0x152001246462347767711235757135536662466243535344

private def offsetsBlock20 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x124000246461217735531257777135526642666243535344
  | 1 => 0x144000246461237757731257777135526662666243535344
  | 2 => 0x154001246462347767731257777135536662666243535344
  | 3 => 0x125010246461217735542367777135526643666243535344
  | 4 => 0x16121113002321421253476475212132324656324345344
  | 5 => 0x66122002133454776753475366211245664645324545344
  | 6 => 0x76123102134564776753475366211255664645324545344
  | _ => 0x66122113023453675653476477212144564656324545344

private def offsetsBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x268355102006771453476775364411162346645425355344
  | 1 => 0x268355113006771453476775364412162346645425355344
  | 2 => 0x368466213007771453477775364512162346645425355344
  | 3 => 0x138243013004541421275676475312152326656425355344
  | 4 => 0x238354113004541421276676475412152326656425355344
  | 5 => 0x158243013004561443475676475312152346656425355344
  | 6 => 0x168244013005671453475676475312162346656425355344
  | _ => 0x268355113006771453476776475412162346656425355344

private def offsetsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x368466213007771453477776475512162346656425355344
  | 1 => 0x187234002135674776764565366311265665645425555344
  | 2 => 0x188244002025673675675675366311164566645425555344
  | 3 => 0x288355102026773675676775366411164566645425555344
  | 4 => 0x188244002135674776775675366311265666645425555344
  | 5 => 0x288345102136774776775675366411265666645425555344
  | 6 => 0x288355102136774776776775366411265666645425555344
  | _ => 0x178243013024563665675676477312154566656425555344

private def offsetsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x188244013025673675675676477312164566656425555344
  | 1 => 0x288355113026773675676776477412164566656425555344
  | 2 => 0x600533786862115213212113522477724322243463333544
  | 3 => 0x620533786882117435412113524477726542243463533544
  | 4 => 0x620533786882117535512113524477726642243463533544
  | 5 => 0x602533788862115413212135744477724322465463335544
  | 6 => 0x602533788862115413212135755477724322466463335544
  | _ => 0x60112122353356678811212235223447772234334633454

private def offsetsBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x260112344573358678811212435245647772234354633454
  | 1 => 0x260112355573358678811212435246647772234354633454
  | 2 => 0x62112124353356878811234457223447772456334635454
  | 3 => 0x62112124353356878811235557223447772466334635454
  | 4 => 0x720645875864335233213212411576744332232464433554
  | 5 => 0x610534786863225223212113522477734332243464433554
  | 6 => 0x720645886864335233213213522577744332243464433554
  | _ => 0x270334322355466588712311124433457672223444633554

private def offsetsBlock25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x160223222354356678811212235333447772234444633554
  | 1 => 0x270334322355466688812312235433457772234444633554
  | 2 => 0x740645875884337455413212413576746552232464633554
  | 3 => 0x760645875884357477613212413576746572232464633554
  | 4 => 0x770645875885467487613312413576756572232464633554
  | 5 => 0x470334544575468588712311324455657672223464633554
  | 6 => 0x670534764775468588712311324475657672223464633554
  | _ => 0x770645864775468588713311324575657672223464633554

private def offsetsBlock26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x660534775884358578712212424476747672233464633554
  | 1 => 0x760645875884358578713212424576747672233464633554
  | 2 => 0x670534775885468588712312424476757672233464633554
  | 3 => 0x630534786883227445412113524477736552243464633554
  | 4 => 0x740645886884337455413213524577746552243464633554
  | 5 => 0x360223444574358678811212435355647772234464633554
  | 6 => 0x470334544575468688812312435455657772234464633554
  | _ => 0x530423686883228646611113535377737752244464633554

private def offsetsBlock27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x630534786883228646612113535477737752244464633554
  | 1 => 0x350223466683248668811113535357737772244464633554
  | 2 => 0x550423686883248668811113535377737772244464633554
  | 3 => 0x360223466684358678811213535357747772244464633554
  | 4 => 0x660534786884358678812213535477747772244464633554
  | 5 => 0x760645886884358678813213535577747772244464633554
  | 6 => 0x670534786885468688812313535477757772244464633554
  | _ => 0x6121135221212512353378686224323424777333346445

private def offsetsBlock28 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x206121357441214512353378886246523424777353346445
  | 1 => 0x206121357551214512353378886246623424777353346445
  | 2 => 0x26121135241214734553378688224325644777333546445
  | 3 => 0x26121135241215735553378688224326644777333546445
  | 4 => 0x601543786862115213223223522477724323343463344545
  | 5 => 0x702654886753214112134333522577623224343463344545
  | 6 => 0x702654886863215213234333522577724324343463344545
  | _ => 0x207343335222311411265488675434322325776443346545

private def offsetsBlock29 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x106232235221212512354378686334323424777443346545
  | 1 => 0x207343335222312512365488686434323425777443346545
  | 2 => 0x603543788862115413223245744477724323565463346545
  | 3 => 0x704654888753214312134355744577623224565463346545
  | 4 => 0x704654888863215413234355744577724324565463346545
  | 5 => 0x706654888753214312154377764577623224765463346545
  | 6 => 0x707654888753314312165487764577623225765463346545
  | _ => 0x606543788752214412254378875477623324776463346545

private def offsetsBlock30 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x706654888753214412254378875577623324776463346545
  | 1 => 0x706654888863215413254378875577724324776463346545
  | 2 => 0x407343557442313411265488875456522325776463346545
  | 3 => 0x607543777642313411265488875476522325776463346545
  | 4 => 0x707654877643313411265488875576522325776463346545
  | 5 => 0x607543788752314412265488875477623325776463346545
  | 6 => 0x503432688861115513323246866377724423577463346545
  | _ => 0x603543788862115513323246866477724423577463346545

private def offsetsBlock31 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x305232468661115513343268886357724423777463346545
  | 1 => 0x505432688861115513343268886377724423777463346545
  | 2 => 0x306232457441214512354378886356523424777463346545
  | 3 => 0x306232468661215513354378886357724424777463346545
  | 4 => 0x606543788862215513354378886477724424777463346545
  | 5 => 0x407343557442314512365488886456523425777463346545
  | 6 => 0x607543788862315513365488886477724425777463346545
  | _ => 0x61112122353456678822322235223447773334334644455

private def offsetsBlock32 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x72123111244565687833432235222356774334334644455
  | 1 => 0x72123122354566688833432235223457774334334644455
  | 2 => 0x27132124113432532364587586223243435767334446455
  | 3 => 0x16121135222322522353478686224333434777334446455
  | 4 => 0x27132135223432532364588686224343435777334446455
  | 5 => 0x63112124353456878822344457223447773556334646455
  | 6 => 0x74123113244565887833454457222356774556334646455
  | _ => 0x74123124354566888833454457223457774556334646455

private def offsetsBlock33 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x76123113244565887853476477222356774756334646455
  | 1 => 0x77133113244565887864586477222356775756334646455
  | 2 => 0x66122124243455877853477588223346774767334646455
  | 3 => 0x76123124244565887853477588223356774767334646455
  | 4 => 0x76123124354566888853477588223457774767334646455
  | 5 => 0x47132124133434754564587588223245655767334646455
  | 6 => 0x67132124133454776764587588223245675767334646455
  | _ => 0x77133124134564786764587588223255675767334646455

private def offsetsBlock34 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x67132124243455877864587588223346775767334646455
  | 1 => 0x53111135352346868822346668224437773577334646455
  | 2 => 0x63112135353456878822346668224447773577334646455
  | 3 => 0x35111135352326846642368688224437753777334646455
  | 4 => 0x55111135352346868842368688224437773777334646455
  | 5 => 0x36121135242324744553478688224335654777334646455
  | 6 => 0x36121135352326846653478688224437754777334646455
  | _ => 0x66122135353456878853478688224447774777334646455

private def offsetsBlock35 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x47132135243434754564588688224345655777334646455
  | 1 => 0x67132135353456878864588688224447775777334646455
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def offsetsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock0 n
  | 1 => offsetsBlock1 n
  | 2 => offsetsBlock2 n
  | 3 => offsetsBlock3 n
  | 4 => offsetsBlock4 n
  | 5 => offsetsBlock5 n
  | 6 => offsetsBlock6 n
  | _ => offsetsBlock7 n

def offsetsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock8 n
  | 1 => offsetsBlock9 n
  | 2 => offsetsBlock10 n
  | 3 => offsetsBlock11 n
  | 4 => offsetsBlock12 n
  | 5 => offsetsBlock13 n
  | 6 => offsetsBlock14 n
  | _ => offsetsBlock15 n

def offsetsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock16 n
  | 1 => offsetsBlock17 n
  | 2 => offsetsBlock18 n
  | 3 => offsetsBlock19 n
  | 4 => offsetsBlock20 n
  | 5 => offsetsBlock21 n
  | 6 => offsetsBlock22 n
  | _ => offsetsBlock23 n

def offsetsTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock24 n
  | 1 => offsetsBlock25 n
  | 2 => offsetsBlock26 n
  | 3 => offsetsBlock27 n
  | 4 => offsetsBlock28 n
  | 5 => offsetsBlock29 n
  | 6 => offsetsBlock30 n
  | _ => offsetsBlock31 n

def offsetsTree8_4 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => offsetsBlock32 n
  | 1 => offsetsBlock33 n
  | 2 => offsetsBlock34 n
  | 3 => offsetsBlock35 n
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def offsets (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => offsetsTree8_0 n
  | 1 => offsetsTree8_1 n
  | 2 => offsetsTree8_2 n
  | 3 => offsetsTree8_3 n
  | 4 => offsetsTree8_4 n
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock0 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x102bf0000000000000000000000000000000000000000000000000000000400dc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock2 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x3fa5400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock9 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xfabf0000000000000000000000000000000000000000000000000000000000000000f837000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x39afc000000000000000000000000000000000000000000000000001c86e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock10 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x1c52a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock11 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xf695000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock13 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x38afc0000cebf00000000000000000000000000000000000000330dc0000e037000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xcebf0000000000000000000000000000000000000000001986e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xcebf00000000000000000000000000000000000000000000000cc37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock14 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x32a55952aca95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock15 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xde95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock17 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x2eb1c000000000000000000000b83900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1a97e000000000000000000000000000000000000000000000000000d237000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x1a97ecabf605f8000000000000000000000000000000000000017c6ec837691b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x605f8000000000000000000000000000000000000000000be37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock18 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2ec00000000000000000000000a01a0000000000000000000002e074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0xb8930000000000000000000002e07c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1792abc95000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock19 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xc695000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xd095684a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock21 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0xc6bf000000001558e000000000000000000000541d000000000c437000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xc6bf5e5facafc0000000000000000000000000000000001606eba37621b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xc6bf5e5facafc00000000000000000000000000000000000000b0375d1bb10dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2cafc000000000000000000000000000000000000000000581b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock22 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x156000000000000000000000000000000000000000000002a074000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x544c800000000000000002a07c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock23 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x15d2aae95574a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xb8955c4a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xc295614ab0a54000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock24 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0x102c000000000000000000000000000000000000000000000000000000004010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock25 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xfac00000000000000000000000000000000000000000000000000000000000000000f840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x2eb34000000000000000000000b84400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0x9ec7000000000000000004e1c8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2bafc00009ac9000000000000000000000260f40000ac37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2bafd497e9abf00000000000000000000000001306ea237561b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock26 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xfac20000000000000000000002bafd497e9abf0000000000000883800000000000009837511bab0dc000000000000000000000f82900000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x9abf00000000000000000000000000000000004c1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x102c20000000000000000000000000000009b0100000000000000000420d00000000000000000260f800000000000000000000000000000400a400000000000000000000000000000000000000000000000000000000000
  | 3 => 0x9f0000000000000000000420d2106800000000000000001383a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x2ec1800000000000000000000088910000000000000881c0000000000000000000002e05c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock27 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4e49a62692d3696954b4b2607d383e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xa095504a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xb8b10000000000000aa95554aaaa540000000000002e0600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0x31a300000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock28 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3facc0000f6b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock29 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x39b00000000000000000000000000000000000000000000000000001c8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x38b000000cec000000000000000000000000000000000000000331000000e040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1a980000000000000000000000000000000000000000000000000000d240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xc6c0000000001559a0000000000000000000005422800000000c440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x9ecd000000000000000004e220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0
  | _ => 0x1417e0000476380000000000000000230e800009e37000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock30 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1417e96bf466421b1c000000000000210e5146e94374f1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1417e96bf465f800000000000000000000000008a374a1ba78dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x38b09a984c6c2000000001417e96bf465f80000000000003c1c0000000000000451ba50dd3c6e00000000310a5a452e02900000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x39b080000000000000000000000000467f8000000000000000000000000000000000228ec000000000000000000000000072148000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xcec200000000000000000478021c000000000000001d86800000000000021075183a00000000000000000cc2900000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x1560c9f06000000000000000003c48800000000781c000000000000000004e0baa05c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock31 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2124c0000000000002107c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x2326515288895444aa225d183e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4e588000000009295494aa4a54000000004e0c000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x545a0000000009c954e4aa7255392a000000002a0600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x55462ba3c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x32acc0000c2b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0xd0b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock32 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1c566deb3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock33 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0xcec0000000000000000000000000000000000000000000198800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x1a980cac060600000000000000000000000000000000000000017c80c840692000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xc6c05e602cb0000000000000000000000000000000000016080ba40622000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2bb0000009ad6000000000000000000000261180000ac40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1418000004766800000000000000002311400009e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock34 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x92c0000020b340000000000002011000009040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x92bf445f9fb2400000000000000000f87a8637481b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x92bf445f9fafced8e0000000000000e8747c37431ba40dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1a984c6c2000000000000092bf445f9fafc00000000361c1b0e0000000003e1ba18dd206e00000000000018852d22900000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xcac25e612bb09418492c2445f9fafc0000000000001a0f00000000000001f0dd0c6e90374f14ab0a57452c82900000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xcec260612cb080000000000001fc04ee00000000001a068d034000000001d074f87c00000000000016052be2966148000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x9b07478320c180000000036489a248d034681e360e000000000801d460ba60b40000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1b24400000000360e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock35 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xe932000000001d07c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x202c4f9347a9b3d4a9ea58f83e801f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x232d000008495424aa1255092a0000460c000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x262d400008eb3474aa3a551d2a8e954947a60600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x9cb3000000000000000000000282300000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x15d66aab3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x17966b8b3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock36 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x19566c6b3615980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x685980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock37 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0xcec000000000000000000000000000000000000000000000000cc40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x60600000000000000000000000000000000000000000000be40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xc6c05e602cb0000000000000000000000000000000000000000b0405d2031100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2bb0149809ac0000000000000000000000000013080a240562000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock38 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1418096c0466aa1b3400000000000021111148094404f2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x92c044601fb5800000000000000000f88c8640482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x1eb00e59a0000000000000e08a7840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1eafce1906ac7000000000d0726e373c1b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xc6c20000000000000000000001eafce17e66c90000000000000643d371b9e0dc000000000000000000000c42900000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x5e612bb09418492c200001eafce17e66bf0000170e0b8700000321b9b8dcf06e00004814a78a55852ba2900000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xcec260612cb09498496c244611eb08e1fe6701000000000b43400000000190f8dc7678374314a50a54452b0295f14b30a400000000000000000000000000000000000000000000000000000000000
  | _ => 0x9ac246829fc1ce60c6b00000017244b4345a1b2e0e00000d03a701d3e16a28b13052000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock39 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x21c1800000000000000000b92200002e0e000000000000000002105c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0xd126649a314d9907cd03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xe1686e94364a9b254d92e701f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x212c4f96a76b63b4a9da54ed2a76963e0c210600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x1156484b3000000000000000004246222400000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x12d6c92b347598000000000000000024a300000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0xa0b34e5980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock40 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xaeb3555980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xbcb35c5980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xcab3000030acc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock41 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x2cb00000000000000000000000000000000000000000000582000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock42 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xfc210000000000000000000002bb0149809ac000000000000008ace0000000000000984051202b100000000000000000000000f82e00000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1418096c04660000000000000000000000000008a404a2027900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x92c044601fb00ed9a0000000000000e88a7c40432024100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1eb00e1aa6acd000000000d0886e403c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd98062d600000000000006046352000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xd97e62bf2d63800000000583a301b9a8dc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2bb09418492c2000000000d97e62bf2c6414b1ca07050392b1b980dcd46e00000000240a53c52ac2900000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x2cb09498496c244611eb08d98462bf2c7f8000098784c3c0000158ecc06e6a373c14a18a52852a22958148000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock43 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9ac246611fb08e20a63072d8014c0099244c1a260f14074b03a603e37161f0a51452982900000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xee0c6b06000000000a1224c92260f1407000000000340b9d05c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x509300001407c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x58992b4a15260b03e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x8b08000000000d16260b52f4d97a54bd2c601f340c000000000881900000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xe9686eb234599a254d12a689536481d0600000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x7ab63b5980000000000003b461ea3c0000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x88b3425980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock44 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x96b34959a3acc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x5059a72cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x5759aaacc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0x31a3000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock46 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x9ac100000000000000000000000000000000004c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x39085ac42c821000000001418096c0466000000000000003d6700000000000004520251013c8000000000310b9a45ce02e00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1ac42c821000000000000092c044601fb000000000037671bb38000000003e202190120800000000000001885cd22e00000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xc8210000000000000000000001eb00e18066d60000000000000644637201e100000000000000000000000c42e00000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xd98062c02d66800000000584530201a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x5ec02a6a93b3400004c44292017100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1418492c200000000000005ebf2a5f92b2400000000241e948dcb86e000000000000120529e2900000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock47 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x96c244611eb08d9845ec22a5f92afc884a4038201d120dca46e5c3735149e0a50c52942900000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x9ac246611fb08e18462c22a8292c0489163e1a1f0d90074907c523b30149b8a4f8528a294c148000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x67072d8313c18000040911f0d9007000004c1d2c0b990b40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x204c9007c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x37840000000004cb1244d11a6c903e4c1f000000000d832000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x3d841bc20000058b4295914254a12a50972c0c00000d832781900000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x64b52f5b16accb52a5a952f47990600000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x36599a2cc0000000000001b2300000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock48 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x3d599dacc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x4459a12cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4b59a4acd1d6600000000000000000928c00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1396600000000000000000000050460000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x55462ba3000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock50 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2eb64000000000000000000000a2d00000000000000000000002e104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x155b20000000000000000000000000000000000000000002a108000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x104210000000000000000000000000000009adb000000000000000004368000000000000000002610c00000000000000000000000000000400b800000000000000000000000000000000000000000000000000000000000
  | 3 => 0x3a08400000000000000000000000004660800000000000000000000000000000000022900000000000000000000000000072170000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xcc215f10ac0854442942144601fb040000000000001ab480000000000001f1010c8090404f172b0b9745cc82e00000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x5f10ac0854442942100001eb00e18066c1000017b38bd9c000032201b900f08000004817278b9585cba2e00000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x2c08544429421000000000d98062c02c6a94b38a59c52ce2b2018100d48000000000240b93c5cac2e00000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x14442942100000000000005ec02a6012b5800000000242314900b8800000000000001205c9e2e00000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock51 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x942100000000000000000000011b007d9a00001e2291100000000000000000000000902e00000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x44611eb08d9845ec2000011afc799036c71a1c8e8dc886e00002e149a8a4f052862900000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x2e44552249ac346619fb08e18462c22a6111b0879fe3616181e0c0fc747644372914980a4dc527c294515260ad5012b809000000000000000000000000000000000000000000000000000
  | 3 => 0x66c22c8292c1c7e0c370018490c078683a3c1d2416958b0c852000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x14c20000000001a498c270683e00000000140640000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x17c20a61000001e5a0ea5071303c1f000014064b832000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1ac20be105308245a90ad8852a4296240c14064b832681900000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x428500000000000002b59142cc000000002846152400000000000002100800000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock52 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa10a00000000000000000315b17accb5660000000017a30000000000000000000000a002000000000000000000000000000000000000000000000000000
  | 1 => 0x1b2ccd1660000000000000d918000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x1eacced660000000000000ed187a8c00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x222cd096600000000000000000848c44468000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x25ae400008eb300000000000008ea8494625a3800000000000000000000000000000000000000000000000000000000000
  | 5 => 0x29ae000000000000000000000000000000000014c9c0000000000000000000000000000000000000000000000000000000
  | 6 => 0x2dadc00000000555400000000000005554000000000b64e000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock53 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x31aa000000000000031aa000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock54 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0x9ed900000000000000000436821b4000000000000000001388200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0xd02100000000000000000476ca1b640000000000001e34000000000000021105188400000000000000000cc2e00000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xd0216110ad0840000000000001fb6cedb2000000001ab40d5a0000000001d108f8860000000000001605cbe2e66170000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xd0216110ad0854c42982145109f088e18266db000000000b9a0000000001910cdc8078404317250b9445cb02e5f17330b800000000000000000000000000000000000000000000000000000000000
  | _ => 0x2d0854c42982145109f084dc4262c12c60800009da44ed2000015900c0806a403c17218b9285ca22e58170000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock55 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x982145109f084dc4260212a6012b04859c42ce221412100a4805c4035171e0b90c5c942e00000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x45109f084dc426021000011b0079aa36ce1b670e900888000002e171a8b8f05c862e00000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x1f084dc42602100000000071802ed600000b1186c8000000000170b8d45c782e00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x9d1146891fb0ce18662c22a6111b0871842ebf1412890e8586e36372214948a4c0526e2a3e15a302538120000000000000000000000000000000000000000000000000000000
  | 4 => 0x21444ea2466c32c6192b087a0a2f0714458886c483a2c3e1d16120a4ac54642b3a04a102400000000000000000000000000000000000000000000000000000000000
  | 5 => 0x86103708000009264483e00001a0c900640000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x9e1043081b840b2d455362c1f1a0c900649832000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1a428b6164f0822528eac8696634951c481006498325a0234010000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock56 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x42851dc28d2140000000011ad885660000214611a3c0000000034011d80908040000000000000000000000000000000000000000000000000000000
  | 1 => 0x21428000000000000152cca1660000000014230a91a000000000000108040000000000000000000000000000000000000000000000000000000
  | 2 => 0x18ae4bd665ab3000016aa0bd18628e00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1cae0d96668b3000000000d1506c8d39270000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x20adcf57276b33b5400000ed5076a83d472093800000000000000000000000000000000000000000000000000000000000
  | 5 => 0x115700000425400000000084a800002293800000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1356e0000495424aa0000092a8495400001349c0000000000000000000000000000000000000000000000000000000
  | _ => 0x282a00000000050540000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock57 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2baa00000000000002baa000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock58 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x2f1280000000000000000000008ada00000000000008acb0000000000000000000002e0c00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x15894a04a000000000000000003d6d0000000007acb000000000000000004e182a0c40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x9c4c48252112800000000376d1ab70d5a06ad1376580000000080414618a60d00000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x9c22471120130e8946ad9000017b68b9a05cd02f6580000d08270423e1a228b9305c000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock59 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9c214710a0088e444644c2d6c94b689db84ed0276894b2cb084604337171f0b9145c982e00000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x9c214710a0084e44264222b1112b6c85b440d020681109c9086524030171b8b8f85c8a2e4c170000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x2ea79553e9c234711a0084e44264212b1092088798232de19690d898748044402917180b8dc5c7c2e4519a60d55020b810000000000000000000000000000000000000000000000000000
  | 3 => 0x9e9e474fa008ce44664212b109208474422ec113670a0a0588036402217148b8c05c6e333e1aa304138200000000000000000000000000000000000000000000000000000000
  | 4 => 0x20a78e53e64232b119208474422c21106a86b383c8028401b17110b8a466603538082004000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x69112c8912b0c79862ec2108286858287e1e3b16148e8a89056580934048000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x14450822e330c138406c2029381820120c8c80c8016500b00000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x368a174509a2e3f0c19840a2943d641c98120c8c0647c064c0b2e059b02c00000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock60 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x89143c8a1a45cb6144d0a1f858d298556c26b315478c0647c044c022d011a02cf016880b000000000000000000000000000000000000000000000000000
  | 1 => 0xd2145b0a268810a9c716634b31a540e2347c9e4c022d011a00800000000000000000000000000000000000000000000000000000000000
  | 2 => 0x69102e87144388d7242b3215410aa08d1c4e4f2d279a00800000000000000000000000000000000000000000000000000000000000
  | 3 => 0x790e368700000ad7050b32854142a0a152564e00001a93cec9e0000000000000000000000000000000000000000000000000000000
  | 4 => 0x890e000000000cd6e5eb92f5417aa0bd505eaa3327000000000864f000000000000000000000000000000000000000000000000000
  | 5 => 0x6eb836541b2a0d9506ca9372b8000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x7eb73d579eaa000007aa83d551f95c00000000000000000000000000000000000000000000000000000000000
  | _ => 0x4557222a0000000004454a295c00000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock61 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4d56a5abc00000000000025aa934ae0000000000000000000000000000000000000000000000000000000
  | 1 => 0x29ab8000000000000000014cae0000000000000000000000000000000000000000000000000000000
  | 2 => 0x2dab4000000000000000000000b657000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock62 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x1bb6800000000376580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock63 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2212800000000000000000bdb400002f6580000000000000000210c00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xf0946c4a000000000a5b44edc276894b2c0000000034181d0c40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x684c2e2514128000042da206810b2c00004c412c18990d00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x68222d1113130809436da196e0cb446d963c42241a158b8c85c000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x21a78ed3e68232d11930887c44304c136d09340504e2c431d17120b8ac6664353a082104000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x6a9e2d4f9308c7c463022111105b78344c1e4016170e8cc906a581034080000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x13a787d3e3023111185088159e10400f198b0d478204c1000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x3514128b85c30161208200b018902c6816000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock64 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa2284114188b88c30314c0eb60a0c8880c6016400b28058000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1b450ba284d171f850c4404d4e1cb30e548893c60043e0226059702cd8160000000000000000000000000000000000000000000000000000000
  | 2 => 0x2688104386a1c2ab915540aaa8649e3e4f26010000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x2e871443800003ab81c540e2a474ae000027279693c00000000000000000000000000000000000000000000000000000000000
  | 4 => 0x36870000000004ab7235791aa08d544a57000000000d49e0000000000000000000000000000000000000000000000000000000
  | 5 => 0x2b57152a0a952565700000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x335698abc000062aa332b8000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1cab800000000392b8000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock65 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x20ab40000000000002095c00000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock67 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x52da000014b2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x216d10b2c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x15128000000001b6d0cb746d9600000000140c00000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x8894384a000009b684d9600001a18100c40000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x14a78853e344c14250712c2dba1acb12188c0d88020501000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x369e134f8613018960acc0a1b090406820000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock68 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x6a84154400010409060480000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1a8a094502a32090f032c0502c4816340b00000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x5114208a0c4644a1c190e095805960449e300b20059402c00000000000000000000000000000000000000000000000000000000000
  | 3 => 0x104386a1c000011570895c0000324f1f278000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x144380000000019568bac064ae000000001393c00000000000000000000000000000000000000000000000000000000000
  | 5 => 0xfab87cae000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x13ab400004e5700000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock71 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x21b5c00000000000021b28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xedae000000001db28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xd5ae66d8000019b50d59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x5ad72c5e1634cb59400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x38238000000005048256c12af095a84eca000000000d85e000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x1811ca88e000020240f2f079a63eca0000140bcb85e000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0xa08e44471c240c1245d782ed41b62100bc9864000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x374e97a74a00e42051a238a120442820d314120c0c87c1a4c0f2e071b03800000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock72 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa53a429d1a0389814309214140d0408834601e400e28070000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1b5009a8c30a60a730577051b44822341100000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x4ea01f500ba8c40a61253047a03a1c38d82c111e089304400000000000000000000000000000000000000000000000000000000000
  | 3 => 0xd2265913248b0eb8c59c61f150c2a04a0438f42a5e1c2f92028b014680a000000000000000000000000000000000000000000000000000
  | 4 => 0x2144cea2665162b719238c762a2d1813520816844ac2a7b1c3011978a8be640a3a0521028000000000000000000000000000000000000000000
  | 5 => 0x15c5492303d0d1a810bab05cb632561d2b11984a8c0625e000000000000000000000000000000000000000000000000000
  | 6 => 0x19460b21a4d0d00000faac78b43e55000012958ac9a6261000000000000000000000000000000000000000000000000000
  | _ => 0x1d434d21a0000000013aac95584a5b272a800000000664d392680000000000000000000000000000000000000000000000

private def anchorRowsBlock73 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2143400000000000000000b55600002d2a8000000000000000020934000000000000000000000000000000000000000000
  | 1 => 0xd556000000001a95400000000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock74 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0xbad70000000000000000000002eb28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x556b800000000000000002ab28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock75 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4f6ba6b6000000000000026b513d9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x23b5d1978000000002334d1d9400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x21120fdb07ebc00001faecfda882ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0xe89070bc385d9c2ece1a672ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x8c47000000000d8906449315e18aecc57662d43562000000000882f00000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x3e239c11c00005c482b0a152eca97654d32d6200000d85e782f00000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x1b11cc08e54482624920508d7646bb256314b10b85e683200000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1b010bc0a504722240f850742638bb1e629109098645a0c34060000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock76 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x8a9d3d4e9b01cbc08500421028d12460282c13175d0d8207c184c0c2d069a03cf01c880e000000000000000000000000000000000000000000000000000
  | 1 => 0x1ba74bd3a500721020d0184ce0221510750a17060c63e0d260797038d81c0000000000000000000000000000000000000000000000000000000
  | 2 => 0x52a021518d14c4ce81a720b7886bb448ce306d20089404400000000000000000000000000000000000000000000000000000000000
  | 3 => 0xd5405aa025518f14c5ca620530a7f061dc3d062a6a1c3612044b0226811000000000000000000000000000000000000000000000000000
  | 4 => 0x20a80e54062a32a291194870a02a500f7d063cc390826841a33109a0a0d660113808a0044000000000000000000000000000000000000000000
  | 5 => 0x4e89a344cfa2c6ee3307194b8889c436e2166f899d444fc2a791a3c90974a0ba5e5e362f9f02918149c0a0000000000000000000000000000000000
  | 6 => 0xb9135489a645915c67ce3377118388a5c444e21d818d1505cfe2e811c3d109e4a0ba5e5d362e9e97910be980a54052e0280000000000000000000000000
  | _ => 0x1bb88c1c45315248210a9078b23c5a1f2b119eca0f45e5d362e9e97510ba965e0000000000000000000000000000000000

private def anchorRowsBlock77 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x1f388de2a61182c811440895584a59252d93958acac5e7b36301e97510ba965d0000000000000000000000000000000000
  | 1 => 0x22c54fa30710d348100000b55658592c2d1695400006656372b1e98510c0965d0000000000000000000000000000000000
  | 2 => 0x264611a1a810d000000000d55666ac332c9996cd4aa000000001f959149a96610000000000000000000000000000000000
  | 3 => 0x2a4353a1a0000000000000000076ab000000000ecaa000000000000000009a4d5326800000000000000000000000000000
  | 4 => 0x2e43400000000000000000000086ab000000000000086550000000000000000000002d9340000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock79 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2caf00000000000002caec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x1497600000000292ec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x5024000012d7896bb000025aed2d7600004f62000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x24120000088bb000000001117600004762000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x2212100927c143d5d80000f5767abb3f6321b100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0xf090721437098000000006cbb38629db100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x6849320a1804c00005ebb315d19b180000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x440200000000000002d0a1584c000000002a5d163140000000000002103000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock80 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x44021e810d808000000001305090260000235d12ae80000000034061d83108180000000000000000000000000000000000000000000000000000000
  | 1 => 0xd8085e042803109c07c2a3a131c5e8f39088b84c632d061a03000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x2803109b86cde3015175e8bbb06dca406226318000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x109d06ce20000127e09bb40000346420338000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x21a80ed4066a32c299294c78a62e74127c88bc450ec2c861d32919a8a8d864113a08a1044000000000000000000000000000000000000000000
  | 5 => 0x4f5023a80fd4670523129151408ca038501670893cc4cf02a871a4210998a0cc5e6836359f04518229c110000000000000000000000000000000000
  | 6 => 0x7a52362817940000000001b700b3f400002a8a1a420000000005a6634331d9a0000000000000000000000000000000000000000000
  | _ => 0x129c686e23c710000000000000226f8eba069ce327d1c3c909e400005a5d342e9d97508ba00000000000000000000000000000000000000

private def anchorRowsBlock81 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2c38d45c494e200000000000005ce2296f9237c84ea3e7c1f3f119e4a0f25a79342e9d97508ba925d0000000000000000000000000000000000
  | 1 => 0xf1c46ae2306f95c0c00004a7f253f80000a8f45e79343c9d97508ba925d502eab9740000000000000000000000000
  | 2 => 0x253890dc478e2378199410000000002c2c800000000627b363d1d9e508ba925d502eab97578baca5d00000000000000000
  | 3 => 0x28b8929c400003e821d40800000000332c9996400000000392b1e9ec0000000000002b97578baca5d00000000000000000
  | 4 => 0x2c388000000004681214080000000000001d1640000000000002095914ac00000000000000000ca5d00000000000000000
  | 5 => 0x4e81000000000000000002096504b2000000000000000009a560000000000000000000000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock83 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x32aec00000000000032aec000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0xbc480000000015d7600000000000015d76000000002eb100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x562400000000000000000000000000000000002ab100000000000000000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x2712530289413000000000000092bb4b5d26b180000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x11c288a1300000000000000000445d233140000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x80143e0980000000000003d5d1fae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x3909800000000000000001c2e80000000000000000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock84 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xa4040000000000000000000001904c00000000000018ae8000000000000000000000a00c000000000000000000000000000000000000000000000000000
  | 1 => 0x2201000000000000016854ac2600000000152e8b1c8000000000000108180000000000000000000000000000000000000000000000000000000
  | 2 => 0x6c062f37149bc982a4813235e91af495cc52e52e311a18c00000000000000000000000000000000000000000000000000000000000
  | 3 => 0x2f37149b800003e701e5f0f3a87dd6000028311718800000000000000000000000000000000000000000000000000000000000
  | 4 => 0x149c4000000001a7c8cbc46dda000000001419000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x33299614c94e83e711a7c8c3f065da36ed1e42921a4acca626a000000000000000000000000000000000000000000000000000
  | 6 => 0xbaa0555026a8d18a47e52382818940a8a046511d708c3f861ea34771d4190a1ca0cc5e6636331e9a110d698115408ae0440000000000000000000000000
  | _ => 0x88503d281b140bca0000022700ebe869e634f31c4210a1000005a6634331d99908cc00000000000000000000000000000000000000

private def anchorRowsBlock85 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x92500000000000000000000001138079e400001d4490a100000000000000000000008e660000000000000000000000000000000000
  | 1 => 0x159c40000000000000000000002e6f94b7c91d20000000011a00a0f25a7900000000000008e5d4e2e800000000000000000000000000000
  | 2 => 0x323880000000000000000000000000356f9837cadd050e7273e139f4a8f25e79343c8000000008e5d4e2eaa9740000000000000000000000000
  | 3 => 0x3c6f9bb7cc9be00002d3e169f000006279363c9d9e400008e5d4e2eaa97570ba000000000000000000000
  | 4 => 0x90e2436f9f37c000000000000199fc0000000000001e9e508f28e794e2eaa97570bac65d00000000000000000
  | 5 => 0x159c40000000022c0c000000000000000000000000000000000110f400000000000000000000000003897400000000
  | 6 => 0x32388000000000000264100000000000000000104b200000000000000000967b000000000000000000000000000000fe5d
  | _ => 0x2a408000000000000000000000000000000000000000000532b000000000000000000000000000000

private def anchorRowsBlock86 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2e4080000000000000000000009e590000000000000000000002d9580000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock87 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x2d0516026000000000000000000000575d2cae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0x14c260000000000000000000000000292e80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x981300000000000000000000025ae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock88 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x1c84c00000000000000000e174000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0x1a054c8266013000017af4c57466e600000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x7a6e373700000b4e056152a5e952f4a9d45ae500001b188f0c40000000000000000000000000000000000000000000000000000000
  | 4 => 0x37370000000004e6f255f12af495d84eeb000000000d8c40000000000000000000000000000000000000000000000000000000
  | 5 => 0x103f085da000000000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x199d0b4e24e710000103e47de242ed000013208b0ce6469000000000000000000000000000000000000000000000000000
  | _ => 0x134a48c503f281c140c4a25451247d903e47dde3ef0223b12218a5065e6a36331e99910cc96680000000000000000000000000000000000

private def anchorRowsBlock89 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x965044281e940d8a05e5029701238481e640f3213c11a1ca1085a8434331d99908cc92660000000000000000000000000000000000
  | 1 => 0xa050492800000000000002e7014b8091fa0000000011a28a1085a8400000000000008e664e33000000000000000000000000000000
  | 2 => 0x17380a5f44cf2000012a20a1085a84000000000000000000000000000000000000000000000000000
  | 3 => 0x1ab7cc1be58e7000000000acfc5e79343c80000000000000000000000000000000000000000000000
  | 4 => 0x1e37cddbe64e900000000000006280363c9d9e4000000000000000000000c25d00000000000000000
  | 5 => 0x486fa1b7cf9be000000001a9f0d4f8000000001e9e508f28e790000000000000c25d682e8000000000000
  | 6 => 0x4f6fa537d15be0000000000000ecf8000000000000110f292794e3c800000000c25d682eb797400000000
  | _ => 0x131be000000000000000000000000000000000096790000000000000000000000000000000000

private def anchorRowsBlock91 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x3304c0000000000000000000000000000032ae80000000000000000000000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock92 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x2004cf8260000000000000f5747eba00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x1d9c0e42a6e13000000000d97a70e43b728000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x8a6e000000000d4de6415315e98af4c57a62ec35728000000008862000000000000000000000000000000000000000000000000000
  | 5 => 0x2c7b962f8b1d45aeb00000000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x143e4000052ed00000000000000000000000000000000000000000000000000000000000000000000
  | _ => 0x1d9c4d4e200000000143e499f84eed297680000000068643a3380000000000000000000000000000000000000000000000

private def anchorRowsBlock93 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x9a5046281f944e0a262742c7c143e499f84cef277694bb4b10a608637329e9a910cc96660000000000000000000000000000000000
  | 1 => 0x164a0a4504b2822140f4a06c50307095b8400004cf5267a80000ad065e8734421d99908cc926650332b9980000000000000000000000000
  | 2 => 0xae5050282494000000000357018380adf450f32879943cca9085e8434420000000008e664e332a9980000000000000000000000000
  | 3 => 0x1ab80c1c058f2000000000ad125e84344200000000000000000000000000000000000000000000000
  | 4 => 0xd5c060fd00000000000005e8a344200000000000000000000000000000000000000000000000
  | 5 => 0xf1be6ee83473800000000667d363c9d9e4000000000000000000000000000000000000000000
  | 6 => 0x2437d0dbe7cdf3a738000000000000393f1e9e508f28e790000000000000000000000000000000000
  | _ => 0x27b7d29be8adf0000000000000000000000000110f292794e3c800000000000000000000000000000

private def anchorRowsBlock94 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2b37d45be98df0000000000000867c00000000000009679503caa9e4000000000000000000000f65d
  | 1 => 0x161be0000000000000000000000000000000000000000002b9e40000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock96 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x2604c00000000000000000000096ba00000000000000000000000000000000000000000000000000000000000000000000
  | 3 => 0x2385514260000000000000000088ba46720000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x219bd002a7c133d5e80000f57a7abd3f7321b9400000000000000000000000000000000000000000000000000000000000
  | 5 => 0x7270385f1c2f4e17a70ea39758000000000000000000000000000000000000000000000000000000000000000
  | 6 => 0x347b19af8000066ec35758000000000000000000000000000000000000000000000000000000000000000
  | _ => 0

private def anchorRowsBlock97 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x219c400000000000000000b9f200002f768000000000000000021190000000000000000000000000000000000000000000
  | 1 => 0x4d28a3144fce87271347c00000b9f25aef2d7817bb40000688238429f1a514ca966a0000000000000000000000000000000000
  | 2 => 0x3394180a0b25052282594110a07a513770993ec000000002d77800000000648637419da1d08cc926650332b99978ccca6600000000000000000
  | 3 => 0xbc5057282814124a000003c701bb80c9c200002e79973cc0000628736421da1000008e664e332a99970cc000000000000000000000
  | 4 => 0xc6500000000000000000000001e380ddc064fd0000000000000628a36421da10000000000000000000000c26600000000000000000
  | 5 => 0xf1c06efa3479000000000668836421da10000000000000000000000000000000000000000000
  | 6 => 0x78e03879000000000000037449da10000000000000000000000000000000000000000000
  | _ => 0x121be86df3e74800000000000000001ea0108f28e790000000000000000000000000000000000

private def anchorRowsBlock98 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x13dbe94df45742139c000000000000209f510f292794e3c800000000000000000000000000000
  | 1 => 0x159bea2df4c6f800000000000000000000000009679503caa9e40000000000000000000000000
  | 2 => 0x3137d75beb0df000000000000000000000000000000000000002b9e570f2c27900000000000000000
  | 3 => 0xbedf000000000000000000000000000000000000000000178f2000000000000000000000
  | 4 => 0xccdf00000000000000000000000000000000000000000000000ca7900000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock100 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0x2984c0000000000000000000000000525d0000000000000000000000000000000000000000000000000000000000000000
  | 4 => 0x2705530269413000000000000092bd4b5d26b9800000000000000000000000000000000000000000000000000000000000
  | 5 => 0x11ce00000445e80000000088bd000023b9400000000000000000000000000000000000000000000000000000000000
  | 6 => 0x826f3f5f1faf400007ebd3f7620bac00000000000000000000000000000000000000000000000000000000000
  | _ => 0x1d3dc000000003b758000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock101 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0xd9f2000000001bbb400000000000000000000000000000000000000000000000000000000000
  | 2 => 0x269d11ce28271000000000d9f268fc34779abb4ddda000000002020918ce98690000000000000000000000000000000000
  | 3 => 0x19ca0c050592800000000000003e7d9d3e00000000034779a3bc000000003a429f2180000000000002b99978ccca6600000000000000000
  | 4 => 0xca505e282b94140a0925043701f3840000000000001a3d40000000000001ea1d09088e844e332a99970ccc66600000000000000000
  | 5 => 0xd45063280000000000000487021b80f9c0000000001b3ccd9e6000000001ea1109088e840000000000000c26668330000000000000
  | 6 => 0x243810dc07ce03a79000000000000039449ea1109088e840000000000000000000000000000000000
  | _ => 0x121c086e03e7e800000000000000001ea2909088e840000000000000000000000000000000000

private def anchorRowsBlock102 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x90e00000203c80000000000001fa2000008e840000000000000000000000000000000000
  | 1 => 0x9edf00002339c0000000000000000114fc00004e3c800000000000000000000000000000
  | 2 => 0xacdf0000263a4000000000000000000000968000002a9e40000000000000000000000000
  | 3 => 0x189bebadf586f80000000000000000000000000000000002b9e570f2c27900000000000000000
  | 4 => 0x1a5bec8df5f6f80000000000000000000000000000000000000178f2c679683c8000000000000
  | 5 => 0x666f8000000000000000000000000000000000000000000ca7900000000000000000
  | 6 => 0
  | _ => 0

private def anchorRowsBlock104 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x2d04d6026000000000000000000000575d2cae800000000000000000000000000000000000000000000000000000000000
  | 5 => 0x2a9c0000000000000000000000000000000000155ca0000000000000000000000000000000000000000000000000000000
  | 6 => 0x13cde00004b5ea5af4000096bd4b5e800013dca0000000000000000000000000000000000000000000000000000000
  | _ => 0x467ba32f800000000467523bac00000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock105 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x213d800000000000021bac00000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0x2a9c53ce20000000000000000078f9000000000f5da000000000000000009c645433800000000000000000000000000000
  | 4 => 0xce5000000000000000000467c213e00000000000001dbbc00000000000021209190a00000000000000000ca6600000000000000000
  | 5 => 0x1cca0000000000000000000000000022b840000000000000000000000000000000001150600000000000000000000000003899800000000
  | 6 => 0xe2506a2831940000000004f702538115c00000000000000f1e60000000000001110892844e42000000000c26668333799800000000
  | _ => 0x27b8129c08ae000000000000000000000000001110892844e42000000000000000000000000000000

private def anchorRowsBlock106 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x13dc094e0457d213c800000000000020a21110892844e42000000000000000000000000000000
  | 1 => 0x9ee00000233c800000000000000001151200004e42000000000000000000000000000000
  | 2 => 0
  | 3 => 0x139ce000000000000000009a7d0000000000000000000000000000000000
  | 4 => 0xc4df00000000151ce000000000000000000000533f000000000c27900000000000000000
  | 5 => 0xd2df000000000000000000000000000000000000000000000000000683c8000000000000
  | 6 => 0xe0df00003337c00000000000000000000000000000000000000ca790000379e400000000
  | _ => 0x726f800000000000000000000000000000000000000000000000000389e400000000

private def anchorRowsBlock108 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x3304c0000000000000000000000000000032ae800000000000000000000000000000000000000000000000000000000000
  | 5 => 0
  | 6 => 0x2e9bc00000000575e8000000000000575e800000000bae5000000000000000000000000000000000000000000000000000
  | _ => 0x292f400000000525e8000000000000000000000000000000000000000000000000000000000000000

private def anchorRowsBlock109 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x4e7b26af800000000000026bb13dd60000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0x2e9c400000000000000000000088f900000000000008aed0000000000000000000002e1900000000000000000000000000
  | 5 => 0x4e7c00000000000000000213bd09de000000000000000009c820000000000000000000000000000000000
  | 6 => 0x4094000000000000000000000000000000263ec0000000000000000109de000000000000000009886000000000000000000000000000000fe66
  | _ => 0x131c2000000000000000000000000000000000096870000000000000000000000000000000000

private def anchorRowsBlock110 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xfa500000000000000000000002b38145c098e0000000000000088f30000000000000968450422aa10000000000000000000000f666
  | 1 => 0x159c0a2e04c7000000000000000000000000000968450422aa100000000000000000000000000
  | 2 => 0xace00000263f4000000000000000000000968a00002aa100000000000000000000000000
  | 3 => 0x139e4000000000000000009a880000000000000000000000000000000000
  | 4 => 0
  | 5 => 0
  | 6 => 0xb8e70000000000000000000002d9f40000000000000000000000000
  | _ => 0

private def anchorRowsBlock111 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xf8df0000000000000000000000000000000000000000000000000000000000000000f679
  | 1 => 0
  | 2 => 0x4037c0000000000000000000000000000000000000000000000000000000fe79
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock113 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2caf40000000000002caf400000000000000000000000000000000000000000000000000000000000
  | 1 => 0x2a3dc0000000000000000155d60000000000000000000000000000000000000000000000000000000
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x2a3e00000000000000000000000000000000000000000005442800000000000000000000000000000

private def anchorRowsBlock114 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0x161c00000000000000000000000000000000000000000002ba100000000000000000000000000
  | 2 => 0x3138175c0b0e0000000000000000000000000000000000000002ba117108c28400000000000000000
  | 3 => 0x189c0bae0587000000000000000000000000000000000002ba117108c28400000000000000000
  | 4 => 0xc4e000000000151e40000000000000000000005344800000000c28400000000000000000
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock117 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x32af400000000000032af400000000000000000000000000000000000000000000000000000000000
  | 1 => 0
  | 2 => 0x2e3d8000000000000000000000baeb000000000000000000000000000000000000000000000000000
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock118 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0x2e3e0000000000000000000000a0ef0000000000000000000002e2080000000000000000000000000
  | 1 => 0
  | 2 => 0
  | 3 => 0xbee000000000000000000000000000000000000000000017908000000000000000000000
  | 4 => 0x1a5c0c8e05f700000000000000000000000000000000000000017908c68468420000000000000
  | 5 => 0xd2e000000000000000000000000000000000000000000000000000068420000000000000
  | 6 => 0xb8f20000000000000000000002da200000000000000000000000000
  | _ => 0

private def anchorRowsBlock122 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0xcce000000000000000000000000000000000000000000000000ca8400000000000000000
  | 5 => 0x66700000000000000000000000000000000000000000000ca8400000000000000000
  | 6 => 0xe0e000003338000000000000000000000000000000000000000ca84000037a1000000000
  | _ => 0

private def anchorRowsBlock126 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0x727000000000000000000000000000000000000000000000000000038a1000000000

private def anchorRowsBlock127 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0xf8e00000000000000000000000000000000000000000000000000000000000000000f684
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

private def anchorRowsBlock135 (n : ℕ) : ℕ :=
  match n % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0x403800000000000000000000000000000000000000000000000000000000fe84
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRowsTree8_0 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock0 n
  | 1 => 0
  | 2 => anchorRowsBlock2 n
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRowsTree8_1 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock9 n
  | 2 => anchorRowsBlock10 n
  | 3 => anchorRowsBlock11 n
  | 4 => 0
  | 5 => anchorRowsBlock13 n
  | 6 => anchorRowsBlock14 n
  | _ => anchorRowsBlock15 n

def anchorRowsTree8_2 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock17 n
  | 2 => anchorRowsBlock18 n
  | 3 => anchorRowsBlock19 n
  | 4 => 0
  | 5 => anchorRowsBlock21 n
  | 6 => anchorRowsBlock22 n
  | _ => anchorRowsBlock23 n

def anchorRowsTree8_3 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock24 n
  | 1 => anchorRowsBlock25 n
  | 2 => anchorRowsBlock26 n
  | 3 => anchorRowsBlock27 n
  | 4 => anchorRowsBlock28 n
  | 5 => anchorRowsBlock29 n
  | 6 => anchorRowsBlock30 n
  | _ => anchorRowsBlock31 n

def anchorRowsTree8_4 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock32 n
  | 1 => anchorRowsBlock33 n
  | 2 => anchorRowsBlock34 n
  | 3 => anchorRowsBlock35 n
  | 4 => anchorRowsBlock36 n
  | 5 => anchorRowsBlock37 n
  | 6 => anchorRowsBlock38 n
  | _ => anchorRowsBlock39 n

def anchorRowsTree8_5 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock40 n
  | 1 => anchorRowsBlock41 n
  | 2 => anchorRowsBlock42 n
  | 3 => anchorRowsBlock43 n
  | 4 => anchorRowsBlock44 n
  | 5 => 0
  | 6 => anchorRowsBlock46 n
  | _ => anchorRowsBlock47 n

def anchorRowsTree8_6 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock48 n
  | 1 => 0
  | 2 => anchorRowsBlock50 n
  | 3 => anchorRowsBlock51 n
  | 4 => anchorRowsBlock52 n
  | 5 => anchorRowsBlock53 n
  | 6 => anchorRowsBlock54 n
  | _ => anchorRowsBlock55 n

def anchorRowsTree8_7 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock56 n
  | 1 => anchorRowsBlock57 n
  | 2 => anchorRowsBlock58 n
  | 3 => anchorRowsBlock59 n
  | 4 => anchorRowsBlock60 n
  | 5 => anchorRowsBlock61 n
  | 6 => anchorRowsBlock62 n
  | _ => anchorRowsBlock63 n

def anchorRowsTree8_8 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock64 n
  | 1 => anchorRowsBlock65 n
  | 2 => 0
  | 3 => anchorRowsBlock67 n
  | 4 => anchorRowsBlock68 n
  | 5 => 0
  | 6 => 0
  | _ => anchorRowsBlock71 n

def anchorRowsTree8_9 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock72 n
  | 1 => anchorRowsBlock73 n
  | 2 => anchorRowsBlock74 n
  | 3 => anchorRowsBlock75 n
  | 4 => anchorRowsBlock76 n
  | 5 => anchorRowsBlock77 n
  | 6 => 0
  | _ => anchorRowsBlock79 n

def anchorRowsTree8_10 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock80 n
  | 1 => anchorRowsBlock81 n
  | 2 => 0
  | 3 => anchorRowsBlock83 n
  | 4 => anchorRowsBlock84 n
  | 5 => anchorRowsBlock85 n
  | 6 => anchorRowsBlock86 n
  | _ => anchorRowsBlock87 n

def anchorRowsTree8_11 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock88 n
  | 1 => anchorRowsBlock89 n
  | 2 => 0
  | 3 => anchorRowsBlock91 n
  | 4 => anchorRowsBlock92 n
  | 5 => anchorRowsBlock93 n
  | 6 => anchorRowsBlock94 n
  | _ => 0

def anchorRowsTree8_12 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock96 n
  | 1 => anchorRowsBlock97 n
  | 2 => anchorRowsBlock98 n
  | 3 => 0
  | 4 => anchorRowsBlock100 n
  | 5 => anchorRowsBlock101 n
  | 6 => anchorRowsBlock102 n
  | _ => 0

def anchorRowsTree8_13 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => anchorRowsBlock104 n
  | 1 => anchorRowsBlock105 n
  | 2 => anchorRowsBlock106 n
  | 3 => 0
  | 4 => anchorRowsBlock108 n
  | 5 => anchorRowsBlock109 n
  | 6 => anchorRowsBlock110 n
  | _ => anchorRowsBlock111 n

def anchorRowsTree8_14 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => anchorRowsBlock113 n
  | 2 => anchorRowsBlock114 n
  | 3 => 0
  | 4 => 0
  | 5 => anchorRowsBlock117 n
  | 6 => anchorRowsBlock118 n
  | _ => 0

def anchorRowsTree8_15 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => anchorRowsBlock122 n
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => anchorRowsBlock126 n
  | _ => anchorRowsBlock127 n

def anchorRowsTree8_16 (n : ℕ) : ℕ :=
  match (n / 8) % 8 with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => anchorRowsBlock135 n

def anchorRowsTree64_0 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_0 n
  | 1 => anchorRowsTree8_1 n
  | 2 => anchorRowsTree8_2 n
  | 3 => anchorRowsTree8_3 n
  | 4 => anchorRowsTree8_4 n
  | 5 => anchorRowsTree8_5 n
  | 6 => anchorRowsTree8_6 n
  | _ => anchorRowsTree8_7 n

def anchorRowsTree64_1 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_8 n
  | 1 => anchorRowsTree8_9 n
  | 2 => anchorRowsTree8_10 n
  | 3 => anchorRowsTree8_11 n
  | 4 => anchorRowsTree8_12 n
  | 5 => anchorRowsTree8_13 n
  | 6 => anchorRowsTree8_14 n
  | _ => anchorRowsTree8_15 n

def anchorRowsTree64_2 (n : ℕ) : ℕ :=
  match (n / 64) % 8 with
  | 0 => anchorRowsTree8_16 n
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorRows (n : ℕ) : ℕ :=
  match (n / 512) % 8 with
  | 0 => anchorRowsTree64_0 n
  | 1 => anchorRowsTree64_1 n
  | 2 => anchorRowsTree64_2 n
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | _ => 0

def anchorCode (p : Vec) : ℕ :=
  let row := (p.2.1+16).toNat + 33*(p.2.2+16).toNat
  ((anchorRows row) >>> (17*(p.1+20).toNat)) % 131072

def anchorDist (p : Vec) (s : Fin 48) : ℕ :=
  let code := anchorCode p
  (code >>> 9) + (((offsets (code % 512)) >>> (4*s.val)) % 16)

def distance (p : Vec) (s : Fin 48) : ℕ :=
  let (b,c,_) := fold p
  c + anchorDist b s

end OpenMath.A299896.FastBarTable

namespace OpenMath.A299896.BarTable

open BarData

def offsets : Array ℕ :=
  #[0, 0x443333555553335555522244444244424441333131302221, 0x555666420206660042266642020531151135311424242333,
  0x555666420316661043266642020531252135311424242333, 0x111000246460006624400024646135515531355242424333,
  0x111001246461006624400024646135515531355242424333, 0x111010246460006624401024646135515531355242424333,
  0x111000246460106624400124646135515531355242424333, 0x600533764642113011012111300465522112121453232433,
  0x653777531316661043246621100642252135121534242433, 0x635777531316641021066643120642252115321534242433,
  0x655777531316661043266643120642252135321534242433, 0x822766764645433011035411300665542114121554242433,
  0x822766764645533011035511300665542114121554242433, 0x833777753536643021046621300664452115121554242433,
  0x833777764646643021046621300665552115121554242433, 0x853777753536663043246621300664452135121554242433,
  0x835777753536643021066643320664452115321554242433, 0x855777753536663043266643320664452135321554242433,
  0x511422677771006524301024635366615431354352424433, 0x511422677771006624401024635366615531354352424433,
  0x511422677771006524301024646366615431355352424433, 0x60112100133354476611210013211245562112324532343,
  0x563666420317771153346620011531262245112425342343, 0x365466200117771153366642031511262245312425342343,
  0x565666420317771153366642031531262245312425342343, 0x282345100136674476634510013411265564112425542343,
  0x282355100136674476635510013411265564112425542343, 0x383466200137773375546620013511264465112425542343,
  0x583666420337773375546620013531264465112425542343, 0x383466200137774476646620013511265565112425542343,
  0x385466200137773375566642033511264465312425542343, 0x585666420337773375566642033531264465312425542343,
  0x151001235462247767700123546134536661345243524343, 0x151001246462247767700123546135536661345243524343,
  0x151001235462247767700124646134536661355243524343, 0x610534764753224122112111300465633222121454332443,
  0x160223211244355477611210013322346562112434532443, 0x660534753664356376512210202464545462111454532443,
  0x660534764774356376512211302465645462121454532443, 0x660534753664357477612210213464546562112454532443,
  0x662767531427672154335510000642363244111535342443, 0x662767531427672154335511100642363244121535342443,
  0x663777531427772154346621100642363245121535342443, 0x662767531427672154335510011642363244112535342443,
  0x663777531427772154346620011642363245112535342443, 0x862767753647674154335510200664563244111555342443,
  0x831756764755444122124301300665653223121555342443, 0x851756764755464144324301300665653243121555342443,
  0x861756764756574154324401300665663243121555342443, 0x832766764755444122135411300665653224121555342443,
  0x862767753647674154335511300664563244121555342443, 0x862767764757674154335511300665663244121555342443,
  0x863777753647774154346621300664563245121555342443, 0x863777764757774154346621300665663245121555342443,
  0x682767531447674376535510002642365464111535542443, 0x381445211246575477623400013522366563112535542443,
  0x581645431446575477623400013542366563112535542443, 0x681756531446575477624400013642366563112535542443,
  0x682767531447674376535510013642365464112535542443, 0x382445211246675477634510013522366564112535542443,
  0x682767531447675477635510013642366564112535542443, 0x683777531447774376546620013642365465112535542443,
  0x683777531447775477646620013642366565112535542443, 0x882767753667676376535510202664565464111555542443,
  0x871756764775466366524301302665655463121555542443, 0x881756764776576376524401302665665463121555542443,
  0x882767764777676376535511302665665464121555542443, 0x781645653666577477623400213564566563112555542443,
  0x881756753666577477624400213664566563112555542443, 0x882767753667677477635510213664566564112555542443,
  0x221112357572117735500024646246626641355353524443, 0x421312577772117735500024646266626641355353524443,
  0x521423677772117735501024646366626641355353524443, 0x241112357572137757700024646246626661355353524443,
  0x441312577772137757700024646266626661355353524443, 0x251112357573247767700124646246636661355353524443,
  0x536666431206640120177753131532151216422424253334, 0x356466211006660142377753131512151236422424253334,
  0x556666431206660142377753131532151236422424253334, 0x115010246350105623442267777135414533666242435334,
  0x115010246460105623442267777135514533666242435334, 0x115010246350106624442267777135415533666242435334,
  0x115010246460106624442267777135515533666242435334, 0x6121113001210310153376464212121214655323245334,
  0x338466213006640320177775353512151216644424255334, 0x538666433206640320177775353532151216644424255334,
  0x358466213006660342377775353512151236644424255334, 0x558666433206660342377775353532151236644424255334,
  0x228354113004530310176676464412141216655424255334, 0x228355113005530310176676464412141216655424255334,
  0x338466213006640320177776464512151216655424255334, 0x601543775642113011023222411466522113232453243434,
  0x626776542315530010077654231643241116432534253434, 0x626776542315531011077654231643242116432534253434,
  0x636777542316641021077754231643252116432534253434, 0x626776542315530110177654231643241216432534253434,
  0x636777542316640120177754231643251216432534253434, 0x813765775644323001045422411666532115232554253434,
  0x823766775645433011045422411666542115232554253434, 0x815765775644323001065444431666532115432554253434,
  0x816765764534422000076554431665431116432554253434, 0x826776764535532010077654431665441116432554253434,
  0x816765775644423001076554431666532116432554253434, 0x826776764535533011077654431665442116432554253434,
  0x826776775645433011076554431666542116432554253434, 0x826776775645533011077654431666542116432554253434,
  0x836777764536643021077754431665452116432554253434, 0x836777764646643021077754431665552116432554253434,
  0x836777775646643021077754431666552116432554253434, 0x212121357570006624412135757246615532466352435434,
  0x412321577770006624412135757266615532466352435434, 0x512432677771006624412135757366615532466352435434,
  0x214121357570006624432157777246615532666352435434, 0x414321577770006624432157777266615532666352435434,
  0x514432677771006624432157777366615532666352435434, 0x215121357570106624443267777246615533666352435434,
  0x106232224111210310154377564323221214665433245434, 0x606543777642213201054376653466522114654453245434,
  0x706654777643213211054376653566522114654453245434, 0x606543766532212310154377764465421214665453245434,
  0x628776544315530210077676453643241116654534255434, 0x628776544315530310177676453643241216654534255434,
  0x638777544316640320177776453643251216654534255434, 0x318454224113420300176577564523231216665534255434,
  0x518654444313420300176577564543231216665534255434, 0x618765544314420300176577564643231216665534255434,
  0x328454224114530310176677564523241216665534255434, 0x628776544315530310177677564643241216665534255434,
  0x638777544316640320177777564643251216665534255434, 0x817765777644323201065466653666532115654554255434,
  0x818765766534422200076576653665431116654554255434, 0x828776766535532210077676653665441116654554255434,
  0x818765777644423201076576653666532116654554255434, 0x828776777645433211076576653666542116654554255434,
  0x828776777645533211077676653666542116654554255434, 0x718654666533422300176577764565431216665554255434,
  0x818765766534422300176577764665431216665554255434, 0x828776766535532310177677764665441216665554255434,
  0x61112100133454576722321124211245663223324543344, 0x266355100006771253476753142411162346423425353344,
  0x266355111006771253476753142412162346423425353344, 0x366466211007771253477753142512162346423425353344,
  0x266355100116771253476753142411262346423425353344, 0x366466200117771253477753142511262346423425353344,
  0x183234000135674576744521124311265665223425553344, 0x283345100136674576744521124411265665223425553344,
  0x185234000135674576764543144311265665423425553344, 0x186244000025673475675653144311164566423425553344,
  0x286355100026773475676753144411164566423425553344, 0x286355100136773475676753144411264566423425553344,
  0x386466200137773475677753144511264566423425553344, 0x386466200137774476677753144511265566423425553344,
  0x186244000135674576775653144311265666423425553344, 0x286345100136774576775653144411265666423425553344,
  0x286355100136774576776753144411265666423425553344, 0x386466200137774576777753144511265666423425553344,
  0x122000246461217735511235757135526642466243535344, 0x142000246461237757711235757135526662466243535344,
  0x152001246462347767711235757135536662466243535344, 0x124000246461217735531257777135526642666243535344,
  0x144000246461237757731257777135526662666243535344, 0x154001246462347767731257777135536662666243535344,
  0x125010246461217735542367777135526643666243535344, 0x16121113002321421253476475212132324656324345344,
  0x66122002133454776753475366211245664645324545344, 0x76123102134564776753475366211255664645324545344,
  0x66122113023453675653476477212144564656324545344, 0x268355102006771453476775364411162346645425355344,
  0x268355113006771453476775364412162346645425355344, 0x368466213007771453477775364512162346645425355344,
  0x138243013004541421275676475312152326656425355344, 0x238354113004541421276676475412152326656425355344,
  0x158243013004561443475676475312152346656425355344, 0x168244013005671453475676475312162346656425355344,
  0x268355113006771453476776475412162346656425355344, 0x368466213007771453477776475512162346656425355344,
  0x187234002135674776764565366311265665645425555344, 0x188244002025673675675675366311164566645425555344,
  0x288355102026773675676775366411164566645425555344, 0x188244002135674776775675366311265666645425555344,
  0x288345102136774776775675366411265666645425555344, 0x288355102136774776776775366411265666645425555344,
  0x178243013024563665675676477312154566656425555344, 0x188244013025673675675676477312164566656425555344,
  0x288355113026773675676776477412164566656425555344, 0x600533786862115213212113522477724322243463333544,
  0x620533786882117435412113524477726542243463533544, 0x620533786882117535512113524477726642243463533544,
  0x602533788862115413212135744477724322465463335544, 0x602533788862115413212135755477724322466463335544,
  0x60112122353356678811212235223447772234334633454, 0x260112344573358678811212435245647772234354633454,
  0x260112355573358678811212435246647772234354633454, 0x62112124353356878811234457223447772456334635454,
  0x62112124353356878811235557223447772466334635454, 0x720645875864335233213212411576744332232464433554,
  0x610534786863225223212113522477734332243464433554, 0x720645886864335233213213522577744332243464433554,
  0x270334322355466588712311124433457672223444633554, 0x160223222354356678811212235333447772234444633554,
  0x270334322355466688812312235433457772234444633554, 0x740645875884337455413212413576746552232464633554,
  0x760645875884357477613212413576746572232464633554, 0x770645875885467487613312413576756572232464633554,
  0x470334544575468588712311324455657672223464633554, 0x670534764775468588712311324475657672223464633554,
  0x770645864775468588713311324575657672223464633554, 0x660534775884358578712212424476747672233464633554,
  0x760645875884358578713212424576747672233464633554, 0x670534775885468588712312424476757672233464633554,
  0x630534786883227445412113524477736552243464633554, 0x740645886884337455413213524577746552243464633554,
  0x360223444574358678811212435355647772234464633554, 0x470334544575468688812312435455657772234464633554,
  0x530423686883228646611113535377737752244464633554, 0x630534786883228646612113535477737752244464633554,
  0x350223466683248668811113535357737772244464633554, 0x550423686883248668811113535377737772244464633554,
  0x360223466684358678811213535357747772244464633554, 0x660534786884358678812213535477747772244464633554,
  0x760645886884358678813213535577747772244464633554, 0x670534786885468688812313535477757772244464633554,
  0x6121135221212512353378686224323424777333346445, 0x206121357441214512353378886246523424777353346445,
  0x206121357551214512353378886246623424777353346445, 0x26121135241214734553378688224325644777333546445,
  0x26121135241215735553378688224326644777333546445, 0x601543786862115213223223522477724323343463344545,
  0x702654886753214112134333522577623224343463344545, 0x702654886863215213234333522577724324343463344545,
  0x207343335222311411265488675434322325776443346545, 0x106232235221212512354378686334323424777443346545,
  0x207343335222312512365488686434323425777443346545, 0x603543788862115413223245744477724323565463346545,
  0x704654888753214312134355744577623224565463346545, 0x704654888863215413234355744577724324565463346545,
  0x706654888753214312154377764577623224765463346545, 0x707654888753314312165487764577623225765463346545,
  0x606543788752214412254378875477623324776463346545, 0x706654888753214412254378875577623324776463346545,
  0x706654888863215413254378875577724324776463346545, 0x407343557442313411265488875456522325776463346545,
  0x607543777642313411265488875476522325776463346545, 0x707654877643313411265488875576522325776463346545,
  0x607543788752314412265488875477623325776463346545, 0x503432688861115513323246866377724423577463346545,
  0x603543788862115513323246866477724423577463346545, 0x305232468661115513343268886357724423777463346545,
  0x505432688861115513343268886377724423777463346545, 0x306232457441214512354378886356523424777463346545,
  0x306232468661215513354378886357724424777463346545, 0x606543788862215513354378886477724424777463346545,
  0x407343557442314512365488886456523425777463346545, 0x607543788862315513365488886477724425777463346545,
  0x61112122353456678822322235223447773334334644455, 0x72123111244565687833432235222356774334334644455,
  0x72123122354566688833432235223457774334334644455, 0x27132124113432532364587586223243435767334446455,
  0x16121135222322522353478686224333434777334446455, 0x27132135223432532364588686224343435777334446455,
  0x63112124353456878822344457223447773556334646455, 0x74123113244565887833454457222356774556334646455,
  0x74123124354566888833454457223457774556334646455, 0x76123113244565887853476477222356774756334646455,
  0x77133113244565887864586477222356775756334646455, 0x66122124243455877853477588223346774767334646455,
  0x76123124244565887853477588223356774767334646455, 0x76123124354566888853477588223457774767334646455,
  0x47132124133434754564587588223245655767334646455, 0x67132124133454776764587588223245675767334646455,
  0x77133124134564786764587588223255675767334646455, 0x67132124243455877864587588223346775767334646455,
  0x53111135352346868822346668224437773577334646455, 0x63112135353456878822346668224447773577334646455,
  0x35111135352326846642368688224437753777334646455, 0x55111135352346868842368688224437773777334646455,
  0x36121135242324744553478688224335654777334646455, 0x36121135352326846653478688224437754777334646455,
  0x66122135353456878853478688224447774777334646455, 0x47132135243434754564588688224345655777334646455,
  0x67132135353456878864588688224447775777334646455]

def anchorCode (p : Vec) : ℕ := FastBarTable.anchorCode p

def anchorDist (p : Vec) (s : Fin 48) : ℕ :=
  let code := anchorCode p
  (code >>> 9) + (((offsets[code % 512]?.getD 0) >>> (4*s.val)) % 16)

def distance (p : Vec) (s : Fin 48) : ℕ :=
  let (b,c,_) := fold p
  c + anchorDist b s

end OpenMath.A299896.BarTable

namespace OpenMath.A299896.BarData

theorem shiftCount_eq_excess (u : ℤ) : shiftCount u = ⌈(u : ℚ) / 4⌉₊ - 2 := by
  have lo : 4 * ((u+3)/4 - 1) < u := by omega
  have hi : u ≤ 4 * ((u+3)/4) := by omega
  have lo' : (4 : ℚ) * (((u+3)/4 : ℤ) - 1 : ℚ) < u := by exact_mod_cast lo
  have hi' : (u : ℚ) ≤ 4 * (((u+3)/4 : ℤ) : ℚ) := by exact_mod_cast hi
  have hc : ⌈(u : ℚ)/4⌉ = (u+3)/4 := Int.ceil_eq_iff.mpr ⟨by linarith, by linarith⟩
  rw [← Int.ceil_toNat, hc]
  unfold shiftCount
  omega

theorem shiftVector_eq_smul (p : Vec) (n : ℕ) : shiftVector p n = n • p := by
  ext <;> simp [shiftVector, nsmul_eq_mul]

private theorem sum_on_chart {A : Type*} [AddCommMonoid A]
    (c : Fin 128) (f : Fin 66 → A) (inj : Function.Injective (activeRay c))
    (off : ∀ i, (∀ j, activeRay c j ≠ i) → f i = 0) :
    ∑ i, f i = f (activeRay c 0) + f (activeRay c 1) + f (activeRay c 2) := by
  let e : Fin 3 ↪ Fin 66 := ⟨activeRay c, inj⟩
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply off i
      rintro j rfl
      exact hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    _ = ∑ j : Fin 3, f (activeRay c j) := Finset.sum_map _ _ _
    _ = _ := Fin.sum_univ_three _

structure ChartModel (F : RationalFan (Fin 66) (Fin 128) Vec) : Prop where
  ray_eq : ∀ i, F.ray i = ray i
  inj : ∀ c, Function.Injective (activeRay c)
  chosen : ∀ p, hasPoint (chart p) p = true
  on_row : ∀ c p, hasPoint c p = true → ∀ j,
    F.coord p (activeRay c j) = (dot (row4 c j) p : ℚ) / 4
  off_row : ∀ c p, hasPoint c p = true → ∀ i,
    (∀ j, activeRay c j ≠ i) → F.coord p i = 0

namespace ChartModel

variable {F : RationalFan (Fin 66) (Fin 128) Vec} (M : ChartModel F)
include M

theorem on_excess {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) (j : Fin 3) :
    F.excess 2 p (activeRay c j) = shiftCount (dot (row4 c j) p) := by
  rw [RationalFan.excess, M.on_row _ _ hc, shiftCount_eq_excess]

theorem off_excess {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) (i : Fin 66)
    (hi : ∀ j, activeRay c j ≠ i) : F.excess 2 p i = 0 := by
  simp [RationalFan.excess, M.off_row _ _ hc _ hi]

theorem anchor_eq_foldIn {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) :
    F.anchor 2 p = (foldIn c p).1 := by
  unfold RationalFan.anchor
  rw [sum_on_chart c _ (M.inj _) (fun i hi => by rw [M.off_excess hc i hi, zero_smul])]
  simp only [foldIn, M.on_excess hc, M.ray_eq, shiftVector_eq_smul]
  abel

theorem cost_eq_foldIn {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) :
    (∑ i, F.excess 2 p i * length i) = (foldIn c p).2.1 := by
  rw [sum_on_chart c _ (M.inj _) (fun i hi => by rw [M.off_excess hc i hi, zero_mul])]
  simp only [foldIn, M.on_excess hc]

set_option maxRecDepth 8192 in
theorem core_iff_foldIn {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) :
    F.core 2 (fun i => variation i) p ↔ (foldIn c p).2.2 = true := by
  have eq (j : Fin 3) : F.coord p (activeRay c j) ≤ 2 + (1 : ℚ) + (variation (activeRay c j) : ℕ) ↔
      dot (row4 c j) p ≤ 4*(3 + (variation (activeRay c j) : ℤ)) := by
    rw [M.on_row c p hc j, show (2 : ℚ) + 1 = 3 by norm_num]
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 4), mul_comm (3 + _ : ℚ)]
    norm_cast
  simp only [foldIn, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨(eq 0).mp (h _), (eq 1).mp (h _)⟩, (eq 2).mp (h _)⟩
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    by_cases h : ∃ j, activeRay c j = i
    · obtain ⟨j,rfl⟩ := h
      apply (eq j).mpr
      fin_cases j <;> assumption
    · push Not at h
      rw [M.off_row c p hc i h]
      positivity

theorem anchor_eq_fold (p : Vec) : F.anchor 2 p = (fold p).1 :=
  M.anchor_eq_foldIn (M.chosen p)

theorem cost_eq_fold (p : Vec) : (∑ i, F.excess 2 p i * length i) = (fold p).2.1 :=
  M.cost_eq_foldIn (M.chosen p)

theorem core_iff_fold (p : Vec) : F.core 2 (fun i => variation i) p ↔ (fold p).2.2 = true :=
  M.core_iff_foldIn (M.chosen p)

theorem fold_eq_foldIn {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := by
  apply Prod.ext
  · exact (M.anchor_eq_fold p).symm.trans (M.anchor_eq_foldIn hc)
  · apply Prod.ext
    · exact (M.cost_eq_fold p).symm.trans (M.cost_eq_foldIn hc)
    · exact Bool.eq_iff_iff.mpr ((M.core_iff_fold p).symm.trans (M.core_iff_foldIn hc))

theorem value_eq_distance (p : Vec) (s : Fin 48) :
    F.value 2 length (fun t q => BarTable.anchorDist q t) s p = BarTable.distance p s := by
  simp only [RationalFan.value, M.anchor_eq_fold, M.cost_eq_fold, BarTable.distance]
  exact add_comm _ _

end ChartModel

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarHistogram

open OMA.S_oeis_a299896 BarData GeneratingFunction RationalFan

set_option maxRecDepth 16384 in
def freeRays (c : Fin 128) (p : Vec) : List (Fin 66) :=
  (((List.finRange 3).filter (fun j => decide (4 < dot (row4 c j) p))).map
    (activeRay c)).insertionSort (fun i j => BarData.length i ≤ BarData.length j)

variable {F : RationalFan (Fin 66) (Fin 128) Vec} (M : ChartModel F)
include M

set_option maxRecDepth 16384 in
theorem freeRays_nodup (c : Fin 128) (p : Vec) : (freeRays c p).Nodup :=
  (List.perm_insertionSort _ _).nodup_iff.mpr (((List.nodup_finRange 3).filter _).map (M.inj c))

set_option maxRecDepth 16384 in
theorem mem_freeRays (c : Fin 128) (p : Vec) (hc : hasPoint c p = true) (i : Fin 66) :
    i ∈ freeRays c p ↔ 1 < F.coord p i := by
  unfold freeRays
  rw [(List.perm_insertionSort _ _).mem_iff]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [M.on_row c p hc j, lt_div_iff₀ (by norm_num : (0 : ℚ) < 4), one_mul]
    exact_mod_cast hj
  · intro hi
    by_contra! h
    have off : ∀ j, activeRay c j ≠ i := by
      intro j he
      subst i
      rw [M.on_row c p hc j, lt_div_iff₀ (by norm_num : (0 : ℚ) < 4), one_mul] at hi
      exact h j (by exact_mod_cast hi) rfl
    rw [M.off_row c p hc i off] at hi
    norm_num at hi

set_option maxRecDepth 16384 in
noncomputable def axes (a : F.AnchorCell) (c : Fin 128) (hc : hasPoint c a.val = true)
    (ds : List ℕ) (h : (freeRays c a.val).map BarData.length = ds) :
    Fin ds.length ≃ F.Free a :=
  (finCongr (by simp [← h])).trans <|
    (List.Nodup.getEquiv _ (freeRays_nodup M c a.val)).trans <|
      Equiv.subtypeEquivRight (mem_freeRays M c a.val hc)

set_option maxRecDepth 16384 in
theorem axes_cost (a : F.AnchorCell) (c : Fin 128) (hc : hasPoint c a.val = true)
    (ds : List ℕ) (h : (freeRays c a.val).map BarData.length = ds) (j : Fin ds.length) :
    BarData.length (axes M a c hc ds h j).val = ds.get j := by
  subst ds
  change BarData.length ((freeRays c a.val)[j.val]'_) = _
  simp

set_option maxRecDepth 16384 in
theorem recurrence [Fintype F.AnchorCell] (cone : F.AnchorCell → Fin 128)
    (valid : ∀ a, hasPoint (cone a) a.val = true)
    (label : F.AnchorCell → Fin histogramGroups.length)
    (hweights : ∀ a, (freeRays (cone a) a.val).map BarData.length =
      (histogramGroups.get (label a)).1)
    (counts : ∀ j d, (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter fun a : Fin 48 × F.AnchorCell =>
        label a.2 = j ∧ BarTable.anchorDist a.2.val a.1 = d).card)
    (dist : ∀ x : Vertex, bar.edist origin x = ↑(BarTable.distance x.2 x.1)) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      numerator.getD n 0 := by
  let ds (a : Fin 48 × F.AnchorCell) := (histogramGroups.get (label a.2)).1
  let ax (a : Fin 48 × F.AnchorCell) := axes M a.2 (cone a.2) (valid a.2) (ds a) (hweights a.2)
  apply ChartAssembly.recurrence_of_distance_charts (fun a : Fin 48 × F.AnchorCell => label a.2)
    (fun a => BarTable.anchorDist a.2.val a.1) (F.labeled ds ax) _ counts
  intro x
  rw [dist, ← M.value_eq_distance]
  exact congrArg (fun n : ℕ => (n : ℕ∞)) (F.value_eq_weight BarData.length
    (fun s p => BarTable.anchorDist p s) ds ax
    (fun a j => axes_cost M a.2 _ (valid a.2) _ (hweights a.2) j) x)

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.BarHistogram

open BarData RationalFan

set_option maxRecDepth 16384 in
abbrev Digits := Fin 9 × Fin 9 × Fin 9
set_option maxRecDepth 16384 in
abbrev Code := Fin 128 × Digits

set_option maxRecDepth 16384 in
def numerator (c : Fin 128) (d : Digits) : Vec :=
  (d.1.val : ℤ) • ray (activeRay c 0) + (d.2.1.val : ℤ) • ray (activeRay c 1) +
  (d.2.2.val : ℤ) • ray (activeRay c 2)

set_option maxRecDepth 16384 in
def decode (u : Code) : Vec :=
  let v := numerator u.1 u.2
  (v.1 / 4, v.2.1 / 4, v.2.2 / 4)

set_option maxRecDepth 16384 in
def correct (select : Vec → Fin 128) (u : Code) : Bool :=
  let p := decode u
  decide (dot (row4 u.1 0) p = u.2.1.val ∧
    dot (row4 u.1 1) p = u.2.2.1.val ∧ dot (row4 u.1 2) p = u.2.2.2.val ∧ select p = u.1)

set_option maxRecDepth 16384 in
abbrev Valid (select : Vec → Fin 128) := {u : Code // correct select u = true}

variable {F : RationalFan (Fin 66) (Fin 128) Vec} (M : ChartModel F)
variable (select : Vec → Fin 128) (covers : ∀ p, hasPoint (select p) p = true)
variable (recon : ∀ (c : Fin 128) (p : Vec),
  (4 : ℤ) • p = dot (row4 c 0) p • ray (activeRay c 0) +
    dot (row4 c 1) p • ray (activeRay c 1) + dot (row4 c 2) p • ray (activeRay c 2))

include M covers in
set_option maxRecDepth 16384 in
theorem row_bounds (a : F.AnchorCell) (j : Fin 3) :
    0 ≤ dot (row4 (select a.val) j) a.val ∧ dot (row4 (select a.val) j) a.val < 9 := by
  let v := dot (row4 (select a.val) j) a.val
  have lo : 0 ≤ F.coord a.val (activeRay (select a.val) j) := F.covers _ _
  have hi := a.property (activeRay (select a.val) j)
  rw [M.on_row _ _ (covers _) j] at lo hi
  change 0 ≤ (v : ℚ) / 4 at lo
  change (v : ℚ) / 4 ≤ 2 at hi
  have low : (0 : ℚ) ≤ v := by linarith
  have high : (v : ℚ) ≤ 8 := by linarith
  have high' : v ≤ 8 := by exact_mod_cast high
  exact ⟨by exact_mod_cast low, by change v < 9; omega⟩

set_option maxRecDepth 16384 in
def digit (a : F.AnchorCell) (j : Fin 3) : Fin 9 :=
  ⟨(dot (row4 (select a.val) j) a.val).toNat, by
    have h := row_bounds M select covers a j
    omega⟩

set_option maxRecDepth 16384 in
@[simp] theorem digit_int (a : F.AnchorCell) (j : Fin 3) :
    ((digit M select covers a j).val : ℤ) = dot (row4 (select a.val) j) a.val :=
  Int.toNat_of_nonneg (row_bounds M select covers a j).1

set_option maxRecDepth 16384 in
def encode (a : F.AnchorCell) : Code :=
  (select a.val, digit M select covers a 0, digit M select covers a 1, digit M select covers a 2)

include recon in
set_option maxRecDepth 16384 in
theorem decode_encode (a : F.AnchorCell) : decode (encode M select covers a) = a.val := by
  unfold decode
  have hn : numerator (encode M select covers a).1 (encode M select covers a).2 = (4 : ℤ) • a.val := by
    simp only [numerator, encode, digit_int]
    exact (recon (select a.val) a.val).symm
  rw [hn]
  rcases a with ⟨⟨x,y,z⟩,ha⟩
  simp

include recon in
set_option maxRecDepth 16384 in
theorem correct_encode (a : F.AnchorCell) : correct select (encode M select covers a) = true := by
  unfold correct
  rw [decode_encode M select covers recon]
  simp [encode, digit_int]

set_option maxRecDepth 16384 in
theorem correct_iff (u : Code) : correct select u = true ↔
    dot (row4 u.1 0) (decode u) = u.2.1.val ∧
    dot (row4 u.1 1) (decode u) = u.2.2.1.val ∧
    dot (row4 u.1 2) (decode u) = u.2.2.2.val ∧ select (decode u) = u.1 := by simp [correct]

include M covers in
set_option maxRecDepth 16384 in
theorem decode_bounds (u : Valid select) : ∀ i, F.coord (decode u.val) i ≤ 2 := by
  obtain ⟨h0,h1,h2,hs⟩ := (correct_iff select u.val).mp u.property
  have hc := covers (decode u.val)
  rw [hs] at hc
  intro i
  by_cases h : ∃ j, activeRay u.val.1 j = i
  · obtain ⟨j,rfl⟩ := h
    rw [M.on_row _ _ hc j, div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
    have hb : dot (row4 u.val.1 j) (decode u.val) ≤ 8 := by
      fin_cases j
      · change dot (row4 u.val.1 0) (decode u.val) ≤ 8
        rw [h0]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.1.isLt)
      · change dot (row4 u.val.1 1) (decode u.val) ≤ 8
        rw [h1]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.1.isLt)
      · change dot (row4 u.val.1 2) (decode u.val) ≤ 8
        rw [h2]; exact_mod_cast (Nat.le_of_lt_succ u.val.2.2.2.isLt)
    norm_num
    exact_mod_cast hb
  · push Not at h
    rw [M.off_row _ _ hc i h]
    norm_num

set_option maxRecDepth 16384 in
def anchorCodes : F.AnchorCell ≃ Valid select where
  toFun a := ⟨encode M select covers a, correct_encode M select covers recon a⟩
  invFun u := ⟨decode u.val, decode_bounds M select covers u⟩
  left_inv a := Subtype.ext (decode_encode M select covers recon a)
  right_inv u := by
    apply Subtype.ext
    obtain ⟨h0,h1,h2,hs⟩ := (correct_iff select u.val).mp u.property
    simp only [encode, digit]
    apply Prod.ext hs
    apply Prod.ext
    · apply Fin.ext; simp [hs,h0]
    apply Prod.ext
    · apply Fin.ext; simp [hs,h1]
    · apply Fin.ext; simp [hs,h2]

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.BarData

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem facet_data : ∀ (c : Fin 128) (j : Fin 3),
    let w := facet c j
    0 < w.2.1 ∧ 0 < w.2.2 ∧
    shiftVector (support c - support w.1) w.2.2 =
      shiftVector (row4 c j) w.2.1 := by decide +kernel

theorem dot_shift (a p : Vec) (n : ℕ) :
    dot (shiftVector a n) p = (n : ℤ) * dot a p := by
  simp only [dot, shiftVector]
  ring

theorem dot_subtract (a b p : Vec) : dot (a-b) p = dot a p - dot b p := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases b with ⟨b₁,b₂,b₃⟩
  simp [dot]
  ring

theorem exists_cone (p : Vec) : ∃ c : Fin 128, ∀ j : Fin 3, 0 ≤ dot (row4 c j) p := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 128))
    (fun i => dot (support i) p) Finset.univ_nonempty
  refine ⟨c, fun j => ?_⟩
  obtain ⟨hn, hd, hEq⟩ := facet_data c j
  have he := congrArg (fun v => dot v p) hEq
  simp only [dot_shift, dot_subtract] at he
  have hmax := hc (facet c j).1 (Finset.mem_univ _)
  have hnn : 0 ≤ ((facet c j).2.2 : ℤ) *
      (dot (support c) p - dot (support (facet c j).1) p) :=
    mul_nonneg (by positivity) (by omega)
  rw [he] at hnn
  exact nonneg_of_mul_nonneg_right hnn (by exact_mod_cast hn)

set_option maxRecDepth 65536 in
theorem hasPoint_iff (c : Fin 128) (p : Vec) :
    hasPoint c p = true ↔ ∀ j : Fin 3, 0 ≤ dot (row4 c j) p := by
  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ j
    fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1⟩, h 2⟩

set_option maxRecDepth 65536 in
theorem chart_covers (p : Vec) (j : Fin 3) : 0 ≤ dot (row4 (chart p) j) p := by
  obtain ⟨c,hc⟩ := exists_cone p
  suffices hasPoint (chart p) p = true from (hasPoint_iff _ _).mp this j
  unfold chart
  generalize he : (List.finRange 128).find? (fun c => hasPoint c p) = candidate
  cases candidate with
  | none =>
    exact False.elim ((List.find?_eq_none.mp he c (by simp)) ((hasPoint_iff c p).mpr hc))
  | some c =>
    change hasPoint c p = true
    exact List.find?_some (p := fun i => hasPoint i p) he

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarData

def extRow4 (c : Fin 128) (i : Fin 66) : Vec :=
  if activeRay c 0 = i then row4 c 0 else
  if activeRay c 1 = i then row4 c 1 else
  if activeRay c 2 = i then row4 c 2 else 0

def linearRow (v : Vec) : Vec →+ ℚ where
  toFun p := (dot v p : ℚ) / 4
  map_zero' := by simp [dot]
  map_add' := by
    intro a b
    simp [dot]
    ring

set_option maxRecDepth 65536 in
private theorem incidence_data : ∀ (c : Fin 128) (a b : Fin 3),
    (activeRay c a = activeRay c b ↔ a = b) ∧
    extRow4 c (activeRay c a) = row4 c a ∧
    dot (row4 c a) (ray (activeRay c b)) = (if a=b then 4 else 0) := by decide +kernel

theorem ext_on (c : Fin 128) (j : Fin 3) : extRow4 c (activeRay c j) = row4 c j :=
  (incidence_data c j j).2.1

theorem activeRay_injective (c : Fin 128) : Function.Injective (activeRay c) :=
  fun _ _ h => (incidence_data c _ _).1.mp h

def rayEmbedding (c : Fin 128) : Fin 3 ↪ Fin 66 := ⟨activeRay c, activeRay_injective c⟩

def raySet (c : Fin 128) : Finset (Fin 66) := Finset.univ.map (rayEmbedding c)

theorem mem_raySet {c : Fin 128} {i : Fin 66} : i ∈ raySet c ↔ ∃ j, activeRay c j = i := by
  simp [raySet, rayEmbedding]

theorem ext_off (c : Fin 128) (i : Fin 66) (h : ∀ j, activeRay c j ≠ i) : extRow4 c i = 0 := by
  simp [extRow4, h]

theorem rows_nonneg {c : Fin 128} {p : Vec} (hh : hasPoint c p = true) (i : Fin 66) :
    0 ≤ linearRow (extRow4 c i) p := by
  change 0 ≤ (dot (extRow4 c i) p : ℚ) / 4
  by_cases hi : ∃ j, activeRay c j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [(incidence_data c j j).2.1]
    exact div_nonneg (by exact_mod_cast (hasPoint_iff c p).mp hh j) (by norm_num)
  · push Not at hi
    simp [ext_off c i hi, dot]

def rows : ConeRows (Fin 66) (Fin 128) Vec where
  ray := ray
  active := raySet
  row c i := linearRow (extRow4 c i)
  inactive c i hi := by
    have h := mt mem_raySet.mpr hi
    push Not at h
    ext p
    change (dot (extRow4 c i) p : ℚ) / 4 = 0
    simp [ext_off c i h, dot]
  dual c b hb i := by
    obtain ⟨j,rfl⟩ := mem_raySet.mp hb
    change (dot (extRow4 c i) (ray (activeRay c j)) : ℚ) / 4 = _
    by_cases hi : ∃ k, activeRay c k = i
    · obtain ⟨k,rfl⟩ := hi
      rw [(incidence_data c k k).2.1, (incidence_data c k j).2.2]
      simp only [(incidence_data c j k).1]
      by_cases hkj : k = j
      · subst k; norm_num
      · rw [if_neg hkj, if_neg (Ne.symm hkj)]; norm_num
    · push Not at hi
      simp [hi, ext_off c i hi, dot]
  chart := chart
  covers p i := rows_nonneg ((hasPoint_iff _ _).mpr (chart_covers p)) i

def entryZ (k : Fin 3) (p : Vec) : ℤ := pick p k

private theorem entry_cast (k : Fin 3) (p : Vec) : (entryZ k p : ℚ) = ConeRows.entry k p := by
  fin_cases k <;> rfl

set_option maxRecDepth 65536 in
private theorem inverse_integral : ∀ (c : Fin 128) (a k : Fin 3),
    let term := fun j => dot (row4 c j) (ConeRows.axis a) * entryZ k (ray (activeRay c j))
    4 * entryZ k (ConeRows.axis a) = term 0 + term 1 + term 2 := by decide +kernel

theorem expands : rows.RowExpansion := by
  apply rows.rowExpansion_of_inverse
  intro c a k
  change ConeRows.entry k (ConeRows.axis a) = ∑ j ∈ Finset.univ.map (rayEmbedding c),
    ((dot (extRow4 c j) (ConeRows.axis a) : ℚ) / 4) * ConeRows.entry k (ray j)
  rw [Finset.sum_map, Fin.sum_univ_three]
  simp only [rayEmbedding, Function.Embedding.coeFn_mk, ext_on, ← entry_cast]
  have h := inverse_integral c a k
  dsimp only at h
  have e := congrArg (fun t : ℤ => (t : ℚ)) h
  push_cast at e
  linarith

private theorem reconstruct_axis : ∀ (c : Fin 128) (j : Fin 3),
    let p := ConeRows.axis j
    (4:ℤ) • p = (dot (row4 c 0) p) • ray (activeRay c 0) +
      (dot (row4 c 1) p) • ray (activeRay c 1) +
      (dot (row4 c 2) p) • ray (activeRay c 2) := by decide +kernel

private theorem reconstruct_of_axes (u v w a b d : Vec)
    (basis : ∀ j, let p := ConeRows.axis j
      (4:ℤ) • p = dot u p • a + dot v p • b + dot w p • d) (p : Vec) :
    (4:ℤ) • p = dot u p • a + dot v p • b + dot w p • d := by
  let f : Vec →+ Vec := {
    toFun := fun q => dot u q • a + dot v q • b + dot w q • d
    map_zero' := by simp [dot]
    map_add' := by
      intro x y
      have hd (t : Vec) : dot t (x+y) = dot t x + dot t y := by simp [dot]; ring
      simp only [hd, add_smul]
      abel }
  change (4:ℤ) • p = f p
  have hb (j : Fin 3) : f (ConeRows.axis j) = (4:ℤ) • ConeRows.axis j := (basis j).symm
  have he : p = p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2 := by
    ext <;> simp [ConeRows.axis]
  calc
    (4:ℤ) • p = (4:ℤ) • (p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2) :=
      congrArg (fun v : Vec => (4:ℤ) • v) he
    _ = f (p.1 • ConeRows.axis 0 + p.2.1 • ConeRows.axis 1 + p.2.2 • ConeRows.axis 2) := by
      simp only [map_add, map_zsmul, hb, smul_add]
      rw [smul_comm (4:ℤ) p.1, smul_comm (4:ℤ) p.2.1, smul_comm (4:ℤ) p.2.2]
    _ = f p := congrArg f he.symm

theorem reconstruct (c : Fin 128) (p : Vec) :
    (4:ℤ) • p = (dot (row4 c 0) p) • ray (activeRay c 0) +
      (dot (row4 c 1) p) • ray (activeRay c 1) +
      (dot (row4 c 2) p) • ray (activeRay c 2) :=
  reconstruct_of_axes _ _ _ _ _ _ (reconstruct_axis c) p

end OpenMath.A299896.BarData

namespace OpenMath.A299896.FastChart

open BarData

set_option maxRecDepth 12000 in
def locate (p : Vec) : Fin 128 :=
  (if 0 ≤ dot (-1, 0, 0) p then (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 1) p then 70 else (if 0 ≤ dot (-1, -1, 3) p then (if 0 ≤ dot (-1, 1, -3) p then 47 else 78) else 46)) else (if 0 ≤ dot (-1, 1, 0) p then (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-1, 1, -2) p then 71 else 94) else 95) else 93)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then 35 else 119) else (if 0 ≤ dot (-2, 1, -1) p then 108 else 118)) else (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, 1, -1) p then 36 else 115) else (if 0 ≤ dot (-2, -3, -1) p then 114 else 92)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -4, 0) p then (if 0 ≤ dot (-1, -2, -2) p then 101 else (if 0 ≤ dot (-1, 2, -2) p then 99 else 73)) else 100) else (if 0 ≤ dot (-1, 2, -2) p then (if 0 ≤ dot (-3, -2, -2) p then (if 0 ≤ dot (-3, 0, -4) p then 41 else 42) else 45) else 72)) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-2, 0, -1) p then (if 0 ≤ dot (0, -2, 1) p then (if 0 ≤ dot (-2, -2, -1) p then 91 else 110) else 111) else 109) else (if 0 ≤ dot (-3, -1, -1) p then 120 else (if 0 ≤ dot (-1, -3, 1) p then 37 else (if 0 ≤ dot (-3, -3, 1) p then 124 else 125)))))) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 1, 1) p then 69 else (if 0 ≤ dot (-1, -3, 1) p then (if 0 ≤ dot (-1, 3, -1) p then 51 else 50) else 8)) else (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-1, -2, 1) p then 26 else 1) else 66) else 2)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -3, -1) p then 62 else 84) else (if 0 ≤ dot (-2, -1, 1) p then 23 else 83)) else (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 68 else 86) else (if 0 ≤ dot (-2, -1, -3) p then 85 else 25)))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -2, -2) p then 98 else (if 0 ≤ dot (-1, -2, 2) p then (if 0 ≤ dot (-1, 0, -4) p then 97 else 96) else 65)) else (if 0 ≤ dot (-1, -2, 2) p then (if 0 ≤ dot (-3, -4, 0) p then 43 else (if 0 ≤ dot (-3, -2, -2) p then 44 else 6)) else 22)) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-2, -1, 0) p then (if 0 ≤ dot (0, -1, 2) p then 74 else (if 0 ≤ dot (-2, -1, -2) p then 67 else 30)) else 31) else (if 0 ≤ dot (-3, -1, -1) p then 123 else (if 0 ≤ dot (-1, 1, -3) p then 32 else (if 0 ≤ dot (-3, 1, -3) p then 122 else 121))))))) else (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-3, -1, -1) p then (if 0 ≤ dot (-1, 1, -3) p then (if 0 ≤ dot (-3, 1, -3) p then 39 else 40) else 76) else 4) else (if 0 ≤ dot (-2, -1, 0) p then 75 else (if 0 ≤ dot (0, -1, 2) p then (if 0 ≤ dot (-2, -1, -2) p then 57 else 16) else 0))) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -2, 2) p then 14 else (if 0 ≤ dot (-3, -4, 0) p then (if 0 ≤ dot (-3, -2, -2) p then 3 else 53) else 52)) else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, -2, 2) p then 56 else (if 0 ≤ dot (-1, 0, -4) p then 55 else 54)) else 17))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then 77 else 116) else (if 0 ≤ dot (-2, -1, 1) p then 117 else 15)) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 112 else 12) else (if 0 ≤ dot (-2, -3, -1) p then 113 else 29))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, 1) p then 10 else (if 0 ≤ dot (-1, -2, -1) p then 13 else (if 0 ≤ dot (-1, -2, 1) p then 11 else 58))) else (if 0 ≤ dot (-1, 1, 1) p then (if 0 ≤ dot (-1, -3, 1) p then 38 else (if 0 ≤ dot (-1, 3, -1) p then 127 else 126)) else 59)))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-3, -1, -1) p then (if 0 ≤ dot (-1, -3, 1) p then (if 0 ≤ dot (-3, -3, 1) p then 48 else 49) else 7) else 5) else (if 0 ≤ dot (-2, 0, -1) p then 9 else (if 0 ≤ dot (0, -2, 1) p then 60 else (if 0 ≤ dot (-2, -2, -1) p then 19 else 21)))) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, 2, -2) p then 107 else (if 0 ≤ dot (-3, -2, -2) p then 61 else (if 0 ≤ dot (-3, 0, -4) p then 106 else 105))) else (if 0 ≤ dot (-1, -4, 0) p then 102 else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, 2, -2) p then 104 else 103) else 79)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (0, -3, -1) p then (if 0 ≤ dot (-2, -3, -1) p then 20 else 90) else 89) else 34) else (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-4, -1, -3) p then 87 else 88) else 27) else 33)) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 0) p then 28 else (if 0 ≤ dot (-1, -1, -2) p then 82 else (if 0 ≤ dot (-1, 1, -2) p then 81 else 80))) else (if 0 ≤ dot (-1, 1, -1) p then (if 0 ≤ dot (-1, 1, -3) p then 24 else 63) else (if 0 ≤ dot (-1, 1, 1) p then 64 else 18)))))))

set_option maxRecDepth 12000 in
theorem locates (p : Vec) : hasPoint (locate p) p = true := by
  rcases p with ⟨x,y,z⟩
  unfold locate
  simp only [dot]
  by_cases h2 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
  · simp only [h2, if_true]
    by_cases h4 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
    · simp only [h4, if_true]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (6 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-4 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-12 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-6 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (12 : ℤ)*y + (4 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-8 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (-8 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (8 : ℤ)*y + (0 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (8 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (8 : ℤ)*y + (8 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (-8 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (8 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-12 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (3 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (3 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                  omega
    · simp only [h4, if_false]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (3 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (6 : ℤ)*y + (-2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (-6 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (12 : ℤ)*y + (-4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (-4 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (4 : ℤ)*y + (-2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-12 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (6 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-6 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-8 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (8 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (8 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (0 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (-12 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (1 : ℤ)*x + (-1 : ℤ)*y + (3 : ℤ)*z ∧ 0 ≤ (3 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (2 : ℤ)*y + (-6 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-2 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                  omega
  · simp only [h2, if_false]
    by_cases h4 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
    · simp only [h4, if_true]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (2 : ℤ)*y + (-6 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (-2 : ℤ)*y + (6 : ℤ)*z) ∧ 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (12 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (12 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (0 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (8 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-8 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (3 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-6 : ℤ)*x + (-8 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (6 : ℤ)*x + (8 : ℤ)*y + (0 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (8 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (8 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
              omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-8 : ℤ)*x + (-4 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
                omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-6 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (12 : ℤ)*y + (4 : ℤ)*z
                omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-8 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (-4 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (4 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
                  omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-12 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (3 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (6 : ℤ)*y + (-2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (-6 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (3 : ℤ)*y + (-1 : ℤ)*z
                  omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
              omega
    · simp only [h4, if_false]
      by_cases h6 : 0 ≤ (0 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
      · simp only [h6, if_true]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (0 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (-6 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-3 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (6 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (-1 : ℤ)*x + (-3 : ℤ)*y + (1 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (12 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (12 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-2 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-8 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (8 : ℤ)*x + (8 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                  omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (8 : ℤ)*y + (-8 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-3 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-12 : ℤ)*x + (-8 : ℤ)*y + (-8 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-3 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (3 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-6 : ℤ)*x + (0 : ℤ)*y + (-8 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (6 : ℤ)*x + (0 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
                  omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (-8 : ℤ)*y + (0 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (8 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-1 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (8 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (1 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (8 : ℤ)*y + (8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (-4 : ℤ)*y + (0 : ℤ)*z
                omega
      · simp only [h6, if_false]
        by_cases h8 : 0 ≤ (-1 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
        · simp only [h8, if_true]
          by_cases h10 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (0 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-2 : ℤ)*x + (-3 : ℤ)*y + (-1 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-8 : ℤ)*x + (-12 : ℤ)*y + (-4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (2 : ℤ)*x + (3 : ℤ)*y + (1 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (-6 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (-2 : ℤ)*y + (-2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (6 : ℤ)*y + (2 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (8 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
              omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                by_cases h16 : 0 ≤ (-4 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (2 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-8 : ℤ)*x + (-2 : ℤ)*y + (-6 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (-2 : ℤ)*x + (-1 : ℤ)*y + (-3 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (2 : ℤ)*y + (6 : ℤ)*z
                  omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (4 : ℤ)*y + (12 : ℤ)*z
                omega
            · simp only [h12, if_false]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (-4 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (4 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (8 : ℤ)*x + (-4 : ℤ)*y + (4 : ℤ)*z
              omega
        · simp only [h8, if_false]
          by_cases h10 : 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-1 : ℤ)*z
          · simp only [h10, if_true]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (0 : ℤ)*z
            · simp only [h12, if_true]
              simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
              change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z
              omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (-1 : ℤ)*y + (-2 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z ∧ 0 ≤ (-4 : ℤ)*x + (-4 : ℤ)*y + (-8 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                by_cases h16 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-2 : ℤ)*z
                · simp only [h16, if_true]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (0 : ℤ)*z ∧ 0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (-4 : ℤ)*z) ∧ 0 ≤ (2 : ℤ)*x + (2 : ℤ)*y + (4 : ℤ)*z
                  omega
                · simp only [h16, if_false]
                  simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                  change (0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (8 : ℤ)*z
                  omega
          · simp only [h10, if_false]
            by_cases h12 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-1 : ℤ)*z
            · simp only [h12, if_true]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (-3 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-4 : ℤ)*x + (4 : ℤ)*y + (-12 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (6 : ℤ)*z ∧ 0 ≤ (4 : ℤ)*x + (0 : ℤ)*y + (0 : ℤ)*z) ∧ 0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (-2 : ℤ)*z
                omega
            · simp only [h12, if_false]
              by_cases h14 : 0 ≤ (-1 : ℤ)*x + (1 : ℤ)*y + (1 : ℤ)*z
              · simp only [h14, if_true]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (-2 : ℤ)*x + (2 : ℤ)*y + (2 : ℤ)*z ∧ 0 ≤ (2 : ℤ)*x + (-2 : ℤ)*y + (2 : ℤ)*z) ∧ 0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z
                omega
              · simp only [h14, if_false]
                simp only [hasPoint, Bool.and_eq_true, decide_eq_true_eq]
                change (0 ≤ (0 : ℤ)*x + (4 : ℤ)*y + (-4 : ℤ)*z ∧ 0 ≤ (0 : ℤ)*x + (0 : ℤ)*y + (4 : ℤ)*z) ∧ 0 ≤ (4 : ℤ)*x + (-4 : ℤ)*y + (-4 : ℤ)*z
                omega

end OpenMath.A299896.FastChart

namespace OpenMath.A299896.BarHistogram

open BarData

def residueMasks : Array ℕ := #[
  0x1, 0x40000000001, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1,
  0x1, 0x1, 0x1, 0x40000000001, 0x1, 0x1, 0x1, 0x1,
  0x1, 0x1, 0x1, 0x40000000001, 0x1, 0x1, 0x1, 0x1,
  0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x40000000001, 0x1,
  0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x10400000401,
  0x200000408000001, 0x10400000401, 0x40010040000001, 0x10400000401, 0x200000408000001, 0x1, 0x10400000401, 0x40010040000001,
  0x10400000401, 0x200000408000001, 0x10400000401, 0x40010040000001, 0x10400000401, 0x200000408000001, 0x40010040000001, 0x10400000401,
  0x1, 0x40000000001, 0x1, 0x1, 0x1, 0x1, 0x1, 0x400000001,
  0x10000000001, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1,
  0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1,
  0x1, 0x40000000001, 0x1, 0x400000001, 0x10000000001, 0x400000001, 0x10000000001, 0x10400000401,
  0x40010040000001, 0x10400000401, 0x200000408000001, 0x1, 0x1, 0x1, 0x40000000001, 0x1,
  0x10400000401, 0x40010040000001, 0x1, 0x200000408000001, 0x10400000401, 0x1, 0x10400000401, 0x200000408000001,
  0x1, 0x10400000401, 0x40010040000001, 0x1, 0x1, 0x1, 0x40000000001, 0x1,
  0x10000000001, 0x400000001, 0x10000000001, 0x400000001, 0x10000000001, 0x400000001, 0x10000000001, 0x400000001,
  0x1, 0x10400000401, 0x40010040000001, 0x1, 0x40010040000001, 0x10400000401, 0x200000408000001, 0x10400000401
]

def residue (c : Fin 128) (x y z : ℕ) : Bool :=
  (residueMasks[c.val]!).testBit (16*(x%4) + 4*(y%4) + z%4)

def congruentVector (v : Vec) : Bool := decide (v.1 % 4 = 0 ∧ v.2.1 % 4 = 0 ∧ v.2.2 % 4 = 0)

def combine (c : Fin 128) (x y z : ℕ) : Vec :=
  (x : ℤ) • ray (activeRay c 0) + (y : ℤ) • ray (activeRay c 1) + (z : ℤ) • ray (activeRay c 2)

private theorem reduce_linear (a b c : ℤ) (x y z : ℕ) :
    (((x%4:ℕ) : ℤ)*a + ((y%4:ℕ) : ℤ)*b + ((z%4:ℕ) : ℤ)*c) % 4 =
    ((x : ℤ)*a + (y : ℤ)*b + (z : ℤ)*c) % 4 := by
  push_cast
  exact (((Int.mod_modEq (x : ℤ) 4).mul_right a).add
    ((Int.mod_modEq (y : ℤ) 4).mul_right b)).add ((Int.mod_modEq (z : ℤ) 4).mul_right c)

private theorem reduce_vector (c : Fin 128) (x y z : ℕ) :
    congruentVector (combine c (x%4) (y%4) (z%4)) = congruentVector (combine c x y z) := by
  simp only [congruentVector, combine, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul, Int.cast_id, reduce_linear]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mask_table : ∀ (c : Fin 128) (x y z : Fin 4),
    residue c x.val y.val z.val = congruentVector (combine c x.val y.val z.val) := by
  decide +kernel

theorem residue_eq (c : Fin 128) (x y z : ℕ) :
    residue c x y z = congruentVector (combine c x y z) := by
  have h := mask_table c ⟨x%4,Nat.mod_lt _ (by decide)⟩
    ⟨y%4,Nat.mod_lt _ (by decide)⟩ ⟨z%4,Nat.mod_lt _ (by decide)⟩
  rw [← reduce_vector]
  simpa only [residue, Nat.mod_mod] using h

theorem correct_residue (u : Code) (h : correct FastChart.locate u = true) :
    residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val = true := by
  obtain ⟨h0,h1,h2,_⟩ := (correct_iff _ _).mp h
  have he := reconstruct u.1 (decode u)
  rw [h0,h1,h2] at he
  rw [residue_eq]
  change congruentVector (combine u.1 u.2.1.val u.2.2.1.val u.2.2.2.val) = true
  unfold combine
  rw [← he]
  rcases decode u with ⟨x,y,z⟩
  simp [congruentVector]

def integralCheck (u : Code) : Bool :=
  residue u.1 u.2.1.val u.2.2.1.val u.2.2.2.val && correct FastChart.locate u

theorem integralCheck_eq (u : Code) : integralCheck u = correct FastChart.locate u := by
  by_cases h : correct FastChart.locate u = true
  · simp [integralCheck, h, correct_residue u h]
  · simp [integralCheck, Bool.eq_false_of_not_eq_true h]

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.BarHistogram

open BarData GeneratingFunction

set_option maxRecDepth 16384 in
def groupOf : List ℕ → Fin 18
  | [] => 0
  | [8] => 1
  | [8, 14] => 2
  | [8, 14, 14] => 3
  | [8, 14, 26] => 4
  | [8, 26] => 5
  | [12] => 6
  | [12, 14] => 7
  | [12, 14, 26] => 8
  | [12, 26] => 9
  | [12, 26, 26] => 10
  | [14] => 11
  | [14, 14] => 12
  | [14, 14, 14] => 13
  | [14, 26] => 14
  | [14, 26, 26] => 15
  | [26] => 16
  | [26, 26] => 17
  | _ => 0

set_option maxRecDepth 16384 in
def raysFor (c : Fin 128) (b₀ b₁ b₂ : Bool) : List (Fin 66) :=
  (((List.finRange 3).filter (fun j => pick (b₀,b₁,b₂) j)).map
    (activeRay c)).insertionSort (fun i j => BarData.length i ≤ BarData.length j)

set_option maxRecDepth 16384 in
theorem freeRays_eq (c : Fin 128) (p : Vec) : freeRays c p =
    raysFor c (decide (4 < dot (row4 c 0) p)) (decide (4 < dot (row4 c 1) p))
      (decide (4 < dot (row4 c 2) p)) := by
  have h : (fun j => pick (decide (4 < dot (row4 c 0) p), decide (4 < dot (row4 c 1) p),
      decide (4 < dot (row4 c 2) p)) j) = fun j => decide (4 < dot (row4 c j) p) := by
    funext j
    fin_cases j <;> rfl
  simp only [freeRays, raysFor, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem groups_complete : ∀ (c : Fin 128) (b₀ b₁ b₂ : Bool),
    let ws := (raysFor c b₀ b₁ b₂).map BarData.length
    (histogramGroups.get (groupOf ws)).1 = ws := by decide +kernel

set_option maxRecDepth 16384 in
def labelAt (c : Fin 128) (p : Vec) : Fin 18 :=
  groupOf ((freeRays c p).map BarData.length)

set_option maxRecDepth 16384 in
theorem labelAt_weights (c : Fin 128) (p : Vec) :
    (freeRays c p).map BarData.length = (histogramGroups.get (labelAt c p)).1 := by
  unfold labelAt
  rw [freeRays_eq]
  exact (groups_complete _ _ _ _).symm

set_option maxRecDepth 16384 in
def kind (u : Code) : Fin 18 :=
  groupOf ((raysFor u.1 (decide (4 < u.2.1.val)) (decide (4 < u.2.2.1.val))
    (decide (4 < u.2.2.2.val))).map BarData.length)

set_option maxRecDepth 16384 in
theorem kind_valid (u : Valid FastChart.locate) :
    kind u.val = labelAt u.val.1 (decode u.val) := by
  obtain ⟨h0,h1,h2,_⟩ := (correct_iff _ _).mp u.property
  simp [kind, labelAt, freeRays_eq, h0, h1, h2]

set_option maxRecDepth 16384 in
def tag (u : Code) : ℕ := (kind u).val * 131072 + BarTable.anchorCode (decode u)

set_option maxRecDepth 16384 in
def ledger (c : Fin 128) : List ℕ :=
  (List.ofFn fun x : Fin 9 => (List.ofFn fun y : Fin 9 =>
    (List.ofFn fun z : Fin 9 =>
      let u : Code := (c,x,y,z)
      if integralCheck u then [tag u] else []).flatten).flatten).flatten

set_option maxRecDepth 16384 in
theorem ledger_sum (c : Fin 128) (f : ℕ → ℕ) :
    ((ledger c).map f).sum = ∑ d : Digits,
      if correct FastChart.locate (c,d) then f (tag (c,d)) else 0 := by
  simp only [ledger, List.map_flatten, List.map_ofFn, List.sum_flatten, List.sum_ofFn,
    Fintype.sum_prod_type, Function.comp_apply, integralCheck_eq]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp

set_option maxRecDepth 16384 in
theorem sum_ledger (f : ℕ → ℕ) :
    ∑ u : Valid FastChart.locate, f (tag u.val) = ∑ c : Fin 128, ((ledger c).map f).sum := by
  simp_rw [ledger_sum]
  let t (u : Code) := if correct FastChart.locate u then f (tag u) else 0
  change _ = ∑ c, ∑ d, t (c,d)
  rw [← Fintype.sum_prod_type t]
  change _ = ∑ u : Code, if correct FastChart.locate u then f (tag u) else 0
  rw [← Finset.sum_filter]
  symm
  exact Finset.sum_subtype _ (by intro i; simp) (fun u => f (tag u))

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.PackedHistogram

private theorem ofDigits_ofFn {n : ℕ} (B : ℕ) (f : Fin n → ℕ) :
    Nat.ofDigits B (List.ofFn f) = ∑ i : Fin n, f i * B ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem counts_on_of_packed {A : Type*} {N : ℕ} (s : Finset A)
    (key : A → Fin N) (expected : Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : s.card < B) (hsmall : ∀ k, expected k < B)
    (heval : ∑ a ∈ s, B ^ (key a).val = ∑ k : Fin N, expected k * B ^ k.val) (k : Fin N) :
    (s.filter fun a => key a = k).card = expected k := by
  let count (j : Fin N) := (s.filter fun a => key a = j).card
  have count_lt (j : Fin N) : count j < B :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _)) hsize
  have grouped : ∑ j, count j * B ^ j.val = ∑ a ∈ s, B ^ (key a).val := by
    rw [← Finset.sum_fiberwise s key (fun a => B ^ (key a).val)]
    apply Finset.sum_congr rfl
    intro j _
    calc
      count j * B ^ j.val = ∑ _a ∈ s.filter (fun a => key a = j), B ^ j.val := by
        simp [count]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
  have lists : List.ofFn count = List.ofFn expected := by
    apply Nat.ofDigits_inj_of_len_eq hb (by simp)
    · simpa only [List.forall_mem_ofFn_iff] using count_lt
    · simpa only [List.forall_mem_ofFn_iff] using hsmall
    · simpa only [ofDigits_ofFn] using grouped.trans heval
  exact congrFun (List.ofFn_inj.mp lists) k

theorem counts_of_packed {A : Type*} [Fintype A] {N : ℕ}
    (key : A → Fin N) (expected : Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : Fintype.card A < B) (hsmall : ∀ k, expected k < B)
    (heval : ∑ a, B ^ (key a).val = ∑ k : Fin N, expected k * B ^ k.val) (k : Fin N) :
    (Finset.univ.filter fun a => key a = k).card = expected k :=
  counts_on_of_packed Finset.univ key expected B hb hsize hsmall heval k

theorem binned_counts_of_packed {A : Type*} [Fintype A] {G N : ℕ}
    (g : A → Fin G) (d : A → Fin N) (expected : Fin G → Fin N → ℕ) (B : ℕ)
    (hb : 1 < B) (hsize : Fintype.card A < B) (hsmall : ∀ j k, expected j k < B)
    (heval : ∀ j, ∑ a ∈ Finset.univ.filter (fun a => g a = j), B ^ (d a).val =
      ∑ k : Fin N, expected j k * B ^ k.val) (j : Fin G) (k : Fin N) :
    (Finset.univ.filter fun a => g a = j ∧ d a = k).card = expected j k := by
  have hcard := lt_of_le_of_lt (Finset.card_le_card
    (Finset.filter_subset (fun a => g a = j) Finset.univ)) hsize
  simpa only [Finset.filter_filter] using counts_on_of_packed _ d (expected j) B hb
    hcard (hsmall j) (heval j) k

end OpenMath.A299896.PackedHistogram

namespace OpenMath.A299896.BarHistogramWeights

open BarTable

def distFromCode (code : ℕ) (s : Fin 48) : ℕ :=
  (code >>> 9) + (((offsets[code % 512]?.getD 0) >>> (4 * s.val)) % 16)

theorem anchorDist_eq (p : BarData.Vec) (s : Fin 48) :
    anchorDist p s = distFromCode (anchorCode p) s := rfl

private def masses : Array ℕ :=
  #[0x30, 0x500000d00001800002000002000001, 0x240000300000600000c00002400003000006,
    0x240000300000600001000002400003000004, 0x180000300000900000c00001800003000009, 0x180000300000900000c00001800004000007,
    0x180000300000900000c00001800004000007, 0x180000300000900000c00001800004000007, 0x20000100000200000500001000002000006000006,
    0x600001c0000280000600001000002000004000003, 0x600001c0000280000600001000002000004000003, 0x60000200000300000600001200002000003000002,
    0x10000040000180000300000900000c00001800004000004, 0x10000040000180000400000700000c00001800004000004, 0x10000080000180000300000700001000001800003000004,
    0x10000080000200000300000700000c00001800003000004, 0x100000800001c0000380000700001200001800002000003, 0x100000800001c0000380000700001200001800002000003,
    0x10000080000200000400000700001400001800001000002, 0x80000180000300000800001000001800003000004, 0x800001c0000300000800000e00001800003000004,
    0x800001c0000300000800000e00001800003000004, 0x20000100000200000500001000002000006000006, 0x600001c0000280000600001000002000004000003,
    0x600001c0000280000600001000002000004000003, 0x60000200000300000600001200002000003000002, 0x10000040000180000300000900000c00001800004000004,
    0x10000040000180000400000700000c00001800004000004, 0x10000080000180000300000700001000001800003000004, 0x100000800001c0000380000700001200001800002000003,
    0x10000080000200000300000700000c00001800003000004, 0x100000800001c0000380000700001200001800002000003, 0x10000080000200000400000700001400001800001000002,
    0x80000180000300000800001000001800003000004, 0x800001c0000300000800000e00001800003000004, 0x800001c0000300000800000e00001800003000004,
    0x40000100000200000800001000002800004800003, 0x40000100000200000800001000002800004800003, 0x40000200000400000a00000c00001800002800003,
    0x80000200000380000a00000c00001800002800002, 0x80000200000380000a00000c00001800002800002, 0x80000180000300000800001000001800003000004,
    0x80000180000300000800001000001c00003800002, 0xc0000180000280000800001000001c00003000002, 0x80000180000300000800001000001c00003800002,
    0xc0000180000280000800001000001c00003000002, 0x100000a00001c0000400000900000c00001000002800003, 0x10000060000140000400000800000e00001c00003000003,
    0x10000060000180000480000a00000e00001000002800003, 0x10000080000200000400000900000c00001000002800003, 0x10000060000180000400000900000c00001c00003000002,
    0x100000a00001c0000400000900000e00001000002800002, 0x100000c0000200000400000800000c00001000002800002, 0x100000e00001c0000380000900000e00001000002000002,
    0x10000100000200000380000800000c00001000002000002, 0x100000a00001c0000400000900000c00001000002800003, 0x10000060000140000400000800000e00001c00003000003,
    0x10000060000180000480000a00000e00001000002800003, 0x10000080000200000400000900000c00001000002800003, 0x100000a00001c0000400000900000e00001000002800002,
    0x10000060000180000400000900000c00001c00003000002, 0x100000c0000200000400000800000c00001000002800002, 0x100000e00001c0000380000900000e00001000002000002,
    0x10000100000200000380000800000c00001000002000002, 0x200000c0000280000500000600000800001000002000002, 0x100000a0000280000500000700000a00001000002000002,
    0x200000c0000280000480000700000800001000002000002, 0x20000100000280000480000600000800001000002000001, 0x100000a0000280000500000700000a00001000002000002,
    0x200000c0000280000480000700000800001000002000002, 0x20000100000280000480000600000800001000002000001, 0x80000180000400000700000c00002000003000003,
    0xc00001c0000380000700000c00001c00002800003, 0xc0000200000380000700000e00001800002800002, 0xc00001c0000380000700000c00001c00002800003,
    0x100000200000300000700000c00001800002000003, 0xc0000200000380000700000e00001800002800002, 0x600001c0000280000600001000002000004000003,
    0x600001c0000280000600001000002000004000003, 0x60000200000300000600001200002000003000002, 0x80000180000300000800001000001800003000004,
    0x800001c0000300000800000e00001800003000004, 0x800001c0000300000800000e00001800003000004, 0x80000200000300000800000c00001800003000004,
    0x20000100000200000500001000002000006000006, 0x10000080000180000300000700001000001800003000004, 0x100000800001c0000380000700001200001800002000003,
    0x100000800001c0000380000700001200001800002000003, 0x10000080000200000400000700001400001800001000002, 0x10000040000180000300000900000c00001800004000004,
    0x10000040000180000400000700000c00001800004000004, 0x10000080000200000300000700000c00001800003000004, 0x40000100000200000800001000002800004800003,
    0x80000180000300000800001000001800003000004, 0x80000180000300000800001000001c00003800002, 0xc0000180000280000800001000001c00003000002,
    0x80000180000300000800001000001c00003800002, 0xc0000180000280000800001000001c00003000002, 0x10000060000140000400000800000e00001c00003000003,
    0x10000060000180000400000900000c00001c00003000002, 0x10000060000180000480000a00000e00001000002800003, 0x100000600001c0000400000a00000c00001000002800004,
    0x100000a00001c0000400000900000c00001000002800003, 0x10000080000200000400000900000c00001000002800003, 0x100000a00001c0000400000900000e00001000002800002,
    0x100000a0000200000400000900000c00001000002800002, 0x100000c0000200000400000800000c00001000002800002, 0x100000e00001c0000380000900000e00001000002000002,
    0x100000e0000200000380000900000c00001000002000002, 0x10000100000200000380000800000c00001000002000002, 0x80000180000400000700000c00002000003000003,
    0xc00001c0000380000700000c00001c00002800003, 0xc0000200000380000700000e00001800002800002, 0xc00001c0000380000700000c00001c00002800003,
    0x100000200000300000700000c00001800002000003, 0x100000240000300000700000e00001400002000002, 0xc0000200000380000700000e00001800002800002,
    0x40000100000200000800001000002800004800003, 0x80000200000380000a00000c00001800002000003, 0xa0000200000400000900000c00001400002800002,
    0x80000200000380000a00000c00001800002800002, 0x100000a00001c0000400000900000c00001000002800003, 0x100000a00001c0000400000900000e00001000002800002,
    0x100000e00001c0000380000900000e00001000002000002, 0x10000060000140000400000800000e00001c00003000003, 0x10000060000180000480000a00000e00001000002800003,
    0x10000080000200000400000900000c00001000002800003, 0x10000060000180000400000900000c00001c00003000002, 0x100000c0000200000400000800000c00001000002800002,
    0x10000100000200000380000800000c00001000002000002, 0x100000a0000280000500000700000a00001000002000002, 0x20000080000280000500000700000800001000002000003,
    0x200000c0000280000500000600000800001000002000002, 0x200000c0000280000480000700000800001000002000002, 0x200000e0000280000480000700000800001000002000001,
    0x20000100000280000480000600000800001000002000001, 0x100000a0000280000500000700000a00001000002000002, 0x200000c0000280000480000700000800001000002000002,
    0x20000100000280000480000600000800001000002000001, 0x40000100000200000800001000002800004800003, 0x80000180000300000800001000001800003000004,
    0x80000180000300000800001000001c00003800002, 0xc0000180000280000800001000001c00003000002, 0x80000180000300000800001000001c00003800002,
    0xc0000180000280000800001000001c00003000002, 0x10000060000140000400000800000e00001c00003000003, 0x10000060000180000400000900000c00001c00003000002,
    0x10000060000180000480000a00000e00001000002800003, 0x100000600001c0000400000a00000c00001000002800004, 0x100000a00001c0000400000900000c00001000002800003,
    0x100000a00001c0000400000900000e00001000002800002, 0x100000e00001c0000380000900000e00001000002000002, 0x100000e0000200000380000900000c00001000002000002,
    0x10000080000200000400000900000c00001000002800003, 0x100000a0000200000400000900000c00001000002800002, 0x100000c0000200000400000800000c00001000002800002,
    0x10000100000200000380000800000c00001000002000002, 0x80000180000400000700000c00002000003000003, 0xc00001c0000380000700000c00001c00002800003,
    0xc0000200000380000700000e00001800002800002, 0xc00001c0000380000700000c00001c00002800003, 0x100000200000300000700000c00001800002000003,
    0x100000240000300000700000e00001400002000002, 0xc0000200000380000700000e00001800002800002, 0x40000100000200000800001000002800004800003,
    0x80000200000380000a00000c00001800002000003, 0xa0000200000400000900000c00001400002800002, 0x80000200000380000a00000c00001800002800002,
    0x100000a00001c0000400000900000c00001000002800003, 0x100000a00001c0000400000900000e00001000002800002, 0x100000e00001c0000380000900000e00001000002000002,
    0x10000060000140000400000800000e00001c00003000003, 0x10000060000180000400000900000c00001c00003000002, 0x10000060000180000480000a00000e00001000002800003,
    0x10000080000200000400000900000c00001000002800003, 0x100000c0000200000400000800000c00001000002800002, 0x10000100000200000380000800000c00001000002000002,
    0x100000a0000280000500000700000a00001000002000002, 0x20000080000280000500000700000800001000002000003, 0x200000c0000280000500000600000800001000002000002,
    0x200000c0000280000480000700000800001000002000002, 0x200000e0000280000480000700000800001000002000001, 0x20000100000280000480000600000800001000002000001,
    0x100000a0000280000500000700000a00001000002000002, 0x200000c0000280000480000700000800001000002000002, 0x20000100000280000480000600000800001000002000001,
    0x20000080000100000200000600001400002800003000002, 0x300000a0000100000300000900001000001c00002800001, 0x300000a0000140000380000700001000001c00002800001,
    0x300000a0000100000300000900001000001c00002800001, 0x300000a0000140000380000700001000001c00002800001, 0x20000080000100000200000600001400002800003000002,
    0x300000a0000100000300000900001000001c00002800001, 0x300000a0000140000380000700001000001c00002800001, 0x300000a0000100000300000900001000001c00002800001,
    0x300000a0000140000380000700001000001c00002800001, 0x20000080000100000300000900001400002000002000001, 0x20000080000100000280000800001400002800002000001,
    0x30000080000100000300000900001600002000001000001, 0x20000080000100000300000900001400002000002000001, 0x20000080000100000280000800001400002800002000001,
    0x30000080000100000300000900001600002000001000001, 0x300000a0000140000480000a00000e00001400001800001, 0x300001000001c0000380000800000c00001400001800001,
    0x400001000001c0000400000700000c00001000001800001, 0x300000a0000140000480000a00000e00001400001800001, 0x300001000001c0000380000800000c00001400001800001,
    0x400001000001c0000400000700000c00001000001800001, 0x40000100000180000300000900000c00001800001000001, 0x50000100000180000380000800000c00001400001000001,
    0x50000100000180000380000800000c00001400001000001, 0x300000a0000140000380000a00001000001800001800001, 0x400000a0000140000480000b00000e00001000001000001,
    0x300000a0000140000380000a00001000001800001800001, 0x400000a0000140000480000b00000e00001000001000001, 0x400000a00001c0000300000700001200001400002000001,
    0x400000c00001c0000300000800001000001400001800001, 0x400000a00001c0000300000700001200001400002000001, 0x600000c0000180000300000700001000001000002000001,
    0x400000c00001c0000300000800001000001400001800001, 0x60000100000180000300000900000c00001000001000001, 0x70000100000180000380000800000c00000c00001000001,
    0x70000100000180000380000800000c00000c00001000001, 0x20000080000100000200000600001400002800003000002, 0x300000a0000100000300000900001000001c00002800001,
    0x300000a0000140000380000700001000001c00002800001, 0x300000a0000100000300000900001000001c00002800001, 0x300000a0000140000380000700001000001c00002800001,
    0x20000080000100000280000800001400002800002000001, 0x20000080000100000300000900001400002000002000001, 0x30000080000100000300000900001600002000001000001,
    0x20000080000100000300000900001400002000002000001, 0x20000080000100000280000800001400002800002000001, 0x30000080000100000300000900001600002000001000001,
    0x300000a0000140000380000a00001000001800001800001, 0x300000a0000140000480000a00000e00001400001800001, 0x400000a0000140000480000b00000e00001000001000001,
    0x300001000001c0000380000800000c00001400001800001, 0x400001000001c0000400000700000c00001000001800001, 0x40000100000180000300000900000c00001800001000001,
    0x50000100000180000380000800000c00001400001000001, 0x60000100000180000380000800000c00001000001000001, 0x300000a0000140000480000a00000e00001400001800001,
    0x300001000001c0000380000800000c00001400001800001, 0x400001000001c0000400000700000c00001000001800001, 0x50000100000180000380000800000c00001400001000001,
    0x400000a00001c0000300000700001200001400002000001, 0x400000c00001c0000300000800001000001400001800001, 0x400000a00001c0000300000700001200001400002000001,
    0x600000c0000180000300000700001000001000002000001, 0x300000a0000140000380000a00001000001800001800001, 0x400000c00001c0000300000800001000001400001800001,
    0x60000100000180000300000900000c00001000001000001, 0x400000a0000140000480000b00000e00001000001000001, 0x70000100000180000380000800000c00000c00001000001,
    0x20000080000100000280000800001400002800002000001, 0x20000080000100000300000900001400002000002000001, 0x30000080000100000300000900001600002000001000001,
    0x20000080000100000300000900001400002000002000001, 0x20000080000100000280000800001400002800002000001, 0x30000080000100000300000900001600002000001000001,
    0x300000a0000140000380000a00001000001800001800001, 0x300000a0000140000480000a00000e00001400001800001, 0x400000a0000140000480000b00000e00001000001000001,
    0x300001000001c0000380000800000c00001400001800001, 0x400001000001c0000400000700000c00001000001800001, 0x40000100000180000300000900000c00001800001000001,
    0x50000100000180000380000800000c00001400001000001, 0x60000100000180000380000800000c00001000001000001, 0x300000a0000140000480000a00000e00001400001800001,
    0x300001000001c0000380000800000c00001400001800001, 0x400001000001c0000400000700000c00001000001800001, 0x50000100000180000380000800000c00001400001000001,
    0x400000a00001c0000300000700001200001400002000001, 0x400000c00001c0000300000800001000001400001800001, 0x400000a00001c0000300000700001200001400002000001,
    0x600000c0000180000300000700001000001000002000001, 0x300000a0000140000380000a00001000001800001800001, 0x400000c00001c0000300000800001000001400001800001,
    0x60000100000180000300000900000c00001000001000001, 0x400000a0000140000480000b00000e00001000001000001, 0x70000100000180000380000800000c00000c00001000001]

private theorem checkMasses : ∀ i : Fin 512,
    masses[i.val]?.getD 48 =
      ∑ s : Fin 48, (2 ^ 23 : ℕ) ^ (((offsets[i.val]?.getD 0) >>> (4 * s.val)) % 16) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

def rowMass (code : ℕ) : ℕ :=
  (2 ^ 23 : ℕ) ^ (code >>> 9) * (masses[code % 512]?.getD 48)

theorem rowMass_eq (code : ℕ) :
    rowMass code = ∑ s : Fin 48, (2 ^ 23 : ℕ) ^ distFromCode code s := by
  let i : Fin 512 := ⟨code % 512, Nat.mod_lt _ (by decide)⟩
  have h := checkMasses i
  change masses[code % 512]?.getD 48 = _ at h
  simp only [rowMass, h, Finset.mul_sum, distFromCode, pow_add]
  rfl

end OpenMath.A299896.BarHistogramWeights

namespace OpenMath.A299896.BarHistogram

set_option maxRecDepth 100000 in
def ledgerRows : Array (List ℕ) := #[
  [9934, 17102, 1466062, 1458894, 1466062, 1604302, 145102, 152270, 290510, 283342, 290510, 428750],
  [5145, 1454105, 12290, 1461250, 1461250, 1599490, 8707, 1457666, 1457666, 1595906, 12313, 1461273, 19458, 1468418, 1468418, 1606658, 1457667, 1595906, 1595906, 1734146, 1461273, 1599513, 1468418, 1606658, 1606658, 1744898],
  [9241, 144409, 1458201, 282649, 16409, 151577, 1465369, 289817, 1465369, 289817, 1603609, 428057],
  [11990, 16077, 151245, 19158, 23245, 158413, 1468118, 1472205, 296653, 2122454, 2126541, 688845, 2129622, 2133709, 696013, 1874646, 1878733, 572109],
  [2767, 10280, 1459240, 137934, 145102, 283342, 15429, 22597, 1471557, 150596, 157764, 296004, 2125893, 2133061, 1878085, 688196, 695364, 571460],
  [9274, 144441, 1458234, 282681, 22586, 157753, 1471546, 295993, 2133050, 695353, 1878074, 571449],
  [8830, 1457790, 143997, 282237, 22142, 1471102, 157309, 295549, 2132606, 1877630, 694909, 571005],
  [9245, 1458205, 144413, 282653, 22557, 1471517, 157725, 295965, 2133021, 1878045, 695325, 571421],
  [2080, 137248, 9241, 144409, 1458201, 282649, 15389, 150557, 22551, 157719, 1471511, 295959, 2125853, 688157, 2133015, 695319, 1878039, 571415],
  [5276, 9247, 144415, 12318, 16412, 151580, 1461278, 1465372, 289820, 1454236, 1458207, 282655, 1461278, 1465372, 289820, 1599518, 1603612, 428060],
  [6227, 9844, 145009, 1455187, 1458804, 283249, 13318, 17006, 152174, 1462278, 1465966, 290414, 1462278, 1465966, 290414, 1600518, 1604206, 428654],
  [13319, 1462279, 1462279, 1600519, 9733, 1458692, 1458693, 1596932, 20484, 1469444, 1469444, 1607684, 1458693, 1596932, 1596933, 1735172, 1469444, 1607684, 1607684, 1745924],
  [10312, 145480, 23624, 158792, 2134088, 696392, 1459272, 283720, 1472584, 297032, 1879112, 572488],
  [13383, 1462343, 17479, 1466439, 152647, 290887, 1462343, 1600583, 1466439, 1604679, 290887, 429127],
  [12364, 19163, 1468123, 16458, 23257, 1472217, 151626, 158425, 296665, 2122828, 2129627, 1874651, 2126922, 2133721, 1878745, 689226, 696025, 572121],
  [16456, 2126920, 151624, 689224, 23255, 2133719, 158423, 696023, 1472215, 1878743, 296663, 572119],
  [3147, 138315, 9946, 145114, 1458906, 283354, 9946, 145114, 17114, 152282, 1466074, 290522, 1458906, 283354, 1466074, 290522, 1604314, 428762],
  [2722, 16031, 2126495, 9887, 23199, 2133663, 1458847, 1472159, 1878687, 137889, 151198, 688798, 145054, 158366, 695966, 283294, 296606, 572062],
  [22803, 157971, 2133267, 695571, 1471763, 296211, 1878291, 571667],
  [8731, 1457691, 1457691, 1595931, 12434, 1461394, 19482, 1468442, 1468442, 1606682, 1457690, 1595930, 1595930, 1734170, 1461394, 1599634, 1468442, 1606682, 1606682, 1744922],
  [18463, 22559, 157727, 1467423, 1471519, 295967, 2128927, 2133023, 695327, 1873951, 1878047, 571423],
  [2825, 9369, 1458329, 10379, 16529, 1465489, 1459339, 1465489, 1603729, 137992, 144531, 282771, 145152, 151697, 289937, 283392, 289937, 428177],
  [8790, 1457750, 22102, 1471062, 2132566, 1877590, 143958, 282198, 157270, 295510, 694870, 570966],
  [10922, 14935, 150103, 18062, 22094, 157262, 1467022, 1471054, 295502, 2121386, 2125399, 687703, 2128526, 2132558, 694862, 1873550, 1877582, 570958],
  [18712, 1467672, 2129176, 1874200, 22797, 1471757, 2133261, 1878285, 157965, 296205, 695565, 571661],
  [2319, 8878, 1457838, 15032, 22190, 1471150, 2125496, 2132654, 1877678, 137486, 144045, 282285, 150199, 157357, 295597, 687799, 694957, 571053],
  [5131, 12299, 1461259, 1454091, 1461259, 1599499, 9227, 16395, 1465355, 1458187, 1465355, 1603595, 144395, 151563, 289803, 282635, 289803, 428043],
  [9895, 144654, 22200, 157367, 2132664, 694967, 1458855, 282894, 1471160, 295607, 1877688, 571063],
  [5401, 1454361, 9486, 1458446, 144654, 282894, 12560, 1461520, 16654, 1465614, 151822, 290062, 1461520, 1599760, 1465614, 1603854, 290062, 428302],
  [9840, 145007, 1458800, 283247, 23152, 158319, 1472112, 296559, 2133616, 695919, 1878640, 572015],
  [8282, 1457242, 1457242, 1595482, 11948, 19033, 1467993, 1460908, 1467993, 1606233, 1457241, 1595481, 1595481, 1733721, 1460908, 1467993, 1606233, 1599148, 1606233, 1744473],
  [9892, 16043, 1465003, 144642, 151211, 289451, 1458852, 1465003, 1603243, 282882, 289451, 427691],
  [11544, 15629, 150797, 2122008, 2126093, 688397, 18692, 22786, 157954, 2129156, 2133250, 695554, 1467652, 1471746, 296194, 1874180, 1878274, 571650],
  [10405, 145160, 1459365, 283400, 22708, 157873, 1471668, 296113, 2133172, 695473, 1878196, 571569],
  [15540, 22681, 1471641, 150705, 157843, 296083, 2126004, 2133145, 1878169, 688305, 695443, 571539],
  [11988, 2122452, 16074, 2126538, 151242, 688842, 19142, 2129606, 23236, 2133700, 158404, 696004, 1468102, 1874630, 1472196, 1878724, 296644, 572100],
  [5873, 9965, 145133, 1454833, 1458925, 283373, 19180, 23275, 158443, 1468140, 1472235, 296683, 2129644, 2133739, 696043, 1874668, 1878763, 572139],
  [11892, 15985, 151153, 18683, 22776, 157944, 1467643, 1471736, 296184, 2122356, 2126449, 688753, 2129147, 2133240, 695544, 1874171, 1878264, 571640],
  [19060, 1468020, 23153, 1472113, 158321, 296561, 2129524, 1874548, 2133617, 1878641, 695921, 572017],
  [7744, 800320, 11328, 17472, 810048, 21056, 813632, 2121792, 2127936, 1216576, 2131520, 1220160, 11334, 17472, 810048, 21056, 813632, 24640, 30784, 823360, 2131520, 1220160, 2135104, 2141248, 1229888, 2118208, 1206848, 2121792, 2127936, 1216576, 2131520, 1220160, 2266176, 2272320, 1360960, 2275904, 1364544, 2121798, 2127936, 1216576, 2131520, 1220160, 2135104, 2141248, 1229888, 2275904, 1364544, 2279488, 2285632, 1374272],
  [6694, 18499, 2128963, 1455654, 1467459, 1873987, 14912, 2125376, 1463872, 1870400, 18496, 2128960, 1467456, 1873984, 14912, 2125376, 1463872, 1870400, 18502, 31808, 2142272, 1467462, 1480768, 1887296, 2125376, 2269760, 1870400, 2014784, 2128960, 2273344, 1873984, 2018368, 2125376, 2269760, 1870400, 2014784, 2128966, 2142272, 2286656, 1873990, 1887296, 2031680],
  [10887, 2121351, 7300, 20612, 2131076, 17028, 2127492, 799876, 813188, 1219716, 809604, 1216132, 10890, 24196, 2134660, 20612, 2131076, 17028, 30340, 2140804, 813188, 1219716, 809604, 822916, 1229444, 2121348, 2265732, 2117764, 2131076, 2275460, 2127492, 2271876, 1206404, 1219716, 1364100, 1216132, 1360516, 2121354, 2134660, 2279044, 2131076, 2275460, 2127492, 2140804, 2285188, 1219716, 1364100, 1216132, 1229444, 1373828],
  [6263, 1455223, 18566, 1467526, 2129030, 1874054, 14979, 1463939, 2125443, 1870467, 18055, 1467015, 2128519, 1873543, 14468, 1463428, 2124932, 1869956, 18058, 1467018, 31364, 1480324, 2141828, 1886852, 2124932, 1869956, 2269316, 2014340, 2128516, 1873540, 2272900, 2017924, 2124932, 1869956, 2269316, 2014340, 2128522, 1873546, 2141828, 1886852, 2286212, 2031236],
  [10873, 17017, 809593, 20601, 813177, 2121337, 2127481, 1216121, 2131065, 1219705, 20601, 813177, 24185, 30329, 822905, 2131065, 1219705, 2134649, 2140793, 1229433, 2121337, 2127481, 1216121, 2131065, 1219705, 2265721, 2271865, 1360505, 2275449, 1364089, 2131065, 1219705, 2134649, 2140793, 1229433, 2275449, 1364089, 2279033, 2285177, 1373817],
  [4737, 18043, 2128507, 1453697, 1467003, 1873531, 14458, 2124922, 1463418, 1869946, 18041, 2128505, 1467001, 1873529, 14457, 2124921, 1463417, 1869945, 18048, 31353, 2141817, 1467008, 1480313, 1886841, 2124921, 2269305, 1869945, 2014329, 2128505, 2272889, 1873529, 2017913, 2124921, 2269305, 1869945, 2014329, 2128512, 2141817, 2286201, 1873536, 1886841, 2031225],
  [2292, 137459, 9848, 144627, 1458808, 282867, 14985, 150152, 22153, 157320, 1471113, 295560, 2125449, 687752, 2132617, 694920, 1877641, 571016],
  [7744, 2118208, 4160, 17472, 2127936, 800320, 1206848, 796736, 810048, 1216576, 7731, 21038, 2131502, 17454, 2127918, 800302, 813614, 1220142, 810030, 1216558, 21038, 2131502, 17454, 30766, 2141230, 813614, 1220142, 810030, 823342, 1229870, 2118195, 2131502, 2275886, 2127918, 2272302, 1206830, 1220142, 1364526, 1216558, 1360942, 2131502, 2275886, 2127918, 2141230, 2285614, 1220142, 1364526, 1216558, 1229870, 1374254],
  [11331, 18484, 1467444, 2121795, 2128948, 1873972, 14894, 1463854, 2125358, 1870382, 11310, 18478, 1467438, 2121774, 2128942, 1873966, 14899, 1463859, 2125358, 1870382, 24622, 31790, 1480750, 2135086, 2142254, 1887278, 2125358, 1870382, 2269742, 2014766, 2121774, 2128942, 1873966, 2266158, 2273326, 2018350, 2125363, 1870387, 2269742, 2014766, 2135086, 2142254, 1887278, 2279470, 2286638, 2031662],
  [11319, 17463, 810039, 21047, 813623, 2121783, 2127927, 1216567, 2131511, 1220151, 21047, 813623, 24631, 30775, 823351, 2131511, 1220151, 2135095, 2141239, 1229879, 2121783, 2127927, 1216567, 2131511, 1220151, 2266167, 2272311, 1360951, 2275895, 1364535, 2131511, 1220151, 2135095, 2141239, 1229879, 2275895, 1364535, 2279479, 2285623, 1374263],
  [5183, 18493, 2128957, 1454143, 1467453, 1873981, 14903, 2125367, 1463863, 1870391, 18487, 2128951, 1467447, 1873975, 14907, 2125367, 1463867, 1870391, 18494, 31799, 2142263, 1467454, 1480759, 1887287, 2125367, 2269751, 1870391, 2014775, 2128951, 2273335, 1873975, 2018359, 2125371, 2269751, 1870395, 2014775, 2128958, 2142263, 2286647, 1873982, 1887287, 2031671],
  [7739, 21033, 2131497, 17449, 2127913, 800311, 813609, 1220137, 810025, 1216553, 21033, 2131497, 17463, 30761, 2141225, 813609, 1220137, 810039, 823337, 1229865, 2118203, 2131497, 2275881, 2127913, 2272297, 1206839, 1220137, 1364521, 1216553, 1360937, 2131497, 2275881, 2127927, 2141225, 2285609, 1220137, 1364521, 1216567, 1229865, 1374249],
  [14890, 1463850, 2125354, 1870378, 11305, 18473, 1467433, 2121769, 2128937, 1873961, 14892, 1463852, 2125353, 1870377, 11326, 18477, 1467437, 24617, 31785, 1480745, 2135081, 2142249, 1887273, 2125353, 1870377, 2269737, 2014761, 2121769, 2128937, 1873961, 2266153, 2273321, 2018345, 2125356, 1870380, 2269737, 2014761, 2121790, 2128941, 1873965, 2135081, 2142249, 1887273, 2279465, 2286633, 2031657],
  [5154, 797729, 8405, 800960, 18112, 810688, 2118869, 1207488, 2128576, 1217216, 8738, 801313, 18112, 810688, 21696, 814272, 2128576, 1217216, 2132160, 1220800, 18466, 811041, 21696, 814272, 31424, 824000, 2132160, 1220800, 2141888, 1230528, 2119202, 1207841, 2128576, 1217216, 2132160, 1220800, 2272960, 1361600, 2276544, 1365184, 2128930, 1217569, 2132160, 1220800, 2141888, 1230528, 2276544, 1365184, 2286272, 1374912],
  [15573, 2126037, 1464533, 1871061, 11969, 2122432, 19137, 2129600, 1468097, 1874624, 15553, 2126016, 1464513, 1871040, 25280, 2135744, 32448, 2142912, 1481408, 1887936, 2126016, 2270400, 1871040, 2015424, 2122433, 2266816, 2129601, 2273984, 1874625, 2019008, 2126017, 2270400, 1871041, 2015424, 2135744, 2280128, 2142912, 2287296, 1887936, 2032320],
  [19491, 1468451, 2129955, 1874979, 15907, 1464867, 2126371, 1871395, 19490, 1468450, 2129953, 1874977, 15906, 1464866, 2126369, 1871393, 32801, 1481761, 2143265, 1888289, 2126369, 1871393, 2270753, 2015777, 2129954, 1874978, 2274337, 2019361, 2126370, 1871394, 2270753, 2015777, 2143265, 1888289, 2287649, 2032673],
  [12323, 2122787, 8739, 2119203, 18465, 2128929, 801313, 1207841, 811041, 1217569, 12322, 2122785, 22049, 2132513, 18465, 2128929, 814625, 1221153, 811041, 1217569, 25633, 2136097, 22049, 2132513, 31777, 2142241, 814625, 1221153, 824353, 1230881, 2122786, 2267169, 2132513, 2276897, 2128929, 2273313, 1221153, 1365537, 1217569, 1361953, 2136097, 2280481, 2132513, 2276897, 2142241, 2286625, 1221153, 1365537, 1230881, 1375265],
  [6220, 10314, 145482, 1455180, 1459274, 283722, 19532, 23626, 158794, 1468492, 1472586, 297034, 2129996, 2134090, 696394, 1875020, 1879114, 572490],
  [5854, 1454814, 13010, 1461970, 1461970, 1600210, 9424, 1458384, 1458384, 1596624, 13020, 1461980, 20176, 1469136, 1469136, 1607376, 1458384, 1596624, 1596624, 1734864, 1461980, 1600220, 1469136, 1607376, 1607376, 1745616],
  [9891, 17053, 1466013, 1458851, 1466013, 1604253, 145056, 152221, 290461, 283296, 290461, 428701],
  [16032, 23200, 1472160, 2126496, 2133664, 1878688, 151200, 158368, 296608, 688800, 695968, 572064],
  [6678, 12348, 1461308, 10277, 16440, 1465400, 145095, 151608, 289848, 1455638, 1461308, 1599548, 1459237, 1465400, 1603640, 283335, 289848, 428088],
  [19145, 23239, 158407, 2129609, 2133703, 696007, 1468105, 1472199, 296647, 1874633, 1878727, 572103],
  [11295, 18456, 1467416, 15391, 22552, 1471512, 150559, 157720, 295960, 2121759, 2128920, 1873944, 2125855, 2133016, 1878040, 688159, 695320, 571416],
  [15125, 2125589, 1464085, 1870613, 11491, 24802, 2135266, 1460451, 1473762, 1880290, 807650, 1214178, 945890, 1090274, 804066, 817378, 1223906, 942306, 955618, 1100002],
  [18710, 1467670, 2129174, 1874198, 15075, 1464035, 2125539, 1870563, 24803, 1473763, 2135267, 1880291, 807650, 945890, 1214178, 1090274, 817378, 955618, 1223906, 1100002],
  [14934, 2125398, 22093, 2132557, 1471053, 1877581, 150102, 687702, 157261, 694861, 295501, 570957],
  [1624, 8783, 1457743, 8783, 15951, 1464911, 1457743, 1464911, 1603151, 136792, 143951, 282191, 143951, 151119, 289359, 282191, 289359, 427599],
  [11867, 1460827, 15957, 1464917, 151125, 289365, 1460827, 1599067, 1464917, 1603157, 289365, 427605],
  [4784, 8791, 143959, 18090, 22103, 157271, 2128554, 2132567, 694871, 1453744, 1457751, 282199, 1467050, 1471063, 295511, 1873578, 1877591, 570967],
  [5635, 18475, 2128939, 1454595, 1467435, 1873963, 9227, 22537, 2133001, 1458187, 1471497, 1878025, 144395, 157705, 695305, 282635, 295945, 571401],
  [1, 5174, 1454134, 11317, 18485, 1467445, 2121781, 2128949, 1873973, 2066, 9232, 1458192, 15376, 22544, 1471504, 2125840, 2133008, 1878032, 137234, 144400, 282640, 150544, 157712, 295952, 688144, 695312, 571408],
  [5229, 1454189, 12303, 1461263, 1461263, 1599503, 9233, 1458193, 16398, 1465358, 1465358, 1603598, 144401, 282641, 151566, 289806, 289806, 428046],
  [10358, 22661, 2133125, 1459318, 1471621, 1878149, 145133, 157826, 695426, 283373, 296066, 571522],
  [15493, 22631, 1471591, 2125957, 2133095, 1878119, 150658, 157796, 296036, 688258, 695396, 571492],
  [6228, 9845, 144615, 11903, 15996, 151164, 1460863, 1464956, 289404, 1455188, 1458805, 282855, 1460863, 1464956, 289404, 1599103, 1603196, 427644],
  [5853, 1454813, 13009, 1461969, 1461969, 1600209, 9931, 1458891, 17099, 1466059, 1466059, 1604299, 145099, 283339, 152267, 290507, 290507, 428747],
  [10279, 1459239, 22594, 1471554, 2133058, 1878082, 145099, 283339, 157761, 296001, 695361, 571457],
  [19156, 2129620, 1468116, 1874644, 23242, 2133706, 1472202, 1878730, 158410, 696010, 296650, 572106],
  [2764, 15426, 2125890, 9265, 22577, 2133041, 1458225, 1471537, 1878065, 137931, 150593, 688193, 144432, 157744, 695344, 282672, 295984, 571440],
  [9495, 22802, 2133266, 144660, 157969, 695569, 1458455, 1471762, 1878290, 282900, 296209, 571665],
  [9492, 144660, 1458452, 282900, 16660, 151828, 1465620, 290068, 1465620, 290068, 1603860, 428308],
  [8972, 1457930, 1457931, 1596170, 12567, 1461527, 19722, 1468682, 1468682, 1606922, 1457932, 1596170, 1596171, 1734410, 1461527, 1599767, 1468682, 1606922, 1606922, 1745162],
  [13064, 1462024, 17160, 1466120, 152328, 290568, 1462024, 1600264, 1466120, 1604360, 290568, 428808],
  [7337, 2117801, 14477, 2124941, 1463437, 1869965, 17064, 2127528, 24204, 2134668, 1473164, 1879692, 799912, 1206440, 807052, 1213580, 945292, 1089676, 809640, 1216168, 816780, 1223308, 955020, 1099404],
  [7320, 14480, 1463440, 2117783, 2124944, 1869968, 3766, 10895, 1459855, 17046, 24207, 1473167, 2127510, 2134671, 1879695, 799893, 807052, 945292, 1206421, 1213580, 1089676, 796339, 803468, 941708, 809621, 816780, 955020, 1216149, 1223308, 1099404],
  [10937, 2121401, 18095, 2128559, 1467055, 1873583, 7347, 2117811, 14504, 2124968, 1463464, 1869992, 17075, 2127539, 24232, 2134696, 1473192, 1879720, 799923, 1206451, 807080, 1213608, 945320, 1089704, 809651, 1216179, 816808, 1223336, 955048, 1099432],
  [14505, 1463465, 2124969, 1869993, 10920, 1459880, 24232, 1473192, 2134696, 1879720, 807080, 945320, 1213608, 1089704, 803496, 941736, 816808, 955048, 1223336, 1099432],
  [10934, 2121395, 20659, 2131123, 17075, 2127539, 813235, 1219763, 809651, 1216179, 24243, 2134707, 20659, 2131123, 30387, 2140851, 813235, 1219763, 822963, 1229491, 2121398, 2265779, 2131123, 2275507, 2127539, 2271923, 1219763, 1364147, 1216179, 1360563, 2134707, 2279091, 2131123, 2275507, 2140851, 2285235, 1219763, 1364147, 1229491, 1373875],
  [6310, 1455270, 18105, 1467065, 2128569, 1873593, 14515, 1463475, 2124979, 1870003, 18102, 1467062, 2128563, 1873587, 15026, 1463986, 2124979, 1870003, 18613, 1467573, 31411, 1480371, 2141875, 1886899, 2124979, 1870003, 2269363, 2014387, 2128566, 1873590, 2272947, 2017971, 2125490, 1870514, 2269363, 2014387, 2129077, 1874101, 2141875, 1886899, 2286259, 2031283],
  [7858, 799923, 17045, 809621, 20629, 813205, 2127509, 1216149, 2131093, 1219733, 17078, 809651, 20629, 813205, 30357, 822933, 2131093, 1219733, 2140821, 1229461, 2118322, 1206451, 2127509, 1216149, 2131093, 1219733, 2271893, 1360533, 2275477, 1364117, 2127542, 1216179, 2131093, 1219733, 2140821, 1229461, 2275477, 1364117, 2285205, 1373845],
  [14488, 2124951, 1463448, 1869975, 10907, 2121366, 18075, 2128534, 1467035, 1873558, 14996, 2124949, 1463956, 1869973, 11445, 24213, 2134677, 18586, 31381, 2141845, 1467546, 1480341, 1886869, 2124949, 2269333, 1869973, 2014357, 2121371, 2265749, 2128539, 2272917, 1873563, 2017941, 2125460, 2269333, 1870484, 2014357, 2121909, 2134677, 2279061, 2129050, 2141845, 2286229, 1874074, 1886869, 2031253],
  [13037, 17133, 152301, 1461997, 1466093, 290541, 1461997, 1466093, 290541, 1600237, 1604333, 428781],
  [2675, 137842, 15984, 151151, 2126448, 688751, 9468, 144633, 22775, 157942, 2133239, 695542, 1458428, 282873, 1471735, 296182, 1878263, 571638],
  [10276, 145092, 16431, 151599, 1465391, 289839, 1459236, 283332, 1465391, 289839, 1603631, 428079],
  [8717, 1457677, 1457677, 1595917, 6664, 12338, 1461298, 12387, 19468, 1468428, 1461347, 1468428, 1606668, 1457676, 1595916, 1595916, 1734156, 1455624, 1461298, 1599538, 1461347, 1468428, 1606668, 1599587, 1606668, 1744908],
  [2798, 9319, 1458279, 137965, 144484, 282724, 10332, 16482, 1465442, 145125, 151650, 289890, 1459292, 1465442, 1603682, 283365, 289890, 428130],
  [7290, 2117754, 17017, 2127481, 799865, 1206393, 809593, 1216121, 20573, 2131037, 16989, 2127453, 813149, 1219677, 809565, 1216093, 20573, 2131037, 30301, 2140765, 813149, 1219677, 822877, 1229405, 2131037, 2275421, 2127453, 2271837, 1219677, 1364061, 1216093, 1360477, 2131037, 2275421, 2140765, 2285149, 1219677, 1364061, 1229405, 1373789],
  [10875, 18017, 1466977, 2121339, 2128481, 1873505, 14432, 1463392, 2124896, 1869920, 10846, 18014, 1466974, 2121309, 2128477, 1873501, 14431, 1463391, 2124893, 1869917, 24157, 31325, 1480285, 2134621, 2141789, 1886813, 2124893, 1869917, 2269277, 2014301, 2121310, 2128478, 1873502, 2265693, 2272861, 2017885, 2124895, 1869919, 2269277, 2014301, 2134621, 2141789, 1886813, 2279005, 2286173, 2031197],
  [18442, 22538, 157706, 1467402, 1471498, 295946, 2128906, 2133002, 695306, 1873930, 1878026, 571402],
  [11398, 2121862, 18537, 2129001, 1467497, 1874025, 14949, 2125413, 1463909, 1870437, 10858, 2121322, 18026, 2128490, 1466986, 1873514, 14444, 2124902, 1463404, 1869926, 24166, 2134630, 31334, 2141798, 1480294, 1886822, 2124902, 2269286, 1869926, 2014310, 2121320, 2265702, 2128488, 2272870, 1873512, 2017894, 2124907, 2269286, 1869931, 2014310, 2134630, 2279014, 2141798, 2286182, 1886822, 2031206],
  [3719, 796292, 7811, 799876, 17031, 809604, 2118275, 1206404, 2127495, 1216132, 7276, 799846, 16998, 809574, 20582, 813158, 2127462, 1216102, 2131046, 1219686, 17000, 809574, 20582, 813158, 30310, 822886, 2131046, 1219686, 2140774, 1229414, 2117739, 1206374, 2127462, 1216102, 2131046, 1219686, 2271846, 1360486, 2275430, 1364070, 2127464, 1216102, 2131046, 1219686, 2140774, 1229414, 2275430, 1364070, 2285158, 1373798],
  [11281, 18449, 1467409, 15377, 22545, 1471505, 150545, 157713, 295953, 2121745, 2128913, 1873937, 2125841, 2133009, 1878033, 688145, 695313, 571409],
  [11970, 18114, 810690, 21698, 814274, 2122434, 2128578, 1217218, 2132162, 1220802, 21698, 814274, 25282, 31426, 824002, 2132162, 1220802, 2135746, 2141890, 1230530, 2122434, 2128578, 1217218, 2132162, 1220802, 2266818, 2272962, 1361602, 2276546, 1365186, 2132162, 1220802, 2135746, 2141890, 1230530, 2276546, 1365186, 2280130, 2286274, 1374914],
  [19139, 2129603, 1468099, 1874627, 15555, 2126019, 1464515, 1871043, 19138, 2129602, 1468098, 1874626, 15621, 2126018, 1464581, 1871042, 32450, 2142914, 1481410, 1887938, 2126018, 2270402, 1871042, 2015426, 2129602, 2273986, 1874626, 2019010, 2126085, 2270402, 1871109, 2015426, 2142914, 2287298, 1887938, 2032322],
  [5900, 1454860, 9992, 1458952, 145160, 283400, 19207, 1468167, 23302, 1472262, 158470, 296710, 2129671, 1874695, 2133766, 1878790, 696070, 572166],
  [8453, 21695, 2132159, 18111, 2128575, 800962, 814271, 1220799, 810687, 1217215, 21695, 2132159, 18114, 31423, 2141887, 814271, 1220799, 810690, 823999, 1230527, 2118917, 2132159, 2276543, 2128575, 2272959, 1207490, 1220799, 1365183, 1217215, 1361599, 2132159, 2276543, 2128578, 2141887, 2286271, 1220799, 1365183, 1217218, 1230527, 1374911],
  [15560, 1464520, 2126024, 1871048, 11967, 19135, 1468095, 2122431, 2129599, 1874623, 15615, 1464575, 2126015, 1871039, 25279, 32447, 1481407, 2135743, 2142911, 1887935, 2126015, 1871039, 2270399, 2015423, 2122431, 2129599, 1874623, 2266815, 2273983, 2019007, 2126079, 1871103, 2270399, 2015423, 2135743, 2142911, 1887935, 2280127, 2287295, 2032319],
  [12039, 16134, 151302, 19201, 23296, 158464, 1468161, 1472256, 296704, 2122503, 2126598, 688902, 2129665, 2133760, 696064, 1874689, 1878784, 572160],
  [12012, 19174, 1468134, 16107, 23269, 1472229, 151275, 158437, 296677, 2122476, 2129638, 1874662, 2126571, 2133733, 1878757, 688875, 696037, 572133],
  [9465, 144633, 16633, 151801, 1465593, 290041, 1458425, 282873, 1465593, 290041, 1603833, 428281],
  [8945, 1457905, 1457904, 1596144, 5374, 12540, 1461500, 12533, 19695, 1468655, 1461493, 1468655, 1606895, 1457903, 1596143, 1596143, 1734383, 1454334, 1461500, 1599740, 1461493, 1468655, 1606895, 1599733, 1606895, 1745135],
  [9459, 16627, 1465587, 144627, 151795, 290035, 1458419, 1465587, 1603827, 282867, 290035, 428275],
  [6217, 1455177, 19529, 1468489, 2129993, 1875017, 15892, 1464852, 2126356, 1871380, 12308, 1461268, 25620, 1474580, 2136084, 1881108, 808467, 946707, 1214995, 1091091, 804883, 943123, 818195, 956435, 1224723, 1100819],
  [19477, 2129941, 1468437, 1874965, 15893, 2126357, 1464853, 1871381, 25619, 2136083, 1474579, 1881107, 808467, 1214995, 946707, 1091091, 818195, 1224723, 956435, 1100819],
  [12309, 19134, 1468094, 2122773, 2129598, 1874622, 8725, 15550, 1464510, 2119189, 2126014, 1871038, 18451, 25277, 1474237, 2128915, 2135741, 1880765, 801299, 808125, 946365, 1207827, 1214653, 1090749, 811027, 817853, 956093, 1217555, 1224381, 1100477],
  [15594, 2126058, 1464554, 1871082, 11965, 25277, 2135741, 1460925, 1474237, 1880765, 808125, 1214653, 946365, 1090749, 804541, 817853, 1224381, 942781, 956093, 1100477],
  [15571, 1464531, 2126035, 1871059, 11964, 1460924, 25275, 1474235, 2135739, 1880763, 808123, 946363, 1214651, 1090747, 804539, 942779, 817851, 956091, 1224379, 1100475],
  [12361, 2122825, 19160, 2129624, 1468120, 1874648, 8724, 2119188, 15548, 2126012, 1464508, 1871036, 18452, 2128916, 25276, 2135740, 1474236, 1880764, 801299, 1207827, 808123, 1214651, 946363, 1090747, 811027, 1217555, 817851, 1224379, 956091, 1100475],
  [8426, 15588, 1464548, 2118890, 2126052, 1871076, 18109, 25274, 1474234, 2128573, 2135738, 1880762, 800957, 808122, 946362, 1207485, 1214650, 1090746, 810685, 817850, 956090, 1217213, 1224378, 1100474],
  [8403, 2118867, 15557, 2126021, 1464517, 1871045, 5140, 18107, 2128571, 11962, 25274, 2135738, 1460922, 1474234, 1880762, 800955, 1207483, 808122, 1214650, 946362, 1090746, 797715, 810683, 1217211, 804538, 817850, 1224378, 942778, 956090, 1100474],
  [11517, 18685, 1467645, 15602, 22770, 1471730, 150770, 157938, 296178, 2121981, 2129149, 1874173, 2126066, 2133234, 1878258, 688370, 695538, 571634],
  [7957, 2118421, 17634, 2128098, 800482, 1207010, 810210, 1216738, 21215, 2131679, 17631, 2128095, 813791, 1220319, 810207, 1216735, 21215, 2131679, 30943, 2141407, 813791, 1220319, 823519, 1230047, 2131679, 2276063, 2128095, 2272479, 1220319, 1364703, 1216735, 1361119, 2131679, 2276063, 2141407, 2285791, 1220319, 1364703, 1230047, 1374431],
  [15107, 1464067, 2125571, 1870595, 11487, 18655, 1467615, 2121951, 2129119, 1874143, 15080, 1464040, 2125535, 1870559, 24799, 31967, 1480927, 2135263, 2142431, 1887455, 2125535, 1870559, 2269919, 2014943, 2121951, 2129119, 1874143, 2266335, 2273503, 2018527, 2125544, 1870568, 2269919, 2014943, 2135263, 2142431, 1887455, 2279647, 2286815, 2031839],
  [18665, 22759, 157927, 1467625, 1471719, 296167, 2129129, 2133223, 695527, 1874153, 1878247, 571623],
  [15098, 1464058, 2125562, 1870586, 11489, 18657, 1467617, 2121952, 2129120, 1874144, 15073, 1464033, 2125536, 1870560, 24800, 31968, 1480928, 2135264, 2142432, 1887456, 2125536, 1870560, 2269920, 2014944, 2121953, 2129121, 1874145, 2266336, 2273504, 2018528, 2125537, 1870561, 2269920, 2014944, 2135264, 2142432, 1887456, 2279648, 2286816, 2031840],
  [7930, 2118394, 4691, 17632, 2128096, 800480, 1207008, 797264, 810208, 1216736, 8275, 21216, 2131680, 17632, 2128096, 800848, 813792, 1220320, 810208, 1216736, 21216, 2131680, 18001, 30944, 2141408, 813792, 1220320, 810576, 823520, 1230048, 2118737, 2131680, 2276064, 2128096, 2272480, 1207376, 1220320, 1364704, 1216736, 1361120, 2131680, 2276064, 2128465, 2141408, 2285792, 1220320, 1364704, 1217104, 1230048, 1374432],
  [19107, 2129571, 1468067, 1874595, 15443, 2125906, 1464403, 1870930, 19027, 2129490, 1467987, 1874514, 15443, 2125904, 1464403, 1870928, 32336, 2142800, 1481296, 1887824, 2125904, 2270288, 1870928, 2015312, 2129489, 2273872, 1874513, 2018896, 2125905, 2270288, 1870929, 2015312, 2142800, 2287184, 1887824, 2032208],
  [8275, 800848, 11939, 18002, 810576, 2118738, 1207376, 2122403, 2128466, 1217104, 11859, 18000, 810576, 21584, 814160, 2122322, 2128464, 1217104, 2132048, 1220688, 21584, 814160, 25168, 31312, 823888, 2132048, 1220688, 2135632, 2141776, 1230416, 2122321, 2128464, 1217104, 2132048, 1220688, 2266704, 2272848, 1361488, 2276432, 1365072, 2132048, 1220688, 2135632, 2141776, 1230416, 2276432, 1365072, 2280016, 2286160, 1374800]
]

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.BarHistogram

open BarHistogramWeights GeneratingFunction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ledger_mass_eq : ∀ j : Fin 18,
    (∑ c : Fin 128, ((ledgerRows[c.val]!).map
      (fun x => if x / 131072 = j.val then rowMass (x % 131072) else 0)).sum) =
    ∑ k : Fin 272, ((histogramGroups.get j).2.getD k.val 0).toNat * (2 ^ 23 : ℕ) ^ k.val := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem degrees_bounded : ∀ j : Fin 18, (histogramGroups.get j).2.length ≤ 272 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_eq_zero (j : Fin 18) (d : ℕ) (hd : 272 ≤ d) :
    (histogramGroups.get j).2.getD d 0 = 0 :=
  List.getD_eq_default _ _ ((degrees_bounded j).trans hd)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coeff_bounds_finite : ∀ (j : Fin 18) (k : Fin 272),
    0 ≤ (histogramGroups.get j).2.getD k.val 0 ∧
    ((histogramGroups.get j).2.getD k.val 0).toNat < 2 ^ 23 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem coeff_bounds (j : Fin 18) (d : ℕ) :
    0 ≤ (histogramGroups.get j).2.getD d 0 ∧
    ((histogramGroups.get j).2.getD d 0).toNat < 2 ^ 23 := by
  by_cases hd : d < 272
  · exact coeff_bounds_finite j ⟨d, hd⟩
  · rw [coeff_eq_zero j d (by omega)]
    decide

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.BarHistogram

open BarData BarHistogramWeights GeneratingFunction OMA.S_oeis_a299896

set_option maxRecDepth 16384 in
private theorem code_lt (p : Vec) : BarTable.anchorCode p < 131072 :=
  Nat.mod_lt _ (by decide)

set_option maxRecDepth 16384 in
theorem dist_lt (p : Vec) (s : Fin 48) : BarTable.anchorDist p s < 272 := by
  rw [anchorDist_eq, distFromCode, Nat.shiftRight_eq_div_pow]
  have h := code_lt p
  have ht := Nat.mod_lt ((BarTable.offsets[BarTable.anchorCode p % 512]?.getD 0) >>> (4*s.val)) (by decide : 0<16)
  norm_num at *
  omega

set_option maxRecDepth 16384 in
private theorem tag_spec (u : Valid FastChart.locate) :
    tag u.val / 131072 = (labelAt (FastChart.locate (decode u.val)) (decode u.val)).val ∧
    tag u.val % 131072 = BarTable.anchorCode (decode u.val) := by
  have hs := ((correct_iff _ _).mp u.property).2.2.2
  rw [tag, kind_valid u, hs]
  have h := code_lt (decode u.val)
  omega

set_option maxRecDepth 16384 in
def packed (j : Fin 18) (x : ℕ) : ℕ :=
  if x / 131072 = j.val then rowMass (x % 131072) else 0

set_option maxRecDepth 16384 in
private theorem sum_at_tag (u : Valid FastChart.locate) (j : Fin 18) :
    (∑ s : Fin 48, if labelAt (FastChart.locate (decode u.val)) (decode u.val) = j then
      (2^23 : ℕ) ^ BarTable.anchorDist (decode u.val) s else 0) = packed j (tag u.val) := by
  simp only [packed, (tag_spec u).1, (tag_spec u).2, Fin.val_inj, rowMass_eq, anchorDist_eq]
  split <;> simp_all

variable {F : RationalFan (Fin 66) (Fin 128) Vec} (M : ChartModel F)

set_option maxRecDepth 16384 in
private abbrev Address := Fin 48 × F.AnchorCell

set_option maxRecDepth 16384 in
private def classOf (a : Address (F:=F)) : Fin 18 :=
  labelAt (FastChart.locate a.2.val) a.2.val

set_option maxRecDepth 16384 in
private def degree (a : Address (F:=F)) : Fin 272 :=
  ⟨BarTable.anchorDist a.2.val a.1, dist_lt _ _⟩

set_option maxRecDepth 16384 in
private abbrev addrEq := anchorCodes M FastChart.locate FastChart.locates reconstruct

set_option maxRecDepth 16384 in
private noncomputable abbrev anchorFintype : Fintype F.AnchorCell :=
  Fintype.ofEquiv (Valid FastChart.locate) (addrEq M).symm

include M in
set_option maxRecDepth 16384 in
private theorem size_bound [Fintype F.AnchorCell] : Fintype.card (Address (F:=F)) < 2^23 := by
  have h : Fintype.card (Valid FastChart.locate) ≤ Fintype.card Code :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change Fintype.card (Fin 48 × F.AnchorCell) < _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_congr (addrEq M)]
  norm_num [Code, Digits, Fintype.card_prod] at h ⊢
  omega

include M in
set_option maxRecDepth 16384 in
theorem masses_on_ledger [Fintype F.AnchorCell] (j : Fin 18) :
    (∑ a ∈ Finset.univ.filter (fun a : Address (F:=F) => classOf a = j),
      (2^23 : ℕ)^(degree a).val) =
      ∑ c : Fin 128, ((ledger c).map (packed j)).sum := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← sum_ledger]
  rw [← (addrEq M).sum_comp (fun u => packed j (tag u.val))]
  apply Finset.sum_congr rfl
  intro a _
  let u := addrEq M a
  have hd : decode u.val = a.val := decode_encode M FastChart.locate FastChart.locates reconstruct a
  change (∑ s : Fin 48, if labelAt (FastChart.locate a.val) a.val = j then
    (2^23 : ℕ)^BarTable.anchorDist a.val s else 0) = packed j (tag u.val)
  simpa only [hd] using sum_at_tag u j

include M in
set_option maxRecDepth 16384 in
theorem counts_from_ledger [Fintype F.AnchorCell] (checked : ∀ c : Fin 128, ledger c = ledgerRows[c.val]!)
    (j : Fin 18) (d : ℕ) : (histogramGroups.get j).2.getD d 0 =
      ↑(Finset.univ.filter (fun a : Address (F:=F) =>
        classOf a = j ∧ BarTable.anchorDist a.2.val a.1 = d)).card := by
  by_cases hd : d < 272
  · let k : Fin 272 := ⟨d,hd⟩
    let expected (j : Fin 18) (k : Fin 272) := ((histogramGroups.get j).2.getD k.val 0).toNat
    have he (j : Fin 18) :
        (∑ a ∈ Finset.univ.filter (fun a : Address (F:=F) => classOf a = j),
          (2^23 : ℕ)^(degree a).val) = ∑ k : Fin 272, expected j k * (2^23 : ℕ)^k.val := by
      rw [masses_on_ledger M]; simp_rw [checked]; exact ledger_mass_eq j
    have hc := PackedHistogram.binned_counts_of_packed (classOf (F:=F)) degree expected
      (2^23 : ℕ) (by decide) (size_bound M) (fun j k => (coeff_bounds j k.val).2) he j k
    have split (a : Address (F:=F)) : degree a = k ↔ BarTable.anchorDist a.2.val a.1 = d :=
      Fin.ext_iff
    have hs : (Finset.univ.filter fun a : Address (F:=F) => classOf a = j ∧ degree a = k) =
        (Finset.univ.filter fun a : Address (F:=F) => classOf a = j ∧
          BarTable.anchorDist a.2.val a.1 = d) :=
      Finset.filter_congr fun a _ => and_congr_right fun _ => split a
    rw [hs] at hc
    rw [← Int.toNat_of_nonneg (coeff_bounds j d).1]
    change ((expected j k : ℕ) : ℤ) = _
    exact congrArg (fun t : ℕ => (t : ℤ)) hc.symm
  · rw [coeff_eq_zero j d (by omega)]
    have hempty : (Finset.univ.filter (fun a : Address (F:=F) =>
        classOf a = j ∧ BarTable.anchorDist a.2.val a.1 = d)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e := (Finset.mem_filter.mp ha).2.2
      have hb := dist_lt a.2.val a.1
      omega
    simp [hempty]

include M in
set_option maxHeartbeats 2000000 in

set_option maxRecDepth 16384 in
theorem root_of_ledger (checked : ∀ c : Fin 128, ledger c = ledgerRows[c.val]!)
    (dist : ∀ x : Vertex, bar.edist origin x = ↑(BarTable.distance x.2 x.1)) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), denominator.getD j 0 * (coordination (n-j) : ℤ)) =
      OMA.S_oeis_a299896.numerator.getD n 0 := by
  let _ := anchorFintype M
  exact recurrence M (fun a => FastChart.locate a.val) (fun a => FastChart.locates a.val)
    (fun a => labelAt (FastChart.locate a.val) a.val) (fun a => labelAt_weights _ _)
    (counts_from_ledger M checked) dist

end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.BarHistogram
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem l0 : ledger 0 = ledgerRows[0]! := by decide +kernel
private theorem l1 : ledger 1 = ledgerRows[1]! := by decide +kernel
private theorem l2 : ledger 2 = ledgerRows[2]! := by decide +kernel
private theorem l3 : ledger 3 = ledgerRows[3]! := by decide +kernel
private theorem l4 : ledger 4 = ledgerRows[4]! := by decide +kernel
private theorem l5 : ledger 5 = ledgerRows[5]! := by decide +kernel
private theorem l6 : ledger 6 = ledgerRows[6]! := by decide +kernel
private theorem l7 : ledger 7 = ledgerRows[7]! := by decide +kernel
private theorem l8 : ledger 8 = ledgerRows[8]! := by decide +kernel
private theorem l9 : ledger 9 = ledgerRows[9]! := by decide +kernel
private theorem l10 : ledger 10 = ledgerRows[10]! := by decide +kernel
private theorem l11 : ledger 11 = ledgerRows[11]! := by decide +kernel
private theorem l12 : ledger 12 = ledgerRows[12]! := by decide +kernel
private theorem l13 : ledger 13 = ledgerRows[13]! := by decide +kernel
private theorem l14 : ledger 14 = ledgerRows[14]! := by decide +kernel
private theorem l15 : ledger 15 = ledgerRows[15]! := by decide +kernel
private theorem l16 : ledger 16 = ledgerRows[16]! := by decide +kernel
private theorem l17 : ledger 17 = ledgerRows[17]! := by decide +kernel
private theorem l18 : ledger 18 = ledgerRows[18]! := by decide +kernel
private theorem l19 : ledger 19 = ledgerRows[19]! := by decide +kernel
private theorem l20 : ledger 20 = ledgerRows[20]! := by decide +kernel
private theorem l21 : ledger 21 = ledgerRows[21]! := by decide +kernel
private theorem l22 : ledger 22 = ledgerRows[22]! := by decide +kernel
private theorem l23 : ledger 23 = ledgerRows[23]! := by decide +kernel
private theorem l24 : ledger 24 = ledgerRows[24]! := by decide +kernel
private theorem l25 : ledger 25 = ledgerRows[25]! := by decide +kernel
private theorem l26 : ledger 26 = ledgerRows[26]! := by decide +kernel
private theorem l27 : ledger 27 = ledgerRows[27]! := by decide +kernel
private theorem l28 : ledger 28 = ledgerRows[28]! := by decide +kernel
private theorem l29 : ledger 29 = ledgerRows[29]! := by decide +kernel
private theorem l30 : ledger 30 = ledgerRows[30]! := by decide +kernel
private theorem l31 : ledger 31 = ledgerRows[31]! := by decide +kernel
private theorem l32 : ledger 32 = ledgerRows[32]! := by decide +kernel
private theorem l33 : ledger 33 = ledgerRows[33]! := by decide +kernel
private theorem l34 : ledger 34 = ledgerRows[34]! := by decide +kernel
private theorem l35 : ledger 35 = ledgerRows[35]! := by decide +kernel
private theorem l36 : ledger 36 = ledgerRows[36]! := by decide +kernel
private theorem l37 : ledger 37 = ledgerRows[37]! := by decide +kernel
private theorem l38 : ledger 38 = ledgerRows[38]! := by decide +kernel
private theorem l39 : ledger 39 = ledgerRows[39]! := by decide +kernel
private theorem l40 : ledger 40 = ledgerRows[40]! := by decide +kernel
private theorem l41 : ledger 41 = ledgerRows[41]! := by decide +kernel
private theorem l42 : ledger 42 = ledgerRows[42]! := by decide +kernel
private theorem l43 : ledger 43 = ledgerRows[43]! := by decide +kernel
private theorem l44 : ledger 44 = ledgerRows[44]! := by decide +kernel
private theorem l45 : ledger 45 = ledgerRows[45]! := by decide +kernel
private theorem l46 : ledger 46 = ledgerRows[46]! := by decide +kernel
private theorem l47 : ledger 47 = ledgerRows[47]! := by decide +kernel
private theorem l48 : ledger 48 = ledgerRows[48]! := by decide +kernel
private theorem l49 : ledger 49 = ledgerRows[49]! := by decide +kernel
private theorem l50 : ledger 50 = ledgerRows[50]! := by decide +kernel
private theorem l51 : ledger 51 = ledgerRows[51]! := by decide +kernel
private theorem l52 : ledger 52 = ledgerRows[52]! := by decide +kernel
private theorem l53 : ledger 53 = ledgerRows[53]! := by decide +kernel
private theorem l54 : ledger 54 = ledgerRows[54]! := by decide +kernel
private theorem l55 : ledger 55 = ledgerRows[55]! := by decide +kernel
private theorem l56 : ledger 56 = ledgerRows[56]! := by decide +kernel
private theorem l57 : ledger 57 = ledgerRows[57]! := by decide +kernel
private theorem l58 : ledger 58 = ledgerRows[58]! := by decide +kernel
private theorem l59 : ledger 59 = ledgerRows[59]! := by decide +kernel
private theorem l60 : ledger 60 = ledgerRows[60]! := by decide +kernel
private theorem l61 : ledger 61 = ledgerRows[61]! := by decide +kernel
private theorem l62 : ledger 62 = ledgerRows[62]! := by decide +kernel
private theorem l63 : ledger 63 = ledgerRows[63]! := by decide +kernel
private theorem l64 : ledger 64 = ledgerRows[64]! := by decide +kernel
private theorem l65 : ledger 65 = ledgerRows[65]! := by decide +kernel
private theorem l66 : ledger 66 = ledgerRows[66]! := by decide +kernel
private theorem l67 : ledger 67 = ledgerRows[67]! := by decide +kernel
private theorem l68 : ledger 68 = ledgerRows[68]! := by decide +kernel
private theorem l69 : ledger 69 = ledgerRows[69]! := by decide +kernel
private theorem l70 : ledger 70 = ledgerRows[70]! := by decide +kernel
private theorem l71 : ledger 71 = ledgerRows[71]! := by decide +kernel
private theorem l72 : ledger 72 = ledgerRows[72]! := by decide +kernel
private theorem l73 : ledger 73 = ledgerRows[73]! := by decide +kernel
private theorem l74 : ledger 74 = ledgerRows[74]! := by decide +kernel
private theorem l75 : ledger 75 = ledgerRows[75]! := by decide +kernel
private theorem l76 : ledger 76 = ledgerRows[76]! := by decide +kernel
private theorem l77 : ledger 77 = ledgerRows[77]! := by decide +kernel
private theorem l78 : ledger 78 = ledgerRows[78]! := by decide +kernel
private theorem l79 : ledger 79 = ledgerRows[79]! := by decide +kernel
private theorem l80 : ledger 80 = ledgerRows[80]! := by decide +kernel
private theorem l81 : ledger 81 = ledgerRows[81]! := by decide +kernel
private theorem l82 : ledger 82 = ledgerRows[82]! := by decide +kernel
private theorem l83 : ledger 83 = ledgerRows[83]! := by decide +kernel
private theorem l84 : ledger 84 = ledgerRows[84]! := by decide +kernel
private theorem l85 : ledger 85 = ledgerRows[85]! := by decide +kernel
private theorem l86 : ledger 86 = ledgerRows[86]! := by decide +kernel
private theorem l87 : ledger 87 = ledgerRows[87]! := by decide +kernel
private theorem l88 : ledger 88 = ledgerRows[88]! := by decide +kernel
private theorem l89 : ledger 89 = ledgerRows[89]! := by decide +kernel
private theorem l90 : ledger 90 = ledgerRows[90]! := by decide +kernel
private theorem l91 : ledger 91 = ledgerRows[91]! := by decide +kernel
private theorem l92 : ledger 92 = ledgerRows[92]! := by decide +kernel
private theorem l93 : ledger 93 = ledgerRows[93]! := by decide +kernel
private theorem l94 : ledger 94 = ledgerRows[94]! := by decide +kernel
private theorem l95 : ledger 95 = ledgerRows[95]! := by decide +kernel
private theorem l96 : ledger 96 = ledgerRows[96]! := by decide +kernel
private theorem l97 : ledger 97 = ledgerRows[97]! := by decide +kernel
private theorem l98 : ledger 98 = ledgerRows[98]! := by decide +kernel
private theorem l99 : ledger 99 = ledgerRows[99]! := by decide +kernel
private theorem l100 : ledger 100 = ledgerRows[100]! := by decide +kernel
private theorem l101 : ledger 101 = ledgerRows[101]! := by decide +kernel
private theorem l102 : ledger 102 = ledgerRows[102]! := by decide +kernel
private theorem l103 : ledger 103 = ledgerRows[103]! := by decide +kernel
private theorem l104 : ledger 104 = ledgerRows[104]! := by decide +kernel
private theorem l105 : ledger 105 = ledgerRows[105]! := by decide +kernel
private theorem l106 : ledger 106 = ledgerRows[106]! := by decide +kernel
private theorem l107 : ledger 107 = ledgerRows[107]! := by decide +kernel
private theorem l108 : ledger 108 = ledgerRows[108]! := by decide +kernel
private theorem l109 : ledger 109 = ledgerRows[109]! := by decide +kernel
private theorem l110 : ledger 110 = ledgerRows[110]! := by decide +kernel
private theorem l111 : ledger 111 = ledgerRows[111]! := by decide +kernel
private theorem l112 : ledger 112 = ledgerRows[112]! := by decide +kernel
private theorem l113 : ledger 113 = ledgerRows[113]! := by decide +kernel
private theorem l114 : ledger 114 = ledgerRows[114]! := by decide +kernel
private theorem l115 : ledger 115 = ledgerRows[115]! := by decide +kernel
private theorem l116 : ledger 116 = ledgerRows[116]! := by decide +kernel
private theorem l117 : ledger 117 = ledgerRows[117]! := by decide +kernel
private theorem l118 : ledger 118 = ledgerRows[118]! := by decide +kernel
private theorem l119 : ledger 119 = ledgerRows[119]! := by decide +kernel
private theorem l120 : ledger 120 = ledgerRows[120]! := by decide +kernel
private theorem l121 : ledger 121 = ledgerRows[121]! := by decide +kernel
private theorem l122 : ledger 122 = ledgerRows[122]! := by decide +kernel
private theorem l123 : ledger 123 = ledgerRows[123]! := by decide +kernel
private theorem l124 : ledger 124 = ledgerRows[124]! := by decide +kernel
private theorem l125 : ledger 125 = ledgerRows[125]! := by decide +kernel
private theorem l126 : ledger 126 = ledgerRows[126]! := by decide +kernel
private theorem l127 : ledger 127 = ledgerRows[127]! := by decide +kernel
theorem ledger_checked (c : Fin 128) : ledger c = ledgerRows[c.val]! := by
  fin_cases c
  · exact l0
  · exact l1
  · exact l2
  · exact l3
  · exact l4
  · exact l5
  · exact l6
  · exact l7
  · exact l8
  · exact l9
  · exact l10
  · exact l11
  · exact l12
  · exact l13
  · exact l14
  · exact l15
  · exact l16
  · exact l17
  · exact l18
  · exact l19
  · exact l20
  · exact l21
  · exact l22
  · exact l23
  · exact l24
  · exact l25
  · exact l26
  · exact l27
  · exact l28
  · exact l29
  · exact l30
  · exact l31
  · exact l32
  · exact l33
  · exact l34
  · exact l35
  · exact l36
  · exact l37
  · exact l38
  · exact l39
  · exact l40
  · exact l41
  · exact l42
  · exact l43
  · exact l44
  · exact l45
  · exact l46
  · exact l47
  · exact l48
  · exact l49
  · exact l50
  · exact l51
  · exact l52
  · exact l53
  · exact l54
  · exact l55
  · exact l56
  · exact l57
  · exact l58
  · exact l59
  · exact l60
  · exact l61
  · exact l62
  · exact l63
  · exact l64
  · exact l65
  · exact l66
  · exact l67
  · exact l68
  · exact l69
  · exact l70
  · exact l71
  · exact l72
  · exact l73
  · exact l74
  · exact l75
  · exact l76
  · exact l77
  · exact l78
  · exact l79
  · exact l80
  · exact l81
  · exact l82
  · exact l83
  · exact l84
  · exact l85
  · exact l86
  · exact l87
  · exact l88
  · exact l89
  · exact l90
  · exact l91
  · exact l92
  · exact l93
  · exact l94
  · exact l95
  · exact l96
  · exact l97
  · exact l98
  · exact l99
  · exact l100
  · exact l101
  · exact l102
  · exact l103
  · exact l104
  · exact l105
  · exact l106
  · exact l107
  · exact l108
  · exact l109
  · exact l110
  · exact l111
  · exact l112
  · exact l113
  · exact l114
  · exact l115
  · exact l116
  · exact l117
  · exact l118
  · exact l119
  · exact l120
  · exact l121
  · exact l122
  · exact l123
  · exact l124
  · exact l125
  · exact l126
  · exact l127
end OpenMath.A299896.BarHistogram

namespace OpenMath.A299896.CoreScan

open BarData

def coeffPoint (c : Fin 128) (i j k : ℕ) : Vec :=
  shiftVector (ray (activeRay c 0)) i + shiftVector (ray (activeRay c 1)) j +
    shiftVector (ray (activeRay c 2)) k

def divide4 (p : Vec) : Vec := (p.1/4,p.2.1/4,p.2.2/4)

def divisible4 (p : Vec) : Bool :=
  p.1%4 == 0 && p.2.1%4 == 0 && p.2.2%4 == 0

def widthAt (bound : ℕ) (c : Fin 128) (j : Fin 3) (r : ℕ) : ℕ :=
  bound + 1 + variation (activeRay c j) - (if r=0 then 0 else 1)

def point (c : Fin 128) (r₀ r₁ r₂ m₀ m₁ m₂ : ℕ) : Vec :=
  divide4 (coeffPoint c r₀ r₁ r₂) + coeffPoint c m₀ m₁ m₂

def checkRowAt (bound : ℕ) (ok : Vec → Bool) (c : Fin 128) (r₀ r₁ r₂ m₀ : ℕ) : Bool :=
  (List.range (widthAt bound c 1 r₁)).all fun m₁ =>
  (List.range (widthAt bound c 2 r₂)).all fun m₂ =>
    let p := point c r₀ r₁ r₂ m₀ m₁ m₂
    FastChart.locate p != c || ok p

def checkConeAt (bound : ℕ) (ok : Vec → Bool) (c : Fin 128) : Bool :=
  (List.range 4).all fun r₀ => (List.range 4).all fun r₁ => (List.range 4).all fun r₂ =>
    !divisible4 (coeffPoint c r₀ r₁ r₂) ||
      (List.range (widthAt bound c 0 r₀)).all fun m₀ => checkRowAt bound ok c r₀ r₁ r₂ m₀

theorem checkConeAt_point {bound : ℕ} {ok : Vec → Bool} {c : Fin 128} (h : checkConeAt bound ok c = true)
    {r₀ r₁ r₂ m₀ m₁ m₂ : ℕ} (h₀ : r₀ < 4) (h₁ : r₁ < 4) (h₂ : r₂ < 4)
    (hd : divisible4 (coeffPoint c r₀ r₁ r₂) = true)
    (hm₀ : m₀ < widthAt bound c 0 r₀) (hm₁ : m₁ < widthAt bound c 1 r₁) (hm₂ : m₂ < widthAt bound c 2 r₂)
    (hc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c) :
    ok (point c r₀ r₁ r₂ m₀ m₁ m₂) = true := by
  simp only [checkConeAt, checkRowAt, List.all_eq_true, List.mem_range] at h
  specialize h r₀ h₀ r₁ h₁ r₂ h₂
  simp only [hd, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h
  simpa [hc] using h m₀ hm₀ m₁ hm₁ m₂ hm₂

abbrev width := widthAt 3
abbrev checkRow := checkRowAt 3
abbrev checkCone := checkConeAt 3

theorem checkCone_point {ok : Vec → Bool} {c : Fin 128} (h : checkCone ok c = true)
    {r₀ r₁ r₂ m₀ m₁ m₂ : ℕ} (h₀ : r₀ < 4) (h₁ : r₁ < 4) (h₂ : r₂ < 4)
    (hd : divisible4 (coeffPoint c r₀ r₁ r₂) = true)
    (hm₀ : m₀ < width c 0 r₀) (hm₁ : m₁ < width c 1 r₁) (hm₂ : m₂ < width c 2 r₂)
    (hc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c) :
    ok (point c r₀ r₁ r₂ m₀ m₁ m₂) = true :=
  checkConeAt_point h h₀ h₁ h₂ hd hm₀ hm₁ hm₂ hc

end OpenMath.A299896.CoreScan

namespace OpenMath.A299896.CoreScan

open BarData

set_option maxRecDepth 10000 in
private theorem split_ray (v : Vec) {z : ℤ} (hz : 0 ≤ z) :
    z • v = shiftVector v (z.toNat % 4) + (4 : ℤ) • shiftVector v (z.toNat / 4) := by
  rw [shiftVector_eq_smul, shiftVector_eq_smul, ← natCast_zsmul v (z.toNat % 4),
    ← natCast_zsmul v (z.toNat / 4), ← mul_zsmul, ← add_zsmul]
  congr 1
  omega

set_option maxRecDepth 10000 in
private theorem split_width {z : ℤ} {d B : ℕ} (ub : z ≤ 4 * ((B : ℤ) + d)) :
    z.toNat / 4 < B + 1 + d - (if z.toNat % 4 = 0 then 0 else 1) := by
  split_ifs <;> omega

set_option maxRecDepth 10000 in
private theorem divide_remainder {p a b : Vec} (h : (4:ℤ) • p = a + (4:ℤ) • b) :
    divisible4 a = true ∧ divide4 a + b = p := by
  rcases p with ⟨px,py,pz⟩
  rcases a with ⟨ax,ay,az⟩
  rcases b with ⟨bx,by_,bz⟩
  have hx := congrArg Prod.fst h
  have hy := congrArg (fun v : Vec => v.2.1) h
  have hz := congrArg (fun v : Vec => v.2.2) h
  simp at hx hy hz
  simp [divisible4, divide4, Prod.ext_iff]
  omega

set_option maxRecDepth 10000 in
theorem core_indicesAt (B : ℕ) {p : Vec} {c : Fin 128} (hc : hasPoint c p = true)
    (bound : ∀ j, dot (row4 c j) p ≤ 4 * ((B : ℤ) + variation (activeRay c j))) :
    ∃ r₀ r₁ r₂ m₀ m₁ m₂,
      r₀ < 4 ∧ r₁ < 4 ∧ r₂ < 4 ∧ divisible4 (coeffPoint c r₀ r₁ r₂) = true ∧
      m₀ < widthAt B c 0 r₀ ∧ m₁ < widthAt B c 1 r₁ ∧ m₂ < widthAt B c 2 r₂ ∧
      point c r₀ r₁ r₂ m₀ m₁ m₂ = p := by
  let u (j : Fin 3) := dot (row4 c j) p
  let r (j : Fin 3) := (u j).toNat % 4
  let m (j : Fin 3) := (u j).toNat / 4
  have hn (j : Fin 3) : 0 ≤ u j := (hasPoint_iff c p).mp hc j
  have hm (j : Fin 3) : m j < widthAt B c j (r j) := split_width (bound j)
  have recon : (4 : ℤ) • p = coeffPoint c (r 0) (r 1) (r 2) +
      (4 : ℤ) • coeffPoint c (m 0) (m 1) (m 2) := by
    rw [reconstruct c p]
    change u 0 • _ + u 1 • _ + u 2 • _ = _
    rw [split_ray _ (hn 0), split_ray _ (hn 1), split_ray _ (hn 2)]
    simp only [coeffPoint, smul_add, r, m]
    abel
  obtain ⟨div, eq⟩ := divide_remainder recon
  exact ⟨r 0,r 1,r 2,m 0,m 1,m 2, Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), div, hm 0, hm 1, hm 2, eq⟩

set_option maxRecDepth 10000 in
theorem core_indices {p : Vec} {c : Fin 128} (hc : hasPoint c p = true)
    (inside : (foldIn c p).2.2 = true) :
    ∃ r₀ r₁ r₂ m₀ m₁ m₂,
      r₀ < 4 ∧ r₁ < 4 ∧ r₂ < 4 ∧ divisible4 (coeffPoint c r₀ r₁ r₂) = true ∧
      m₀ < width c 0 r₀ ∧ m₁ < width c 1 r₁ ∧ m₂ < width c 2 r₂ ∧
      point c r₀ r₁ r₂ m₀ m₁ m₂ = p := by
  apply core_indicesAt 3 hc
  intro j
  simp only [foldIn, Bool.and_eq_true, decide_eq_true_eq] at inside
  fin_cases j
  · exact inside.1.1
  · exact inside.1.2
  · exact inside.2

set_option maxRecDepth 10000 in
theorem core_checked_of_cones {F : RationalFan (Fin 66) (Fin 128) Vec}
    (M : ChartModel F) (ok : Vec → Bool) (scan : ∀ c, checkCone ok c = true)
    (p : Vec) (inside : (fold p).2.2 = true) : ok p = true := by
  let c := FastChart.locate p
  have hc : hasPoint c p = true := FastChart.locates p
  rw [M.fold_eq_foldIn hc] at inside
  obtain ⟨r₀,r₁,r₂,m₀,m₁,m₂,hr₀,hr₁,hr₂,hd,hm₀,hm₁,hm₂,hp⟩ := core_indices hc inside
  have hloc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c := by rw [hp]
  have h := checkCone_point (scan c) hr₀ hr₁ hr₂ hd hm₀ hm₁ hm₂ hloc
  simpa only [hp] using h

set_option maxRecDepth 10000 in
theorem core_checked_of_conesAt {F : RationalFan (Fin 66) (Fin 128) Vec}
    (M : ChartModel F) (B : ℕ) (ok : Vec → Bool) (scan : ∀ c, checkConeAt B ok c = true)
    (p : Vec) (inside : F.coreAt B (fun i => variation i) p) : ok p = true := by
  let c := FastChart.locate p
  have hc : hasPoint c p = true := FastChart.locates p
  have bound (j : Fin 3) : dot (row4 c j) p ≤ 4 * ((B : ℤ) + variation (activeRay c j)) := by
    have hj := inside (activeRay c j)
    rw [M.on_row c p hc j, div_le_iff₀ (by norm_num : (0 : ℚ) < 4), mul_comm] at hj
    change (dot (row4 c j) p : ℚ) ≤ 4 * ((B : ℚ) + (variation (activeRay c j) : ℚ)) at hj
    exact_mod_cast hj
  obtain ⟨r₀,r₁,r₂,m₀,m₁,m₂,hr₀,hr₁,hr₂,hd,hm₀,hm₁,hm₂,hp⟩ := core_indicesAt B hc bound
  have hloc : FastChart.locate (point c r₀ r₁ r₂ m₀ m₁ m₂) = c := by rw [hp]
  have h := checkConeAt_point (scan c) hr₀ hr₁ hr₂ hd hm₀ hm₁ hm₂ hloc
  simpa only [hp] using h

end OpenMath.A299896.CoreScan

namespace OpenMath.A299896.BarData

abbrev Form := Fin 326

def formTable : Array (Fin 66 × Fin 128 × Nat) := #[
  (44,3,0xff07efc011a78401adf02063fb067c48), (44,4,0x9c8d03fe85857fe400fff9844c001f6),
  (44,0,0xf9fff038f8007f800f0026782001fc41), (44,60,0xf00890707ff041fd0003807dffc03c6),
  (55,0,0x3fe7f857fe500fff86cef803f7), (55,14,0xff0fe1c019e785198dc03e73fb467c40),
  (55,16,0xfffff03ff800278b8c003e79e145bc40), (55,3,0xe000fc707ff843ff00f1807dffc03ee),
  (55,53,0xff000fc007ff8419ccf01067dbf60040), (55,57,0x9dcf03ff8007ffe020cfe1844c00146),
  (41,0,0xff000fc007ff8419fdf00067dbbe6e09), (41,76,0x3fccf03ff87857fe400cfe39c6c00146),
  (41,75,0xfffff03ff8002f8b8c003e79e144bc40), (41,4,0xe000fc707ff843ff00f1807dffc03f6),
  (41,40,0xc00003f07f807fe400fff87ced003c6), (41,57,0xff2fe1c0180784018fc02071fb07fc40),
  (15,2,0xff000fc007ff8419fdf00067dbbe6e0c), (15,69,0xf1fff038f8007be00ff0e7f82003fc19),
  (15,26,0xfffff03ff800278b8c003e79e544bc40), (15,8,0xc0330fc00787b801bff301c6393fffb9),
  (15,1,0xff00e00019ef851f8c003e63fbc60c42), (15,51,0x40ff1fc03000f8003fffc1d82003fc39),
  (7,26,0xff1fc0f000f8e037ffc198242bffb9), (7,65,0xff0fe1c019e7851b8dc03e73fb463c40),
  (7,66,0xff000fc007ff841dfdf00067dbbe6e08), (7,97,0xfffff01b980027018d403e792106bc40),
  (7,1,0xfc0079798007ff30186183ffbbf), (7,98,0xf1fff03cf8007bc00ff0e7f82003fc19),
  (19,23,0xff0fe1c019ef85198dc03e73fbc63c40), (19,2,0xff1fc0f000f8e037ffc198202bffbd),
  (19,66,0xfffff03ff800278f8c003e79e144bc40), (19,62,0xc0330fc00797b801fff301c6393ffeb9),
  (19,1,0xfff03cf8007be00300e7f82401fc13), (32,7,0xff7038f8007be0033fc1f82001fdb9),
  (32,20,0xff00e1c017ff8419cc003867fbd60c40), (32,2,0x3fcef03ff80007fe00003e79e4c00446),
  (32,9,0xc0372fc01007a801bff00066312ffe39), (62,52,0xff0fe3c019e785198dd03e73fb463c40),
  (62,3,0xfff03ff8007be6020fff98244191ff), (62,61,0x3fe7f857fe700fff86cef803f6),
  (62,53,0x31fff03ff8007bc00320fe782001fc40), (62,106,0xe000d3f07fe043ec00c3e07dff803c6),
  (53,39,0x3fccf03ff87847fe400dfeb9c6c00146), (53,4,0xffffffc01807a801aff000793107fc19),
  (53,5,0xff000fc007ff8419fdf00067dbbe6e28), (53,40,0xfffff000f8007b018fc027782007fc00),
  (53,49,0xff0009c007ff841fc8021807dbfc03c6), (43,5,0xf1fff038f8007bc00ff0e7f82003fc39),
  (43,9,0xff00e03f0fff071fc8003e67dfd40246), (43,60,0xffffffc01807a801bff000793107fc09),
  (43,7,0x3fccf03ff87847fe400cfe39c6c001c6), (43,19,0xff00e9c011e784198dc02067fb2e2c40),
  (43,49,0x11fff03ff8007be2000fffb824409040), (3,41,0xf01e3fe6187ae6723fcb8c04b9c3bf),
  (3,6,0xff000fc007ff8419fdf00067dbbe6e48), (3,42,0xc0ff76c0f800fb002ff005f82003fc19),
  (3,44,0xfc007ff801ff0f31007dbfe03ae), (3,45,0xffffffc01807a801aff020793107fc09),
  (21,6,0xd0103fe0187be6720fff8804d803ff), (21,120,0xff230fc001878001bff00067392ffc39),
  (21,74,0xfc007ff843e700f0007dff803bf), (21,111,0xfff000f8007bc037f0c1f82003fc39),
  (10,6,0xf1fff038f8007bc00ff0e7f82003fc59), (10,67,0xfc007ffd87c73ffc1861ebb43bf),
  (10,74,0xffffffc01807ac01aff000793107fc09), (10,22,0xf01e3fe6187ae6723fc18c04f9c3bf),
  (10,30,0xc0000fc007a78001bff00047db3ffe39), (10,44,0xff103ff8007be0022fdf982401d1b9),
  (27,48,0xf1fff038f8007bc00ff5e7f82003fc19), (27,7,0xff000fc007ff8419fdf00067dbbe6e88),
  (27,8,0xff00e03f0fff071fc8003e67dfd40146), (27,49,0xf6230fc001878001bff20067392ffc39),
  (27,51,0xff4cf03fd86807ff80083e71c7c00042), (47,9,0xfff03ff8007be6020fff98244193f7),
  (47,34,0xff0fe1c019e785198dc03e77fb463c40), (47,21,0xffffffc01807a801aff000793127fc09),
  (47,20,0x3fccf03ff87847fe400cfe39c6d00146), (47,19,0xff7000f8007bc037f0c1f8200bfc39),
  (47,90,0xff00e03f1ff8071f88003e71dbc40040), (46,12,0xf11e3fe6187ae6723fc18c04b9d3bf),
  (46,10,0xff00e03f0fff071fc8003e67dfd40446), (46,13,0xfc007ffd87473ffc1861ebb63bf),
  (46,29,0x3fcef03ff87847fe400cfe39e6c00146), (46,11,0xe000fc007ff841ffc000007dbfe0b86),
  (50,10,0xfff03ff8007be6020fff98244195f7), (50,59,0xe000fc707ff843ff80f1807dffc03e6),
  (50,58,0xfc007ffd87477ffc1861ebb43bf), (50,38,0x3fccf03ff87847fe400cfe79c6c00146),
  (50,11,0xf11e24e00078e0733fc1880439fbbf), (50,126,0xff00803f07f8073fc0083e07dfd00146),
  (33,29,0xff103cf0007ae0723fc1982419d3bf), (33,37,0xff0009c007ff841fc8001867dbfc03c6),
  (33,10,0xfc0079798007ff30186183fffbd), (33,109,0x900f03fe87847fe400cfe10c6d003c6),
  (58,13,0xfff03ff8007be6020fff982441b1f7), (58,17,0xe000fc707ff843ff00f1807dffe03e6),
  (58,58,0xff00e03f0fff071fcc003e67dfd40046), (58,54,0xfc607fc507670ffc1860eb803bf),
  (58,11,0x3fcef03ff80007fe00003e79e4c00c42), (58,56,0xf01e3fe6187ae6733fc18c04b9c3bf),
  (54,12,0xff000fc007ff8419fdf00067dbbe7e08), (54,117,0xf8103fe8587bfe400fff9804d003f6),
  (54,112,0xff4ff03f9868071f88003e71fbc40440), (54,15,0xfc007ffd87473ffc1861ebbc3bf),
  (45,12,0x39fff03ff80067fe0000fe3864c09042), (45,14,0xfc007ff801ff1f30007dbfe43ae),
  (45,13,0xff00e00019ef851f8c003e63fbc62c40), (45,16,0x3fe6587afe720fc18c04f903bf),
  (63,52,0xe000fc707ff843ff09f1807dffc03e6), (63,14,0xfff03ff8007be6020fff982441d1f7),
  (63,54,0xff0ee01b1863871b8c403e71fb460c40), (63,53,0xd0103fe0187be6722fdf8804d803bf),
  (63,56,0xfffff03ff800278b8d003e79e144bc40), (42,15,0xff2fe1c019e785198dc03e73fb46bc40),
  (42,75,0x3fe7f85ffe500fff86cef803f6), (42,16,0xff000fc007ff8419fdf00067dbbf6e08),
  (42,77,0x3fdcf03ff87867fe400cfe39c6c00146), (42,57,0xfc007ff803e720f0007dff803bf),
  (49,17,0xb00fe46610f8e073ffc18c043bc3bf), (49,18,0xff4cf03fd86807ff88003e71c7c40042),
  (49,58,0xfff03cf8007be00700e7f82401fc11), (49,80,0x92707ff04fe500f1807dff803e6),
  (65,55,0xf01e7fe6187ae672bfc18c04b9c3bf), (65,17,0xfffff03ff800278b8c003e79e146bc40),
  (65,79,0xff00e03f0fff871fc8003e67dfd40046), (65,54,0x31fff03ff8007bc00340fe782001fc40),
  (65,103,0xe0009bf07fe043ec00c3e07dff803c6), (52,18,0xf1fff038f8007bc10ff0e7f82007fc19),
  (52,28,0x3fe7f857fe500fff86def803f6), (52,80,0xff1fc0f001f8e037ffc198202bffb9),
  (52,24,0x3fccf03ff87847fec00cfe39c7c00146), (52,81,0xf24661e78e4723fc18e04b943bf),
  (61,18,0xfc007ffd87473ffc1861ebf43bf), (61,127,0xbfccf03ff87847fe400cfe39c6c00146),
  (61,59,0xff1fc0f000f8e03fffc198202bffb9), (61,64,0xf00803f07f807ffc00c3e07dfd003c6),
  (61,126,0x40ff7038f8007be0033fc1f82001fc39), (56,21,0xff00e03f0fff071fc8003e67dff40046),
  (56,61,0xf1fff038f8007bc02ff0e7f82003fc19), (56,60,0xfff03ff8007be6120fff98244191f7),
  (56,106,0xfffff6c01801a1018df024792107fc00), (56,19,0x900d03fe87847fe400cfe10c6d803c6),
  (56,107,0xff0fe9c019e785198dc03e73fb463c40), (34,20,0xff1fc0f000f8e037ffc198203bffb9),
  (34,84,0xff4ef03f9878071f88003e71fbc40440), (34,89,0xff0fe1c01be785198dc03e73fb463c40),
  (34,62,0xfff03ff8007be6420fff98244191f7), (34,90,0xc0ff0fc01407b8013ff001ce202ffc39),
  (48,33,0xf00d03fcff807fe400c3e17ced00146), (48,104,0xc0ff7fc0f800fb002ff001f82003fc19),
  (48,21,0xf8103fe8007be6720fc198043983bf), (48,82,0xff4ff000980787098c003e71fb463c40),
  (20,22,0x31fff03ff8007bc20300fe782041fc40), (20,23,0xfc007ff8011fff300061bbffab9),
  (20,66,0xf11e24e00078e4733fc1880439f3bf), (20,67,0xff2fe1c0180784098dc02071fb07fc40),
  (2,43,0xf1fff039f8007bc00ff0eff82003fc19), (2,22,0xff000fc007ff8419fdf00067dbfe6e08),
  (2,65,0xfc007ffd87673ffc1861ebb43bf), (2,44,0xff07efc011a784018df03063fb067c40),
  (2,97,0xb00fe6661078e073ffc18c0439c3bf), (11,23,0xfff03ff8007be6020fff9824c191f7),
  (11,86,0xff272fc011e78001adf00067bb27fc08), (11,83,0xb10fc0261cf86073ffc18e003bf3bd),
  (11,68,0xfffff03ff800279b8c003e79e144bc40), (36,24,0xfffff000f8007b018fc026792107fc00),
  (36,25,0xe2767f878f6720fc18e0eb803bf), (36,28,0xb30fc02007f8003ff3018e302ffeb9),
  (36,31,0x9dcf03ff8007ffe000cfe18c4c00146), (40,24,0xfc007ffd87473ffc1861fbb43bf),
  (40,121,0xf3fff038f8007bc00ff0e7f82003fc19), (40,32,0x3fe7f857fe500fff87cef803f6),
  (40,63,0xc0ff3fc03001f801bff001f82007fc39), (40,122,0xdc8d03fe85857fe400fff9844c001c6),
  (39,25,0xfffff03ff800278b8c003e79e344bc40), (39,87,0xf01e3fe6987ae6723fc18c04b9c3bf),
  (39,27,0xffffffc01807a801aff000793907fc09), (39,85,0xd8103fe8787bfe400fff9804d003f6),
  (39,88,0xc0ff0fc01107b8013ff001ce202ffc39), (23,25,0xc0330fc007a7b801bff301c63b3ffeb9),
  (23,67,0xfff03ff8007bee020fff98244191f7), (23,31,0xffffffc01807a801aff00079b107fc09),
  (23,68,0xf01e3fe6587af6723fc18c04b9c3bf), (23,30,0xf9fff038f8007f800f0026786001fc40),
  (16,69,0x310fc00607f8603fffc186003ffbb9), (16,98,0xff0ee03f1863871b8c003e71fb460c40),
  (16,26,0xe000fc007ff841ffc000007dffe0386), (16,71,0xf1fff000f801fb810ff000782007fc09),
  (51,27,0x3fccf03ff87847fe400cfe39cec00146), (51,82,0xff1fc0f004f8e037ffc198202bffb9),
  (51,28,0xfffff03ff800278b8c003e79f144bc40), (51,33,0xf01e3fe6187ae6723fc18e04b9c3bf),
  (51,81,0xf1fff000f803fb010ff000782007fc09), (51,88,0x103fe7f853fe400fff8804d003f6),
  (31,29,0xff000fc007ff8419fdf00067fbbe6e08), (31,114,0xdc103fe8587bfe400fff9804d003f6),
  (31,113,0xb30fc02614f86073ffc18e003bf3bd), (31,92,0xff00e03f1fff071fc8003e67dfd40046),
  (24,31,0xfc007ffd87473ffc1869ebb43bf), (24,123,0xf9fff038f8007bc00ff0e7f82003fc19),
  (24,74,0xfff03ff8007fe6020fff98244191f7), (24,32,0xc0330fc00787b801bff301c7393ffeb9),
  (24,30,0x3fe6587afe720fc18c44f803bf), (24,122,0xf6ff3fc01001b801aff001782007fc19),
  (60,87,0x3fccf03ffaf847fe400cfe39c6c00146), (60,33,0xffffffc01807a801aff0007b3107fc09),
  (60,34,0xff1fc0f000f8e037ffc19c202bffb9), (60,88,0xfffff000190385018dc02671fb06bc40),
  (60,90,0xff103ce4007ae0723fc1980419d3bf), (14,35,0xc0b30fc00787b801bff301ce393ffeb9),
  (14,95,0xff00e03f8fff071fc8003e67dfd40046), (14,93,0xfc027ffd87473ffc1861ebb43bf),
  (14,108,0xff4ff1c019e785198dc03e73fb463c40), (14,94,0x92747fe04fe500f1807dff803e6),
  (29,35,0xfffff0001803a5018dc02679fb06bc40), (29,76,0xf0707fe507e700fc187dff803b6),
  (29,75,0xc0000fc007a78801bff000479b3ffe39), (29,93,0x3f00f03fe87807fec0003e31dfc00046),
  (26,35,0x3fe7f857fe500fff8ecef803f6), (26,116,0xff372fc011a78001adf00067bb27fc08),
  (26,119,0xffcef03f9868071f88003e71fbc40440), (26,77,0xfc007fff87473ffc1861ebb43bf),
  (5,36,0xff00e03f0fff071fc8003e77dfd40046), (5,118,0xf10fc02614f86073ffc18e003bf3bd),
  (5,115,0xff2f2fc011a78001adf00067bb27fc08), (5,108,0x103fe7f857fe500fff86cef803f6),
  (18,36,0xf81e3fe6187ae6723fc19c04b9c3bf), (18,109,0xff002fc007ff8419fdf00067dbbe6e08),
  (18,91,0x3feff857fe500fff86cef803f6), (18,92,0xc0370fc01787b801bff301c6393ffeb9),
  (18,110,0xf00c90707ff041fc0003807dffc03c6), (17,36,0xc0ff1fc01007b8013ff001de202ffc39),
  (17,72,0xe00093f07fe073ec00c3e07dff803c6), (17,95,0xf24e61c78e4723fc18e04b943bf),
  (17,91,0xff00e9c019e784198dc02067fb262c40), (38,125,0xae000fc707ff843ff00f1807dffc03e6),
  (38,37,0xfff03ff8007be6020fffb8244191f7), (38,38,0xff1fc0f000f8e037ffc1d8202bffb9),
  (38,124,0x19c8d03fe85857fe400fff9844c001c6), (38,126,0x40310fc00607f8003fffc186003ffbb9),
  (22,37,0xc0330fc00787b801bff301e6393ffeb9), (22,111,0x803fe7f857fe500fff86cef803f6),
  (22,109,0xff3fc0f000f8e037ffc198202bffb9), (22,120,0xf000fc707ff843ff00f1807dffc03e6),
  (22,110,0xf8503fe8007be6720fc198041983bf), (22,124,0xf6000fc007ff8011fdf200079bbe42a8),
  (25,39,0xe000fc707ff843ff00f5887dffc03e6), (25,76,0xffffffc01807b801aff000793107fc09),
  (25,47,0xff4cf03fd86807ff8000be71c7c00042), (25,40,0xf6230fc001878001bff00167392ffc39),
  (25,78,0xfffff03ff800678b8c003e79e144bc40), (28,39,0xf2ff3fc01001b801aff001f82007fc19),
  (28,50,0xbf00803f07f8073fc00c3e07dfd00146), (28,46,0xfffff03ff80067c20000fe7820409440),
  (28,48,0xe6000fc007ff8011fdf300079bbe42a8), (8,41,0xfffff2c01801a1018df026792107fc00),
  (8,96,0xfc707fc507670bfc1860eb803bf), (8,43,0xff000fc007ff8419ccd01867dbf60040),
  (8,100,0xff1678f0007ae033ffc1982001f1b9), (1,41,0xe000fd707ff843ff00f1a07dffc03e6),
  (1,72,0xffffffc01807a901aff000793107fc09), (1,73,0xff1fc0f000fae037ffc198202bffb9),
  (1,42,0xff07efc011a784018df02463fb067c40), (1,99,0xb00fec661078e073ffc18c0439c3bf),
  (9,45,0xe000fc707ff843ff00f3807dffc03e6), (9,91,0xff1fc0f800f8e037ffc198202bffb9),
  (9,111,0xff008fc007ff8419fdf00067dbbe6e08), (9,42,0xc3f07f850fe700fdf860ef803b6),
  (9,72,0xf01e3fe6187be6723fc18c04b9c3bf), (9,110,0xc0376fc01007a801bff00066312ffc39),
  (4,46,0xc0330fc00787b801bff741c6393ffeb9), (4,69,0xff00e03f0fff073fc8003e67dfd40046),
  (4,47,0xfffff000f8007b018fc0a6782007fc00), (4,51,0xff0009c007ff841fc8081807dbfc03c6),
  (4,70,0xfffff03ff80027cb8c003e79e144bc40), (13,70,0xe000fc707ff847ff00f1807dffc03e6),
  (13,93,0xffffffc03807a801aff000793107fc09), (13,71,0xff00e03f0fff079fc8003e67dfd40046),
  (13,47,0xfc007ff801071ffc1861bbe43bd), (13,78,0xc0330fc00787f801bff301c6393ffeb9),
  (13,94,0xff4ff000d80387098c003e71fb463c40), (57,52,0xff103ff8007be0023fcf982401d1b9),
  (57,102,0xff0081d307ff841fc8003e67dbd40040), (57,55,0xfffff019980027018dc03e792106bc40),
  (57,105,0xe3f07f850fe700fdb860ef803b6), (37,64,0x310fc00607f8013fffc186003ffbb9),
  (37,121,0xe00003f07f807fe400ffe87ced003c6), (37,125,0x31fff03ff8007be2000dffb824409040),
  (37,127,0xc0ff1fc03000f8003ff7c1d82003fc39), (37,63,0xf0707fe007ef00fc187dff803b6),
  (6,71,0xfc007ffd8f473ffc1861ebb43bf), (6,73,0xff0fe1c019e787198dc03e73fb463c40),
  (6,95,0xffffffc09807a801aff000793107fc09), (6,99,0xff00819b07ff841fc8003e67dbd40040),
  (6,94,0xb30fc06007f8003ff3018e202ffeb9), (6,101,0xe000fe707ff843ff00f1807dffc03e6),
  (59,79,0xf1fff038f800fbc00ff0e7f82003fc19), (59,82,0x3fe7fc57fe500fff86cef803f6),
  (59,80,0xfffff03ff801278b8c003e79e144bc40), (59,103,0xff16e8f0007ae033ffc1982001f1b9),
  (59,81,0x3f00f03fc87a07fec0003e31dfc00046), (59,104,0xf01f3fe6187ae6723fc18c04b9c3bf),
  (35,83,0x39fff03ff84867fe0000fe3864c00042), (35,87,0xff3f2fc011878001adf000633907fc08),
  (35,89,0xf30fc02600f86033ffc18c003bf3b9), (35,84,0xff103ce0107ae0723fc1980419d3bf),
  (35,85,0xfffff000182385018dc02671fb06bc40), (0,96,0xff0fe1d119e785198dc03e73fb463c40),
  (0,98,0xfc407ffd87473ffc1861ebb43bf), (0,99,0xc0ff76c8f800fb002ff001f82003fc19),
  (0,97,0xfc207ff801ff0f30007dbfe03ae), (0,101,0xff1fe0f000f8e037ffc198202bffb9),
  (64,102,0xf1fff278f8007bc00ff0e7f82003fc19), (64,104,0xff00e13f0fff071fc8003e67dfd40046),
  (64,106,0xd0143fe0187be6720fdf8804d803bf), (64,103,0xff0ee09b1863871b8c003e71fb460c40),
  (64,107,0x83fe7f857fe500fff86cef803f6), (30,112,0x210fc007ff8001fff300061b3ffab9),
  (30,115,0xf48d03fcff807fe400c3e11ced00146), (30,113,0xff06e1c017ff84198c003867fbc60c40),
  (30,116,0x900e2767f878f6720fc18e04b803bf), (12,121,0xe2330fc00787b801bff301c6393ffeb9),
  (12,120,0x1fff03ff8007be6020fff98244191f7), (12,122,0x4000f0707fe007e700fc187dff803b6),
  (12,123,0x800003fe7f857fe500fff86cef803f6), (12,124,0x10ff7038f8007be0033fc1f82001fc39)]
def incidenceTable : Array (Nat) := #[
  0x3f000000000000000000000000, 0x18000003000000060000000000, 0x3000000020000180000400000, 0x3e0000000040,
  0x60000cc00000000000, 0x481000000000000000001000000000, 0x28c00002800000000000000000, 0x6000000060000000004000002,
  0x110000000000000a0000000000, 0xc000080001000000240000000000, 0x4080000100040400040, 0x4800100000000000800000,
  0x3f000000000000000000000000000000, 0x600040c00000800000000000, 0xc01000e00000000000000800000000, 0x200008000004000106,
  0x24000000e00000000004000000, 0x1000880003000000001000000000, 0xc6000180000000000001000000000, 0x1800044000000000800006,
  0x1e0000000000c00000, 0x9008000000004000000200000000040, 0x1100e000000000000000002000000000, 0x60001800000000c2000000,
  0xc0000000000040000000001c0000000, 0x50000000c18000000000, 0x900000000020000000000800000000, 0xf000000000180,
  0x5408000000000, 0x200078000000000800000000, 0xff0000000000000000000000000000, 0x60000100000000000000020000000,
  0x4000000000100384, 0x2000100000000000006020000400, 0x61000004000000000100000, 0x2f800000000000000000000,
  0x19b000000, 0xa2000000000000018000000000000000, 0xf0000000000000000000006000000000, 0x1a00000000000000a000000,
  0x6000000000000008000000101000000, 0x18000200010000000011, 0x300000000028000200000000018000, 0x10020000000802a0,
  0x3000000000000039, 0x10000000001f000, 0x30000000000000000000020003c00, 0x40000000000000400380200,
  0x900000400000000000600200000, 0x180000c00000000060000, 0x40000000000000000c00004000000c00, 0x10600000000000218000000,
  0x300018000000011040000, 0x3018000000030, 0x210000000000000000000000009000, 0x220000000014009,
  0xc00000000003000000000280000, 0x240000000000090000000000000, 0x540000000022800, 0x180000780000000000000000000,
  0x78000000000000600000000, 0xc0000000000000010800000000040000, 0x600000000002030000000000008, 0x1f0000000004000,
  0xfc0000000000000000000000000, 0xc00000800000c0000000020000]
def selectionTable : Array (List Form) := #[
  [0, 1, 2, 3], [4, 5, 6, 7, 8, 9], [10, 11, 12, 13, 14, 15], [16, 17, 18, 19, 20, 21], [22, 23, 24, 25, 26, 27], [28, 29, 30, 31, 32], [16, 17, 18, 19, 20, 21], [28, 29, 30, 31, 32],
  [33, 34, 35, 36], [37, 38, 39, 40, 41], [4, 5, 6, 7, 8, 9], [0, 1, 2, 3], [42, 43, 44, 45, 46], [0, 1, 2, 3], [10, 11, 12, 13, 14, 15], [42, 43, 44, 45, 46],
  [47, 48, 49, 50, 51, 52], [0, 1, 2, 3], [53, 54, 55, 56, 57], [58, 59, 60, 61], [62, 63, 64, 65, 66, 67], [68, 69, 70, 71, 72], [33, 34, 35, 36], [47, 48, 49, 50, 51, 52],
  [68, 69, 70, 71, 72], [16, 17, 18, 19, 20, 21], [33, 34, 35, 36], [73, 74, 75, 76, 77, 78], [47, 48, 49, 50, 51, 52], [33, 34, 35, 36], [79, 80, 81, 82, 83], [84, 85, 86, 87, 88, 89],
  [90, 91, 92, 93], [79, 80, 81, 82, 83], [94, 95, 96, 97, 98, 99], [84, 85, 86, 87, 88, 89], [79, 80, 81, 82, 83], [100, 101, 102, 103], [104, 105, 106, 107], [79, 80, 81, 82, 83],
  [104, 105, 106, 107], [94, 95, 96, 97, 98, 99], [108, 109, 110, 111, 112], [104, 105, 106, 107], [4, 5, 6, 7, 8, 9], [113, 114, 115, 116, 117], [104, 105, 106, 107], [100, 101, 102, 103],
  [113, 114, 115, 116, 117], [4, 5, 6, 7, 8, 9], [104, 105, 106, 107], [118, 119, 120, 121], [94, 95, 96, 97, 98, 99], [122, 123, 124, 125, 126], [127, 128, 129, 130, 131], [132, 133, 134, 135, 136],
  [118, 119, 120, 121], [137, 138, 139, 140, 141, 142], [47, 48, 49, 50, 51, 52], [73, 74, 75, 76, 77, 78], [143, 144, 145, 146, 147], [73, 74, 75, 76, 77, 78], [33, 34, 35, 36], [148, 149, 150, 151],
  [137, 138, 139, 140, 141, 142], [73, 74, 75, 76, 77, 78], [152, 153, 154, 155], [156, 157, 158, 159, 160], [62, 63, 64, 65, 66, 67], [161, 162, 163, 164], [28, 29, 30, 31, 32], [152, 153, 154, 155],
  [165, 166, 167, 168], [169, 170, 171, 172, 173], [127, 128, 129, 130, 131], [165, 166, 167, 168], [174, 175, 176, 177, 178], [179, 180, 181, 182, 183], [184, 185, 186, 187], [22, 23, 24, 25, 26, 27],
  [16, 17, 18, 19, 20, 21], [188, 189, 190, 191, 192, 193], [174, 175, 176, 177, 178], [165, 166, 167, 168], [188, 189, 190, 191, 192, 193], [165, 166, 167, 168], [127, 128, 129, 130, 131], [194, 195, 196, 197],
  [79, 80, 81, 82, 83], [90, 91, 92, 93], [198, 199, 200, 201, 202, 203], [179, 180, 181, 182, 183], [62, 63, 64, 65, 66, 67], [198, 199, 200, 201, 202, 203], [165, 166, 167, 168], [179, 180, 181, 182, 183],
  [198, 199, 200, 201, 202, 203], [169, 170, 171, 172, 173], [165, 166, 167, 168], [204, 205, 206, 207, 208], [188, 189, 190, 191, 192, 193], [148, 149, 150, 151], [204, 205, 206, 207, 208], [148, 149, 150, 151],
  [73, 74, 75, 76, 77, 78], [209, 210, 211, 212, 213], [214, 215, 216, 217], [218, 219, 220, 221], [222, 223, 224, 225], [226, 227, 228, 229, 230], [231, 232, 233, 234], [235, 236, 237, 238, 239],
  [240, 241, 242, 243, 244, 245], [90, 91, 92, 93], [235, 236, 237, 238, 239], [90, 91, 92, 93], [84, 85, 86, 87, 88, 89], [42, 43, 44, 45, 46], [246, 247, 248, 249, 250], [251, 252, 253, 254],
  [42, 43, 44, 45, 46], [10, 11, 12, 13, 14, 15], [246, 247, 248, 249, 250], [53, 54, 55, 56, 57], [255, 256, 257, 258], [259, 260, 261, 262, 263], [53, 54, 55, 56, 57], [259, 260, 261, 262, 263],
  [264, 265, 266, 267, 268, 269], [53, 54, 55, 56, 57], [156, 157, 158, 159, 160], [255, 256, 257, 258], [53, 54, 55, 56, 57], [62, 63, 64, 65, 66, 67], [156, 157, 158, 159, 160], [53, 54, 55, 56, 57],
  [264, 265, 266, 267, 268, 269], [58, 59, 60, 61], [270, 271, 272, 273, 274], [251, 252, 253, 254], [246, 247, 248, 249, 250], [270, 271, 272, 273, 274], [246, 247, 248, 249, 250], [275, 276, 277, 278, 279, 280],
  [68, 69, 70, 71, 72], [42, 43, 44, 45, 46], [251, 252, 253, 254], [68, 69, 70, 71, 72], [47, 48, 49, 50, 51, 52], [42, 43, 44, 45, 46], [68, 69, 70, 71, 72], [251, 252, 253, 254],
  [270, 271, 272, 273, 274], [68, 69, 70, 71, 72], [270, 271, 272, 273, 274], [16, 17, 18, 19, 20, 21], [108, 109, 110, 111, 112], [37, 38, 39, 40, 41], [281, 282, 283, 284], [108, 109, 110, 111, 112],
  [4, 5, 6, 7, 8, 9], [37, 38, 39, 40, 41], [108, 109, 110, 111, 112], [122, 123, 124, 125, 126], [94, 95, 96, 97, 98, 99], [108, 109, 110, 111, 112], [281, 282, 283, 284], [122, 123, 124, 125, 126],
  [108, 109, 110, 111, 112], [94, 95, 96, 97, 98, 99], [104, 105, 106, 107], [113, 114, 115, 116, 117], [10, 11, 12, 13, 14, 15], [4, 5, 6, 7, 8, 9], [118, 119, 120, 121], [84, 85, 86, 87, 88, 89],
  [94, 95, 96, 97, 98, 99], [118, 119, 120, 121], [132, 133, 134, 135, 136], [84, 85, 86, 87, 88, 89], [137, 138, 139, 140, 141, 142], [0, 1, 2, 3], [47, 48, 49, 50, 51, 52], [137, 138, 139, 140, 141, 142],
  [37, 38, 39, 40, 41], [0, 1, 2, 3], [143, 144, 145, 146, 147], [33, 34, 35, 36], [28, 29, 30, 31, 32], [285, 286, 287, 288, 289], [127, 128, 129, 130, 131], [169, 170, 171, 172, 173],
  [285, 286, 287, 288, 289], [132, 133, 134, 135, 136], [127, 128, 129, 130, 131], [152, 153, 154, 155], [22, 23, 24, 25, 26, 27], [156, 157, 158, 159, 160], [152, 153, 154, 155], [28, 29, 30, 31, 32],
  [22, 23, 24, 25, 26, 27], [179, 180, 181, 182, 183], [152, 153, 154, 155], [62, 63, 64, 65, 66, 67], [179, 180, 181, 182, 183], [161, 162, 163, 164], [152, 153, 154, 155], [184, 185, 186, 187],
  [16, 17, 18, 19, 20, 21], [270, 271, 272, 273, 274], [184, 185, 186, 187], [270, 271, 272, 273, 274], [275, 276, 277, 278, 279, 280], [184, 185, 186, 187], [275, 276, 277, 278, 279, 280], [290, 291, 292, 293, 294, 295],
  [231, 232, 233, 234], [264, 265, 266, 267, 268, 269], [259, 260, 261, 262, 263], [231, 232, 233, 234], [259, 260, 261, 262, 263], [290, 291, 292, 293, 294, 295], [198, 199, 200, 201, 202, 203], [62, 63, 64, 65, 66, 67],
  [58, 59, 60, 61], [214, 215, 216, 217], [10, 11, 12, 13, 14, 15], [113, 114, 115, 116, 117], [214, 215, 216, 217], [246, 247, 248, 249, 250], [10, 11, 12, 13, 14, 15], [214, 215, 216, 217],
  [113, 114, 115, 116, 117], [218, 219, 220, 221], [214, 215, 216, 217], [275, 276, 277, 278, 279, 280], [246, 247, 248, 249, 250], [296, 297, 298, 299, 300, 301], [118, 119, 120, 121], [122, 123, 124, 125, 126],
  [296, 297, 298, 299, 300, 301], [127, 128, 129, 130, 131], [118, 119, 120, 121], [296, 297, 298, 299, 300, 301], [188, 189, 190, 191, 192, 193], [127, 128, 129, 130, 131], [296, 297, 298, 299, 300, 301], [148, 149, 150, 151],
  [188, 189, 190, 191, 192, 193], [302, 303, 304, 305, 306], [28, 29, 30, 31, 32], [161, 162, 163, 164], [302, 303, 304, 305, 306], [143, 144, 145, 146, 147], [28, 29, 30, 31, 32], [302, 303, 304, 305, 306],
  [179, 180, 181, 182, 183], [174, 175, 176, 177, 178], [302, 303, 304, 305, 306], [161, 162, 163, 164], [179, 180, 181, 182, 183], [204, 205, 206, 207, 208], [302, 303, 304, 305, 306], [174, 175, 176, 177, 178],
  [204, 205, 206, 207, 208], [174, 175, 176, 177, 178], [188, 189, 190, 191, 192, 193], [204, 205, 206, 207, 208], [143, 144, 145, 146, 147], [302, 303, 304, 305, 306], [204, 205, 206, 207, 208], [73, 74, 75, 76, 77, 78],
  [143, 144, 145, 146, 147], [226, 227, 228, 229, 230], [264, 265, 266, 267, 268, 269], [231, 232, 233, 234], [226, 227, 228, 229, 230], [194, 195, 196, 197], [90, 91, 92, 93], [209, 210, 211, 212, 213],
  [275, 276, 277, 278, 279, 280], [214, 215, 216, 217], [209, 210, 211, 212, 213], [290, 291, 292, 293, 294, 295], [275, 276, 277, 278, 279, 280], [209, 210, 211, 212, 213], [231, 232, 233, 234], [290, 291, 292, 293, 294, 295],
  [307, 308, 309, 310, 311], [255, 256, 257, 258], [156, 157, 158, 159, 160], [307, 308, 309, 310, 311], [156, 157, 158, 159, 160], [22, 23, 24, 25, 26, 27], [307, 308, 309, 310, 311], [22, 23, 24, 25, 26, 27],
  [184, 185, 186, 187], [307, 308, 309, 310, 311], [290, 291, 292, 293, 294, 295], [259, 260, 261, 262, 263], [307, 308, 309, 310, 311], [259, 260, 261, 262, 263], [255, 256, 257, 258], [307, 308, 309, 310, 311],
  [184, 185, 186, 187], [290, 291, 292, 293, 294, 295], [312, 313, 314, 315, 316], [122, 123, 124, 125, 126], [281, 282, 283, 284], [312, 313, 314, 315, 316], [296, 297, 298, 299, 300, 301], [122, 123, 124, 125, 126],
  [312, 313, 314, 315, 316], [148, 149, 150, 151], [296, 297, 298, 299, 300, 301], [312, 313, 314, 315, 316], [281, 282, 283, 284], [37, 38, 39, 40, 41], [312, 313, 314, 315, 316], [37, 38, 39, 40, 41],
  [137, 138, 139, 140, 141, 142], [312, 313, 314, 315, 316], [137, 138, 139, 140, 141, 142], [148, 149, 150, 151], [222, 223, 224, 225], [231, 232, 233, 234], [209, 210, 211, 212, 213], [240, 241, 242, 243, 244, 245],
  [226, 227, 228, 229, 230], [90, 91, 92, 93], [240, 241, 242, 243, 244, 245], [264, 265, 266, 267, 268, 269], [226, 227, 228, 229, 230], [240, 241, 242, 243, 244, 245], [58, 59, 60, 61], [264, 265, 266, 267, 268, 269],
  [317, 318, 319, 320], [100, 101, 102, 103], [79, 80, 81, 82, 83], [317, 318, 319, 320], [79, 80, 81, 82, 83], [194, 195, 196, 197], [317, 318, 319, 320], [194, 195, 196, 197],
  [226, 227, 228, 229, 230], [317, 318, 319, 320], [226, 227, 228, 229, 230], [222, 223, 224, 225], [317, 318, 319, 320], [218, 219, 220, 221], [113, 114, 115, 116, 117], [317, 318, 319, 320],
  [113, 114, 115, 116, 117], [100, 101, 102, 103], [317, 318, 319, 320], [222, 223, 224, 225], [209, 210, 211, 212, 213], [317, 318, 319, 320], [209, 210, 211, 212, 213], [218, 219, 220, 221],
  [321, 322, 323, 324, 325], [58, 59, 60, 61], [240, 241, 242, 243, 244, 245], [321, 322, 323, 324, 325], [285, 286, 287, 288, 289], [169, 170, 171, 172, 173], [321, 322, 323, 324, 325], [169, 170, 171, 172, 173],
  [198, 199, 200, 201, 202, 203], [321, 322, 323, 324, 325], [198, 199, 200, 201, 202, 203], [58, 59, 60, 61], [235, 236, 237, 238, 239], [321, 322, 323, 324, 325], [240, 241, 242, 243, 244, 245], [235, 236, 237, 238, 239],
  [285, 286, 287, 288, 289], [321, 322, 323, 324, 325], [235, 236, 237, 238, 239], [84, 85, 86, 87, 88, 89], [132, 133, 134, 135, 136], [235, 236, 237, 238, 239], [132, 133, 134, 135, 136], [285, 286, 287, 288, 289]]

def formRay (g : Form) : Fin 66 := (formTable[g.val]!).1
def owner (g : Form) : Fin 128 := (formTable[g.val]!).2.1
def cover (g : Form) : Nat := (formTable[g.val]!).2.2
def incident (i : Fin 66) : Nat := incidenceTable[i.val]!
def candidates (c : Fin 128) (j : Fin 3) : List Form := selectionTable[3*c.val+j.val]!
def coverUnion : List Form → Nat
  | [] => 0
  | g :: gs => cover g ||| coverUnion gs

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarData

def low4 (t i : Fin 66) : ℤ := if t = i then 4 else 0

set_option maxRecDepth 65536 in
theorem incident_checked : ∀ (c : Fin 128) (t : Fin 3),
    (incident (activeRay c t)).testBit c.val = true := by decide +kernel

set_option maxRecDepth 65536 in
theorem cover_checked : ∀ (c : Fin 128) (j : Fin 3),
    coverUnion (candidates c j) = 2^128-1 := by decide +kernel

def majorizes (c : Fin 128) (j : Fin 3) (g : Form) : Prop :=
  formRay g = activeRay c j ∧ ∀ t : Fin 3,
    low4 (activeRay c t) (formRay g) ≤ dot (extRow4 (owner g) (formRay g)) (ray (activeRay c t))

instance : Decidable (majorizes c j g) := by unfold majorizes; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem sources_checked : ∀ (c : Fin 128) (j : Fin 3),
    (candidates c j).all (fun g => decide (majorizes c j g)) = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem targets_checked : ∀ (g : Form) (b : Fin 66),
    (cover g &&& incident b) = 0 ∨
    dot (extRow4 (owner g) (formRay g)) (ray b) ≤ low4 b (formRay g) := by decide +kernel

private theorem choose_cover (forms : List Form) (d : Fin 128)
    (h : (coverUnion forms).testBit d.val = true) :
    ∃ g ∈ forms, (cover g).testBit d.val = true := by
  induction forms with
  | nil => simp [coverUnion] at h
  | cons g gs ih =>
    simp only [coverUnion, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hg | hgs
    · exact ⟨g, List.mem_cons_self, hg⟩
    · obtain ⟨f,hmem,hf⟩ := ih hgs
      exact ⟨f, List.mem_cons_of_mem _ hmem, hf⟩

theorem integral_sandwich (c : Fin 128) (j : Fin 3) (d : Fin 128) :
    ∃ k : Fin 128, (∀ t, low4 (activeRay c t) (activeRay c j) ≤
       dot (extRow4 k (activeRay c j)) (ray (activeRay c t))) ∧
       ∀ t, dot (extRow4 k (activeRay c j)) (ray (activeRay d t)) ≤ low4 (activeRay d t) (activeRay c j) := by
  have hb : (coverUnion (candidates c j)).testBit d.val = true := by
    rw [cover_checked, Nat.testBit_two_pow_sub_one]; simp
  obtain ⟨g, hmem, hd⟩ := choose_cover _ _ hb
  have h := of_decide_eq_true ((List.all_eq_true.mp (sources_checked c j)) g hmem)
  obtain ⟨hid,hup⟩ := h
  refine ⟨owner g, ?_, ?_⟩
  · simpa only [hid] using hup
  · intro t
    rcases targets_checked g (activeRay d t) with hz | good
    · have hz' := congrArg (fun n : ℕ => n.testBit d.val) hz
      simp [Nat.testBit_and, hd, incident_checked] at hz'
    · simpa only [hid] using good

theorem sandwiches : rows.Sandwiches := by
  apply rows.sandwiches_of_active
  intro c i hi d
  obtain ⟨j,rfl⟩ := mem_raySet.mp hi
  obtain ⟨k, hlo, hhi⟩ := integral_sandwich c j d
  refine ⟨k, ?_, ?_⟩
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hlo t
    change (if activeRay c t = activeRay c j then (1 : ℚ) else 0) ≤
      (dot (extRow4 k (activeRay c j)) (ray (activeRay c t)) : ℚ) / 4
    apply (le_div_iff₀ (by norm_num : (0 : ℚ) < 4)).mpr
    unfold low4 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h
  · intro b hb
    obtain ⟨t,rfl⟩ := mem_raySet.mp hb
    have h := hhi t
    change (dot (extRow4 k (activeRay c j)) (ray (activeRay d t)) : ℚ) / 4 ≤
      (if activeRay d t = activeRay c j then (1 : ℚ) else 0)
    apply (div_le_iff₀ (by norm_num : (0 : ℚ) < 4)).mpr
    unfold low4 at h
    split_ifs at h ⊢ <;> norm_num <;> exact_mod_cast h

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarData

def fan : RationalFan (Fin 66) (Fin 128) Vec := rows.toFan expands sandwiches

theorem model : ChartModel fan where
  ray_eq _ := rfl
  inj := activeRay_injective
  chosen p := (hasPoint_iff _ _).mpr (chart_covers p)
  on_row c p hp j := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow4 c (activeRay c j)) p : ℚ) / 4 = _
    rw [ext_on]
  off_row c p hp i hi := by
    rw [fan.coord_eq_row (c := c) (rows_nonneg hp)]
    change (dot (extRow4 c i) p : ℚ) / 4 = 0
    simp [ext_off c i hi, dot]

theorem fold_eq_of_hasPoint {c : Fin 128} {p : Vec} (hc : hasPoint c p = true) :
    fold p = foldIn c p := model.fold_eq_foldIn hc

end OpenMath.A299896.BarData

namespace OpenMath.A299896.BarTable
open BarData

abbrev Neighbor := Fin 48 × Vec

def moves : Array (Neighbor × Neighbor × Neighbor × Neighbor) :=
  #[
    ((1, 0, 0, 0), (2, 0, 0, 0), (3, 0, 0, 0), (4, 0, 0, 0)),
    ((0, 0, 0, 0), (2, 0, 0, 0), (5, 0, 0, 0), (6, 0, 0, 0)),
    ((0, 0, 0, 0), (1, 0, 0, 0), (7, 0, 0, 0), (8, 0, 0, 0)),
    ((0, 0, 0, 0), (9, 0, 0, 0), (10, 0, 0, 0), (11, 0, 0, 0)),
    ((0, 0, 0, 0), (6, 0, 0, 0), (8, 0, 0, 0), (12, 0, 0, 0)),
    ((1, 0, 0, 0), (13, 0, 0, 0), (14, 0, 0, 0), (15, 0, 0, 0)),
    ((1, 0, 0, 0), (4, 0, 0, 0), (8, 0, 0, 0), (16, 0, 0, 0)),
    ((2, 0, 0, 0), (17, 0, 0, 0), (18, 0, 0, 0), (19, 0, 0, 0)),
    ((2, 0, 0, 0), (4, 0, 0, 0), (6, 0, 0, 0), (20, 0, 0, 0)),
    ((3, 0, 0, 0), (10, 0, 0, 0), (21, 0, 0, 0), (22, 0, 0, 0)),
    ((3, 0, 0, 0), (9, 0, 0, 0), (23, 0, 0, 0), (24, 0, 0, 0)),
    ((3, 0, 0, 0), (22, 0, 0, 0), (24, 0, 0, 0), (25, 0, 0, 0)),
    ((4, 0, 0, 0), (26, 0, 0, 0), (27, 0, 0, 0), (28, 0, 0, 0)),
    ((5, 0, 0, 0), (29, 0, 0, 0), (30, 0, 0, 0), (31, 0, 0, 0)),
    ((5, 0, 0, 0), (15, 0, 0, 0), (29, 0, 0, 0), (32, 0, 0, 0)),
    ((5, 0, 0, 0), (14, 0, 0, 0), (30, 0, 0, 0), (33, 0, 0, 0)),
    ((6, 0, 0, 0), (34, 0, 0, 0), (35, 0, 0, 0), (36, 0, 0, 0)),
    ((7, 0, 0, 0), (18, 0, 0, 0), (37, 0, 0, 0), (38, 0, 0, 0)),
    ((7, 0, 0, 0), (17, 0, 0, 0), (39, 0, 0, 0), (40, 0, 0, 0)),
    ((7, 0, 0, 0), (38, 0, 0, 0), (40, 0, 0, 0), (41, 0, 0, 0)),
    ((8, 0, 0, 0), (42, 0, 0, 0), (43, 0, 0, 0), (44, 0, 0, 0)),
    ((9, 0, 0, 0), (32, 0, 0, 0), (43, 1, 0, 0), (44, 1, 0, 0)),
    ((9, 0, 0, 0), (11, 0, 0, 0), (24, 0, 0, 0), (38, 0, 1, 0)),
    ((10, 0, 0, 0), (34, 0, 0, 1), (35, 0, 0, 1), (39, 0, 0, 0)),
    ((10, 0, 0, 0), (11, 0, 0, 0), (22, 0, 0, 0), (30, -1, 1, 1)),
    ((11, 0, 0, 0), (31, -1, 1, 1), (41, 0, 1, 0), (45, 0, 0, 0)),
    ((12, 0, 0, 0), (27, 0, 0, 0), (33, -1, 1, 0), (35, 0, 0, 0)),
    ((12, 0, 0, 0), (26, 0, 0, 0), (37, -1, 1, 0), (43, 0, 0, 0)),
    ((12, 0, 0, 0), (33, -1, 1, 0), (37, -1, 1, 0), (45, 0, 0, 0)),
    ((13, 0, 0, 0), (14, 0, 0, 0), (30, 0, 0, 0), (40, 1, 0, -1)),
    ((13, 0, 0, 0), (15, 0, 0, 0), (24, 1, -1, -1), (29, 0, 0, 0)),
    ((13, 0, 0, 0), (25, 1, -1, -1), (41, 1, 0, -1), (46, 0, 0, 0)),
    ((14, 0, 0, 0), (21, 0, 0, 0), (42, 1, 0, 0), (44, 1, 0, 0)),
    ((15, 0, 0, 0), (26, 1, -1, 0), (28, 1, -1, 0), (37, 0, 0, 0)),
    ((16, 0, 0, 0), (23, 0, 0, -1), (39, 0, 0, -1), (46, 0, 0, 0)),
    ((16, 0, 0, 0), (23, 0, 0, -1), (26, 0, 0, 0), (36, 0, 0, 0)),
    ((16, 0, 0, 0), (35, 0, 0, 0), (39, 0, 0, -1), (42, 0, 0, 0)),
    ((17, 0, 0, 0), (27, 1, -1, 0), (28, 1, -1, 0), (33, 0, 0, 0)),
    ((17, 0, 0, 0), (19, 0, 0, 0), (22, 0, -1, 0), (40, 0, 0, 0)),
    ((18, 0, 0, 0), (23, 0, 0, 0), (34, 0, 0, 1), (36, 0, 0, 1)),
    ((18, 0, 0, 0), (19, 0, 0, 0), (29, -1, 0, 1), (38, 0, 0, 0)),
    ((19, 0, 0, 0), (25, 0, -1, 0), (31, -1, 0, 1), (47, 0, 0, 0)),
    ((20, 0, 0, 0), (32, -1, 0, 0), (36, 0, 0, 0), (43, 0, 0, 0)),
    ((20, 0, 0, 0), (21, -1, 0, 0), (27, 0, 0, 0), (42, 0, 0, 0)),
    ((20, 0, 0, 0), (21, -1, 0, 0), (32, -1, 0, 0), (47, 0, 0, 0)),
    ((25, 0, 0, 0), (28, 0, 0, 0), (46, -1, 1, 1), (47, 0, 1, 0)),
    ((31, 0, 0, 0), (34, 0, 0, 0), (45, 1, -1, -1), (47, 1, 0, -1)),
    ((41, 0, 0, 0), (44, 0, 0, 0), (45, 0, -1, 0), (46, -1, 0, 1))]

def localOK (p : Vec) (s : Fin 48) : Bool :=
  let v := distance p s
  if p = 0 ∧ s = 4 then v == 0 else
  let (a,b,c,d) := moves[s.val]!
  let cost := fun e : Neighbor => distance (p+e.2) e.1
  v == 1 + min (min (cost a) (cost b)) (min (cost c) (cost d))

def cellOK (p : Vec) : Bool := (List.finRange 48).all (localOK p)

end OpenMath.A299896.BarTable

open OMA.S_oeis_a299896

namespace OpenMath.A299896.BarTable

open BarData

set_option maxRecDepth 10000 in
def directions (s : Fin 48) : List Neighbor :=
  let (a,b,c,d) := moves[s.val]!
  [a,b,c,d]

set_option maxRecDepth 10000 in
private abbrev Triple := ℕ × ℕ × Vec

set_option maxRecDepth 10000 in
private def reverse (e : Triple) : Triple := (e.2.1, e.1, -e.2.2)

set_option maxRecDepth 10000 in
private theorem reverse_twice (e : Triple) : reverse (reverse e) = e := by simp [reverse]

set_option maxRecDepth 10000 in
private theorem mem_reversed (l : List Triple) (e : Triple) :
    e ∈ l.map reverse ↔ reverse e ∈ l := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩; simpa [reverse_twice] using ha
  · intro h; exact ⟨reverse e,h,reverse_twice e⟩

set_option maxRecDepth 10000 in
private def packed : List Triple := (List.finRange 48).flatMap fun s =>
  (directions s).map fun e => (s.val+1, e.1.val+1, e.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked_directions : packed.toFinset =
    (edgeOrbits ++ edgeOrbits.map reverse).toFinset := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
private theorem checked_nonloops : ∀ s : Fin 48, ∀ e ∈ directions s, e.1 ≠ s := by decide +kernel

set_option maxRecDepth 10000 in
private theorem mem_packed (s t : Fin 48) (v : Vec) :
    (s.val+1,t.val+1,v) ∈ packed ↔ (t,v) ∈ directions s := by
  simp only [packed, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq, Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨s',⟨t',v'⟩,hm,h₁,h₂,rfl⟩
    have hs : s' = s := Fin.ext h₁
    have ht : t' = t := Fin.ext h₂
    simpa [hs,ht] using hm
  · intro h
    exact ⟨s,(t,v),h,rfl,rfl,rfl⟩

set_option maxRecDepth 10000 in
theorem adj_iff_direction (x y : Vertex) : bar.Adj x y ↔ (y.1, y.2 - x.2) ∈ directions x.1 := by
  rw [← mem_packed]
  rw [← List.mem_toFinset, checked_directions]
  simp only [List.mem_toFinset, List.mem_append, mem_reversed, reverse, neg_sub]
  change (x ≠ y ∧ _) ↔ _
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rintro rfl
    have hd : (x.1.val+1,x.1.val+1,x.2-x.2) ∈ packed.toFinset := by
      rw [checked_directions]
      simpa only [List.mem_toFinset, List.mem_append, mem_reversed, reverse, neg_sub] using h
    exact checked_nonloops x.1 _ ((mem_packed _ _ _).mp (List.mem_toFinset.mp hd)) rfl

set_option maxRecDepth 10000 in
def target (p : Vec) (e : Neighbor) : Vertex := (e.1, p + e.2)

set_option maxRecDepth 10000 in
theorem adj_iff_target (x y : Vertex) :
    bar.Adj x y ↔ y ∈ (directions x.1).map (target x.2) := by
  rw [adj_iff_direction, List.mem_map]
  constructor
  · intro h
    refine ⟨(y.1,y.2-x.2),h,?_⟩
    apply Prod.ext
    · rfl
    · change x.2 + (y.2 - x.2) = y.2
      abel
  · rintro ⟨⟨t,v⟩,h,rfl⟩
    simpa [target] using h

set_option maxRecDepth 10000 in
def edgeShifts : List Vec :=
  [(-1,0,0),(-1,0,1),(-1,1,0),(-1,1,1),(0,-1,0),(0,0,-1),(0,0,0),
   (0,0,1),(0,1,0),(1,-1,-1),(1,-1,0),(1,0,-1),(1,0,0)]

set_option maxRecDepth 10000 in
private theorem shifts_checked : ∀ s : Fin 48, ∀ e ∈ directions s, e.2 ∈ edgeShifts := by
  decide +kernel

set_option maxHeartbeats 0 in

set_option maxRecDepth 10000 in
theorem gradient_table : ∀ (c : Fin 128) (j : Fin 3), ∀ e ∈ edgeShifts,
    dot (row4 c j) e ≤ 4 * (variation (activeRay c j) : ℤ) := by decide +kernel

set_option maxRecDepth 10000 in
theorem edge_displacement {x y : Vertex} (h : bar.Adj x y) : x.2 - y.2 ∈ edgeShifts :=
  shifts_checked y.1 _ ((adj_iff_direction y x).mp h.symm)

end OpenMath.A299896.BarTable

namespace OpenMath.A299896

variable {V : Type*} {G : SimpleGraph V} {root : V} {D : V → ℕ}

private theorem le_walk_length_add (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    {x y : V} (p : G.Walk x y) : D x ≤ p.length + D y := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have h' := edge h
    simp only [SimpleGraph.Walk.length_cons]
    omega

theorem exists_walk_to_root_of_descent (zero : D root = 0)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    ∃ p : G.Walk x root, p.length = D x := by
  suffices descend : ∀ n x, D x = n → ∃ p : G.Walk x root, p.length = n by
    exact descend (D x) x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    by_cases h : x = root
    · subst x
      exact ⟨.nil, rfl⟩
    · obtain ⟨y, _, hy⟩ := predecessor x h
      omega
  | succ n ih =>
    intro x hx
    have h : x ≠ root := fun he => by subst x; omega
    obtain ⟨y, hxy, hy⟩ := predecessor x h
    obtain ⟨p, hp⟩ := ih y (by omega)
    exact ⟨.cons hxy p, by simp [hp]⟩

theorem edist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.edist root x = D x := by
  obtain ⟨p, hp⟩ := exists_walk_to_root_of_descent zero predecessor x
  have reachable : G.Reachable x root := ⟨p⟩
  obtain ⟨q, hq⟩ := reachable.exists_walk_length_eq_dist
  have upper := SimpleGraph.dist_le p
  have lower := le_walk_length_add edge q
  have exactDistance : G.dist x root = D x := by omega
  rw [SimpleGraph.edist_comm, ← reachable.coe_dist_eq_edist, exactDistance]

theorem dist_eq_of_bellman (zero : D root = 0)
    (edge : ∀ {u v}, G.Adj u v → D u ≤ D v + 1)
    (predecessor : ∀ x, x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1) (x : V) :
    G.dist root x = D x := by
  simp [SimpleGraph.dist, edist_eq_of_bellman zero edge predecessor x]

def BellmanAt (G : SimpleGraph V) (root : V) (D : V → ℕ) (x : V) : Prop :=
  (∀ y, G.Adj x y → D x ≤ D y + 1) ∧
    (x ≠ root → ∃ y, G.Adj x y ∧ D x = D y + 1)

theorem edist_eq_of_bellman_core (core : V → Prop) (rank : V → ℕ)
    (zero : D root = 0) (checked : ∀ x, core x → BellmanAt G root D x)
    (reduce : ∀ x, ¬ core x → ∃ (shift : V ≃ V) (k : ℕ),
      rank (shift x) < rank x ∧ shift x ≠ root ∧
      D x = D (shift x) + k ∧
      (∀ y, G.Adj x y ↔ G.Adj (shift x) (shift y)) ∧
      (∀ y, G.Adj x y → D y = D (shift y) + k)) (x : V) :
    G.edist root x = D x := by
  have every : ∀ v, BellmanAt G root D v := by
    intro v
    induction v using (measure rank).wf.induction with
    | h v ih =>
      by_cases hcore : core v
      · exact checked v hcore
      obtain ⟨shift, k, hlt, hnr, hv, hadj, hcost⟩ := reduce v hcore
      obtain ⟨hedge, hdown⟩ := ih (shift v) hlt
      constructor
      · intro w hw
        have h1 := hedge (shift w) ((hadj w).mp hw)
        have h2 := hcost w hw
        omega
      · intro _
        obtain ⟨w, hw, heq⟩ := hdown hnr
        have he : G.Adj v (shift.symm w) := (hadj _).mpr (by simpa using hw)
        refine ⟨shift.symm w, he, ?_⟩
        have hc := hcost _ he
        rw [shift.apply_symm_apply] at hc
        omega
  exact edist_eq_of_bellman zero (fun {u v} h => (every u).1 v h)
    (fun v => (every v).2) x

end OpenMath.A299896

open OMA.S_oeis_a299896

namespace OpenMath.A299896.BarTable

open BarData

set_option maxRecDepth 10000 in
def vertexValue (x : Vertex) : ℕ := distance x.2 x.1

set_option maxRecDepth 10000 in
private theorem zero_of_local {x : Vertex} (he : x = origin)
    (h : localOK x.2 x.1 = true) : vertexValue x = 0 := by
  subst x
  simpa [localOK, vertexValue, origin] using h

set_option maxRecDepth 10000 in
theorem bellmanAt_of_localOK (x : Vertex) (h : localOK x.2 x.1 = true) :
    BellmanAt bar origin vertexValue x := by
  by_cases hr : x = origin
  · have hz := zero_of_local hr h
    exact ⟨fun _ _ => hz.le.trans (Nat.zero_le _), fun hn => (hn hr).elim⟩
  have hnr : ¬ (x.2 = 0 ∧ x.1 = 4) := by
    rintro ⟨h₁,h₂⟩; exact hr (Prod.ext h₂ h₁)
  generalize ht : moves[x.1.val]! = quad
  obtain ⟨a,b,c,d⟩ := quad
  have hd : directions x.1 = [a,b,c,d] := by simp [directions, ht]
  let f (e : Neighbor) := vertexValue (target x.2 e)
  have hh : vertexValue x = 1 + min (min (f a) (f b)) (min (f c) (f d)) := by
    simpa only [localOK, if_neg hnr, ht, beq_iff_eq, vertexValue, f, target] using h
  have he (e : Neighbor) (hm : e ∈ [a,b,c,d]) : bar.Adj x (target x.2 e) := by
    apply (adj_iff_target _ _).mpr
    exact List.mem_map.mpr ⟨e, hd ▸ hm, rfl⟩
  constructor
  · intro y hy
    obtain ⟨e,hm,rfl⟩ := List.mem_map.mp ((adj_iff_target _ _).mp hy)
    rw [hd] at hm
    change vertexValue x ≤ f e + 1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  · intro _
    have hx : vertexValue x = f a + 1 ∨ vertexValue x = f b + 1 ∨
        vertexValue x = f c + 1 ∨ vertexValue x = f d + 1 := by omega
    rcases hx with ha | hb | hc | hd'
    · exact ⟨_, he a (by simp), ha⟩
    · exact ⟨_, he b (by simp), hb⟩
    · exact ⟨_, he c (by simp), hc⟩
    · exact ⟨_, he d (by simp), hd'⟩

set_option maxRecDepth 10000 in
theorem edist_eq_distance_of_coreAt
    (F : RationalFan (Fin 66) (Fin 128) Vec) (M : ChartModel F) (L : ℕ) (hL : 2 ≤ L)
    (variation_bound : ∀ x y : Vertex, bar.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ variation i)
    (checked : ∀ p, F.coreAt L (fun i => variation i) p → cellOK p = true) (x : Vertex) :
    bar.edist origin x = distance x.2 x.1 := by
  have local_of_checked (y : Vertex) (hy : F.coreAt L (fun i => variation i) y.2) :
      localOK y.2 y.1 = true := by
    have hh := checked y.2 hy
    have all := List.all_eq_true.mp hh
    exact all _ (List.mem_finRange y.1)
  have root_core : F.coreAt L (fun i => variation i) origin.2 := by
    intro i
    change F.coord 0 i ≤ (L : ℚ) + (variation i : ℕ)
    rw [F.coord_zero]
    positivity
  change bar.edist origin x = vertexValue x
  refine edist_eq_of_bellman_core (fun y : Vertex => F.coreAt L (fun i => variation i) y.2)
    (fun y => F.rank y.2) (zero_of_local rfl (local_of_checked _ root_core))
    (fun y hy => bellmanAt_of_localOK y (local_of_checked y hy)) ?_ x
  intro y hy
  have reduce := F.reduce_outside_coreAt bar (4 : Fin 48) 2 L hL (by omega) (fun i => (variation i : ℚ))
    (fun i => Nat.cast_nonneg _) length (fun t q => anchorDist q t)
    (fun a b v => RationalFan.periodic_fromRel
      (fun (s t : Fin 48) w => (s.val+1,t.val+1,w) ∈ edgeOrbits) a b v) variation_bound y hy
  have origin_pair : origin = ((4 : Fin 48), (0 : Vec)) := by decide +kernel
  simpa only [vertexValue, M.value_eq_distance, origin_pair] using reduce

set_option maxRecDepth 10000 in
theorem edist_eq_distance_of_core
    (F : RationalFan (Fin 66) (Fin 128) Vec) (M : ChartModel F)
    (variation_bound : ∀ x y : Vertex, bar.Adj x y → ∀ i,
      F.coord x.2 i - F.coord y.2 i ≤ variation i)
    (checked : ∀ p, (fold p).2.2 = true → cellOK p = true) (x : Vertex) :
    bar.edist origin x = distance x.2 x.1 := by
  apply edist_eq_distance_of_coreAt F M 3 (by decide) variation_bound _ x
  intro p hp
  apply checked p
  apply (M.core_iff_fold p).mp
  simpa only [RationalFan.coreAt, RationalFan.core, Nat.cast_ofNat,
    show (2 : ℚ) + 1 = 3 by norm_num] using hp

set_option maxRecDepth 10000 in
theorem edge_coordinate_drop (x y : Vertex) (h : bar.Adj x y) (i : Fin 66) :
    fan.coord x.2 i - fan.coord y.2 i ≤ variation i := by
  apply rows.edge_drop_le expands sandwiches
  intro c
  change (dot (extRow4 c i) (x.2-y.2) : ℚ)/4 ≤ (variation i : ℚ)
  by_cases hi : ∃ j, activeRay c j = i
  · obtain ⟨j,rfl⟩ := hi
    rw [ext_on, div_le_iff₀ (by norm_num : (0 : ℚ) < 4), mul_comm]
    exact_mod_cast gradient_table c j _ (edge_displacement h)
  · push Not at hi
    simp [ext_off c i hi, dot]

set_option maxRecDepth 10000 in
theorem edist_eq_distance
    (checked : ∀ p, (fold p).2.2 = true → cellOK p = true) (x : Vertex) :
    bar.edist origin x = distance x.2 x.1 :=
  edist_eq_distance_of_core fan model edge_coordinate_drop checked x

end OpenMath.A299896.BarTable

namespace OpenMath.A299896.Quick

open BarData FastBarTable

def locate (p : Vec) : Fin 128 :=
  (if 0 ≤ dot (-1, 0, 0) p then (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 1) p then 70 else (if 0 ≤ dot (-1, -1, 3) p then (if 0 ≤ dot (-1, 1, -3) p then 47 else 78) else 46)) else (if 0 ≤ dot (-1, 1, 0) p then (if 0 ≤ dot (-1, -1, -2) p then (if 0 ≤ dot (-1, 1, -2) p then 71 else 94) else 95) else 93)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then 35 else 119) else (if 0 ≤ dot (-2, 1, -1) p then 108 else 118)) else (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, 1, -1) p then 36 else 115) else (if 0 ≤ dot (-2, -3, -1) p then 114 else 92)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -4, 0) p then (if 0 ≤ dot (-1, -2, -2) p then 101 else (if 0 ≤ dot (-1, 2, -2) p then 99 else 73)) else 100) else (if 0 ≤ dot (-1, 2, -2) p then (if 0 ≤ dot (-3, -2, -2) p then (if 0 ≤ dot (-3, 0, -4) p then 41 else 42) else 45) else 72)) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-2, 0, -1) p then (if 0 ≤ dot (0, -2, 1) p then (if 0 ≤ dot (-2, -2, -1) p then 91 else 110) else 111) else 109) else (if 0 ≤ dot (-3, -1, -1) p then 120 else (if 0 ≤ dot (-1, -3, 1) p then 37 else (if 0 ≤ dot (-3, -3, 1) p then 124 else 125)))))) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 1, 1) p then 69 else (if 0 ≤ dot (-1, -3, 1) p then (if 0 ≤ dot (-1, 3, -1) p then 51 else 50) else 8)) else (if 0 ≤ dot (-1, 0, 1) p then (if 0 ≤ dot (-1, -2, -1) p then (if 0 ≤ dot (-1, -2, 1) p then 26 else 1) else 66) else 2)) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -3, -1) p then 62 else 84) else (if 0 ≤ dot (-2, -1, 1) p then 23 else 83)) else (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 68 else 86) else (if 0 ≤ dot (-2, -1, -3) p then 85 else 25)))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -2, -2) p then 98 else (if 0 ≤ dot (-1, -2, 2) p then (if 0 ≤ dot (-1, 0, -4) p then 97 else 96) else 65)) else (if 0 ≤ dot (-1, -2, 2) p then (if 0 ≤ dot (-3, -4, 0) p then 43 else (if 0 ≤ dot (-3, -2, -2) p then 44 else 6)) else 22)) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-2, -1, 0) p then (if 0 ≤ dot (0, -1, 2) p then 74 else (if 0 ≤ dot (-2, -1, -2) p then 67 else 30)) else 31) else (if 0 ≤ dot (-3, -1, -1) p then 123 else (if 0 ≤ dot (-1, 1, -3) p then 32 else (if 0 ≤ dot (-3, 1, -3) p then 122 else 121))))))) else (if 0 ≤ dot (0, -1, 1) p then (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-3, -1, -1) p then (if 0 ≤ dot (-1, 1, -3) p then (if 0 ≤ dot (-3, 1, -3) p then 39 else 40) else 76) else 4) else (if 0 ≤ dot (-2, -1, 0) p then 75 else (if 0 ≤ dot (0, -1, 2) p then (if 0 ≤ dot (-2, -1, -2) p then 57 else 16) else 0))) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, -2, 2) p then 14 else (if 0 ≤ dot (-3, -4, 0) p then (if 0 ≤ dot (-3, -2, -2) p then 3 else 53) else 52)) else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, -2, 2) p then 56 else (if 0 ≤ dot (-1, 0, -4) p then 55 else 54)) else 17))) else (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, -1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then 77 else 116) else (if 0 ≤ dot (-2, -1, 1) p then 117 else 15)) else (if 0 ≤ dot (0, -1, -1) p then (if 0 ≤ dot (-2, -1, 1) p then 112 else 12) else (if 0 ≤ dot (-2, -3, -1) p then 113 else 29))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, 1) p then 10 else (if 0 ≤ dot (-1, -2, -1) p then 13 else (if 0 ≤ dot (-1, -2, 1) p then 11 else 58))) else (if 0 ≤ dot (-1, 1, 1) p then (if 0 ≤ dot (-1, -3, 1) p then 38 else (if 0 ≤ dot (-1, 3, -1) p then 127 else 126)) else 59)))) else (if 0 ≤ dot (0, -1, 0) p then (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, 0) p then (if 0 ≤ dot (-3, -1, -1) p then (if 0 ≤ dot (-1, -3, 1) p then (if 0 ≤ dot (-3, -3, 1) p then 48 else 49) else 7) else 5) else (if 0 ≤ dot (-2, 0, -1) p then 9 else (if 0 ≤ dot (0, -2, 1) p then 60 else (if 0 ≤ dot (-2, -2, -1) p then 19 else 21)))) else (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-1, 2, -2) p then 107 else (if 0 ≤ dot (-3, -2, -2) p then 61 else (if 0 ≤ dot (-3, 0, -4) p then 106 else 105))) else (if 0 ≤ dot (-1, -4, 0) p then 102 else (if 0 ≤ dot (-1, -2, -2) p then (if 0 ≤ dot (-1, 2, -2) p then 104 else 103) else 79)))) else (if 0 ≤ dot (-1, 0, -1) p then (if 0 ≤ dot (-1, -1, -1) p then (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (0, -3, -1) p then (if 0 ≤ dot (-2, -3, -1) p then 20 else 90) else 89) else 34) else (if 0 ≤ dot (-2, 1, -1) p then (if 0 ≤ dot (-2, -1, -3) p then (if 0 ≤ dot (-4, -1, -3) p then 87 else 88) else 27) else 33)) else (if 0 ≤ dot (0, 0, -1) p then (if 0 ≤ dot (-1, 1, 0) p then 28 else (if 0 ≤ dot (-1, -1, -2) p then 82 else (if 0 ≤ dot (-1, 1, -2) p then 81 else 80))) else (if 0 ≤ dot (-1, 1, -1) p then (if 0 ≤ dot (-1, 1, -3) p then 24 else 63) else (if 0 ≤ dot (-1, 1, 1) p then 64 else 18)))))))

structure Axis where
  normal : Vec
  ray : Vec
  len : ℕ
  bound : ℕ
  deriving DecidableEq, Inhabited

abbrev Model := Axis × Axis × Axis

private def model0 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 4, -8), (1, -1, -1), 8, 6⟩, ⟨(4, 0, 4), (2, -2, -1), 14, 5⟩, ⟨(-4, -4, 0), (1, -2, -1), 14, 5⟩)
  | 1 => (⟨(-2, -4, -2), (-1, 0, -1), 14, 5⟩, ⟨(-2, 0, 2), (-2, 1, 0), 14, 5⟩, ⟨(2, 4, -2), (-1, 1, -1), 14, 4⟩)
  | 2 => (⟨(-4, -4, 0), (-1, 0, -1), 14, 5⟩, ⟨(0, 4, 0), (-1, 1, -1), 14, 4⟩, ⟨(4, 0, -4), (0, 0, -1), 8, 6⟩)
  | 3 => (⟨(4, 4, 0), (4, -3, -3), 26, 4⟩, ⟨(0, -4, 4), (2, -2, -1), 14, 5⟩, ⟨(-12, -8, -8), (1, -1, -1), 8, 6⟩)
  | 4 => (⟨(-4, 0, -4), (2, -3, -3), 26, 4⟩, ⟨(12, 4, 4), (1, -1, -1), 8, 6⟩, ⟨(0, -4, 4), (1, -2, -1), 14, 5⟩)
  | 5 => (⟨(-4, -4, 0), (2, -3, -3), 26, 4⟩, ⟨(0, 4, -4), (1, -1, -2), 14, 5⟩, ⟨(12, 4, 4), (1, -1, -1), 8, 6⟩)
  | 6 => (⟨(-4, -4, 0), (-4, 3, 3), 26, 4⟩, ⟨(12, 8, 8), (-1, 1, 1), 8, 6⟩, ⟨(0, 4, -4), (-2, 2, 1), 14, 5⟩)
  | _ => (⟨(-4, -4, 0), (0, -1, -3), 26, 4⟩, ⟨(4, 12, -4), (0, 0, -1), 8, 6⟩, ⟨(4, 0, 0), (1, -1, -2), 14, 5⟩)

private def model1 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, -4, 0), (0, -1, -3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 0, -1), 14, 5⟩, ⟨(4, 12, -4), (0, 0, -1), 8, 6⟩)
  | 1 => (⟨(4, 4, 0), (1, 0, -2), 14, 5⟩, ⟨(0, -4, 0), (1, -1, -2), 14, 5⟩, ⟨(-8, 0, -4), (0, 0, -1), 8, 6⟩)
  | 2 => (⟨(0, -4, 0), (1, -1, 1), 14, 4⟩, ⟨(4, 4, 0), (1, 0, 1), 14, 5⟩, ⟨(-4, 0, 4), (0, 0, 1), 8, 6⟩)
  | 3 => (⟨(-2, -4, 2), (1, -1, 1), 14, 4⟩, ⟨(2, 0, -2), (2, -1, 0), 14, 5⟩, ⟨(2, 4, 2), (1, 0, 1), 14, 5⟩)
  | 4 => (⟨(4, 4, 4), (1, -1, 1), 14, 4⟩, ⟨(-4, -4, 0), (2, -3, 1), 26, 4⟩, ⟨(8, 4, -4), (1, -1, 0), 8, 6⟩)
  | 5 => (⟨(0, 0, 4), (1, -1, 1), 14, 4⟩, ⟨(-4, -8, -4), (1, -1, 0), 8, 6⟩, ⟨(4, 4, 0), (2, -1, 0), 14, 5⟩)
  | 6 => (⟨(4, 4, 0), (4, -3, -1), 26, 4⟩, ⟨(-4, -8, 8), (1, -1, 0), 8, 6⟩, ⟨(-4, -4, -4), (2, -2, -1), 14, 5⟩)
  | _ => (⟨(-4, -4, -4), (1, -2, 0), 14, 4⟩, ⟨(8, 4, -4), (1, -1, 0), 8, 6⟩, ⟨(0, 0, 4), (2, -3, 1), 26, 4⟩)

private def model2 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, -4, 0), (1, -2, 0), 14, 4⟩, ⟨(0, 0, -4), (2, -2, -1), 14, 5⟩, ⟨(8, 4, 8), (1, -1, 0), 8, 6⟩)
  | 1 => (⟨(4, 8, 8), (1, 0, 0), 8, 6⟩, ⟨(0, -4, 4), (2, -1, 0), 14, 5⟩, ⟨(0, 0, -4), (4, -1, -1), 26, 4⟩)
  | 2 => (⟨(0, 4, -4), (1, 1, 0), 14, 4⟩, ⟨(0, 0, 4), (2, 1, 1), 26, 4⟩, ⟨(4, -4, -4), (1, 0, 0), 8, 6⟩)
  | 3 => (⟨(4, 0, 2), (2, -1, -2), 14, 5⟩, ⟨(-4, -4, -2), (1, -1, -2), 14, 5⟩, ⟨(0, 4, -2), (1, 0, -2), 14, 5⟩)
  | 4 => (⟨(0, 4, 0), (0, 1, -3), 26, 4⟩, ⟨(4, 0, 0), (1, 0, -2), 14, 5⟩, ⟨(-8, -12, -4), (0, 0, -1), 8, 6⟩)
  | 5 => (⟨(8, 8, 4), (1, 0, -1), 8, 6⟩, ⟨(0, -4, 0), (2, -1, -2), 14, 5⟩, ⟨(-4, 0, -4), (1, 0, -2), 14, 5⟩)
  | 6 => (⟨(4, 8, -8), (-1, 1, 0), 8, 6⟩, ⟨(-4, -4, 0), (-4, 3, 1), 26, 4⟩, ⟨(4, 4, 4), (-2, 2, 1), 14, 5⟩)
  | _ => (⟨(4, 4, 0), (-2, 3, -1), 26, 4⟩, ⟨(-4, -4, -4), (-1, 1, -1), 14, 4⟩, ⟨(-8, -4, 4), (-1, 1, 0), 8, 6⟩)

private def model3 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, 4, -12), (0, 1, 0), 8, 6⟩, ⟨(0, 0, 4), (0, 3, 1), 26, 4⟩, ⟨(4, 0, 0), (1, 1, 0), 14, 4⟩)
  | 1 => (⟨(8, 4, 12), (0, 1, 0), 8, 6⟩, ⟨(0, 0, -4), (0, 3, -1), 26, 4⟩, ⟨(-4, 0, 0), (-1, 2, 0), 14, 4⟩)
  | 2 => (⟨(-4, -8, 4), (-1, 0, 0), 8, 6⟩, ⟨(0, 4, 0), (-2, 1, 0), 14, 5⟩, ⟨(0, 0, -4), (-1, 0, -1), 14, 5⟩)
  | 3 => (⟨(4, 0, 0), (1, 1, -1), 14, 5⟩, ⟨(-4, 0, -4), (0, 3, -1), 26, 4⟩, ⟨(8, 4, 12), (0, 1, 0), 8, 6⟩)
  | 4 => (⟨(0, 0, -4), (1, 1, -1), 14, 5⟩, ⟨(-4, 4, 0), (0, 1, 0), 8, 6⟩, ⟨(4, 0, 4), (1, 1, 0), 14, 4⟩)
  | 5 => (⟨(-4, -4, 0), (0, -1, 3), 26, 4⟩, ⟨(4, 0, 0), (1, -1, 1), 14, 4⟩, ⟨(8, 12, 4), (0, 0, 1), 8, 6⟩)
  | 6 => (⟨(4, 2, 4), (-1, 2, 1), 14, 5⟩, ⟨(0, 2, -4), (-1, 2, 0), 14, 4⟩, ⟨(-4, -2, 0), (-2, 2, 1), 14, 5⟩)
  | _ => (⟨(0, 0, 4), (-1, 2, 1), 14, 5⟩, ⟨(8, 4, 0), (0, 1, 0), 8, 6⟩, ⟨(-4, 0, -4), (-1, 2, 0), 14, 4⟩)

private def model4 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, 0, 0), (-1, 2, 1), 14, 5⟩, ⟨(4, 0, 4), (0, 3, 1), 26, 4⟩, ⟨(-4, 4, -12), (0, 1, 0), 8, 6⟩)
  | 1 => (⟨(-4, 0, -4), (2, 1, -3), 26, 4⟩, ⟨(4, 4, 4), (1, 1, -1), 14, 5⟩, ⟨(8, -4, 4), (1, 0, -1), 8, 6⟩)
  | 2 => (⟨(0, 4, 0), (2, 1, -3), 26, 4⟩, ⟨(8, -4, 4), (1, 0, -1), 8, 6⟩, ⟨(-4, -4, -4), (1, 0, -2), 14, 5⟩)
  | 3 => (⟨(-4, 0, 0), (-1, -1, 1), 14, 4⟩, ⟨(-8, -4, -12), (0, -1, 0), 8, 6⟩, ⟨(4, 0, 4), (0, -3, 1), 26, 4⟩)
  | 4 => (⟨(0, -4, 0), (-2, -1, 3), 26, 4⟩, ⟨(4, 4, 4), (-1, 0, 2), 14, 4⟩, ⟨(-8, 4, -4), (-1, 0, 1), 8, 6⟩)
  | 5 => (⟨(4, 4, 0), (0, 1, 3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 1, 2), 14, 5⟩, ⟨(-4, -12, 4), (0, 0, 1), 8, 6⟩)
  | 6 => (⟨(0, 4, 0), (0, 1, 3), 26, 4⟩, ⟨(-4, -12, 4), (0, 0, 1), 8, 6⟩, ⟨(4, 0, 0), (1, 0, 1), 14, 5⟩)
  | _ => (⟨(2, 0, 0), (2, -3, -3), 26, 4⟩, ⟨(0, -2, 2), (0, -3, -1), 26, 4⟩, ⟨(-6, 2, -6), (0, -1, -1), 12, 5⟩)

private def model5 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-1, 1, -3), (2, -3, -3), 26, 4⟩, ⟨(6, -2, 6), (1, -2, -1), 14, 5⟩, ⟨(-3, -1, -1), (0, -3, -1), 26, 4⟩)
  | 1 => (⟨(2, 2, 2), (-4, 3, 3), 26, 4⟩, ⟨(-6, 0, -8), (-2, 1, 1), 12, 5⟩, ⟨(0, -2, 2), (-4, 1, 3), 26, 4⟩)
  | 2 => (⟨(-1, 2, -2), (-4, 3, 3), 26, 4⟩, ⟨(-3, -2, -2), (-4, 1, 3), 26, 4⟩, ⟨(6, 0, 8), (-2, 1, 2), 14, 5⟩)
  | 3 => (⟨(2, 2, 2), (-4, 3, 3), 26, 4⟩, ⟨(0, 2, -2), (-4, 3, 1), 26, 4⟩, ⟨(-6, -8, 0), (-2, 1, 1), 12, 5⟩)
  | 4 => (⟨(-1, -2, 2), (-4, 3, 3), 26, 4⟩, ⟨(6, 8, 0), (-2, 2, 1), 14, 5⟩, ⟨(-3, -2, -2), (-4, 3, 1), 26, 4⟩)
  | 5 => (⟨(-4, 0, -4), (-4, 3, 3), 26, 4⟩, ⟨(0, -4, 4), (-2, 1, 2), 14, 5⟩, ⟨(12, 8, 8), (-1, 1, 1), 8, 6⟩)
  | 6 => (⟨(-2, 0, 0), (-2, -1, -1), 26, 4⟩, ⟨(2, 2, -6), (0, -1, -1), 12, 5⟩, ⟨(0, -2, 2), (0, -3, -1), 26, 4⟩)
  | _ => (⟨(-1, 1, -3), (-2, -1, -1), 26, 4⟩, ⟨(1, -1, -1), (0, -3, -1), 26, 4⟩, ⟨(-2, -2, 6), (-1, -1, 0), 14, 5⟩)

private def model6 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 2, -2), (0, -1, -3), 26, 4⟩, ⟨(2, 0, 0), (2, -3, -3), 26, 4⟩, ⟨(-6, -6, 2), (0, -1, -1), 12, 5⟩)
  | 1 => (⟨(-3, -1, -1), (0, -1, -3), 26, 4⟩, ⟨(6, 6, -2), (1, -1, -2), 14, 5⟩, ⟨(-1, -3, 1), (2, -3, -3), 26, 4⟩)
  | 2 => (⟨(0, 2, -2), (0, -1, -3), 26, 4⟩, ⟨(2, -6, 2), (0, -1, -1), 12, 5⟩, ⟨(-2, 0, 0), (-2, -1, -1), 26, 4⟩)
  | 3 => (⟨(1, -1, -1), (0, -1, -3), 26, 4⟩, ⟨(-1, -3, 1), (-2, -1, -1), 26, 4⟩, ⟨(-2, 6, -2), (-1, 0, -1), 14, 5⟩)
  | 4 => (⟨(0, -2, 2), (4, -3, -1), 26, 4⟩, ⟨(-2, -2, -2), (4, -3, -3), 26, 4⟩, ⟨(6, 8, 0), (2, -1, -1), 12, 5⟩)
  | 5 => (⟨(3, 2, 2), (4, -3, -1), 26, 4⟩, ⟨(-6, -8, 0), (2, -2, -1), 14, 5⟩, ⟨(1, 2, -2), (4, -3, -3), 26, 4⟩)
  | 6 => (⟨(-1, -2, -2), (4, -3, -1), 26, 4⟩, ⟨(1, 2, -2), (4, -1, -1), 26, 4⟩, ⟨(2, 0, 8), (2, -1, 0), 14, 5⟩)
  | _ => (⟨(0, -2, 2), (4, -3, -1), 26, 4⟩, ⟨(-2, 0, -8), (2, -1, -1), 12, 5⟩, ⟨(2, 2, 2), (4, -1, -1), 26, 4⟩)

private def model7 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 0, -4), (4, -3, -1), 26, 4⟩, ⟨(4, 4, 4), (2, -1, 0), 14, 5⟩, ⟨(-4, -8, 8), (1, -1, 0), 8, 6⟩)
  | 1 => (⟨(0, -2, 4), (1, -2, 0), 14, 4⟩, ⟨(-4, -2, -4), (1, -2, -1), 14, 5⟩, ⟨(4, 2, 0), (2, -2, -1), 14, 5⟩)
  | 2 => (⟨(4, 8, -4), (1, 0, 0), 8, 6⟩, ⟨(0, 0, 4), (1, 0, 1), 14, 5⟩, ⟨(0, -4, 0), (2, -1, 0), 14, 5⟩)
  | 3 => (⟨(4, -4, -4), (1, 0, 0), 8, 6⟩, ⟨(0, 4, 0), (2, 1, 1), 26, 4⟩, ⟨(0, -4, 4), (1, 0, 1), 14, 5⟩)
  | 4 => (⟨(4, 4, 0), (2, -1, -2), 14, 5⟩, ⟨(0, -8, 4), (1, -1, -1), 8, 6⟩, ⟨(-4, 0, -4), (1, -1, -2), 14, 5⟩)
  | 5 => (⟨(0, 4, -4), (2, -1, -2), 14, 5⟩, ⟨(4, 0, 4), (4, -3, -3), 26, 4⟩, ⟨(-12, -8, -8), (1, -1, -1), 8, 6⟩)
  | 6 => (⟨(4, 4, 0), (0, 1, -3), 26, 4⟩, ⟨(-8, -12, -4), (0, 0, -1), 8, 6⟩, ⟨(-4, 0, 0), (-1, 1, -1), 14, 4⟩)
  | _ => (⟨(2, -2, 6), (0, 1, 1), 12, 5⟩, ⟨(4, 0, 0), (1, 1, 0), 14, 4⟩, ⟨(-2, 2, -2), (0, 3, 1), 26, 4⟩)

private def model8 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-2, 2, 2), (0, 1, 1), 12, 5⟩, ⟨(2, -2, 2), (2, 1, 1), 26, 4⟩, ⟨(0, 4, -4), (1, 1, 0), 14, 4⟩)
  | 1 => (⟨(4, 8, -8), (-1, 1, 0), 8, 6⟩, ⟨(-4, -4, -4), (-2, 1, 0), 14, 5⟩, ⟨(0, 0, 4), (-4, 3, 1), 26, 4⟩)
  | 2 => (⟨(4, 8, 4), (-1, 1, 0), 8, 6⟩, ⟨(0, 0, -4), (-1, 1, -1), 14, 4⟩, ⟨(-4, -4, 0), (-2, 1, 0), 14, 5⟩)
  | 3 => (⟨(4, 4, 0), (-1, 2, 0), 14, 4⟩, ⟨(-8, -4, -8), (-1, 1, 0), 8, 6⟩, ⟨(0, 0, 4), (-2, 2, 1), 14, 5⟩)
  | 4 => (⟨(4, 4, 4), (-1, 2, 0), 14, 4⟩, ⟨(0, 0, -4), (-2, 3, -1), 26, 4⟩, ⟨(-8, -4, 4), (-1, 1, 0), 8, 6⟩)
  | 5 => (⟨(-4, 4, 4), (-1, 0, 0), 8, 6⟩, ⟨(0, 4, -4), (-1, 0, -1), 14, 5⟩, ⟨(0, -4, 0), (-2, -1, -1), 26, 4⟩)
  | 6 => (⟨(-4, 4, 4), (-1, 0, 0), 8, 6⟩, ⟨(0, 0, -4), (-2, -1, -1), 26, 4⟩, ⟨(0, -4, 4), (-1, -1, 0), 14, 5⟩)
  | _ => (⟨(-4, 4, -8), (-1, 0, 0), 8, 6⟩, ⟨(0, -4, 0), (-1, -1, 0), 14, 5⟩, ⟨(0, 0, 4), (-2, 0, 1), 14, 5⟩)

private def model9 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(4, -8, 8), (-1, 0, 1), 8, 6⟩, ⟨(4, 4, 4), (-2, 1, 2), 14, 5⟩, ⟨(-4, 0, -4), (-4, 1, 3), 26, 4⟩)
  | 1 => (⟨(4, -8, 8), (-1, 0, 1), 8, 6⟩, ⟨(0, 4, 0), (-4, 1, 3), 26, 4⟩, ⟨(-4, -4, -4), (-2, 0, 1), 14, 5⟩)
  | 2 => (⟨(4, 4, 0), (-1, 2, 1), 14, 5⟩, ⟨(-4, 0, -4), (-2, 2, 1), 14, 5⟩, ⟨(0, -4, 8), (-1, 1, 1), 8, 6⟩)
  | 3 => (⟨(-8, -4, 0), (0, -1, 0), 8, 6⟩, ⟨(0, 0, -4), (1, -2, -1), 14, 5⟩, ⟨(4, 0, 4), (1, -2, 0), 14, 4⟩)
  | 4 => (⟨(4, -4, 12), (0, -1, 0), 8, 6⟩, ⟨(-4, 0, -4), (0, -3, -1), 26, 4⟩, ⟨(4, 0, 0), (1, -2, -1), 14, 5⟩)
  | 5 => (⟨(-8, -4, -12), (0, -1, 0), 8, 6⟩, ⟨(4, 0, 0), (1, -2, 0), 14, 4⟩, ⟨(0, 0, 4), (0, -3, 1), 26, 4⟩)
  | 6 => (⟨(4, -4, 12), (0, -1, 0), 8, 6⟩, ⟨(-4, 0, 0), (-1, -1, 0), 14, 5⟩, ⟨(0, 0, -4), (0, -3, -1), 26, 4⟩)
  | _ => (⟨(0, 4, -4), (2, 0, -1), 14, 5⟩, ⟨(4, 8, 8), (1, 0, 0), 8, 6⟩, ⟨(0, -4, 0), (4, -1, -1), 26, 4⟩)

private def model10 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, 0, -4), (2, 0, -1), 14, 5⟩, ⟨(0, 4, 0), (1, 1, 0), 14, 4⟩, ⟨(4, -4, 8), (1, 0, 0), 8, 6⟩)
  | 1 => (⟨(2, -2, 0), (2, 0, -1), 14, 5⟩, ⟨(-2, 2, -4), (1, 1, -1), 14, 5⟩, ⟨(2, 2, 4), (1, 1, 0), 14, 4⟩)
  | 2 => (⟨(4, 0, 4), (2, 0, -1), 14, 5⟩, ⟨(-4, -4, -8), (1, 0, -1), 8, 6⟩, ⟨(0, 4, 0), (1, 1, -1), 14, 5⟩)
  | 3 => (⟨(4, 2, -2), (0, 1, -1), 12, 5⟩, ⟨(-4, -4, -4), (-1, 1, -1), 14, 4⟩, ⟨(0, 2, 2), (-2, 3, -1), 26, 4⟩)
  | 4 => (⟨(4, 6, 2), (0, 1, -1), 12, 5⟩, ⟨(0, -2, -2), (0, 1, -3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 1, -1), 14, 4⟩)
  | 5 => (⟨(-4, -2, -6), (0, 1, -1), 12, 5⟩, ⟨(-4, 0, 0), (-1, 2, 0), 14, 4⟩, ⟨(4, 2, 2), (0, 3, -1), 26, 4⟩)
  | 6 => (⟨(4, 2, -2), (0, 1, -1), 12, 5⟩, ⟨(-4, -2, -2), (-2, 3, -1), 26, 4⟩, ⟨(4, 4, 4), (-1, 2, 0), 14, 4⟩)
  | _ => (⟨(2, 0, 0), (2, 1, -3), 26, 4⟩, ⟨(-8, -2, -6), (0, 1, -1), 12, 5⟩, ⟨(2, 2, 2), (0, 3, -1), 26, 4⟩)

private def model11 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-2, -1, -3), (2, 1, -3), 26, 4⟩, ⟨(-2, 1, -1), (0, 3, -1), 26, 4⟩, ⟨(8, 2, 6), (1, 1, -1), 14, 5⟩)
  | 1 => (⟨(2, 0, 0), (2, 1, -3), 26, 4⟩, ⟨(-2, -2, -2), (0, 1, -3), 26, 4⟩, ⟨(0, 6, 2), (0, 1, -1), 12, 5⟩)
  | 2 => (⟨(2, 3, 1), (2, 1, -3), 26, 4⟩, ⟨(0, -6, -2), (1, 0, -2), 14, 5⟩, ⟨(-2, 1, -1), (0, 1, -3), 26, 4⟩)
  | 3 => (⟨(4, 0, 4), (-1, 0, 2), 14, 4⟩, ⟨(0, 4, 0), (-2, 1, 2), 14, 5⟩, ⟨(-8, -8, -4), (-1, 0, 1), 8, 6⟩)
  | 4 => (⟨(-4, 0, 0), (-1, 0, 2), 14, 4⟩, ⟨(0, -4, 0), (0, -1, 3), 26, 4⟩, ⟨(8, 12, 4), (0, 0, 1), 8, 6⟩)
  | 5 => (⟨(0, 0, 4), (-1, -1, 1), 14, 4⟩, ⟨(-4, 0, -4), (-1, -1, 0), 14, 5⟩, ⟨(4, -4, 0), (0, -1, 0), 8, 6⟩)
  | 6 => (⟨(2, -2, 4), (-1, -1, 1), 14, 4⟩, ⟨(-2, 2, 0), (-2, 0, 1), 14, 5⟩, ⟨(-2, -2, -4), (-1, -1, 0), 14, 5⟩)
  | _ => (⟨(0, -4, 0), (-1, -1, 1), 14, 4⟩, ⟨(4, 4, 8), (-1, 0, 1), 8, 6⟩, ⟨(-4, 0, -4), (-2, 0, 1), 14, 5⟩)

private def model12 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-2, -2, -2), (-4, 1, 1), 26, 4⟩, ⟨(2, 0, 8), (-2, 1, 1), 12, 5⟩, ⟨(0, 2, -2), (-4, 3, 1), 26, 4⟩)
  | 1 => (⟨(-1, -2, 2), (-4, 1, 1), 26, 4⟩, ⟨(1, 2, 2), (-4, 3, 1), 26, 4⟩, ⟨(-2, 0, -8), (-2, 1, 0), 14, 5⟩)
  | 2 => (⟨(0, 0, 4), (-4, 1, 1), 26, 4⟩, ⟨(0, 4, -4), (-2, 1, 0), 14, 5⟩, ⟨(-4, -8, -8), (-1, 0, 0), 8, 6⟩)
  | 3 => (⟨(-1, 2, -2), (-4, 1, 1), 26, 4⟩, ⟨(-2, -8, 0), (-2, 0, 1), 14, 5⟩, ⟨(1, 2, 2), (-4, 1, 3), 26, 4⟩)
  | 4 => (⟨(-2, -2, -2), (-4, 1, 1), 26, 4⟩, ⟨(0, -2, 2), (-4, 1, 3), 26, 4⟩, ⟨(2, 8, 0), (-2, 1, 1), 12, 5⟩)
  | 5 => (⟨(0, 4, 0), (-4, 1, 1), 26, 4⟩, ⟨(-4, -8, -8), (-1, 0, 0), 8, 6⟩, ⟨(0, -4, 4), (-2, 0, 1), 14, 5⟩)
  | 6 => (⟨(0, 2, -2), (4, -1, -3), 26, 4⟩, ⟨(2, 2, 2), (4, -1, -1), 26, 4⟩, ⟨(-2, -8, 0), (2, -1, -1), 12, 5⟩)
  | _ => (⟨(-1, -2, -2), (4, -1, -3), 26, 4⟩, ⟨(2, 8, 0), (2, 0, -1), 14, 5⟩, ⟨(1, -2, 2), (4, -1, -1), 26, 4⟩)

private def model13 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(0, -4, 0), (4, -1, -3), 26, 4⟩, ⟨(-4, 8, -8), (1, 0, -1), 8, 6⟩, ⟨(4, 4, 4), (2, 0, -1), 14, 5⟩)
  | 1 => (⟨(0, 2, -2), (4, -1, -3), 26, 4⟩, ⟨(6, 0, 8), (2, -1, -1), 12, 5⟩, ⟨(-2, -2, -2), (4, -3, -3), 26, 4⟩)
  | 2 => (⟨(3, 2, 2), (4, -1, -3), 26, 4⟩, ⟨(1, -2, 2), (4, -3, -3), 26, 4⟩, ⟨(-6, 0, -8), (2, -1, -2), 14, 5⟩)
  | 3 => (⟨(4, 0, 4), (4, -1, -3), 26, 4⟩, ⟨(-4, -4, -4), (2, -1, -2), 14, 5⟩, ⟨(-4, 8, -8), (1, 0, -1), 8, 6⟩)
  | 4 => (⟨(4, 0, 4), (-2, -1, 3), 26, 4⟩, ⟨(-8, 4, -4), (-1, 0, 1), 8, 6⟩, ⟨(-4, -4, -4), (-1, -1, 1), 14, 4⟩)
  | 5 => (⟨(0, 4, 0), (-1, 1, 2), 14, 5⟩, ⟨(-4, -4, 0), (-1, 0, 2), 14, 4⟩, ⟨(8, 0, 4), (0, 0, 1), 8, 6⟩)
  | 6 => (⟨(4, 4, 2), (-1, 1, 2), 14, 5⟩, ⟨(-4, 0, -2), (-2, 1, 2), 14, 5⟩, ⟨(0, -4, 2), (-1, 0, 2), 14, 4⟩)
  | _ => (⟨(4, 0, 4), (-1, 1, 2), 14, 5⟩, ⟨(0, 8, -4), (-1, 1, 1), 8, 6⟩, ⟨(-4, -4, 0), (-2, 1, 2), 14, 5⟩)

private def model14 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(-4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(0, -2, -2), (2, -3, 1), 26, 4⟩, ⟨(4, 4, 4), (1, -1, 1), 14, 4⟩)
  | 1 => (⟨(-4, -6, -2), (0, -1, 1), 12, 5⟩, ⟨(4, 0, 0), (1, -1, 1), 14, 4⟩, ⟨(0, 2, 2), (0, -1, 3), 26, 4⟩)
  | 2 => (⟨(-4, -6, -2), (0, -1, 1), 12, 5⟩, ⟨(4, 2, 2), (0, -1, 3), 26, 4⟩, ⟨(-4, 0, 0), (-1, 0, 2), 14, 4⟩)
  | 3 => (⟨(4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(4, 4, 4), (-1, 0, 2), 14, 4⟩, ⟨(-4, -2, -2), (-2, -1, 3), 26, 4⟩)
  | 4 => (⟨(4, 2, 6), (0, -1, 1), 12, 5⟩, ⟨(-4, -2, -2), (0, -3, 1), 26, 4⟩, ⟨(4, 0, 0), (1, -2, 0), 14, 4⟩)
  | 5 => (⟨(-4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(-4, -4, -4), (1, -2, 0), 14, 4⟩, ⟨(4, 2, 2), (2, -3, 1), 26, 4⟩)
  | 6 => (⟨(4, -2, 2), (0, -1, 1), 12, 5⟩, ⟨(0, 2, 2), (-2, -1, 3), 26, 4⟩, ⟨(-4, -4, -4), (-1, -1, 1), 14, 4⟩)
  | _ => (⟨(4, 2, 6), (0, -1, 1), 12, 5⟩, ⟨(-4, 0, 0), (-1, -1, 1), 14, 4⟩, ⟨(0, -2, -2), (0, -3, 1), 26, 4⟩)

private def model15 (n : ℕ) : Model :=
  match n%8 with
  | 0 => (⟨(4, 4, 0), (-2, 3, 3), 26, 4⟩, ⟨(-12, -4, -4), (-1, 1, 1), 8, 6⟩, ⟨(0, -4, 4), (-1, 1, 2), 14, 5⟩)
  | 1 => (⟨(-2, 0, 0), (-2, 3, 3), 26, 4⟩, ⟨(6, -2, 6), (0, 1, 1), 12, 5⟩, ⟨(0, 2, -2), (0, 3, 1), 26, 4⟩)
  | 2 => (⟨(1, -1, 3), (-2, 3, 3), 26, 4⟩, ⟨(3, 1, 1), (0, 3, 1), 26, 4⟩, ⟨(-6, 2, -6), (-1, 2, 1), 14, 5⟩)
  | 3 => (⟨(4, 0, 4), (-2, 3, 3), 26, 4⟩, ⟨(0, 4, -4), (-1, 2, 1), 14, 5⟩, ⟨(-12, -4, -4), (-1, 1, 1), 8, 6⟩)
  | 4 => (⟨(3, 1, 1), (0, 1, 3), 26, 4⟩, ⟨(1, 3, -1), (-2, 3, 3), 26, 4⟩, ⟨(-6, -6, 2), (-1, 1, 2), 14, 5⟩)
  | 5 => (⟨(0, -2, 2), (0, 1, 3), 26, 4⟩, ⟨(6, 6, -2), (0, 1, 1), 12, 5⟩, ⟨(-2, 0, 0), (-2, 3, 3), 26, 4⟩)
  | 6 => (⟨(-1, 1, 1), (0, 1, 3), 26, 4⟩, ⟨(2, -6, 2), (1, 0, 1), 14, 5⟩, ⟨(1, 3, -1), (2, 1, 1), 26, 4⟩)
  | _ => (⟨(0, -2, 2), (0, 1, 3), 26, 4⟩, ⟨(2, 0, 0), (2, 1, 1), 26, 4⟩, ⟨(-2, 6, -2), (0, 1, 1), 12, 5⟩)

def model (n : ℕ) : Model :=
  match n/8 with
  | 0 => model0 n
  | 1 => model1 n
  | 2 => model2 n
  | 3 => model3 n
  | 4 => model4 n
  | 5 => model5 n
  | 6 => model6 n
  | 7 => model7 n
  | 8 => model8 n
  | 9 => model9 n
  | 10 => model10 n
  | 11 => model11 n
  | 12 => model12 n
  | 13 => model13 n
  | 14 => model14 n
  | _ => model15 n

def step (a : Axis) (p : Vec) : Vec × ℕ × Bool :=
  let n := dot a.normal p
  let s := shiftCount n
  (shiftVector a.ray s, s*a.len, decide (n ≤ 4*(a.bound : ℤ)))

def localFold (p : Vec) : Vec × ℕ × Bool :=
  let (a,b,c) := model (locate p).val
  let (u,i,f) := step a p
  let (v,j,g) := step b p
  let (w,k,h) := step c p
  (p-u-v-w,i+j+k,f && g && h)

def row (p : Vec) : ℕ × ℕ :=
  let (b,c,_) := localFold p
  let code := anchorCode b
  (c+(code >>> 9), offsets (code%512))

def val (s : ℕ) (r : ℕ × ℕ) := r.1 + (r.2 >>> (4*s)) % 16

def star (p : Vec) := #[row p, row (p+(-1, 0, 0)), row (p+(-1, 0, 1)), row (p+(-1, 1, 0)), row (p+(-1, 1, 1)), row (p+(0, -1, 0)), row (p+(0, 0, -1)), row (p+(0, 0, 1)), row (p+(0, 1, 0)), row (p+(1, -1, -1)), row (p+(1, -1, 0)), row (p+(1, 0, -1)), row (p+(1, 0, 0))]
def check (p : Vec) : Bool :=
  let b := star p
  let a := b[0]!
  (val 0 a == 1 + min (min (val 1 a) (val 2 a)) (min (val 3 a) (val 4 a))) &&
  (val 1 a == 1 + min (min (val 0 a) (val 2 a)) (min (val 5 a) (val 6 a))) &&
  (val 2 a == 1 + min (min (val 0 a) (val 1 a)) (min (val 7 a) (val 8 a))) &&
  (val 3 a == 1 + min (min (val 0 a) (val 9 a)) (min (val 10 a) (val 11 a))) &&
  (if p=0 then val 4 a == 0 else (val 4 a == 1 + min (min (val 0 a) (val 6 a)) (min (val 8 a) (val 12 a)))) &&
  (val 5 a == 1 + min (min (val 1 a) (val 13 a)) (min (val 14 a) (val 15 a))) &&
  (val 6 a == 1 + min (min (val 1 a) (val 4 a)) (min (val 8 a) (val 16 a))) &&
  (val 7 a == 1 + min (min (val 2 a) (val 17 a)) (min (val 18 a) (val 19 a))) &&
  (val 8 a == 1 + min (min (val 2 a) (val 4 a)) (min (val 6 a) (val 20 a))) &&
  (val 9 a == 1 + min (min (val 3 a) (val 10 a)) (min (val 21 a) (val 22 a))) &&
  (val 10 a == 1 + min (min (val 3 a) (val 9 a)) (min (val 23 a) (val 24 a))) &&
  (val 11 a == 1 + min (min (val 3 a) (val 22 a)) (min (val 24 a) (val 25 a))) &&
  (val 12 a == 1 + min (min (val 4 a) (val 26 a)) (min (val 27 a) (val 28 a))) &&
  (val 13 a == 1 + min (min (val 5 a) (val 29 a)) (min (val 30 a) (val 31 a))) &&
  (val 14 a == 1 + min (min (val 5 a) (val 15 a)) (min (val 29 a) (val 32 a))) &&
  (val 15 a == 1 + min (min (val 5 a) (val 14 a)) (min (val 30 a) (val 33 a))) &&
  (val 16 a == 1 + min (min (val 6 a) (val 34 a)) (min (val 35 a) (val 36 a))) &&
  (val 17 a == 1 + min (min (val 7 a) (val 18 a)) (min (val 37 a) (val 38 a))) &&
  (val 18 a == 1 + min (min (val 7 a) (val 17 a)) (min (val 39 a) (val 40 a))) &&
  (val 19 a == 1 + min (min (val 7 a) (val 38 a)) (min (val 40 a) (val 41 a))) &&
  (val 20 a == 1 + min (min (val 8 a) (val 42 a)) (min (val 43 a) (val 44 a))) &&
  (val 21 a == 1 + min (min (val 9 a) (val 32 a)) (min (val 43 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 22 a == 1 + min (min (val 9 a) (val 11 a)) (min (val 24 a) (val 38 (b[8]!)))) &&
  (val 23 a == 1 + min (min (val 10 a) (val 34 (b[7]!))) (min (val 35 (b[7]!)) (val 39 a))) &&
  (val 24 a == 1 + min (min (val 10 a) (val 11 a)) (min (val 22 a) (val 30 (b[4]!)))) &&
  (val 25 a == 1 + min (min (val 11 a) (val 31 (b[4]!))) (min (val 41 (b[8]!)) (val 45 a))) &&
  (val 26 a == 1 + min (min (val 12 a) (val 27 a)) (min (val 33 (b[3]!)) (val 35 a))) &&
  (val 27 a == 1 + min (min (val 12 a) (val 26 a)) (min (val 37 (b[3]!)) (val 43 a))) &&
  (val 28 a == 1 + min (min (val 12 a) (val 33 (b[3]!))) (min (val 37 (b[3]!)) (val 45 a))) &&
  (val 29 a == 1 + min (min (val 13 a) (val 14 a)) (min (val 30 a) (val 40 (b[11]!)))) &&
  (val 30 a == 1 + min (min (val 13 a) (val 15 a)) (min (val 24 (b[9]!)) (val 29 a))) &&
  (val 31 a == 1 + min (min (val 13 a) (val 25 (b[9]!))) (min (val 41 (b[11]!)) (val 46 a))) &&
  (val 32 a == 1 + min (min (val 14 a) (val 21 a)) (min (val 42 (b[12]!)) (val 44 (b[12]!)))) &&
  (val 33 a == 1 + min (min (val 15 a) (val 26 (b[10]!))) (min (val 28 (b[10]!)) (val 37 a))) &&
  (val 34 a == 1 + min (min (val 16 a) (val 23 (b[6]!))) (min (val 39 (b[6]!)) (val 46 a))) &&
  (val 35 a == 1 + min (min (val 16 a) (val 23 (b[6]!))) (min (val 26 a) (val 36 a))) &&
  (val 36 a == 1 + min (min (val 16 a) (val 35 a)) (min (val 39 (b[6]!)) (val 42 a))) &&
  (val 37 a == 1 + min (min (val 17 a) (val 27 (b[10]!))) (min (val 28 (b[10]!)) (val 33 a))) &&
  (val 38 a == 1 + min (min (val 17 a) (val 19 a)) (min (val 22 (b[5]!)) (val 40 a))) &&
  (val 39 a == 1 + min (min (val 18 a) (val 23 a)) (min (val 34 (b[7]!)) (val 36 (b[7]!)))) &&
  (val 40 a == 1 + min (min (val 18 a) (val 19 a)) (min (val 29 (b[2]!)) (val 38 a))) &&
  (val 41 a == 1 + min (min (val 19 a) (val 25 (b[5]!))) (min (val 31 (b[2]!)) (val 47 a))) &&
  (val 42 a == 1 + min (min (val 20 a) (val 32 (b[1]!))) (min (val 36 a) (val 43 a))) &&
  (val 43 a == 1 + min (min (val 20 a) (val 21 (b[1]!))) (min (val 27 a) (val 42 a))) &&
  (val 44 a == 1 + min (min (val 20 a) (val 21 (b[1]!))) (min (val 32 (b[1]!)) (val 47 a))) &&
  (val 45 a == 1 + min (min (val 25 a) (val 28 a)) (min (val 46 (b[4]!)) (val 47 (b[8]!)))) &&
  (val 46 a == 1 + min (min (val 31 a) (val 34 a)) (min (val 45 (b[9]!)) (val 47 (b[11]!)))) &&
  (val 47 a == 1 + min (min (val 41 a) (val 44 a)) (min (val 45 (b[5]!)) (val 46 (b[2]!))))

end OpenMath.A299896.Quick

namespace OpenMath.A299896.Quick

open BarData BarTable

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def shifted (p e : Vec) : Vec := if e = 0 then p else p + e

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem shifted_eq (p e : Vec) : shifted p e = p + e := by
  by_cases h : e = 0 <;> simp [shifted, h]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private def quickAt (p : Vec) (s : Fin 48) : Bool :=
  let v := val s.val (row p)
  let (a,b,c,d) := moves[s.val]!
  let cost := fun e : Neighbor => val e.1.val (row (shifted p e.2))
  let ordinary := v == 1 + min (min (cost a) (cost b)) (min (cost c) (cost d))
  if s = 4 then (if p = 0 then v == 0 else ordinary) else ordinary

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem quickAt_eq (hval : ∀ p (s : Fin 48), val s.val (row p) = distance p s)
    (p : Vec) (s : Fin 48) : quickAt p s = localOK p s := by
  generalize he : moves[s.val]! = quad
  obtain ⟨a,b,c,d⟩ := quad
  by_cases hs : s = 4 <;> by_cases hp : p = 0 <;>
    simp only [quickAt, localOK, he, hs, hp, and_true, and_false,
      if_true, if_false, shifted_eq, hval]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem all_labels : List.finRange 48 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47] := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem fold_checks {α : Type*} (f : α → Bool) (l : List α) (start : Bool) :
    l.foldl (fun b x => b && f x) start = (start && l.all f) := by
  induction l generalizing start with
  | nil => simp
  | cons a l ih => simp [ih, Bool.and_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem check_eq_all (p : Vec) : check p = (List.finRange 48).all (quickAt p) := by
  rw [← Bool.true_and ((List.finRange 48).all (quickAt p)), ← fold_checks, all_labels]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem check_eq_cellOK (hval : ∀ p (s : Fin 48), val s.val (row p) = distance p s)
    (p : Vec) : check p = cellOK p := by
  rw [check_eq_all]
  unfold cellOK
  congr 1
  funext s
  exact quickAt_eq hval p s

end OpenMath.A299896.Quick

namespace OpenMath.A299896.Quick

open BarData

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def canonicalAxis (c : Fin 128) (j : Fin 3) : Axis :=
  let i := activeRay c j
  ⟨row4 c j, ray i, length i, 3 + variation i⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem model_eq :
    ∀ c : Fin 128, model c.val = (canonicalAxis c 0, canonicalAxis c 1, canonicalAxis c 2) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem offset_eq : ∀ i : Fin 512,
    FastBarTable.offsets i = BarTable.offsets[i.val]?.getD 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem localFold_eq_foldIn (p : Vec) :
    localFold p = foldIn (FastChart.locate p) p := by
  unfold localFold
  rw [model_eq]
  change _ = foldIn (locate p) p
  simp only [step, canonicalAxis, foldIn, Nat.cast_add, Nat.cast_ofNat]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row_value {F : RationalFan (Fin 66) (Fin 128) Vec} (M : ChartModel F)
    (p : Vec) (s : Fin 48) : val s.val (row p) = BarTable.distance p s := by
  unfold row
  rw [localFold_eq_foldIn, ← M.fold_eq_foldIn (FastChart.locates p)]
  generalize hh : fold p = f
  rw [BarTable.distance, hh]
  rcases f with ⟨b,c,t⟩
  change c + (FastBarTable.anchorCode b >>> 9) +
      ((FastBarTable.offsets (FastBarTable.anchorCode b % 512) >>> (4*s.val)) % 16) =
    c + ((FastBarTable.anchorCode b >>> 9) +
      ((BarTable.offsets[FastBarTable.anchorCode b % 512]?.getD 0 >>> (4*s.val)) % 16))
  rw [offset_eq ⟨_, Nat.mod_lt _ (by decide)⟩, Nat.add_assoc]

end OpenMath.A299896.Quick

namespace OpenMath.A299896

open OMA.S_oeis_a299896

theorem metric_of_scan
    (scan : ∀ c, CoreScan.checkCone Quick.check c = true) (x : Vertex) :
    bar.edist origin x = BarTable.distance x.2 x.1 := by
  apply BarTable.edist_eq_distance
  intro p hp
  rw [← Quick.check_eq_cellOK (Quick.row_value BarData.model)]
  exact CoreScan.core_checked_of_cones BarData.model Quick.check scan p hp

theorem metric_of_tight_scan
    (scan : ∀ c, CoreScan.checkConeAt 2 Quick.check c = true) (x : Vertex) :
    bar.edist origin x = BarTable.distance x.2 x.1 := by
  apply BarTable.edist_eq_distance_of_coreAt BarData.fan BarData.model 2 (by decide)
    BarTable.edge_coordinate_drop _ x
  intro p hp
  rw [← Quick.check_eq_cellOK (Quick.row_value BarData.model)]
  exact CoreScan.core_checked_of_conesAt BarData.model 2 Quick.check scan p hp

end OpenMath.A299896

open OpenMath.A299896
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
namespace OpenMath.A299896.Cached
open CoreScan BarData

def points (bound : ℕ) (c : Fin 128) : List Vec :=
  (List.range 4).flatMap fun r₀ => (List.range 4).flatMap fun r₁ =>
  (List.range 4).flatMap fun r₂ =>
    if divisible4 (coeffPoint c r₀ r₁ r₂) then
      (List.range (widthAt bound c 0 r₀)).flatMap fun m₀ =>
      (List.range (widthAt bound c 1 r₁)).flatMap fun m₁ =>
      (List.range (widthAt bound c 2 r₂)).flatMap fun m₂ =>
        let p := point c r₀ r₁ r₂ m₀ m₁ m₂
        if FastChart.locate p == c then [p] else []
    else []

 theorem all_points (bound : ℕ) (ok : Vec → Bool) (c : Fin 128) :
    (points bound c).all ok = checkConeAt bound ok c := by
  simp only [points, checkConeAt, checkRowAt, List.all_flatMap]
  congr 1
  funext r₀
  congr 1
  funext r₁
  congr 1
  funext r₂
  split <;> simp_all
  congr 1
  funext m₀
  congr 1
  funext m₁
  congr 1
  funext m₂
  split <;> simp_all

end OpenMath.A299896.Cached

namespace OpenMath.A299896.CoreCertificate
open BarData
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def decodePoints (n code : ℕ) : List Vec := (List.range n).map fun i =>
  let a := (code >>> (19*i)) % 524288
  (((a%128 : ℕ) : ℤ)-32, (((a/128)%64 : ℕ) : ℤ)-32, (((a/8192)%64 : ℕ) : ℤ)-32)
private def p0 : List Vec := decodePoints 100 0x4cb62a1ac153d7ac8ae5d35aa1abd53d72c8ad5d358c2aad53d6ac8ac5d356c2aa995d4ac8ab5d354c2aa595d434ca750c60a9cbd64172e92d61458a9cb96416ae92c61456caca964162e92b61454caca5a6142e92a61452caca1a613b6d2654d5eb1eb97456b09ac65556b1eb57456309ab65554d2ea57455b09aa65552d2ea1b653b09a965550d2e9db65338da558e5cba0b5849632a2b69654ba0b18495b2a2a69652db0a1849532a2969650db09dc69332a286964edb099c692bae245cf5ac22b194d5b4aaa6d752c22ad94d534aa96d750e329d94d4b4aa86d74ee3299d6d2b4aa76d74ce3295d6d23cea3
private theorem e0 : Cached.points 2 0 = p0 := by decide +kernel
private theorem v0 : p0.all Quick.check = true := by decide +kernel
private theorem c0 : CoreScan.checkConeAt 2 Quick.check (0 : Fin 128) = true := by
  rw [← Cached.all_points, e0]
  exact v0
private def p1 : List Vec := decodePoints 123 0xd4c4db94a392156a52adc859c8cbb52176e330e4465a8ccb711a72136dcc51c94abb2166e52ce485dd8cc3721872332ec469b8cd3911b76138e4c55d94b3d2177252eec861e8ccb921976334f446dc8cdbb11c7a13aecc59e94bbf21876530f4865f8cd3b21a7a336fc471d8ce3d11d7e13ccce45a9893729366626d4a51b90ab32956a42cdc65d990bb51986e232cc665a88d3709b6a724dcc4dc94a353146e52ae4859a94b3721772330d4861b8ccb911a6a334dc46dc84e3739372628eca55b98ab92967642edca5dc90c3b1996e432e4669d88db719b72238ec275c9ca3b3157a52ce4c59d94bbd21872530ec865e8cd3921a76336f4471c8ce3b11d7a13cece55e98b3f2977662ef4a61f90cbb2997a434fc66dd90dbd19c7e23aec675e88f3f09f
private theorem e1 : Cached.points 2 1 = p1 := by decide +kernel
private theorem v1 : p1.all Quick.check = true := by decide +kernel
private theorem c1 : CoreScan.checkConeAt 2 Quick.check (1 : Fin 128) = true := by
  rw [← Cached.all_points, e1]
  exact v1
private def p2 : List Vec := decodePoints 75 0xa466558ccad1995e332c4665588d2d11a5e234c4469988d2d09b5e136c426d984db509b56334b466978cd3119a66334b446d788db111b66236d446d784e3109c66138d4271b84e2d19b5e336c466d98cdb519b5e238c4471988e3511c6e238c4275984eb509d6e13ae427578ce3119c66338d4671b8ce3111d6623ad4475b88eb911d6613cd4279b84f3909e7613cc467598ceb519d6e33ae4675988f3511e6e23ce4479d88f3509f6e13ee427dd84fbd09f
private theorem e2 : Cached.points 2 2 = p2 := by decide +kernel
private theorem v2 : p2.all Quick.check = true := by decide +kernel
private theorem c2 : CoreScan.checkConeAt 2 Quick.check (2 : Fin 128) = true := by
  rw [← Cached.all_points, e2]
  exact v2
private def p3 : List Vec := decodePoints 90 0xe29c9e5b840c6e89ad9239aa67b43cc6e81ad9139aa47b44d066a22c9039aa27b4490669a2c94498aa9b045066922c93498a89b05545eb2ab92498a69b05145eaaab96596aebac44d6a91cd133d9a883255162b24c123d9a683251162aa4c164d7aea2e4d162a24c154d7aca2e5d55ac2cb144d7aaa2e5955abacb185d5b2c2a5555ab2cb175d5b0c2a65952d34a14418aa8b05925eba6b98516b2aac5525eb26b97516b0aac65656d2ea96516aeaac61656caea9a614b6ca85d656c2ea99614b4ca86da4ee36998614b2ca869a4edb699c712baea4
private theorem e3 : Cached.points 2 3 = p3 := by decide +kernel
private theorem v3 : p3.all Quick.check = true := by decide +kernel
private theorem c3 : CoreScan.checkConeAt 2 Quick.check (3 : Fin 128) = true := by
  rw [← Cached.all_points, e3]
  exact v3
private def p4 : List Vec := decodePoints 100 0x38a5e798b90396a282c49256796b90356a27ac491569a6a90316a272c490569a4a94514a26ac48f569a2a944d4aaaa848e569a0a94494aaa285964e89ab523d6268ab51354aaaa523962682b51254aa8a56594267ab51154aa6a565542eba751054aa4a565142eb276184caa2a564d42eaa76174ccb2954415aa92a59452baca18613aa8aa59352baaa185d3b2ca659252ba8a18593b2c2669a4aba6a18553b2ba66994adb6918513b2b266984adb491c711ae9a961550cae9da65336da561450cac9da61336d2571c48caa9da5d336ca571b48eba8da59336c2571a48eb88de79136ba571948eb68de7513efa1
private theorem e4 : Cached.points 2 4 = p4 := by decide +kernel
private theorem v4 : p4.all Quick.check = true := by decide +kernel
private theorem c4 : CoreScan.checkConeAt 2 Quick.check (4 : Fin 128) = true := by
  rw [← Cached.all_points, e4]
  exact v4
private def p5 : List Vec := decodePoints 80 0x28e5e59eb8c4169a8ac3925661eb8d4169c8ac3d256826a8e4169e8ac412568a6a92514a08ac45256926a93514a8aa83515a724b0f4d5a0a2a455527a4b104d5a2a2a495529aca114d5a4a2a4d552a2ca155d3a6a2a51552aaca165d3aec26414568aaa92594a6ba85184e92aa93594a8ba85584eb32994594aaba85984ebb2998692acba85d84ec32999692b4da44d752a30a15653acd265db4aab0a16653aed2661b4acb8917653b0d2665b4ad3891b751b2d2669b4adb891c751baf22
private theorem e5 : Cached.points 2 5 = p5 := by decide +kernel
private theorem v5 : p5.all Quick.check = true := by decide +kernel
private theorem c5 : CoreScan.checkConeAt 2 Quick.check (5 : Fin 128) = true := by
  rw [← Cached.all_points, e5]
  exact v5
private def p6 : List Vec := decodePoints 80 0xcb60f8e8270c85df80dc75118662afc465d78ec34137e42eec06db70fbf31576232dbc759690bb2176e036cb87d7611bf31776236dbc7d9691bb2196e03acb8857612b711b65e3ebb48d5593b301d5dc42ab0953514aef1f55a469ac9d1495b301f5dc46ab09d3515aef2155a4a9aca51496aae234d84e8a8acf417a6d25456527a4b4d398a2c273d4566a0bcb319a6d27456567a4bcd399a2c293d45a6a0c4b31a9eb2b3525e59ccc929b9aa2d2d062498d4721c9692f24e66394dc519d
private theorem e6 : Cached.points 2 6 = p6 := by decide +kernel
private theorem v6 : p6.all Quick.check = true := by decide +kernel
private theorem c6 : CoreScan.checkConeAt 2 Quick.check (6 : Fin 128) = true := by
  rw [← Cached.all_points, e6]
  exact v6
private def p7 : List Vec := decodePoints 80 0x299486348ce6d120e212d9486b48cf6d122e21319487348d06d124e21359487b48d16d126e21399488348d26d128e2135a487b68d171126ea139a488368d271128ea13da488b68d37112aea141a489368d47112cea145a489b68d57112eea141b489388d47512cf2145b489b88d57512ef2149b48a388d675130f214db48ab88d775132f2151b48b388d875134f214dc48aba8d779132fa151c48b3a8d879134fa155c48bba8d979136fa159c48c3a8da79138fa15dc48cba8db7913afa1
private theorem e7 : Cached.points 2 7 = p7 := by decide +kernel
private theorem v7 : p7.all Quick.check = true := by decide +kernel
private theorem c7 : CoreScan.checkConeAt 2 Quick.check (7 : Fin 128) = true := by
  rw [← Cached.all_points, e7]
  exact v7
private def p8 : List Vec := decodePoints 100 0x39d387ba71074e22e9c49d387ba75074ea2e9d49d3a9ba75074f22e9e49d3c9ba79474f22e9f49d3e9ba7d474faae9f49d409ba8147502aea059d408bc71278e26f1c51e38abc71278ea6f1d51e3aabc75678ea6f1e51e3cabc79678f2ef1e51e3eabc7d678faef1f61e3eabc8167902ef2061e40cbc8147ce2af9c59f38bbe7187ce2af9d59f3abbe7587ceb2f9d59f3cbbe7987cf32f9e69f3cbbe7d87cfb2f9f69f3edbe7d87d032fa069f40dbe81c7d02f01c62038cc071a80e3701c6203acc075a80eb701d7203acc079a80f3701e7203cec079a80fb701f7203eec07de80fb702072040ec081e8103f020
private theorem e8 : Cached.points 2 8 = p8 := by decide +kernel
private theorem v8 : p8.all Quick.check = true := by decide +kernel
private theorem c8 : CoreScan.checkConeAt 2 Quick.check (8 : Fin 128) = true := by
  rw [← Cached.all_points, e8]
  exact v8
private def p9 : List Vec := decodePoints 120 0x2dc50638a0d7141ce283dc50838a0d7539cea73dd4e83a9d1753a4ea73de4c83c99179324f264de4ca3c9917d2a4fa54df4aa3e9557d2acfa54e048a409158122d0245e048c4090d7139ce273dc4e8389d1713a4e273dd4c83a99175324ea64dd4ca3a991792a4f254de4aa3c955792acf254df48a3e9157d22cfa45df48c3e915811ad0235e046c408d9811b50233dc4c83899171324e264dc4ca38991752a4ea54dd4aa3a955752acea54de48a3c9157922cf245de48c3c9157d1acfa35df46c3e8d97d1b4fa35e044c40899811350226e044e40891712a4e254dc4aa38955712ace254dd48a3a9157522cea45dd48c3a915791acf235de46c3c8d9791b4f235df44c3e8997d134fa26df44e3e899810b50216e042e4085d810bd021
private theorem e9 : Cached.points 2 9 = p9 := by decide +kernel
private theorem v9 : p9.all Quick.check = true := by decide +kernel
private theorem c9 : CoreScan.checkConeAt 2 Quick.check (9 : Fin 128) = true := by
  rw [← Cached.all_points, e9]
  exact v9
private def p10 : List Vec := decodePoints 96 0xb1d4f5ba9ea753d2ea7a1d4f3ba9eb75354ea6a5d4d43a9a77534cea6a9d4b4ba968752ceea599d4b2ba96975250ea49dd4933a92575248ea4ade4d53c9a979350f269de4d33c9aa792d2f25a1e4b3bc966792caf25a5e4943c9277924cf2495e4923c928791cef2399e472bc8e4791c6f23a9f4b4be9687d2cefa599f4b2be9697d250fa49df4933e9257d248fa4a1f473be8e67d1cafa391f471be8e77d14cfa295f4523e8a37d144fa2a60494409278124d02496049240928811cf0239a0472c08e4811c70239e0453408a5811490228e0451408a6810cb021920431c0862810c3021
private theorem e10 : Cached.points 2 10 = p10 := by decide +kernel
private theorem v10 : p10.all Quick.check = true := by decide +kernel
private theorem c10 : CoreScan.checkConeAt 2 Quick.check (10 : Fin 128) = true := by
  rw [← Cached.all_points, e10]
  exact v10
private def p11 : List Vec := decodePoints 112 0x99a5b2b4b24695c6d2a99b572b6aa46d4c6da899c532b8a24713c6e2699d4f2ba9a4752c6ea495b59236ae36d544da995c55238a6371444e2795d5123a9e375344ea595e4d23c96379244f2391c571b8aa2714c2e2891d531baa22753c2ea691e4f1bc9a2792c2f2491f4b1be9227d1c2fa29d95f332ba5656c8cac9da5b334b25695c8d2a9db57336aa56d4c8da89dc53338a25713c8e2699a5d2b4b6469646d2b99b592b6ae46d546da999c552b8a6471446e2799d512ba9e475346ea595b5b236b236d5c4daa95c57238aa3714c4e2895d5323aa23753c4ea695e4f23c9a3792c4f2491c591b8ae271542e2991d551baa6275442ea791e511bc9e279342f2591f4d1be9627d242fa3
private theorem e11 : Cached.points 2 11 = p11 := by decide +kernel
private theorem v11 : p11.all Quick.check = true := by decide +kernel
private theorem c11 : CoreScan.checkConeAt 2 Quick.check (11 : Fin 128) = true := by
  rw [← Cached.all_points, e11]
  exact v11
private def p12 : List Vec := decodePoints 60 0x98f5d320b664564c92b993552a4b254d5caa2a955532aca2455548b29917512309e465346c288d94f1b49a36d2c6e249505b2a2b25495ca9aa95453226ae451548aa99165122e9e3594c6ba88d84f1b29a3692c4ca789a4d13696271244ea391159224ae44d548a29915511a8aa3554c6b288d74f1b09a25d444c278994d1349626d242d2685b4b0b8921751c2f22
private theorem e12 : Cached.points 2 12 = p12 := by decide +kernel
private theorem v12 : p12.all Quick.check = true := by decide +kernel
private theorem c12 : CoreScan.checkConeAt 2 Quick.check (12 : Fin 128) = true := by
  rw [← Cached.all_points, e12]
  exact v12
private def p13 : List Vec := decodePoints 72 0x8d4611aaba359646baa8d55f1acb635d5c6c298d65d1aeb2361546ca88d75b1b0ae3654c6d278d8591b2aa369446da68d9571b4a636d3c6e258955f12cb625d5c4c298965d12eb2261544ca88975b130ae2654c4d2789859132aa269444da689957134a626d3c4e2589a55136a2271344ea48565d0aeb2161542ca88575b0b0ae1654c2d27858590b2aa169442da6859570b4a616d3c2e2585a550b6a2171342ea485b530b89e1752c2f23
private theorem e13 : Cached.points 2 13 = p13 := by decide +kernel
private theorem v13 : p13.all Quick.check = true := by decide +kernel
private theorem c13 : CoreScan.checkConeAt 2 Quick.check (13 : Fin 128) = true := by
  rw [← Cached.all_points, e13]
  exact v13
private def p14 : List Vec := decodePoints 90 0x1929cb46376ce6ae20cdd498b25b868d6cd9ed1c4593a9b064c6ed1cd5b419b89317545ec9ad9a3da368b271360eaab9939ab48336d262e28bdd596b27b469164da6c1c5573abac68d6ad9ecdc458ba9af7955ad1cd1b419389307545cf2cb1a3d9b68b17135eeaab5e5d5b48326d260e28b9d5963cc2a69162da6bdc556babab79952d24c1b51738b2c75854f34a1b418b892f7545af2cadf614b68b07135ceaab1e5d53eca86d25ee28b5d595bcc297da4eda6b9c5563abaa79950fb699b516b8b2b75852f349df712b6aac71754eb2a1e6d33eea4
private theorem e14 : Cached.points 2 14 = p14 := by decide +kernel
private theorem v14 : p14.all Quick.check = true := by decide +kernel
private theorem c14 : CoreScan.checkConeAt 2 Quick.check (14 : Fin 128) = true := by
  rw [← Cached.all_points, e14]
  exact v14
private def p15 : List Vec := decodePoints 60 0x8cc5d11eb21495466ad890570a6a63396448aa8545119eae2494c2aa78d055126a215934672d891570a8a633d64492a855511a0ae24d4c2b278d155128a215d3469298954f0b0963416449aa856511a2ae2514c2ba78d25512aa21613469a98964f0b296351444ba685a491a4ae2554c2c278d35512ca2165346a298974f0b496355444c2685b491ac9e2652c2e23
private theorem e15 : Cached.points 2 15 = p15 := by decide +kernel
private theorem v15 : p15.all Quick.check = true := by decide +kernel
private theorem c15 : CoreScan.checkConeAt 2 Quick.check (15 : Fin 128) = true := by
  rw [← Cached.all_points, e15]
  exact v15
private def p16 : List Vec := decodePoints 100 0x70d60e1cbdc3d73882d71158e9eb9d416ba8ac75256ea6a9e4563c92b79354f28a5e5543e9aa7d452faaa1f593beba68155102c9e05d340c2581948e1ebdc417388ad71258e26add456ba92c75356ea8a9d554bc9ab79454f2aa5e5943cba77d552faca1f5d3bec267d94b02e9e061340ca581a490368dc4573892d71358e28adc5553a9ac75456eaaa9d594baba879554f2ca5e5d43cc277994cfaea1f613beca67da4afb692065340d2581b490388e0751389ad71458e2aadc59538ba975556eaca9d5d4bac287594ef2ea5e6143cca779a4cf3695f653bed267db4afb891f751c0da581c4903a8e079140fa1
private theorem e16 : Cached.points 2 16 = p16 := by decide +kernel
private theorem v16 : p16.all Quick.check = true := by decide +kernel
private theorem c16 : CoreScan.checkConeAt 2 Quick.check (16 : Fin 128) = true := by
  rw [← Cached.all_points, e16]
  exact v16
private def p17 : List Vec := decodePoints 100 0x75972f34d5f6d8c0e2d75a6ef36cdf717c0eab75b6af38c5f756c0f2975c66f3abdf795c0fa775d62f3cb5f7d4c102575970f34d1f6d840e2c75a6cf36c9f71740eaa75b68f38c1f75640f2875c64f3ab9f79540fa675d60f3cb1f7d4410247596ef34cdf6d7c0e2b75a6af36c5f716c0ea975b66f38bdf755c0f2775c62f3ab5f794c0fa575d5ef3cadf7d3c10237596cf34c9f6d740e2a75a68f36c1f71640ea875b64f38b9f75540f2675c60f3ab1f79440fa475d5cf3ca9f7d3410227596af34c5f6d6c0e2975a66f36bdf715c0ea775b62f38b5f754c0f2575c5ef3aadf793c0fa375d5af3ca5f7d2c1021
private theorem e17 : Cached.points 2 17 = p17 := by decide +kernel
private theorem v17 : p17.all Quick.check = true := by decide +kernel
private theorem c17 : CoreScan.checkConeAt 2 Quick.check (17 : Fin 128) = true := by
  rw [← Cached.all_points, e17]
  exact v17
private def p18 : List Vec := decodePoints 45 0x4732e8e65b1ccb23995c732a8a55914aae2955452a98a5510c8aa1914c32288644f0c89a3956c72ac8e5571caaa3954c522b8a455148a6291445227863530c6a218d3c31a68634b1c8b23915c722a8e4531c8a228d5451a98a3511469e28d3431288624f0c49a1892c3124
private theorem e18 : Cached.points 2 18 = p18 := by decide +kernel
private theorem v18 : p18.all Quick.check = true := by decide +kernel
private theorem c18 : CoreScan.checkConeAt 2 Quick.check (18 : Fin 128) = true := by
  rw [← Cached.all_points, e18]
  exact v18
private def p19 : List Vec := decodePoints 144 0x2d95c6b2b4f65622cab35a5a7b4b11695a6d2a3db588b6ad36d52ada945c569b8a95714aee2835a587b4ad169526d293db568b6a936d4aada845c549b8a557142ee274dd52abaa17753b2ea63db548b6a536d42ada745c529b8a15713aee264dd50aba9d775332ea555e4ebbc999792b6f2445c509b89d57132ee254dd4eaba997752b2ea455e4cbbc95979236f235df4acbe91b7d1bafa221860530bcc6171cc2d2995e632b8e656a0cac31a5c734b5069624d2b39b5a836b126d5a8daa41c58938ad47152ce292995c632b4e65620cab31a5a734b10695a4d2a39b58836ad26d528da941c56938a94714ace2849d54a3aa5675430ea731a58734ad069524d2939b56836a926d4a8da841c54938a547142ce2749d52a3aa16753b0ea651e50b3c9d879334f2539b54836a526d428da741c52938a14713ace2649d50a3a9d675330ea551e4eb3c998792b4f2459f4cc3e95a7d238fa3
private theorem e19 : Cached.points 2 19 = p19 := by decide +kernel
private theorem v19 : p19.all Quick.check = true := by decide +kernel
private theorem c19 : CoreScan.checkConeAt 2 Quick.check (19 : Fin 128) = true := by
  rw [← Cached.all_points, e19]
  exact v19
private def p20 : List Vec := decodePoints 72 0x2a3485c690c8d21b1a43a3487c690c8d19b1a33a3467c68d08d1a31a33a3447c68908d1231a24a3449c68908d0a31a14a3429c68548d0ab1a13624874490f892211244624894490f891a1123462469448d3891a9123462449448938912912256244b44893890a912156242b44857890b1121421488c2912852270a452148ac2912851a70a352146ac28d6851af0a352144ac28968512f0a262144cc2896850af0a162142cc285a850b70a1
private theorem e20 : Cached.points 2 20 = p20 := by decide +kernel
private theorem v20 : p20.all Quick.check = true := by decide +kernel
private theorem c20 : CoreScan.checkConeAt 2 Quick.check (20 : Fin 128) = true := by
  rw [← Cached.all_points, e20]
  exact v20
private def p21 : List Vec := decodePoints 125 0x16e3135c607b8bd171726e2d35d5e7bab91756a6eac55d567bcb5179626f2b55e54bbca517d5a6faa55f52bbea197d3a702956050bc09d98133702531c60738bd071724e2d51c5873ab90756a4eac51d56b3aa9079624f2b51e54b3ca5879424faa51f52b3ea187d3b4fa652050b409d881335025720486b8bcf71722e2d4dc58ab8acf756a2eac4dd56abaa97754a2f2b4de54abca5779432f274df52abea177d3b2fa66df4aac09d7813330256e048ec08ce71720e2d49c58a38ad671520eac49d56a3aa96754b0ea849e54a3ca5679430f2769e4ca3ea167d3b0fa669f4ae3e916813310256a048e408de8111ee2d45c589b8ad57152ee2945d569baa95754aeea865d4e9bca557942ef2765e4cdbc9557d3aefa665f4adbe91d7d1af02566048dc08dd8113f021
private theorem e21 : Cached.points 2 21 = p21 := by decide +kernel
private theorem v21 : p21.all Quick.check = true := by decide +kernel
private theorem c21 : CoreScan.checkConeAt 2 Quick.check (21 : Fin 128) = true := by
  rw [← Cached.all_points, e21]
  exact v21
private def p22 : List Vec := decodePoints 80 0x9f60f368265c85c980d9b3172e2364bc7c76919701f25c463b09c551592d271d6562a4bc33999f5113662a5c464978e9b2192e03a4b884761296f2125a4a3aca4549692c291d45a2a0c4331a9f4133642e5c06c970f9b11b2de3e4b48c759396e232584e3a8ac541792b2b1d25e29ccc329b9f315362325bc7496909b01d2dc424b094751496d25256523a4b4539892a2d1d062298d4321c9f217360365b87c96119af1f2da464ac9c749596c27254563a0bc53199292f1ce66294dc319d
private theorem e22 : Cached.points 2 22 = p22 := by decide +kernel
private theorem v22 : p22.all Quick.check = true := by decide +kernel
private theorem c22 : CoreScan.checkConeAt 2 Quick.check (22 : Fin 128) = true := by
  rw [← Cached.all_points, e22]
  exact v22
private def p23 : List Vec := decodePoints 72 0x6b124d604dabca357156ad2cd585dbc09b77946ee2adda59bb0bb759872f28e5c55cb4b3961772b30e5465db8abb69676c2eed661da8cbb49a6ee28dda55bb0b375976ea30dd265cb4ab961672b2ee5461ca4cb941a76c2ced65dda8c3b49976834ece6deacbbd5187a932f5069e9cdbd31c72b2ce545dca4c3941972734e4c6dda8bbb49876832ece69d98dbb29c7a930f5065e9cd3d31b7a538f4875fa0cbf39a7e636fca71f90ebf19e
private theorem e23 : Cached.points 2 23 = p23 := by decide +kernel
private theorem v23 : p23.all Quick.check = true := by decide +kernel
private theorem c23 : CoreScan.checkConeAt 2 Quick.check (23 : Fin 128) = true := by
  rw [← Cached.all_points, e23]
  exact v23
private def p24 : List Vec := decodePoints 54 0x23c51c78228ef4315c8e2b514562186b470d48a1a50c78238ef451dc862b51c56228ab430d48e1a51434218ef471dc8a3b50c56238ab45154861a51c3422867431dc8e3b51476218ab471548a2a50c3423867450cc863b51c76228eb431548e2a5145421867470cc8a1950c76238eb451d4862a51c54228a7430cc8e195143221
private theorem e24 : Cached.points 2 24 = p24 := by decide +kernel
private theorem v24 : p24.all Quick.check = true := by decide +kernel
private theorem c24 : CoreScan.checkConeAt 2 Quick.check (24 : Fin 128) = true := by
  rw [← Cached.all_points, e24]
  exact v24
private def p25 : List Vec := decodePoints 80 0x7743aee479dc0fbb7207b13af5e79eb4fbd5a07ee3afd879fa8fbf42082b3b0527a09cfc12a07733aee279dbcfbb6a07b03af5c79eb0fbd5207ed3afd679fa4fbf3a082a3b0507a098fc12207723aee079db8fbb6207af3af5a79eacfbd4a07ec3afd479fa0fbf3208293b04e7a094fc11a07713aede79db4fbb5a07ae3af5879ea8fbd4207eb3afd279f9cfbf2a08283b04c7a090fc11207703aedc79db0fbb5207ad3af5679ea4fbd3a07ea3afd079f98fbf2208273b04a7a08cfc10a0
private theorem e25 : Cached.points 2 25 = p25 := by decide +kernel
private theorem v25 : p25.all Quick.check = true := by decide +kernel
private theorem c25 : CoreScan.checkConeAt 2 Quick.check (25 : Fin 128) = true := by
  rw [← Cached.all_points, e25]
  exact v25
private def p26 : List Vec := decodePoints 120 0x7241eec841e908bf21282426e4645d8c93d1937e32904655c889bb1147a22afc45a088bb90957612cf425df84c4109972420ec845e9093f21382428e4649d8c9bd1947e32b04659c88a3b1157a22cfc45e088c390967612ef4261f84cc109a72422ec849e909bf2148242ae464dd8ca3d1957e32d0465dc88abb1167a22efc462088cb909776130f4265f84d4109b72424ec84de90a3f2158242ce4651d8cabd1967e32f04661c88b3b1177a230fc466088d3909876132f4269f84dc109c72426ec851e90abf2168242ee4655d8cb3d1977e33104665c88bbb1187a232fc46a088db909976134f426df84e4109d72428ec855e90b3f21782430e4659d8cbbd1987e33304669c88c3b1197a234fc46e088e3909a76136f4271f84ec109e
private theorem e26 : Cached.points 2 26 = p26 := by decide +kernel
private theorem v26 : p26.all Quick.check = true := by decide +kernel
private theorem c26 : CoreScan.checkConeAt 2 Quick.check (26 : Fin 128) = true := by
  rw [← Cached.all_points, e26]
  exact v26
private def p27 : List Vec := decodePoints 80 0x67248ce2919c12337a466e48d5e91ab92356a46ac48d5691bb12375a46ea48dd291ba12394a472848e4e91c992392a46b146d608dabd1b57236ad46ddc8dbb51b76236eb46dd48dcad1b952372946e508dc9d1bb42376746ecc8dd951bb2236f044dde89bb91376a26ec44e5a89cb11395a272a44e5289da913b4a276844ece89d9913d3a27a644f4a89e9113d1a272f42e5c85cb50b962172b42ed885dad0bb52176942ed085ea50bd4217a742f4c85e950bf3217e542fc885f8d0bf121
private theorem e27 : Cached.points 2 27 = p27 := by decide +kernel
private theorem v27 : p27.all Quick.check = true := by decide +kernel
private theorem c27 : CoreScan.checkConeAt 2 Quick.check (27 : Fin 128) = true := by
  rw [← Cached.all_points, e27]
  exact v27
private def p28 : List Vec := decodePoints 90 0x1cb13b95a672a4ae569dca93394a572a4ee5299ca12b94a77284ce4e95ca13b93a67264ae4e9dc993392a576b4ced495da523b5267694aed091da533b42576748ed099d9d2bb3247674cecc95d9523b3267654aec891ea92bd4a47a846f5295ea123d3a37a84af4e91e991bd3a57a648f4a8de992bd2a47a446f4a95e9123d1a37e948fd08df9d13f4247e746fcc89f9d23f3237e544fcc91f951bf2227e548fc88df8d13f2247e346fc48a0a11c13a28264304e8e0991412a18264704a8a0910c12a382445046860911c11a2822430468e0891410a1
private theorem e28 : Cached.points 2 28 = p28 := by decide +kernel
private theorem v28 : p28.all Quick.check = true := by decide +kernel
private theorem c28 : CoreScan.checkConeAt 2 Quick.check (28 : Fin 128) = true := by
  rw [← Cached.all_points, e28]
  exact v28
private def p29 : List Vec := decodePoints 60 0xc5a478348ef691dcd23b5a478368af6d15cda2b5b456368af710dce21b5c4363886b710dcda3b5b476368eb6d1d4da3b5c456388ab71154e22a5c4563a86b750d4ea1a5d4343a86b711d4e23a5c474388e7711d4ea2a5d4543a8a77514cea2a5e4343c867790ccf2195e4343a8e7751ccea395d4723a8e77914cf2295e4523c8a37914cfa195f4323e8637d0c4fa1
private theorem e29 : Cached.points 2 29 = p29 := by decide +kernel
private theorem v29 : p29.all Quick.check = true := by decide +kernel
private theorem c29 : CoreScan.checkConeAt 2 Quick.check (29 : Fin 128) = true := by
  rw [← Cached.all_points, e29]
  exact v29
private def p30 : List Vec := decodePoints 108 0x9f327362565bcbc96999f12935e5a5b4c4959a9ef2b35a5e5accc949b9b1292de5a4b4c4759a9af2b2da5e4accc749b9ad2d2d6624a4d4739c96f2b25a5e3accc549b96d2d256623a4d4539c96b2f2526639cdc529d92d2d1d6622a4d4339c92b2f1d26629cdc329d929311ce6a294e4319ea36233e84e6c8acb81792e334684a7c8a4d81696e312586a8c89cf8159ae2f2d8664a8dcfa129b2292e05a4b8c4761a9f227360565b8bc96198ea373e0526b8b4b61892a351d0726c89cb81592e2f1d8662a8dcd81496e2d258623a8d4541c9ae2b2d85e4a8cc741b8a63b2e0524b8b476188aa350d0725b8ac96178ea331506e198ecb61692a311d06a298e4321e
private theorem e30 : Cached.points 2 30 = p30 := by decide +kernel
private theorem v30 : p30.all Quick.check = true := by decide +kernel
private theorem c30 : CoreScan.checkConeAt 2 Quick.check (30 : Fin 128) = true := by
  rw [← Cached.all_points, e30]
  exact v30
private def p31 : List Vec := decodePoints 80 0x933332626a4bcdc969c932332606a4b8dc961c9313325e6a4b4dc959c9303325c6a4b0dc951c92f3325a6a4acdc949c8f1351de6e3b4e4759d8f0351dc6e3b0e4751d8ef351da6e3ace4749d8ee351d86e3a8e4741d8ed351d66e3a4e4739d8af3715a722acec549e8ae37158722a8ec541e8ad37156722a4ec539e8ac37154722a0ec531e8ab371527229cec529e86d390d6761a4f4339f86c390d4761a0f4331f86b390d27619cf4329f86a390d076198f4321f869390ce76194f4319f
private theorem e31 : Cached.points 2 31 = p31 := by decide +kernel
private theorem v31 : p31.all Quick.check = true := by decide +kernel
private theorem c31 : CoreScan.checkConeAt 2 Quick.check (31 : Fin 128) = true := by
  rw [← Cached.all_points, e31]
  exact v31
private def p32 : List Vec := decodePoints 90 0x27d8e4fa9c9f4393e6727c8e4f89c9b339364726c4e4d81c9af3935c725c0e4b79c96e392da725b0e4b59c9b43b366766c8ecd89d9b03b35e765c4ecb81d96f3b2dc765b4ecb61d92e3b25a764b0ec959d92a3b252765c8f4b89e9703d2de7a5b8f4b69e92f3d25c7a4b4f4961e92b3d2547a3b0f4759e8ea3d1d27a3a0f4739e9303f25e7e4b8fc969f92c3f2567e3b4fc761f8eb3f1d47e3a4fc741f8aa3f1527e2a0fc539f8a63f14a7e3b90476a08ec411d6823a90474a08ab41154822a50454208a74114c821a10433a0866410ca821910431a0
private theorem e32 : Cached.points 2 32 = p32 := by decide +kernel
private theorem v32 : p32.all Quick.check = true := by decide +kernel
private theorem c32 : CoreScan.checkConeAt 2 Quick.check (32 : Fin 128) = true := by
  rw [← Cached.all_points, e32]
  exact v32
private def p33 : List Vec := decodePoints 80 0x3a75e7ceb909d6a33ac4a7567ccb90996a332c4a6569cca90956a32ac4a5569caa94954a322c4a4569c8a94914ab2284665a94cb13995a932a5665294ab13955a92aa56552b4aa13915a922a56452b48a17913a91aa56352b46a178d3b11a652556acaa96954af2a86254eac8a96914af2286244ecc89968d4af1a86234ecc699a8d2af1286224ecc499a892b71245e452c48a19913b52266e44ac46a198d3b51a66e34ae46919893b51266e24ae4491d891b50a66e14ae4291d851bd0a2
private theorem e33 : Cached.points 2 33 = p33 := by decide +kernel
private theorem v33 : p33.all Quick.check = true := by decide +kernel
private theorem c33 : CoreScan.checkConeAt 2 Quick.check (33 : Fin 128) = true := by
  rw [← Cached.all_points, e33]
  exact v33
private def p34 : List Vec := decodePoints 75 0x546bcc8d71d1ad42358946acb8d71b1ad3e3588c6ad38d5191ad3a358846ad28d5291a9363587c6ad18d5271a956350746ad08d5251a952350b469cd8969f12c462569c4a958949d12c42256944a94894ad1283e2568c4a93894ab1285e24e844a92894a91285a24ec44991894a71285624ebc4999892a10ab4a154a42a56854310a7461549c2a558542f0a76614c942a548542d0a76214cd429538542b0a75e14ccc295b852290a75a14cc4295a852390a3
private theorem e34 : Cached.points 2 34 = p34 := by decide +kernel
private theorem v34 : p34.all Quick.check = true := by decide +kernel
private theorem c34 : CoreScan.checkConeAt 2 Quick.check (34 : Fin 128) = true := by
  rw [← Cached.all_points, e34]
  exact v34
private def p35 : List Vec := decodePoints 72 0x98f3b2a476454ecc81d9533b22c76644ecaa1d9173b32476554ec8c1d9933b2ac76464ecca1d9573b23476540f4899e8d63d2a27a450f46b9e9523d22a7a360f4a99e9163d1b27a550f48b9e8da3d2aa7a460f46d9e9113f1a87e25cfc891f8d53f1307e44cfc6b1f8993f2287e35cfc4d1f9153f1b07e26cfc8b1f8d93f1387e349044aa0858411a682259042ca08d44112e82169046aa0898410b682359044ca085c411ae82269042ea0
private theorem e35 : Cached.points 2 35 = p35 := by decide +kernel
private theorem v35 : p35.all Quick.check = true := by decide +kernel
private theorem c35 : CoreScan.checkConeAt 2 Quick.check (35 : Fin 128) = true := by
  rw [← Cached.all_points, e35]
  exact v35
private def p36 : List Vec := decodePoints 72 0xd1d259ba4f274a62e95c1d2d7ba5f2749e2e94c1d2b7ba5ae74bdae98c1d297ba56e74b5ae97b1d315ba67178a60f15bde2d73c5ed78c58f19bde2b73c5ad78bd8f18ade3353c6ad78b58f17ade3153c66978d50f1bb9f2d6be5ec7cc56f99a9f354be6ec7cbd6f98a9f334be6a87cdcef9ca9f314be6687cd4ef9b99f392be76b80c55019a60354406e780e4d01da60334406a780dcd01c9603b2407a780d4d01b9603924076380f4501f
private theorem e36 : Cached.points 2 36 = p36 := by decide +kernel
private theorem v36 : p36.all Quick.check = true := by decide +kernel
private theorem c36 : CoreScan.checkConeAt 2 Quick.check (36 : Fin 128) = true := by
  rw [← Cached.all_points, e36]
  exact v36
private def p37 : List Vec := decodePoints 90 0x369ce6b39cd27399ce7329ce6339cd263b9cc77298ee331dc263b7cc77294f6329ec253d7ca7ae94f5b29ec243f7c87ee90fdb21fb243f5c87ee8d05b1a0b23415c682a8d0531a0ce63994c73198e6131cbe63974c73194ee129dbe53b74a76d94ed929dbe43d7487ad90f5921eae43d5487ad8cfd919fae33f5467e98cfd119fae241544829890511209e24134483094e5f29cba5396ca72c94e5729cba43b6c876c90ed721daa43b4c876c8cf5719eaa33d4c67a88cf4f19eaa23f4c47e888fcf11f9a23f2c47e88504f0a09a1412c2824850470a0
private theorem e37 : Cached.points 2 37 = p37 := by decide +kernel
private theorem v37 : p37.all Quick.check = true := by decide +kernel
private theorem c37 : CoreScan.checkConeAt 2 Quick.check (37 : Fin 128) = true := by
  rw [← Cached.all_points, e37]
  exact v37
private def p38 : List Vec := decodePoints 72 0xca3498c68f08d15f1a1c63498468ef8d15d1a1c23497c68ee8d15b1a1be3497468ed8d1591a1ba3496c68ec8d1571a1b63496468eb8d1551a1be2497448ed89159121ba2496c48ec89157121b62496448eb89155121b22495c48ea89153121ae2495448e989151121aa2494c48e88914f121b21495c28ea851530a1ae1495428e9851510a1aa1494c28e88514f0a1a61494428e78514d0a1a21493c28e68514b0a19e1493428e5851490a1
private theorem e38 : Cached.points 2 38 = p38 := by decide +kernel
private theorem v38 : p38.all Quick.check = true := by decide +kernel
private theorem c38 : CoreScan.checkConeAt 2 Quick.check (38 : Fin 128) = true := by
  rw [← Cached.all_points, e38]
  exact v38
private def p39 : List Vec := decodePoints 189 0x246a54ce4aa1e955412ac8a54d04aa22955492ac9a55d44aa26955512acaa55d64ac2e955411ac8a35d246c268d9511ac9a35d446c2a8d9591b4ba35d646c2e8d9611b4ca36da46c26859510b4aa16d642e2e859590b4ba16d842e3285d690b4ca16da42e3685d710bcea148c4a99a954392aa7a54cf4aa20955452ac9255124aaa6956512aeaa55554ab2c9575d2b0c2554f46b208d7451b092359246ba68d8511b2aa35d546c2c8d95d1b4c2361846cb28da691b6da361242ca685a510b6aa165542d2c85b5d0b8c2169842db285c690bada16db42e3885d750bcf2144c4c91a993393287a648f4c9a09944532a9264d24ca269955132caa650f48aa09164522e92455248b2691751230aa459548bac9185d232c245d244c2689951134aa261544cac89a5d136c2265844d3289b69138da240a4c896992313266a650e4c89a992393267a65104caa2992413268a65124caa6996513269a65144caaa9965932eba64cd48a1c9153d22c8245d148a209154522c9245d348c289154d22ca245d548c2c9195d22cb245d748c3091965234d2459044ba2898491329a269444ba689851132aa269644dae89859132ba269844db289c69132ca269a44db689c7113aea2
private theorem e39 : Cached.points 2 39 = p39 := by decide +kernel
private theorem v39 : p39.all Quick.check = true := by decide +kernel
private theorem c39 : CoreScan.checkConeAt 2 Quick.check (39 : Fin 128) = true := by
  rw [← Cached.all_points, e39]
  exact v39
private def p40 : List Vec := decodePoints 172 0x48a5299aa54414a662850f50aa4a14393aa8a75944eaa09964d32eb2654d4eb209d74d3ac7a65d24cc2a997452b0a256574ac2691959234ca46104aca695a592b292469548db091a511b6ba371a46dac89c6513ae2248952998a543d4a65a850e50aa2a14353aa8275934ea9e9964932eaa654c4eb1e9d7493ac7265d14cc28997412b09a56564ac2491955234c2460f4aca495a552b28a469448dae91a4d1b6b2371946daa89c6113ada24ca50a1aa154142862754f4eb249d53932c8a65d44cb209574d2b0b2558d4cba09984d32e7a56124acaa95845232a2469748ca68da591b6ca365048d2691b592349236d546e308db51138ba275a44e2c85d650bce2140654892a92315267aa44852916a53394a88a948a5099aa144142a9a84cc4ea1e9d5493acaa74c950a18a153d42c92850b4ea9c9d6453aea2754d4cb209974d330b2658f4aba4958552b2c2558c4cb9e99849332aa65ce4ac22959512b4ba561048ca691a59236ca465246d2a8db611b8da364f48d2491b55238c2469146da88dc5d1bad236d344e2c89d6513ce2271542eb085e6d0bef21
private theorem e40 : Cached.points 2 40 = p40 := by decide +kernel
private theorem v40 : p40.all Quick.check = true := by decide +kernel
private theorem c40 : CoreScan.checkConeAt 2 Quick.check (40 : Fin 128) = true := by
  rw [← Cached.all_points, e40]
  exact v40
private def p41 : List Vec := decodePoints 189 0x69703c6d0f7582ebac7e7685c2c136d636aa88e5607beb176543e9a49e3589baa1b5d2468a0ae3587baa175d23e8a09e1509b691b5504679cadf48bb281f4ce4e698bdd40dae72344c56594cdd40bae71f44c4e594bdb38daa6233ca56490cd930fa65273485e38cdd7291a242b2c666288ee7704c2d116d8332b435f60ab2b1d8d822eac657510c2b156d43aaa495f50cb29214d0530ac45b50caa9217d42aca4753412ba9195d04289ca5b40eaa7253cc5ac9c8533149a5316d032a9c84f314b271d4cc4a694b57310a25292c862a9494f216923354c85268cc4711cd2f078dc1eeb45e7705c2d136d8372b43df60bb2b1f8d826eac6d7511c6c0f7562eba87e1589b6a1b55246fa85d948fa682775236ba08d1395ba9175d03e89c9db40daa7233cc56c9c7d33139a52f5cc46894acb219db0019de130b845b68cd6f0595c1afb455960ed2e098da22eb0657590ced0d8582adac755512cac117d632ca8853494ced0985822dac655510cac0d7d62aca8753492c6b1175432ba4851414c2a156d23aaa094f396be9196504299ca4d318c2a116d232aa084f394be9156503a99c94d316ba8195ce42898a4b298b671d54c4a794b4921ab26214ca52690c4719c
private theorem e41 : Cached.points 2 41 = p41 := by decide +kernel
private theorem v41 : p41.all Quick.check = true := by decide +kernel
private theorem c41 : CoreScan.checkConeAt 2 Quick.check (41 : Fin 128) = true := by
  rw [← Cached.all_points, e41]
  exact v41
private def p42 : List Vec := decodePoints 172 0xdae0ba5a1f2b04e158bced138d82efac6db50fc2c1b7563eca88d5493ceb138d42efa46db40fc2a1b7523eca08d5393b69235d04e99cacf317c281b74e3ec988d5293b67235cc4e994acf217aa62b44a5e690cc919bdee09ada1b3b046358ad2d119582b0ac65d50ec6c197d63ada8857492d2b119542b0a465d40ec6a197d23ada0857392ba9216504aa9ca51316c68197ce3ad98857292ba72164c4aa94a51216ae6294ca5a790c4b19adad0ba581f2ac4e150bcec138d62efa86db48fc2b1b7543eca48d5413cea138d22efa06db38fc291b7503ec9c8d5313b68235ce4e998acf297c271b74c3ec948d5213b66235ca4e990acf197aa52b4485e68ccc911beb001c5e0b6b8269686def09adc1b3b446360ad2e1195a2b0b065d58ec6d197d83adac857512ded09ad81b3ac46350ad2c119562b0a865d48ec6b197d43ada4857412baa216524aaa0a51396d2a119522b0a065d38ec69197d03ad9c857312ba82164e4aa98a51296ae7294cc5a794c4b21ac67197cc3ad94857212ba62164a4aa90a51196ae5294c85a78cc4b11aa24313466a488e4509e
private theorem e42 : Cached.points 2 42 = p42 := by decide +kernel
private theorem v42 : p42.all Quick.check = true := by decide +kernel
private theorem c42 : CoreScan.checkConeAt 2 Quick.check (42 : Fin 128) = true := by
  rw [← Cached.all_points, e42]
  exact v42
private def p43 : List Vec := decodePoints 162 0x2ecc25b906b31115e02aabc65b808b2f155dc32ab4753610b2d195d83aaac853512a29295e022abc55370ca2d1d3d842ab465360ea2b213d44a6a4a53510a29253d05269cb4b318a2d193d83a6ac84b512929293d4426a494b4149272d1cc6269ca4b316925311c86a28ce5da03b730b6641ebc44db887b30135de2eab86d970baed1b5583e9ac8d7887ab0134de2e8b86d570ba6d1b4583e7ac8d358fa2a233d24e6a0ad170b9ed1b3583e5ac8cf58f9aa232d24e4a0acd4139672b24c5e394cdfa03bb30b6e41ecc44dd887b701365e2ebb86db70bb2d1b5d83eaac8d9887af01355e2e9b86d770baad1b4d83e8ac8d558fa6a234524e7a0ad370ba2d1b3d83e6ac8d158f9ea233524e5a0acf4139a72b2cc5e494ce1b00bf50576812dcc359908bf3097641adc445980aaef1976022dbc55970caed1d55842dcc259906af1115602a9bc659808aef1555c329b4751610aed195583a9ac8515129e929560229bc55170c9ed1d358429b465160e9eb213544a5a4a515109e9253505259cb49318
private theorem e43 : Cached.points 2 43 = p43 := by decide +kernel
private theorem v43 : p43.all Quick.check = true := by decide +kernel
private theorem c43 : CoreScan.checkConeAt 2 Quick.check (43 : Fin 128) = true := by
  rw [← Cached.all_points, e43]
  exact v43
private def p44 : List Vec := decodePoints 172 0xbb60b6e626cc06dba07b31175dc3ecc84d778daac235e02eab47d3513af313560369b48d588ba6e1f4564e9bc6d16119e92b45a3e7a89cd397a301b3da466a8acf70f9ab272d05e6b08cb495926332d44e49cbc721bbb7096e822cc465ba86b32155de3accc45780caad215e22aab8753592af411562329b885590aa6f1d4584a9c06516909ea2945c3a7ac94d416a31193dc426aca4f78e9ac252d25a6b484b514927312d64a4a0b4729ab760b66626bc06d9a07af11755c3ebc84d578da6c235602e9b47d1513ab3134e0368b48d388ba2e1f3d64e8bc6cf6119a92b3da3e6a89cb3979f01b35a465a8acd70f96b272505e5b08c94958e6332544e39cbc521bc3a017ee12ed045b88cbf80576a1adc855978ebb6096e622cc0657690b740d6622abb8755592b770966822bc4655710b350d5e42aabc753612af311560329b4851514ab1154dc3a8ac94f416ab4114e2328b884f594a721545e3a7b094d496a30193da426a8a4b3989ee1d3564a5a0b4929a9f11935c425aca494189af1d2d84a4a4b4731a96d212545239cc4521c92b251d05a294d4311e
private theorem e44 : Cached.points 2 44 = p44 := by decide +kernel
private theorem v44 : p44.all Quick.check = true := by decide +kernel
private theorem c44 : CoreScan.checkConeAt 2 Quick.check (44 : Fin 128) = true := by
  rw [← Cached.all_points, e44]
  exact v44
private def p45 : List Vec := decodePoints 100 0xdb20fae2234c04e778acae17a62273c056578bc6e1985a372c05e378cc2e1b7da3aeb07e178dbee1d75a3edb0859591bae1f6da42cb08d7592aaa279de2f2b866368dc2c1d7d63f1b86e168ebec1f75642da88df68fbac216d646ca8957493b6c236564aba89d5494a682b5d64eaa8a53495a282d3ce5f0b07df590baa236d24aca09dd591b6a256524eba0a55395b2a275d252aa0ad3396a262f552569a0b513979e63134a668a0bcf3989a6332ca6a490ddb493b28295ce56a98b53297ae82b54e5a998bd12989e4334ce5e898c4f2999a4352c66e798ccd29a9643724672388ecb29b924391c676288f4309f
private theorem e45 : Cached.points 2 45 = p45 := by decide +kernel
private theorem v45 : p45.all Quick.check = true := by decide +kernel
private theorem c45 : CoreScan.checkConeAt 2 Quick.check (45 : Fin 128) = true := by
  rw [← Cached.all_points, e45]
  exact v45
private def p46 : List Vec := decodePoints 196 0x5d136c286d95cdb4d1b61236caa6da60db6d9b65336d2c6db64db8e1b69436dae6dc68dbae9b6123acaa75a60eb6d9d6533ad2c75b64eb8e1d6943adae75c68ebae9d6d53ae3075d6cebcf1d6533ed2c7db64fb8e1f6943edae7dc68fbae9f6d53ee307dd6cfbcf1f7163eeb27de70fbef9f5d236c2a6d960db099b65636d326d950db4b9b6da36d2a6db60db8d9b6133acac75a64eb2a1d6973adb475a54eb6c1d71b3adac75c64ebae1d6543ed2e7db68fb4a9f6d83ee367db58fb8c9f75c3ee2e7dd68fbce9f5d234c2a69960d3099a65634d3269950d34b9a6da34d2a69b60d38d9a61338cac71a64e32a1c69738db471a54e36c1c71b38dac71c64e3ae1c6543cd2e79b68f34a9e6d83ce3679b58f38c9e75c3ce2e79d68f3ce9e69540db081c6d036b2071940eb881c5d03ad2079d40eb081e6d03ef2059034ba669858d32c9a5d134c286995cd34d1a61234caa69a60d36d9a65334d2c69b64d38e1a5d138c287195ce34d1c61238caa71a60e36d9c65338d2c71b64e38e1c69438dae71c68e3ae9c6123ccaa79a60f36d9e6533cd2c79b64f38e1e6943cdae79c68f3ae9e6d53ce3079d6cf3cf1e65340d2c81b65038e2069440dae81c6903aea06d540e3081d6d03cf2071640eb281e7103efa0
private theorem e46 : Cached.points 2 46 = p46 := by decide +kernel
private theorem v46 : p46.all Quick.check = true := by decide +kernel
private theorem c46 : CoreScan.checkConeAt 2 Quick.check (46 : Fin 128) = true := by
  rw [← Cached.all_points, e46]
  exact v46
private def p47 : List Vec := decodePoints 177 0x369976d430daa65b58d38b1771730e3065c64d3ac9775a30eb665d70d38a1971534e2c6dc5ce3ab9975834eb26dd68e3cd1979b34f386de74e3aa9b75638eae75d60f3cc1b79938f3475e6cf3ed9b7dc38fba75f78f369176d330da865b54d36b1b7152ee2c61c5ccb8c1a71936eb05dd64c3ad1975b34eb86dc4ccb8a1a71536e2c71c5cebab1975734eb06dd64e3ad1d79932f3469e6cdbce1c79d3aea86dd54e3ab1d7573ceb07de5cdbcc1c7993af3479e6cfbed1b7db38fb875f74f3ef1f6d230da665b50d36a9b71530e2c65c5cd38c1b75830eb265d68d3ad9b71334e286dc54e38b1d75634eae6dd60e3ac9d79934f346de6ce3ce1d75438eaa75d58f3ab9f79738f3075e64f3cd1f7da38fb675f70f3ee9f6902cd225da48c3499969434da659b50bb6a986d632dae69c58b38b9771830e3265c68d368986d232da669b50db6a9c71430e2a65c58d38b9b71838eae61d60cbac9a75a36eb671c48d3899b71438e2a75c58f3aa9a75636eae71d60ebac9e79834f326de68e3cd9d79c3cea671d50ebaa9e7563eeae81e58e3cb9d7983cf327de6903ec9c7da3afb679f70fbeea0
private theorem e47 : Cached.points 2 47 = p47 := by decide +kernel
private theorem v47 : p47.all Quick.check = true := by decide +kernel
private theorem c47 : CoreScan.checkConeAt 2 Quick.check (47 : Fin 128) = true := by
  rw [← Cached.all_points, e47]
  exact v47
private def p48 : List Vec := decodePoints 162 0xd4929c9a53d44a82a951592a0aa34564692e8d3611a8ca34d842a32855690acda15dc42826951512a4aa54d64aa2e953591a8ba355846b328d7691acca15da42c36859710b4ea14d44aa2a955592acba55d84ab2e8d7611b0ca365a46d368d9690b4da16dc42e3a85d790988a63524c72698f5131ea24415488ac9125d224ba24d844a328956911e9264134c8a899255324aa44d648a2e9156122ac2259944bb48986d1249a64d44ca2a9955932ab2459748bb091865230ca265a44d3689b711189253534a72894f5529eaa3416468ae8d2611a4c214d942a348556d09e9a54144a8aa952592a4b234d746a308d5651aaca159a42bb6858710a4a254d54aa2c9555d2aaba359846bb28d8691b0d2165b42d3885b750948262d14c62498d4d31ca263534872890f55220b244574882c8915d124c224d944a3488d4531c9263d34c82899155320a244554892c9135d228c244d744a308956512cd225db448249914d324a264d54ca2c99355228b2455748b309176522cc225d944c348996d134e22
private theorem e48 : Cached.points 2 48 = p48 := by decide +kernel
private theorem v48 : p48.all Quick.check = true := by decide +kernel
private theorem c48 : CoreScan.checkConeAt 2 Quick.check (48 : Fin 128) = true := by
  rw [← Cached.all_points, e48]
  exact v48
private def p49 : List Vec := decodePoints 172 0x293506ac99065218a273d74a9348ce55322c2451b4482c953651ace213545082e9936921eaa74984aab68d159328ca45dc449ae956691b2ea1415509b09966d224b275594ac388d45d32ed2469d44b309596d1b8f212525262a9cf612969a83964c8b290d513a0ba54da467aa9926122ada2313527ac9d26529ca284574ca34910553a6c2559b4692c99565230e223d45292e9d5692a2aa85184cbb6913593acca565c46aae99869236ea2292526aa9d0612989a83d64c93290e513a2ba551a4682a9936122cda23535282c9d36529ea284974cab4911553a8c255db469ac99665232e22414529ae9d6692a4aa85584cc36914593aeca569c46b2e99969238ea2190544a6a0c5931eca4211525a89ce5d2a2d23292506aa99061226da23134e7ac952651aae2125154628a0f5d324d242d25272a9d1612a8da33535082c9936522ce223d44e92e955691b0ea1312547aaa126132ada4393528ac9d4652aee23414509ae99669232ea24954eab09586d1b6f213d35492ca1565330e2445452a2e9d7692b4ea34d550b309996d238f225564ec3295b711bcfa1
private theorem e49 : Cached.points 2 49 = p49 := by decide +kernel
private theorem v49 : p49.all Quick.check = true := by decide +kernel
private theorem c49 : CoreScan.checkConeAt 2 Quick.check (49 : Fin 128) = true := by
  rw [← Cached.all_points, e49]
  exact v49
private def p50 : List Vec := decodePoints 168 0x497349b071464f2ad204d834a3271568f2cda051934ab47166cf2ee2055a34b3671770f30ea055834b3271768f30da059934bb47186cf32e205da34c3671970f34ea061b34cb871a74f36f2061934cb471a6cf36e2065a34d3671b70f38ea069b34db871c74f3af206dc34e3a71d78f3cfa0497369b075464fa6c1b5193aab47d464daad1d59b3eab46d66ceaee1f55836b3275768facc9b5da3ac367d768db0d9d65c3ec366d970eb4e9f61936cb475a6cfb2d1b69b3adb87da6cdb6e1d71d3edb86dc74ebaf1f4573693075364fa4c1b4d93aa347d364da8d1d55b3ea346d56ceace1f51836ab275668faac9b59a3abb67d668daed9d61c3ebb66d870eb2e9f5d936c347596cfb0d1b65b3ad387d96cdb4e1d6dd3ed386db74eb8f1f416348ae71260f26ca04573493071364f28d20498349b271468f2ada04d934a347156cf2ce204d734a3071564f2cd2051834ab271668f2eda055934b347176cf30e2059a34bb671870f32ea059834bb271868f32da05d934c347196cf34e2061a34cb671a70f36ea065b34d3871b74f38f20
private theorem e50 : Cached.points 2 50 = p50 := by decide +kernel
private theorem v50 : p50.all Quick.check = true := by decide +kernel
private theorem c50 : CoreScan.checkConeAt 2 Quick.check (50 : Fin 128) = true := by
  rw [← Cached.all_points, e50]
  exact v50
private def p51 : List Vec := decodePoints 177 0x24d984db32a366956cda6e1a51c36ab871670ea8e9c55d3ab3a79774faae1859c32bb869870dace9a5dd36c3a71974eaef1c61e3acbc79a78fb0e9865d32d3a69b74db2f1a69e36dbc71c78eb4f9c6df3ae3e79d7cfa4d974db30a366556cd2cd9b4dc32a3869570dace1c5dc3aa3a6d574e2ce9d5dd3cc3a7d570bace185dc32c3869970dace995dd34c3a6d974e34e9d5de36c3c71978eb4f1e6de3ec3a5d974c34e996dd34e3a6d978cb4f1a6de36e3c71d78eb4f9b6df38e3e75d7cf3cf9f4db2ea366156ccacd9a51c32ab869670daee1c55d36b3a71774eb0e9e59c2ebb861870cb2e1a5dd32c3a69974db4e9c61e36cbc71a78eb6f1e65d2ed3a61b74cb8e9a69e32dbc69c78dbaf1c6df36e3e71d7cebcf9e41a2c8b45d268c26d1951a348b66126cca6d9a51b36ab671270d26e1b51c38ab875670f26e9c51d3aaba79674faeea04db2ca365d56cc2cd995db34a3861570cace1a5dc36c3871574d2ce9b5dd38c3a75974f2cf1c5de3ac3c79978fb4f2059c2cbb85d870c32e1969c34bba61874cb2e9a69d36dba71878d32f1b69e38dbc75c78f32f9c69f3adbe79c7cfbafa0
private theorem e51 : Cached.points 2 51 = p51 := by decide +kernel
private theorem v51 : p51.all Quick.check = true := by decide +kernel
private theorem c51 : CoreScan.checkConeAt 2 Quick.check (51 : Fin 128) = true := by
  rw [← Cached.all_points, e51]
  exact v51
private def p52 : List Vec := decodePoints 196 0x48d7899ce943dc2a83655070b22d9749a309b261368ca8c9a55836b2e4d070a22d9549a2c9b259368ba8c9855832b2e65660d2eb9b61638caa51368aa8c965582eb2e5d660c2eb9961634caa69958db4a9c6d43ae2644c7a91aed339ca87b750f72aa0dd645aae9335d26ac26cd9518b4aaf69562dacbdc5d6bac2b48f729a0dd445aaa9335526ab26cd7518b0aaf61562cacbda5d6b6c2b6d85ae32add694bcda74d26aa26cd5518acaaf59562bacbd85d6b2c2b6585ad32adb694b8da771b52eb89de752bef2348c7a99aed439caa7b754f72b20dd745ab09336126aca6cda518b6aaf4cf72a20dd545aac9335926aba6cd8518b2aaf65562d2cbdb5d6b8c2b5126aaa6cd6518aeaaf5d562c2cbd95d6b4c2b6985adb2adc694bada755562b2cbd75d6b0c2b6185acb2ada694b6da76db52e389dd752bcf2340a80896f9231e266ba4cd78a1ce953dc2c83659070ba2d9849a329b265368d28c9b55838b2e44d7891ce933dc2883651070aa2d9649a2e9b25d368c28c9955834b2e69660daeb9c6163acaa490709a2d9449a2a9b255368b28c9755830b2e61660caeb9a61636caa6d958e34a9d6d43ce264d368a28c955582cb2e59660baeb9861632caa65958d34a9b6d438e2671c50eba99e7923efa2
private theorem e52 : Cached.points 2 52 = p52 := by decide +kernel
private theorem v52 : p52.all Quick.check = true := by decide +kernel
private theorem c52 : CoreScan.checkConeAt 2 Quick.check (52 : Fin 128) = true := by
  rw [← Cached.all_points, e52]
  exact v52
private def p53 : List Vec := decodePoints 162 0x1329dac6b765066a18e573dab493154e6ec22cdb517ac83565362e2cb5435bae8336935ea9ed58498b6aad59166ca8bdc5d5ae9b16965aeb2a55419b09af6d656b24c59556b8c295d45ed2eadd693b0b2d6d952f3895225e2a63860f68996e9639b328b250d70ba0d1a4d82a7b661264daab9645a32a3071758998e163da3293050e6cba2c9a5172a83461360dacb1649932aae71854ba8c1a5d63ad2850f68ba4c1a5562a8b26145cdaea964d832b2c71950baab9a6153ada661758db4a1e7522453b54d6ec20cd331cac7b565262a1cdd7459b4a2f5506ac26c5b596a66b759066ca6bd43daae9316955aaa2cd8517b6bab59362cacb5c654a88335d35ed2cad5498b0aad6d852b28bd95d5b8d275d65ad32a5d712a03404c978b18e1121f285ba5ce6c914f1535c308344cc74b1ed99499287385d168d28c1125e286385cf68916e9539b308b24cd70b20d194d8287b65d264d2ab9545a30a306d758918e153da309304ce6cb22c99517288345d360d2cb1549930aae6d854b28c195d638d28
private theorem e53 : Cached.points 2 53 = p53 := by decide +kernel
private theorem v53 : p53.all Quick.check = true := by decide +kernel
private theorem c53 : CoreScan.checkConeAt 2 Quick.check (53 : Fin 128) = true := by
  rw [← Cached.all_points, e53]
  exact v53
private def p54 : List Vec := decodePoints 156 0x6d276da6e5b51bb6ab57136ee28d5c559b8b3175466eaac5d597babad7156ee2cd5c5d9b8c3175666eaec5d617bacad7975ef30b5e655bcd2975866eb2c5d697badad7995ef34b5e6d5bce297da56fb6a5f713beea56d278da6e9b51c36ab671370e28d9c55a38b3275468eaac9d5983abae71570e2cd9c5da38c3275668eaec9d6183acae79760f30b9e6563cd2a75868eb2c9d6983adae79960f34b9e6d63ce2a7da58fb6a9f7143eea66d376da8e5b55bb6b357146ee2ad5c599b8bb175566eacc5d5d7bac2d7166ee2ed5c619b8cb175766eb0c5d657bad2d7985ef32b5e695bcda975966eb4c5d6d7bae2d79a5ef36b5e715bcea97db56fb8a5f753bef2569080d22f9a49e349ba6d178da4e9b4dc36a3671270e26d9c51a38ab26d378da8e9b55c36b3671470e2ad9c59a38bb275568eacc9d5d83ac2e71670e2ed9c61a38cb275768eb0c9d6583ad2e79860f32b9e6963cdaa75968eb4c9d6d83ae2e79a60f36b9e7163ceaa7db58fb8a9f7543ef26
private theorem e54 : Cached.points 2 54 = p54 := by decide +kernel
private theorem v54 : p54.all Quick.check = true := by decide +kernel
private theorem c54 : CoreScan.checkConeAt 2 Quick.check (54 : Fin 128) = true := by
  rw [← Cached.all_points, e54]
  exact v54
private def p55 : List Vec := decodePoints 189 0x2e93d61372ca8d584ddb2a3769566ca8e5a55ab6b316956edaccdc5d7b0ab96566ad2ec5959bb4bb36d85ed2ed5b618b8cad6d866e32bdd695b2c3569962db4b5a659b6d2f71b56db4c5c6d6bae2971b5eeb8ade753ae93c61370ca8d184dd32a3669564ca8e1a55a36b306956cdacc9c5d736b3471760eb0b1855c32b3469760cacd9a5d936c2e69768db0c1c65636c327195ceb4a9c6583ad2c79b50cb0d1a65836d2c69964db4b9c6d536d3071b58eb8a1c6d73ae2a79d4ceb8b1e7543ef245d17ac24e594dab093b6536ed28cd94dcb4a356d562d28ddb559b8b2f61472caad5a598b2ab769666daebda59ab6bb17185adaecdc617bacab6576ad30c5b656b4c336d95ee34adb658b8d2d75b52e34bdd6d5bce2769a62db6b5c714b6daf71c56eba9dc716baea979e4aebaade793befa359080ba2f1849c2e8be61274ca6d9849e329b869468ca6e9a51b36ab269470daad1c5982e9bc61470caad1851d32ab669664caae1a59a36bb06966cdaec9c61736bb471860eb2b1859c32bb469860caed9a61936cae69868db2c1c69636cb271a5ceb6a9c6983adac79c50cb2d1a69836dac69a64db6b9c71536db071c58ebaa1c7173aeaa79e4cebab1e7943efa4
private theorem e55 : Cached.points 2 55 = p55 := by decide +kernel
private theorem v55 : p55.all Quick.check = true := by decide +kernel
private theorem c55 : CoreScan.checkConeAt 2 Quick.check (55 : Fin 128) = true := by
  rw [← Cached.all_points, e55]
  exact v55
private def p56 : List Vec := decodePoints 96 0x74e72e9ee1d41bba8b67526aea6d1d3dbba8367516aea4d1d4d9baa327506aea2d1d499ba9b275462eaac1d459ba93275362ea8c1d557bab2e7916af24d1e4d9bca3279562f2cc1e499bc9b279462f2ac1e597bcbae79362f28c1e557bcb2e7975af30b1e517bcaae7965af2eb1e615bccaa7d462faac1f597bebae7d85afb2b1f557beb2e7d75afb0b1f655bed2a7d65afaeb1f615becaa7da52fb6a1f5d5bec2a7d952fb4a1f6d3bee268175b030b20655c0d2a81b53038a20615c0caa81a53036a20713c0ea681953034a206d3c0e2681d4b03c920693c0da681c4b03a920791c0fa2
private theorem e56 : Cached.points 2 56 = p56 := by decide +kernel
private theorem v56 : p56.all Quick.check = true := by decide +kernel
private theorem c56 : CoreScan.checkConeAt 2 Quick.check (56 : Fin 128) = true := by
  rw [← Cached.all_points, e56]
  exact v56
private def p57 : List Vec := decodePoints 128 0x64d5ad1eadb454b89a768f58da2a9c4d43aaa66d156e26a5d553bcba571354eaaa1e5d33eca464f58d22a9b4d438aa669156da6a5c553baba56d354e2aa1d5d33cca471552eae9de652beda365156d26a5b553b8ba569354daaa1c5d33aca46d552e2e9dd652bcda371750eb299e6d23eea260a5ec98b5a395b682964c5cd1cb1b4153892868e5ada0adc494baa276d058e24a9d5143cb2671256ea8a5e593bec2560c5cc9cb1a4153692864e5ad20adb494b8a2769058da4a9c5143ab266d256e28a5d593bcc2571454eaca1e6133ed2460e5aca0ada494b6a2765058d24a9b51438b2669256da8a5c593bac256d454e2ca1d6133cd2471652eb09de692bee2361058ca4a9a51436b2665256d28a5b593b8c2569454daca1c6133ad246d652e309dd692bce2371850eb499e7123ef22
private theorem e57 : Cached.points 2 57 = p57 := by decide +kernel
private theorem v57 : p57.all Quick.check = true := by decide +kernel
private theorem c57 : CoreScan.checkConeAt 2 Quick.check (57 : Fin 128) = true := by
  rw [← Cached.all_points, e57]
  exact v57
private def p58 : List Vec := decodePoints 100 0x91c6323abe4796c8fab920531b8c2375746f2c8df551c0a22717c4ead89e5713ea62813c2e2e85d590bcaa17d44302691c6123aba479648faa920511b8be3756c6f2b8df531c09e271744eac89e5513ea2281342e2d85d570bca617d3c302591c5f23ab64795c8fa99204f1b8ba375646f2a8df511c09a2716c4eab89e5313e9e2812c2e2c85d550bca217d34302491c5d23ab2479548fa89204d1b8b63755c6f298df4f1c096271644eaa89e5113e9a281242e2b85d530bc9e17d2c302391c5b23aae4794c8fa79204b1b8b2375546f288df4d1c0922715c4ea989e4f13e962811c2e2a85d510bc9a17d243022
private theorem e58 : Cached.points 2 58 = p58 := by decide +kernel
private theorem v58 : p58.all Quick.check = true := by decide +kernel
private theorem c58 : CoreScan.checkConeAt 2 Quick.check (58 : Fin 128) = true := by
  rw [← Cached.all_points, e58]
  exact v58
private def p59 : List Vec := decodePoints 75 0x13c6be68d74b1ad923591c6ae6896cb12c922571c4aa2894cb0ab921551c2a62854430a79e35d346b658d6491ab8e355344b25895c912a8e253144a25855490a98e1511429e18534f1ad9a3592c6ae48d5471a99a2572c4aa4894c71288a24f2c2a64854470a78a14d0c29678d64d1ab96355246a638d44d12a96253244a23893c5126961512429e3853450a5861493c6ae68d54b1a9923511c69e6894cb1289224f1c49a2892cb0a79214d1c2962852430a3
private theorem e59 : Cached.points 2 59 = p59 := by decide +kernel
private theorem v59 : p59.all Quick.check = true := by decide +kernel
private theorem c59 : CoreScan.checkConeAt 2 Quick.check (59 : Fin 128) = true := by
  rw [← Cached.all_points, e59]
  exact v59
private def p60 : List Vec := decodePoints 120 0x2d3626a8c0f557a2b2e4d75a628c0e557a0b2e4975aa30b0d5579eb2e4575a9b0b156559cb2e4175a930b14655acd2a3d75a8b0b13655aad2a5db52830b12655a8d2a59b52c38a0d5179eaae4565a9aeb156159caae4165a92eb14615accaa3d65a8aeb13615aacaa5da5282eb12615a8caa59a52c36a11615a6caa55a52bb6a19713a4caa51a52b36a18713b4ea63d55a8acb135d5aac2a5d95282cb125d5a8c2a59952c34a115d5a6c2a55952bb4a196d3a4c2a51952b34a186d3b4e264d952ab4a176d3b2e266dd4aa34a166d3b0e2669d4ae3c911595a6baa55852bb2a19693a4baa51852b32a18693b4da64d852ab2a17693b2da66dc4aa32a16693b0da669c4ae3a915693aeda665c4adba91d791acda661c4ad3a91c791bcfa2
private theorem e60 : Cached.points 2 60 = p60 := by decide +kernel
private theorem v60 : p60.all Quick.check = true := by decide +kernel
private theorem c60 : CoreScan.checkConeAt 2 Quick.check (60 : Fin 128) = true := by
  rw [← Cached.all_points, e60]
  exact v60
private def p61 : List Vec := decodePoints 72 0x28e7259ee0c41b9a8b63926a7a6d0d45a9c9343d366828c91558a4b30414628aac12597a6bae5185aab2b0c3db9a8363916a7a4d104d9a2a323d266826c91518a4ab04d65ea2eb92557a6b2e5175aab0b16655aed2a3906a7a2d10499a29b2494629aac114d8a4a304d55ea2cb955d6acc2c5165aaaeb16615aecaa61a52cb6a10459a2932493629a8c14557aab2e4d45ea2ab95596acbac5d856c32a965d5aec2a61952cb4a1a6d3b6e26
private theorem e61 : Cached.points 2 61 = p61 := by decide +kernel
private theorem v61 : p61.all Quick.check = true := by decide +kernel
private theorem c61 : CoreScan.checkConeAt 2 Quick.check (61 : Fin 128) = true := by
  rw [← Cached.all_points, e61]
  exact v61
private def p62 : List Vec := decodePoints 72 0x3e63a84a79190fa51a04263a8ca79290fa71a04663a94a79390fa91a04a63a9ca79490fab1a04e63aa4a79590fad1a05263aaca79690faf1a04a53a9c87948cfab1204e53aa487958cfad1205253aac87968cfaf1205653ab487978cfb11205a53abc87988cfb31205e53ac487998cfb51205643ab4679788fb10a05a43abc679888fb30a05e43ac4679988fb50a06243acc679a88fb70a06643ad4679b88fb90a06a43adc679c88fbb0a0
private theorem e62 : Cached.points 2 62 = p62 := by decide +kernel
private theorem v62 : p62.all Quick.check = true := by decide +kernel
private theorem c62 : CoreScan.checkConeAt 2 Quick.check (62 : Fin 128) = true := by
  rw [← Cached.all_points, e62]
  exact v62
private def p63 : List Vec := decodePoints 84 0x9ae472d68e4a11cd6a296a4524e8a6b10cb4a1926432da8e4a91c73a396c452528a39914b5a1928431ca864b11c74a38a6472568a3a11452a292a431ce862910c75a38a8470ca8e3a91453a2864451d2862990c31a19f04735a8e5a91c93a39ef453588a5a51493229ee43356865a10c92a19af472d88e4a51c73239ae452d68a4a11472a29ad432d48649d0c722196e472568e3a11c52a396d452548a39d14522296c43252863990c51a192d471d48e29d1c322392c451d28a2991431a292b431d0862950c3121
private theorem e63 : Cached.points 2 63 = p63 := by decide +kernel
private theorem v63 : p63.all Quick.check = true := by decide +kernel
private theorem c63 : CoreScan.checkConeAt 2 Quick.check (63 : Fin 128) = true := by
  rw [← Cached.all_points, e63]
  exact v63
private def p64 : List Vec := decodePoints 81 0x4d4a89a84f34e9a5a134b3a59664924e924991c92a2968512ce9e5993493a69264b24a923992472a38e44524ea24993c92a68e64d1ca963912452a48a4471468a3994472a78e44d14a9a2912c51a4864490c68e18914f5299e9513d09e6a53cd4269a74b2d09659d24b3239a953350a269d3cb4279674d2cc9649d2c9324925472d0a659d44b3279274f24c9a4952c73258e5491c88e49d4c93289254f1cc9e3953472258a54b1489228d1c73298e5511c89e2953c52268a34b0c89618d243123
private theorem e64 : Cached.points 2 64 = p64 := by decide +kernel
private theorem v64 : p64.all Quick.check = true := by decide +kernel
private theorem c64 : CoreScan.checkConeAt 2 Quick.check (64 : Fin 128) = true := by
  rw [← Cached.all_points, e64]
  exact v64
private def p65 : List Vec := decodePoints 75 0x11e41e2bc5c360f8f11315c361ac8c780b8ad1f0d44e3bc6c56118692b1dc3e2ac9c34178f11115c321ac84780a8ad1d0d44a3bc645610869291dc3a2ac9434168ed211545219cc478098ad1b0d4463bc5c560f869271dc362ac8c34158ed1f1544e19cbc76118a92b0cc663bc54560e869251dc322ac8434148ed1d1544a19cb476108a9290cc623ac945416865351dc2e2ac7c34138ed1b1544619cac760f8a9270cc5e3ac8c5415865331d44e29cbc321b
private theorem e65 : Cached.points 2 65 = p65 := by decide +kernel
private theorem v65 : p65.all Quick.check = true := by decide +kernel
private theorem c65 : CoreScan.checkConeAt 2 Quick.check (65 : Fin 128) = true := by
  rw [← Cached.all_points, e65]
  exact v65
private def p66 : List Vec := decodePoints 100 0x76c20ed649da8a3b49676830f5645ea89bd4957a82ef4e65fa893f4947e82cfce61f98d414938282b04e5e098cc129b76b22ed44dda4abb41776732f5449ea4a3d4167a730f4c69fa49bf4157e72efcc65f94dc14148272d04c62094d4121c76a24ed251da0b3b39876634f524dea0abd3977a632f4a6dfa0a3f3967e630fca69f90e413958262f04a66090dc119d76926ed055d9cbbb31976536f5051e9cb3d3187a534f4871f9cabf3177e532fc86df8cec1316825310486a08ce4111e76828ece59d98c3b29a76438f4e55e98bbd2997a436f4675f98b3f2987e434fc671f88f41297824330466e088ec109f
private theorem e66 : Cached.points 2 66 = p66 := by decide +kernel
private theorem v66 : p66.all Quick.check = true := by decide +kernel
private theorem c66 : CoreScan.checkConeAt 2 Quick.check (66 : Fin 128) = true := by
  rw [← Cached.all_points, e66]
  exact v66
private def p67 : List Vec := decodePoints 72 0x933211e24a2bca43696932231e04e2b8ac3617931251de522b4b43598930271dc562b0bc351992f291da5a2acc4349a92e2b1d85e2a8cc341b931231de4e2b4ac3597930251dc522b0b4351892f271da562acbc349992e291d85a2a8c4341a92d2b1d65e2a4cc339b92c2d1d4622a0d4331c92f251da522acb4349892e271d8562a8bc341992d291d65a2a4c4339a92c2b1d45e2a0cc331b92b2d1d26229cd4329c92a2f1d066298dc321d
private theorem e67 : Cached.points 2 67 = p67 := by decide +kernel
private theorem v67 : p67.all Quick.check = true := by decide +kernel
private theorem c67 : CoreScan.checkConeAt 2 Quick.check (67 : Fin 128) = true := by
  rw [← Cached.all_points, e67]
  exact v67
private def p68 : List Vec := decodePoints 72 0x77424ee64ddc8a3b8957702cede5dec4a3d8157af2cf5c5deb4c3d6197ee2cfda5dfb0c3f5997ea34fd26e0acc41519829350506e09ce4131d77226ee251dc0abb79676e2eeda61ebcabd7167ad2ef5861eaccbd51a7ec2efd661fa8cbf49a7e836fce720a4cc141a8273704c72094ec121e77028ede55db8b3b69776c30ed665eb4b3d6177ab30f5465ea4d3d41b7ea30fd265fa0d3f39b7e638fca7609cd4131b825390487608cf4111f
private theorem e68 : Cached.points 2 68 = p68 := by decide +kernel
private theorem v68 : p68.all Quick.check = true := by decide +kernel
private theorem c68 : CoreScan.checkConeAt 2 Quick.check (68 : Fin 128) = true := by
  rw [← Cached.all_points, e68]
  exact v68
private def p69 : List Vec := decodePoints 96 0x65d22d3c4db7cab901769d24dbc51c7cb3b0186dd26e3c55d7cbbd01971d28ebc59e7cc3f01a65d24d3c51b7cb3901869d26dbc55c7cbbb0196dd28e3c59d7cc3d01a71d2aebc5de7ccbf01b65d26d3c55b7cbb901969d28dbc59c7cc3b01a6dd2ae3c5dd7ccbd01b71d2cebc61e7cd3f01c65d28d3c59b7cc3901a69d2adbc5dc7ccbb01b6dd2ce3c61d7cd3d01c71d2eebc65e7cdbf01d65d2ad3c5db7ccb901b69d2cdbc61c7cd3b01c6dd2ee3c65d7cdbd01d71d30ebc69e7ce3f01e65d2cd3c61b7cd3901c69d2edbc65c7cdbb01d6dd30e3c69d7ce3d01e71d32ebc6de7cebf01f
private theorem e69 : Cached.points 2 69 = p69 := by decide +kernel
private theorem v69 : p69.all Quick.check = true := by decide +kernel
private theorem c69 : CoreScan.checkConeAt 2 Quick.check (69 : Fin 128) = true := by
  rw [← Cached.all_points, e69]
  exact v69
private def p70 : List Vec := decodePoints 120 0x75922eb449d6c9bae1475d2af344de6ca3ce1579d2cf3c5df6cabee167dd2efbc61f7ccc0e1781d3103c6607cd4101b75924eb44dd6ca3ae1575d2cf3451e6cabce1679d2ef3c61f6cb3ee177dd30fbc65f7cd40e1881d3303c6a07cdc101c75926eb451d6cabae1675d2ef3455e6cb3ce1779d30f3c65f6cbbee187dd32fbc69f7cdc0e1981d3503c6e07ce4101d75928eb455d6cb3ae1775d30f3459e6cbbce1879d32f3c69f6cc3ee197dd34fbc6df7ce40e1a81d3703c7207cec101e7592aeb459d6cbbae1875d32f345de6cc3ce1979d34f3c6df6ccbee1a7dd36fbc71f7cec0e1b81d3903c7607cf4101f7592ceb45dd6cc3ae1975d34f3461e6ccbce1a79d36f3c71f6cd3ee1b7dd38fbc75f7cf40e1c81d3b03c7a07cfc1020
private theorem e70 : Cached.points 2 70 = p70 := by decide +kernel
private theorem v70 : p70.all Quick.check = true := by decide +kernel
private theorem c70 : CoreScan.checkConeAt 2 Quick.check (70 : Fin 128) = true := by
  rw [← Cached.all_points, e70]
  exact v70
private def p71 : List Vec := decodePoints 120 0x91c1f1b8462709c2e1591d211ba4a274a42e9691e231bc4e278ac2f1791f251be5227cb42f98920271c056280bc301991c211b84a270a42e1691d231ba4e274ac2e9791e251bc52278b42f1891f271be5627cbc2f99920291c05a280c4301a91c231b84e270ac2e1791d251ba52274b42e9891e271bc56278bc2f1991f291be5a27cc42f9a9202b1c05e280cc301b91c251b852270b42e1891d271ba56274bc2e9991e291bc5a278c42f1a91f2b1be5e27ccc2f9b9202d1c062280d4301c91c271b856270bc2e1991d291ba5a274c42e9a91e2b1bc5e278cc2f1b91f2d1be6227cd42f9c9202f1c066280dc301d91c291b85a270c42e1a91d2b1ba5e274cc2e9b91e2d1bc62278d42f1c91f2f1be6627cdc2f9d920311c06a280e4301e
private theorem e71 : Cached.points 2 71 = p71 := by decide +kernel
private theorem v71 : p71.all Quick.check = true := by decide +kernel
private theorem c71 : CoreScan.checkConeAt 2 Quick.check (71 : Fin 128) = true := by
  rw [← Cached.all_points, e71]
  exact v71
private def p72 : List Vec := decodePoints 80 0xda70f9cc2f0947db213d26138ca36e908d7195ca5177c83ec8c9d3117c241b6c646a88acf099d671194c32f94859214ce61584a3ad90955196c651974842b8ca51118be41d6464a988b4d09ad27138cc36e948d7215ca6177ca3ec909d3197c251b6c846a8cacf119ba41f5c64e888bcb09bce71584c3ad94955216c661974a42b90a51198be51d6484a98cb4d11ab642154652788c4909cca7177cc3ec949d3217c261b6ca46a90acf199ba51f5c84e88cbcb11bb24234c656688cc709d
private theorem e72 : Cached.points 2 72 = p72 := by decide +kernel
private theorem v72 : p72.all Quick.check = true := by decide +kernel
private theorem c72 : CoreScan.checkConeAt 2 Quick.check (72 : Fin 128) = true := by
  rw [← Cached.all_points, e72]
  exact v72
private def p73 : List Vec := decodePoints 75 0x19461f18c4e118bbe31b7463ef885dd10db621f64446b889d908fae1235424e984ad1097c63118462af8c65d18eb632174432d88759110ae22554452b84855092a61294425a784c61189be31774636d8c7d9191b621b6443eb888d5113a622b542469849d10959e12f34266f8c55d18cb631d64642b8c95910eae2215444a988a51116a612544252784b4d098961357462ed8c6d918fae3235464eb887d5111a622744456788bd10939e12b3425e584cc909b
private theorem e73 : Cached.points 2 73 = p73 := by decide +kernel
private theorem v73 : p73.all Quick.check = true := by decide +kernel
private theorem c73 : CoreScan.checkConeAt 2 Quick.check (73 : Fin 128) = true := by
  rw [← Cached.all_points, e73]
  exact v73
private def p74 : List Vec := decodePoints 120 0xb751f66842bcc8d5912a712746052ccc8d7912ab1274e0528bcacf716af127560529bcad17169ed2f35862abcad3716a2d2f3d8626acccb51aa6d2f458627acccd51a9693725072ccc857911ab1254e04e8bca4f715af1255604e9bca517159ed2d3585eabca53715a2d2d3d85e6acc4b519a6d2d4585e7acc4d519969352506e8acc4f5199a9352d06e49ce4731daf1235604a9bc9d17149ed2b3585aabc9d3714a2d2b3d85a6acbcb518a6d2b4585a7acbcd518969332506a8acbcf5189a9332d06a49cdc731c9e9333506a59cdc931c8e53b1487aabc953713a2d293d8566acb4b517a6d29458567acb4d51796931250668acb4f5179a9312d06649cd4731b9e9313506659cd4931b8e5391487669cd4b31b925391c87628cf4311f
private theorem e74 : Cached.points 2 74 = p74 := by decide +kernel
private theorem v74 : p74.all Quick.check = true := by decide +kernel
private theorem c74 : CoreScan.checkConeAt 2 Quick.check (74 : Fin 128) = true := by
  rw [← Cached.all_points, e74]
  exact v74
private def p75 : List Vec := decodePoints 90 0x1c353b87a67114ae9e99d452ba9a47914af2691e551be9a47d546fae8a0551c0ba281942e1c9dc413389257504cea495d5123c92579448f2c8df5123eb237d84502c8e061140d2170f4ee2299c4d2ba8a67534aeaa91e4d2bcaa479746faa91f5d1beca2817470328a06d0b88277124ce2895d4933aa2575648f2895e5923cc237d648fb08df69140c2381a4503885c453b89a67154aea699d552baba47954af2e91e651beba47d946fb68a0651c0da281d42e249dc51338b257544ceac95d6123cb2579848f348df6123ed237dc450348e071140f21
private theorem e75 : Cached.points 2 75 = p75 := by decide +kernel
private theorem v75 : p75.all Quick.check = true := by decide +kernel
private theorem c75 : CoreScan.checkConeAt 2 Quick.check (75 : Fin 128) = true := by
  rw [← Cached.all_points, e75]
  exact v75
private def p76 : List Vec := decodePoints 80 0x64a48d188db3913882168d48d9e8dc4513a9a16d048e248dd5113cb2171348eaa8de5d13eca164b48d1a8db3d1388a168e48da08dc4913aa216d148e268dd5513cba171448eac8de6113ed2164c48d1c8db4113892168f48da28dc4d13aaa16d248e288dd5913cc2171548eae8de6513eda164d48d1e8db451389a169048da48dc5113ab216d348e2a8dd5d13cca171648eb08de6913ee2164e48d208db49138a2169148da68dc5513aba16d448e2c8dd6113cd2171748eb28de6d13eea1
private theorem e76 : Cached.points 2 76 = p76 := by decide +kernel
private theorem v76 : p76.all Quick.check = true := by decide +kernel
private theorem c76 : CoreScan.checkConeAt 2 Quick.check (76 : Fin 128) = true := by
  rw [← Cached.all_points, e76]
  exact v76
private def p77 : List Vec := decodePoints 54 0x23311c47a38524719c8a245142a228d043126861590c66a3890470a68e33d144922855451a2862510c2ba18ce471228e1511c6822893450ac8a3490c4aa18584319e8e2491c2aa38d1451288a15d1469a1896430b2863411c49a3856471a48a255142c228d44312e861690c68a3894470ae8e34d144b22859451aa862610c2da1
private theorem e77 : Cached.points 2 77 = p77 := by decide +kernel
private theorem v77 : p77.all Quick.check = true := by decide +kernel
private theorem c77 : CoreScan.checkConeAt 2 Quick.check (77 : Fin 128) = true := by
  rw [← Cached.all_points, e77]
  exact v77
private def p78 : List Vec := decodePoints 100 0x74e38f2271f50e40b9c74f3af2475f54ec0c1d7503cf2679f58f40c9e7513ef287df5cfc0d1f75240f2a81f61040da074f38f2471f54e40c1c7503af2675f58ec0c9d7513cf2879f5cf40d1e7523ef2a7df60fc0d9f75340f2c81f65040e2075038f2671f58e40c9c7513af2875f5cec0d1d7523cf2a79f60f40d9e7533ef2c7df64fc0e1f75440f2e81f69040ea075138f2871f5ce40d1c7523af2a75f60ec0d9d7533cf2c79f64f40e1e7543ef2e7df68fc0e9f75540f3081f6d040f2075238f2a71f60e40d9c7533af2c75f64ec0e1d7543cf2e79f68f40e9e7553ef307df6cfc0f1f75640f3281f71040fa0
private theorem e78 : Cached.points 2 78 = p78 := by decide +kernel
private theorem v78 : p78.all Quick.check = true := by decide +kernel
private theorem c78 : CoreScan.checkConeAt 2 Quick.check (78 : Fin 128) = true := by
  rw [← Cached.all_points, e78]
  exact v78
private def p79 : List Vec := decodePoints 80 0x65d72d3cd5b7d8b902d65d70d3cd1b7d83902c65d6ed3ccdb7d7b902b65d6cd3cc9b7d73902a65d6ad3cc5b7d6b902969d6edbccdc7d7bb02b69d6cdbcc9c7d73b02a69d6adbcc5c7d6bb02969d68dbcc1c7d63b02869d66dbcbdc7d5bb0276dd6ae3cc5d7d6bd0296dd68e3cc1d7d63d0286dd66e3cbdd7d5bd0276dd64e3cb9d7d53d0266dd62e3cb5d7d4bd02571d66ebcbde7d5bf02771d64ebcb9e7d53f02671d62ebcb5e7d4bf02571d60ebcb1e7d43f02471d5eebcade7d3bf023
private theorem e79 : Cached.points 2 79 = p79 := by decide +kernel
private theorem v79 : p79.all Quick.check = true := by decide +kernel
private theorem c79 : CoreScan.checkConeAt 2 Quick.check (79 : Fin 128) = true := by
  rw [← Cached.all_points, e79]
  exact v79
private def p80 : List Vec := decodePoints 75 0xe46c1c8d7b91ae7235ae46b1c897b912e7225ae44b1c895b90ae7215ae42b1c855b90aa7635cec6b5d8d63b1ab76354ec4b5d8963b12b76254ec4a5d8563b0ab76154ec2a5d8543d1ac7a356f46a9e8d4bd1a87a256f44a9e894bd1287a24ef42a9e854bd0a87a14ef4299f8d53f1a97e350fc69df8d33f1297e250fc49df8933f1257e150fc29df8533f0a57e149046a208d3c11a68234b046920893c11268224b044920891c10a68214b042920851c10a2
private theorem e80 : Cached.points 2 80 = p80 := by decide +kernel
private theorem v80 : p80.all Quick.check = true := by decide +kernel
private theorem c80 : CoreScan.checkConeAt 2 Quick.check (80 : Fin 128) = true := by
  rw [← Cached.all_points, e80]
  exact v80
private def p81 : List Vec := decodePoints 108 0x6665accab19915b52ac6a456d46a9b915b71aa6e252e46a9c894b90a86a656d4aa9a914b72aa6e452dc6a1c914b91a87224eec6a1d893bb0a66e652dcaa1b913b92a87244ee4699d913bb1a67624af4699e892bd0a47264ee4a99c912bb2a67644aec691e912bd1a47a246fc691f891bf0a26275ec4cb98956b332e6655acc8b1a956b522c6a356dc8b1b8d5b712a72356e44a9c854b33ad66658ccaada996352ab6a454dcaadb915371a972454e46a5c8943b1a976250ec29da9d5b532a6a552dcca9b954b722872552e48a1c8d3bb2287634eec499e8d3bd1267a14adcea5b994372a772650e4a9dc9133b2a77644cec695e9133d1a57a248fc695f8923f0a3
private theorem e81 : Cached.points 2 81 = p81 := by decide +kernel
private theorem v81 : p81.all Quick.check = true := by decide +kernel
private theorem c81 : CoreScan.checkConeAt 2 Quick.check (81 : Fin 128) = true := by
  rw [← Cached.all_points, e81]
  exact v81
private def p82 : List Vec := decodePoints 96 0x4e462a46c15897ad0ae52460ac6bd68972f0ad5645eb46b97896b10ac5a45cbc6b58896330ab5e45ac46b19895b50aa62458cc6ada895370a95245eac6b96896af0ac5645cb46b57896310ab5a45abc6b18895b30aa5e458c46ad9895350a962456cc6a9a894b70a866454d46a5b894390a75645ab46b17895b10aa5a458bc6ad8895330a95e456c46a99894b50a862454cc6a5a894370a766452d46a1b893b90a66a450dc69dc8933b0a55a456bc6a98894b30a85e454c46a59894350a762452cc6a1a893b70a666450d469db893390a56a44edc699c892bb0a46e44ce4695d8923d0a3
private theorem e82 : Cached.points 2 82 = p82 := by decide +kernel
private theorem v82 : p82.all Quick.check = true := by decide +kernel
private theorem c82 : CoreScan.checkConeAt 2 Quick.check (82 : Fin 128) = true := by
  rw [← Cached.all_points, e82]
  exact v82
private def p83 : List Vec := decodePoints 96 0x5ee30c56699a0e3169966a36d4e759b0d3549c6e63cd566dba0eb929f62d30cd469a9ce336196a936dcc75aacd3741c7253cdd46dc9cebb21f66c30d5269b98e355996e836e4a75ba8d3939c7643ce526dd98ebd19f6ab30dd069c94e3751972736ec875ca4d3b31c7a33ced06de94ebf11f5b02ebda658a8daf79862c34cd2718b8cb359b6a83acda69aa8e3739e5ef2ec58659a4db171866b34d50719b4cb551b6e73ad5869ba4e3931e62e2ecd665aa0db36986aa34dce71ab0cb749b7263add669ca0e3b29e66d2ed5465b9cdb56186e934e4c71baccb941b7653ae5469d9ce3d21e
private theorem e83 : Cached.points 2 83 = p83 := by decide +kernel
private theorem v83 : p83.all Quick.check = true := by decide +kernel
private theorem c83 : CoreScan.checkConeAt 2 Quick.check (83 : Fin 128) = true := by
  rw [← Cached.all_points, e83]
  exact v83
private def p84 : List Vec := decodePoints 112 0x4a93a9d07949cfab3205683ab4e79798fb12a06273accc79a94fb72204e83aa4e79598fad2a05a73abcc79894fb32206663ad4a79b90fb91a05273aacc79694faf2205e63ac4a79990fb51a06a53adc879c8cfbb1205663ab4a79790fb11a06253acc879a8cfb71206e43ae4679d88fbd0a042a3a8d2792a0fa73a04e93aa507959cfad3205a83abce79898fb32a06673ad4c79b94fb92204693a9507939cfa93205283aace79698faf2a05e73ac4c79994fb52206a63adca79c90fbb1a04a83a9ce79498fab2a05673ab4c79794fb12206263acca79a90fb71a06e53ae4879d8cfbd1204e73aa4c79594fad2205a63abca79890fb31a06653ad4879b8cfb91207243aec679e88fbf0a0
private theorem e84 : Cached.points 2 84 = p84 := by decide +kernel
private theorem v84 : p84.all Quick.check = true := by decide +kernel
private theorem c84 : CoreScan.checkConeAt 2 Quick.check (84 : Fin 128) = true := by
  rw [← Cached.all_points, e84]
  exact v84
private def p85 : List Vec := decodePoints 108 0x6b13addc75caceb579e6ec3ce5279ab4fb751f7273ed5681ba10392a06f03ae5a75da8eb771e72b3ced079bb0fb949f7663edd481c9d03b22072f3aed875ea4eb969e76a3cf4e79cacfbb41f7a53ee5281d9903d1a076e3af5675fa0ebb61e7a93cfcc79da8fbd39f7e43eed081e9503f1206733ad6075bb4eb389e6ae3cdd6799bcfb561f6e93ecda81aa90373a06b23adde75cb0eb581e6ed3ce5479ab8fb759f7283ed5881ba50393206f13ae5c75daceb779e72c3ced279bb4fb951f7673edd681ca103b2a07303aeda75ea8eb971e76b3cf5079cb0fbb49f7a63ee5481d9d03d22076f3af5875fa4ebb69e7aa3cfce79dacfbd41f7e53eed281e9903f1a0
private theorem e85 : Cached.points 2 85 = p85 := by decide +kernel
private theorem v85 : p85.all Quick.check = true := by decide +kernel
private theorem c85 : CoreScan.checkConeAt 2 Quick.check (85 : Fin 128) = true := by
  rw [← Cached.all_points, e85]
  exact v85
private def p86 : List Vec := decodePoints 84 0x6b130d5e65ab4d3771a6ec36dd471cace3949d7273cde061bb8cb761a72d34e566dca4e3b51c7683aecc79cbcc3969972b34ed869da8dbb41c7a938f4e75e94f3b71876c32ed469eacd3d49b7a738fd071f98ebf21e6732ece2619bccb58196ae34d586dbb4db759c6e93ae5475ca0f3931f6b22ed6061ab8cb77996ed34dd66dcb0db951c7283aed275d9cf3b29f6f12edde61bb4cb971972c34e546ddacdbb49c7673af5075e98f3d21f7302ee5c61cb0cbb69976b34ed26dea8dbd41c7a63afce75f94f3f19f
private theorem e86 : Cached.points 2 86 = p86 := by decide +kernel
private theorem v86 : p86.all Quick.check = true := by decide +kernel
private theorem c86 : CoreScan.checkConeAt 2 Quick.check (86 : Fin 128) = true := by
  rw [← Cached.all_points, e86]
  exact v86
private def p87 : List Vec := decodePoints 162 0x12bd2a76255294a9dc954ad2ab42552d4aad49569d2ab6255a94abcc955b91ad5a35e846b5a8d7a91b13a35ec46c528d9991b15a366846d4a8d8b50b35216a742cd885aa50b73216ab42dd085c950b752172742ec8852b92a75a55284a9da954a92ab3a552c4aad2956992ab5a55a84abca956a92af3a56244aada8d6a91af3a35ac46bd28d8991af5a362846cca8d8a91b33a36a446cd28da991b71a362c42cd285a990b35a16a842dca85aa90b73a172442dd285c990bb1a172842eca85e890a37264ab4c9d0992b53275265274c9d8994a532b32652b4cad0996953296a456a48b4e915b122d4a45e648b56917a12312a45ea48c4e9199122f62262944ccc898ad1334226a544cd489a9d1372226a944dcc89c8d12182646d4c954991bd3256264e94c95c993ad3294264ed4ca549959d3296265694cb4c993bd22962456948a5c915ad22d42456d48b549179d22d6245e948c4c917ad23142466548b5c897ad1314225ed44c548999d13162266944d4c899ad1354226e544d5489b9d139222
private theorem e87 : Cached.points 2 87 = p87 := by decide +kernel
private theorem v87 : p87.all Quick.check = true := by decide +kernel
private theorem c87 : CoreScan.checkConeAt 2 Quick.check (87 : Fin 128) = true := by
  rw [← Cached.all_points, e87]
  exact v87
private def p88 : List Vec := decodePoints 172 0x4ad529d8a14ad3ab5264ea52a52a15a13ad3a652752acca16953af22656c4eb56997a92b14a45a94ebd09989d2b33245e64ec4a999912b51a462b4acd491aa51b74226684ad4e91b991b92a26a54adc891c8d1bb1224ae529daa14b13ab5a64eb52a54a15a53ad42652852acea16993af2a656d4eb58997ad2b15245aa4ebd2998a12b33a45e74ec4c999952b522462c4acd691aa91b74a26694ad5091b9d1b93226a64adca91c911bb1a24ee50a5a9d5b132d5a552b50ad49d6a532f42556850b4e9d7993312a55ad4cbd8958ad2335235ea4cc52959a12353a36274cccc95a9523722366c48d568dba91394a16a948dd08dc9d13b3216e648e4a8dd9113d1a1430548dea52b94276a746d54958a53ad4295274aa549d2a54a142b3a74e754a4ca559542d2274ef50a5c9d5b532d62552c50ad69d6a932f4a556950b509d79d3313255a650bca9d8913331a55ae4cbda958b12335a35eb4cc54959a52354236284ccce95a992372a36654cd4895b8d23912366d48d588dbad1395216aa48dd28dca113b3a16e748e4c8dd9513d22172448ec68de8913f0a1
private theorem e88 : Cached.points 2 88 = p88 := by decide +kernel
private theorem v88 : p88.all Quick.check = true := by decide +kernel
private theorem c88 : CoreScan.checkConeAt 2 Quick.check (88 : Fin 128) = true := by
  rw [← Cached.all_points, e88]
  exact v88
private def p89 : List Vec := decodePoints 168 0x3694a75094f9d2a13254284a8ce952992a72a54e74aa4c955952ad225428468ce8d2991a72a34e746a4c8d5951ad2235a646bca8d8911b31a34e742a4c855950ad2215a642bca858910b31a166542d4885b8d0b91213294a6d094e9d29f3253e84a84e951992a52a54a74a9cc954952ab2255664ab4a957912b11a53e84684e8d1991a52a34a7469cc8d4951ab22356646b4a8d7911b11a362546cc88da8d1b71234a7429cc854950ab22156642b4a857910b11a162542cc885a8d0b71216e442e4685d890bd0a13294c6d098e9d31f3263e84c84e991993252a64a74c9cc9949532b2263e84884e911992252a44a7489cc9149522b22456648b4a917912311a44a7449cc8949512b22256644b4a897911311a262544cc889a8d1371222aa4c5d298ca131b3a63694c75098f9d3213264284c8ce992993272a64e74ca4c9959532d2263694875090f9d221324428488ce912992272a44e748a4c9159522d2245a648bca918912331a4428448ce892991272a24e744a4c8959512d2225a644bca898911331a266544d4889b8d139122
private theorem e89 : Cached.points 2 89 = p89 := by decide +kernel
private theorem v89 : p89.all Quick.check = true := by decide +kernel
private theorem c89 : CoreScan.checkConeAt 2 Quick.check (89 : Fin 128) = true := by
  rw [← Cached.all_points, e89]
  exact v89
private def p90 : List Vec := decodePoints 177 0x152a936452846a4c9541f2284a35074a9d1913a91a74254c9c89968d31b2274234e9c49cf913251a65624c8c89548d2af1254e448b46919892211a54e24ab429528d22b12462148a468d7891b50a35a344cc489c851132a9324527c6a4b9541d228463506ca9d0913a71a73e54c9489958d3232a55244abc694c9139f1a74a24e7489918d3291264244a9c6956892a522456348c44914911af1a36a2467c6952892ab0a546348a44917852271a35a246cc28d58d1311226e144bc685a890bb0a12a5506c8a108d4192a73e44e9469ce953232265234c84a953912ad1a53644c8469938931f2254a34aac4951912291a45e2489c88d68d1b3123423489c4916852251a356246c428d48d12f1226a144b46859890b90a11a6544caa8c9151f1aa226525caa4e914a31a92a6506caa10914271a83264e7ca9d2913ab1a73a64c8ca9949132f1a626550648a0f8d4251282e54e7489d18d3a91273654c8489938d32d1263e54a9489558d2b112546548a489178d2351243244c7c69928932b0a63a44a8c6954892af0a5424489c6916892330a44a446ac68d8891b70a352444bc689a8913b0a2
private theorem e90 : Cached.points 2 90 = p90 := by decide +kernel
private theorem v90 : p90.all Quick.check = true := by decide +kernel
private theorem c90 : CoreScan.checkConeAt 2 Quick.check (90 : Fin 128) = true := by
  rw [← Cached.all_points, e90]
  exact v90
private def p91 : List Vec := decodePoints 72 0xce42194847190961213be4297485718c961193be32974656d8cb59197be22974456d88b59117ae23154466d84b59097ae13154266984d5109bc64238484af909dd214b642b6485af8c9dd194b632b6465ab8cbd5198b622b6445ab88bd5118a62334446ab84bd5098a61334426a784dcd09cbe4257484ed90a59215ae42d5485ed8ca59195ae32d5465e98cc51199ae22d5445e988c511199e2353446e984c510999e1353426e584e4909d
private theorem e91 : Cached.points 2 91 = p91 := by decide +kernel
private theorem v91 : p91.all Quick.check = true := by decide +kernel
private theorem c91 : CoreScan.checkConeAt 2 Quick.check (91 : Fin 128) = true := by
  rw [← Cached.all_points, e91]
  exact v91
private def p92 : List Vec := decodePoints 80 0xd1d3b9ba77274ee2e9dc1d3b8bc77078edef1db9e3b6bc76e7cedaf9db1f3b5be76a7ced701daa03b4c076880ecf01dc9d3d8ba7b074f5ee9eb9d3d7bc7ae78f5af1eb1e3d5bc7ac7cf56f9ea9f3d4be7a87cf5301ea203d3c07a680f4b01ec1d3f7ba7ee74fdae9fb1d3f6bc7ec78fd6f1fa9e3f4bc7ea7cfd2f9fa1f3f3be7e67cfcf01f9a03f2c07e480fc701fb9d416ba82c75056ea0a9d415bc82a79052f20a1e413bc8287d04efa099f412be8247d04b020920411c082281043020
private theorem e92 : Cached.points 2 92 = p92 := by decide +kernel
private theorem v92 : p92.all Quick.check = true := by decide +kernel
private theorem c92 : CoreScan.checkConeAt 2 Quick.check (92 : Fin 128) = true := by
  rw [← Cached.all_points, e92]
  exact v92
private def p93 : List Vec := decodePoints 75 0x11a866354cc6b198d7331b066354d46b1a8d7351b06a364d46b1b8d7371b06e364dc6d1b8d7391b072364e46d1c8db391b076364ec6d1d8db3b1b876254d44b1a897351306a264d44b1b897371306e264dc4d1b8973913072264e44d1c89b3913076264ec4d1d89b3b13876264f44d1e89b3d1387a274f42b1b857370b06e164dc2d1b857390b072164e42d1c85b390b076164ec2d1d85b3b0b876164f42d1e85b3d0b87a174f42d1f85b3f0b87e174fc2f1f
private theorem e93 : Cached.points 2 93 = p93 := by decide +kernel
private theorem v93 : p93.all Quick.check = true := by decide +kernel
private theorem c93 : CoreScan.checkConeAt 2 Quick.check (93 : Fin 128) = true := by
  rw [← Cached.all_points, e93]
  exact v93
private def p94 : List Vec := decodePoints 123 0x13344e66ca4ce1599d2d2b45656cb4ae1795d312345e46cc48e1991d351b46636cd46e1b8dd392b652570acae9695e2f2365a470bc8e9891e331b662370cc6e9a8de371366a270dc4e9c89e3b23856474b48f1791f311b85e374c46f198df3513866274d44f1b89f390b86e174e42f1d85f3d3b24676894ed939dc293ba566649ccd1499b2b3385a674bcac9595a2d2b65e570c4ae999192f2346246ccc8e1a91d371b266368d46d9b8dc391ba7666894cd9399c2933a56678b4ad1495b2b2b85a574bcaf1891a2d2365e470c48e9991e351b46236ccc6e1a8dd371bc72268d44d9b89c3913a76278f4ad9395c292ba56578b4af9791b2b2385a474bc8f1891f331b65e370c46e998de351be6e26ccc4e1a89d3713c7227cec2d9b85c390ba76178f42f9f
private theorem e94 : Cached.points 2 94 = p94 := by decide +kernel
private theorem v94 : p94.all Quick.check = true := by decide +kernel
private theorem c94 : CoreScan.checkConeAt 2 Quick.check (94 : Fin 128) = true := by
  rw [← Cached.all_points, e94]
  exact v94
private def p95 : List Vec := decodePoints 100 0xb1d215ba4aa74a52e96a1d315ba46a749d2e95a1d2f3ba66a74952e94a1d2d3ba62674d52e93a1d2b3ba5e674ccae9ba1d293ba5a674c4ae9a91d395bc46a789d2f15a1e2f3bc66a78952f14a1e2d3bc62678d52f13a1e2b3bc5e678ccaf1ba1e293bc5a678c4af1a91e393bc56678bcaf1991e371bc76a7c952f94a1f2d3be6267cd52f93a1f2b3be5e67cccaf9ba1f293be5a67cc4af9a91f393be5667cbcaf9991f371be7667cb4af9891f351be7227cf53013a202b3c05e680ccb01ba20293c05a680c4b01a920393c056680bcb019920371c076680b4b018920351c072280f4b017920331c06e280ec301f
private theorem e95 : Cached.points 2 95 = p95 := by decide +kernel
private theorem v95 : p95.all Quick.check = true := by decide +kernel
private theorem c95 : CoreScan.checkConeAt 2 Quick.check (95 : Fin 128) = true := by
  rw [← Cached.all_points, e95]
  exact v95
private def p96 : List Vec := decodePoints 168 0xa6f074581e7a45d17059eb13350367b43cd50b9671f358265a46c9311a2e0f3d62e6a07cf6899aa1b2ce466b05cb48f926272d6364a08c72959ed173543e59c9cd60d9692324c565ac7c94138e52f2544639cac5219a6e09456227a06516869ea1534e3a7b044d48c966213562a5a0749292a2d113d43269c84f60a9a91d2cc4a6ac64b410925292d43a49c9472169ec1935242598a4d58e9682524a5a5a88493948e4312524a398b4519aa6e074561e7a05d16859ea1334e367b03cd48b9661f356265a06c9291a2d0f3d42e69c7cf6099a91b2cc466ac5cb40f925272d43649c8c72159ec173523e5989cd58d9682324a565a87c93938e42f25246398ac51999ab1f2d04e494bcb5119272b1c8664a49c73178a3371d056294cc311dab0014da128a8453782a2c0d3d22a8b824f5889a8193da1a6a854b38ea6f09458227a46517069eb153503a7b444d50c967213582a5a4749312a2e113d6326a084f68a9aa1d2ce4a6b064b490926292d63a4a09472969ed193544259ca4d60e9692524c5a5ac8494148e5312544a39cb4521a
private theorem e96 : Cached.points 2 96 = p96 := by decide +kernel
private theorem v96 : p96.all Quick.check = true := by decide +kernel
private theorem c96 : CoreScan.checkConeAt 2 Quick.check (96 : Fin 128) = true := by
  rw [← Cached.all_points, e96]
  exact v96
private def p97 : List Vec := decodePoints 177 0x4b68596c0f2d6265a85c9509929172503649c7c738d8e61f1ca463909c960992b17254364a47c748d8e81f1ce463989c53118a5271485628cbc758d8ea1f1d2463a09c54118a72714c56294bc32958642f0c666188dcb70496d0d2d8225ac54b50c92b112542a4a464940e927211d03239c7473108e5251c8524b444960a92b192543a4a484750c8e91d1d04239c9473148a72114c4a294a452168a3311d8323ac7475108e9251d0522a48454128a72914c5a294c433148652d0c86218cd4311c96e0b2da1e5b04cb58b92b132542e4a46c940f8e81b1ce3e3988c729392d132582e4ac6c950f8ea1b1d23e3a08c73938a72314c4e294ac52178ec1b1d63e3a88c74938a9231504e29cac53178662b0ca5e190cc319b9b00135e0a6b824d6869ac112da125b034b58896a152d2324a844948a9281924e3a49884b78496e0d2da225b054b58c92c112562a4a864948e928211d2323a07473908e6251ca524b844968a92c192563a4a884758c8ea1d1d2423a09473948a82114e4a298a452968a4311da323b07475908ea251d2522a88454928a82914e5a298c433948662d0ca62190d4319c
private theorem e97 : Cached.points 2 97 = p97 := by decide +kernel
private theorem v97 : p97.all Quick.check = true := by decide +kernel
private theorem c97 : CoreScan.checkConeAt 2 Quick.check (97 : Fin 128) = true := by
  rw [← Cached.all_points, e97]
  exact v97
private def p98 : List Vec := decodePoints 72 0x8e70f1ce2239c4c738a8e7171ce323984c730a8e6171cc323986c730e8e5171ca323946c728e8e51f1ca423906c720e8e41f1c8423908c72128a61714c322986c530e8a61f14c422946c528e8a51f14a422948c52928a41f148422908c52128a4271485228c8c51928a3271465228cac51968651f0ca421948c3292865270ca521908c3212864270c852190ac3216863270c65218cac31968632f0c662188ac31168622f0c462188cc311a
private theorem e98 : Cached.points 2 98 = p98 := by decide +kernel
private theorem v98 : p98.all Quick.check = true := by decide +kernel
private theorem c98 : CoreScan.checkConeAt 2 Quick.check (98 : Fin 128) = true := by
  rw [← Cached.all_points, e98]
  exact v98
private def p99 : List Vec := decodePoints 177 0x5b285aa4133c636c943d320b9a31f5ca268906cb191aa5173c83e48c9d9209a631b34446b905d118f962275483678c8c9115a641f3464e388bd718da22232c256a8c7cf1139212f4c646688ac7099a23272c45e284ddd284ae41144632d9435520a9e31d64a2299064d190ae5154483a58c95528c9e42124652d9045518c9e2216482a98c74d112ae41944642588a5520e9e3252445a99084d1948e2316463298884d094ae31d4444a584b551909e2292426298c94d1168e13544652588c4509cba50b5c82688c6db287aa4173c63ec944d320d9a3235ca2e8907cb193b6413546367888d920ba631f3444eb906d11919622b5483e78c9c9117b231b4c446684ad718fa22272c25ea8c8cf115921334c64e688bc709bc26016ca12a9045f302b250d4c82ae98257288a24196cc1aa9454f20eb26114ca3269085f284b24114c632e9435720aa231d6ca22a9064f190b25154c83a68c95728ca24212c652e9045718ca22216c82aa8c74f112b24194c642688a5720ea23252c45aa9084f194922316c632a8884f094b231d4c44a684b57190a22292c262a8c94f116921354c652688c4709c
private theorem e99 : Cached.points 2 99 = p99 := by decide +kernel
private theorem v99 : p99.all Quick.check = true := by decide +kernel
private theorem c99 : CoreScan.checkConeAt 2 Quick.check (99 : Fin 128) = true := by
  rw [← Cached.all_points, e99]
  exact v99
private def p100 : List Vec := decodePoints 196 0xba9096d01ac9c45730aae81154e2a99865128ea27193cc3a69484b212b681164e2ab9865528eaa7194cc3a89484f2129e62134a4a590a49196b27195cc3aa94853212a662144a4a790a4d1969a5292c85a48cc4711abe90775016d9c3d9309b280f5ce26a985d328da671744c367947cd2119a61f2ca464909c7195ba80f6ce26c985d728dae71754c369947d1211a261f3ca466909cb195965272485638cbc5119b671764c36b947d5211aa61f4ca468909cf1959e5273485658cbc91199242f1c666288dc309dba9076d016c9c3d7309ae80f54e269985d128da27173cc366947cb211b680f64e26b985d528daa7174cc368947cf2119e61f34a465909c9195b27175cc36a947d3211a661f44a467909cd1959a5272c85648cbc7119ae61f54a469909d1195a25273c85668cbcb1199642f24666388dc509dc2a017d20aea025b386b69096501ab9c45530aaa8114ce2a89864f28e9e71934c3a594849212be9097501ad9c45930ab28115ce2aa9865328ea671944c3a79484d2129a6212ca4a490a47196ba8116ce2ac9865728eae71954c3a994851212a26213ca4a690a4b196965292485a38cc4511ab671964c3ab94855212aa6214ca4a890a4f1969e5293485a58cc4911a924311c66a288e4309e
private theorem e100 : Cached.points 2 100 = p100 := by decide +kernel
private theorem v100 : p100.all Quick.check = true := by decide +kernel
private theorem c100 : CoreScan.checkConeAt 2 Quick.check (100 : Fin 128) = true := by
  rw [← Cached.all_points, e100]
  exact v100
private def p101 : List Vec := decodePoints 90 0x278c3cd189963172463638c7cf1889a3152c63248c7471909e3133462e58c6c918f8e3233c62a68c64b18e923211c64a78c5cd18d9631f2464638c9cf18c9a31d2c64248c9471949a2172c4364887c71118a227344325887491108e225144526886cb10f922231c44e288acd10e962212444a388a451169a21f2c4464889c71158a22f344425889491148e22d144625847c90918e12714256184bcb090921251c252284b43098961232424e384ac5097861332c24a484a470968a1310c26a5849c90958e12f14266184dcb0949212d1c262284d4309c
private theorem e101 : Cached.points 2 101 = p101 := by decide +kernel
private theorem v101 : p101.all Quick.check = true := by decide +kernel
private theorem c101 : CoreScan.checkConeAt 2 Quick.check (101 : Fin 128) = true := by
  rw [← Cached.all_points, e101]
  exact v101
private def p102 : List Vec := decodePoints 162 0x125de26c3a51970ab4d966da26c385196cab4d166d92ee3051968ab4c966d82ee2e61d58ab0e1665b2ed3461b64cb8c1665a2ed3261b60cb8b9a7562ed3061b5ccb8b1a75536f2861968cb4c9a6d836e2e71d58cb4c1a6d736e2c71d54ebca1a6d636e2a71d50ebc99e7d224bbd4d876a32e5569ba6c395196eab4d566d9a8cb555a66b36c57717aac395996ebb4d586d9accb55da66c36c59717aed3161b5ecb8b5a755b0cb565a66d36c5b717b2d3169b5edb8b5c755b4dad6dc56e3aa5d793a2bbd498769b2e5469ba4c394d96ea34d556d9a6cb551a66ab6c56717a8c395596eb34d576d9aacb559a66bb6c58717acd315db5ec38b59755aecb561a66cb6c5a717b0d3165b5ed38b5b755b2dad69c56dbaa5c793a0b404577c930f1365d28d3845778930e9365c28d3655b68930e1365b28d3455b64b38c135de28c3a55970b34d976da28c385596cb34d176d930e3055968b34c976d830e2e65d58b30e1765b30d3465b64d38c1765a30d3265b60d38b9b75630d3065b5cd38b1b75538f28
private theorem e102 : Cached.points 2 102 = p102 := by decide +kernel
private theorem v102 : p102.all Quick.check = true := by decide +kernel
private theorem c102 : CoreScan.checkConeAt 2 Quick.check (102 : Fin 128) = true := by
  rw [← Cached.all_points, e102]
  exact v102
private def p103 : List Vec := decodePoints 156 0x49b769b8dd4759a6db951c6aabac546dbaae3359d5eab6d56718aeead55c6eb3acd7797ace355dd62c3cb57719b0eaf65e56c38c59756b4f2961d66cbcbda7d5b2eb169e5adbea5a757b6f2b71f4edbab5c794bafa549b789b8e1475a26dba51c6cabac946dc2ae3459d60ab6d967192eeae55c70b3ad177982ce365dd64c3cb9771a30eb065e58c38c9975734f2a61d68cbcc1a7d632eb269e5cdbea9a75836f2c71f50dbab9c7953afa64db76a38dd5759a8db955c6ab3ac556dbace335dd5eb36d57718b0ead59c6ebbacd8797aee3561d62cbcb58719b2eaf69e56cb8c5a756b6f2965d66d3cbdb7d5b4eb16de5ae3ea5b757b8f2b75f4ee3ab5d794bcfa541a808b6f1271c22d3e49b749b8d9269e26db851c689b4e946db2ae324db78a38e1575a28dba55c6cb3ac956dc2ce345dd60b36d9771930eae59c70bbad187982ee3661d64cbcb9871a32eb069e58cb8c9a75736f2a65d68d3cc1b7d634eb26de5ce3ea9b75838f2c75f50e3ab9d7953cfa6
private theorem e103 : Cached.points 2 103 = p103 := by decide +kernel
private theorem v103 : p103.all Quick.check = true := by decide +kernel
private theorem c103 : CoreScan.checkConeAt 2 Quick.check (103 : Fin 128) = true := by
  rw [← Cached.all_points, e103]
  exact v103
private def p104 : List Vec := decodePoints 96 0x39d727badd075aa2eb33dd7083ad9175a24eb241d6e8bad52759a6eb145d6c93ad1375928eb049d6a9bacd4758aaeaf4dd68a3ac957582ceae45e6a93ccd3798a8f2f49e689bcc947982af2e4de66a3cc55797acf2d51e64abcc167972ef2c55e62b3cbd7796b0f2b59e60bbcb9879632f2a51f62abebd67d6aefab55f60b3eb977d630faa59f5ebbeb587d5b2fa95df5cc3eb197d534fa861f5acbeada7d4b6fa765f58d3ea9b7d438fa65e05ac40ad9814b502762058cc0a9a8143702666056d40a5b813b90256a054dc0a1c8133b0246e052e409dd812bd02372050ec099e8123f022
private theorem e104 : Cached.points 2 104 = p104 := by decide +kernel
private theorem v104 : p104.all Quick.check = true := by decide +kernel
private theorem c104 : CoreScan.checkConeAt 2 Quick.check (104 : Fin 128) = true := by
  rw [← Cached.all_points, e104]
  exact v104
private def p105 : List Vec := decodePoints 168 0x3117a7a8e525daaad313527682add3619acdaf393728acd54658aee2d3d46e92ecd5697b0eab3d27292ad55618b0dad4136e9accd6657b2e2b4546aa2ec57696b4ea949566ab0bd86d5b6f274936aaacc58656b6e294d466b2ebd9695b8ea751562bb0b5a6d4baf255565ec32adb713bcfa33527882ae1361a1c9ba4566ca32c8f51c24bb455a6082ad936192cdae413709acd1665822a3651764bb4b9255a2ac3061b589acc9665732e2a4d468b2ec1969628ab25d85cd36a9559830cac6dc50b2eb9969538ea63127a7aae5261a9a9bb4166e9b2cce51ca2bb551a627aadd2619aadaf3d37292cd55658a0a374d766b34bd155aa8c315db5a92ccd5657b0e2b4946aaaec58696a6ab35985ecb6ad4598aecad69c52aaebd8695b6ea7290806a6f1059c26cb42d17c728e915db28d32312787aae1261a2adb03537482cd936592ce2e35178828e135da2cd30392748aad946192edae3d37092cd1565830e2c4146c9aec9669732eaa412709aad1661832dac4536ca2cc9765734e2a49468aaec1869636ea84d564b30b996d538f26
private theorem e105 : Cached.points 2 105 = p105 := by decide +kernel
private theorem v105 : p105.all Quick.check = true := by decide +kernel
private theorem c105 : CoreScan.checkConeAt 2 Quick.check (105 : Fin 128) = true := by
  rw [← Cached.all_points, e105]
  exact v105
private def p106 : List Vec := decodePoints 162 0xa4dd98a393956e82cd4d59b9ebb5458669b2c50659a4d3151b5eb38b4d51b9eab5456669aec505d9a4c315195eb34b53697aadad5dc56cbaa50559a4b315175eb30b53617aacad5da56cb6a566d5b0e2969d4ee3c94949e169ba354707aad9159a18ab83966c82ed1261928cb03d8688b2c936982adae5dc58626e0e51b20ab449664a2ec0f59a22bb24d860ab2b9769624cb051a5cb36b1871534ea83d4688aac935982abae5d85892ec146172ccac61a54d36a156962edaa65c50dba99d7921493b31372728dd055a9aab73d66a8aecd3618a0c3349962a34bd66d69a9b73d46a8aacd3598a0b3349762a30bd6656a6caf55a5abb6ad9714a0a3349562a2cbd65d6a6baf5585abb2ad9694acd2b61b52d389dc7528c8402117c524f0c4dd1ca38253785a8e8d55c1eb364576862ce0e5db20c3449964a34c0945e1693a353707a8d9155a18a383956c82cd125d928c303d7688b0c936582ad2e5db58624e0e4db20a3449564a2cc0f55a22b324d760ab0b9765624c305195cb34b186d534e28
private theorem e106 : Cached.points 2 106 = p106 := by decide +kernel
private theorem v106 : p106.all Quick.check = true := by decide +kernel
private theorem c106 : CoreScan.checkConeAt 2 Quick.check (106 : Fin 128) = true := by
  rw [← Cached.all_points, e106]
  exact v106
private def p107 : List Vec := decodePoints 90 0xa65c96cb83196e6b2d8e65a9ecb431a6e6b4d8e69a9ed3441a668b4c8e6da9edb441b668b6c926d8a6db041c668b8c92718a6e3051c5eab8b92758a6eb051d5eabab96756aeeac35a6a734d0f699a0d3245a62934c0f6d9a0db245b62936c136d7a8dae45c62938c13717a8e2e55c5ab38b13757a8eae55d5ab3ab17755b0eaa55e5ab3cb17795b0f2a65e52d3ca106d8a2db049b5e9b6b946d6aadac49c5e9b8b94716aae2c59c56bb8a94756aaeac59d56bbaa98754b2ea859e56bbca98794b2f2869e4edbc9987d4b2fa869f4edbe99c7d2bafa4
private theorem e107 : Cached.points 2 107 = p107 := by decide +kernel
private theorem v107 : p107.all Quick.check = true := by decide +kernel
private theorem c107 : CoreScan.checkConeAt 2 Quick.check (107 : Fin 128) = true := by
  rw [← Cached.all_points, e107]
  exact v107
private def p108 : List Vec := decodePoints 72 0xc5a258364ef70a5ce95c1a277b652e70adae96bda2973656d70b58e97b9a2b6b65ac70bd6e98b5a2d6365eb70c54e99b1a2f5b662a70cd2e9ab9b296b856c74b56f17b5b2b6385ab74bd4f18b1b2d5b85ea74c52f19adb2f53862974cd0f1aa9b314b866874d4ef1ba5b334386a774dccf1cadc2d53a5e978c50f99a9c2f4ba62878ccef9aa5c3143a66778d4cf9ba1c333ba6a678dcaf9c9dc3533a6e578e48f9d99c372ba72478ec6f9e
private theorem e108 : Cached.points 2 108 = p108 := by decide +kernel
private theorem v108 : p108.all Quick.check = true := by decide +kernel
private theorem c108 : CoreScan.checkConeAt 2 Quick.check (108 : Fin 128) = true := by
  rw [← Cached.all_points, e108]
  exact v108
private def p109 : List Vec := decodePoints 80 0xce43394867190ce1219be4338c86b090d5f21aba4356c86af90ddd21bb64376486eb90ddb21cb24395c872a90e5321cc63358466af8cd5d19ab63357c66ee8cddb19bb23375c66ed8ce5919cae3395467298ce5719daa33b4c67688cecf19dbe2377446ed88dd911bae2376c472c88e5711caa2394c472b88ed511da623b44476788ed311ea223d3c47a688f4b11eb613964272b84e5509ca61395c276a84ed309da213b3c276984f5109e9e13d3427a584f4f09f9a13f2c27e484fc709f
private theorem e109 : Cached.points 2 109 = p109 := by decide +kernel
private theorem v109 : p109.all Quick.check = true := by decide +kernel
private theorem c109 : CoreScan.checkConeAt 2 Quick.check (109 : Fin 128) = true := by
  rw [← Cached.all_points, e109]
  exact v109
private def p110 : List Vec := decodePoints 128 0xce7278ce52f9cae3315be62d6cc5ef94bdb298ae5336c866b90d5321bc66297cc56d98b5f296b652f5ca62d90c57219a64355c66a98cdcf19cbe52b6ca5ab94bdb217ae4314c866b8ccd319a9e3374c46e788e4b11db642d5c85e990c57198a63333c66a988d4f11b962393c272584ec709eda823a504b2a09e1414d272794e5309cadd396ca62b84c5ae98bd9318c252f74a62c94cd529aba4336486aa90dd121cd272594e4f09ca5d395ca62984c56e98b59317c252d74a5ec94c55299ba43164866a90d5121bb23355466e88ce4d19dca62784c52e98ad9316c252b74a5ac94bd5298ba42f64862a90cd121ab23335466a88cdcd19caa23744472688ec911ec252974a56c94b55297ba42d6485ea90c51219b23315466688cd4d19baa2354446e688e4911da213934276484f4509f
private theorem e110 : Cached.points 2 110 = p110 := by decide +kernel
private theorem v110 : p110.all Quick.check = true := by decide +kernel
private theorem c110 : CoreScan.checkConeAt 2 Quick.check (110 : Fin 128) = true := by
  rw [← Cached.all_points, e110]
  exact v110
private def p111 : List Vec := decodePoints 100 0xd6d1f9d8471ac9df515b692fa58432ac961514ba92d650633ac8e3513be92b6d05eb9cce5512c29297505ac9cc5531ac69277d056d9cbd7319a65379d8431ac95f514b692d5d0632ac8e1513ba92b6505ea9cce3512be9296d05ab9cc5331ac292775056c9cbd5319a25377d052d9cb57318a65353c8731ac8df513b692b5d05e99cce1512ba9296505aa9cc5131abe9276d056b9cbd33199e53775052c9cb55318a253534872d9cad7317a65333c86e58cedf512b69295d05a99cc4f31aba92765056a9cbd13199a5376d052b9cb533189e5352c872c9cad5317a25333486e48ced7316a65313c86a58ce4711e
private theorem e111 : Cached.points 2 111 = p111 := by decide +kernel
private theorem v111 : p111.all Quick.check = true := by decide +kernel
private theorem c111 : CoreScan.checkConeAt 2 Quick.check (111 : Fin 128) = true := by
  rw [← Cached.all_points, e111]
  exact v111
private def p112 : List Vec := decodePoints 96 0xa52514269e751350aa69d64b32e9276124cca395a45426a27513ccaa69d64d32e9656124cca495a472368a75144caa79564d32e9a5612c8ca495a492368e37114caa89564f22e9a561348ca58da49236923711c4ea2a90534a2a28493d29a7a144d3aa968592ceba4998473b28e66914ada1a5153424a274d3d0a279d54d32c9675d2ccc24959473348e56d148e21a12533a6a26513ceaa79964d2ae966612caca491a472b68e471146ea19d353328a25553ccb279574d230965652c8d248db472388e375144f21994532aaa24593caba79184d1b2964692c6da489c471ba8e279142fa1
private theorem e112 : Cached.points 2 112 = p112 := by decide +kernel
private theorem v112 : p112.all Quick.check = true := by decide +kernel
private theorem c112 : CoreScan.checkConeAt 2 Quick.check (112 : Fin 128) = true := by
  rw [← Cached.all_points, e112]
  exact v112
private def p113 : List Vec := decodePoints 81 0x5cba3ad8474328ed61154ca29da45632869690ccda1b58475328e7691d8ca2a5a453368ab690d0da195c436328e9691ccda3ada454368a571154da19dc4323a86b691d0da395c475368a771148ea2a5c4333a863790e0b23b57475308ef5d158c22a594573086b650d0d21bd7476308e9651dcc22ad9454348ad650d4d219db437308eb651d0d23b59455348a76d158d21a5b4333886d651d4d239db476348a96d14ce22adb43438865750d8d23a5b473388eb6d150e2295d45538867750c8f21
private theorem e113 : Cached.points 2 113 = p113 := by decide +kernel
private theorem v113 : p113.all Quick.check = true := by decide +kernel
private theorem c113 : CoreScan.checkConeAt 2 Quick.check (113 : Fin 128) = true := by
  rw [← Cached.all_points, e113]
  exact v113
private def p114 : List Vec := decodePoints 108 0xc5a3b7b47ad68fd6d20b9b3b6367aa6cfd0da0adc3b4b87a770fcae20c1b3b7367ac6cfd4da0b5c3b5b87a970fcee20a9d3b43a7a674fc8ea0bdc3b6b87ab70fd2e20b1d3b53a7a874fccea0a5e3b3bc7a578fc6f20b9d3b63a7aa74fd0ea0ade3b4bc7a778fcaf20a1f3b33e7a47cfc4fa0cd93b8b27af64fdaca0c1a3b7347ac68fd4d20b5b3b5b67a96cfceda0c9a3b8347ae68fd8d20bdb3b6b67ab6cfd2da0b1c3b5387a870fcce20c5b3b7b67ad6cfd6da0b9c3b6387aa70fd0e20add3b4ba7a774fcaea0c1c3b7387ac70fd4e20b5d3b5ba7a974fceea0a9e3b43c7a678fc8f20bdd3b6ba7ab74fd2ea0b1e3b53c7a878fccf20a5f3b3be7a57cfc6fa0
private theorem e114 : Cached.points 2 114 = p114 := by decide +kernel
private theorem v114 : p114.all Quick.check = true := by decide +kernel
private theorem c114 : CoreScan.checkConeAt 2 Quick.check (114 : Fin 128) = true := by
  rw [← Cached.all_points, e114]
  exact v114
private def p115 : List Vec := decodePoints 84 0xc5a317366ab70e5ed19b1b374b876d68d54d9c9dc3d83662d70d54e9cb9b335b86e874ed8d9aa5c3933a7af70c58e9aa5e396b866a74dcef1dadc3543a72578f5ce98ade3543e72c74cd2f1b99f3b53a6a778e48f9ecd92f83466d6cdd4e1dc59317346ab6ce50e1ebd9336346e96cecce1fc9a2f7b666c70dd2e9dc1a316b66aa70e4ee9eb9a335b66e870ecae9fc5b2f73866b74dd0f1dbdb316386a974e4cf1eb5b335386e774ec8f1fc1c2f6ba66a78dcef9db9c315ba6a878e4af9eb1c334ba6e678ec6f9f
private theorem e115 : Cached.points 2 115 = p115 := by decide +kernel
private theorem v115 : p115.all Quick.check = true := by decide +kernel
private theorem c115 : CoreScan.checkConeAt 2 Quick.check (115 : Fin 128) = true := by
  rw [← Cached.all_points, e115]
  exact v115
private def p116 : List Vec := decodePoints 84 0x98f473228a64d0ca923954452ac864551c8ba2919432a08e54914aa219134722a8a45d0c6b238d8451b4864451c89a2915431a88e359146c21897471328a26d0c69238d4451ac862551c4ba2899430b08e169142e219cd4739e8a7450cc823992453288654d1caaa29574322c8e461148d2198e473208a6490ca8a3953452aa864511c8b22918431ae8e365146da194f472a28a54d0c89239144522c863551c6ba28d9431308e269144e21910472248a4510c69a38d5451ae862591c4c2289a430b28e16d142ea1
private theorem e116 : Cached.points 2 116 = p116 := by decide +kernel
private theorem v116 : p116.all Quick.check = true := by decide +kernel
private theorem c116 : CoreScan.checkConeAt 2 Quick.check (116 : Fin 128) = true := by
  rw [← Cached.all_points, e116]
  exact v116
private def p117 : List Vec := decodePoints 108 0x98f512a49a45524c8a79544b22e8e64d34ab249194532a965611c8da1950512269a35924a9279154b1b08e551348ba48da452ac964651c6e21911511a89a25d2489a78d64b1328e455346c2489b4522e963691c4ea18d25112a9a161246a278974b0b48e359344ca485c451b09626d1c2f219cd533209e54d2ce7a89924d2aa927453cca25957473a69a65924aca298e532a29e4512cc8289534d22c926493caaa5918473289a55d248d2294f532249e3552ca8a89144d1ae9254d3c8b258d9472aa9a461246da2910531a69e2592c89288d54d130924513c6ba589a4722c9a365244e228d1531289e15d2c69a88964d0b2923553c4c2585b471ae9a269242ea2
private theorem e117 : Cached.points 2 117 = p117 := by decide +kernel
private theorem v117 : p117.all Quick.check = true := by decide +kernel
private theorem c117 : CoreScan.checkConeAt 2 Quick.check (117 : Fin 128) = true := by
  rw [← Cached.all_points, e117]
  exact v117
private def p118 : List Vec := decodePoints 96 0xb97316b066c64d56d1bad8355326e968e50d9da19393b47666cf4ae1fb583163266b68d54d9ba99354b46e86ce4ee1d9da3933676570f48e9fb19315b466a6cd52e1ba5a354366e770e4ce9d99b392b876474f46f1fada3153666970d50e9ba1b353b86e674e4af1d95c3923a76378f44f9fc162f7ae62e60cdac9ab57336306ab64dd4d1ca98374b272868eced9ebd72f73062d64cd8d1ab18335b26aa68dd2d9ca59374347276cecce1eb982f6b262c68cd6d9aad9335346a96cdd0e1ca1a373b672670ecae9eb592f63462b6ccd4e1aa9a334b66a870dcee9c9db3733872574ec8f1e
private theorem e118 : Cached.points 2 118 = p118 := by decide +kernel
private theorem v118 : p118.all Quick.check = true := by decide +kernel
private theorem c118 : CoreScan.checkConeAt 2 Quick.check (118 : Fin 128) = true := by
  rw [← Cached.all_points, e118]
  exact v118
private def p119 : List Vec := decodePoints 112 0xa523b42a76760ed099e9d63d3327a750fccb9f95a3f32a82561048da0a133b3ac76664ecea1e9973d2b47a654fcac1f91b3f2ac82465046e209d43b32e76568ecca9e9583d2367a558fc8c9f8dc3f22e82369044ea09953b2b07646cecab1e9193d1b87a45cfc6d1f89d3f1b08226d042f20a903b4a676858ecec9da513d4287a75cf4cd1ea123f3aa7e660fcad9f9d34132c82565048e20a513b4287675ceccd1da123d3aa7a660f4ad9e9d33f32c7e564fc8e1f994412ae82469046ea0a123b3aa76660ecad9d9d33d32c7a564f48e1e9943f2ae7e468fc6e9f955412308236d044f209d33b32c76564ec8e1d9943d2ae7a468f46e9e9553f2307e36cfc4f1f916411b282271042fa0
private theorem e119 : Cached.points 2 119 = p119 := by decide +kernel
private theorem v119 : p119.all Quick.check = true := by decide +kernel
private theorem c119 : CoreScan.checkConeAt 2 Quick.check (119 : Fin 128) = true := by
  rw [← Cached.all_points, e119]
  exact v119
private def p120 : List Vec := decodePoints 90 0x36c88e9892cb02785e52eb8aeb892cf0278de52fb8adb696d302795e530b8add696b2c2f9de531b8adf696b6c2f5d6632b8ae1696bac2f65662aa8ce3696bec2f6d662ba8cd349acef278dc52fb4adb616aeb2f95c530b4add616b2b2f554631b4adf616b6b2f5d4629a4ce1616bab2f65462aa4cd141abeb2f6d462ba4cd341a9e73775462ca4cd541aa273734c730b0add596b2a2f552628a0cdf596b6a2f5d2629a0ccf39abaa2f65262aa0cd139a9a6376d262ba0cd339a9e6372ca72ca0cd539aa263734a72490ed739aa66373ca72590ec719e
private theorem e120 : Cached.points 2 120 = p120 := by decide +kernel
private theorem v120 : p120.all Quick.check = true := by decide +kernel
private theorem c120 : CoreScan.checkConeAt 2 Quick.check (120 : Fin 128) = true := by
  rw [← Cached.all_points, e120]
  exact v120
private def p121 : List Vec := decodePoints 168 0xbb4376e26ecb8ddb99bb30375da6ecc8dd779baac375e26eab8dd359baf13b55c769aced581da6d3b454769bced161d9e93b45c767acecd41da2e3f3d67e6a0fcf69f9aa3f2ce7e6b0fcb49f9263f2d67e4a0fc729fbb3376e06ecb4ddb91bb2f375d86ecc4dd771baab375e06eab4dd351baf03b55a769a8ed579da6c3b452769b8ed159d9e83b45a767a8ecd39da2d3f3d47e69cfcf61f9a93f2cc7e6acfcb41f9253f2d47e49cfc721fbf4357626adb8d5d99ab703565a6adc8d5979aaec356626abb8d5559ab31395dc72aace5781caad394d472abce5361ca29394dc728ace4f41ca6e3d4567a7a0f5169e9ea3d34e7a7b0f4d49e9663d3567a5a0f4929e9ab412d08249504b520927411c8824a50473208a3411d082295043120c36357e66aec0d5fa9abb2356de6aed0d5b89ab2e356e66acc0d5769ab733966072bb4e5991caef3955872bc4e5571ca6b39560729b4e5151cab03d4da7a8a8f5379ea2c3d3d27a8b8f4f59e9a83d3da7a6a8f4b39e9ed413548259d04d6209694124c825ad0494208e5412548239d045220
private theorem e121 : Cached.points 2 121 = p121 := by decide +kernel
private theorem v121 : p121.all Quick.check = true := by decide +kernel
private theorem c121 : CoreScan.checkConeAt 2 Quick.check (121 : Fin 128) = true := by
  rw [← Cached.all_points, e121]
  exact v121
private def p122 : List Vec := decodePoints 162 0x2ed8bdba18b32335e06adccbd9898aef3355a6acc0bd7718aac334d46abcccd589aa6f3745a72ac0cd371aa2c373d4729b4cd159a9e93734e728c0dcf71c9ac3b2d47a7b4dcd59c9693b24e7a6a8dcb41c9263b1c87aedcbdba98b33335e26aabcddba17b32315e066ab8d5361bb312f5de62ab4cd359aa29375e866ac8d5381ba2e393d876ac4cd379aa2d373d6726a4ed3719a2c353d46e6a0e4b31da31373de726b4ecb59e9293f3dc6e6b0e4b51d9283d1cc7e6acdcb49c9273b1ca7a28cfdbb18b34335e46aac0dd9998af13355e6a9b4dd7818aae334d86a8a8dd599aa713745e727b4ed381aa2e373d8726a8ed169a9eb373527259cecf81c9ae3b2d87a4a8fcd69c96b3b2527a39cfcb51c9283b1cc7a290fe1d16bf82f76c62dd0cd991abf72d76a5edccc59899aef357685adc8bd9818aee335586addcc59a99af3355626e9bce59a18af2335606a9b8dd161caf13155e669b4d5159b9e9395686a9c8dd181c9ee3b3587a9c4d5179b9ed39356765a4f5171a9ec37354725a0ec931e
private theorem e122 : Cached.points 2 122 = p122 := by decide +kernel
private theorem v122 : p122.all Quick.check = true := by decide +kernel
private theorem c122 : CoreScan.checkConeAt 2 Quick.check (122 : Fin 128) = true := by
  rw [← Cached.all_points, e122]
  exact v122
private def p123 : List Vec := decodePoints 72 0xcb6238ea4b0d09df994bb22b6e25b1d0961993bf22976256dc0b59797c32277e252ec0adb796b2e2f5da62fc0a5d795b6e2d65a5ebb0c55599bf32776452dc4ad9816aef2f55c62ec4a5b815b2f2d5dc5eab4c53619b6f2b65c5abb4bd5618a6b334546acb4b57617aab314d4668a4d4f41bb302b5de5aab8bd3698a2c333d66abb8b55697a6c31456667a8d4d49baac2f4d6628a8ccf49a9a8372ce729a8c514999e83534e6e598e4929d
private theorem e123 : Cached.points 2 123 = p123 := by decide +kernel
private theorem v123 : p123.all Quick.check = true := by decide +kernel
private theorem c123 : CoreScan.checkConeAt 2 Quick.check (123 : Fin 128) = true := by
  rw [← Cached.all_points, e123]
  exact v123
private def p124 : List Vec := decodePoints 162 0x36b4c69619cab358546f3a8d6349bbe8396ce7709ce5d31db253d5487f3b0c63599bea356d26f0a4d5d41bb273954c76d98e5729da643d3c67f0acc5d519b29355506eda0d5739ba66393ca76a94e5121d9a33d2447f7b8beb698cec338d66afa8de9599caa358526eea0e5939dc68377ce72d98ed729ea643fa5a5f2b0c61599baa356526f1a8cdf49ab68375ce72998edd39bb263954a76890f4d19fc6c2f7d662da8cd749aa683775266ca0d5539ba263934a76b98dd329c9e43b2c67a388fed717d2d31958670acd67599c6a357d26eda0e6141bba73964c76a94f67697c6c317d666da8d61519ba9356506ea9ce5b39bae6394ca76790f61617bab3165466aa4d5b499ae8354ce6e798e5531ba25393487648cf75816e2f2fb5c634b4ce561aded31ad8673acd6351bbe939a546b2a4de141cba73b64c7b7bcb6b717ced318d866facd69618cab338546aea4dd941cc69357d06ed9ce5731da653da5c5b2b4be1618bab336546b1acc5f519b69355d06e99ce5d41ab273754c72894ecd21e
private theorem e124 : Cached.points 2 124 = p124 := by decide +kernel
private theorem v124 : p124.all Quick.check = true := by decide +kernel
private theorem c124 : CoreScan.checkConeAt 2 Quick.check (124 : Fin 128) = true := by
  rw [← Cached.all_points, e124]
  exact v124
private def p125 : List Vec := decodePoints 196 0xd2f358d872ea4f57320cee3585672da0f552a0cad357d472c9cf53220c6c3575272b98f511a0c6e3575672ba0f512a0c2d356d472a9cf4f220bec3565272998f4d1a0bab355d072894f4b120bad355d47289cf4b220b6c3555272798f491a0b2b354d072694f47120aea3544e72590f450a0cee3785676da0fe569bbea3b64e7f1b0ddd49dae63f8566eda0ed529fc2d376d476a9cfdf61bb293b4cc7eeacdd741da253f6d46ea9cecf21fb6c3755276798fd959ba683b34a7eba8dd139d9643f5526e798ec919fd2e378d676ea0fe769bc2a3b6ce7f2b0ddf49db263f8d66eea0ed729fc6d3775476b9cfe161bb693b54c7efacdd941da653f7546eb9ced121fbac375d276898fdb59baa83b3ca7eca8dd339d9a43f5d26e898ecb19faeb3745076594fd551b9e73b2487e9a4dcd31d8e33f4506e594ec511fdb0359da730a8f5b3a0d6f3595872fa4f59320d2e358d672ea0f572a0ced3585472d9cf55220cef3585872da4f55320cae357d672ca0f532a0c6d3575472b9cf51220c2c356d272a98f4f1a0c2e356d672aa0f4f2a0bed356547299cf4d220bac355d272898f4b1a0b6b3555072794f49120b6d355547279cf49220b2c354d272698f471a0aeb3545072594f45120aaa353ce72490f430a0
private theorem e125 : Cached.points 2 125 = p125 := by decide +kernel
private theorem v125 : p125.all Quick.check = true := by decide +kernel
private theorem c125 : CoreScan.checkConeAt 2 Quick.check (125 : Fin 128) = true := by
  rw [← Cached.all_points, e125]
  exact v125
private def p126 : List Vec := decodePoints 156 0xba5516c89ac8d25b2a7b244b5c68ec95357224aa3455ca96a911d31a1ae4515469a989255227a634b4448e9913511a49e2454489678d1cd121a23513c49a68524f1a79a24b2c28e68d34b124921452c6964891c70a1ba5536c89ec8d2db2a8b244d5c692c953d7225aa3475ca9aa912531a2ae4535469e9892d5228a634d444929913d11a59e2474489a78d24d122a23533c49e6852cf1a89a24d2c29268d3cb125921472c69a4892470a2b65536489eb8d2d92a8ae44d54692b953d5225a634754a9a9912511a2aa4534c69e8892d3228a234d3c4928913cf1a59a2473c89a68d24b1229e3533449e5852cd1a89624d2429258d3c91258e1472469a3892450a2c26557caa2e9135f329ba54f6c896e9945b2a6b24496cc9ec952d7223b6555648a2b8d3592a9ae44f54696b95455226a634954a9e9912d11a3aa4554c6a2889353229a234f3c49689144f1a69a2493c89e68d2cb1239e355344a258534d1a99624f2429658d4491268e1492469e3892c50a3
private theorem e126 : Cached.points 2 126 = p126 := by decide +kernel
private theorem v126 : p126.all Quick.check = true := by decide +kernel
private theorem c126 : CoreScan.checkConeAt 2 Quick.check (126 : Fin 128) = true := by
  rw [← Cached.all_points, e126]
  exact v126
private def p127 : List Vec := decodePoints 189 0x5d4a5b684b64e96b992d52a5b684764e8eb991d52a3a644764e86b990d52a1a644344686ba12d53a5a664b44a967912d53a3a664744a8e7911cd1a3a664344a867910cd1a19624344e967992cd2a59644b246967991cd2a3964472468e3891cd2a196443246863890c50a1ba94d6d09ac9d357326b684964e92b992552a4b27455cc8aa95153222ae84d54e9a9993512a6aa7494cc9289524f224a664544a8a79114d1a2a274d3cc9a69534b2269e64934a925912491a49a5452c88a48d147122be94b75096d9d2d9325ba8476ce8ec991d72a3b674364c86b950d5221b284b5ce96a992d32a5ae74754c8e9951d1223aa6434ca868910cf1a1a674b44c967952cd225a26473ca8e6911cb1a39e5433488658d0c91219a64b2ca964912c71a5965472488e38d1c5123924431c6862890c30a1c2a4d7d29aea135b3a6b264d7d292ea125b3a4b26495ca92ea115b3a2b26455ca8aa9115b4a6b284d5ce9aa993532a6b28495ce92a992532a4a24495ce8aa991532a2a24453c68aaa13533a6a264d3ca9a6913533a4a26493ca9269124b1a4a26453ca8a69114b1a2922453ce9a69934b2a69244d1c69a69924b2a4924491c69228924b2a2924451c68a2891430a2
private theorem e127 : Cached.points 2 127 = p127 := by decide +kernel
private theorem v127 : p127.all Quick.check = true := by decide +kernel
private theorem c127 : CoreScan.checkConeAt 2 Quick.check (127 : Fin 128) = true := by
  rw [← Cached.all_points, e127]
  exact v127
theorem tight_scan (c : Fin 128) : CoreScan.checkConeAt 2 Quick.check c = true := by
  fin_cases c
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
end OpenMath.A299896.CoreCertificate

theorem OMA.solution : type_of% @OMA.S_oeis_a299896.main :=
  OpenMath.A299896.BarHistogram.root_of_ledger OpenMath.A299896.BarData.model OpenMath.A299896.BarHistogram.ledger_checked (OpenMath.A299896.metric_of_tight_scan OpenMath.A299896.CoreCertificate.tight_scan)
