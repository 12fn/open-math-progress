import Mathlib
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


/-!
# OEIS A264946: 3 X n arrays with n copies of each of 0, 1, 2, no equal horizontal neighbors

Source: https://oeis.org/A264946
Credit: Sudharsan Rajendiran

A264946(n) (offset 1) is the number of 3 X n arrays containing n copies of each of the values
`0..2`, with no equal horizontal neighbors and new values introduced sequentially from 0.
Manuel Kauers and Christoph Koutschan conjectured (Mar 2023) a linear recurrence of order 9 and
degree 13 with polynomial coefficients; based on it, Vaclav Kotesovec conjectured (Mar 2023)
`a(n) ~ 3^(7/2) * 2^(3n - 5) / (Pi * n)`. We state both, as a conjunction: the recurrence (copied
verbatim from the entry, with `x = n` and `b k = a(n + k)`) for every `n ≥ 1`, and the asymptotic
equivalence over `ℝ`.

Conventions: an array is `v : Fin 3 → Fin n → Fin 3` (row `i`, column `j`). Horizontal neighbors
are `v i j` and `v i (j + 1)`. New values are introduced sequentially in row-major reading order
(this matches the examples in the entry): every value `c` smaller than an entry `v i j` already
occurs at some earlier position in that order. The definition is also meaningful for `n = 0`, but
only `n ≥ 1` is used.
-/

namespace OMA.S_oeis_a264946

/-- Position `(k, l)` comes strictly before `(i, j)` in row-major reading order. -/
def Before {n : ℕ} (k : Fin 3) (l : Fin n) (i : Fin 3) (j : Fin n) : Prop :=
  k < i ∨ (k = i ∧ l < j)

/-- The defining property of the arrays counted by A264946. -/
def Good (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
  (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l) ∧
  (∀ (i : Fin 3) (j : Fin n) (c : Fin 3), c < v i j →
    ∃ (k : Fin 3) (l : Fin n), Before k l i j ∧ v k l = c)

/-- A264946(n): the number of 3 X n arrays containing n copies of each of `0..2` with no equal
horizontal neighbors and new values introduced sequentially from 0. -/
noncomputable def a (n : ℕ) : ℕ :=
  open Classical in (Finset.univ.filter (Good n)).card

/-- The left-hand side of the conjectured order-9 recurrence, with `x = n` and `b k = a(n + k)`. -/
def R (x : ℤ) (b : ℕ → ℤ) : ℤ :=
  (x + 7)*(x + 9)*(x + 11)*(x + 12)*(1125*x^9 + 71100*x^8 + 1849290*x^7 + 25782456*x^6 +
    208721101*x^5 + 972463852*x^4 + 2219593700*x^3 + 50298752*x^2 - 10311481536*x -
    14857032960)*b 9 - (x + 8)*(x + 11)*(1125*x^11 + 105975*x^10 + 4287165*x^9 + 97635351*x^8 +
    1380358747*x^7 + 12566316081*x^6 + 73253605103*x^5 + 255547606333*x^4 + 398433897060*x^3 -
    409020958588*x^2 - 2573789550288*x - 2893020641280)*b 8 - (x + 7)*(55125*x^12 +
    5043150*x^11 + 203593785*x^10 + 4783109874*x^9 + 72494563771*x^8 + 740695604282*x^7 +
    5151899227595*x^6 + 23797245731102*x^5 + 66502991649164*x^4 + 73821686951912*x^3 -
    148787634331808*x^2 - 594255830565888*x - 585045220193280)*b 7 + (-111375*x^13 -
    10629900*x^12 - 452242260*x^11 - 11349359364*x^10 - 187042020462*x^9 - 2127929201500*x^8 -
    17043729555112*x^7 - 95651673757276*x^6 - 362118971182795*x^5 - 819923758737640*x^4 -
    569404973885116*x^3 + 2298397321892016*x^2 + 6690359386550016*x + 5779315376271360)*b 6 +
    4*(68625*x^13 + 6350850*x^12 + 262268790*x^11 + 6397257006*x^10 + 102643250092*x^9 +
    1138907266426*x^8 + 8907524302014*x^7 + 48769985579898*x^6 + 178866084976275*x^5 +
    380439835948764*x^4 + 162302253918524*x^3 - 1409022793603840*x^2 - 3584273436805056*x -
    2901502849512960)*b 5 + 8*(113625*x^13 + 10109475*x^12 + 400010115*x^11 + 9340598391*x^10 +
    143726469497*x^9 + 1536021852345*x^8 + 11649644036681*x^7 + 62442624371309*x^6 +
    227373943553018*x^5 + 494618567601008*x^4 + 295071232164264*x^3 - 1523160592469296*x^2 -
    4224581839405248*x - 3597712690682880)*b 4 + 16*(10125*x^13 + 791775*x^12 + 27734085*x^11 +
    599490219*x^10 + 9285055875*x^9 + 110260636645*x^8 + 1005826848007*x^7 + 6794028883657*x^6
    + 32142152171668*x^5 + 97251455731576*x^4 + 145564079336272*x^3 - 68830984119216*x^2 -
    616978454170176*x - 699609347458560)*b 3 - 16*(102375*x^13 + 8429850*x^12 + 302519490*x^11
    + 6252315786*x^10 + 82728789292*x^9 + 735119632054*x^8 + 4454619907050*x^7 +
    18120079094814*x^6 + 45886145527965*x^5 + 51009713975544*x^4 - 78118093654492*x^3 -
    396941915101552*x^2 - 632960801821824*x - 397766739363840)*b 2 - 64*(x + 1)*(28125*x^11 +
    2145375*x^10 + 69983925*x^9 + 1286257695*x^8 + 14737434403*x^7 + 109491713225*x^6 +
    526473720215*x^5 + 1544097805013*x^4 + 2140227079172*x^3 - 1382380121116*x^2 -
    9705594256208*x - 11040556116480)*x*b 1 - 512*(x - 1)*(x + 1)*(1125*x^9 + 81225*x^8 +
    2458590*x^7 + 40812786*x^6 + 406374277*x^5 + 2472650097*x^4 + 8781110488*x^3 +
    15058677204*x^2 + 1549576672*x - 21689733120)*x^2*b 0


end OMA.S_oeis_a264946

open OMA.S_oeis_a264946
namespace A264946Proof
instance goodDecidable (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Decidable (Good n v) := by
  unfold Good Before
  infer_instance

theorem a_zero : a 0 = 1 := by
  have h : ∀ v : Fin 3 → Fin 0 → Fin 3, Good 0 v := by
    intro v
    simp [Good]
  simp [a, h]

theorem a_one : a 1 = 1 := by
  unfold a
  trans (Finset.univ.filter (fun v : Fin 3 → Fin 1 → Fin 3 => Good 1 v)).card
  · congr 1
    ext v
    simp
  · decide +kernel

theorem good_first {n : ℕ} (hn : 0 < n) {v : Fin 3 → Fin n → Fin 3}
    (hv : Good n v) : v 0 ⟨0, hn⟩ = 0 := by
  by_contra h
  have hc : (0 : Fin 3) < v 0 ⟨0, hn⟩ := Fin.pos_iff_ne_zero.mpr h
  obtain ⟨k, l, hkl, _⟩ := hv.2.2 0 ⟨0, hn⟩ 0 hc
  change k.val < 0 ∨ (k = 0 ∧ l.val < 0) at hkl
  omega

theorem good_second {n : ℕ} (hn : 2 ≤ n) {v : Fin 3 → Fin n → Fin 3}
    (hv : Good n v) : v 0 ⟨1, by omega⟩ = 1 := by
  have h0 := good_first (by omega : 0 < n) hv
  have hne := hv.2.1 0 ⟨0, by omega⟩ ⟨1, by omega⟩ (by rfl)
  rw [h0] at hne
  by_contra h1
  have hc : (1 : Fin 3) < v 0 ⟨1, by omega⟩ := by
    have := (v 0 ⟨1, by omega⟩).isLt
    have hne' : (v 0 ⟨1, by omega⟩).val ≠ 0 := by simpa using Ne.symm hne
    have h1' : (v 0 ⟨1, by omega⟩).val ≠ 1 := by intro he; exact h1 (Fin.ext he)
    exact_mod_cast (by omega : 1 < (v 0 ⟨1, by omega⟩).val)
  obtain ⟨k,l,hkl,heq⟩ := hv.2.2 0 ⟨1, by omega⟩ 1 hc
  have hk : k = 0 := by rcases hkl with hkl | hkl <;> simp_all [Before]
  have hl : l = ⟨0, by omega⟩ := by
    subst k
    have : l.val < 1 := by simpa only [Before, Fin.lt_def, Fin.val_zero, not_lt_zero', false_or, true_and] using hkl
    apply Fin.ext
    simp only [Fin.val_mk]
    omega
  subst k
  rw [hl, h0] at heq
  exact (by decide : (0 : Fin 3) ≠ 1) heq

theorem sequential_of_first_two {n : ℕ} (hn : 2 ≤ n) {v : Fin 3 → Fin n → Fin 3}
    (h0 : v 0 ⟨0, by omega⟩ = 0) (h1 : v 0 ⟨1, by omega⟩ = 1) :
    ∀ (i : Fin 3) (j : Fin n) (c : Fin 3), c < v i j →
      ∃ k l, Before k l i j ∧ v k l = c := by
  intro i j c hc
  by_cases hi : i = 0
  · subst i
    by_cases hj : j.val = 0
    · have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
      rw [hj', h0] at hc
      exact False.elim ((not_lt_of_ge (Fin.zero_le _)) hc)
    by_cases hj1 : j.val = 1
    · have hj' : j = ⟨1, by omega⟩ := Fin.ext hj1
      rw [hj', h1] at hc
      have hc' : c = 0 := by apply Fin.ext; have := c.isLt; simp only [Fin.lt_def] at hc; simp; omega
      subst c
      exact ⟨0, ⟨0, by omega⟩, Or.inr ⟨rfl, by rw [hj']; exact Nat.zero_lt_one⟩, h0⟩
    · have hc' : c = 0 ∨ c = 1 := by
        have := (v 0 j).isLt
        simp only [Fin.lt_def] at hc
        have : c.val = 0 ∨ c.val = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases hc' with rfl | rfl
      · exact ⟨0, ⟨0, by omega⟩, Or.inr ⟨rfl, by show 0 < j.val; omega⟩, h0⟩
      · exact ⟨0, ⟨1, by omega⟩, Or.inr ⟨rfl, by show 1 < j.val; omega⟩, h1⟩
  · have hc' : c = 0 ∨ c = 1 := by
      have := (v i j).isLt
      simp only [Fin.lt_def] at hc
      have : c.val = 0 ∨ c.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    have hi' : (0 : Fin 3) < i := Fin.pos_iff_ne_zero.mpr hi
    rcases hc' with rfl | rfl
    · exact ⟨0, ⟨0, by omega⟩, Or.inl hi', h0⟩
    · exact ⟨0, ⟨1, by omega⟩, Or.inl hi', h1⟩

theorem good_iff_first_two {n : ℕ} (hn : 2 ≤ n) (v : Fin 3 → Fin n → Fin 3) :
    Good n v ↔
    (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
    (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l) ∧
    v 0 ⟨0, by omega⟩ = 0 ∧ v 0 ⟨1, by omega⟩ = 1 := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1, good_first (by omega) h, good_second hn h⟩
  · rintro ⟨hb,hp,h0,h1⟩
    exact ⟨hb,hp,sequential_of_first_two hn h0 h1⟩
end A264946Proof

namespace A264946Proof
open OMA.S_oeis_a264946

def BalancedProper (n : ℕ) (v : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ c : Fin 3, (Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n) ∧
  (∀ (i : Fin 3) (j l : Fin n), (l : ℕ) = j + 1 → v i j ≠ v i l)

instance balancedProperDecidable (n : ℕ) (v : Fin 3 → Fin n → Fin 3) :
    Decidable (BalancedProper n v) := by
  unfold BalancedProper
  infer_instance

def relabel {n : ℕ} (e : Equiv.Perm (Fin 3)) (v : Fin 3 → Fin n → Fin 3) :=
  fun i j => e (v i j)

theorem balancedProper_relabel {n : ℕ} (e : Equiv.Perm (Fin 3))
    {v : Fin 3 → Fin n → Fin 3} (h : BalancedProper n v) :
    BalancedProper n (relabel e v) := by
  constructor
  · intro c
    have he : (Finset.univ.filter (fun p : Fin 3 × Fin n => relabel e v p.1 p.2 = c)) =
        Finset.univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = e.symm c) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact e.eq_symm_apply.symm
    rw [he]
    exact h.1 (e.symm c)
  · intro i j l hlj heq
    exact h.2 i j l hlj (e.injective heq)

theorem exists_perm_first_two (x y : Fin 3) (h : x ≠ y) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = x ∧ e 1 = y := by
  revert x y
  decide +kernel

theorem perm_ext_first_two (e f : Equiv.Perm (Fin 3))
    (h0 : e 0 = f 0) (h1 : e 1 = f 1) : e = f := by
  have hh : ∀ e f : Equiv.Perm (Fin 3), e 0 = f 0 → e 1 = f 1 → e = f := by
    decide +kernel
  exact hh e f h0 h1

def relabelGood {n : ℕ} (p : Equiv.Perm (Fin 3) × {v // Good n v}) :
    {v // BalancedProper n v} :=
  ⟨relabel p.1 p.2.1, balancedProper_relabel p.1 ⟨p.2.2.1, p.2.2.2.1⟩⟩

theorem relabelGood_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (@relabelGood n) := by
  constructor
  · rintro ⟨e,v⟩ ⟨f,w⟩ h
    have heq : relabel e v.1 = relabel f w.1 := congrArg Subtype.val h
    have h0 : e 0 = f 0 := by
      have := congrFun (congrFun heq 0) (⟨0, by omega⟩ : Fin n)
      simpa only [relabel, good_first (by omega : 0 < n) v.2,
        good_first (by omega : 0 < n) w.2] using this
    have h1 : e 1 = f 1 := by
      have := congrFun (congrFun heq 0) (⟨1, by omega⟩ : Fin n)
      simpa only [relabel, good_second hn v.2, good_second hn w.2] using this
    have hef := perm_ext_first_two e f h0 h1
    subst f
    have hvw : v = w := by
      apply Subtype.ext
      funext i j
      exact e.injective (congrFun (congrFun heq i) j)
    subst w
    rfl
  · intro v
    have hne : v.1 0 ⟨0, by omega⟩ ≠ v.1 0 ⟨1, by omega⟩ :=
      v.2.2 0 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    obtain ⟨e,he0,he1⟩ := exists_perm_first_two _ _ hne
    have hg : Good n (relabel e.symm v.1) := by
      apply (good_iff_first_two hn _).mpr
      have hb := balancedProper_relabel e.symm v.2
      refine ⟨hb.1,hb.2,?_,?_⟩
      · simp only [relabel, ← he0, Equiv.symm_apply_apply]
      · simp only [relabel, ← he1, Equiv.symm_apply_apply]
    refine ⟨⟨e,⟨relabel e.symm v.1,hg⟩⟩,?_⟩
    apply Subtype.ext
    funext i j
    exact e.apply_symm_apply _

theorem balanced_count {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (BalancedProper n)).card = 6 * a n := by
  classical
  have h := Fintype.card_congr (Equiv.ofBijective (@relabelGood n) (relabelGood_bijective hn))
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] at h
  norm_num at h
  unfold a
  convert h.symm using 1
  congr 2
  ext v
  simp
end A264946Proof

namespace A264946Proof
open scoped BigOperators

variable {K : Type*} [CommSemiring K]

def rowState (x y z : K) : ℕ → Fin 3 → K
  | 0 => ![x,y,z]
  | n+1 => ![x*(rowState x y z n 1 + rowState x y z n 2),
      y*(rowState x y z n 0 + rowState x y z n 2),
      z*(rowState x y z n 0 + rowState x y z n 1)]

def rowTotal (x y z : K) (n : ℕ) : K := ∑ c, rowState x y z n c

theorem rowState_three (x y z : K) (n : ℕ) (c : Fin 3) :
    rowState x y z (n+3) c =
      (x*y+y*z+z*x)*rowState x y z (n+1) c + 2*(x*y*z)*rowState x y z n c := by
  fin_cases c <;> simp [rowState] <;> ring

theorem rowTotal_three (x y z : K) (n : ℕ) :
    rowTotal x y z (n+3) =
      (x*y+y*z+z*x)*rowTotal x y z (n+1) + 2*(x*y*z)*rowTotal x y z n := by
  simp only [rowTotal, rowState_three, Finset.sum_add_distrib, Finset.mul_sum]

theorem rowTotal_zero (x y z : K) : rowTotal x y z 0 = x+y+z := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring

theorem rowTotal_one (x y z : K) : rowTotal x y z 1 = 2*(x*y+y*z+z*x) := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring

theorem rowTotal_two (x y z : K) :
    rowTotal x y z 2 = (x+y+z)*(x*y+y*z+z*x) + 3*(x*y*z) := by
  simp [rowTotal, rowState, Fin.sum_univ_succ]
  ring
end A264946Proof

noncomputable section
namespace A264946Proof
open scoped BigOperators
open MvPolynomial Finset

def content {ι : Type*} [Fintype ι] (w : ι → Fin 3) : Fin 3 →₀ ℕ :=
  ∑ i, Finsupp.single (w i) 1

theorem content_apply {ι : Type*} [Fintype ι] (w : ι → Fin 3) (c : Fin 3) :
    content w c = (univ.filter (fun i => w i = c)).card := by
  classical
  simp [content, Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

def ProperRow {n : ℕ} (w : Fin n → Fin 3) : Prop :=
  ∀ j l : Fin n, (l : ℕ) = j + 1 → w j ≠ w l

instance properRowDecidable {n : ℕ} (w : Fin n → Fin 3) : Decidable (ProperRow w) := by
  unfold ProperRow
  infer_instance

def rowPolynomial (n : ℕ) : MvPolynomial (Fin 3) ℕ :=
  ∑ w : Fin n → Fin 3, if ProperRow w then monomial (content w) 1 else 0

def diagonal (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.onFinset univ (fun _ => n) (by simp)

@[simp] theorem diagonal_apply (n : ℕ) (c : Fin 3) : diagonal n c = n := rfl

theorem sum_content {n : ℕ} (v : Fin 3 → Fin n → Fin 3) :
    ∑ i, content (v i) = content (fun p : Fin 3 × Fin n => v p.1 p.2) := by
  simp only [content, Fintype.sum_prod_type]

theorem sum_content_diagonal_iff {n : ℕ} (v : Fin 3 → Fin n → Fin 3) :
    (∑ i, content (v i)) = diagonal n ↔
      ∀ c : Fin 3, (univ.filter (fun p : Fin 3 × Fin n => v p.1 p.2 = c)).card = n := by
  rw [sum_content, Finsupp.ext_iff]
  simp only [content_apply, diagonal_apply]

theorem cube_rowPolynomial (n : ℕ) :
    rowPolynomial n ^ 3 =
      ∑ v : Fin 3 → Fin n → Fin 3,
        if ∀ i, ProperRow (v i) then monomial (∑ i, content (v i)) 1 else 0 := by
  unfold rowPolynomial
  rw [Fintype.sum_pow]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fintype.prod_ite_zero, monomial_sum_one]
  congr 1

theorem coeff_cube_rowPolynomial (n : ℕ) :
    coeff (diagonal n) (rowPolynomial n ^ 3) =
      (univ.filter (BalancedProper n)).card := by
  classical
  rw [cube_rowPolynomial, coeff_sum]
  simp only [apply_ite (coeff (diagonal n)), coeff_monomial, coeff_zero,
    sum_content_diagonal_iff]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  simp only [← ite_and]
  congr 1
  exact propext and_comm

theorem count_as_coefficient {n : ℕ} (hn : 2 ≤ n) :
    6 * OMA.S_oeis_a264946.a n = coeff (diagonal n) (rowPolynomial n ^ 3) := by
  rw [coeff_cube_rowPolynomial, balanced_count hn]
end A264946Proof

namespace A264946Proof
open scoped BigOperators
open MvPolynomial Finset

lemma sum_cons {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n+1) → α) → M) :
    ∑ w, f w = ∑ c, ∑ w, f (Fin.cons c w) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f]
  rw [Fintype.sum_prod_type]
  rfl

lemma properRow_cons_cons {n : ℕ} (c d : Fin 3) (w : Fin n → Fin 3) :
    ProperRow (Fin.cons c (Fin.cons d w)) ↔ c ≠ d ∧ ProperRow (Fin.cons d w) := by
  constructor
  · intro h
    constructor
    · exact h 0 1 rfl
    · intro j l hlj
      exact h j.succ l.succ (by simpa using congrArg Nat.succ hlj)
  · rintro ⟨hcd,hw⟩ j
    refine Fin.cases ?_ (fun j => ?_) j
    · intro l hlj heq
      have hl : l = 1 := by apply Fin.ext; simpa using hlj
      rw [hl] at heq
      exact hcd heq
    · intro l hlj heq
      have hl : 0 < l.val := by omega
      let k : Fin (n+1) := ⟨l.val-1, by have := l.isLt; omega⟩
      have hk : l = k.succ := by apply Fin.ext; simp only [Fin.val_succ]; dsimp [k]; omega
      rw [hk] at hlj heq
      exact hw j k (by simpa using hlj) heq

lemma content_cons {n : ℕ} (c : Fin 3) (w : Fin n → Fin 3) :
    content (Fin.cons c w) = Finsupp.single c 1 + content w := by
  simp [content, Fin.sum_univ_succ]

lemma monomial_content_cons {n : ℕ} (c : Fin 3) (w : Fin n → Fin 3) :
    (monomial (content (Fin.cons c w)) 1 : MvPolynomial (Fin 3) ℕ) =
      X c * monomial (content w) 1 := by
  rw [content_cons, X, monomial_mul, one_mul]

noncomputable def headPolynomial (n : ℕ) (c : Fin 3) : MvPolynomial (Fin 3) ℕ :=
  ∑ w : Fin n → Fin 3,
    if ProperRow (Fin.cons c w) then monomial (content (Fin.cons c w)) 1 else 0

lemma rowPolynomial_sum_head (n : ℕ) :
    rowPolynomial (n+1) = ∑ c, headPolynomial n c := by
  unfold rowPolynomial headPolynomial
  exact sum_cons n _

lemma headPolynomial_zero (c : Fin 3) : headPolynomial 0 c = X c := by
  unfold headPolynomial
  have hp : ∀ w : Fin 0 → Fin 3, ProperRow (Fin.cons c w) := by
    intro w j l hlj
    have hj := j.isLt
    have hl := l.isLt
    omega
  simp [hp, content, X]

lemma headPolynomial_succ (n : ℕ) (c : Fin 3) :
    headPolynomial (n+1) c = X c * ∑ d : Fin 3, if c ≠ d then headPolynomial n d else 0 := by
  classical
  unfold headPolynomial
  rw [sum_cons]
  simp only [properRow_cons_cons, monomial_content_cons, ite_and]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hcd : c = d
  · simp [hcd]
  · simp only [if_pos hcd]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> simp

lemma headPolynomial_eq_state (n : ℕ) (c : Fin 3) :
    headPolynomial n c = rowState (X 0) (X 1) (X 2) n c := by
  induction n generalizing c with
  | zero =>
    rw [headPolynomial_zero]
    fin_cases c <;> rfl
  | succ n ih =>
    rw [headPolynomial_succ]
    simp_rw [ih]
    fin_cases c <;> simp [rowState, Fin.sum_univ_succ]

lemma rowPolynomial_eq_total (n : ℕ) :
    rowPolynomial (n+1) = rowTotal (X 0) (X 1) (X 2) n := by
  rw [rowPolynomial_sum_head]
  simp only [headPolynomial_eq_state, rowTotal]

lemma rowPolynomial_recurrence (n : ℕ) :
    rowPolynomial (n+4) =
      (X 0*X 1+X 1*X 2+X 2*X 0)*rowPolynomial (n+2) +
      2*(X 0*X 1*X 2)*rowPolynomial (n+1) := by
  have h := rowTotal_three (X 0 : MvPolynomial (Fin 3) ℕ) (X 1) (X 2) n
  simpa only [← rowPolynomial_eq_total, Nat.add_assoc, Nat.reduceAdd] using h
end A264946Proof

namespace A264946Proof
open MvPolynomial Finset
noncomputable section

def balancedExponent : (Fin 3 →₀ ℕ) →+ (Fin 2 → ℤ) where
  toFun d := ![(d 0:ℤ)-d 2, (d 1:ℤ)-d 2]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp; all_goals ring

lemma degree_three (d : Fin 3 →₀ ℕ) : d.degree = d 0+d 1+d 2 := by
  change d.sum (fun _ m => m) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_succ, add_assoc]

lemma balancedExponent_injOn (N : ℕ) :
    Set.InjOn balancedExponent {d | d.degree = N} := by
  intro d hd e he h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  change (d 0:ℤ)-d 2=(e 0:ℤ)-e 2 at h0
  change (d 1:ℤ)-d 2=(e 1:ℤ)-e 2 at h1
  have hd' : d 0+d 1+d 2 = N := by simpa [degree_three] using hd
  have he' : e 0+e 1+e 2 = N := by simpa [degree_three] using he
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

def laurentProjection (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* AddMonoidAlgebra K (Fin 2 → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom K balancedExponent

lemma laurentProjection_coeff {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (N : ℕ) (hp : p.IsHomogeneous N)
    (d : Fin 3 →₀ ℕ) (hd : d.degree = N) :
    (laurentProjection K p).coeff (balancedExponent d) = coeff d p := by
  apply Finsupp.mapDomain_apply' {d | d.degree = N} (AddMonoidAlgebra.coeff p) _
    (balancedExponent_injOn N) hd
  intro e he
  by_contra h
  exact (MvPolynomial.mem_support_iff.mp he) (hp.coeff_eq_zero h)

lemma balancedExponent_diagonal (n : ℕ) : balancedExponent (diagonal n) = 0 := by
  ext i
  fin_cases i <;> simp [balancedExponent]

lemma laurentProjection_constant {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (n : ℕ) (hp : p.IsHomogeneous (3*n)) :
    (laurentProjection K p).coeff 0 = coeff (diagonal n) p := by
  rw [← balancedExponent_diagonal n]
  apply laurentProjection_coeff p (3*n) hp
  simp [degree_three, show n+n+n=3*n by omega]

lemma content_degree {ι : Type*} [Fintype ι] (w : ι → Fin 3) :
    (content w).degree = Fintype.card ι := by
  simp [content, map_sum]

lemma rowPolynomial_homogeneous (n : ℕ) : (rowPolynomial n).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro w hw
  split_ifs
  · apply isHomogeneous_monomial
    simpa using content_degree w
  · exact (homogeneousSubmodule (Fin 3) ℕ n).zero_mem

lemma count_as_constant (n : ℕ) (hn : 2 ≤ n) :
    (laurentProjection ℕ (rowPolynomial n)^3).coeff 0 = 6*OMA.S_oeis_a264946.a n := by
  rw [← map_pow, laurentProjection_constant _ n (by simpa [mul_comm] using (rowPolynomial_homogeneous n).pow 3)]
  exact (count_as_coefficient hn).symm
end
end A264946Proof

namespace A264946Proof
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 2000000 in
theorem cube_recurrence (v r : K) (p : ℕ → K)
    (hp : ∀ n, p (n+3) = v*p (n+1)+2*r*p n) (n : ℕ) :
    (1) * p (n + 10) ^ 3 +
      (-2 * r) * p (n + 9) ^ 3 +
      (-2 * v^3) * p (n + 8) ^ 3 +
      (-24 * r^3) * p (n + 7) ^ 3 +
      (48 * r^4 - 8 * r^2 * v^3 + v^6) * p (n + 6) ^ 3 +
      (-40 * r^3 * v^3 + 2 * r * v^6) * p (n + 5) ^ 3 +
      (192 * r^6 + 32 * r^4 * v^3 - 4 * r^2 * v^6) * p (n + 4) ^ 3 +
      (-384 * r^7 + 160 * r^5 * v^3 - 8 * r^3 * v^6) * p (n + 3) ^ 3 +
      (64 * r^6 * v^3) * p (n + 2) ^ 3 +
      (-512 * r^9 + 128 * r^7 * v^3) * p (n + 1) ^ 3 +
      (1024 * r^10) * p (n + 0) ^ 3 = 0 := by
  have h3 := hp (n+0)
  have h4 := hp (n+1)
  have h5 := hp (n+2)
  have h6 := hp (n+3)
  have h7 := hp (n+4)
  have h8 := hp (n+5)
  have h9 := hp (n+6)
  have h10 := hp (n+7)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at h3 h4 h5 h6 h7 h8 h9 h10
  rw [h10, h9, h8, h7, h6, h5, h4, h3]
  ring
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

def doubledRow (u v : K) : ℕ → K
  | 0 => 3
  | 1 => 2*u
  | 2 => 4*v
  | n+3 => v*doubledRow u v (n+1)+2*doubledRow u v n

def cubeDenominator (v : K) : PowerSeries K :=
  C (1)*X^0 +
    C (-2)*X^1 +
    C (-2*v^3)*X^2 +
    C (-24)*X^3 +
    C (v^6 - 8*v^3 + 48)*X^4 +
    C (2*v^6 - 40*v^3)*X^5 +
    C (-4*v^6 + 32*v^3 + 192)*X^6 +
    C (-8*v^6 + 160*v^3 - 384)*X^7 +
    C (64*v^3)*X^8 +
    C (128*v^3 - 512)*X^9 +
    C (1024)*X^10

def cubeNumerator (u v : K) : PowerSeries K :=
  C (27)*X^0 +
    C (8*u^3 - 54)*X^1 +
    C (-16*u^3 + 10*v^3)*X^2 +
    C (-8*u^3*v^3 + 72*u^2*v^2 + 216*u*v - 128*v^3 - 432)*X^3 +
    C (-16*u^3*v^3 - 128*u^3 + 48*u^2*v^2 + 192*u*v^4 - 432*u*v - 37*v^6 - 216*v^3 + 864)*X^4 +
    C (-64*u^3*v^3 + 256*u^3 + 24*u^2*v^5 - 384*u^2*v^2 + 360*u*v^4 - 74*v^6 - 304*v^3)*X^5 +
    C (-128*u^3*v^3 + 48*u^2*v^5 + 576*u^2*v^2 - 48*u*v^4 - 1728*u*v - 44*v^6 + 176*v^3 + 1728)*X^6 +
    C (512*u^3 - 1536*u^2*v^2 + 672*u*v^4 + 3456*u*v - 88*v^6 - 864*v^3 - 3456)*X^7 +
    C (-1024*u^3 + 768*u^2*v^2 - 192*u*v^4 + 64*v^3)*X^8 +
    C (-128*v^3)*X^9

lemma cubeDenominator_factor (v : K) : cubeDenominator v =
    (1-2*X)*((1-2*X)^3-C (v^3)*X^2)*
      ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2) := by
  simp only [cubeDenominator, map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_neg]
  ring

set_option maxHeartbeats 4000000 in
lemma cube_generating_identity (u v : K) :
    cubeDenominator v * mk (fun n => doubledRow u v n ^ 3) = cubeNumerator u v := by
  ext n
  by_cases hn : n < 10
  · interval_cases n <;>
      simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
        coeff_X_pow_mul', coeff_mk, coeff_X_pow] <;> norm_num [doubledRow] <;> ring
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+10 := ⟨n-10, by omega⟩
    have h := cube_recurrence v (1:K) (doubledRow u v) (fun _ => by simp only [doubledRow, mul_one]) m
    simp only [pow_one, one_pow, mul_one, Nat.add_zero, one_mul] at h
    simp only [cubeDenominator, cubeNumerator, add_mul, mul_assoc, map_add, coeff_C_mul,
      coeff_X_pow_mul', coeff_mk, coeff_X_pow]
    simp only [show 0 ≤ m+10 by omega, show 1 ≤ m+10 by omega, show 2 ≤ m+10 by omega, show 3 ≤ m+10 by omega, show 4 ≤ m+10 by omega, show 5 ≤ m+10 by omega, show 6 ≤ m+10 by omega, show 7 ≤ m+10 by omega, show 8 ≤ m+10 by omega, show 9 ≤ m+10 by omega, show 10 ≤ m+10 by omega, if_true, show ¬m+10=0 by omega, show ¬m+10=1 by omega, show ¬m+10=2 by omega, show ¬m+10=3 by omega, show ¬m+10=4 by omega, show ¬m+10=5 by omega, show ¬m+10=6 by omega, show ¬m+10=7 by omega, show ¬m+10=8 by omega, show ¬m+10=9 by omega, if_false, mul_zero, add_zero, show m+10-0=m+10 by omega, show m+10-1=m+9 by omega, show m+10-2=m+8 by omega, show m+10-3=m+7 by omega, show m+10-4=m+6 by omega, show m+10-5=m+5 by omega, show m+10-6=m+4 by omega, show m+10-7=m+3 by omega, show m+10-8=m+2 by omega, show m+10-9=m+1 by omega, show m+10-10=m+0 by omega]
    convert h using 1 <;> ring
end
end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section
abbrev LaurentRing := AddMonoidAlgebra ℝ (Fin 2 → ℤ)
def laurentU : LaurentRing := laurentProjection ℝ (X 0+X 1+X 2)
def laurentV : LaurentRing := laurentProjection ℝ (X 0*X 1+X 1*X 2+X 2*X 0)

def constantTerm : LaurentRing →ₗ[ℝ] ℝ where
  toFun p := p.coeff 0
  map_add' p q := by simp
  map_smul' c p := by simp

lemma laurentProjection_xyz :
    laurentProjection ℝ (X 0*X 1*X 2) = (1:LaurentRing) := by
  simp only [X, monomial_mul, one_mul]
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  have h : balancedExponent ((Finsupp.single 0 1+Finsupp.single 1 1)+Finsupp.single 2 1)=0 := by
    ext i
    fin_cases i <;> norm_num [balancedExponent, Finsupp.single_apply]
  rw [h]
  rfl

lemma laurentProjection_xyz_product :
    laurentProjection ℝ (X 0)*laurentProjection ℝ (X 1)*laurentProjection ℝ (X 2) = (1:LaurentRing) := by
  rw [← map_mul, ← map_mul, laurentProjection_xyz]

def rowLaurent (n : ℕ) : LaurentRing :=
  laurentProjection ℝ (MvPolynomial.map (Nat.castRingHom ℝ) (rowPolynomial n))

lemma rowLaurent_one : rowLaurent 1 = laurentU := by
  simp [rowLaurent, rowPolynomial_eq_total 0, rowTotal_zero, laurentU]
lemma rowLaurent_two : rowLaurent 2 = 2*laurentV := by
  simp only [rowLaurent, rowPolynomial_eq_total 1, rowTotal_one, map_add, map_mul, map_ofNat, map_X, laurentV]
lemma rowLaurent_three : rowLaurent 3 = laurentU*laurentV+3 := by
  simp only [rowLaurent, rowPolynomial_eq_total 2, rowTotal_two, map_add, map_mul,
    map_ofNat, map_X, laurentProjection_xyz_product, mul_one, laurentU, laurentV]

lemma rowLaurent_recurrence (n : ℕ) :
    rowLaurent (n+4) = laurentV*rowLaurent (n+2)+2*rowLaurent (n+1) := by
  simp only [rowLaurent, rowPolynomial_recurrence, map_add, map_mul, map_ofNat, map_X,
    laurentProjection_xyz_product, mul_one, laurentV]

lemma doubledRow_eq_rowLaurent (n : ℕ) (hn : 1 ≤ n) :
    doubledRow laurentU laurentV n = 2*rowLaurent n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 4
    · interval_cases n
      · simp [doubledRow, rowLaurent_one]
      · simp [doubledRow, rowLaurent_two]; ring
      · simp [doubledRow, rowLaurent_three]; ring
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4, by omega⟩
      rw [show m+4=(m+1)+3 by omega, doubledRow]
      rw [show m+1+1=m+2 by omega, ih (m+2) (by omega) (by omega),
        ih (m+1) (by omega) (by omega)]
      rw [show m+1+3=m+4 by omega, rowLaurent_recurrence]
      ring

lemma rowLaurent_count (n : ℕ) (hn : 2 ≤ n) :
    constantTerm (rowLaurent n^3) = (6*OMA.S_oeis_a264946.a n:ℕ) := by
  change (laurentProjection ℝ (MvPolynomial.map (Nat.castRingHom ℝ) (rowPolynomial n))^3).coeff 0 = _
  rw [← map_pow, ← map_pow]
  rw [laurentProjection_constant _ n (by
    simpa [mul_comm] using ((rowPolynomial_homogeneous n).pow 3).map (Nat.castRingHom ℝ))]
  rw [coeff_map, ← count_as_coefficient hn]
  rfl

lemma doubledRow_count (n : ℕ) (hn : 2 ≤ n) :
    constantTerm (doubledRow laurentU laurentV n^3) = 48*(OMA.S_oeis_a264946.a n:ℝ) := by
  rw [doubledRow_eq_rowLaurent n (by omega), mul_pow]
  have he : (2:LaurentRing)^3 = algebraMap ℝ LaurentRing 8 := by simp only [map_ofNat]; norm_num
  rw [he, ← Algebra.smul_def, map_smul, smul_eq_mul, rowLaurent_count n hn]
  push_cast
  ring
end
end A264946Proof

namespace A264946Proof
open MvPolynomial Finset
noncomputable section

def exponent3 (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a,b,c]
@[simp] lemma exponent3_apply0 (a b c : ℕ) : exponent3 a b c 0 = a := rfl
@[simp] lemma exponent3_apply1 (a b c : ℕ) : exponent3 a b c 1 = b := rfl
@[simp] lemma exponent3_apply2 (a b c : ℕ) : exponent3 a b c 2 = c := rfl

def complementExponent : (Fin 3 →₀ ℕ) →+ (Fin 3 →₀ ℕ) where
  toFun d := exponent3 (d 1+d 2) (d 0+d 2) (d 0+d 1)
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' d e := by ext i; fin_cases i <;> simp; all_goals omega

lemma complementExponent_injective : Function.Injective complementExponent := by
  intro d e h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  have h2 := DFunLike.congr_fun h 2
  change d 1+d 2=e 1+e 2 at h0
  change d 0+d 2=e 0+e 2 at h1
  change d 0+d 1=e 0+e 1 at h2
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

def complementPolynomial (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
  AddMonoidAlgebra.mapDomainRingHom K complementExponent

lemma complementPolynomial_coeff {K : Type*} [CommSemiring K]
    (p : MvPolynomial (Fin 3) K) (d : Fin 3 →₀ ℕ) :
    coeff (complementExponent d) (complementPolynomial K p) = coeff d p := by
  exact Finsupp.mapDomain_apply complementExponent_injective (AddMonoidAlgebra.coeff p) d

lemma complementPolynomial_X {K : Type*} [CommSemiring K] (i : Fin 3) :
    complementPolynomial K (X i) =
      ![X 1*X 2, X 0*X 2, X 0*X 1] i := by
  change AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  fin_cases i <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, X, monomial_mul, mul_one]
  all_goals congr 1; ext j; fin_cases j <;> simp [complementExponent, exponent3]

lemma complementPolynomial_sumX {K : Type*} [CommSemiring K] :
    complementPolynomial K (X 0+X 1+X 2) = X 0*X 1+X 1*X 2+X 2*X 0 := by
  simp only [map_add, complementPolynomial_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  simp only [Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  ring

lemma coeff_pair_power {K : Type*} [CommSemiring K] (a b c n : ℕ) :
    coeff (exponent3 (b+c) (a+c) (a+b))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) K)^n) =
      if a+b+c=n then ((a+b+c).factorial / (a.factorial*b.factorial*c.factorial) : ℕ) else 0 := by
  have h := complementPolynomial_coeff ((X 0+X 1+X 2 : MvPolynomial (Fin 3) K)^n)
    (exponent3 a b c)
  rw [map_pow, complementPolynomial_sumX] at h
  change coeff (exponent3 (b+c) (a+c) (a+b)) _ = _ at h
  rw [h]
  have hs : (X 0+X 1+X 2 : MvPolynomial (Fin 3) K) = ∑ i : Fin 3, X i := by simp [Fin.sum_univ_succ, add_assoc]
  rw [hs, coeff_sum_X_pow_of_fintype]
  have hd : (exponent3 a b c).sum (fun _ m => m) = a+b+c := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fin.sum_univ_succ, add_assoc]
  have hm : (exponent3 a b c).multinomial = (a+b+c).factorial/(a.factorial*b.factorial*c.factorial) := by
    rw [← Finsupp.multinomial_of_support_subset (s := univ) (subset_univ _)]
    exact Nat.multinomial_univ_three a b c
  rw [hd,hm]

lemma coeff_balanced_pair_power {K : Type*} [CommSemiring K] (m : ℕ) :
    coeff (exponent3 (2*m) (2*m) (2*m))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) K)^(3*m)) =
      ((3*m).factorial / m.factorial^3 : ℕ) := by
  convert coeff_pair_power (K := K) m m m (3*m) using 1 <;> ring_nf
  simp
end
end A264946Proof

namespace A264946Proof
open MvPolynomial Finset
noncomputable section

def triCoeff (a b c : ℕ) : ℝ := (a+b+c).factorial /
  ((a.factorial:ℝ)*b.factorial*c.factorial)

lemma multinomial_three_real (a b c : ℕ) :
    (((a+b+c).factorial/(a.factorial*b.factorial*c.factorial) : ℕ):ℝ) = triCoeff a b c := by
  have h := Nat.multinomial_spec univ ![a,b,c]
  rw [Nat.multinomial_univ_three] at h
  simp [Fin.prod_univ_succ, Fin.sum_univ_succ, add_assoc, mul_assoc] at h
  unfold triCoeff
  apply (eq_div_iff (by positivity)).mpr
  have hh : ((a.factorial:ℝ)*b.factorial*c.factorial)*
      (((a+b+c).factorial/(a.factorial*b.factorial*c.factorial):ℕ):ℝ) = (a+b+c).factorial := by
    norm_cast
    simpa only [add_assoc, mul_assoc] using h
  nlinarith [hh]

lemma coeff_pair_power_real (a b c : ℕ) :
    coeff (exponent3 (b+c) (a+c) (a+b))
      ((X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(a+b+c)) = triCoeff a b c := by
  rw [coeff_pair_power, if_pos rfl, multinomial_three_real]

lemma coeff_mixed_monomial (a b c m : ℕ) :
    coeff (exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c))
      (monomial (exponent3 a b c) (1:ℝ)*
      (X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+a+b+c)) =
      triCoeff (m+a) (m+b) (m+c) := by
  have he : exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c) =
      exponent3 a b c + exponent3 ((m+b)+(m+c)) ((m+a)+(m+c)) ((m+a)+(m+b)) := by
    ext i
    fin_cases i <;> simp <;> omega
  rw [he, coeff_monomial_mul, one_mul]
  convert coeff_pair_power_real (m+a) (m+b) (m+c) using 1 <;> congr 2 <;> omega

lemma monomial_exponent3 (a b c : ℕ) :
    (monomial (exponent3 a b c) 1 : MvPolynomial (Fin 3) ℝ) = X 0^a*X 1^b*X 2^c := by
  simp only [X_pow_eq_monomial, monomial_mul, one_mul]
  apply congrArg (fun d => (monomial d (1:ℝ) : MvPolynomial (Fin 3) ℝ))
  ext i
  fin_cases i <;> simp [exponent3]

lemma coeff_mixed_X (a b c m : ℕ) :
    coeff (exponent3 (2*m+a+b+c) (2*m+a+b+c) (2*m+a+b+c))
      (X 0^a*X 1^b*X 2^c*
      (X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+a+b+c)) =
      triCoeff (m+a) (m+b) (m+c) := by
  rw [← monomial_exponent3]
  exact coeff_mixed_monomial a b c m

lemma triCoeff_perm01 (a b c : ℕ) : triCoeff a b c = triCoeff b a c := by
  unfold triCoeff
  rw [Nat.add_comm a b, mul_comm (a.factorial:ℝ) (b.factorial:ℝ)]

lemma triCoeff_perm12 (a b c : ℕ) : triCoeff a b c = triCoeff a c b := by
  unfold triCoeff
  congr 1
  · congr 2; omega
  · ring
end
end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section

lemma mixed_power_1 (m : ℕ) :
  coeff (exponent3 (2*m+1) (2*m+1) (2*m+1))
    ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    1*triCoeff (m+0) (m+0) (m+1)+1*triCoeff (m+0) (m+1) (m+0)+1*triCoeff (m+1) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 1 m
  rw [show 2*m+0+0+1=2*m+1 by omega, show 3*m+0+0+1=3*m+1 by omega] at h0
  have h1 := coeff_mixed_X 0 1 0 m
  rw [show 2*m+0+1+0=2*m+1 by omega, show 3*m+0+1+0=3*m+1 by omega] at h1
  have h2 := coeff_mixed_X 1 0 0 m
  rw [show 2*m+1+0+0=2*m+1 by omega, show 3*m+1+0+0=3*m+1 by omega] at h2
  have hp : ((X 0+X 1+X 2)^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^0*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1))+C (1:ℝ)*(X 0^1*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2]

lemma mixed_power_2 (m : ℕ) :
  coeff (exponent3 (2*m+2) (2*m+2) (2*m+2))
    ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    1*triCoeff (m+0) (m+0) (m+2)+2*triCoeff (m+0) (m+1) (m+1)+1*triCoeff (m+0) (m+2) (m+0)+2*triCoeff (m+1) (m+0) (m+1)+2*triCoeff (m+1) (m+1) (m+0)+1*triCoeff (m+2) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 2 m
  rw [show 2*m+0+0+2=2*m+2 by omega, show 3*m+0+0+2=3*m+2 by omega] at h0
  have h1 := coeff_mixed_X 0 1 1 m
  rw [show 2*m+0+1+1=2*m+2 by omega, show 3*m+0+1+1=3*m+2 by omega] at h1
  have h2 := coeff_mixed_X 0 2 0 m
  rw [show 2*m+0+2+0=2*m+2 by omega, show 3*m+0+2+0=3*m+2 by omega] at h2
  have h3 := coeff_mixed_X 1 0 1 m
  rw [show 2*m+1+0+1=2*m+2 by omega, show 3*m+1+0+1=3*m+2 by omega] at h3
  have h4 := coeff_mixed_X 1 1 0 m
  rw [show 2*m+1+1+0=2*m+2 by omega, show 3*m+1+1+0=3*m+2 by omega] at h4
  have h5 := coeff_mixed_X 2 0 0 m
  rw [show 2*m+2+0+0=2*m+2 by omega, show 3*m+2+0+0=3*m+2 by omega] at h5
  have hp : ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^0*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^0*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (2:ℝ)*(X 0^1*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2))+C (1:ℝ)*(X 0^2*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5]

lemma mixed_power_3 (m : ℕ) :
  coeff (exponent3 (2*m+3) (2*m+3) (2*m+3))
    ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    1*triCoeff (m+0) (m+0) (m+3)+3*triCoeff (m+0) (m+1) (m+2)+3*triCoeff (m+0) (m+2) (m+1)+1*triCoeff (m+0) (m+3) (m+0)+3*triCoeff (m+1) (m+0) (m+2)+6*triCoeff (m+1) (m+1) (m+1)+3*triCoeff (m+1) (m+2) (m+0)+3*triCoeff (m+2) (m+0) (m+1)+3*triCoeff (m+2) (m+1) (m+0)+1*triCoeff (m+3) (m+0) (m+0) := by
  have h0 := coeff_mixed_X 0 0 3 m
  rw [show 2*m+0+0+3=2*m+3 by omega, show 3*m+0+0+3=3*m+3 by omega] at h0
  have h1 := coeff_mixed_X 0 1 2 m
  rw [show 2*m+0+1+2=2*m+3 by omega, show 3*m+0+1+2=3*m+3 by omega] at h1
  have h2 := coeff_mixed_X 0 2 1 m
  rw [show 2*m+0+2+1=2*m+3 by omega, show 3*m+0+2+1=3*m+3 by omega] at h2
  have h3 := coeff_mixed_X 0 3 0 m
  rw [show 2*m+0+3+0=2*m+3 by omega, show 3*m+0+3+0=3*m+3 by omega] at h3
  have h4 := coeff_mixed_X 1 0 2 m
  rw [show 2*m+1+0+2=2*m+3 by omega, show 3*m+1+0+2=3*m+3 by omega] at h4
  have h5 := coeff_mixed_X 1 1 1 m
  rw [show 2*m+1+1+1=2*m+3 by omega, show 3*m+1+1+1=3*m+3 by omega] at h5
  have h6 := coeff_mixed_X 1 2 0 m
  rw [show 2*m+1+2+0=2*m+3 by omega, show 3*m+1+2+0=3*m+3 by omega] at h6
  have h7 := coeff_mixed_X 2 0 1 m
  rw [show 2*m+2+0+1=2*m+3 by omega, show 3*m+2+0+1=3*m+3 by omega] at h7
  have h8 := coeff_mixed_X 2 1 0 m
  rw [show 2*m+2+1+0=2*m+3 by omega, show 3*m+2+1+0=3*m+3 by omega] at h8
  have h9 := coeff_mixed_X 3 0 0 m
  rw [show 2*m+3+0+0=2*m+3 by omega, show 3*m+3+0+0=3*m+3 by omega] at h9
  have hp : ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    C (1:ℝ)*(X 0^0*X 1^0*X 2^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^1*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^0*X 1^2*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^0*X 1^3*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^0*X 2^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (6:ℝ)*(X 0^1*X 1^1*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^1*X 1^2*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^0*X 2^1*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (3:ℝ)*(X 0^2*X 1^1*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3))+C (1:ℝ)*(X 0^3*X 1^0*X 2^0*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) := by norm_num only [map_ofNat, map_one]; ring
  rw [hp]
  simp only [coeff_add, coeff_C_mul, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
end
end A264946Proof

namespace A264946Proof
open Filter
open scoped Topology

noncomputable def hyperCoeff (n : ℕ) : ℝ := ((3*n).factorial : ℝ) / (n.factorial : ℝ)^3

lemma hyperCoeff_stirling (n : ℕ) (hn : 0 < n) :
    hyperCoeff n * n / 27^n =
      Real.sqrt 3 / 2 * (Stirling.stirlingSeq (3*n) / Stirling.stirlingSeq n ^ 3) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp 1 ≠ 0 := (Real.exp_pos _).ne'
  have hs : Real.sqrt (2*(n:ℝ)) ≠ 0 := by positivity
  have hs3 : Real.sqrt (2*(3*(n:ℝ))) = Real.sqrt 3 * Real.sqrt (2*(n:ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3)]
    congr 1
    ring
  have hp : ((3*(n:ℝ))/Real.exp 1)^(3*n) =
      27^n * ((n:ℝ)/Real.exp 1)^(3*n) := by
    rw [show 3*(n:ℝ)/Real.exp 1 = 3*((n:ℝ)/Real.exp 1) by ring, mul_pow]
    rw [pow_mul]
    norm_num
  have hs_sq : Real.sqrt (2*(n:ℝ))^2 = 2*(n:ℝ) := Real.sq_sqrt (by positivity)
  have hs3_sq : Real.sqrt (3:ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold hyperCoeff Stirling.stirlingSeq
  push_cast
  rw [hs3, hp]
  rw [pow_mul]
  field_simp
  simp only [← div_pow, ← pow_mul]
  rw [Real.sq_sqrt (by positivity)]
  congr 1 <;> ring

lemma hyperCoeff_limit :
    Tendsto (fun n : ℕ => hyperCoeff n * n / 27^n) atTop
      (𝓝 (Real.sqrt 3 / (2*Real.pi))) := by
  have ht : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 3*n) tendsto_id
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp ht).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.pow 3) (pow_ne_zero _ hpi)
  have hh := h.const_mul (Real.sqrt 3 / 2)
  have he : Real.sqrt 3 / 2 * (Real.sqrt Real.pi / Real.sqrt Real.pi^3) =
      Real.sqrt 3 / (2*Real.pi) := by
    have hs := Real.sq_sqrt Real.pi_pos.le
    field_simp
    nlinarith
  rw [he] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hyperCoeff_stirling n hn).symm

lemma hyperCoeff_recurrence (n : ℕ) :
    ((n:ℝ)+1)^2 * hyperCoeff (n+1) = 3*(3*n+1)*(3*n+2)*hyperCoeff n := by
  unfold hyperCoeff
  rw [show 3*(n+1) = (3*n+2)+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma hyperCoeff_difference (n : ℕ) :
    ((n:ℝ)+1)*hyperCoeff (n+1) - 27*n*hyperCoeff n = 6*hyperCoeff n/(n+1) := by
  have h := hyperCoeff_recurrence n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  apply (eq_div_iff hn).mpr
  nlinarith

lemma hyperCoeff_scaled_limit_zero :
    Tendsto (fun n : ℕ => hyperCoeff n / 27^n) atTop (𝓝 0) := by
  have h := hyperCoeff_limit.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def lowerCoeff : ℕ → ℝ
  | 0 => 0
  | n+1 => 6*hyperCoeff n/(n+1)

lemma lowerCoeff_limit :
    Tendsto (fun n : ℕ => lowerCoeff n * n / 27^n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := hyperCoeff_scaled_limit_zero.const_mul (2/9)
  simp only [mul_zero] at h
  apply h.congr
  intro n
  simp only [lowerCoeff, Nat.cast_add, Nat.cast_one, pow_succ]
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

noncomputable def hyperSeries : PowerSeries ℝ := PowerSeries.mk hyperCoeff
noncomputable def hyperTheta : PowerSeries ℝ := PowerSeries.mk (fun n => (n:ℝ)*hyperCoeff n)

lemma hyperTheta_identity :
    (1 - PowerSeries.C 27 * PowerSeries.X) * hyperTheta = PowerSeries.mk lowerCoeff := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp [hyperTheta, lowerCoeff]
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      hyperTheta, PowerSeries.coeff_mk, lowerCoeff, Nat.cast_succ]
    simpa only [mul_assoc] using hyperCoeff_difference n

end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section
lemma sum_three_add (m a b c : ℕ) : m+a+(m+b)+(m+c)=3*m+(a+b+c) := by omega

lemma triCoeff_shift (m a b c : ℕ) : triCoeff (m+a) (m+b) (m+c) =
    ((3*m+(a+b+c)).factorial : ℝ) / ((m+a).factorial*(m+b).factorial*(m+c).factorial) := by
  unfold triCoeff
  rw [sum_three_add]

lemma moment_one_compact (m : ℕ) :
    coeff (exponent3 (2*m+1) (2*m+1) (2*m+1))
      ((X 0+X 1+X 2)*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+1)) =
    (9+27*(m:ℝ))*hyperCoeff m - ((m:ℝ)+1)*hyperCoeff (m+1) := by
  rw [← pow_one (X 0+X 1+X 2), mixed_power_1]
  simp only [triCoeff_shift]
  simp only [hyperCoeff, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm : (m:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

lemma moment_two_compact (m : ℕ) :
    coeff (exponent3 (2*m+2) (2*m+2) (2*m+2))
      ((X 0+X 1+X 2)^2*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+2)) =
    (3+9/2*((m:ℝ)+1))*hyperCoeff (m+1) - ((m:ℝ)+2)/6*hyperCoeff (m+2) := by
  rw [mixed_power_2]
  simp only [triCoeff_shift]
  simp only [hyperCoeff, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hm2 : (m:ℝ)+1+1 ≠ 0 := by positivity
  field_simp
  ring

lemma moment_three_succ_compact (m : ℕ) :
    coeff (exponent3 (2*m+3) (2*m+3) (2*m+3))
      ((X 0+X 1+X 2)^3*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+3)) =
    (108/5+729/10*((m:ℝ)+1))*hyperCoeff (m+1) +
    (1/5-9/5*((m:ℝ)+2))*hyperCoeff (m+2) - ((m:ℝ)+3)/30*hyperCoeff (m+3) := by
  rw [mixed_power_3]
  simp only [triCoeff_shift]
  simp only [hyperCoeff, Nat.mul_add, Nat.mul_one,
    Nat.add_zero, Nat.reduceAdd, Nat.reduceMul]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  have hm1 : (m:ℝ)+1 ≠ 0 := by positivity
  have hm2 : (m:ℝ)+1+1 ≠ 0 := by positivity
  have hm3 : (m:ℝ)+1+1+1 ≠ 0 := by positivity
  field_simp
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
variable {K : Type*} [CommRing K]

def momentSeries (u v : K) (i : ℕ) : PowerSeries K :=
  mk (fun m => u^i*v^(3*m+i%3))

lemma momentSeries_relation (u v : K) (i : ℕ) :
    (1-C (v^3)*X)*momentSeries u v i = C (u^i*v^(i%3)) := by
  ext n
  cases n with
  | zero => simp [momentSeries]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul,
      momentSeries, coeff_mk, coeff_C, Nat.succ_ne_zero, if_false]
    rw [show 3*(n+1)+i%3=(3*n+i%3)+3 by omega, pow_add]
    ring

lemma momentSeries_subst_relation (u v : K) (i : ℕ) (q : PowerSeries K)
    (hq : constantCoeff q = 0) :
    (1-C (v^3)*q)*(momentSeries u v i).subst q = C (u^i*v^(i%3)) := by
  have h := congrArg (fun p : PowerSeries K => p.subst q) (momentSeries_relation u v i)
  have hh := HasSubst.of_constantCoeff_zero hq
  have hone : (1:PowerSeries K).subst q=1 := by rw [← coe_substAlgHom hh, map_one]
  rw [subst_mul hh, subst_sub hh, hone, subst_mul hh, subst_C, subst_X hh, subst_C] at h
  exact h

lemma momentSeries_cleared (u v : K) (i : ℕ) (q d b : PowerSeries K)
    (hq : constantCoeff q = 0) (he : q*d=b) :
    (d-C (v^3)*b)*(momentSeries u v i).subst q = d*C (u^i*v^(i%3)) := by
  have h := momentSeries_subst_relation u v i q hq
  linear_combination d*h + C (v^3)*((momentSeries u v i).subst q)*he
end
end A264946Proof

namespace A264946Proof
open MvPolynomial
noncomputable section

def momentScalar (i m : ℕ) : ℝ := constantTerm (laurentU^i*laurentV^(3*m+i%3))

lemma uv_homogeneous (i k : ℕ) :
    ((X 0+X 1+X 2)^i*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^k).IsHomogeneous (i+2*k) := by
  have hx (j : Fin 3) := isHomogeneous_X (R := ℝ) j
  have hu := ((hx 0).add (hx 1)).add (hx 2)
  have hv := (((hx 0).mul (hx 1)).add ((hx 1).mul (hx 2))).add ((hx 2).mul (hx 0))
  simpa using (hu.pow i).mul (hv.pow k)

lemma momentScalar_as_coeff (i m n : ℕ) (hdeg : i+2*(3*m+i%3)=3*n) :
    momentScalar i m = coeff (exponent3 n n n)
      ((X 0+X 1+X 2)^i*(X 0*X 1+X 1*X 2+X 2*X 0 : MvPolynomial (Fin 3) ℝ)^(3*m+i%3)) := by
  unfold momentScalar laurentU laurentV
  rw [← map_pow, ← map_pow, ← map_mul]
  change (laurentProjection ℝ _).coeff 0 = _
  rw [laurentProjection_constant _ n (by simpa only [hdeg] using uv_homogeneous i (3*m+i%3))]
  congr 1
  ext j
  fin_cases j <;> rfl

lemma momentScalar_zero (m : ℕ) : momentScalar 0 m = hyperCoeff m := by
  rw [momentScalar_as_coeff 0 m (2*m) (by omega)]
  simp only [pow_zero, one_mul, Nat.zero_mod, Nat.add_zero]
  convert coeff_pair_power_real m m m using 1 <;>
    simp only [triCoeff, hyperCoeff, show m+m+m=3*m by omega, show m+m=2*m by omega] <;> ring

lemma momentScalar_one (m : ℕ) : momentScalar 1 m =
    (9+27*(m:ℝ))*hyperCoeff m-((m:ℝ)+1)*hyperCoeff (m+1) := by
  rw [momentScalar_as_coeff 1 m (2*m+1) (by omega)]
  simpa using moment_one_compact m

lemma momentScalar_two (m : ℕ) : momentScalar 2 m =
    (3+9/2*((m:ℝ)+1))*hyperCoeff (m+1)-((m:ℝ)+2)/6*hyperCoeff (m+2) := by
  rw [momentScalar_as_coeff 2 m (2*m+2) (by omega)]
  simpa using moment_two_compact m

lemma momentScalar_three (m : ℕ) : momentScalar 3 m =
    (108/5+729/10*(m:ℝ))*hyperCoeff m+
    (1/5-9/5*((m:ℝ)+1))*hyperCoeff (m+1)-((m:ℝ)+2)/30*hyperCoeff (m+2) := by
  cases m with
  | zero =>
    rw [momentScalar_as_coeff 3 0 1 (by norm_num)]
    have hs : (X 0+X 1+X 2 : MvPolynomial (Fin 3) ℝ) = ∑ j : Fin 3, X j := by simp [Fin.sum_univ_succ, add_assoc]
    have hd : (exponent3 1 1 1).sum (fun _ m => m)=3 := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      norm_num [Fin.sum_univ_succ]
    have hm : (exponent3 1 1 1).multinomial=6 := by
      rw [← Finsupp.multinomial_of_support_subset (s := Finset.univ) (Finset.subset_univ _)]
      change Nat.multinomial Finset.univ ![1,1,1]=6
      rw [Nat.multinomial_univ_three]
      norm_num
    norm_num [hs, coeff_sum_X_pow_of_fintype, hd, hm, hyperCoeff]
  | succ m =>
    rw [momentScalar_as_coeff 3 (m+1) (2*m+3) (by omega)]
    convert moment_three_succ_compact m using 1 <;> push_cast <;> congr 2 <;> first | omega | ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset
noncomputable section
variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

def seriesLinear (f : K →ₗ[R] R) (p : PowerSeries K) : PowerSeries R :=
  mk (fun n => f (coeff n p))

@[simp] lemma coeff_seriesLinear (f : K →ₗ[R] R) (p : PowerSeries K) (n : ℕ) :
    coeff n (seriesLinear f p) = f (coeff n p) := coeff_mk _ _

lemma seriesLinear_add (f : K →ₗ[R] R) (p q : PowerSeries K) :
    seriesLinear f (p+q) = seriesLinear f p + seriesLinear f q := by ext; simp
lemma seriesLinear_sub (f : K →ₗ[R] R) (p q : PowerSeries K) :
    seriesLinear f (p-q) = seriesLinear f p - seriesLinear f q := by ext; simp

lemma seriesLinear_scalar_mul (f : K →ₗ[R] R) (p : PowerSeries R) (q : PowerSeries K) :
    seriesLinear f (p.map (algebraMap R K)*q) = p*seriesLinear f q := by
  ext n
  simp only [coeff_seriesLinear, coeff_mul, map_sum, coeff_map]
  apply sum_congr rfl
  intro i hi
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

lemma coeff_subst_range_general (p q : PowerSeries K) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (p.subst q) = ∑ m ∈ range (n+1), coeff m p * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

lemma seriesLinear_subst (f : K →ₗ[R] R) (p : PowerSeries K) (q : PowerSeries R)
    (hq : constantCoeff q = 0) :
    seriesLinear f (p.subst (q.map (algebraMap R K))) = (seriesLinear f p).subst q := by
  have hq' : constantCoeff (q.map (algebraMap R K)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq, map_zero]
  ext n
  simp only [coeff_seriesLinear, coeff_subst_range_general _ _ hq',
    coeff_subst_range_general _ _ hq, map_sum, ← map_pow, coeff_map]
  apply sum_congr rfl
  intro m hm
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
def cubeNumeratorValue (u v t : K) : K := -128*t^9*v^3 - 1024*t^8*u^3 + 768*t^8*u^2*v^2 - 192*t^8*u*v^4 + 64*t^8*v^3 + 512*t^7*u^3 - 1536*t^7*u^2*v^2 + 672*t^7*u*v^4 + 3456*t^7*u*v - 88*t^7*v^6 - 864*t^7*v^3 - 3456*t^7 - 128*t^6*u^3*v^3 + 48*t^6*u^2*v^5 + 576*t^6*u^2*v^2 - 48*t^6*u*v^4 - 1728*t^6*u*v - 44*t^6*v^6 + 176*t^6*v^3 + 1728*t^6 - 64*t^5*u^3*v^3 + 256*t^5*u^3 + 24*t^5*u^2*v^5 - 384*t^5*u^2*v^2 + 360*t^5*u*v^4 - 74*t^5*v^6 - 304*t^5*v^3 - 16*t^4*u^3*v^3 - 128*t^4*u^3 + 48*t^4*u^2*v^2 + 192*t^4*u*v^4 - 432*t^4*u*v - 37*t^4*v^6 - 216*t^4*v^3 + 864*t^4 - 8*t^3*u^3*v^3 + 72*t^3*u^2*v^2 + 216*t^3*u*v - 128*t^3*v^3 - 432*t^3 - 16*t^2*u^3 + 10*t^2*v^3 + 8*t*u^3 - 54*t + 27
def partialE (t : K) : K := (1 - 2*t)^3*(t + 1)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialQ (t : K) : K := (1 - 2*t)^2*(t + 1)^2*(-44*t^2 - 37)*(4*t^2 + 2*t + 1)^3
def partialA0 (t : K) : K := -2*(1 - 2*t)^2*(t - 2)^3*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialA1 (t : K) : K := 6*t*(1 - 2*t)*(t - 2)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialA2 (t : K) : K := -6*t^2*(t - 2)*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialA3 (t : K) : K := 2*t*(1 - 2*t)^2*(2*t + 1)*(4*t^2 + 2*t + 1)^3
def partialB0 (t : K) : K := 6*(1 - 2*t)^2*(2*t^2 + t + 2)^2*(4*t^2 + 2*t + 1)^2*(8*t^2 + 7*t + 2)
def partialB1 (t : K) : K := 6*t*(1 - 2*t)^2*(2*t + 1)*(2*t^2 + t + 2)*(4*t^2 + 2*t + 1)*(4*t^3 - 12*t^2 - 9*t - 2)
def partialB2 (t : K) : K := -6*t^2*(1 - 2*t)^2*(2*t + 1)^2*(8*t^3 + 3*t + 2)
def partialB3 (t : K) : K := 6*t*(1 - 2*t)^2*(2*t + 1)^2*(4*t^2 + 2*t + 1)^2

set_option maxHeartbeats 5000000 in
lemma partial_numerator_identity (u v t : K) :
  partialE t*cubeNumeratorValue u v t =
    (1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*partialQ t +
    (1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*(1-2*t)^3*
      (partialA0 t+partialA1 t*u*v+partialA2 t*u^2*v^2+partialA3 t*u^3) +
    (1-2*t)*((1-2*t)^3-v^3*t^2)*(1+2*t+4*t^2)^3*
      (partialB0 t+partialB1 t*u*v+partialB2 t*u^2*v^2+partialB3 t*u^3) := by
  dsimp [partialE, cubeNumeratorValue, partialQ, partialA0,partialA1,partialA2,partialA3,
    partialB0,partialB1,partialB2,partialB3]
  ring

lemma cubeNumerator_eq_value (u v : K) : cubeNumerator u v =
    cubeNumeratorValue (PowerSeries.C u) (PowerSeries.C v) PowerSeries.X := by
  simp only [cubeNumerator, cubeNumeratorValue, map_add, map_sub, map_mul, map_pow,
    map_ofNat, map_one, map_neg]
  ring
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]

set_option maxHeartbeats 5000000 in
lemma partial_decomposition (u v t s f0 f1 f2 f3 g0 g1 g2 g3 : K)
    (hd : IsUnit ((1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)))
    (hs : (1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*s = cubeNumeratorValue u v t)
    (hf0 : ((1-2*t)^3-v^3*t^2)*f0=(1-2*t)^3)
    (hf1 : ((1-2*t)^3-v^3*t^2)*f1=(1-2*t)^3*u*v)
    (hf2 : ((1-2*t)^3-v^3*t^2)*f2=(1-2*t)^3*u^2*v^2)
    (hf3 : ((1-2*t)^3-v^3*t^2)*f3=(1-2*t)^3*u^3)
    (hg0 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g0=(1+2*t+4*t^2)^3)
    (hg1 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g1=(1+2*t+4*t^2)^3*u*v)
    (hg2 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g2=(1+2*t+4*t^2)^3*u^2*v^2)
    (hg3 : ((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*g3=(1+2*t+4*t^2)^3*u^3) :
    partialE t*s = partialQ t + partialA0 t*f0 + partialA1 t*f1 + partialA2 t*f2 + partialA3 t*f3 +
      partialB0 t*g0 + partialB1 t*g1 + partialB2 t*g2 + partialB3 t*g3 := by
  apply hd.mul_left_cancel
  calc
    _ = partialE t*((1-2*t)*((1-2*t)^3-v^3*t^2)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2)*s) := by ring
    _ = partialE t*cubeNumeratorValue u v t := by rw [hs]
    _ = _ := by
      rw [partial_numerator_identity]
      linear_combination
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA0 t*hf0 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA1 t*hf1 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA2 t*hf2 +
        -((1-2*t)*((1+2*t+4*t^2)^3-v^3*t^2*(1+2*t)^2))*partialA3 t*hf3 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB0 t*hg0 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB1 t*hg1 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB2 t*hg2 +
        -((1-2*t)*((1-2*t)^3-v^3*t^2))*partialB3 t*hg3
end
end A264946Proof

namespace A264946Proof
open Filter Finset
open scoped Topology

theorem positive_triangular_limit (w : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (c : ℝ)
    (hw : ∀ n m, 0 ≤ w n m)
    (hcol : ∀ m, Tendsto (fun n => w n m) atTop (𝓝 0))
    (hrow : Tendsto (fun n => ∑ m ∈ range (n+1), w n m) atTop (𝓝 1))
    (hf : Tendsto f atTop (𝓝 c)) :
    Tendsto (fun n => ∑ m ∈ range (n+1), w n m * f m) atTop (𝓝 c) := by
  have herr : Tendsto (fun n => ∑ m ∈ range (n+1), w n m * (f m-c)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hf (ε/4) (by positivity)
    have hprefix : Tendsto (fun n => ∑ m ∈ range M, w n m * |f m-c|) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range M) (fun m _ => (hcol m).mul_const |f m-c|)
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hprefix (ε/2) (by positivity)
    obtain ⟨L,hL⟩ := eventually_atTop.mp (hrow.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)))
    refine ⟨max M (max N L),fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) hn
    have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnL : L ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have he : n+1 = M+(n+1-M) := by omega
    have hsmall : ∑ m ∈ range M, w n m * |f m-c| < ε/2 := by
      have hh := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sum_nonneg (fun m _ => mul_nonneg (hw n m) (abs_nonneg _)))] at hh
      exact hh
    have htail : ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| ≤
        ε/4 * ∑ k ∈ range (n+1-M), w n (M+k) := by
      rw [mul_sum]
      apply sum_le_sum
      intro k hk
      have hk' := hM (M+k) (by omega)
      rw [Real.dist_eq] at hk'
      nlinarith [hw n (M+k)]
    have hmass : ∑ k ∈ range (n+1-M), w n (M+k) < 2 := by
      have htotal := hL n hnL
      rw [he, sum_range_add] at htotal
      have hpos : 0 ≤ ∑ k ∈ range M, w n k := sum_nonneg (fun k _ => hw n k)
      linarith
    rw [Real.dist_eq, sub_zero]
    calc
      |∑ m ∈ range (n+1), w n m*(f m-c)|
          ≤ ∑ m ∈ range (n+1), |w n m*(f m-c)| := abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ range (n+1), w n m*|f m-c| := by
        apply sum_congr rfl
        intro m _
        rw [abs_mul, abs_of_nonneg (hw n m)]
      _ = (∑ m ∈ range M, w n m*|f m-c|) +
          ∑ k ∈ range (n+1-M), w n (M+k)*|f (M+k)-c| := by nth_rw 1 [he]; rw [sum_range_add]
      _ < ε := by nlinarith
  have h := herr.add (hrow.mul_const c)
  simp only [zero_add, one_mul] at h
  apply h.congr
  intro n
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  ring
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℝ
noncomputable def negLogSeries : PS := mk (fun n => (n:ℝ)⁻¹)

lemma negLogSeries_constant : constantCoeff negLogSeries = 0 := by
  simp [negLogSeries, ← coeff_zero_eq_constantCoeff_apply]

lemma negLogSeries_derivative : (1-X) * derivative ℝ negLogSeries = 1 := by
  rw [sub_mul, one_mul]
  ext n
  cases n with
  | zero =>
    simp only [map_sub, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, map_one, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coeff_derivative, negLogSeries]
  | succ n =>
    simp only [map_sub, coeff_succ_X_mul, coeff_derivative, negLogSeries, coeff_mk,
      coeff_one, Nat.succ_ne_zero, if_false]
    have hn1 : (n:ℝ)+1 ≠ 0 := by positivity
    have hn2 : (n:ℝ)+1+1 ≠ 0 := by positivity
    simp [hn1, hn2]

lemma negLog_subst_derivative (q : PS) (hq : constantCoeff q = 0) :
    (1-q) * derivative ℝ (negLogSeries.subst q) = derivative ℝ q := by
  have hq' : HasSubst q := HasSubst.of_constantCoeff_zero hq
  have hh := congrArg (substAlgHom hq') negLogSeries_derivative
  simp only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom] at hh
  rw [derivative_subst hq', ← mul_assoc, hh, one_mul]

lemma linear_negLog_derivative (a : ℝ) :
    (1-C a*X) * derivative ℝ (negLogSeries.subst (C a*X)) = C a := by
  have h := negLog_subst_derivative (C a*X) (by simp)
  simpa using h

lemma series_ne_zero_of_constant_one {f : PS} (h : constantCoeff f = 1) : f ≠ 0 := by
  intro he
  rw [he, map_zero] at h
  norm_num at h

lemma negLog_alpha (q : PS) (hq0 : constantCoeff q = 0)
    (hq : q*(1-2*X)^3 = 27*X^2) :
    negLogSeries.subst q = negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X) := by
  have hd := negLog_subst_derivative q hq0
  have he := congrArg (derivative ℝ) hq
  have hd2 : derivative ℝ (2:PS) = 0 := (derivative ℝ).map_natCast 2
  have hd3 : derivative ℝ (3:PS) = 0 := (derivative ℝ).map_natCast 3
  have hd27 : derivative ℝ (27:PS) = 0 := (derivative ℝ).map_natCast 27
  simp [derivative_pow, Derivation.leibniz, hd2, hd27] at he
  have hf : (1-q)*(1-2*X)^3 = (1-8*X)*(1+X)^2 := by
    linear_combination -hq
  have hn1 : (1+X : PS) ≠ 0 := series_ne_zero_of_constant_one (by simp)
  have hnT : ((1-8*X)*(1+X)*(1-2*X) : PS) ≠ 0 :=
    series_ne_zero_of_constant_one (by simp)
  have hder : derivative ℝ (negLogSeries.subst q) * ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    apply mul_right_cancel₀ hn1
    linear_combination (1-2*X)^4*hd + (1-2*X)*he + 6*hq -
      derivative ℝ (negLogSeries.subst q)*(1-2*X)*hf
  have h8 := linear_negLog_derivative 8
  have hm := linear_negLog_derivative (-1)
  have h2 := linear_negLog_derivative 2
  have hc8 : C (8:ℝ) = (8:PS) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PS) := map_natCast _ 2
  rw [hc8] at h8
  rw [hc2] at h2
  norm_num at hm
  have hright : derivative ℝ (negLogSeries.subst (8*X) +
      2*negLogSeries.subst (-X) - 3*negLogSeries.subst (2*X)) *
      ((1-8*X)*(1+X)*(1-2*X)) = 54*X := by
    simp [Derivation.leibniz, hd2, hd3]
    linear_combination (1+X)*(1-2*X)*h8 + 2*(1-8*X)*(1-2*X)*hm -
      3*(1-8*X)*(1+X)*h2
  apply derivative.ext (mul_right_cancel₀ hnT (hder.trans hright.symm))
  have hc : ∀ q : PS, constantCoeff q = 0 → constantCoeff (negLogSeries.subst q) = 0 := by
    intro q hq
    exact constantCoeff_subst_eq_zero hq negLogSeries negLogSeries_constant
  simp [hc q hq0, hc (8*X) (by simp), hc (-X) (by simp), hc (2*X) (by simp)]
end
end A264946Proof

namespace A264946Proof
open PowerSeries Finset Filter
open scoped Topology
noncomputable section

abbrev PSReal := PowerSeries ℝ

def geomTwo : PSReal := rescale 2 (invOneSubPow ℝ 1).val
def alphaNorm : PSReal := 27*X^2*geomTwo^3

lemma geomTwo_pow (m : ℕ) : geomTwo^m = rescale 2 (invOneSubPow ℝ m).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih]
    unfold geomTwo
    rw [← map_mul, ← Units.val_mul, ← invOneSubPow_add]

lemma geomTwo_inverse : geomTwo*(1-2*X) = 1 := by
  have h := congrArg (rescale (2:ℝ)) (invOneSubPow ℝ 1).val_inv
  have hc : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  rw [map_mul, map_one] at h
  simp only [invOneSubPow_inv_eq_one_sub_pow, map_pow, pow_one, map_sub, map_one, rescale_X, hc] at h
  exact h

lemma alphaNorm_constant : constantCoeff alphaNorm = 0 := by simp [alphaNorm]

lemma alphaNorm_relation : alphaNorm*(1-2*X)^3 = 27*X^2 := by
  calc
    _ = 27*X^2*(geomTwo*(1-2*X))^3 := by unfold alphaNorm; ring
    _ = _ := by rw [geomTwo_inverse]; ring

lemma alphaNorm_pow_shift (m n : ℕ) (hm : 0 < m) :
    coeff (n+2*m) (alphaNorm^m) =
      (27:ℝ)^m * 2^n * ((3*m-1+n).choose (3*m-1) : ℝ) := by
  have hh : 0 < 3*m := by omega
  unfold alphaNorm
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  rw [geomTwo_pow, invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℝ (3*m) hh]
  have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
  rw [hc]
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, coeff_rescale, coeff_mk]
  ring

lemma alphaNorm_coeff_nonneg (n m : ℕ) : 0 ≤ coeff n (alphaNorm^m) := by
  by_cases hm : m = 0
  · subst m
    simp only [pow_zero, coeff_one]
    split_ifs <;> norm_num
  by_cases hn : 2*m ≤ n
  · obtain ⟨k,rfl⟩ : ∃ k, n=k+2*m := ⟨n-2*m, by omega⟩
    rw [alphaNorm_pow_shift m k (by omega)]
    positivity
  · have hp : alphaNorm^m = (27:PSReal)^m * (X^(2*m)*geomTwo^(3*m)) := by
      unfold alphaNorm
      simp only [mul_pow, ← pow_mul]
      ring
    rw [hp]
    have hc : (27:PSReal)^m = C ((27:ℝ)^m) := by rw [map_pow]; congr 1
    rw [hc, coeff_C_mul, coeff_X_pow_mul', if_neg hn, mul_zero]

lemma coeff_subst_range (f q : PSReal) (hq : constantCoeff q = 0) (n : ℕ) :
    coeff n (f.subst q) = ∑ m ∈ range (n+1), coeff m f * coeff n (q^m) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hq)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro m hm
  by_contra hn
  have hmn : n < m := by simpa using hn
  have he : coeff n (q^m) = 0 := coeff_of_lt_order _
    ((show (n:ℕ∞) < m by exact_mod_cast hmn).trans_le (le_order_pow_of_constantCoeff_eq_zero m hq))
  exact hm (by simp [he])

lemma coeff_linear_negLog (a : ℝ) (n : ℕ) :
    coeff n (negLogSeries.subst (C a*X)) = a^n/(n:ℝ) := by
  have h := rescale_eq_subst a negLogSeries
  rw [smul_eq_C_mul] at h
  rw [← h, coeff_rescale]
  simp [negLogSeries, div_eq_mul_inv]

lemma coeff_negLog_alphaNorm (n : ℕ) :
    coeff n (negLogSeries.subst alphaNorm) =
      ((8:ℝ)^n+2*(-1)^n-3*2^n)/(n:ℝ) := by
  rw [negLog_alpha alphaNorm alphaNorm_constant alphaNorm_relation]
  have hc8 : C (8:ℝ) = (8:PSReal) := map_natCast _ 8
  have hc2 : C (2:ℝ) = (2:PSReal) := map_natCast _ 2
  have hcm : C (-1:ℝ)*X = (-X:PSReal) := by simp
  have hc3 : C (3:ℝ) = (3:PSReal) := map_natCast _ 3
  rw [← hc8, ← hc2, ← hc3, ← hcm]
  simp only [map_sub, map_add, coeff_C_mul, coeff_linear_negLog]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

lemma alphaNorm_column_limit (m : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (alphaNorm^m)/(8:ℝ)^n) atTop (𝓝 0) := by
  by_cases hm : m = 0
  · subst m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [coeff_one, hn.ne']
  have hm' : 0 < m := by omega
  apply (tendsto_add_atTop_iff_nat (2*m)).mp
  let C : ℝ := 27^m*2^(3*m-1)/8^(2*m)
  have ht : Tendsto (fun n : ℕ => C*((n:ℝ)+2*m)*(1/2:ℝ)^n) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)
    have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (2*(m:ℝ))
    have h := (h1.add h2).const_mul C
    convert h using 1 <;> try simp
    ext n
    ring
  apply squeeze_zero' (Eventually.of_forall (fun n => by
    have := alphaNorm_coeff_nonneg (n+2*m) m
    positivity)) _ ht
  filter_upwards [] with n
  rw [alphaNorm_pow_shift m n hm']
  have hchoose : (((3*m-1+n).choose (3*m-1) : ℕ):ℝ) ≤ (2:ℝ)^(3*m-1+n) := by
    exact_mod_cast Nat.choose_le_two_pow (3*m-1+n) (3*m-1)
  calc
    _ ≤ ((n:ℝ)+2*m)*(27^m*2^n*2^(3*m-1+n))/(8:ℝ)^(n+2*m) := by
      push_cast
      gcongr
    _ = C*((n:ℝ)+2*m)*(1/2:ℝ)^n := by
      have hp : (2:ℝ)^n*2^n/8^n = (1/2:ℝ)^n := by rw [← mul_pow, ← div_pow]; norm_num
      rw [pow_add, pow_add]
      calc
        _ = C*((n:ℝ)+2*m)*((2:ℝ)^n*2^n/8^n) := by dsimp [C]; ring
        _ = _ := by rw [hp]

def alphaWeight (n m : ℕ) : ℝ := (n:ℝ)*coeff n (alphaNorm^m)/8^n/(m:ℝ)

lemma alphaWeight_nonneg (n m : ℕ) : 0 ≤ alphaWeight n m := by
  unfold alphaWeight
  have h := alphaNorm_coeff_nonneg n m
  positivity

lemma alphaWeight_column (m : ℕ) : Tendsto (fun n => alphaWeight n m) atTop (𝓝 0) := by
  simpa [alphaWeight] using (alphaNorm_column_limit m).div_const (m:ℝ)

lemma alphaWeight_row (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ range (n+1), alphaWeight n m) =
      1 + 2*(-(1/8:ℝ))^n-3*(1/4:ℝ)^n := by
  have h := coeff_subst_range negLogSeries alphaNorm alphaNorm_constant n
  simp only [negLogSeries, coeff_mk] at h
  have hh := coeff_negLog_alphaNorm n
  unfold negLogSeries at hh
  rw [h] at hh
  have hn' : (n:ℝ) ≠ 0 := by positivity
  calc
    _ = (n:ℝ)/8^n * (∑ m ∈ range (n+1), (m:ℝ)⁻¹*coeff n (alphaNorm^m)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m _
      simp [alphaWeight, div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hh]
      rw [show (-(1/8:ℝ)) = (-1:ℝ)/8 by ring, div_pow,
        show (1/4:ℝ) = 2/8 by norm_num, div_pow]
      field_simp

lemma alphaWeight_row_limit :
    Tendsto (fun n => ∑ m ∈ range (n+1), alphaWeight n m) atTop (𝓝 1) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |-(1/8:ℝ)|<1)).const_mul 2
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ)<1)).const_mul 3
  have h := (h1.const_add 1).sub h2
  simp only [mul_zero, add_zero, sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (alphaWeight_row n hn).symm

lemma alpha_coefficient_transfer (p : PSReal) (c : ℝ)
    (hp : Tendsto (fun m => coeff m p*(m:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (p.subst alphaNorm)/8^n) atTop (𝓝 c) := by
  have h := positive_triangular_limit alphaWeight (fun m => coeff m p*(m:ℝ)) c
    alphaWeight_nonneg alphaWeight_column alphaWeight_row_limit hp
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [coeff_subst_range p alphaNorm alphaNorm_constant, Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro m _
  by_cases hm : m = 0
  · subst m
    simp [alphaWeight, coeff_one, hn.ne']
  · unfold alphaWeight
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def normalizedHyperSeries : PowerSeries ℝ := mk (fun m => hyperCoeff m / 27^m)
def normalizedLowerSeries : PowerSeries ℝ := mk (fun m => lowerCoeff m / 27^m)

lemma dominant_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedHyperSeries.subst alphaNorm)/8^n)
      atTop (𝓝 (Real.sqrt 3/(2*Real.pi))) := by
  apply alpha_coefficient_transfer
  convert hyperCoeff_limit using 1
  ext m
  simp only [normalizedHyperSeries, coeff_mk]
  ring

lemma lower_hyper_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n (normalizedLowerSeries.subst alphaNorm)/8^n)
      atTop (𝓝 0) := by
  apply alpha_coefficient_transfer
  convert lowerCoeff_limit using 1
  ext m
  simp only [normalizedLowerSeries, coeff_mk]
  ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter Finset
open scoped Topology
noncomputable section

lemma geometric_convolution_limit (b : ℕ → ℝ) (c r : ℝ)
    (hb : Tendsto b atTop (𝓝 c)) (hr : |r| < 1) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1),
      r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k)) atTop (𝓝 (c/(1-r))) := by
  obtain ⟨M,hMpos,hM⟩ := (Metric.isBounded_range_of_tendsto b hb).exists_pos_norm_le
  let F : ℕ → ℕ → ℝ := fun n k =>
    if k ≤ n then r^k * ((n:ℝ)+1)/((n-k:ℕ)+1) * b (n-k) else 0
  have hpoint : ∀ k, Tendsto (fun n => F n k) atTop (𝓝 (r^k*c)) := by
    intro k
    have ht : Tendsto (fun n : ℕ => ((n-k:ℕ):ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => by dsimp; linarith)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_sub_atTop_nat k))
    have hratio := (tendsto_const_nhds.div_atTop ht :
      Tendsto (fun n : ℕ => (k:ℝ)/(((n-k:ℕ):ℝ)+1)) atTop (𝓝 0))
    have h := ((hratio.const_add 1).const_mul (r^k)).mul (hb.comp (tendsto_sub_atTop_nat k))
    simp only [add_zero, mul_one] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    dsimp [F]
    rw [if_pos hn]
    have hnk : ((n-k:ℕ):ℝ) = (n:ℝ)-k := Nat.cast_sub hn
    rw [hnk]
    have hpos : (n:ℝ)-(k:ℝ)+1 ≠ 0 := by
      have : (k:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp <;> ring
  have hsum : Summable (fun k : ℕ => M*((k:ℝ)+1)*|r|^k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (show ‖|r|‖ < 1 by simpa using hr)
    have h2 := summable_geometric_of_abs_lt_one (show abs (abs r) < 1 by simpa using hr)
    apply ((h1.add h2).mul_left M).congr
    intro k
    ring
  have hbound : ∀ n k, ‖F n k‖ ≤ M*((k:ℝ)+1)*|r|^k := by
    intro n k
    by_cases hk : k ≤ n
    · have hd : (0:ℝ) < ((n-k:ℕ):ℝ)+1 := by positivity
      have hnke : (n:ℝ)+1 = ((n-k:ℕ):ℝ)+1+(k:ℝ) := by rw [Nat.cast_sub hk]; ring
      have hbnd := hM (b (n-k)) ⟨n-k,rfl⟩
      have hrat : ((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1) ≤ (k:ℝ)+1 := by
        rw [div_le_iff₀ hd, hnke]
        nlinarith [Nat.cast_nonneg (α := ℝ) (n-k)]
      simp only [F, if_pos hk, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (show (0:ℝ) ≤ (n:ℝ)+1 by positivity), abs_of_pos hd]
      rw [Real.norm_eq_abs] at hbnd
      calc
        _ = |r|^k * (((n:ℝ)+1)/(((n-k:ℕ):ℝ)+1)) * |b (n-k)| := by ring
        _ ≤ |r|^k * ((k:ℝ)+1) * M := by gcongr
        _ = _ := by ring
    · simp only [F, if_neg hk, norm_zero]
      positivity
  have ht := tendsto_tsum_of_dominated_convergence hsum hpoint (Eventually.of_forall hbound)
  have hs : (∑' k : ℕ, r^k*c) = c/(1-r) := by
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hr]
    ring
  rw [hs] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := range (n+1)) (fun k hk => by simp [F, show ¬ k ≤ n by simpa using hk])]
  apply sum_congr rfl
  intro k hk
  simp [F, show k ≤ n by simpa using hk]

lemma normalization_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c) := by
  have hz := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := h.add hz
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp <;> ring

lemma normalization_of_succ {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*f n/8^n) atTop (𝓝 c) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := h.div_atTop ht
  have hh := h.sub hz
  simp only [sub_zero] at hh
  apply hh.congr
  intro n
  have hn' : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp <;> ring

lemma coeff_geometric_mul_limit (p : PowerSeries ℝ) (r c : ℝ) (hr : |r| < 8)
    (hp : Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)*coeff n ((mk (fun k => r^k))*p)/8^n)
      atTop (𝓝 (c/(1-r/8))) := by
  have hr' : |r/8| < 1 := by rw [abs_div]; norm_num; linarith
  have h := geometric_convolution_limit (fun n : ℕ => ((n:ℝ)+1)*coeff n p/8^n) c (r/8)
    (normalization_succ hp) hr'
  apply normalization_of_succ
  apply h.congr
  intro n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk]
  rw [Finset.mul_sum, Finset.sum_div]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by simpa using hk
  have hden : ((n-k:ℕ):ℝ)+1 ≠ 0 := by positivity
  have hpow : (8:ℝ)^n = 8^k*8^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [div_pow, hpow]
  field_simp <;> ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def CoeffLimit (p : PowerSeries ℝ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n:ℝ)*coeff n p/8^n) atTop (𝓝 c)

lemma CoeffLimit.add {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p+q) (a+b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.add hp hq using 1
  ext n
  simp only [map_add]
  ring

lemma CoeffLimit.sub {p q : PowerSeries ℝ} {a b : ℝ}
    (hp : CoeffLimit p a) (hq : CoeffLimit q b) : CoeffLimit (p-q) (a-b) := by
  unfold CoeffLimit at *
  convert Filter.Tendsto.sub hp hq using 1
  ext n
  simp only [map_sub]
  ring

lemma CoeffLimit.C_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (c : ℝ) :
    CoeffLimit (C c*p) (c*a) := by
  unfold CoeffLimit at *
  convert hp.const_mul c using 1
  ext n
  simp only [coeff_C_mul]
  ring

lemma CoeffLimit.X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (X*p) (a/8) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (normalization_succ hp).div_const 8
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  ring

lemma CoeffLimit.of_X_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit (X*p) a) :
    CoeffLimit p (8*a) := by
  have h := ((tendsto_add_atTop_iff_nat 1).mpr hp).const_mul 8
  apply normalization_of_succ
  apply h.congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, coeff_succ_X_mul, pow_add, pow_one]
  field_simp

lemma CoeffLimit.geom_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (r : ℝ) (hr : |r| < 8) : CoeffLimit (mk (fun k => r^k)*p) (a/(1-r/8)) :=
  coeff_geometric_mul_limit p r a hr hp

lemma CoeffLimit.invOneSubTwo_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) :
    CoeffLimit (geomTwo*p) (a/(1-2/8)) := by
  have he : geomTwo = mk (fun k => (2:ℝ)^k) := by
    ext k
    simp [geomTwo, coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact hp.geom_mul 2 (by norm_num)

lemma CoeffLimit.X_pow_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a) (k : ℕ) :
    CoeffLimit (X^k*p) (a/8^k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    simpa only [pow_succ, mul_assoc, mul_left_comm, div_div] using ih.X_mul

lemma CoeffLimit.polynomial_mul {p : PowerSeries ℝ} {a : ℝ} (hp : CoeffLimit p a)
    (P : Polynomial ℝ) :
    CoeffLimit (P.eval₂ C X * p) (P.eval (1/8) * a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval₂_add, Polynomial.eval_add, add_mul] using hP.add hQ
  | monomial k c =>
    convert (hp.X_pow_mul k).C_mul c using 1
    · simp [Polynomial.eval₂_monomial, mul_assoc]
    · simp only [Polynomial.eval_monomial, one_div_pow]
      ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def dominantPolynomial : Polynomial ℝ :=
  6*Polynomial.X^2*(10*Polynomial.X^3-114*Polynomial.X^2+120*Polynomial.X+1)
def lowerPolynomial : Polynomial ℝ :=
  (46*Polynomial.X^4-374*Polynomial.X^3+330*Polynomial.X^2+22*Polynomial.X+1)*
    (1-2*Polynomial.X)
def dominantShift : PowerSeries ℝ :=
  dominantPolynomial.eval₂ C X *
    (geomTwo*(geomTwo*normalizedHyperSeries.subst alphaNorm)) -
  lowerPolynomial.eval₂ C X *
    (mk (fun k => (-1:ℝ)^k)*(mk (fun k => (-1:ℝ)^k)*normalizedLowerSeries.subst alphaNorm))

lemma dominantShift_limit :
    CoeffLimit dominantShift (1215/512*(Real.sqrt 3/(2*Real.pi))) := by
  have hf : CoeffLimit (normalizedHyperSeries.subst alphaNorm) (Real.sqrt 3/(2*Real.pi)) :=
    dominant_hyper_limit
  have hg : CoeffLimit (normalizedLowerSeries.subst alphaNorm) 0 := lower_hyper_limit
  have h1 := (hf.invOneSubTwo_mul.invOneSubTwo_mul).polynomial_mul dominantPolynomial
  have h2 := ((hg.geom_mul (-1) (by norm_num)).geom_mul (-1) (by norm_num)).polynomial_mul lowerPolynomial
  convert h1.sub h2 using 1
  · rfl
  · norm_num [dominantPolynomial, lowerPolynomial, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow]
    ring

lemma CoeffLimit.constant (c : ℝ) : CoeffLimit (C c) 0 := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [coeff_C, hn.ne']

lemma CoeffLimit.tail {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) :
    CoeffLimit (mk (fun n => coeff (n+1) p)) (8*c) := by
  have hh := hp.sub (CoeffLimit.constant (coeff 0 p))
  simp only [sub_zero] at hh
  have he : p-C (coeff 0 p) = X*mk (fun n => coeff (n+1) p) := by
    ext n
    cases n <;> simp [coeff_succ_X_mul, coeff_C]
  rw [he] at hh
  exact hh.of_X_mul

lemma CoeffLimit.shift {p : PowerSeries ℝ} {c : ℝ} (hp : CoeffLimit p c) (k : ℕ) :
    CoeffLimit (mk (fun n => coeff (n+k) p)) (8^k*c) := by
  induction k with
  | zero => simpa only [CoeffLimit, Nat.add_zero, coeff_mk, pow_zero, one_mul] using hp
  | succ k ih =>
    convert ih.tail using 1
    · ext n; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · ring

def dominantSequence (n : ℕ) : ℝ := coeff (n+3) dominantShift

lemma dominantSequence_limit :
    Tendsto (fun n : ℕ => (n:ℝ)*dominantSequence n/8^n) atTop
      (𝓝 (1215*(Real.sqrt 3/(2*Real.pi)))) := by
  have h := dominantShift_limit.shift 3
  simpa only [CoeffLimit, coeff_mk, dominantSequence,
    show (8:ℝ)^3*(1215/512*(Real.sqrt 3/(2*Real.pi)))=1215*(Real.sqrt 3/(2*Real.pi)) by ring] using h
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

def alphaPull : PowerSeries ℝ := X^2*geomTwo^3
def baseA : PowerSeries ℝ := 1+2*X+4*X^2
def betaPull : PowerSeries ℝ := X^2*(1+2*X)^2*(baseA⁻¹)^3

lemma alphaPull_constant : constantCoeff alphaPull = 0 := by simp [alphaPull]
lemma betaPull_constant : constantCoeff betaPull = 0 := by simp [betaPull]
lemma alphaPull_relation : alphaPull*(1-2*X)^3=X^2 := by
  unfold alphaPull
  calc
    _ = X^2*(geomTwo*(1-2*X))^3 := by ring
    _ = _ := by rw [geomTwo_inverse]; ring
lemma betaPull_relation : betaPull*baseA^3=X^2*(1+2*X)^2 := by
  unfold betaPull
  calc
    _ = X^2*(1+2*X)^2*(baseA⁻¹*baseA)^3 := by ring
    _ = _ := by rw [PowerSeries.inv_mul_cancel _ (by simp [baseA])]; ring

variable {K : Type*} [CommRing K] [Algebra ℝ K]

lemma map_constant_zero (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    constantCoeff (q.map (algebraMap ℝ K))=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq, map_zero]

lemma alphaMoment_relation (u v : K) (i : ℕ) :
    ((1-2*X)^3-C (v^3)*X^2)*
      (momentSeries u v i).subst (alphaPull.map (algebraMap ℝ K)) =
      (1-2*X)^3*C (u^i*v^(i%3)) := by
  apply momentSeries_cleared
  · exact map_constant_zero _ alphaPull_constant
  · have h := congrArg (PowerSeries.map (algebraMap ℝ K)) alphaPull_relation
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat, map_X] using h

lemma betaMoment_relation (u v : K) (i : ℕ) :
    ((1+2*X+4*X^2)^3-C (v^3)*X^2*(1+2*X)^2)*
      (momentSeries u v i).subst (betaPull.map (algebraMap ℝ K)) =
      (1+2*X+4*X^2)^3*C (u^i*v^(i%3)) := by
  have h := momentSeries_cleared u v i (betaPull.map (algebraMap ℝ K))
    ((1+2*X+4*X^2)^3) (X^2*(1+2*X)^2) (map_constant_zero _ betaPull_constant) (by
      have h := congrArg (PowerSeries.map (algebraMap ℝ K)) betaPull_relation
      simpa only [baseA, map_mul, map_pow, map_add, map_one, map_ofNat, map_X] using h)
  simpa only [mul_assoc] using h

set_option maxHeartbeats 5000000 in
lemma cube_partial_decomposition (u v : K) :
    partialE X * mk (fun n => doubledRow u v n^3) =
      partialQ X +
      partialA0 X*(momentSeries u v 0).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA1 X*(momentSeries u v 1).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA2 X*(momentSeries u v 2).subst (alphaPull.map (algebraMap ℝ K)) +
      partialA3 X*(momentSeries u v 3).subst (alphaPull.map (algebraMap ℝ K)) +
      partialB0 X*(momentSeries u v 0).subst (betaPull.map (algebraMap ℝ K)) +
      partialB1 X*(momentSeries u v 1).subst (betaPull.map (algebraMap ℝ K)) +
      partialB2 X*(momentSeries u v 2).subst (betaPull.map (algebraMap ℝ K)) +
      partialB3 X*(momentSeries u v 3).subst (betaPull.map (algebraMap ℝ K)) := by
  apply partial_decomposition (C u) (C v) X
  · apply isUnit_iff_constantCoeff.mpr
    simp
  · have h := cube_generating_identity u v
    rw [cubeDenominator_factor, cubeNumerator_eq_value] at h
    simpa only [map_pow] using h
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 0
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 1
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 2
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using alphaMoment_relation u v 3
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 0
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 1
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 2
  · simpa only [Nat.reduceMod, pow_zero, pow_one, mul_one, one_mul, map_one, map_mul, map_pow,
        mul_assoc] using betaMoment_relation u v 3
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

lemma constantTerm_algebraMap (r : ℝ) :
    constantTerm (algebraMap ℝ LaurentRing r) = r := by
  change (AddMonoidAlgebra.single 0 r : LaurentRing).coeff 0=r
  simp

lemma seriesLinear_scalar (p : PowerSeries ℝ) :
    seriesLinear constantTerm (p.map (algebraMap ℝ LaurentRing)) = p := by
  ext n
  simp only [coeff_seriesLinear, coeff_map, constantTerm_algebraMap]

lemma seriesLinear_moment (i : ℕ) :
    seriesLinear constantTerm (momentSeries laurentU laurentV i) = mk (momentScalar i) := by
  ext n
  simp [seriesLinear, momentSeries, momentScalar]

def arraySeries : PowerSeries ℝ :=
  seriesLinear constantTerm (mk (fun n => doubledRow laurentU laurentV n^3))

lemma arraySeries_coeff (n : ℕ) (hn : 2 ≤ n) :
    coeff n arraySeries = 48*(OMA.S_oeis_a264946.a n:ℝ) := by
  simp only [arraySeries, coeff_seriesLinear, coeff_mk]
  exact doubledRow_count n hn

lemma arraySeries_partial : partialE X*arraySeries = partialQ X +
    partialA0 X*(mk (momentScalar 0)).subst alphaPull +
    partialA1 X*(mk (momentScalar 1)).subst alphaPull +
    partialA2 X*(mk (momentScalar 2)).subst alphaPull +
    partialA3 X*(mk (momentScalar 3)).subst alphaPull +
    partialB0 X*(mk (momentScalar 0)).subst betaPull +
    partialB1 X*(mk (momentScalar 1)).subst betaPull +
    partialB2 X*(mk (momentScalar 2)).subst betaPull +
    partialB3 X*(mk (momentScalar 3)).subst betaPull := by
  have h := congrArg (seriesLinear constantTerm) (cube_partial_decomposition laurentU laurentV)
  have h_partialE : (partialE (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialE X := by
    simp only [partialE, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialQ : (partialQ (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialQ X := by
    simp only [partialQ, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA0 : (partialA0 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA0 X := by
    simp only [partialA0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA1 : (partialA1 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA1 X := by
    simp only [partialA1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA2 : (partialA2 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA2 X := by
    simp only [partialA2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialA3 : (partialA3 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialA3 X := by
    simp only [partialA3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB0 : (partialB0 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB0 X := by
    simp only [partialB0, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB1 : (partialB1 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB1 X := by
    simp only [partialB1, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB2 : (partialB2 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB2 X := by
    simp only [partialB2, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  have h_partialB3 : (partialB3 (X:PowerSeries ℝ)).map (algebraMap ℝ LaurentRing)=partialB3 X := by
    simp only [partialB3, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg, map_X]
  rw [←h_partialE, ←h_partialQ, ←h_partialA0, ←h_partialA1, ←h_partialA2, ←h_partialA3, ←h_partialB0, ←h_partialB1, ←h_partialB2, ←h_partialB3] at h
  simpa only [seriesLinear_add, seriesLinear_scalar_mul, seriesLinear_scalar,
    seriesLinear_subst _ _ _ alphaPull_constant, seriesLinear_subst _ _ _ betaPull_constant,
    seriesLinear_moment, arraySeries] using h
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section
lemma coeff_nat_mul (k n : ℕ) (p : PowerSeries ℝ) :
    coeff n ((k:PowerSeries ℝ)*p) = (k:ℝ)*coeff n p := by
  rw [← map_natCast C k, coeff_C_mul]

lemma momentSeries_zero : mk (momentScalar 0) = hyperSeries := by
  ext n
  simp [momentScalar_zero, hyperSeries]

lemma moment_identity_one :
    X*mk (momentScalar 1) = C 9*X*hyperSeries+(C 27*X-1)*hyperTheta := by
  ext n
  cases n with
  | zero => simp [hyperSeries, hyperTheta]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
      coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta, momentScalar_one,
      Nat.cast_add, Nat.cast_one]
    ring

lemma moment_identity_two :
    C 6*X^2*mk (momentScalar 2) = C 18*X*hyperSeries+(C 27*X-1)*hyperTheta-C 12*X := by
  ext n
  rcases n with _ | _ | n
  · simp [hyperSeries, hyperTheta]
  · norm_num [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, hyperSeries, hyperTheta, hyperCoeff]
  · simp only [sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul,
      coeff_X_pow_mul', coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta,
      coeff_X, show n+2≠1 by omega, if_false, mul_zero, sub_zero,
      show 2≤n+2 by omega, if_true, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show n+1+1-2=n by omega, momentScalar_two,
      Nat.cast_add, Nat.cast_one]
    ring

lemma moment_identity_three :
    C 30*X^2*mk (momentScalar 3) =
      C 6*X*(C 108*X+1)*hyperSeries+(C 27*X-1)*(C 81*X+1)*hyperTheta := by
  ext n
  rcases n with _ | _ | n
  · simp [hyperSeries, hyperTheta]
  · norm_num [sub_mul, add_mul, mul_add, mul_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, hyperSeries, hyperTheta, hyperCoeff]
  · have he : C 6*X*(C 108*X+1)*hyperSeries+(C 27*X-1)*(C 81*X+1)*hyperTheta =
        C 648*X^2*hyperSeries+C 6*X*hyperSeries+C 2187*X^2*hyperTheta-C 54*X*hyperTheta-hyperTheta := by norm_num only [map_ofNat]; ring
    rw [he]
    simp only [mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul',
      coeff_succ_X_mul, coeff_mk, hyperSeries, hyperTheta, show 2≤n+2 by omega,
      if_true, Nat.add_sub_cancel, Nat.add_sub_cancel_left, show n+1+1-2=n by omega, momentScalar_three, Nat.cast_add, Nat.cast_one]
    ring

lemma moment_subst_identities (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    q*(mk (momentScalar 1)).subst q = 9*q*hyperSeries.subst q+(27*q-1)*hyperTheta.subst q ∧
    6*q^2*(mk (momentScalar 2)).subst q = 18*q*hyperSeries.subst q+(27*q-1)*hyperTheta.subst q-12*q ∧
    30*q^2*(mk (momentScalar 3)).subst q =
      6*q*(108*q+1)*hyperSeries.subst q+(27*q-1)*(81*q+1)*hyperTheta.subst q := by
  have hq' := HasSubst.of_constantCoeff_zero hq
  have h1 := congrArg (substAlgHom hq') moment_identity_one
  have h2 := congrArg (substAlgHom hq') moment_identity_two
  have h3 := congrArg (substAlgHom hq') moment_identity_three
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, substAlgHom_X,
    coe_substAlgHom] at h1 h2 h3
  exact ⟨h1,h2,h3⟩
end
end A264946Proof

namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
def finalMultiplier (t : K) : K := 15*t^3*(1-2*t)^2*(1+2*t)^3*(1+2*t+4*t^2)^2
def finalR (t : K) : K := -15*t^3*(1-2*t)*(1+2*t)^2*(1+2*t+4*t^2)^2*(44*t^2-48*t+37)
def finalFA (t : K) : K := 6*t^2*(1+2*t)^3*(1+2*t+4*t^2)^2*(10*t^3-114*t^2+120*t+1)
def finalTA (t : K) : K := (8*t-1)*(1+2*t)^3*(1+2*t+4*t^2)^2*(46*t^4-374*t^3+330*t^2+22*t+1)
def finalFB (t : K) : K := 18*t^2*(1-2*t)^3*(1+2*t)^2*(4*t+1)^2*(10*t^3-6*t^2+12*t+1)
def betaPolynomial (t : K) : K := 96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1
def finalTB (t : K) : K := -3*(1-2*t)^3*(4*t+1)^2*betaPolynomial t

section Field
variable {F : Type*} [Field F]
def compactH1 (q f h : F) : F := 9*f+27*h-q*h
def compactH2 (q f h : F) : F := q*(3*f+9/2*h-2)-q^2*h/6
def compactH3 (q f h : F) : F := (108/5+q/5)*f+(729/10-9*q/5-q^2/30)*h

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
lemma final_algebra (t f h g k : F) (ht : t ≠ 0) (hd : 1-2*t ≠ 0)
    (he : 1+2*t ≠ 0) (hA : 1+2*t+4*t^2 ≠ 0) (hp : 1+t ≠ 0)
    [CharZero F] :
  let a := (1-2*t)^3/t^2
  let b := (1+2*t+4*t^2)^3/(t^2*(1+2*t)^2)
  finalMultiplier t *
    ((partialQ t+partialA0 t*f+partialA1 t*compactH1 a f h+
      partialA2 t*compactH2 a f h+partialA3 t*compactH3 a f h+
      partialB0 t*g+partialB1 t*compactH1 b g k+
      partialB2 t*compactH2 b g k+partialB3 t*compactH3 b g k)/partialE t) =
    finalR t+finalFA t*f+finalTA t*h+finalFB t*g+finalTB t*k := by
  dsimp [compactH1,compactH2,compactH3,partialQ,partialE,partialA0,partialA1,partialA2,partialA3,
    partialB0,partialB1,partialB2,partialB3,finalMultiplier,finalR,finalFA,finalTA,finalFB,finalTB,betaPolynomial]
  have hp' : t+1 ≠ 0 := by simpa [add_comm] using hp
  have he' : 2*t+1 ≠ 0 := by simpa [add_comm] using he
  have hA' : 4*t^2+2*t+1 ≠ 0 := by convert hA using 1 <;> ring
  have hdn : 1-t*2 ≠ 0 := by convert hd using 1 <;> ring
  have hen : 1+t*2 ≠ 0 := by convert he using 1 <;> ring
  have hen' : t*2+1 ≠ 0 := by convert he using 1 <;> ring
  have hAn : t*(t*4+2)+1 ≠ 0 := by convert hA using 1 <;> ring
  field_simp [ht,hd,he,hA,hp,hp',he',hA',hdn,hen,hen',hAn]
  ring
end Field
end
end A264946Proof

namespace A264946Proof
variable {K L : Type*} [CommRing K] [CommRing L]
@[simp] lemma map_partialE (f : K →+* L) (x : K) : f (partialE x)=partialE (f x) := by
  simp only [partialE, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialQ (f : K →+* L) (x : K) : f (partialQ x)=partialQ (f x) := by
  simp only [partialQ, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA0 (f : K →+* L) (x : K) : f (partialA0 x)=partialA0 (f x) := by
  simp only [partialA0, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA1 (f : K →+* L) (x : K) : f (partialA1 x)=partialA1 (f x) := by
  simp only [partialA1, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA2 (f : K →+* L) (x : K) : f (partialA2 x)=partialA2 (f x) := by
  simp only [partialA2, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialA3 (f : K →+* L) (x : K) : f (partialA3 x)=partialA3 (f x) := by
  simp only [partialA3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB0 (f : K →+* L) (x : K) : f (partialB0 x)=partialB0 (f x) := by
  simp only [partialB0, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB1 (f : K →+* L) (x : K) : f (partialB1 x)=partialB1 (f x) := by
  simp only [partialB1, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB2 (f : K →+* L) (x : K) : f (partialB2 x)=partialB2 (f x) := by
  simp only [partialB2, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_partialB3 (f : K →+* L) (x : K) : f (partialB3 x)=partialB3 (f x) := by
  simp only [partialB3, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalMultiplier (f : K →+* L) (x : K) : f (finalMultiplier x)=finalMultiplier (f x) := by
  simp only [finalMultiplier, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalR (f : K →+* L) (x : K) : f (finalR x)=finalR (f x) := by
  simp only [finalR, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalFA (f : K →+* L) (x : K) : f (finalFA x)=finalFA (f x) := by
  simp only [finalFA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalTA (f : K →+* L) (x : K) : f (finalTA x)=finalTA (f x) := by
  simp only [finalTA, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalFB (f : K →+* L) (x : K) : f (finalFB x)=finalFB (f x) := by
  simp only [finalFB, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_betaPolynomial (f : K →+* L) (x : K) : f (betaPolynomial x)=betaPolynomial (f x) := by
  simp only [betaPolynomial, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
@[simp] lemma map_finalTB (f : K →+* L) (x : K) : f (finalTB x)=finalTB (f x) := by
  simp only [finalTB, betaPolynomial, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, map_neg]
end A264946Proof

namespace A264946Proof
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
lemma compact_from_relations (a f h u v w : F) (ha : a≠0)
    (h1 : a*u=9*a*f+(27*a-1)*h)
    (h2 : 6*a^2*v=18*a*f+(27*a-1)*h-12*a)
    (h3 : 30*a^2*w=6*a*(108*a+1)*f+(27*a-1)*(81*a+1)*h) :
    u=compactH1 a⁻¹ f h ∧ v=compactH2 a⁻¹ f h ∧ w=compactH3 a⁻¹ f h := by
  constructor
  · apply mul_left_cancel₀ ha
    rw [h1]
    dsimp [compactH1]
    field_simp
    ring
  constructor
  · apply mul_left_cancel₀ (show 6*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    rw [h2]
    dsimp [compactH2]
    field_simp
    ring
  · apply mul_left_cancel₀ (show 30*a^2≠0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha))
    rw [h3]
    dsimp [compactH3]
    field_simp
    ring
end
end A264946Proof

namespace A264946Proof
open PowerSeries
noncomputable section

abbrev SeriesField := FractionRing (PowerSeries ℝ)
def seriesEmbedding : PowerSeries ℝ →+* SeriesField := algebraMap _ _
lemma seriesEmbedding_injective : Function.Injective seriesEmbedding := IsFractionRing.injective _ _

lemma seriesEmbedding_ne_zero (p : PowerSeries ℝ) (hp : p≠0) : seriesEmbedding p≠0 := by
  intro h
  apply hp
  apply seriesEmbedding_injective
  simpa using h

set_option maxHeartbeats 5000000 in
lemma arraySeries_hypergeometric :
    finalMultiplier X*arraySeries = finalR X+
      finalFA X*hyperSeries.subst alphaPull+finalTA X*hyperTheta.subst alphaPull+
      finalFB X*hyperSeries.subst betaPull+finalTB X*hyperTheta.subst betaPull := by
  letI : CharZero (PowerSeries ℝ) := charZero_of_injective_ringHom PowerSeries.C_injective
  letI : CharZero SeriesField := charZero_of_injective_ringHom seriesEmbedding_injective
  let j := seriesEmbedding
  let t := j X
  have ht : t≠0 := seriesEmbedding_ne_zero _ X_ne_zero
  have hd : 1-2*t≠0 := by
    have h := seriesEmbedding_ne_zero (1-2*X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_sub, map_one, map_mul, map_ofNat] using h
  have he : 1+2*t≠0 := by
    have h := seriesEmbedding_ne_zero (1+2*X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one, map_mul, map_ofNat] using h
  have hA : 1+2*t+4*t^2≠0 := by
    have h := seriesEmbedding_ne_zero (1+2*X+4*X^2) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one, map_mul, map_pow, map_ofNat] using h
  have hp : 1+t≠0 := by
    have h := seriesEmbedding_ne_zero (1+X) (series_ne_zero_of_constant_one (by simp))
    simpa only [map_add, map_one] using h
  have hE : partialE t≠0 := by
    unfold partialE
    apply mul_ne_zero
    · apply mul_ne_zero
      · exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (by simpa [add_comm] using hp))
      · simpa [add_comm] using he
    · apply pow_ne_zero
      convert hA using 1 <;> ring
  have ha : j alphaPull=t^2/(1-2*t)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hd)).mpr
    have h := congrArg j alphaPull_relation
    simpa only [map_mul, map_pow, map_sub, map_one, map_ofNat] using h
  have hb : j betaPull=t^2*(1+2*t)^2/(1+2*t+4*t^2)^3 := by
    apply (eq_div_iff (pow_ne_zero _ hA)).mpr
    have h := congrArg j betaPull_relation
    simpa only [baseA, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat] using h
  have ha0 : j alphaPull≠0 := by rw [ha]; exact div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hd)
  have hb0 : j betaPull≠0 := by rw [hb]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ he)) (pow_ne_zero _ hA)
  have has := moment_subst_identities alphaPull alphaPull_constant
  have hbs := moment_subst_identities betaPull betaPull_constant
  have h1a := congrArg j has.1
  have h2a := congrArg j has.2.1
  have h3a := congrArg j has.2.2
  have h1b := congrArg j hbs.1
  have h2b := congrArg j hbs.2.1
  have h3b := congrArg j hbs.2.2
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one] at h1a h2a h3a h1b h2b h3b
  obtain ⟨h1a,h2a,h3a⟩ := compact_from_relations _ _ _ _ _ _ ha0 h1a h2a h3a
  obtain ⟨h1b,h2b,h3b⟩ := compact_from_relations _ _ _ _ _ _ hb0 h1b h2b h3b
  have hcount := congrArg j arraySeries_partial
  simp only [map_mul, map_add, map_partialE, map_partialQ, map_partialA0,map_partialA1,
    map_partialA2,map_partialA3,map_partialB0,map_partialB1,map_partialB2,map_partialB3,
    momentSeries_zero] at hcount
  rw [h1a,h2a,h3a,h1b,h2b,h3b,ha,hb,inv_div,inv_div] at hcount
  rw [mul_comm (partialE t)] at hcount
  have hsolve := (eq_div_iff hE).mpr hcount
  apply seriesEmbedding_injective
  simp only [map_mul, map_add, map_finalMultiplier,map_finalR,map_finalFA,map_finalTA,map_finalFB,map_finalTB]
  rw [hsolve]
  exact final_algebra t _ _ _ _ ht hd he hA hp
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section

def thetaPS (p : PowerSeries ℝ) : PowerSeries ℝ := X*derivative ℝ p

@[simp] lemma coeff_thetaPS (p : PowerSeries ℝ) (n : ℕ) :
    coeff n (thetaPS p) = (n:ℝ)*coeff n p := by
  cases n with
  | zero => simp [thetaPS]
  | succ n => simp [thetaPS, coeff_succ_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]; ring

lemma hyperTheta_eq : hyperTheta=thetaPS hyperSeries := by
  ext n
  simp [hyperTheta, hyperSeries]

lemma hyperTheta_derivative :
    (1-C 27*X)*derivative ℝ hyperTheta = C 27*hyperTheta+C 6*hyperSeries := by
  ext n
  cases n with
  | zero =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_zero_X_mul,
      coeff_derivative, hyperTheta, hyperSeries, coeff_mk]
    norm_num [hyperCoeff]
  | succ n =>
    simp only [sub_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul,
      coeff_succ_X_mul, coeff_derivative, hyperTheta, hyperSeries, coeff_mk,
      Nat.cast_add, Nat.cast_one]
    have h := hyperCoeff_recurrence (n+1)
    push_cast at h
    nlinarith [h]

lemma subst_thetaPS (p q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    q*thetaPS (p.subst q)=thetaPS q*(thetaPS p).subst q := by
  have hh := HasSubst.of_constantCoeff_zero hq
  unfold thetaPS
  rw [derivative_subst hh, subst_mul hh, subst_X hh]
  ring

lemma subst_hyper_derivative (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (1-C 27*q)*thetaPS (hyperTheta.subst q) =
      thetaPS q*(C 27*hyperTheta.subst q+C 6*hyperSeries.subst q) := by
  have hh := HasSubst.of_constantCoeff_zero hq
  have h := congrArg (fun p : PowerSeries ℝ => p.subst q) hyperTheta_derivative
  have hone : (1:PowerSeries ℝ).subst q=1 := by rw [←coe_substAlgHom hh,map_one]
  rw [subst_mul hh, subst_sub hh, hone, subst_mul hh, subst_C, subst_X hh,
    subst_add hh, subst_mul hh, subst_C, subst_mul hh, subst_C] at h
  change (1-C 27*q)*(derivative ℝ hyperTheta).subst q =
    C 27*hyperTheta.subst q+C 6*hyperSeries.subst q at h
  unfold thetaPS
  rw [derivative_subst hh]
  change (1-C 27*q)*(X*((derivative ℝ hyperTheta).subst q*derivative ℝ q)) = _
  linear_combination X*derivative ℝ q*h
end
end A264946Proof
namespace A264946Proof
open Finset HahnSeries
noncomputable section
abbrev LSeries := LaurentSeries ℝ
instance : CharZero LSeries := charZero_of_injective_ringHom HahnSeries.C_injective

def laurentThetaLinear : LSeries →ₗ[ℝ] LSeries where
  toFun f := ⟨fun n => (n:ℝ)*f.coeff n, f.isPWO_support.mono (by
    intro n hn
    exact fun he => hn (by simp [he]))⟩
  map_add' f g := by ext n; simp [mul_add]
  map_smul' r f := by ext n; simp; ring

@[simp] lemma laurentTheta_coeff (f : LSeries) (n : ℤ) :
    (laurentThetaLinear f).coeff n=(n:ℝ)*f.coeff n := rfl

lemma laurentTheta_support (f : LSeries) : (laurentThetaLinear f).support ⊆ f.support := by
  intro n hn
  exact fun he => hn (by simp [he])

lemma laurentTheta_mul (f g : LSeries) :
    laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f := by
  rw [mul_comm g (laurentThetaLinear f)]
  ext n
  rw [laurentTheta_coeff, coeff_add, coeff_mul,
    coeff_mul_right' g.isPWO_support (laurentTheta_support g),
    coeff_mul_left' f.isPWO_support (laurentTheta_support f)]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := (Finset.mem_antidiagonal.mp hij).2.2
  simp only [laurentTheta_coeff]
  rw [← hij', Int.cast_add]
  ring

def laurentTheta : Derivation ℝ LSeries LSeries where
  toFun := fun f => laurentThetaLinear f
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by
    change laurentThetaLinear (algebraMap ℝ LSeries c*f)=c • laurentThetaLinear f
    ext n
    simp [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_mul]
  map_one_eq_zero' := by ext n; simp [laurentTheta_coeff, HahnSeries.coeff_one]
  leibniz' f g := by
    change laurentThetaLinear (f*g)=f*laurentThetaLinear g+g*laurentThetaLinear f
    exact laurentTheta_mul f g

lemma laurentTheta_single (n : ℤ) (r : ℝ) :
    laurentTheta (single n r) = single n ((n:ℝ)*r) := by
  ext m
  change (m:ℝ)*(single n r : LSeries).coeff m = _
  simp only [coeff_single]
  split_ifs with h <;> simp_all

lemma laurentTheta_X : laurentTheta (HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X) =
    HahnSeries.ofPowerSeries ℤ ℝ PowerSeries.X := by
  rw [HahnSeries.ofPowerSeries_X, laurentTheta_single]
  norm_num
end
end A264946Proof
namespace A264946Proof
open PowerSeries HahnSeries
noncomputable section

def laurentEmbed : PowerSeries ℝ →+* LSeries := HahnSeries.ofPowerSeries ℤ ℝ
lemma laurentEmbed_injective : Function.Injective laurentEmbed := HahnSeries.ofPowerSeries_injective

lemma laurentTheta_embed (p : PowerSeries ℝ) :
    laurentTheta (laurentEmbed p)=laurentEmbed (thetaPS p) := by
  ext n
  change (n:ℝ)*(laurentEmbed p).coeff n=(laurentEmbed (thetaPS p)).coeff n
  change (n:ℝ)*(p : LSeries).coeff n=((thetaPS p) : LSeries).coeff n
  cases n <;> simp [PowerSeries.coeff_coe, coeff_thetaPS]

lemma laurentEmbed_nonzero (p : PowerSeries ℝ) (hp : p≠0) : laurentEmbed p≠0 := by
  intro h
  apply hp
  apply laurentEmbed_injective
  simpa using h

lemma laurent_hyper_system (q : PowerSeries ℝ) (hq : PowerSeries.constantCoeff q=0) (hqn : q≠0) :
    laurentTheta (laurentEmbed (hyperSeries.subst q)) =
      (laurentTheta (laurentEmbed q)/laurentEmbed q)*laurentEmbed (hyperTheta.subst q) ∧
    laurentTheta (laurentEmbed (hyperTheta.subst q)) =
      (laurentTheta (laurentEmbed q)/laurentEmbed q)*
        (27*laurentEmbed q/(1-27*laurentEmbed q))*
        (laurentEmbed (hyperTheta.subst q)+2/9*laurentEmbed (hyperSeries.subst q)) := by
  have hq0 := laurentEmbed_nonzero q hqn
  have hz : 1-27*laurentEmbed q≠0 := by
    have h := laurentEmbed_nonzero (1-27*q) (series_ne_zero_of_constant_one (by simp [hq]))
    simpa only [map_sub,map_mul,map_one,map_ofNat] using h
  constructor
  · have h := subst_thetaPS hyperSeries q hq
    rw [←hyperTheta_eq] at h
    have hh := congrArg laurentEmbed h
    simp only [map_mul,←laurentTheta_embed] at hh
    apply mul_left_cancel₀ hq0
    rw [hh]
    field_simp
  · have h := congrArg laurentEmbed (subst_hyper_derivative q hq)
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat,←laurentTheta_embed] at h
    have hs : laurentTheta (laurentEmbed (hyperTheta.subst q)) =
        (laurentTheta (laurentEmbed q)*(27*laurentEmbed (hyperTheta.subst q)+6*laurentEmbed (hyperSeries.subst q)))/(1-27*laurentEmbed q) := by
      apply (eq_div_iff hz).mpr
      simpa only [mul_comm] using h
    rw [hs]
    field_simp
    ring
end
end A264946Proof
namespace A264946Proof
variable {K : Type*} [Field K] [Algebra ℝ K]
lemma derivation_ofNat (D : Derivation ℝ K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n : K)=0 := D.map_natCast n
end A264946Proof
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
def pullJ0 (t : K) : K := -2*(t + 1)/(2*t - 1)
def pullJ1 (t : K) : K := -2*(t + 1)*(2*t - 1)*(4*t + 1)/((2*t + 1)*(4*t^2 + 2*t + 1))
def pullK0 (t : K) : K := -27*t^2/((t + 1)^2*(8*t - 1))
def pullK1 (t : K) : K := 27*t^2*(2*t + 1)^2/((t + 1)^2*(2*t - 1)^2*(4*t + 1)^2)
def certValue0 (t f h g k : K) : K :=
  ((t*(44*t - 48) + 37)/((2*t - 1)*(2*t + 1))) +
    ((t*(t*(20*t - 228) + 240) + 2)/(5*t*(2*t - 1)^2))*f +
    ((t*(t*(t*(t*(368*t - 3038) + 3014) - 154) - 14) - 1)/(15*t^3*(2*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(1152 - 1920*t) - 1944) - 348) + 396) + 108) + 6)/(5*t*(2*t + 1)*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3072*t - 34816) - 23104) - 25056) - 29568) - 6384) + 5796) + 3462) + 762) + 66) - 4) - 1)/(5*t^3*(2*t + 1)^3*(4*t^2 + 2*t + 1)^2))*k
def certValue1 (t f h g k : K) : K :=
  ((t*(t*(192*t - 384) + 48))/((2*t - 1)^2*(2*t + 1)^2)) +
    ((t*(t*(300*t - 756) - 90) - 6)/(5*t*(t + 1)*(2*t - 1)^2))*f +
    ((t*(t*(t*(t*(t*(1482 - 20*t) - 3042) - 154) + 24) + 9) + 1)/(5*t^3*(t + 1)*(2*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(t*(11520 - 9216*t) + 14976) + 4176) + 1620) + 396) - 54) - 18)/(5*t*(t + 1)*(2*t + 1)^2*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(6144*t + 55296) - 73344) + 54720) + 374304) + 372672) + 186696) + 62460) + 12006) - 606) - 666) - 12) + 27) + 3)/(5*t^3*(t + 1)*(2*t + 1)^4*(4*t^2 + 2*t + 1)^2))*k
def certValue2 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(3072 - 768*t) - 1152) + 768) - 48))/((2*t - 1)^3*(2*t + 1)^3)) +
    ((t*(t*(t*(t*(18828 - 2520*t) - 4392) + 450) - 72) - 18)/(5*t*(t + 1)^2*(2*t - 1)^2*(8*t - 1)))*f +
    ((t*(t*(t*(t*(t*(t*(78630 - 14796*t) - 21756) + 2424) - 666) - 183) - 6) + 3)/(5*t^3*(t + 1)^2*(2*t - 1)^2*(8*t - 1)))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(32256*t - 203904) - 131328) - 14400) - 122256) - 97848) - 13572) + 3024) + 270) - 288) - 54)/(5*t*(t + 1)^2*(2*t - 1)*(2*t + 1)^3*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(24576*t + 122880) + 1445376) - 1427712) - 5542656) - 5162688) - 4206336) - 3741552) - 2073456) - 548292) - 55662) - 11436) - 7872) - 1374) + 243) + 102) + 9)/(5*t^3*(t + 1)^2*(2*t - 1)*(2*t + 1)^5*(4*t^2 + 2*t + 1)^2))*k
def certValue3 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(3072*t - 24576) + 17664) - 24576) + 4416) - 1536) + 48))/((2*t - 1)^4*(2*t + 1)^4)) +
    ((t*(t*(t*(t*(t*(t*(20160*t - 390024) + 433764) - 84348) + 18810) + 2682) + 306) - 54)/(5*t*(t + 1)^3*(2*t - 1)^2*(8*t - 1)^2))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(138528*t - 1760316) + 1803810) - 470718) + 88584) + 14010) + 3447) - 249) - 105) + 9)/(5*t^3*(t + 1)^3*(2*t - 1)^2*(8*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1939968 - 147456*t) - 847872) - 254592) + 5330880) + 4732128) + 1315008) + 372600) + 264492) + 83988) + 14166) - 1098) - 1170) - 162)/(5*t*(t + 1)^3*(2*t - 1)^2*(2*t + 1)^4*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(98304*t + 589824) - 4515840) + 38261760) + 57134592) + 35249664) + 89933568) + 151410816) + 118802496) + 55633728) + 21891960) + 8645220) + 2602230) + 402246) - 28068) - 25374) - 1863) + 1353) + 357) + 27)/(5*t^3*(t + 1)^3*(2*t - 1)^2*(2*t + 1)^6*(4*t^2 + 2*t + 1)^2))*k
def certValue4 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(196608 - 12288*t) - 233472) + 540672) - 176640) + 135168) - 14592) + 3072) - 48))/((2*t - 1)^5*(2*t + 1)^5)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(7212672 - 161280*t) - 20859048) + 10782108) - 3450168) - 51858) - 105660) - 1296) + 2340) - 162)/(5*t*(t + 1)^4*(2*t - 1)^2*(8*t - 1)^3))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(35612160 - 1269504*t) - 87399900) + 50673582) - 15272244) + 592038) - 565038) - 54459) + 14058) + 2232) - 552) + 27)/(5*t^3*(t + 1)^4*(2*t - 1)^2*(8*t - 1)^3))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(516096*t - 18266112) + 36421632) - 21067776) - 149370624) - 114983424) - 60486336) - 69721344) - 51378192) - 17374536) - 3747348) - 810720) + 25434) + 28476) - 8136) - 4284) - 486)/(5*t*(t + 1)^4*(2*t - 1)^3*(2*t + 1)^5*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(393216*t + 2752512) + 36102144) - 456265728) - 135118848) + 34274304) - 2373505536) - 4537963008) - 4211718144) - 3238986624) - 2443573344) - 1437585552) - 573786816) - 160532292) - 33640614) - 4646244) - 518814) - 272418) - 90705) - 810) + 5640) + 1200) + 81)/(5*t^3*(t + 1)^4*(2*t - 1)^3*(2*t + 1)^7*(4*t^2 + 2*t + 1)^2))*k
def certValue5 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(49152*t - 1572864) + 2912256) - 10223616) + 5167104) - 6488064) + 1291776) - 638976) + 45504) - 6144) + 48))/((2*t - 1)^6*(2*t + 1)^6)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1290240*t - 125277696) + 763712064) - 879171624) + 437631444) - 66818844) + 23560470) + 1650402) - 60912) - 62568) + 10998) - 486)/(5*t*(t + 1)^5*(2*t - 1)^2*(8*t - 1)^4))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(11446272*t - 676481280) + 3345185760) - 3873881436) + 1932075738) - 394020630) + 103816638) + 7161372) + 1037259) - 469881) - 17628) + 20454) - 2319) + 81)/(5*t^3*(t + 1)^5*(2*t - 1)^2*(8*t - 1)^4))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(154607616 - 2359296*t) - 753352704) + 1056983040) + 3039833088) + 1687182336) + 2562181632) + 4874429952) + 4057151616) + 2032328160) + 995749632) + 450958968) + 112402188) + 12737268) + 3435066) + 1052838) + 122544) - 38160) - 14886) - 1458)/(5*t*(t + 1)^5*(2*t - 1)^4*(2*t + 1)^6*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1572864*t + 12582912) - 87982080) + 5038424064) - 8001380352) - 1330200576) + 61649319936) + 104637324288) + 117104736768) + 150180711936) + 165496798848) + 127276659648) + 72981786336) + 35188714752) + 14207779752) + 4268153700) + 913984806) + 171343590) + 32692518) + 2773944) - 1064991) - 338907) + 9936) + 21246) + 3939) + 243)/(5*t^3*(t + 1)^5*(2*t - 1)^4*(2*t + 1)^8*(4*t^2 + 2*t + 1)^2))*k
def certValue6 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(12582912 - 196608*t) - 35487744) + 179306496) - 129552384) + 237502464) - 72339456) + 59375616) - 8097024) + 2801664) - 138624) + 12288) - 48))/((2*t - 1)^7*(2*t + 1)^7)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(2100215808 - 10321920*t) - 24132040704) + 53787508992) - 44141384808) + 15539869548) - 4691626056) + 117010602) - 113487480) + 4846086) + 840744) - 442890) + 44352) - 1458)/(5*t*(t + 1)^6*(2*t - 1)^2*(8*t - 1)^5))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(12350828544 - 101892096*t) - 111832564224) + 235226380608) - 192888242076) + 75123565638) - 21299329620) + 1448078940) - 605684214) + 819927) + 10564854) - 1046991) - 523134) + 115251) - 8850) + 243)/(5*t^3*(t + 1)^6*(2*t - 1)^2*(8*t - 1)^5))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(33030144*t - 5199888384) + 47509438464) - 117600878592) - 207184822272) - 70977613824) - 431874459648) - 1009490899968) - 1070965960704) - 871262171136) - 704000361600) - 469655832960) - 219831693696) - 77002883568) - 24476687352) - 6779941092) - 1226082168) - 117632250) + 4333176) + 3708666) - 284904) - 356598) - 67680) - 4374)/(5*t*(t + 1)^6*(2*t - 1)^5*(2*t + 1)^7*(4*t + 1)*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(25165824*t + 232783872) + 3298295808) - 190254022656) + 884375224320) - 470618996736) - 5925057183744) - 8870418186240) - 13679089225728) - 27291375894528) - 39486720211968) - 40572551605248) - 34036111937280) - 24826905569280) - 15086729603904) - 7295717673984) - 2841849412656) - 932214508896) - 257200840620) - 54948417630) - 8042953716) - 673869084) - 42362574) - 26692635) - 10360338) - 985917) + 371082) + 127113) + 15654) + 729)/(5*t^3*(t + 1)^6*(2*t - 1)^5*(2*t + 1)^9*(4*t + 1)*(4*t^2 + 2*t + 1)^2))*k
def certValue7 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(786432*t - 100663296) + 428408832) - 3019898880) + 2981412864) - 7493124096) + 3191476224) - 3800039424) + 797869056) - 468320256) + 46584576) - 11796480) + 418368) - 24576) + 48))/((2*t - 1)^8*(2*t + 1)^8)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(82575360*t - 34503819264) + 697289564160) - 2735102462976) + 3685559396544) - 2220382835496) + 859906149732) - 141828254748) + 39155113314) + 163449378) + 215928234) + 15230682) + 12840246) - 2313954) + 165978) - 4374)/(5*t*(t + 1)^7*(2*t - 1)^2*(8*t - 1)^6))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(897712128*t - 219822931968) + 3430897717248) - 12197163926016) + 16047053880864) - 10073736870876) + 3922020522450) - 783479140206) + 183066176412) - 2427864750) + 1615629513) - 143784207) + 68260653) + 7418085) - 4074111) + 542889) - 32037) + 729)/(5*t^3*(t + 1)^7*(2*t - 1)^2*(8*t - 1)^6))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(169435201536 - 603979776*t) - 2767463645184) + 11374794768384) + 9208983453696) - 3256268783616) + 64418991095808) + 162507870904320) + 207650791784448) + 246570566215680) + 282687158928384) + 254455510491648) + 174889785835008) + 99861232371840) + 49829381446464) + 20695877669088) + 6715834584768) + 1727963762040) + 374199775884) + 64069422948) + 7699879134) + 979115454) + 196090038) + 15619734) - 6226038) - 2133774) - 270954) - 13122)/(5*t*(t + 1)^7*(2*t - 1)^6*(2*t + 1)^8*(4*t + 1)^2*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(402653184*t + 4227858432) - 22900899840) + 7161237209088) - 67821592117248) + 113354410819584) + 502836571275264) + 565870938685440) + 1459218879479808) + 4232939100045312) + 7420160616136704) + 9681800401108992) + 10982964289769472) + 10851483803510784) + 8909798945166336) + 6037816699883520) + 3458283117362688) + 1699323941177856) + 707659008418176) + 244442980537920) + 69629688201624) + 16501767050004) + 3240257486406) + 515260020102) + 67754386656) + 7610214282) + 232120287) - 229522185) - 52497765) + 2235939) + 3091647) + 626583) + 58281) + 2187)/(5*t^3*(t + 1)^7*(2*t - 1)^6*(2*t + 1)^10*(4*t + 1)^2*(4*t^2 + 2*t + 1)^2))*k
def certValue8 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(805306368 - 3145728*t) - 5152702464) + 49727668224) - 65197572096) + 216073764864) - 122156875776) + 196532502528) - 57446572032) + 49133125632) - 7634804736) + 3376152576) - 254678016) + 48562176) - 1257984) + 49152) - 48))/((2*t - 1)^9*(2*t + 1)^9)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(560337518592 - 660602880*t) - 19019200167936) + 122852336173056) - 263421161316864) + 248691726322560) - 135508640469480) + 41307528369852) - 11019643181496) + 878905108854) - 264751827660) - 4735588176) - 3094200324) - 270920052) + 85320468) - 10533420) + 594396) - 13122)/(5*t*(t + 1)^8*(2*t - 1)^2*(8*t - 1)^7))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3847286685696 - 7842299904*t) - 99364358602752) + 566029420634112) - 1156284095283456) + 1101434620110720) - 609241499036700) + 200585323814046) - 51989393895108) + 5749947376890) - 1308801319698) + 1577463807) - 11317886130) - 2554295748) + 89446938) + 103510488) - 23689722) + 2323722) - 112188) + 2187)/(5*t^3*(t + 1)^8*(2*t - 1)^2*(8*t - 1)^7))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(8455716864*t - 5513731375104) + 151873130594304) - 999313794662400) + 204771269541888) + 881045787377664) - 9152853812969472) - 22034768809623552) - 33065613436649472) - 55067253240545280) - 82435355431354368) - 94280976505294848) - 86918298510200832) - 69356935513967616) - 48028527115158528) - 27934177507087104) - 13510626878564352) - 5538682240243776) - 1947873522794688) - 573588065325744) - 136742740414776) - 26719568446932) - 4479788589192) - 611085560094) - 51376055220) + 351933120) + 588608964) - 51960492) - 51405300) - 10585836) - 1014300) - 39366)/(5*t*(t + 1)^8*(2*t - 1)^7*(2*t + 1)^9*(4*t + 1)^3*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(6442450944*t + 75698798592) + 1148366880768) - 254194351079424) + 4482732285493248) - 15431360732725248) - 34091800294588416) - 17124871136870400) - 160025122982068224) - 597534030543323136) - 1191052491781570560) - 1923510057486385152) - 2818925151901777920) - 3545120177663754240) - 3706593587530506240) - 3278576725877465088) - 2507194275468244992) - 1662311324393462784) - 947789941565558784) - 462961716073915392) - 194456755492068480) - 70391457749389920) - 21796691399054352) - 5699423250469488) - 1251250761467244) - 231208317839430) - 35370081838428) - 4144164746922) - 317216902002) - 19241817147) - 6100645734) - 1833563220) - 159898866) + 51796992) + 18875586) + 2778606) + 208416) + 6561)/(5*t^3*(t + 1)^8*(2*t - 1)^7*(2*t + 1)^11*(4*t + 1)^3*(4*t^2 + 2*t + 1)^2))*k
def certValue9 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(12582912*t - 6442450944) + 61885906944) - 808527593472) + 1381241978880) - 5881957711872) + 4267960958976) - 8881925259264) + 3411802226688) - 3930650050560) + 852950556672) - 555120328704) + 66686889984) - 22976397312) + 1348869120) - 197394432) + 3777216) - 98304) + 48))/((2*t - 1)^10*(2*t + 1)^10)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(5284823040*t - 9040199417856) + 499149325467648) - 5061913544982528) + 16655515579994112) - 23629304456759808) + 18266215576571712) - 8385047491231656) + 2779559379276660) - 511403596143804) + 114875553571038) - 3108994735014) + 2056121311392) + 148724339904) + 10308925908) - 2194197084) + 476660988) - 44255124) + 2067966) - 39366)/(5*t*(t + 1)^9*(2*t - 1)^2*(8*t - 1)^8))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(68023222272*t - 66567854358528) + 2764883995262976) - 24248529997479936) + 74437577438091264) - 104069259147421440) + 81078320773816416) - 38681403067680732) + 12996738346287690) - 2688892012191798) + 554113810936050) - 31239185672100) + 9617386512609) + 567371824173) + 116717645376) - 9346353480) - 1493523288) + 781011792) - 119400138) + 9365088) - 384027) + 6561)/(5*t^3*(t + 1)^9*(2*t - 1)^2*(8*t - 1)^8))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(177507240247296 - 154618822656*t) - 8020817602412544) + 81574912799539200) - 117350108944662528) - 58866438733037568) + 1239211142144851968) + 2569498685744873472) + 4625344791017422848) + 10665715608135401472) + 19625365063039057920) + 27381647141001953280) + 32200855780447420416) + 33350896479359139840) + 29851990049424162816) + 22728332896711630848) + 14834062566249154560) + 8408008427107322880) + 4139742062850969600) + 1751978042794679040) + 633176289521208576) + 196273878836585184) + 52338168998930304) + 11812789135363320) + 2194594989346188) + 332441751655188) + 41703461692722) + 4349776327758) + 400632079392) + 42230963088) + 2883622860) - 845914500) - 313925436) - 47258100) - 3642606) - 118098)/(5*t*(t + 1)^9*(2*t - 1)^8*(2*t + 1)^10*(4*t + 1)^4*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(103079215104*t + 1340029796352) - 5315022028800) + 9028730999537664) - 270847513794183168) + 1654050636951453696) + 1254155683255812096) - 1803181206376808448) + 19784781572257873920) + 78521426161856151552) + 170170458922346348544) + 339053276524153405440) + 622215989296174596096) + 954957176228102406144) + 1224188154261792423936) + 1352682839110192496640) + 1306890087283833126912) + 1101424206818421080064) + 807550306277795794944) + 516616327740892022784) + 289581673280671060992) + 142269781804855280640) + 61048776459316717440) + 22802375233591108416) + 7405161201028587168) + 2087648273676271104) + 507381059832366024) + 104986457640369348) + 18289606204298310) + 2674985838103638) + 329586305207946) + 34161940546800) + 2820411464259) + 80840320071) - 40189158816) - 8785442040) + 161118288) + 433596696) + 98822406) + 11518956) + 725199) + 19683)/(5*t^3*(t + 1)^9*(2*t - 1)^8*(2*t + 1)^12*(4*t + 1)^4*(4*t^2 + 2*t + 1)^2))*k
def certValue10 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(51539607552 - 50331648*t) - 742869958656) + 13052405612544) - 28676899995648) + 154103426580480) - 140221536534528) + 366569016262656) - 178308372627456) + 263809105133568) - 75059648987136) + 65952276283392) - 11144273289216) + 5727640879104) - 547740377088) + 150491627520) - 7001196288) + 796655616) - 11335296) + 196608) - 48))/((2*t - 1)^11*(2*t + 1)^11)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(145310286348288 - 42278584320*t) - 12758617933479936) + 196076183677304832) - 957688595352649728) + 1981209828969529344) - 2150556405561824256) + 1388990744786815488) - 607155601634954856) + 173220382234839564) - 42129634750283592) + 4723703171134866) - 1149607320409080) - 33082201150290) - 18032978274480) - 712493539740) - 4340864088) - 16864830504) + 2331069048) - 176352822) + 7049016) - 118098)/(5*t*(t + 1)^10*(2*t - 1)^2*(8*t - 1)^9))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1142476618334208 - 586464362496*t) - 74772828880109568) + 979359577451790336) - 4387861692796993536) + 8776784402883809280) - 9488703590417488896) + 6248703935043131328) - 2786172378402981276) + 840914843766439158) - 203323385618324196) + 27754183038164256) - 5463583197801282) + 8259286026189) - 89666972320950) - 5351425123689) + 76937168592) - 21217989312) - 18854469216) + 4713206406) - 551353842) + 36204957) - 1292934) + 19683)/(5*t^3*(t + 1)^10*(2*t - 1)^2*(8*t - 1)^9))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(2164663517184*t - 5710691595976704) + 411993971217137664) - 6301647944508506112) + 19105672034173059072) - 7362541468734455808) - 155755550186661740544) - 250356011041208401920) - 601766096171603853312) - 1892972400018434555904) - 4063729766050479734784) - 6735798750750238310400) - 9794682361366436118528) - 12586537782554283343872) - 13926625878452608106496) - 13260296370659713155072) - 11013921255601416830976) - 8039339950934009290752) - 5147243411731152629760) - 2881425777361741264896) - 1411250070693167253504) - 606166503601690238976) - 228060818367592397184) - 74700682485855648768) - 21170420903128108032) - 5182049245512531312) - 1093433782216932216) - 196444130346461700) - 29446366492143288) - 3655466900859906) - 378360350283816) - 30433318394310) - 1209902482512) + 61408412172) - 5820780744) - 7229824128) - 1654819704) - 197077338) - 12717720) - 354294)/(5*t*(t + 1)^10*(2*t - 1)^9*(2*t + 1)^11*(4*t + 1)^5*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(1649267441664*t + 23502061043712) + 382114650390528) - 312635419709669376) + 15498597026878193664) - 154465695887265890304) + 108338409269241053184) + 356588408316283060224) - 2736586066990448246784) - 9551922827804333309952) - 22135392281359017836544) - 55397634710513557438464) - 123820191894379365924864) - 224683403206361446612992) - 344278728042129063149568) - 461315279587295830867968) - 543088496610673905500160) - 559868944784403953614848) - 506567772935206891388928) - 404495407303221465612288) - 286032432047980804300800) - 179187883565815597031424) - 99386707655401227141120) - 48806675762568454789632) - 21224690431729921836288) - 8164270120271485201920) - 2769367434184644306624) - 825185804613013521984) - 215259329806499168496) - 48981907347462927168) - 9658972530766713516) - 1633252264359420366) - 234092630215759236) - 28143321432226848) - 2776202354142762) - 211824763114857) - 12694230071910) - 1450344761787) - 321378441072) - 31105745232) + 6396926496) + 2763444882) + 470457222) + 45563943) + 2473914) + 59049)/(5*t^3*(t + 1)^10*(2*t - 1)^9*(2*t + 1)^13*(4*t + 1)^5*(4*t^2 + 2*t + 1)^2))*k
def certValue11 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(201326592*t - 412316860416) + 8915496468480) - 209869281951744) + 587652529127424) - 3933425538957312) + 4413710322892800) - 14195863345692672) + 8522424462606336) - 15684330433019904) + 5620633399590912) - 6331418523205632) + 1405158349897728) - 980270652063744) + 133162882228224) - 55452591194112) + 4310263987200) - 960308969472) + 35867463936) - 3202351104) + 34009920) - 393216) + 48))/((2*t - 1)^12*(2*t + 1)^12)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(338228674560*t - 2330850968469504) + 320181360830447616) - 7259578751766233088) + 51167591379003506688) - 150454640386108882944) + 226035490019349823488) - 199146501095052791808) + 115180581311261143488) - 45315134683429420584) + 13590309668106939012) - 2643219943278512508) + 550281992827935690) - 27601819468754742) + 12423363381895410) + 792232837806330) + 129925248908004) + 6220575698364) + 630527132808) - 93206306088) + 10611203634) - 676722366) + 23663970) - 354294)/(5*t*(t + 1)^11*(2*t - 1)^2*(8*t - 1)^10))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(5029943574528*t - 19489981433118720) + 1980693909658927104) - 37843846654435786752) + 241379603765569781760) - 675634138915950133248) + 998358482606206402560) - 885058841164368291840) + 519883373013448291488) - 211386166218138189276) + 64551116674648964418) - 13622728406306716590) + 2684826103346941344) - 214891118688935046) + 57257340265486083) + 2761775440894419) + 722407875995115) + 28511011841301) + 3680907895872) + 267559890240) - 144793006986) + 25101179220) - 2397540597) + 135742443) - 4298289) + 59049)/(5*t^3*(t + 1)^11*(2*t - 1)^2*(8*t - 1)^10))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(183089714184585216 - 39582418599936*t) - 20759000053211725824) + 466706841456579969024) - 2394963635452426321920) + 3106013390077899571200) + 17476986542514581274624) + 17811103479747506601984) + 78062027821912726437888) + 317583577202124033884160) + 758836769068897888370688) + 1473412781267615137923072) + 2595135574654835276906496) + 4008646727298103459184640) + 5318005102279311675359232) + 6135381722027002736148480) + 6241321030046269931126784) + 5616397022982901132492800) + 4466111617263267744546816) + 3141117097047174797180928) + 1959219497099263138136064) + 1085484021087004468236288) + 533820844728124914567168) + 232587897702560880634368) + 89661147565696312642560) + 30552928692169876110720) + 9181233490785627519936) + 2420585940800907281376) + 556510577351399468352) + 111110043279541856760) + 19184506812428688972) + 2831080909603990788) + 349416588935730294) + 35474852360038230) + 3002203060640478) + 222177834722430) + 15191206972956) + 778678892820) - 100101349656) - 45674412768) - 7924813938) - 783509634) - 43504434) - 1062882)/(5*t*(t + 1)^11*(2*t - 1)^10*(2*t + 1)^12*(4*t + 1)^6*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(26388279066624*t + 409018325532672) - 1055531162664960) + 10813606699223482368) - 853990947856469458944) + 13195250325138802999296) - 32544063083768683954176) - 24254410073431691231232) + 386494229414889583017984) + 1040980896549767498170368) + 2669462837739518750097408) + 8678761306146871317626880) + 22873641681653344015220736) + 47882674055879078593953792) + 86224866554023277487980544) + 137124839499741555515719680) + 191685508396969163663867904) + 235318674497291143166558208) + 255304824656141351912079360) + 246267862118502559090606080) + 211789432098827307625611264) + 162565313184182392986992640) + 111504684257054615589912576) + 68437079625073690624425984) + 37614955983428286736017408) + 18509923799139310241430528) + 8147383757238108152001024) + 3204030216388796764629504) + 1124214761355530475982080) + 351212688070126350407040) + 97372573570527523409472) + 23857603299460287800640) + 5143045328774896797624) + 970733559726762916788) + 159273868663686972486) + 22466010811676917590) + 2689770121462877556) + 271378608774268122) + 23106808066427445) + 1621532081565765) + 70191538233897) - 4980515368257) - 1489946612136) - 22712377032) + 58349790246) + 15269150856) + 2097348957) + 174089373) + 8313621) + 177147)/(5*t^3*(t + 1)^11*(2*t - 1)^10*(2*t + 1)^14*(4*t + 1)^6*(4*t^2 + 2*t + 1)^2))*k
def certValue12 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3298534883328 - 805306368*t) - 106990588133376) + 3366979482157056) - 11940276008386560) + 98599598574010368) - 134749287094419456) + 525069286763397120) - 381840356143005696) + 854507030851878912) - 375144236521095168) + 523488715176148992) - 146136468389363712) + 130872178794037248) - 23446514782568448) + 13351672357060608) - 1491563891183616) + 512762975354880) - 32897775169536) + 6018041905152) - 182194152960) + 12844007424) - 102034176) + 786432) - 48))/((2*t - 1)^13*(2*t + 1)^13)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(37345103563456512 - 2705829396480*t) - 7931815598021935104) + 259891031802806009856) - 2582030963527391379456) + 10552223577652992147456) - 21605245600337892016128) + 25487337114355199311872) - 19323549733560685088256) + 10017326596460365155456) - 3814090500170550255336) + 1040049054451587860316) - 241189443171783772920) + 31568097863618595774) - 6984058958346166524) - 77489914257294336) - 140411521821478572) - 10643879109467646) - 1140079599750816) - 47980684298484) + 2116463123664) - 499835692638) + 45626809860) - 2524062312) + 78505812) - 1062882)/(5*t*(t + 1)^12*(2*t - 1)^2*(8*t - 1)^11))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(330932779254546432 - 42945377992704*t) - 51671580275562774528) + 1413886736152362221568) - 12573509985916938092544) + 48290967515223048585216) - 96104326594870042656768) + 112821164297850201096192) - 86255847140914470261504) + 45654224629268453469696) - 17750335228995316584732) + 5057927551514960109390) - 1176510143485083517236) + 177351030865731683310) - 33390676555289827302) + 735435747425906289) - 648648859104506814) - 46689691679358576) - 6234952973771448) - 362782421551281) - 4041326122464) + 3190271119542) - 912960275478) + 123090317175) - 9974656494) + 497057100) - 14147184) + 177147)/(5*t^3*(t + 1)^12*(2*t - 1)^2*(8*t - 1)^11))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(554153860399104*t - 5868449799207911424) + 1031587899490858696704) - 33467095865886014177280) + 264507108941149274898432) - 639235084169413184716800) - 1620708491269858066956288) - 274151906261533817044992) - 10942778861323049584558080) - 51005524297760366395392000) - 130473587451803039302680576) - 296361856441106569195683840) - 622596316885249831282409472) - 1127931826426372326451838976) - 1755152133625369810251546624) - 2398339372902262211576070144) - 2908369967451518339432054784) - 3131894897029402815164055552) - 2997428674031036727948214272) - 2557877261851539426877636608) - 1952316861858327985331503104) - 1334720944138246622433607680) - 817579709929423879419691008) - 448771025321699968186785792) - 220779131589010345167931392) - 97325615597215249186412544) - 38399366923858443215158272) - 13532537259309418153857792) - 4250308573226955573884160) - 1187026993503213800898240) - 293856050951369722522944) - 64159422330278573198640) - 12276755172065102739768) - 2046928717281602496564) - 295753073668447377096) - 36652394460773218086) - 3822864060669750756) - 328916053247578488) - 23046506469017748) - 1231683713892522) - 34698331736640) - 1241786329236) - 993070323216) - 255001632858) - 35536690980) - 3006487296) - 146530260) - 3188646)/(5*t*(t + 1)^12*(2*t - 1)^11*(2*t + 1)^13*(4*t + 1)^7*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(422212465065984*t + 7072058789855232) + 123022157008601088) - 369712218602842619904) + 45851015509721430884352) - 1059629035731163426062336) + 5018307786771490167324672) - 2332885070443847482343424) - 50968659949695864271798272) - 93623633824265104011558912) - 308109704864403876728537088) - 1337819960798657680345399296) - 3990471111858588391594524672) - 9470152605286588804447076352) - 19830448438266404083888816128) - 36807250493513212886016589824) - 59907401821714609133536149504) - 85870829472556176351864815616) - 109378857303113917247234506752) - 124475577383147529927467728896) - 126867479610745033696423968768) - 116040060518806240687912255488) - 95465369729930150270994481152) - 70779958624421866836521779200) - 47350197182165727003373240320) - 28597505800246372995502940160) - 15596712738703089680679972864) - 7681387838766947014158446592) - 3415015905211495844420994048) - 1369326122219759640153048576) - 494500095484560825016831488) - 160541462933400301677204480) - 46756254745083980977964544) - 12182834797446767966653344) - 2829701105520283544536272) - 583220460832929307501776) - 106119382485434094214956) - 16950432728672816960214) - 2359537370478799503948) - 283150443610309339854) - 28863311316033432726) - 2458879626860518149) - 172158304958171586) - 9885610049217696) - 582228429263892) - 63420617067459) - 6270253516608) + 673347964266) + 394979845410) + 76967107533) + 8907765726) + 647611476) + 27610356) + 531441)/(5*t^3*(t + 1)^12*(2*t - 1)^11*(2*t + 1)^15*(4*t + 1)^7*(4*t^2 + 2*t + 1)^2))*k
def certValue13 (t f h g k : K) : K :=
  ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3221225472*t - 26388279066624) + 1283907190259712) - 53950836551712768) + 241266303694798848) - 2440463914383704064) + 4023725834819862528) - 18774209147908915200) + 16306489275942174720) - 43631528395816304640) + 22997632461359284224) - 38799570822085214208) + 13226259904063340544) - 14657684024932171776) + 3306564976015835136) - 2424973176380325888) + 359338007208738816) - 170435657796157440) + 15924305933537280) - 4583547155251200) + 245588735035392) - 37238524084224) + 920357908992) - 51451527168) + 306107328) - 1572864) + 48))/((2*t - 1)^14*(2*t + 1)^14)) +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(21646635171840*t - 597968737341014016) + 194701873008787587072) - 9070926470050499002368) + 124590419379141243568128) - 693989812896804064198656) + 1907056247353683781091328) - 2970127647248518130761728) + 2920048803641594029142016) - 1949809310496559076875776) + 940470963521937884131392) - 333996100119005125748904) + 93929259549343206977172) - 18734797896040190915676) + 3776648795742779389926) - 272624427837572219982) + 93493993061661987168) + 5855572566006665400) + 1665780311127810618) + 128236695497628462) + 8695804101759396) + 181354885304580) + 22536021710682) - 2372835962322) + 188480014632) - 9207242784) + 257985414) - 3188646)/(5*t*(t + 1)^13*(2*t - 1)^2*(8*t - 1)^12))*f +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(365209659113472*t - 5597799587487154176) + 1332647723938112077824) - 51468241661691527430144) + 627141797764937451307008) - 3248317747272907952750592) + 8584538619961772706889728) - 13173633819596776707293184) + 12960800848292598138636288) - 8761363847325695875122432) + 4300608664665773470890720) - 1571605012548792470154204) + 450388666463559539591610) - 95655235819918855061718) + 18592235001183906956358) - 1837181072639858927508) + 428952255414234448383) + 15172157513639427579) + 7847930491975194444) + 638446620281946390) + 56370893893032141) + 1524769804720125) + 2187724888422) + 26417711957904) - 5110048096767) + 568671120333) - 40105418616) + 1786148586) - 46186215) + 531441)/(5*t^3*(t + 1)^13*(2*t - 1)^2*(8*t - 1)^12))*h +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(187898374412593790976 - 10133099161583616*t) - 50760673475068044509184) + 2340903925674053216501760) - 27025199307428906416472064) + 103723685900491886677721088) + 92834213840022213255757824) - 186166383845316201271001088) + 1730337094908859869743284224) + 7816725169804932150114385920) + 20905786692260826386534498304) + 56236517171097813799730675712) + 138861437739035383021342556160) + 289083860872321927513185976320) + 519268499492839799577441730560) + 826252036215588622940724264960) + 1170547017836735622277433917440) + 1476071056524641569386748968960) + 1661932692293803512305308139520) + 1678142544154443669564673228800) + 1524289431099951801344671875072) + 1247470744955394188281844072448) + 920946627783817917153203847168) + 614014677516815480834774138880) + 370035983151698688029418651648) + 201641043141623286984021663744) + 99334958718524612126619451392) + 44215903327203048229171255296) + 17769323976228865692022182912) + 6440190974933537113820974080) + 2101538986492239468386237952) + 615999666288186651410620416) + 161744282571207647717170560) + 37928420559633636227651040) + 7913720652662841358878720) + 1461677573605222244204280) + 237429583075868022019980) + 33689580259427946098100) + 4147840499862053679210) + 438506073400016159190) + 39043680375115887264) + 2864841839092611936) + 174308577453067446) + 9296376136645050) + 409931270141436) - 4955948493372) - 6464059474986) - 1288767788118) - 151681971816) - 11224936440) - 487567926) - 9565938)/(5*t*(t + 1)^13*(2*t - 1)^12*(2*t + 1)^14*(4*t + 1)^8*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(6755399441055744*t + 121597189939003392) - 149885425098424320) + 12612133794336120766464) - 2415687250537204735279104) + 81378357531242361255886848) - 626577375802445332777795584) + 1088924931200992969507209216) + 5838987904710513905847238656) + 5164596448857569476088954880) + 36616915234156852634084966400) + 205886872884035695691899600896) + 662843007255118951334157484032) + 1768894059287007091887748153344) + 4281721648397407441632903561216) + 9144027348633764226968768741376) + 17062015484498694214060798377984) + 28133077591429773232193308459008) + 41398771689687576820458171924480) + 54596284085382240792506322124800) + 64690823490890012927986218565632) + 69072014683187958330822519422976) + 66650777041450037163573722480640) + 58253506804150467503564532744192) + 46188207291757625983073909342208) + 33261521102422151495070520049664) + 21774972756453746206370275688448) + 12967468031941852497079008411648) + 7026769359745159958770877718528) + 3464348280729029314884728340480) + 1553384423503118693383449446400) + 633043350417770510838904931328) + 234237302800903729058299823616) + 78586562346506431451790623232) + 23862719387596529721661726848) + 6543331198606876221666817728) + 1615996797498776186969066592) + 358323454168872006297709824) + 71055145340973556449571560) + 12539684081964784238458020) + 1958345798284641993004134) + 268935844077021568558662) + 32224328891928399319470) + 3332313638566701702264) + 293133741269992505181) + 21641801619452415393) + 1328394968328166776) + 63850269689105406) + 1187957064666351) - 211690568587905) - 12011984016810) + 7441010166396) + 2304997467987) + 363398639079) + 36441983676) + 2358390666) + 90827259) + 1594323)/(5*t^3*(t + 1)^13*(2*t - 1)^12*(2*t + 1)^16*(4*t + 1)^8*(4*t^2 + 2*t + 1)^2))*k

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep0 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue0 t f h g k)=certValue1 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc37 : D (37:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37
  have hc44 : D (44:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44
  have hc46 : D (46:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc50 : D (50:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50
  have hc54 : D (54:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54
  have hc60 : D (60:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60
  have hc66 : D (66:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66
  have hc96 : D (96:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 96
  have hc100 : D (100:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 100
  have hc108 : D (108:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 108
  have hc154 : D (154:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 154
  have hc160 : D (160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160
  have hc200 : D (200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 200
  have hc228 : D (228:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 228
  have hc240 : D (240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 240
  have hc330 : D (330:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 330
  have hc348 : D (348:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 348
  have hc368 : D (368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 368
  have hc374 : D (374:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 374
  have hc396 : D (396:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 396
  have hc406 : D (406:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 406
  have hc640 : D (640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 640
  have hc704 : D (704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 704
  have hc720 : D (720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 720
  have hc762 : D (762:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 762
  have hc984 : D (984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 984
  have hc1088 : D (1088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1088
  have hc1090 : D (1090:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1090
  have hc1152 : D (1152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1152
  have hc1440 : D (1440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1440
  have hc1600 : D (1600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1600
  have hc1920 : D (1920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1920
  have hc1944 : D (1944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1944
  have hc3014 : D (3014:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3014
  have hc3038 : D (3038:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3038
  have hc3072 : D (3072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3072
  have hc3462 : D (3462:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3462
  have hc5796 : D (5796:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5796
  have hc6384 : D (6384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6384
  have hc23104 : D (23104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23104
  have hc25056 : D (25056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25056
  have hc29568 : D (29568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29568
  have hc34816 : D (34816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34816
  dsimp [certValue0,certValue1]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc37, hc44, hc46, hc48, hc50, hc54, hc60, hc66, hc96, hc100, hc108, hc154, hc160, hc200, hc228, hc240, hc330, hc348, hc368, hc374, hc396, hc406, hc640, hc704, hc720, hc762, hc984, hc1088, hc1090, hc1152, hc1440, hc1600, hc1920, hc1944, hc3014, hc3038, hc3072, hc3462, hc5796, hc6384, hc23104, hc25056, hc29568, hc34816]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep1 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue1 t f h g k)=certValue2 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc45 : D (45:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc54 : D (54:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54
  have hc56 : D (56:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 56
  have hc65 : D (65:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65
  have hc90 : D (90:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 90
  have hc128 : D (128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 128
  have hc154 : D (154:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 154
  have hc192 : D (192:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 192
  have hc200 : D (200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 200
  have hc300 : D (300:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 300
  have hc320 : D (320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 320
  have hc358 : D (358:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 358
  have hc384 : D (384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 384
  have hc396 : D (396:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 396
  have hc400 : D (400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 400
  have hc560 : D (560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 560
  have hc606 : D (606:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 606
  have hc666 : D (666:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 666
  have hc756 : D (756:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 756
  have hc960 : D (960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 960
  have hc1040 : D (1040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1040
  have hc1088 : D (1088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1088
  have hc1280 : D (1280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1280
  have hc1362 : D (1362:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1362
  have hc1482 : D (1482:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1482
  have hc1540 : D (1540:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1540
  have hc1620 : D (1620:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1620
  have hc2080 : D (2080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2080
  have hc2112 : D (2112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2112
  have hc3042 : D (3042:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3042
  have hc4080 : D (4080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4080
  have hc4176 : D (4176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4176
  have hc4196 : D (4196:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4196
  have hc5120 : D (5120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5120
  have hc6144 : D (6144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6144
  have hc6872 : D (6872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6872
  have hc7680 : D (7680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7680
  have hc9216 : D (9216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9216
  have hc9280 : D (9280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9280
  have hc10240 : D (10240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10240
  have hc11520 : D (11520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11520
  have hc12006 : D (12006:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12006
  have hc14976 : D (14976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14976
  have hc54720 : D (54720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54720
  have hc55296 : D (55296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55296
  have hc62460 : D (62460:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62460
  have hc73344 : D (73344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 73344
  have hc186696 : D (186696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 186696
  have hc372672 : D (372672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 372672
  have hc374304 : D (374304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 374304
  dsimp [certValue1,certValue2]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc32, hc45, hc48, hc54, hc56, hc65, hc90, hc128, hc154, hc192, hc200, hc300, hc320, hc358, hc384, hc396, hc400, hc560, hc606, hc666, hc756, hc960, hc1040, hc1088, hc1280, hc1362, hc1482, hc1540, hc1620, hc2080, hc2112, hc3042, hc4080, hc4176, hc4196, hc5120, hc6144, hc6872, hc7680, hc9216, hc9280, hc10240, hc11520, hc12006, hc14976, hc54720, hc55296, hc62460, hc73344, hc186696, hc372672, hc374304]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep2 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue2 t f h g k)=certValue3 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc35 : D (35:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35
  have hc44 : D (44:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44
  have hc47 : D (47:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc50 : D (50:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50
  have hc54 : D (54:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54
  have hc64 : D (64:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64
  have hc65 : D (65:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65
  have hc70 : D (70:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70
  have hc72 : D (72:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 72
  have hc102 : D (102:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 102
  have hc106 : D (106:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 106
  have hc140 : D (140:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 140
  have hc160 : D (160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160
  have hc183 : D (183:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 183
  have hc225 : D (225:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 225
  have hc242 : D (242:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 242
  have hc243 : D (243:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 243
  have hc270 : D (270:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 270
  have hc288 : D (288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 288
  have hc445 : D (445:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 445
  have hc448 : D (448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 448
  have hc450 : D (450:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 450
  have hc452 : D (452:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 452
  have hc512 : D (512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 512
  have hc560 : D (560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 560
  have hc620 : D (620:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 620
  have hc666 : D (666:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 666
  have hc720 : D (720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 720
  have hc768 : D (768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 768
  have hc930 : D (930:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 930
  have hc1088 : D (1088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1088
  have hc1152 : D (1152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1152
  have hc1280 : D (1280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1280
  have hc1374 : D (1374:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1374
  have hc1660 : D (1660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1660
  have hc1716 : D (1716:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1716
  have hc2304 : D (2304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2304
  have hc2424 : D (2424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2424
  have hc2520 : D (2520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2520
  have hc2944 : D (2944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2944
  have hc3024 : D (3024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3024
  have hc3072 : D (3072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3072
  have hc3760 : D (3760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3760
  have hc4000 : D (4000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4000
  have hc4160 : D (4160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4160
  have hc4392 : D (4392:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4392
  have hc4560 : D (4560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4560
  have hc5120 : D (5120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5120
  have hc7872 : D (7872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7872
  have hc8000 : D (8000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8000
  have hc8640 : D (8640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8640
  have hc11436 : D (11436:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11436
  have hc13572 : D (13572:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13572
  have hc14400 : D (14400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14400
  have hc14796 : D (14796:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14796
  have hc15962 : D (15962:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15962
  have hc18828 : D (18828:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18828
  have hc21756 : D (21756:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21756
  have hc24576 : D (24576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24576
  have hc25600 : D (25600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25600
  have hc27520 : D (27520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27520
  have hc28928 : D (28928:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28928
  have hc32256 : D (32256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32256
  have hc44352 : D (44352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44352
  have hc47836 : D (47836:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47836
  have hc53072 : D (53072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 53072
  have hc55662 : D (55662:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55662
  have hc56320 : D (56320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 56320
  have hc57232 : D (57232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57232
  have hc57280 : D (57280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57280
  have hc71680 : D (71680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 71680
  have hc78630 : D (78630:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78630
  have hc95104 : D (95104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 95104
  have hc97848 : D (97848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 97848
  have hc122256 : D (122256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122256
  have hc122880 : D (122880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122880
  have hc131328 : D (131328:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 131328
  have hc203904 : D (203904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 203904
  have hc548292 : D (548292:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 548292
  have hc1427712 : D (1427712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1427712
  have hc1445376 : D (1445376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1445376
  have hc2073456 : D (2073456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2073456
  have hc3741552 : D (3741552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3741552
  have hc4206336 : D (4206336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4206336
  have hc5162688 : D (5162688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5162688
  have hc5542656 : D (5542656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5542656
  dsimp [certValue2,certValue3]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc35, hc44, hc47, hc48, hc50, hc54, hc64, hc65, hc70, hc72, hc102, hc106, hc140, hc160, hc183, hc225, hc242, hc243, hc270, hc288, hc445, hc448, hc450, hc452, hc512, hc560, hc620, hc666, hc720, hc768, hc930, hc1088, hc1152, hc1280, hc1374, hc1660, hc1716, hc2304, hc2424, hc2520, hc2944, hc3024, hc3072, hc3760, hc4000, hc4160, hc4392, hc4560, hc5120, hc7872, hc8000, hc8640, hc11436, hc13572, hc14400, hc14796, hc15962, hc18828, hc21756, hc24576, hc25600, hc27520, hc28928, hc32256, hc44352, hc47836, hc53072, hc55662, hc56320, hc57232, hc57280, hc71680, hc78630, hc95104, hc97848, hc122256, hc122880, hc131328, hc203904, hc548292, hc1427712, hc1445376, hc2073456, hc3741552, hc4206336, hc5162688, hc5542656]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep3 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue3 t f h g k)=certValue4 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc47 : D (47:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc54 : D (54:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54
  have hc55 : D (55:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55
  have hc64 : D (64:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64
  have hc69 : D (69:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69
  have hc75 : D (75:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 75
  have hc80 : D (80:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 80
  have hc85 : D (85:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 85
  have hc92 : D (92:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 92
  have hc96 : D (96:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 96
  have hc105 : D (105:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 105
  have hc162 : D (162:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 162
  have hc249 : D (249:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 249
  have hc255 : D (255:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 255
  have hc256 : D (256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 256
  have hc300 : D (300:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 300
  have hc306 : D (306:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 306
  have hc357 : D (357:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 357
  have hc368 : D (368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 368
  have hc375 : D (375:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 375
  have hc495 : D (495:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 495
  have hc512 : D (512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 512
  have hc565 : D (565:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 565
  have hc640 : D (640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 640
  have hc660 : D (660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 660
  have hc786 : D (786:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 786
  have hc821 : D (821:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 821
  have hc1098 : D (1098:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1098
  have hc1170 : D (1170:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1170
  have hc1280 : D (1280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1280
  have hc1353 : D (1353:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1353
  have hc1536 : D (1536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1536
  have hc1640 : D (1640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1640
  have hc1805 : D (1805:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1805
  have hc1863 : D (1863:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1863
  have hc2048 : D (2048:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2048
  have hc2240 : D (2240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2240
  have hc2682 : D (2682:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2682
  have hc2880 : D (2880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2880
  have hc3072 : D (3072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3072
  have hc3240 : D (3240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3240
  have hc3360 : D (3360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3360
  have hc3447 : D (3447:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3447
  have hc4416 : D (4416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4416
  have hc5120 : D (5120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5120
  have hc9600 : D (9600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9600
  have hc10068 : D (10068:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10068
  have hc11264 : D (11264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11264
  have hc11760 : D (11760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11760
  have hc14010 : D (14010:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14010
  have hc14166 : D (14166:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14166
  have hc17664 : D (17664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17664
  have hc18810 : D (18810:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18810
  have hc20160 : D (20160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20160
  have hc20480 : D (20480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20480
  have hc22240 : D (22240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22240
  have hc24576 : D (24576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24576
  have hc25374 : D (25374:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25374
  have hc25600 : D (25600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25600
  have hc28068 : D (28068:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28068
  have hc34880 : D (34880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34880
  have hc53760 : D (53760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 53760
  have hc60160 : D (60160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60160
  have hc63120 : D (63120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 63120
  have hc66114 : D (66114:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66114
  have hc82560 : D (82560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 82560
  have hc83988 : D (83988:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 83988
  have hc84348 : D (84348:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 84348
  have hc88584 : D (88584:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 88584
  have hc98304 : D (98304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 98304
  have hc99840 : D (99840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 99840
  have hc122880 : D (122880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122880
  have hc138528 : D (138528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 138528
  have hc147456 : D (147456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 147456
  have hc177410 : D (177410:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 177410
  have hc211200 : D (211200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 211200
  have hc254592 : D (254592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 254592
  have hc264492 : D (264492:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 264492
  have hc294784 : D (294784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 294784
  have hc322560 : D (322560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 322560
  have hc372600 : D (372600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 372600
  have hc390024 : D (390024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 390024
  have hc402246 : D (402246:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 402246
  have hc404636 : D (404636:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 404636
  have hc433764 : D (433764:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 433764
  have hc433920 : D (433920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 433920
  have hc470718 : D (470718:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 470718
  have hc481280 : D (481280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 481280
  have hc589824 : D (589824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 589824
  have hc773376 : D (773376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 773376
  have hc846336 : D (846336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 846336
  have hc847872 : D (847872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 847872
  have hc1221672 : D (1221672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1221672
  have hc1315008 : D (1315008:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1315008
  have hc1677888 : D (1677888:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1677888
  have hc1760316 : D (1760316:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1760316
  have hc1803810 : D (1803810:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1803810
  have hc1939968 : D (1939968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1939968
  have hc2297024 : D (2297024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2297024
  have hc2602230 : D (2602230:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2602230
  have hc4515840 : D (4515840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4515840
  have hc4732128 : D (4732128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4732128
  have hc5330880 : D (5330880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5330880
  have hc8645220 : D (8645220:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8645220
  have hc21891960 : D (21891960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21891960
  have hc35249664 : D (35249664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35249664
  have hc38261760 : D (38261760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38261760
  have hc55633728 : D (55633728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55633728
  have hc57134592 : D (57134592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57134592
  have hc89933568 : D (89933568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89933568
  have hc118802496 : D (118802496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 118802496
  have hc151410816 : D (151410816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 151410816
  dsimp [certValue3,certValue4]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc32, hc47, hc48, hc54, hc55, hc64, hc69, hc75, hc80, hc85, hc92, hc96, hc105, hc162, hc249, hc255, hc256, hc300, hc306, hc357, hc368, hc375, hc495, hc512, hc565, hc640, hc660, hc786, hc821, hc1098, hc1170, hc1280, hc1353, hc1536, hc1640, hc1805, hc1863, hc2048, hc2240, hc2682, hc2880, hc3072, hc3240, hc3360, hc3447, hc4416, hc5120, hc9600, hc10068, hc11264, hc11760, hc14010, hc14166, hc17664, hc18810, hc20160, hc20480, hc22240, hc24576, hc25374, hc25600, hc28068, hc34880, hc53760, hc60160, hc63120, hc66114, hc82560, hc83988, hc84348, hc88584, hc98304, hc99840, hc122880, hc138528, hc147456, hc177410, hc211200, hc254592, hc264492, hc294784, hc322560, hc372600, hc390024, hc402246, hc404636, hc433764, hc433920, hc470718, hc481280, hc589824, hc773376, hc846336, hc847872, hc1221672, hc1315008, hc1677888, hc1760316, hc1803810, hc1939968, hc2297024, hc2602230, hc4515840, hc4732128, hc5330880, hc8645220, hc21891960, hc35249664, hc38261760, hc55633728, hc57134592, hc89933568, hc118802496, hc151410816]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep4 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue4 t f h g k)=certValue5 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc60 : D (60:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60
  have hc64 : D (64:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64
  have hc80 : D (80:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 80
  have hc81 : D (81:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81
  have hc120 : D (120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 120
  have hc160 : D (160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160
  have hc162 : D (162:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 162
  have hc256 : D (256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 256
  have hc290 : D (290:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 290
  have hc292 : D (292:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 292
  have hc304 : D (304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 304
  have hc486 : D (486:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 486
  have hc550 : D (550:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 550
  have hc552 : D (552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 552
  have hc580 : D (580:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 580
  have hc595 : D (595:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 595
  have hc640 : D (640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 640
  have hc712 : D (712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 712
  have hc810 : D (810:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 810
  have hc930 : D (930:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 930
  have hc1024 : D (1024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1024
  have hc1200 : D (1200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1200
  have hc1280 : D (1280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1280
  have hc1296 : D (1296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1296
  have hc1860 : D (1860:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1860
  have hc1980 : D (1980:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1980
  have hc2232 : D (2232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2232
  have hc2340 : D (2340:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2340
  have hc2816 : D (2816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2816
  have hc2885 : D (2885:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2885
  have hc3072 : D (3072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3072
  have hc3118 : D (3118:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3118
  have hc3680 : D (3680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3680
  have hc4096 : D (4096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4096
  have hc4284 : D (4284:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4284
  have hc4864 : D (4864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4864
  have hc5235 : D (5235:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5235
  have hc5640 : D (5640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5640
  have hc6440 : D (6440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6440
  have hc6500 : D (6500:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6500
  have hc8136 : D (8136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8136
  have hc8720 : D (8720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8720
  have hc10240 : D (10240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10240
  have hc10500 : D (10500:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10500
  have hc11264 : D (11264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11264
  have hc12000 : D (12000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12000
  have hc12288 : D (12288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12288
  have hc14058 : D (14058:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14058
  have hc14592 : D (14592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14592
  have hc15420 : D (15420:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15420
  have hc17460 : D (17460:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17460
  have hc17763 : D (17763:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17763
  have hc19754 : D (19754:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19754
  have hc20480 : D (20480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20480
  have hc25434 : D (25434:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25434
  have hc26880 : D (26880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26880
  have hc28476 : D (28476:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28476
  have hc32768 : D (32768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32768
  have hc37120 : D (37120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37120
  have hc42480 : D (42480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42480
  have hc43560 : D (43560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 43560
  have hc51858 : D (51858:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51858
  have hc54080 : D (54080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54080
  have hc54459 : D (54459:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54459
  have hc72960 : D (72960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 72960
  have hc81920 : D (81920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81920
  have hc90705 : D (90705:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 90705
  have hc93922 : D (93922:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 93922
  have hc96160 : D (96160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 96160
  have hc105660 : D (105660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 105660
  have hc122880 : D (122880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122880
  have hc123200 : D (123200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 123200
  have hc130560 : D (130560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 130560
  have hc135168 : D (135168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 135168
  have hc161280 : D (161280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 161280
  have hc176640 : D (176640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 176640
  have hc196608 : D (196608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196608
  have hc221184 : D (221184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 221184
  have hc233472 : D (233472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 233472
  have hc258240 : D (258240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 258240
  have hc272418 : D (272418:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 272418
  have hc300800 : D (300800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 300800
  have hc312320 : D (312320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 312320
  have hc393216 : D (393216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 393216
  have hc424960 : D (424960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 424960
  have hc516096 : D (516096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 516096
  have hc518814 : D (518814:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 518814
  have hc540672 : D (540672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 540672
  have hc565038 : D (565038:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 565038
  have hc573440 : D (573440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 573440
  have hc592038 : D (592038:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 592038
  have hc793280 : D (793280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 793280
  have hc810720 : D (810720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 810720
  have hc977920 : D (977920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 977920
  have hc1173060 : D (1173060:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1173060
  have hc1269504 : D (1269504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1269504
  have hc1569792 : D (1569792:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1569792
  have hc1761280 : D (1761280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1761280
  have hc1776640 : D (1776640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1776640
  have hc2752512 : D (2752512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2752512
  have hc2953216 : D (2953216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2953216
  have hc3072000 : D (3072000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3072000
  have hc3215360 : D (3215360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3215360
  have hc3248640 : D (3248640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3248640
  have hc3450168 : D (3450168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3450168
  have hc3747348 : D (3747348:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3747348
  have hc4646244 : D (4646244:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4646244
  have hc6521298 : D (6521298:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6521298
  have hc7212672 : D (7212672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7212672
  have hc10782108 : D (10782108:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10782108
  have hc15272244 : D (15272244:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15272244
  have hc17374536 : D (17374536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17374536
  have hc18266112 : D (18266112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18266112
  have hc20859048 : D (20859048:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20859048
  have hc21067776 : D (21067776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21067776
  have hc27425572 : D (27425572:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27425572
  have hc33640614 : D (33640614:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33640614
  have hc34274304 : D (34274304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34274304
  have hc35612160 : D (35612160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35612160
  have hc36102144 : D (36102144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36102144
  have hc36421632 : D (36421632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36421632
  have hc38760448 : D (38760448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38760448
  have hc50673582 : D (50673582:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50673582
  have hc51378192 : D (51378192:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51378192
  have hc60486336 : D (60486336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60486336
  have hc69721344 : D (69721344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69721344
  have hc81559984 : D (81559984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81559984
  have hc87399900 : D (87399900:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 87399900
  have hc114983424 : D (114983424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 114983424
  have hc135118848 : D (135118848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 135118848
  have hc149370624 : D (149370624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 149370624
  have hc152955248 : D (152955248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 152955248
  have hc160532292 : D (160532292:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160532292
  have hc198604288 : D (198604288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 198604288
  have hc202703456 : D (202703456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 202703456
  have hc268848384 : D (268848384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 268848384
  have hc328512512 : D (328512512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 328512512
  have hc456265728 : D (456265728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 456265728
  have hc573786816 : D (573786816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 573786816
  have hc1437585552 : D (1437585552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1437585552
  have hc2373505536 : D (2373505536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2373505536
  have hc2443573344 : D (2443573344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2443573344
  have hc3238986624 : D (3238986624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3238986624
  have hc4211718144 : D (4211718144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4211718144
  have hc4537963008 : D (4537963008:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4537963008
  dsimp [certValue4,certValue5]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc48, hc60, hc64, hc80, hc81, hc120, hc160, hc162, hc256, hc290, hc292, hc304, hc486, hc550, hc552, hc580, hc595, hc640, hc712, hc810, hc930, hc1024, hc1200, hc1280, hc1296, hc1860, hc1980, hc2232, hc2340, hc2816, hc2885, hc3072, hc3118, hc3680, hc4096, hc4284, hc4864, hc5235, hc5640, hc6440, hc6500, hc8136, hc8720, hc10240, hc10500, hc11264, hc12000, hc12288, hc14058, hc14592, hc15420, hc17460, hc17763, hc19754, hc20480, hc25434, hc26880, hc28476, hc32768, hc37120, hc42480, hc43560, hc51858, hc54080, hc54459, hc72960, hc81920, hc90705, hc93922, hc96160, hc105660, hc122880, hc123200, hc130560, hc135168, hc161280, hc176640, hc196608, hc221184, hc233472, hc258240, hc272418, hc300800, hc312320, hc393216, hc424960, hc516096, hc518814, hc540672, hc565038, hc573440, hc592038, hc793280, hc810720, hc977920, hc1173060, hc1269504, hc1569792, hc1761280, hc1776640, hc2752512, hc2953216, hc3072000, hc3215360, hc3248640, hc3450168, hc3747348, hc4646244, hc6521298, hc7212672, hc10782108, hc15272244, hc17374536, hc18266112, hc20859048, hc21067776, hc27425572, hc33640614, hc34274304, hc35612160, hc36102144, hc36421632, hc38760448, hc50673582, hc51378192, hc60486336, hc69721344, hc81559984, hc87399900, hc114983424, hc135118848, hc149370624, hc152955248, hc160532292, hc198604288, hc202703456, hc268848384, hc328512512, hc456265728, hc573786816, hc1437585552, hc2373505536, hc2443573344, hc3238986624, hc4211718144, hc4537963008]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep5 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue5 t f h g k)=certValue6 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc65 : D (65:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65
  have hc81 : D (81:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81
  have hc85 : D (85:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 85
  have hc128 : D (128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 128
  have hc155 : D (155:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 155
  have hc240 : D (240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 240
  have hc243 : D (243:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 243
  have hc330 : D (330:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 330
  have hc345 : D (345:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 345
  have hc486 : D (486:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 486
  have hc610 : D (610:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 610
  have hc948 : D (948:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 948
  have hc1024 : D (1024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1024
  have hc1280 : D (1280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1280
  have hc1415 : D (1415:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1415
  have hc1458 : D (1458:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1458
  have hc1730 : D (1730:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1730
  have hc2190 : D (2190:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2190
  have hc2319 : D (2319:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2319
  have hc2345 : D (2345:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2345
  have hc3840 : D (3840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3840
  have hc3939 : D (3939:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3939
  have hc4000 : D (4000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4000
  have hc4096 : D (4096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4096
  have hc6144 : D (6144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6144
  have hc7410 : D (7410:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7410
  have hc9936 : D (9936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9936
  have hc10515 : D (10515:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10515
  have hc10998 : D (10998:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10998
  have hc13312 : D (13312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13312
  have hc13735 : D (13735:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13735
  have hc14160 : D (14160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14160
  have hc14886 : D (14886:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14886
  have hc17628 : D (17628:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17628
  have hc20454 : D (20454:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20454
  have hc21246 : D (21246:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21246
  have hc21800 : D (21800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21800
  have hc26912 : D (26912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26912
  have hc32768 : D (32768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32768
  have hc38160 : D (38160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38160
  have hc45504 : D (45504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45504
  have hc49152 : D (49152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49152
  have hc50000 : D (50000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50000
  have hc60672 : D (60672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60672
  have hc60912 : D (60912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60912
  have hc62025 : D (62025:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62025
  have hc62568 : D (62568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62568
  have hc69520 : D (69520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69520
  have hc81920 : D (81920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81920
  have hc82560 : D (82560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 82560
  have hc107648 : D (107648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 107648
  have hc118720 : D (118720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 118720
  have hc121200 : D (121200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 121200
  have hc122544 : D (122544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122544
  have hc125260 : D (125260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 125260
  have hc135168 : D (135168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 135168
  have hc212992 : D (212992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 212992
  have hc218220 : D (218220:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 218220
  have hc262240 : D (262240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 262240
  have hc273920 : D (273920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 273920
  have hc286720 : D (286720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 286720
  have hc327680 : D (327680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 327680
  have hc338907 : D (338907:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 338907
  have hc469881 : D (469881:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 469881
  have hc527360 : D (527360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 527360
  have hc569280 : D (569280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 569280
  have hc573440 : D (573440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 573440
  have hc614400 : D (614400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 614400
  have hc638976 : D (638976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 638976
  have hc763040 : D (763040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 763040
  have hc954560 : D (954560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 954560
  have hc1037259 : D (1037259:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1037259
  have hc1052838 : D (1052838:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1052838
  have hc1064991 : D (1064991:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1064991
  have hc1099520 : D (1099520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1099520
  have hc1290240 : D (1290240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1290240
  have hc1291776 : D (1291776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1291776
  have hc1352960 : D (1352960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1352960
  have hc1572864 : D (1572864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1572864
  have hc1650402 : D (1650402:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1650402
  have hc1652480 : D (1652480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1652480
  have hc1720320 : D (1720320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1720320
  have hc2359296 : D (2359296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2359296
  have hc2467840 : D (2467840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2467840
  have hc2621440 : D (2621440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2621440
  have hc2773944 : D (2773944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2773944
  have hc2805760 : D (2805760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2805760
  have hc2912256 : D (2912256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2912256
  have hc3155200 : D (3155200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3155200
  have hc3435066 : D (3435066:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3435066
  have hc5167104 : D (5167104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5167104
  have hc6488064 : D (6488064:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6488064
  have hc7161372 : D (7161372:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7161372
  have hc8788480 : D (8788480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8788480
  have hc9195520 : D (9195520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9195520
  have hc9256960 : D (9256960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9256960
  have hc10223616 : D (10223616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10223616
  have hc11446272 : D (11446272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11446272
  have hc12582912 : D (12582912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12582912
  have hc12737268 : D (12737268:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12737268
  have hc15134720 : D (15134720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15134720
  have hc18677760 : D (18677760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18677760
  have hc22814720 : D (22814720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22814720
  have hc23560470 : D (23560470:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23560470
  have hc32692518 : D (32692518:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32692518
  have hc66818844 : D (66818844:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66818844
  have hc87982080 : D (87982080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 87982080
  have hc103816638 : D (103816638:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 103816638
  have hc112402188 : D (112402188:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 112402188
  have hc125277696 : D (125277696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 125277696
  have hc154607616 : D (154607616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 154607616
  have hc171343590 : D (171343590:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 171343590
  have hc394020630 : D (394020630:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 394020630
  have hc437631444 : D (437631444:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 437631444
  have hc450958968 : D (450958968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 450958968
  have hc676481280 : D (676481280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 676481280
  have hc753352704 : D (753352704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 753352704
  have hc763712064 : D (763712064:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 763712064
  have hc879171624 : D (879171624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 879171624
  have hc913984806 : D (913984806:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 913984806
  have hc995749632 : D (995749632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 995749632
  have hc1056983040 : D (1056983040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1056983040
  have hc1330200576 : D (1330200576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1330200576
  have hc1687182336 : D (1687182336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1687182336
  have hc1932075738 : D (1932075738:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1932075738
  have hc2032328160 : D (2032328160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2032328160
  have hc2562181632 : D (2562181632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2562181632
  have hc3039833088 : D (3039833088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3039833088
  have hc3345185760 : D (3345185760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3345185760
  have hc3873881436 : D (3873881436:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3873881436
  have hc4057151616 : D (4057151616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4057151616
  have hc4268153700 : D (4268153700:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4268153700
  have hc4874429952 : D (4874429952:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4874429952
  have hc5038424064 : D (5038424064:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5038424064
  have hc8001380352 : D (8001380352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8001380352
  have hc14207779752 : D (14207779752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14207779752
  have hc35188714752 : D (35188714752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35188714752
  have hc61649319936 : D (61649319936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 61649319936
  have hc72981786336 : D (72981786336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 72981786336
  have hc104637324288 : D (104637324288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 104637324288
  have hc117104736768 : D (117104736768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 117104736768
  have hc127276659648 : D (127276659648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 127276659648
  have hc150180711936 : D (150180711936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 150180711936
  have hc165496798848 : D (165496798848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 165496798848
  dsimp [certValue5,certValue6]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc48, hc65, hc81, hc85, hc128, hc155, hc240, hc243, hc330, hc345, hc486, hc610, hc948, hc1024, hc1280, hc1415, hc1458, hc1730, hc2190, hc2319, hc2345, hc3840, hc3939, hc4000, hc4096, hc6144, hc7410, hc9936, hc10515, hc10998, hc13312, hc13735, hc14160, hc14886, hc17628, hc20454, hc21246, hc21800, hc26912, hc32768, hc38160, hc45504, hc49152, hc50000, hc60672, hc60912, hc62025, hc62568, hc69520, hc81920, hc82560, hc107648, hc118720, hc121200, hc122544, hc125260, hc135168, hc212992, hc218220, hc262240, hc273920, hc286720, hc327680, hc338907, hc469881, hc527360, hc569280, hc573440, hc614400, hc638976, hc763040, hc954560, hc1037259, hc1052838, hc1064991, hc1099520, hc1290240, hc1291776, hc1352960, hc1572864, hc1650402, hc1652480, hc1720320, hc2359296, hc2467840, hc2621440, hc2773944, hc2805760, hc2912256, hc3155200, hc3435066, hc5167104, hc6488064, hc7161372, hc8788480, hc9195520, hc9256960, hc10223616, hc11446272, hc12582912, hc12737268, hc15134720, hc18677760, hc22814720, hc23560470, hc32692518, hc66818844, hc87982080, hc103816638, hc112402188, hc125277696, hc154607616, hc171343590, hc394020630, hc437631444, hc450958968, hc676481280, hc753352704, hc763712064, hc879171624, hc913984806, hc995749632, hc1056983040, hc1330200576, hc1687182336, hc1932075738, hc2032328160, hc2562181632, hc3039833088, hc3345185760, hc3873881436, hc4057151616, hc4268153700, hc4874429952, hc5038424064, hc8001380352, hc14207779752, hc35188714752, hc61649319936, hc72981786336, hc104637324288, hc117104736768, hc127276659648, hc150180711936, hc165496798848]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep6 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue6 t f h g k)=certValue7 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc90 : D (90:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 90
  have hc110 : D (110:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 110
  have hc190 : D (190:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 190
  have hc243 : D (243:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 243
  have hc255 : D (255:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 255
  have hc256 : D (256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 256
  have hc336 : D (336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 336
  have hc655 : D (655:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 655
  have hc729 : D (729:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 729
  have hc1035 : D (1035:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1035
  have hc1458 : D (1458:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1458
  have hc2160 : D (2160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2160
  have hc2240 : D (2240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2240
  have hc2775 : D (2775:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2775
  have hc2888 : D (2888:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2888
  have hc4096 : D (4096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4096
  have hc4374 : D (4374:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4374
  have hc5140 : D (5140:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5140
  have hc8850 : D (8850:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8850
  have hc8960 : D (8960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8960
  have hc11515 : D (11515:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11515
  have hc12288 : D (12288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12288
  have hc15570 : D (15570:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15570
  have hc15654 : D (15654:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15654
  have hc16384 : D (16384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16384
  have hc18280 : D (18280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18280
  have hc21504 : D (21504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21504
  have hc25230 : D (25230:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25230
  have hc28672 : D (28672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28672
  have hc38375 : D (38375:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38375
  have hc44352 : D (44352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44352
  have hc58368 : D (58368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 58368
  have hc67680 : D (67680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67680
  have hc86460 : D (86460:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 86460
  have hc91855 : D (91855:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 91855
  have hc115251 : D (115251:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 115251
  have hc118890 : D (118890:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 118890
  have hc127113 : D (127113:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 127113
  have hc138624 : D (138624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 138624
  have hc168688 : D (168688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 168688
  have hc191755 : D (191755:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 191755
  have hc196608 : D (196608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196608
  have hc262144 : D (262144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 262144
  have hc284904 : D (284904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 284904
  have hc339120 : D (339120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 339120
  have hc356598 : D (356598:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 356598
  have hc371082 : D (371082:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 371082
  have hc374140 : D (374140:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 374140
  have hc442890 : D (442890:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 442890
  have hc451095 : D (451095:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 451095
  have hc523134 : D (523134:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 523134
  have hc554800 : D (554800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 554800
  have hc615300 : D (615300:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 615300
  have hc655360 : D (655360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 655360
  have hc739328 : D (739328:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 739328
  have hc819927 : D (819927:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 819927
  have hc840744 : D (840744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 840744
  have hc970240 : D (970240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 970240
  have hc985917 : D (985917:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 985917
  have hc1046991 : D (1046991:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1046991
  have hc1236992 : D (1236992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1236992
  have hc1310720 : D (1310720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1310720
  have hc1472480 : D (1472480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1472480
  have hc1507072 : D (1507072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1507072
  have hc1558260 : D (1558260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1558260
  have hc1698720 : D (1698720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1698720
  have hc2380800 : D (2380800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2380800
  have hc2463680 : D (2463680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2463680
  have hc2597600 : D (2597600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2597600
  have hc2623200 : D (2623200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2623200
  have hc2699008 : D (2699008:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2699008
  have hc2801664 : D (2801664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2801664
  have hc2867200 : D (2867200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2867200
  have hc3708666 : D (3708666:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3708666
  have hc3735552 : D (3735552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3735552
  have hc4116480 : D (4116480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4116480
  have hc4333176 : D (4333176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4333176
  have hc4602880 : D (4602880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4602880
  have hc4846086 : D (4846086:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4846086
  have hc4947968 : D (4947968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4947968
  have hc5242880 : D (5242880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5242880
  have hc8097024 : D (8097024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8097024
  have hc9085200 : D (9085200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9085200
  have hc10221120 : D (10221120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10221120
  have hc10321920 : D (10321920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10321920
  have hc10360338 : D (10360338:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10360338
  have hc10564854 : D (10564854:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10564854
  have hc10813440 : D (10813440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10813440
  have hc11383360 : D (11383360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11383360
  have hc12582912 : D (12582912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12582912
  have hc14434560 : D (14434560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14434560
  have hc14443200 : D (14443200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14443200
  have hc21053440 : D (21053440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21053440
  have hc25165824 : D (25165824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25165824
  have hc26692635 : D (26692635:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26692635
  have hc33030144 : D (33030144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33030144
  have hc35487744 : D (35487744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35487744
  have hc38993920 : D (38993920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38993920
  have hc41707520 : D (41707520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41707520
  have hc42362574 : D (42362574:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42362574
  have hc48496640 : D (48496640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48496640
  have hc50012160 : D (50012160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50012160
  have hc58782720 : D (58782720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 58782720
  have hc59375616 : D (59375616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59375616
  have hc69822720 : D (69822720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69822720
  have hc72339456 : D (72339456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 72339456
  have hc78888960 : D (78888960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78888960
  have hc92651520 : D (92651520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 92651520
  have hc98668800 : D (98668800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 98668800
  have hc101892096 : D (101892096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 101892096
  have hc113487480 : D (113487480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 113487480
  have hc117010602 : D (117010602:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 117010602
  have hc117632250 : D (117632250:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 117632250
  have hc129552384 : D (129552384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 129552384
  have hc179306496 : D (179306496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 179306496
  have hc200540160 : D (200540160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 200540160
  have hc208486400 : D (208486400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 208486400
  have hc232783872 : D (232783872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 232783872
  have hc237502464 : D (237502464:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 237502464
  have hc244024320 : D (244024320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 244024320
  have hc269332480 : D (269332480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 269332480
  have hc423014400 : D (423014400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 423014400
  have hc482344960 : D (482344960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 482344960
  have hc605684214 : D (605684214:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 605684214
  have hc649543680 : D (649543680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 649543680
  have hc673869084 : D (673869084:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 673869084
  have hc725155840 : D (725155840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 725155840
  have hc1226082168 : D (1226082168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1226082168
  have hc1448078940 : D (1448078940:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1448078940
  have hc2100215808 : D (2100215808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2100215808
  have hc3298295808 : D (3298295808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3298295808
  have hc4691626056 : D (4691626056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4691626056
  have hc5199888384 : D (5199888384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5199888384
  have hc6779941092 : D (6779941092:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6779941092
  have hc8042953716 : D (8042953716:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8042953716
  have hc12350828544 : D (12350828544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12350828544
  have hc15539869548 : D (15539869548:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15539869548
  have hc21299329620 : D (21299329620:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21299329620
  have hc24132040704 : D (24132040704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24132040704
  have hc24476687352 : D (24476687352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24476687352
  have hc44141384808 : D (44141384808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44141384808
  have hc47509438464 : D (47509438464:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47509438464
  have hc53787508992 : D (53787508992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 53787508992
  have hc54948417630 : D (54948417630:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 54948417630
  have hc70977613824 : D (70977613824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70977613824
  have hc75123565638 : D (75123565638:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 75123565638
  have hc77002883568 : D (77002883568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 77002883568
  have hc111832564224 : D (111832564224:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 111832564224
  have hc117600878592 : D (117600878592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 117600878592
  have hc190254022656 : D (190254022656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 190254022656
  have hc192888242076 : D (192888242076:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 192888242076
  have hc207184822272 : D (207184822272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 207184822272
  have hc219831693696 : D (219831693696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 219831693696
  have hc235226380608 : D (235226380608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 235226380608
  have hc257200840620 : D (257200840620:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 257200840620
  have hc431874459648 : D (431874459648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 431874459648
  have hc469655832960 : D (469655832960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 469655832960
  have hc470618996736 : D (470618996736:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 470618996736
  have hc704000361600 : D (704000361600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 704000361600
  have hc871262171136 : D (871262171136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 871262171136
  have hc884375224320 : D (884375224320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 884375224320
  have hc932214508896 : D (932214508896:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 932214508896
  have hc1009490899968 : D (1009490899968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1009490899968
  have hc1070965960704 : D (1070965960704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1070965960704
  have hc2841849412656 : D (2841849412656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2841849412656
  have hc5925057183744 : D (5925057183744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5925057183744
  have hc7295717673984 : D (7295717673984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7295717673984
  have hc8870418186240 : D (8870418186240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8870418186240
  have hc13679089225728 : D (13679089225728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13679089225728
  have hc15086729603904 : D (15086729603904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15086729603904
  have hc24826905569280 : D (24826905569280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24826905569280
  have hc27291375894528 : D (27291375894528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27291375894528
  have hc34036111937280 : D (34036111937280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34036111937280
  have hc39486720211968 : D (39486720211968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39486720211968
  have hc40572551605248 : D (40572551605248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40572551605248
  dsimp [certValue6,certValue7]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc48, hc90, hc110, hc190, hc243, hc255, hc256, hc336, hc655, hc729, hc1035, hc1458, hc2160, hc2240, hc2775, hc2888, hc4096, hc4374, hc5140, hc8850, hc8960, hc11515, hc12288, hc15570, hc15654, hc16384, hc18280, hc21504, hc25230, hc28672, hc38375, hc44352, hc58368, hc67680, hc86460, hc91855, hc115251, hc118890, hc127113, hc138624, hc168688, hc191755, hc196608, hc262144, hc284904, hc339120, hc356598, hc371082, hc374140, hc442890, hc451095, hc523134, hc554800, hc615300, hc655360, hc739328, hc819927, hc840744, hc970240, hc985917, hc1046991, hc1236992, hc1310720, hc1472480, hc1507072, hc1558260, hc1698720, hc2380800, hc2463680, hc2597600, hc2623200, hc2699008, hc2801664, hc2867200, hc3708666, hc3735552, hc4116480, hc4333176, hc4602880, hc4846086, hc4947968, hc5242880, hc8097024, hc9085200, hc10221120, hc10321920, hc10360338, hc10564854, hc10813440, hc11383360, hc12582912, hc14434560, hc14443200, hc21053440, hc25165824, hc26692635, hc33030144, hc35487744, hc38993920, hc41707520, hc42362574, hc48496640, hc50012160, hc58782720, hc59375616, hc69822720, hc72339456, hc78888960, hc92651520, hc98668800, hc101892096, hc113487480, hc117010602, hc117632250, hc129552384, hc179306496, hc200540160, hc208486400, hc232783872, hc237502464, hc244024320, hc269332480, hc423014400, hc482344960, hc605684214, hc649543680, hc673869084, hc725155840, hc1226082168, hc1448078940, hc2100215808, hc3298295808, hc4691626056, hc5199888384, hc6779941092, hc8042953716, hc12350828544, hc15539869548, hc21299329620, hc24132040704, hc24476687352, hc44141384808, hc47509438464, hc53787508992, hc54948417630, hc70977613824, hc75123565638, hc77002883568, hc111832564224, hc117600878592, hc190254022656, hc192888242076, hc207184822272, hc219831693696, hc235226380608, hc257200840620, hc431874459648, hc469655832960, hc470618996736, hc704000361600, hc871262171136, hc884375224320, hc932214508896, hc1009490899968, hc1070965960704, hc2841849412656, hc5925057183744, hc7295717673984, hc8870418186240, hc13679089225728, hc15086729603904, hc24826905569280, hc27291375894528, hc34036111937280, hc39486720211968, hc40572551605248]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep7 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue7 t f h g k)=certValue8 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc33 : D (33:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc115 : D (115:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 115
  have hc135 : D (135:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 135
  have hc225 : D (225:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 225
  have hc448 : D (448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 448
  have hc512 : D (512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 512
  have hc729 : D (729:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 729
  have hc1105 : D (1105:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1105
  have hc1585 : D (1585:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1585
  have hc2187 : D (2187:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2187
  have hc3495 : D (3495:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3495
  have hc3584 : D (3584:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3584
  have hc4065 : D (4065:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4065
  have hc4374 : D (4374:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4374
  have hc5335 : D (5335:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5335
  have hc8716 : D (8716:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8716
  have hc9175 : D (9175:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9175
  have hc10215 : D (10215:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10215
  have hc13122 : D (13122:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13122
  have hc16384 : D (16384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16384
  have hc17920 : D (17920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17920
  have hc19545 : D (19545:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19545
  have hc24576 : D (24576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24576
  have hc32037 : D (32037:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32037
  have hc34935 : D (34935:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34935
  have hc36185 : D (36185:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36185
  have hc38495 : D (38495:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38495
  have hc57344 : D (57344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57344
  have hc58281 : D (58281:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 58281
  have hc65536 : D (65536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65536
  have hc69520 : D (69520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69520
  have hc114688 : D (114688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 114688
  have hc131072 : D (131072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 131072
  have hc144135 : D (144135:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 144135
  have hc165978 : D (165978:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 165978
  have hc245760 : D (245760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 245760
  have hc270954 : D (270954:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 270954
  have hc271685 : D (271685:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 271685
  have hc388965 : D (388965:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 388965
  have hc418368 : D (418368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 418368
  have hc442360 : D (442360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 442360
  have hc542889 : D (542889:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 542889
  have hc585395 : D (585395:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 585395
  have hc626583 : D (626583:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 626583
  have hc786432 : D (786432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 786432
  have hc970512 : D (970512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 970512
  have hc1590325 : D (1590325:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1590325
  have hc1591245 : D (1591245:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1591245
  have hc1826115 : D (1826115:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1826115
  have hc2097152 : D (2097152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2097152
  have hc2133774 : D (2133774:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2133774
  have hc2235939 : D (2235939:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2235939
  have hc2313954 : D (2313954:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2313954
  have hc2985960 : D (2985960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2985960
  have hc3091647 : D (3091647:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3091647
  have hc3387820 : D (3387820:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3387820
  have hc4074111 : D (4074111:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4074111
  have hc5011820 : D (5011820:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5011820
  have hc5242880 : D (5242880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5242880
  have hc5583960 : D (5583960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5583960
  have hc6226038 : D (6226038:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6226038
  have hc7418085 : D (7418085:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7418085
  have hc8925184 : D (8925184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8925184
  have hc9474120 : D (9474120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9474120
  have hc9756672 : D (9756672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9756672
  have hc10375680 : D (10375680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10375680
  have hc11796480 : D (11796480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11796480
  have hc12260000 : D (12260000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12260000
  have hc12840246 : D (12840246:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12840246
  have hc15230682 : D (15230682:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15230682
  have hc15619734 : D (15619734:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15619734
  have hc16622272 : D (16622272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16622272
  have hc18105600 : D (18105600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18105600
  have hc20971520 : D (20971520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20971520
  have hc27525120 : D (27525120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27525120
  have hc31619520 : D (31619520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31619520
  have hc33710080 : D (33710080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33710080
  have hc36365280 : D (36365280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36365280
  have hc45475840 : D (45475840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45475840
  have hc46584576 : D (46584576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46584576
  have hc52346880 : D (52346880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 52346880
  have hc52497765 : D (52497765:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 52497765
  have hc59137600 : D (59137600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59137600
  have hc62112768 : D (62112768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62112768
  have hc62914560 : D (62914560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62914560
  have hc66489088 : D (66489088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66489088
  have hc68260653 : D (68260653:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 68260653
  have hc71306320 : D (71306320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 71306320
  have hc79167488 : D (79167488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 79167488
  have hc82575360 : D (82575360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 82575360
  have hc83886080 : D (83886080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 83886080
  have hc100663296 : D (100663296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 100663296
  have hc128885440 : D (128885440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 128885440
  have hc143784207 : D (143784207:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 143784207
  have hc156106752 : D (156106752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 156106752
  have hc163449378 : D (163449378:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 163449378
  have hc196090038 : D (196090038:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196090038
  have hc199229440 : D (199229440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 199229440
  have hc215928234 : D (215928234:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 215928234
  have hc229522185 : D (229522185:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 229522185
  have hc229949440 : D (229949440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 229949440
  have hc232120287 : D (232120287:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 232120287
  have hc331808000 : D (331808000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 331808000
  have hc365637120 : D (365637120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 365637120
  have hc365713920 : D (365713920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 365713920
  have hc402653184 : D (402653184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 402653184
  have hc428408832 : D (428408832:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 428408832
  have hc453862400 : D (453862400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 453862400
  have hc468320256 : D (468320256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 468320256
  have hc603979776 : D (603979776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 603979776
  have hc738145280 : D (738145280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 738145280
  have hc797568000 : D (797568000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 797568000
  have hc797869056 : D (797869056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 797869056
  have hc840171520 : D (840171520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 840171520
  have hc852541440 : D (852541440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 852541440
  have hc880803840 : D (880803840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 880803840
  have hc897712128 : D (897712128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 897712128
  have hc979115454 : D (979115454:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 979115454
  have hc1615629513 : D (1615629513:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1615629513
  have hc1883473920 : D (1883473920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1883473920
  have hc1903738880 : D (1903738880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1903738880
  have hc2035548160 : D (2035548160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2035548160
  have hc2185687040 : D (2185687040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2185687040
  have hc2427864750 : D (2427864750:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2427864750
  have hc2447441920 : D (2447441920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2447441920
  have hc2981412864 : D (2981412864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2981412864
  have hc3004825600 : D (3004825600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3004825600
  have hc3019898880 : D (3019898880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3019898880
  have hc3191476224 : D (3191476224:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3191476224
  have hc3780403200 : D (3780403200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3780403200
  have hc3800039424 : D (3800039424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3800039424
  have hc3915489280 : D (3915489280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3915489280
  have hc4178575360 : D (4178575360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4178575360
  have hc4227858432 : D (4227858432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4227858432
  have hc4247715840 : D (4247715840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4247715840
  have hc4733675520 : D (4733675520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4733675520
  have hc7493124096 : D (7493124096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7493124096
  have hc7610214282 : D (7610214282:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7610214282
  have hc7699879134 : D (7699879134:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7699879134
  have hc11702108160 : D (11702108160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11702108160
  have hc13714391040 : D (13714391040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13714391040
  have hc14056652800 : D (14056652800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14056652800
  have hc16127754240 : D (16127754240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16127754240
  have hc21001666560 : D (21001666560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21001666560
  have hc22900899840 : D (22900899840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22900899840
  have hc23844618240 : D (23844618240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23844618240
  have hc34503819264 : D (34503819264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34503819264
  have hc39155113314 : D (39155113314:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39155113314
  have hc64069422948 : D (64069422948:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64069422948
  have hc67754386656 : D (67754386656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67754386656
  have hc141828254748 : D (141828254748:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 141828254748
  have hc169435201536 : D (169435201536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 169435201536
  have hc183066176412 : D (183066176412:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 183066176412
  have hc219822931968 : D (219822931968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 219822931968
  have hc374199775884 : D (374199775884:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 374199775884
  have hc515260020102 : D (515260020102:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 515260020102
  have hc697289564160 : D (697289564160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 697289564160
  have hc783479140206 : D (783479140206:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 783479140206
  have hc859906149732 : D (859906149732:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 859906149732
  have hc1727963762040 : D (1727963762040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1727963762040
  have hc2220382835496 : D (2220382835496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2220382835496
  have hc2735102462976 : D (2735102462976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2735102462976
  have hc2767463645184 : D (2767463645184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2767463645184
  have hc3240257486406 : D (3240257486406:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3240257486406
  have hc3256268783616 : D (3256268783616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3256268783616
  have hc3430897717248 : D (3430897717248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3430897717248
  have hc3685559396544 : D (3685559396544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3685559396544
  have hc3922020522450 : D (3922020522450:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3922020522450
  have hc6715834584768 : D (6715834584768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6715834584768
  have hc7161237209088 : D (7161237209088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7161237209088
  have hc9208983453696 : D (9208983453696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9208983453696
  have hc10073736870876 : D (10073736870876:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10073736870876
  have hc11374794768384 : D (11374794768384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11374794768384
  have hc12197163926016 : D (12197163926016:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12197163926016
  have hc16047053880864 : D (16047053880864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16047053880864
  have hc16501767050004 : D (16501767050004:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16501767050004
  have hc20695877669088 : D (20695877669088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20695877669088
  have hc49829381446464 : D (49829381446464:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49829381446464
  have hc64418991095808 : D (64418991095808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64418991095808
  have hc67821592117248 : D (67821592117248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67821592117248
  have hc69629688201624 : D (69629688201624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69629688201624
  have hc99861232371840 : D (99861232371840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 99861232371840
  have hc113354410819584 : D (113354410819584:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 113354410819584
  have hc162507870904320 : D (162507870904320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 162507870904320
  have hc174889785835008 : D (174889785835008:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 174889785835008
  have hc207650791784448 : D (207650791784448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 207650791784448
  have hc244442980537920 : D (244442980537920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 244442980537920
  have hc246570566215680 : D (246570566215680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 246570566215680
  have hc254455510491648 : D (254455510491648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 254455510491648
  have hc282687158928384 : D (282687158928384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 282687158928384
  have hc502836571275264 : D (502836571275264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 502836571275264
  have hc565870938685440 : D (565870938685440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 565870938685440
  have hc707659008418176 : D (707659008418176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 707659008418176
  have hc1459218879479808 : D (1459218879479808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1459218879479808
  have hc1699323941177856 : D (1699323941177856:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1699323941177856
  have hc3458283117362688 : D (3458283117362688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3458283117362688
  have hc4232939100045312 : D (4232939100045312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4232939100045312
  have hc6037816699883520 : D (6037816699883520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6037816699883520
  have hc7420160616136704 : D (7420160616136704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7420160616136704
  have hc8909798945166336 : D (8909798945166336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8909798945166336
  have hc9681800401108992 : D (9681800401108992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9681800401108992
  have hc10851483803510784 : D (10851483803510784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10851483803510784
  have hc10982964289769472 : D (10982964289769472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10982964289769472
  dsimp [certValue7,certValue8]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc48, hc115, hc135, hc225, hc448, hc512, hc729, hc1105, hc1585, hc2187, hc3495, hc3584, hc4065, hc4374, hc5335, hc8716, hc9175, hc10215, hc13122, hc16384, hc17920, hc19545, hc24576, hc32037, hc34935, hc36185, hc38495, hc57344, hc58281, hc65536, hc69520, hc114688, hc131072, hc144135, hc165978, hc245760, hc270954, hc271685, hc388965, hc418368, hc442360, hc542889, hc585395, hc626583, hc786432, hc970512, hc1590325, hc1591245, hc1826115, hc2097152, hc2133774, hc2235939, hc2313954, hc2985960, hc3091647, hc3387820, hc4074111, hc5011820, hc5242880, hc5583960, hc6226038, hc7418085, hc8925184, hc9474120, hc9756672, hc10375680, hc11796480, hc12260000, hc12840246, hc15230682, hc15619734, hc16622272, hc18105600, hc20971520, hc27525120, hc31619520, hc33710080, hc36365280, hc45475840, hc46584576, hc52346880, hc52497765, hc59137600, hc62112768, hc62914560, hc66489088, hc68260653, hc71306320, hc79167488, hc82575360, hc83886080, hc100663296, hc128885440, hc143784207, hc156106752, hc163449378, hc196090038, hc199229440, hc215928234, hc229522185, hc229949440, hc232120287, hc331808000, hc365637120, hc365713920, hc402653184, hc428408832, hc453862400, hc468320256, hc603979776, hc738145280, hc797568000, hc797869056, hc840171520, hc852541440, hc880803840, hc897712128, hc979115454, hc1615629513, hc1883473920, hc1903738880, hc2035548160, hc2185687040, hc2427864750, hc2447441920, hc2981412864, hc3004825600, hc3019898880, hc3191476224, hc3780403200, hc3800039424, hc3915489280, hc4178575360, hc4227858432, hc4247715840, hc4733675520, hc7493124096, hc7610214282, hc7699879134, hc11702108160, hc13714391040, hc14056652800, hc16127754240, hc21001666560, hc22900899840, hc23844618240, hc34503819264, hc39155113314, hc64069422948, hc67754386656, hc141828254748, hc169435201536, hc183066176412, hc219822931968, hc374199775884, hc515260020102, hc697289564160, hc783479140206, hc859906149732, hc1727963762040, hc2220382835496, hc2735102462976, hc2767463645184, hc3240257486406, hc3256268783616, hc3430897717248, hc3685559396544, hc3922020522450, hc6715834584768, hc7161237209088, hc9208983453696, hc10073736870876, hc11374794768384, hc12197163926016, hc16047053880864, hc16501767050004, hc20695877669088, hc49829381446464, hc64418991095808, hc67821592117248, hc69629688201624, hc99861232371840, hc113354410819584, hc162507870904320, hc174889785835008, hc207650791784448, hc244442980537920, hc246570566215680, hc254455510491648, hc282687158928384, hc502836571275264, hc565870938685440, hc707659008418176, hc1459218879479808, hc1699323941177856, hc3458283117362688, hc4232939100045312, hc6037816699883520, hc7420160616136704, hc8909798945166336, hc9681800401108992, hc10851483803510784, hc10982964289769472]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep8 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue8 t f h g k)=certValue9 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc33 : D (33:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33
  have hc34 : D (34:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34
  have hc35 : D (35:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35
  have hc36 : D (36:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36
  have hc37 : D (37:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc140 : D (140:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 140
  have hc160 : D (160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160
  have hc260 : D (260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 260
  have hc576 : D (576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 576
  have hc1024 : D (1024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1024
  have hc1680 : D (1680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1680
  have hc2187 : D (2187:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2187
  have hc2260 : D (2260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2260
  have hc5376 : D (5376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5376
  have hc5600 : D (5600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5600
  have hc6561 : D (6561:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6561
  have hc10760 : D (10760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10760
  have hc13122 : D (13122:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13122
  have hc16560 : D (16560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16560
  have hc18040 : D (18040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18040
  have hc26208 : D (26208:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26208
  have hc32256 : D (32256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32256
  have hc33470 : D (33470:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33470
  have hc39366 : D (39366:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39366
  have hc49152 : D (49152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49152
  have hc62840 : D (62840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62840
  have hc65536 : D (65536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65536
  have hc83230 : D (83230:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 83230
  have hc112188 : D (112188:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 112188
  have hc129024 : D (129024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 129024
  have hc160360 : D (160360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160360
  have hc208416 : D (208416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 208416
  have hc262144 : D (262144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 262144
  have hc344064 : D (344064:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 344064
  have hc364910 : D (364910:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 364910
  have hc520900 : D (520900:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 520900
  have hc588540 : D (588540:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 588540
  have hc589824 : D (589824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 589824
  have hc594396 : D (594396:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 594396
  have hc722960 : D (722960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 722960
  have hc1011712 : D (1011712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1011712
  have hc1014300 : D (1014300:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1014300
  have hc1257984 : D (1257984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1257984
  have hc1861515 : D (1861515:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1861515
  have hc2212680 : D (2212680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2212680
  have hc2323722 : D (2323722:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2323722
  have hc2451400 : D (2451400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2451400
  have hc2718940 : D (2718940:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2718940
  have hc2778606 : D (2778606:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2778606
  have hc3145728 : D (3145728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3145728
  have hc4633080 : D (4633080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4633080
  have hc5305792 : D (5305792:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5305792
  have hc10533420 : D (10533420:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10533420
  have hc10585836 : D (10585836:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10585836
  have hc11058005 : D (11058005:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11058005
  have hc12751480 : D (12751480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12751480
  have hc13066395 : D (13066395:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13066395
  have hc13845380 : D (13845380:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13845380
  have hc16777216 : D (16777216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16777216
  have hc18875586 : D (18875586:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18875586
  have hc23689722 : D (23689722:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23689722
  have hc38778880 : D (38778880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38778880
  have hc41943040 : D (41943040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41943040
  have hc48562176 : D (48562176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48562176
  have hc51405300 : D (51405300:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51405300
  have hc51796992 : D (51796992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51796992
  have hc51960492 : D (51960492:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51960492
  have hc56234660 : D (56234660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 56234660
  have hc61749600 : D (61749600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 61749600
  have hc70336512 : D (70336512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70336512
  have hc82436620 : D (82436620:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 82436620
  have hc83697740 : D (83697740:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 83697740
  have hc85320468 : D (85320468:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 85320468
  have hc89446938 : D (89446938:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89446938
  have hc103510488 : D (103510488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 103510488
  have hc104170120 : D (104170120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 104170120
  have hc107347968 : D (107347968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 107347968
  have hc159058432 : D (159058432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 159058432
  have hc159898866 : D (159898866:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 159898866
  have hc178242160 : D (178242160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 178242160
  have hc230333600 : D (230333600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 230333600
  have hc254678016 : D (254678016:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 254678016
  have hc256901120 : D (256901120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 256901120
  have hc270920052 : D (270920052:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 270920052
  have hc293694880 : D (293694880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 293694880
  have hc335544320 : D (335544320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 335544320
  have hc342069760 : D (342069760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 342069760
  have hc351933120 : D (351933120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 351933120
  have hc413405440 : D (413405440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 413405440
  have hc500285440 : D (500285440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 500285440
  have hc588608964 : D (588608964:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 588608964
  have hc606208000 : D (606208000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 606208000
  have hc608583680 : D (608583680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 608583680
  have hc660602880 : D (660602880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 660602880
  have hc759116800 : D (759116800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 759116800
  have hc805306368 : D (805306368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 805306368
  have hc884672640 : D (884672640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 884672640
  have hc1023606784 : D (1023606784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1023606784
  have hc1035993088 : D (1035993088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1035993088
  have hc1196803584 : D (1196803584:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1196803584
  have hc1225087040 : D (1225087040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1225087040
  have hc1288293120 : D (1288293120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1288293120
  have hc1342177280 : D (1342177280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1342177280
  have hc1358282752 : D (1358282752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1358282752
  have hc1577463807 : D (1577463807:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1577463807
  have hc1833563220 : D (1833563220:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1833563220
  have hc2544934912 : D (2544934912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2544934912
  have hc2554295748 : D (2554295748:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2554295748
  have hc3094200324 : D (3094200324:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3094200324
  have hc3376152576 : D (3376152576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3376152576
  have hc3607101440 : D (3607101440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3607101440
  have hc4094427136 : D (4094427136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4094427136
  have hc4491776000 : D (4491776000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4491776000
  have hc4501536768 : D (4501536768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4501536768
  have hc4634108480 : D (4634108480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4634108480
  have hc4735588176 : D (4735588176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4735588176
  have hc5152702464 : D (5152702464:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5152702464
  have hc5286864640 : D (5286864640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5286864640
  have hc5921095680 : D (5921095680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5921095680
  have hc6100645734 : D (6100645734:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6100645734
  have hc6442450944 : D (6442450944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6442450944
  have hc7116272640 : D (7116272640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7116272640
  have hc7535577600 : D (7535577600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7535577600
  have hc7634804736 : D (7634804736:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7634804736
  have hc7842299904 : D (7842299904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7842299904
  have hc8455716864 : D (8455716864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8455716864
  have hc11317886130 : D (11317886130:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11317886130
  have hc15770583040 : D (15770583040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15770583040
  have hc16022241280 : D (16022241280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16022241280
  have hc17427333120 : D (17427333120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17427333120
  have hc19241817147 : D (19241817147:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19241817147
  have hc26520227840 : D (26520227840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26520227840
  have hc33719746560 : D (33719746560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33719746560
  have hc35953827840 : D (35953827840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35953827840
  have hc41610117120 : D (41610117120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41610117120
  have hc42920509440 : D (42920509440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42920509440
  have hc47657697280 : D (47657697280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47657697280
  have hc49133125632 : D (49133125632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49133125632
  have hc49267343360 : D (49267343360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49267343360
  have hc49727668224 : D (49727668224:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49727668224
  have hc51376055220 : D (51376055220:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51376055220
  have hc57446572032 : D (57446572032:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57446572032
  have hc60951592960 : D (60951592960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60951592960
  have hc65197572096 : D (65197572096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65197572096
  have hc71926251520 : D (71926251520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 71926251520
  have hc75698798592 : D (75698798592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 75698798592
  have hc84473282560 : D (84473282560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 84473282560
  have hc87771054080 : D (87771054080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 87771054080
  have hc88287805440 : D (88287805440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 88287805440
  have hc89613926400 : D (89613926400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89613926400
  have hc94855495680 : D (94855495680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 94855495680
  have hc122156875776 : D (122156875776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122156875776
  have hc157767761920 : D (157767761920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 157767761920
  have hc196532502528 : D (196532502528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196532502528
  have hc216073764864 : D (216073764864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 216073764864
  have hc240459612160 : D (240459612160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 240459612160
  have hc264751827660 : D (264751827660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 264751827660
  have hc270385807360 : D (270385807360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 270385807360
  have hc317216902002 : D (317216902002:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 317216902002
  have hc334095319040 : D (334095319040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 334095319040
  have hc483223142400 : D (483223142400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 483223142400
  have hc560337518592 : D (560337518592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 560337518592
  have hc565580922880 : D (565580922880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 565580922880
  have hc611085560094 : D (611085560094:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 611085560094
  have hc633633505280 : D (633633505280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 633633505280
  have hc639878103040 : D (639878103040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 639878103040
  have hc779773542400 : D (779773542400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 779773542400
  have hc878905108854 : D (878905108854:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 878905108854
  have hc1148366880768 : D (1148366880768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1148366880768
  have hc1308801319698 : D (1308801319698:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1308801319698
  have hc3847286685696 : D (3847286685696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3847286685696
  have hc4144164746922 : D (4144164746922:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4144164746922
  have hc4479788589192 : D (4479788589192:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4479788589192
  have hc5513731375104 : D (5513731375104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5513731375104
  have hc5749947376890 : D (5749947376890:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5749947376890
  have hc11019643181496 : D (11019643181496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11019643181496
  have hc19019200167936 : D (19019200167936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19019200167936
  have hc26719568446932 : D (26719568446932:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26719568446932
  have hc35370081838428 : D (35370081838428:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35370081838428
  have hc41307528369852 : D (41307528369852:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41307528369852
  have hc51989393895108 : D (51989393895108:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51989393895108
  have hc99364358602752 : D (99364358602752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 99364358602752
  have hc122852336173056 : D (122852336173056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122852336173056
  have hc135508640469480 : D (135508640469480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 135508640469480
  have hc136742740414776 : D (136742740414776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 136742740414776
  have hc151873130594304 : D (151873130594304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 151873130594304
  have hc200585323814046 : D (200585323814046:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 200585323814046
  have hc204771269541888 : D (204771269541888:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 204771269541888
  have hc231208317839430 : D (231208317839430:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 231208317839430
  have hc248691726322560 : D (248691726322560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 248691726322560
  have hc254194351079424 : D (254194351079424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 254194351079424
  have hc263421161316864 : D (263421161316864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 263421161316864
  have hc566029420634112 : D (566029420634112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 566029420634112
  have hc573588065325744 : D (573588065325744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 573588065325744
  have hc609241499036700 : D (609241499036700:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 609241499036700
  have hc881045787377664 : D (881045787377664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 881045787377664
  have hc999313794662400 : D (999313794662400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 999313794662400
  have hc1101434620110720 : D (1101434620110720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1101434620110720
  have hc1156284095283456 : D (1156284095283456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1156284095283456
  have hc1251250761467244 : D (1251250761467244:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1251250761467244
  have hc1947873522794688 : D (1947873522794688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1947873522794688
  have hc4482732285493248 : D (4482732285493248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4482732285493248
  have hc5538682240243776 : D (5538682240243776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5538682240243776
  have hc5699423250469488 : D (5699423250469488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5699423250469488
  have hc9152853812969472 : D (9152853812969472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9152853812969472
  have hc13510626878564352 : D (13510626878564352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13510626878564352
  have hc15431360732725248 : D (15431360732725248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15431360732725248
  have hc17124871136870400 : D (17124871136870400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17124871136870400
  have hc21796691399054352 : D (21796691399054352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21796691399054352
  have hc22034768809623552 : D (22034768809623552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22034768809623552
  have hc27934177507087104 : D (27934177507087104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27934177507087104
  have hc33065613436649472 : D (33065613436649472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33065613436649472
  have hc34091800294588416 : D (34091800294588416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34091800294588416
  have hc48028527115158528 : D (48028527115158528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48028527115158528
  have hc55067253240545280 : D (55067253240545280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55067253240545280
  have hc69356935513967616 : D (69356935513967616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69356935513967616
  have hc70391457749389920 : D (70391457749389920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70391457749389920
  have hc82435355431354368 : D (82435355431354368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 82435355431354368
  have hc86918298510200832 : D (86918298510200832:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 86918298510200832
  have hc94280976505294848 : D (94280976505294848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 94280976505294848
  have hc160025122982068224 : D (160025122982068224:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160025122982068224
  have hc194456755492068480 : D (194456755492068480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 194456755492068480
  have hc462961716073915392 : D (462961716073915392:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 462961716073915392
  have hc597534030543323136 : D (597534030543323136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 597534030543323136
  have hc947789941565558784 : D (947789941565558784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 947789941565558784
  have hc1191052491781570560 : D (1191052491781570560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1191052491781570560
  have hc1662311324393462784 : D (1662311324393462784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1662311324393462784
  have hc1923510057486385152 : D (1923510057486385152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1923510057486385152
  have hc2507194275468244992 : D (2507194275468244992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2507194275468244992
  have hc2818925151901777920 : D (2818925151901777920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2818925151901777920
  have hc3278576725877465088 : D (3278576725877465088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3278576725877465088
  have hc3545120177663754240 : D (3545120177663754240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3545120177663754240
  have hc3706593587530506240 : D (3706593587530506240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3706593587530506240
  dsimp [certValue8,certValue9]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc48, hc140, hc160, hc260, hc576, hc1024, hc1680, hc2187, hc2260, hc5376, hc5600, hc6561, hc10760, hc13122, hc16560, hc18040, hc26208, hc32256, hc33470, hc39366, hc49152, hc62840, hc65536, hc83230, hc112188, hc129024, hc160360, hc208416, hc262144, hc344064, hc364910, hc520900, hc588540, hc589824, hc594396, hc722960, hc1011712, hc1014300, hc1257984, hc1861515, hc2212680, hc2323722, hc2451400, hc2718940, hc2778606, hc3145728, hc4633080, hc5305792, hc10533420, hc10585836, hc11058005, hc12751480, hc13066395, hc13845380, hc16777216, hc18875586, hc23689722, hc38778880, hc41943040, hc48562176, hc51405300, hc51796992, hc51960492, hc56234660, hc61749600, hc70336512, hc82436620, hc83697740, hc85320468, hc89446938, hc103510488, hc104170120, hc107347968, hc159058432, hc159898866, hc178242160, hc230333600, hc254678016, hc256901120, hc270920052, hc293694880, hc335544320, hc342069760, hc351933120, hc413405440, hc500285440, hc588608964, hc606208000, hc608583680, hc660602880, hc759116800, hc805306368, hc884672640, hc1023606784, hc1035993088, hc1196803584, hc1225087040, hc1288293120, hc1342177280, hc1358282752, hc1577463807, hc1833563220, hc2544934912, hc2554295748, hc3094200324, hc3376152576, hc3607101440, hc4094427136, hc4491776000, hc4501536768, hc4634108480, hc4735588176, hc5152702464, hc5286864640, hc5921095680, hc6100645734, hc6442450944, hc7116272640, hc7535577600, hc7634804736, hc7842299904, hc8455716864, hc11317886130, hc15770583040, hc16022241280, hc17427333120, hc19241817147, hc26520227840, hc33719746560, hc35953827840, hc41610117120, hc42920509440, hc47657697280, hc49133125632, hc49267343360, hc49727668224, hc51376055220, hc57446572032, hc60951592960, hc65197572096, hc71926251520, hc75698798592, hc84473282560, hc87771054080, hc88287805440, hc89613926400, hc94855495680, hc122156875776, hc157767761920, hc196532502528, hc216073764864, hc240459612160, hc264751827660, hc270385807360, hc317216902002, hc334095319040, hc483223142400, hc560337518592, hc565580922880, hc611085560094, hc633633505280, hc639878103040, hc779773542400, hc878905108854, hc1148366880768, hc1308801319698, hc3847286685696, hc4144164746922, hc4479788589192, hc5513731375104, hc5749947376890, hc11019643181496, hc19019200167936, hc26719568446932, hc35370081838428, hc41307528369852, hc51989393895108, hc99364358602752, hc122852336173056, hc135508640469480, hc136742740414776, hc151873130594304, hc200585323814046, hc204771269541888, hc231208317839430, hc248691726322560, hc254194351079424, hc263421161316864, hc566029420634112, hc573588065325744, hc609241499036700, hc881045787377664, hc999313794662400, hc1101434620110720, hc1156284095283456, hc1251250761467244, hc1947873522794688, hc4482732285493248, hc5538682240243776, hc5699423250469488, hc9152853812969472, hc13510626878564352, hc15431360732725248, hc17124871136870400, hc21796691399054352, hc22034768809623552, hc27934177507087104, hc33065613436649472, hc34091800294588416, hc48028527115158528, hc55067253240545280, hc69356935513967616, hc70391457749389920, hc82435355431354368, hc86918298510200832, hc94280976505294848, hc160025122982068224, hc194456755492068480, hc462961716073915392, hc597534030543323136, hc947789941565558784, hc1191052491781570560, hc1662311324393462784, hc1923510057486385152, hc2507194275468244992, hc2818925151901777920, hc3278576725877465088, hc3545120177663754240, hc3706593587530506240]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep9 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue9 t f h g k)=certValue10 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc33 : D (33:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33
  have hc34 : D (34:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34
  have hc35 : D (35:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35
  have hc36 : D (36:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36
  have hc37 : D (37:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37
  have hc38 : D (38:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38
  have hc39 : D (39:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39
  have hc40 : D (40:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40
  have hc41 : D (41:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc165 : D (165:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 165
  have hc185 : D (185:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 185
  have hc295 : D (295:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 295
  have hc720 : D (720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 720
  have hc2048 : D (2048:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2048
  have hc2380 : D (2380:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2380
  have hc3060 : D (3060:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3060
  have hc6561 : D (6561:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6561
  have hc7380 : D (7380:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7380
  have hc7680 : D (7680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7680
  have hc19060 : D (19060:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19060
  have hc19683 : D (19683:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19683
  have hc29240 : D (29240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29240
  have hc39366 : D (39366:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39366
  have hc53760 : D (53760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 53760
  have hc78692 : D (78692:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78692
  have hc84390 : D (84390:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 84390
  have hc98304 : D (98304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 98304
  have hc99960 : D (99960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 99960
  have hc114950 : D (114950:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 114950
  have hc116060 : D (116060:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 116060
  have hc118098 : D (118098:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 118098
  have hc170150 : D (170150:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 170150
  have hc258048 : D (258048:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 258048
  have hc262144 : D (262144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 262144
  have hc384027 : D (384027:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 384027
  have hc528750 : D (528750:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 528750
  have hc577500 : D (577500:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 577500
  have hc725199 : D (725199:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 725199
  have hc759990 : D (759990:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 759990
  have hc860160 : D (860160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 860160
  have hc913420 : D (913420:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 913420
  have hc1048576 : D (1048576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1048576
  have hc1966080 : D (1966080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1966080
  have hc2067966 : D (2067966:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2067966
  have hc2621440 : D (2621440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2621440
  have hc2774610 : D (2774610:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2774610
  have hc2949120 : D (2949120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2949120
  have hc3642606 : D (3642606:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3642606
  have hc3777216 : D (3777216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3777216
  have hc4112384 : D (4112384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4112384
  have hc5996940 : D (5996940:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5996940
  have hc9190820 : D (9190820:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9190820
  have hc9365088 : D (9365088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9365088
  have hc11518956 : D (11518956:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11518956
  have hc12582912 : D (12582912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12582912
  have hc13129235 : D (13129235:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13129235
  have hc16573565 : D (16573565:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16573565
  have hc28101440 : D (28101440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28101440
  have hc37567740 : D (37567740:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37567740
  have hc40770675 : D (40770675:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40770675
  have hc44255124 : D (44255124:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44255124
  have hc47258100 : D (47258100:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47258100
  have hc56450835 : D (56450835:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 56450835
  have hc59931135 : D (59931135:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59931135
  have hc98822406 : D (98822406:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 98822406
  have hc116617520 : D (116617520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 116617520
  have hc119400138 : D (119400138:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 119400138
  have hc134217728 : D (134217728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 134217728
  have hc161118288 : D (161118288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 161118288
  have hc179131800 : D (179131800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 179131800
  have hc192909120 : D (192909120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 192909120
  have hc197394432 : D (197394432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 197394432
  have hc261854495 : D (261854495:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 261854495
  have hc313925436 : D (313925436:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 313925436
  have hc335544320 : D (335544320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 335544320
  have hc404894560 : D (404894560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 404894560
  have hc415556080 : D (415556080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 415556080
  have hc433596696 : D (433596696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 433596696
  have hc476660988 : D (476660988:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 476660988
  have hc478674944 : D (478674944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 478674944
  have hc529347840 : D (529347840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 529347840
  have hc558220480 : D (558220480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 558220480
  have hc781011792 : D (781011792:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 781011792
  have hc845914500 : D (845914500:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 845914500
  have hc903877120 : D (903877120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 903877120
  have hc1198377540 : D (1198377540:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1198377540
  have hc1289289728 : D (1289289728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1289289728
  have hc1348869120 : D (1348869120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1348869120
  have hc1389310208 : D (1389310208:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1389310208
  have hc1475710740 : D (1475710740:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1475710740
  have hc1493523288 : D (1493523288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1493523288
  have hc1800792640 : D (1800792640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1800792640
  have hc2194197084 : D (2194197084:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2194197084
  have hc2262134000 : D (2262134000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2262134000
  have hc2348810240 : D (2348810240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2348810240
  have hc2883622860 : D (2883622860:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2883622860
  have hc2996546880 : D (2996546880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2996546880
  have hc3644375040 : D (3644375040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3644375040
  have hc3964108800 : D (3964108800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3964108800
  have hc4775285760 : D (4775285760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4775285760
  have hc5284823040 : D (5284823040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5284823040
  have hc5368709120 : D (5368709120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5368709120
  have hc6442450944 : D (6442450944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6442450944
  have hc6606028800 : D (6606028800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6606028800
  have hc6815003200 : D (6815003200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6815003200
  have hc8785442040 : D (8785442040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8785442040
  have hc8855224320 : D (8855224320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8855224320
  have hc9346353480 : D (9346353480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9346353480
  have hc10308925908 : D (10308925908:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10308925908
  have hc11565006848 : D (11565006848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11565006848
  have hc16844324864 : D (16844324864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16844324864
  have hc17769803264 : D (17769803264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17769803264
  have hc19267660800 : D (19267660800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19267660800
  have hc19478487040 : D (19478487040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19478487040
  have hc21474836480 : D (21474836480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21474836480
  have hc22976397312 : D (22976397312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22976397312
  have hc28775874560 : D (28775874560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28775874560
  have hc30396771840 : D (30396771840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30396771840
  have hc39804420800 : D (39804420800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39804420800
  have hc40189158816 : D (40189158816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40189158816
  have hc42230963088 : D (42230963088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42230963088
  have hc61885906944 : D (61885906944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 61885906944
  have hc64424509440 : D (64424509440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64424509440
  have hc66561072640 : D (66561072640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66561072640
  have hc66686889984 : D (66686889984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66686889984
  have hc68023222272 : D (68023222272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 68023222272
  have hc71079213056 : D (71079213056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 71079213056
  have hc80840320071 : D (80840320071:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 80840320071
  have hc81888542720 : D (81888542720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81888542720
  have hc88915853312 : D (88915853312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 88915853312
  have hc103079215104 : D (103079215104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 103079215104
  have hc116717645376 : D (116717645376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 116717645376
  have hc122540785664 : D (122540785664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122540785664
  have hc148724339904 : D (148724339904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 148724339904
  have hc154618822656 : D (154618822656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 154618822656
  have hc156144527360 : D (156144527360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 156144527360
  have hc185040109568 : D (185040109568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 185040109568
  have hc185915278080 : D (185915278080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 185915278080
  have hc188013711360 : D (188013711360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 188013711360
  have hc192123289600 : D (192123289600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 192123289600
  have hc279172874240 : D (279172874240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 279172874240
  have hc342648422400 : D (342648422400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 342648422400
  have hc350979358720 : D (350979358720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 350979358720
  have hc400632079392 : D (400632079392:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 400632079392
  have hc403383869440 : D (403383869440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 403383869440
  have hc407309864960 : D (407309864960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 407309864960
  have hc555120328704 : D (555120328704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 555120328704
  have hc567371824173 : D (567371824173:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 567371824173
  have hc665725992960 : D (665725992960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 665725992960
  have hc808527593472 : D (808527593472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 808527593472
  have hc852950556672 : D (852950556672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 852950556672
  have hc1013869772800 : D (1013869772800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1013869772800
  have hc1054043996160 : D (1054043996160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1054043996160
  have hc1077524766720 : D (1077524766720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1077524766720
  have hc1135146434560 : D (1135146434560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1135146434560
  have hc1340029796352 : D (1340029796352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1340029796352
  have hc1381241978880 : D (1381241978880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1381241978880
  have hc1491764346880 : D (1491764346880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1491764346880
  have hc1666984181760 : D (1666984181760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1666984181760
  have hc1716302643200 : D (1716302643200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1716302643200
  have hc2056121311392 : D (2056121311392:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2056121311392
  have hc2299107737600 : D (2299107737600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2299107737600
  have hc2371312680960 : D (2371312680960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2371312680960
  have hc2557713612800 : D (2557713612800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2557713612800
  have hc2820411464259 : D (2820411464259:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2820411464259
  have hc2833063608320 : D (2833063608320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2833063608320
  have hc3043887677440 : D (3043887677440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3043887677440
  have hc3108994735014 : D (3108994735014:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3108994735014
  have hc3182365245440 : D (3182365245440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3182365245440
  have hc3204584570880 : D (3204584570880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3204584570880
  have hc3386175160320 : D (3386175160320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3386175160320
  have hc3411802226688 : D (3411802226688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3411802226688
  have hc3930650050560 : D (3930650050560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3930650050560
  have hc4267960958976 : D (4267960958976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4267960958976
  have hc4349776327758 : D (4349776327758:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4349776327758
  have hc5315022028800 : D (5315022028800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5315022028800
  have hc5881957711872 : D (5881957711872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5881957711872
  have hc6008927682560 : D (6008927682560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6008927682560
  have hc8881925259264 : D (8881925259264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8881925259264
  have hc8968492482560 : D (8968492482560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8968492482560
  have hc9040199417856 : D (9040199417856:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9040199417856
  have hc9617386512609 : D (9617386512609:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9617386512609
  have hc9643831132160 : D (9643831132160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9643831132160
  have hc10403740385280 : D (10403740385280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10403740385280
  have hc11008202506240 : D (11008202506240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11008202506240
  have hc14376815820800 : D (14376815820800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14376815820800
  have hc19224790302720 : D (19224790302720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19224790302720
  have hc23349858140160 : D (23349858140160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23349858140160
  have hc23850453565440 : D (23850453565440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23850453565440
  have hc24297204613120 : D (24297204613120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24297204613120
  have hc31239185672100 : D (31239185672100:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31239185672100
  have hc34161940546800 : D (34161940546800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34161940546800
  have hc41703461692722 : D (41703461692722:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41703461692722
  have hc66567854358528 : D (66567854358528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66567854358528
  have hc114875553571038 : D (114875553571038:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 114875553571038
  have hc177507240247296 : D (177507240247296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 177507240247296
  have hc329586305207946 : D (329586305207946:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 329586305207946
  have hc332441751655188 : D (332441751655188:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 332441751655188
  have hc499149325467648 : D (499149325467648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 499149325467648
  have hc511403596143804 : D (511403596143804:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 511403596143804
  have hc554113810936050 : D (554113810936050:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 554113810936050
  have hc2194594989346188 : D (2194594989346188:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2194594989346188
  have hc2674985838103638 : D (2674985838103638:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2674985838103638
  have hc2688892012191798 : D (2688892012191798:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2688892012191798
  have hc2764883995262976 : D (2764883995262976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2764883995262976
  have hc2779559379276660 : D (2779559379276660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2779559379276660
  have hc5061913544982528 : D (5061913544982528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5061913544982528
  have hc8020817602412544 : D (8020817602412544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8020817602412544
  have hc8385047491231656 : D (8385047491231656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8385047491231656
  have hc9028730999537664 : D (9028730999537664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9028730999537664
  have hc11812789135363320 : D (11812789135363320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11812789135363320
  have hc12996738346287690 : D (12996738346287690:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12996738346287690
  have hc16655515579994112 : D (16655515579994112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16655515579994112
  have hc18266215576571712 : D (18266215576571712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18266215576571712
  have hc18289606204298310 : D (18289606204298310:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18289606204298310
  have hc23629304456759808 : D (23629304456759808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23629304456759808
  have hc24248529997479936 : D (24248529997479936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24248529997479936
  have hc38681403067680732 : D (38681403067680732:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38681403067680732
  have hc52338168998930304 : D (52338168998930304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 52338168998930304
  have hc58866438733037568 : D (58866438733037568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 58866438733037568
  have hc74437577438091264 : D (74437577438091264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 74437577438091264
  have hc81078320773816416 : D (81078320773816416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81078320773816416
  have hc81574912799539200 : D (81574912799539200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81574912799539200
  have hc104069259147421440 : D (104069259147421440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 104069259147421440
  have hc104986457640369348 : D (104986457640369348:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 104986457640369348
  have hc117350108944662528 : D (117350108944662528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 117350108944662528
  have hc196273878836585184 : D (196273878836585184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196273878836585184
  have hc270847513794183168 : D (270847513794183168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 270847513794183168
  have hc507381059832366024 : D (507381059832366024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 507381059832366024
  have hc633176289521208576 : D (633176289521208576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 633176289521208576
  have hc1239211142144851968 : D (1239211142144851968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1239211142144851968
  have hc1254155683255812096 : D (1254155683255812096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1254155683255812096
  have hc1654050636951453696 : D (1654050636951453696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1654050636951453696
  have hc1751978042794679040 : D (1751978042794679040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1751978042794679040
  have hc1803181206376808448 : D (1803181206376808448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1803181206376808448
  have hc2087648273676271104 : D (2087648273676271104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2087648273676271104
  have hc2569498685744873472 : D (2569498685744873472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2569498685744873472
  have hc4139742062850969600 : D (4139742062850969600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4139742062850969600
  have hc4625344791017422848 : D (4625344791017422848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4625344791017422848
  have hc7405161201028587168 : D (7405161201028587168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7405161201028587168
  have hc8408008427107322880 : D (8408008427107322880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8408008427107322880
  have hc10665715608135401472 : D (10665715608135401472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10665715608135401472
  have hc14834062566249154560 : D (14834062566249154560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14834062566249154560
  have hc19625365063039057920 : D (19625365063039057920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19625365063039057920
  have hc19784781572257873920 : D (19784781572257873920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19784781572257873920
  have hc22728332896711630848 : D (22728332896711630848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22728332896711630848
  have hc22802375233591108416 : D (22802375233591108416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22802375233591108416
  have hc27381647141001953280 : D (27381647141001953280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27381647141001953280
  have hc29851990049424162816 : D (29851990049424162816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29851990049424162816
  have hc32200855780447420416 : D (32200855780447420416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32200855780447420416
  have hc33350896479359139840 : D (33350896479359139840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33350896479359139840
  have hc61048776459316717440 : D (61048776459316717440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 61048776459316717440
  have hc78521426161856151552 : D (78521426161856151552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78521426161856151552
  have hc142269781804855280640 : D (142269781804855280640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 142269781804855280640
  have hc170170458922346348544 : D (170170458922346348544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 170170458922346348544
  have hc289581673280671060992 : D (289581673280671060992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 289581673280671060992
  have hc339053276524153405440 : D (339053276524153405440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 339053276524153405440
  have hc516616327740892022784 : D (516616327740892022784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 516616327740892022784
  have hc622215989296174596096 : D (622215989296174596096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 622215989296174596096
  have hc807550306277795794944 : D (807550306277795794944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 807550306277795794944
  have hc954957176228102406144 : D (954957176228102406144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 954957176228102406144
  have hc1101424206818421080064 : D (1101424206818421080064:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1101424206818421080064
  have hc1224188154261792423936 : D (1224188154261792423936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1224188154261792423936
  have hc1306890087283833126912 : D (1306890087283833126912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1306890087283833126912
  have hc1352682839110192496640 : D (1352682839110192496640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1352682839110192496640
  dsimp [certValue9,certValue10]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hc41, hc48, hc165, hc185, hc295, hc720, hc2048, hc2380, hc3060, hc6561, hc7380, hc7680, hc19060, hc19683, hc29240, hc39366, hc53760, hc78692, hc84390, hc98304, hc99960, hc114950, hc116060, hc118098, hc170150, hc258048, hc262144, hc384027, hc528750, hc577500, hc725199, hc759990, hc860160, hc913420, hc1048576, hc1966080, hc2067966, hc2621440, hc2774610, hc2949120, hc3642606, hc3777216, hc4112384, hc5996940, hc9190820, hc9365088, hc11518956, hc12582912, hc13129235, hc16573565, hc28101440, hc37567740, hc40770675, hc44255124, hc47258100, hc56450835, hc59931135, hc98822406, hc116617520, hc119400138, hc134217728, hc161118288, hc179131800, hc192909120, hc197394432, hc261854495, hc313925436, hc335544320, hc404894560, hc415556080, hc433596696, hc476660988, hc478674944, hc529347840, hc558220480, hc781011792, hc845914500, hc903877120, hc1198377540, hc1289289728, hc1348869120, hc1389310208, hc1475710740, hc1493523288, hc1800792640, hc2194197084, hc2262134000, hc2348810240, hc2883622860, hc2996546880, hc3644375040, hc3964108800, hc4775285760, hc5284823040, hc5368709120, hc6442450944, hc6606028800, hc6815003200, hc8785442040, hc8855224320, hc9346353480, hc10308925908, hc11565006848, hc16844324864, hc17769803264, hc19267660800, hc19478487040, hc21474836480, hc22976397312, hc28775874560, hc30396771840, hc39804420800, hc40189158816, hc42230963088, hc61885906944, hc64424509440, hc66561072640, hc66686889984, hc68023222272, hc71079213056, hc80840320071, hc81888542720, hc88915853312, hc103079215104, hc116717645376, hc122540785664, hc148724339904, hc154618822656, hc156144527360, hc185040109568, hc185915278080, hc188013711360, hc192123289600, hc279172874240, hc342648422400, hc350979358720, hc400632079392, hc403383869440, hc407309864960, hc555120328704, hc567371824173, hc665725992960, hc808527593472, hc852950556672, hc1013869772800, hc1054043996160, hc1077524766720, hc1135146434560, hc1340029796352, hc1381241978880, hc1491764346880, hc1666984181760, hc1716302643200, hc2056121311392, hc2299107737600, hc2371312680960, hc2557713612800, hc2820411464259, hc2833063608320, hc3043887677440, hc3108994735014, hc3182365245440, hc3204584570880, hc3386175160320, hc3411802226688, hc3930650050560, hc4267960958976, hc4349776327758, hc5315022028800, hc5881957711872, hc6008927682560, hc8881925259264, hc8968492482560, hc9040199417856, hc9617386512609, hc9643831132160, hc10403740385280, hc11008202506240, hc14376815820800, hc19224790302720, hc23349858140160, hc23850453565440, hc24297204613120, hc31239185672100, hc34161940546800, hc41703461692722, hc66567854358528, hc114875553571038, hc177507240247296, hc329586305207946, hc332441751655188, hc499149325467648, hc511403596143804, hc554113810936050, hc2194594989346188, hc2674985838103638, hc2688892012191798, hc2764883995262976, hc2779559379276660, hc5061913544982528, hc8020817602412544, hc8385047491231656, hc9028730999537664, hc11812789135363320, hc12996738346287690, hc16655515579994112, hc18266215576571712, hc18289606204298310, hc23629304456759808, hc24248529997479936, hc38681403067680732, hc52338168998930304, hc58866438733037568, hc74437577438091264, hc81078320773816416, hc81574912799539200, hc104069259147421440, hc104986457640369348, hc117350108944662528, hc196273878836585184, hc270847513794183168, hc507381059832366024, hc633176289521208576, hc1239211142144851968, hc1254155683255812096, hc1654050636951453696, hc1751978042794679040, hc1803181206376808448, hc2087648273676271104, hc2569498685744873472, hc4139742062850969600, hc4625344791017422848, hc7405161201028587168, hc8408008427107322880, hc10665715608135401472, hc14834062566249154560, hc19625365063039057920, hc19784781572257873920, hc22728332896711630848, hc22802375233591108416, hc27381647141001953280, hc29851990049424162816, hc32200855780447420416, hc33350896479359139840, hc61048776459316717440, hc78521426161856151552, hc142269781804855280640, hc170170458922346348544, hc289581673280671060992, hc339053276524153405440, hc516616327740892022784, hc622215989296174596096, hc807550306277795794944, hc954957176228102406144, hc1101424206818421080064, hc1224188154261792423936, hc1306890087283833126912, hc1352682839110192496640]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep10 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue10 t f h g k)=certValue11 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc33 : D (33:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33
  have hc34 : D (34:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34
  have hc35 : D (35:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35
  have hc36 : D (36:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36
  have hc37 : D (37:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37
  have hc38 : D (38:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38
  have hc39 : D (39:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39
  have hc40 : D (40:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40
  have hc41 : D (41:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41
  have hc42 : D (42:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42
  have hc43 : D (43:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 43
  have hc44 : D (44:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44
  have hc45 : D (45:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc190 : D (190:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 190
  have hc210 : D (210:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 210
  have hc330 : D (330:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 330
  have hc880 : D (880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 880
  have hc3205 : D (3205:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3205
  have hc3985 : D (3985:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3985
  have hc4096 : D (4096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4096
  have hc9405 : D (9405:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9405
  have hc10560 : D (10560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10560
  have hc19683 : D (19683:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19683
  have hc30860 : D (30860:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30860
  have hc44440 : D (44440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44440
  have hc59049 : D (59049:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59049
  have hc84480 : D (84480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 84480
  have hc118098 : D (118098:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 118098
  have hc149260 : D (149260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 149260
  have hc176310 : D (176310:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 176310
  have hc196608 : D (196608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196608
  have hc236152 : D (236152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 236152
  have hc312570 : D (312570:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 312570
  have hc354294 : D (354294:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 354294
  have hc473088 : D (473088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 473088
  have hc486660 : D (486660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 486660
  have hc757950 : D (757950:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 757950
  have hc1048576 : D (1048576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1048576
  have hc1292934 : D (1292934:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1292934
  have hc1315340 : D (1315340:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1315340
  have hc1400670 : D (1400670:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1400670
  have hc1892352 : D (1892352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1892352
  have hc1893930 : D (1893930:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1893930
  have hc2473914 : D (2473914:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2473914
  have hc4194304 : D (4194304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4194304
  have hc5406720 : D (5406720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5406720
  have hc7049016 : D (7049016:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7049016
  have hc7294860 : D (7294860:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7294860
  have hc10813440 : D (10813440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10813440
  have hc11335296 : D (11335296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11335296
  have hc11534336 : D (11534336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11534336
  have hc12556800 : D (12556800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12556800
  have hc12717720 : D (12717720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12717720
  have hc12764850 : D (12764850:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12764850
  have hc13641960 : D (13641960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13641960
  have hc14417920 : D (14417920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14417920
  have hc16596992 : D (16596992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16596992
  have hc32643410 : D (32643410:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32643410
  have hc36204957 : D (36204957:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36204957
  have hc45563943 : D (45563943:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45563943
  have hc46763175 : D (46763175:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46763175
  have hc50331648 : D (50331648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50331648
  have hc63807120 : D (63807120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 63807120
  have hc78926805 : D (78926805:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78926805
  have hc100022175 : D (100022175:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 100022175
  have hc145858256 : D (145858256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 145858256
  have hc167240570 : D (167240570:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 167240570
  have hc176352822 : D (176352822:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 176352822
  have hc197077338 : D (197077338:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 197077338
  have hc269923310 : D (269923310:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 269923310
  have hc314805015 : D (314805015:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 314805015
  have hc396553145 : D (396553145:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 396553145
  have hc470457222 : D (470457222:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 470457222
  have hc551353842 : D (551353842:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 551353842
  have hc736284780 : D (736284780:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 736284780
  have hc796655616 : D (796655616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 796655616
  have hc1073741824 : D (1073741824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1073741824
  have hc1654819704 : D (1654819704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1654819704
  have hc1669750820 : D (1669750820:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1669750820
  have hc1839759340 : D (1839759340:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1839759340
  have hc2331069048 : D (2331069048:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2331069048
  have hc2684354560 : D (2684354560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2684354560
  have hc2689482705 : D (2689482705:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2689482705
  have hc2763444882 : D (2763444882:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2763444882
  have hc3125389760 : D (3125389760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3125389760
  have hc3135242240 : D (3135242240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3135242240
  have hc4340864088 : D (4340864088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4340864088
  have hc4713206406 : D (4713206406:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4713206406
  have hc5820780744 : D (5820780744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5820780744
  have hc6396926496 : D (6396926496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6396926496
  have hc6610593120 : D (6610593120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6610593120
  have hc7001196288 : D (7001196288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7001196288
  have hc7229824128 : D (7229824128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7229824128
  have hc7427447520 : D (7427447520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7427447520
  have hc10104975200 : D (10104975200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10104975200
  have hc10261463040 : D (10261463040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10261463040
  have hc11411257856 : D (11411257856:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11411257856
  have hc12875536800 : D (12875536800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12875536800
  have hc14098479500 : D (14098479500:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14098479500
  have hc15476457472 : D (15476457472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15476457472
  have hc16864830504 : D (16864830504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16864830504
  have hc18854469216 : D (18854469216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18854469216
  have hc21139292160 : D (21139292160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21139292160
  have hc21217989312 : D (21217989312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21217989312
  have hc31105745232 : D (31105745232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31105745232
  have hc32974968000 : D (32974968000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32974968000
  have hc34017408000 : D (34017408000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34017408000
  have hc38949783360 : D (38949783360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38949783360
  have hc42278584320 : D (42278584320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42278584320
  have hc51539607552 : D (51539607552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51539607552
  have hc55325720720 : D (55325720720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55325720720
  have hc61408412172 : D (61408412172:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 61408412172
  have hc67677020160 : D (67677020160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67677020160
  have hc68954357760 : D (68954357760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 68954357760
  have hc76937168592 : D (76937168592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 76937168592
  have hc85899345920 : D (85899345920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 85899345920
  have hc87093411840 : D (87093411840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 87093411840
  have hc89402487360 : D (89402487360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89402487360
  have hc114735185920 : D (114735185920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 114735185920
  have hc119325851648 : D (119325851648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 119325851648
  have hc150491627520 : D (150491627520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 150491627520
  have hc198296518080 : D (198296518080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 198296518080
  have hc200559445440 : D (200559445440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 200559445440
  have hc232172360192 : D (232172360192:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 232172360192
  have hc271925116928 : D (271925116928:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 271925116928
  have hc321378441072 : D (321378441072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 321378441072
  have hc343597383680 : D (343597383680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 343597383680
  have hc402789745920 : D (402789745920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 402789745920
  have hc472488311040 : D (472488311040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 472488311040
  have hc547740377088 : D (547740377088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 547740377088
  have hc586464362496 : D (586464362496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 586464362496
  have hc597435416576 : D (597435416576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 597435416576
  have hc604600561920 : D (604600561920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 604600561920
  have hc689625185280 : D (689625185280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 689625185280
  have hc712493539740 : D (712493539740:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 712493539740
  have hc742869958656 : D (742869958656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 742869958656
  have hc1138166333440 : D (1138166333440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1138166333440
  have hc1209902482512 : D (1209902482512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1209902482512
  have hc1374005755904 : D (1374005755904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1374005755904
  have hc1375216926720 : D (1375216926720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1375216926720
  have hc1450344761787 : D (1450344761787:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1450344761787
  have hc1563742687232 : D (1563742687232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1563742687232
  have hc1649267441664 : D (1649267441664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1649267441664
  have hc2164663517184 : D (2164663517184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2164663517184
  have hc2441257244160 : D (2441257244160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2441257244160
  have hc2811487042560 : D (2811487042560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2811487042560
  have hc2921282011136 : D (2921282011136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2921282011136
  have hc3153727979520 : D (3153727979520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3153727979520
  have hc3161022228480 : D (3161022228480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3161022228480
  have hc3210488053760 : D (3210488053760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3210488053760
  have hc3663589539840 : D (3663589539840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3663589539840
  have hc3714757763072 : D (3714757763072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3714757763072
  have hc4029569725440 : D (4029569725440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4029569725440
  have hc4896262717440 : D (4896262717440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4896262717440
  have hc5351425123689 : D (5351425123689:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5351425123689
  have hc5496023023616 : D (5496023023616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5496023023616
  have hc5727640879104 : D (5727640879104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5727640879104
  have hc6225242357760 : D (6225242357760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6225242357760
  have hc6904159928320 : D (6904159928320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6904159928320
  have hc7636854505472 : D (7636854505472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7636854505472
  have hc8259286026189 : D (8259286026189:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8259286026189
  have hc9649002905600 : D (9649002905600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9649002905600
  have hc11144273289216 : D (11144273289216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11144273289216
  have hc12694230071910 : D (12694230071910:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12694230071910
  have hc13052405612544 : D (13052405612544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13052405612544
  have hc13856844840960 : D (13856844840960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13856844840960
  have hc15896291082240 : D (15896291082240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15896291082240
  have hc18032978274480 : D (18032978274480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18032978274480
  have hc18769299210240 : D (18769299210240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18769299210240
  have hc19066179194880 : D (19066179194880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19066179194880
  have hc23502061043712 : D (23502061043712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23502061043712
  have hc24144719093760 : D (24144719093760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24144719093760
  have hc25155086581760 : D (25155086581760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25155086581760
  have hc27508070154240 : D (27508070154240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27508070154240
  have hc28676899995648 : D (28676899995648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28676899995648
  have hc30433318394310 : D (30433318394310:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30433318394310
  have hc32255204392960 : D (32255204392960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32255204392960
  have hc33082201150290 : D (33082201150290:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33082201150290
  have hc48801010483200 : D (48801010483200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48801010483200
  have hc60316440330240 : D (60316440330240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 60316440330240
  have hc62198127001600 : D (62198127001600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 62198127001600
  have hc65952276283392 : D (65952276283392:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 65952276283392
  have hc70465125089280 : D (70465125089280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70465125089280
  have hc75059648987136 : D (75059648987136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 75059648987136
  have hc77421902561280 : D (77421902561280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 77421902561280
  have hc78328323112960 : D (78328323112960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78328323112960
  have hc89666972320950 : D (89666972320950:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89666972320950
  have hc94406317178880 : D (94406317178880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 94406317178880
  have hc94969375457280 : D (94969375457280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 94969375457280
  have hc96524776243200 : D (96524776243200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 96524776243200
  have hc120041378938880 : D (120041378938880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 120041378938880
  have hc129375152373760 : D (129375152373760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 129375152373760
  have hc132437118812160 : D (132437118812160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 132437118812160
  have hc140221536534528 : D (140221536534528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 140221536534528
  have hc145310286348288 : D (145310286348288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 145310286348288
  have hc154103426580480 : D (154103426580480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 154103426580480
  have hc178308372627456 : D (178308372627456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 178308372627456
  have hc209060196515840 : D (209060196515840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 209060196515840
  have hc211824763114857 : D (211824763114857:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 211824763114857
  have hc263809105133568 : D (263809105133568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 263809105133568
  have hc282303138365440 : D (282303138365440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 282303138365440
  have hc348790267576320 : D (348790267576320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 348790267576320
  have hc366569016262656 : D (366569016262656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 366569016262656
  have hc378360350283816 : D (378360350283816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 378360350283816
  have hc382114650390528 : D (382114650390528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 382114650390528
  have hc394758659768320 : D (394758659768320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 394758659768320
  have hc453645552844800 : D (453645552844800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 453645552844800
  have hc584182325575680 : D (584182325575680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 584182325575680
  have hc652519952875520 : D (652519952875520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 652519952875520
  have hc734517945958400 : D (734517945958400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 734517945958400
  have hc824040814018560 : D (824040814018560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 824040814018560
  have hc863943933296640 : D (863943933296640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 863943933296640
  have hc1142476618334208 : D (1142476618334208:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1142476618334208
  have hc1149607320409080 : D (1149607320409080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1149607320409080
  have hc2776202354142762 : D (2776202354142762:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2776202354142762
  have hc3655466900859906 : D (3655466900859906:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3655466900859906
  have hc4723703171134866 : D (4723703171134866:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4723703171134866
  have hc5463583197801282 : D (5463583197801282:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5463583197801282
  have hc5710691595976704 : D (5710691595976704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5710691595976704
  have hc12758617933479936 : D (12758617933479936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12758617933479936
  have hc27754183038164256 : D (27754183038164256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27754183038164256
  have hc28143321432226848 : D (28143321432226848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28143321432226848
  have hc29446366492143288 : D (29446366492143288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29446366492143288
  have hc42129634750283592 : D (42129634750283592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42129634750283592
  have hc74772828880109568 : D (74772828880109568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 74772828880109568
  have hc173220382234839564 : D (173220382234839564:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 173220382234839564
  have hc196076183677304832 : D (196076183677304832:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196076183677304832
  have hc196444130346461700 : D (196444130346461700:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 196444130346461700
  have hc203323385618324196 : D (203323385618324196:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 203323385618324196
  have hc234092630215759236 : D (234092630215759236:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 234092630215759236
  have hc312635419709669376 : D (312635419709669376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 312635419709669376
  have hc411993971217137664 : D (411993971217137664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 411993971217137664
  have hc607155601634954856 : D (607155601634954856:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 607155601634954856
  have hc840914843766439158 : D (840914843766439158:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 840914843766439158
  have hc957688595352649728 : D (957688595352649728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 957688595352649728
  have hc979359577451790336 : D (979359577451790336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 979359577451790336
  have hc1093433782216932216 : D (1093433782216932216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1093433782216932216
  have hc1388990744786815488 : D (1388990744786815488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1388990744786815488
  have hc1633252264359420366 : D (1633252264359420366:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1633252264359420366
  have hc1981209828969529344 : D (1981209828969529344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1981209828969529344
  have hc2150556405561824256 : D (2150556405561824256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2150556405561824256
  have hc2786172378402981276 : D (2786172378402981276:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2786172378402981276
  have hc4387861692796993536 : D (4387861692796993536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4387861692796993536
  have hc5182049245512531312 : D (5182049245512531312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5182049245512531312
  have hc6248703935043131328 : D (6248703935043131328:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6248703935043131328
  have hc6301647944508506112 : D (6301647944508506112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6301647944508506112
  have hc7362541468734455808 : D (7362541468734455808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7362541468734455808
  have hc8776784402883809280 : D (8776784402883809280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8776784402883809280
  have hc9488703590417488896 : D (9488703590417488896:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9488703590417488896
  have hc9658972530766713516 : D (9658972530766713516:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9658972530766713516
  have hc15498597026878193664 : D (15498597026878193664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15498597026878193664
  have hc19105672034173059072 : D (19105672034173059072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19105672034173059072
  have hc21170420903128108032 : D (21170420903128108032:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21170420903128108032
  have hc48981907347462927168 : D (48981907347462927168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48981907347462927168
  have hc74700682485855648768 : D (74700682485855648768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 74700682485855648768
  have hc108338409269241053184 : D (108338409269241053184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 108338409269241053184
  have hc154465695887265890304 : D (154465695887265890304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 154465695887265890304
  have hc155755550186661740544 : D (155755550186661740544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 155755550186661740544
  have hc215259329806499168496 : D (215259329806499168496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 215259329806499168496
  have hc228060818367592397184 : D (228060818367592397184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 228060818367592397184
  have hc250356011041208401920 : D (250356011041208401920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 250356011041208401920
  have hc356588408316283060224 : D (356588408316283060224:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 356588408316283060224
  have hc601766096171603853312 : D (601766096171603853312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 601766096171603853312
  have hc606166503601690238976 : D (606166503601690238976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 606166503601690238976
  have hc825185804613013521984 : D (825185804613013521984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 825185804613013521984
  have hc1411250070693167253504 : D (1411250070693167253504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1411250070693167253504
  have hc1892972400018434555904 : D (1892972400018434555904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1892972400018434555904
  have hc2736586066990448246784 : D (2736586066990448246784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2736586066990448246784
  have hc2769367434184644306624 : D (2769367434184644306624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2769367434184644306624
  have hc2881425777361741264896 : D (2881425777361741264896:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2881425777361741264896
  have hc4063729766050479734784 : D (4063729766050479734784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4063729766050479734784
  have hc5147243411731152629760 : D (5147243411731152629760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5147243411731152629760
  have hc6735798750750238310400 : D (6735798750750238310400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6735798750750238310400
  have hc8039339950934009290752 : D (8039339950934009290752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8039339950934009290752
  have hc8164270120271485201920 : D (8164270120271485201920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8164270120271485201920
  have hc9551922827804333309952 : D (9551922827804333309952:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9551922827804333309952
  have hc9794682361366436118528 : D (9794682361366436118528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9794682361366436118528
  have hc11013921255601416830976 : D (11013921255601416830976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11013921255601416830976
  have hc12586537782554283343872 : D (12586537782554283343872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12586537782554283343872
  have hc13260296370659713155072 : D (13260296370659713155072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13260296370659713155072
  have hc13926625878452608106496 : D (13926625878452608106496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13926625878452608106496
  have hc21224690431729921836288 : D (21224690431729921836288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21224690431729921836288
  have hc22135392281359017836544 : D (22135392281359017836544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22135392281359017836544
  have hc48806675762568454789632 : D (48806675762568454789632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48806675762568454789632
  have hc55397634710513557438464 : D (55397634710513557438464:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55397634710513557438464
  have hc99386707655401227141120 : D (99386707655401227141120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 99386707655401227141120
  have hc123820191894379365924864 : D (123820191894379365924864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 123820191894379365924864
  have hc179187883565815597031424 : D (179187883565815597031424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 179187883565815597031424
  have hc224683403206361446612992 : D (224683403206361446612992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 224683403206361446612992
  have hc286032432047980804300800 : D (286032432047980804300800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 286032432047980804300800
  have hc344278728042129063149568 : D (344278728042129063149568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 344278728042129063149568
  have hc404495407303221465612288 : D (404495407303221465612288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 404495407303221465612288
  have hc461315279587295830867968 : D (461315279587295830867968:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 461315279587295830867968
  have hc506567772935206891388928 : D (506567772935206891388928:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 506567772935206891388928
  have hc543088496610673905500160 : D (543088496610673905500160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 543088496610673905500160
  have hc559868944784403953614848 : D (559868944784403953614848:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 559868944784403953614848
  dsimp [certValue10,certValue11]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hc41, hc42, hc43, hc44, hc45, hc48, hc190, hc210, hc330, hc880, hc3205, hc3985, hc4096, hc9405, hc10560, hc19683, hc30860, hc44440, hc59049, hc84480, hc118098, hc149260, hc176310, hc196608, hc236152, hc312570, hc354294, hc473088, hc486660, hc757950, hc1048576, hc1292934, hc1315340, hc1400670, hc1892352, hc1893930, hc2473914, hc4194304, hc5406720, hc7049016, hc7294860, hc10813440, hc11335296, hc11534336, hc12556800, hc12717720, hc12764850, hc13641960, hc14417920, hc16596992, hc32643410, hc36204957, hc45563943, hc46763175, hc50331648, hc63807120, hc78926805, hc100022175, hc145858256, hc167240570, hc176352822, hc197077338, hc269923310, hc314805015, hc396553145, hc470457222, hc551353842, hc736284780, hc796655616, hc1073741824, hc1654819704, hc1669750820, hc1839759340, hc2331069048, hc2684354560, hc2689482705, hc2763444882, hc3125389760, hc3135242240, hc4340864088, hc4713206406, hc5820780744, hc6396926496, hc6610593120, hc7001196288, hc7229824128, hc7427447520, hc10104975200, hc10261463040, hc11411257856, hc12875536800, hc14098479500, hc15476457472, hc16864830504, hc18854469216, hc21139292160, hc21217989312, hc31105745232, hc32974968000, hc34017408000, hc38949783360, hc42278584320, hc51539607552, hc55325720720, hc61408412172, hc67677020160, hc68954357760, hc76937168592, hc85899345920, hc87093411840, hc89402487360, hc114735185920, hc119325851648, hc150491627520, hc198296518080, hc200559445440, hc232172360192, hc271925116928, hc321378441072, hc343597383680, hc402789745920, hc472488311040, hc547740377088, hc586464362496, hc597435416576, hc604600561920, hc689625185280, hc712493539740, hc742869958656, hc1138166333440, hc1209902482512, hc1374005755904, hc1375216926720, hc1450344761787, hc1563742687232, hc1649267441664, hc2164663517184, hc2441257244160, hc2811487042560, hc2921282011136, hc3153727979520, hc3161022228480, hc3210488053760, hc3663589539840, hc3714757763072, hc4029569725440, hc4896262717440, hc5351425123689, hc5496023023616, hc5727640879104, hc6225242357760, hc6904159928320, hc7636854505472, hc8259286026189, hc9649002905600, hc11144273289216, hc12694230071910, hc13052405612544, hc13856844840960, hc15896291082240, hc18032978274480, hc18769299210240, hc19066179194880, hc23502061043712, hc24144719093760, hc25155086581760, hc27508070154240, hc28676899995648, hc30433318394310, hc32255204392960, hc33082201150290, hc48801010483200, hc60316440330240, hc62198127001600, hc65952276283392, hc70465125089280, hc75059648987136, hc77421902561280, hc78328323112960, hc89666972320950, hc94406317178880, hc94969375457280, hc96524776243200, hc120041378938880, hc129375152373760, hc132437118812160, hc140221536534528, hc145310286348288, hc154103426580480, hc178308372627456, hc209060196515840, hc211824763114857, hc263809105133568, hc282303138365440, hc348790267576320, hc366569016262656, hc378360350283816, hc382114650390528, hc394758659768320, hc453645552844800, hc584182325575680, hc652519952875520, hc734517945958400, hc824040814018560, hc863943933296640, hc1142476618334208, hc1149607320409080, hc2776202354142762, hc3655466900859906, hc4723703171134866, hc5463583197801282, hc5710691595976704, hc12758617933479936, hc27754183038164256, hc28143321432226848, hc29446366492143288, hc42129634750283592, hc74772828880109568, hc173220382234839564, hc196076183677304832, hc196444130346461700, hc203323385618324196, hc234092630215759236, hc312635419709669376, hc411993971217137664, hc607155601634954856, hc840914843766439158, hc957688595352649728, hc979359577451790336, hc1093433782216932216, hc1388990744786815488, hc1633252264359420366, hc1981209828969529344, hc2150556405561824256, hc2786172378402981276, hc4387861692796993536, hc5182049245512531312, hc6248703935043131328, hc6301647944508506112, hc7362541468734455808, hc8776784402883809280, hc9488703590417488896, hc9658972530766713516, hc15498597026878193664, hc19105672034173059072, hc21170420903128108032, hc48981907347462927168, hc74700682485855648768, hc108338409269241053184, hc154465695887265890304, hc155755550186661740544, hc215259329806499168496, hc228060818367592397184, hc250356011041208401920, hc356588408316283060224, hc601766096171603853312, hc606166503601690238976, hc825185804613013521984, hc1411250070693167253504, hc1892972400018434555904, hc2736586066990448246784, hc2769367434184644306624, hc2881425777361741264896, hc4063729766050479734784, hc5147243411731152629760, hc6735798750750238310400, hc8039339950934009290752, hc8164270120271485201920, hc9551922827804333309952, hc9794682361366436118528, hc11013921255601416830976, hc12586537782554283343872, hc13260296370659713155072, hc13926625878452608106496, hc21224690431729921836288, hc22135392281359017836544, hc48806675762568454789632, hc55397634710513557438464, hc99386707655401227141120, hc123820191894379365924864, hc179187883565815597031424, hc224683403206361446612992, hc286032432047980804300800, hc344278728042129063149568, hc404495407303221465612288, hc461315279587295830867968, hc506567772935206891388928, hc543088496610673905500160, hc559868944784403953614848]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep11 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue11 t f h g k)=certValue12 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc33 : D (33:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33
  have hc34 : D (34:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34
  have hc35 : D (35:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35
  have hc36 : D (36:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36
  have hc37 : D (37:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37
  have hc38 : D (38:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38
  have hc39 : D (39:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39
  have hc40 : D (40:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40
  have hc41 : D (41:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41
  have hc42 : D (42:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42
  have hc43 : D (43:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 43
  have hc44 : D (44:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44
  have hc45 : D (45:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45
  have hc46 : D (46:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46
  have hc47 : D (47:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc49 : D (49:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49
  have hc215 : D (215:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 215
  have hc235 : D (235:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 235
  have hc365 : D (365:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 365
  have hc1056 : D (1056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1056
  have hc4155 : D (4155:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4155
  have hc5035 : D (5035:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5035
  have hc8192 : D (8192:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8192
  have hc11675 : D (11675:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11675
  have hc14080 : D (14080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14080
  have hc46785 : D (46785:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46785
  have hc59049 : D (59049:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59049
  have hc64265 : D (64265:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64265
  have hc126720 : D (126720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 126720
  have hc177147 : D (177147:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 177147
  have hc212455 : D (212455:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 212455
  have hc326730 : D (326730:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 326730
  have hc354294 : D (354294:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 354294
  have hc393216 : D (393216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 393216
  have hc530490 : D (530490:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 530490
  have hc708540 : D (708540:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 708540
  have hc811008 : D (811008:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 811008
  have hc1006870 : D (1006870:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1006870
  have hc1062882 : D (1062882:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1062882
  have hc1301070 : D (1301070:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1301070
  have hc2370250 : D (2370250:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2370250
  have hc2795130 : D (2795130:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2795130
  have hc3784704 : D (3784704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3784704
  have hc4194304 : D (4194304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4194304
  have hc4298289 : D (4298289:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4298289
  have hc7518070 : D (7518070:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7518070
  have hc8313621 : D (8313621:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8313621
  have hc11134750 : D (11134750:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11134750
  have hc12976128 : D (12976128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12976128
  have hc15905470 : D (15905470:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15905470
  have hc16777216 : D (16777216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16777216
  have hc20366510 : D (20366510:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20366510
  have hc23663970 : D (23663970:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23663970
  have hc32440320 : D (32440320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32440320
  have hc32812050 : D (32812050:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32812050
  have hc34009920 : D (34009920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34009920
  have hc43504434 : D (43504434:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 43504434
  have hc50331648 : D (50331648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50331648
  have hc52623510 : D (52623510:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 52623510
  have hc57671680 : D (57671680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57671680
  have hc66715648 : D (66715648:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 66715648
  have hc69206016 : D (69206016:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 69206016
  have hc122101335 : D (122101335:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 122101335
  have hc135742443 : D (135742443:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 135742443
  have hc174089373 : D (174089373:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 174089373
  have hc199539895 : D (199539895:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 199539895
  have hc201326592 : D (201326592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 201326592
  have hc259086845 : D (259086845:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 259086845
  have hc496599295 : D (496599295:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 496599295
  have hc676722366 : D (676722366:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 676722366
  have hc747238832 : D (747238832:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 747238832
  have hc783509634 : D (783509634:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 783509634
  have hc828958225 : D (828958225:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 828958225
  have hc863573655 : D (863573655:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 863573655
  have hc1028153425 : D (1028153425:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1028153425
  have hc1525937575 : D (1525937575:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1525937575
  have hc2097348957 : D (2097348957:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2097348957
  have hc2397540597 : D (2397540597:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2397540597
  have hc3202351104 : D (3202351104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3202351104
  have hc4788688845 : D (4788688845:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4788688845
  have hc5637419160 : D (5637419160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5637419160
  have hc5738738645 : D (5738738645:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5738738645
  have hc6378606815 : D (6378606815:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6378606815
  have hc7924813938 : D (7924813938:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7924813938
  have hc8589934592 : D (8589934592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8589934592
  have hc10611203634 : D (10611203634:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10611203634
  have hc11589592440 : D (11589592440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11589592440
  have hc13766371520 : D (13766371520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13766371520
  have hc15269150856 : D (15269150856:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15269150856
  have hc16752169595 : D (16752169595:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16752169595
  have hc20006436864 : D (20006436864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20006436864
  have hc21474836480 : D (21474836480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21474836480
  have hc22712377032 : D (22712377032:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22712377032
  have hc25101179220 : D (25101179220:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25101179220
  have hc32730745000 : D (32730745000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32730745000
  have hc35867463936 : D (35867463936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35867463936
  have hc40768334600 : D (40768334600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40768334600
  have hc45674412768 : D (45674412768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45674412768
  have hc58349790246 : D (58349790246:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 58349790246
  have hc59875705980 : D (59875705980:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59875705980
  have hc67440541440 : D (67440541440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67440541440
  have hc79923541460 : D (79923541460:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 79923541460
  have hc86043379200 : D (86043379200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 86043379200
  have hc89797166400 : D (89797166400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89797166400
  have hc93206306088 : D (93206306088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 93206306088
  have hc100101349656 : D (100101349656:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 100101349656
  have hc109852072320 : D (109852072320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 109852072320
  have hc144793006986 : D (144793006986:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 144793006986
  have hc185739509760 : D (185739509760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 185739509760
  have hc187904819200 : D (187904819200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 187904819200
  have hc236934001600 : D (236934001600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 236934001600
  have hc267335823280 : D (267335823280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 267335823280
  have hc267559890240 : D (267559890240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 267559890240
  have hc338228674560 : D (338228674560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 338228674560
  have hc412316860416 : D (412316860416:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 412316860416
  have hc412826992640 : D (412826992640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 412826992640
  have hc507963156480 : D (507963156480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 507963156480
  have hc613862896000 : D (613862896000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 613862896000
  have hc630527132808 : D (630527132808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 630527132808
  have hc696925552640 : D (696925552640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 696925552640
  have hc700339814400 : D (700339814400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 700339814400
  have hc729293789200 : D (729293789200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 729293789200
  have hc735616942080 : D (735616942080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 735616942080
  have hc778678892820 : D (778678892820:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 778678892820
  have hc960308969472 : D (960308969472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 960308969472
  have hc1108598538240 : D (1108598538240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1108598538240
  have hc1155262316544 : D (1155262316544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1155262316544
  have hc1374389534720 : D (1374389534720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1374389534720
  have hc1379422699520 : D (1379422699520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1379422699520
  have hc1430939238400 : D (1430939238400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1430939238400
  have hc1489946612136 : D (1489946612136:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1489946612136
  have hc1494985210880 : D (1494985210880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1494985210880
  have hc1628140703040 : D (1628140703040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1628140703040
  have hc2774226713088 : D (2774226713088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2774226713088
  have hc3680907895872 : D (3680907895872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3680907895872
  have hc3793032195840 : D (3793032195840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3793032195840
  have hc4310263987200 : D (4310263987200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4310263987200
  have hc4372276707328 : D (4372276707328:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4372276707328
  have hc4980515368257 : D (4980515368257:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4980515368257
  have hc5029943574528 : D (5029943574528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5029943574528
  have hc5497558138880 : D (5497558138880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5497558138880
  have hc6220575698364 : D (6220575698364:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6220575698364
  have hc8915496468480 : D (8915496468480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8915496468480
  have hc8931528990720 : D (8931528990720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8931528990720
  have hc10360660494080 : D (10360660494080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10360660494080
  have hc12242761023488 : D (12242761023488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12242761023488
  have hc15191206972956 : D (15191206972956:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15191206972956
  have hc16095382871040 : D (16095382871040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16095382871040
  have hc19928648253440 : D (19928648253440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19928648253440
  have hc20422305251328 : D (20422305251328:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20422305251328
  have hc22192654752000 : D (22192654752000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22192654752000
  have hc26388279066624 : D (26388279066624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26388279066624
  have hc28511011841301 : D (28511011841301:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28511011841301
  have hc29274132289536 : D (29274132289536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29274132289536
  have hc35363102837760 : D (35363102837760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35363102837760
  have hc39582418599936 : D (39582418599936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39582418599936
  have hc55452591194112 : D (55452591194112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55452591194112
  have hc70191538233897 : D (70191538233897:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70191538233897
  have hc71259148800000 : D (71259148800000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 71259148800000
  have hc81946365394944 : D (81946365394944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81946365394944
  have hc83164126740480 : D (83164126740480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 83164126740480
  have hc85212151152640 : D (85212151152640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 85212151152640
  have hc91952298393600 : D (91952298393600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 91952298393600
  have hc97712781696000 : D (97712781696000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 97712781696000
  have hc105919378513920 : D (105919378513920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 105919378513920
  have hc117096529158144 : D (117096529158144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 117096529158144
  have hc129925248908004 : D (129925248908004:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 129925248908004
  have hc131904552566784 : D (131904552566784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 131904552566784
  have hc133162882228224 : D (133162882228224:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 133162882228224
  have hc133229885521920 : D (133229885521920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 133229885521920
  have hc177550509637632 : D (177550509637632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 177550509637632
  have hc209869281951744 : D (209869281951744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 209869281951744
  have hc214765471825920 : D (214765471825920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 214765471825920
  have hc222098901073920 : D (222098901073920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 222098901073920
  have hc222177834722430 : D (222177834722430:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 222177834722430
  have hc295747153035264 : D (295747153035264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 295747153035264
  have hc326756884021248 : D (326756884021248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 326756884021248
  have hc409018325532672 : D (409018325532672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 409018325532672
  have hc448312691589120 : D (448312691589120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 448312691589120
  have hc496443578122240 : D (496443578122240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 496443578122240
  have hc540135087144960 : D (540135087144960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 540135087144960
  have hc587652529127424 : D (587652529127424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 587652529127424
  have hc610050299166720 : D (610050299166720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 610050299166720
  have hc614008524636160 : D (614008524636160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 614008524636160
  have hc722407875995115 : D (722407875995115:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 722407875995115
  have hc772739419668480 : D (772739419668480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 772739419668480
  have hc792232837806330 : D (792232837806330:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 792232837806330
  have hc800198418759680 : D (800198418759680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 800198418759680
  have hc935929820938240 : D (935929820938240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 935929820938240
  have hc980270652063744 : D (980270652063744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 980270652063744
  have hc1055531162664960 : D (1055531162664960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1055531162664960
  have hc1087364860477440 : D (1087364860477440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1087364860477440
  have hc1105707395973120 : D (1105707395973120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1105707395973120
  have hc1120220919889920 : D (1120220919889920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1120220919889920
  have hc1395237245091840 : D (1395237245091840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1395237245091840
  have hc1405158349897728 : D (1405158349897728:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1405158349897728
  have hc1462388045905920 : D (1462388045905920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1462388045905920
  have hc1621532081565765 : D (1621532081565765:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1621532081565765
  have hc1858822109921280 : D (1858822109921280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1858822109921280
  have hc2001518177812480 : D (2001518177812480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2001518177812480
  have hc2330850968469504 : D (2330850968469504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2330850968469504
  have hc2396524080332800 : D (2396524080332800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2396524080332800
  have hc2536461702266880 : D (2536461702266880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2536461702266880
  have hc2713388538920960 : D (2713388538920960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2713388538920960
  have hc2715066260520960 : D (2715066260520960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2715066260520960
  have hc2761775440894419 : D (2761775440894419:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2761775440894419
  have hc3002203060640478 : D (3002203060640478:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3002203060640478
  have hc3308317006888960 : D (3308317006888960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3308317006888960
  have hc3886027416535040 : D (3886027416535040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3886027416535040
  have hc3898520926945280 : D (3898520926945280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3898520926945280
  have hc3933425538957312 : D (3933425538957312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3933425538957312
  have hc4413710322892800 : D (4413710322892800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4413710322892800
  have hc4623786200268800 : D (4623786200268800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4623786200268800
  have hc4973516973670400 : D (4973516973670400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4973516973670400
  have hc5620633399590912 : D (5620633399590912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5620633399590912
  have hc6033413628231680 : D (6033413628231680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6033413628231680
  have hc6331418523205632 : D (6331418523205632:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6331418523205632
  have hc6833506038579200 : D (6833506038579200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6833506038579200
  have hc8143322417725440 : D (8143322417725440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8143322417725440
  have hc8522424462606336 : D (8522424462606336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8522424462606336
  have hc12423363381895410 : D (12423363381895410:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12423363381895410
  have hc14195863345692672 : D (14195863345692672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14195863345692672
  have hc15684330433019904 : D (15684330433019904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15684330433019904
  have hc16427498502881280 : D (16427498502881280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16427498502881280
  have hc16493770388275200 : D (16493770388275200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16493770388275200
  have hc17249952312852480 : D (17249952312852480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17249952312852480
  have hc18073449209528320 : D (18073449209528320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18073449209528320
  have hc19489981433118720 : D (19489981433118720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19489981433118720
  have hc23106808066427445 : D (23106808066427445:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23106808066427445
  have hc23792090034995200 : D (23792090034995200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23792090034995200
  have hc23954406999326720 : D (23954406999326720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23954406999326720
  have hc25555921115545600 : D (25555921115545600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25555921115545600
  have hc27601819468754742 : D (27601819468754742:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27601819468754742
  have hc32258414293811200 : D (32258414293811200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32258414293811200
  have hc35474852360038230 : D (35474852360038230:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35474852360038230
  have hc57257340265486083 : D (57257340265486083:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 57257340265486083
  have hc183089714184585216 : D (183089714184585216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 183089714184585216
  have hc214891118688935046 : D (214891118688935046:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 214891118688935046
  have hc271378608774268122 : D (271378608774268122:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 271378608774268122
  have hc320181360830447616 : D (320181360830447616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 320181360830447616
  have hc349416588935730294 : D (349416588935730294:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 349416588935730294
  have hc550281992827935690 : D (550281992827935690:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 550281992827935690
  have hc1980693909658927104 : D (1980693909658927104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1980693909658927104
  have hc2643219943278512508 : D (2643219943278512508:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2643219943278512508
  have hc2684826103346941344 : D (2684826103346941344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2684826103346941344
  have hc2689770121462877556 : D (2689770121462877556:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2689770121462877556
  have hc2831080909603990788 : D (2831080909603990788:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2831080909603990788
  have hc7259578751766233088 : D (7259578751766233088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7259578751766233088
  have hc10813606699223482368 : D (10813606699223482368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10813606699223482368
  have hc13590309668106939012 : D (13590309668106939012:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13590309668106939012
  have hc13622728406306716590 : D (13622728406306716590:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13622728406306716590
  have hc19184506812428688972 : D (19184506812428688972:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19184506812428688972
  have hc20759000053211725824 : D (20759000053211725824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20759000053211725824
  have hc22466010811676917590 : D (22466010811676917590:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22466010811676917590
  have hc37843846654435786752 : D (37843846654435786752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37843846654435786752
  have hc45315134683429420584 : D (45315134683429420584:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45315134683429420584
  have hc51167591379003506688 : D (51167591379003506688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51167591379003506688
  have hc64551116674648964418 : D (64551116674648964418:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64551116674648964418
  have hc111110043279541856760 : D (111110043279541856760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 111110043279541856760
  have hc115180581311261143488 : D (115180581311261143488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 115180581311261143488
  have hc150454640386108882944 : D (150454640386108882944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 150454640386108882944
  have hc159273868663686972486 : D (159273868663686972486:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 159273868663686972486
  have hc199146501095052791808 : D (199146501095052791808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 199146501095052791808
  have hc211386166218138189276 : D (211386166218138189276:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 211386166218138189276
  have hc226035490019349823488 : D (226035490019349823488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 226035490019349823488
  have hc241379603765569781760 : D (241379603765569781760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 241379603765569781760
  have hc466706841456579969024 : D (466706841456579969024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 466706841456579969024
  have hc519883373013448291488 : D (519883373013448291488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 519883373013448291488
  have hc556510577351399468352 : D (556510577351399468352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 556510577351399468352
  have hc675634138915950133248 : D (675634138915950133248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 675634138915950133248
  have hc853990947856469458944 : D (853990947856469458944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 853990947856469458944
  have hc885058841164368291840 : D (885058841164368291840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 885058841164368291840
  have hc970733559726762916788 : D (970733559726762916788:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 970733559726762916788
  have hc998358482606206402560 : D (998358482606206402560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 998358482606206402560
  have hc2394963635452426321920 : D (2394963635452426321920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2394963635452426321920
  have hc2420585940800907281376 : D (2420585940800907281376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2420585940800907281376
  have hc3106013390077899571200 : D (3106013390077899571200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3106013390077899571200
  have hc5143045328774896797624 : D (5143045328774896797624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5143045328774896797624
  have hc9181233490785627519936 : D (9181233490785627519936:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9181233490785627519936
  have hc13195250325138802999296 : D (13195250325138802999296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13195250325138802999296
  have hc17476986542514581274624 : D (17476986542514581274624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17476986542514581274624
  have hc17811103479747506601984 : D (17811103479747506601984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17811103479747506601984
  have hc23857603299460287800640 : D (23857603299460287800640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23857603299460287800640
  have hc24254410073431691231232 : D (24254410073431691231232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24254410073431691231232
  have hc30552928692169876110720 : D (30552928692169876110720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30552928692169876110720
  have hc32544063083768683954176 : D (32544063083768683954176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32544063083768683954176
  have hc78062027821912726437888 : D (78062027821912726437888:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78062027821912726437888
  have hc89661147565696312642560 : D (89661147565696312642560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89661147565696312642560
  have hc97372573570527523409472 : D (97372573570527523409472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 97372573570527523409472
  have hc232587897702560880634368 : D (232587897702560880634368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 232587897702560880634368
  have hc317583577202124033884160 : D (317583577202124033884160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 317583577202124033884160
  have hc351212688070126350407040 : D (351212688070126350407040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 351212688070126350407040
  have hc386494229414889583017984 : D (386494229414889583017984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 386494229414889583017984
  have hc533820844728124914567168 : D (533820844728124914567168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 533820844728124914567168
  have hc758836769068897888370688 : D (758836769068897888370688:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 758836769068897888370688
  have hc1040980896549767498170368 : D (1040980896549767498170368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1040980896549767498170368
  have hc1085484021087004468236288 : D (1085484021087004468236288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1085484021087004468236288
  have hc1124214761355530475982080 : D (1124214761355530475982080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1124214761355530475982080
  have hc1473412781267615137923072 : D (1473412781267615137923072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1473412781267615137923072
  have hc1959219497099263138136064 : D (1959219497099263138136064:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1959219497099263138136064
  have hc2595135574654835276906496 : D (2595135574654835276906496:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2595135574654835276906496
  have hc2669462837739518750097408 : D (2669462837739518750097408:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2669462837739518750097408
  have hc3141117097047174797180928 : D (3141117097047174797180928:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3141117097047174797180928
  have hc3204030216388796764629504 : D (3204030216388796764629504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3204030216388796764629504
  have hc4008646727298103459184640 : D (4008646727298103459184640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4008646727298103459184640
  have hc4466111617263267744546816 : D (4466111617263267744546816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4466111617263267744546816
  have hc5318005102279311675359232 : D (5318005102279311675359232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5318005102279311675359232
  have hc5616397022982901132492800 : D (5616397022982901132492800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5616397022982901132492800
  have hc6135381722027002736148480 : D (6135381722027002736148480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6135381722027002736148480
  have hc6241321030046269931126784 : D (6241321030046269931126784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6241321030046269931126784
  have hc8147383757238108152001024 : D (8147383757238108152001024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8147383757238108152001024
  have hc8678761306146871317626880 : D (8678761306146871317626880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8678761306146871317626880
  have hc18509923799139310241430528 : D (18509923799139310241430528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18509923799139310241430528
  have hc22873641681653344015220736 : D (22873641681653344015220736:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22873641681653344015220736
  have hc37614955983428286736017408 : D (37614955983428286736017408:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37614955983428286736017408
  have hc47882674055879078593953792 : D (47882674055879078593953792:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47882674055879078593953792
  have hc68437079625073690624425984 : D (68437079625073690624425984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 68437079625073690624425984
  have hc86224866554023277487980544 : D (86224866554023277487980544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 86224866554023277487980544
  have hc111504684257054615589912576 : D (111504684257054615589912576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 111504684257054615589912576
  have hc137124839499741555515719680 : D (137124839499741555515719680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 137124839499741555515719680
  have hc162565313184182392986992640 : D (162565313184182392986992640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 162565313184182392986992640
  have hc191685508396969163663867904 : D (191685508396969163663867904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 191685508396969163663867904
  have hc211789432098827307625611264 : D (211789432098827307625611264:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 211789432098827307625611264
  have hc235318674497291143166558208 : D (235318674497291143166558208:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 235318674497291143166558208
  have hc246267862118502559090606080 : D (246267862118502559090606080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 246267862118502559090606080
  have hc255304824656141351912079360 : D (255304824656141351912079360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 255304824656141351912079360
  dsimp [certValue11,certValue12]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hc41, hc42, hc43, hc44, hc45, hc46, hc47, hc48, hc49, hc215, hc235, hc365, hc1056, hc4155, hc5035, hc8192, hc11675, hc14080, hc46785, hc59049, hc64265, hc126720, hc177147, hc212455, hc326730, hc354294, hc393216, hc530490, hc708540, hc811008, hc1006870, hc1062882, hc1301070, hc2370250, hc2795130, hc3784704, hc4194304, hc4298289, hc7518070, hc8313621, hc11134750, hc12976128, hc15905470, hc16777216, hc20366510, hc23663970, hc32440320, hc32812050, hc34009920, hc43504434, hc50331648, hc52623510, hc57671680, hc66715648, hc69206016, hc122101335, hc135742443, hc174089373, hc199539895, hc201326592, hc259086845, hc496599295, hc676722366, hc747238832, hc783509634, hc828958225, hc863573655, hc1028153425, hc1525937575, hc2097348957, hc2397540597, hc3202351104, hc4788688845, hc5637419160, hc5738738645, hc6378606815, hc7924813938, hc8589934592, hc10611203634, hc11589592440, hc13766371520, hc15269150856, hc16752169595, hc20006436864, hc21474836480, hc22712377032, hc25101179220, hc32730745000, hc35867463936, hc40768334600, hc45674412768, hc58349790246, hc59875705980, hc67440541440, hc79923541460, hc86043379200, hc89797166400, hc93206306088, hc100101349656, hc109852072320, hc144793006986, hc185739509760, hc187904819200, hc236934001600, hc267335823280, hc267559890240, hc338228674560, hc412316860416, hc412826992640, hc507963156480, hc613862896000, hc630527132808, hc696925552640, hc700339814400, hc729293789200, hc735616942080, hc778678892820, hc960308969472, hc1108598538240, hc1155262316544, hc1374389534720, hc1379422699520, hc1430939238400, hc1489946612136, hc1494985210880, hc1628140703040, hc2774226713088, hc3680907895872, hc3793032195840, hc4310263987200, hc4372276707328, hc4980515368257, hc5029943574528, hc5497558138880, hc6220575698364, hc8915496468480, hc8931528990720, hc10360660494080, hc12242761023488, hc15191206972956, hc16095382871040, hc19928648253440, hc20422305251328, hc22192654752000, hc26388279066624, hc28511011841301, hc29274132289536, hc35363102837760, hc39582418599936, hc55452591194112, hc70191538233897, hc71259148800000, hc81946365394944, hc83164126740480, hc85212151152640, hc91952298393600, hc97712781696000, hc105919378513920, hc117096529158144, hc129925248908004, hc131904552566784, hc133162882228224, hc133229885521920, hc177550509637632, hc209869281951744, hc214765471825920, hc222098901073920, hc222177834722430, hc295747153035264, hc326756884021248, hc409018325532672, hc448312691589120, hc496443578122240, hc540135087144960, hc587652529127424, hc610050299166720, hc614008524636160, hc722407875995115, hc772739419668480, hc792232837806330, hc800198418759680, hc935929820938240, hc980270652063744, hc1055531162664960, hc1087364860477440, hc1105707395973120, hc1120220919889920, hc1395237245091840, hc1405158349897728, hc1462388045905920, hc1621532081565765, hc1858822109921280, hc2001518177812480, hc2330850968469504, hc2396524080332800, hc2536461702266880, hc2713388538920960, hc2715066260520960, hc2761775440894419, hc3002203060640478, hc3308317006888960, hc3886027416535040, hc3898520926945280, hc3933425538957312, hc4413710322892800, hc4623786200268800, hc4973516973670400, hc5620633399590912, hc6033413628231680, hc6331418523205632, hc6833506038579200, hc8143322417725440, hc8522424462606336, hc12423363381895410, hc14195863345692672, hc15684330433019904, hc16427498502881280, hc16493770388275200, hc17249952312852480, hc18073449209528320, hc19489981433118720, hc23106808066427445, hc23792090034995200, hc23954406999326720, hc25555921115545600, hc27601819468754742, hc32258414293811200, hc35474852360038230, hc57257340265486083, hc183089714184585216, hc214891118688935046, hc271378608774268122, hc320181360830447616, hc349416588935730294, hc550281992827935690, hc1980693909658927104, hc2643219943278512508, hc2684826103346941344, hc2689770121462877556, hc2831080909603990788, hc7259578751766233088, hc10813606699223482368, hc13590309668106939012, hc13622728406306716590, hc19184506812428688972, hc20759000053211725824, hc22466010811676917590, hc37843846654435786752, hc45315134683429420584, hc51167591379003506688, hc64551116674648964418, hc111110043279541856760, hc115180581311261143488, hc150454640386108882944, hc159273868663686972486, hc199146501095052791808, hc211386166218138189276, hc226035490019349823488, hc241379603765569781760, hc466706841456579969024, hc519883373013448291488, hc556510577351399468352, hc675634138915950133248, hc853990947856469458944, hc885058841164368291840, hc970733559726762916788, hc998358482606206402560, hc2394963635452426321920, hc2420585940800907281376, hc3106013390077899571200, hc5143045328774896797624, hc9181233490785627519936, hc13195250325138802999296, hc17476986542514581274624, hc17811103479747506601984, hc23857603299460287800640, hc24254410073431691231232, hc30552928692169876110720, hc32544063083768683954176, hc78062027821912726437888, hc89661147565696312642560, hc97372573570527523409472, hc232587897702560880634368, hc317583577202124033884160, hc351212688070126350407040, hc386494229414889583017984, hc533820844728124914567168, hc758836769068897888370688, hc1040980896549767498170368, hc1085484021087004468236288, hc1124214761355530475982080, hc1473412781267615137923072, hc1959219497099263138136064, hc2595135574654835276906496, hc2669462837739518750097408, hc3141117097047174797180928, hc3204030216388796764629504, hc4008646727298103459184640, hc4466111617263267744546816, hc5318005102279311675359232, hc5616397022982901132492800, hc6135381722027002736148480, hc6241321030046269931126784, hc8147383757238108152001024, hc8678761306146871317626880, hc18509923799139310241430528, hc22873641681653344015220736, hc37614955983428286736017408, hc47882674055879078593953792, hc68437079625073690624425984, hc86224866554023277487980544, hc111504684257054615589912576, hc137124839499741555515719680, hc162565313184182392986992640, hc191685508396969163663867904, hc211789432098827307625611264, hc235318674497291143166558208, hc246267862118502559090606080, hc255304824656141351912079360]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 5000 in
lemma certStep12 (D : Derivation ℝ K K) (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0)
    (dt : D t=t) (df : D f=pullJ0 t*h)
    (dh : D h=pullJ0 t*pullK0 t*(h+2/9*f))
    (dg : D g=pullJ1 t*k) (dk : D k=pullJ1 t*pullK1 t*(k+2/9*g)) :
    D (certValue12 t f h g k)=certValue13 t f h g k := by
  have hc0 : D (0:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 0
  have hc1 : D (1:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1
  have hc2 : D (2:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2
  have hc3 : D (3:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3
  have hc4 : D (4:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4
  have hc5 : D (5:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5
  have hc6 : D (6:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6
  have hc7 : D (7:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7
  have hc8 : D (8:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8
  have hc9 : D (9:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9
  have hc10 : D (10:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10
  have hc11 : D (11:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11
  have hc12 : D (12:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12
  have hc13 : D (13:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13
  have hc14 : D (14:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14
  have hc15 : D (15:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15
  have hc16 : D (16:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16
  have hc17 : D (17:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17
  have hc18 : D (18:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18
  have hc19 : D (19:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19
  have hc20 : D (20:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20
  have hc21 : D (21:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21
  have hc22 : D (22:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22
  have hc23 : D (23:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23
  have hc24 : D (24:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 24
  have hc25 : D (25:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25
  have hc26 : D (26:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 26
  have hc27 : D (27:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27
  have hc28 : D (28:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28
  have hc29 : D (29:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29
  have hc30 : D (30:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30
  have hc31 : D (31:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31
  have hc32 : D (32:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32
  have hc33 : D (33:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33
  have hc34 : D (34:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34
  have hc35 : D (35:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35
  have hc36 : D (36:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36
  have hc37 : D (37:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37
  have hc38 : D (38:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38
  have hc39 : D (39:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39
  have hc40 : D (40:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 40
  have hc41 : D (41:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 41
  have hc42 : D (42:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42
  have hc43 : D (43:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 43
  have hc44 : D (44:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 44
  have hc45 : D (45:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45
  have hc46 : D (46:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46
  have hc47 : D (47:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47
  have hc48 : D (48:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48
  have hc49 : D (49:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 49
  have hc50 : D (50:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50
  have hc51 : D (51:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51
  have hc52 : D (52:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 52
  have hc53 : D (53:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 53
  have hc240 : D (240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 240
  have hc260 : D (260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 260
  have hc400 : D (400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 400
  have hc1248 : D (1248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1248
  have hc5230 : D (5230:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5230
  have hc6210 : D (6210:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6210
  have hc14190 : D (14190:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14190
  have hc16384 : D (16384:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16384
  have hc18304 : D (18304:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 18304
  have hc67460 : D (67460:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67460
  have hc89340 : D (89340:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 89340
  have hc177147 : D (177147:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 177147
  have hc183040 : D (183040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 183040
  have hc291260 : D (291260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 291260
  have hc531441 : D (531441:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 531441
  have hc556275 : D (556275:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 556275
  have hc786432 : D (786432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 786432
  have hc847035 : D (847035:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 847035
  have hc1062882 : D (1062882:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1062882
  have hc1317888 : D (1317888:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1317888
  have hc2125712 : D (2125712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2125712
  have hc2848180 : D (2848180:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2848180
  have hc3188646 : D (3188646:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3188646
  have hc3764035 : D (3764035:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3764035
  have hc5343120 : D (5343120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5343120
  have hc6510040 : D (6510040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6510040
  have hc7028736 : D (7028736:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7028736
  have hc14147184 : D (14147184:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14147184
  have hc14817560 : D (14817560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 14817560
  have hc16777216 : D (16777216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16777216
  have hc20127860 : D (20127860:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20127860
  have hc22615320 : D (22615320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 22615320
  have hc27610356 : D (27610356:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 27610356
  have hc28114944 : D (28114944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28114944
  have hc30797580 : D (30797580:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 30797580
  have hc67108864 : D (67108864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 67108864
  have hc78505812 : D (78505812:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 78505812
  have hc84344832 : D (84344832:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 84344832
  have hc102034176 : D (102034176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 102034176
  have hc144999800 : D (144999800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 144999800
  have hc146530260 : D (146530260:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 146530260
  have hc187432960 : D (187432960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 187432960
  have hc208308760 : D (208308760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 208308760
  have hc218103808 : D (218103808:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 218103808
  have hc255182965 : D (255182965:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 255182965
  have hc267583488 : D (267583488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 267583488
  have hc299892736 : D (299892736:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 299892736
  have hc319604085 : D (319604085:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 319604085
  have hc327155712 : D (327155712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 327155712
  have hc407614650 : D (407614650:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 407614650
  have hc497057100 : D (497057100:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 497057100
  have hc647611476 : D (647611476:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 647611476
  have hc805306368 : D (805306368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 805306368
  have hc910548040 : D (910548040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 910548040
  have hc1514246085 : D (1514246085:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1514246085
  have hc2021741180 : D (2021741180:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2021741180
  have hc2524062312 : D (2524062312:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2524062312
  have hc2605633030 : D (2605633030:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2605633030
  have hc3006487296 : D (3006487296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3006487296
  have hc3615888180 : D (3615888180:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3615888180
  have hc3795711520 : D (3795711520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3795711520
  have hc4766925420 : D (4766925420:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4766925420
  have hc5070538670 : D (5070538670:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5070538670
  have hc7308456760 : D (7308456760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7308456760
  have hc8907765726 : D (8907765726:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 8907765726
  have hc9974656494 : D (9974656494:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9974656494
  have hc10039576180 : D (10039576180:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10039576180
  have hc12844007424 : D (12844007424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12844007424
  have hc25467998045 : D (25467998045:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25467998045
  have hc35536690980 : D (35536690980:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 35536690980
  have hc42668394925 : D (42668394925:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42668394925
  have hc45626809860 : D (45626809860:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45626809860
  have hc46523946660 : D (46523946660:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46523946660
  have hc68719476736 : D (68719476736:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 68719476736
  have hc73609917900 : D (73609917900:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 73609917900
  have hc76967107533 : D (76967107533:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 76967107533
  have hc81196241045 : D (81196241045:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 81196241045
  have hc115010832600 : D (115010832600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 115010832600
  have hc123090317175 : D (123090317175:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 123090317175
  have hc125375873024 : D (125375873024:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 125375873024
  have hc171798691840 : D (171798691840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 171798691840
  have hc182194152960 : D (182194152960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 182194152960
  have hc241758533740 : D (241758533740:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 241758533740
  have hc255001632858 : D (255001632858:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 255001632858
  have hc257355831080 : D (257355831080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 257355831080
  have hc394979845410 : D (394979845410:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 394979845410
  have hc499319240420 : D (499319240420:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 499319240420
  have hc499835692638 : D (499835692638:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 499835692638
  have hc673347964266 : D (673347964266:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 673347964266
  have hc685370316032 : D (685370316032:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 685370316032
  have hc912960275478 : D (912960275478:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 912960275478
  have hc993070323216 : D (993070323216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 993070323216
  have hc1125007055200 : D (1125007055200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1125007055200
  have hc1241786329236 : D (1241786329236:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1241786329236
  have hc1395597840720 : D (1395597840720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1395597840720
  have hc1653562408960 : D (1653562408960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1653562408960
  have hc1905945403520 : D (1905945403520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1905945403520
  have hc2116463123664 : D (2116463123664:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2116463123664
  have hc2159005164800 : D (2159005164800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2159005164800
  have hc2228970586112 : D (2228970586112:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2228970586112
  have hc2365366884320 : D (2365366884320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2365366884320
  have hc2705829396480 : D (2705829396480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2705829396480
  have hc3190271119542 : D (3190271119542:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3190271119542
  have hc3298534883328 : D (3298534883328:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3298534883328
  have hc3984212713600 : D (3984212713600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3984212713600
  have hc4041326122464 : D (4041326122464:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4041326122464
  have hc4143868805120 : D (4143868805120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4143868805120
  have hc4988503111680 : D (4988503111680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4988503111680
  have hc6018041905152 : D (6018041905152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6018041905152
  have hc6098206870080 : D (6098206870080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6098206870080
  have hc6270253516608 : D (6270253516608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6270253516608
  have hc6862660196480 : D (6862660196480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6862660196480
  have hc6869263319040 : D (6869263319040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6869263319040
  have hc10682561986560 : D (10682561986560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10682561986560
  have hc11200141230080 : D (11200141230080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11200141230080
  have hc11939767910400 : D (11939767910400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11939767910400
  have hc15725955645440 : D (15725955645440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15725955645440
  have hc19038085333760 : D (19038085333760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19038085333760
  have hc20406547251200 : D (20406547251200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 20406547251200
  have hc21990232555520 : D (21990232555520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21990232555520
  have hc23475169877760 : D (23475169877760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23475169877760
  have hc29392544825280 : D (29392544825280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 29392544825280
  have hc31074247732992 : D (31074247732992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31074247732992
  have hc32897775169536 : D (32897775169536:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 32897775169536
  have hc34698331736640 : D (34698331736640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34698331736640
  have hc42945377992704 : D (42945377992704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 42945377992704
  have hc46338643093760 : D (46338643093760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46338643093760
  have hc47980684298484 : D (47980684298484:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47980684298484
  have hc63420617067459 : D (63420617067459:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 63420617067459
  have hc70145405878272 : D (70145405878272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70145405878272
  have hc87960930222080 : D (87960930222080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 87960930222080
  have hc106990588133376 : D (106990588133376:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 106990588133376
  have hc115564362067200 : D (115564362067200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 115564362067200
  have hc123714377752320 : D (123714377752320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 123714377752320
  have hc217750912358400 : D (217750912358400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 217750912358400
  have hc248755750174720 : D (248755750174720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 248755750174720
  have hc256594821442560 : D (256594821442560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 256594821442560
  have hc278159840772096 : D (278159840772096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 278159840772096
  have hc309204805222400 : D (309204805222400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 309204805222400
  have hc346346162749440 : D (346346162749440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 346346162749440
  have hc362782421551281 : D (362782421551281:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 362782421551281
  have hc375041980477440 : D (375041980477440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 375041980477440
  have hc422212465065984 : D (422212465065984:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 422212465065984
  have hc488469057970176 : D (488469057970176:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 488469057970176
  have hc512762975354880 : D (512762975354880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 512762975354880
  have hc554153860399104 : D (554153860399104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 554153860399104
  have hc582228429263892 : D (582228429263892:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 582228429263892
  have hc1140079599750816 : D (1140079599750816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1140079599750816
  have hc1231683713892522 : D (1231683713892522:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1231683713892522
  have hc1312953043251200 : D (1312953043251200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1312953043251200
  have hc1473345581219840 : D (1473345581219840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1473345581219840
  have hc1491563891183616 : D (1491563891183616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1491563891183616
  have hc1522340954726400 : D (1522340954726400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1522340954726400
  have hc1716483976335360 : D (1716483976335360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1716483976335360
  have hc1938098857328640 : D (1938098857328640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1938098857328640
  have hc2007975164313600 : D (2007975164313600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2007975164313600
  have hc2054158303625216 : D (2054158303625216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2054158303625216
  have hc2190272612474880 : D (2190272612474880:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2190272612474880
  have hc2530251133419520 : D (2530251133419520:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2530251133419520
  have hc2726503724875776 : D (2726503724875776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2726503724875776
  have hc2807276814467072 : D (2807276814467072:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2807276814467072
  have hc3044509758111744 : D (3044509758111744:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3044509758111744
  have hc3366979482157056 : D (3366979482157056:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3366979482157056
  have hc5964304980377600 : D (5964304980377600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5964304980377600
  have hc6234952973771448 : D (6234952973771448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6234952973771448
  have hc6259117309296640 : D (6259117309296640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6259117309296640
  have hc7069109489500160 : D (7069109489500160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7069109489500160
  have hc7072058789855232 : D (7072058789855232:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7072058789855232
  have hc7815504927522816 : D (7815504927522816:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7815504927522816
  have hc7955007419645952 : D (7955007419645952:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7955007419645952
  have hc9314181356584960 : D (9314181356584960:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9314181356584960
  have hc9593686584524800 : D (9593686584524800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9593686584524800
  have hc9885610049217696 : D (9885610049217696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9885610049217696
  have hc10304202684579840 : D (10304202684579840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10304202684579840
  have hc10392957634805760 : D (10392957634805760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10392957634805760
  have hc10643879109467646 : D (10643879109467646:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10643879109467646
  have hc10906014899503104 : D (10906014899503104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10906014899503104
  have hc10938943474237440 : D (10938943474237440:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10938943474237440
  have hc11299887157084160 : D (11299887157084160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11299887157084160
  have hc11528379417231360 : D (11528379417231360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11528379417231360
  have hc11940276008386560 : D (11940276008386560:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 11940276008386560
  have hc12610356170342400 : D (12610356170342400:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12610356170342400
  have hc13351672357060608 : D (13351672357060608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13351672357060608
  have hc17421236864286720 : D (17421236864286720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17421236864286720
  have hc17802229809414144 : D (17802229809414144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17802229809414144
  have hc23046506469017748 : D (23046506469017748:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23046506469017748
  have hc23446514782568448 : D (23446514782568448:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 23446514782568448
  have hc28606682103808000 : D (28606682103808000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28606682103808000
  have hc33956598166323200 : D (33956598166323200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33956598166323200
  have hc34099892846592000 : D (34099892846592000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 34099892846592000
  have hc37345103563456512 : D (37345103563456512:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 37345103563456512
  have hc39444879318712320 : D (39444879318712320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 39444879318712320
  have hc46689691679358576 : D (46689691679358576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46689691679358576
  have hc55666899324764160 : D (55666899324764160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55666899324764160
  have hc55681583718400000 : D (55681583718400000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 55681583718400000
  have hc56178893253509120 : D (56178893253509120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 56178893253509120
  have hc72002743010590720 : D (72002743010590720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 72002743010590720
  have hc72569438656266240 : D (72569438656266240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 72569438656266240
  have hc77489914257294336 : D (77489914257294336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 77489914257294336
  have hc77743404099829760 : D (77743404099829760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 77743404099829760
  have hc90338555666104320 : D (90338555666104320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 90338555666104320
  have hc91518799676702720 : D (91518799676702720:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 91518799676702720
  have hc98599598574010368 : D (98599598574010368:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 98599598574010368
  have hc101088487444316160 : D (101088487444316160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 101088487444316160
  have hc104037404523888640 : D (104037404523888640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 104037404523888640
  have hc104400491999395840 : D (104400491999395840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 104400491999395840
  have hc123022157008601088 : D (123022157008601088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 123022157008601088
  have hc130872178794037248 : D (130872178794037248:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 130872178794037248
  have hc134749287094419456 : D (134749287094419456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 134749287094419456
  have hc140411521821478572 : D (140411521821478572:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 140411521821478572
  have hc146136468389363712 : D (146136468389363712:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 146136468389363712
  have hc153462765099417600 : D (153462765099417600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 153462765099417600
  have hc172158304958171586 : D (172158304958171586:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 172158304958171586
  have hc184129371148124160 : D (184129371148124160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 184129371148124160
  have hc200307741221191680 : D (200307741221191680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 200307741221191680
  have hc287641604959764480 : D (287641604959764480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 287641604959764480
  have hc297534624471449600 : D (297534624471449600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 297534624471449600
  have hc328916053247578488 : D (328916053247578488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 328916053247578488
  have hc330932779254546432 : D (330932779254546432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 330932779254546432
  have hc375144236521095168 : D (375144236521095168:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 375144236521095168
  have hc381840356143005696 : D (381840356143005696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 381840356143005696
  have hc405111235390996480 : D (405111235390996480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 405111235390996480
  have hc427261878515793920 : D (427261878515793920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 427261878515793920
  have hc435710430585815040 : D (435710430585815040:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 435710430585815040
  have hc435919323765145600 : D (435919323765145600:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 435919323765145600
  have hc494031152621813760 : D (494031152621813760:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 494031152621813760
  have hc523488715176148992 : D (523488715176148992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 523488715176148992
  have hc525069286763397120 : D (525069286763397120:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 525069286763397120
  have hc648648859104506814 : D (648648859104506814:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 648648859104506814
  have hc735435747425906289 : D (735435747425906289:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 735435747425906289
  have hc739712832886538240 : D (739712832886538240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 739712832886538240
  have hc743934248280391680 : D (743934248280391680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 743934248280391680
  have hc850958933672591360 : D (850958933672591360:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 850958933672591360
  have hc854507030851878912 : D (854507030851878912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 854507030851878912
  have hc1022931569003724800 : D (1022931569003724800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1022931569003724800
  have hc1083963663628369920 : D (1083963663628369920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1083963663628369920
  have hc2458879626860518149 : D (2458879626860518149:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2458879626860518149
  have hc3822864060669750756 : D (3822864060669750756:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3822864060669750756
  have hc5868449799207911424 : D (5868449799207911424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5868449799207911424
  have hc6984058958346166524 : D (6984058958346166524:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 6984058958346166524
  have hc7931815598021935104 : D (7931815598021935104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7931815598021935104
  have hc28863311316033432726 : D (28863311316033432726:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28863311316033432726
  have hc31568097863618595774 : D (31568097863618595774:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 31568097863618595774
  have hc33390676555289827302 : D (33390676555289827302:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33390676555289827302
  have hc36652394460773218086 : D (36652394460773218086:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36652394460773218086
  have hc51671580275562774528 : D (51671580275562774528:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51671580275562774528
  have hc177351030865731683310 : D (177351030865731683310:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 177351030865731683310
  have hc241189443171783772920 : D (241189443171783772920:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 241189443171783772920
  have hc259891031802806009856 : D (259891031802806009856:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 259891031802806009856
  have hc283150443610309339854 : D (283150443610309339854:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 283150443610309339854
  have hc295753073668447377096 : D (295753073668447377096:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 295753073668447377096
  have hc369712218602842619904 : D (369712218602842619904:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 369712218602842619904
  have hc1031587899490858696704 : D (1031587899490858696704:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1031587899490858696704
  have hc1040049054451587860316 : D (1040049054451587860316:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1040049054451587860316
  have hc1176510143485083517236 : D (1176510143485083517236:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1176510143485083517236
  have hc1413886736152362221568 : D (1413886736152362221568:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1413886736152362221568
  have hc2046928717281602496564 : D (2046928717281602496564:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2046928717281602496564
  have hc2359537370478799503948 : D (2359537370478799503948:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2359537370478799503948
  have hc2582030963527391379456 : D (2582030963527391379456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2582030963527391379456
  have hc3814090500170550255336 : D (3814090500170550255336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3814090500170550255336
  have hc5057927551514960109390 : D (5057927551514960109390:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5057927551514960109390
  have hc10017326596460365155456 : D (10017326596460365155456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10017326596460365155456
  have hc10552223577652992147456 : D (10552223577652992147456:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10552223577652992147456
  have hc12276755172065102739768 : D (12276755172065102739768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12276755172065102739768
  have hc12573509985916938092544 : D (12573509985916938092544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12573509985916938092544
  have hc16950432728672816960214 : D (16950432728672816960214:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 16950432728672816960214
  have hc17750335228995316584732 : D (17750335228995316584732:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 17750335228995316584732
  have hc19323549733560685088256 : D (19323549733560685088256:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19323549733560685088256
  have hc21605245600337892016128 : D (21605245600337892016128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 21605245600337892016128
  have hc25487337114355199311872 : D (25487337114355199311872:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 25487337114355199311872
  have hc33467095865886014177280 : D (33467095865886014177280:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 33467095865886014177280
  have hc45654224629268453469696 : D (45654224629268453469696:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45654224629268453469696
  have hc45851015509721430884352 : D (45851015509721430884352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 45851015509721430884352
  have hc48290967515223048585216 : D (48290967515223048585216:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 48290967515223048585216
  have hc64159422330278573198640 : D (64159422330278573198640:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 64159422330278573198640
  have hc86255847140914470261504 : D (86255847140914470261504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 86255847140914470261504
  have hc96104326594870042656768 : D (96104326594870042656768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 96104326594870042656768
  have hc106119382485434094214956 : D (106119382485434094214956:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 106119382485434094214956
  have hc112821164297850201096192 : D (112821164297850201096192:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 112821164297850201096192
  have hc264507108941149274898432 : D (264507108941149274898432:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 264507108941149274898432
  have hc274151906261533817044992 : D (274151906261533817044992:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 274151906261533817044992
  have hc293856050951369722522944 : D (293856050951369722522944:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 293856050951369722522944
  have hc583220460832929307501776 : D (583220460832929307501776:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 583220460832929307501776
  have hc639235084169413184716800 : D (639235084169413184716800:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 639235084169413184716800
  have hc1059629035731163426062336 : D (1059629035731163426062336:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1059629035731163426062336
  have hc1187026993503213800898240 : D (1187026993503213800898240:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1187026993503213800898240
  have hc1620708491269858066956288 : D (1620708491269858066956288:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1620708491269858066956288
  have hc2332885070443847482343424 : D (2332885070443847482343424:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2332885070443847482343424
  have hc2829701105520283544536272 : D (2829701105520283544536272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2829701105520283544536272
  have hc4250308573226955573884160 : D (4250308573226955573884160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 4250308573226955573884160
  have hc5018307786771490167324672 : D (5018307786771490167324672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 5018307786771490167324672
  have hc10942778861323049584558080 : D (10942778861323049584558080:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 10942778861323049584558080
  have hc12182834797446767966653344 : D (12182834797446767966653344:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 12182834797446767966653344
  have hc13532537259309418153857792 : D (13532537259309418153857792:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 13532537259309418153857792
  have hc38399366923858443215158272 : D (38399366923858443215158272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 38399366923858443215158272
  have hc46756254745083980977964544 : D (46756254745083980977964544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 46756254745083980977964544
  have hc50968659949695864271798272 : D (50968659949695864271798272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 50968659949695864271798272
  have hc51005524297760366395392000 : D (51005524297760366395392000:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 51005524297760366395392000
  have hc93623633824265104011558912 : D (93623633824265104011558912:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 93623633824265104011558912
  have hc97325615597215249186412544 : D (97325615597215249186412544:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 97325615597215249186412544
  have hc130473587451803039302680576 : D (130473587451803039302680576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 130473587451803039302680576
  have hc160541462933400301677204480 : D (160541462933400301677204480:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 160541462933400301677204480
  have hc220779131589010345167931392 : D (220779131589010345167931392:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 220779131589010345167931392
  have hc296361856441106569195683840 : D (296361856441106569195683840:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 296361856441106569195683840
  have hc308109704864403876728537088 : D (308109704864403876728537088:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 308109704864403876728537088
  have hc448771025321699968186785792 : D (448771025321699968186785792:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 448771025321699968186785792
  have hc494500095484560825016831488 : D (494500095484560825016831488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 494500095484560825016831488
  have hc622596316885249831282409472 : D (622596316885249831282409472:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 622596316885249831282409472
  have hc817579709929423879419691008 : D (817579709929423879419691008:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 817579709929423879419691008
  have hc1127931826426372326451838976 : D (1127931826426372326451838976:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1127931826426372326451838976
  have hc1334720944138246622433607680 : D (1334720944138246622433607680:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1334720944138246622433607680
  have hc1337819960798657680345399296 : D (1337819960798657680345399296:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1337819960798657680345399296
  have hc1369326122219759640153048576 : D (1369326122219759640153048576:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1369326122219759640153048576
  have hc1755152133625369810251546624 : D (1755152133625369810251546624:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1755152133625369810251546624
  have hc1952316861858327985331503104 : D (1952316861858327985331503104:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 1952316861858327985331503104
  have hc2398339372902262211576070144 : D (2398339372902262211576070144:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2398339372902262211576070144
  have hc2557877261851539426877636608 : D (2557877261851539426877636608:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2557877261851539426877636608
  have hc2908369967451518339432054784 : D (2908369967451518339432054784:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2908369967451518339432054784
  have hc2997428674031036727948214272 : D (2997428674031036727948214272:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 2997428674031036727948214272
  have hc3131894897029402815164055552 : D (3131894897029402815164055552:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3131894897029402815164055552
  have hc3415015905211495844420994048 : D (3415015905211495844420994048:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3415015905211495844420994048
  have hc3990471111858588391594524672 : D (3990471111858588391594524672:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 3990471111858588391594524672
  have hc7681387838766947014158446592 : D (7681387838766947014158446592:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 7681387838766947014158446592
  have hc9470152605286588804447076352 : D (9470152605286588804447076352:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 9470152605286588804447076352
  have hc15596712738703089680679972864 : D (15596712738703089680679972864:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 15596712738703089680679972864
  have hc19830448438266404083888816128 : D (19830448438266404083888816128:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 19830448438266404083888816128
  have hc28597505800246372995502940160 : D (28597505800246372995502940160:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 28597505800246372995502940160
  have hc36807250493513212886016589824 : D (36807250493513212886016589824:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 36807250493513212886016589824
  have hc47350197182165727003373240320 : D (47350197182165727003373240320:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 47350197182165727003373240320
  have hc59907401821714609133536149504 : D (59907401821714609133536149504:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 59907401821714609133536149504
  have hc70779958624421866836521779200 : D (70779958624421866836521779200:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 70779958624421866836521779200
  have hc85870829472556176351864815616 : D (85870829472556176351864815616:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 85870829472556176351864815616
  have hc95465369729930150270994481152 : D (95465369729930150270994481152:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 95465369729930150270994481152
  have hc109378857303113917247234506752 : D (109378857303113917247234506752:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 109378857303113917247234506752
  have hc116040060518806240687912255488 : D (116040060518806240687912255488:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 116040060518806240687912255488
  have hc124475577383147529927467728896 : D (124475577383147529927467728896:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 124475577383147529927467728896
  have hc126867479610745033696423968768 : D (126867479610745033696423968768:K)=0 := by simpa only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] using D.map_natCast 126867479610745033696423968768
  dsimp [certValue12,certValue13]
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,Derivation.leibniz_pow,
    Derivation.leibniz_div,derivation_ofNat,Derivation.map_natCast,Derivation.map_one_eq_zero,
    smul_eq_mul,nsmul_eq_mul,dt,df,dh,dg,dk,hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hc41, hc42, hc43, hc44, hc45, hc46, hc47, hc48, hc49, hc50, hc51, hc52, hc53, hc240, hc260, hc400, hc1248, hc5230, hc6210, hc14190, hc16384, hc18304, hc67460, hc89340, hc177147, hc183040, hc291260, hc531441, hc556275, hc786432, hc847035, hc1062882, hc1317888, hc2125712, hc2848180, hc3188646, hc3764035, hc5343120, hc6510040, hc7028736, hc14147184, hc14817560, hc16777216, hc20127860, hc22615320, hc27610356, hc28114944, hc30797580, hc67108864, hc78505812, hc84344832, hc102034176, hc144999800, hc146530260, hc187432960, hc208308760, hc218103808, hc255182965, hc267583488, hc299892736, hc319604085, hc327155712, hc407614650, hc497057100, hc647611476, hc805306368, hc910548040, hc1514246085, hc2021741180, hc2524062312, hc2605633030, hc3006487296, hc3615888180, hc3795711520, hc4766925420, hc5070538670, hc7308456760, hc8907765726, hc9974656494, hc10039576180, hc12844007424, hc25467998045, hc35536690980, hc42668394925, hc45626809860, hc46523946660, hc68719476736, hc73609917900, hc76967107533, hc81196241045, hc115010832600, hc123090317175, hc125375873024, hc171798691840, hc182194152960, hc241758533740, hc255001632858, hc257355831080, hc394979845410, hc499319240420, hc499835692638, hc673347964266, hc685370316032, hc912960275478, hc993070323216, hc1125007055200, hc1241786329236, hc1395597840720, hc1653562408960, hc1905945403520, hc2116463123664, hc2159005164800, hc2228970586112, hc2365366884320, hc2705829396480, hc3190271119542, hc3298534883328, hc3984212713600, hc4041326122464, hc4143868805120, hc4988503111680, hc6018041905152, hc6098206870080, hc6270253516608, hc6862660196480, hc6869263319040, hc10682561986560, hc11200141230080, hc11939767910400, hc15725955645440, hc19038085333760, hc20406547251200, hc21990232555520, hc23475169877760, hc29392544825280, hc31074247732992, hc32897775169536, hc34698331736640, hc42945377992704, hc46338643093760, hc47980684298484, hc63420617067459, hc70145405878272, hc87960930222080, hc106990588133376, hc115564362067200, hc123714377752320, hc217750912358400, hc248755750174720, hc256594821442560, hc278159840772096, hc309204805222400, hc346346162749440, hc362782421551281, hc375041980477440, hc422212465065984, hc488469057970176, hc512762975354880, hc554153860399104, hc582228429263892, hc1140079599750816, hc1231683713892522, hc1312953043251200, hc1473345581219840, hc1491563891183616, hc1522340954726400, hc1716483976335360, hc1938098857328640, hc2007975164313600, hc2054158303625216, hc2190272612474880, hc2530251133419520, hc2726503724875776, hc2807276814467072, hc3044509758111744, hc3366979482157056, hc5964304980377600, hc6234952973771448, hc6259117309296640, hc7069109489500160, hc7072058789855232, hc7815504927522816, hc7955007419645952, hc9314181356584960, hc9593686584524800, hc9885610049217696, hc10304202684579840, hc10392957634805760, hc10643879109467646, hc10906014899503104, hc10938943474237440, hc11299887157084160, hc11528379417231360, hc11940276008386560, hc12610356170342400, hc13351672357060608, hc17421236864286720, hc17802229809414144, hc23046506469017748, hc23446514782568448, hc28606682103808000, hc33956598166323200, hc34099892846592000, hc37345103563456512, hc39444879318712320, hc46689691679358576, hc55666899324764160, hc55681583718400000, hc56178893253509120, hc72002743010590720, hc72569438656266240, hc77489914257294336, hc77743404099829760, hc90338555666104320, hc91518799676702720, hc98599598574010368, hc101088487444316160, hc104037404523888640, hc104400491999395840, hc123022157008601088, hc130872178794037248, hc134749287094419456, hc140411521821478572, hc146136468389363712, hc153462765099417600, hc172158304958171586, hc184129371148124160, hc200307741221191680, hc287641604959764480, hc297534624471449600, hc328916053247578488, hc330932779254546432, hc375144236521095168, hc381840356143005696, hc405111235390996480, hc427261878515793920, hc435710430585815040, hc435919323765145600, hc494031152621813760, hc523488715176148992, hc525069286763397120, hc648648859104506814, hc735435747425906289, hc739712832886538240, hc743934248280391680, hc850958933672591360, hc854507030851878912, hc1022931569003724800, hc1083963663628369920, hc2458879626860518149, hc3822864060669750756, hc5868449799207911424, hc6984058958346166524, hc7931815598021935104, hc28863311316033432726, hc31568097863618595774, hc33390676555289827302, hc36652394460773218086, hc51671580275562774528, hc177351030865731683310, hc241189443171783772920, hc259891031802806009856, hc283150443610309339854, hc295753073668447377096, hc369712218602842619904, hc1031587899490858696704, hc1040049054451587860316, hc1176510143485083517236, hc1413886736152362221568, hc2046928717281602496564, hc2359537370478799503948, hc2582030963527391379456, hc3814090500170550255336, hc5057927551514960109390, hc10017326596460365155456, hc10552223577652992147456, hc12276755172065102739768, hc12573509985916938092544, hc16950432728672816960214, hc17750335228995316584732, hc19323549733560685088256, hc21605245600337892016128, hc25487337114355199311872, hc33467095865886014177280, hc45654224629268453469696, hc45851015509721430884352, hc48290967515223048585216, hc64159422330278573198640, hc86255847140914470261504, hc96104326594870042656768, hc106119382485434094214956, hc112821164297850201096192, hc264507108941149274898432, hc274151906261533817044992, hc293856050951369722522944, hc583220460832929307501776, hc639235084169413184716800, hc1059629035731163426062336, hc1187026993503213800898240, hc1620708491269858066956288, hc2332885070443847482343424, hc2829701105520283544536272, hc4250308573226955573884160, hc5018307786771490167324672, hc10942778861323049584558080, hc12182834797446767966653344, hc13532537259309418153857792, hc38399366923858443215158272, hc46756254745083980977964544, hc50968659949695864271798272, hc51005524297760366395392000, hc93623633824265104011558912, hc97325615597215249186412544, hc130473587451803039302680576, hc160541462933400301677204480, hc220779131589010345167931392, hc296361856441106569195683840, hc308109704864403876728537088, hc448771025321699968186785792, hc494500095484560825016831488, hc622596316885249831282409472, hc817579709929423879419691008, hc1127931826426372326451838976, hc1334720944138246622433607680, hc1337819960798657680345399296, hc1369326122219759640153048576, hc1755152133625369810251546624, hc1952316861858327985331503104, hc2398339372902262211576070144, hc2557877261851539426877636608, hc2908369967451518339432054784, hc2997428674031036727948214272, hc3131894897029402815164055552, hc3415015905211495844420994048, hc3990471111858588391594524672, hc7681387838766947014158446592, hc9470152605286588804447076352, hc15596712738703089680679972864, hc19830448438266404083888816128, hc28597505800246372995502940160, hc36807250493513212886016589824, hc47350197182165727003373240320, hc59907401821714609133536149504, hc70779958624421866836521779200, hc85870829472556176351864815616, hc95465369729930150270994481152, hc109378857303113917247234506752, hc116040060518806240687912255488, hc124475577383147529927467728896, hc126867479610745033696423968768]
  dsimp [pullJ0,pullJ1,pullK0,pullK1]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section

def laurentT : LSeries := laurentEmbed X

lemma laurentT_ne_zero : laurentT≠0 := laurentEmbed_nonzero _ X_ne_zero
lemma laurentTheta_t : laurentTheta laurentT=laurentT := laurentTheta_X

lemma laurent_poly_ne (p : PowerSeries ℝ) (hp : constantCoeff p≠0) : laurentEmbed p≠0 := by
  apply laurentEmbed_nonzero
  intro h
  apply hp
  simp [h]

lemma laurent_nonzeros : laurentT+1≠0 ∧ 2*laurentT-1≠0 ∧ 2*laurentT+1≠0 ∧
    4*laurentT+1≠0 ∧ 8*laurentT-1≠0 ∧ 4*laurentT^2+2*laurentT+1≠0 := by
  have h1 := laurent_poly_ne (X+1) (by simp)
  have h2 := laurent_poly_ne (2*X-1) (by norm_num)
  have h3 := laurent_poly_ne (2*X+1) (by simp)
  have h4 := laurent_poly_ne (4*X+1) (by simp)
  have h5 := laurent_poly_ne (8*X-1) (by norm_num)
  have h6 := laurent_poly_ne (4*X^2+2*X+1) (by simp)
  simp only [map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at h1 h2 h3 h4 h5 h6
  exact ⟨h1,h2,h3,h4,h5,h6⟩

lemma laurent_alpha : laurentEmbed alphaPull=laurentT^2/(1-2*laurentT)^3 := by
  have hd : 1-2*laurentT≠0 := by intro h; apply laurent_nonzeros.2.1; linear_combination -h
  apply (eq_div_iff (pow_ne_zero _ hd)).mpr
  have h := congrArg laurentEmbed alphaPull_relation
  simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat, laurentT] using h

lemma laurent_beta : laurentEmbed betaPull =
    laurentT^2*(1+2*laurentT)^2/(1+2*laurentT+4*laurentT^2)^3 := by
  have hA : 1+2*laurentT+4*laurentT^2≠0 := by convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring
  apply (eq_div_iff (pow_ne_zero _ hA)).mpr
  have h := congrArg laurentEmbed betaPull_relation
  simpa only [baseA,map_mul,map_pow,map_add,map_one,map_ofNat, laurentT] using h

lemma laurent_alpha_nonzero : laurentEmbed alphaPull≠0 := by
  rw [laurent_alpha]
  exact div_ne_zero (pow_ne_zero _ laurentT_ne_zero) (pow_ne_zero _ (by
    intro h; apply laurent_nonzeros.2.1; linear_combination -h))
lemma laurent_beta_nonzero : laurentEmbed betaPull≠0 := by
  rw [laurent_beta]
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ laurentT_ne_zero) (pow_ne_zero _ (by simpa [add_comm] using laurent_nonzeros.2.2.1))
  · apply pow_ne_zero
    convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring

lemma laurent_alpha_J : laurentTheta (laurentEmbed alphaPull)/laurentEmbed alphaPull=pullJ0 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  have dc2 : laurentTheta (2:LSeries)=0 := laurentTheta.map_natCast 2
  rw [laurent_alpha]
  simp only [map_sub,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,
    derivation_ofNat,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,laurentTheta_t,dc2]
  unfold pullJ0
  have hd : 1-laurentT*2≠0 := by intro h; apply h2; linear_combination -h
  have h2n : laurentT*2-1≠0 := by simpa [mul_comm] using h2
  have hd0 : 1-2*laurentT≠0 := by simpa [mul_comm] using hd
  field_simp [ht,hd,hd0,h2,h2n]
  ring

lemma laurent_beta_J : laurentTheta (laurentEmbed betaPull)/laurentEmbed betaPull=pullJ1 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  have dc2 : laurentTheta (2:LSeries)=0 := laurentTheta.map_natCast 2
  have dc4 : laurentTheta (4:LSeries)=0 := laurentTheta.map_natCast 4
  rw [laurent_beta]
  simp only [map_add,Derivation.leibniz_div,Derivation.leibniz_pow,Derivation.leibniz,
    derivation_ofNat,Derivation.map_one_eq_zero,smul_eq_mul,nsmul_eq_mul,laurentTheta_t,dc2]
  simp only [dc4]
  unfold pullJ1
  have he : 1+laurentT*2≠0 := by convert h3 using 1 <;> ring
  have hen : laurentT*2+1≠0 := by simpa [mul_comm] using h3
  have hAn : laurentT*(laurentT*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA' : 1+laurentT*2+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  have he0 : 1+2*laurentT≠0 := by simpa [mul_comm] using he
  have hA0 : 1+2*laurentT+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  field_simp [ht,he,he0,hen,hAn,hA',hA0]
  ring

lemma laurent_alpha_K : 27*laurentEmbed alphaPull/(1-27*laurentEmbed alphaPull)=pullK0 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  rw [laurent_alpha]
  unfold pullK0
  have hd : 1-laurentT*2≠0 := by intro h; apply h2; linear_combination -h
  have hn : (1-laurentT*2)^3-27*laurentT^2=-(laurentT+1)^2*(8*laurentT-1) := by ring
  field_simp [hd]
  rw [hn]
  have h8n : laurentT*8-1≠0 := by simpa [mul_comm] using h8
  field_simp [h1,h8,h8n] <;> ring

lemma laurent_beta_K : 27*laurentEmbed betaPull/(1-27*laurentEmbed betaPull)=pullK1 laurentT := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  rw [laurent_beta]
  unfold pullK1
  have hAn : laurentT*(laurentT*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA0 : 1+laurentT*2+laurentT^2*4≠0 := by convert hA using 1 <;> ring
  have hn : (1+laurentT*2+laurentT^2*4)^3-27*laurentT^2*(1+laurentT*2)^2 =
      (laurentT+1)^2*(2*laurentT-1)^2*(4*laurentT+1)^2 := by ring
  field_simp [hA0,hAn]
  rw [hn]
  have h2n : laurentT*2-1≠0 := by simpa [mul_comm] using h2
  have h4n : laurentT*4+1≠0 := by simpa [mul_comm] using h4
  field_simp [h1,h2,h4,h2n,h4n] <;> ring
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section

def branchF (q : PowerSeries ℝ) : LSeries := laurentEmbed (hyperSeries.subst q)
def branchH (q : PowerSeries ℝ) : LSeries := laurentEmbed (hyperTheta.subst q)
lemma alpha_system :
    laurentTheta (branchF alphaPull)=pullJ0 laurentT*branchH alphaPull ∧
    laurentTheta (branchH alphaPull)=pullJ0 laurentT*pullK0 laurentT*(branchH alphaPull+2/9*branchF alphaPull) := by
  have hq : alphaPull≠0 := fun h => laurent_alpha_nonzero (by simp [h])
  simpa only [branchF,branchH,laurent_alpha_J,laurent_alpha_K] using laurent_hyper_system alphaPull alphaPull_constant hq
lemma beta_system :
    laurentTheta (branchF betaPull)=pullJ1 laurentT*branchH betaPull ∧
    laurentTheta (branchH betaPull)=pullJ1 laurentT*pullK1 laurentT*(branchH betaPull+2/9*branchF betaPull) := by
  have hq : betaPull≠0 := fun h => laurent_beta_nonzero (by simp [h])
  simpa only [branchF,branchH,laurent_beta_J,laurent_beta_K] using laurent_hyper_system betaPull betaPull_constant hq
end
end A264946Proof
namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 3000000 in
lemma cert_initial_algebra (t f h g k : K)
    (ht : t≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0) (hA : 4*t^2+2*t+1≠0) :
    finalMultiplier t*certValue0 t f h g k = finalR t+finalFA t*f+finalTA t*h+finalFB t*g+finalTB t*k := by
  dsimp [finalMultiplier,certValue0,finalR,finalFA,finalTA,finalFB,finalTB,betaPolynomial]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,h2,hp2,hA,h2n,hp2n,hAn]
  ring
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section
lemma arraySeries_initial : laurentEmbed arraySeries =
    certValue0 laurentT (branchF alphaPull) (branchH alphaPull) (branchF betaPull) (branchH betaPull) := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have hd : 1-2*laurentT≠0 := by intro h; apply h2; linear_combination -h
  have he : 1+2*laurentT≠0 := by simpa [add_comm] using h3
  have hA' : 1+2*laurentT+4*laurentT^2≠0 := by convert hA using 1 <;> ring
  have hL : finalMultiplier laurentT≠0 := by
    unfold finalMultiplier
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ laurentT_ne_zero)) (pow_ne_zero _ hd)) (pow_ne_zero _ he)) (pow_ne_zero _ hA')
  apply mul_left_cancel₀ hL
  have h := congrArg laurentEmbed arraySeries_hypergeometric
  simp only [map_mul,map_add,map_finalMultiplier,map_finalR,map_finalFA,map_finalTA,map_finalFB,map_finalTB] at h
  rw [show finalMultiplier laurentT*laurentEmbed arraySeries = _ from h]
  exact (cert_initial_algebra _ _ _ _ _ laurentT_ne_zero h2 h3 hA).symm
end
end A264946Proof
namespace A264946Proof
noncomputable section
variable {K : Type*} [CommRing K]
def operatorCoeff0 (t : K) : K := t^3*(t*(t*(t*(91609265018880*t - 110417576951808) + 3090671603712) - 56806686720) - 4768243200)
def operatorCoeff1 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(294020940939264 - 239614227578880*t) - 236016065101824) - 4964684852736) + 714713112576) + 18099336960) - 47358259200) + 15423375744) - 12372030720
def operatorCoeff2 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-11105143357440*t - 56555051433984) + 310339791856512) - 226752321478656) - 20610992490624) + 1071659481600) + 60505758648) + 9315148032) - 38191711056) - 1496502144
def operatorCoeff3 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(793383256064*t + 140218471612416) + 194185672589120) - 133233644595200) - 24880072882368) + 785409342976) - 153487063924) + 75644737248) + 10907119652) + 8150234544
def operatorCoeff4 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(18815186085888*t + 123192049978368) + 94169696894240) - 49862203009664) - 17292367099200) + 286481357056) - 69153523438) + 851243928) + 10566975632) + 85959184
def operatorCoeff5 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(3702545313792*t + 40435942049792) + 35419525771312) - 10486969158464) - 7927330239344) - 95623113760) + 37241142725) - 27950883436) - 4447818035) - 1884544112
def operatorCoeff6 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-6444045878784*t - 299938790400) + 7897490746592) - 353422951520) - 2445797181048) - 130520683568) + 11561805236) + 1521533394) - 570212386) + 177627196
def operatorCoeff7 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-4287864940032*t - 5015404354816) + 26746904416) + 435161849872) - 478199268536) - 56417448904) - 815734984) + 3295190849) + 470507686) + 177177049
def operatorCoeff8 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-1245100703232*t - 1931849137344) - 554251831648) + 118112544640) - 45434995416) - 14502411356) - 392643832) - 547886742) - 27252250) - 33089426
def operatorCoeff9 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-206804831744*t - 382100913472) - 169142325952) + 14591476080) + 4543576456) - 2326368332) + 408184578) - 181650259) - 16242856) - 5331485
def operatorCoeff10 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-20854559232*t - 44686500480) - 25410134496) + 1222312224) + 2687735448) - 7870776) + 122289396) + 36898326) + 1565034) + 1739856
def operatorCoeff11 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-1258222080*t - 3087427200) - 2114305440) + 101406960) + 452474520) + 60146160) + 369540) + 6454515) + 209910) - 53985
def operatorCoeff12 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-41587200*t - 115704000) - 92289600) + 6350400) + 33607800) + 7560900) - 1942650) - 412650) - 10350) - 16650
def operatorCoeff13 (t : K) : K := t*(t*(t*(t*(t*(t*(t*(t*(-576000*t - 1800000) - 1638000) + 162000) + 909000) + 274500) - 111375) - 55125) - 1125) + 1125
end
end A264946Proof
namespace A264946Proof
noncomputable section
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
lemma operator_certificate (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0)
    (h4 : 4*t+1≠0) (h8 : 8*t-1≠0) (hA : 4*t^2+2*t+1≠0) :
  operatorCoeff0 t*certValue0 t f h g k +
    operatorCoeff1 t*certValue1 t f h g k +
    operatorCoeff2 t*certValue2 t f h g k +
    operatorCoeff3 t*certValue3 t f h g k +
    operatorCoeff4 t*certValue4 t f h g k +
    operatorCoeff5 t*certValue5 t f h g k +
    operatorCoeff6 t*certValue6 t f h g k +
    operatorCoeff7 t*certValue7 t f h g k +
    operatorCoeff8 t*certValue8 t f h g k +
    operatorCoeff9 t*certValue9 t f h g k +
    operatorCoeff10 t*certValue10 t f h g k +
    operatorCoeff11 t*certValue11 t f h g k +
    operatorCoeff12 t*certValue12 t f h g k +
    operatorCoeff13 t*certValue13 t f h g k =
  -96768*t*(1032930540*t^6+303677248*t^5+79068360*t^4+3445600*t^3-3224455*t^2+2918400*t+3570848) := by
  dsimp [operatorCoeff0, operatorCoeff1, operatorCoeff2, operatorCoeff3, operatorCoeff4, operatorCoeff5, operatorCoeff6, operatorCoeff7, operatorCoeff8, operatorCoeff9, operatorCoeff10, operatorCoeff11, operatorCoeff12, operatorCoeff13, certValue0, certValue1, certValue2, certValue3, certValue4, certValue5, certValue6, certValue7, certValue8, certValue9, certValue10, certValue11, certValue12, certValue13]
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have h4n : t*4+1≠0 := by simpa [mul_comm] using h4
  have h8n : t*8-1≠0 := by simpa [mul_comm] using h8
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,h4,h8,hA,h2n,hp2n,h4n,h8n,hAn]
  ring
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section
def operatorAction (s : PowerSeries ℝ) : PowerSeries ℝ :=
  operatorCoeff0 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[0]) s +
  operatorCoeff1 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[1]) s +
  operatorCoeff2 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[2]) s +
  operatorCoeff3 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[3]) s +
  operatorCoeff4 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[4]) s +
  operatorCoeff5 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[5]) s +
  operatorCoeff6 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[6]) s +
  operatorCoeff7 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[7]) s +
  operatorCoeff8 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[8]) s +
  operatorCoeff9 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[9]) s +
  operatorCoeff10 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[10]) s +
  operatorCoeff11 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[11]) s +
  operatorCoeff12 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[12]) s +
  operatorCoeff13 X*((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[13]) s
lemma laurentTheta_iter (p : PowerSeries ℝ) (j : ℕ) :
    (laurentTheta : LSeries → LSeries)^[j] (laurentEmbed p)=laurentEmbed ((thetaPS : PowerSeries ℝ → PowerSeries ℝ)^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,laurentTheta_embed]

set_option maxHeartbeats 2000000 in
lemma arraySeries_operator : operatorAction arraySeries =
    -96768*X*(1032930540*X^6+303677248*X^5+79068360*X^4+3445600*X^3-3224455*X^2+2918400*X+3570848) := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have ht := laurentT_ne_zero
  let f := branchF alphaPull
  let h := branchH alphaPull
  let g := branchF betaPull
  let k := branchH betaPull
  have df : laurentTheta f=pullJ0 laurentT*h := alpha_system.1
  have dh : laurentTheta h=pullJ0 laurentT*pullK0 laurentT*(h+2/9*f) := alpha_system.2
  have dg : laurentTheta g=pullJ1 laurentT*k := beta_system.1
  have dk : laurentTheta k=pullJ1 laurentT*pullK1 laurentT*(k+2/9*g) := beta_system.2
  have v0 : (laurentTheta : LSeries → LSeries)^[0] (laurentEmbed arraySeries)=certValue0 laurentT f h g k := arraySeries_initial
  have v1 : (laurentTheta : LSeries → LSeries)^[1] (laurentEmbed arraySeries)=certValue1 laurentT f h g k := by
    rw [show 1=0+1 from rfl,Function.iterate_succ_apply',v0]
    exact certStep0 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v2 : (laurentTheta : LSeries → LSeries)^[2] (laurentEmbed arraySeries)=certValue2 laurentT f h g k := by
    rw [show 2=1+1 from rfl,Function.iterate_succ_apply',v1]
    exact certStep1 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v3 : (laurentTheta : LSeries → LSeries)^[3] (laurentEmbed arraySeries)=certValue3 laurentT f h g k := by
    rw [show 3=2+1 from rfl,Function.iterate_succ_apply',v2]
    exact certStep2 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v4 : (laurentTheta : LSeries → LSeries)^[4] (laurentEmbed arraySeries)=certValue4 laurentT f h g k := by
    rw [show 4=3+1 from rfl,Function.iterate_succ_apply',v3]
    exact certStep3 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v5 : (laurentTheta : LSeries → LSeries)^[5] (laurentEmbed arraySeries)=certValue5 laurentT f h g k := by
    rw [show 5=4+1 from rfl,Function.iterate_succ_apply',v4]
    exact certStep4 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v6 : (laurentTheta : LSeries → LSeries)^[6] (laurentEmbed arraySeries)=certValue6 laurentT f h g k := by
    rw [show 6=5+1 from rfl,Function.iterate_succ_apply',v5]
    exact certStep5 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v7 : (laurentTheta : LSeries → LSeries)^[7] (laurentEmbed arraySeries)=certValue7 laurentT f h g k := by
    rw [show 7=6+1 from rfl,Function.iterate_succ_apply',v6]
    exact certStep6 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v8 : (laurentTheta : LSeries → LSeries)^[8] (laurentEmbed arraySeries)=certValue8 laurentT f h g k := by
    rw [show 8=7+1 from rfl,Function.iterate_succ_apply',v7]
    exact certStep7 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v9 : (laurentTheta : LSeries → LSeries)^[9] (laurentEmbed arraySeries)=certValue9 laurentT f h g k := by
    rw [show 9=8+1 from rfl,Function.iterate_succ_apply',v8]
    exact certStep8 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v10 : (laurentTheta : LSeries → LSeries)^[10] (laurentEmbed arraySeries)=certValue10 laurentT f h g k := by
    rw [show 10=9+1 from rfl,Function.iterate_succ_apply',v9]
    exact certStep9 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v11 : (laurentTheta : LSeries → LSeries)^[11] (laurentEmbed arraySeries)=certValue11 laurentT f h g k := by
    rw [show 11=10+1 from rfl,Function.iterate_succ_apply',v10]
    exact certStep10 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v12 : (laurentTheta : LSeries → LSeries)^[12] (laurentEmbed arraySeries)=certValue12 laurentT f h g k := by
    rw [show 12=11+1 from rfl,Function.iterate_succ_apply',v11]
    exact certStep11 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have v13 : (laurentTheta : LSeries → LSeries)^[13] (laurentEmbed arraySeries)=certValue13 laurentT f h g k := by
    rw [show 13=12+1 from rfl,Function.iterate_succ_apply',v12]
    exact certStep12 laurentTheta laurentT f h g k ht h1 h2 h3 h4 h8 hA laurentTheta_t df dh dg dk
  have hc := operator_certificate laurentT f h g k ht h1 h2 h3 h4 h8 hA
  rw [←v0,←v1,←v2,←v3,←v4,←v5,←v6,←v7,←v8,←v9,←v10,←v11,←v12,←v13] at hc
  simp only [laurentTheta_iter] at hc
  apply laurentEmbed_injective
  simpa only [operatorAction,operatorCoeff0,operatorCoeff1,operatorCoeff2,operatorCoeff3,operatorCoeff4,operatorCoeff5,operatorCoeff6,operatorCoeff7,operatorCoeff8,operatorCoeff9,operatorCoeff10,operatorCoeff11,operatorCoeff12,operatorCoeff13,map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,laurentT] using hc
end
end A264946Proof
namespace A264946Proof
open PowerSeries Finset
noncomputable section

def AbsCoeffLE (p q : PowerSeries ℝ) : Prop := ∀ n, |coeff n p| ≤ coeff n q
lemma AbsCoeffLE.nonneg {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (n : ℕ) : 0≤coeff n q := (abs_nonneg _).trans (h n)
lemma AbsCoeffLE.mul {p q r s : PowerSeries ℝ} (h : AbsCoeffLE p q) (g : AbsCoeffLE r s) : AbsCoeffLE (p*r) (q*s) := by
  intro n
  simp only [coeff_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun ij _ => by
    rw [abs_mul]
    exact mul_le_mul (h ij.1) (g ij.2) (abs_nonneg _) (h.nonneg _)))
lemma AbsCoeffLE.one : AbsCoeffLE (1:PowerSeries ℝ) 1 := by
  intro n
  simp only [coeff_one]
  split_ifs <;> norm_num
lemma AbsCoeffLE.pow {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (m : ℕ) : AbsCoeffLE (p^m) (q^m) := by
  induction m with
  | zero => simpa using AbsCoeffLE.one
  | succ m ih => simpa only [pow_succ] using ih.mul h
lemma AbsCoeffLE.subst {p q r s : PowerSeries ℝ} (h : AbsCoeffLE p q) (g : AbsCoeffLE r s)
    (hr : constantCoeff r=0) (hs : constantCoeff s=0) : AbsCoeffLE (p.subst r) (q.subst s) := by
  intro n
  rw [coeff_subst_range _ _ hr,coeff_subst_range _ _ hs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _ => by
    rw [abs_mul]
    exact mul_le_mul (h m) (g.pow m n) (abs_nonneg _) (h.nonneg _)))

lemma coeff_mul_range (p q : PowerSeries ℝ) (n : ℕ) :
    coeff n (p*q)=∑ k ∈ range (n+1), coeff k p*coeff (n-k) q := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma coeff_inverse_geometric (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (PowerSeries.mk (fun _ : ℕ => (1:ℝ))).subst q = (1-q)⁻¹ := by
  have hh : (1-(X:PowerSeries ℝ))*(PowerSeries.mk (fun _ : ℕ => (1:ℝ)))=(1:PowerSeries ℝ) := by
    ext n
    cases n <;> simp [sub_mul, coeff_succ_X_mul, coeff_C]
  have h := congrArg (fun p : PowerSeries ℝ => p.subst q) hh
  have hq' := HasSubst.of_constantCoeff_zero hq
  have hone : (1:PowerSeries ℝ).subst q=1 := by rw [←coe_substAlgHom hq',map_one]
  rw [subst_mul hq',subst_sub hq',hone,subst_X hq'] at h
  calc
    _ = (1-q)⁻¹*((1-q)*(PowerSeries.mk (fun _ : ℕ => (1:ℝ))).subst q) := by
      rw [←mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hq]),one_mul]
    _ = _ := by rw [h,mul_one]

lemma geometric_subst_majorant (p q : PowerSeries ℝ) (hq : constantCoeff q=0)
    (C : ℝ) (hC : 0≤C) (hp : ∀ m, |coeff m p|≤C)
    (hqn : ∀ n, 0≤coeff n q) :
    AbsCoeffLE (p.subst q) (PowerSeries.C C*(1-q)⁻¹) := by
  have hqq : AbsCoeffLE q q := fun n => by rw [abs_of_nonneg (hqn n)]
  have h := AbsCoeffLE.subst (p:=p) (q:=PowerSeries.mk (fun _ => C)) (by simpa [AbsCoeffLE] using hp) hqq hq hq
  have he : PowerSeries.mk (fun _ : ℕ => C) = PowerSeries.C C*PowerSeries.mk (fun _ : ℕ => (1:ℝ)) := by ext n; simp
  rw [he,subst_mul (HasSubst.of_constantCoeff_zero hq),subst_C,coeff_inverse_geometric q hq] at h
  exact h
end
end A264946Proof
