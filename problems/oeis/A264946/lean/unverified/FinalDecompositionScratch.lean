import Mathlib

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
namespace A264946Proof
open PowerSeries Finset
noncomputable section

lemma inverse_coefficient_bound (p : PowerSeries ℝ) (hp : constantCoeff p=0)
    (hb : ∀ n, ∑ k ∈ Finset.range (n+1), |coeff (k+1) p|/(7:ℝ)^(k+1) ≤ 1) :
    ∀ n, |coeff n ((1-p)⁻¹)|≤(7:ℝ)^n := by
  have hi := PowerSeries.mul_inv_cancel (1-p) (by simp [hp])
  have he : (1-p)⁻¹=1+p*(1-p)⁻¹ := by linear_combination hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,hp]
    | succ n =>
      have hn := congrArg (coeff (n+1)) he
      rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_mul_range,Finset.sum_range_succ'] at hn
      simp only [coeff_zero_eq_constantCoeff_apply,hp,zero_mul,add_zero] at hn
      rw [hn]
      calc
        |∑ k ∈ range (n+1), coeff (k+1) p*coeff (n+1-(k+1)) ((1-p)⁻¹)|
            ≤ ∑ k ∈ range (n+1), |coeff (k+1) p| *(7:ℝ)^(n+1-(k+1)) := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro k hk
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _)
        _ = (7:ℝ)^(n+1)*(∑ k ∈ range (n+1), |coeff (k+1) p|/(7:ℝ)^(k+1)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          have hkn : k+1≤n+1 := by simpa using Finset.mem_range.mp hk
          rw [pow_sub₀ 7 (by norm_num) hkn]
          ring
        _ ≤ (7:ℝ)^(n+1) := by simpa using mul_le_mul_of_nonneg_left (hb n) (by positivity : 0≤(7:ℝ)^(n+1))

def betaMajorPolynomial : Polynomial ℝ :=
    27*Polynomial.X^2+78*Polynomial.X^3+216*Polynomial.X^4+432*Polynomial.X^5+
      240*Polynomial.X^6+864*Polynomial.X^7+512*Polynomial.X^9

def betaMajorP : PowerSeries ℝ := C 27*X^2+C 78*X^3+C 216*X^4+C 432*X^5+C 240*X^6+C 864*X^7+C 512*X^9

lemma betaMajor_budget (n : ℕ) :
    ∑ k ∈ range (n+1), |coeff (k+1) betaMajorP|/(7:ℝ)^(k+1) ≤ 1 := by
  have hc (k : ℕ) : |coeff (k+1) betaMajorP|/(7:ℝ)^(k+1) =
      (if k=1 then 27/7^2 else 0)+(if k=2 then 78/7^3 else 0)+
      (if k=3 then 216/7^4 else 0)+(if k=4 then 432/7^5 else 0)+
      (if k=5 then 240/7^6 else 0)+(if k=6 then 864/7^7 else 0)+(if k=8 then 512/7^9 else 0) := by
    rcases lt_or_ge k 9 with hk|hk
    · interval_cases k <;> (simp only [betaMajorP,map_add,coeff_C_mul,coeff_X_pow]; norm_num)
    · have h2 : k+1≠2 := by omega
      have h3 : k+1≠3 := by omega
      have h4 : k+1≠4 := by omega
      have h5 : k+1≠5 := by omega
      have h6 : k+1≠6 := by omega
      have h7 : k+1≠7 := by omega
      have h9 : k+1≠9 := by omega
      simp only [betaMajorP,map_add,coeff_C_mul,coeff_X_pow]
      simp [h2,h3,h4,h5,h6,h7,h9,show k≠1 by omega,show k≠2 by omega,show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega,show k≠8 by omega]
  simp_rw [hc,Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num

lemma betaMajor_inverse_bound (n : ℕ) : |coeff n ((1-betaMajorP)⁻¹)|≤(7:ℝ)^n :=
  inverse_coefficient_bound betaMajorP (by simp [betaMajorP,betaMajorPolynomial]) betaMajor_budget n
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section

def CoeffNonneg (p : PowerSeries ℝ) : Prop := ∀ n, 0≤coeff n p
lemma CoeffNonneg.absLE {p : PowerSeries ℝ} (hp : CoeffNonneg p) : AbsCoeffLE p p :=
  fun n => le_of_eq (abs_of_nonneg (hp n))
lemma CoeffNonneg.mul {p q : PowerSeries ℝ} (hp : CoeffNonneg p) (hq : CoeffNonneg q) : CoeffNonneg (p*q) :=
  (hp.absLE.mul hq.absLE).nonneg
lemma CoeffNonneg.pow {p : PowerSeries ℝ} (hp : CoeffNonneg p) (k : ℕ) : CoeffNonneg (p^k) :=
  (hp.absLE.pow k).nonneg
lemma CoeffNonneg.inv_one_sub {p : PowerSeries ℝ} (hp : CoeffNonneg p) (hp0 : constantCoeff p=0) : CoeffNonneg (1-p)⁻¹ := by
  rw [←coeff_inverse_geometric p hp0]
  intro n
  rw [coeff_subst_range _ _ hp0]
  apply Finset.sum_nonneg
  intro k hk
  simp only [coeff_mk,one_mul]
  exact hp.pow k n

lemma scaled_subst_majorant (p q b : PowerSeries ℝ) (hq : constantCoeff q=0) (hb : constantCoeff b=0)
    (hqb : AbsCoeffLE q b) (C : ℝ) (hC : 0≤C)
    (hp : ∀ m, |coeff m p|≤C*(27:ℝ)^m) :
    AbsCoeffLE (p.subst q) (PowerSeries.C C*(1-PowerSeries.C 27*b)⁻¹) := by
  have hb27 : constantCoeff (PowerSeries.C 27*b)=0 := by simp [hb]
  intro n
  rw [coeff_C_mul,←coeff_inverse_geometric _ hb27,coeff_subst_range _ _ hq,coeff_subst_range _ _ hb27,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [abs_mul]
  calc
    _ ≤ (C*(27:ℝ)^m)*coeff n (b^m) :=
      mul_le_mul (hp m) (hqb.pow m n) (abs_nonneg _) (by positivity)
    _ = C*(coeff m (mk (fun _ : ℕ => (1:ℝ)))*coeff n ((PowerSeries.C 27*b)^m)) := by
      rw [mul_pow,←map_pow,coeff_C_mul,coeff_mk]
      ring
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section

def betaSigned : PowerSeries ℝ := 1-C 2*X-C 8*X^2+C 16*X^3+C 16*X^4-C 32*X^5
def betaAbsolute : PowerSeries ℝ := 1+C 2*X+C 8*X^2+C 16*X^3+C 16*X^4+C 32*X^5
def cubeD : PowerSeries ℝ := 1-C 8*X^3
def betaMajor : PowerSeries ℝ := X^2*betaAbsolute*(cubeD⁻¹)^3

lemma betaSigned_abs : AbsCoeffLE betaSigned betaAbsolute := by
  intro n
  by_cases hn : n≤5
  · interval_cases n <;> (simp only [betaSigned,betaAbsolute,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]; norm_num)
  · have h0 : n≠0 := by omega
    have h1 : n≠1 := by omega
    have h2 : n≠2 := by omega
    have h3 : n≠3 := by omega
    have h4 : n≠4 := by omega
    have h5 : n≠5 := by omega
    simp only [betaSigned,betaAbsolute,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X]
    simp [h0,h1,h2,h3,h4,h5]

lemma cubeD_constant : constantCoeff cubeD=1 := by simp [cubeD]
lemma cubeD_inverse_nonneg : CoeffNonneg (cubeD⁻¹) := by
  apply CoeffNonneg.inv_one_sub
  · intro n
    simp only [coeff_C_mul,coeff_X_pow]
    split_ifs <;> norm_num
  · simp

lemma betaPull_signed : betaPull=X^2*betaSigned*(cubeD⁻¹)^3 := by
  have hA : baseA≠0 := by intro h; have hc:=congrArg constantCoeff h; norm_num [baseA] at hc
  have hbase : baseA*(1-2*X)=cubeD := by simp only [baseA,cubeD,map_ofNat]; ring
  have hInv : baseA⁻¹=(1-2*X)*cubeD⁻¹ := by
    apply mul_left_cancel₀ hA
    rw [PowerSeries.mul_inv_cancel _ (by simp [baseA]),←mul_assoc,hbase,PowerSeries.mul_inv_cancel _ (by rw [cubeD_constant]; norm_num)]
  have hs : (1+2*X)^2*(1-2*X)^3=betaSigned := by
    simp only [betaSigned,map_ofNat]
    ring
  unfold betaPull
  rw [hInv,mul_pow]
  rw [show X^2*(1+2*X)^2*((1-2*X)^3*(cubeD⁻¹)^3)=X^2*((1+2*X)^2*(1-2*X)^3)*(cubeD⁻¹)^3 by ring,hs]

lemma betaPull_majorant : AbsCoeffLE betaPull betaMajor := by
  rw [betaPull_signed]
  have hX : AbsCoeffLE (X:PowerSeries ℝ) X := by
    intro n
    simp only [coeff_X]
    split_ifs <;> norm_num
  exact ((hX.pow 2).mul betaSigned_abs).mul ((cubeD_inverse_nonneg.pow 3).absLE)

lemma betaMajor_constant : constantCoeff betaMajor=0 := by simp [betaMajor]

lemma betaMajor_inverse : (1-C 27*betaMajor)⁻¹=cubeD^3*(1-betaMajorP)⁻¹ := by
  have hi : cubeD⁻¹*cubeD=1 := PowerSeries.inv_mul_cancel _ (by rw [cubeD_constant]; norm_num)
  have hd : (1-C 27*betaMajor)*cubeD^3=1-betaMajorP := by
    calc
      _ = cubeD^3-C 27*X^2*betaAbsolute*(cubeD⁻¹*cubeD)^3 := by unfold betaMajor; ring
      _ = cubeD^3-C 27*X^2*betaAbsolute := by rw [hi]; ring
      _ = _ := by simp only [cubeD,betaAbsolute,betaMajorP,map_ofNat]; ring
  have hz : (1-C 27*betaMajor)≠0 := by
    intro h
    have hc:=congrArg constantCoeff h
    norm_num [betaMajor_constant] at hc
  apply mul_left_cancel₀ hz
  rw [PowerSeries.mul_inv_cancel _ (by simp [betaMajor_constant]),←mul_assoc,hd,
    PowerSeries.mul_inv_cancel _ (by simp [betaMajorP])]

lemma hyperCoeff_bounds : ∃ C : ℝ, 0≤C ∧
    (∀ m, |coeff m hyperSeries|≤C*(27:ℝ)^m) ∧ (∀ m, |coeff m hyperTheta|≤C*(27:ℝ)^m) := by
  obtain ⟨A,hA,hboundA⟩ := (Metric.isBounded_range_of_tendsto _ hyperCoeff_scaled_limit_zero).exists_pos_norm_le
  obtain ⟨B,hB,hboundB⟩ := (Metric.isBounded_range_of_tendsto _ hyperCoeff_limit).exists_pos_norm_le
  refine ⟨A+B,by positivity,?_,?_⟩
  · intro m
    have h := hboundA _ ⟨m,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<27^m)] at h
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<27^m)).mp h
    simp only [hyperSeries,coeff_mk]
    nlinarith [show (0:ℝ)<27^m by positivity]
  · intro m
    have h := hboundB _ ⟨m,rfl⟩
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : (0:ℝ)<27^m)] at h
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<27^m)).mp h
    simp only [hyperTheta,coeff_mk]
    rw [mul_comm] at hh
    nlinarith [show (0:ℝ)<27^m by positivity]
end
end A264946Proof
namespace A264946Proof
open PowerSeries Filter
open scoped Topology
noncomputable section

def ExpBound (p : PowerSeries ℝ) : Prop := ∃ C : ℝ, 0≤C ∧ ∃ k : ℕ,
  ∀ n, |coeff n p|≤C*((n:ℝ)+1)^k*7^n

lemma ExpBound.of_bound {p : PowerSeries ℝ} (C : ℝ) (hC : 0≤C) (h : ∀ n, |coeff n p|≤C*7^n) : ExpBound p :=
  ⟨C,hC,0,by simpa using h⟩
lemma ExpBound.of_absLE {p q : PowerSeries ℝ} (h : AbsCoeffLE p q) (hq : ExpBound q) : ExpBound p := by
  obtain ⟨C,hC,k,hk⟩ := hq
  exact ⟨C,hC,k,fun n => (h n).trans ((le_abs_self _).trans (hk n))⟩
lemma ExpBound.neg {p : PowerSeries ℝ} (hp : ExpBound p) : ExpBound (-p) := by
  simpa only [ExpBound,map_neg,abs_neg] using hp
lemma ExpBound.add {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p+q) := by
  obtain ⟨C,hC,k,hk⟩ := hp
  obtain ⟨D,hD,l,hl⟩ := hq
  refine ⟨C+D,add_nonneg hC hD,k+l,fun n => ?_⟩
  have hn : (1:ℝ)≤n+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hk' : ((n:ℝ)+1)^k≤((n:ℝ)+1)^(k+l) := pow_le_pow_right₀ hn (by omega)
  have hl' : ((n:ℝ)+1)^l≤((n:ℝ)+1)^(k+l) := pow_le_pow_right₀ hn (by omega)
  rw [map_add]
  calc
    _ ≤ |coeff n p|+|coeff n q| := abs_add_le _ _
    _ ≤ C*((n:ℝ)+1)^k*7^n+D*((n:ℝ)+1)^l*7^n := add_le_add (hk n) (hl n)
    _ ≤ (C+D)*((n:ℝ)+1)^(k+l)*7^n := by nlinarith [mul_le_mul_of_nonneg_left hk' hC,mul_le_mul_of_nonneg_left hl' hD,show (0:ℝ)≤7^n by positivity]
lemma ExpBound.sub {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p-q) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg
lemma ExpBound.mul {p q : PowerSeries ℝ} (hp : ExpBound p) (hq : ExpBound q) : ExpBound (p*q) := by
  obtain ⟨C,hC,k,hk⟩ := hp
  obtain ⟨D,hD,l,hl⟩ := hq
  refine ⟨C*D,mul_nonneg hC hD,k+l+1,fun n => ?_⟩
  rw [coeff_mul_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), |coeff i p| * |coeff (n-i) q| := by
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (s:=Finset.range (n+1)) (f:=fun i => coeff i p*coeff (n-i) q)
    _ ≤ ∑ i ∈ Finset.range (n+1), C*D*((n:ℝ)+1)^(k+l)*7^n := by
      apply Finset.sum_le_sum
      intro i hi
      have hin : i≤n := by simpa using Finset.mem_range.mp hi
      have hi' : (i:ℝ)≤n := by exact_mod_cast hin
      have hni : ((n-i:ℕ):ℝ)≤n := by exact_mod_cast Nat.sub_le n i
      calc
        _ ≤ (C*((i:ℝ)+1)^k*7^i)*(D*((n-i:ℕ)+1)^l*7^(n-i)) :=
          mul_le_mul (hk i) (hl (n-i)) (abs_nonneg _) (by positivity)
        _ ≤ (C*((n:ℝ)+1)^k*7^i)*(D*((n:ℝ)+1)^l*7^(n-i)) := by
          apply mul_le_mul
          · gcongr
          · gcongr
          · positivity
          · positivity
        _ = C*D*((n:ℝ)+1)^(k+l)*7^n := by
          rw [pow_add,show n=i+(n-i) by omega,pow_add]
          simp only [Nat.add_sub_cancel_left]
          ring
    _ = C*D*((n:ℝ)+1)^(k+l+1)*7^n := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,pow_succ]
      ring
lemma ExpBound.C (c : ℝ) : ExpBound (PowerSeries.C c) := by
  apply ExpBound.of_bound |c| (abs_nonneg _)
  intro n
  cases n <;> simp [coeff_C,abs_nonneg]
lemma ExpBound.X : ExpBound (X:PowerSeries ℝ) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [coeff_X]
  split_ifs with hn
  · subst n; norm_num
  · norm_num
lemma ExpBound.pow {p : PowerSeries ℝ} (hp : ExpBound p) (k : ℕ) : ExpBound (p^k) := by
  induction k with
  | zero => simpa using ExpBound.C 1
  | succ k ih => simpa only [pow_succ] using ih.mul hp
lemma ExpBound.polynomial (P : Polynomial ℝ) : ExpBound (P.eval₂ PowerSeries.C PowerSeries.X) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial k c => simpa using (ExpBound.C c).mul (ExpBound.X.pow k)
lemma ExpBound.geom (r : ℝ) (hr : |r|≤7) : ExpBound (mk (fun n => r^n)) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [coeff_mk,abs_pow,one_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hr n

lemma ExpBound.limit_zero {p : PowerSeries ℝ} (hp : ExpBound p) : CoeffLimit p 0 := by
  obtain ⟨C,hC,k,hk⟩ := hp
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k+1) (r:=(7/8:ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have ht' := ht.const_mul (C*(8/7))
  simp only [mul_zero] at ht'
  refine squeeze_zero_norm ?_ ht'
  · intro n
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_of_pos (by positivity : (0:ℝ)<8^n)]
    calc
      _ ≤ (n:ℝ)*(C*((n:ℝ)+1)^k*7^n)/8^n := by gcongr; exact hk n
      _ ≤ ((n:ℝ)+1)*(C*((n:ℝ)+1)^k*7^n)/8^n := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = _ := by simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,pow_succ,div_pow]; ring

end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section

def rationalPolynomial : Polynomial ℝ := -15*Polynomial.X^3*(44*Polynomial.X^2-48*Polynomial.X+37)
def betaFPolynomial : Polynomial ℝ := 18*Polynomial.X^2*(1-2*Polynomial.X)*(4*Polynomial.X+1)^2*(10*Polynomial.X^3-6*Polynomial.X^2+12*Polynomial.X+1)
def betaHPolynomial : Polynomial ℝ := -3*(1-2*Polynomial.X)*(4*Polynomial.X+1)^2*(96*Polynomial.X^8-1088*Polynomial.X^7-704*Polynomial.X^6-984*Polynomial.X^5-1090*Polynomial.X^4-406*Polynomial.X^3-54*Polynomial.X^2-2*Polynomial.X+1)
def geomMinusTwo : PowerSeries ℝ := mk (fun n => (-2:ℝ)^n)
def rationalShift : PowerSeries ℝ := rationalPolynomial.eval₂ C X*geomTwo*geomMinusTwo
def betaShift : PowerSeries ℝ :=
  betaFPolynomial.eval₂ C X*geomMinusTwo*(baseA⁻¹)^2*hyperSeries.subst betaPull+
  betaHPolynomial.eval₂ C X*geomMinusTwo^3*(baseA⁻¹)^2*hyperTheta.subst betaPull

lemma geom_inverse (r : ℝ) : (1-C r*X)*mk (fun n => r^n)=(1:PowerSeries ℝ) := by
  ext n
  cases n with
  | zero => simp [sub_mul]
  | succ n => simp only [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_mk,pow_succ,coeff_one]; norm_num; ring

lemma geomTwo_bound : ExpBound geomTwo := by
  have he : geomTwo=mk (fun n => (2:ℝ)^n) := by
    ext n
    simp [geomTwo,coeff_rescale,invOneSubPow_val_succ_eq_mk_add_choose ℝ 0]
  rw [he]
  exact ExpBound.geom 2 (by norm_num)
lemma cubeD_inverse_bound : ExpBound (cubeD⁻¹) := by
  apply ExpBound.of_bound 1 (by norm_num)
  intro n
  simp only [one_mul]
  apply inverse_coefficient_bound (C 8*X^3) (by simp) _ n
  intro m
  have he (k : ℕ) : |coeff (k+1) (C (8:ℝ)*X^3)|/7^(k+1) = if k=2 then 8/343 else 0 := by
    simp only [coeff_C_mul,coeff_X_pow]
    by_cases hk : k=2
    · subst k; norm_num
    · have h : k+1≠3 := by omega
      simp [hk,h]
  simp_rw [he]
  simp only [Finset.sum_ite_eq',Finset.mem_range]
  split_ifs <;> norm_num
lemma baseA_inverse_bound : ExpBound (baseA⁻¹) := by
  have hA : baseA≠0 := by intro h; have hc:=congrArg constantCoeff h; norm_num [baseA] at hc
  have he : baseA⁻¹=(1-2*X)*cubeD⁻¹ := by
    apply mul_left_cancel₀ hA
    have hh : baseA*(1-2*X)=cubeD := by simp only [baseA,cubeD,map_ofNat]; ring
    rw [PowerSeries.mul_inv_cancel _ (by simp [baseA]),←mul_assoc,hh,PowerSeries.mul_inv_cancel _ (by rw [cubeD_constant]; norm_num)]
  rw [he]
  have hp : ExpBound (1-2*X) := by simpa using (ExpBound.C 1).sub ((ExpBound.C 2).mul ExpBound.X)
  exact hp.mul cubeD_inverse_bound

lemma beta_hyper_bounds : ExpBound (hyperSeries.subst betaPull) ∧ ExpBound (hyperTheta.subst betaPull) := by
  obtain ⟨C,hC,hF,hH⟩ := hyperCoeff_bounds
  have hinv : ExpBound (1-PowerSeries.C 27*betaMajor)⁻¹ := by
    rw [betaMajor_inverse]
    have hd : ExpBound cubeD := (by simpa [cubeD] using (ExpBound.C 1).sub ((ExpBound.C 8).mul (ExpBound.X.pow 3)))
    exact (hd.pow 3).mul (ExpBound.of_bound 1 (by norm_num) (by simpa using betaMajor_inverse_bound))
  have hm := (ExpBound.C C).mul hinv
  exact ⟨ExpBound.of_absLE (scaled_subst_majorant _ _ _ betaPull_constant betaMajor_constant betaPull_majorant C hC hF) hm,
    ExpBound.of_absLE (scaled_subst_majorant _ _ _ betaPull_constant betaMajor_constant betaPull_majorant C hC hH) hm⟩

lemma rationalShift_bound : ExpBound rationalShift :=
  ((ExpBound.polynomial rationalPolynomial).mul geomTwo_bound).mul (ExpBound.geom (-2) (by norm_num))
lemma betaShift_bound : ExpBound betaShift := by
  have hg : ExpBound geomMinusTwo := ExpBound.geom (-2) (by norm_num)
  exact ((((ExpBound.polynomial betaFPolynomial).mul hg).mul (baseA_inverse_bound.pow 2)).mul beta_hyper_bounds.1).add
    ((((ExpBound.polynomial betaHPolynomial).mul (hg.pow 3)).mul (baseA_inverse_bound.pow 2)).mul beta_hyper_bounds.2)
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section
lemma normalize_subst (f : PowerSeries ℝ) (q : PowerSeries ℝ) (hq : constantCoeff q=0) :
    (mk (fun m => coeff m f/(27:ℝ)^m)).subst (C 27*q)=f.subst q := by
  ext n
  rw [coeff_subst_range _ _ (by simp [hq]),coeff_subst_range _ _ hq]
  apply Finset.sum_congr rfl
  intro m hm
  rw [coeff_mk,mul_pow,←map_pow,coeff_C_mul]
  field_simp
lemma normalized_alpha : normalizedHyperSeries.subst alphaNorm=hyperSeries.subst alphaPull := by
  have he : alphaNorm=C 27*alphaPull := by simp only [alphaNorm,alphaPull,map_ofNat]; ring
  rw [he]
  exact normalize_subst hyperSeries alphaPull alphaPull_constant
lemma lower_alpha : normalizedLowerSeries.subst alphaNorm=
    (1-C 27*alphaPull)*hyperTheta.subst alphaPull := by
  have he : alphaNorm=C 27*alphaPull := by simp only [alphaNorm,alphaPull,map_ofNat]; ring
  rw [he]
  have hn := normalize_subst (mk lowerCoeff) alphaPull alphaPull_constant
  change normalizedLowerSeries.subst (C 27*alphaPull)=(mk lowerCoeff).subst alphaPull at hn
  rw [hn,←hyperTheta_identity]
  have ha := HasSubst.of_constantCoeff_zero alphaPull_constant
  have hone : (1:PowerSeries ℝ).subst alphaPull=1 := by rw [←coe_substAlgHom ha,map_one]
  rw [subst_mul ha,subst_sub ha,hone,subst_mul ha,subst_C,subst_X ha]
  rfl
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
namespace A264946Proof
variable {K : Type*} [Field K]
def pullJ0 (t : K) : K := -2*(t + 1)/(2*t - 1)
def pullJ1 (t : K) : K := -2*(t + 1)*(2*t - 1)*(4*t + 1)/((2*t + 1)*(4*t^2 + 2*t + 1))
def pullK0 (t : K) : K := -27*t^2/((t + 1)^2*(8*t - 1))
def pullK1 (t : K) : K := 27*t^2*(2*t + 1)^2/((t + 1)^2*(2*t - 1)^2*(4*t + 1)^2)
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
def certValue0 (t f h g k : K) : K :=
  ((t*(44*t - 48) + 37)/((2*t - 1)*(2*t + 1))) +
    ((t*(t*(20*t - 228) + 240) + 2)/(5*t*(2*t - 1)^2))*f +
    ((t*(t*(t*(t*(368*t - 3038) + 3014) - 154) - 14) - 1)/(15*t^3*(2*t - 1)^2))*h +
    ((t*(t*(t*(t*(t*(1152 - 1920*t) - 1944) - 348) + 396) + 108) + 6)/(5*t*(2*t + 1)*(4*t^2 + 2*t + 1)^2))*g +
    ((t*(t*(t*(t*(t*(t*(t*(t*(t*(t*(3072*t - 34816) - 23104) - 25056) - 29568) - 6384) + 5796) + 3462) + 762) + 66) - 4) - 1)/(5*t^3*(2*t + 1)^3*(4*t^2 + 2*t + 1)^2))*k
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
variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
set_option maxHeartbeats 4000000 in
lemma branch_algebra (t f h g k : K)
    (ht : t≠0) (hm1 : t+1≠0) (h2 : 2*t-1≠0) (hp2 : 2*t+1≠0) (hA : 4*t^2+2*t+1≠0) :
    15*t^3*certValue0 t f h g k =
      (6*t^2*(10*t^3-114*t^2+120*t+1))*((1/(1-2*t))*((1/(1-2*t))*f))-
      ((46*t^4-374*t^3+330*t^2+22*t+1)*(1-2*t))*
        ((1/(1+t))*((1/(1+t))*((1-27*(t^2/(1-2*t)^3))*h)))+
      (-15*t^3*(44*t^2-48*t+37))*(1/(1-2*t))*(1/(1+2*t))+
      ((18*t^2*(1-2*t)*(4*t+1)^2*(10*t^3-6*t^2+12*t+1))*(1/(1+2*t))*(1/(1+2*t+4*t^2))^2*g+
      (-3*(1-2*t)*(4*t+1)^2*(96*t^8-1088*t^7-704*t^6-984*t^5-1090*t^4-406*t^3-54*t^2-2*t+1))*(1/(1+2*t))^3*(1/(1+2*t+4*t^2))^2*k) := by
  dsimp [certValue0]
  have hd : 1-t*2≠0 := by intro h; apply h2; linear_combination -h
  have hd0 : 1-2*t≠0 := by simpa [mul_comm] using hd
  have he : 1+t*2≠0 := by convert hp2 using 1 <;> ring
  have he0 : 1+2*t≠0 := by simpa [mul_comm] using he
  have hp : 1+t≠0 := by simpa [add_comm] using hm1
  have h2n : t*2-1≠0 := by simpa [mul_comm] using h2
  have hp2n : t*2+1≠0 := by simpa [mul_comm] using hp2
  have hAn : t*(t*4+2)+1≠0 := by convert hA using 1 <;> ring
  have hA0 : 1+t*2+t^2*4≠0 := by convert hA using 1 <;> ring
  have hA1 : 1+2*t+t^2*4≠0 := by convert hA using 1 <;> ring
  field_simp [ht,hm1,h2,hp2,hA,hd,hd0,he,he0,hp,h2n,hp2n,hAn,hA0,hA1]
  ring
end
end A264946Proof
namespace A264946Proof
open PowerSeries
noncomputable section
lemma laurentEmbed_C (r : ℝ) : laurentEmbed (C r)=algebraMap ℝ LSeries r := by
  change HahnSeries.ofPowerSeries ℤ ℝ (C r)=_
  rw [HahnSeries.ofPowerSeries_C,LaurentSeries.algebraMap_apply]

lemma laurent_geom (r : ℝ) (hr : 1-algebraMap ℝ LSeries r*laurentT≠0) :
    laurentEmbed (mk (fun n => r^n))=1/(1-algebraMap ℝ LSeries r*laurentT) := by
  apply (eq_div_iff hr).mpr
  have h := congrArg laurentEmbed (geom_inverse r)
  simpa only [map_mul,map_sub,map_one,laurentEmbed_C,mul_comm,laurentT] using h
lemma laurent_geomTwo : laurentEmbed geomTwo=1/(1-2*laurentT) := by
  have hd : 1-2*laurentT≠0 := by intro h; apply laurent_nonzeros.2.1; linear_combination -h
  apply (eq_div_iff hd).mpr
  have h := congrArg laurentEmbed geomTwo_inverse
  simpa only [map_mul,map_sub,map_one,map_ofNat,laurentT] using h
lemma laurent_baseA_inverse : laurentEmbed (baseA⁻¹)=1/(1+2*laurentT+4*laurentT^2) := by
  have hA : 1+2*laurentT+4*laurentT^2≠0 := by convert laurent_nonzeros.2.2.2.2.2 using 1 <;> ring
  apply (eq_div_iff hA).mpr
  have h := congrArg laurentEmbed (PowerSeries.inv_mul_cancel baseA (by simp [baseA]))
  simpa only [baseA,map_mul,map_add,map_pow,map_one,map_ofNat,laurentT] using h

set_option maxHeartbeats 4000000 in
lemma arraySeries_decomposition :
    C 15*X^3*arraySeries=dominantShift+rationalShift+betaShift := by
  obtain ⟨h1,h2,h3,h4,h8,hA⟩ := laurent_nonzeros
  have hm1 : 1-algebraMap ℝ LSeries (-1)*laurentT≠0 := by simpa [add_comm] using h1
  have hm2 : 1-algebraMap ℝ LSeries (-2)*laurentT≠0 := by simpa [add_comm] using h3
  have hgeom1 := laurent_geom (-1) hm1
  have hgeom2 := laurent_geom (-2) hm2
  simp only [map_neg,map_one,map_ofNat,neg_mul,sub_neg_eq_add] at hgeom1 hgeom2
  apply laurentEmbed_injective
  unfold dominantShift rationalShift betaShift geomMinusTwo
  rw [normalized_alpha,lower_alpha]
  simp only [dominantPolynomial,lowerPolynomial,rationalPolynomial,betaFPolynomial,betaHPolynomial,
    Polynomial.eval₂_add,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_neg,Polynomial.eval₂_X,Polynomial.eval₂_one,Polynomial.eval₂_ofNat,
    map_add,map_sub,map_mul,map_pow,map_neg,map_one,map_ofNat,laurentT,
    laurent_geomTwo,laurent_baseA_inverse,hgeom1,hgeom2,laurentEmbed_C]
  rw [arraySeries_initial,laurent_alpha]
  simpa only [map_ofNat] using branch_algebra laurentT (branchF alphaPull) (branchH alphaPull)
    (branchF betaPull) (branchH betaPull) laurentT_ne_zero h1 h2 h3 hA
end
end A264946Proof
