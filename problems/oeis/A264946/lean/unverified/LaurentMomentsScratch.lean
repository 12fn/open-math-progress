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
  simpa only [subst_mul hh, subst_sub hh, subst_C, subst_X hh, hone, C_apply] using h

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
