import Mathlib

/-!
# A262954: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or 8*z^2.

Source: https://oeis.org/A262954
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A262954 (Zhi-Wei Sun, Oct 05 2015), part (i): a(n) > 0
for all n > 0, and a(n) = 1 only for n = 1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 2, 3, 2, 1, 4, 5, 3, ...). `a n` is the number of
  pairs (x, y) of natural numbers with y > 0 such that n - x^4 - y*(y+1)/2 has the form z^2 or
  8*z^2, exactly as in the OEIS name.
* The condition is written without subtraction as an equation for n, with z a natural number (z
  and -z give the same value). The division by 2 is exact.
* Only part (i) of the conjecture is formalized; the other parts are different statements.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a262954

/-- The condition in the name of A262954 on a tuple, for a given n. -/
def P (n : ℕ) (x y : ℕ) : Prop :=
  0 < y ∧ ∃ z : ℕ, x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n

/-- A262954: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ | P n t.1 t.2}

end OMA.S_oeis_a262954
open OMA.S_oeis_a262954
namespace A262954

def exceptions : Finset ℕ := {1, 9, 13, 89, 449, 524, 1049, 2164, 14969, 51334}

def GoalAt (n : ℕ) := (0 < n → 0 < a n) ∧ (a n = 1 → n ∈ exceptions)

theorem finitePairs (n : ℕ) : Set.Finite {p : ℕ × ℕ | P n p.1 p.2} := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨x,y⟩ ⟨hy,z,hz⟩
  change x ≤ n ∧ y ≤ n
  change x ^ 4 + y * (y + 1) / 2 + z ^ 2 = n ∨ x ^ 4 + y * (y + 1) / 2 + 8 * z ^ 2 = n at hz
  have hx := Nat.le_self_pow (n := 4) (by decide) x
  have ht : 2 * y ≤ y * (y + 1) := by nlinarith
  omega

theorem ofTwo {n x y u v : ℕ} (h : P n x y) (k : P n u v) (d : x ≠ u ∨ y ≠ v) :
    GoalAt n := by
  have ha : 1 < a n := (Set.one_lt_ncard (finitePairs n)).mpr
    ⟨(x,y), h, (u,v), k, by simp; tauto⟩
  exact ⟨fun _ => by omega, fun _ => by omega⟩

namespace Count
open Finset Matrix

theorem det_dvd {d c : ℕ} (v : Fin 5 → ℕ) (hv : ∀ i, v i ^ 4 ≡ c [MOD d]) :
    (d:ℤ) ∣ (vandermonde (fun i => (v i : ℤ))).det := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let M := vandermonde (fun i => (v i : ZMod d))
  have h₁ : M.det = 0 := by
    rw [← det_updateCol_add_smul_self M (show (4 : Fin 5) ≠ 0 by decide) (1-(c:ZMod d))]
    apply det_zero_of_column_eq (show (4 : Fin 5) ≠ 0 by decide)
    intro i
    have h : (v i : ZMod d)^4 = c := by exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hv i)
    simp [M,vandermonde_apply,h]
  rw [det_vandermonde]
  unfold M at h₁
  rw [det_vandermonde] at h₁
  simpa only [Int.cast_prod,Int.cast_sub,Int.cast_natCast] using h₁

theorem det_lt {L k : ℕ} (hl : 0 < L) (v : Fin 5 → ℕ) (hv : ∀ i, v i / L = k) :
    |(vandermonde (fun i => (v i : ℤ))).det| < (L:ℤ)^10 := by
  have hr (i : Fin 5) : k*L ≤ v i ∧ v i < k*L+L := by
    have h := Nat.mod_add_div (v i) L
    have hh := Nat.mod_lt (v i) hl
    rw [hv,mul_comm] at h
    omega
  rw [det_vandermonde,abs_prod]
  have h₁ (i j : Fin 5) : |(v j:ℤ)-v i| ≤ (L:ℤ)-1 := by
    have := hr i
    have := hr j
    rw [abs_le]
    omega
  calc
    _ ≤ ∏ i : Fin 5, ((L:ℤ)-1)^(Ioi i).card := by
      apply prod_le_prod (fun _ _ => abs_nonneg _)
      intro i _
      rw [abs_prod,← prod_const]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => h₁ i j)
    _ = ((L:ℤ)-1)^10 := by
      rw [prod_pow_eq_pow_sum, show (∑ i : Fin 5, (Ioi i).card) = 10 by decide]
    _ < _ := by gcongr <;> omega

theorem root_block {L d c k : ℕ} (hl : 0 < L) (hd : L^10 ≤ d) {s : Finset ℕ}
    (hs : ∀ x ∈ s, x/L = k ∧ x^4 ≡ c [MOD d]) : s.card ≤ 4 := by
  by_contra! h
  obtain ⟨t,ht,ht'⟩ := exists_subset_card_eq (show 5 ≤ s.card by omega)
  let v : Fin 5 ↪o ℕ := t.orderEmbOfFin ht'
  have hv (i : Fin 5) := hs (v i) (ht (orderEmbOfFin_mem t ht' i))
  have h₁ := det_dvd (c := c) (d := d) v (fun i => (hv i).2)
  have h₂ := det_lt (k := k) hl v (fun i => (hv i).1)
  have h₃ : (vandermonde (fun i => (v i : ℤ))).det ≠ 0 :=
    det_vandermonde_ne_zero_iff.mpr (fun i j he => v.injective (by exact_mod_cast he))
  have h₄ := Int.le_of_dvd (abs_pos.mpr h₃) ((dvd_abs _ _).mpr h₁)
  exact (not_lt_of_ge h₄) (lt_of_lt_of_le h₂ (by exact_mod_cast hd))

theorem roots {L R d c : ℕ} (hl : 0 < L) (hd : L^10 ≤ d) :
    #{x ∈ range (R*L) | x^4 ≡ c [MOD d]} ≤ 4*R := by
  let s := {x ∈ range (R*L) | x^4 ≡ c [MOD d]}
  have h : ∀ x ∈ s, x/L ∈ range R :=
    fun _ hx => mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr (mem_range.mp (mem_filter.mp hx).1))
  conv_rhs => rw [← card_range R]
  apply card_le_mul_card_image_of_maps_to (f := fun x => x/L) (s := s) h
  intro k _
  exact root_block (k := k) (c := c) hl hd (fun x hx =>
    ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩)
#print axioms roots
#check Nat.coprime_div_gcd_div_gcd
#check Nat.coprime_div_gcd_div_gcd_of_pos_left
#check Nat.gcd_div_gcd_div_gcd
#check Nat.gcd_pos_of_pos_left
#check Int.natAbs_mul
#check Nat.Coprime.isCoprime
#check Int.isCoprime_iff_nat_coprime
#check Nat.dist_eq_sub_of_le
#check Int.natAbs_sub_comm
#check Nat.dist_eq
#check Nat.gcd_eq_zero_iff
#check Nat.div_mul_le_self
#check Nat.lt_div_mul_add
#check Int.mul_ediv_cancel
#check Int.dvd_of_mul_dvd_mul_left
#check Nat.Coprime.dvd_of_dvd_mul_right
