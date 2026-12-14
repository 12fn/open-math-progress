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

namespace Sift
open Finset

def len (p H r : ℕ) := H/p + if r < H%p then 1 else 0

theorem len_spec {p H r i : ℕ} (hr : r < p) : i < len p H r ↔ r+p*i < H := by
  have h₁ := Nat.mod_add_div H p
  have h₂ := Nat.mod_lt H (by omega : 0 < p)
  have big (h : H/p < i) : H ≤ r+p*i := by nlinarith
  have small (h : i < H/p) : r+p*i < H := by nlinarith [Nat.mul_le_mul_left p (show i+1 ≤ H/p from h), Nat.zero_le (H%p)]
  unfold len
  rcases lt_trichotomy i (H/p) with h|h|h
  · exact iff_of_true (by omega) (small h)
  · rw [h]; split <;> omega
  · exact iff_of_false (by split <;> omega) (not_lt.mpr (big h))

theorem len_error {p H r : ℕ} (hp : 0 < p) : |(len p H r:ℚ) - H/(p:ℚ)| ≤ 1 := by
  have h₁ := Nat.mod_add_div H p
  have h₂ := Nat.mod_lt H hp
  have h₃ : len p H r ≤ H/p+1 := by unfold len; split <;> omega
  have h₄ : H/p ≤ len p H r := by unfold len; omega
  have hl : p * len p H r ≤ H+p := by nlinarith [Nat.zero_le (H%p), Nat.mul_le_mul_left p h₃]
  have hh : H ≤ p * len p H r+p := by nlinarith
  have h : (0:ℚ) < p := by positivity
  rw [abs_le]
  constructor <;> field_simp <;> linarith [(by exact_mod_cast hl : (p:ℚ)*len p H r ≤ H+p),
    (by exact_mod_cast hh : (H:ℚ) ≤ p*len p H r+p)]

def survivors (f : ℕ → Finset ℕ) (S : Finset ℕ) (a m H : ℕ) :=
  {i ∈ range H | ∀ p ∈ S, (a+m*i)%p ∉ f p}

def density (f : ℕ → Finset ℕ) (S : Finset ℕ) : ℚ :=
  ∏ p ∈ S, (1 - ((f p).card:ℚ)/p)

theorem index_residue {a m p r : ℕ} (h : p.Coprime m) (hr : r < p) :
    ∃ j < p, ∀ i : ℕ, (a+m*i)%p = r ↔ i%p = j := by
  let F : Fin p → Fin p := fun i => ⟨(a+m*i.val)%p,Nat.mod_lt _ (by omega)⟩
  have hi : Function.Injective F := by
    intro i j he
    have h₁ : a+m*i.val ≡ a+m*j.val [MOD p] := congrArg Fin.val he
    have h₂ := Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' a h₁)
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using h₂)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hi (⟨r,hr⟩ : Fin p)
  have h₁ : (a+m*j.val)%p = r := congrArg Fin.val hj
  refine ⟨j.val,j.isLt,fun i => ?_⟩
  rw [← h₁]
  constructor
  · intro he
    have h₂ := Nat.ModEq.cancel_left_of_coprime h (Nat.ModEq.add_left_cancel' a he)
    simpa [Nat.ModEq,Nat.mod_eq_of_lt j.isLt] using h₂
  · intro he
    have h₂ : i ≡ j.val [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt j.isLt] using he
    exact (h₂.mul_left m).add_left a

theorem filter_class {f : ℕ → Finset ℕ} {S : Finset ℕ} {a m p H j : ℕ} (hj : j < p) :
    #{i ∈ survivors f S a m H | i%p = j} =
      (survivors f S (a+m*j) (m*p) (len p H j)).card := by
  symm
  apply card_bij (fun i _ => j+p*i)
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      ((len_spec hj).mp (mem_range.mp hi)),?_⟩,?_⟩
    · rw [show a+m*(j+p*i)=a+m*j+m*p*i by ring]
      exact hr
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  · intro i _ i' _ e
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (Nat.add_left_cancel e)
  · intro i hi
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    have he : j+p*(i/p) = i := by rw [← hr,Nat.mod_add_div]
    refine ⟨i/p,mem_filter.mpr ⟨mem_range.mpr ((len_spec hj).mpr ?_),?_⟩,he⟩
    · rwa [he,← mem_range]
    · rw [show a+m*j+m*p*(i/p) = a+m*(j+p*(i/p)) by ring,he]
      exact hs

theorem insert_count (f : ℕ → Finset ℕ) (S : Finset ℕ) (a m p H : ℕ) :
    (survivors f (insert p S) a m H).card +
      (∑ r ∈ f p, #{i ∈ survivors f S a m H | (a+m*i)%p = r}) =
    (survivors f S a m H).card := by
  rw [sum_card_fiberwise_eq_card_filter,add_comm]
  have he : survivors f (insert p S) a m H =
      {i ∈ survivors f S a m H | ¬ (a+m*i)%p ∈ f p} := by
    ext i
    simp [survivors,and_comm,and_left_comm]
  rw [he]
  exact card_filter_add_card_filter_not _

def Valid (f : ℕ → Finset ℕ) (p : ℕ) :=
  p.Prime ∧ (f p).card ≤ 4 ∧ (f p).card < p ∧ ∀ r ∈ f p, r < p

theorem density_range {f : ℕ → Finset ℕ} {S : Finset ℕ} (h : ∀ p ∈ S, Valid f p) :
    (1/5 : ℚ)^S.card ≤ density f S ∧ density f S ≤ 1 := by
  have hr (p : ℕ) (hp : p ∈ S) : (1/5:ℚ) ≤ 1 - ((f p).card:ℚ)/p := by
    obtain ⟨hp,h₁,h₂,_⟩ := h p hp
    have h₃ : 5*(f p).card ≤ 4*p := by omega
    have h₄ : (0:ℚ) < p := by exact_mod_cast hp.pos
    have h₅ : 5*((f p).card:ℚ) ≤ 4*p := by exact_mod_cast h₃
    field_simp
    linarith
  constructor
  · rw [← prod_const]
    exact prod_le_prod (by intros; norm_num) hr
  · exact prod_le_one (fun p hp => le_trans (by norm_num) (hr p hp))
      (fun _ _ => sub_le_self _ (by positivity))

theorem sift_error {f : ℕ → Finset ℕ} {S : Finset ℕ} {a m H : ℕ}
    (hs : ∀ p ∈ S, Valid f p) (hm : ∀ p ∈ S, p.Coprime m) :
    |((survivors f S a m H).card:ℚ) - H*density f S| ≤ (5:ℚ)^S.card - 1 := by
  induction S using Finset.induction_on generalizing a m H with
  | empty => simp [survivors,density]
  | @insert p S hp ih =>
    obtain ⟨hpr,h4,hlt,hr⟩ := hs p (mem_insert_self ..)
    have hpm := hm p (mem_insert_self ..)
    have hs' := fun q (hq : q ∈ S) => hs q (mem_insert_of_mem hq)
    have hm' := fun q (hq : q ∈ S) => hm q (mem_insert_of_mem hq)
    have hmp : ∀ q ∈ S, q.Coprime (m*p) := by
      intro q hq
      exact (hm' q hq).mul_right ((Nat.coprime_primes (hs' q hq).1 hpr).mpr
        (by rintro rfl; contradiction))
    let A := survivors f S a m H
    let B (r : ℕ) := #{i ∈ A | (a+m*i)%p = r}
    let ρ := density f S
    have hρ : |ρ| ≤ 1 := by
      obtain ⟨h₀,h₁⟩ := density_range hs'
      exact (abs_le.mpr ⟨le_trans (by norm_num : (-1:ℚ) ≤ 0)
        (le_trans (by positivity) h₀),h₁⟩)
    have hv (r : ℕ) (h : r ∈ f p) : |(B r:ℚ) - H/(p:ℚ)*ρ| ≤ (5:ℚ)^S.card := by
      obtain ⟨j,hj,he⟩ := index_residue (a := a) hpm (hr r h)
      have hb : B r = (survivors f S (a+m*j) (m*p) (len p H j)).card := by
        unfold B A
        simp_rw [he]
        exact filter_class hj
      have h₁ := ih (a := a+m*j) (H := len p H j) hs' hmp
      have h₂ := mul_le_mul (len_error (r := j) (H := H) hpr.pos) hρ
        (abs_nonneg _) (by norm_num)
      rw [← abs_mul,one_mul] at h₂
      rw [hb]
      unfold ρ at *
      apply le_trans (abs_sub_le _ ((len p H j:ℚ)*density f S) _)
      rw [← sub_mul]
      linarith
    have hw : |∑ r ∈ f p, ((B r:ℚ) - H/(p:ℚ)*ρ)| ≤ 4*(5:ℚ)^S.card := by
      refine le_trans (abs_sum_le_sum_abs ..) (le_trans (sum_le_sum hv) ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by positivity)
    have he : ((survivors f (insert p S) a m H).card:ℚ) + ∑ r ∈ f p, (B r:ℚ) = A.card := by
      exact_mod_cast insert_count f S a m p H
    have hd : density f (insert p S) = (1-((f p).card:ℚ)/p)*ρ := prod_insert hp
    rw [card_insert_of_notMem hp,pow_succ,hd]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hw
    have hA : |(A.card:ℚ) - H*ρ| ≤ (5:ℚ)^S.card-1 := ih hs' hm'
    rw [abs_le] at hw hA ⊢
    simp only [div_eq_mul_inv] at hw ⊢
    constructor <;> linarith

def blocked (n p : ℕ) := {r ∈ range p | 8*r^4 ≡ 8*n+1 [MOD p]}

theorem block_valid {n p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : Valid (blocked n) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp₀ : (8:ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun he => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
    have h' := mt (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hv := pow_ne_zero 3 h'
    norm_num at hv
    exact hv
  refine ⟨hp,?_,?_,fun _ h => mem_range.mp (mem_filter.mp h).1⟩
  · let t : ZMod p := (8*n+1)/8
    have hm : Set.MapsTo (Nat.cast : ℕ → ZMod p) (blocked n p)
        (Polynomial.nthRootsFinset 4 t) := by
      intro r hr
      have e := (ZMod.natCast_eq_natCast_iff ..).mpr (mem_filter.mp hr).2
      push_cast at e
      exact (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) t).mpr
        (by rw [show t = (8*n+1)/8 from rfl,eq_div_iff hp₀,mul_comm]; exact e)
    have hi : Set.InjOn (Nat.cast : ℕ → ZMod p) (blocked n p) := by
      intro r hr s hs e
      have h := (ZMod.natCast_eq_natCast_iff ..).mp e
      simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hs).1)] using h
    apply le_trans (card_le_card_of_injOn _ hm hi)
    rw [Polynomial.nthRootsFinset_def]
    exact Multiset.toFinset_card_le.trans (Polynomial.card_nthRoots ..)
  · conv_rhs => rw [← card_range p]
    apply card_lt_card
    refine ⟨filter_subset ..,fun h => ?_⟩
    have h₀ := (mem_filter.mp (h (mem_range.mpr hp.pos))).2
    have h₁ := (mem_filter.mp (h (mem_range.mpr hp.one_lt))).2
    have he := (ZMod.natCast_eq_natCast_iff ..).mpr (h₁.trans h₀.symm)
    norm_num at he
    exact hp₀ he
#print axioms block_valid
#print axioms sift_error
