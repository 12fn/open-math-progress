import V3
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def masks (n p a m q : ℕ) := (range q).filter (fun j => q ≠ p ∧
    (phase n + 2*a + (2*m)*j)%q ∈ blocked n q)

theorem Strip.bounds (g : Strip n r p a m) : ∀ q ∈ primes q,
    masks n p a m q ⊆ range q ∧ (masks n p a m q).card ≤ 2 := by
  intro q hq
  refine ⟨filter_subset ..,?_⟩
  apply le_trans _ (sparse_blocks n q hq).2
  let f := fun j => (phase n + 2*a + (2*m)*j)%q
  apply card_le_card_of_injOn f (fun j hj => (mem_filter.mp hj).2.2)
  intro i hi j hj he
  have hc := (prime_odd hq).mul_right (g.power _ (mem_primes.mp hq).1 (mem_filter.mp hi).2.1)
  have hu : i ≡ j [MOD q] := Nat.ModEq.cancel_left_of_coprime hc
    (Nat.ModEq.add_left_cancel' (phase n + 2*a) he)
  exact (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1)).symm.trans
    (Eq.trans hu (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)))

theorem Strip.check (g : Strip n r p a m) (hw : (2*r^12)^4 ≤ n)
    (hj : j ∈ range (r^3)) (hq : q ∈ primes r) :
    j%q ∈ masks n p a m q ↔ q ≠ p ∧ q ∣ Sift.residual n (a+m*j) := by
  have hh := (mem_primes.mp hq).1
  have hx := (phase_spec hw (fits g.start g.size (mem_image_of_mem (fun j => a+m*j) hj))).1
  have ht : phase n + 2*a + 2*m*(j%q) ≡ phase n + 2*(a+m*j) [MOD q] := by
    rw [show phase n + 2*(a+m*j) = phase n + 2*a + 2*m*j by ring]
    exact ((show j%q ≡ j [MOD q] from Nat.mod_mod _ _).mul_left _).add_left _
  rw [masks,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hh.pos),
    show (phase n+2*a+2*m*(j%q))%q = _ from ht,residue_divides hh hx]
  rfl

def sift (n p U : ℕ) (S : Finset ℕ) := S.filter (skip n p U)

theorem Strip.screened (g : Strip n r p a m) (hw : (2*r^12)^4 ≤ n) :
    tally (binary _ g.bounds) r 0 1 (r^3) =
      (sift n p r (line a m (r^3))).card := by
  have h (j : ℕ) (hj : j ∈ range (r^3)) : value (binary _ g.bounds) r (0+1*j) =
      if skip n p r (a+m*j) then 1 else 0 := by
    rw [one_mul,zero_add]
    split
    next hs =>
      apply prod_eq_one
      intro q hq
      have hh : j%q ∉ masks n p a m q := by
        intro hq'
        obtain ⟨hne,hd⟩ := (g.check hw hj hq).mp hq'
        exact hs q hq hne hd
      simp [binary,hh]
    next hs =>
      unfold skip at hs
      push Not at hs
      obtain ⟨q,hq,hne,hd⟩ := hs
      exact prod_eq_zero hq (by simp [binary,(g.check hw hj hq).mpr ⟨hne,hd⟩])
  have hi : Function.Injective (fun j => a+m*j) :=
    fun i j h => Nat.eq_of_mul_eq_mul_left g.pos (Nat.add_left_cancel h)
  rw [tally,sum_congr rfl h,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    sift,line,filter_image,card_image_of_injective _ hi]


end
end A262954.Shorten
