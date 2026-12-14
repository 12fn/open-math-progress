import W7
open OMA.S_oeis_a262954
namespace A262954.Weights
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N : ℕ} {S T : Finset ℕ}
variable {x y z u v w t c W : ℝ}

def red (n i : ℕ) := reds (sf (Sift.residual n i))

theorem sub (n i : ℕ) : red n i ⊆ reds (Sift.residual n i) := by
  intro p hp
  obtain ⟨h,hm⟩ := mem_filter.mp hp
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp h
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp',hd.trans (sf_dvd (res_pos n i)),(res_pos n i).ne'⟩,hm⟩

theorem large_product (g : Setup Y Z N) (hi : i ∈ selected n N)
    (ht : T ⊆ red n i) {j : ℕ} (hj : j + 285 ≤ 199*T.card) :
    N^j < (∏ p ∈ T, p)^50 := by
  have hpos := g.large.pos
  have hp (p : ℕ) (h : p ∈ T) : 0 < p :=
    (Nat.mem_primeFactors.mp (mem_filter.mp (ht h)).1).1.pos
  have hr := prod_pos hp
  have hh := tall g hi (ht.trans (sub n i))
  have ha : (j:ℝ)+285 ≤ 199*T.card := by exact_mod_cast hj
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow,← Real.log_lt_log_iff
    (by positivity) (by positivity),Real.log_pow,Real.log_pow,Nat.cast_ofNat,
    Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne')]
  unfold height at hh
  linarith only [hh,mul_le_mul_of_nonneg_right ha g.log.le]

theorem shape (g : Setup Y Z N) (hw : (2*N^4)^4 ≤ n)
    (hn : Real.log (8*(n:ℝ)+1) ≤ 18.1*Real.log N) (hi : i ∈ selected n N)
    (hf : ¬∃ y, P n (point n i) y) :
    ((red n i).card = 2 ∨ (red n i).card = 4) ∧
    (∀ p ∈ red n i, N < p) ∧
    (∀ T ⊆ red n i, ∀ j : ℕ, j + 285 ≤ 199*T.card → N^j < (∏ p ∈ T, p)^50) := by
  have hu := clean_spec.mp (mem_filter.mp hi).1
  refine ⟨?_,?_,fun _ ht _ hj => large_product g hi ht hj⟩
  · obtain ⟨k,he,hb⟩ := sf_spec (res_pos n i)
    have h₀ : 0 < (red n i).card := card_pos.mpr (reds_nonempty hw hu.1 he hb hf)
    have h₁ : (red n i).card%2=0 := reds_even hb (squarefree_residue he).2
    have h₂ := (card_le_card (sub n i)).trans (few g hi hn)
    omega
  · intro p hp
    obtain ⟨ht,hm⟩ := mem_filter.mp (sub n i hp)
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp ht
    exact lt_of_not_ge fun hl => hu.2 p (mem_primes.mpr ⟨hp',hm,hl⟩) hd

end
end A262954.Weights
