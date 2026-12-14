import R6bm
open OMA.S_oeis_a262954
namespace A262954
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

theorem Factor.coprime (f : Factor n Z p) : ¬p ∣ 8*n+1 := by
  intro h
  have hp := f.prime
  have hv := f.red
  have he : blocked n p ⊆ {0} := by
    intro x hx
    obtain ⟨hl,hh⟩ := mem_filter.mp hx
    have ha := (hh.dvd_iff (dvd_refl p)).mpr h
    have ht : ¬p ∣ 8 := by
      rw [show 8=2^3 by decide]
      exact fun h => (show p ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h))
    have hs := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp ha).resolve_left ht)
    exact mem_singleton.mpr (by
      have hh := mem_range.mp hl
      exact Nat.eq_zero_of_dvd_of_lt hs hh)
  have hh := card_le_card he
  rw [card_singleton] at hh
  have := f.two
  omega

def works (n H p r : ℕ) := r < p^2 ∧ ∀ i ∈ line H (p^2) r, p^2 ∣ residual n i

theorem Factor.lift (f : Factor n Z p) (hn : (2*H)^4 ≤ n) : ∃ r, works n H p r := by
  have hr := f.red
  have hp := f.prime
  have hh : 2 ≤ (blocked n (p^2)).card := by
    rw [sq,Local.unique_lift hp (by omega) f.coprime (dvd_refl _) hp.pos]
    exact f.two
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (blocked n (p^2)).card)
  obtain ⟨hl,he⟩ := mem_filter.mp hx
  have hc := (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega : p%2=1))).pow_left 2
  obtain ⟨r,hr',hs⟩ := index_residue (a:=phase n) hc (mem_range.mp hl)
  refine ⟨r,hr',?_⟩
  intro i hi
  obtain ⟨hi,hq⟩ := mem_filter.mp hi
  have h₁ := (phase_spec hn (mem_range.mp hi)).1
  have h₂ : phase n + 2*i ≡ x [MOD p^2] :=
    ((hs i).mpr hq).trans (Nat.mod_eq_of_lt (mem_range.mp hl)).symm
  have h₃ := (Nat.modEq_iff_dvd' (by omega : 8*(phase n + 2*i)^4 ≤ 8*n+1)).mp
    (((h₂.pow 4).mul_left 8).trans he)
  rwa [Sift.residual,show 8*(n-(phase n+2*i)^4)+1 = 8*n+1-8*(phase n+2*i)^4 by omega]

def branch (c n Z p : ℕ) := p=1 ∨ c=1 ∧ Factor n Z p
theorem branch.pos (f : branch c n Z p) : 0 < p := by
  rcases f with rfl|⟨_,f⟩
  · decide
  exact f.prime.pos

theorem branch.free (f : branch c n Z p) : Bands.Free (p^2) (primesTo Z) := by
  intro q hq
  obtain ⟨hl,hp,_⟩ := mem_primesTo.mp hq
  rcases f with rfl|⟨_,f⟩
  · simp
  exact ((Nat.coprime_primes hp f.prime).mpr (hl.trans_lt f.large).ne).pow_right 2

theorem branch.odd (f : branch c n Z p) : p^2%8=1 := by
  rcases f with rfl|⟨_,f⟩
  · decide
  have h := f.red
  rw [sq,Nat.mul_mod]
  rcases show p%8=3 ∨ p%8=7 by omega with h|h <;> rw [h]

end
end Divide
namespace Divide
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {w : ℝ}
variable {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)

def quotient (n p i : ℕ) := Sift.residual n i / p^2
def survivorsP (n H Z p r : ℕ) := sieveLine n H (primesTo Z) (p^2) r

theorem member (hi : i ∈ survivorsP n H Z p r) :
    i ∈ pool n H Z ∧ i ∈ line H (p^2) r :=
  ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩,
    (mem_filter.mp hi).1⟩

theorem works.eq (g : works n H p r) (hi : i ∈ line H (p^2) r) :
    p^2 * quotient n p i = Sift.residual n i := Nat.mul_div_cancel' (g.2 i hi)

theorem out_odd (f : branch c n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r) :
    quotient n p i%8=1 := by
  have he := congrArg (· % 8) (g.eq hi)
  rw [Nat.mul_mod,f.odd,one_mul,Nat.mod_mod,Sift.residual] at he
  omega

theorem out_equal (f : branch c n Z p) (g : works n H p r) (hi : i ∈ line H (p^2) r) :
    DivSum.sigma c (quotient n p i) = DivSum.sigma c (residual n i) := by
  have ht := out_odd f g hi
  rcases f with rfl|⟨rfl,f⟩
  · simp [quotient]
  have hp := f.red
  have ho := DivSum.odd_dvd (show Sift.residual n i%2=1 by unfold Sift.residual;omega)
    (show p*quotient n p i ∣ Sift.residual n i by rw [← g.eq hi,sq,mul_assoc];exact dvd_mul_left ..)
  have he := DivSum.sigma_rec f.prime (by omega) ho 1
  have hh : DivSum.chi 1 p = -1 := by simp [DivSum.chi,DivSum.valid];omega
  rw [hh,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ f.prime.pos,← mul_assoc,← sq,g.eq hi] at he
  linarith

theorem small_score (hc : c=1 ∨ c=2) (hn : (2*H)^4 ≤ n)
    (f : branch c n Z p) (g : works n H p r) (hf : ¬GoalAt n) :
    ∑ i ∈ survivorsP n H Z p r, (DivSum.sigma c (quotient n p i):ℝ) ≤ 8 := by
  rw [sum_congr rfl (fun i hi => congrArg (Int.cast (R:=ℝ)) (out_equal f g (member hi).2))]
  apply le_trans _ (sum_bound c hc hn hf Z)
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => (member hi).1) ?_
  intro i _ _
  exact_mod_cast DivSum.sigma_nonneg hc (show Sift.residual n i%2=1 by unfold Sift.residual;omega)

end
end Divide

end A262954
