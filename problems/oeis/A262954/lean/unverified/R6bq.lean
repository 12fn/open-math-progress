import R6bp
open OMA.S_oeis_a262954
namespace A262954
namespace Refine
set_option exponentiation.threshold 2500
open Finset Sift Bilinear Bands
open SplitSieve (point)
noncomputable section
variable {S T V : Finset ℕ} {m r n H Y Z j h B L Q s p v : ℕ} {f : ℕ → ℚ} {A M : ℚ}
theorem lower (ht : T ⊆ primesTo (cutoff j)) (hm : Free m T)
    (hr : r < m) (hh : m*(cutoff j)^498 ≤ H) (n : ℕ) :
    H/(m:ℚ)*density (blocked n) T ≤ 4*(sieveLine n H T m r).card := by
  have hs (p : ℕ) (hp : p ∈ T) := Straight.sieve_primes n _ p (ht hp)
  have hc (p : ℕ) (hp : p ∈ T) : p.Coprime (2*m) := by
    obtain ⟨_,hpr,ho⟩ := mem_primesTo.mp (ht hp)
    exact ((Nat.coprime_primes hpr Nat.prime_two).mpr ho).mul_right (hm p hp)
  have he := (sieve_half (a:=phase n+2*r) (j:=j) (H:=len m H r)
    hs hc (len_lower (by omega) hh)).1
  have hw : (sieveLine n H T m r).card =
      (survivors (blocked n) T (phase n+2*r) (2*m) (len m H r)).card := by
    rw [← filter_class hr]
    apply congrArg Finset.card
    ext i
    rw [sieveLine,mem_filter,line,mem_filter,mem_filter,survivors,mem_filter]
    unfold point
    tauto
  have h₁ := cutoff_le j
  have hv : m*2 ≤ H := (Nat.mul_le_mul_left _ ((show 2 ≤ cutoff j from h₁).trans
    (Nat.le_self_pow (by decide : 498≠0) _))).trans hh
  have hp : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hu : (2:ℚ) ≤ H/(m:ℚ) := (le_div_iff₀ hp).mpr (by rw [mul_comm];exact_mod_cast hv)
  have hl : H/(m:ℚ) ≤ 2*(len m H r:ℚ) := by
    linarith only [hu,(abs_le.mp (len_error (H:=H) (r:=r) (by omega : 0 < m))).1]
  have hd := density_pos (fun p hp => (hs p hp).1)
  rw [hw]
  linarith only [he,mul_le_mul_of_nonneg_right hl hd.le]

def Flat (H Z v B : ℕ) (f : ℕ → ℚ) (A : ℚ) :=
  ∀ m ≤ v*Z^B, extendsBy Z v m → ∀ r < m, |∑ i ∈ line H m r, f i| ≤ H/(m:ℚ)*A

theorem flat_line (ha : 0 ≤ A) (hb : 0 ≤ M) (hf : ∀ i < H, |f i| ≤ M)
    (hg : Flat H (cutoff j) v (4*s) f A) (hh : v*(cutoff j)^(4*s+498) ≤ H)
    (hs : 120*2^2305+124 ≤ s) (n : ℕ) (hc : Free v (primesTo (cutoff j)))
    (hr : r < v) :
    |∑ i ∈ sieveLine n H (primesTo (cutoff j)) v r, f i| ≤
      H/(v:ℚ)*Flex.amount 2048 n (primesTo (cutoff j)) s A M := by
  have hv : bound n H (cutoff j) v (v*(cutoff j)^(4*s)) ∅ f A := by
    intro m hm he _ r hr
    simpa [sieveLine] using hg m hm he r hr
  have h₁ : extendsBy (cutoff j) v v :=
    ⟨1,fun p hp h => (hp.not_dvd_one h).elim,by simp⟩
  have h₂ : ((2^2305:ℕ):ℚ) = 2*Flex.rate 2048 := by
    unfold Flex.rate
    rw [Nat.cast_pow,Nat.cast_ofNat,show 2305 = 256+2048+1 by decide,pow_succ']
  rw [pow_add,← mul_assoc] at hh
  exact multi_line ha hb hf hv hh h₂ hs le_rfl (Subset.refl _) h₁ hc le_rfl hr

end
end Refine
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

open Bands (Free)
open Refine (Flat)
set_option exponentiation.threshold 2500

structure Room (n H p j K s : ℕ) : Prop extends Base n H j K s where
  length : p^2*cutoff j^(4*s+498) ≤ H
  moment : 120*2^2305+124 ≤ s
  budget : s+(8*(K+7)+2)+124 ≤ (256+2048)*s
  ready : Fine K (cutoff j)

theorem Room.long (h : Room n H p j K s) : p^2*cutoff j^498 ≤ H :=
  le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le j))
    (by omega : 498 ≤ 4*s+498))) h.length

theorem Room.lower (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r) :
    H/(↑(p^2:ℕ):ℚ)*density (blocked n) (primesTo (cutoff j)) ≤
    4*(survivorsP n H (cutoff j) p r).card :=
  Refine.lower (Subset.refl _) f.free g.1 h.long n

theorem enough (h : Room n H p j K s) (f : branch c n (cutoff j) p) (g : works n H p r) :
    32 ≤ (survivorsP n H (cutoff j) p r).card*tol s := by
  have hu : 4*2^(120*j)*(32*2^s) ≤ cutoff j^498 := by
    have hw := h.wide
    rw [fan,cutoff] at hw
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hw
    rw [cutoff,← pow_mul,show (32:ℕ)=2^5 by decide,show (4:ℕ)=2^2 by decide,← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=j);omega)
  have hp := f.pos
  have ht : (4:ℚ)*2^(120*j)*(32*2^s) ≤ H/(↑(p^2:ℕ):ℚ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left (p^2) hu).trans h.long
  have hd := density_lower j (Straight.sieve_primes n (cutoff j))
  have he := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ H/(↑(p^2:ℕ):ℚ))
  have hl := mul_le_mul_of_nonneg_left (h.lower f g) (by positivity : (0:ℚ) ≤ 2^(120*j))
  have hh : (32:ℚ)*2^s ≤ (survivorsP n H (cutoff j) p r).card := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<4*2^(120*j))
    linarith only [ht,he,hl]
  rw [tol,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast hh

end
end Divide

end A262954
