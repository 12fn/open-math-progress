import MissBend

namespace A262954.LogMean
open Finset Sift DivSum Real
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z g D x y P Q : ℕ}
variable {t u v : ℝ}

variable {f f₁ f₂ f₃ : AF}

variable {B N : ℕ}
open SplitSieve (point)
variable {S : Finset ℕ}

theorem coprime_clear (h : d.Coprime (8*n+1)) : clear n d := by
  intro p hp hd ha
  have ht : p∣8*n+1 := (dvd_pow_self _ (by decide : 2≠0)).trans ha.2
  exact hp.not_dvd_one (by rw [← h.gcd_eq_one];exact Nat.dvd_gcd hd ht)

theorem unram_eq (n d : ℕ) :
    unram n d = signOdd d * (if d.Coprime (8*n+1) then ((blocked n d).card:ℝ) else 0) := by
  rw [unram_apply,rated_apply]
  split
  next h => rw [(coprime_clear h).wt (dvd_refl _)]
  rw [mul_zero]

theorem clean_res (hx : x^4<n) (hc : x.Coprime (8*n+1)) :
    (res n x).Coprime (8*n+1) := by
  have h : res n x+8*x^4=8*n+1 := by unfold res;omega
  have h₀ : Nat.Coprime 8 (8*n+1) := by
    rw [Nat.Coprime,Nat.gcd_rec]
    simp [show (8*n+1)%8=1 by omega]
  have ht := h₀.mul_left (hc.pow_left 4)
  rw [← h] at ht ⊢
  exact Nat.coprime_self_add_right.mpr (Nat.coprime_add_self_right.mp ht).symm

def cleanLine (n b L : ℕ) :=
    (range L).filter fun i => (point n (b+i)).Coprime (8*n+1)

def cleanHits (n b L d : ℕ) :=
    (cleanLine n b L).filter fun i => point n (b+i)%d ∈ blocked n d

def cleanCount (n b L : ℕ) : ℝ := (cleanLine n b L).card

theorem clean_mod (hn : (2*H)^4≤n) (hh : b+L≤H)
    (hd : 0<d) (hc : ¬d.Coprime (8*n+1)) :
    cleanHits n b L d = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  have hu := mem_range.mp hi
  have hx := (phase_spec hn (show b+i<H by omega)).1
  exact hc ((clean_res hx ht).of_dvd_left ((Straight.block_iff hd hx).mp hb))

end
end A262954.LogMean

