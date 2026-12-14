import LongRoot6
namespace FourSquareRefinement.LongSum
open Finset Real Weight Transfer RationalSum
variable {p L d r N : ℕ}


open Growth
lemma result [Fact p.Prime] (ho : p%8=7)
    (he : 10^35≤log p) :
    ∃ L m : ℕ, 10^24≤log L ∧ p≤L^(2*(2*D+2)) ∧ 0< m ∧
      m≤14*L^D ∧ (2*(2*D+2):ℕ)*log L≤log p+(2*(2*D+2):ℕ) ∧ Good (p*m) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨L,hL,h₁,h₂⟩ := root hp (show 0<2*(2*D+2) by omega)
  obtain ⟨hp',hl,ht,hs⟩ := large hp hL (by decide : 20≤D) (by decide) he h₁ h₂
  by_cases hx : excludes p (L^D)
  · have ha := exclusion hp' (by omega) hl ht hs h₁ hx
    unfold Residue.extra at ha
    push Not at ha
    obtain ⟨q,hq,hp,hc,hd⟩ := ha
    obtain ⟨m,hm,hb,hg⟩ := QuarticEdge.extra ho hp hc hd
    exact ⟨L,m,ht,h₁,hm,by omega,h₂,hg⟩
  unfold excludes at hx
  push Not at hx
  obtain ⟨q,hq,hc⟩ := hx
  have ha := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (.inr ho)
  have hq' : q<p := hq.trans_lt ((Nat.pow_le_pow_right hL (by omega)).trans_lt hs)
  obtain ⟨a,b,hf,_⟩ := Sieve.leastEdge ha hc
  obtain ⟨m,hm,hb,hz⟩ := Sieve.edgeBound (by omega) hf (by omega)
  exact ⟨L,m,ht,h₁,hm,by omega,h₂,ofZeroCross hz⟩

lemma margin {m : ℕ} (hl : 10^24≤log L) (hd : 2*(2*d+2)≤10^9)
    (hp : 0<p) (hm : 0< m) (h₁ : p≤L^(2*(2*d+2))) (h₂ : m≤14*L^d)
    (he : (2*(2*d+2):ℕ)*log L≤log p+(2*(2*d+2):ℕ)) :
    4*log m+log p/10^9≤log p := by
  have ha : 0<L := by by_contra! h;rw [show L=0 by omega] at hl;norm_num at hl
  have hu := log_le_log (show 0<(m:ℝ) by positivity)
    (show (m:ℝ)≤14*(L:ℝ)^d by exact_mod_cast h₂)
  rw [log_mul (by positivity) (by positivity),log_pow] at hu
  have hi := log_le_log (show 0<(p:ℝ) by positivity)
    (show (p:ℝ)≤(L:ℝ)^(2*(2*d+2)) by exact_mod_cast h₁)
  rw [log_pow] at hi
  have hf : ((2*(2*d+2):ℕ):ℝ)≤10^9 := by exact_mod_cast hd
  have hj := mul_le_mul_of_nonneg_right hf (show 0≤log L by linarith)
  push_cast at hi he hf hj
  linarith only [hi,he,hf,hj,hl,hu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<14)]

end FourSquareRefinement.LongSum
