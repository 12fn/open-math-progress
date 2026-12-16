import TransGain6
namespace FourSquareRefinement.Transfer
open Finset Real Weight
open scoped ArithmeticFunction
variable {N M A B X L i j n : ℕ} {f g h r : ArithmeticFunction ℝ}
variable {p q : ℕ} [Fact p.Prime]


noncomputable def phase4 (b : Bool) (n : ℕ) := if b then chi n else (1:ℝ)

noncomputable def probe (p : ℕ) [Fact p.Prime] (b : Bool) : ArithmeticFunction ℝ :=
  ⟨fun n => phase4 b n*Moment.χ (n:ZMod p),by simp [Moment.chi_zero]⟩

lemma probe_one (b : Bool) : probe p b 1=1 := by
  cases b <;> simp [probe,phase4,chi,Moment.χ]

lemma probe_mul (b : Bool) (i j : ℕ) : probe p b (i*j)=probe p b i*probe p b j := by
  cases b <;> simp [probe,phase4,chi_mul,Nat.cast_mul,Moment.chi_mul]; ring

def excludes (p X : ℕ) := ∀ q≤X, ¬Sieve.Eligible p q

lemma at_prime (hx : X<p) (h : excludes p X) (hq : q.Prime) (hl : q≤X) :
    probe p false q=1 ∨ (probe p false q= -1 ∧ chi q= -1) := by
  have hn : (q:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos (hl.trans_lt hx)
  have he : probe p false q=Moment.χ (q:ZMod p) := by simp [probe,phase4]
  rw [he]
  rcases Moment.cases' (q:ZMod p) with hh|hh|hh
  · exact (hn (Moment.chi_eq_zero.mp hh)).elim
  · exact .inl hh
  have ht : ¬IsSquare (q:ZMod p) := by
    intro hs
    have : quadraticChar (ZMod p) (q:ZMod p)=1 :=
      (quadraticChar_one_iff_isSquare hn).mpr hs
    norm_num [Moment.χ,this] at hh
  have hc : ¬IsSquare (-1:ZMod q) := fun hs => h q hl ⟨hq,hs,ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hm : q%4=3 := by have := mt ZMod.exists_sq_eq_neg_one_iff.mpr hc;omega
  refine .inr ⟨hh,?_⟩
  simp [chi,ZMod.χ₄_nat_three_mod_four hm]

end FourSquareRefinement.Transfer
