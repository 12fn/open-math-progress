import R5ct
open OMA.S_oeis_a262954
namespace A262954
namespace LastPair
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate factors)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V s t L : ℕ} {S T d e : Finset ℕ}
variable {x y z u v : ℝ}
open Moments (seen)
open Rows5 (chain)
set_option exponentiation.threshold 4096

open Progressions (initial reach Can)
open Formula (Fence OK poly keep)
open Straight (w)
open Covariance (aggregate dev sign)
variable {G : Finset (Finset ℕ)} {A : ℝ} {b₀ : ℕ → ℝ}

variable {E : Finset (Finset ℕ)} {h : Bool} {f : ℕ → ℝ}

open DivSum

theorem coupled_iff (hw : (2*H)^4 ≤ n) (hi : i < H) :
    (¬∃ y, P n (point n i) y) ↔
    ∃ a b : ℕ, Simple a ∧ Simple b ∧ Nat.Coprime a b ∧ a ≤ b ∧ a*b ∣ sf (Sift.residual n i) := by
  obtain ⟨k,he,hb⟩ := sf_spec (res_pos n i)
  constructor
  · intro hf
    obtain ⟨a,b,ha,hs,hd⟩ := coupled hw hi hf
    have hc := Nat.coprime_of_squarefree_mul (hb.squarefree_of_dvd hd)
    rcases le_total a b with hl|hl
    · exact ⟨a,b,ha,hs,hc,hl,hd⟩
    exact ⟨b,a,hs,ha,hc.symm,hl,by rwa [mul_comm]⟩
  rintro ⟨a,b,ha,_,_,_,hd⟩ ⟨y,hy⟩
  exact (no_seven_iff (squarefree_residue he).2).mpr (allowed_of_pair hy he hb) a
    ((dvd_mul_right a b).trans hd) (simple_mod ha)

def avoids (n i u v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ Sift.residual n i →
    (p%8=3 → u < p) ∧ (p%8=5 → v < p) ∧ (p%8=7 → u*v < p)

theorem simple_size (h : avoids n i U V) (ha : Simple a) (hd : a ∣ Sift.residual n i) :
    U*V < a := by
  rcases ha with ⟨hp,ht⟩|⟨p,q,hp,hq,h₁,h₂,rfl⟩
  · exact (h _ hp hd).2.2 ht
  have hx := (h p hp ((dvd_mul_right p q).trans hd)).1 h₁
  have hy := (h q hq ((dvd_mul_left q p).trans hd)).2.1 h₂
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hy.le) (Nat.mul_lt_mul_of_pos_right hx hq.pos)

theorem asymmetric (hw : (2*H)^4 ≤ n) (hi : i < H) (h : avoids n i U V)
    (hl : Sift.residual n i ≤ (U*V)^2) : ∃ y, P n (point n i) y := by
  by_contra hf
  obtain ⟨a,b,ha,_,_,hh,hd⟩ := (coupled_iff hw hi).mp hf
  have hr := res_pos n i
  have h₁ := hd.trans (sf_dvd hr)
  have hx := simple_size h ha ((dvd_mul_right a b).trans h₁)
  have ht := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
  rw [sq a] at ht
  exact ht.not_ge (((Nat.mul_le_mul_left a hh).trans (Nat.le_of_dvd hr h₁)).trans hl)

end
end LastPair


end A262954
