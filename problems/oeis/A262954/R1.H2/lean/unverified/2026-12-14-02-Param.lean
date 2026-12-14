import BandWt
namespace A262954.Taper
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
noncomputable section
variable {c n M R T U d a i b L H A X W q V k : ℕ} {u v ε : ℝ}

variable {B l : ℕ}

structure Choice (n B k : ℕ) : Prop where
  lo : 8200 ≤ B
  min : B^(4*k+8) ≤ 8*n+1
  max : 8*n+1 ≤ B^(4*k+9)
  tax : Mesh.tax (4*k+10) ≤ B
  fit : B^(4*k+11) ≤ 2^B

theorem choose (k : ℕ) : ∃ N, ∀ n ≥ N, ∃ B, Choice n B k := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt (4*k+11) (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let D := 8200 + 2^(4*k+8) + Mesh.tax (4*k+10) + b
  refine ⟨D^(4*k+8),fun n hn => ?_⟩
  obtain ⟨B,hB,h₁,h₂⟩ := greedy_step (fun t => t^(4*k+8))
    (fun t => Nat.le_self_pow (by omega) _) (show D^(4*k+8) ≤ 8*n+1 by omega)
  have aux (a b c d e : ℕ) (h : a+b+c+d ≤ e) : a≤e ∧ b≤e ∧ c≤e ∧ d≤e := by omega
  obtain ⟨hlo,hp,ht,hb'⟩ := aux 8200 (2^(4*k+8)) (Mesh.tax (4*k+10)) b B hB
  have he : (B:ℝ)^(4*k+11) / 2^B < 1 := hb B hb'
  refine ⟨B,hlo,h₁,?_,ht,?_⟩
  · apply le_trans h₂.le
    refine (Nat.pow_le_pow_left (by omega : B+1 ≤ 2*B) _).trans ?_
    rw [mul_pow,show 4*k+9=4*k+8+1 by omega,pow_succ' B (4*k+8)]
    exact Nat.mul_le_mul_right _ hp
  · exact_mod_cast ((div_lt_one (by positivity : (0:ℝ)<2^B)).mp he).le

theorem Choice.pos (e : Choice n B k) : 0 < B := lt_of_lt_of_le (by decide) e.lo

theorem Choice.divisors (e : Choice n B k) : ∀ r ≤ 8*n+1, (Nat.divisors r).card ≤ B := by
  intro r hr
  have hh := (Mesh.tau_bound (by omega : 0<4*k+10) r).trans (Nat.mul_le_mul e.tax (hr.trans e.max))
  rw [← pow_succ'] at hh
  exact le_of_not_gt fun h => (Nat.pow_lt_pow_left h (by omega : 4*k+10≠0)).not_ge hh

theorem Choice.height (e : Choice n B k) : 2*(2*(2*B^(k+1)))^4 ≤ n := by
  have h₀ : 4096 < B^4 := lt_of_lt_of_le (by have := e.lo;omega) (Nat.le_self_pow (by decide) _)
  have h₁ := e.min
  rw [show 4*k+8=4+(k+1)*4 by omega,pow_add,pow_mul] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_right h₀ (pow_pos (pow_pos e.pos (k+1)) 4)
  rw [mul_pow,mul_pow]
  omega

theorem Choice.sqrt (e : Choice n B k) : B^(2*k+4) ≤ root n := by
  rw [root,Nat.le_sqrt',← pow_mul,show (2*k+4)*2=4*k+8 by omega]
  exact e.min

theorem Choice.width (e : Choice n B (9*l)) :
    (8*n+1)^l ≤ (B^(9*l))^(4*l+1) := by
  rw [← pow_mul,show 9*l*(4*l+1)=(4*(9*l)+9)*l by ring,pow_mul]
  exact Nat.pow_le_pow_left e.max _

end
end A262954.Taper
