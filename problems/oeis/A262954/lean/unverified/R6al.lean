import R6ak
open OMA.S_oeis_a262954
namespace A262954
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)
open Bands (freq modSet)
open MainWeight (cap)
variable {d a₀ b₀ : ℕ}
open Bands (span' threshold)

structure Large (Z K L s : ℕ) : Prop where
  ready : Ready Z K
  log : 16 ≤ Real.log Z
  wide : fan K s ≤ Z
  cells : 24*4^L ≤ price K L * Z
  small : cost Z K ≤ gain K L / 2

theorem late (hk : 0 < K) (L s : ℕ) : ∃ i, ∀ Z ≥ i, Large Z K L s := by
  obtain ⟨C,hc⟩ := MainWeight.fine_eventually hk
  have hz : Filter.Tendsto (fun Z : ℕ => (Z:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ht := Real.tendsto_log_atTop.comp hz
  let w := min (1/4) (gain K L / 2)
  have hw : 0 < w := lt_min (by norm_num) (half_pos (gain_pos ..))
  have hp := price_pos K L
  have hs := spare_pos K
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop C,
    ht.eventually (Filter.eventually_ge_atTop (16:ℝ)),Filter.eventually_ge_atTop (fan K s),
    hz.eventually (Filter.eventually_ge_atTop (24*4^L/price K L)),
    hz.eventually (Filter.eventually_ge_atTop (4/spare K)),
    ht.eventually (Filter.eventually_ge_atTop (4*Eight.limit/spare K)),
    hz.eventually (Filter.eventually_ge_atTop
      (4*K*(K+1:ℝ)*(2*Real.exp (4*(K+7)))/w))] with Z hf hl hb he hi hj hm
  have h₀ := hc Z hf
  have h₁ : 0 < (Z:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h₀.1
  change 16 ≤ Real.log Z at hl
  have h₂ : cost Z K ≤ w := by
    rw [cost,lossFactor,div_mul_eq_mul_div,div_le_iff₀ h₁,mul_comm w]
    exact (div_le_iff₀ hw).mp hm
  refine ⟨⟨h₀,?_,?_,h₂.trans (min_le_left ..)⟩,hl,hb,?_,h₂.trans (min_le_right ..)⟩
  · rw [div_le_iff₀ h₁,mul_comm]
    exact (div_le_iff₀ hs).mp hi
  · rw [div_le_iff₀ (by linarith : 0 < Real.log Z),mul_comm (spare K)]
    exact (div_le_iff₀ hs).mp hj
  rw [mul_comm (price K L)]
  exact (div_le_iff₀ hp).mp he

theorem shift (j d : ℕ) : cutoff (j+d) = cutoff j ^ (2^d) := by
  rw [cutoff,cutoff,pow_add,pow_mul]

theorem order (j d : ℕ) : cutoff j ≤ cutoff (j+d) := by
  rw [shift];exact Nat.le_self_pow (by positivity : (2:ℕ)^d ≠ 0) _

end
end Joint
namespace Joint
open Finset Sift SplitSieve Bilinear Straight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s : ℕ}
variable {u v t h b δ : ℝ} {a f : ℕ → ℝ}
open DivSum (chi sigma)
variable {c : ℕ}
open MainWeight (roughSet repeated mem_rough mem_repeated lossFactor Fine)
open Bands (leftEnd rightEnd)
open MainWeight (root)
variable {R M A l : ℕ}
open Bands (overlap covers one_overlap)
open DivSum (eligible total)
open Bands (freq modSet)
open MainWeight (cap)
variable {d a₀ b₀ : ℕ}
open Bands (span' threshold)

def high (b : ℕ) := 120*2^257+124 ≤ b

theorem high.min (hb : high b₀) : 1000 ≤ b₀ :=
  le_trans (by decide) hb

theorem recur (hb : high b₀) (d : ℕ) : high (2^d * b₀) :=
  le_trans hb (Nat.le_mul_of_pos_left b₀ (by positivity))

theorem base_step (hb : high b₀)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hg : fan (2^d*(241*b₀)) (2^d*b₀) ≤ cutoff j) :
    Base n (span' b₀ (j+d)) j (2^d*(241*b₀)) (2^d*b₀) := by
  have hm := hb.min
  have hz := Nat.zero_lt_of_lt (cutoff_le j)
  have hh := Bands.span_cap (by omega : 11 ≤ b₀) hn'
  rw [shift,← pow_mul] at hh
  refine ⟨?_,hh,?_,recur hb d,?_,hg⟩
  · rw [threshold,Bands.expand_span (by omega)] at hn
    apply le_trans _ hn
    gcongr
    exact order j d
  · rw [span',shift,← pow_mul]
    apply Nat.pow_le_pow_right hz
    have h₁ := Nat.mul_le_mul_left (2^d) (show 4*b₀+498 ≤ 30*b₀-1 by omega)
    nlinarith only [h₁,Nat.one_le_pow d 2 (by decide)]
  have h₂ := (recur hb d).min
  linarith only [h₂]

theorem fit (hb : high b₀) (hn : threshold b₀ (j+d) ≤ n) :
    30*Real.log (cutoff j) ≤ Real.log (8*n+1:ℕ) := by
  have h₁ : cutoff j^30 ≤ 8*n+1 := by
    have ht : cutoff j^30 ≤ Bands.span b₀ (j+d) := by
      unfold Bands.span
      exact (Nat.pow_le_pow_left (order j d) 30).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _)) (by have := hb.min;omega))
    have hu := Nat.le_self_pow (by decide : 4≠0) (4*Bands.span b₀ (j+d))
    unfold threshold at hn
    omega
  have he := Real.log_le_log (by exact_mod_cast pow_pos (Nat.zero_lt_of_lt (cutoff_le j)) 30 :
    (0:ℝ) < ↑(cutoff j^30:ℕ)) (by exact_mod_cast h₁ :
    (↑(cutoff j^30:ℕ):ℝ) ≤ ↑(8*n+1:ℕ))
  rwa [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he

theorem base_second (hb : high b₀)
    (hn : threshold b₀ j ≤ n) (hn' : n < threshold b₀ (j+1))
    (hg : fan (241*b₀) b₀ ≤ cutoff j) :
    Base n (span' b₀ j) j (241*b₀) b₀ := by
  simpa using (base_step (d:=0) (j:=j) hb hn hn' (by simpa using hg))

end
end Joint

end A262954
