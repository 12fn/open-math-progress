import R5al
open OMA.S_oeis_a262954
namespace A262954
namespace Calibrated
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N U V : ℕ} {S T d : Finset ℕ}
variable {x y z u v t c W A η : ℝ} {h : Bool} {f : ℕ → ℝ}
variable {F : Pattern} {r₁ r₂ E₁ E₂ : ℝ}
open Linear (level)
variable {J : ℕ} {L : LocalWeights}
open Progressions (Plan Can Test reach initial factor quota prediction)
open RootMoment (drift interval slice recips)
set_option exponentiation.threshold 65000
set_option maxRecDepth 4000

structure SetUp (Y r : ℕ) : Prop where
  base : 0 < Y
  large : 100000*D ≤ Real.log Y
  ge : Y ≤ r

def W₀ (r : ℕ) := 3604 * Real.log r
def cutAt (r i : ℕ) := r^(dAt i)
def band (r i : ℕ) := pool (cutAt r (i+1)) (cutAt r i)
def first (r : ℕ) := r^692
def last (r : ℕ) := r^1000

theorem cut_zero (r : ℕ) : cutAt r 0 = last r := by rw [cutAt,d_zero,last]
theorem cut_ten (r : ℕ) : cutAt r 10 = first r := by rw [cutAt,d_ten,first]

theorem SetUp.pos (h : SetUp Y r) : 0 < r := h.base.trans_le h.ge

theorem SetUp.large_r (h : SetUp Y r) : 100000*D ≤ Real.log r :=
  h.large.trans (Real.log_le_log (by exact_mod_cast h.base) (by exact_mod_cast h.ge))

theorem SetUp.lpos (h : SetUp Y r) : 0 < Real.log r := by linarith [log_huge h.large_r]

theorem SetUp.cpos (h : SetUp Y r) : 0 < coeff Y :=
  coeff_pos (by linarith [log_huge h.large])

theorem SetUp.mono (g₀ : SetUp Y r) (hi : i ≤ j) : cutAt r j ≤ cutAt r i :=
  Nat.pow_le_pow_right g₀.pos (d_order hi)

theorem SetUp.starts (g₀ : SetUp Y r) : Y ≤ first r :=
  g₀.ge.trans (Nat.le_self_pow (by decide : 692 ≠ 0) _)

theorem SetUp.ends (g₀ : SetUp Y r) : first r ≤ last r := by
  rw [← cut_ten,← cut_zero]
  exact g₀.mono (Nat.zero_le _)

theorem SetUp.first_level (g₀ : SetUp Y r) :
    130 ≤ Linear.level (coeff Y) (first r) (W₀ r) := by
  have he := scale_hi g₀.base g₀.large g₀.starts
  have ha : Real.log (first r) = 692*Real.log r := by
    rw [first,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  rw [Linear.level,le_div_iff₀ (B_pos _),le_div_iff₀ g₀.cpos,W₀]
  linarith only [he,ha,g₀.lpos]

theorem SetUp.band_bounds (g₀ : SetUp Y r) (hi : i < 10) (hp : p ∈ band r i) :
    Y ≤ p-1 ∧ Real.log p ≤ dAt i * Real.log r := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
  have hl := g₀.mono (show i+1 ≤ 10 from hi)
  rw [cut_ten] at hl
  have ht := (g₀.starts.trans hl).trans_lt hd
  have he := Real.log_le_log (by exact_mod_cast ha.pos : (0:ℝ)< p) (by exact_mod_cast hc :
    (p:ℝ) ≤ cutAt r i)
  rw [cutAt,Nat.cast_pow,Real.log_pow] at he
  exact ⟨by omega,he⟩

theorem SetUp.next_level (g₀ : SetUp Y r) (hi : i < 10) (hp : p ∈ band r i) :
    (↑(jAt i - 25):ℝ) ≤ Linear.level (coeff Y) (p-1) (W₀ r - Real.log p) := by
  obtain ⟨ht,hl⟩ := g₀.band_bounds hi hp
  have hq := scale_hi g₀.base g₀.large ht
  have hm := Real.log_le_log (by exact_mod_cast g₀.base.trans_le ht : (0:ℝ) < ↑(p-1))
    (by exact_mod_cast Nat.sub_le p 1 : ((p-1:ℕ):ℝ) ≤ p)
  have hx : coeff Y*B (p-1) ≤ 1.001*dAt i * Real.log r := by linarith only [hm,hl,hq]
  have hj : 25 ≤ jAt i := by have := j_low i; omega
  have hd : ((jAt i:ℝ)*dAt i) ≤ 90000 := by exact_mod_cast fits i
  have he := mul_le_mul_of_nonneg_right hd g₀.lpos.le
  have hf := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) (jAt i-25))
  rw [Nat.cast_sub hj,Nat.cast_ofNat] at hf
  have h₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (dAt i)) g₀.lpos.le
  rw [Linear.level,le_div_iff₀ (B_pos _),le_div_iff₀ g₀.cpos,Nat.cast_sub hj,Nat.cast_ofNat,W₀]
  linarith only [he,hf,h₁,g₀.lpos,hl]


theorem SetUp.get_band (g₀ : SetUp Y r) (hp : p ∈ pool (first r) (last r)) :
    ∃ i < 10, p ∈ band r i := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_pool.mp hp
  have he : ∃ i, cutAt r i < p := ⟨10,by rwa [cut_ten]⟩
  let u := Nat.find he
  have hu : u ≤ 10 := Nat.find_min' he (by rwa [cut_ten])
  have hv : cutAt r u < p := Nat.find_spec he
  have hl : u ≠ 0 := by intro h; rw [h,cut_zero] at hv; omega
  refine ⟨u-1,by omega,mem_pool.mpr ⟨ha,hb,?_,?_⟩⟩
  · exact le_of_not_gt (Nat.find_min he (show u-1 < u by omega))
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ u)]

theorem SetUp.plan (g₀ : SetUp Y r) (h : Bool) :
    Plan h Y (first r) (last r) (W₀ r) := by
  refine ⟨⟨g₀.base,g₀.large,g₀.starts,?_⟩,g₀.ends,?_⟩
  · exact le_trans (by exact_mod_cast le_trans (start_small h) (by decide : 50 ≤ 130)) g₀.first_level
  intro p hp
  obtain ⟨i,hi,hp⟩ := g₀.get_band hp
  refine ⟨g₀.base,g₀.large,(g₀.band_bounds hi hp).1,?_⟩
  exact le_trans (by exact_mod_cast (show start (!h) ≤ jAt i-25 by
    have := start_small (!h); have := j_low i; omega)) (g₀.next_level hi hp)

theorem SetUp.scale (g₀ : SetUp Y r) :
    coeff Y * B (last r) ≤ 1001*Real.log r := by
  have he := scale_hi g₀.base g₀.large (g₀.starts.trans g₀.ends)
  rw [last,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at he
  rw [last]
  linarith only [he]

end
end Calibrated



end A262954
