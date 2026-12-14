import Block
import Dyadic
import Machin

namespace ArchimedesCount
open OMA.S_oeis_a244644

def fitsBlock (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ) : Prop :=
  let e : ℚ := 1/(100*(M:ℚ));
  -(e) ≤ q*al-p ∧ q*au-p ≤ e ∧ (r:ℚ)+1/20 < q*cl ∧ q*cu < (r:ℚ)+1-1/20 ∧
    (q:ℚ)/10^N + M*e ≤ 1/20
instance (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ) : Decidable (fitsBlock N M q p r al au cl cu) := by
  unfold fitsBlock
  infer_instance

theorem rational_block (N M q : ℕ) (p r : ℤ) (al au cl cu : ℚ)
    (aL : (al:ℝ) ≤ α) (aU : α ≤ (au:ℝ)) (cL : (cl:ℝ) ≤ c₀) (cU : c₀ ≤ (cu:ℝ))
    (check : fitsBlock N M q p r al au cl cu) :
    ∀ n, N ≤ n → n ≤ M → a n = K n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := check
  apply block_of_approx N M q p r (1/(100*M)) (1/20) (by positivity)
  · apply abs_le.mpr
    constructor
    · have h : -(1/(100*(M:ℝ))) ≤ q*(al:ℝ)-p := by simpa using (Rat.cast_le (K:=ℝ)).mpr h₁
      exact h.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left aL (Nat.cast_nonneg q)) _)
    · have h : q*(au:ℝ)-p ≤ 1/(100*(M:ℝ)) := by simpa using (Rat.cast_le (K:=ℝ)).mpr h₂
      exact (sub_le_sub_right (mul_le_mul_of_nonneg_left aU (Nat.cast_nonneg q)) _).trans h
  · have h : (r:ℝ)+1/20 < q*(cl:ℝ) := by simpa using (Rat.cast_lt (K:=ℝ)).mpr h₃
    exact h.trans_le (mul_le_mul_of_nonneg_left cL (Nat.cast_nonneg q))
  · have h : q*(cu:ℝ) < (r:ℝ)+1-1/20 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr h₄
    exact (mul_le_mul_of_nonneg_left cU (Nat.cast_nonneg q)).trans_lt h
  · simpa using (Rat.cast_le (K:=ℝ)).mpr h₅

def alphaRun (k : ℕ) := logRun (4*2^(k+80)) (5*2^(k+80)) (5*2^(k+80)) k
def alVal (k : ℕ) : ℚ := (3*2^k+(alphaRun k).bits:ℚ)/(2*2^k)
def auVal (k : ℕ) : ℚ := (3*2^k+(alphaRun k).bits+1:ℚ)/(2*2^k)
def alphaCheck (k : ℕ) : Prop :=
  4*2^(k+80) ≤ (alphaRun k).lower ∧ (alphaRun k).upper ≤ 2*(4*2^(k+80))
instance (k : ℕ) : Decidable (alphaCheck k) := by unfold alphaCheck; infer_instance

theorem al_au (k : ℕ) (hc : alphaCheck k) : ((alVal k:ℚ):ℝ) ≤ α ∧ α ≤ ((auVal k:ℚ):ℝ) := by
  have h := logRun_bounds (M:=4*2^(k+80)) (L:=5*2^(k+80)) (U:=5*2^(k+80))
    (k:=k) (v:=(alphaRun k).bits) (x:=5/4) (by positivity) (by norm_num)
    (by push_cast; linarith) (by push_cast; linarith) ⟨rfl,hc⟩
  simpa [alVal,auVal] using alpha_dyadic h.1 h.2

def cRun (k L U : ℕ) := logRun (3*2^(k+80)) L U k
def clVal (k L U : ℕ) : ℚ := 3*((cRun k L U).bits:ℚ)/(2*2^k)
def cuVal (k L U : ℕ) : ℚ := 3*((cRun k L U).bits+1:ℚ)/(2*2^k)
def cCheck (k L U : ℕ) : Prop :=
  3*2^(k+80) ≤ (cRun k L U).lower ∧ (cRun k L U).upper ≤ 2*(3*2^(k+80))
instance (k L U : ℕ) : Decidable (cCheck k L U) := by unfold cCheck; infer_instance

theorem cl_cu (k L U : ℕ) (hπ : (L:ℝ) ≤ (2:ℝ)^(k+80)*Real.pi ∧
    (2:ℝ)^(k+80)*Real.pi ≤ U) (hc : cCheck k L U) :
    ((clVal k L U:ℚ):ℝ) ≤ c₀ ∧ c₀ ≤ ((cuVal k L U:ℚ):ℝ) := by
  have h := logRun_bounds (M:=3*2^(k+80)) (L:=L) (U:=U) (k:=k) (v:=(cRun k L U).bits)
    (x:=Real.pi/3) (by positivity) (by positivity)
    (by push_cast; linarith [hπ.1]) (by push_cast; linarith [hπ.2]) ⟨rfl,hc⟩
  simpa [clVal,cuVal] using intercept_dyadic h.1 h.2

def useQ (N M q ka kc L U : ℕ) : Prop :=
  let al := alVal ka
  let au := auVal ka
  let cl := clVal kc L U
  let cu := cuVal kc L U
  fitsBlock N M q ⌊q*al+1/2⌋ ⌊q*cl⌋ al au cl cu
instance (N M q ka kc L U : ℕ) : Decidable (useQ N M q ka kc L U) := by unfold useQ; infer_instance

theorem block_by_q (N M q ka kc L U : ℕ)
    (hπ : (L:ℝ) ≤ (2:ℝ)^(kc+80)*Real.pi ∧ (2:ℝ)^(kc+80)*Real.pi ≤ U)
    (ha : alphaCheck ka) (hc : cCheck kc L U) (hb : useQ N M q ka kc L U) :
    ∀ n, N ≤ n → n ≤ M → a n = K n :=
  rational_block N M q ⌊q*alVal ka+1/2⌋ ⌊q*clVal kc L U⌋ _ _ _ _ (al_au ka ha).1 (al_au ka ha).2
    (cl_cu kc L U hπ hc).1 (cl_cu kc L U hπ hc).2 hb

end ArchimedesCount
