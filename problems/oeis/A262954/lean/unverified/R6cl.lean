import R6cj
open OMA.S_oeis_a262954
namespace A262954
namespace Radius
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Flex
open Spectrum (wide bits mesh freq bins partialSum)
open MainWeight (cap)

theorem bits_upper (hj : Flex.atLeast K s ≤ j) (hr : 8*n+1 ≤ cutoff j^K) :
    bits n^246 ≤ cutoff j := by
  have he : bits n ≤ 2^j*K+1 := by
    have hv : Nat.log 2 (8*n+1) ≤ 2^j*K := by
      apply Nat.le_of_not_gt
      intro hg
      have h₀ := Nat.pow_log_le_self 2 (show 8*n+1≠0 by omega)
      rw [cutoff,← pow_mul] at hr
      exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hg).not_ge (h₀.trans hr)
    exact Nat.succ_le_succ hv
  unfold Flex.atLeast at hj
  have hk : K+1 ≤ 2^j := le_trans (by omega : K+1 ≤ j+1) Nat.lt_two_pow_self
  have ht : bits n ≤ 2^(j+j) := by
    rw [pow_add]
    apply he.trans
    apply le_trans _ (Nat.mul_le_mul_left _ hk)
    rw [Nat.mul_succ]
    have := Nat.one_le_pow j 2 (by decide)
    omega
  apply (Nat.pow_le_pow_left ht _).trans
  rw [← pow_mul,cutoff]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (Loss.square_le_pow (by omega : 10 ≤ j))
  nlinarith [show 500 ≤ j by omega]

theorem long (e : Params q u w K s)
    (hh : cutoff j^(29*s) ≤ H) (hm : m ≤ cutoff j^(4*w)) (hp : 0 < m)
    {B : ℕ} (hp' : 0 < B) (hb : B^246 ≤ cutoff j) (r : ℕ) :
    B^246 ≤ len m H r ∧ cutoff j^(20*s) ≤ mesh B (len m H r) := by
  have hz := Nat.zero_lt_of_lt (cutoff_le j)
  have hh' : cutoff j^(20*s)*B^246 ≤ len m H r := by
    apply len_lower hp
    apply le_trans (Nat.mul_le_mul hm (Nat.mul_le_mul_left _ hb))
    rw [← pow_succ,← pow_add]
    exact (Nat.pow_le_pow_right hz (by have := e.le;have := e.large;omega)).trans hh
  refine ⟨(Nat.le_mul_of_pos_left _ (pow_pos hz _)).trans hh',?_⟩
  exact (Nat.le_div_iff_mul_le (pow_pos hp' _)).mpr hh'

end
end Radius
namespace Radius
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Flex
open Spectrum (wide bits mesh freq bins partialSum)
open MainWeight (cap)

theorem mesh_len {B : ℕ} (hj : Flex.atLeast K s ≤ j)
    (hm : m ≤ cutoff j^(4*w)) (hp : 0 < m) (hb : B^246 ≤ cutoff j)
    (hw : wide B) (hl : B^246 ≤ len m H r) :
    H ≤ cutoff j^(4*w+2)*mesh B (len m H r) := by
  let L := len m H r
  let W := mesh B L
  have h₀ := (Spectrum.mesh_spec hw hl).2.2
  have h₁ : 1 ≤ L := (Nat.one_le_pow _ _ (by have := hw.1;omega)).trans hl
  have h₂ : H ≤ m*(2*L) := by
    have hh : H/(m:ℚ) ≤ 2*L := by
      linarith only [show (1:ℚ) ≤ L by exact_mod_cast h₁,
        (abs_le.mp (len_error (H:=H) (r:=r) hp)).1]
    rw [mul_comm]
    exact_mod_cast (div_le_iff₀ (by positivity)).mp hh
  have he : 4 ≤ cutoff j := le_trans (by unfold Flex.atLeast at hj;omega : 4 ≤ j)
    (Bands.index_le j)
  have h₃ : 4*B^246 ≤ cutoff j^2 := by rw [sq];exact Nat.mul_le_mul he hb
  apply h₂.trans
  apply (Nat.mul_le_mul hm (Nat.mul_le_mul_left _ h₀)).trans
  rw [pow_add]
  change _*(2*(2*W*B^246)) ≤ _*W
  exact (show cutoff j^(4*w)*(2*(2*W*B^246))=cutoff j^(4*w)*(4*B^246)*W by ring).le.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₃))

set_option exponentiation.threshold 512
def Shift (q n c : ℕ) :=
  ∃ H m r Z D X, Window q n H m r Z D X ∧
    let W := mesh (bits n) (len m H r)
    (8*n+1)^q ≤ W^(4*q+1) ∧
    ∃ z ∈ bins (modSet Z D X) W,
      1/(bits n:ℝ)^500 < ‖partialSum (modSet Z D X) W c n m r (freq z)‖

theorem phase (e : Params q u w K s) (g : Base n H j K s)
    (hj : Flex.atLeast K s ≤ j) (hy : Y ≤ cutoff j^w)
    (hn : 8*n+1 ≤ (16*Y*H)^4) (hh : cutoff j^(29*s) ≤ H)
    (hg : Fine K (cutoff j)) (hb : wide (bits n))
    (hf : Flex.Spike c n H j K s w) : Shift q n c := by
  obtain ⟨X,hx,m,hm,hs,r,hr,hd,hf⟩ := hf
  have hz := cutoff_le j
  have hp : 0 < m := by omega
  have hh' := span_bound e hj hh hp hm
  have ht := floor_large e hj hh hp hm
  have he : cutoff j ≤ cutoff j^(4*w) :=
    Nat.le_self_pow (by have := e.large;omega) _
  have hB := bits_upper hj g.roof
  obtain ⟨hl,hW⟩ := long e hh hm hp (by have := hb.1;omega : 0 < bits n) hB r
  refine ⟨H,m,r,cutoff j,start H m K s j,X,
    ⟨g.space,hz,step_le e hz he hh,step_le e hz hm hh,hs,hr,
      Flex.compare e hz hy hn hh' ht,hd,hx.2⟩,
    Flex.compare e hz hy hn (mesh_len hj hm hp hB hb hl) hW,?_⟩
  have h₁ : cutoff j ≤ 8*n+1 := by
    have h₂ := (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans g.space
    have h₃ := Nat.le_mul_of_pos_right (cutoff j) g.len
    omega
  have he₁ : 2^j ≤ Nat.log 2 (8*n+1) := Nat.le_log_of_pow_le (by decide) h₁
  have hc : cap K ≤ bits n := by
    unfold Flex.atLeast at hj
    apply le_trans _ (he₁.trans (Nat.le_succ _))
    exact Nat.pow_le_pow_right (by decide) (by omega : 8*(K+7)+1 ≤ j)
  apply Spectrum.launch _ _ hg g.roof hx.le hr (MainWeight.size_of_gap hz g.space) hb hc hl
  · apply lt_of_le_of_lt _ hf
    exact (half_le_self (by unfold Flex.errorSize;positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast Flex.log_le hj h₁))
  · have hu := Spectrum.good (m:=m) (p:=1) hz ⟨m,hs,by simp⟩ (start H m K s j) X
    rw [Divide.interval,filter_true_of_mem (fun _ _ => Nat.coprime_one_left _)] at hu
    exact hu
  intro d h
  obtain ⟨hi,hv⟩ := mem_filter.mp h
  exact MainWeight.mem_rough.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2,hv⟩

end
end Radius
namespace Radius
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {v t h b δ z l : ℝ} {a f : ℕ → ℝ}
variable {u w c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Flex
open Spectrum (wide bits mesh freq bins partialSum)
open MainWeight (cap)
variable {b₀ : ℕ}
theorem shell (e : Params q u w (241*b₀) b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀)) (hw : wide (bits n)) (hf : ¬GoalAt n)
    (hj : Flex.atLeast (241*b₀) b₀ ≤ j)
    (hj' : Flex.atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    Shift q n 1 ∨ Shift q n 2 := by
  have hb := e.high'
  have h₁ := base_step hb hn hn' hz.wide
  have h₂ := base_second hb hn hn' hy.wide
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  have hg : Stage n (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨by have h := h₁.len; have := MainWeight.size_of_gap hz.ready.fine.1 h₁.space
        exact le_trans (by omega) ((Nat.le_self_pow (by decide : 4≠0) _).trans this),
      hz.log,fit hb hn,order ..,hz.ready.fine,hy.ready,by positivity,by positivity,
      h₁.roof,h₂.roof,hz.cells,hz.small⟩
  have hrel := relative hb hn
  have g : Setup (n) (cutoff j) (cutoff (j+d)) (2^d*(241*b₀)) (241*b₀) :=
    ⟨hg,hrel,hlog.trans hrel,hstab,by omega⟩
  obtain ⟨H,hH,hn₁,hn₂⟩ := maximum (Nat.zero_lt_of_lt (cutoff_le _)) h₂.space
  have hn₃ := Flex.near (h₂.len.trans_le hH) hn₂
  have hh₀ : cutoff (j+d)^(29*b₀) ≤ H := by
    apply le_trans _ hH
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _)) (by omega)
  have ht : cutoff j^(29*(2^d*b₀)) ≤ H := by
    rwa [shift,← pow_mul,show 2^d*(29*b₀)=29*(2^d*b₀) by ring] at hh₀
  have hy₁ : cutoff (j+d) ≤ cutoff j^(2^d*w) := by
    rw [shift]
    exact Nat.pow_le_pow_right (Nat.zero_lt_of_lt (cutoff_le _))
      (Nat.le_mul_of_pos_right _ (by have := e.large; omega))
  have hy₂ : cutoff (j+d) ≤ cutoff (j+d)^w := Nat.le_self_pow (by have := e.large;omega) _
  have g₁ := enlarge h₁ (order j d) hH hn₁
  have g₂ := enlarge h₂ le_rfl hH hn₁
  rcases tight_panels g with ⟨R,hR⟩|hR
  · have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
    exact Or.inl (phase (e.grow d) g₁ hj' hy₁ hn₃ ht hz.ready.fine hw <|
      Flex.panelT_bias (e.grow d).toEnough g₁ hz.ready.fine (Or.inl rfl) hR (hh.trans hd) hf)
  have hh : tol b₀ ≤ 0.008 := by
    apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
      (pow_le_pow_right₀ (by norm_num) (by omega : 7 ≤ b₀)))
    norm_num
  exact Or.inr (phase e g₂ (hj.trans (Nat.le_add_right _ d)) hy₂ hn₃ hh₀ hy.ready.fine hw <|
    Flex.panelT_bias e.toEnough g₂ hy.ready.fine (Or.inr rfl) hR hh hf)

theorem main (q : ℕ) : ∃ N, ∀ n ≥ N, ¬GoalAt n → Shift q n 1 ∨ Shift q n 2 := by
  obtain ⟨u,w,b₀,e⟩ := choices q
  have hb := e.high'
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  let J := j₁+j₂+j₃+j₄+Flex.atLeast (241*b₀) b₀+Flex.atLeast (2^d*(241*b₀)) (2^d*b₀)
  obtain ⟨N,hN⟩ := Spectrum.eventual
  refine ⟨threshold b₀ (J+d)+N,?_⟩
  intro n ht hf
  have hn : threshold b₀ (J+d) ≤ n := by omega
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  unfold J at hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d)))) (hN n (by omega)).1 hf (by omega) (by omega)


end
end Radius

end A262954
