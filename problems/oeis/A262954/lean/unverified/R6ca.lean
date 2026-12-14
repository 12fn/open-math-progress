import R6bz
open OMA.S_oeis_a262954
namespace A262954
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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000

def Peak (n c : ℕ) := ∃ H Z p m k D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ k < m ∧
  (∀ i ∈ line H m k, p^2 ∣ residual n i) ∧
  m^1000 ≤ (8*n+1)^235 ∧ (8*n+1)^14 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧ (∃ K, Fine K Z ∧ 8*n+1 ≤ Z^K ∧ cap K ≤ Nat.log 2 (8*n+1)+1) ∧ Big c n H Z p m k D X

def deep (s : ℕ) := 120*2^2305+124 ≤ s

theorem deep.hi (hs : deep s) : high s :=
  le_trans (by decide : 120*2^257+124 ≤ 120*2^2305+124) hs

theorem deep.min (hs : deep s) : 10000 ≤ s :=
  le_trans (by decide : 10000 ≤ 120*2^2305+124) hs

structure Spec (n H j K s : ℕ) : Prop extends Base n H j K s where
  len_min : (8*n+1)^249 ≤ H^1000
  scale : cutoff j^(120*s) ≤ 8*n+1
  valid : Fine K (cutoff j)
  momentum : deep s
  exactK : K = 241*s
  late : Flex.atLeast K s ≤ j

theorem Spec.roomP (h : Spec n H j K s) (f : branch c n (cutoff j) p) : Room n H p j K s :=
  ⟨h.toBase,room_length f h.momentum.min (cutoff_le j) h.scale h.len_min,h.momentum,
    by have := h.momentum.min;have := h.exactK;omega,h.valid⟩

end
end Divide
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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000

theorem induce (h : Spec n H j K s) (f : branch c n (cutoff j) p)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) : Peak n c := by
  have hz := cutoff_le j
  have ht := MainWeight.size_of_gap hz h.space
  have hw : ∃ r, works n H p r := by
    rcases f with rfl|⟨_,f⟩
    · exact ⟨0,by decide,fun _ _ => by rw [one_pow];apply one_dvd⟩
    exact f.lift ht
  obtain ⟨r,g⟩ := hw
  have h' := h.roomP f
  obtain ⟨X,hx,m,hm,he,k,hk,_,hs,hv⟩ := transfer h' f g hn hc hp hh hf
  have hc : p^2 ∣ m := by obtain ⟨a,_,ha⟩ := he;exact ⟨a,ha⟩
  have h₁ := hx.trans ((MainWeight.root_bound hn).trans h.roof)
  have h₂ := hv.trans_le (approximate f h.valid h.roof h₁ ht hc hk g hs)
  have hp : 0 < m := Nat.zero_lt_of_lt hk
  obtain ⟨hw,hw'⟩ := bound_start h' f h.late h.momentum.min h.scale h.len_min hp hm
  have hz' : cutoff j ≤ 8*n+1 :=
    (Nat.le_self_pow (by have := h.momentum.min; omega) _).trans h.scale
  obtain ⟨hd,hv'⟩ := late_sum h.late h.valid h.roof hz' h₁ he hk hw h₂
  have he₁ : 2^j ≤ Nat.log 2 (8*n+1) := Nat.le_log_of_pow_le (by decide) hz'
  have he₂ : cap K ≤ Nat.log 2 (8*n+1)+1 := by
    have ht := h.late
    unfold Flex.atLeast at ht
    apply le_trans _ (he₁.trans (Nat.le_succ _))
    exact Nat.pow_le_pow_right (by decide) (by omega : 8*(K+7)+1 ≤ j)
  refine ⟨H,cutoff j,p,m,k,start H m K s j,X,h.space,h.len_min,hz,f,he,hk,
    fun i hi => g.2 i (hs hi),?_,hw',hd,hx,⟨K,h.valid,h.roof,he₂⟩,hv'⟩
  apply le_trans _ (total_step f h.momentum.min hz h.scale)
  exact Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz) (by omega)))) _

end
end Divide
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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000

theorem decide_peak (g : Setup n (cutoff j) (cutoff i) K L)
    (ga : Spec n H j K s) (gb : Spec n H i L q)
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) L)
    (hh : tol s ≤ gain K L / 2) (hf : ¬GoalAt n) : Peak n 1 ∨ Peak n 2 := by
  have hl : 5 ≤ L := by have := gb.momentum.min;have := gb.exactK; omega
  rcases first g hl hv with ⟨p,hp⟩|hR
  · rcases second g hp with ⟨R,hR⟩|hR
    · exact Or.inl (induce ga (Or.inr ⟨rfl,hp⟩) g.small (Or.inl rfl) hR hh hf)
    have ht : tol q ≤ 0.008 := by
      apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
        (pow_le_pow_right₀ (by norm_num) (by have := gb.momentum.min;omega : 7 ≤ q)))
      norm_num
    rw [← show top n 1 = 8*n+1 by simp [top]] at hR
    exact Or.inr (induce gb (Or.inl rfl) g.small (Or.inr rfl) hR ht hf)
  rw [← show top n 1 = 8*n+1 by simp [top]] at hR
  exact Or.inl (induce ga (Or.inl rfl) g.small (Or.inl rfl) hR hh hf)

theorem lower_power (hn : threshold s j ≤ n) : cutoff j^(120*s) ≤ 8*n+1 := by
  unfold threshold Bands.span at hn
  rw [mul_pow,← pow_mul,show (30*s)*4=120*s by omega] at hn
  omega

theorem big_width (hl : 0 < L) : ∃ i, ∀ Z : ℕ, i ≤ Z →
    2*(50+2*surplus) ≤ width Z L := by
  have hz : Filter.Tendsto (fun Z : ℕ => (Z:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨i,hi⟩ := Filter.eventually_atTop.mp ((Real.tendsto_log_atTop.comp hz).eventually
    (Filter.eventually_ge_atTop (2*(50+2*surplus)*(4*L))))
  exact ⟨i,fun Z h => (le_div_iff₀ (by positivity)).mpr (hi Z h)⟩

end
end Divide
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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
variable {b₀ : ℕ}
theorem scale_shift (h : cutoff (j+d)^(120*s) ≤ M) : cutoff j^(120*(2^d*s)) ≤ M := by
  rw [shift,← pow_mul,mul_left_comm] at h
  exact h

set_option maxHeartbeats 500000 in
theorem shell (e : deep b₀) (hd : tol (2^d) ≤ gain (2^d*(241*b₀)) (241*b₀)/2)
    (hn : threshold b₀ (j+d) ≤ n) (hn' : n < threshold b₀ (j+d+1))
    (hz : Large (cutoff j) (2^d*(241*b₀)) (241*b₀) (2^d*b₀))
    (hy : Large (cutoff (j+d)) (241*b₀) (241*b₀) b₀) (hlog : 500000 ≤ Real.log (cutoff j))
    (hstab : stable (cutoff (j+d)) (241*b₀))
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) (241*b₀)) (hf : ¬GoalAt n)
    (hj : Flex.atLeast (241*b₀) b₀ ≤ j)
    (hj' : Flex.atLeast (2^d*(241*b₀)) (2^d*b₀) ≤ j) :
    Peak n 1 ∨ Peak n 2 := by
  have hb := e.hi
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
  obtain ⟨H,hH,hn₁,hn₂⟩ := Flex.maximum (Nat.zero_lt_of_lt (cutoff_le _)) h₂.space
  have hn₃ := Flex.near (h₂.len.trans_le hH) hn₂
  have hs := lower_power hn
  have he := e.min
  have h₀ := large_H (cutoff_le _) ((Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt (cutoff_le _)) (by omega : 10000 ≤ 120*b₀)).trans hs) hn₃
  have gs : Spec n H (j+d) (241*b₀) b₀ :=
    ⟨Flex.enlarge h₂ le_rfl hH hn₁,h₀,hs,hy.ready.fine,e,rfl,hj.trans (Nat.le_add_right _ d)⟩
  have ht : cutoff j^(120*(2^d*b₀)) ≤ 8*n+1 := scale_shift hs
  have ge : Spec n H j (2^d*(241*b₀)) (2^d*b₀) :=
    ⟨Flex.enlarge h₁ (order j d) hH hn₁,h₀,ht,hz.ready.fine,
      le_trans e (Nat.le_mul_of_pos_left _ (by positivity)),by ring,hj'⟩
  have hh : tol (2^d*b₀) ≤ tol (2^d) := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ hl))
  exact decide_peak g ge gs hv (hh.trans hd) hf

end
end Divide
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
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
theorem asymptotic {b₀ : ℕ} (e : deep b₀) :
    ∃ N, ∀ n ≥ N, ¬GoalAt n → Peak n 1 ∨ Peak n 2 := by
  have hb := e.hi
  have hu := hb.min
  have hl : 0 < b₀ := by omega
  obtain ⟨d,hd⟩ := gain_scale (241*b₀)
  obtain ⟨j₁,h₁⟩ := late (by positivity : 0 < 2^d*(241*b₀)) (241*b₀) (2^d*b₀)
  obtain ⟨j₂,h₂⟩ := late (by positivity : 0 < 241*b₀) (241*b₀) b₀
  obtain ⟨j₃,h₃⟩ := big_log
  obtain ⟨j₄,h₄⟩ := late_stable (241*b₀)
  obtain ⟨j₅,h₅⟩ := big_width (by positivity : 0 < 241*b₀)
  let J := j₅+ j₁+j₂+j₃+j₄+Flex.atLeast (241*b₀) b₀+Flex.atLeast (2^d*(241*b₀)) (2^d*b₀)
  refine ⟨threshold b₀ (J+d),?_⟩
  intro n hn hf
  obtain ⟨i,hi,ha,hb'⟩ := greedy_step (threshold b₀) (Bands.threshold_large hl) hn
  unfold J at hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+d := ⟨i-d,by omega⟩
  exact shell e hd ha hb'
    (h₁ _ (le_trans (by omega) (Bands.index_le j)))
    (h₂ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₃ _ (le_trans (by omega) (Bands.index_le j)))
    (h₄ _ (le_trans (by omega) (Bands.index_le (j+d))))
    (h₅ _ (le_trans (by omega) (Bands.index_le j))) hf (by omega) (by omega)

theorem main : ∃ N, ∀ n ≥ N, ¬GoalAt n → Peak n 1 ∨ Peak n 2 :=
  asymptotic (b₀:=120*2^2305+124) le_rfl

end
end Divide

end A262954
