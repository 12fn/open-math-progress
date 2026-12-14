import LineBound
namespace A262954.LongLine
open Finset Sift SplitSieve Bilinear Straight Joint Tight
open scoped Classical
noncomputable section
variable {P S B E : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A : ℕ}
variable {u v t h b δ z l w : ℝ} {a f : ℕ → ℝ} {c : ℕ}
open MainWeight (root Fine)
open Bands (leftEnd rightEnd modSet span' threshold)
open Divide (Test fieldP inP log_root prime_or top)

open Divide (works quotient survivorsP member qgap q_le qdiv measured Room observe masked
    model_le obs_bound masked_bound mask_sum off on mainOff alg seen seen_eq skip skip_le
    sumD as_terms term_small small_sumD interval Big large_H adjusted deep big_width scale_shift)
open MainWeight (cap roughSet mem_rough)
open DivSum (chi)
open Refine (Flat)
set_option exponentiation.threshold 2500
set_option maxRecDepth 8000
open Divide (Spec lower_power)
def Peak (n c : ℕ) := ∃ H Z p m k D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ k < m ∧
  (∀ i ∈ line H m k, p^2 ∣ residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧ (∃ K, Fine K Z ∧ 8*n+1 ≤ Z^K ∧ cap K ≤ Nat.log 2 (8*n+1)+1) ∧ Big c n H Z p m k D X

theorem roomP (h : Spec n H j K s) (f : branch c n (cutoff j) p) : Room n H p j K s :=
  ⟨h.toBase,room_length f h.momentum.min (cutoff_le j) h.scale h.len_min,h.momentum,
    by have := h.momentum.min;have := h.exactK;omega,h.valid⟩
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
  have h' := roomP h f
  obtain ⟨X,hx,m,hm,he,k,hk,_,hs,hv⟩ := transfer h' f g hn hc hp hh hf
  have hc : p^2 ∣ m := by obtain ⟨a,_,ha⟩ := he;exact ⟨a,ha⟩
  have h₁ := hx.trans ((MainWeight.root_bound hn).trans h.roof)
  have h₂ := hv.trans_le (approximate f h.valid h.roof h₁ h.space hc hk g hs)
  have hp : 0 < m := Nat.zero_lt_of_lt hk
  obtain ⟨hw,hw'⟩ := bound_start h' f h.late h.momentum.min h.scale h.len_min hp hm
  have hz' : cutoff j ≤ 8*n+1 :=
    (Nat.le_self_pow (by have := h.momentum.min; omega) _).trans h.scale
  have hs₁ : 16^1000 ≤ 8*n+1 := by
    have hu : 16 ≤ cutoff j ^ 4 := Nat.pow_le_pow_left hz 4
    apply (Nat.pow_le_pow_left hu 1000).trans
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (by have := h.momentum.min;omega)).trans h.scale
  have hw₀ : 16*p^2 ≤ start H m K s j := by
    apply (Nat.pow_le_pow_iff_left (by decide : 1000 ≠ 0)).mp
    rw [mul_pow]
    apply (Nat.mul_le_mul hs₁ f.le).trans
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by omega) (by decide)).trans hw'
  obtain ⟨hd,hv'⟩ := late_sum h.late h.valid h.roof hz' h₁ he hk hw₀ h₂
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
theorem decide_peak (g : Setup n (cutoff j) (cutoff i) K L)
    (ga : Spec n H j K s) (gb : Spec n H i L q)
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) L)
    (hh : tol s ≤ gain K L / 2) (hf : ¬GoalAt n) : Peak n 1 ∨ Peak n 2 := by
  have hl : 10 ≤ L := by have := gb.momentum.min;have := gb.exactK; omega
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

end
end A262954.LongLine
