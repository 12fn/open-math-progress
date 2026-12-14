import Many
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
theorem many_first (g : Setup n Z Y K L) (hl : 10 ≤ L)
    (hv : 2*(50+2*surplus) ≤ width Z L) :
    (∃ T : Finset ℕ, (8*n+1)^498 ≤ T.card^10000 ∧ ∀ p ∈ T, Factor n Z p) ∨ Test 1 n Z (root n) (8*n+1) (gain K L / 2) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pivot_range g hl
  have ht := le_trans (by linarith only [g.log] : 0 ≤ Real.log Z) h₁
  have hu (p) (hp : p ∈ fieldP (pivot n Z) (width Z L)) : Z < p := by
    have he := (Real.log_lt_log_iff (by exact_mod_cast (Nat.zero_lt_of_lt g.fine.1) : (0:ℝ)<Z)
      (by exact_mod_cast (inP hp).1.pos)).mp (h₁.trans_lt (inP hp).2.2.1)
    exact_mod_cast he
  rcases lt_or_ge (∑ p ∈ fieldP (pivot n Z) (width Z L), Joint.excess (gauss n) p)
      (Joint.price K L) with he|he
  · obtain ⟨T,hT,hf,hs⟩ := rich_subset
      (fun p hp => ⟨(inP hp).1,(inP hp).2.1,hu p hp⟩)
      g.fine.1 (pivot_sum ht g.fine.1 g.posK g.posL h₄ hv) he
    have hF (p) (hp : p ∈ T) : Factor n Z p := by
      obtain ⟨h₅,h₆,h₇,h₈⟩ := inP (hT hp)
      exact ⟨h₅,h₆,hu p (hT hp),hf p hp,h₇.le,h₂.trans h₇.le,h₈.trans h₃⟩
    exact .inl ⟨T,many_size g hF hs,hF⟩
  have hr : 0 < root n := Nat.le_sqrt.mpr (by omega)
  refine Or.inr ⟨hr,?_⟩
  intro A i hi
  obtain ⟨ha,hb,hc,hd⟩ := MainWeight.ends g.small hi
  refine ⟨ha,hb,hc,hd,?_⟩
  let X := leftEnd (root n) A i
  have ht₁ := Real.log_le_log (by exact_mod_cast hr : (0:ℝ)<root n)
    (by exact_mod_cast (left_box hr hi).1 : (root n:ℝ)≤X)
  have ht₂ := Real.log_le_log (by exact_mod_cast ha : (0:ℝ)<X)
    (by exact_mod_cast hb : (X:ℝ)≤↑(4*root n:ℕ))
  have hw := g.short hl
  rw [Nat.cast_ofNat] at hw
  have hf : (10:ℕ)*(pivot n Z + width Z L) ≤ Real.log X := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₁,(log_root n).1,hw,g.log]
  have hf' : Real.log X ≤ (10:ℕ)*pivot n Z + Real.log Z := by
    rw [Nat.cast_ofNat,pivot]
    linarith only [ht₂,(log_root n).2,g.log]
  have hs : fieldP (pivot n Z) (width Z L) ⊆ ps Z X := by
    intro p hp
    have hh := (Real.log_le_log_iff (by exact_mod_cast (inP hp).1.pos : (0:ℝ)<p)
      (by exact_mod_cast ha : (0:ℝ)<X)).mp ((inP hp).2.2.2.trans (by
        rw [Nat.cast_ofNat] at hf;linarith only [hf,ht,width_pos g.fine.1 g.posL]))
    exact mem_ps.mpr ⟨hu p hp,by exact_mod_cast hh,(inP hp).1⟩
  have hv' := (MainWeight.root_bound g.small).trans g.big
  have h₅ := gain_bound g.posK g.fine ha g.big (hb.trans hv') g.posL hl hs
    (fun p h => ⟨(inP h).2.2.1.le,(inP h).2.2.2⟩) ht he g.cells hf hf'
  linarith only [h₅,pos_one g.posK g.fine hc g.big (hd.trans hv'),g.power]



open Divide (Spec lower_power)
def atPrime (n c p : ℕ) := ∃ H Z m k D X,
  (4*(Z*H))^4 ≤ n ∧ (8*n+1)^249 ≤ H^1000 ∧ 1 < Z ∧
  branch c n Z p ∧ Refine.extendsBy Z (p^2) m ∧ k < m ∧
  (∀ i ∈ line H m k, p^2 ∣ residual n i) ∧
  m^1000 ≤ (8*n+1)^135 ∧ (8*n+1)^114 ≤ D^1000 ∧
  D < X ∧ X ≤ 4*root n ∧ (∃ K, Fine K Z ∧ 8*n+1 ≤ Z^K ∧ cap K ≤ Nat.log 2 (8*n+1)+1) ∧ Big c n H Z p m k D X

theorem line_induce (h : Spec n H j K s) (f : branch c n (cutoff j) p)
    (hn : 2 ≤ n) (hc : c=1 ∨ c=2) (hp : Test c n (cutoff j) R (top n p) b)
    (hh : tol s ≤ b) (hf : ¬ GoalAt n) : atPrime n c p := by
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
  refine ⟨H,cutoff j,m,k,start H m K s j,X,h.space,h.len_min,hz,f,he,hk,
    fun i hi => g.2 i (hs hi),?_,hw',hd,hx,⟨K,h.valid,h.roof,he₂⟩,hv'⟩
  apply le_trans _ (total_step f h.momentum.min hz h.scale)
  exact Nat.pow_le_pow_left (hm.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz) (by omega)))) _

def batch (F : ℕ → ℕ → ℕ → Prop) (n : ℕ) := F n 1 1 ∨ F n 2 1 ∨
  ∃ T : Finset ℕ, (8*n+1)^498 ≤ T.card^10000 ∧ ∀ p ∈ T, p.Prime ∧ p%4=3 ∧
    499*unit (8*n+1) ≤ Real.log p ∧ Real.log p ≤ 501*unit (8*n+1) ∧ F n 1 p

theorem many_peak (g : Setup n (cutoff j) (cutoff i) K L)
    (ga : Spec n H j K s) (gb : Spec n H i L q)
    (hv : 2*(50+2*surplus) ≤ width (cutoff j) L)
    (hh : tol s ≤ gain K L / 2) (hf : ¬GoalAt n) : batch atPrime n := by
  have hl : 10 ≤ L := by have := gb.momentum.min;have := gb.exactK; omega
  by_cases h₀ : Test 2 n (cutoff i) (root n) (8*n+1) 0.008
  · have ht : tol q ≤ 0.008 := by
      apply le_trans (one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^7)
        (pow_le_pow_right₀ (by norm_num) (by have := gb.momentum.min;omega : 7 ≤ q)))
      norm_num
    rw [← show top n 1 = 8*n+1 by simp [top]] at h₀
    exact .inr (.inl (line_induce gb (.inl rfl) g.small (.inr rfl) h₀ ht hf))
  rcases many_first g hl hv with ⟨T,ht,hT⟩|hR
  · refine .inr (.inr ⟨T,ht,?_⟩)
    intro p hp
    have h := hT p hp
    obtain ⟨R,hR⟩ := (second g h).resolve_right h₀
    exact ⟨h.prime,h.red,h.lo,h.hi,line_induce ga (.inr ⟨rfl,h⟩) g.small (.inl rfl) hR hh hf⟩
  rw [← show top n 1 = 8*n+1 by simp [top]] at hR
  exact Or.inl (line_induce ga (Or.inl rfl) g.small (Or.inl rfl) hR hh hf)

end
end A262954.LongLine
