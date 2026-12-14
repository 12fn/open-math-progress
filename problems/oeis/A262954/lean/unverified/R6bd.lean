import R6bc
open OMA.S_oeis_a262954
namespace A262954
namespace Central
open Finset Sift SplitSieve Bilinear Straight Joint
open RootMoment (drift bias)
open MainWeight (root Fine)
open Bands (span' threshold)
open scoped Classical
noncomputable section
variable {P S B T : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A b c l N U J : ℕ}
variable {u v t h δ : ℝ}

theorem cash_pos (hk : 0 < K) : 0 < cash K := by unfold cash; positivity

theorem cash_covers (hs : high s) : tol s ≤ cash (241*s) := by
  have hh : 24100 ≤ s := le_trans (by decide) hs
  have hp : 0 < s := by omega
  apply one_div_le_one_div_of_le (by positivity : (0:ℝ) < 100*↑(241*s:ℕ))
  have h₁ : 100*(241*s) ≤ s*(s+1)+3 := by nlinarith
  exact_mod_cast h₁.trans (Loss.square_le_pow (by omega))

theorem central (g : Base n H j K s) (hg : Fine K (cutoff j)) (hk : 0 < K)
    (hr : cutoff j ^ 2 ≤ root n) (hj : 3 ≤ j)
    (h : fullBand K (index n)) (he : ¬dry n K (index n))
    (hc : Joint.cost (cutoff j) K ≤ cash K/2) :
    Centered 1 n (cutoff j) (root n) (cash K) := by
  have hl : 2^j*2 ≤ index n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_mul]; exact hr
  have ht := Nat.lt_two_pow_self (n:=j)
  have hn : 2 ≤ n := (by have h := g.len; omega : 2 ≤ 2*H).trans
    ((Nat.le_self_pow (by decide : 4≠0) _).trans (MainWeight.size_of_gap (cutoff_le _) g.space))
  have hr₀ : 2 ≤ root n := Nat.le_sqrt.mpr (by omega)
  have hu : 2*upper (index n) ≤ root n := by
    rw [upper,← pow_succ',Nat.sub_add_cancel (by omega)]
    exact (bspec n).1
  have hv (X : ℕ) (ha : upper (index n) ≤ X) (hb : X ≤ 4*root n) :
      adjacent n X ∧ cash K ≤ pred 1 n (cutoff j) X := by
    have hp : 0 < X := lt_of_lt_of_le (by unfold upper;positivity) ha
    have hh := hb.trans (MainWeight.root_bound hn)
    exact ⟨⟨ha,hb,hh⟩,central_estimate hk hg g.roof hp (hh.trans g.roof) h he
      (fun _ => prime_range hk g.roof hr hj ha hb) hc⟩
  refine ⟨by omega,?_⟩
  intro A i hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Bands.endpoints hr₀
    (by rw [sq];exact Nat.sqrt_le (8*n+1)) (Nat.lt_succ_sqrt' (8*n+1)) hu hi
  obtain ⟨ha,hb⟩ := hv _ h₁ h₂
  obtain ⟨hc,hd⟩ := hv _ h₃ h₄
  exact ⟨ha,hc,by linarith only [hb,hd,cash_pos hk]⟩

theorem root_large (hs : high s) (hn : threshold s j ≤ n) :
    cutoff j^2 ≤ root n := by
  have h₁ : cutoff j ≤ Bands.span s j :=
    Nat.le_self_pow (by have := hs.min; omega : 30*s≠0) _
  apply Nat.le_sqrt.mpr
  rw [← sq,← pow_mul]
  have ht : cutoff j ^ (2*2) ≤ threshold s j :=
    Nat.pow_le_pow_left (by omega : cutoff j ≤ 4*Bands.span s j) 4
  omega

end
end Central
namespace Central
open Finset Sift SplitSieve Bilinear Straight Joint
open RootMoment (drift bias)
open MainWeight (root Fine)
open Bands (span' threshold)
open scoped Classical
noncomputable section
variable {P S B T : Finset ℕ} {k n X Z Y K L H D j m i p q r s d M R A b c l N U J : ℕ}
variable {u v t h δ : ℝ}

theorem cost_small (hk : 0 < K) : ∃ i, ∀ Z ≥ i, Joint.cost Z K ≤ cash K/2 := by
  have hp := cash_pos hk
  obtain ⟨i,hi⟩ := exists_nat_ge
    (4*K*(K+1:ℝ)*(2*Real.exp (4*(K+7)))/(cash K/2))
  refine ⟨i+1,fun Z hz => ?_⟩
  have hh : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  rw [Joint.cost,MainWeight.lossFactor,div_mul_eq_mul_div,div_le_iff₀ hh,mul_comm (cash K / 2)]
  exact (div_le_iff₀ (by positivity)).mp (hi.trans (by exact_mod_cast (show i ≤ Z by omega)))

def large (s n : ℕ) := ∃ j, threshold s j ≤ n ∧ n < threshold s (j+1) ∧
  Spike 1 n (span' s j) j (241*s) s

theorem alternative (hs : high s) : ∃ N, ∀ n ≥ N, ¬ GoalAt n →
    large s n ∨ dry n (241*s) (index n) := by
  have hu := hs.min
  have hk : 0 < 241*s := by omega
  obtain ⟨i,hi⟩ := late hk (241*s) s
  obtain ⟨k,hk'⟩ := cost_small hk
  obtain ⟨b,hb⟩ := full_late hk
  refine ⟨threshold s (3+i+k+b),?_⟩
  intro n hn hf
  obtain ⟨j,hj,ha,ha'⟩ := greedy_step (threshold s) (Bands.threshold_large (by omega)) hn
  refine or_iff_not_imp_right.mpr fun hd => ?_
  have hz := Bands.index_le j
  have hg := hi (cutoff j) (by omega)
  have hr := root_large hs ha
  have h₀ : 2^j*2 ≤ index n := Nat.le_log_of_pow_le (by decide)
    (by rw [pow_mul];exact hr)
  have hh := hb (index n) (by have := Nat.lt_two_pow_self (n:=j); omega)
  have g := base_second hs ha ha' hg.wide
  have hc := central g hg.ready.fine hk hr (by omega) hh hd (hk' _ (by omega))
  exact ⟨j,ha,ha',panelT_bias g hg.ready.fine (Or.inl rfl) hc (cash_covers hs) hf⟩

def leftOver (s X : ℕ) := (range (X+1)).filter fun n => 0 < n ∧ ¬GoalAt n ∧ ¬large s n

theorem main (hl : 0 < l) (hs : high s) (hk : 2*l ≤ 241*s) :
    ∃ X₀, ∀ X ≥ X₀, (leftOver s X).card^(2*l) ≤ X^(l+1) := by
  obtain ⟨N,hN⟩ := alternative hs
  obtain ⟨X₁,h₁⟩ := exceptional (by omega : 0 < 2*l) hk
  let c := N+1
  refine ⟨X₁+c^(4*l)+1,?_⟩
  intro X hx
  have hp : 1 ≤ X := by omega
  have ht : leftOver s X ⊆ range N ∪ bad (241*s) X := by
    intro n hn
    obtain ⟨hn,_,hf,hh⟩ := mem_filter.mp hn
    rw [mem_union,mem_range]
    exact (lt_or_ge n N).imp id fun h =>
      mem_filter.mpr ⟨hn,(hN n h hf).resolve_left hh⟩
  let B := max 1 (bad (241*s) X).card
  have h₂ : B^(4*l) ≤ X^(2*l+1) := by
    have h := h₁ X (by omega)
    rw [← mul_assoc,show 2*2=4 by rfl] at h
    unfold B
    rcases le_total 1 (bad (241*s) X).card with hr | hr
    · rwa [max_eq_right hr]
    rw [max_eq_left hr,one_pow]
    exact Nat.one_le_pow _ _ hp
  have h₃ : (leftOver s X).card ≤ c*B := by
    apply ((card_le_card ht).trans (card_union_le ..)).trans
    rw [card_range,show c=N+1 by rfl,add_mul,one_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (show 1 ≤ B from le_max_left ..)) (le_max_right ..)
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [← pow_mul,← pow_mul,show 2*l*2=4*l by ring,show (l+1)*2=1+(2*l+1) by ring,pow_add X 1,pow_one]
  apply (Nat.pow_le_pow_left h₃ _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul (by omega) h₂

end
end Central

end A262954
