import Pointwise
import Change
namespace A270706
open Finset Real
noncomputable section

lemma unit_energy {B D X A Y : ℕ} {ε : ℝ} (ht : TailSmall B ε) :
    ∑ w ∈ band 1 B D, ‖coeff 1 D X A Y w‖^2 ≤
      16*X*(1+log D + 2*X*ε) := by
  let s := (denoms 1 D).filter (B < ·)
  have h1 : s ⊆ Icc 1 D := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have h2 := ht s (fun q hq => (mem_filter.mp hq).2)
  rw [band,sum_sigma]
  calc
    _ ≤ ∑ q ∈ s, 16*X*(1/(q:ℝ)+2*X*fall q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq0,hqd⟩ := mem_Icc.mp (h1 hq)
      obtain ⟨hlo,hhi⟩ := weight_interval (Nat.div_pos hqd hq0)
      have hc : |mainWeight 1 (D/q)| ≤ 2 := by rwa [abs_of_nonneg (by linarith)]
      by_cases he : 2 ∣ q
      · have hz : chi q = 0 := by unfold chi; split_ifs <;> omega
        have hr (i : ℕ) : coeff 1 D X A Y ⟨q,i⟩ = 0 := by simp [coeff,amp,hz]
        simp only [hr,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
        unfold fall; positivity
      have hco : (4*1).Coprime q := by
        simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr he).pow_left 2
      rw [show (16:ℝ) = 4*2^2 by norm_num]
      exact coeff_row hq0 hco hc
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum]
      gcongr
      exact sum_recip h1

def offset (Y n : ℕ) := 8*n+1-Y
def originX (b X : ℕ) := b*X+1

lemma term_offset {Y n : ℕ} (hy : Y ≤ 8*n+1) (b X x : ℕ) :
    term 1 (originX b X) Y (offset Y n) x = shift n ((b*X+x:ℕ)+1:ℤ) := by
  unfold term originX G shift offset
  rw [Int.natCast_sub hy]
  push_cast
  ring

lemma one_row {Y n q : ℕ} (hy : Y ≤ 8*n+1) (hq : 1 < q) (D X b : ℕ) :
    row n D X b q = ∑ i ∈ nums q,
      (coeff 1 D X (originX b X) Y ⟨q,i⟩ * wave (phase 1 ⟨q,i⟩ * offset Y n)).re := by
  unfold row segment rwave ram
  simp only [if_neg hq.ne',zero_add]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold coeff quarticSum
  rw [mul_sum,mul_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [←term_offset hy b X x]
  have hh := split_wave (w := ⟨q,i⟩) (P := 1) (A := originX b X)
    (Y := Y) (j := offset Y n) (x := x) (show 0 < q by omega)
  dsimp only at hh ⊢
  rw [hh,←Complex.re_ofReal_mul]
  congr 1
  ring


def Within (E : Finset ℕ) (Y N : ℕ) :=
  ∀ n ∈ E, Y < 8*n+1 ∧ 8*n+1 ≤ Y+N

lemma Within.sub {E : Finset ℕ} {Y N : ℕ} (h : Within E Y N) :
    E.image (offset Y) ⊆ Icc 1 N := by
  intro j hj
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  have := h n hn
  rw [mem_Icc,offset]
  omega

lemma Within.inj {E : Finset ℕ} {Y N : ℕ} (h : Within E Y N) :
    Set.InjOn (offset Y) (E : Set ℕ) := by
  intro n hn m hm he
  have h1 := h n hn
  have h2 := h m hm
  unfold offset at he
  omega

lemma one_spectral {E : Finset ℕ} {Y N D B : ℕ} {ε : ℝ}
    (h : Within E Y N) (hd : 0 < D) (hN : N ≤ D^2)
    (hb : 1 ≤ B) (ht : TailSmall B ε)
    {v : Finset ℕ} (hv : v ⊆ Icc (B+1) D) (X b : ℕ) :
    (∑ n ∈ E, ∑ q ∈ v, row n D X b q)^2 ≤
      16*X*(1+log D + 2*X*ε)*(8*(D:ℝ)^2*E.card) := by
  let J := v.sigma nums
  have hJ : J ⊆ band 1 B D := by
    intro w hw
    obtain ⟨hq,hi⟩ := mem_sigma.mp hw
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hv hq)
    exact mem_band.mpr ⟨mem_sigma.mpr ⟨mem_den.mpr
      ⟨⟨by omega,hhi⟩,Nat.coprime_one_right _⟩,hi⟩,by omega⟩
  let F := E.image (offset Y)
  have hs : F ⊆ Icc 1 (D^2) := h.sub.trans (Icc_subset_Icc le_rfl hN)
  have he : (∑ n ∈ E, ∑ q ∈ v, row n D X b q) =
      (oscillation 1 D X (originX b X) Y J F).re := by
    unfold oscillation F
    simp_rw [sum_image h.inj,mul_sum]
    rw [sum_comm (s := J),Complex.re_sum]
    apply sum_congr rfl
    intro n hn
    rw [show J = v.sigma nums from rfl,sum_sigma,Complex.re_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [Complex.re_sum]
    exact one_row (h n hn).1.le (lt_of_le_of_lt hb (mem_Icc.mp (hv hq)).1) D X b
  have hh := spectral_bound (pow_pos hd 2) le_rfl hs
    (show J ⊆ freqs 1 D from fun w hw => (mem_band.mp (hJ hw)).1)
    (coeff 1 D X (originX b X) Y)
  rw [show F.card = E.card from card_image_of_injOn h.inj,Nat.cast_pow] at hh
  rw [he,←sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans (unit_energy ht)


def dark (n X b : ℕ) : Prop :=
  ∀ x ∈ range X, divisorWave 1 (cutoff n) (shift n ((b*X+x:ℕ)+1:ℤ)) = 0

lemma edge_sum {E : Finset ℕ} {Y N D H X b : ℕ}
    (h : Within E Y N) (hd : 0 < D) (hN : D ≤ N)
    (ht : ∀ n ∈ E, D ≤ cutoff n ∧ cutoff n ≤ D+H)
    (hz : ∀ n ∈ E, dark n X b) :
    ∑ n ∈ E, ∑ q ∈ Icc 1 D, row n D X b q ≤ (X:ℝ)*H*(3*(N:ℝ)/D) := by
  let T := fun j => cutoff ((Y+j)/8)
  have he (n) (hn : n ∈ E) : T (offset Y n) = cutoff n := by
    have := h n hn
    unfold T offset
    rw [show (Y+(8*n+1-Y))/8 = n by omega]
  have h1 := block_change (P := 1) (A := originX b X) (X := X) (Y := Y)
    (T := T) (H := H) h.sub hd hN
    (by
      intro j hj
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      rw [he n hn]
      exact ht n hn)
    (by
      intro j hj x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      rw [he n hn,term_offset (h n hn).1.le]
      exact hz n hn x hx)
  apply le_trans _ ((Complex.re_le_norm _).trans h1)
  unfold block
  rw [sum_image h.inj,Complex.re_sum]
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  simp only [row,segment,mul_sum,rwave]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [term_offset (h n hn).1.le,Complex.intCast_re,full_transform hd]

lemma balance_loss {e X W D N H u v F : ℝ}
    (hf : 0 ≤ F) (he : 0 ≤ e) (hx : 0 < X) (hw : 0 < W) (hd : 0 < D)
    (hm : e*X ≤ 8*W*u)
    (ht : v^2 ≤ 16*X*F*(8*D^2*e))
    (hs : u+v ≤ X*H*(3*N/D)) :
    e*X ≤ 48*W*H*N*X/D ∨ e*X ≤ 32768*W^2*D^2*F := by
  by_cases h0 : e = 0
  · right
    subst e
    rw [zero_mul]
    positivity
  have hp := lt_of_le_of_ne he (Ne.symm h0)
  by_cases h : e*X ≤ 48*W*H*N*X/D
  · exact Or.inl h
  right
  have h1 : e*X ≤ -(16*W*v) := by
    have hh := mul_le_mul_of_nonneg_left hs hw.le
    push Not at h
    simp only [div_eq_mul_inv] at h hh
    linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg he hx.le) h1 2
  apply le_of_mul_le_mul_right _ (mul_pos hp hx)
  linear_combination h2 + 256*W^2*ht


def errorSize (D H N X B : ℕ) (ε : ℝ) :=
  48*penalty B*H*N*X/D + 32768*(penalty B)^2*(D:ℝ)^2*(1+log D + 2*X*ε)

lemma dark_bound {E : Finset ℕ} {Y N D H X b B : ℕ} {ε : ℝ}
    (h : Within E Y N) (hd : 0 < D) (hN : D ≤ N) (hN' : N ≤ D^2)
    (ht : ∀ n ∈ E, D ≤ cutoff n ∧ cutoff n ≤ D+H)
    (hz : ∀ n ∈ E, dark n X b)
    (hb : 2 ≤ B) (hB : B^rangePower ≤ D) (hx : X ≤ D)
    (hX : 80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X)
    (he : 0 ≤ ε) (he' : TailSmall B ε) :
    (E.card:ℝ)*X ≤ errorSize D H N X B ε := by
  obtain ⟨u,hu1,hu2,hu⟩ := major_lower hb
  have hu' : u ⊆ Icc 1 D := hu2.trans (Icc_subset_Icc le_rfl hB)
  let v := Icc 1 D \ u
  have hv : v ⊆ Icc (B+1) D := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp h1
    exact mem_Icc.mpr ⟨lt_of_not_ge fun e => h2 (hu1 (mem_Icc.mpr ⟨hlo,e⟩)),hhi⟩
  have hm := sum_le_sum (s := E) (fun n _ => hu hB hx hX n b)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at hm
  have hs : (∑ n ∈ E, ∑ q ∈ u, row n D X b q)+(∑ n ∈ E, ∑ q ∈ v, row n D X b q)
      ≤ (X:ℝ)*H*(3*(N:ℝ)/D) := by
    rw [add_comm,←sum_add_distrib]
    simp only [v,sum_sdiff hu']
    exact edge_sum h hd hN ht hz
  have hp := penalty_pos hb
  have hx' : 0 < (X:ℝ) :=
    lt_of_lt_of_le (by have : 0 < B := (by omega); positivity) hX
  have hf : 0 ≤ 1+log D + 2*X*ε := by
    have hl := log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hd)
    positivity
  have hh := one_spectral h hd hN' (show 1 ≤ B by omega) he' hv X b
  unfold errorSize
  rcases balance_loss hf (Nat.cast_nonneg _) hx' hp (by positivity) hm hh hs with ha|ha
  · exact ha.trans (le_add_of_nonneg_right (by positivity))
  · exact ha.trans (le_add_of_nonneg_left (by positivity))


theorem interval_bound {E : Finset ℕ} {Y N D H X B : ℕ} {ε : ℝ}
    (h : Within E Y N) (hd : 0 < D) (hN : D ≤ N) (hN' : N ≤ D^2)
    (ht : ∀ n ∈ E, D ≤ cutoff n ∧ cutoff n ≤ D+H)
    (hf : ∀ n ∈ E, ¬DoubleRep n) (hg : G (3*X) < D)
    (hb : 2 ≤ B) (hB : B^rangePower ≤ D) (hx : X ≤ D)
    (hX : 80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X)
    (he : 0 ≤ ε) (he' : TailSmall B ε) :
    (E.card:ℝ)*X ≤ 3*errorSize D H N X B ε := by
  classical
  let F := fun b => E.filter fun n => dark n X b
  have hs : E ⊆ (range 3).biUnion F := by
    intro n hn
    obtain ⟨b,hb',hz⟩ := vanished_waves (hg.trans_le (ht n hn).1) (hf n hn)
    exact mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨hn,hz⟩⟩
  have h1 (b : ℕ) : ((F b).card:ℝ)*X ≤ errorSize D H N X B ε := by
    have hsub : F b ⊆ E := filter_subset _ _
    exact dark_bound (fun n hn => h n (hsub hn)) hd hN hN'
      (fun n hn => ht n (hsub hn)) (b := b) (fun n hn => (mem_filter.mp hn).2)
      hb hB hx hX he he'
  have h2 : (E.card:ℝ) ≤ ∑ b ∈ range 3, ((F b).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans
  rw [sum_mul]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s := range 3) (fun b _ => h1 b)

end
end A270706
#print axioms A270706.interval_bound
