import Decay
import Control
namespace A270706
open Finset Real
noncomputable section

def ppIndex (q : ℕ) : ℕ × ℕ := (q.minFac,q.factorization q.minFac)

lemma pp_index {p : ℕ} (hp : p.Prime) (k : ℕ) : ppIndex (p^(k+1)) = (p,k+1) := by
  rw [ppIndex,minfac_pp hp,Nat.factorization_pow_self hp]

lemma heights_index {m : ℕ} (hm : 0 < m) :
    (heights m).image ppIndex ⊆ m.primeFactors ×ˢ range (m+1) := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨h1,h2⟩,p,k,hp,rfl⟩ := mem_heights.mp hq
  rw [pp_index hp]
  have h3 : k+1 ≤ p^(k+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)
  exact mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    (dvd_pow_self p (Nat.succ_ne_zero k)).trans h1,h2⟩,
    mem_range.mpr (Nat.lt_succ_of_le (h3.trans (Nat.le_of_dvd hm h1)))⟩

lemma prime_top {m p : ℕ} (hp : p ∈ m.primeFactors) : p.Prime ∧ p ≤ topSize m := by
  obtain ⟨h,h1,h2⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨h,topSize_max (mem_heights.mpr ⟨⟨h1,h2⟩,p,0,h,by simp⟩)⟩

lemma envelope_weight (m : ℕ) (hm : 0 < m) :
    (∑ q ∈ heights m, log q * envelope q) ≤ 38400*log (topSize m) := by
  let g := fun t : ℕ × ℕ => 48*(log t.1/t.1)*(t.2/dy t.2)
  have hi : Set.InjOn ppIndex (heights m) := by
    intro q hq r hr e
    obtain ⟨p,k,hp,rfl⟩ := (mem_heights.mp hq).2
    obtain ⟨t,j,ht,rfl⟩ := (mem_heights.mp hr).2
    rw [pp_index hp,pp_index ht] at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    rw [h]
  calc
    _ = ∑ t ∈ (heights m).image ppIndex, g t := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro q hq
      obtain ⟨p,k,hp,rfl⟩ := (mem_heights.mp hq).2
      rw [pp_index hp,envelope_pp hp,Nat.cast_pow,Real.log_pow]
      dsimp only [g]
      ring
    _ ≤ ∑ t ∈ m.primeFactors ×ˢ range (m+1), g t := by
      apply sum_le_sum_of_subset_of_nonneg (heights_index hm)
      intro t ht _
      have hp := (prime_top (mem_product.mp ht).1).1
      have hh := log_nonneg (show (1:ℝ) ≤ t.1 by exact_mod_cast hp.one_lt.le)
      unfold g dy
      positivity
    _ ≤ ∑ p ∈ m.primeFactors, 19200*(log p/p) := by
      rw [sum_product]
      refine sum_le_sum fun p hp => ?_
      have h1 := (prime_top hp).1
      have hh := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h1.one_lt.le)
      dsimp only [g]
      rw [←mul_sum]
      convert (mul_le_mul_of_nonneg_left (dy_sum (m+1))
        (show 0 ≤ 48*(log p/p) by positivity)) using 1
      ring
    _ ≤ _ := by
      rw [←mul_sum]
      linarith [sum_prime_logs (s := m.primeFactors) (topSize_one m) (fun _ hp => prime_top hp)]

lemma rate_upper {m : ℕ} (hm : 1 < m) :
    rate envelope m ≤ 38403*log (topSize m) := by
  have hh := Nat.minFac_prime (show m ≠ 1 by omega)
  have he := (prime_top (Nat.mem_primeFactors.mpr
    ⟨hh,Nat.minFac_dvd m,by omega⟩)).2
  have hb : (2:ℝ) ≤ topSize m := by exact_mod_cast hh.two_le.trans he
  have hlog : 1/2 ≤ log (topSize m) := by
    apply le_trans _ (log_le_log (by norm_num) hb)
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold rate
  linarith [envelope_weight m (by omega)]

def degree : ℕ := 1000000

lemma mean_control {m : ℕ} (hm : 0 < m) :
    Control m degree envelope (rate envelope) := by
  refine rate_control hm (by decide) ?_ ?_
  · intro q _
    unfold envelope dy
    positivity
  · intro r _ hr
    have he : (degree:ℝ) = 1000000 := by norm_num [degree]
    rw [he]
    linarith [rate_upper hr,log_topSize (m := r)]


lemma pp_lcm {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : PP q)
    (hd : q ∣ a.lcm b) : q ∣ a ∨ q ∣ b := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne' hb.ne'),
    Nat.factorization_lcm ha.ne' hb.ne'] at hd
  rw [hp.pow_dvd_iff_le_factorization ha.ne',hp.pow_dvd_iff_le_factorization hb.ne']
  exact le_max_iff.mp hd

lemma cutoff_lcm (B : ℕ) : ∃ m : ℕ, 0 < m ∧ (∀ d ∈ Icc 1 B, d ∣ m) ∧
    ∀ q ∈ heights m, q ≤ B := by
  induction B with
  | zero =>
    refine ⟨1,by decide,by simp,?_⟩
    intro q hq
    obtain ⟨⟨hd,_⟩,p,k,hp,rfl⟩ := mem_heights.mp hq
    exact False.elim ((one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).not_ge
      (Nat.le_of_dvd (by decide) hd))
  | succ B ih =>
    obtain ⟨m,hm,h1,h2⟩ := ih
    have hb := Nat.succ_pos B
    refine ⟨m.lcm (B+1),Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hb.ne'),?_,?_⟩
    · intro d hd
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
      rcases hhi.eq_or_lt with rfl|ht
      · exact Nat.dvd_lcm_right .. 
      exact (h1 d (mem_Icc.mpr ⟨hlo,Nat.le_of_lt_succ ht⟩)).trans (Nat.dvd_lcm_left ..)
    · intro q hq
      obtain ⟨⟨hd,_⟩,hp⟩ := mem_heights.mp hq
      rcases pp_lcm hm hb hp hd with h|h
      · exact Nat.le_succ_of_le (h2 q (mem_heights.mpr ⟨⟨h,hm.ne'⟩,hp⟩))
      · exact Nat.le_of_dvd hb h

def rangePower : ℕ := 160000000000

theorem uniform_major {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
      ∀ n : ℕ, 1 ≤ 2*(∑ q ∈ u, coeffMean n q)*(38403*log B)^degree := by
  obtain ⟨m,hm,hd,ht⟩ := cutoff_lcm B
  have hm1 : 1 < m := Nat.le_of_dvd hm (hd 2 (mem_Icc.mpr ⟨by decide,hb⟩))
  have hs := mean_control hm
  have htm := topSize_one m
  have hh := log_le_log (by positivity : (0:ℝ)<topSize m)
    (show (topSize m:ℝ) ≤ B by exact_mod_cast topSize_le (by omega) ht)
  have hr : rate envelope m ≤ 38403*log B := by linarith [rate_upper hm1]
  have hlg : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  let L := rangePower * log B
  have he : (degree:ℝ) = 1000000 := by norm_num [degree]
  have he' : (rangePower:ℝ) = 160000000000 := by norm_num [rangePower]
  have hl : log B+4*degree*rate envelope m < L := by
    unfold L
    rw [he,he']
    linarith
  have hw := hs.nonneg m dvd_rfl
  obtain ⟨u,hu,hh'⟩ := cut_positive hm hs (show 4*degree*rate envelope m < L by linarith)
  refine ⟨u,?_,?_,?_⟩
  · intro d h
    apply hu.2.2 _ (Nat.mem_divisors.mpr ⟨hd d h,hm.ne'⟩)
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have hlog := log_le_log (by positivity : (0:ℝ)<d)
      (by exact_mod_cast h2 : (d:ℝ) ≤ B)
    linarith [show 0 ≤ (degree:ℝ)*rate envelope m by positivity]
  · intro d h
    have hd' := Nat.pos_of_mem_divisors (hu.1 h)
    refine mem_Icc.mpr ⟨hd',?_⟩
    have hb' : 0 < B := by omega
    have ht' : (d:ℝ) ≤ (B:ℝ)^rangePower := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      exact hu.2.1 _ h
    exact_mod_cast ht'
  · intro n
    have hw1 : 1 ≤ rate envelope 1 := by
      have h := rate_base (m := 1) (β := envelope)
        (fun q _ => by unfold envelope dy; positivity)
      linarith [log_topSize (m := 1)]
    have hf := mean_law m n
    have ha := hh' _ hf
    have hc := mass_lower hm hs hw1 dvd_rfl hf
    apply hc.trans
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hw hr _) (by positivity)
      (by linarith [hf.mass_pos hm])


end
end A270706
#print axioms A270706.uniform_major
