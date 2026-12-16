import Fcut
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312

lemma loss_comparison {p k : ℕ} {S : Finset ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hk : k < p^2) (he : k - carmichael k = p) (hS : ∀ l ∈ S, Nat.Prime l) :
    Real.log (loss S k) - 1 ≤ Real.log p - Real.log (k-p:ℕ) := by
  obtain ⟨hpk,ho,hs,hn⟩ := witness_shape hp (by omega) hk he
  have hlt := two_lam_lt (by omega) ho hs hn
  have hk2 : k ≤ 2*p := by omega
  have hl := (loss_le hs ho hS).trans hk2
  have hp' := loss_pos hS k
  have h0 := lam_pos (show 0 < k by omega)
  have hi := Real.log_le_log (by positivity : 0 < ((loss S k * carmichael k:ℕ):ℝ))
    (Nat.cast_le.mpr hl)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hi
  rw [show k-p = carmichael k by omega]
  linarith only [hi,Real.log_two_lt_d9]

lemma loss_arith {R L A D B t ε : ℝ} (hL : R ≤ L) (h1 : 1 ≤ R) (ht : 0 < t)
    (ht1 : t ≤ 1) (htε : 3*t ≤ ε) (hbig : 42 / t^2 ≤ Real.log R)
    (hA : (1-t) * Real.log L ≤ A)
    (hD : (t-t^2)*L*A - 41*R ≤ t * D) (hB : D - 1 ≤ B) :
    (1-ε)*L*Real.log L ≤ B := by
  have hl0 : 0 ≤ L := by linarith
  have hlog := Real.log_le_log (by linarith : 0 < R) hL
  have hlog0 := Real.log_nonneg (h1.trans hL)
  have hbig' := (div_le_iff₀ (by positivity : 0 < t^2)).mp (hbig.trans hlog)
  have ha := mul_le_mul_of_nonneg_left hA
    (mul_nonneg (by nlinarith : 0 ≤ t-t^2) hl0)
  have hb := mul_le_mul_of_nonneg_right hbig' hl0
  have hc := mul_le_mul_of_nonneg_right htε
    (mul_nonneg ht.le (mul_nonneg hl0 hlog0))
  have hd : 0 ≤ t^3*L*Real.log L := by positivity
  apply le_of_mul_le_mul_left _ ht
  linarith only [ha,hb,hc,hd,hD,hL,h1,ht1,mul_le_mul_of_nonneg_left hB ht.le]

theorem close_regular {ε : ℝ} (hε : 0 < ε) :
    Regular fun _ p => ∀ k < p^2, k - carmichael k = p →
      (1-ε)*Real.log (Real.log p)*Real.log (Real.log (Real.log p)) ≤
        Real.log p - Real.log (k-p:ℕ) := by
  let t := min 1 (ε/3)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := min_le_left ..
  have hte : 3*t ≤ ε := by linarith [show t ≤ ε/3 from min_le_right ..]
  apply (uniform_count ht ht1).imp
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [cutoff_moduli ht,cutoff_size,eventually_ge_atTop 3,
    hlog.eventually (eventually_ge_atTop (42/t^2))] with R hQ hL hr hbig p hp hs hc k hk he
  have hr' : (3:ℝ) ≤ R := by exact_mod_cast hr
  have hlogR : 1 ≤ Real.log R := (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9])
  obtain ⟨hL,hL'⟩ := hL p hs
  obtain ⟨Q,hQ,hq,hsmall,hA⟩ := hQ
  obtain ⟨e,hgood⟩ := single_exception (by linarith : 2 ≤ (R:ℝ))
  have hl (l : ℕ) (hl : l ∈ (Nat.primesLE Q).erase e) :=
    Nat.mem_primesLE.mp (mem_of_mem_erase hl)
  have hq' := loss_sum (e:=e) (k:=k) ht ht1 ((Nat.cast_nonneg _).trans hL)
    hlogR hq hQ hsmall (by
      intro l h
      obtain ⟨hle,hpr⟩ := hl l h
      exact hc k hk he l (hle.trans hq) hpr (hgood l hpr
        (Nat.cast_le.mpr (hle.trans hq)) (mem_erase.mp h).1))
  exact loss_arith hL (by linarith) ht ht1 hte hbig (hA _ hL hL') hq'
    (loss_comparison hp ((level_ge R).trans_lt (scale_prime hs (by omega))) hk he
      (fun l h => (hl l h).2))
#print axioms close_regular
end OMA.A277312
