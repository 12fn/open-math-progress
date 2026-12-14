import OMAStatements.S_oeis_a234429

open Finset Real

namespace A234429

def primeWindow (t : ℕ) : Finset ℕ :=
  Nat.primesLE (10^(t+5)) \ Nat.primesLE (10^(t+2))

lemma size_for_window (t : ℕ) : (t+5)^2 ≤ 10^(t+2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=t+2+1 by omega,pow_succ 10 (t+2)]
    calc
      _ ≤ (2*(t+5))^2 := Nat.pow_le_pow_left (by omega) 2
      _ = (t+5)^2*4 := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by decide)

lemma prime_window_size (t : ℕ) : 10^(t+5) ≤ 100*(t+5)*(primeWindow t).card := by
  let l := t+2
  let k := t+5
  let L := 10^l
  let N := 10^k
  have hrel : N=1000*L := by dsimp [N,L,k,l]; rw [show t+5=t+2+3 by omega,pow_add]; ring
  have hl : 2≤l := by dsimp [l]; omega
  have hk : k=l+3 := by rfl
  have hs : k^2 ≤ L := size_for_window t
  have hL : 1<(L:ℝ) := by exact_mod_cast (show 1<L by nlinarith only [hs,hl,hk])
  have hN : 1<(N:ℝ) := by rw [hrel]; push_cast; linarith
  have hlogL : log L = l*log 10 := by simp [L,log_pow]
  have hlogN : log N = k*log 10 := by simp [N,log_pow]
  have h10lo : 1 < log 10 := by linarith [log_ten_eq,log_two_gt_d9,log_five_gt_d9]
  have h10hi : log 10 < 3 := by linarith [log_ten_eq,log_two_lt_d9,log_five_lt_d9]
  have h4 : log 4 < 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have he := (div_le_iff₀ (log_pos hN)).mp (Chebyshev.pi_ge N)
  have hcorr : log ((N:ℝ)+1) ≤ (k+1)*log 10 := calc
    _ ≤ log ((N:ℝ)*10) := log_le_log (by positivity) (by linarith)
    _ = _ := by rw [log_mul (by positivity) (by norm_num),hlogN]; ring
  rw [hlogN] at he
  have hsR : (k:ℝ)^2 ≤ L := by exact_mod_cast hs
  have hrelR : (N:ℝ)=1000*L := by exact_mod_cast hrel
  have hkR : (k:ℝ)=l+3 := by exact_mod_cast hk
  have hlR : 2≤(l:ℝ) := by exact_mod_cast hl
  have hkpos : 0 < (k:ℝ) := by linarith
  have hsmall : (k+1:ℝ)*3 ≤ (N:ℝ)/10 := by
    nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hprimeLower : (N:ℝ) ≤ 10*(k:ℝ)*N.primeCounting := by
    have hA : log ((N:ℝ)+1) ≤ (N:ℝ)/10 :=
      hcorr.trans ((mul_le_mul_of_nonneg_left h10hi.le (by positivity)).trans hsmall)
    have hB := mul_le_mul_of_nonneg_left (le_of_lt log_two_gt_d9) (show 0≤(N:ℝ) by positivity)
    have hC := mul_le_mul_of_nonneg_left h10hi.le
      (show 0 ≤ (N.primeCounting:ℝ)*k by positivity)
    nlinarith
  have hupper := Chebyshev.pi_le_log4_mul_div hL
  rw [Nat.floor_natCast,log_sqrt (by positivity),hlogL] at hupper
  have hlpos : 0 < (l:ℝ)*log 10/2 := by positivity
  have haux := (le_div_iff₀ hlpos).mp
    (show (L.primeCounting:ℝ)-√(L:ℝ) ≤ log 4 * L / ((l:ℝ)*log 10/2) by linarith)
  have hsqrt : (k:ℝ) ≤ √(L:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).2 hsR
  have hroot : √(L:ℝ)*l ≤ L := by
    calc
      _ ≤ √(L:ℝ)*√(L:ℝ) := by gcongr; linarith
      _ = _ := Real.mul_self_sqrt (by positivity)
  have hprimeUpper : (L.primeCounting:ℝ)*l ≤ 7*L := by
    have hA := mul_le_mul_of_nonneg_right h4.le (show 0≤(L:ℝ) by positivity)
    have hB := mul_le_mul_of_nonneg_left h10hi.le (show 0≤√(L:ℝ)*l by positivity)
    have hC := mul_le_mul_of_nonneg_left h10lo.le (show 0≤(L.primeCounting:ℝ)*l by positivity)
    nlinarith
  have hpk : (L.primeCounting:ℝ)*k ≤ 21*L := by
    have hscaled := mul_le_mul_of_nonneg_left
      (show (k:ℝ) ≤ 3*l by linarith) (show 0≤(L.primeCounting:ℝ) by positivity)
    linarith
  have hc : (primeWindow t).card + L.primeCounting = N.primeCounting := by
    have hsub : L.primesLE ⊆ N.primesLE := Nat.primesLE_mono (by omega)
    change (N.primesLE \ L.primesLE).card+_ = _
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.sub_add_cancel (by simpa only [← Nat.primesLE_card_eq_primeCounting] using Finset.card_le_card hsub)]
  have hcr : ((primeWindow t).card:ℝ)+L.primeCounting=N.primeCounting := by exact_mod_cast hc
  change N ≤ 100*k*(primeWindow t).card
  zify
  have hLow : N ≤ 10*k*N.primeCounting := by exact_mod_cast hprimeLower
  have hUp : L.primeCounting*k ≤ 21*L := by exact_mod_cast hpk
  have hm := congrArg (fun x : ℕ => k*x) hc
  exact_mod_cast (show N ≤ 100*k*(primeWindow t).card by
    nlinarith [hm,hrel])

end A234429
