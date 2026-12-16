import WideFaults
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

structure HighWitness (l n p Y : ℕ) : Prop where
  prime : p.Prime
  dvd : p ∣ Y
  shift : (Y-32).Prime
  high : (2*n+1:ℝ)*lg p < n*lg Y
  bound : Y ≤ p^l
  used : ∃ i ≥ 2, p ∣ a i ∧ Y ≤ a (i+1)

lemma HighWitness.wide (h : HighWitness l n p Y) : WideStep n p := by
  obtain ⟨i,hi,hd,hy⟩ := h.used
  have hpos := h.shift.two_le
  exact ⟨h.prime,i,hi,hd,h.high.trans_le (mul_le_mul_of_nonneg_left (lg_le (by omega) hy)
    (Nat.cast_nonneg _))⟩

def AboveSquare (l n : ℕ) (H : ℝ) : Prop :=
  ∃ p Y, H < 2*l*lg p ∧ lg p ≤ H ∧ HighWitness l n p Y

lemma CapUp.joint_le_min (h : CapUp H i) (he : (a i).minFac = p) :
    joint i = p ∨ joint i*p ≤ a i := by
  have hi := h.1
  have hx := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hd := Nat.minFac_dvd (a i)
  rw [he] at hp hd
  have hs := joint_spec (by omega : 2 ≤ i)
  rcases eq_or_ne (joint i) p with hq|hq
  · exact Or.inl hq
  exact Or.inr (Nat.le_of_dvd (by omega)
    (((Nat.coprime_primes hs.2.1 hp).mpr hq).mul_dvd_of_dvd_of_dvd hs.2.2.1 hd))

lemma cross_log_transfer (hn : 1 ≤ n) (hP : 0 < R)
    (h1 : (n:ℝ)*J ≤ (n+1:ℝ)*R)
    (h2 : (2*n+4:ℝ)*R < n*H) : (2*n+1:ℝ)*J < n*H := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2*n+1)
  have h4 := mul_lt_mul_of_pos_left h2 (by positivity : (0:ℝ) < n)
  have h5 := mul_nonneg (show (0:ℝ) ≤ n-1 by linarith) hP.le
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) n)
  linarith

lemma CapUp.high_direct (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hn : 1 ≤ n) (hd : FullUp H i) (he : (a i).minFac = p)
    (hbig : (2*n+4:ℝ)*lg p < n*H) : AboveSquare l n H := by
  have hp := h.full_direct hr ht hd
  rw [he] at hp
  have hl := lg_pos hp.prime.one_lt
  have hi := h.1
  have h2 : 2 ≤ i := by omega
  have hx := (a_odd_and_ge_35 h2).2
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hh := h.sizes.2.1
  have hxy := lt_of_lg (by omega : 0 < a (i+1)) (h.sizes.1.trans_lt hh)
  have hpd : p ∣ a i := he ▸ Nat.minFac_dvd _
  have hu : H < 2*lg (a (i+1)) := by linarith [ht.positive]
  have hpr (j : ℕ) (hj : 1 ≤ j) : (a j-32).Prime :=
    sub_32_mapsTo (Set.mem_Ici.mpr hj)
  by_cases hhi : (2*n+1:ℝ)*lg p < n*lg (a i)
  · have hb := (ht.lift hr h2 hp.prime hpd hu).2.2
    exact ⟨p,a i,hp.lo,by linarith [hp.hi],hp.prime,hpd,hpr i (by omega),hhi,
      hxy.le.trans hb,⟨i,h2,hpd,hxy.le⟩⟩
  have hs := joint_spec h2
  obtain ⟨_,hlo,hb⟩ := ht.lift hr h2 hs.2.1 hs.2.2.1 hu
  have hq := lg_le hs.2.1.pos (Nat.le_of_dvd (by omega) hs.2.2.1)
  have hq' : (n:ℝ)*lg (joint i) ≤ (n+1:ℝ)*lg p := by
    rcases h.joint_le_min he with he'|hle
    · rw [he']; linarith
    have hl' := lg_le (Nat.mul_pos hs.2.1.pos hp.prime.pos) hle
    rw [lg_prod hs.2.1.pos hp.prime.pos] at hl'
    linarith [mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨joint i,a (i+1),hlo,hq.trans h.sizes.1,hs.2.1,hs.2.2.2,hpr _ (by omega),
    (cross_log_transfer hn hl hq' hbig).trans_le
      (mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg _)),hb,⟨i,h2,hs.2.2.1,le_rfl⟩⟩


lemma CapUp.high_indirect (h : CapUp H i) (hr : Regime l B) (ht : HighEnough l B H)
    (hd : ¬FullUp H i)
    (hbig : (2*n+4:ℝ)*lg (joint (i-2)) < n*H) : AboveSquare l n H := by
  obtain ⟨hq,hqH,hx,d,hd2,_,he⟩ := h.full_indirect hd
  obtain ⟨hp,_,hb,hne⟩ := h.full_indirect_source hr ht hd
  have hl := lg_pos hp.prime.one_lt
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i-2)
  have hidx : i-2+1 = i-1 := by omega
  have hpd := hs.2.2.2
  rw [hidx] at hpd
  have hpd' := hpd
  rw [he] at hpd'
  have hdiv := (hp.prime.dvd_mul.mp hpd').resolve_left (fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp.prime hq).mp h))
  have hle := lg_le hp.prime.pos (Nat.le_of_dvd (by omega) hdiv)
  refine ⟨joint (i-2),a (i-1),hp.lo,by linarith [hp.hi],hp.prime,hpd,
    sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ i-1)),?_,hb,
    ⟨i-2,hs.1,hs.2.2.1,by rw [hidx]⟩⟩
  rw [he,lg_prod hq.pos (by omega)]
  linarith [mul_le_mul_of_nonneg_left hqH.le (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)]

lemma high_or_close (hnp : ¬Perm) (hr : Regime l B) (ht : HighEnough l B H)
    (hn : 1 ≤ n) (hno : ¬AboveSquare l n H) :
    ∃ p, FullSource l H p ∧ (n:ℝ)*H ≤ (2*n+4:ℝ)*lg p := by
  classical
  obtain ⟨T,hT,hs⟩ := cap_up_set hnp ht.start
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hu := hs i hi
  refine ⟨_,hu.square_source hr ht,le_of_not_gt ?_⟩
  unfold squareSource
  split
  · exact fun hbig => hno (hu.high_direct hr ht hn ‹_› rfl hbig)
  exact fun hbig => hno (hu.high_indirect hr ht ‹_› hbig)

#print axioms high_or_close
