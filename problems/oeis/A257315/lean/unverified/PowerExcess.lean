import PowerActive
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

lemma low_first (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (hx : 1 < X) (ht : HighEnough l B (lg X))
    (hB : B^(4*l) ≤ X) (h3 : a 3 ≤ X) :
    ∃ p > X, ∃ Y ≤ X^(highWidth l), HighWitness l (lowDepth l m X) p Y ∧
      (allThrough p Y).card ≤ lowLimit l m X := by
  have hl := hr.1
  have hw : 2*l ≤ highWidth l := by unfold highWidth; nlinarith
  have hm' : 1 ≤ m := by omega
  have ha : (X^(2*l))^2 ≤ X^(2*highWidth l) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hlw : (nearPool l m (X^(2*l))).card ≤ lowTally l m X := pool_from_activity hm' ha
  obtain ⟨p,hp,Y,hY,hy⟩ := high_interval_at hnp hr hm
    (by unfold lowDepth; omega : 9*(lowTally l m X+1) ≤ lowDepth l m X) hlw hx ht
  have hpos := hy.shift.two_le
  have hpY := Nat.le_of_dvd (by omega) hy.dvd
  have hpl := hpY.trans hY
  have hbw : B ≤ X^(3*highWidth l) :=
    ((Nat.le_self_pow (by omega : 4*l ≠ 0) B).trans hB).trans (Nat.le_self_pow (by omega) _)
  have hcap : ∀ J ≤ 3*lg p, capCount J ≤ lowPeaks l X := by
    intro J hJ
    apply (peakSize_spec hnp hr hbw).1
    have hlog := lg_le hy.prime.pos hpl
    rw [lg_pow] at hlog
    rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  have hs : p^2 ≤ X^(2*highWidth l) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left hpl _
  have hcnt := hy.wide.few_to hnp hr hm (by unfold lowDepth; omega)
    (by omega) (by omega) hcap (pool_from_activity hm' hs)
  obtain ⟨Z,hZ,hz,hc⟩ := hy.first (by unfold lowDepth; omega)
  exact ⟨p,hp,Z,hZ.trans hY,hz,hc.trans (Nat.add_le_add_right hcnt 1)⟩

lemma low_excess (hnp : ¬Perm) (hr : Regime l B) (hm : l ≤ m)
    (ha : Few (activeCount m (2*m-1))) (hp : Few peakSize) : AllExcess (highWidth l) := by
  intro k hk b
  have hl := hr.1
  obtain ⟨hf,hg⟩ := low_estimates hl ha hp
  obtain ⟨U,hU⟩ := hf k hk
  obtain ⟨V,hV⟩ := hg k hk
  obtain ⟨D,hs⟩ := seal_exists hnp b
  let T := max (max U V) (max (max D (a 3)) (max (capped 4) (B^(4*l))))
  refine ⟨T,fun X hX => ?_⟩
  unfold T at hX
  have hx : 1 < X := by have := hs.1; omega
  have hB := hr.2.1
  have hbase := (Nat.pow_le_pow_right (by omega : 0 < B)
    (show 2*l ≤ 4*l by omega)).trans (by omega : B^(4*l) ≤ X)
  have ht : HighEnough l B (lg X) := by
    refine ⟨lg_pos hx,lg_le (capped_pos (by decide)) (by omega),?_⟩
    have hh := lg_le (pow_pos (by omega : 0 < B) _) hbase
    rwa [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
  obtain ⟨p,hp',Y,hY,hy,hcnt⟩ := low_first hnp hr hm hx ht (by omega) (by omega)
  refine ⟨p,Y,hY,hy.prime,hp',hy.dvd,hy.shift,
    ⟨_,by unfold lowDepth; omega,hU X (by omega),?_⟩,
    (Nat.pow_le_pow_left hcnt _).trans_lt (hV X (by omega)),?_⟩
  · have hpos := hy.shift.two_le
    apply lt_of_lg (pow_pos (by omega) _)
    rw [lg_pow,lg_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
    exact hy.high
  obtain ⟨i,hi,hdi,hyi⟩ := hy.used
  have hi' := (a_odd_and_ge_35 hi).2
  have hlt : D < a i := lt_of_lt_of_le (by omega : D < p) (Nat.le_of_dvd (by omega) hdi)
  exact fun z hz hdz hle => hs.2 _ hi hlt p hy.prime hdi z hz hdz (hle.trans hyi)

#print axioms low_excess

