import RootLoss
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}

lemma total_gain_on_prime (S : Finset ℕ) (hp : p.Prime) (hpY : p ≤ Y)
    (hh : ∀ i ∈ S, 3 ≤ i ∧ p ∣ a i ∧ a (i+1) ≤ Y ∧
      0 < gain i) :
    ∑ i ∈ S, gain i ≤ height Y - height p := by
  classical
  induction S using Finset.strongInductionOn generalizing Y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,Finset.sum_empty]
      exact sub_nonneg.mpr (height_mono hp.one_lt hpY)
    let j := S.max' h
    have hj : j ∈ S := S.max'_mem h
    obtain ⟨hj3,hpj,hjY,hgain⟩ := hh j hj
    have ha := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have ha' := (a_odd_and_ge_35 (by omega : 2 ≤ j+1)).2
    have hsum := ih (S.erase j) (Finset.erase_ssubset hj)
      (Nat.le_of_dvd (by omega) hpj) (by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        have hij := lt_of_le_of_ne (show i ≤ j from S.le_max' i hm) hne
        obtain ⟨hi3,hd,_,hg⟩ := hh i hm
        exact ⟨hi3,hd,later_ge (by omega) hij hp hd hpj,hg⟩)
    rw [← Finset.sum_erase_add _ _ hj]
    have he := (gain_spec hj3 hgain).2.2
    have hle := height_mono (by omega : 1 < a j) (adjusted_bounds hj3).1
    have := height_mono (by omega : 1 < a (j+1)) hjY
    linarith


def TinyGain (i : ℕ) : Prop := a (i+1)^2 < (a i).minFac^3

open scoped Classical in
noncomputable def rootSource (i : ℕ) : ℕ :=
  if TinyGain i then origin i else (a i).minFac

lemma TinyGain.prime (h : TinyGain i) (hi : 3 ≤ i) (hg : 0 < gain i) : LowPrime i := by
  by_contra hn
  have hs := (gain_other hi hg hn).1
  have hpos := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
  have hp := Nat.minFac_prime (by omega : a i ≠ 1)
  have hh := Nat.pow_le_pow_left hs 2
  rw [← pow_mul] at hh
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hp.pos (by decide : 3 ≤ 2*2)).trans hh)) h

lemma TinyGain.shape (h : TinyGain i) (hi : 4 ≤ i) (hg : 0 < gain i) :
    Shared (origin i) (i-2) ∧ ∃ d c, 2 ≤ d ∧ d < c ∧ c^2 < a i ∧
    a (i-1) = a i*d ∧ a (i+1) = a i*c ∧ origin i ∣ d ∧
    (a i*d-32).Prime ∧ (a i*c-32).Prime := by
  have hp := h.prime (by omega) hg
  obtain ⟨hs,hl,_,hd⟩ := origin_prime hi hg hp
  obtain ⟨d,c,hd2,hdc,_,h1,h2,h3,h4⟩ := split_prime_gain (by omega) hg hp.1 hp.2
  rw [h1] at hd
  have hd' := (hs.2.1.dvd_mul.mp hd).resolve_left (fun hh =>
    hl.ne ((Nat.prime_dvd_prime_iff_eq hs.2.1 hp.1).mp hh))
  refine ⟨hs,d,c,hd2,hdc,?_,h1,h2,hd',h3,h4.1⟩
  unfold TinyGain at h
  rw [hp.1.minFac_eq,h2,mul_pow,pow_succ (a i) 2] at h
  exact Nat.lt_of_mul_lt_mul_left h

lemma TinyGain.cube (h : TinyGain i) (hi : 4 ≤ i) (hg : 0 < gain i) :
    (origin i)^3 < a (i-1) := by
  obtain ⟨hs,d,c,hd,hdc,hc,hx,_,hd',_⟩ := h.shape hi hg
  have hl := Nat.le_of_dvd (by omega) hd'
  have hh := (Nat.pow_le_pow_left (hl.trans hdc.le) 2).trans_lt hc
  rw [hx,pow_succ]
  exact Nat.mul_lt_mul_of_lt_of_le hh hl (by omega)

lemma rootSource_active (hi : 4 ≤ i) (hg : 0 < gain i) (hiN : i < N) :
    ActiveRoot N (rootSource i) := by
  classical
  unfold rootSource
  split
  · rename_i ht
    obtain ⟨hs,_,_⟩ := ht.shape hi hg
    have hh := ht.cube hi hg
    refine ⟨hs.2.1,i-2,by omega,hs.1,hs.2.2.1,?_⟩
    rw [show i-2+1 = i-1 by omega]
    exact hh.le.trans (Nat.le_self_pow (by decide) _)
  · rename_i ht
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i)).2
    exact ⟨Nat.minFac_prime (by omega),i,hiN,by omega,Nat.minFac_dvd _,le_of_not_gt ht⟩

