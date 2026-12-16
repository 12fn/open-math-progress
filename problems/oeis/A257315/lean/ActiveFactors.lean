import FlatSquare
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}

def NearActive (m s : ℕ) : Prop :=
  s.Prime ∧ ∃ i ≥ 2, s ∣ a i ∧ (2*m-1:ℝ)*lg s ≤ m*lg (a (i+1))

def NearFactor (l m p s : ℕ) : Prop :=
  NearActive m s ∧ p < s^(2*l) ∧ s ≤ p^2

def WithinTop (n p c : ℕ) : Prop :=
  2 ≤ c ∧ (n:ℝ)*lg c ≤ (n+1:ℝ)*lg p

lemma WithinTop.logs (hc : WithinTop n p c) (hn : 1 ≤ n) (hp : 1 < p) :
    0 < lg c ∧ lg c ≤ 2*lg p ∧ lg (p*c) = lg p + lg c ∧
      (2*n-1:ℝ)*lg c ≤ n*lg (p*c) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp' := lg_pos hp
  have hc' := lg_pos hc.1
  have h2 := hc.1
  have he := lg_prod (by omega : 0 < p) (by omega : 0 < c)
  refine ⟨hc',?_,he,?_⟩
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n)
    nlinarith [hc.2]
  rw [he]
  nlinarith [hc.2,mul_le_mul_of_nonneg_right hc.2 (Nat.cast_nonneg (α := ℝ) n)]

lemma WithinTop.near (hc : WithinTop n p c) (hm : 2 ≤ m) (hn : 4*m ≤ n)
    (hp : 1 < p) (hy : (n:ℝ)*lg (p*c) ≤ (n+1:ℝ)*lg y)
    (hs : s.Prime) (hd : s ∣ c) :
    (2*m-1:ℝ)*lg s ≤ m*lg y := by
  have hmn : (4:ℝ)*m ≤ n := by exact_mod_cast hn
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h2 := hc.1
  have hle := lg_le hs.pos (Nat.le_of_dvd (by omega) hd)
  obtain ⟨hpos,_,_,hv⟩ := hc.logs (by omega) hp
  apply (mul_le_mul_of_nonneg_left hle (by linarith : (0:ℝ) ≤ 2*m-1)).trans
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < n+1)
  linarith [mul_le_mul_of_nonneg_left (hv.trans hy) (Nat.cast_nonneg (α := ℝ) m),
    mul_nonneg (show (0:ℝ) ≤ n+1-3*m by linarith) hpos.le]


lemma WithinTop.factor (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m)
    (hn : 4*m ≤ n) (hp : p.Prime) (hb : B^(4*l) < p)
    (hs : s.Prime) (hd : s ∣ c) (hi : 2 ≤ i) (hdiv : s ∣ a i)
    (hy : (n:ℝ)*lg (p*c) ≤ (n+1:ℝ)*lg (a (i+1))) :
    NearFactor l m p s := by
  have hl := hr.1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 := hc.1
  obtain ⟨hc',hle,he,_⟩ := hc.logs (by omega) hp.one_lt
  have hlt : lg p < 2*lg (a (i+1)) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ n)
    nlinarith [mul_pos (by linarith : (0:ℝ) < n) hc',
      mul_nonneg (show (0:ℝ) ≤ n-1 by linarith) (show 0 ≤ lg (a (i+1)) from
        Real.log_natCast_nonneg _)]
  have hya := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
  have hpp := lt_of_lg (pow_pos (by omega : 0 < a (i+1)) 2)
    (x := p) (by rw [lg_pow]; norm_num; exact hlt)
  have hh := hr.at_divisor hi hs.two_le hdiv
  have hh' := hpp.trans_le (Nat.pow_le_pow_left hh 2)
  rw [← pow_mul,mul_comm l] at hh'
  refine ⟨⟨hs,i,hi,hdiv,hc.near (by omega) hn hp.one_lt hy hs hd⟩,?_,?_⟩
  · rcases le_total B s with h|h
    · rwa [max_eq_right h] at hh'
    rw [max_eq_left h] at hh'
    exact (hb.not_ge (hh'.le.trans (Nat.pow_le_pow_right (by have := hr.2.1; omega)
      (by omega)))).elim
  apply (Nat.le_of_dvd (by omega) hd).trans
  apply le_of_lg (pow_pos hp.pos _)
  rw [lg_pow]; norm_num; exact hle

lemma WithinTop.successor (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m)
    (hn : 4*m ≤ n) (hp : p.Prime) (hb : B^(4*l) < p) (hi : 2 ≤ i)
    (he : a i = p*c) (hu : (a (i+1)).Prime) (hd : a (i+1) ∣ c)
    (hy : (n:ℝ)*lg (p*c) ≤ (n+1:ℝ)*lg (a (i+1)^2)) :
    c = a (i+1) := by
  have hl := hr.1
  obtain ⟨hpos,_,he',hv⟩ := hc.logs (by omega) hp.one_lt
  obtain ⟨v,hv'⟩ := hd
  have h2 := hc.1
  by_contra! hne
  have hv2 : 2 ≤ v := by
    by_contra! h
    rcases (show v = 0 ∨ v = 1 by omega) with h0|h1
    · rw [h0,mul_zero] at hv'; omega
    rw [h1,mul_one] at hv'; omega
  have hctrl := hr.at_divisor hi hv2 (by rw [he,hv']; exact (dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hle := lg_le hu.pos hctrl
  rw [lg_pow] at hle hy
  norm_num at hy
  have hw : lg c = lg (a (i+1)) + lg v := by rw [hv',lg_prod hu.pos (by omega)]
  have hvpos := lg_pos hv2
  have hn' : (4:ℝ)*l ≤ n := by exact_mod_cast (show 4*l ≤ n by omega)
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  rcases le_total B v with h|h
  · rw [max_eq_right h] at hle
    nlinarith [mul_pos (show (0:ℝ) < 2*n-1-3*l by linarith) hvpos]
  rw [max_eq_left h] at hle
  have hlg := lg_lt (pow_pos (by have := hr.2.1; omega : 0 < B) _) hb
  rw [lg_pow,Nat.cast_mul,Nat.cast_ofNat] at hlg
  have hlg' : 4*lg (a (i+1)) < lg p := by linarith
  nlinarith [mul_pos (by linarith : (0:ℝ) < n) (sub_pos.mpr hlg'),
    mul_pos (by linarith : (0:ℝ) < n) hpos,
    mul_nonneg (show (0:ℝ) ≤ n-1 by linarith) (lg_pos hu.one_lt).le]


lemma WithinTop.all_active (hc : WithinTop n p c) (hr : Regime l B) (hm : l ≤ m)
    (hn : 4*m ≤ n) (hp : p.Prime) (hb : B^(4*l) < p) (hi : 4 ≤ i)
    (he : a i = p*c) (hne : a (i+1) ≠ p)
    (hy : (n:ℝ)*lg (p*c) ≤ (n+1:ℝ)*lg (capped (i+1))) :
    ∀ s : ℕ, s.Prime → s ∣ c → NearFactor l m p s := by
  intro s hs hd
  by_cases hu : (a (i+1)).Prime
  · have hud := (prime_neighbors (by omega : 3 ≤ i+1) hu).1
    rw [Nat.add_sub_cancel,he] at hud
    have hdv := (hu.dvd_mul.mp hud).resolve_left
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq hu hp).mp h))
    have hcap : capped (i+1) ≤ a (i+1+1) ∧ capped (i+1) ≤ a (i+1)^2 := by
      unfold capped; rw [if_pos hu]; omega
    have hc' := hc.successor hr hm hn hp hb (by omega) he hu hdv
      (hy.trans (mul_le_mul_of_nonneg_left (lg_le (capped_pos (by omega)) hcap.2) (by positivity)))
    exact hc.factor hr hm hn hp hb hs hd (by omega : 2 ≤ i+1) (by rwa [← hc'])
      (hy.trans (mul_le_mul_of_nonneg_left (lg_le (capped_pos (by omega)) hcap.1) (by positivity)))
  rw [capped_eq hu] at hy
  exact hc.factor hr hm hn hp hb hs hd (by omega : 2 ≤ i)
    (by rw [he]; exact hd.trans (dvd_mul_left _ _)) hy

lemma WithinTop.mesh (hc : WithinTop n p c) (hl : 2 ≤ l) (hn : 1 ≤ n)
    (hp : p.Prime) (hi : 4 ≤ i) (he : a i = p*c)
    (hy : (n+1:ℝ)*lg (capped (i+1)) ≤ n*lg (p*c)) :
    ∃ j < divisions l n, CapDown (tick (3*lg p) l n j) i := by
  have h2 := hc.1
  obtain ⟨hpos,hle,heq,_⟩ := hc.logs hn hp.one_lt
  have hp' := lg_pos hp.one_lt
  have hnp : ¬(a i).Prime := by rw [he]; exact Nat.not_prime_mul hp.ne_one (by omega)
  have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
  have ht : 3*lg p < 2*l*lg (p*c) := by nlinarith
  obtain ⟨j,hj,hj',hj''⟩ := tick_between hl (by positivity : 0 < 3*lg p) (by linarith) ht hy
    (Real.log_natCast_nonneg _)
  exact ⟨j,hj,hi,by rwa [capped_eq hnp,he],hj'⟩

#print axioms WithinTop.all_active
#print axioms WithinTop.mesh
