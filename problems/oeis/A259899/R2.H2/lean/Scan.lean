import Gaussian
namespace HeightSwitch.Extend
open Real Finset OMA.S_oeis_a259899 Data
open HeightSwitch.Lattice (Step clearRun clearRun_spec excluded Threat threat_of_small mul_interval)
noncomputable section
variable [Data] [Precision]
def initial : Step := ⟨S.toNat,sl.toNat,0,1,1,0,1⟩

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*sl-M*S) 0 * (B:ℤ)^2

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*su-M*S) 0 * (B:ℤ)^2

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)^2
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B^2 < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if c.last < A then scan c.next A j
    else if band A c.last c.num c.den c.inv then scan c.next (c.last+1) j
    else A


def limit (fuel : ℕ) := scan initial 103 fuel

lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ)^2)*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ)^2)*upper p M B+p*S) : False := by
  let D := 2*(A:ℤ)^2
  let l := -((-lower p M B)/S)
  let m := ((D*upper p M B+p*S)/(D*S)+1-l).toNat
  let d := (p:ℤ)*L^2-M*n
  have hp : (0:ℤ) < S := by exact_mod_cast S_pos
  have hd : 0 < D := by dsimp [D]; positivity
  change (decide (B^2 < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lower p M B ∧
    D*upper p M B+p*S < (l+m)*D*S) && clearRun A B M v l m) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hM,hv,ha,hb⟩,hc⟩ := ht
  have hd1 : l ≤ d := by
    have hu : l-1 < d := lt_of_mul_lt_mul_right (ha.trans_le h₁) hp.le
    exact Int.sub_one_lt_iff.mp hu
  have hd2 : d < l+m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd hp).le
    rw [← mul_assoc (l+m:ℤ),show d*(D*S) = D*(d*S) by ring]
    exact lt_of_le_of_lt h₂ hb
  exact excluded hl hr hM hv (clearRun_spec hc d hd1 hd2)

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L) (hr : L ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast hn.trans (Nat.pow_le_pow_left hr 2)
  have ha : (A:ℝ)^2 ≤ (L:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hl 2
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₁ := mul_interval
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 hp) (le_refl ((M:ℝ)*S)))
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.2 hp) (le_refl ((M:ℝ)*S)))
    (Nat.cast_nonneg (α := ℝ) n) hn'
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hq.1 hp) h₁.1
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left hq.2 hp) h₁.2
  have h₄ : 2*(A:ℝ)^2*((L:ℝ)^2-s*n-q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr0.le) hr1
  dsimp only [betweenS] at h₂ h₃
  have hS := S_pos
  apply band_impossible (n := n) hA hl hr ht
  · rw [← Int.cast_le (R := ℝ),lower]
    push_cast
    linear_combination h₂ + (p:ℝ)*(S:ℝ)*hr0.le
  · rw [← Int.cast_le (R := ℝ),upper]
    push_cast
    linear_combination 2*(A:ℝ)^2*h₃ + (p:ℝ)*(S:ℝ)*h₄

lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L) (hr : L < scan c A fuel) :
    ¬ Threat s q L := by
  induction fuel generalizing c A with
  | zero => rw [scan] at hr; exact (hr.not_ge hl).elim
  | succ j ih =>
    rw [scan] at hr
    split at hr
    · exact ih c.next A hA hl hr
    · split at hr
      · rename_i ht
        rcases le_or_gt L c.last with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim

variable (hv : Valid) (fuel : ℕ)
include hv

lemma grid_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hu : h+2 < (limit fuel)) : 0.18 ≤ grid (K^2) h := by
  obtain ⟨hs,hq⟩ := fine_bounds hv hk hm
  unfold limit at hu
  have hl : 103 ≤ h+2 := Nat.add_le_add_right (show 101 ≤ h from hh) 2
  exact le_of_not_gt (fun ht => scan_safe hs hq initial 103 fuel (h+2)
    (by decide) hl hu (threat_of_small hk hm h hh ht))

lemma known_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {h : ℕ} (hh : 1 ≤ h) (hu : h+2 < (limit fuel)) {n : ℕ} (hn : h < n)
    (hwin : dyckHeightCount n h < dyckHeightCount n (h+1)) :
    boundary (K^2) (shiftQ (K^2)) h ≤ n := by
  by_cases ht : h ≤ 100
  · exact (win_of_check hk hm n h hh hn (verified_prefix h hh ht)).mp hwin
  have hl : 100 < h := lt_of_not_ge ht
  have he := (late_iff hk hm hl).mp ((late_bounds hk hm hl).2 (grid_prefix hv fuel hk hm h hl hu))
  by_contra! hlt
  have hf : n ≤ previous (K^2) h := by unfold previous; exact Nat.le_sub_one_of_lt hlt
  exact (higher_later n _ h hh hn hf hwin).not_ge he

theorem long_prefix {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (n : ℕ) (hn : 1 ≤ n) (hu : K^2*(n+1:ℕ)+shiftQ (K^2) < ((limit fuel):ℝ)^2) :
    (modalHeight n:ℤ) = guess (K^2) n := by
  have hp := sq_pos_of_pos hk
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  obtain ⟨hl,hr⟩ := all_rows hk hm n hn
  refine le_antisymm ?_ hl
  obtain ⟨ha,hb,_⟩ := mode_spec n hn
  let h := modalHeight n - 1
  have he : (h:ℤ) < modalHeight n := by unfold h; omega
  have hf := floor_boundary (q := shiftQ (K^2)) hp n h (by positivity)
  have hg := (floor_boundary (q := shiftQ (K^2)) hp (n+1) h (by positivity)).mpr (he.trans_le hr)
  have hs := ((boundary_le hp _ _).mp hg).trans_lt hu
  have hlim : h+2 < (limit fuel) := by
    have ht : (h:ℝ)+2 < (limit fuel) := lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hs
    exact_mod_cast ht
  have hd : boundary (K^2) (shiftQ (K^2)) h ≤ n := by
    by_cases ht : 1 ≤ h
    · have ht' : h < modalHeight n := by exact_mod_cast he
      have hh := mode_strict n h hn ht ht'
      rw [show modalHeight n = h+1 by unfold h; omega] at hh
      exact known_prefix hv fuel hk hm ht hlim (ht'.trans_le hb) hh
    · rw [boundary_le hp]
      have hz : (h:ℝ) = 0 := by exact_mod_cast (by omega : h = 0)
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [hz]
      nlinarith [(scale_bounds hk hm).1]
  have ht : (h:ℤ) < guess (K^2) n := hf.mp hd
  unfold h at ht
  omega

theorem certify {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    {N : ℕ} (hc : 3*N+7 < (limit fuel)^2)
    (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ N) :
    0 ≤ K^2*n + shiftQ (K^2) ∧ (modalHeight n : ℤ) = ⌊√(K^2*n+shiftQ (K^2)) - 1⌋ := by
  have hq := shift_range hk hm
  have hq' : 0 < shiftQ (K^2) := by linarith
  refine ⟨by positivity,long_prefix hv fuel hk hm n hn ?_⟩
  have he := mul_le_mul_of_nonneg_right (scale_bounds hk hm).2 (Nat.cast_nonneg (α := ℝ) (n+1))
  have hx : 3*(N:ℝ)+7 < (limit fuel:ℝ)^2 := by exact_mod_cast hc
  have ht : (n:ℝ) ≤ N := by exact_mod_cast hu
  rw [Nat.cast_succ] at he ⊢
  linarith only [ht,hx,he,hq.2]
end
end HeightSwitch.Extend
