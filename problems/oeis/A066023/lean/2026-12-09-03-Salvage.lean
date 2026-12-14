import OMAStatements.S_oeis_a066023
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A066023Investigation
open OMA.S_oeis_a066023

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.lean#L144-L150 (via LTS Wiki)
lemma cube_mem {n : ℕ} (hn : 1 < n) :
    ∃ k : ℕ, 1 < k ∧ (n^3)^7+1 = k*(n^7+1) := by
  have h : 1 < n^7 := one_lt_pow₀ hn (by decide)
  refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0 < n^7)
                                 (by omega : 0 < n^7-1); omega, ?_⟩
  zify [show 1 ≤ n^7 by omega]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.lean#L152-L157 (via LTS Wiki)
lemma between {n m k : ℕ} (hk : 1 < k) (h : m^7+1 = k*(n^7+1)) : n < m := by
  by_contra! hm
  have h1 := Nat.pow_le_pow_left hm 7
  have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.lean#L181-L193 (via LTS Wiki)
lemma cube_of_no_interior {n : ℕ} (hn : 1 < n)
    (h : ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) : a n = n^3 := by
  change sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3
  have hc := cube_mem hn
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) hc)
  refine le_csInf (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) ⟨n^3,hc⟩ ?_
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  have hl := between hk he
  by_contra! hu
  have hv : n^7+1 ∣ m^7+1 := ⟨k, by simpa [mul_comm] using he⟩
  exact h m hl hu hv

lemma cube_upper {n : ℕ} (hn : 1 < n) : a n ≤ n^3 :=
  Nat.sInf_le (cube_mem hn)

lemma base_lower {n : ℕ} (hn : 1 < n) : n < a n := by
  have h := Nat.sInf_mem (show {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}.Nonempty from ⟨n^3,cube_mem hn⟩)
  obtain ⟨k,hk,he⟩ := h
  exact between hk he



lemma modulus_coprime_base (n : ℕ) : (n^7+1).Coprime n := by
  have h : (n^7).Coprime (n^7+1) := by simp
  exact ((Nat.coprime_pow_left_iff (by decide : 0 < 7) n (n^7+1)).mp h).symm

/-- Removing a common divisor makes every nontrivial solution's numerator exceed n. -/
lemma reduced_height {n m g u v : ℕ}
    (hlo : n < m) (hroot : n^7+1 ∣ m^7+1)
    (hnu : n = g*u) (hmv : m = g*v) : n < v := by
  have hgu : g ∣ n := ⟨u,hnu⟩
  have hcop : (n^7+1).Coprime (g^7) :=
    (Nat.Coprime.of_dvd_right hgu (modulus_coprime_base n)).pow_right 7
  have hdiff : n^7+1 ∣ m^7-n^7 := by
    have hd := Nat.dvd_sub hroot (dvd_refl (n^7+1))
    simpa using hd
  have huv : u < v := by nlinarith
  have hpow : u^7 < v^7 := Nat.pow_lt_pow_left huv (by decide)
  have hfactor : m^7-n^7 = g^7*(v^7-u^7) := by
    rw [hnu,hmv,mul_pow,mul_pow,Nat.mul_sub_left_distrib]
  rw [hfactor] at hdiff
  have hd := hcop.dvd_of_dvd_mul_left hdiff
  have hb := Nat.le_of_dvd (by omega : 0 < v^7-u^7) hd
  by_contra! h
  have hv := Nat.pow_le_pow_left h 7
  omega

lemma gcd_height {n m : ℕ} (hlo : n < m)
    (hroot : n^7+1 ∣ m^7+1) : n < m / n.gcd m := by
  apply reduced_height hlo hroot
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left n m)).symm
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right n m)).symm

/-- In particular, a root divisible by n lies strictly above n squared. -/
lemma square_lower_of_multiple {n m : ℕ} (hn : 0 < n) (hlo : n < m)
    (hroot : n^7+1 ∣ m^7+1) (hdiv : n ∣ m) : n^2 < m := by
  obtain ⟨v,rfl⟩ := hdiv
  have hv := reduced_height hlo hroot (g := n) (u := 1) (by simp) rfl
  nlinarith



/-- The next exponent giving a multiple of b^d+1 is at least 3d. -/
lemma exponent_gap {b : ℤ} {d e : ℕ} (hb : 1 < b) (hd : 0 < d)
    (hde : d < e) (he : e < 3*d) : ¬ b^d+1 ∣ b^e+1 := by
  intro hdiv
  have hb0 : 0 < b := by omega
  have hbD : 1 < b^d := one_lt_pow₀ hb (by omega)
  by_cases he2 : e < 2*d
  · let r := e-d
    have hr0 : 0 < r := by dsimp [r]; omega
    have hrd : r < d := by dsimp [r]; omega
    have her : e=d+r := by dsimp [r]; omega
    have hsmall : b^r < b^d := pow_lt_pow_right₀ hb hrd
    have hpos : 1 < b^r := one_lt_pow₀ hb (by omega)
    have hdv : b^d+1 ∣ b^r-1 := by
      have hmul : b^d+1 ∣ b^r*(b^d+1) := dvd_mul_left _ _
      have ht := dvd_sub hmul hdiv
      have hh : b^r*(b^d+1)-(b^e+1)=b^r-1 := by rw [her,pow_add]; ring
      rwa [hh] at ht
    have := Int.le_of_dvd (by omega : 0 < b^r-1) hdv
    omega
  · let r := e-2*d
    have hrd : r < d := by dsimp [r]; omega
    have her : e=2*d+r := by dsimp [r]; omega
    have hsmall : b^r < b^d := pow_lt_pow_right₀ hb hrd
    have hpos : 0 < b^r := pow_pos hb0 _
    have hdv : b^d+1 ∣ b^r+1 := by
      have hmul : b^d+1 ∣ b^r*(b^d-1)*(b^d+1) := dvd_mul_left _ _
      have ht := dvd_sub hdiv hmul
      have hh : b^e+1-b^r*(b^d-1)*(b^d+1)=b^r+1 := by
        rw [her,pow_add, mul_comm 2 d,pow_mul]; ring
      rwa [hh] at ht
    have := Int.le_of_dvd (by omega : 0 < b^r+1) hdv
    omega

lemma common_base_exclusion {b d e : ℕ} (hb : 1 < b) (hd : 0 < d)
    (hde : d < e) (he : e < 3*d) : ¬ (b^d)^7+1 ∣ (b^e)^7+1 := by
  intro h
  have hh : (b:ℤ)^(7*d)+1 ∣ (b:ℤ)^(7*e)+1 := by
    norm_cast
    simpa [pow_mul,mul_comm] using h
  exact exponent_gap (by exact_mod_cast hb) (by omega) (by omega) (by omega) hh



lemma finite_no_interior : ∀ n : Fin 11, ∀ m : Fin (n.val^3),
    1 < n.val → n.val < m.val → ¬ n.val^7+1 ∣ m.val^7+1 := by
  decide +kernel

lemma checked_no_interior {n m : ℕ} (hn : n ≤ 10)
    (hn1 : 1 < n) (hm : n < m) (hmc : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  exact finite_no_interior ⟨n,by omega⟩ ⟨m,hmc⟩ hn1 hm

lemma mixed_root_example : 4^7+1 ∣ (564:ℕ)^7+1 := by norm_num
lemma smaller_exponent_counterexample : 6^5+1 ∣ (118:ℕ)^5+1 ∧ 6<118 ∧ 118<6^3 := by norm_num


/-- The primitive divisor chart alone does not imply the seventh-power root condition. -/
lemma primitive_chart_insufficient :
    let n : ℕ := 35
    let A : ℕ := 17
    let L : ℕ := 11
    let m : ℕ := 27728
    let S := A*n^2+L
    let D : ℕ := 3087891
    n^7+1 = D*S ∧ D^2 < n^9 ∧
    A.Coprime L ∧ 0 < L ∧ L < A ∧ A < n ∧ n < A^2 ∧ n*A < L^3 ∧
    S ∣ A^7+L^7 ∧ S ∣ n^7+1 ∧ m*S+A = L*n^5 ∧ n < m ∧ m < n^3 ∧
    ¬ n^7+1 ∣ m^7+1 := by
  norm_num



lemma cube_iff_no_interior {n : ℕ} (hn : 1 < n) :
    a n = n^3 ↔ ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1 := by
  constructor
  · intro ha m hl hu hd
    obtain ⟨k,hk⟩ := hd
    have hpow := Nat.pow_lt_pow_left hl (by decide : 7 ≠ 0)
    have hkg : 1 < k := by
      by_contra! h
      have := Nat.mul_le_mul_left (n^7+1) h
      omega
    have hle : a n ≤ m := Nat.sInf_le ⟨k,hkg,by simpa [mul_comm] using hk⟩
    omega
  · exact cube_of_no_interior hn

lemma cube_to_10 {n : ℕ} (hn : 1 < n) (hN : n ≤ 10) : a n = n^3 := by
  apply cube_of_no_interior hn
  intro m hl hu
  exact checked_no_interior hN hn hl hu



def residue (p n : ℕ) (i : Fin 7) : ℕ := ( -((- (n : ZMod p))^i.val)).val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R1.H2.R1.H1.R1.lean#L117-L153 (via LTS Wiki)
/-- A prime factor with nontrivial base residue gives seven explicit residue classes. -/
lemma prime_root_residue {p n m : ℕ} (hp : p.Prime)
    (hnroot : p ∣ n^7+1) (hne : ¬ p ∣ n+1) (hmroot : p ∣ m^7+1) :
    ∃ i : Fin 7, m % p = residue p n i := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz := (ZMod.natCast_eq_zero_iff (n^7+1) p).mpr hnroot
  have hmz := (ZMod.natCast_eq_zero_iff (m^7+1) p).mpr hmroot
  push_cast at hnz hmz
  have hnP : (- (n : ZMod p))^7=1 := by linear_combination -hnz
  have hmP : (- (m : ZMod p))^7=1 := by linear_combination -hmz
  have hnNe : (- (n : ZMod p)) ≠ 1 := by
    intro he
    apply hne
    apply (ZMod.natCast_eq_zero_iff (n+1) p).mp
    push_cast
    linear_combination -he
  have hprim : IsPrimitiveRoot (- (n : ZMod p)) 7 :=
    isPrimitiveRoot_of_mem_nthRootsFinset (by norm_num)
      ((Polynomial.mem_nthRootsFinset (by norm_num) 1).2 hnP) hnNe
  obtain ⟨i,hi,he⟩ := hprim.eq_pow_of_pow_eq_one hmP
  refine ⟨⟨i,hi⟩,?_⟩
  have heq : (m : ZMod p) = -((- (n : ZMod p))^i) := by linear_combination he
  have hv := congrArg ZMod.val heq
  simpa [residue] using hv

def tripleCandidate (n p q r : ℕ) (hpq : p.Coprime q) (hpqr : (p*q).Coprime r)
    (i j k : Fin 7) : ℕ :=
  (Nat.chineseRemainder hpqr
    (Nat.chineseRemainder hpq (residue p n i) (residue q n j)).val
    (residue r n k)).val

lemma no_interior_of_three_primes {n p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpD : p ∣ n^7+1) (hqD : q ∣ n^7+1) (hrD : r ∣ n^7+1)
    (hpN : ¬ p ∣ n+1) (hqN : ¬ q ∣ n+1) (hrN : ¬ r ∣ n+1)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r)
    (hsize : n^3 ≤ p*q*r)
    (hcheck : ∀ i j k : Fin 7,
      let m := tripleCandidate n p q r hpq hpqr i j k
      n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1)
    {m : ℕ} (hl : n < m) (hu : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  intro hd
  obtain ⟨i,hi⟩ := prime_root_residue hp hpD hpN (hpD.trans hd)
  obtain ⟨j,hj⟩ := prime_root_residue hq hqD hqN (hqD.trans hd)
  obtain ⟨k,hk⟩ := prime_root_residue hr hrD hrN (hrD.trans hd)
  have hpi : m ≡ residue p n i [MOD p] := by
    change m%p = residue p n i % p
    rw [← hi,Nat.mod_mod]
  have hqj : m ≡ residue q n j [MOD q] := by
    change m%q = residue q n j % q
    rw [← hj,Nat.mod_mod]
  have hrk : m ≡ residue r n k [MOD r] := by
    change m%r = residue r n k % r
    rw [← hk,Nat.mod_mod]
  have h12 := Nat.chineseRemainder_modEq_unique hpq hpi hqj
  have h123 := Nat.chineseRemainder_modEq_unique hpqr h12 hrk
  have hbound := Nat.chineseRemainder_lt_mul hpqr
    (Nat.chineseRemainder hpq (residue p n i) (residue q n j)).val
    (residue r n k) (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have he : m = tripleCandidate n p q r hpq hpqr i j k :=
    h123.eq_of_lt_of_lt (hu.trans_le hsize) hbound
  have hc := hcheck i j k
  change n < tripleCandidate n p q r hpq hpqr i j k →
    tripleCandidate n p q r hpq hpqr i j k < n^3 →
    ¬ n^7+1 ∣ (tripleCandidate n p q r hpq hpqr i j k)^7+1 at hc
  rw [← he] at hc
  exact hc hl hu hd

lemma crt_check_21952 : ∀ i j k : Fin 7,
    let m := tripleCandidate 21952 132679 35771 29443 (by norm_num) (by norm_num) i j k
    21952 < m → m < 21952^3 → ¬ 21952^7+1 ∣ m^7+1 := by
  decide +kernel

lemma no_interior_21952 {m : ℕ} (hl : 21952 < m) (hu : m < 21952^3) :
    ¬ 21952^7+1 ∣ m^7+1 := by
  apply no_interior_of_three_primes (p := 132679) (q := 35771) (r := 29443)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) crt_check_21952 hl hu


lemma check_125 : ∀ i : Fin 7, ∀ q : Fin 257,
    let m := 7603*q.val + residue 7603 125 i
    125 < m → m < 125^3 → ¬ 125^7+1 ∣ m^7+1 := by
  decide +kernel

lemma no_interior_125 {m : ℕ} (hl : 125 < m) (hu : m < 125^3) :
    ¬ 125^7+1 ∣ m^7+1 := by
  intro hroot
  have hp : Nat.Prime 7603 := by norm_num
  have hdiv : 7603 ∣ 125^7+1 := by norm_num
  obtain ⟨i,hi⟩ := prime_root_residue hp hdiv (by norm_num) (hdiv.trans hroot)
  have hq : m/7603 < 257 := by omega
  have hm : m = 7603*(m/7603) + residue 7603 125 i := by omega
  have h := check_125 i ⟨m/7603,hq⟩
  change 125 < 7603*(m/7603) + residue 7603 125 i →
    7603*(m/7603) + residue 7603 125 i < 125^3 →
    ¬ 125^7+1 ∣ (7603*(m/7603) + residue 7603 125 i)^7+1 at h
  rw [← hm] at h
  exact h hl hu hroot


lemma cube_125 : a 125 = 125^3 :=
  cube_of_no_interior (by norm_num) (fun _ hl hu => no_interior_125 hl hu)

lemma cube_21952 : a 21952 = 21952^3 :=
  cube_of_no_interior (by norm_num) (fun _ hl hu => no_interior_21952 hl hu)



lemma power_chain {n : ℤ} (hn : 1 ≤ n) :
    1 ≤ n^2 ∧ n ≤ n^2 ∧ n^2 ≤ n^3 ∧ n^3 ≤ n^4 ∧ n^4 ≤ n^5 ∧ n^5 ≤ n^6 := by
  have h0 : 0 ≤ n := by omega
  have h2 := mul_le_mul_of_nonneg_left hn h0
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  have h4 := mul_le_mul_of_nonneg_left h3 h0
  have h5 := mul_le_mul_of_nonneg_left h4 h0
  have h6 := mul_le_mul_of_nonneg_left h5 h0
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma square_plus_large {n : ℤ} (hn : 100 ≤ n) : ¬ n^7+1 ∣ (n^2+1)^7+1 := by
  intro hd
  let R := 35*n^6-7*n^5+21*n^4-21*n^3+7*n^2-35*n+3
  have hR : n^7+1 ∣ R := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1+7*n^5+21*n^3+35*n))
    have hid : (n^2+1)^7+1 - (n^7+1)*(n^7-1+7*n^5+21*n^3+35*n) = R := by
      dsimp [R]
      ring
    rw [hid] at h
    exact h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := power_chain (by omega : 1 ≤ n)
  have hscale := mul_nonneg (show 0 ≤ n-100 by omega) (show 0 ≤ n^6 by positivity)
  have hquad := mul_nonneg (show 0 ≤ n-5 by omega) (show 0 ≤ n by omega)
  have hpos : 0 < R := by dsimp [R]; nlinarith
  have hbound : R < n^7+1 := by dsimp [R]; nlinarith
  have := Int.le_of_dvd hpos hR
  omega

lemma square_minus_large {n : ℤ} (hn : 100 ≤ n) : ¬ n^7+1 ∣ (n^2-1)^7+1 := by
  intro hd
  let R := 35*n^6+7*n^5-21*n^4-21*n^3+7*n^2+35*n+1
  have hR : n^7+1 ∣ R := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1-7*n^5+21*n^3-35*n))
    have hid : (n^2-1)^7+1 - (n^7+1)*(n^7-1-7*n^5+21*n^3-35*n) = R := by
      dsimp [R]
      ring
    rw [hid] at h
    exact h
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := power_chain (by omega : 1 ≤ n)
  have hscale := mul_nonneg (show 0 ≤ n-100 by omega) (show 0 ≤ n^6 by positivity)
  have hsmall := mul_nonneg (show 0 ≤ n^2-4 by nlinarith) (show 0 ≤ n^4 by positivity)
  have hpos : 0 < R := by dsimp [R]; nlinarith
  have hbound : R < n^7+1 := by dsimp [R]; nlinarith
  have := Int.le_of_dvd hpos hR
  omega

lemma square_offsets_small : ∀ n : Fin 100, 1 < n.val →
    ¬ (n.val:ℤ)^7+1 ∣ ((n.val:ℤ)^2+1)^7+1 ∧
    ¬ (n.val:ℤ)^7+1 ∣ ((n.val:ℤ)^2-1)^7+1 := by decide +kernel

lemma square_offsets {n : ℕ} (hn : 1 < n) :
    ¬ (n:ℤ)^7+1 ∣ ((n:ℤ)^2+1)^7+1 ∧
    ¬ (n:ℤ)^7+1 ∣ ((n:ℤ)^2-1)^7+1 := by
  by_cases h : n < 100
  · exact square_offsets_small ⟨n,h⟩ hn
  · exact ⟨square_plus_large (by omega),square_minus_large (by omega)⟩




def remPlus (n t : ℤ) : ℤ :=
  35*n^6*t^4-7*n^5*t-21*n^3*t^2-35*n*t^3+21*n^4*t^5+7*n^2*t^6+t^7+2

def remMinus (n t : ℤ) : ℤ :=
  35*n^6*t^4+7*n^5*t-21*n^3*t^2+35*n*t^3-21*n^4*t^5+7*n^2*t^6-t^7+2

lemma remainder_bounds {n t : ℤ} (hn : 2 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n) :
    (0 < remPlus n t ∧ remPlus n t ≤ 86*n^6*t^4) ∧
    (0 < remMinus n t ∧ remMinus n t ≤ 86*n^6*t^4) := by
  have hn0 : 0 ≤ n := by omega
  have ht0 : 0 ≤ t := by omega
  have hn1 : 1 ≤ n := by omega
  have hn13 : n ≤ n^3 := le_self_pow₀ hn1 (by decide)
  have hn35 : n^3 ≤ n^5 := pow_le_pow_right₀ hn1 (by decide)
  have hn56 : n^5 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have hn46 : n^4 ≤ n^6 := pow_le_pow_right₀ hn1 (by decide)
  have ht14 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have ht24 : t^2 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have ht34 : t^3 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  have b1 : n^5*t ≤ n^5*t^4 := mul_le_mul_of_nonneg_left ht14 (by positivity)
  have b2 : n^3*t^2 ≤ n^5*t^4 := by gcongr
  have b3 : n*t^3 ≤ n^5*t^4 := by
    exact mul_le_mul (hn13.trans hn35) ht34 (by positivity) (by positivity)
  have b5 : n^4*t^5 ≤ n^5*t^4 := by
    calc n^4*t^5 = (n^4*t^4)*t := by ring
         _ ≤ (n^4*t^4)*n := mul_le_mul_of_nonneg_left htn (by positivity)
         _ = n^5*t^4 := by ring
  have b6 : n^2*t^6 ≤ n^6*t^4 := by
    have hpow := pow_le_pow_left₀ ht0 htn 2
    calc n^2*t^6 = (n^2*t^4)*t^2 := by ring
         _ ≤ (n^2*t^4)*n^2 := mul_le_mul_of_nonneg_left hpow (by positivity)
         _ = n^4*t^4 := by ring
         _ ≤ n^6*t^4 := mul_le_mul_of_nonneg_right hn46 (by positivity)
  have b7 : t^7 ≤ n^5*t^4 := by
    have hpow := pow_le_pow_left₀ ht0 htn 3
    calc t^7 = t^4*t^3 := by ring
         _ ≤ t^4*n^3 := mul_le_mul_of_nonneg_left hpow (by positivity)
         _ ≤ t^4*n^5 := mul_le_mul_of_nonneg_left hn35 (by positivity)
         _ = n^5*t^4 := by ring
  have bU : n^5*t^4 ≤ n^6*t^4 := mul_le_mul_of_nonneg_right hn56 (by positivity)
  have bT : 1 ≤ n^6*t^4 := by
    have hN : 1 ≤ n^6 := one_le_pow₀ hn1
    have hT : 1 ≤ t^4 := one_le_pow₀ ht
    nlinarith
  have u0 : 0 < n^5*t^4 := mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have lower : 0 < 35*n^6*t^4-63*n^5*t^4 := by
    have h := mul_pos (by omega : 0 < 35*n-63) u0
    nlinarith
  have z1 : 0 ≤ n^5*t := by positivity
  have z2 : 0 ≤ n^3*t^2 := by positivity
  have z3 : 0 ≤ n*t^3 := by positivity
  have z5 : 0 ≤ n^4*t^5 := by positivity
  have z6 : 0 ≤ n^2*t^6 := by positivity
  have z7 : 0 ≤ t^7 := by positivity
  dsimp [remPlus,remMinus]
  constructor <;> constructor <;> nlinarith

lemma square_plus_strip {n t : ℤ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hsize : 100*t^4 < n) : ¬ n^7+1 ∣ (n^2+t)^7+1 := by
  have ht4 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have htn : t ≤ n := by nlinarith [show 0 ≤ t^4 by positivity]
  obtain ⟨⟨hpos,hupper⟩,_⟩ := remainder_bounds hn ht htn
  intro hd
  have hR : n^7+1 ∣ remPlus n t := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1+7*n^5*t+21*n^3*t^2+35*n*t^3))
    have hid : (n^2+t)^7+1-(n^7+1)*(n^7-1+7*n^5*t+21*n^3*t^2+35*n*t^3) = remPlus n t := by
      dsimp [remPlus]; ring
    rwa [hid] at h
  have hscale := mul_lt_mul_of_pos_right hsize (show 0 < n^6 by positivity)
  have hsmall : remPlus n t < n^7+1 := by nlinarith [show 0 ≤ n^6*t^4 by positivity]
  have := Int.le_of_dvd hpos hR
  omega

lemma square_minus_strip {n t : ℤ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hsize : 100*t^4 < n) : ¬ n^7+1 ∣ (n^2-t)^7+1 := by
  have ht4 : t ≤ t^4 := le_self_pow₀ ht (by decide)
  have htn : t ≤ n := by nlinarith [show 0 ≤ t^4 by positivity]
  obtain ⟨_,⟨hpos,hupper⟩⟩ := remainder_bounds hn ht htn
  intro hd
  have hR : n^7+1 ∣ remMinus n t := by
    have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1-7*n^5*t+21*n^3*t^2-35*n*t^3))
    have hid : (n^2-t)^7+1-(n^7+1)*(n^7-1-7*n^5*t+21*n^3*t^2-35*n*t^3) = remMinus n t := by
      dsimp [remMinus]; ring
    rwa [hid] at h
  have hscale := mul_lt_mul_of_pos_right hsize (show 0 < n^6 by positivity)
  have hsmall : remMinus n t < n^7+1 := by nlinarith [show 0 ≤ n^6*t^4 by positivity]
  have := Int.le_of_dvd hpos hR
  omega


lemma square_not_root {n : ℤ} (hn : 2 ≤ n) : ¬ n^7+1 ∣ (n^2)^7+1 := by
  intro hd
  have h := dvd_sub hd (dvd_mul_right (n^7+1) (n^7-1))
  have hid : (n^2)^7+1-(n^7+1)*(n^7-1) = 2 := by ring
  rw [hid] at h
  have hb := Int.le_of_dvd (by decide : (0:ℤ)<2) h
  have hp : 1 < n^7 := one_lt_pow₀ (by omega : 1 < n) (by decide)
  omega

lemma square_fourth_power_gap {n m : ℕ} (hn : 1 < n)
    (hd : n^7+1 ∣ m^7+1) : (n:ℤ) ≤ 100*((m:ℤ)-(n:ℤ)^2)^4 := by
  by_contra! hsize
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hdz : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hd
  by_cases heq : (m:ℤ) = (n:ℤ)^2
  · rw [heq] at hdz
    exact square_not_root hnz hdz
  by_cases hless : (n:ℤ)^2 < m
  · let t : ℤ := (m:ℤ)-(n:ℤ)^2
    have ht : 1 ≤ t := by dsimp [t]; omega
    have htSize : 100*t^4 < (n:ℤ) := hsize
    have hbad := square_plus_strip hnz ht htSize
    have he : (n:ℤ)^2+t=m := by dsimp [t]; ring
    rw [he] at hbad
    exact hbad hdz
  · let t : ℤ := (n:ℤ)^2-(m:ℤ)
    have ht : 1 ≤ t := by dsimp [t]; omega
    have htSize : 100*t^4 < (n:ℤ) := by
      have he : t^4 = ((m:ℤ)-(n:ℤ)^2)^4 := by dsimp [t]; ring
      rwa [he]
    have hbad := square_minus_strip hnz ht htSize
    have he : (n:ℤ)^2-t=m := by dsimp [t]; ring
    rw [he] at hbad
    exact hbad hdz




-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c7296f11e353b44d8afec0bd5c42238ddabdc68/reductions/oeis-a066023.R4.lean#L44-L49 (via LTS Wiki)
lemma complementary_linear {n A L : ℤ}
    (h : A*n^2+L ∣ n^7+1) : A*n^2+L ∣ n*L^3-A^3 := by
  obtain ⟨w,hw⟩ := h
  refine ⟨n*(L^2-L*(A*n^2)+(A*n^2)^2)-A^3*w,?_⟩
  linear_combination -A^3*hw

lemma small_carry {n A L : ℤ} (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hS : A*n^2+L ∣ n^7+1) (hpos : 0 < n*L^3-A^3) :
    ∃ B : ℤ, 0 < B ∧ B < A ∧ n*L^3-A^3=(A*n^2+L)*B := by
  have hA : 0 < A := hL.trans hLA
  have hn : 0 < n := hA.trans hAn
  have hSpos : 0 < A*n^2+L := by positivity
  obtain ⟨B,hB⟩ := complementary_linear hS
  have hBp : 0 < B := by nlinarith
  have hL3 : L^3 < A^3 := pow_lt_pow_left₀ hLA hL.le (by decide)
  have hmul := mul_lt_mul_of_pos_left hL3 hn
  have hgap := mul_pos (sub_pos.mpr hAn) (mul_pos hn (pow_pos hA 2))
  have hbound : n*L^3-A^3 < A*(A*n^2+L) := by
    nlinarith [show 0 < A^3 by positivity,show 0 < A*L by positivity]
  have hBA : B < A := by
    by_contra! h
    have ht := mul_le_mul_of_nonneg_left h hSpos.le
    nlinarith
  exact ⟨B,hBp,hBA,hB⟩

lemma second_carry {n A L B : ℤ} (hL : 0 < L) (hA : 0 < A) (hBpos : 0 < B)
    (hcop : IsCoprime A L) (hB : n*L^3-A^3=(A*n^2+L)*B) :
    ∃ C : ℤ, 0 < C ∧ n*L^2-B=A*C ∧ L*C=A^2+B*n^2 := by
  have hd : A ∣ L*(n*L^2-B) := by
    refine ⟨A^2+B*n^2,?_⟩
    linear_combination hB
  obtain ⟨C,hC⟩ := hcop.dvd_of_dvd_mul_left hd
  have he : L*C=A^2+B*n^2 := by
    apply mul_left_cancel₀ hA.ne'
    linear_combination hB - L*hC
  have hpos : 0 < L*C := by rw [he]; positivity
  have hCp : 0 < C := by nlinarith
  exact ⟨C,hCp,hC,he⟩




def cubicPrefix (b : ℤ) : ℤ := (b^7+1)*(b^2-b+1)

lemma cubic_prefix_dvd (b : ℤ) : cubicPrefix b ∣ (b^3)^7+1 := by
  refine ⟨b^12+b^11-b^9-b^8+b^6-b^4-b^3+b+1,?_⟩
  dsimp [cubicPrefix]
  ring

lemma cubic_prefix_bounds {b : ℤ} (hb : 2 ≤ b) :
    cubicPrefix b < b^9 ∧ b^9 < 2*cubicPrefix b := by
  have hb0 : 0 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  have h27 : b^2 ≤ b^7 := pow_le_pow_right₀ hb1 (by decide)
  have hsmall : 2 ≤ b^7-b := by nlinarith
  have hprod := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ b-1 by omega)
  have h1 : 0 ≤ b^7*((b-1)^2+1) := by positivity
  have h2 : 0 ≤ b*(b-1) := by positivity
  dsimp [cubicPrefix]
  constructor <;> nlinarith

lemma two_representatives {Q B m : ℕ} (hQ : 0 < Q) (hB : B ≤ 2*Q) (hm : m < B) :
    m=m%Q ∨ m=Q+m%Q := by
  have hq : m/Q < 2 := (Nat.div_lt_iff_lt_mul hQ).mpr (by omega)
  have he := Nat.mod_add_div m Q
  have hcases : m/Q=0 ∨ m/Q=1 := by
    by_cases h : m/Q=0
    · exact Or.inl h
    · exact Or.inr (le_antisymm (Nat.le_of_lt_succ hq) (Nat.one_le_iff_ne_zero.mpr h))
  rcases hcases with h | h
  · left; simpa [h] using he.symm
  · right; simpa [h,add_comm] using he.symm


lemma interior_multiplicatively_independent {n m : ℕ} (hn : 1 < n)
    (hl : n < m) (hu : m < n^3) (hroot : n^7+1 ∣ m^7+1)
    {r s : ℕ} (hr : 0 < r) (_hs : 0 < s) : n^r ≠ m^s := by
  intro heq
  obtain ⟨b,hbN,hbM⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (Nat.ne_of_gt hr)) heq
  let d := s / r.gcd s
  let e := r / r.gcd s
  change n = b^d at hbN
  change m = b^e at hbM
  have hb : 1 < b := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left hh d
    simp only [one_pow,← hbN] at hp
    omega
  have hb0 : 0 < b := by omega
  have hd : 0 < d := by
    by_contra! hh
    have hz : d=0 := Nat.eq_zero_of_le_zero hh
    simp [hz] at hbN
    omega
  have hde : d < e := by
    by_contra! hh
    have hp := Nat.pow_le_pow_right hb0 hh
    rw [← hbM,← hbN] at hp
    omega
  have he3 : e < 3*d := by
    by_contra! hh
    have hp := Nat.pow_le_pow_right hb0 hh
    have heN : b^(3*d) = n^3 := by rw [mul_comm 3 d,pow_mul,← hbN]
    rw [heN,← hbM] at hp
    omega
  apply common_base_exclusion hb hd hde he3
  simpa [hbN,hbM] using hroot



lemma prime_2 : Nat.Prime 2 := by norm_num
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_181 : Nat.Prime 181 := by norm_num
lemma prime_2411 : Nat.Prime 2411 := by norm_num
lemma prime_43399 : Nat.Prime 43399 := by
  apply lucas_primality 43399 (13 : ZMod 43399)
  · reduce_mod_char
  · intro q hq hd
    have hf : 43399-1 = 2*3*3*2411 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_2411] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_31420877 : Nat.Prime 31420877 := by
  apply lucas_primality 31420877 (2 : ZMod 31420877)
  · reduce_mod_char
  · intro q hq hd
    have hf : 31420877-1 = 2*2*181*43399 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_181, Nat.prime_dvd_prime_iff_eq hq prime_43399] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_628417541 : Nat.Prime 628417541 := by
  apply lucas_primality 628417541 (2 : ZMod 628417541)
  · reduce_mod_char
  · intro q hq hd
    have hf : 628417541-1 = 2*2*5*31420877 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_5, Nat.prime_dvd_prime_iff_eq hq prime_31420877] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_1266889762657 : Nat.Prime 1266889762657 := by
  apply lucas_primality 1266889762657 (5 : ZMod 1266889762657)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1266889762657-1 = 2*2*2*2*2*3*3*7*628417541 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_628417541] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_673 : Nat.Prime 673 := by norm_num
lemma prime_7753 : Nat.Prime 7753 := by norm_num
lemma prime_28927311337 : Nat.Prime 28927311337 := by
  apply lucas_primality 28927311337 (5 : ZMod 28927311337)
  · reduce_mod_char
  · intro q hq hd
    have hf : 28927311337-1 = 2*2*2*3*3*7*11*673*7753 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_673, Nat.prime_dvd_prime_iff_eq hq prime_7753] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_193 : Nat.Prime 193 := by norm_num
lemma prime_233 : Nat.Prime 233 := by norm_num
lemma prime_10253 : Nat.Prime 10253 := by
  apply lucas_primality 10253 (2 : ZMod 10253)
  · reduce_mod_char
  · intro q hq hd
    have hf : 10253-1 = 2*2*11*233 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_233] at hd
    rcases hd with h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_1994659633 : Nat.Prime 1994659633 := by
  apply lucas_primality 1994659633 (15 : ZMod 1994659633)
  · reduce_mod_char
  · intro q hq hd
    have hf : 1994659633-1 = 2*2*2*2*3*3*7*193*10253 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_193, Nat.prime_dvd_prime_iff_eq hq prime_10253] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel

lemma prime_13 : Nat.Prime 13 := by norm_num
lemma prime_9137 : Nat.Prime 9137 := by norm_num
lemma prime_164630467 : Nat.Prime 164630467 := by
  apply lucas_primality 164630467 (5 : ZMod 164630467)
  · reduce_mod_char
  · intro q hq hd
    have hf : 164630467-1 = 2*3*3*7*11*13*9137 := by norm_num
    rw [hf] at hd
    simp only [hq.dvd_mul, or_assoc, Nat.prime_dvd_prime_iff_eq hq prime_2, Nat.prime_dvd_prime_iff_eq hq prime_3, Nat.prime_dvd_prime_iff_eq hq prime_7, Nat.prime_dvd_prime_iff_eq hq prime_11, Nat.prime_dvd_prime_iff_eq hq prime_13, Nat.prime_dvd_prime_iff_eq hq prime_9137] at hd
    rcases hd with h | h | h | h | h | h | h <;> subst q <;> reduce_mod_char <;> decide +kernel


def quadCandidate (n p q r s : ℕ) (hpq : p.Coprime q)
    (hpqr : (p*q).Coprime r) (hpqrs : (p*q*r).Coprime s)
    (i j k l : Fin 7) : ℕ :=
  (Nat.chineseRemainder hpqrs (tripleCandidate n p q r hpq hpqr i j k)
    (residue s n l)).val

lemma no_interior_of_four_primes {n p q r s : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (hpD : p ∣ n^7+1) (hqD : q ∣ n^7+1) (hrD : r ∣ n^7+1) (hsD : s ∣ n^7+1)
    (hpN : ¬ p ∣ n+1) (hqN : ¬ q ∣ n+1) (hrN : ¬ r ∣ n+1) (hsN : ¬ s ∣ n+1)
    (hpq : p.Coprime q) (hpqr : (p*q).Coprime r) (hpqrs : (p*q*r).Coprime s)
    (hsize : n^3 ≤ p*q*r*s)
    (hcheck : ∀ i j k l : Fin 7,
      let m := quadCandidate n p q r s hpq hpqr hpqrs i j k l
      n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1)
    {m : ℕ} (hl : n < m) (hu : m < n^3) : ¬ n^7+1 ∣ m^7+1 := by
  intro hd
  obtain ⟨i,hi⟩ := prime_root_residue hp hpD hpN (hpD.trans hd)
  obtain ⟨j,hj⟩ := prime_root_residue hq hqD hqN (hqD.trans hd)
  obtain ⟨k,hk⟩ := prime_root_residue hr hrD hrN (hrD.trans hd)
  obtain ⟨l,hl'⟩ := prime_root_residue hs hsD hsN (hsD.trans hd)
  have hpi : m ≡ residue p n i [MOD p] := by
    change m%p = residue p n i % p
    rw [← hi,Nat.mod_mod]
  have hqj : m ≡ residue q n j [MOD q] := by
    change m%q = residue q n j % q
    rw [← hj,Nat.mod_mod]
  have hrk : m ≡ residue r n k [MOD r] := by
    change m%r = residue r n k % r
    rw [← hk,Nat.mod_mod]
  have hsl : m ≡ residue s n l [MOD s] := by
    change m%s = residue s n l % s
    rw [← hl',Nat.mod_mod]
  have h12 := Nat.chineseRemainder_modEq_unique hpq hpi hqj
  have h123 := Nat.chineseRemainder_modEq_unique hpqr h12 hrk
  have h1234 := Nat.chineseRemainder_modEq_unique hpqrs h123 hsl
  have hbound := Nat.chineseRemainder_lt_mul hpqrs
    (tripleCandidate n p q r hpq hpqr i j k) (residue s n l)
    (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) hs.ne_zero
  have he : m = quadCandidate n p q r s hpq hpqr hpqrs i j k l :=
    h1234.eq_of_lt_of_lt (hu.trans_le hsize) hbound
  have hc := hcheck i j k l
  change n < quadCandidate n p q r s hpq hpqr hpqrs i j k l →
    quadCandidate n p q r s hpq hpqr hpqrs i j k l < n^3 →
    ¬ n^7+1 ∣ (quadCandidate n p q r s hpq hpqr hpqrs i j k l)^7+1 at hc
  rw [← he] at hc
  exact hc hl hu hd

lemma crt_check_large_cube : ∀ i j k l : Fin 7,
    let m := quadCandidate 10578455953408 1266889762657 28927311337 1994659633 164630467
      (by norm_num) (by norm_num) (by norm_num) i j k l
    10578455953408 < m → m < 10578455953408^3 → ¬ 10578455953408^7+1 ∣ m^7+1 := by
  decide +kernel


lemma no_interior_large_cube {m : ℕ} (hl : 10578455953408 < m)
    (hu : m < 10578455953408^3) : ¬ 10578455953408^7+1 ∣ m^7+1 := by
  exact no_interior_of_four_primes
    prime_1266889762657 prime_28927311337 prime_1994659633 prime_164630467
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    crt_check_large_cube hl hu

lemma cube_large_cube : OMA.S_oeis_a066023.a 10578455953408 = 10578455953408^3 :=
  cube_of_no_interior (by norm_num) (fun _ hl hu => no_interior_large_cube hl hu)


lemma complementary_linear_iff {n A L : ℤ} (hcop : IsCoprime A L) :
    A*n^2+L ∣ n^7+1 ↔ A*n^2+L ∣ n*L^3-A^3 := by
  refine ⟨complementary_linear,?_⟩
  intro h
  have hc : IsCoprime (A*n^2+L) A := by
    obtain ⟨x,y,he⟩ := hcop
    refine ⟨y,x-y*n^2,?_⟩
    linear_combination he
  apply hc.pow_right.dvd_of_dvd_mul_left (y := A^3)
  obtain ⟨B,hB⟩ := h
  refine ⟨n*(A^2*n^4-A*L*n^2+L^2)-B,?_⟩
  linear_combination -hB

lemma carry_quadratic_divisor {n A L B : ℤ} (hcop : IsCoprime A L)
    (he : A*B*n^2-L^3*n+A^3+B*L=0) : A*n^2+L ∣ n^7+1 := by
  apply complementary_linear_iff hcop |>.mpr
  refine ⟨B,?_⟩
  linear_combination -he

lemma carry_discriminant {n A L B : ℤ}
    (he : A*B*n^2-L^3*n+A^3+B*L=0) :
    L^6-4*A*B*(A^3+B*L)=(2*A*B*n-L^3)^2 := by
  linear_combination -4*A*B*he


lemma quadratic_base_divisor {n A B C m : ℤ} (hm : m=A*n^2+B*n+C)
    (hroot : n^7+1 ∣ m^7+1) : n+1 ∣ (A-B+C)^7+1 := by
  have hn : n+1 ∣ n^7+1 := ⟨n^6-n^5+n^4-n^3+n^2-n+1,by ring⟩
  have hd := hn.trans hroot
  have he : n+1 ∣ m-(A-B+C) := by
    refine ⟨A*n-A+B,?_⟩
    rw [hm]
    ring
  have hpow : n+1 ∣ m^7-(A-B+C)^7 := he.trans (sub_dvd_pow_sub_pow m (A-B+C) 7)
  have hh := dvd_sub hd hpow
  have hid : (m^7+1)-(m^7-(A-B+C)^7)=(A-B+C)^7+1 := by ring
  rwa [hid] at hh


lemma prime_root_congruence {p n m : ℕ} (hp : p.Prime)
    (hnroot : p ∣ n^7+1) (hne : ¬ p ∣ n+1) (hmroot : p ∣ m^7+1) :
    ∃ i : Fin 7, (p:ℤ) ∣ (m:ℤ)+(-(n:ℤ))^i.val := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,hi⟩ := prime_root_residue hp hnroot hne hmroot
  refine ⟨i,?_⟩
  have heq : (m : ZMod p) = -((- (n : ZMod p))^i.val) := by
    apply ZMod.val_injective
    simpa [residue] using hi
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  rw [heq]
  ring

def cycloInt (n : ℤ) := n^6-n^5+n^4-n^3+n^2-n+1

lemma cyclo_bounds {n : ℤ} (hn : 2 ≤ n) :
    n^5 < cycloInt n ∧ n^4+n^3 ≤ n^5 ∧ n^6+n^3 < 2*cycloInt n ∧
    cycloInt n < n^6 ∧ n^3 < cycloInt n ∧ n+1 < cycloInt n := by
  have hn0 : 0 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := power_chain hn1
  have hA : 0 ≤ n^5*(n-2) := mul_nonneg (by positivity) (by omega)
  have hB : 0 ≤ n^3*(n-1) := mul_nonneg (by positivity) (by omega)
  have hC : 0 ≤ n*(n-1) := mul_nonneg hn0 (by omega)
  have hD : 0 ≤ n^3*(n^2-n-1) := by
    apply mul_nonneg (by positivity)
    nlinarith
  have hE : 0 ≤ n^3*(2*n-3) := mul_nonneg (by positivity) (by omega)
  have hG : 0 ≤ n^4*(n-1) := mul_nonneg (by positivity) (by omega)
  have hH : 0 ≤ n^2*(n-1) := mul_nonneg (by positivity) (by omega)
  dsimp [cycloInt]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith


lemma no_interior_prime_cyclo {n m p : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hF : (p:ℤ)=cycloInt n) (hl : n < m) (hu : m < n^3) :
    ¬ n^7+1 ∣ m^7+1 := by
  intro hroot
  have hnz : 2 ≤ (n:ℤ) := by omega
  have hlz : (n:ℤ) < (m:ℤ) := by exact_mod_cast hl
  have huz : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast hu
  obtain ⟨h5,h45,h6,hF6,h3,h1⟩ := cyclo_bounds hnz
  rw [← hF] at h5 h6 hF6 h3 h1
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := power_chain (by omega : 1 ≤ (n:ℤ))
  have hpD : p ∣ n^7+1 := by
    have hz : (p:ℤ) ∣ (n:ℤ)^7+1 := by
      refine ⟨(n:ℤ)+1,?_⟩
      rw [hF]
      dsimp [cycloInt]
      ring
    exact_mod_cast hz
  have hpN : ¬ p ∣ n+1 := by
    intro hh
    have hb := Nat.le_of_dvd (by omega : 0 < n+1) hh
    have hbz : (p:ℤ) ≤ (n:ℤ)+1 := by exact_mod_cast hb
    omega
  obtain ⟨i,hi⟩ := prime_root_congruence hp hpD hpN (hpD.trans hroot)
  fin_cases i
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by omega : 0 < (m:ℤ)+1) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by omega : 0 < (m:ℤ)-(n:ℤ)) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by nlinarith : 0 < (m:ℤ)+(n:ℤ)^2) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have hi' := dvd_neg.mpr hi
    have := Int.le_of_dvd (by nlinarith : 0 < -((m:ℤ)-(n:ℤ)^3)) hi'
    nlinarith
  · norm_num [neg_pow] at hi
    have := Int.le_of_dvd (by nlinarith : 0 < (m:ℤ)+(n:ℤ)^4) hi
    nlinarith
  · norm_num [neg_pow] at hi
    have hi' := dvd_neg.mpr hi
    have := Int.le_of_dvd (by nlinarith : 0 < -((m:ℤ)-(n:ℤ)^5)) hi'
    nlinarith
  · norm_num [neg_pow] at hi
    have hi' : (p:ℤ) ∣ (m:ℤ)+(n:ℤ)^6-p := dvd_sub hi (dvd_refl _)
    have := Int.le_of_dvd (by nlinarith : 0 < (m:ℤ)+(n:ℤ)^6-p) hi'
    nlinarith

lemma cube_of_prime_cyclo {n p : ℕ} (hn : 1 < n)
    (hp : p.Prime) (hF : (p:ℤ)=cycloInt n) : OMA.S_oeis_a066023.a n=n^3 :=
  cube_of_no_interior hn (fun _ hl hu => no_interior_prime_cyclo hn hp hF hl hu)


lemma homogeneous_gap_false :
    Nat.Coprime 183 20 ∧ 6*20 < 183 ∧ 183 < (6:ℕ)^3 ∧
    183^7+20^7 = (24552595271:ℕ)*(6^7+1) := by norm_num
lemma vieta_height_obstruction :
    (17*2*(35:ℚ)^2-11^3*35+17^3+2*11=0) ∧
    ((17^3+2*11)/(17*2*35:ℚ)=141/34) ∧ (35:ℕ)<141 := by norm_num

end A066023Investigation
