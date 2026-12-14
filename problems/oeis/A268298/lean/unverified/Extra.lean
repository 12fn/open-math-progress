import Checked
open Finset OMA.S_oeis_a268298
namespace A268298
lemma two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hq3 : q ≠ 3) (h : p < q) :
    a (p*q) - 1 = B (3*q) p + B (3*p) q + B 3 (p*q) := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have h1 := hp.one_lt
  have h2 : ¬3 ∣ p*q := by
    intro hd
    rcases Nat.prime_three.dvd_or_dvd hd with h'|h'
    · exact hp3 ((hp.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
  have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp0 h)).symm
  have he := residual (k := 0) (by positivity : 0 < p*q) h2
  rw [pow_zero,one_mul,zero_add,pow_one,← pow_one q,
    sum_prime_factor hq hc 1 (fun f g => G (3*g) f),pow_one] at he
  simp only [sum_range_succ,sum_range_zero,zero_add, tsub_zero, pow_one, tsub_self, pow_zero,
    mul_one] at he
  rw [Nat.sum_divisorsAntidiagonal (fun f g => G (3*(g*q)) f + G (3*g) (f*q)),
      hp.divisors,sum_insert (by simp [hp.ne_one.symm]), sum_singleton,
      Nat.div_self hp0,Nat.div_one,one_mul,mul_one,G_unit (show 2 < 3*(p*q) by nlinarith)] at he
  rw [he]
  simp only [G, if_neg hp.ne_one,if_neg hq.ne_one,if_neg (by nlinarith : p*q ≠ 1),
    if_neg (by omega : 3*q ≠ 1),if_neg (by omega : 3*p ≠ 1),if_neg (by decide : 3 ≠ 1)]
  ring

lemma fifth_large {q : ℕ} (hq : 11 ≤ q) :
    2*q*(q+1) < q.choose 5 := by
  have h := Nat.descFactorial_eq_factorial_mul_choose q 5
  rw [show Nat.factorial 5=120 by decide] at h
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero] at h
  have he : 2*(q-1) ≥ q+1 := by omega
  have hd : (7*8*9)*(q-1)*q ≤ 120*q.choose 5 := by
    rw [← h]
    simp only [mul_assoc]
    gcongr <;> omega
  nlinarith [Nat.mul_le_mul_right q he, show 0 < q by omega]

lemma double_prime {q : ℕ} (hq : q.Prime) (h : 5 ≤ q) : a (2*q) ≠ 1 := by
  have he := two_primes Nat.prime_two hq (by decide) (by omega) (by omega)
  have ho := hq.odd_of_ne_two (by omega)
  rw [B,B,B,F_odd _ ho, F_odd _ (by decide : Odd 3), F,F,F,F,
    Nat.choose_eq_zero_of_lt (by omega : 2 < 3*q-1),
    Nat.choose_eq_zero_of_lt (by omega : 3 < 2*q-1)] at he
  norm_num at he
  have hc := Nat.choose_succ_right_eq (2*q) 1
  rw [Nat.choose_one_right] at hc
  by_cases hq' : 11 ≤ q
  · have h5 := fifth_large hq'
    have hh : (2*q).choose 2 + 3*q = 2*q*(q+1) := by
      have heq : 2*q-1+1=2*q := by omega
      nlinarith [congrArg (fun z => 2*q*z) heq]
    omega
  · intro hz
    rw [hz] at he
    interval_cases q <;> exact absurd he (by decide +kernel)

theorem semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hq3 : q ≠ 3) (h : p < q) : a (p*q) ≠ 1 := by
  have hp0 := hp.two_le
  have hq5 : 5 ≤ q := by
    by_contra! hh
    interval_cases q <;> norm_num at hq <;> omega
  by_cases hp2 : p = 2
  · subst p; exact double_prime hq hq5
  have hp5 : 5 ≤ p := by
    by_contra! hh
    interval_cases p <;> norm_num at hp <;> omega
  have he := two_primes hp hq hp3 hq3 h
  have ho := hp.odd_of_ne_two hp2
  have ho' := hq.odd_of_ne_two (by omega)
  have h3 : Odd 3 := by decide
  rw [B,B,B,F_odd _ ho, F_odd _ (h3.mul ho'), F_odd _ ho', F_odd _ (h3.mul ho),
    F_odd _ (ho.mul ho'), F_odd _ h3, Nat.choose_eq_zero_of_lt (by omega : p < 3*q-1),
    Nat.choose_eq_zero_of_lt (by
      have h4 : 4 < p*q := by nlinarith
      omega : 3 < p*q-1)] at he
  intro hh
  rw [hh,sub_self, show 3-1=2 by decide] at he
  have hc := quartic hp5 h.le
  unfold A at hc
  have hs : (p*q).choose 2 < (3*q).choose (p-1) := by
    have h' := Nat.pow_le_pow_left (Nat.mul_le_mul_right q h.le) 2
    rw [← sq, ← pow_mul] at h'
    exact lt_of_le_of_lt ((Nat.choose_le_pow _ _).trans h') hc
  by_cases hq' : q < 3*p-1
  · rw [Nat.choose_eq_zero_of_lt hq'] at he
    omega
  · have hne : q ≠ 3*p := by
      intro h'
      exact hq3 ((hq.eq_one_or_self_of_dvd 3 (h' ▸ dvd_mul_right 3 p)).resolve_left (by decide)).symm
    obtain ⟨j,hj⟩ := ho
    obtain ⟨k,hk⟩ := ho'
    rw [Nat.choose_eq_zero_of_lt (by omega : 3*p < q-1)] at he
    apply semi_ineq hp hp5 hq (by omega)
    unfold A B'
    omega

def U (t q : ℕ) := (2*q).choose (t-1)
def V (t q : ℕ) := q.choose (2*t-1)

lemma double_carry {t q w : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hw : q/5 < w) (hc : q%w < (q/10)%w) :
    (2*q)%w < (t-1)%w ∧ q%w < (2*t-1)%w := by
  have hw0 : 0 < w := by omega
  rw [Nat.mod_eq_of_lt (by omega : q/10 < w)] at hc
  let j := q/w
  have hj : j < 5 := (Nat.div_lt_iff_lt_mul hw0).mpr (by omega)
  have he : q = j*w + q%w := by rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hw' : 40*w > 9*q := by interval_cases j <;> norm_num at he <;> omega
  have h2 : 2*q%w = 2*(q%w) :=
    rem_as (a := 2*j) (by rw [mul_assoc, ← mul_add, ← he]) (by omega)
  rw [h2]
  constructor
  · rw [Nat.mod_eq_of_lt (by omega : t-1 < w)]; omega
  · by_cases hb : 2*t-1 < w
    · rw [Nat.mod_eq_of_lt hb]; omega
    rw [rem_as (n := 2*t-1) (d := w) (a := 1) (b := 2*t-1-w)
      (by omega) (by omega)]
    interval_cases j <;> norm_num at he <;> omega

lemma double_dvd {q n k : ℕ} (hk : k ≤ n) (hn : n ≤ 2*q)
    (hc : ∀ w : ℕ, q/5 < w → q%w < (q/10)%w → n%w < k%w) :
    q.choose (q/10) ∣ (q/5).lcmUpto * n.choose k := by
  have hq : q/10 ≤ q := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.choose_ne_zero hq)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hk))]
  intro r hr
  let b := Nat.log r (2*q)+1
  have hb {x : ℕ} (h : x ≤ 2*q) : Nat.log r x < b := Nat.lt_succ_of_le (Nat.log_mono_right h)
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hk),
    Finsupp.add_apply,Nat.factorization_lcmUpto _ hr,choose_count hr hq (hb (by omega)),
    choose_count hr hk (hb hn), log_by_count hr (hb (by omega)),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> first | omega | exact False.elim (by grind)

lemma ten_gap (h : ℕ) (hh : 100 ≤ h) :
    4^(2*h+1) * (10*(h+1))^3 < 25^h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    have he : 16 * (10*(h+1+1))^3 ≤ 25*(10*(h+1))^3 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hh
      ring_nf
      gcongr <;> omega
    rw [show 2*(h+1)+1=2*h+1+2 by omega,pow_add,pow_succ 25]
    calc
      _ ≤ 4^(2*h+1) * (25*(10*(h+1))^3) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he
      _ = _ := by rw [mul_comm 25, ← mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 25)

lemma double_window {t q : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) : V t q ≠ U t q + t*q := by
  intro he
  have hA : q.choose (q/10) ∣ (q/5).lcmUpto * U t q :=
    double_dvd (by omega : t-1 ≤ 2*q) le_rfl (fun _ h h' => (double_carry ht hl hu h h').1)
  have hB : q.choose (q/10) ∣ (q/5).lcmUpto * V t q :=
    double_dvd (by omega : 2*t-1 ≤ q) (by omega) (fun _ h h' => (double_carry ht hl hu h h').2)
  rw [he, mul_add] at hB
  have h := (Nat.dvd_add_iff_right hA).mpr hB
  have hq0 : 0 < q := by omega
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (by positivity)) h
  let m := q/10
  have h1 := wt_lower (n := 10*m) (k := m) (by decide : 0 < 1) (by decide : 0 < 9)
    (by omega) (by omega) (by omega)
  rw [one_pow,mul_one, show 10*m-m = 9*m by omega,pow_mul, pow_mul] at h1
  have h' := Nat.pow_le_pow_left (by decide : 25*9^9 ≤ (1+9)^10) m
  rw [mul_pow] at h'
  rw [← mul_assoc] at h1
  have hm := (Nat.mul_le_mul_right_iff (by positivity : 0 < (9^9)^m)).mp (h'.trans h1)
  have hq := (Nat.choose_le_choose m (by omega : 10*m ≤ q)).trans hh
  apply not_le_of_gt (ten_gap m (by omega))
  calc
    _ ≤ (10*m+1)*((q/5).lcmUpto*(t*q)) := hm.trans (Nat.mul_le_mul_left _ hq)
    _ ≤ (10*(m+1))*(4^(2*m+1)*((10*(m+1))*(10*(m+1)))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul
        ((lcm_four _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.mul_le_mul (by omega) (by omega)))
    _ = _ := by rw [show (10*(m+1))^3 = (10*(m+1))*(10*(m+1)*(10*(m+1))) by ring]; ac_rfl

lemma UV_step {t q : ℕ} (ht : 3 ≤ t) (hq : 2*t ≤ q) :
    (U t (q+1)+t*(q+1))*V t q ≤ (U t q+t*q)*V t (q+1) := by
  have hs : ((2*q+1)*(2*q+2))*(q+1-(2*t-1)) ≤
      (q+1)*((2*q+1-(t-1))*(2*q+2-(t-1))) := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
    rw [show q+1-(2*t-1) = v+2 by omega, show 2*q+1-(t-1)=3*t+2*v+2 by omega,
      show 2*q+2-(t-1)=3*t+2*v+3 by omega,hv,hu,← Nat.cast_le (α := ℤ),← sub_nonneg]
    push_cast
    ring_nf
    positivity
  let X := (2*q+1-(t-1))*(2*q+2-(t-1))
  let Y := q+1-(2*t-1)
  let Z := (2*q+1)*(2*q+2)
  have hx : 0 < X := Nat.mul_pos (by omega) (by omega)
  have hy : 0 < Y := by unfold Y; omega
  have hA : U t (q+1)*X = U t q*Z := by
    unfold U X Z
    rw [mul_add 2 q 1, mul_one,mul_comm (2*q+1-(t-1)),← mul_assoc,
      choose_step (by omega : t-1 ≤ 2*q+1),mul_right_comm,choose_step (by omega : t-1 ≤ 2*q)]
    rw [mul_assoc]
  have hB : V t (q+1)*Y = V t q*(q+1) := choose_step (by omega)
  rw [add_mul,add_mul]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hx hy)).mp
    calc
      _ = U t (q+1)*X * (V t q*Y) := by ac_rfl
      _ = U t q*V t q * (Z*Y) := by rw [hA]; ac_rfl
      _ ≤ U t q*V t q * ((q+1)*X) := Nat.mul_le_mul_left _ hs
      _ = U t q * X * (V t (q+1) * Y) := by rw [hB]; ac_rfl
      _ = _ := by ac_rfl
  · calc
      _ = t*(V t q*(q+1)) := by ac_rfl
      _ = t*(V t (q+1)*Y) := by rw [hB]
      _ ≤ t*(V t (q+1)*q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by unfold Y; omega))
      _ = _ := by ac_rfl

lemma UV_mono {t q r : ℕ} (ht : 3 ≤ t) (hq : 2*t ≤ q) (hr : q ≤ r) :
    (U t r+t*r)*V t q ≤ (U t q+t*q)*V t r := by
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have h0 : 0 < V t r := Nat.choose_pos (by omega)
    apply (Nat.mul_le_mul_right_iff h0).mp
    calc
      _ = (U t (r+1)+t*(r+1))*V t r * V t q := by ac_rfl
      _ ≤ (U t r+t*r)*V t (r+1)*V t q :=
        Nat.mul_le_mul_right _ (UV_step ht (by omega))
      _ = (U t r+t*r)*V t q*V t (r+1) := by ac_rfl
      _ ≤ (U t q+t*q)*V t r*V t (r+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

lemma UV_cross {t q : ℕ} (ht : 3 ≤ t) (hq : 2*t ≤ q) (he : V t q = U t q+t*q)
    {r : ℕ} (hr : 2*t ≤ r) :
    (V t r < U t r+t*r → r < q) ∧ (U t r+t*r < V t r → q < r) := by
  have h0 : 0 < V t q := Nat.choose_pos (by omega)
  constructor
  · intro h
    by_contra! h'
    have hi := UV_mono ht hq h'
    rw [← he, mul_comm (V t q)] at hi
    exact (not_le_of_gt h) ((Nat.mul_le_mul_right_iff h0).mp hi)
  · intro h
    by_contra! h'
    have hi := UV_mono ht hr h'
    rw [← he, mul_comm (V t q)] at hi
    exact (not_le_of_gt h) ((Nat.mul_le_mul_right_iff h0).mp hi)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
lemma UV_small {k q : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) (hq : 2*3^(k+1) ≤ q) :
    V (3^(k+1)) q ≠ U (3^(k+1)) q + 3^(k+1)*q := by
  intro he
  let m := match k with
    | 1 => 36
    | 2 => 120
    | 3 => 370
    | _ => 1122
  have ht : 3 ≤ 3^(k+1) := by interval_cases k <;> decide
  have hh : 2*3^(k+1) ≤ m ∧ V (3^(k+1)) m < U (3^(k+1)) m + 3^(k+1)*m ∧
      U (3^(k+1)) (m+1) + 3^(k+1)*(m+1) < V (3^(k+1)) (m+1) := by
    unfold m U V
    interval_cases k <;> simp only [Nat.choose_eq_descFactorial_div_factorial] <;> decide +kernel
  have h1 := (UV_cross ht hq he hh.1).1 hh.2.1
  have h2 := (UV_cross ht hq he (by omega : 2*3^(k+1) ≤ m+1)).2 hh.2.2
  omega

lemma UV_lower {t q : ℕ} (ht : 729 ≤ t) (hl : 9*t < 2*q+2) (hu : 2*q ≤ 9*t) :
    V t q < U t q + t*q := by
  have hU : 23^t ≤ 72*(9*t+1)*U t q := by
    have h := weight_lower (n := 9*t) (k := t) (p := t) (c := 23) (d := 1)
      (a := 1) (b := 8) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he : (9*t).choose t = 9*(9*t-1).choose (t-1) := by
      have hh := Nat.add_one_mul_choose_eq (9*t-1) (t-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ 9*t),Nat.sub_add_cancel (by omega : 1 ≤ t)] at hh
      apply mul_right_cancel₀ (by omega : t ≠ 0)
      rw [← hh]; ring
    rw [he] at h
    apply h.trans
    unfold U
    convert! Nat.mul_le_mul_left (72*(9*t+1)) (Nat.choose_le_choose (t-1)
      (by omega : 9*t-1 ≤ 2*q)) using 1
    ring
  have hV : V t q ^ 2 ≤ 485^t := by
    have h := choose_prev_upper (n := q) (c := 1) (by omega : 0 < 2*t)
      (by omega) (by omega)
    rw [one_mul] at h
    refine (Nat.pow_le_pow_left h 2).trans ?_
    rw [sq]
    have hh : q.choose (2*t)*q.choose (2*t) ≤ (q+q).choose (4*t) := by
      rw [Nat.add_choose_eq]
      exact single_le_sum (f := fun x : ℕ × ℕ => q.choose x.1*q.choose x.2)
        (fun _ _ => Nat.zero_le _) (show (2*t,2*t) ∈ antidiagonal (4*t) by
          rw [HasAntidiagonal.mem_antidiagonal]; dsimp; omega)
    exact hh.trans (weight_upper (d := 1) (p := t) (a := 4) (b := 5)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hh : V t q * 10^t ≤ 221^t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow, ← pow_mul 10, mul_comm t, pow_mul, ← pow_mul 221,mul_comm t,pow_mul]
    apply (Nat.mul_le_mul_right _ hV).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have hg := exp_poly (a := 221) (b := 230) (c := 72) (k := 9)
    (by decide) (by decide) ht (by decide +kernel) (by decide)
  rw [show 230=23*10 by decide, mul_pow] at hg
  have hh' := (Nat.mul_le_mul_left (72*(9*t+1)) hh).trans_lt hg
  rw [← mul_assoc] at hh'
  have h' := (lt_of_mul_lt_mul_right hh' (Nat.zero_le _)).trans_le hU
  exact lt_of_lt_of_le (lt_of_mul_lt_mul_left h' (Nat.zero_le _)) (Nat.le_add_right _ _)

lemma UV_upper {t q : ℕ} (ht : 729 ≤ t) (hl : 24*t ≤ 5*q) (hu : 5*q < 24*t+5) :
    U t q + t*q < V t q := by
  have hU : U t q ≤ 25^t := by
    have h := choose_prev_upper (n := 2*q) (c := 1) (by omega : 0 < t)
      (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 10) (a := 10) (b := 87) (p := t)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide +kernel))
  have hV : 26^t ≤ 28*(5*t+1)*V t q := by
    have h := weight_lower (n := q) (k := 2*t) (p := t) (c := 26)
      (d := 5) (a := 10) (b := 14) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := q) (c := 2) (by omega : 0 < 2*t)
      (by omega) (by omega)
    apply h.trans
    unfold V
    convert! Nat.mul_le_mul_right 14 (Nat.mul_le_mul (by omega : q+1 ≤ 5*t+1) he) using 1
    ring
  have h1 := exp_poly (a := 1) (b := 5) (c := 1) (k := 5)
    (by decide) (by decide) ht (by decide +kernel) (by decide)
  rw [one_pow,one_mul,mul_one] at h1
  have h2 : t*q ≤ 25^t := by
    rw [show 25=5*5 by decide, mul_pow]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hg := exp_poly (a := 25) (b := 26) (c := 56) (k := 5)
    (by decide) (by decide) ht (by decide +kernel) (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (28*(5*t+1)))
  refine lt_of_le_of_lt ?_ (hg.trans_le hV)
  convert! Nat.mul_le_mul_left (28*(5*t+1)) (Nat.add_le_add hU h2) using 1
  ring

lemma UV_neq {k q : ℕ} (hk : 1 ≤ k) (hq : 2*3^(k+1) ≤ q) :
    V (3^(k+1)) q ≠ U (3^(k+1)) q + 3^(k+1)*q := by
  by_cases hk' : k ≤ 4
  · exact UV_small hk hk' hq
  let t := 3^(k+1)
  have ht : 729 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ k+1 by omega)
  intro he
  change V t q = U t q + t*q at he
  change 2*t ≤ q at hq
  have hlo := (UV_cross (by omega) hq he (by omega : 2*t ≤ 9*t/2)).1
    (UV_lower ht (by omega) (by omega))
  have hhi := (UV_cross (by omega) hq he (by omega : 2*t ≤ (24*t+4)/5)).2
    (UV_upper ht (by omega) (by omega))
  exact double_window ht (by omega) (by omega) he

lemma high_three {q k : ℕ} (hq : 1 < q) (hc : ¬3 ∣ q) (h : 2*q < 3^(k+1)) :
    F (2*3^(k+1)) q + F (3^(k+1)) (2*q) ≠ (3^(k+1) : ℤ)*q := by
  let t := 3^(k+1)
  change 2*q < t at h
  have ht : 0 < t := by omega
  let r := (-1 : ℤ)^(q-2) * ↑((2*t-1).choose (q-2))
  let s := (-1 : ℤ)^(2*q-2) * ↑((t-1).choose (2*q-2))
  have hr : r ≡ 1 [ZMOD 3] := alt_choose (b := k+1) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*t)]; exact dvd_mul_left _ _)
    (by change q-2 < t; omega)
  have hs : s ≡ 1 [ZMOD 3] := alt_choose (b := k+1) Nat.prime_three
    (by rw [Nat.sub_add_cancel ht]) (by change 2*q-2 < t; omega)
  have h1 := F_mul (by omega : 0 < 2*t) hq
  have h2 := F_mul ht (by omega : 1 < 2*q)
  change F (2*t) q * (↑(q-1) : ℤ) = -(↑(2*t) * r) at h1
  change F t (2*q) * (↑(2*q-1) : ℤ) = -(↑t * s) at h2
  rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one, Nat.cast_mul,Nat.cast_ofNat] at h1
  rw [Nat.cast_sub (by omega : 1 ≤ 2*q),Nat.cast_one, Nat.cast_mul,Nat.cast_ofNat] at h2
  intro he
  rw [← Nat.cast_ofNat (R := ℤ) (n := 3), ← Nat.cast_pow] at he
  change F (2*t) q + F t (2*q) = (t:ℤ)*q at he
  have h3 : (2*r*(2*q-1) + s*(q-1) + q*(q-1)*(2*q-1) : ℤ) = 0 := by
    apply mul_left_cancel₀ (by positivity : (t:ℤ) ≠ 0)
    linear_combination (2*(q:ℤ)-1)*h1 + (q-1)*h2 - ((q:ℤ)-1)*(2*q-1)*he
  rw [Int.ModEq] at hr hs
  have hq3 : q%3 ≠ 0 := fun hx => hc (Nat.dvd_of_mod_eq_zero hx)
  obtain ⟨a,ha⟩ : ∃ a : ℤ, r = 1+3*a := ⟨r/3,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b : ℤ, s = 1+3*b := ⟨s/3,by omega⟩
  rw [ha,hb] at h3
  rcases (show q%3 = 1 ∨ q%3 = 2 by omega) with hq'|hq'
  · rw [show (q:ℤ) = 1 + 3*(q/3 : ℤ) by omega] at h3
    ring_nf at h3
    omega
  · rw [show (q:ℤ) = 2 + 3*(q/3 : ℤ) by omega] at h3
    ring_nf at h3
    omega

lemma middle_gap {x y : ℕ} (hx : 5 ≤ x) (hy : x < y) (hu : y ≤ 2*x+1) :
    (2*x).choose (y-1) + 2*(x*y) < U x y := by
  have hcen : (2*x).choose (y-1) ≤ (2*x).choose x := by
    simpa using Nat.choose_le_middle (y-1) (2*x)
  have hbig : 8*x^2+4*x < (2*x).choose x := by
    by_cases h5 : x=5
    · subst x; decide +kernel
    have hx : 6 ≤ x := by omega
    have hh := Nat.descFactorial_eq_factorial_mul_choose (2*x) 4
    rw [show Nat.factorial 4=24 by decide] at hh
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,mul_one,Nat.sub_zero] at hh
    have h4' : (2*x-3)*((2*x-2)*((2*x-1)*(2*x))) > 24*(8*x^2+4*x) := by
      obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le hx
      rw [hu',show 2*(6+u)-3=9+2*u by omega, show 2*(6+u)-2=10+2*u by omega,
        show 2*(6+u)-1=11+2*u by omega]
      rw [gt_iff_lt, ← Nat.cast_lt (α := ℤ),← sub_pos]
      push_cast
      ring_nf
      positivity
    have hmid : (2*x).choose 4 ≤ (2*x).choose x := by simpa using Nat.choose_le_middle 4 (2*x)
    omega
  have h0 : (2*x+2).choose (x-1) * ((x+2)*(x+3)*(x+1)) =
      (2*x).choose x * (x*(2*x+1)*(2*x+2)) := by
    have h1 := Nat.choose_mul_succ_eq (2*x) (x-1)
    have h2 := Nat.choose_mul_succ_eq (2*x+1) (x-1)
    have h3 := Nat.choose_succ_right_eq (2*x) (x-1)
    rw [show 2*x+1-(x-1)=x+2 by omega] at h1
    rw [show 2*x+1+1=2*x+2 by omega,show 2*x+2-(x-1)=x+3 by omega] at h2
    rw [show x-1+1=x by omega, show 2*x-(x-1)=x+1 by omega] at h3
    calc
      _ = (2*x+2).choose (x-1) * (x+3) * (x+2) * (x+1) := by ac_rfl
      _ = (2*x+1).choose (x-1) * (x+2) * (2*x+2) * (x+1) := by rw [← h2]; ac_rfl
      _ = (2*x).choose (x-1) * (x+1) * (2*x+1) * (2*x+2) := by rw [← h1]; ac_rfl
      _ = _ := by rw [← h3]; ac_rfl
  have hr : 3*((x+2)*(x+3)*(x+1)) ≤ 2*(x*(2*x+1)*(2*x+2)) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hx
    rw [hv]
    ring_nf
    gcongr <;> omega
  have hr' : 3*(2*x).choose x ≤ 2*(2*x+2).choose (x-1) := by
    apply (Nat.mul_le_mul_right_iff (by positivity : 0 < (x+2)*(x+3)*(x+1))).mp
    rw [mul_assoc 2,h0]
    nlinarith [Nat.mul_le_mul_left ((2*x).choose x) hr]
  have hs : (2*x+2).choose (x-1) ≤ U x y := Nat.choose_le_choose _ (by omega)
  nlinarith [Nat.mul_le_mul_left x hu]

lemma double_formula {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (k : ℕ) :
    a (3^k*(2*q)) - 1 =
      B (2*3^(k+1)) q + B (3^(k+1)) (2*q) - (3^(k+1) : ℤ)*q := by
  have hq0 := hq.pos
  have h3 : ¬3 ∣ 2*q := by
    intro h
    rcases Nat.prime_three.dvd_or_dvd h with h|h
    · exact absurd h (by decide)
    · exact (by omega : 3 ≠ q) ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide))
  have hcop := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide : 0 < 2) (by omega))).symm
  let t := 3^(k+1)
  have ht : 3 ≤ t := by unfold t; rw [pow_succ]; have := pow_pos (by decide : 0 < 3) k; omega
  have he := residual (k := k) (by positivity : 0 < 2*q) h3
  rw [← pow_one q, sum_prime_factor hq hcop 1 (fun f g => G (t*g) f),pow_one] at he
  simp only [sum_range_succ,sum_range_zero,zero_add, tsub_zero,pow_one,tsub_self,pow_zero,
    mul_one] at he
  rw [Nat.sum_divisorsAntidiagonal (fun f g => G (t*(g*q)) f + G (t*g) (f*q)),
      Nat.prime_two.divisors,sum_insert (by decide),sum_singleton, Nat.div_self (by decide),
      Nat.div_one,one_mul,mul_one,G_unit (show 2 < t*(2*q) by nlinarith)] at he
  have he' : F (t*q) 2 = -((t:ℤ)*q) := by simp [F]
  have hz : F 2 (t*q) = 0 := by
    have h : 3 < t*q := by nlinarith
    simp [F,Nat.choose_eq_zero_of_lt (by omega : 2 < t*q-1)]
  rw [he, mul_comm t 2]
  simp only [G, if_neg hq.ne_one, if_neg (by omega : t ≠ 1),
    if_neg (by omega : 2*t ≠ 1),if_neg (by omega : 2*q ≠ 1),if_neg (by decide : 2 ≠ 1),
    if_neg (by nlinarith : t*q ≠ 1)]
  rw [show B (t*q) 2 = -((t:ℤ)*q) by rw [B,he',hz,sub_zero]]
  unfold t
  push_cast
  ring

lemma double_absurd {q k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hk : 1 ≤ k) :
    a (3^k*(2*q)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  have ht : 5 ≤ t := (by decide : 5 ≤ 3^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have ho := hq.odd_of_ne_two (by omega)
  have ho' : Odd t := (by decide : Odd 3).pow
  have hr := double_formula hq hq5 k
  rw [he,sub_self,← Nat.cast_ofNat (R := ℤ) (n := 3),← Nat.cast_pow] at hr
  change 0 = B (2*t) q + B t (2*q) - (t:ℤ)*q at hr
  have hc : ¬3 ∣ q := by
    intro h
    exact (by omega : 3 ≠ q) ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide))
  have hd : 3 ∣ t := dvd_pow_self _ (by omega)
  have hne : q ≠ t := fun h => hc (h.symm ▸ hd)
  rw [B,B] at hr
  by_cases hh : 2*q+1 < t
  · rw [show F q (2*t) = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : q < 2*t-1)],
      show F (2*q) t = 0 by
        simp [F,Nat.choose_eq_zero_of_lt (by omega : 2*q < t-1)]] at hr
    exact high_three (k := k) hq.one_lt hc (by change 2*q < t; omega) (by change F (2*t) q + F t (2*q) = (t:ℤ)*q; omega)
  have heven (n m : ℕ) (hm : 0 < m) : F n (2*m) = -↑(n.choose (2*m-1)) := by
    have ho'' : Odd (2*m-1) := ⟨m-1,by omega⟩
    rw [F,ho''.neg_one_pow,neg_one_mul]
  rw [F_odd _ ho, F_odd _ ho', heven _ _ (by omega), heven _ _ (by omega)] at hr
  rw [← Nat.cast_mul] at hr
  by_cases hh' : 2*t+1 < q
  · rw [Nat.choose_eq_zero_of_lt (by omega : 2*t < q-1),
      Nat.choose_eq_zero_of_lt (by omega : t < 2*q-1)] at hr
    apply UV_neq hk (by change 2*t ≤ q; omega)
    change q.choose (2*t-1) = (2*q).choose (t-1) + t*q
    omega
  have aux (x y : ℕ) (hx : 5 ≤ x) (hy : Odd y) (h : y ≤ 2*x+1) (hxy : x < y) :
      y.choose (2*x-1) ≤ x*y := by
    by_cases h' : y < 2*x-1
    · simp [Nat.choose_eq_zero_of_lt h']
    by_cases he' : y = 2*x-1
    · rw [← he', Nat.choose_self]
      exact Nat.mul_pos (by omega) (by omega)
    obtain ⟨j,hj⟩ := hy
    have he : y=2*x+1 := by omega
    rw [← Nat.choose_symm (by omega : 2*x-1 ≤ y), show y-(2*x-1)=2 by omega]
    have hc' := Nat.choose_succ_right_eq y 1
    rw [Nat.choose_one_right, show y-1=2*x by omega] at hc'
    nlinarith
  rcases lt_or_gt_of_ne hne with h|h
  · have hi := middle_gap hq5 h (by omega)
    unfold U at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : q < 2*t-1), mul_comm t q] at hr
    have h1 := aux q t hq5 ho' (by omega) h
    omega
  · have hi := middle_gap ht h (by omega)
    unfold U at hi
    rw [Nat.choose_eq_zero_of_lt (by omega : t < 2*q-1)] at hr
    have hl := aux t q ht ho (by omega) h
    omega

theorem cofactor_twice_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (k : ℕ) :
    a (3^k*(2*q)) ≠ 1 := by
  cases k with
  | zero => simpa using double_prime hq hq5
  | succ k => exact double_absurd hq hq5 (by omega)
#print axioms cofactor_twice_prime
