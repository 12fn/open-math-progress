import OMAStatements.S_oeis_a268298

open Finset Polynomial
open OMA.S_oeis_a268298
namespace A268298

def F (d e : ℕ) : ℤ := (-1) ^ (e - 1) * (d.choose (e - 1) : ℤ)

def B (d e : ℕ) : ℤ := F d e - F e d

lemma positive_term {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (X ^ n * (1 - X ^ n) ^ (3 * n) : ℤ[X]).coeff N =
      if n ∣ N then F (3*n) (N/n) else 0 := by
  rw [coeff_X_pow_mul', if_pos hnN, sub_eq_add_neg, add_comm, add_pow,
    Polynomial.finsetSum_coeff]
  have eq (i : ℕ) :
      ((-(X ^ n) : ℤ[X]) ^ i * 1 ^ (3*n-i) * ↑((3*n).choose i)).coeff (N-n) =
        if N-n = n*i then (-1 : ℤ)^i * ↑((3*n).choose i) else 0 := by
    rw [neg_pow, one_pow, mul_one, ← pow_mul, ← map_natCast (C : ℤ →+* ℤ[X]),
        ← map_one (C : ℤ →+* ℤ[X]), ← map_neg, ← map_pow, coeff_mul_C,
        coeff_C_mul, coeff_X_pow]
    split <;> simp
  simp_rw [eq]
  split_ifs with h
  · have he : N - n = n * (N/n - 1) := by
      rw [Nat.mul_sub, Nat.mul_div_cancel' h, mul_one]
    simp only [he, mul_right_inj' hn.ne', sum_ite_eq, mem_range, F]
    split
    · rfl
    · rename_i hlt
      rw [Nat.choose_eq_zero_of_lt (by omega : 3*n < N/n - 1)]
      simp
  · apply sum_eq_zero
    intro i _
    rw [if_neg]
    intro hi
    exact h ⟨i+1, by rw [mul_add, mul_one, ← hi, Nat.sub_add_cancel hnN]⟩

lemma negative_term {N n : ℕ} (hn : 0 < n) :
    (if 3*n^2-n ≤ N ∧ n ∣ N-(3*n^2-n) then
      (-1 : ℤ)^n * ↑((3*n+(N-(3*n^2-n))/n-1).choose ((N-(3*n^2-n))/n))
    else 0) = if n ∣ N then -F (N/n) (3*n) else 0 := by
  have he : 3*n^2-n = n*(3*n-1) := by rw [Nat.mul_sub, mul_one]; congr 1; ring
  rw [he]
  by_cases hd : n ∣ N
  · obtain ⟨q, rfl⟩ := hd
    rw [if_pos (dvd_mul_right n q), Nat.mul_div_cancel_left q hn]
    by_cases h : 3*n-1 ≤ q
    · rw [if_pos ⟨Nat.mul_le_mul_left n h, by rw [← Nat.mul_sub]; exact dvd_mul_right _ _⟩,
          ← Nat.mul_sub, Nat.mul_div_cancel_left _ hn, show 3*n+(q-(3*n-1))-1 = q by omega,
          Nat.choose_symm h, F, ← neg_mul]
      have hs : (-1 : ℤ)^(3*n) = (-1 : ℤ)^n := by rw [pow_mul]; norm_num
      rw [show 3*n = 3*n-1+1 by omega, pow_succ] at hs
      rw [mul_neg_one] at hs
      rw [hs]
    · rw [if_neg (fun h' => h ((Nat.mul_le_mul_left_iff hn).mp h'.1)), F,
          Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]
      simp
  · rw [if_neg hd, if_neg]
    exact fun h => hd ((Nat.dvd_sub_iff_left h.1 (dvd_mul_right n _)).mp h.2)

lemma divisor_sum {N : ℕ} (hN : 0 < N) :
    a N = ∑ z ∈ N.divisorsAntidiagonal, B (3*z.1) z.2 := by
  rw [a, if_neg hN.ne', zero_add, ← sum_add_distrib,
      Nat.sum_divisorsAntidiagonal (fun n e => B (3*n) e)]
  have hs : N.divisors = (Icc 1 N).filter (· ∣ N) := by
    ext n
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hN, Nat.le_of_dvd hN h.1⟩, h.1⟩,
      fun h => ⟨h.2,hN.ne'⟩⟩
  rw [hs, sum_filter]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rw [positive_term hl hu, negative_term hl]
  split <;> simp [B, sub_eq_add_neg]

lemma cancel_three (N : ℕ) :
    ∑ z ∈ N.divisorsAntidiagonal.filter (fun z => 3 ∣ z.2), B (3*z.1) z.2 = 0 := by
  let g : ℕ × ℕ → ℕ × ℕ := fun z => (z.2/3,3*z.1)
  apply sum_involution (fun z _ => g z)
  · intro z hz
    have h := (mem_filter.mp hz).2
    dsimp [g,B]
    rw [Nat.mul_div_cancel' h]
    ring
  · intro z hz hn he
    apply hn
    have h : 3*z.1 = z.2 := congrArg Prod.snd he
    simp [B,h]
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hn⟩,dvd_mul_right _ _⟩
    dsimp [g]
    rw [← mul_assoc, Nat.div_mul_cancel h, mul_comm, he]
  · intro z hz
    have h := (mem_filter.mp hz).2
    simp [g,Nat.mul_div_cancel' h]

lemma paired {k M : ℕ} (hM : 0 < M) (hc : ¬3 ∣ M) :
    a (3^k*M) = ∑ z ∈ M.divisorsAntidiagonal, B (3^(k+1)*z.2) z.1 := by
  have hN : 0 < 3^k*M := by positivity
  rw [divisor_sum hN, ← sum_filter_add_sum_filter_not _ (fun z : ℕ × ℕ => 3 ∣ z.2),
    cancel_three, zero_add]
  symm
  apply sum_bij (fun z _ => (3^k*z.2,z.1))
  · intro z hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    refine mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hN.ne'⟩,?_⟩
    · dsimp
      rw [mul_assoc, mul_comm z.2, he]
    · exact fun hd => hc (he ▸ dvd_mul_of_dvd_left hd _)
  · intro x hx y hy h
    simp only [Prod.mk.injEq, mul_right_inj' (by positivity : (3:ℕ)^k ≠ 0)] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨u,v⟩ h
    simp only [mem_filter, Nat.mem_divisorsAntidiagonal] at h
    have hcop := ((Nat.prime_three.coprime_iff_not_dvd.mpr h.2).pow_left k)
    have hd : 3^k ∣ u := hcop.dvd_of_dvd_mul_right (h.1.1.symm ▸ dvd_mul_right _ M)
    obtain ⟨w,rfl⟩ := hd
    refine ⟨(v,w),Nat.mem_divisorsAntidiagonal.mpr ⟨?_,hM.ne'⟩,rfl⟩
    dsimp
    rw [mul_comm]
    exact mul_left_cancel₀ (by positivity : (3:ℕ)^k ≠ 0) (by rw [← mul_assoc]; exact h.1.1)
  · intro z _
    dsimp
    rw [pow_succ', mul_assoc]

lemma power_three (k : ℕ) : a (3^k) = 1 := by
  have h' : 1 < 3^(k+1)-1 := by
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  simpa [B,F,Nat.choose_eq_zero_of_lt h'] using paired (k := k) (M := 1) (by decide) (by decide)

lemma B_nonzero {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hne : d ≠ e) : B d e ≠ 0 := by
  suffices aux : ∀ x y : ℕ, 0 < x → x < y → F y x ≠ F x y by
    rw [B,sub_ne_zero]
    rcases lt_or_gt_of_ne hne with h|h
    · exact (aux d e hd h).symm
    · exact aux e d he h
  intro x y hx hxy
  have hpos := Nat.choose_pos (by omega : x-1 ≤ y)
  rw [F,F]
  by_cases h : x < y-1
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, mul_zero]
    exact mul_ne_zero (by simp) (by positivity)
  · rw [show y-1 = x by omega, Nat.choose_self, Nat.cast_one, mul_one]
    have heq : (-1 : ℤ)^x = (-1 : ℤ)^(x-1) * (-1) := by
      rw [← pow_succ,Nat.sub_add_cancel hx]
    rw [heq]
    exact fun hc => (by omega : (↑(y.choose (x-1)) : ℤ) ≠ -1) (mul_left_cancel₀ (by simp) hc)

lemma prime_cofactor {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (k : ℕ) :
    a (3^k*p) ≠ 1 := by
  have hc : ¬3 ∣ p := by
    intro h
    exact h3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have ht : 2 < 3^(k+1) := by
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  have hne : 3^(k+1) ≠ p := fun he => hc (he ▸ dvd_pow_self _ (by omega : k+1 ≠ 0))
  have hB : B (3^(k+1)*p) 1 = 1 := by
    have h := Nat.le_mul_of_pos_right (3^(k+1)) hp.pos
    simp [B,F,Nat.choose_eq_zero_of_lt (by omega : 1 < 3^(k+1)*p-1)]
  rw [paired hp.pos hc, Nat.sum_divisorsAntidiagonal (fun f g => B (3^(k+1)*g) f),
    hp.divisors, sum_insert (by simp [Ne.symm hp.ne_one]), sum_singleton]
  simp [Nat.div_self hp.pos,hB,B_nonzero (by omega : 0 < 3^(k+1)) hp.pos hne]

def G (d e : ℕ) : ℤ :=
  B d e - (if e = 1 then 1 else 0) + (if d = 1 then 1 else 0)

lemma G_swap (d e : ℕ) : G d e = -G e d := by unfold G B; ring

lemma residual {k M : ℕ} (hM : 0 < M) (hc : ¬3 ∣ M) :
    a (3^k*M) - 1 = ∑ z ∈ M.divisorsAntidiagonal, G (3^(k+1)*z.2) z.1 := by
  rw [paired hM hc, Nat.sum_divisorsAntidiagonal (fun f g => B (3^(k+1)*g) f),
    Nat.sum_divisorsAntidiagonal (fun f g => G (3^(k+1)*g) f)]
  have hn (f : ℕ) : 3^(k+1)*(M/f) ≠ 1 := by
    rw [pow_succ', mul_assoc]
    omega
  simp only [G,hn,if_false,add_zero,sum_sub_distrib]
  rw [sum_ite_eq' _ 1 (fun _ => (1 : ℤ)), if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hM.ne'⟩)]

def D (x y : ℕ) : ℤ := (-1 : ℤ)^(y-1) * ↑y * ↑(x.choose y)

def central (t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal, (D (t*z.2) z.1 - D z.1 (t*z.2))

lemma G_unit {d : ℕ} (h : 2 < d) : G d 1 = 0 := by
  simp [G,B,F,show d ≠ 1 by omega,Nat.choose_eq_zero_of_lt (by omega : 1 < d-1)]

lemma log_by_count {n p b : ℕ} (hp : p.Prime) (hb : Nat.log p n < b) :
    Nat.log p n = ∑ i ∈ Ico 1 b, if p^i ≤ n then 1 else 0 := by
  rw [← sum_filter]
  have hh : (Ico 1 b).filter (fun i => p^i ≤ n) = Ico 1 (Nat.log p n+1) := by
    ext i
    simp only [mem_filter, mem_Ico]
    constructor
    · exact fun h => ⟨h.1.1, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt h.2)⟩
    · intro h
      refine ⟨⟨h.1,by omega⟩,?_⟩
      apply le_trans (Nat.pow_le_pow_right hp.pos (Nat.le_of_lt_succ h.2))
      exact Nat.pow_log_le_self _ (by intro he; simp [he] at h; omega)
  simp [hh,Nat.card_Ico]

lemma level_bound {n a b w : ℕ} (h : n = a+b) (hba : b ≤ a) (_hw : 0 < w) :
    (if w ≤ n then 1 else 0) ≤ (if w ≤ a then 1 else 0) +
      (if w ≤ a%w + b%w then 1 else 0) := by
  by_cases ha : w ≤ a
  · rw [if_pos ha]; split <;> omega
  · rw [Nat.mod_eq_of_lt (by omega : a < w),Nat.mod_eq_of_lt (by omega : b < w), ← h]
    omega

lemma count_filter_nat (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (∑ i ∈ s, if P i then 1 else 0 : ℕ) = #(s.filter P) := by rw [← sum_filter]; simp

lemma lcm_step {n a b : ℕ} (h : n = a+b) (hba : b ≤ a) :
    n.lcmUpto ∣ a.lcmUpto * n.choose a := by
  have ha : a ≤ n := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero ha))]
  intro p hp
  have hb := Nat.log_mono_right (b := p) ha
  let k := Nat.log p n + 1
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero ha),
    Finsupp.add_apply, Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp,
    Nat.factorization_choose hp ha (by omega : Nat.log p n < k),
    log_by_count hp (by omega : Nat.log p n < k), log_by_count hp (by omega : Nat.log p a < k),
    show n-a=b by omega, ← count_filter_nat, ← sum_add_distrib]
  exact sum_le_sum fun i _ => level_bound h hba (pow_pos hp.pos i)

lemma lcm_four (n : ℕ) : n.lcmUpto ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp [Nat.lcmUpto]
    let a := (n+1)/2
    let b := n/2
    have ha : a ≤ n := by omega
    have hh : 0 < n := by omega
    have hchoose : n.choose a ≤ 2^(n-1) := by
      simpa [Nat.sub_add_cancel hh] using Nat.choose_succ_le_two_pow (n-1) a
    calc
      _ ≤ a.lcmUpto * n.choose a := Nat.le_of_dvd
        (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos ha))
        (lcm_step (show n=a+b by omega) (by omega))
      _ ≤ 4^a * 2^(n-1) := Nat.mul_le_mul (ih a (by omega)) hchoose
      _ ≤ 4^n := by
        rw [show 4=2^2 by decide, ← pow_mul, ← pow_add, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)

def wt (n a b i : ℕ) : ℕ := n.choose i * a^i * b^(n-i)

lemma wt_succ {n i : ℕ} (a b : ℕ) (h : i < n) :
    wt n a b (i+1) * ((i+1)*b) = wt n a b i * ((n-i)*a) := by
  unfold wt
  rw [pow_succ a]
  have he : b^(n-i) = b^(n-(i+1))*b := by rw [← pow_succ,show n-(i+1)+1=n-i by omega]
  rw [he]
  calc
    _ = n.choose (i+1)*(i+1) * (a^i * a * b^(n-(i+1)) * b) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq]; ring

lemma wt_peak {n k a b : ℕ} (_ha : 0 < a) (hb : 0 < b) (hk : k ≤ n)
    (hl : k*b ≤ (n-k+1)*a) (hu : (n-k)*a ≤ (k+1)*b)
    (i : ℕ) (hi : i ≤ n) : wt n a b i ≤ wt n a b k := by
  rcases le_total i k with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i h ih =>
      apply le_trans _ ih
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.succ_pos i) hb)).mp
      rw [wt_succ _ _ (by omega)]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans
        (hl.trans (Nat.mul_le_mul_right _ (by omega))))
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih =>
      apply le_trans _ (ih (by omega))
      apply (Nat.mul_le_mul_right_iff (Nat.mul_pos (Nat.succ_pos i) hb)).mp
      rw [wt_succ _ _ hi]
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ (by omega : n-i ≤ n-k)).trans
        (hu.trans (Nat.mul_le_mul_right _ (by omega))))

lemma wt_sum (n a b : ℕ) : (∑ i ∈ range (n+1), wt n a b i) = (a+b)^n := by
  rw [add_pow]
  exact sum_congr rfl fun i _ => by unfold wt; rw [Nat.cast_id]; ring

lemma wt_upper {n k : ℕ} (a b : ℕ) (hk : k ≤ n) :
    n.choose k * a^k * b^(n-k) ≤ (a+b)^n := by
  rw [← wt_sum]
  exact single_le_sum (f := wt n a b) (fun _ _ => Nat.zero_le _)
    (show k ∈ range (n+1) from mem_range.mpr (by omega))

lemma wt_lower {n k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : k ≤ n)
    (hl : k*b ≤ (n-k+1)*a) (hu : (n-k)*a ≤ (k+1)*b) :
    (a+b)^n ≤ (n+1) * (n.choose k * a^k * b^(n-k)) := by
  rw [← wt_sum]
  calc
    _ ≤ ∑ _ ∈ range (n+1), wt n a b k := by
      exact sum_le_sum fun i hi => wt_peak ha hb hk hl hu i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]; rfl

lemma choose_step {k n : ℕ} (_hk : k ≤ n) :
    (n+1).choose k * (n+1-k) = n.choose k * (n+1) :=
  (Nat.choose_mul_succ_eq n k).symm

def A (p q : ℕ) := (3*q).choose (p-1)

lemma weight_upper {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (he : k*d = a*p) (hk : k ≤ n) (hn : n*d ≤ (a+b)*p)
    (hh : (a+b)^(a+b) ≤ c^d * (a^a*b^b)) : n.choose k ≤ c^p := by
  have ht := Nat.pow_le_pow_left (wt_upper a b hk) d
  rw [mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul (a+b), he] at ht
  let r := (a+b)*p - n*d
  have hr : n*d+r = (a+b)*p := by unfold r; omega
  have hr' : (n-k)*d+r=b*p := by rw [Nat.sub_mul, he]; rw [add_mul] at hr; have := Nat.mul_le_mul_right d hk; omega
  have hi := Nat.mul_le_mul ht (Nat.pow_le_pow_left (show b ≤ a+b by omega) r)
  rw [mul_assoc (_ * _) (b^_), ← pow_add, hr', ← pow_add, hr] at hi
  have hu := Nat.pow_le_pow_left hh p
  rw [← pow_mul (a+b),mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul c, mul_comm d p,
    pow_mul c] at hu
  have hf := hi.trans hu
  rw [mul_assoc] at hf
  exact (Nat.pow_le_pow_iff_left hd.ne').mp ((Nat.mul_le_mul_right_iff (by positivity : 0 < a^(a*p)*b^(b*p))).mp hf)

lemma weight_lower {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (he : k*d = a*p) (hk : k ≤ n) (hn : (a+b)*p ≤ n*d) (hn' : n*d ≤ (a+b)*p+d)
    (hl : k*b ≤ (n-k+1)*a) (hu : (n-k)*a ≤ (k+1)*b)
    (hh : c^d * (a^a*b^b) ≤ (a+b)^(a+b)) : c^p ≤ (n+1)*n.choose k*b := by
  have ht := Nat.pow_le_pow_left (wt_lower ha hb hk hl hu) d
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul (a+b), he] at ht
  have hv := Nat.pow_le_pow_left hh p
  rw [← pow_mul (a+b),mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul c, mul_comm d p,
    pow_mul c] at hv
  have hi := (hv.trans (Nat.pow_le_pow_right (by omega) hn)).trans ht
  have hs : (n-k)*d ≤ b*p+d := by rw [Nat.sub_mul, he]; rw [add_mul] at hn'; omega
  have h : (c^p)^d ≤ ((n+1)*n.choose k*b)^d := by
    apply (Nat.mul_le_mul_right_iff (by positivity : 0 < a^(a*p)*b^(b*p))).mp
    apply hi.trans
    calc
      _ ≤ (n+1)^d * ((n.choose k^d * a^(a*p)) * b^(b*p+d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hs))
      _ = _ := by rw [pow_add, mul_pow, mul_pow]; ring
  exact (Nat.pow_le_pow_iff_left hd.ne').mp h

lemma shift_choose {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    n.choose k * k = n.choose (k-1) * (n-k+1) := by
  · simpa [Nat.sub_add_cancel hk, show n-(k-1) = n-k+1 by omega]
      using Nat.choose_succ_right_eq n (k-1)

lemma choose_prev_upper {k n c : ℕ} (hk : 0 < k) (hk' : k ≤ n) (h : k ≤ c*(n-k+1)) :
    n.choose (k-1) ≤ c*n.choose k := by
  apply (Nat.mul_le_mul_right_iff hk).mp
  calc
    _ ≤ n.choose (k-1) * (c*(n-k+1)) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_left_comm, ← shift_choose hk hk', mul_assoc]

lemma choose_prev_lower {k n c : ℕ} (hk : 0 < k) (hk' : k ≤ n) (h : n-k+1 ≤ c*k) :
    n.choose k ≤ c*n.choose (k-1) := by
  apply (Nat.mul_le_mul_right_iff hk).mp
  rw [shift_choose hk hk',mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ h

lemma exp_poly {a b c k r n : ℕ} (hr : 0 < r) (hb : 0 < b) (hn : r ≤ n)
    (h0 : c*(k*r+1)*a^r < b^r) (hs : (r+1)*a ≤ r*b) :
    c*(k*n+1)*a^n < b^n := by
  induction n, hn using Nat.le_induction with
  | base => exact h0
  | succ n hn ih =>
    have hba : a ≤ b := by nlinarith
    have h : (k*(n+1)+1)*a ≤ (k*n+1)*b := by
      have hl : (n+1)*a ≤ n*b := by nlinarith
      nlinarith [Nat.mul_le_mul_left k hl]
    rw [pow_succ,pow_succ]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih hb)
    convert! Nat.mul_le_mul_left (c*a^n) h using 1 <;> ring

def fastC (n k : ℕ) := n.descFactorial k / k.factorial

def U (t q : ℕ) := (2*q).choose (t-1)

def V (t q : ℕ) := q.choose (2*t-1)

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

lemma binom_step_lo {n k x y : ℕ} (hk : k ≤ n) (h : (n+1-k)*x ≤ (n+1)*y) :
    x*n.choose k ≤ y*(n+1).choose k := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < n+1-k)).mp
  calc
    _ = n.choose k * ((n+1-k)*x) := by ac_rfl
    _ ≤ n.choose k * ((n+1)*y) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← mul_assoc, Nat.choose_mul_succ_eq]; ac_rfl

lemma binom_iter_lo {n k x y : ℕ} (hk : k ≤ n) (m : ℕ)
    (h : ∀ i, i < m → (n+i+1-k)*x ≤ (n+i+1)*y) :
    x^m*n.choose k ≤ y^m*(n+m).choose k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i h' => h i (by omega))
    have hj := binom_step_lo (by omega : k ≤ n+m) (h m (by omega))
    rw [pow_succ,pow_succ,← add_assoc]
    calc
      _ = x*(x^m*n.choose k) := by ac_rfl
      _ ≤ x*(y^m*(n+m).choose k) := Nat.mul_le_mul_left _ hi
      _ = y^m*(x*(n+m).choose k) := by ac_rfl
      _ ≤ y^m*(y*(n+m+1).choose k) := Nat.mul_le_mul_left _ hj
      _ = _ := by ac_rfl

def H (a b : ℕ) := (4*b).choose (a-1)

lemma ratio_iter {x y r l : ℕ} {f g : ℕ → ℕ} (hr : l ≤ r)
    (hp : ∀ i, l ≤ i → i < r → 0 < g i)
    (h : ∀ i, l ≤ i → i < r → x * f (i+1) * g i ≤ y * f i * g (i+1)) :
    x^(r-l)*f r*g l ≤ y^(r-l)*f l*g r := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hi' := ih (fun j hj hj' => hp j hj (by omega)) (fun j hj hj' => h j hj (by omega))
    have hs := h i hi (by omega)
    apply (Nat.mul_le_mul_right_iff (hp i hi (by omega))).mp
    rw [show i+1-l=i-l+1 by omega,pow_succ,pow_succ]
    calc
      _ = (x^(i-l)*g l)*(x*f (i+1)*g i) := by ac_rfl
      _ ≤ (x^(i-l)*g l)*(y*f i*g (i+1)) := Nat.mul_le_mul_left _ hs
      _ = (x^(i-l)*f i*g l)*(y*g (i+1)) := by ac_rfl
      _ ≤ (y^(i-l)*f l*g i)*(y*g (i+1)) := Nat.mul_le_mul_right _ hi'
      _ = _ := by ac_rfl

lemma ratio_bound {x y r m u v A B : ℕ} (hx : 0 < x) (hy : y ≤ x)
    (hm : m ≤ r) (hu : u*y^m ≤ v*x^m) (h : x^r*A ≤ y^r*B) :
    u*A ≤ v*B := by
  have he : u*y^r ≤ v*x^r := by
    rw [← Nat.add_sub_of_le hm,pow_add,pow_add,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul hu (Nat.pow_le_pow_left hy _)
  apply (Nat.mul_le_mul_right_iff (pow_pos hx r)).mp
  calc
    _ = u*(x^r*A) := by ac_rfl
    _ ≤ u*(y^r*B) := Nat.mul_le_mul_left _ h
    _ = u*y^r*B := by rw [mul_assoc]
    _ ≤ v*x^r*B := Nat.mul_le_mul_right _ he
    _ = _ := by ac_rfl

def mag (P s : ℕ) := (P/s).choose (s-1)

lemma mag_prod {P s l : ℕ} (hs : 0 < s) (he : P = s*l) :
    mag P s = l.choose (s-1) := by
  rw [mag,he,Nat.mul_div_cancel_left _ hs]

lemma exp_five_four : Real.exp (5/4) ≤ 4 := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by norm_num) (by decide : (4:ℕ) ≠ 0)
  have h2 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by decide : (5:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,show (↑(4:ℕ) : ℝ)*(5/4)=↑(5:ℕ)*1 by norm_num, Real.exp_nat_mul] at h1
  linarith

lemma exp_ratio {x y k : ℕ} (hx : 0 < x) (h : 4*k*y ≤ 5*x) :
    (x+y)^k ≤ 4*x^k := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy : (4:ℝ)*k*y ≤ 5*x := by exact_mod_cast h
  have hh : (k:ℝ)*((y:ℝ)/x) ≤ 5/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hx']
    linarith
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  calc
    _ = ((y:ℝ)/x+1)^k*x^k := by rw [← mul_pow,add_mul,div_mul_cancel₀ _ hx'.ne',one_mul,add_comm]
    _ ≤ Real.exp ((y:ℝ)/x)^k*x^k := by
      gcongr
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right ((Real.exp_monotone hh).trans exp_five_four) (by positivity)

lemma binom_compare {m n k : ℕ} (hkn : k < n) (hn : n ≤ m)
    (h : 4*k*(m-n) ≤ 5*(n-k)) :
    m.choose k ≤ 4*n.choose k := by
  have hh := ratio_iter (f := m.choose) (g := n.choose) (x := n-k) (y := m-k)
    (Nat.zero_le k) (fun i hi hi' => Nat.choose_pos (by omega)) (by
      intro i hi hi'
      have he : (n-k)*(m-i) ≤ (m-k)*(n-i) := by
        rw [show m-i=m-k+(k-i) by omega, show n-i=n-k+(k-i) by omega]
        nlinarith [Nat.mul_le_mul_right (k-i) (by omega : n-k ≤ m-k)]
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < i+1)).mp
      calc
        _ = (n-k)*(m.choose (i+1)*(i+1))*n.choose i := by ac_rfl
        _ = m.choose i*n.choose i*((n-k)*(m-i)) := by rw [Nat.choose_succ_right_eq];ac_rfl
        _ ≤ m.choose i*n.choose i*((m-k)*(n-i)) := Nat.mul_le_mul_left _ he
        _ = _ := by rw [mul_assoc _ (n.choose (i+1)) (i+1),Nat.choose_succ_right_eq];ac_rfl)
  simp at hh
  have ha := exp_ratio (by omega : 0 < n-k) h
  rw [show n-k+(m-n)=m-k by omega] at ha
  have hkn0 : 0 < n-k := by omega
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (n-k)^k)).mp
  exact hh.trans ((Nat.mul_le_mul_right (n.choose k) ha).trans_eq (by ac_rfl))

lemma mag_double {P j : ℕ} (hj : 0 < j) (h : 9*(j+1)^2 ≤ P) :
    2*mag P j ≤ mag P (j+1) := by
  let n := P/(j+1)
  let m := P/j
  have hn : 9*(j+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr (by nlinarith)
  have hm : n ≤ m := Nat.div_le_div_left (by omega) hj
  have ha : j*m ≤ P := Nat.mul_div_le _ _
  have hb : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
  have hd : j*(m-n) ≤ n+j := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hx := binom_compare (m := m) (n := n) (k := j-1) (by omega) hm (by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul_right (m-n) (show j-1 ≤ j by omega)
    omega)
  have he : n.choose j * j = n.choose (j-1)*(n-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq n (j-1)
  rw [mag,mag,Nat.add_sub_cancel]
  change 2*m.choose (j-1) ≤ n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 8*j ≤ n-(j-1))]

lemma mag_total {P d : ℕ} (hd : 0 < d) (h : 9*d^2 ≤ P) :
    ∑ i ∈ Ico 1 d, mag P i < mag P d := by
  induction d, hd using Nat.le_induction with
  | base => simp [mag]
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := mag_double hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    omega

lemma abs_B_min {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (hp : P = d*e)
    (h : 9*(min d e)^2 ≤ P) : |B d e| = (mag P (min d e) : ℤ) := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (heq : P = x*y)
      (hl : 9*x^2 ≤ P) : |B y x| = (mag P x : ℤ) := by
    have hj : 9*x ≤ y := (Nat.mul_le_mul_left_iff hx).mp (by nlinarith)
    rw [mag_prod hx heq,B,F,F,Nat.choose_eq_zero_of_lt (by omega : x < y-1),
      Nat.cast_zero,mul_zero,sub_zero,abs_mul]
    simp
  rcases le_total d e with hde|hed
  · rw [min_eq_left hde] at h ⊢
    rw [show B d e = -B e d by unfold B;ring,abs_neg]
    exact aux hd hde hp h
  · rw [min_eq_right hed] at h ⊢
    exact aux he hed (hp.trans (mul_comm _ _)) h

lemma min_inj {t M : ℕ} (hn : 0 < t) (ht : 3 ∣ t) (h3 : ¬3 ∣ M) :
    Set.InjOn (fun z : ℕ × ℕ => min (t*z.2) z.1) ↑M.divisorsAntidiagonal := by
  intro z hz y hy he
  have hz' := Nat.mem_divisorsAntidiagonal.mp hz
  have hy' := Nat.mem_divisorsAntidiagonal.mp hy
  have hp := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hq := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have heq := hz'.1.trans hy'.1.symm
  dsimp at he
  rcases min_choice (t*z.2) z.1 with h|h <;> rcases min_choice (t*y.2) y.1 with h'|h' <;>
    rw [h,h'] at he
  · have hh := Nat.eq_of_mul_eq_mul_left hn he
    rw [← hh] at heq
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hq heq) hh
  · exact (h3 (hy'.1 ▸ dvd_mul_of_dvd_left (he ▸ dvd_mul_of_dvd_left ht z.2) y.2)).elim
  · exact (h3 (hz'.1 ▸ dvd_mul_of_dvd_left (he.symm ▸ dvd_mul_of_dvd_left ht y.2) z.2)).elim
  · rw [← he] at heq
    exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hp heq)

lemma five_ratio_big {d : ℕ} (hd : 160 ≤ d) :
    6*(U d (5*d)+d*(5*d)) ≤ V d (5*d) := by
  have hU : U d (5*d) ≤ 26^d := by
    have h := choose_prev_upper (n := 2*(5*d)) (c := 1) (by omega : 0 < d)
      (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 1) (a := 1) (b := 9) (p := d)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hV : 28^d ≤ 6*(5*d+1)*V d (5*d) := by
    have h := weight_lower (n := 5*d) (k := 2*d) (p := d) (c := 28)
      (d := 1) (a := 2) (b := 3) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := 5*d) (c := 2) (by omega : 0 < 2*d)
      (by omega) (by omega)
    apply h.trans
    unfold V
    convert! Nat.mul_le_mul_right 3 (Nat.mul_le_mul_left (5*d+1) he) using 1
    ring
  have hd1 := exp_poly (a := 1) (b := 5) (c := 1) (k := 5)
    (by decide : 0 < 160) (by decide) hd (by decide) (by decide)
  rw [one_pow,one_mul,mul_one] at hd1
  have hd2 : d*(5*d) ≤ 26^d := by
    have hh := Nat.mul_le_mul (by omega : d ≤ 5^d) (by omega : 5*d ≤ 5^d)
    rw [← mul_pow] at hh
    exact hh.trans (Nat.pow_le_pow_left (by decide : 5*5 ≤ 26) _)
  have h3 := exp_poly (a := 26) (b := 28) (c := 72) (k := 5)
    (by decide : 0 < 160) (by decide) hd (by decide) (by decide)
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 6*(5*d+1))).mp
  apply le_trans _ (h3.le.trans hV)
  convert! Nat.mul_le_mul_left (36*(5*d+1)) (show U d (5*d)+d*(5*d) ≤ 2*26^d by omega)
    using 1 <;> ring

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma five_test : ∀ i : Fin 157, let d := i.val+3
    6*(fastC (2*(5*d)) (d-1) + d*(5*d)) ≤ fastC (5*d) (2*d-1) := by
  decide +kernel

lemma five_ratio {d l : ℕ} (hd : 3 ≤ d) (hl : 5*d ≤ l) :
    6*U d l ≤ V d l := by
  have hb : 6*(U d (5*d)+d*(5*d)) ≤ V d (5*d) := by
    by_cases h : 160 ≤ d
    · exact five_ratio_big h
    have hh := five_test ⟨d-3,by omega⟩
    simpa only [U,V,Nat.choose_eq_descFactorial_div_factorial,fastC,Nat.sub_add_cancel hd] using hh
  have h0 : 0 < U d (5*d)+d*(5*d) := by
    have : 0 < d := by omega
    positivity
  have hh := UV_mono hd (by omega : 2*d ≤ 5*d) hl
  apply (Nat.mul_le_mul_left_iff h0).mp
  apply le_trans _ hh
  calc
    _ = U d l*(6*(U d (5*d)+d*(5*d))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (by omega) hb

lemma last_term {D l : ℕ} (hd : 2 ≤ D) (hl : 5*D ≤ 2*l) :
    2*mag (D*l) (D/2) ≤ mag (D*l) D := by
  let d := D/2
  have h : D=2*d ∨ D=2*d+1 := by dsimp [d];omega
  have hd0 : 0 < d := by omega
  have hdl : 5*d ≤ l := by omega
  rw [mag_prod (by omega : 0 < D) (rfl : D*l=D*l)]
  change 2*((D*l)/d).choose (d-1) ≤ l.choose (D-1)
  by_cases h1 : d=1
  · rw [h1]
    have hle : l.choose 1 ≤ l.choose (D-1) := by
      rcases h with h|h
      · rw [h,h1]
      · rw [h,h1]
        exact Nat.choose_le_succ_of_lt_half_left (by omega)
    simp only [Nat.choose_one_right] at hle
    simp only [Nat.sub_self,Nat.choose_zero_right]
    omega
  by_cases h2 : d=2
  · have hq : D*l/d ≤ 3*l := by
      rw [Nat.div_le_iff_le_mul_add_pred hd0]
      nlinarith [Nat.mul_le_mul_right l (by omega : D ≤ 3*d)]
    have hb : 6*l ≤ l.choose 3 := by
      have hh := Nat.descFactorial_eq_factorial_mul_choose l 3
      simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one] at hh
      rw [show Nat.factorial 3=6 by decide] at hh
      have h' := Nat.mul_le_mul (by omega : 8 ≤ l-2) (Nat.mul_le_mul_right l (by omega : 9 ≤ l-1))
      nlinarith
    have hh : l.choose 3 ≤ l.choose (D-1) := by
      rcases h with h|h
      · rw [h,h2]
      · rw [h,h2];exact Nat.choose_le_succ_of_lt_half_left (by omega)
    rw [show d-1=1 by omega, Nat.choose_one_right]
    omega
  have hf := five_ratio (by omega : 3 ≤ d) hdl
  unfold U V at hf
  rcases h with h|h
  · rw [h,mul_right_comm, Nat.mul_div_cancel _ hd0]
    omega
  · have ha : D*l/d = 2*l+l/d := by
      rw [h,add_mul,one_mul,mul_right_comm 2,mul_comm (2*l) d, Nat.mul_add_div hd0]
    have hu := binom_compare (m := D*l/d) (n := 2*l) (k := d-1) (by omega) (by rw [ha];exact Nat.le_add_right _ _) (by
      rw [ha,Nat.add_sub_cancel_left,mul_assoc]
      have hh := (Nat.mul_le_mul_right (l/d) (by omega : d-1 ≤ d)).trans (Nat.mul_div_le _ _)
      omega)
    have hv := Nat.choose_succ_right_eq l (2*d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*d)] at hv
    have hz : 3*l.choose (2*d-1) ≤ 2*l.choose (2*d) := by
      apply (Nat.mul_le_mul_right_iff hd0).mp
      nlinarith [Nat.mul_le_mul_left (l.choose (2*d-1)) (by omega : 3*d ≤ l-(2*d-1))]
    rw [show D-1=2*d by omega]
    omega

lemma last_abs {D l x y : ℕ} (hd : 2 ≤ D) (hl : 5*D ≤ 2*l) (hp : x*y = D*l)
    (h : min x y = D) : |B x y| = (mag (D*l) D : ℤ) := by
  have he : |B l D| = (mag (D*l) D : ℤ) := by
    rw [mag_prod (by omega : 0 < D) rfl,B,F,F,Nat.choose_eq_zero_of_lt (by omega : D < l-1),
      Nat.cast_zero,mul_zero,sub_zero,abs_mul]
    simp
  rcases min_choice x y with hx|hy
  · have hh := hx.symm.trans h
    subst x
    have he' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp
    rw [he',show B D l = -B l D by unfold B;ring,abs_neg]
    exact he
  · have hh := hy.symm.trans h
    subst y
    rw [mul_comm x D] at hp
    rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp]
    exact he

lemma G_F {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G d e = F d e := by
  rw [G,B,if_neg he.ne',if_neg (by omega : d ≠ 1),
    show F e d = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : e < d-1)]]
  ring

lemma eight_exp {b : ℕ} (hb : 16 ≤ b) :
    4*(12*b+1)*440^b < 6^(4*b-4) := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ,show 4*(b+1)-4=4*b-4+4 by omega,pow_add]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 6^4))
    nlinarith [Nat.mul_le_mul_right (440^b) (by omega :
      4*(12*(b+1)+1)*440 ≤ 4*(12*b+1)*6^4)]

lemma eight_final {D l b : ℕ} (hd : 128 ≤ D) (hl : 3*D ≤ 2*l) (hu : 2*l ≤ 5*D)
    (hb : b=(D+7)/8) : 2*mag (D*l) b < mag (D*l) D := by
  have hb0 : 0 < b := by omega
  have h1 : 2*b ≤ D*l/b := (Nat.le_div_iff_mul_le hb0).mpr (Nat.mul_le_mul (by omega) (by omega))
  have h2 : D*l/b ≤ 160*b := by
    apply Nat.div_le_of_le_mul
    nlinarith [Nat.mul_le_mul (by omega : D ≤ 8*b) (by omega : l ≤ 20*b)]
  have h3 : mag (D*l) b ≤ 440^b := by
    have hm := choose_prev_upper (n := D*l/b) (c := 1) hb0 (by omega) (by omega)
    rw [one_mul] at hm
    exact hm.trans (weight_upper (p := b) (d := 1) (a := 1) (b := 159)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide +kernel))
  let m := D/2
  have hm : 4*b-4 ≤ m ∧ m ≤ 4*b := by dsimp [m];omega
  have he : (3*m).choose m ≤ mag (D*l) D := by
    rw [mag_prod (by omega : 0 < D) rfl]
    apply le_trans _ (Nat.choose_le_choose _ (by omega : 3*m ≤ l))
    rw [← Nat.choose_symm (by omega : D-1 ≤ 3*m)]
    have hdis : 3*m-(D-1)=m ∨ 3*m-(D-1)=m+1 := by dsimp [m];omega
    rcases hdis with h|h
    · rw [h]
    · rw [h];exact Nat.choose_le_succ_of_lt_half_left (by omega)
  have h4 := weight_lower (p := m) (n := 3*m) (k := m) (d := 1) (a := 1) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide)
  have h5 := (eight_exp (by omega : 16 ≤ b)).trans_le (Nat.pow_le_pow_right (by decide) hm.1)
  nlinarith [Nat.mul_le_mul (by omega : 3*m+1 ≤ 12*b+1) he,
    Nat.mul_le_mul_left (12*b+1) h3]

lemma sum_opposing {α : Type*} (S : Finset α) (w : α → ℤ) (he : ∑ i ∈ S,w i = 0)
    {j : α} (hj : j ∈ S) :
    |w j| ≤ ∑ i ∈ S with w i*w j < 0, |w i| := by
  have h := sum_filter_add_sum_filter_not S (fun i => w i*w j < 0) w
  rw [he] at h
  have h1 := abs_sum_le_sum_abs w (S.filter fun i => w i*w j < 0)
  rw [eq_neg_of_add_eq_zero_left h,abs_neg] at h1
  have hj' : j ∈ S.filter fun i => ¬ w i*w j < 0 :=
    mem_filter.mpr ⟨hj,not_lt.mpr (mul_self_nonneg _)⟩
  rcases lt_trichotomy (w j) 0 with hneg|hz|hpos
  · have h2 := single_le_sum (f := fun i => -w i) (fun i hi => by
      have := (mem_filter.mp hi).2
      exact neg_nonneg.mpr (le_of_not_gt (fun h' => this (mul_neg_of_pos_of_neg h' hneg)))) hj'
    rw [sum_neg_distrib] at h2
    rw [abs_of_neg hneg]
    exact h2.trans ((neg_le_abs _).trans h1)
  · rw [hz,abs_zero]
    exact sum_nonneg fun _ _ => abs_nonneg _
  · have h2 := single_le_sum (f := w) (fun i hi => by
      have := (mem_filter.mp hi).2
      exact le_of_not_gt (fun h' => this (mul_neg_of_neg_of_pos h' hpos))) hj'
    rw [abs_of_pos hpos]
    exact h2.trans ((le_abs_self _).trans h1)

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
lemma small_eight_test : ∀ i : Fin 125,
    let D := i.val+3
    let b := (D+7)/8
    2*fastC (D*(5*D/2)/b) (b-1) ≤ fastC ((3*D+1)/2) (D-1) := by
  decide +kernel

lemma eight_all {D l : ℕ} (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hu : 2*l ≤ 5*D) :
    2*mag (D*l) ((D+7)/8) ≤ mag (D*l) D := by
  by_cases h : 128 ≤ D
  · exact (eight_final h hl hu rfl).le
  have hh : 2*(D*(5*D/2)/((D+7)/8)).choose ((D+7)/8-1) ≤ ((3*D+1)/2).choose (D-1) := by
    simpa only [Nat.sub_add_cancel hd,Nat.choose_eq_descFactorial_div_factorial,fastC]
      using small_eight_test ⟨D-3,by omega⟩
  rw [mag_prod (by omega : 0 < D) rfl]
  apply le_trans _ (hh.trans (Nat.choose_le_choose _ (by omega)))
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _
    (Nat.div_le_div_right (Nat.mul_le_mul_left D (by omega : l ≤ 5*D/2))))

lemma abs_G_small {P t f g : ℕ} (ht : 2 < t) (hf : 0 < f) (hg : 0 < g)
    (he : P=t*g*f) (h : 9*(min (t*g) f)^2 ≤ P) :
    |G (t*g) f| ≤ (mag P (min (t*g) f) : ℤ) := by
  have hh := Nat.le_mul_of_pos_right t hg
  by_cases hf1 : f=1
  · rw [hf1,G_unit (by omega),abs_zero];positivity
  rw [G,if_neg hf1,if_neg (by omega : t*g ≠ 1),sub_zero,add_zero]
  exact (abs_B_min (by omega) hf he h).le

lemma abs_G_big {D l t f g : ℕ} (ht : 2 < t) (hf : 1 < f) (hg : 0 < g)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hp : t*g*f=D*l) (h : min (t*g) f=D) :
    |G (t*g) f| = (mag (D*l) D : ℤ) := by
  have hh := Nat.le_mul_of_pos_right t hg
  rw [G,if_neg hf.ne',if_neg (by omega : t*g ≠ 1),sub_zero,add_zero]
  have he : |B l D| = (mag (D*l) D : ℤ) := by
    rw [mag_prod (by omega : 0 < D) rfl,B,F,F,Nat.choose_eq_zero_of_lt (by omega : D < l-1),
      Nat.cast_zero,mul_zero,sub_zero,abs_mul]
    simp
  rcases min_choice (t*g) f with hx|hy
  · have h1 := hx.symm.trans h
    rw [h1] at hp ⊢
    rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp,
      show B D l = -B l D by unfold B;ring,abs_neg]
    exact he
  · have h1 := hy.symm.trans h
    rw [h1,mul_comm (t*g)] at hp
    rw [h1,Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp]
    exact he

lemma abs_G_small8 {P t f g : ℕ} (ht : 2 < t) (hf : 0 < f) (hg : 0 < g)
    (he : P=t*g*f) (h : 8*(min (t*g) f)^2 ≤ P) :
    |G (t*g) f| ≤ (mag P (min (t*g) f) : ℤ) := by
  have hh := Nat.le_mul_of_pos_right t hg
  by_cases hf1 : f=1
  · rw [hf1,G_unit (by omega),abs_zero];positivity
  rw [G,if_neg hf1,if_neg (by omega : t*g ≠ 1),sub_zero,add_zero]
  have hP : P=min (t*g) f * max (t*g) f := by
    rw [he];rcases le_total (t*g) f with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,mul_comm]
  rw [hP] at h ⊢
  have hle : 8*min (t*g) f ≤ max (t*g) f :=
    (Nat.mul_le_mul_left_iff (by omega : 0 < min (t*g) f)).mp (by nlinarith)
  exact (last_abs (by omega) (by omega) (he.symm.trans hP) rfl).le

lemma opposing_exists8 {M k f g D l b : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l)
    (hb : 8*b^2 ≤ D*l) (hc : ∑ i ∈ Ico 1 (b+1), mag (D*l) i < mag (D*l) D) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧ b < min (3^(k+1)*y) x := by
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal
  let w := fun z : ℕ × ℕ => G (t*z.2) z.1
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  let T := S.filter fun z => w z*w (f,g)<0
  have ht : 2 < t := by unfold t;rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hM : 0 < M := hfg ▸ Nat.mul_pos (by omega) hg
  have hr := residual (k := k) hM h3
  rw [he,sub_self] at hr
  have hw := sum_opposing S w hr.symm (j := (f,g)) (Nat.mem_divisorsAntidiagonal.mpr ⟨hfg,hM.ne'⟩)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hpos (z : ℕ × ℕ) (hz : z ∈ T) : 1 < z.1 ∧ 0 < z.2 ∧ z.1*z.2=M := by
    have hz' := (mem_filter.mp hz).1
    have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz')
    have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz')
    refine ⟨?_,h2,(Nat.mem_divisorsAntidiagonal.mp hz').1⟩
    by_contra! h
    have hneg := (mem_filter.mp hz).2
    simp [w,show z.1=1 by omega,G_unit (by nlinarith : 2 < t*z.2)] at hneg
  suffices h : ∃ z ∈ T, b < Z z by
    obtain ⟨z,hz,hh⟩ := h
    obtain ⟨h1,h2,h3'⟩ := hpos z hz
    exact ⟨z.1,z.2,h1,h2,h3',(mem_filter.mp hz).2,hh⟩
  by_contra! ht'
  have hs : T.image Z ⊆ Ico 1 (b+1) := by
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2,_⟩ := hpos z hz
    exact mem_Ico.mpr ⟨le_min (by nlinarith) (by omega),Nat.lt_succ_of_le (ht' z hz)⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f := mag (D*l)) hs (fun _ _ _ => Nat.zero_le _)
  have hi : Set.InjOn Z ↑T := (min_inj (by omega) ht3 h3).mono (filter_subset _ _)
  rw [sum_image hi] at hh
  have hle : (∑ z ∈ T, |w z|) ≤ ∑ z ∈ T, (mag (D*l) (Z z) : ℤ) := by
    apply sum_le_sum
    intro z hz
    obtain ⟨h1,h2,hz'⟩ := hpos z hz
    apply abs_G_small8 ht (by omega) h2
    · rw [← hp,← hz'];dsimp [t];ring
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht' z hz) 2)).trans hb
  have hj : |w (f,g)| = (mag (D*l) D : ℤ) :=
    abs_G_big ht hf hg hd hl (by rw [← hp,← hfg];dsimp [t];ring) hD
  rw [hj] at hw
  rw [← Nat.cast_sum] at hle
  exact (not_le_of_gt (hh.trans_lt hc)) (by exact_mod_cast hw.trans hle)

lemma opposing_exists {M k f g D l b : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l)
    (hb : 9*b^2 ≤ D*l) (hc : ∑ i ∈ Ico 1 (b+1), mag (D*l) i < mag (D*l) D) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧ b < min (3^(k+1)*y) x :=
  opposing_exists8 h3 he hf hg hfg hD hp hd hl (by omega) hc

def cutoff (D l : ℕ) :=
  if 9*D ≤ l then D-1 else if 5*D ≤ 2*l then D/2 else (D+7)/8

lemma cutoff_estimate {D l : ℕ} (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) :
    9*(cutoff D l)^2 ≤ D*l ∧
    ∑ i ∈ Ico 1 (cutoff D l+1), mag (D*l) i < mag (D*l) D := by
  rw [cutoff]
  split
  next h =>
    have h1 : 9*D^2 ≤ D*l := by nlinarith [Nat.mul_le_mul_right D h]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ D)]
    exact ⟨(Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.sub_le D 1) 2)).trans h1,
      mag_total (by omega) h1⟩
  split
  next h =>
    have h1 : 9*(D/2)^2 ≤ D*l := by
      nlinarith [Nat.pow_le_pow_left (by omega : 2*(D/2) ≤ D) 2,Nat.mul_le_mul_left D h]
    refine ⟨h1,?_⟩
    have h2 := mag_total (by omega : 0 < D/2) h1
    have h3 := last_term (by omega) h
    rw [sum_Ico_succ_top (by omega : 1 ≤ D/2)]
    omega
  next h =>
    have h1 : 9*((D+7)/8)^2 ≤ D*l := by
      nlinarith [Nat.mul_le_mul (by omega : 3*((D+7)/8) ≤ D) (by omega : 3*((D+7)/8) ≤ l)]
    refine ⟨h1,?_⟩
    have h2 := mag_total (by omega : 0 < (D+7)/8) h1
    have h3 := eight_all hd hl (by omega)
    rw [sum_Ico_succ_top (by omega : 1 ≤ (D+7)/8)]
    omega

theorem opposition {M k f g D l : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x :=
  opposing_exists h3 he hf hg hfg hD hp hd hl (cutoff_estimate hd hl).1 (cutoff_estimate hd hl).2

lemma cutoff_bound {D l : ℕ} (hD : 3 ≤ D) : D ≤ 8*cutoff D l := by
  rw [cutoff];split_ifs <;> omega

def inverseRepr (p d : ℕ) : ℤ := (↑((d : ZMod p)⁻¹).val : ℤ)

def J (p u v : ℕ) : ℤ :=
  if v=1 then 0 else
  ↑u * (F ((v+1)/p) (u+1)*inverseRepr p (v+1) -
    F (u-1) ((v-2)/p+1)*inverseRepr p (v-1))

lemma fac_pair (k : ℕ) : 2^k*k.factorial ≤ (k+1)^k := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow, pow_right_comm 2, pow_right_comm (k+1),sq k.factorial,
    Nat.factorial_eq_prod_range_add_one, ← prod_range_reflect (fun i => i+1) k]
  conv_lhs => arg 2;arg 1;rw [prod_range_reflect (fun i => i+1) k]
  rw [← prod_mul_distrib, ← card_range k, ← prod_const, ← prod_const]
  simp only [card_range]
  rw [← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  have hi' := mem_range.mp hi
  rw [show k-1-i+1=k-i by omega]
  have hh : i+(k-i)=k := by omega
  generalize k-i=z at hh ⊢
  nlinarith [sq_nonneg ((i:ℤ)+1-↑z)]

lemma fac_exp (k : ℕ) : (25*k)^k ≤ 68^k*k.factorial := by
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k
  rw [← mul_one (k:ℝ)] at h
  rw [Real.exp_nat_mul,mul_one] at h
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < ↑k.factorial)).mp h
  have ht : (25*(k:ℝ))^k ≤ 68^k*(k.factorial:ℝ) := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ 25^k)).trans
    rw [← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by linarith [Real.exp_one_lt_d9] : 25*Real.exp 1 ≤ 68) k) (by positivity)
  exact_mod_cast ht

lemma bin_lower_nat {n k a b : ℕ} (h : (k+1)*a ≤ 2*b*(n+1-k)) :
    a^k ≤ b^k*n.choose k := by
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (k+1)^k)).mp
  rw [← mul_pow]
  apply (Nat.pow_le_pow_left h k).trans
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)).trans
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  convert! Nat.mul_le_mul_right (b^k*n.choose k) (fac_pair k) using 1
  ring

lemma bin_upper_nat {n k a b : ℕ} (hk : 0 < k) (h : 68*n*b ≤ 25*k*a) :
    b^k*n.choose k ≤ a^k := by
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (25*k)^k)).mp
  apply (Nat.mul_le_mul_right _ (fac_exp k)).trans
  rw [show 68^k*k.factorial*(b^k*n.choose k) = 68^k*b^k*(k.factorial*n.choose k) by ring,
    ← Nat.descFactorial_eq_factorial_mul_choose]
  apply (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n k)).trans
  rw [← mul_pow,← mul_pow,← mul_pow,mul_right_comm 68 b]
  exact Nat.pow_le_pow_left h k

lemma bin_monotone_half {n a b : ℕ} (ha : a ≤ b) (hb : 2*b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma compare_two_terms {α : Type*} [DecidableEq α] {P Q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ a ∈ S, 0 < z a)
    (hq : 2 ≤ Q) (hs : 9*Q^2 ≤ P)
    (hj' : |w j| = (mag P Q : ℤ))
    (hsmall : ∀ a ∈ S, a ≠ i → a ≠ j → z a ≤ Q-2 ∧ |w a| ≤ (mag P (z a) : ℤ))
    (he : ∑ a ∈ S, w a = 0) :
    (mag P Q : ℤ) ≤ 2*|w i| ∧ |w i| ≤ 2*(mag P Q : ℤ) := by
  let T := (S.erase j).erase i
  have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hT (a : α) (ha : a ∈ T) := hsmall a (hsub ha) (mem_erase.mp ha).1
    (mem_erase.mp (mem_erase.mp ha).2).1
  have hS : T.image z ⊆ Ico 1 (Q-1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hh := (hT a ha).1
    exact mem_Ico.mpr ⟨hpos a (hsub ha),by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hS (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono hsub)] at h1
  have h2 := h1.trans_lt (mag_total (by omega) ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.sub_le Q 1) 2)).trans hs))
  have h3 : |∑ a ∈ T, w a| < (mag P (Q-1):ℤ) := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs w T)
    apply lt_of_le_of_lt (sum_le_sum (s:=T) (fun a ha => (hT a ha).2))
    exact_mod_cast h2
  have hh := mag_double (by omega : 0 < Q-1) (P:=P) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Q)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Q)] at hh
  rw [← sum_erase_add _ _ hj,← sum_erase_add _ _ (mem_erase.mpr ⟨hne,hi⟩)] at he
  change (∑ a ∈ T,w a) + w i + w j = 0 at he
  have h4 := abs_add_le (∑ a ∈ T,w a) (w i)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,hj'] at h4
  have h5 := abs_add_le (∑ a ∈ T,w a) (w j)
  rw [add_right_comm] at he
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,hj'] at h5
  omega

set_option maxHeartbeats 240000 in
theorem two_term_compare {k M f g u v D T Q : ℕ}
    (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 2 ≤ Q) (ht : Q < T) (_hd : 2*Q ≤ D)
    (hlt : T+1 < D) (hs : 9*Q^2 ≤ D*T)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x ≤ Q-2)
    (he : a (3^k*M) = 1) : (mag (D*T) Q : ℤ) ≤ 2*|G (3^(k+1)*g) f| ∧
      |G (3^(k+1)*g) f| ≤ 2*(mag (D*T) Q : ℤ) := by
  let t := 3^(k+1)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have ht2 : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hP : t*M=D*T := by
    rw [← hf,mul_comm f,← mul_assoc]
    change 3^(k+1)*g*f=D*T
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] ; ring
  have h1 : (f,g) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨hf,hm.ne'⟩
  have h2 : (u,v) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨hu,hm.ne'⟩
  have hn : (f,g) ≠ (u,v) := by
    intro hh
    have h := Prod.mk.inj hh
    rw [← h.1,← h.2] at huq
    omega
  have hz := residual (k:=k) hm h3
  rw [he,sub_self] at hz

  refine compare_two_terms (Q:=Q) (P:=D*T) (i:=(f,g)) (j:=(u,v)) M.divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) h1 h2 hn (min_inj (by omega) ht3 h3) ?_ hq hs ?_ ?_ hz.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change |G (3^(k+1)*v) u| = _
    have hv := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h2)
    have hv' := Nat.le_mul_of_pos_right (3^(k+1)) hv
    rw [G,if_neg (by omega : u ≠ 1),if_neg (by dsimp [t] at ht2;omega : 3^(k+1)*v ≠ 1),
      sub_zero,add_zero,← huq]
    exact abs_B_min (by positivity) (by omega) (by rw [← hP,← hu];dsimp [t];ring) (by rwa [huq])
  · intro z hz hf' hu'
    have hx := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hy := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have heq := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have heq' : ∀ a b, a*b=M → z.1=a → z=(a,b) := by
      intro a b hab ha
      exact Prod.ext ha (Nat.eq_of_mul_eq_mul_left hx (by rw [heq,ha,hab]))
    have hh := hsmall z.1 z.2 heq (fun h => hf' (heq' f g hf h)) (fun h => hu' (heq' u v hu h))
    exact ⟨hh,abs_G_small ht2 hx hy (by rw [← hP,← heq];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (hh.trans (Nat.sub_le Q 2)) 2)).trans hs)⟩

lemma poly_ratio {x : ℕ} (hx : 256 ≤ x) :
    8*(x+1)^2*18496^x < 19500^x := by
  have h1 := exp_poly (a:=18496) (b:=19010) (c:=4) (k:=1) (by decide : 0 < 256)
    (by decide) hx (by decide +kernel) (by decide)
  have h2 := exp_poly (a:=19010) (b:=19500) (c:=2) (k:=1) (by decide : 0 < 256)
    (by decide) hx (by decide +kernel) (by decide)
  simp only [one_mul] at h1 h2
  convert! lt_trans (Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2*(x+1))) h2 using 1
  ring

lemma rational_lower {D T Q l : ℕ} (hq : 256 ≤ Q) (hd : 256*Q ≤ D)
    (ht : D ≤ T+2*Q) (hl : D*T=Q*l) :
    (Q+1)*(195*D^2) ≤ 2*(100*Q^2)*(l+1-Q) := by
  have hh := Nat.mul_le_mul_left D ht
  have hn := Nat.mul_le_mul_left D hd
  have h1 : 256*Q^2 ≤ Q*D := by nlinarith
  have h2 : Q ≤ l+1 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left Q h]
  have h3 := congrArg (Q * ·) hl
  have h4 := congrArg (Q^2 * ·) (Nat.sub_add_cancel h2)
  nlinarith only [h3,h4,Nat.mul_le_mul_left Q hh,Nat.mul_le_mul_left Q hn,
    Nat.mul_le_mul_left Q h1,Nat.mul_le_mul_left (D^2) hq,
    Nat.zero_le (Q^2),Nat.zero_le (Q^3)]

lemma universal_lower {D T Q l h : ℕ} (hq : 256 ≤ Q) (hd : 256*Q ≤ D)
    (hd' : D ≤ 2*Q^2) (ht : T < D) (hl : D*T=Q*l)
    (hh : h+T=D+1) (he : l.choose (Q-1) ≤ 2*D.choose h) : 2*Q < h := by
  by_contra! hn
  have hd0 : 0 < D := by omega
  have hqt : Q ≤ T := by omega
  have hql : Q ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < Q)).mp
    rw [← hl]
    exact Nat.mul_le_mul (by omega) hqt
  have hlu : l ≤ 4*Q^2*Q := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < Q)).mp
    rw [← hl]
    exact (Nat.mul_le_mul hd' (ht.le.trans hd')).trans_eq (by ring)
  have hu := bin_upper_nat (n:=D) (a:=136*D) (b:=100*Q) (by omega : 0 < 2*Q)
    (by exact le_of_eq (by ring))
  have hb := bin_lower_nat (rational_lower hq hd (by omega : D ≤ T+2*Q) hl)
  have hs := choose_prev_lower (by omega : 0 < Q) hql (by omega : l-Q+1 ≤ 4*Q^2*Q)
  have hm := he.trans (Nat.mul_le_mul_left 2 (bin_monotone_half hn (by omega)))
  have hu' := Nat.mul_le_mul_left ((100*Q)^(2*Q)) hm
  rw [mul_left_comm] at hu'
  replace hu' := hu'.trans (Nat.mul_le_mul_left _ hu)
  have hx := Nat.mul_lt_mul_of_pos_right (poly_ratio hq) (by positivity : 0 < (D^2)^Q)
  rw [mul_assoc,← mul_pow,← mul_pow,show 18496*D^2=(136*D)^2 by ring,
    ← pow_mul,show 19500*D^2=100*(195*D^2) by ring,mul_pow 100] at hx
  apply hx.not_ge
  apply (Nat.mul_le_mul_left _ hb).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)).trans
  rw [show ∀ a b c d : ℕ, a*(b*(c*d))=c*(a*b*d) by intros;ring,← mul_pow,
    show 100*(100*Q^2)=(100*Q)^2 by ring,← pow_mul]
  apply (Nat.mul_le_mul_left _ hu').trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

lemma universal_upper {D T Q l h : ℕ} (hq : 256 ≤ Q) (ho : Odd Q) (hd : 256*Q ≤ D)
    (ht : T < D) (ht' : 2*D < 3*T) (hl : D*T=Q*l)
    (hh : h+T=D+1) (he : D.choose h ≤ 2*l.choose (Q-1)) : 2*h < 5*Q := by
  by_contra! hn
  have hd0 : 0 < D := by omega
  obtain ⟨m,hm⟩ := ho
  have hm0 : 0 < m := by omega
  have h5 : 5*m ≤ h := by omega
  have hu := bin_upper_nat (n:=l) (a:=4*D^2) (b:=Q^2) (by omega : 0 < 2*m)
    (by
      have h1 : Q*l ≤ D^2 := by nlinarith
      nlinarith [Nat.mul_le_mul_left Q h1,Nat.mul_le_mul_left (D^2) (by omega : 68*Q ≤ 100*(2*m))])
  have hb := bin_lower_nat (n:=D) (a:=3*D) (b:=4*Q) (k:=5*m) (by
    have hv : 2*m*D+D=Q*D := by nlinarith
    nlinarith [congrArg (Q * ·) (Nat.sub_add_cancel (show 5*m ≤ D+1 by omega))])
  rw [show Q-1=2*m by omega] at he
  have hc := (bin_monotone_half h5 (by omega : 2*h ≤ D)).trans he
  have hh' := Nat.mul_le_mul_left ((Q^2)^(2*m)) (hb.trans (Nat.mul_le_mul_left _ hc))
  rw [mul_left_comm _ ((4*Q)^(5*m)),mul_left_comm _ 2] at hh'
  have hv : (4*Q)^5*(2*(4*D^2)^2) < (Q^2)^2*(3*D)^5 := by
    have hq0 : 0 < Q := by omega
    have h0 : 0 < Q^4*D^4*D := by positivity
    nlinarith only [Nat.mul_le_mul_left (Q^4*D^4) hd, h0]
  have hw := (Nat.pow_lt_pow_iff_left hm0.ne').mpr hv
  rw [mul_pow,mul_pow 2,mul_pow _ ((3*D)^5),← pow_mul (4*Q),← pow_mul (4*D^2),← pow_mul (Q^2),← pow_mul (3*D)] at hw
  exact hw.not_ge (hh'.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm0.ne')) hu)))

set_option maxHeartbeats 500000 in
theorem separated_window {k M f g u v D T Q : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 256 ≤ Q) (ht : 9*Q ≤ T) (hD : 256*Q ≤ D) (hd : T < D)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x < Q)
    (he : a (3^k*M) = 1) :
    2*D < 3*T ∧ 2*(D+1-T) < 5*Q ∧ (D ≤ 2*Q^2 → 2*Q < D+1-T) := by
  have htodd := (show Odd 3 by decide).pow (n:=k+1)
  have hodd {x y : ℕ} (hxy : x*y=M) : Odd x ∧ Odd (3^(k+1)*y) := by
    obtain ⟨a,b⟩ := Nat.odd_mul.mp (hxy.symm ▸ ho)
    exact ⟨a,htodd.mul b⟩
  have hmq {x y : ℕ} (hxy : x*y=M) : Odd (min (3^(k+1)*y) x) := by
    rcases min_choice (3^(k+1)*y) x with h|h
    · rw [h];exact (hodd hxy).2
    rw [h];exact (hodd hxy).1
  have hoq : Odd Q := huq ▸ hmq hu
  have hg := hodd hf
  have hlt : T+1 < D := by
    obtain ⟨a,ha⟩ := hg.1
    obtain ⟨b,hb⟩ := hg.2
    omega
  have hP : 3^(k+1)*M=T*D := by
    rw [← hf,mul_comm f,← mul_assoc]
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h,h'] ; ring
  have htD : 2*D < 3*T := by
    by_contra! hn
    have hh : min (3^(k+1)*g) f=T := by omega
    have hg0 := (Nat.odd_mul.mp (hf.symm ▸ ho)).2.pos
    obtain ⟨x,y,hx,hy,hxy,hneg,hb⟩ := opposition h3 he (by omega : 1 < f) hg0 hf hh hP
      (by omega) hn
    have hb' := cutoff_bound (D:=T) (l:=D) (by omega)
    have hxf : x ≠ f := by
      rintro rfl
      have h := Nat.mul_left_cancel (by omega : 0 < x) (hxy.trans hf.symm)
      subst y
      exact (mul_self_nonneg _).not_gt hneg
    by_cases hxu : x=u
    · subst x
      have h := Nat.mul_left_cancel (by omega : 0 < u) (hxy.trans hu.symm)
      subst y
      omega
    have := hsmall x y hxy hxf hxu
    omega
  have hsmall' (x y : ℕ) (hxy : x*y=M) (hxf : x ≠ f) (hxu : x ≠ u) :
      min (3^(k+1)*y) x ≤ Q-2 := by
    obtain ⟨a,ha⟩ := hmq hxy
    obtain ⟨b,hb⟩ := hoq
    have := hsmall x y hxy hxf hxu
    omega
  have hs : 9*Q^2 ≤ D*T := by
    nlinarith [Nat.mul_le_mul (by omega : 9*Q ≤ D) (by omega : Q ≤ T)]
  have hbig : |G D T| = (D.choose (D+1-T) : ℤ) := by
    rw [G_F (by omega) hlt,F,abs_mul]
    simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
    rw [Nat.choose_symm_of_eq_add (show D=T-1+(D+1-T) by omega)]
  have hgi : |G (3^(k+1)*g) f| = (D.choose (D+1-T) : ℤ) := by
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h'];exact hbig
    rw [h,h',G_swap,abs_neg];exact hbig
  have hh := two_term_compare ho.pos h3 hf hu hc huq (by omega) (by omega) (by omega)
    hlt hs hsmall' he
  have hl : D*T=Q*max (3^(k+1)*v) u := by
    rw [mul_comm D,← hP,← hu,← huq,min_mul_max]
    ring
  rw [hgi,mag_prod (by omega : 0 < Q) hl] at hh
  exact ⟨htD,universal_upper (h:=D+1-T) hq hoq (by omega) hd htD hl (by omega)
    (by exact_mod_cast hh.2),fun h => universal_lower (h:=D+1-T) hq (by omega) h hd hl
    (by omega) (by exact_mod_cast hh.1)⟩

lemma mag_unequal {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (heq : P=d*e) (hne : d ≠ e) :
    let x := min d e
    x ∣ P ∧ x < P/x ∧ 0 < mag P x ∧ (mag P x:ℤ) ≤ |B d e| ∧ |B d e| ≤ 2*mag P x := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : P=x*y) :
      x ∣ P ∧ x < P/x ∧ 0 < mag P x ∧ (mag P x:ℤ) ≤ |B y x| ∧ |B y x| ≤ 2*mag P x := by
    have h1 : 0 < y.choose (x-1) := Nat.choose_pos (by omega)
    rw [mag_prod hx h]
    refine ⟨⟨y,h⟩,by rwa [h,Nat.mul_div_cancel_left _ hx],h1,?_⟩
    rcases eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|h2
    · rw [B,F,F,Nat.add_sub_cancel,Nat.choose_self,Nat.cast_one,mul_one,
        show (-1:ℤ)^x = (-1:ℤ)^(x-1)*(-1) by rw [← pow_succ,Nat.sub_add_cancel hx],
        ← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by omega)]
      omega
    rw [B,F,F,Nat.choose_eq_zero_of_lt (by omega : x < y-1),Nat.cast_zero,mul_zero,sub_zero,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast]
    omega
  dsimp only
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,show B d e = -B e d by unfold B;ring,abs_neg]
    exact aux hd h heq
  rw [min_eq_right h.le]
  exact aux he h (heq.trans (mul_comm _ _))

noncomputable def binEntropy (a b : ℝ) :=
  b*Real.log b - a*Real.log a - (b-a)*Real.log (b-a)

lemma logWeightDeriv {f : ℝ → ℝ} {d z : ℝ} (hd : HasDerivAt f d z) (h : 0 < f z) :
    HasDerivAt (fun y => f y * Real.log (f y)) (d*(Real.log (f z)+1)) z := by
  convert! hd.mul (hd.log h.ne') using 1
  field_simp

lemma binEntropy_deriv {a b : ℝ → ℝ} {u v z : ℝ} (ha : HasDerivAt a u z) (hb : HasDerivAt b v z)
    (h1 : 0 < a z) (h2 : a z < b z) :
    HasDerivAt (fun y => binEntropy (a y) (b y))
      (v*(Real.log (b z) - Real.log (b z-a z)) + u*(Real.log (b z-a z)-Real.log (a z))) z := by
  convert! ((logWeightDeriv hb (h1.trans h2)).sub (logWeightDeriv ha h1)).sub
    (logWeightDeriv (hb.sub ha) (sub_pos.mpr h2)) using 1
  simp only [Pi.sub_apply];ring

noncomputable def bell (P z : ℝ) := binEntropy z (P/z)

noncomputable def bellSlope (u : ℝ) := u*(Real.log (u-1)-Real.log u)+Real.log (u-1)

lemma bell_slope_deriv {u : ℝ} (hu : 1<u) :
    ∃ d, HasDerivAt bellSlope d u ∧ 1/u ≤ d := by
  have hu' : 0 < u := by linarith
  have hv : 0 < u-1 := by linarith
  have hid := hasDerivAt_id' u
  have h1 := (hid.sub_const 1).log hv.ne'
  have h2 := hid.log hu'.ne'
  refine ⟨_,(hid.mul (h1.sub h2)).add h1,?_⟩
  simp only [Pi.sub_apply]
  have h := Real.log_le_sub_one_of_pos (div_pos hu' hv)
  rw [Real.log_div hu'.ne' hv.ne'] at h
  have h3 : 1/u ≤ 1/(u-1) := one_div_le_one_div_of_le hv (by linarith)
  have h4 : u*(1/(u-1)-1/u)=u/(u-1)-1 := by field_simp
  linarith

lemma bell_deriv {P z : ℝ} (hz : 0 < z) (hp : z^2 < P) :
    HasDerivAt (bell P) (bellSlope (P/z^2)) z := by
  have hP : 0 < P := by nlinarith
  have hu : 0 < P/z^2-1 := sub_pos.mpr ((one_lt_div (by positivity : 0<z^2)).mpr hp)
  have h1 := (hasDerivAt_const z P).div (hasDerivAt_id' z) hz.ne'
  have hh := binEntropy_deriv (hasDerivAt_id' z) h1 hz ((lt_div_iff₀ hz).mpr (by nlinarith))
  have hr : P/z = P/z^2*z := by field_simp
  have hs : P/z-z = (P/z^2-1)*z := by field_simp
  convert! hh using 1
  unfold bellSlope
  simp only [Pi.div_apply]
  rw [hs,hr,Real.log_mul (by positivity) hz.ne',Real.log_mul hu.ne' hz.ne']
  ring

lemma bell_gap {u v : ℝ} (hu : 1<u) (huv : u ≤ v) (hv : v ≤ 36) :
    v-u ≤ 36*(bellSlope v - bellSlope u) := by
  by_cases he : u=v
  · subst v; simp
  have h (z : ℝ) (hz : z ∈ Set.Icc u v) := bell_slope_deriv (hu.trans_le hz.1)
  have hc : ContinuousOn bellSlope (Set.Icc u v) := fun z hz => by
    obtain ⟨_,hd,_⟩ := h z hz
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨z,hz,hd⟩ := exists_deriv_eq_slope _ (lt_of_le_of_ne huv he) hc (by
    intro z hz
    obtain ⟨_,hh,_⟩ := h z (Set.Ioo_subset_Icc_self hz)
    exact hh.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hh,hd'⟩ := h z (Set.Ioo_subset_Icc_self hz)
  rw [hh.deriv] at hd
  have hz' := hu.trans hz.1
  have hd'' := (one_div_le_one_div_of_le (by linarith : 0<z) (hz.2.le.trans hv)).trans hd'
  rw [hd,le_div_iff₀ (sub_pos.mpr (lt_of_le_of_ne huv he) : 0<v-u)] at hd''
  linarith

section
open Filter MeasureTheory Topology Set ArithmeticFunction

noncomputable def taK (T u : ℝ) : ℝ :=
  ∫ s in Ioc (0:ℝ) T, (T-s)*Real.cos (s*u)

lemma taK_eq {T : ℝ} (h : 0≤T) (u : ℝ) :
    taK T u*u^2 = 1-Real.cos (T*u) := by
  rw [taK,← intervalIntegral.integral_of_le h,← intervalIntegral.integral_mul_const]
  let F := fun s => (T-s)*Real.sin (s*u)*u-Real.cos (s*u)
  have hd : ∀ s ∈ uIcc 0 T, HasDerivAt F ((T-s)*Real.cos (s*u)*u^2) s := by
    intro s _
    have h1 := (hasDerivAt_id' s).mul_const u
    have h2 := (hasDerivAt_const s T).sub (hasDerivAt_id' s)
    convert! ((h2.mul h1.sin).mul_const u).sub h1.cos using 1
    simp only [Pi.sub_apply];ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable;fun_prop)]
  simp [F];ring

lemma taK_zero {T : ℝ} (h : 0≤T) : taK T 0=T^2/2 := by
  rw [taK,← intervalIntegral.integral_of_le h]
  simp only [mul_zero,Real.cos_zero,mul_one]
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun s : ℝ => s) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id]
  simp;ring

lemma taK_nonneg {T : ℝ} (h : 0≤T) (u : ℝ) : 0 ≤ taK T u := by
  by_cases hu : u=0
  · rw [hu,taK_zero h];positivity
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero hu)
  rw [taK_eq h]; exact sub_nonneg.mpr (Real.cos_le_one _)

lemma taK_le {T : ℝ} (h : 0≤T) (u : ℝ) : taK T u ≤ T^2 := by
  by_cases hu : u=0
  · rw [hu,taK_zero h];nlinarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hu)).mp
  rw [taK_eq h]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=T*u),sq_nonneg (T*u)]

lemma taK_ge {T u : ℝ} (ht : 0<T) (h : |u|≤1/T) : T^2/4 ≤ taK T u := by
  by_cases hu : u=0
  · rw [hu,taK_zero ht.le];nlinarith
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hu)).mp
  rw [taK_eq ht.le]
  have h1 : |T*u|≤1 := by
    rw [abs_mul,abs_of_pos ht,mul_comm]
    exact (le_div_iff₀ ht).mp h
  have h2 : |T*u|^4 ≤ |T*u|^2 := pow_le_pow_of_le_one (abs_nonneg _) h1 (by decide)
  rw [sq_abs] at h2
  linarith only [h2,(abs_le.mp (Real.cos_bound h1)).2,sq_nonneg (T*u)]

lemma taK_one (u : ℝ) : taK 1 u ≤ 4*(1+u^2)⁻¹ := by
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity),mul_add,mul_one,taK_eq (by norm_num)]
  simp only [one_mul]
  linarith [Real.neg_one_le_cos u,taK_le (by norm_num : (0:ℝ) ≤ 1) u]

lemma taK_tail {T d u : ℝ} (ht : 0≤T) (hd : 0<d) (hu : d≤|u|) :
    taK T u ≤ (1+Real.pi/d)^2*(taK 1 u+taK 1 (u+Real.pi)) := by
  have h1 : |u+Real.pi| ≤ (1+Real.pi/d)*|u| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos Real.pi_pos,add_mul,one_mul]
    exact add_le_add_right (by rw [div_mul_eq_mul_div,le_div_iff₀ hd];gcongr) _
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs,mul_pow,sq_abs] at h2
  have h3 : u^2 ≤ (1+Real.pi/d)^2*u^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp [div_nonneg Real.pi_pos.le hd.le]))
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero (abs_pos.mp (hd.trans_le hu)))).mp
  rw [taK_eq ht]
  have h4 := mul_le_mul_of_nonneg_left h2 (taK_nonneg (by norm_num : (0:ℝ)≤1) (u+Real.pi))
  have h5 := mul_le_mul_of_nonneg_left h3 (taK_nonneg (by norm_num : (0:ℝ)≤1) u)
  rw [taK_eq (by norm_num),one_mul,Real.cos_add_pi] at h4
  rw [taK_eq (by norm_num),one_mul] at h5
  linarith only [h4,h5,Real.neg_one_le_cos (T*u)]

noncomputable def taWave (T X s : ℝ) : ℂ :=
  Complex.exp (↑(s*X)*Complex.I) * ↑(T-s)

lemma taWave_cont (T X : ℝ) : Continuous (taWave T X) := by unfold taWave;fun_prop

lemma taWave_norm (T X s : ℝ) : ‖taWave T X s‖ = |T-s| := by
  rw [taWave,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs]

lemma taWave_re (T X s : ℝ) : (taWave T X s).re = (T-s)*Real.cos (s*X) := by
  rw [taWave,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im, mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re,mul_comm]

lemma taWave_RL (T : ℝ) (f : ℝ → ℂ) :
    Tendsto (fun X => ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * f s) atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Set.Ioc (0:ℝ) T).indicator (fun s => ↑(T-s)*f s)
  have h1 : Tendsto (fun X : ℝ => -(X/(2*Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity : (0:ℝ)<2*Real.pi))).mono_right
      atBot_le_cocompact
  refine ((Real.tendsto_integral_exp_smul_cocompact g).comp h1).congr' ?_
  filter_upwards with X
  simp only [Function.comp_apply]
  rw [←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with s
  simp only [g,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul,taWave]
  rw [show 2*Real.pi*-(s*-(X/(2*Real.pi))) = s*X by field_simp]
  by_cases hs : s ∈ Set.Ioc 0 T <;> simp [hs,mul_assoc]

lemma taK_cont (T : ℝ) : Continuous (taK T) := by
  change Continuous (fun u : ℝ => ∫ s in Set.Ioc (0:ℝ) T, (T-s)*Real.cos (s*u))
  simp only [←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f:=fun u s : ℝ => (T-s)*Real.cos (s*u)) (by unfold Function.uncurry;fun_prop) isCompact_Icc

noncomputable def taArg (σ s : ℝ) : ℂ := 1 + (σ:ℂ) + (s:ℂ)*Complex.I

noncomputable def taAux (σ s : ℝ) : ℂ :=
  vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (taArg (max σ 0) s)

lemma ta_cont_aux : Continuous (Function.uncurry taAux) := by
  apply (vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp_continuous
    (f:=fun x : ℝ × ℝ => taArg (max x.1 0) x.2) (by unfold taArg;fun_prop)
  intro x
  simp [taArg]

noncomputable def taErr (T X σ : ℝ) : ℂ :=
  ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * taAux σ s

lemma taErr_cont (T X : ℝ) : Continuous (taErr T X) := by
  change Continuous (fun σ => ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * taAux σ s)
  simp only [←integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous
    (f:=fun σ s : ℝ => taWave T X s * taAux σ s)
    (((taWave_cont T X).comp continuous_snd).mul ta_cont_aux) isCompact_Icc

lemma taErr_small (T : ℝ) : ∀ᶠ X : ℝ in atTop, ∀ᶠ σ in 𝓝[>] (0:ℝ), ‖taErr T X σ‖<1 := by
  have hh : Tendsto (fun X => taErr T X 0) atTop (𝓝 0) := taWave_RL T (taAux 0)
  filter_upwards [hh.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖<1 by simp))] with X hX
  exact ((taErr_cont T X).norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hX)

noncomputable def taPole (T X σ : ℝ) : ℂ :=
  ∫ s in Set.Ioc (0:ℝ) T, taWave T X s * (1/((σ:ℂ)+s*Complex.I))

noncomputable def taTwo (T X σ s x : ℝ) : ℂ :=
  taWave T X s * Complex.exp (-((σ:ℂ)+s*Complex.I)*x)

lemma taTwo_norm (T X σ s x : ℝ) :
    ‖taTwo T X σ s x‖ = |T-s| * Real.exp (-σ*x) := by
  rw [taTwo,norm_mul,taWave_norm,Complex.norm_exp]
  simp

lemma taTwo_re (T X σ s x : ℝ) :
    (taTwo T X σ s x).re = Real.exp (-σ*x) * ((T-s)*Real.cos (s*(X-x))) := by
  have he : taTwo T X σ s x = ↑(Real.exp (-σ*x))*taWave T (X-x) s := by
    rw [taTwo,taWave,taWave,Complex.ofReal_exp]
    rw [mul_right_comm,←Complex.exp_add,← mul_assoc,←Complex.exp_add]
    push_cast
    ring_nf
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,taWave_re]

lemma taTwo_int (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    Integrable (Function.uncurry (taTwo T X σ))
      ((volume.restrict (Set.Ioc (0:ℝ) T)).prod (volume.restrict (Set.Ioi (0:ℝ)))) := by
  have hi : IntegrableOn (fun s => |T-s|) (Set.Ioc (0:ℝ) T) :=
    (show Continuous (fun s => |T-s|) by fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  apply (hi.mul_prod (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0)).mono'
    (show Continuous (Function.uncurry (taTwo T X σ)) by unfold Function.uncurry taTwo taWave;fun_prop).aestronglyMeasurable
  filter_upwards with z
  exact (taTwo_norm T X σ z.1 z.2).le

lemma taTwo_inner (T X s : ℝ) {σ : ℝ} (hs : 0<σ) :
    (∫ x in Set.Ioi (0:ℝ), taTwo T X σ s x) =
      taWave T X s * (1/((σ:ℂ)+s*Complex.I)) := by
  have hh : (-((σ:ℂ)+s*Complex.I)).re < 0 := by simpa
  unfold taTwo
  rw [integral_const_mul,integral_exp_mul_complex_Ioi hh]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div_neg_eq]

lemma taPole_eq (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    (taPole T X σ).re = ∫ x in Set.Ioi (0:ℝ), Real.exp (-σ*x)*taK T (X-x) := by
  have hi := taTwo_int T X hs
  have h : taPole T X σ = ∫ s in Set.Ioc (0:ℝ) T, ∫ x in Set.Ioi (0:ℝ), taTwo T X σ s x := by
    simp only [taTwo_inner T X _ hs,taPole]
  rw [h,integral_integral_swap (f:=taTwo T X σ) hi]
  change Complex.reCLM _ = _
  have hswap := hi.integral_prod_right
  simp only [Function.uncurry_apply_pair] at hswap
  rw [←Complex.reCLM.integral_comp_comm hswap]
  apply integral_congr_ae
  filter_upwards with x
  have hj : IntegrableOn (fun s => taTwo T X σ s x) (Set.Ioc (0:ℝ) T) :=
    (show Continuous (fun s => taTwo T X σ s x) by unfold taTwo taWave;fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  change Complex.reCLM (∫ s in Set.Ioc (0:ℝ) T, taTwo T X σ s x) = _
  rw [←Complex.reCLM.integral_comp_comm hj,taK,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with s using taTwo_re T X σ s x

lemma taPole_int {T σ : ℝ} (ht : 0≤T) (hs : 0<σ) (X : ℝ) :
    IntegrableOn (fun x => Real.exp (-σ*x)*taK T (X-x)) (Set.Ioi (0:ℝ)) := by
  have hc := (taK_cont T).comp (continuous_const.sub continuous_id' : Continuous (fun x : ℝ => X-x))
  apply ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const (T^2)).mono'
    ((show Continuous (fun x : ℝ => Real.exp (-σ*x)) by fun_prop).mul hc).aestronglyMeasurable
  filter_upwards with x
  change ‖Real.exp (-σ*x)*taK T (X-x)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (taK_nonneg ht _))]
  exact mul_le_mul_of_nonneg_left (taK_le ht _) (Real.exp_pos _).le

noncomputable def taBound := ∫ u : ℝ, 4*(1+u^2)⁻¹

lemma taPole_upper (X : ℝ) {σ : ℝ} (hs : 0<σ) : (taPole 1 X σ).re ≤ taBound := by
  let f := fun u : ℝ => 4*(1+u^2)⁻¹
  have hi : Integrable f := integrable_inv_one_add_sq.const_mul 4
  have hj := hi.comp_sub_left X
  rw [taPole_eq _ _ hs]
  calc
    _ ≤ ∫ x in Set.Ioi (0:ℝ), f (X-x) := by
      apply setIntegral_mono_on (taPole_int (by norm_num) hs _) hj.integrableOn measurableSet_Ioi
      intro x hx
      have hx0 : 0<x := hx
      exact (mul_le_of_le_one_left (taK_nonneg (by norm_num) _)
        (Real.exp_le_one_iff.mpr (by nlinarith))).trans (taK_one _)
    _ ≤ ∫ x : ℝ, f (X-x) := setIntegral_le_integral hj (by filter_upwards with x;change 0≤f (X-x);unfold f;positivity)
    _ = _ := integral_sub_left_eq_self f volume X

lemma taPole_lower {T X σ : ℝ} (ht : 0<T) (hx : 0≤X) (hs : 0<σ)
    (h : σ*(X+1/T)≤1/2) : T/8 ≤ (taPole T X σ).re := by
  have hi := taPole_int ht.le hs X
  have hsub : Set.Ioc X (X+1/T) ⊆ Set.Ioi 0 := fun _ hm => hx.trans_lt hm.1
  rw [taPole_eq _ _ hs]
  calc
    _ = ∫ _x in Set.Ioc X (X+1/T), T^2/8 := by
      rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left (by positivity),smul_eq_mul]
      field_simp
    _ ≤ ∫ x in Set.Ioc X (X+1/T), Real.exp (-σ*x)*taK T (X-x) := by
      apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) (hi.mono_set hsub) measurableSet_Ioc
      rintro x ⟨ha,hb⟩
      have h1 := taK_ge ht (show |X-x|≤1/T by rw [abs_le];constructor <;> linarith)
      have h2 : 1/2 ≤ Real.exp (-σ*x) := by nlinarith [Real.add_one_le_exp (-σ*x)]
      rw [show T^2/8 = 1/2*(T^2/4) by ring]
      exact mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le
    _ ≤ _ := setIntegral_mono_set hi (by
      filter_upwards with x using mul_nonneg (Real.exp_pos _).le (taK_nonneg ht.le _))
        (Filter.Eventually.of_forall hsub)

noncomputable def taL (n : ℕ) : ℂ := ↑(vonMangoldt.residueClass (1 : ZMod 1) n)

noncomputable def taCoef (σ : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else vonMangoldt.residueClass (1 : ZMod 1) n/(n:ℝ)^(1+σ)

lemma taCoef_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ taCoef σ n := by
  unfold taCoef
  split
  · exact le_rfl
  exact div_nonneg (vonMangoldt.residueClass_nonneg _ _) (by positivity)

lemma ta_sum {σ : ℝ} (hs : 0<σ) (s : ℝ) :
    Summable (LSeries.term taL (taArg σ s)) := by
  apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
  apply lt_of_le_of_lt (vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1:ZMod 1))
  norm_cast
  simpa [taArg] using hs

lemma ta_sum_coef {σ : ℝ} (hs : 0<σ) : Summable (taCoef σ) := by
  refine (ta_sum hs 0).norm.congr ?_
  intro n
  rw [LSeries.norm_term_eq,taCoef,taL,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt.residueClass_nonneg _ _)]
  simp [taArg]

lemma ta_term (σ s : ℝ) (n : ℕ) : LSeries.term taL (taArg σ s) n =
    (taCoef σ n:ℂ) * Complex.exp (-(↑(s*Real.log n)*Complex.I)) := by
  by_cases hn : n=0
  · simp [hn,taCoef]
  have hn0 : (n:ℂ)≠0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn,taL,taCoef,if_neg hn,Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,
    Complex.cpow_def_of_ne_zero hn0,Complex.cpow_def_of_ne_zero hn0,
    div_eq_mul_inv,div_eq_mul_inv,←Complex.exp_neg,←Complex.exp_neg,mul_assoc,←Complex.exp_add,
    Complex.ofReal_mul,Complex.ofReal_log (Nat.cast_nonneg n),Complex.ofReal_natCast]
  unfold taArg
  push_cast
  ring_nf

lemma ta_term_wave (T X σ s : ℝ) (n : ℕ) :
    taWave T X s * LSeries.term taL (taArg σ s) n =
      ↑(taCoef σ n)*taWave T (X-Real.log n) s := by
  rw [ta_term,taWave,taWave,show s*(X-Real.log n)=s*X-s*Real.log n by ring,
    Complex.ofReal_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg,sub_eq_add_neg,Complex.exp_add]
  ring

lemma ta_series_aux {σ : ℝ} (hs : 0<σ) (s : ℝ) :
    LSeries taL (taArg σ s) = taAux σ s + 1/((σ:ℂ)+s*Complex.I) := by
  rw [taAux,max_eq_left hs.le,
    vonMangoldt.eqOn_LFunctionResidueClassAux (isUnit_one (M:=ZMod 1))
      (show taArg σ s ∈ {z : ℂ | 1 < z.re} by simp [taArg,hs])]
  simp only [Nat.totient_one,Nat.cast_one,inv_one,show taArg σ s-1=(σ:ℂ)+s*Complex.I by unfold taArg;ring]
  rw [sub_add_cancel]
  rfl

lemma ta_wave_integral (T X : ℝ) : (∫ s in Set.Ioc (0:ℝ) T, taWave T X s).re = taK T X := by
  have hi : IntegrableOn (taWave T X) (Set.Ioc 0 T) :=
    (taWave_cont T X).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  change Complex.reCLM _ = _
  rw [←Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with s using taWave_re T X s

lemma taAux_cont_s (σ : ℝ) : Continuous (taAux σ) := by
  have h := ta_cont_aux.comp (continuous_const.prodMk continuous_id' : Continuous (fun s : ℝ => (σ,s)))
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h
  exact h

lemma taPole_cont (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    Continuous (fun s : ℝ => taWave T X s * (1/((σ:ℂ)+s*Complex.I))) := by
  apply (taWave_cont T X).mul
  apply continuous_const.div (by fun_prop)
  intro s he
  have h := congrArg Complex.re he
  simp [hs.ne'] at h

lemma ta_wave_sum (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    HasSum (fun n : ℕ => (taCoef σ n:ℂ) *
       (∫ s in Set.Ioc (0:ℝ) T, taWave T (X-Real.log n) s))
      (taErr T X σ + taPole T X σ) := by
  let f := fun (n : ℕ) (s : ℝ) => (taCoef σ n:ℂ) * taWave T (X-Real.log n) s
  have hi : ∀ n, IntegrableOn (f n) (Set.Ioc 0 T) := fun n =>
    (continuous_const.mul (taWave_cont _ _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hj : Summable (fun n => ∫ s in Set.Ioc (0:ℝ) T, ‖f n s‖) := by
    refine ((ta_sum_coef hs).mul_right (∫ s in Set.Ioc (0:ℝ) T, |T-s|)).congr ?_
    intro n
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (taCoef_nonneg σ n),
      taWave_norm,integral_const_mul]
  have h := hasSum_integral_of_summable_integral_norm (F:=f) hi hj
  simp only [f,integral_const_mul] at h
  convert! h using 1
  rw [taErr,taPole,←integral_add
    ((show Continuous (fun s => taWave T X s * taAux σ s) from (taWave_cont T X).mul (taAux_cont_s σ)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((taPole_cont _ _ hs).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  apply integral_congr_ae
  filter_upwards with s
  rw [←mul_add,←ta_series_aux hs, LSeries,←tsum_mul_left]
  exact tsum_congr (ta_term_wave T X σ s)

lemma ta_mass (T X : ℝ) {σ : ℝ} (hs : 0<σ) :
    HasSum (fun n : ℕ => taCoef σ n * taK T (X-Real.log n))
      ((taErr T X σ).re+(taPole T X σ).re) := by
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ta_wave_integral,Complex.add_re] using Complex.hasSum_re (ta_wave_sum T X hs)

noncomputable def taLeft (n : ℕ) : ℝ :=
  (if n.Prime then 0 else vonMangoldt.residueClass (1 : ZMod 1) n)/n

noncomputable def taRest (T X : ℝ) : ℝ :=
  ∑' n : ℕ, taLeft n * taK T (X-Real.log n)

lemma taLeft_sum : Summable taLeft :=
  vonMangoldt.summable_residueClass_non_primes_div (1:ZMod 1)

lemma taLeft_pos (n : ℕ) : 0 ≤ taLeft n := by
  unfold taLeft
  exact div_nonneg (by split;exact le_rfl;exact vonMangoldt.residueClass_nonneg _ _) (by positivity)

lemma taK_limit (T : ℝ) : Tendsto (taK T) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (taWave_RL T (fun _ => 1))
  simpa only [Function.comp_def,mul_one,ta_wave_integral,Complex.zero_re] using h

lemma taRest_sum {T : ℝ} (ht : 0≤T) (X : ℝ) :
    HasSum (fun n : ℕ => taLeft n * taK T (X-Real.log n)) (taRest T X) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (taLeft_pos _) (taK_nonneg ht _))
    (fun n => mul_le_mul_of_nonneg_left (taK_le ht _) (taLeft_pos n)) (taLeft_sum.mul_right (T^2))

lemma taRest_limit {T : ℝ} (ht : 0≤T) : Tendsto (taRest T) atTop (𝓝 0) := by
  have h1 : ∀ n : ℕ, Tendsto (fun X : ℝ => taLeft n * taK T (X-Real.log n)) atTop (𝓝 0) := by
    intro n
    simpa only [mul_zero, Function.comp_def] using
      ((taK_limit T).comp (show Tendsto (fun X : ℝ => X-Real.log n) atTop atTop by
        refine tendsto_atTop.2 (fun b => ?_)
        filter_upwards [eventually_ge_atTop (b+Real.log n)] with x hx using by linarith)).const_mul (taLeft n)
  have h2 := tendsto_tsum_of_dominated_convergence (g:=fun _ : ℕ => (0:ℝ))
    (f:=fun X n => taLeft n * taK T (X-Real.log n)) (taLeft_sum.mul_right (T^2)) h1
    (by
      filter_upwards with X n
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (taLeft_pos _) (taK_nonneg ht _))]
      exact mul_le_mul_of_nonneg_left (taK_le ht _) (taLeft_pos n))
  rw [tsum_zero] at h2
  exact h2

lemma taCoef_le {σ : ℝ} (hs : 0<σ) {n : ℕ} (hn : n≠0) :
    taCoef σ n ≤ vonMangoldt.residueClass (1:ZMod 1) n/n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
  have h1 := Real.rpow_le_rpow_of_exponent_le h (show 1≤(1:ℝ)+σ by linarith)
  rw [Real.rpow_one] at h1
  rw [taCoef,if_neg hn]
  exact div_le_div_of_nonneg_left (vonMangoldt.residueClass_nonneg _ _) (by positivity) h1

lemma taCoef_nonprime {σ : ℝ} (hs : 0<σ) {n : ℕ} (hn : ¬n.Prime) :
    taCoef σ n ≤ taLeft n := by
  by_cases h : n=0
  · simp [taCoef,taLeft,h]
  rw [taLeft,if_neg hn];exact taCoef_le hs h

lemma taCoef_prime {σ Y : ℝ} (hs : 0<σ) {n : ℕ} (hn : n.Prime) (hy : 0<Y) (h : Y≤n) :
    taCoef σ n ≤ Real.log n/Y := by
  have he := vonMangoldt.residueClass_le (1:ZMod 1) n
  rw [vonMangoldt_apply_prime hn] at he
  exact (taCoef_le hs hn.ne_zero).trans (div_le_div₀ ((vonMangoldt.residueClass_nonneg _ _).trans he) he hy h)

noncomputable def taPrime (A n : ℕ) : ℝ :=
  if n ∈ A.primeFactors then Real.log n else 0

lemma taPrime_pos (A n : ℕ) : 0 ≤ taPrime A n := by
  rw [taPrime];split
  next h =>
    have h1 := (Nat.mem_primeFactors.mp h).1.one_lt
    exact Real.log_nonneg (by exact_mod_cast h1.le)
  exact le_rfl

lemma taPrime_sum {A : ℕ} (ha : 0<A) :
    ∃ S ≤ Real.log A, HasSum (taPrime A) S := by
  refine ⟨∑ n ∈ A.primeFactors, taPrime A n,?_,hasSum_sum_of_ne_finset_zero (by
    intro n hn;rw [taPrime,if_neg hn])⟩
  have h0 : ∀ n ∈ A.primeFactors, 0<(n:ℝ) := fun n hn =>
    Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hn).1.pos
  calc
    _ = ∑ n ∈ A.primeFactors, Real.log n := sum_congr rfl (fun n hn => if_pos hn)
    _ = Real.log (∏ n ∈ A.primeFactors, (n:ℝ)) :=
      (Real.log_prod (f:=fun n : ℕ => (n:ℝ)) (fun n hn => (h0 n hn).ne')).symm
    _ ≤ Real.log A := Real.log_le_log (prod_pos h0) (by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd A)))

lemma ta_point {T X σ Y d : ℝ} {A : ℕ} (ht : 0<T) (hs : 0<σ) (hy : 0<Y)
    (hd : 0<d) (ha : 0<A)
    (h : ∀ n : ℕ, n.Prime → |X-Real.log n|<d → Y≤n ∧ n ∣ A) (n : ℕ) :
    taCoef σ n * taK T (X-Real.log n) ≤
      (1+Real.pi/d)^2 * (taCoef σ n * taK 1 (X-Real.log n) +
        taCoef σ n * taK 1 (X+Real.pi-Real.log n)) +
      taLeft n * taK T (X-Real.log n) + (T^2/Y)*taPrime A n := by
  have h0 := taCoef_nonneg σ n
  have h1 := taK_nonneg ht.le (X-Real.log n)
  have h2 := taK_nonneg (by norm_num : (0:ℝ)≤1) (X-Real.log n)
  have h3 := taK_nonneg (by norm_num : (0:ℝ)≤1) (X+Real.pi-Real.log n)
  have h4 := taLeft_pos n
  have h5 := taPrime_pos A n
  by_cases hh : |X-Real.log n|<d
  · by_cases hn : n.Prime
    · obtain ⟨h6,h7⟩ := h n hn hh
      apply le_add_of_nonneg_of_le (by positivity)
      rw [taPrime,if_pos (Nat.mem_primeFactors.mpr ⟨hn,h7,ha.ne'⟩)]
      calc
        _ ≤ Real.log n/Y * T^2 := mul_le_mul (taCoef_prime hs hn hy h6) (taK_le ht.le _)
          h1 (h0.trans (taCoef_prime hs hn hy h6))
        _ = _ := by ring
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (taCoef_nonprime hs hn) h1)) (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_le_of_nonneg _ (by positivity)
    have hh' := mul_le_mul_of_nonneg_left (taK_tail ht.le hd (le_of_not_gt hh)) h0
    rw [show X-Real.log n+Real.pi=X+Real.pi-Real.log n by ring] at hh'
    linarith only [hh']

lemma ta_force {T X σ Y d : ℝ} {A : ℕ} (ht : 0<T) (hs : 0<σ) (hy : 0<Y)
    (hd : 0<d) (ha : 0<A) (hx : 0≤X) (hu : σ*(X+1/T)≤1/2)
    (h : ∀ n : ℕ, n.Prime → |X-Real.log n|<d → Y≤n ∧ n ∣ A)
    (he : ‖taErr T X σ‖<1) (h1 : ‖taErr 1 X σ‖<1) (h2 : ‖taErr 1 (X+Real.pi) σ‖<1)
    (h3 : taRest T X < 1) (h4 : (1+Real.pi/d)^2 * (2+2*taBound) + 3 ≤ T/8) :
    Y ≤ T^2 * Real.log A := by
  obtain ⟨S,hS,hP⟩ := taPrime_sum ha
  have h5 := hasSum_le (ta_point ht hs hy hd ha h) (ta_mass T X hs)
    (((((ta_mass 1 X hs).add (ta_mass 1 (X+Real.pi) hs)).mul_left ((1+Real.pi/d)^2)).add
      (taRest_sum ht.le X)).add (hP.mul_left (T^2/Y)))
  have h6 : (taErr 1 X σ).re+(taPole 1 X σ).re +
      ((taErr 1 (X+Real.pi) σ).re+(taPole 1 (X+Real.pi) σ).re) ≤ 2+2*taBound := by
    linarith only [taPole_upper X hs,taPole_upper (X+Real.pi) hs,
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h1.le),
      (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h2.le)]
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (1+Real.pi/d))
  have h8 : 1 ≤ (T^2/Y)*Real.log A := by
    linarith only [h4,h5,h7,h3,taPole_lower ht hx hs hu,
      (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans he.le),
      mul_le_mul_of_nonneg_left hS (by positivity : 0≤T^2/Y)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hy,one_mul] at h8
  exact h8

theorem ta_prime_interval {d : ℝ} (hd : 0<d) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (Y : ℝ) (A : ℕ), 0<Y → 0<A →
    (∀ n : ℕ, n.Prime → |X-Real.log n|<d → Y≤n ∧ n ∣ A) → Y ≤ C * Real.log A := by
  obtain ⟨T,ht⟩ := exists_gt (max 0 (8*((1+Real.pi/d)^2*(2+2*taBound)+3)))
  obtain ⟨ht0,hb⟩ := max_lt_iff.mp ht
  refine ⟨T^2, by positivity, ?_⟩
  have hl : Tendsto (fun X : ℝ => X+Real.pi) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (b-Real.pi)] with x hx using by linarith
  filter_upwards [taErr_small T,taErr_small 1,hl.eventually (taErr_small 1),
    (taRest_limit ht0.le).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    eventually_ge_atTop (0:ℝ)] with X he h1 h2 h3 hx Y A hy ha h
  have hu : ∀ᶠ σ in 𝓝[>] (0:ℝ), σ*(X+1/T)≤1/2 := by
    have hh := (continuous_id'.mul_const (X+1/T)).continuousWithinAt
      (x:=0) (s:=Set.Ioi (0:ℝ))
    exact hh.eventually (ge_mem_nhds (by simp))
  have hz : ∀ᶠ σ in 𝓝[>] (0:ℝ), 0<σ := self_mem_nhdsWithin
  obtain ⟨σ,hs,hu',he',h1',h2'⟩ :=
    (hz.and
      (hu.and (he.and (h1.and h2)))).exists
  exact ta_force ht0 hs hy hd ha hx hu' h he' h1' h2' h3 (by linarith)

lemma ta_rel_interval {δ : ℝ} (hδ : 0<δ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ Z : ℝ in atTop, ∀ A : ℕ, 0<A →
    (∀ n : ℕ, n.Prime → Z<n → (n:ℝ)<(1+δ)*Z → n ∣ A) → Z ≤ C * Real.log A := by
  let d := Real.log (1+δ)/2
  have hd : 0<d := half_pos (Real.log_pos (by linarith))
  obtain ⟨C,hc,hf⟩ := ta_prime_interval hd
  refine ⟨C,hc,?_⟩
  have hl : Tendsto (fun Z => Real.log Z + d) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b-d))] with x hx using by linarith
  filter_upwards [hl.eventually hf,eventually_gt_atTop (0:ℝ)] with Z hZ hz A ha h
  apply hZ Z A hz ha
  intro n hn he
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
  obtain ⟨h1,h2⟩ := abs_lt.mp he
  have h3 : Z<n := (Real.log_lt_log_iff hz h0).mp (by linarith)
  refine ⟨h3.le,h n hn h3 ?_⟩
  apply (Real.log_lt_log_iff h0 (by positivity)).mp
  rw [Real.log_mul (by positivity) hz.ne']
  unfold d at h1
  linarith

lemma ta_lucas {ℓ d e : ℕ} (hl : ℓ.Prime) (h : d%ℓ<e%ℓ) : ℓ ∣ d.choose e := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n:=d) (k:=e) (p:=ℓ)
  rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul] at hh
  have h1 := hh.symm.dvd
  rw [sub_zero] at h1
  exact_mod_cast h1

lemma ta_log_sqrt {x : ℝ} (hx : 0<x) : Real.log x ≤ 2*Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

lemma tf_div_info {L : ℕ} {w : ℕ × ℕ} (hw : w ∈ L.divisorsAntidiagonal) :
    0<w.1 ∧ 0<w.2 ∧ w.1≤L ∧ w.2≤L ∧ w.1*w.2=L := by
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hw
  have h1 : 0<w.1 := Nat.pos_of_ne_zero fun h => hn (by rw [←he,h,zero_mul])
  have h2 : 0<w.2 := Nat.pos_of_ne_zero fun h => hn (by rw [←he,h,mul_zero])
  exact ⟨h1,h2,he ▸ Nat.le_mul_of_pos_right w.1 h2,he ▸ Nat.le_mul_of_pos_left w.2 h1,he⟩

lemma tf_abs_F (n m : ℕ) : |F n m|=(n.choose (m-1):ℤ) := by
  simp [F,abs_mul,abs_pow]

def TfThin (q : ℕ → ℕ) (v : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, |(v i:ℝ)| ≤ Real.exp (ε*q i)

lemma tf_thin_congr {q : ℕ → ℕ} {v w : ℕ → ℤ} (hv : TfThin q v) (h : v =ᶠ[atTop] w) :
    TfThin q w := by
  intro ε hε
  filter_upwards [hv ε hε,h] with i hi he
  rwa [←he]

lemma tf_thin_add {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {v w : ℕ → ℤ}
    (hv : TfThin q v) (hw : TfThin q w) : TfThin q (fun i => v i+w i) := by
  intro ε hε
  have h : Tendsto (fun i => Real.exp (ε/2*(q i:ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_natCast_atTop_atTop.comp hq).const_mul_atTop (by positivity))
  filter_upwards [hv _ (half_pos hε),hw _ (half_pos hε),h.eventually (eventually_ge_atTop 2)] with i hi hj hk
  rw [Int.cast_add,show ε*(q i:ℝ)=ε/2*q i+ε/2*q i by ring,Real.exp_add]
  exact (abs_add_le _ _).trans (by nlinarith [Real.exp_pos (ε/2*(q i:ℝ))])

lemma tf_thin_poly {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {v : ℕ → ℤ} {r : ℕ} {B : ℝ}
    (hv : Tendsto (fun i => |(v i:ℝ)|/(q i:ℝ)^r) atTop (𝓝 B)) : TfThin q v := by
  intro ε hε
  have h : Tendsto (fun i => ε*(q i:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).const_mul_atTop hε
  have h1 := hv.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero r).comp h)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds (by positivity : 0<ε^r)), hq.eventually
    (eventually_gt_atTop 0)] with i hi hq'
  simp only [Function.comp_apply,Real.exp_neg,mul_pow] at hi
  field_simp at hi
  exact hi.le

lemma tf_weight (n k : ℕ) {r : ℕ} (hr : 0<r) :
    (n.choose k:ℝ) ≤ Real.exp (n*Real.log (r+1:ℝ) - k*Real.log r) := by
  rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity),
    Real.exp_log (by positivity),le_div_iff₀ (by positivity)]
  by_cases hk : k≤n
  · have h := wt_upper r 1 hk
    rw [one_pow,mul_one] at h
    exact_mod_cast h
  rw [Nat.choose_eq_zero_of_lt (by omega : n<k),Nat.cast_zero,zero_mul];positivity

lemma tf_weight_small {u ε : ℝ} (hu : 0<u) (hε : 0<ε) :
    ∃ r : ℕ, 0<r ∧ u*Real.log (r+1:ℝ)-u*Real.log r < ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (u/ε)
  have hr0 : 0<(r:ℝ) := lt_trans (by positivity) hr
  refine ⟨r,by exact_mod_cast hr0,?_⟩
  rw [← mul_sub,←Real.log_div (by positivity) hr0.ne']
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0<((r:ℝ)+1)/r)
  rw [add_div,div_self hr0.ne',add_sub_cancel_left] at h1
  rw [add_div,div_self hr0.ne']
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hu.le)
  rw [←mul_div_assoc,mul_one,div_lt_iff₀ hr0,mul_comm ε]
  exact (div_lt_iff₀ hε).mp hr

lemma tf_mod {n ℓ : ℕ} (hl : 0<ℓ) {i : ℤ}
    (h1 : (i:ℝ)<n/(ℓ:ℝ)) (h2 : (n:ℝ)/ℓ< i+1) :
    ((n%ℓ:ℕ):ℝ)/ℓ=(n:ℝ)/ℓ-i := by
  have h0 : (0:ℝ)<ℓ := by positivity
  rw [lt_div_iff₀ h0] at h1
  rw [div_lt_iff₀ h0,add_mul,one_mul] at h2
  have h3 : i*ℓ<(n:ℤ) := by exact_mod_cast h1
  have h4 : (n:ℤ)< i*ℓ+ℓ := by exact_mod_cast h2
  have h5 : ((n%ℓ:ℕ):ℤ)=(n:ℤ)-i*ℓ := by
    rw [Int.natCast_emod]
    conv_lhs => rw [show (n:ℤ)=n-i*ℓ+i*ℓ by ring,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
  rw [div_eq_iff h0.ne',sub_mul,div_mul_cancel₀ _ h0.ne']
  simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_mul] using congrArg (fun z : ℤ => (z:ℝ)) h5

lemma tf_dist {u δ Q P : ℝ} (hu : 0<u) (hd : 0<δ) (hq : 0<Q)
    (hp : Q/u<P) (hp' : P<(1+δ/u)*(Q/u)) : dist (Q/P) u < δ := by
  have hp0 := (div_pos hq hu).trans hp
  have h1 : Q/P<u := (div_lt_iff₀ hp0).mpr (by rw [mul_comm];exact (div_lt_iff₀ hu).mp hp)
  have h2 : u < (1+δ/u)*(Q/P) := by
    rw [←mul_div_assoc,lt_div_iff₀ hp0,mul_comm u]
    rw [←mul_div_assoc,lt_div_iff₀ hu] at hp'
    exact hp'
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr h1)]
  have h3 := mul_lt_mul_of_pos_left h1 (div_pos hd hu)
  rw [div_mul_cancel₀ _ hu.ne'] at h3
  linarith

lemma tf_thin_exclude {q : ℕ → ℕ} {v : ℕ → ℤ} (hq : Tendsto q atTop atTop)
    (hv : TfThin q v) (hne : ∀ᶠ i in atTop, v i≠0)
    {u δ : ℝ} (hu : 0<u) (hd : 0<δ) :
    ∀ᶠ i in atTop, ¬ (∀ ℓ : ℕ, ℓ.Prime → (q i:ℝ)/u<ℓ →
      (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → ℓ ∣ (v i).natAbs) := by
  obtain ⟨C,hc,hf⟩ := ta_rel_interval hd
  have hh : Tendsto (fun i => (q i:ℝ)/u) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hq).atTop_div_const hu
  filter_upwards [hh.eventually hf,hne,hv (1/(2*C*u)) (by positivity),
    hq.eventually (eventually_gt_atTop 0)] with i hi hi' hm hq' he
  have h0 : 0<(v i).natAbs := Int.natAbs_pos.mpr hi'
  have h1 := hi _ h0 he
  have h2 : ((v i).natAbs:ℝ) ≤ Real.exp (1/(2*C*u)*q i) := by simpa using hm
  have h3 := Real.log_le_log (Nat.cast_pos.mpr h0) h2
  rw [Real.log_exp] at h3
  have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hc.le)
  field_simp at h4
  linarith [show 0<(q i:ℝ) by positivity]

lemma tm_exp_four_three : Real.exp (4/3) ≤ 19/5 := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have h2 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : (4:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,show (↑(3:ℕ) : ℝ)*(4/3)=↑(4:ℕ)*1 by norm_num, Real.exp_nat_mul] at h1
  linarith

lemma tm_exp_ratio8 {x y k : ℕ} (hx : 0 < x) (h : 3*k*y ≤ 4*x) :
    5*(x+y)^k ≤ 19*x^k := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy : (3:ℝ)*k*y ≤ 4*x := by exact_mod_cast h
  have hh : (k:ℝ)*((y:ℝ)/x) ≤ 4/3 := by
    rw [← mul_div_assoc,div_le_iff₀ hx']
    linarith
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  suffices ((x:ℝ)+y)^k ≤ 19/5*(x:ℝ)^k by linarith
  calc
    _ = ((y:ℝ)/x+1)^k*x^k := by rw [← mul_pow,add_mul,div_mul_cancel₀ _ hx'.ne',one_mul,add_comm]
    _ ≤ Real.exp ((y:ℝ)/x)^k*x^k := by
      gcongr
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [← Real.exp_nat_mul]
      exact mul_le_mul_of_nonneg_right ((Real.exp_monotone hh).trans tm_exp_four_three) (by positivity)

lemma tm_binom_compare8 {m n k : ℕ} (hkn : k < n) (hn : n ≤ m)
    (h : 3*k*(m-n) ≤ 4*(n-k)) :
    5*m.choose k ≤ 19*n.choose k := by
  have hh := ratio_iter (f := m.choose) (g := n.choose) (x := n-k) (y := m-k)
    (Nat.zero_le k) (fun i hi hi' => Nat.choose_pos (by omega)) (by
      intro i hi hi'
      have he : (n-k)*(m-i) ≤ (m-k)*(n-i) := by
        rw [show m-i=m-k+(k-i) by omega, show n-i=n-k+(k-i) by omega]
        nlinarith [Nat.mul_le_mul_right (k-i) (by omega : n-k ≤ m-k)]
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < i+1)).mp
      calc
        _ = (n-k)*(m.choose (i+1)*(i+1))*n.choose i := by ac_rfl
        _ = m.choose i*n.choose i*((n-k)*(m-i)) := by rw [Nat.choose_succ_right_eq];ac_rfl
        _ ≤ m.choose i*n.choose i*((m-k)*(n-i)) := Nat.mul_le_mul_left _ he
        _ = _ := by rw [mul_assoc _ (n.choose (i+1)) (i+1),Nat.choose_succ_right_eq];ac_rfl)
  simp at hh
  have ha := tm_exp_ratio8 (by omega : 0 < n-k) h
  rw [show n-k+(m-n)=m-k by omega] at ha
  have hkn0 : 0 < n-k := by omega
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (n-k)^k)).mp
  calc
    _ = 5*((n-k)^k*m.choose k) := by ac_rfl
    _ ≤ 5*((m-k)^k*n.choose k) := Nat.mul_le_mul_left 5 hh
    _ = 5*(m-k)^k*n.choose k := by ac_rfl
    _ ≤ 19*(n-k)^k*n.choose k := Nat.mul_le_mul_right _ ha
    _ = _ := by ac_rfl

lemma tm_mag_step8 {P j : ℕ} (hj : 0 < j) (h : 44*(j+1)^2 ≤ 5*P) :
    2*mag P j ≤ mag P (j+1) := by
  let n := P/(j+1)
  let m := P/j
  have hn : 44*(j+1) < 5*(n+1) := by
    have he : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
    apply (Nat.mul_lt_mul_left (by omega : 0<j+1)).mp
    nlinarith
  have hm : n ≤ m := Nat.div_le_div_left (by omega) hj
  have ha : j*m ≤ P := Nat.mul_div_le _ _
  have hb : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
  have hd : j*(m-n) ≤ n+j := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hx := tm_binom_compare8 (m := m) (n := n) (k := j-1) (by omega) hm (by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul_right (m-n) (show j-1 ≤ j by omega)
    omega)
  have he : n.choose j * j = n.choose (j-1)*(n-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq n (j-1)
  rw [mag,mag,Nat.add_sub_cancel]
  change 2*m.choose (j-1) ≤ n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 39*j ≤ 5*(n-(j-1)))]

lemma tm_mag_total {P d : ℕ} (hd : 0 < d) (h : 44*d^2 ≤ 5*P) :
    ∑ i ∈ Finset.Ico 1 d, mag P i < mag P d := by
  induction d, hd using Nat.le_induction with
  | base => simp [mag]
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := tm_mag_step8 hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    omega

lemma tm_signed_sparse {α : Type*} [DecidableEq α] {P : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) (hne : S.Nonempty)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hl : ∀ i ∈ S, 44*(z i)^2 ≤ 5*P)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ)) :
    ∑ i ∈ S, w i ≠ 0 := by
  obtain ⟨j,hj,hm⟩ := S.exists_max_image z hne
  have hs : (S.erase j).image z ⊆ Finset.Ico 1 (z j) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',lt_of_le_of_ne (hm i hi')
      (fun he => hne' (hinj hi' hj he))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _))] at h1
  have hh := h1.trans_lt (tm_mag_total (hpos j hj) (hl j hj))
  intro he
  have h2 := abs_sum_le_sum_abs w (S.erase j)
  have h3 := sum_erase_add S w hj
  rw [he] at h3
  rw [eq_neg_of_add_eq_zero_left h3,abs_neg,hmag j hj] at h2
  have h4 : (∑ i ∈ S.erase j, |w i|) = ∑ i ∈ S.erase j, (mag P (z i) : ℤ) :=
    sum_congr rfl (fun i hi => hmag i (mem_of_mem_erase hi))
  rw [h4,← Nat.cast_sum] at h2
  exact (not_le_of_gt hh) (by exact_mod_cast h2)

lemma tm_thin_mul {q : ℕ → ℕ} {v w : ℕ → ℤ} (hv : TfThin q v) (hw : TfThin q w) :
    TfThin q (fun i => v i*w i) := by
  intro ε hε
  filter_upwards [hv _ (half_pos hε),hw _ (half_pos hε)] with i hi hj
  rw [Int.cast_mul,abs_mul,show ε*(q i:ℝ)=ε/2*q i+ε/2*q i by ring,Real.exp_add]
  exact mul_le_mul hi hj (abs_nonneg _) (Real.exp_pos _).le

lemma tm_thin_le {q : ℕ → ℕ} {v w : ℕ → ℤ} (hv : TfThin q v)
    (h : ∀ᶠ i in atTop, |w i| ≤ |v i|) : TfThin q w := by
  intro ε hε
  filter_upwards [hv ε hε,h] with i hi hj
  exact (show |(w i:ℝ)|≤|(v i:ℝ)| by exact_mod_cast hj).trans hi

lemma tm_thin_one (q : ℕ → ℕ) : TfThin q (fun _ => 1) := by
  intro ε hε
  filter_upwards with i
  simp only [Int.cast_one,abs_one]
  exact Real.one_le_exp (by positivity)

lemma tm_thin_sum {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {ι : Type} (S : Finset ι)
    (v : ι → ℕ → ℤ) (h : ∀ j ∈ S, TfThin q (v j)) :
    TfThin q (fun i => ∑ j ∈ S, v j i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact tm_thin_le (tm_thin_one q) (by filter_upwards with i;simp)
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact tf_thin_add hq (h a (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma tm_thin_close {q n k : ℕ → ℕ} {a : ℝ} (hq : Tendsto q atTop atTop)
    (ha : 0<a) (hn : Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 a))
    (hk : Tendsto (fun i => (k i:ℝ)/q i) atTop (𝓝 a)) :
    TfThin q (fun i => (n i).choose (k i)) := by
  intro ε hε
  obtain ⟨r,hr,h1⟩ := tf_weight_small ha hε
  have h2 := (hn.mul_const (Real.log (r+1:ℝ))).sub (hk.mul_const (Real.log r))
  filter_upwards [h2.eventually (gt_mem_nhds h1),hq.eventually (eventually_gt_atTop 0)] with i hi hq'
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  refine (tf_weight _ _ hr).trans (Real.exp_le_exp.mpr ?_)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←sub_div,div_lt_iff₀ (by positivity : 0<(q i:ℝ))] at hi
  exact hi.le

lemma tm_choose_exp {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    (n.choose k:ℝ) ≤ Real.exp (k+k*Real.log ((n:ℝ)/k)) := by
  have h0 : 0<(n:ℝ)/k := by positivity
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log h0]
  refine (Nat.choose_le_pow_div (α:=ℝ) k n).trans ?_
  have h := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp (k:ℝ)
    (by positivity) k) (pow_nonneg h0.le k)
  exact le_trans (by rw [div_pow];field_simp;exact le_rfl) h

lemma tm_sqrt_frac {a : ℝ} (ha : 0<a) : a*Real.sqrt (a⁻¹)=Real.sqrt a := by
  rw [Real.sqrt_inv,←div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.2 ha).ne',
    Real.mul_self_sqrt ha.le]

lemma tm_choose_est {n k q : ℝ} (hn : 0<n) (hk : 0<k) (hq : 0<q) (h : n*k≤4*q^2) :
    (k+k*Real.log (n/k))/q ≤ k/q*(1+Real.log 4)+4*Real.sqrt (k/q) := by
  have h1 : n/k≤4*((k/q)⁻¹)^2 := by rw [inv_div];field_simp;linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h2
  norm_num only [Nat.cast_ofNat] at h2
  have h3 := ta_log_sqrt (by positivity : 0<(k/q)⁻¹)
  have h4 : Real.log (n/k) ≤ Real.log 4+4*Real.sqrt ((k/q)⁻¹) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos hk hq).le
  rw [←tm_sqrt_frac (div_pos hk hq),add_div,mul_div_right_comm]
  linarith only [h5]

lemma tm_thin_small {q n k : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (h : ∀ᶠ i in atTop, 0<n i ∧ 0<k i ∧ n i*k i≤4*(q i)^2)
    (hk : Tendsto (fun i => (k i:ℝ)/q i) atTop (𝓝 0)) :
    TfThin q (fun i => (n i).choose (k i)) := by
  intro ε hε
  have hh := (hk.mul_const (1+Real.log 4)).add (hk.sqrt.const_mul 4)
  rw [Real.sqrt_zero,mul_zero,zero_mul,add_zero] at hh
  filter_upwards [h,hh.eventually (gt_mem_nhds hε),hq.eventually (eventually_gt_atTop 0)]
    with i hi hj hqi
  obtain ⟨hn,hk',hl⟩ := hi
  have hu := tm_choose_est (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk') (Nat.cast_pos.mpr hqi)
    (by exact_mod_cast hl)
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact (tm_choose_exp hn hk').trans (Real.exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mp
    (hu.trans hj.le)))

def TmRatio (q : ℕ → ℕ) (v b : ℕ → ℤ) : Prop :=
  ∃ D N : ℕ → ℤ, TfThin q D ∧ TfThin q N ∧
    ∀ᶠ i in atTop, D i≠0 ∧ v i*D i=b i*N i

lemma tm_ratio_rev {q : ℕ → ℕ} {v b : ℕ → ℤ} (h : TmRatio q v b)
    (hv : ∀ᶠ i in atTop, v i≠0) : TmRatio q b v := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  refine ⟨N,D,hN,hD,?_⟩
  filter_upwards [hh,hv] with i hi h0
  exact ⟨right_ne_zero_of_mul (hi.2 ▸ mul_ne_zero h0 hi.1),hi.2.symm⟩

lemma tm_ratio_trans {q : ℕ → ℕ} {a b c : ℕ → ℤ} (h : TmRatio q a b) (h' : TmRatio q b c) :
    TmRatio q a c := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  obtain ⟨E,M,hE,hM,hh'⟩ := h'
  refine ⟨_,_,tm_thin_mul hD hE,tm_thin_mul hN hM,?_⟩
  filter_upwards [hh,hh'] with i hi hj
  refine ⟨mul_ne_zero hi.1 hj.1,?_⟩
  rw [←mul_assoc,hi.2,mul_right_comm,hj.2]
  ring

lemma tm_ratio_add {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {a b c : ℕ → ℤ}
    (h : TmRatio q a c) (h' : TmRatio q b c) : TmRatio q (fun i => a i+b i) c := by
  obtain ⟨D,N,hD,hN,hh⟩ := h
  obtain ⟨E,M,hE,hM,hh'⟩ := h'
  refine ⟨_,_,tm_thin_mul hD hE,tf_thin_add hq (tm_thin_mul hN hE) (tm_thin_mul hM hD),?_⟩
  filter_upwards [hh,hh'] with i hi hj
  refine ⟨mul_ne_zero hi.1 hj.1,?_⟩
  linear_combination E i*hi.2 + D i*hj.2

lemma tm_ratio_sum {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) {ι : Type}
    (S : Finset ι) (v : ι → ℕ → ℤ) (b : ℕ → ℤ) (h : ∀ j ∈ S, TmRatio q (v j) b) :
    TmRatio q (fun i => ∑ j ∈ S, v j i) b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,fun _ => 0,tm_thin_one q,
      tm_thin_le (tm_thin_one q) (by filter_upwards with i;simp),?_⟩
    filter_upwards with i;simp
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact tm_ratio_add hq (h a (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

def TmLim (q n : ℕ → ℕ) (a : ℝ) : Prop :=
  Tendsto (fun i => (n i:ℝ)/q i) atTop (𝓝 a)

lemma tm_lim_sub {q n k : ℕ → ℕ} {a b : ℝ} (hn : TmLim q n a) (hk : TmLim q k b)
    (h : ∀ᶠ i in atTop, k i≤n i) : TmLim q (fun i => n i-k i) (a-b) := by
  unfold TmLim at *
  refine (hn.sub hk).congr' ?_
  filter_upwards [h] with i hi
  rw [Nat.cast_sub hi,sub_div]

lemma tm_lim_min {q n k : ℕ → ℕ} {a : ℝ} (hn : TmLim q n a) (hk : TmLim q k a)
    (hq : Tendsto q atTop atTop) : TmLim q (fun i => min (n i) (k i)) a := by
  unfold TmLim at *
  have h := hn.min hk
  rw [min_self] at h
  refine h.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [Nat.cast_min,min_div_div_right (by positivity)]

lemma tm_choose_identity {n m k j : ℕ} (hj : j≤k) (hm : j≤ m) :
    n.choose k*(k.choose j*(n-j).choose (m-j)) =
    m.choose j*(n.choose m*(n-j).choose (k-j)) := by
  rw [←mul_assoc,Nat.choose_mul hj,mul_right_comm,←Nat.choose_mul hm]
  ring

lemma tm_ratio_choose_le {q n k m j : ℕ → ℕ} {a b : ℝ} (hq : Tendsto q atTop atTop)
    (ha : 0<a) (hab : a<b) (hn : TmLim q n b) (hk : TmLim q k a)
    (hm : TmLim q m b) (hj : TmLim q j a)
    (he : ∀ᶠ i in atTop, j i≤k i ∧ k i≤n i ∧ j i≤ m i ∧ m i≤n i) :
    TmRatio q (fun i => (n i).choose (k i)) (fun i => (m i).choose (j i)) := by
  have h1 := tm_lim_sub hn hj (by filter_upwards [he] with i hi using hi.1.trans hi.2.1)
  have h2 := tm_lim_sub hm hj (by filter_upwards [he] with i hi using hi.2.2.1)
  have h3 := tm_lim_sub hn hk (by filter_upwards [he] with i hi using hi.2.1)
  have h4 := tm_thin_close hq (sub_pos.mpr hab) h1 h3
  have h5 : TfThin q (fun i => ((n i-j i).choose (k i-j i):ℤ)) := by
    refine tf_thin_congr h4 ?_
    filter_upwards [he] with i hi
    rw [←Nat.choose_symm (by omega : k i-j i≤n i-j i),show n i-j i-(k i-j i)=n i-k i by omega]
  refine ⟨_,_,tm_thin_mul (tm_thin_close hq ha hk hj) (tm_thin_close hq (sub_pos.mpr hab) h1 h2),
    tm_thin_mul (tm_thin_close hq (ha.trans hab) hn hm) h5,?_⟩
  filter_upwards [he] with i hi
  constructor
  · have h6 := Nat.choose_pos hi.1
    have h7 := Nat.choose_pos (show m i-j i≤n i-j i by omega)
    positivity
  · exact_mod_cast tm_choose_identity hi.1 hi.2.2.1 (n:=n i)

lemma tm_ratio_choose {q n k m j : ℕ → ℕ} {a b : ℝ} (hq : Tendsto q atTop atTop)
    (ha : 0<a) (hab : a<b) (hn : TmLim q n b) (hk : TmLim q k a)
    (hm : TmLim q m b) (hj : TmLim q j a)
    (he : ∀ᶠ i in atTop, k i≤n i ∧ j i≤ m i) :
    TmRatio q (fun i => (n i).choose (k i)) (fun i => (m i).choose (j i)) := by
  have h1 := tm_lim_min hn hm hq
  have h2 := tm_lim_min hk hj hq
  have h3 := tm_ratio_choose_le hq ha hab hn hk h1 h2 (by filter_upwards [he] with i hi;omega)
  have h4 := tm_ratio_choose_le hq ha hab hm hj h1 h2 (by filter_upwards [he] with i hi;omega)
  exact tm_ratio_trans h3 (tm_ratio_rev h4 (by
    filter_upwards [he] with i hi
    exact_mod_cast (Nat.choose_pos hi.2).ne'))

lemma tm_thin_primes {q : ℕ → ℕ} {v : ℕ → ℤ} (hq : Tendsto q atTop atTop)
    (hv : TfThin q v) {u δ : ℝ} (hu : 0<u) (hd : 0<δ) :
    ∀ᶠ i in atTop, (∀ ℓ : ℕ, ℓ.Prime → (q i:ℝ)/u<ℓ →
      (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → (ℓ:ℤ) ∣ v i) → v i=0 := by
  let w := fun i => if v i=0 then (1:ℤ) else v i
  have hw : TfThin q w := by
    intro ε hε
    filter_upwards [hv ε hε,tm_thin_one q ε hε] with i hi hj
    unfold w
    split <;> assumption
  have hn : ∀ᶠ i in atTop, w i≠0 := by filter_upwards with i;unfold w;split <;> simp_all
  filter_upwards [tf_thin_exclude hq hw hn hu hd] with i hi he
  by_contra hf
  apply hi
  intro ℓ hl h1 h2
  rw [show w i=v i from if_neg hf]
  simpa using Int.natAbs_dvd_natAbs.mpr (he ℓ hl h1 h2)

lemma tm_ratio_primes {q : ℕ → ℕ} {v b : ℕ → ℤ} (hq : Tendsto q atTop atTop)
    (hv : TmRatio q v b) {u δ : ℝ} (hu : 0<u) (hd : 0<δ) :
    ∀ᶠ i in atTop, (∀ ℓ : ℕ, ℓ.Prime → (q i:ℝ)/u<ℓ →
      (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → (ℓ:ℤ) ∣ v i ∧ ¬(ℓ:ℤ) ∣ b i) → v i=0 := by
  obtain ⟨D,N,_,hN,he⟩ := hv
  filter_upwards [he,tm_thin_primes hq hN hu hd] with i hi hf hh
  have h0 : N i=0 := by
    apply hf
    intro ℓ hl h1 h2
    obtain ⟨hv,hb⟩ := hh ℓ hl h1 h2
    have h3 := dvd_mul_of_dvd_left hv (D i)
    rw [hi.2] at h3
    exact ((Nat.prime_iff_prime_int.mp hl).dvd_or_dvd h3).resolve_left hb
  exact (mul_eq_zero.mp (hi.2.trans (by rw [h0,mul_zero]))).resolve_right hi.1

lemma tm_repeat {ι : Type} [Fintype ι] (a : ι → ℝ)
    {P : (ι → ℝ) → Prop} (hP : ∀ᶠ x in 𝓝 (0:ι → ℝ), P x) :
    ∃ (k : ℕ) (m : ι → ℤ), 0<k ∧ P (fun j => (k:ℝ)*a j-m j) := by
  let f := fun (n : ℕ) (j : ι) => Int.fract (n*a j)
  have hh : ∀ n, f n ∈ Set.Icc (0:ι → ℝ) 1 := fun n =>
    ⟨fun j => Int.fract_nonneg _,fun j => (Int.fract_lt_one _).le⟩
  obtain ⟨b,_,φ,hφ,hb⟩ := isCompact_Icc.tendsto_subseq hh
  have h1 := (hb.comp (tendsto_add_atTop_nat 1)).sub hb
  rw [sub_self] at h1
  obtain ⟨n,hn⟩ := (h1.eventually hP).exists
  have hx := hφ (show n<n+1 by omega)
  refine ⟨φ (n+1)-φ n,fun j => ⌊φ (n+1)*a j⌋-⌊φ n*a j⌋,by omega,?_⟩
  convert! hn using 1
  funext j
  simp only [Function.comp_apply,Pi.sub_apply,f,Int.fract,Nat.cast_sub hx.le,Int.cast_sub]
  ring

def tmCarry (d e : ℝ) : Prop :=
  ∃ i j : ℤ, i<e ∧ e< i+1 ∧ j<d ∧ d< j+1 ∧ e-i<d-j

lemma tm_carry_open {α : Type} {l : Filter α} {d e : α → ℝ} {a b : ℝ}
    (hd : Tendsto d l (𝓝 a)) (he : Tendsto e l (𝓝 b))
    (h : tmCarry a b) : ∀ᶠ x in l, tmCarry (d x) (e x) := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  filter_upwards [he.eventually (lt_mem_nhds h1),he.eventually (gt_mem_nhds h2),
    hd.eventually (lt_mem_nhds h3),hd.eventually (gt_mem_nhds h4),
    (he.sub_const (i:ℝ)).eventually_lt (hd.sub_const (j:ℝ)) h5] with x h1 h2 h3 h4 h5
  exact ⟨i,j,h1,h2,h3,h4,h5⟩

lemma tm_carry_shift {d e : ℝ} (h : tmCarry d e) (m n : ℤ) :
    tmCarry (d+m) (e+n) := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  refine ⟨i+n,j+m,?_⟩
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma tm_shift {ι : Type} [Fintype ι] (S : Finset ι) (a b : ι → ℝ)
    {h : ℝ} (hh : -1<h) (h0 : ∀ j ∈ S, tmCarry (a j*h) (b j*h)) :
    ∃ u : ℝ, 0<u ∧ ∀ j ∈ S, tmCarry (a j*u) (b j*u) := by
  let v : ι × Bool → ℝ := fun z => if z.2 then b z.1 else a z.1
  have he : ∀ᶠ x in 𝓝 (0:ι × Bool → ℝ), ∀ j ∈ S,
      tmCarry (x (j,false)+a j*h) (x (j,true)+b j*h) := by
    rw [eventually_all_finset]
    intro j hj
    have h1 := (continuous_apply (j,false) : Continuous (fun x : ι × Bool → ℝ => x (j,false))).tendsto 0
    have h2 := (continuous_apply (j,true) : Continuous (fun x : ι × Bool → ℝ => x (j,true))).tendsto 0
    simp only [Pi.zero_apply] at h1 h2
    have h3 := h1.add_const (a j*h)
    have h4 := h2.add_const (b j*h)
    rw [zero_add] at h3 h4
    exact tm_carry_open h3 h4 (h0 j hj)
  obtain ⟨k,m,hk,hk'⟩ := tm_repeat v he
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  refine ⟨k+h,?_,?_⟩
  · linarith
  intro j hj
  have ht := tm_carry_shift (hk' j hj) (m (j,false)) (m (j,true))
  simp only [v,Bool.false_eq_true,if_false,if_true] at ht
  convert! ht using 1 <;> ring

lemma tm_carry_mod {d e ℓ : ℕ} (hl : 0<ℓ)
    (h : tmCarry ((d:ℝ)/ℓ) ((e:ℝ)/ℓ)) : e%ℓ<d%ℓ := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  rw [←tf_mod hl h1 h2,←tf_mod hl h3 h4,div_lt_div_iff_of_pos_right (by positivity)] at h5
  exact_mod_cast h5

lemma tm_not_dvd {n k ℓ : ℕ} (hl : ℓ.Prime) (hn : n<ℓ) (hk : k≤n) :
    ¬ℓ ∣ n.choose k := by
  intro hd
  have hx := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd k.factorial) (n-k).factorial
  rw [Nat.choose_mul_factorial_mul_factorial hk] at hx
  exact hl.coprime_iff_not_dvd.mp (hl.coprime_factorial_of_lt hn) hx

lemma tm_avoid {n k ℓ : ℕ} (hl : ℓ.Prime) (hn : n<ℓ^2)
    (hk : k≤n) (hr : k%ℓ<n%ℓ) : ¬(ℓ:ℤ) ∣ (n.choose k:ℤ) := by
  have : Fact ℓ.Prime := ⟨hl⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n:=n) (k:=k) (p:=ℓ)
  have h1 := tm_not_dvd hl (Nat.mod_lt n hl.pos) hr.le
  have h2 := tm_not_dvd (n:=n/ℓ) (k:=k/ℓ) hl ((Nat.div_lt_iff_lt_mul hl.pos).mpr (by simpa [sq] using hn))
    (Nat.div_le_div_right hk)
  intro hd
  have h3 := hh.dvd
  exact (show ¬ (ℓ:ℤ) ∣ ((n%ℓ).choose (k%ℓ):ℤ)*((n/ℓ).choose (k/ℓ):ℤ) by
    exact_mod_cast hl.not_dvd_mul h1 h2) ((dvd_sub_left hd).mp h3)

lemma tm_gap_real {a : ℝ} (ha : 0<a) (hb : a<1) : a<1/a :=
  (lt_div_iff₀ ha).mpr (by nlinarith)

lemma tm_carry_neg {h a : ℝ} (hh : 0<h) (ha : h<a) (ha' : a<1) :
    tmCarry (a*(-h)) ((1/a)*(-h)) := by
  have ha0 := hh.trans ha
  have h1 : 1/a*h<1 := by rw [div_mul_eq_mul_div,div_lt_iff₀ ha0];linarith
  have h2 := tm_gap_real ha0 ha'
  refine ⟨-1,-1,?_⟩
  push_cast
  exact ⟨by linarith,by nlinarith [div_pos (by norm_num : (0:ℝ)<1) ha0],
    by nlinarith,by nlinarith,by nlinarith⟩

lemma tm_negative_flip {a h : ℝ} (ha : 0<a) (_hb : a<1)
    (hh : a<h) (hh' : h<1) (ht : 1/a*h-a*h<1) :
    tmCarry ((1/a)*(-h)) (a*(-h)) := by
  have h1 : 1<1/a*h := by rw [div_mul_eq_mul_div,lt_div_iff₀ ha];linarith
  have h2 : a*h<1 := by nlinarith
  have h3 : 0<a*h := by nlinarith
  refine ⟨-1,-2,?_⟩
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

def tmTerms (M : ℕ) := M.divisorsAntidiagonal.erase (1,M)

structure TmRow (k m : ℕ) where
  M : ℕ
  large : 1<M
  free : ¬3 ∣ M
  he : a (3^k*M)=1
  e : Fin m ≃ ↥(tmTerms M)

def TmRow.x {k m : ℕ} (r : TmRow k m) (j : Fin m) :=
  min (3^(k+1)*(r.e j).val.2) (r.e j).val.1

def TmRow.y {k m : ℕ} (r : TmRow k m) (j : Fin m) :=
  max (3^(k+1)*(r.e j).val.2) (r.e j).val.1

def TmRow.W {k m : ℕ} (r : TmRow k m) (j : Fin m) :=
  G (3^(k+1)*(r.e j).val.2) (r.e j).val.1

def TmRow.Q {k m : ℕ} (r : TmRow k m) := Nat.sqrt (3^(k+1)*r.M)

lemma tm_three (k : ℕ) : 2<3^(k+1) := by
  rw [pow_succ']; have := pow_pos (by decide : 0<3) k; omega

lemma tmG_exact {a b : ℕ} (ha : 1<a) (hb : 1<b) (h : min a b +1 < max a b) :
    |G a b| = ((max a b).choose (min a b-1):ℤ) := by
  rcases le_total a b with h1|h1
  · rw [min_eq_left h1,max_eq_right h1] at h ⊢
    rw [G_swap,G_F ha h,abs_neg,tf_abs_F]
  · rw [min_eq_right h1,max_eq_left h1] at h ⊢
    rw [G_F hb h,tf_abs_F]

lemma tmG_bound_aux {a b : ℕ} (ha : 1<a) (hb : 1<b) (h : b≤a) :
    |G a b| ≤ (a.choose (b-1):ℤ)+1 := by
  rw [G,B,if_neg hb.ne',if_neg ha.ne',sub_zero,add_zero]
  by_cases he : a=b
  · rw [he,sub_self,abs_zero];positivity
  refine (abs_sub _ _).trans ?_
  rw [tf_abs_F,tf_abs_F]
  rcases (by omega : a-1=b ∨ b<a-1) with hx|hx
  · rw [hx,Nat.choose_self];simp
  rw [Nat.choose_eq_zero_of_lt hx];simp

lemma tmG_bound {a b : ℕ} (ha : 1<a) (hb : 1<b) :
    |G a b| ≤ ((max a b).choose (min a b-1):ℤ)+1 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h,G_swap,abs_neg]
    exact tmG_bound_aux hb ha h
  · rw [min_eq_right h,max_eq_left h]
    exact tmG_bound_aux ha hb h

lemma tm_row_props {k m : ℕ} (r : TmRow k m) (j : Fin m) :
    1<3^(k+1)*(r.e j).val.2 ∧ 1<(r.e j).val.1 ∧ (r.e j).val.1*(r.e j).val.2=r.M := by
  obtain ⟨hne,h⟩ := mem_erase.mp (r.e j).property
  obtain ⟨hf,hg,_,_,he⟩ := tf_div_info h
  have hu := (tm_three k).trans_le (Nat.le_mul_of_pos_right _ hg)
  refine ⟨by omega,?_,he⟩
  by_contra! hh
  have hf' : (r.e j).val.1=1 := by omega
  rw [hf',one_mul] at he
  exact hne (Prod.ext hf' he)

lemma tm_row_factor {k m : ℕ} (r : TmRow k m) (j : Fin m) :
    3^(k+1)*r.M = r.x j*r.y j := by
  rw [TmRow.x,TmRow.y,min_mul_max,mul_assoc,mul_comm (r.e j).val.2,(tm_row_props r j).2.2]

lemma tm_row_q {k m : ℕ} (r : TmRow k m) (j : Fin m) : r.x j ≤ r.Q := by
  rw [TmRow.Q,Nat.le_sqrt,tm_row_factor r j]
  exact Nat.mul_le_mul_left _ (min_le_max)

lemma tm_row_inj {k m : ℕ} (r : TmRow k m) : Function.Injective r.x := by
  intro i j he
  apply r.e.injective
  apply Subtype.ext
  exact min_inj (by positivity : 0<3^(k+1)) (dvd_pow_self _ (by omega)) r.free
    (mem_of_mem_erase (r.e i).property) (mem_of_mem_erase (r.e j).property) he

lemma tm_row_sum {k m : ℕ} (r : TmRow k m) : ∑ j, r.W j=0 := by
  have hM := Nat.zero_lt_of_lt r.large
  let f := fun z : ℕ × ℕ => G (3^(k+1)*z.2) z.1
  change ∑ j, f (r.e j).val = 0
  have hh := residual (k:=k) hM r.free
  rw [r.he,sub_self] at hh
  have he : (1,r.M)∈r.M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM.ne'⟩
  have h1 := sum_erase_add r.M.divisorsAntidiagonal f he
  rw [show f (1,r.M)=0 from G_unit ((tm_three k).trans_le (Nat.le_mul_of_pos_right _ hM)),add_zero] at h1
  exact (r.e.sum_comp (fun z => f z.val)).trans (((tmTerms r.M).sum_attach f).trans (h1.trans hh.symm))

lemma tm_row_pos {k m : ℕ} (r : TmRow k m) : 0<r.Q := by
  have := Nat.zero_lt_of_lt r.large
  rw [TmRow.Q,Nat.sqrt_pos];positivity

lemma tm_root_limit {P Q : ℕ → ℕ} (h : ∀ i, Q i=Nat.sqrt (P i)) (hq : Tendsto Q atTop atTop) :
    Tendsto (fun i => (P i:ℝ)/(Q i:ℝ)^2) atTop (𝓝 1) := by
  have h1 : Tendsto (fun i => ((Q i:ℝ)⁻¹+1)^2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun i => (Q i:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp hq).inv_tendsto_atTop
    simpa using (h0.add_const 1).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ (by positivity),one_mul,sq,h i]
    exact_mod_cast Nat.sqrt_le (P i)
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_le_iff₀ (by positivity),←mul_pow,add_mul,inv_mul_cancel₀ (by positivity),one_mul,add_comm 1,h i]
  exact_mod_cast (show P i≤(Nat.sqrt (P i)+1)^2 by rw [sq];exact (Nat.lt_succ_sqrt _).le)

lemma th_top {x y Y : ℕ} (hx : 1000≤x) (hy : 100*y≤401*x) (hY : x≤Y) (hle : Y≤y) :
    (133/100:ℝ)^(y-Y)*(Y.choose (x-1):ℝ) ≤ (y.choose (x-1):ℝ) := by
  have h := binom_iter_lo (n:=Y) (k:=x-1) (x:=133) (y:=100) (by omega) (y-Y)
    (by intro i hi;omega)
  rw [Nat.add_sub_of_le hle] at h
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((100:ℝ)^(y-Y))]
  exact_mod_cast h

lemma th_bot {x Y : ℕ} (hx : 1000≤x) (hy : 100*Y≤401*x) (d : ℕ) :
    (Y.choose (x+d-1):ℝ) ≤ (302/100:ℝ)^d*(Y.choose (x-1):ℝ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := Nat.choose_succ_right_eq Y (x+d-1)
    have h1 : Y.choose (x+d-1+1)*100 ≤ 302*Y.choose (x+d-1) := by
      apply (Nat.mul_le_mul_right_iff (by omega : 0<x+d-1+1)).mp
      calc
        _ = Y.choose (x+d-1)*(Y-(x+d-1))*100 := by rw [mul_right_comm,he]
        _ ≤ Y.choose (x+d-1)*(302*(x+d-1+1)) := by rw [mul_assoc];apply Nat.mul_le_mul_left;omega
        _ = _ := by ring
    rw [show x+d.succ-1=x+d-1+1 by omega,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ)≤302/100))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast h1

lemma th_rate {d h : ℕ} (hh : 79*d≤20*h) :
    (101/100:ℝ)^d*(302/100:ℝ)^d ≤ (133/100:ℝ)^h := by
  have h1 : ((101/100:ℝ)*(302/100))^20 ≤ (133/100:ℝ)^79 := by norm_num
  apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ)≠0) (by positivity)
  rw [←mul_pow,←pow_mul,←pow_mul,mul_comm d, mul_comm h,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h1 d).trans (by
    rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) hh)

lemma th_compare {x y X Y : ℕ} (hx : 1000≤x) (hX : x<X) (hy : 100*y≤401*x)
    (hY : 79*x≤20*Y) (h : x*y=X*Y) :
    (1+(↑(X-x):ℝ)*(1/100))*(Y.choose (X-1):ℝ) ≤ (y.choose (x-1):ℝ) := by
  have hle : Y≤y := by nlinarith
  have hh : 79*(X-x) ≤ 20*(y-Y) := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0<x)).mp
    nlinarith [Nat.mul_le_mul_right (X-x) hY,show (X-x)*Y=x*(y-Y) by
      rw [Nat.sub_mul,Nat.mul_sub,h,mul_comm x Y]]
  have h1 := th_top hx hy (by omega : x≤Y) hle
  have h2 := th_bot hx (by omega : 100*Y≤401*x) (X-x)
  rw [Nat.add_sub_of_le hX.le] at h2
  have h3 := one_add_mul_le_pow (by norm_num : (-2:ℝ)≤1/100) (X-x)
  rw [show (1:ℝ)+1/100=101/100 by norm_num] at h3
  exact (mul_le_mul h3 h2 (by positivity) (by positivity)).trans
    ((mul_assoc _ _ _).symm.le.trans
      ((mul_le_mul_of_nonneg_right (th_rate hh) (by positivity)).trans h1))

lemma th_short {x y X Y D : ℕ} (hx : 0<x) (he : x*y=X*Y) (hX : x<X) (hd : X-x<D)
    (hl : 4*D*x<D*Y+x) (hu : D*Y<4*D*x+x) : y=4*X := by
  let d := X-x
  have h1 : X=x+d := (Nat.add_sub_of_le hX.le).symm
  have h2 : Y≤y := by nlinarith
  have h3 : x*(y-Y)=d*Y := by rw [Nat.mul_sub,he,h1,add_mul,Nat.add_sub_cancel_left]
  have h4 : 4*d*x<d*Y+x := by
    by_cases hh : 4*x≤Y
    · nlinarith [Nat.mul_le_mul_left d hh]
    nlinarith [Nat.mul_le_mul_left (D-d) (by omega : Y≤4*x),show d≤D by exact hd.le,
      show (D-d)*Y=D*Y-d*Y by rw [Nat.sub_mul],Nat.mul_le_mul_right Y (show d≤D from hd.le)]
  have h5 : d*Y<4*d*x+x := by
    by_cases hh : Y≤4*x
    · nlinarith [Nat.mul_le_mul_left d hh]
    nlinarith [Nat.mul_le_mul_left (D-d) (by omega : 4*x≤Y),show d≤D by exact hd.le,
      show (D-d)*Y=D*Y-d*Y by rw [Nat.sub_mul],Nat.mul_le_mul_right Y (show d≤D from hd.le)]
  have h6 : y-Y=4*d := by
    by_contra! hh
    rcases lt_or_gt_of_ne hh with h|h <;> nlinarith [Nat.mul_le_mul_left x h]
  rw [h6] at h3
  have h7 : Y=4*x := (Nat.mul_left_cancel (show 0<d by omega) (by nlinarith : d*Y=d*(4*x)))
  omega

lemma th_pair {x y X Y : ℕ} (hx : 1000≤x) (hX : x<X) (hy : 100*y≤401*x)
    (hY : 79*x≤20*Y) (h : x*y=X*Y)
    {V W : ℤ} (hv : |V|=(y.choose (x-1):ℤ)) (hw : |W|=(Y.choose (X-1):ℤ)) :
    ((100:ℤ)+↑(X-x))*|W| ≤ 100*|V| := by
  rw [hv,hw]
  exact_mod_cast (show ((100:ℝ)+↑(X-x))*↑(Y.choose (X-1)) ≤ 100*↑(y.choose (x-1)) by
    linarith only [th_compare hx hX hy hY h])

lemma th_row_index {k m : ℕ} (r : TmRow k m) {f g : ℕ} (hf : 1<f) (he : f*g=r.M) :
    ∃ j, r.x j=min (3^(k+1)*g) f := by
  have h : (f,g) ∈ tmTerms r.M :=
    mem_erase.mpr ⟨fun h => hf.ne' (congrArg Prod.fst h),
      Nat.mem_divisorsAntidiagonal.mpr ⟨he,(Nat.zero_lt_of_lt r.large).ne'⟩⟩
  obtain ⟨j,hj⟩ := r.e.surjective ⟨_,h⟩
  exact ⟨j,by rw [TmRow.x,hj]⟩

lemma th_move {k m p : ℕ} (r : TmRow k m) (hp : p.Prime) (hd : p∣r.M)
    (j : Fin m) (hj : p<r.x j) : ∃ l, r.x j ≤ p*r.x l ∧ p*r.x l ≤ r.y j := by
  let f := (r.e j).val.1
  let g := (r.e j).val.2
  let t := 3^(k+1)
  have he : f*g=r.M := (tm_row_props r j).2.2
  have hj' : p<f := hj.trans_le (min_le_right _ _)
  have hp' := hp.pos
  change ∃ l, min (t*g) f ≤ p*r.x l ∧ p*r.x l ≤ max (t*g) f
  rw [←he] at hd
  rcases hp.dvd_mul.mp hd with hf|hg
  · obtain ⟨u,hu⟩ := hf
    have hu' : 1<u := (Nat.mul_lt_mul_left hp').mp (by rw [mul_one,←hu];exact hj')
    obtain ⟨l,hl⟩ := th_row_index (g:=p*g) r hu' (by rw [←he,hu];ring)
    refine ⟨l,?_⟩
    rw [hl,mul_min,←hu,show p*(3^(k+1)*(p*g))=p*p*(t*g) by unfold t;ring]
    exact ⟨min_le_min (Nat.le_mul_of_pos_left _ (by positivity)) le_rfl,
      (min_le_right _ _).trans (le_max_right _ _)⟩
  obtain ⟨u,hu⟩ := hg
  obtain ⟨l,hl⟩ := th_row_index (f:=p*f) (g:=u) r
    (hp.one_lt.trans (hj'.trans_le (Nat.le_mul_of_pos_left _ hp'))) (by rw [←he,hu];ring)
  refine ⟨l,?_⟩
  rw [hl,mul_min,show p*(3^(k+1)*u)=t*g by unfold t;rw [hu];ring]
  exact ⟨min_le_min le_rfl ((Nat.le_mul_of_pos_left f hp').trans (Nat.le_mul_of_pos_left _ hp')),
    (min_le_left _ _).trans (le_max_left _ _)⟩

lemma tw_move_all {d k n : ℕ} (r : TmRow k n)
    (hd : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M)
    (j : Fin n) (hj : d<r.x j) : ∃ l, r.x j ≤ d*r.x l ∧ d*r.x l ≤ r.y j := by
  rcases hd with rfl|⟨hp,hp'⟩
  · let t := 3^(k+1)
    let f := (r.e j).val.1
    let g := (r.e j).val.2
    have ht : 0<t := by unfold t;positivity
    have hg : 1<g := (Nat.mul_lt_mul_left ht).mp (by rw [mul_one]; exact hj.trans_le (min_le_left _ _))
    obtain ⟨l,hl⟩ := th_row_index (g:=f) r hg ((mul_comm g f).trans (tm_row_props r j).2.2)
    refine ⟨l,?_⟩
    change min (t*g) f ≤ t*r.x l ∧ t*r.x l ≤ max (t*g) f
    rw [hl,mul_min]
    have h : f≤t*(3^(k+1)*f) :=
      (Nat.le_mul_of_pos_left _ ht).trans (Nat.le_mul_of_pos_left _ ht)
    exact ⟨le_min ((min_le_right _ _).trans h) (min_le_left _ _),
      (min_le_right _ _).trans (le_max_left _ _)⟩
  exact th_move r hp hp' j hj

lemma tw_low {k n d : ℕ} (r : TmRow k n)
    (hd : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M) : ∃ j, r.x j≤d := by
  rcases hd with rfl|⟨hp,g,hg⟩
  · obtain ⟨j,hj⟩ := th_row_index (g:=1) r r.large (mul_one _)
    exact ⟨j,by rw [hj,mul_one];exact min_le_left _ _⟩
  obtain ⟨j,hj⟩ := th_row_index r hp.one_lt hg.symm
  exact ⟨j,by rw [hj];exact min_le_right _ _⟩

end
end A268298

namespace A268298
noncomputable section

section
open Filter Topology
namespace Pure

open Real


open Stirling
def E (n k : ℕ) := log (stirlingSeq n) - log (stirlingSeq k) -
  log (stirlingSeq (n-k)) - log (1+((n-k:ℕ):ℝ)⁻¹) - log 2/2

lemma exact_stirling {n k : ℕ} (hk : 0<k) (hn : k<n) :
    log (n.choose (k-1)) = binEntropy k n +
      (log (k:ℝ)+log (n:ℝ)-3*log ((n-k:ℕ):ℝ))/2 + E n k := by
  have h0 := hk.trans hn
  have h1 : 0<n-k := Nat.sub_pos_of_lt hn
  have h2 := Nat.choose_mul_factorial_mul_factorial hn.le
  have h3 := Nat.choose_succ_right_eq n (k-1)
  rw [Nat.sub_add_cancel hk,show n-(k-1)=n-k+1 by omega] at h3
  have hk' : 0<n.choose k := Nat.choose_pos hn.le
  have hk'' : 0<n.choose (k-1) := Nat.choose_pos (by omega)
  have he := congrArg (fun x : ℕ => log (x:ℝ)) h2
  have he' := congrArg (fun x : ℕ => log (x:ℝ)) h3
  simp only [Nat.cast_mul, Nat.cast_add,Nat.cast_one] at he he'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at he he'
  have hu : log (1+((n-k:ℕ):ℝ)⁻¹) = log (((n-k:ℕ):ℝ)+1) - log ((n-k:ℕ):ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity),add_div,div_self (by positivity),one_div]
  unfold E binEntropy
  rw [hu,log_stirlingSeq_formula,log_stirlingSeq_formula,log_stirlingSeq_formula]
  rw [Nat.cast_sub hn.le] at he' ⊢
  have hd : 0<(n:ℝ)-k := sub_pos.mpr (by exact_mod_cast hn)
  simp only [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (n:ℝ)≠0),
    Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (k:ℝ)≠0),
    Real.log_mul (by norm_num : (2:ℝ)≠0) hd.ne',
    Real.log_div (by positivity : (n:ℝ)≠0) (Real.exp_pos 1).ne',
    Real.log_div (by positivity : (k:ℝ)≠0) (Real.exp_pos 1).ne',
    Real.log_div hd.ne' (Real.exp_pos 1).ne']
  linarith only [he,he']

lemma tend_E {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun i => n i-k i) atTop atTop) :
    Tendsto (fun i => E (n i) (k i)) atTop (𝓝 (-log (√π) - log 2/2)) := by
  have h := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h1 := (tendsto_natCast_atTop_atTop.comp hd :
    Tendsto (fun i => ((n i-k i:ℕ):ℝ)) atTop atTop).inv_tendsto_atTop
  have h2 := ((tendsto_const_nhds (x:=(1:ℝ))).add h1).log (by norm_num)
  simpa only [E,Pi.inv_apply,Function.comp_def,sub_self,zero_sub,add_zero,Real.log_one,sub_zero]
    using ((((h.comp hn).sub (h.comp hk)).sub (h.comp hd)).sub h2).sub_const (log 2/2)
end Pure
end

section
open Filter Topology
namespace Profile

open Real A268298.Pure


lemma nonzero_aux {h g : ℕ} (hg : 0<g) (hh : g<h) (hc : h.Coprime g) :
    bellSlope ((h:ℝ)/g) ≠ 0 := by
  intro he
  have h0 := hg.trans hh
  have hd := Nat.sub_pos_of_lt hh
  rw [bellSlope,div_sub_one (by positivity),Real.log_div (sub_pos.mpr
    (by exact_mod_cast hh : (g:ℝ)<h)).ne' (by positivity),Real.log_div (by positivity)
    (by positivity)] at he
  field_simp at he
  have he' : (h-g)^(h+g)=h^h*g^g := by
    suffices ht : (((h-g:ℕ):ℝ))^(h+g)=(h:ℝ)^h*g^g by exact_mod_cast ht
    apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
      (by exact Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,
      Nat.cast_add,Nat.cast_sub hh.le]
    linarith only [he]
  have h1 : h ∣ (h-g)^(h+g) := he'.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self h h0.ne') _
  have h2 : h.Coprime (h-g) := by
    rw [Nat.coprime_self_sub_right hh.le]
    exact hc
  have h3 := (h2.pow_right (h+g)).eq_one_of_dvd h1
  omega


lemma nonzero {h g : ℕ} (hg : 0<g) (hh : 1<(h:ℝ)/g) :
    bellSlope ((h:ℝ)/g) ≠ 0 := by
  have hj := Nat.gcd_pos_of_pos_right h hg
  have hh' : g<h := by exact_mod_cast (one_lt_div (Nat.cast_pos.mpr hg)).mp hh
  have h0 := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_right h g)) hj
  have h1 : g/h.gcd g < h/h.gcd g := by
    apply (Nat.mul_lt_mul_right hj).mp
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right h g),Nat.div_mul_cancel (Nat.gcd_dvd_left h g)]
  have h2 := nonzero_aux h0 h1 (Nat.coprime_div_gcd_div_gcd hj)
  rwa [Nat.cast_div (Nat.gcd_dvd_left h g) (by positivity),
    Nat.cast_div (Nat.gcd_dvd_right h g) (by positivity),div_div_div_cancel_right₀
      (by positivity : (h.gcd g:ℝ)≠0)] at h2
end Profile
end

section
open Filter Topology
namespace Shapes

open Real A268298.Pure


variable {k m : ℕ} (w : TmRow k m)

lemma factor_lt (i : Fin m) : w.x i < w.y i := by
  obtain ⟨h1,h2,h3⟩ := tm_row_props w i
  have h4 : 3 ∣ 3^(k+1)*(w.e i).val.2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h5 : 3^(k+1)*(w.e i).val.2 ≠ (w.e i).val.1 :=
    fun he => w.free (h3 ▸ dvd_mul_of_dvd_left (he ▸ h4) _)
  rcases lt_or_gt_of_ne h5 with h|h
  · exact (min_le_left _ _).trans_lt (h.trans_le (le_max_right _ _))
  · exact (min_le_right _ _).trans_lt (h.trans_le (le_max_left _ _))

lemma low_bound (i : Fin m) : |w.W i| ≤ 2*(mag (3^(k+1)*w.M) (w.x i):ℤ) := by
  obtain ⟨h1,h2,h3⟩ := tm_row_props w i
  have h4 : 3 ∣ 3^(k+1)*(w.e i).val.2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have h5 : 3^(k+1)*(w.e i).val.2 ≠ (w.e i).val.1 :=
    fun he => w.free (h3 ▸ dvd_mul_of_dvd_left (he ▸ h4) _)
  unfold TmRow.W G
  rw [if_neg h2.ne',if_neg h1.ne',sub_zero,add_zero]
  exact (mag_unequal (Nat.zero_lt_of_lt h1) (Nat.zero_lt_of_lt h2)
    (by rw [mul_assoc _ (w.e i).val.2,mul_comm (w.e i).val.2,h3] : 3^(k+1)*w.M=3^(k+1)*(w.e i).val.2*(w.e i).val.1) h5).2.2.2.2

lemma tail {d P : ℕ} (hd : 0<d) (he : 3^(k+1)*w.M=P) (hp : 9*d^2 ≤ P)
    (S : Finset (Fin m)) (hs : ∀ i ∈ S, w.x i < d) :
    ∑ i ∈ S, |(w.W i:ℝ)| ≤ 2*(mag P d:ℝ) := by
  have h (i : Fin m) : |(w.W i:ℝ)| ≤ 2*(mag P (w.x i):ℝ) := by
    rw [← he]
    exact_mod_cast low_bound w i
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  gcongr
  rw [← sum_image (tm_row_inj w).injOn]
  refine (sum_le_sum_of_subset ?_).trans (mag_total hd hp).le
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  exact mem_Ico.mpr ⟨Nat.zero_lt_of_lt (lt_min (tm_row_props w i).1
    (tm_row_props w i).2.1),hs i hi⟩
end Shapes
end

section
open Filter Topology
namespace Cluster


def den (N m K j : ℕ) := (N.choose m * (N-m).lcmUpto)*(K.choose j * (K-j).lcmUpto)

lemma den_pos {N m K j : ℕ} (hm : m ≤ N) (hj : j ≤ K) : 0<den N m K j :=
  Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hm) (Nat.lcmUpto_pos _))
    (Nat.mul_pos (Nat.choose_pos hj) (Nat.lcmUpto_pos _))

lemma den_left {N n m : ℕ} (h1 : m≤n) (h2 : n≤N) :
    N.choose n ∣ N.choose m*(N-m).lcmUpto := by
  have h := Chebyshev.choose_dvd_lcmUpto (Nat.sub_le_sub_right h2 m)
  refine dvd_trans ?_ (mul_dvd_mul_left (N.choose m) h)
  rw [← Nat.choose_mul h1]
  exact dvd_mul_right _ _

lemma den_right {K k j : ℕ} (h1 : j≤k) (h2 : k≤K) :
    k.choose j ∣ K.choose j*(K-j).lcmUpto := by
  have h := Chebyshev.choose_dvd_lcmUpto (Nat.sub_le_sub_right h2 j)
  refine dvd_trans ?_ (mul_dvd_mul_left (K.choose j) h)
  rw [← Nat.choose_mul h1]
  exact dvd_mul_left _ _

lemma den_dvd {N n m K k j : ℕ} (h1 : m≤n) (h2 : n≤N) (h3 : j≤k) (h4 : k≤K)
    (h5 : k≤n) : N.choose j ∣ n.choose k*den N m K j := by
  refine dvd_trans ?_ (mul_dvd_mul_left (n.choose k)
    (mul_dvd_mul (den_left h1 h2) (den_right h3 h4)))
  rw [mul_comm (N.choose n),← mul_assoc,Nat.choose_mul h3,mul_right_comm,
    mul_comm (n.choose j),Nat.choose_mul (h3.trans h5)]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma choose_le {N n K k j : ℕ} (h2 : n≤N) (h3 : j≤k) (h4 : k≤K) (h5 : K≤N)
    (h6 : 2*(K-j)≤N-j) : n.choose k ≤ N.choose j * (N-j).choose (K-j) := by
  refine (Nat.choose_le_choose k h2).trans ((Nat.le_mul_of_pos_right _
    (Nat.choose_pos h3)).trans ?_)
  rw [Nat.choose_mul h3]
  have aux (x y : ℕ) (h : x≤y) (hl : 2*y≤N-j) : (N-j).choose x ≤ (N-j).choose y := by
    induction y,h using Nat.le_induction with
    | base => rfl
    | succ y _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact Nat.mul_le_mul_left _ (aux _ _ (Nat.sub_le_sub_right h4 _) h6)
end Cluster
end

section
open Filter Topology
namespace Cluster


variable {q n k : ℕ → ℕ} {a b : ℝ}

lemma thin_q (hq : Tendsto q atTop atTop) : TfThin q (fun i => (q i:ℤ)) := by
  apply tf_thin_poly hq (r:=1) (B:=1)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hq.eventually (eventually_gt_atTop 0)] with i hi
  simp [abs_of_nonneg,div_self,hi.ne']

lemma thin_lcm (hq : Tendsto q atTop atTop) (hk : TmLim q k 0) :
    TfThin q (fun i => ((k i).lcmUpto:ℤ)) := by
  intro ε he
  unfold TmLim at hk
  have h1 := hk.mul_const (Real.log 4)
  rw [zero_mul] at h1
  filter_upwards [h1.eventually (gt_mem_nhds he),hq.eventually
    (eventually_gt_atTop 0)] with i hi hq'
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  refine (Nat.cast_le.mpr (lcm_four (k i))).trans ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.exp_log (by positivity : 0<(4:ℝ)^k i),
    Real.log_pow,Real.exp_le_exp]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (Nat.cast_pos.mpr hq')] at hi
  exact hi.le

lemma thin_choose (hq : Tendsto q atTop atTop) (ha : 0<a) (hn : TmLim q n a)
    (hk : TmLim q k 0) (he : ∀ᶠ i in atTop, k i≤n i) :
    TfThin q (fun i => ((n i).choose (k i):ℤ)) := by
  have h := tm_lim_sub hn hk he
  rw [sub_zero] at h
  refine tf_thin_congr (tm_thin_close hq ha hn h) ?_
  filter_upwards [he] with i hi
  rw [Nat.choose_symm hi]
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma common {ι : Type} (S : Finset ι) (y k : ι → ℕ) (w : ι → ℤ) {N m K j q : ℕ}
    (hc : S.card ≤ q) (h0 : m ≤ N) (h1 : j ≤ K) (h2 : K ≤ m) (h3 : 2*(K-j) ≤ N-j)
    (h : ∀ i∈S, m ≤ y i ∧ y i ≤ N ∧ j ≤ k i ∧ k i ≤ K ∧ |w i|=((y i).choose (k i):ℤ)) :
    ∃ b : ℤ, (∑ i∈S, w i)*den N m K j=N.choose j*b ∧
      |b|  ≤  (q:ℤ)*den N m K j*(N-j).choose (K-j) := by
  have hd : (N.choose j:ℤ) ∣ (∑ i∈S, w i)*den N m K j := by
    rw [sum_mul]
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨h4,h5,h6,h7,h8⟩ := h i hi
    rw [← dvd_abs,abs_mul,h8,abs_of_nonneg (by positivity : 0 ≤ (den N m K j:ℤ))]
    exact_mod_cast den_dvd h4 h5 h6 h7 (by omega)
  obtain ⟨b,hb⟩ := hd
  refine ⟨b,hb,?_⟩
  apply (mul_le_mul_iff_right₀ (Int.natCast_pos.mpr (Nat.choose_pos
    (by omega : j ≤ N)))).mp
  rw [← abs_of_pos (Int.natCast_pos.mpr (Nat.choose_pos (by omega : j ≤ N))),
    ← abs_mul,← hb,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (den N m K j:ℤ)),
    abs_of_nonneg (by positivity : 0 ≤ (N.choose j:ℤ))]
  have hu : |∑ i∈S,w i|  ≤  (q:ℤ)*(N.choose j*(N-j).choose (K-j)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have he (i : ι) (hi : i∈S) : |w i|  ≤  (N.choose j:ℤ)*(N-j).choose (K-j) := by
      obtain ⟨h4,h5,h6,h7,h8⟩ := h i hi
      rw [h8]
      exact_mod_cast choose_le h5 h6 h7 (by omega) h3
    refine (sum_le_sum he).trans ?_
    rw [sum_const,nsmul_eq_mul]
    gcongr
  exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring)
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma ratio {q N m K j : ℕ → ℕ} {v : ℕ → ℤ} {a b : ℝ}
    (hq : Tendsto q atTop atTop) (ha : 0<a) (hb : a<b)
    (hN : TmLim q N b) (hm : TmLim q m b) (hK : TmLim q K a) (hj : TmLim q j a)
    (hh : ∀ i, m i≤N i ∧ j i≤K i)
    (hp : ∀ᶠ i in atTop, ∃ u : ℤ, v i*den (N i) (m i) (K i) (j i)=(N i).choose (j i)*u ∧
      |u| ≤ (q i:ℤ)*den (N i) (m i) (K i) (j i)*(N i-j i).choose (K i-j i)) :
    TmRatio q v (fun i => ((N i).choose (j i):ℤ)) := by
  let D := fun i => (den (N i) (m i) (K i) (j i):ℤ)
  have h1 := tm_lim_sub hN hm (Eventually.of_forall fun i => (hh i).1)
  have h2 := tm_lim_sub hK hj (Eventually.of_forall fun i => (hh i).2)
  rw [sub_self] at h1 h2
  have hd : TfThin q D := by
    unfold D den
    simp only [Nat.cast_mul]
    exact tm_thin_mul (tm_thin_mul (tm_thin_close hq (ha.trans hb) hN hm) (thin_lcm hq h1))
      (tm_thin_mul (tm_thin_close hq ha hK hj) (thin_lcm hq h2))
  have he : ∀ᶠ i in atTop, K i≤N i := by
    unfold TmLim at hN hK
    filter_upwards [hK.eventually_lt hN hb,hq.eventually (eventually_gt_atTop 0)] with i hi hq'
    exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity : 0<(q i:ℝ))).mp hi).le
  have h3 := tm_lim_sub hN hj (he.mono fun i hi => (hh i).2.trans hi)
  have h4 := thin_choose hq (sub_pos.mpr hb) h3 h2 (he.mono fun i hi => Nat.sub_le_sub_right hi _)
  classical
  let R := fun i (u : ℤ) => v i*D i=(N i).choose (j i)*u ∧
      |u| ≤ (q i:ℤ)*D i*(N i-j i).choose (K i-j i)
  let u := fun i => if h : ∃ x, R i x then h.choose else 0
  have hu : ∀ᶠ i in atTop, R i (u i) := by
    filter_upwards [hp] with i hi
    unfold u
    rw [dif_pos (show ∃ x, R i x from hi)]
    exact hi.choose_spec
  refine ⟨D,u,hd,tm_thin_le (tm_thin_mul (tm_thin_mul (thin_q hq) hd) h4) ?_,?_⟩
  · filter_upwards [hu] with i hi
    exact hi.2.trans (le_abs_self _)
  filter_upwards [hu] with i hi
  exact ⟨(Int.natCast_pos.mpr (den_pos (hh i).1 (hh i).2)).ne',hi.1⟩
end Cluster
end

section
open Filter Topology
namespace Cluster


def Box (d D e E : ℝ) := ∃ i j : ℤ, i<e ∧ E< i+1 ∧ j<d ∧ D<j+1 ∧ E-i<d-j

lemma box_open {α : Type} {l : Filter α} {d D e E : α → ℝ} {a b : ℝ}
    (hd : Tendsto d l (𝓝 a)) (hD : Tendsto D l (𝓝 a))
    (he : Tendsto e l (𝓝 b)) (hE : Tendsto E l (𝓝 b)) (h : tmCarry a b) :
    ∀ᶠ z in l, Box (d z) (D z) (e z) (E z) := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  filter_upwards [he.eventually (lt_mem_nhds h1),hE.eventually (gt_mem_nhds h2),
    hd.eventually (lt_mem_nhds h3),hD.eventually (gt_mem_nhds h4),
    (hE.sub_const (i:ℝ)).eventually_lt (hd.sub_const (j:ℝ)) h5] with z h1 h2 h3 h4 h5
  exact ⟨i,j,h1,h2,h3,h4,h5⟩

lemma box_mod {d D e E x y ℓ : ℕ} (hp : ℓ.Prime)
    (h : Box ((d:ℝ)/ℓ) ((D:ℝ)/ℓ) ((e:ℝ)/ℓ) ((E:ℝ)/ℓ))
    (hx : d≤x ∧ x≤D) (hy : e≤y ∧ y≤E) : y%ℓ<x%ℓ := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  have h0 := hp.pos
  have h6 : (d:ℝ)/ℓ ≤ x/ℓ := by gcongr;exact hx.1
  have h7 : (x:ℝ)/ℓ ≤ D/ℓ := by gcongr;exact hx.2
  have h8 : (e:ℝ)/ℓ ≤ y/ℓ := by gcongr;exact hy.1
  have h9 : (y:ℝ)/ℓ ≤ E/ℓ := by gcongr;exact hy.2
  exact tm_carry_mod h0 ⟨i,j,h1.trans_le h8,h9.trans_lt h2,h3.trans_le h6,h7.trans_lt h4,
    by linarith only [h5,h9,h6]⟩

lemma interval {ι : Type} [Fintype ι] (S : Finset ι) (a b : ι → ℝ)
    (d D e E : ι → ℕ → ℕ) {q : ℕ → ℕ} (hq : Tendsto q atTop atTop)
    (hd : ∀ j ∈ S, TmLim q (d j) (a j)) (hD : ∀ j ∈ S, TmLim q (D j) (a j))
    (he : ∀ j ∈ S, TmLim q (e j) (b j)) (hE : ∀ j ∈ S, TmLim q (E j) (b j))
    {h : ℝ} (hh : -1<h) (h0 : ∀ j ∈ S, tmCarry (a j*h) (b j*h)) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (q i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((q i:ℝ)/u) → ∀ j ∈ S,
      Box ((d j i:ℝ)/ℓ) ((D j i:ℝ)/ℓ) ((e j i:ℝ)/ℓ) ((E j i:ℝ)/ℓ) := by
  obtain ⟨u,hu,hh⟩ := tm_shift S a b hh h0
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 u
  have hf : Tendsto Prod.fst l atTop := tendsto_fst
  have hg : Tendsto Prod.snd l (𝓝 u) := tendsto_snd
  have hw : ∀ᶠ z in l, ∀ j ∈ S,
      Box (((d j z.1:ℝ)/q z.1)*z.2) (((D j z.1:ℝ)/q z.1)*z.2)
        (((e j z.1:ℝ)/q z.1)*z.2) (((E j z.1:ℝ)/q z.1)*z.2) := by
    rw [eventually_all_finset]
    intro j hj
    unfold TmLim at hd hD he hE
    exact box_open (((hd j hj).comp hf).mul hg) (((hD j hj).comp hf).mul hg)
      (((he j hj).comp hf).mul hg) (((hE j hj).comp hf).mul hg) (hh j hj)
  obtain ⟨_,ha,_,hb,hf'⟩ := eventually_prod_iff.mp hw
  obtain ⟨δ,hδ,hd'⟩ := Metric.eventually_nhds_iff.mp hb
  refine ⟨u,δ/u,hu,by positivity,?_⟩
  filter_upwards [ha,hq.eventually (eventually_gt_atTop 0)] with i hi hi' ℓ hl hx hy j hj
  have hz : 0<(q i:ℝ) := by positivity
  have hk := hf' hi (hd' (tf_dist hu hδ hz hx hy)) j hj
  simpa only [div_mul_div_cancel₀ hz.ne'] using hk
end Cluster
end

section
open Filter Topology
namespace Cluster


structure Row (m : ℕ) where
  k : ℕ
  n : ℕ
  r : TmRow k n
  tag : Fin n → Fin m
  onto : Function.Surjective tag

namespace Row
variable {m : ℕ} (w : Row m)

def fiber (b : Fin m) := univ.filter fun j => w.tag j=b
def part (b : Fin m) := ∑ j ∈ w.fiber b, w.r.W j

lemma mem {b : Fin m} {i : Fin w.n} : i ∈ w.fiber b ↔ w.tag i=b := by simp [fiber]

lemma nonempty (b : Fin m) : (w.fiber b).Nonempty := by
  obtain ⟨i,hi⟩ := w.onto b
  exact ⟨i,(w.mem).mpr hi⟩

lemma total : ∑ b, w.part b=0 := by
  rw [← tm_row_sum w.r]
  exact sum_fiberwise _ w.tag _

lemma card (b : Fin m) : (w.fiber b).card ≤ w.r.Q := by
  have h : (w.fiber b).image w.r.x ⊆ Icc 1 w.r.Q := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.zero_lt_of_lt (lt_min (tm_row_props _ _).1 (tm_row_props _ _).2.1),tm_row_q _ _⟩
  have ht := card_le_card h
  rw [card_image_of_injOn (tm_row_inj _).injOn,Nat.card_Icc] at ht
  omega

def low (b : Fin m) := ((w.fiber b).exists_min_image w.r.x (w.nonempty b)).choose
def high (b : Fin m) := ((w.fiber b).exists_max_image w.r.x (w.nonempty b)).choose

lemma lo (b : Fin m) : w.low b ∈ w.fiber b ∧ ∀ i ∈ w.fiber b, w.r.x (w.low b) ≤ w.r.x i :=
  (exists_min_image _ _ (w.nonempty b)).choose_spec
lemma hi (b : Fin m) : w.high b ∈ w.fiber b ∧ ∀ i ∈ w.fiber b, w.r.x i ≤ w.r.x (w.high b) :=
  (exists_max_image _ _ (w.nonempty b)).choose_spec

lemma y_rev (i j : Fin w.n) (h : w.r.x i ≤ w.r.x j) : w.r.y j ≤ w.r.y i := by
  apply (Nat.mul_le_mul_left_iff (show 0<w.r.x i from Nat.zero_lt_of_lt
    (lt_min (tm_row_props w.r i).1 (tm_row_props w.r i).2.1))).mp
  exact (Nat.mul_le_mul_right _ h).trans_eq ((tm_row_factor _ j).symm.trans (tm_row_factor _ i))

def j (b : Fin m) := w.r.x (w.low b)-1
def K (b : Fin m) := w.r.x (w.high b)-1
def N (b : Fin m) := w.r.y (w.low b)
def M (b : Fin m) := w.r.y (w.high b)

lemma bounds {b : Fin m} {i : Fin w.n} (hi : i ∈ w.fiber b) :
    w.M b ≤ w.r.y i ∧ w.r.y i ≤ w.N b ∧ w.j b ≤ w.r.x i-1 ∧ w.r.x i-1 ≤ w.K b :=
  ⟨w.y_rev _ _ ((w.hi b).2 _ hi),w.y_rev _ _ ((w.lo b).2 _ hi),
    Nat.sub_le_sub_right ((w.lo b).2 _ hi) _,Nat.sub_le_sub_right ((w.hi b).2 _ hi) _⟩

end Row

structure Track {m : ℕ} (w : ℕ → Row m) (a : Fin m → ℝ) : Prop where
  top : Tendsto (fun i => (w i).r.Q) atTop atTop
  range : ∀ b, a b ∈ Set.Icc 0 1
  lim : ∀ b, ∀ j : (i : ℕ) → Fin (w i).n, (∀ i, j i∈(w i).fiber b) →
    TmLim (fun i => (w i).r.Q) (fun i => (w i).r.x (j i)) (a b)
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


abbrev Q (w : ℕ → Row m) (i : ℕ) := (w i).r.Q

lemma y (hb : 0<a b) (j : (i : ℕ) → Fin (w i).n) (hj : ∀ i, j i∈(w i).fiber b) :
    TmLim (Q w) (fun i => (w i).r.y (j i)) (1/a b) := by
  have hh : Tendsto (fun i => ((3^((w i).k+1)*(w i).r.M:ℕ):ℝ)/((Q w i:ℝ)^2))
      atTop (𝓝 1) := tm_root_limit (fun _ => rfl) t.top
  refine (hh.div (t.lim b j hj) hb.ne').congr' ?_
  filter_upwards with i
  have hq := tm_row_pos (w i).r
  have hx : 0<(w i).r.x (j i) := Nat.zero_lt_of_lt (lt_min (tm_row_props _ _).1 (tm_row_props _ _).2.1)
  simp only [Q,Pi.div_apply]
  rw [tm_row_factor (w i).r (j i),Nat.cast_mul]
  field_simp

lemma k (j : (i : ℕ) → Fin (w i).n) (hj : ∀ i, j i∈(w i).fiber b) :
    TmLim (Q w) (fun i => (w i).r.x (j i)-1) (a b) := by
  have h : TmLim (Q w) (fun _ => 1) 0 := by
    simp only [TmLim,Nat.cast_one,one_div]
    exact (tendsto_natCast_atTop_atTop.comp t.top :
      Tendsto (fun i => (Q w i:ℝ)) atTop atTop).inv_tendsto_atTop
  simpa only [sub_zero] using tm_lim_sub (t.lim b j hj) h
    (Eventually.of_forall fun i => (lt_min (tm_row_props (w i).r (j i)).1
      (tm_row_props (w i).r (j i)).2.1).le)

lemma N (hb : 0<a b) : TmLim (Q w) (fun i => (w i).N b) (1/a b) :=
  t.y hb (fun i => (w i).low b) fun i => ((w i).lo b).1
lemma M (hb : 0<a b) : TmLim (Q w) (fun i => (w i).M b) (1/a b) :=
  t.y hb (fun i => (w i).high b) fun i => ((w i).hi b).1
lemma K (b : Fin m) : TmLim (Q w) (fun i => (w i).K b) (a b) :=
  t.k (fun i => (w i).high b) fun i => ((w i).hi b).1
lemma J (b : Fin m) : TmLim (Q w) (fun i => (w i).j b) (a b) :=
  t.k (fun i => (w i).low b) fun i => ((w i).lo b).1
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


def Inside (a : Fin m → ℝ) (b : Fin m) := 0<a b ∧ a b<1

lemma sizes (h : Inside a b) : ∀ᶠ i in atTop, (w i).K b+2<(w i).M b ∧
    2*((w i).K b-(w i).j b) ≤ (w i).N b-(w i).j b := by
  have h1 := t.K b
  have h2 := t.J b
  have h3 := t.M h.1
  have h4 := t.N h.1
  unfold TmLim at h1 h2 h3 h4
  have h5 := (tendsto_natCast_atTop_atTop.comp t.top :
    Tendsto (fun i => (Q w i:ℝ)) atTop atTop).inv_tendsto_atTop
  have h6 := tm_gap_real h.1 h.2
  filter_upwards [(h1.add (h5.const_mul 2)).eventually_lt h3 (by linarith),
    (h1.const_mul 2).eventually_lt (h4.add h2) (by linarith)] with i hi hi'
  have hq : 0<Q w i := tm_row_pos _
  rw [Pi.inv_apply,Function.comp_apply,← div_eq_mul_inv,← add_div,div_lt_div_iff_of_pos_right (by positivity)] at hi
  rw [← mul_div_assoc,← add_div,div_lt_div_iff_of_pos_right (by positivity)] at hi'
  have ha : (w i).K b+2<(w i).M b := by exact_mod_cast hi
  have hb : 2*(w i).K b<(w i).N b+(w i).j b := by exact_mod_cast hi'
  exact ⟨ha,by omega⟩

lemma coef (h : Inside a b) :
    ∀ᶠ i in atTop, ∀ j∈(w i).fiber b, |(w i).r.W j|=
      (((w i).r.y j).choose ((w i).r.x j-1):ℤ) := by
  filter_upwards [t.sizes h] with i hi j hj
  have h1 := (w i).bounds hj
  exact tmG_exact (tm_row_props _ _).1 (tm_row_props _ _).2.1
    (show (w i).r.x j+1<(w i).r.y j by omega)

lemma common_ratio (h : Inside a b) :
    TmRatio (Q w) (fun i => (w i).part b)
      (fun i => (((w i).N b).choose ((w i).j b):ℤ)) := by
  have hl (i : ℕ) : (w i).M b ≤ (w i).N b ∧ (w i).j b ≤ (w i).K b :=
    ⟨((w i).bounds ((w i).lo b).1).1,((w i).bounds ((w i).hi b).1).2.2.1⟩
  refine ratio t.top h.1 (tm_gap_real h.1 h.2) (t.N h.1) (t.M h.1) (t.K b)
    (t.J b) hl ?_
  filter_upwards [t.sizes h,t.coef h] with i hi hc
  exact common _ (w i).r.y (fun j => (w i).r.x j-1) (w i).r.W ((w i).card b)
    (hl i).1 (hl i).2 (by omega) hi.2 fun j hj =>
      ⟨((w i).bounds hj).1,((w i).bounds hj).2.1,((w i).bounds hj).2.2.1,
        ((w i).bounds hj).2.2.2,hc j hj⟩
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma small (i : ℕ) : 3^((w i).k+1)*(w i).r.M ≤ 4*(Q w i)^2 := by
  have h1 : 0<Q w i := tm_row_pos _
  have h2 : 3^((w i).k+1)*(w i).r.M < (Q w i+1)*(Q w i+1) := Nat.lt_succ_sqrt _
  nlinarith

lemma end_bin (hb : a b=0 ∨ a b=1) (j : (i : ℕ) → Fin (w i).n)
    (hj : ∀ i, j i∈(w i).fiber b) :
    TfThin (Q w) (fun i => (((w i).r.y (j i)).choose ((w i).r.x (j i)-1):ℤ)) := by
  have hk := t.k j hj
  rcases hb with hb|hb
  · rw [hb] at hk
    refine tm_thin_small t.top ?_ hk
    filter_upwards with i
    have h1 : 1<(w i).r.x (j i) := lt_min (tm_row_props _ _).1 (tm_row_props _ _).2.1
    have h2 := Shapes.factor_lt (w i).r (j i)
    refine ⟨by omega,by omega,?_⟩
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans
      ((mul_comm _ _).le.trans ((tm_row_factor _ _).symm.le.trans (t.small i)))
  have hy := t.y (by rw [hb];norm_num : 0<a b) j hj
  rw [hb,div_one] at hy
  rw [hb] at hk
  exact tm_thin_close t.top one_pos hy hk

lemma end_part (hb : a b=0 ∨ a b=1) : TfThin (Q w) (fun i => (w i).part b) := by
  choose j hj hmax using fun i =>
    ((w i).fiber b).exists_max_image (fun l => |(w i).r.W l|) ((w i).nonempty b)
  have h0 : TfThin (Q w) (fun i => (w i).r.W (j i)) := by
    apply tm_thin_le (tf_thin_add t.top (t.end_bin hb j hj) (tm_thin_one _))
    filter_upwards with i
    exact (tmG_bound (tm_row_props (w i).r (j i)).1 (tm_row_props (w i).r (j i)).2.1).trans
      (le_abs_self _)
  apply tm_thin_le (tm_thin_mul (thin_q t.top) h0)
  filter_upwards with i
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (hmax i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(Q w i:ℤ))]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (w i).card b) (abs_nonneg _)
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


def core (a : Fin m → ℝ) := univ.filter fun b => 0<a b ∧ a b<1

omit t in
lemma mem {b : Fin m} : b ∈ core a ↔ Inside a b := by simp [core,Inside]

omit t in
lemma divides {i ℓ : ℕ} (hl : ℓ.Prime)
    (hw : ∀ j∈(w i).fiber b, |(w i).r.W j|=
      (((w i).r.y j).choose ((w i).r.x j-1):ℤ))
    (h : Box (((w i).j b:ℝ)/ℓ) (((w i).K b:ℝ)/ℓ)
      (((w i).M b:ℝ)/ℓ) (((w i).N b:ℝ)/ℓ)) : (ℓ:ℤ) ∣ (w i).part b := by
  apply Finset.dvd_sum
  intro j hj
  rw [← dvd_abs,hw j hj]
  have hh := (w i).bounds hj
  exact_mod_cast ta_lucas hl (box_mod hl h hh.2.2 ⟨hh.1,hh.2.1⟩)

lemma coefficients : ∀ᶠ i in atTop, ∀ b∈core a, ∀ j∈(w i).fiber b, |(w i).r.W j|=
    (((w i).r.y j).choose ((w i).r.x j-1):ℤ) :=
  (eventually_all_finset _).mpr fun _ hb => t.coef (mem.mp hb)

lemma inside_thin : TfThin (Q w) (fun i => ∑ b∈core a, (w i).part b) := by
  let R := univ \ core a
  have h : TfThin (Q w) (fun i => ∑ b∈R, (w i).part b) := by
    apply tm_thin_sum t.top R (fun b i => (w i).part b)
    intro b hb
    apply t.end_part
    have hh := (mem_sdiff.mp hb).2
    have h' := t.range b
    simp only [core,mem_filter,mem_univ,true_and] at hh
    exact or_iff_not_imp_left.mpr fun he =>
      le_antisymm h'.2 (le_of_not_gt fun h => hh ⟨h'.1.lt_of_ne (Ne.symm he),h⟩)
  refine tm_thin_le h ?_
  filter_upwards with i
  have h0 : ∑ b∈R,(w i).part b + ∑ b∈core a,(w i).part b=0 :=
    (sum_sdiff (subset_univ _)).trans ((w i).total)
  rw [eq_neg_of_add_eq_zero_right h0,abs_neg]

lemma inside_zero : ∀ᶠ i in atTop, ∑ b ∈ core a, (w i).part b=0 := by
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0<h ∧ h<1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j ∈ core a, h<a j :=
    (eventually_all_finset _).mpr fun j hj =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (mem.mp hj).1)
  obtain ⟨h,⟨hh,hb⟩,hc⟩ := (h0.and h1).exists
  obtain ⟨u,δ,hu,hd,he⟩ := interval (core a) a (fun j => 1/a j)
    (fun j i => (w i).j j) (fun j i => (w i).K j)
    (fun j i => (w i).M j) (fun j i => (w i).N j)
    t.top (fun j _ => t.J j) (fun j _ => t.K j)
    (fun _ hj => t.M (mem.mp hj).1) (fun _ hj => t.N (mem.mp hj).1)
    (by linarith : -1 < -h) (fun j hj => tm_carry_neg hh (hc j hj) (mem.mp hj).2)
  filter_upwards [tm_thin_primes t.top t.inside_thin hu hd,he,t.coefficients] with i hi hi' hc
  exact hi fun ℓ hl hx hy => Finset.dvd_sum fun b hb =>
    divides (w:=w) hl (hc b hb) (hi' ℓ hl hx hy b hb)
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


def least (a : Fin m → ℝ) (b : Fin m) := (core a).filter fun j => a j=a b

lemma split (hb : Inside a b) (hle : ∀ j∈core a, a b≤a j) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (Q w i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((Q w i:ℝ)/u) →
      (w i).j b%ℓ < (w i).N b%ℓ ∧
      ∀ j∈core a \ least a b, (ℓ:ℤ) ∣ (w i).part j := by
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] (a b), a b<h ∧ h<1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb.2))
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] (a b), 1/a b*h-a b*h<1 := by
    have hc : Continuous (fun h : ℝ => 1/a b*h-a b*h) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((hc.tendsto _).eventually (gt_mem_nhds
      (by rw [div_mul_cancel₀ _ hb.1.ne'];nlinarith [hb.1])))
  have h2 : ∀ᶠ h : ℝ in 𝓝[>] (a b), ∀ j∈core a, a j≠a b → h<a j := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : a j=a b
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hf : ∀ᶠ h in 𝓝[>] (a b), h<a j := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      ((hle j hj).lt_of_ne (Ne.symm he)))
    exact hf.mono fun _ h _ => h
  obtain ⟨h,⟨hh,hh'⟩,h3,h4⟩ := (h0.and (h1.and h2)).exists
  let A := fun j => if a j=a b then 1/a j else a j
  let B := fun j => if a j=a b then a j else 1/a j
  let d := fun j => if a j=a b then (fun i => (w i).M j) else fun i => (w i).j j
  let D := fun j => if a j=a b then (fun i => (w i).N j) else fun i => (w i).K j
  let e := fun j => if a j=a b then (fun i => (w i).j j) else fun i => (w i).M j
  let E := fun j => if a j=a b then (fun i => (w i).K j) else fun i => (w i).N j
  have ht (j) (hj : j∈core a) : TmLim (Q w) (d j) (A j) ∧ TmLim (Q w) (D j) (A j) ∧
      TmLim (Q w) (e j) (B j) ∧ TmLim (Q w) (E j) (B j) ∧ tmCarry (A j*(-h)) (B j*(-h)) := by
    have hj' := mem.mp hj
    unfold d D e E A B
    split
    next he =>
      refine ⟨t.M hj'.1,t.N hj'.1,t.J j,t.K j,?_⟩
      rw [he]
      exact tm_negative_flip hb.1 hb.2 hh hh' h3
    next he =>
      exact ⟨t.J j,t.K j,t.M hj'.1,t.N hj'.1,tm_carry_neg (hb.1.trans hh) (h4 j hj he) hj'.2⟩
  obtain ⟨u,δ,hu,hδ,hg⟩ := interval (core a) A B d D e E t.top (fun j hj => (ht j hj).1)
    (fun j hj => (ht j hj).2.1) (fun j hj => (ht j hj).2.2.1) (fun j hj => (ht j hj).2.2.2.1)
    (by linarith : -1 < -h) (fun j hj => (ht j hj).2.2.2.2)
  refine ⟨u,δ,hu,hδ,?_⟩
  filter_upwards [hg,t.coefficients] with i hi hc ℓ hl hx hy
  have h := hi ℓ hl hx hy
  constructor
  · have hf := h b (mem.mpr hb)
    simp only [d,D,e,E,if_true] at hf
    exact box_mod hl hf ⟨((w i).bounds ((w i).lo b).1).1,le_rfl⟩
      ⟨le_rfl,((w i).bounds ((w i).lo b).1).2.2.2⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hn : a j≠a b := fun he => hj' (mem_filter.mpr ⟨hj,he⟩)
  apply divides (w:=w) hl (hc j hj)
  simpa only [d,D,e,E,if_neg hn] using h j hj
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


omit t in
lemma jle (u : Row m) (b : Fin m) : u.j b ≤ u.N b :=
  (Nat.sub_le _ _).trans (Shapes.factor_lt u.r (u.low b)).le

lemma y_bound (hb : 0<a b) {u : ℝ} (hu : 0<u) :
    ∀ᶠ i in atTop, ∀ ℓ : ℕ, (Q w i:ℝ)/u<ℓ → (w i).N b<ℓ^2 := by
  have hi := t.N hb
  unfold TmLim at hi
  filter_upwards [hi.eventually (gt_mem_nhds (lt_add_one _)),
    t.top.eventually (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((1/a b+1)*u^2)))] with i h1 h2 ℓ hl
  have hq : 0<Q w i := tm_row_pos _
  have hq' : (0:ℝ)<Q w i := by positivity
  have h3 : ((w i).N b:ℝ)<((Q w i:ℝ)/u)^2 := by
    rw [div_lt_iff₀ hq'] at h1
    rw [div_pow,lt_div_iff₀ (by positivity)]
    change _ < (Q w i:ℝ) at h2
    linarith only [mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hu),mul_lt_mul_of_pos_right h2 hq']
  exact_mod_cast h3.trans (pow_lt_pow_left₀ hl (by positivity) (by decide : (2:ℕ)≠0))

lemma least_zero (hb : Inside a b) (hle : ∀ j∈core a, a b≤a j) :
    ∀ᶠ i in atTop, ∑ j∈least a b, (w i).part j=0 := by
  have h : TmRatio (Q w) (fun i => ∑ j∈least a b, (w i).part j)
      (fun i => (((w i).N b).choose ((w i).j b):ℤ)) := by
    apply tm_ratio_sum t.top (least a b) (fun j i => (w i).part j)
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    refine tm_ratio_trans (t.common_ratio (mem.mp hj)) ?_
    have hn := t.N (mem.mp hj).1
    have hk := t.J j
    rw [he] at hn hk
    exact tm_ratio_choose t.top hb.1 (tm_gap_real hb.1 hb.2) hn hk (t.N hb.1)
      (t.J b) (Eventually.of_forall fun i => ⟨jle _ _,jle _ _⟩)
  obtain ⟨u,δ,hu,hd,he⟩ := t.split hb hle
  filter_upwards [tm_ratio_primes t.top h hu hd,t.y_bound hb.1 hu,he,t.inside_zero]
    with i h1 h2 h3 h4
  apply h1
  intro ℓ hl hx hy
  obtain ⟨hf,hg⟩ := h3 ℓ hl hx hy
  have h5 : (∑ j∈core a \ least a b, (w i).part j) + ∑ j∈least a b, (w i).part j=0 :=
    (sum_sdiff (filter_subset _ _)).trans h4
  rw [eq_neg_of_add_eq_zero_right h5,dvd_neg]
  exact ⟨Finset.dvd_sum hg,tm_avoid hl (h2 ℓ hx) (jle _ _) hf⟩
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


omit t in
lemma group (u : Row m) (S : Finset (Fin m)) :
    ∑ b∈S, u.part b = ∑ i∈univ.filter (fun i => u.tag i ∈ S), u.r.W i := by
  rw [← sum_fiberwise_of_maps_to (g:=u.tag)
    (show ∀ i∈univ.filter (fun i => u.tag i∈S), u.tag i∈S from
      fun _ hi => (mem_filter.mp hi).2) u.r.W]
  refine sum_congr rfl fun b hb => ?_
  unfold Row.part Row.fiber
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨fun e => ⟨e.symm ▸ hb,e⟩,And.right⟩

lemma low_event (S : Finset (Fin m)) (hs : ∀ b∈S, a b ≤ 1/3) :
    ∀ᶠ i in atTop, ∀ b∈S, ∀ j∈(w i).fiber b, 44*((w i).r.x j)^2 ≤ 5*3^((w i).k+1)*(w i).r.M := by
  refine (eventually_all_finset _).mpr fun b hb => ?_
  have h0 := (t.range b).1
  have h1 := hs b hb
  have h2 : 44*(a b)^2<5 := by nlinarith
  have h3 := t.lim b (fun i => (w i).high b) (fun i => ((w i).hi b).1)
  unfold TmLim at h3
  filter_upwards [((h3.pow 2).const_mul 44).eventually (gt_mem_nhds h2)] with i hi j hj
  have hq := tm_row_pos (w i).r
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hi
  have h4 : 44*((w i).r.x ((w i).high b))^2 ≤ 5*(w i).r.Q^2 := by exact_mod_cast hi.le
  have h5 : (w i).r.Q^2 ≤ 3^((w i).k+1)*(w i).r.M := by rw [sq];exact Nat.sqrt_le _
  rw [mul_assoc 5]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (((w i).hi b).2 j hj) _)).trans
    (h4.trans (Nat.mul_le_mul_left 5 h5))

lemma nonzero (S : Finset (Fin m)) (hne : S.Nonempty) (hs : ∀ b∈S, a b ≤ 1/3) :
    ∀ᶠ i in atTop, ∑ b∈S, (w i).part b≠0 := by
  filter_upwards [t.low_event S hs] with i hi
  rw [group]
  have hh (j) (hj : (w i).tag j∈S) :=
    hi _ hj j ((w i).mem.mpr rfl)
  refine tm_signed_sparse (P:=3^((w i).k+1)*(w i).r.M) _ (w i).r.x _ ?_
    (tm_row_inj _).injOn (fun j _ => Nat.zero_lt_of_lt (lt_min
    (tm_row_props _ _).1 (tm_row_props _ _).2.1)) ?_ ?_
  · obtain ⟨b,hb⟩ := hne
    obtain ⟨j,hj⟩ := (w i).onto b
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj.symm ▸ hb⟩⟩
  · intro j hj;rw [← mul_assoc];exact hh j (mem_filter.mp hj).2
  intro j hj
  have h := hh j (mem_filter.mp hj).2
  rw [mul_assoc 5,tm_row_factor _ j] at h
  have h1 : 1 < (w i).r.x j := lt_min (tm_row_props _ _).1 (tm_row_props _ _).2.1
  have h2 : (w i).r.x j+1 < (w i).r.y j := by nlinarith
  rw [mag_prod (Nat.zero_lt_of_lt h1) (tm_row_factor _ j)]
  exact tmG_exact (tm_row_props _ _).1 (tm_row_props _ _).2.1 h2
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


theorem central (b : Fin m) (hb : 0<a b) : 1/3<a b := by
  by_contra! h
  have hh : b∈core a := mem.mpr ⟨hb,by linarith⟩
  obtain ⟨j,hj,hm⟩ := (core a).exists_min_image a ⟨b,hh⟩
  have h1 := (hm b hh).trans h
  have h2 := t.least_zero (mem.mp hj) hm
  have h3 := t.nonzero (least a j) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    fun c hc => (mem_filter.mp hc).2.le.trans h1
  obtain ⟨_,hz,hn⟩ := (h2.and h3).exists
  exact hn hz

lemma diagonal (h : ∃ b, a b=0) : ∃ b, a b=1 := by
  by_contra! hn
  obtain ⟨b,hb⟩ := h
  let R := univ \ core a
  have h0 : b∈R := mem_sdiff.mpr ⟨mem_univ _,fun he => (mem.mp he).1.ne' hb⟩
  have h1 : ∀ j∈R, a j≤1/3 := by
    intro j hj
    have h2 := (mem_sdiff.mp hj).2
    have h3 := (t.range j).2.lt_of_ne (hn j)
    by_contra! hx
    exact h2 (mem.mpr ⟨by linarith,h3⟩)
  obtain ⟨i,hi,hi'⟩ := ((t.nonzero _ ⟨_,h0⟩ h1).and t.inside_zero).exists
  have he : (∑ b∈R, (w i).part b) + (∑ b∈core a, (w i).part b)=0 :=
    (sum_sdiff (subset_univ _)).trans (w i).total
  exact hi (by omega)

lemma all_lim (b : Fin m) {P : (i : ℕ) → Fin (w i).n → Prop}
    (h : ∀ j : (i : ℕ) → Fin (w i).n, (∀ i, j i∈(w i).fiber b) →
      ∀ᶠ i in atTop, P i (j i)) :
    ∀ᶠ i in atTop, ∀ j ∈ (w i).fiber b, P i j := by
  classical
  have he (i : ℕ) : ∃ j ∈ (w i).fiber b, P i j → ∀ l ∈ (w i).fiber b, P i l := by
    by_cases h0 : ∀ l ∈ (w i).fiber b, P i l
    · exact ⟨_,((w i).lo b).1,fun _ => h0⟩
    push Not at h0
    obtain ⟨j,hj,hj'⟩ := h0
    exact ⟨j,hj,fun h => (hj' h).elim⟩
  choose j hj hj' using he
  exact (h j hj).mono hj'


end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma capture {L : ℝ} (h : ∀ᶠ i in atTop, ∃ j : Fin (w i).n,
    ((w i).r.x j:ℝ)/(Q w i) ≤ L) : ∃ b, a b ≤ L := by
  by_contra! hf
  have hh : ∀ᶠ i in atTop, ∀ b, ∀ j ∈ (w i).fiber b, L<((w i).r.x j:ℝ)/(Q w i) := by
    refine eventually_all.mpr fun b => t.all_lim b fun j hj => ?_
    have hl := t.lim b j hj
    unfold TmLim at hl
    exact hl.eventually (lt_mem_nhds (hf b))
  obtain ⟨i,⟨j,hj⟩,hi⟩ := (h.and hh).exists
  exact hj.not_gt (hi _ j ((w i).mem.mpr rfl))

def mode {m : ℕ} (d : ℕ) (x : Row m) :=
  3^(x.k+1)=d ∨ d.Prime ∧ d∣x.r.M

lemma zero {d : ℕ} (h : ∀ i, mode d (w i)) : ∃ b, a b=0 := by
  by_contra! hn
  have hh : ∀ᶠ i in atTop, ∀ b, ∀ j ∈ (w i).fiber b, d<(w i).r.x j := by
    refine eventually_all.mpr fun b => t.all_lim b fun j hj => ?_
    have hp := (t.range b).1.lt_of_ne (Ne.symm (hn b))
    have h1 := t.lim b j hj
    have h2 := (tendsto_const_nhds (x:=(d:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp t.top)
    filter_upwards [h2.eventually_lt h1 hp] with i hi
    have hq := tm_row_pos (w i).r
    exact_mod_cast (div_lt_div_iff_of_pos_right (Nat.cast_pos (α:=ℝ) |>.mpr hq)).mp hi
  obtain ⟨i,hi⟩ := hh.exists
  obtain ⟨j,hj⟩ := tw_low _ (h i)
  exact hj.not_gt (hi _ j ((w i).mem.mpr rfl))

lemma move {d : ℕ} (hd : 1<d) (h : ∀ i, mode d (w i)) : ∃ b, a b=1/d := by
  obtain ⟨b,hb⟩ := t.diagonal (t.zero h)
  let j := fun i => (w i).low b
  have hx := t.lim b j (fun i => ((w i).lo b).1)
  have hy := t.y (by rw [hb]; norm_num : 0<a b) j (fun i => ((w i).lo b).1)
  rw [hb,TmLim] at hx
  rw [hb,div_one,TmLim] at hy
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr (by omega)
  by_contra! hf
  have hs : ∀ᶠ i in atTop, ∀ c, ∀ r ∈ (w i).fiber c,
      ¬((w i).r.x (j i) ≤ d*(w i).r.x r ∧ d*(w i).r.x r ≤ (w i).r.y (j i)) := by
    refine eventually_all.mpr fun c => t.all_lim c fun r hr => ?_
    have hc := hf c
    rw [ne_eq,eq_div_iff hd'.ne',mul_comm] at hc
    have h1 := t.lim c r hr
    unfold TmLim at h1
    have h2 := h1.const_mul (d:ℝ)
    rcases lt_or_gt_of_ne hc with h3|h3
    · filter_upwards [h2.eventually_lt hx h3] with i hi h4
      rw [← mul_div_assoc] at hi
      have hq := tm_row_pos (w i).r
      exact h4.1.not_gt (by exact_mod_cast         (div_lt_div_iff_of_pos_right (Nat.cast_pos (α:=ℝ) |>.mpr hq)).mp hi)
    filter_upwards [hy.eventually_lt h2 h3] with i hi h4
    rw [← mul_div_assoc] at hi
    have hq := tm_row_pos (w i).r
    exact h4.2.not_gt (by exact_mod_cast       (div_lt_div_iff_of_pos_right (Nat.cast_pos (α:=ℝ) |>.mpr hq)).mp hi)
  have h2 := (tendsto_const_nhds (x:=(d:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp t.top)
  obtain ⟨i,hi,h3⟩ := (hs.and (h2.eventually_lt hx zero_lt_one)).exists
  have hq := tm_row_pos (w i).r
  have h4 : d<(w i).r.x (j i) := by exact_mod_cast     (div_lt_div_iff_of_pos_right (Nat.cast_pos (α:=ℝ) |>.mpr hq)).mp h3
  obtain ⟨r,hr⟩ := tw_move_all (w i).r (h i) _ h4
  exact hi _ r ((w i).mem.mpr rfl) hr
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma geometric {ι : Type} [DecidableEq ι] (x : ι → ℕ) (W : ι → ℤ)
    (hx : Function.Injective x) (S : Finset ι)
    (h : ∀ j∈S, ∀ k∈S, x j<x k → 101*|W k| ≤ 100*|W j|) (M : ℤ)
    (hm : 0≤M) (hu : ∀ j∈S, |W j| ≤ M) :
    ∑ j∈S, |W j| ≤ 101*M := by
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty];omega
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image x hne
    rw [← sum_erase_add S _ hj]
    rcases (S.erase j).eq_empty_or_nonempty with he|he
    · rw [he,sum_empty];have := hu _ hj;omega
    obtain ⟨k,hk,hk'⟩ := (S.erase j).exists_max_image (fun j => |W j|) he
    have h1 := ih (S.erase j) (erase_ssubset hj) (fun b hb c hc =>
      h b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)) _ (abs_nonneg _) hk'
    have h2 := h j hj k (mem_of_mem_erase hk) ((hmin k (mem_of_mem_erase hk)).lt_of_ne
      (fun he => (mem_erase.mp hk).1 (hx he.symm)))
    have h3 := hu _ hj
    omega

lemma half_sparse {ι : Type} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℕ) (W : ι → ℤ) (hne : S.Nonempty) (hinj : Function.Injective x)
    (hp : ∀ j k, x j*y j=x k*y k)
    (hw : ∀ j∈S, |W j|=((y j).choose (x j-1):ℤ))
    (h : ∀ j ∈ S, ∀ k ∈ S, 1000≤x j ∧ 100*y j≤401*x j ∧ 79*x j≤20*y k ∧
      4*2000000*x j < 2000000*y k+x j ∧ 2000000*y k < 4*2000000*x j+x j) :
    ∑ j∈S,W j≠0 := by
  obtain ⟨j,hj,hm⟩ := S.exists_min_image x hne
  obtain ⟨hx,hy,hY,_⟩ := h j hj j hj
  have h0 : 0< |W j| := by rw [hw j hj];exact_mod_cast Nat.choose_pos (by omega : x j-1≤y j)
  intro he
  have h1 := sum_erase_add S W hj
  rw [he] at h1
  have h2 : ∀ k ∈ S.erase j, x j<x k := fun k hk =>
    lt_of_le_of_ne (hm k (mem_of_mem_erase hk)) (fun hf => (mem_erase.mp hk).1 (hinj hf.symm))
  have hc (a) (ha : a∈S) (b) (hb : b∈S) (hab : x a<x b) :=
    th_pair (h a ha b hb).1 hab (h a ha b hb).2.1 (h a ha b hb).2.2.1 (hp a b) (hw a ha) (hw b hb)
  have hu : ∀ k ∈ S.erase j, x k-x j<2000000 → y j=4*x k := by
    intro k hk hd
    have hh := (h j hj k (mem_of_mem_erase hk)).2.2.2
    exact th_short (by omega) (hp j k) (h2 k hk) hd hh.1 hh.2
  rcases (S.erase j).eq_empty_or_nonempty with ht|ht
  · rw [ht,sum_empty,zero_add] at h1
    simp [h1] at h0
  obtain ⟨l,hl,hlm⟩ := (S.erase j).exists_min_image x ht
  have hl' := h2 l hl
  have h3 : 101*|W l| ≤ 100*|W j| := (mul_le_mul_of_nonneg_right
    (by omega) (abs_nonneg (W l))).trans (hc _ hj _ (mem_of_mem_erase hl) hl')
  let R := (S.erase j).erase l
  have hr : R⊆S := (erase_subset _ _).trans (erase_subset _ _)
  have h4 : ∀ k ∈ R, 2000000*|W k| ≤ 100*|W j| := by
    intro k hk
    obtain ⟨hne',hk'⟩ := mem_erase.mp hk
    have hd : 2000000 ≤ x k-x j := by
      by_contra! hf
      have := hlm k hk'
      have h5 := hu k hk' hf
      have h6 := hu l hl (by omega)
      exact hne' (hinj (by omega))
    exact (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg (W k))).trans
      (hc _ hj _ (hr hk) (h2 k hk'))
  have h5 := geometric x W hinj R (fun b hb c hcc hbc =>
    (mul_le_mul_of_nonneg_right (by omega) (abs_nonneg (W c))).trans
      (hc b (hr hb) c (hr hcc) hbc)) (100*|W j|/2000000) (by omega)
        (fun k hk => by have := h4 k hk;omega)
  have h8 : (∑ k ∈ R, W k)+W l = -W j := (sum_erase_add _ W hl).trans (eq_neg_of_add_eq_zero_left h1)
  have h9 := (abs_add_le (∑ k∈R,W k) (W l)).trans
    (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)
  rw [h8,abs_neg] at h9
  omega
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t

lemma split_set (S : Finset (Fin m)) (hs : S ⊆ core a) (hS : least a b ⊆ S)
    (hb : Inside a b) (hle : ∀ j∈S, a b≤a j) :
    ∃ u δ : ℝ, 0<u ∧ 0<δ ∧ ∀ᶠ i in atTop, ∀ ℓ : ℕ, ℓ.Prime →
      (Q w i:ℝ)/u<ℓ → (ℓ:ℝ)<(1+δ)*((Q w i:ℝ)/u) →
      (w i).j b%ℓ < (w i).N b%ℓ ∧
      ∀ j∈S \ least a b, (ℓ:ℤ) ∣ (w i).part j := by
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] (a b), a b<h ∧ h<1 :=
    Filter.Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb.2))
  have h1 : ∀ᶠ h : ℝ in 𝓝[>] (a b), 1/a b*h-a b*h<1 := by
    have hc : Continuous (fun h : ℝ => 1/a b*h-a b*h) := by fun_prop
    exact mem_nhdsWithin_of_mem_nhds ((hc.tendsto _).eventually (gt_mem_nhds
      (by rw [div_mul_cancel₀ _ hb.1.ne'];nlinarith [hb.1])))
  have h2 : ∀ᶠ h : ℝ in 𝓝[>] (a b), ∀ j∈S, a j≠a b → h<a j := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    by_cases he : a j=a b
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hf : ∀ᶠ h in 𝓝[>] (a b), h<a j := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      ((hle j hj).lt_of_ne (Ne.symm he)))
    exact hf.mono fun _ h _ => h
  obtain ⟨h,⟨hh,hh'⟩,h3,h4⟩ := (h0.and (h1.and h2)).exists
  let A := fun j => if a j=a b then 1/a j else a j
  let B := fun j => if a j=a b then a j else 1/a j
  let d := fun j => if a j=a b then (fun i => (w i).M j) else fun i => (w i).j j
  let D := fun j => if a j=a b then (fun i => (w i).N j) else fun i => (w i).K j
  let e := fun j => if a j=a b then (fun i => (w i).j j) else fun i => (w i).M j
  let E := fun j => if a j=a b then (fun i => (w i).K j) else fun i => (w i).N j
  have ht (j) (hj : j∈S) : TmLim (Q w) (d j) (A j) ∧ TmLim (Q w) (D j) (A j) ∧
      TmLim (Q w) (e j) (B j) ∧ TmLim (Q w) (E j) (B j) ∧ tmCarry (A j*(-h)) (B j*(-h)) := by
    have hj' := mem.mp (hs hj)
    unfold d D e E A B
    split
    next he =>
      refine ⟨t.M hj'.1,t.N hj'.1,t.J j,t.K j,?_⟩
      rw [he]
      exact tm_negative_flip hb.1 hb.2 hh hh' h3
    next he =>
      exact ⟨t.J j,t.K j,t.M hj'.1,t.N hj'.1,tm_carry_neg (hb.1.trans hh) (h4 j hj he) hj'.2⟩
  obtain ⟨u,δ,hu,hδ,hg⟩ := interval (S) A B d D e E t.top (fun j hj => (ht j hj).1)
    (fun j hj => (ht j hj).2.1) (fun j hj => (ht j hj).2.2.1) (fun j hj => (ht j hj).2.2.2.1)
    (by linarith : -1 < -h) (fun j hj => (ht j hj).2.2.2.2)
  refine ⟨u,δ,hu,hδ,?_⟩
  filter_upwards [hg,t.coefficients] with i hi hc ℓ hl hx hy
  have h := hi ℓ hl hx hy
  constructor
  · have hf := h b (hS (mem_filter.mpr ⟨mem.mpr hb,rfl⟩))
    simp only [d,D,e,E,if_true] at hf
    exact box_mod hl hf ⟨((w i).bounds ((w i).lo b).1).1,le_rfl⟩
      ⟨le_rfl,((w i).bounds ((w i).lo b).1).2.2.2⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  have hn : a j≠a b := fun he => hj' (mem_filter.mpr ⟨hs hj,he⟩)
  apply divides (w:=w) hl (hc j (hs hj))
  simpa only [d,D,e,E,if_neg hn] using h j hj

lemma least_set_zero (S : Finset (Fin m)) (hs : S ⊆ core a) (hS : least a b ⊆ S)
    (hz : ∀ᶠ i in atTop, ∑ j∈S, (w i).part j=0)
    (hb : Inside a b) (hle : ∀ j∈S, a b≤a j) :
    ∀ᶠ i in atTop, ∑ j∈least a b, (w i).part j=0 := by
  have h : TmRatio (Q w) (fun i => ∑ j∈least a b, (w i).part j)
      (fun i => (((w i).N b).choose ((w i).j b):ℤ)) := by
    apply tm_ratio_sum t.top (least a b) (fun j i => (w i).part j)
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    refine tm_ratio_trans (t.common_ratio (mem.mp hj)) ?_
    have hn := t.N (mem.mp hj).1
    have hk := t.J j
    rw [he] at hn hk
    exact tm_ratio_choose t.top hb.1 (tm_gap_real hb.1 hb.2) hn hk (t.N hb.1)
      (t.J b) (Eventually.of_forall fun i => ⟨jle _ _,jle _ _⟩)
  obtain ⟨u,δ,hu,hd,he⟩ := t.split_set S hs hS hb hle
  filter_upwards [tm_ratio_primes t.top h hu hd,t.y_bound hb.1 hu,he,hz]
    with i h1 h2 h3 h4
  apply h1
  intro ℓ hl hx hy
  obtain ⟨hf,hg⟩ := h3 ℓ hl hx hy
  have h5 : (∑ j∈S \ least a b, (w i).part j) + ∑ j∈least a b, (w i).part j=0 :=
    (sum_sdiff hS).trans h4
  rw [eq_neg_of_add_eq_zero_right h5,dvd_neg]
  exact ⟨Finset.dvd_sum hg,tm_avoid hl (h2 ℓ hx) (jle _ _) hf⟩
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma isolate (hb : Inside a b) (S : Finset (Fin m)) (hs : S ⊆ core a)
    (hc : ∀ j∈S, least a j ⊆ S) (h : b∈S) (hz : ∀ᶠ i in atTop, ∑ j∈S, (w i).part j=0) :
    ∀ᶠ i in atTop, ∑ j∈least a b, (w i).part j=0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨c,hm,hl⟩ := S.exists_min_image a ⟨b,h⟩
    have h0 := t.least_set_zero S hs (hc c hm) hz (mem.mp (hs hm)) hl
    by_cases he : a b=a c
    · unfold least at *
      rwa [he]
    let U := S \ least a c
    have h1 : U ⊂ S := ⟨sdiff_subset,fun ht =>
      (mem_sdiff.mp (ht hm)).2 (mem_filter.mpr ⟨hs hm,rfl⟩)⟩
    refine ih U h1 (h1.1.trans hs) ?_ (mem_sdiff.mpr ⟨h,fun h' => he (mem_filter.mp h').2⟩) ?_
    · intro j hj k hk
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact mem_sdiff.mpr ⟨hc j hj hk,fun h' => hj' (mem_filter.mpr
        ⟨hs hj,(mem_filter.mp hk).2.symm.trans (mem_filter.mp h').2⟩)⟩
    filter_upwards [hz,h0] with i hi hi'
    have hh : (∑ j∈U,(w i).part j)+∑ j∈least a c,(w i).part j=0 :=
      (sum_sdiff (hc c hm)).trans hi
    simpa only [hi',add_zero] using hh

lemma every_zero (hb : Inside a b) : ∀ᶠ i in atTop, ∑ j∈least a b, (w i).part j=0 :=
  t.isolate hb (core a) (Subset.refl _) (fun _ _ => filter_subset _ _) (mem.mpr hb) t.inside_zero
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma tight {c : Fin m} (hc : a c=1/2) :
    ∀ᶠ i in atTop, ∀ j∈(w i).fiber c, 1000 ≤ (w i).r.x j ∧
      499999999*Q w i < 1000000000*(w i).r.x j ∧ 1000000000*(w i).r.x j < 500000001*Q w i ∧
      1999999999*Q w i < 1000000000*(w i).r.y j ∧ 1000000000*(w i).r.y j < 2000000001*Q w i := by
  refine t.all_lim c fun j hj => ?_
  have hx := t.lim c j hj
  have hy := t.y (by rw [hc];norm_num : 0<a c) j hj
  rw [TmLim,hc] at hx hy
  filter_upwards [(hx.const_mul 1000000000).eventually (lt_mem_nhds
      (by norm_num : (499999999:ℝ)<1000000000*(1/2))),
    (hx.const_mul 1000000000).eventually (gt_mem_nhds
      (by norm_num : (1000000000:ℝ)*(1/2)<500000001)),
    (hy.const_mul 1000000000).eventually (lt_mem_nhds
      (by norm_num : (1999999999:ℝ)<1000000000*(1/(1/2)))),
    (hy.const_mul 1000000000).eventually (gt_mem_nhds
      (by norm_num : (1000000000:ℝ)*(1/(1/2))<2000000001)),
    t.top.eventually (eventually_ge_atTop 3000)] with i h1 h2 h3 h4 h5
  have hq : 0<Q w i := tm_row_pos _
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at h1 h3
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at h2 h4
  have hh : 499999999*Q w i<1000000000*(w i).r.x (j i) := by exact_mod_cast h1
  change 3000 ≤ Q w i at h5
  exact ⟨by omega,hh,by exact_mod_cast h2,by exact_mod_cast h3,by exact_mod_cast h4⟩

lemma half (hb : a b=1/2) :
    ∀ᶠ i in atTop, ∑ j∈least a b, (w i).part j≠0 := by
  have h0 : Inside a b := by simp [Inside,hb];norm_num
  have h1 := eventually_all_finset (least a b) |>.mpr fun c hc =>
    t.tight ((mem_filter.mp hc).2.trans hb)
  filter_upwards [h1,t.coefficients] with i hi hc
  rw [group]
  let S := univ.filter (fun j => (w i).tag j∈least a b)
  refine half_sparse S (w i).r.x (w i).r.y (w i).r.W ?_ (tm_row_inj _)
    (fun j k => (tm_row_factor _ j).symm.trans (tm_row_factor _ k)) ?_ ?_
  · obtain ⟨j,hj⟩ := (w i).onto b
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj];exact mem_filter.mpr ⟨mem.mpr h0,rfl⟩⟩⟩
  · intro j hj
    exact hc _ (mem_filter.mp (mem_filter.mp hj).2).1 j ((w i).mem.mpr rfl)
  intro j hj k hk
  have h2 := hi _ (mem_filter.mp hj).2 j ((w i).mem.mpr rfl)
  have h3 := hi _ (mem_filter.mp hk).2 k ((w i).mem.mpr rfl)
  omega
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


theorem impossible {d : ℕ} (hd : 1<d) (h : ∀ i, mode d (w i)) : False := by
  obtain ⟨b,hb⟩ := t.move hd h
  by_cases he : d=2
  · subst d
    rw [Nat.cast_ofNat] at hb
    have h0 : Inside a b := by unfold Inside;rw [hb];norm_num
    obtain ⟨i,hi,hi'⟩ := ((t.every_zero h0).and (t.half hb)).exists
    exact hi' hi
  have h1 : (3:ℝ) ≤ d := by exact_mod_cast (by omega : 3≤d)
  have h2 := t.central b (by rw [hb];exact one_div_pos.mpr (by linarith))
  rw [hb] at h2
  exact h2.not_ge (one_div_le_one_div_of_le (by norm_num) h1)


end Track
end Cluster
end

section
open Filter Topology
namespace Cluster


def Apart {k n : ℕ} (r : TmRow k n) (c : ℕ) (S : Finset (Fin n)) :=
  ∀ i∈S, ∀ j∈S, i≠j → r.Q ≤ c*Nat.dist (r.x i) (r.x j)

structure Cover (d c m : ℕ) where
  w : Row m
  mode : 3^(w.k+1)=d ∨ d.Prime ∧ d∣w.r.M
  large : c≤w.r.Q
  center : Fin m → Fin w.n
  near : ∀ i, c*Nat.dist (w.r.x i) (w.r.x (center (w.tag i)))<w.r.Q

lemma cover {k n : ℕ} (r : TmRow k n) {d c B : ℕ} (h : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M)
    (hq : c≤r.Q) (hs : ∀ S, Apart r c S → S.card≤B) :
    ∃ m, m≤B ∧ Nonempty (Cover d c m) := by
  classical
  let T := univ.filter (Apart r c)
  have he : (∅ : Finset (Fin n)) ∈ T :=
    mem_filter.mpr ⟨mem_univ _,by simp [Apart]⟩
  obtain ⟨S,hS,hm⟩ := T.exists_max_image Finset.card ⟨_,he⟩
  have ha := (mem_filter.mp hS).2
  have hx (i : Fin n) : ∃ j:S, c*Nat.dist (r.x i) (r.x j)<r.Q := by
    by_contra! hf
    have hf' (j) (hj : j∈S) := hf ⟨j,hj⟩
    have hi : i∉S := by
      intro h'
      have h0 := hf' i h'
      simp [Nat.dist] at h0
      exact (tm_row_pos r).ne' h0
    have h1 : insert i S ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j hj l hl hn
      rcases mem_insert.mp hj with hj'|hj' <;> rcases mem_insert.mp hl with hl'|hl'
      · exact (hn (hj'.trans hl'.symm)).elim
      · rw [hj'];exact hf' _ hl'
      · rw [hl',Nat.dist_comm];exact hf' _ hj'
      exact ha _ hj' _ hl' hn
    have ht := hm _ h1
    rw [card_insert_of_notMem hi] at ht
    omega
  choose f hf using hx
  have hsur : Function.Surjective f := by
    intro i
    refine ⟨i,Subtype.ext (Classical.byContradiction fun hn => ?_)⟩
    exact (hf i).not_ge (ha _ i.property _ (f i).property (Ne.symm hn))
  let e := equivFin S
  let w : Row S.card := ⟨k,n,r,e ∘ f,e.surjective.comp hsur⟩
  refine ⟨S.card,hs _ ha,⟨⟨w,h,hq,fun j => (e.symm j).val,?_⟩⟩⟩
  intro i
  change c*Nat.dist (r.x i) (r.x (e.symm (e (f i)))) < r.Q
  rw [e.symm_apply_apply]
  exact hf i
end Cluster
end

section
open Filter Topology
namespace Cluster


namespace Cover
variable {d m c : ℕ}

def point (w : Cover d c m) (b : Fin m) := ((w.w.r.x (w.center b):ℝ)/w.w.r.Q)

lemma point_mem (w : Cover d c m) : w.point ∈ Set.Icc 0 1 := by
  have h := tm_row_pos w.w.r
  constructor
  · intro b;change 0 ≤ ((w.w.r.x (w.center b):ℝ)/w.w.r.Q);positivity
  intro b
  exact (div_le_one (Nat.cast_pos.mpr h)).mpr (Nat.cast_le.mpr (tm_row_q w.w.r (w.center b)))

lemma close (w : Cover d c m) (hc : 0<c) {b : Fin m} {j : Fin w.w.n}
    (hj : j∈w.w.fiber b) :
    |(w.w.r.x j:ℝ)/w.w.r.Q-w.point b| ≤ (c:ℝ)⁻¹ := by
  have h := w.near j
  rw [w.w.mem.mp hj] at h
  have hx : 0<w.w.r.Q := tm_row_pos _
  rw [point,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<w.w.r.Q),
    ← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  have he : |(w.w.r.x j:ℝ)-w.w.r.x (w.center b)| =
      (Nat.dist (w.w.r.x j) (w.w.r.x (w.center b)):ℝ) := by
    rcases le_total (w.w.r.x j) (w.w.r.x (w.center b)) with h|h
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),← Nat.cast_sub h]
      congr 1;unfold Nat.dist;omega
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h)),← Nat.cast_sub h]
    congr 1;unfold Nat.dist;omega
  rw [he]
  exact_mod_cast h.le

lemma no_seq {c : ℕ → ℕ} (hd : 1<d) (hc : Tendsto c atTop atTop)
    (w : ∀ i, Cover d (c i) m) : False := by
  obtain ⟨a,ha,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (w i).point_mem)
  have h1 := hc.comp hφ.tendsto_atTop
  have hq := tendsto_atTop_mono (fun i => (w (φ i)).large) h1
  have h2 : Track (fun i => (w (φ i)).w) a := by
    refine ⟨hq,fun b => ⟨ha.1 b,ha.2 b⟩,?_⟩
    intro b j hj
    have he : Tendsto (fun i => ((c (φ i):ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp h1).inv_tendsto_atTop
    have h3 := tendsto_pi_nhds.mp ht b
    have h4 := h3.sub he
    have h5 := h3.add he
    rw [sub_zero] at h4;rw [add_zero] at h5
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h5
    · filter_upwards [h1.eventually (eventually_gt_atTop 0)] with i hi
      have hh := (abs_le.mp ((w (φ i)).close hi (hj i))).1
      dsimp only [Function.comp_def]
      linarith only [hh]
    filter_upwards [h1.eventually (eventually_gt_atTop 0)] with i hi
    have hh := (abs_le.mp ((w (φ i)).close hi (hj i))).2
    dsimp only [Function.comp_def]
    linarith only [hh]
  exact h2.impossible hd (fun i => (w (φ i)).mode)
end Cover
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma no_cover {d : ℕ} (hd : 1<d) (m : ℕ) :
    ∀ᶠ c : ℕ in atTop, ¬Nonempty (Cover d c m) := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose c hc hw using hf
  exact Cover.no_seq hd (tendsto_atTop_mono hc tendsto_id) (fun i => (hw i).some)

theorem separated {d : ℕ} (hd : 1<d) (B : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ k n, ∀ r : TmRow k n,
      (3^(k+1)=d ∨ d.Prime ∧ d∣r.M) → c≤r.Q →
      ∃ S : Finset (Fin n), B<S.card ∧ Apart r c S := by
  have hh : ∀ᶠ c : ℕ in atTop, ∀ m∈range (B+1), ¬Nonempty (Cover d c m) :=
    (eventually_all_finset _).mpr fun m _ => no_cover hd m
  filter_upwards [hh] with c hc k n r h hq
  by_contra! he
  obtain ⟨m,hm,hw⟩ := cover r h hq (B:=B) (fun S hS => le_of_not_gt fun ht => he _ ht hS)
  exact hc m (mem_range.mpr (Nat.lt_succ_of_le hm)) hw

end Cluster
end

section
open Filter Topology
namespace Cluster


def rate (k : ℕ) (b : Bool × ℕ) := (if b.1 then 3^(k+1) else 1)*b.2

lemma label {k n L R : ℕ} (w : TmRow k n) (he : w.M=L*R) (i : Fin n) :
    ∃ b ∈ (univ : Finset Bool) ×ˢ L.divisors, ∃ z ∈ R.divisors, w.x i=rate k b*z := by
  have hm := w.large
  rw [he] at hm
  have hl : L≠0 := by rintro rfl;simp at hm
  have hr : R≠0 := by rintro rfl;simp at hm
  have h1 := (tm_row_props w i).2.2.trans he
  have h2 : ∃ b : Bool, ∃ f, f∣L*R ∧ w.x i=(if b then 3^(k+1) else 1)*f := by
    unfold TmRow.x
    rcases min_choice (3^(k+1)*(w.e i).val.2) (w.e i).val.1 with h|h
    · exact ⟨true,_,dvd_of_mul_left_eq _ h1,h⟩
    exact ⟨false,_,dvd_of_mul_right_eq _ h1,by simpa using h⟩
  obtain ⟨b,f,hf,hx⟩ := h2
  obtain ⟨l,z,h,lz,hfz⟩ := exists_dvd_and_dvd_of_dvd_mul hf
  refine ⟨(b,l),mem_product.mpr ⟨mem_univ _,Nat.mem_divisors.mpr ⟨h,hl⟩⟩,
    z,Nat.mem_divisors.mpr ⟨lz,hr⟩,?_⟩
  rw [hx,hfz,rate,mul_assoc]

def Spaced (c : ℕ) (T : Finset ℕ) := ∀ x∈T, ∀ y∈T, x<y → y ≤ c*x ∧ (c+1)*x≤c*y

lemma fixed_color {k n c r : ℕ} (w : TmRow k n) (S : Finset (Fin n))
    (ha : Apart w c S) (hs : ∀ i∈S, w.Q≤c*w.x i) (z : Fin n → ℕ)
    (hz : ∀ i∈S, w.x i=r*z i) :
    (S.image z).card=S.card ∧ Spaced c (S.image z) := by
  have hi : Set.InjOn z S := by
    intro i h j h' he
    exact tm_row_inj w (by rw [hz _ h,hz _ h',he])
  refine ⟨card_image_of_injOn hi,?_⟩
  intro x hx y hy hxy
  obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have h0 := hs _ hi'
  have h1 := hz i hi'
  have h2 := hz j hj
  have hp : 0<r := pos_of_mul_pos_left (h1 ▸ (show 0<w.x i from
    Nat.zero_lt_of_lt (lt_min (tm_row_props _ _).1 (tm_row_props _ _).2.1))) (Nat.zero_le _)
  have h3 := ha i hi' j hj (by rintro rfl;omega)
  have h4 : w.x i<w.x j := by rw [h1,h2];exact Nat.mul_lt_mul_of_pos_left hxy hp
  have h5 : Nat.dist (w.x i) (w.x j)+w.x i=w.x j := by unfold Nat.dist;omega
  have h6 := Nat.mul_le_mul_left c h5.le
  rw [mul_add] at h6
  constructor
  · apply (Nat.mul_le_mul_left_iff hp).mp
    rw [← h2,mul_left_comm,← h1]
    exact (tm_row_q w j).trans h0
  apply (Nat.mul_le_mul_left_iff hp).mp
  rw [mul_left_comm r,mul_left_comm r c,← h1,← h2,add_mul,one_mul]
  have h7 := tm_row_q w i
  omega
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma fiber {k n c L R B A : ℕ} (w : TmRow k n) (he : w.M=L*R)
    (hb : L.divisors.card ≤ B) (S : Finset (Fin n))
    (hS : 2*B*A+1<S.card) (ha : Apart w c S) :
    ∃ U ⊆ R.divisors, A<U.card ∧ Spaced c U := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image w.x (card_pos.mp (by omega))
  let T := S.erase i
  have hT : 2*B*A<T.card := by rw [show T=S.erase i from rfl,card_erase_of_mem hi];omega
  have ht : ∀ j∈T, w.Q ≤ c*w.x j := by
    intro j hj
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    apply (ha i hi j hmem hne.symm).trans
    apply Nat.mul_le_mul_left
    have := hmin j hmem
    unfold Nat.dist
    omega
  choose b hb' z hz hzx using label w he
  let colors := (univ : Finset Bool) ×ˢ L.divisors
  let V := fun l => T.filter (fun j => b j=l)
  obtain ⟨l,hl,hV⟩ : ∃ l ∈ colors, A < (V l).card := by
    by_contra! h
    have hs : T ⊆ colors.biUnion V := fun j hj =>
      mem_biUnion.mpr ⟨b j,hb' _,mem_filter.mpr ⟨hj,rfl⟩⟩
    apply hT.not_ge
    calc
      T.card ≤ (colors.biUnion V).card := card_le_card hs
      _ ≤ ∑ l∈colors, (V l).card := card_biUnion_le
      _ ≤ ∑ _l∈colors, A := sum_le_sum h
      _ = 2*L.divisors.card*A := by simp [colors,card_product]
      _ ≤ _ := by gcongr
  have hv : V l ⊆ T := filter_subset _ _
  have ha' : Apart w c (V l) := fun j hj j' hj' =>
    ha _ (mem_erase.mp (hv hj)).2 _ (mem_erase.mp (hv hj')).2
  obtain ⟨hcard,hspace⟩ := fixed_color (r:=rate k l) w (V l) ha'
    (fun j hj => ht _ (hv hj)) z (fun j hj => by rw [hzx,(mem_filter.mp hj).2])
  exact ⟨_,image_subset_iff.mpr (fun j _ => hz j),hcard.symm ▸ hV,hspace⟩
end Cluster
end

section
open Filter Topology
namespace Cluster


theorem many (D A B : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ k L R : ℕ, 1<L*R → ¬3 ∣ L*R →
      min (3^(k+1)) (L*R).minFac ≤ D → L.divisors.card≤B →
      c^2 ≤ 3^(k+1)*(L*R) → a (3^k*(L*R))=1 →
      ∃ S ⊆ R.divisors, A<S.card ∧ Spaced c S := by
  let T := Finset.Icc 2 D
  have hh : ∀ᶠ c : ℕ in atTop, ∀ d ∈ T, ∀ k n, ∀ w : TmRow k n,
      (3^(k+1)=d ∨ d.Prime ∧ d∣w.M) → c≤w.Q →
      ∃ S : Finset (Fin n), 2*B*A+1<S.card ∧ Apart w c S :=
    (eventually_all_finset _).mpr fun d hd => separated (mem_Icc.mp hd).1 _
  filter_upwards [hh] with c hc k L R hM h3 hD hb hq he
  obtain ⟨d,hd,hd'⟩ : ∃ d ∈ T, 3^(k+1)=d ∨ d.Prime ∧ d∣L*R := by
    rcases min_le_iff.mp hD with ht|hp
    · exact ⟨_,mem_Icc.mpr ⟨(tm_three k).le,ht⟩,.inl rfl⟩
    have h := Nat.minFac_prime hM.ne'
    exact ⟨_,mem_Icc.mpr ⟨h.two_le,hp⟩,.inr ⟨h,Nat.minFac_dvd _⟩⟩
  rw [sq] at hq
  let w : TmRow k (tmTerms (L*R)).card := ⟨L*R,hM,h3,he,(equivFin _).symm⟩
  obtain ⟨S,hS,ha⟩ := hc d hd k _ w hd' (Nat.le_sqrt.mpr hq)
  exact fiber w rfl hb S hS ha
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma prod_interval {p H : ℕ} (l : List ℕ) (h : ∀ q ∈ l, p≤q ∧ q≤p+H) :
    p^l.length ≤ l.prod ∧ l.prod ≤ (p+H)^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h' := ih (fun q hq => h q (by simp [hq]))
    have ha := h a (by simp)
    rw [List.length_cons,List.prod_cons,pow_succ',pow_succ']
    exact ⟨Nat.mul_le_mul ha.1 h'.1,Nat.mul_le_mul ha.2 h'.2⟩

lemma divisor_interval {p H R x : ℕ} (h : ∀ q ∈ R.primeFactorsList, p≤q ∧ q≤p+H)
    (hx : x ∈ R.divisors) :
    ∃ i ≤ R.primeFactorsList.length, p^i ≤ x ∧ x ≤ (p+H)^i := by
  have hx' := Nat.pos_of_mem_divisors hx
  obtain ⟨⟨r,rfl⟩,hr⟩ := Nat.mem_divisors.mp hx
  have hper := Nat.perm_primeFactorsList_mul hx'.ne' (right_ne_zero_of_mul hr)
  refine ⟨x.primeFactorsList.length,?_,?_⟩
  · rw [hper.length_eq,List.length_append];omega
  have ht := prod_interval (p:=p) (H:=H) x.primeFactorsList
    (fun q hq => h q (hper.mem_iff.mpr (List.mem_append_left _ hq)))
  rwa [Nat.prod_primeFactorsList hx'.ne'] at ht

lemma diff_pow (p H i : ℕ) :
    (p+H)^i*p ≤ p^i*p+i*H*(p+H)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := Nat.mul_le_mul_right p ih
    have h2 := Nat.mul_le_mul_left (i*H*(p+H)^i+H*(p+H)^i) (Nat.le_add_right p H)
    rw [pow_succ,pow_succ]
    linarith only [h1,h2]

lemma gap_pow {p H i c : ℕ} (h : (c+1)*i*H < p) :
    c*(p+H)^i < (c+1)*p^i := by
  have hp : 0<p := Nat.zero_lt_of_lt h
  have h1 := Nat.mul_le_mul_left (c+1) (diff_pow p H i)
  have h2 := Nat.mul_lt_mul_of_pos_right h (by positivity : 0<(p+H)^i)
  apply (Nat.mul_lt_mul_right hp).mp
  linarith only [h1,h2]
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma no_pair {p H c R : ℕ} (hp : 2*c<p) (hc : 0<c)
    (h : (c+1)*R.primeFactorsList.length*H < p)
    (hr : ∀ q ∈ R.primeFactorsList, p≤q ∧ q≤p+H)
    {S : Finset ℕ} (hs : S ⊆ R.divisors) (ha : Spaced c S) :
    S.card ≤ 1 := by
  have hn : ∀ x∈S, ∀ y∈S, ¬x<y := by
    intro x hx y hy hxy
    obtain ⟨i,hi,h1,h2⟩ := divisor_interval hr (hs hx)
    obtain ⟨j,hj,h3,h4⟩ := divisor_interval hr (hs hy)
    obtain ⟨h5,h6⟩ := ha x hx y hy hxy
    have hp' : 0<p := Nat.zero_lt_of_lt hp
    rcases le_or_gt j i with he|he
    · have hg := gap_pow (p:=p) (c:=c) (H:=H) (i:=j)
        ((Nat.mul_le_mul_right H (Nat.mul_le_mul_left (c+1) hj)).trans_lt h)
      exact (not_lt_of_ge h6) (((Nat.mul_le_mul_left c h4).trans_lt hg).trans_le
        (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hp' he).trans h1)))
    have hg := gap_pow (p:=p) (c:=c) (H:=H) (i:=i)
      ((Nat.mul_le_mul_right H (Nat.mul_le_mul_left (c+1) hi)).trans_lt h)
    have h7 : (c+1)*p^i ≤ y := by
      refine le_trans ?_ ((Nat.pow_le_pow_right hp' (show i+1≤j from he)).trans h3)
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    exact (h7.trans (h5.trans (Nat.mul_le_mul_left c h2))).not_gt hg
  by_contra! hf
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hf
  exact hxy (by have := hn x hx y hy;have := hn y hy x hx;omega)

theorem narrow (D B : ℕ) :
    ∃ c : ℕ, 0<c ∧ ∀ k L R p H : ℕ, 1<L*R → ¬3 ∣ L*R →
      min (3^(k+1)) (L*R).minFac ≤ D → L.divisors.card≤B →
      c^2 ≤ 3^(k+1)*(L*R) → 2*c<p → (c+1)*R.primeFactorsList.length*H < p →
      (∀ q ∈ R.primeFactorsList, p≤q ∧ q≤p+H) → a (3^k*(L*R))≠1 := by
  obtain ⟨c,hc,hc'⟩ := ((eventually_gt_atTop 0).and (many D 1 B)).exists
  refine ⟨c,hc,?_⟩
  intro k L R p H hM h3 hD hb hq hp h hr he
  obtain ⟨S,hs,hcard,ha⟩ := hc' k L R hM h3 hD hb hq he
  exact hcard.not_ge (no_pair hp hc h hr hs ha)

end Cluster
end

section
open Filter Topology
namespace Cluster


lemma height_forms {k n : ℕ} (r : TmRow k n) {z : ℕ} (i : Fin n)
    (hz : z=r.x i ∨ z=r.y i) : z ∣ r.M ∨ ∃ f, f ∣ r.M ∧ z=3^(k+1)*f := by
  have h := (tm_row_props r i).2.2
  have hz' : z=3^(k+1)*(r.e i).val.2 ∨ z=(r.e i).val.1 := by
    rcases hz with rfl|rfl
    · exact min_choice _ _
    exact max_choice _ _
  rcases hz' with he|he
  · exact .inr ⟨_,dvd_of_mul_left_eq _ h,he⟩
  exact .inl (he ▸ dvd_of_mul_right_eq _ h)

lemma y_gap {k n : ℕ} (r : TmRow k n) (i j : Fin n) (h : r.x i<r.x j)
    (hl : r.x j<r.y j) : min (3^(k+1)) r.M.minFac ≤ r.y i-r.y j := by
  have he := (tm_row_factor r i).symm.trans (tm_row_factor r j)
  have h1 : r.y j<r.y i := by
    by_contra! hf
    exact (Nat.mul_lt_mul_of_lt_of_le h hf (by omega : 0<r.y j)).ne he
  let z := r.y i-r.y j
  have hz : 0<z := Nat.sub_pos_of_lt h1
  have hd : r.y i ∣ r.x j*z := by
    rw [show z=r.y i-r.y j from rfl,Nat.mul_sub,← he]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_left _ _)
  by_contra! hf
  obtain ⟨ht,hm⟩ := lt_min_iff.mp hf
  have hc : Nat.Coprime r.M z := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have ha := Nat.gcd_dvd_left r.M z
    have hb := Nat.le_of_dvd hz (Nat.gcd_dvd_right r.M z)
    have hp := Nat.gcd_pos_of_pos_right r.M hz
    by_contra! hn
    exact hm.not_ge ((Nat.minFac_le_of_dvd (by omega) ha).trans hb)
  have h2 : ¬r.y i ∣ r.x j := fun hd' =>
    (hl.trans h1).not_ge (Nat.le_of_dvd (by omega) hd')
  rcases height_forms r i (.inr rfl) with hy|⟨f,hf',hy⟩
  · exact h2 ((hc.of_dvd_left hy).dvd_of_dvd_mul_right hd)
  rw [hy] at hd h2
  rcases height_forms r j (.inl rfl) with hx|⟨g,hg,hx⟩
  · have hc' := ((Nat.prime_three.coprime_iff_not_dvd.mpr r.free).pow_left (k+1)).of_dvd_right hx
    exact ht.not_ge (Nat.le_of_dvd hz (hc'.dvd_of_dvd_mul_left ((dvd_mul_right _ f).trans hd)))
  rw [hx,mul_assoc] at hd
  rw [hx] at h2
  have hd' := (Nat.mul_dvd_mul_iff_left (by positivity : 0<3^(k+1))).mp hd
  exact h2 (mul_dvd_mul_left _ ((hc.of_dvd_left hf').dvd_of_dvd_mul_right hd'))
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma restrict {φ : ℕ → ℕ} (hp : Tendsto φ atTop atTop) :
    Track (fun i => w (φ i)) a := by
  refine ⟨t.top.comp hp,t.range,?_⟩
  intro b j hj
  have hl := (t.lim b (fun i => (w i).low b) (fun i => ((w i).lo b).1))
  have hh := (t.lim b (fun i => (w i).high b) (fun i => ((w i).hi b).1))
  unfold TmLim at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (hl.comp hp) (hh.comp hp)
  · intro i
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (((w (φ i)).lo b).2 _ (hj i))) (by positivity)
  intro i
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (((w (φ i)).hi b).2 _ (hj i))) (by positivity)

lemma escape {d : ℕ} (hd : 1<d) : ∀ᶠ i in atTop, ¬mode d (w i) := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose φ hφ hw using hf
  exact (t.restrict (tendsto_atTop_mono hφ tendsto_id)).impossible hd hw

lemma rough : Tendsto (fun i => min (3^((w i).k+1)) (w i).r.M.minFac) atTop atTop := by
  refine tendsto_atTop.mpr fun D => ?_
  have hh := (eventually_all_finset (Icc 2 D)).mpr fun d hd => t.escape (mem_Icc.mp hd).1
  filter_upwards [hh] with i hi
  by_contra! hf
  rcases min_lt_iff.mp hf with h|h
  · exact hi _ (mem_Icc.mpr ⟨(tm_three (w i).k).le,h.le⟩) (.inl rfl)
  have hp := Nat.minFac_prime (w i).r.large.ne'
  exact hi _ (mem_Icc.mpr ⟨hp.two_le,h.le⟩) (.inr ⟨hp,Nat.minFac_dvd _⟩)
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster


open Real A268298.Pure

def loss (y x Q : ℕ) : ℝ :=
  E y x - 3/2*log (((y-x:ℕ):ℝ)/Q)

def targetLoss (b : ℝ) := -log (√π) - log 2/2 - 3/2*log (1/b-b)

lemma log_formula {x y P Q : ℕ} {W : ℤ} (hx : 0<x) (hl : x<y) (hP : P=x*y) (hq : 0<Q)
    (h : |W|=(y.choose (x-1):ℤ)) :
    log (|W|:ℤ) = bell P x + loss y x Q + log P / 2 - 3/2*log Q := by
  have hy := hx.trans hl
  have hd := Nat.sub_pos_of_lt hl
  rw [h,Int.cast_natCast,exact_stirling hx hl,hP,Nat.cast_mul,bell,mul_div_cancel_left₀ _
    (by positivity : (x:ℝ)≠0),loss,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  ring

lemma lim_top {x q : ℕ → ℕ} {b : ℝ} (hq : Tendsto q atTop atTop) (hq' : ∀ i, 0<q i)
    (hx : TmLim q x b) (hb : 0<b) : Tendsto x atTop atTop := by
  have h : Tendsto (fun i => (q i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(h.atTop_mul_pos hb hx).eventually (eventually_ge_atTop (k:ℝ))] with i hi
  rw [mul_div_cancel₀ _ (by exact_mod_cast (hq' i).ne' : (q i:ℝ)≠0)] at hi
  exact_mod_cast hi

lemma lim_loss {x y q : ℕ → ℕ} {b : ℝ} (hq : Tendsto q atTop atTop) (hq' : ∀ i, 0<q i)
    (hx : TmLim q x b) (hy : TmLim q y (1/b)) (hb : 0<b) (hb' : b<1) :
    Tendsto (fun i => loss (y i) (x i) (q i)) atTop (𝓝 (targetLoss b)) := by
  have hg := tm_gap_real hb hb'
  have hd : TmLim q (fun i => y i-x i) (1/b-b) := by
    apply tm_lim_sub hy hx
    unfold TmLim at hx hy
    filter_upwards [hx.eventually_lt hy hg] with i hi
    have h1 := (div_lt_div_iff_of_pos_right (Nat.cast_pos (α:=ℝ) |>.mpr (hq' i))).mp hi
    exact (Nat.cast_lt.mp h1).le
  have ht := tend_E (lim_top hq hq' hy (hb.trans hg)) (lim_top hq hq' hx hb)
    (lim_top hq hq' hd (sub_pos.mpr hg))
  unfold TmLim at hd
  exact ht.sub ((hd.log (sub_pos.mpr hg).ne').const_mul (3/2))
end Cluster
end

section
open Filter Topology
namespace Cluster


open Real

lemma slope_band {r : ℝ} (hr : 1<r) (hne : bellSlope r≠0) :
    ∃ s l u ε : ℝ, (s=1 ∨ s= -1) ∧ l<r ∧ r<u ∧ 0<ε ∧
      ∀ z ∈ Set.Icc l u, ε ≤ s*bellSlope z := by
  obtain ⟨s,hs,ha⟩ : ∃ s : ℝ, (s=1 ∨ s= -1) ∧ 0<s*bellSlope r := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨-1,.inr rfl,by linarith⟩
    exact ⟨1,.inl rfl,by linarith⟩
  obtain ⟨d,hd,_⟩ := bell_slope_deriv hr
  have h := (hd.continuousAt.tendsto.const_mul s).eventually
    (lt_mem_nhds (show s*bellSlope r/2<s*bellSlope r by linarith))
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨s,r-δ/2,r+δ/2,s*bellSlope r/2,hs,by linarith,by linarith,by linarith,?_⟩
  intro z hz
  exact le_of_lt (hb (by rw [Real.dist_eq,abs_lt];constructor <;> linarith [hz.1,hz.2]))

lemma slope_cmp {s l u ε x X P : ℝ} (h : ∀ z ∈ Set.Icc l u, ε ≤ s*bellSlope z)
    (hx : 0<x) (hX : x<X) (hp : X^2<P) (hl : l≤P/X^2) (hu : P/x^2≤u) :
    ε*(X-x) ≤ s*(bell P X-bell P x) := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc x X) := bell_deriv (hx.trans_le hz.1)
    (show z^2<P by nlinarith [hz.1,hz.2])
  have hc : ContinuousOn (bell P) (Set.Icc x X) := fun z hz =>
    (hd z hz).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope _ hX hc (fun z hz =>
    (hd z (Set.Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hd z (Set.Ioo_subset_Icc_self hz)).deriv] at he
  have hz' := hx.trans hz.1
  have hp' : 0 ≤ P := (sq_nonneg _).trans hp.le
  have hb := h (P/z^2) ⟨hl.trans (div_le_div_of_nonneg_left hp' (by positivity)
    (by nlinarith [hz.2])), (div_le_div_of_nonneg_left hp' (by positivity)
      (by nlinarith [hz.1])).trans hu⟩
  rw [he,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hX)] at hb
  exact hb
end Cluster
end

section
open Filter Topology
namespace Cluster


open Real

lemma dist_cmp {s l u ε x X y Y : ℝ} (h : ∀ z ∈ Set.Icc l u, ε ≤ s*bellSlope z)
    (hu : 0<u) (he : 0<ε) (hx : 0<x) (hX : x<X) (hY : X<Y)
    (hl : l<Y/X) (hr : y/x<u) (hp : x*y=X*Y) (hg : 5*u<ε*(y-Y)) :
    5 < s*(bell (x*y) X-bell (x*y) x) := by
  have hX' := hx.trans hX
  have h1 := slope_cmp (x:=x) (X:=X) (P:=x*y) h hx hX
    (by rw [hp,sq];exact mul_lt_mul_of_pos_left hY hX')
    (by rw [hp,show X*Y/X^2=Y/X by field_simp];exact hl.le)
    (by rw [show x*y/x^2=y/x by field_simp];exact hr.le)
  have h2 : y<u*X :=
    ((div_lt_iff₀ hx).mp hr).trans (mul_lt_mul_of_pos_left hX hu)
  have h3 : (y-Y)*X=y*(X-x) := by linarith
  have h4 := mul_lt_mul_of_pos_right hg hX'
  rw [mul_assoc ε,h3] at h4
  have h5 := mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right h2 (sub_pos.mpr hX)) he
  apply lt_of_lt_of_le _ h1
  apply lt_of_mul_lt_mul_right _ (by positivity : 0≤u*X)
  linarith only [h4,h5]

lemma log_cmp {s l u ε C : ℝ} (h : ∀ z ∈ Set.Icc l u, ε ≤ s*bellSlope z)
    (hs : s=1 ∨ s= -1) (hu : 0<u) (he : 0<ε)
    {k n : ℕ} (r : TmRow k n) (i j : Fin n) (hX : r.x i<r.x j)
    (hg : 5*u<ε*(min (3^(k+1)) r.M.minFac:ℕ))
    (hx : r.x i<r.y i) (hy : r.x j<r.y j)
    (hi : (r.y i:ℝ)/r.x i<u) (hj : l<(r.y j:ℝ)/r.x j)
    (h1 : |loss (r.y i) (r.x i) r.Q-C|<1) (h2 : |loss (r.y j) (r.x j) r.Q-C|<1)
    (wi : |r.W i|=((r.y i).choose (r.x i-1):ℤ)) (wj : |r.W j|=((r.y j).choose (r.x j-1):ℤ)) :
    3 < s*(log (|r.W j|:ℤ)-log (|r.W i|:ℤ)) := by
  have hxi : 0<r.x i := Nat.zero_lt_of_lt (lt_min (tm_row_props r i).1 (tm_row_props r i).2.1)
  have hxy := y_gap r i j hX hy
  have hp := (tm_row_factor r i).symm.trans (tm_row_factor r j)
  have h3 : r.y j ≤ r.y i := by
    have hm : 0 < min (3^(k+1)) r.M.minFac := lt_min (by positivity) (Nat.minFac_pos _)
    omega
  have h4 := hg.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxy) he.le)
  rw [Nat.cast_sub h3] at h4
  have h5 := dist_cmp h hu he (Nat.cast_pos.mpr hxi) (Nat.cast_lt.mpr hX)
    (Nat.cast_lt.mpr hy) hj hi (by exact_mod_cast hp) h4
  rw [← Nat.cast_mul,← tm_row_factor r i] at h5
  rw [log_formula (hxi.trans hX) hy (tm_row_factor r j) (tm_row_pos r) wj,
    log_formula hxi hx (tm_row_factor r i) (tm_row_pos r) wi]
  rw [abs_lt] at h1 h2
  rcases hs with rfl|rfl <;> linarith only [h1,h2,h5]
end Cluster
end

section
open Filter Topology
namespace Cluster


open Real

lemma log_sep {u v : ℤ} (hu : 0< |u|) (hv : 0< |v|)
    (h : 3<log (|v|:ℤ)-log (|u|:ℤ)) : 3*|u|< |v| := by
  have hu' : (0:ℝ)<(|u|:ℤ) := by exact_mod_cast hu
  have hv' : (0:ℝ)<(|v|:ℤ) := by exact_mod_cast hv
  have ht : log (3*(|u|:ℤ):ℝ)<log (|v|:ℤ) := by
    rw [Real.log_mul (by positivity) hu'.ne']
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),h]
  exact_mod_cast (Real.log_lt_log_iff (by positivity) hv').mp ht

lemma dom {ι : Type} [DecidableEq ι] (W : ι → ℤ) (S : Finset ι)
    (hs : S.Nonempty) (hp : ∀ j∈S, 0< |W j|)
    (h : ∀ j∈S, ∀ k∈S, j≠k → 3*|W j|< |W k| ∨ 3*|W k|< |W j|) :
    ∑ j∈S, W j≠0 := by
  have h0 : ∀ T⊆S, ∀ M : ℤ, 0≤M → (∀ j∈T, |W j|≤M) → ∑ j∈T, |W j|≤2*M := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hT M hm hu
      rcases T.eq_empty_or_nonempty with ht|ht
      · rw [ht,sum_empty];omega
      obtain ⟨j,hj,hmax⟩ := T.exists_max_image (fun j => |W j|) ht
      rw [← sum_erase_add T _ hj]
      have h1 := ih _ (erase_ssubset hj) ((erase_subset _ _).trans hT)
        (M/3) (by omega) (by
          intro k hk
          obtain ⟨hne,hk'⟩ := mem_erase.mp hk
          have := h k (hT hk') j (hT hj) hne
          have := hmax k hk'
          have := hp j (hT hj)
          have := hu j hj
          omega)
      have := hu j hj
      omega
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image (fun j => |W j|) hs
  have hj' := hp j hj
  have h1 := h0 (S.erase j) (erase_subset _ _) (|W j|/3) (by omega) (by
    intro k hk
    obtain ⟨hne,hk'⟩ := mem_erase.mp hk
    have := h k hk' j hj hne
    have := hmax k hk'
    omega)
  intro he
  have h2 := abs_sum_le_sum_abs W (S.erase j)
  rw [eq_neg_of_add_eq_zero_left ((sum_erase_add S W hj).trans he),abs_neg] at h2
  omega
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma near (hb : Inside a b) {l u : ℝ}
    (hl : l<(1/a b)/a b) (hu : (1/a b)/a b<u) :
    ∀ᶠ i in atTop, ∀ j∈(w i).fiber b,
      (w i).r.x j < (w i).r.y j ∧
      l < ((w i).r.y j:ℝ)/(w i).r.x j ∧ ((w i).r.y j:ℝ)/(w i).r.x j < u ∧
      |loss ((w i).r.y j) ((w i).r.x j) (Q w i) - targetLoss (a b)|<1 := by
  refine t.all_lim b fun j hj => ?_
  have hx := t.lim b j hj
  have hy := t.y hb.1 j hj
  have hh := lim_loss t.top (fun i => tm_row_pos _) hx hy hb.1 hb.2
  unfold TmLim at hx hy
  have hg := hy.div hx hb.1.ne'
  filter_upwards [hx.eventually_lt hy (tm_gap_real hb.1 hb.2),hg.eventually (lt_mem_nhds hl),
    hg.eventually (gt_mem_nhds hu),Metric.tendsto_nhds.mp hh 1 (by norm_num)] with i h1 h2 h3 h4
  have hq : 0<(Q w i:ℝ) := Nat.cast_pos.mpr (tm_row_pos _)
  rw [Real.dist_eq] at h4
  dsimp only [Pi.div_apply,Q] at h2 h3 hq
  rw [div_div_div_cancel_right₀ hq.ne'] at h2 h3
  exact ⟨Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hq).mp h1),h2,h3,h4⟩
end Track
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


theorem stationary (hb : Inside a b) : bellSlope ((1/a b)/a b)=0 := by
  by_contra hf
  have hr : 1 < (1/a b)/a b := (one_lt_div hb.1).mpr (tm_gap_real hb.1 hb.2)
  obtain ⟨s,l,u,ε,hs,hl,hu,he,h⟩ := slope_band hr hf
  have hu' : 0<u := by linarith
  have h1 := (eventually_all_finset (least a b)).mpr fun c hc =>
    t.near (mem.mp (mem_filter.mp hc).1)
      (by rwa [(mem_filter.mp hc).2] : l < (1/a c)/a c)
      (by rwa [(mem_filter.mp hc).2] : (1/a c)/a c < u)
  have h2 : Tendsto (fun i => ((min (3^((w i).k+1)) (w i).r.M.minFac : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp t.rough
  obtain ⟨i,hi,hc,hg,hz⟩ := (h1.and (t.coefficients.and
    ((h2.eventually (eventually_gt_atTop (5*u/ε))).and (t.every_zero hb)))).exists
  rw [group] at hz
  let S := univ.filter (fun j => (w i).tag j∈least a b)
  let r := (w i).r
  have h3 : 5*u<ε*(min (3^((w i).k+1)) r.M.minFac:ℕ) := by
    rw [div_lt_iff₀ he,mul_comm _ ε] at hg
    exact hg
  have h4 (j) (hj : j∈S) := hi _ (mem_filter.mp hj).2 j ((w i).mem.mpr rfl)
  have h5 (j) (hj : j∈S) := hc _ (mem_filter.mp (mem_filter.mp hj).2).1 j ((w i).mem.mpr rfl)
  have hp : ∀ j∈S, 0 < |r.W j| := by
    intro j hj
    change 0 < |(w i).r.W j|
    rw [h5 j hj]
    exact_mod_cast Nat.choose_pos ((Nat.sub_le _ _).trans (h4 j hj).1.le)
  have h6 : ∀ j∈S, ∀ k∈S, r.x j<r.x k →
      3*|r.W j| < |r.W k| ∨ 3*|r.W k| < |r.W j| := by
    intro j hj k hk hx
    obtain ⟨h7,_,h8,h9⟩ := h4 j hj
    obtain ⟨h10,h11,_,h12⟩ := h4 k hk
    rw [(mem_filter.mp (mem_filter.mp hj).2).2] at h9
    rw [(mem_filter.mp (mem_filter.mp hk).2).2] at h12
    have hh := log_cmp h hs hu' he r j k hx h3 h7 h10 h8 h11 h9 h12 (h5 _ hj) (h5 _ hk)
    rcases hs with rfl|rfl
    · exact .inl (log_sep (hp _ hj) (hp _ hk) (by linarith only [hh]))
    exact .inr (log_sep (hp _ hk) (hp _ hj) (by linarith only [hh]))
  refine dom r.W S ?_ hp ?_ hz
  · obtain ⟨j,hj⟩ := (w i).onto b
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,by rw [hj];exact mem_filter.mpr ⟨mem.mpr hb,rfl⟩⟩⟩
  intro j hj k hk hn
  rcases lt_or_gt_of_ne ((tm_row_inj r).ne hn) with hh|hh
  · exact h6 _ hj _ hk hh
  exact (h6 _ hk _ hj hh).symm

end Track
end Cluster
end

section
open Filter Topology
namespace Cluster


lemma composite_sq {k n : ℕ} (r : TmRow k n) : r.M.minFac^2 ≤ r.M := by
  have hp := Nat.minFac_prime r.large.ne'
  obtain ⟨f,hf⟩ := Nat.minFac_dvd r.M
  have h : 1<f := by
    by_contra! hh
    have h0 : f≠0 := by intro he;rw [he,mul_zero] at hf;have := r.large;omega
    rw [show f=1 from by omega,mul_one] at hf
    have hm : r.M.Prime := hf.symm ▸ hp
    exact prime_cofactor hm (by intro he;exact r.free (by rw [he])) k r.he
  have hh := Nat.minFac_le_of_dvd h (dvd_of_mul_left_eq _ hf.symm)
  exact (sq r.M.minFac).le.trans ((Nat.mul_le_mul_left _ hh).trans_eq hf.symm)

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t

theorem full : ∃ b, a b=1 := by
  apply t.diagonal
  have h : ∀ᶠ i in atTop, ∃ j : Fin (w i).n, ((w i).r.x j:ℝ)/(Q w i) ≤ 1/3 := by
    filter_upwards [t.rough.eventually (eventually_ge_atTop 9)] with i hi
    let r := (w i).r
    obtain ⟨j,hj⟩ := tw_low (d:=r.M.minFac) r
      (.inr ⟨Nat.minFac_prime r.large.ne',Nat.minFac_dvd _⟩)
    have h1 : 3*r.x j ≤ r.Q := by
      rw [TmRow.Q,Nat.le_sqrt,← sq,mul_pow]
      exact Nat.mul_le_mul (le_min_iff.mp hi).1
        ((Nat.pow_le_pow_left hj 2).trans (composite_sq r))
    refine ⟨j,?_⟩
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (tm_row_pos _)) (by norm_num),one_mul,mul_comm]
    exact_mod_cast h1
  obtain ⟨j,hj⟩ := t.capture h
  exact ⟨j,((t.range j).1.eq_or_lt.resolve_right (fun hp => hj.not_gt (t.central _ hp))).symm⟩

lemma ratio_bound (hb : Inside a b) : 1<(1/a b)/a b ∧ (1/a b)/a b≤36 := by
  have h := t.central _ hb.1
  refine ⟨(one_lt_div hb.1).mpr (tm_gap_real hb.1 hb.2),?_⟩
  rw [div_le_iff₀ hb.1,div_le_iff₀ hb.1]
  nlinarith

lemma same {c : Fin m} (hb : Inside a b) (hc : Inside a c) : a b=a c := by
  obtain ⟨hb1,hb2⟩ := t.ratio_bound hb
  obtain ⟨hc1,hc2⟩ := t.ratio_bound hc
  have he : (1/a b)/a b=(1/a c)/a c := by
    rcases le_total ((1/a b)/a b) ((1/a c)/a c) with h|h
    · have := bell_gap hb1 h hc2
      linarith only [this,h,t.stationary hb,t.stationary hc]
    have := bell_gap hc1 h hb2
    linarith only [this,h,t.stationary hb,t.stationary hc]
  field_simp [hb.1,hc.1] at he
  simp only [one_div,inv_inj] at he
  nlinarith [hb.1,hc.1]

lemma irrational_ratio (hb : Inside a b) {g h : ℕ} (hg : 0<g) :
    (1/a b)/a b ≠ (h:ℝ)/g := by
  intro he
  have h1 := (t.ratio_bound hb).1
  rw [he] at h1
  exact Profile.nonzero hg h1 (he ▸ t.stationary hb)

end Track
end Cluster
end

section
open Filter Topology
namespace Cluster


abbrev Pred := ∀ {k n : ℕ}, TmRow k n → Prop

lemma bundle (F : Pred) {k n : ℕ} (r : TmRow k n) {c B : ℕ} (hneg : ¬F r)
    (hq : c≤r.Q) (hs : ∀ S, Apart r c S → S.card≤B) :
    ∃ m, m≤B ∧ ∃ d, ∃ C : Cover d c m, ¬F C.w.r := by
  classical
  let T := univ.filter (Apart r c)
  have he : (∅ : Finset (Fin n)) ∈ T :=
    mem_filter.mpr ⟨mem_univ _,by simp [Apart]⟩
  obtain ⟨S,hS,hm⟩ := T.exists_max_image Finset.card ⟨_,he⟩
  have ha := (mem_filter.mp hS).2
  have hx (i : Fin n) : ∃ j:S, c*Nat.dist (r.x i) (r.x j)<r.Q := by
    by_contra! hf
    have hf' (j) (hj : j∈S) := hf ⟨j,hj⟩
    have hi : i∉S := by
      intro h'
      have h0 := hf' i h'
      simp [Nat.dist] at h0
      exact (tm_row_pos r).ne' h0
    have h1 : insert i S ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j hj l hl hn
      rcases mem_insert.mp hj with hj'|hj' <;> rcases mem_insert.mp hl with hl'|hl'
      · exact (hn (hj'.trans hl'.symm)).elim
      · rw [hj'];exact hf' _ hl'
      · rw [hl',Nat.dist_comm];exact hf' _ hj'
      exact ha _ hj' _ hl' hn
    have ht := hm _ h1
    rw [card_insert_of_notMem hi] at ht
    omega
  choose f hf using hx
  have hsur : Function.Surjective f := by
    intro i
    refine ⟨i,Subtype.ext (Classical.byContradiction fun hn => ?_)⟩
    exact (hf i).not_ge (ha _ i.property _ (f i).property (Ne.symm hn))
  let e := equivFin S
  let w : Row S.card := ⟨k,n,r,e ∘ f,e.surjective.comp hsur⟩
  refine ⟨S.card,hs _ ha,3^(k+1),⟨w,.inl rfl,hq,fun j => (e.symm j).val,?_⟩,hneg⟩
  intro i
  change c*Nat.dist (r.x i) (r.x (e.symm (e (f i)))) < r.Q
  rw [e.symm_apply_apply]
  exact hf i


lemma uniform_aux (F : Pred)
    (h : ∀ {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ}, Track w a → ∀ᶠ i in atTop, F (w i).r)
    (m : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ d, ∀ C : Cover d c m, F C.w.r := by
  by_contra hf
  rw [not_eventually,frequently_atTop] at hf
  push Not at hf
  choose c hc d w hw using hf
  have hc' := tendsto_atTop_mono hc tendsto_id
  obtain ⟨a,ha,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq (fun i => (w i).point_mem)
  have h1 := hc'.comp hφ.tendsto_atTop
  have hq := tendsto_atTop_mono (fun i => (w (φ i)).large) h1
  have h2 : Track (fun i => (w (φ i)).w) a := by
    refine ⟨hq,fun b => ⟨ha.1 b,ha.2 b⟩,?_⟩
    intro b j hj
    have he : Tendsto (fun i => ((c (φ i):ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.comp h1).inv_tendsto_atTop
    have h3 := tendsto_pi_nhds.mp ht b
    have h4 := h3.sub he
    have h5 := h3.add he
    rw [sub_zero] at h4;rw [add_zero] at h5
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h5
    · filter_upwards [h1.eventually (eventually_gt_atTop 0)] with i hi
      have hh := (abs_le.mp ((w (φ i)).close hi (hj i))).1
      dsimp only [Function.comp_def]
      linarith only [hh]
    filter_upwards [h1.eventually (eventually_gt_atTop 0)] with i hi
    have hh := (abs_le.mp ((w (φ i)).close hi (hj i))).2
    dsimp only [Function.comp_def]
    linarith only [hh]
  obtain ⟨i,hi⟩ := (h h2).exists
  exact hw (φ i) hi

lemma uniform (F : Pred)
    (h : ∀ {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ}, Track w a → ∀ᶠ i in atTop, F (w i).r)
    (B : ℕ) : ∀ᶠ c : ℕ in atTop, ∀ k n, ∀ r : TmRow k n, c ≤ r.Q →
    (∀ S, Apart r c S → S.card≤B) → F r := by
  have hh := (eventually_all_finset (range (B+1))).mpr fun m _ => uniform_aux F h m
  filter_upwards [hh] with c hc k n r hq hs
  by_contra hf
  obtain ⟨m,hm,d,C,hC⟩ := bundle F r hf hq hs
  exact hC (hc m (mem_range.mpr (Nat.lt_succ_of_le hm)) d C)
end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


def Locus (z : ℝ) := z=0 ∨ (0<z ∧ z<1 ∧ bellSlope ((1/z)/z)=0)

lemma shape : ∃ z, Locus z ∧ ∀ j, a j=0 ∨ a j=z ∨ a j=1 := by
  by_cases h : ∃ c, Inside a c
  · obtain ⟨c,hc⟩ := h
    refine ⟨a c,.inr ⟨hc.1,hc.2,t.stationary hc⟩,?_⟩
    intro j
    rcases (t.range j).1.eq_or_lt with he|hp
    · exact .inl he.symm
    rcases (t.range j).2.eq_or_lt with he|hl
    · exact .inr (.inr he)
    exact .inr (.inl (t.same ⟨hp,hl⟩ hc))
  refine ⟨0,.inl rfl,?_⟩
  intro j
  rcases (t.range j).1.eq_or_lt with he|hp
  · exact .inl he.symm
  exact .inr (.inr ((t.range j).2.eq_or_lt.resolve_right (fun hl => h ⟨j,hp,hl⟩)))

def Confined (ε : ℝ) {k n : ℕ} (r : TmRow k n) :=
  (∃ j, 1-ε < (r.x j:ℝ)/r.Q) ∧ ∃ z, Locus z ∧
    ∀ j, (r.x j:ℝ)/r.Q < ε ∨ |(r.x j:ℝ)/r.Q-z|<ε ∨ 1-ε < (r.x j:ℝ)/r.Q

lemma confined {ε : ℝ} (hε : 0<ε) : ∀ᶠ i in atTop, Confined ε (w i).r := by
  obtain ⟨b,hb⟩ := t.full
  obtain ⟨z,hz,hh⟩ := t.shape
  have h1 := t.lim b (fun i => (w i).low b) fun i => ((w i).lo b).1
  rw [TmLim,hb] at h1
  have h2 : ∀ᶠ i in atTop, ∀ c, ∀ j∈(w i).fiber c,
      |((w i).r.x j:ℝ)/(Q w i)-a c|<ε := by
    refine eventually_all.mpr fun c => t.all_lim c fun j hj => ?_
    have ht := t.lim c j hj
    unfold TmLim at ht
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht ε hε
  filter_upwards [h1.eventually (lt_mem_nhds (show 1-ε<1 by linarith)),h2] with i hi hi'
  refine ⟨⟨_,hi⟩,z,hz,?_⟩
  intro j
  have h3 := hi' _ j ((w i).mem.mpr rfl)
  change ((w i).r.x j:ℝ)/Q w i < ε ∨ _ ∨ 1-ε < ((w i).r.x j:ℝ)/Q w i
  rcases hh ((w i).tag j) with he|he|he
  · rw [he,abs_lt] at h3
    exact .inl (by linarith)
  · rw [he] at h3
    exact .inr (.inl h3)
  rw [he,abs_lt] at h3
  exact .inr (.inr (by linarith))

end Track

theorem alternatives {ε : ℝ} (hε : 0<ε) (B : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ k n, ∀ r : TmRow k n, c ≤ r.Q →
    (∀ S, Apart r c S → S.card≤B) → Track.Confined ε r :=
  uniform (fun r => Track.Confined ε r) (fun h => h.confined hε) B

end Cluster
end

section
open Filter Topology
namespace Cluster

namespace Track
variable {m : ℕ} {w : ℕ → Row m} {a : Fin m → ℝ} (t : Track w a)
  {b : Fin m}
include t


lemma near_equal {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ i in atTop, ∃ j, ((w i).r.y j:ℝ) < (1+ε)*(w i).r.x j := by
  obtain ⟨b,hb⟩ := t.full
  let j := fun i => (w i).low b
  have hj : ∀ i, j i∈(w i).fiber b := fun i => ((w i).lo b).1
  have hx := t.lim b j hj
  have hy := t.y (show 0<a b by rw [hb];norm_num) j hj
  rw [TmLim,hb] at hx hy
  filter_upwards [hy.eventually_lt (hx.const_mul (1+ε)) (by linarith)] with i hi
  have hq : (0:ℝ)<(w i).r.Q := Nat.cast_pos.mpr (tm_row_pos _)
  dsimp only [Q] at hi
  rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hq] at hi
  exact ⟨_,hi⟩
end Track

lemma square_close {k n : ℕ} (r : TmRow k n) (j : Fin n)
    {ε : ℝ} (h : (r.y j:ℝ) < (1+ε)*r.x j) :
    ∃ f ∈ r.M.divisors, (f:ℝ)^2 < (1+ε)*(3^(k+1)*(r.M:ℝ)) ∧
      3^(k+1)*(r.M:ℝ) < (1+ε)*(f:ℝ)^2 := by
  have he := (tm_row_props r j).2.2
  have hx : (0:ℝ)<r.x j := Nat.cast_pos.mpr
    (Nat.zero_lt_of_lt (lt_min (tm_row_props _ _).1 (tm_row_props _ _).2.1))
  have hf : 0<(1+ε) := pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt h) hx.le
  have hy : (r.x j:ℝ) ≤ r.y j := Nat.cast_le.mpr (min_le_max)
  have ha : (r.x j:ℝ) ≤ (r.e j).val.1 := Nat.cast_le.mpr (min_le_right _ _)
  have hb : ((r.e j).val.1:ℝ) ≤ r.y j := Nat.cast_le.mpr (le_max_right _ _)
  have hp : 3^(k+1)*(r.M:ℝ)=(r.x j:ℝ)*r.y j := by exact_mod_cast tm_row_factor r j
  refine ⟨_,Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ he, (Nat.zero_lt_of_lt r.large).ne'⟩,?_⟩
  rw [hp]
  constructor
  · exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) hb 2)
      (by nlinarith only [mul_lt_mul_of_pos_right h (hx.trans_le hy)])
  exact lt_of_lt_of_le (show (r.x j:ℝ)*r.y j < (1+ε)*(r.x j:ℝ)^2 by
    nlinarith only [mul_lt_mul_of_pos_left h hx]) (by gcongr)
end Cluster
end

section
open Filter Topology
namespace Cluster


theorem narrow_square (B : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∃ c : ℕ, 0<c ∧ ∀ k L R p H : ℕ, 1<L*R → ¬3 ∣ L*R →
      L.divisors.card≤B → c^2 ≤ 3^(k+1)*(L*R) →
      2*c<p → (c+1)*R.primeFactorsList.length*H < p →
      (∀ q ∈ R.primeFactorsList, p≤q ∧ q≤p+H) → a (3^k*(L*R))=1 →
      ∃ f ∈ (L*R).divisors, (f:ℝ)^2 < (1+ε)*(3^(k+1)*((L*R:ℕ):ℝ)) ∧
        3^(k+1)*((L*R:ℕ):ℝ) < (1+ε)*(f:ℝ)^2 := by
  have hh := uniform (fun r => ∃ j, (r.y j:ℝ) < (1+ε)*r.x j)
    (fun h => h.near_equal hε) (2*B*1+1)
  obtain ⟨c,hc,hc'⟩ := ((eventually_gt_atTop 0).and hh).exists
  refine ⟨c,hc,?_⟩
  intro k L R p H hM h3 hb hq hp hw hr he
  let w : TmRow k (tmTerms (L*R)).card := ⟨L*R,hM,h3,he,(equivFin _).symm⟩
  rw [sq] at hq
  have hS : ∀ S, Apart w c S → S.card≤2*B*1+1 := by
    intro S ha
    by_contra! hf
    obtain ⟨T,ht,hcard,hs⟩ := fiber w rfl hb S hf ha
    exact hcard.not_ge (no_pair hp hc hw hr ht hs)
  obtain ⟨j,hj⟩ := hc' k _ w (Nat.le_sqrt.mpr hq) hS
  exact square_close w j hj

end Cluster
end

end
end A268298
