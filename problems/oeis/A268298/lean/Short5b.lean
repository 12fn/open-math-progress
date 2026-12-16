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

lemma choose_dvd_aux {d i b p : ℕ} (hp : p.Prime) (hd : p^b ∣ d) (hd0 : 0 < d)
    (hi : 0 < i) (hlt : i < p^b) : p ∣ d.choose i := by
  have hh : p^b ∣ d.choose i * i := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hd _
  by_contra hn
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hi
    (((hp.coprime_iff_not_dvd.mpr hn).pow_left b).dvd_of_dvd_mul_left hh))

lemma alt_choose {d b p : ℕ} (hp : p.Prime) (hd : p^b ∣ d+1)
    {i : ℕ} (hi : i < p^b) :
    (-1 : ℤ)^i * ↑(d.choose i) ≡ 1 [ZMOD p] := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : (↑((d+1).choose (i+1)) : ℤ) ≡ 0 [ZMOD p] :=
      Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast choose_dvd_aux hp hd (by omega) (by omega) hi)
    rw [Nat.choose_succ_succ', Nat.cast_add] at hh
    have ha := hh.mul_left ((-1 : ℤ)^i)
    rw [mul_add, mul_zero] at ha
    rw [pow_succ, mul_neg_one, neg_mul]
    exact (show -((-1 : ℤ)^i * ↑(d.choose (i+1))) ≡
        (-1 : ℤ)^i * ↑(d.choose i) [ZMOD p] from by
          rw [Int.modEq_iff_dvd, sub_neg_eq_add]
          exact Int.modEq_zero_iff_dvd.mp ha).trans (ih (by omega))

lemma F_mul {d e : ℕ} (hd : 0 < d) (he : 1 < e) :
    F d e * (↑(e-1) : ℤ) = -(↑d * ((-1 : ℤ)^(e-2) * ↑((d-1).choose (e-2)))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨j,rfl⟩ : ∃ j, e = j+2 := ⟨e-2,by omega⟩
  simp only [F,Nat.add_sub_cancel, Nat.succ_sub_one, show j+2-1 = j+1 by omega,
    mul_assoc, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq]
  push_cast
  rw [pow_succ]
  ring

lemma F_mod {d e p b : ℕ} (hp : p.Prime) (hd : p^b ∣ d) (hd0 : 0 < d)
    (he : 1 < e) (hc : ¬ p ∣ e-1) :
    F d e ≡ 0 [ZMOD (p:ℤ)^b] := by
  have h : p^b ∣ d.choose (e-1) * (e-1) := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
    obtain ⟨j,hj⟩ : ∃ j, e-1 = j+1 := ⟨e-2,by omega⟩
    rw [hj,← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hd _
  have hdv := ((hp.coprime_iff_not_dvd.mpr hc).pow_left b).dvd_of_dvd_mul_right h
  exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (by exact_mod_cast hdv) _)

lemma F_first {d e p b : ℕ} (hp : p.Prime) (hd : p^b ∣ d) (hd0 : 0 < d)
    (he : 1 < e) (hc : p ∣ e) (hlt : e ≤ p^b) :
    F d e ≡ ↑d [ZMOD (p:ℤ)^(b+1)] := by
  have hn : ¬ p ∣ e-1 := by
    intro h
    have := (Nat.dvd_sub_iff_right (show 1 ≤ e by omega) hc).mp h
    exact hp.not_dvd_one this
  have h0 := Int.modEq_zero_iff_dvd.mp (F_mod hp hd hd0 he hn)
  have h1 : (F d e * (e : ℤ)) ≡ 0 [ZMOD (p:ℤ)^(b+1)] := by
    rw [Int.modEq_zero_iff_dvd, pow_succ]
    exact mul_dvd_mul h0 (by exact_mod_cast hc)
  have h2 : p^b ∣ d-1+1 := by rwa [Nat.sub_add_cancel hd0]
  have hh := alt_choose hp h2 (i := e-2) (by omega)
  have h3 : F d e * (↑(e-1) : ℤ) ≡ -(d : ℤ) [ZMOD (p:ℤ)^(b+1)] := by
    rw [F_mul hd0 he]
    have h4 := (hh.mul_left' (c := (d : ℤ))).neg
    rw [mul_one] at h4
    apply h4.of_dvd
    rw [pow_succ]
    exact mul_dvd_mul (by exact_mod_cast hd) dvd_rfl
  rw [Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_one, mul_sub, mul_one] at h3
  simpa using h1.sub h3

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

lemma sum_prime_factor {L p : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (r : ℕ) (H : ℕ → ℕ → ℤ) :
    ∑ z ∈ (L*p^r).divisorsAntidiagonal, H z.1 z.2 =
      ∑ z ∈ L.divisorsAntidiagonal, ∑ j ∈ range (r+1),
        H (z.1*p^j) (z.2*p^(r-j)) := by
  rw [Nat.sum_divisorsAntidiagonal H, (hc.pow_right r).divisors_mul, sum_map,
    Nat.sum_divisorsAntidiagonal (fun f g => ∑ j ∈ range (r+1), H (f*p^j) (g*p^(r-j)))]
  let Q : ℕ × ℕ → ℤ := fun z => H (z.1*z.2) (L*p^r/(z.1*z.2))
  change (∑ x ∈ (L.divisors ×ˢ (p^r).divisors).attach, Q x.val) = _
  rw [sum_attach, sum_product]
  refine sum_congr rfl fun f hf => ?_
  rw [Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  have hjr := Nat.le_of_lt_succ (mem_range.mp hj)
  have hfd := (Nat.mem_divisors.mp hf).1
  have hf0 := Nat.pos_of_mem_divisors hf
  have he : L*p^r = f*p^j * (L/f * p^(r-j)) := by
    rw [mul_mul_mul_comm, Nat.mul_div_cancel' hfd, ← pow_add, Nat.add_sub_of_le hjr]
  dsimp [Q]
  rw [he, Nat.mul_div_cancel_left _ (Nat.mul_pos hf0 (pow_pos hp.pos _))]

lemma G_high_low {u v p s j : ℕ} (hp : p.Prime) (hu : 0 < u)
    (hv : 0 < v) (hvp : v < p) (hs : 0 < s) (hj : j ≤ s) :
    G (u*p^(2*s+1-j)) (v*p^j) ≡
      (if j = s then ↑(u*p^(s+1)) else 0) [ZMOD (p:ℤ)^(s+2)] := by
  let d := u*p^(2*s+1-j)
  let e := v*p^j
  have hp0 := hp.pos
  have hdiv : p^(2*s+1-j) ∣ d := dvd_mul_left _ _
  have hd0 : 0 < d := by unfold d; positivity
  have hle : p^(2*s+1-j) ≤ d := Nat.le_of_dvd hd0 hdiv
  have he0 : 0 < e := by unfold e; positivity
  have hel : e < p^(j+1) := by
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hvp (pow_pos hp0 _)
  have heg : e < p^(s+1) := hel.trans_le (Nat.pow_le_pow_right hp0 (by omega))
  have he' : e+1 < d := by
    by_cases he : j = 0
    · have heq : e = v := by simp [e,he]
      have hl : p^2 ≤ p^(2*s+1-j) := Nat.pow_le_pow_right hp0 (by omega)
      have hp2 := hp.two_le
      nlinarith
    · have hl := Nat.mul_le_mul_right (p^j) (show v+1 ≤ p by omega)
      have hpow : 1 < p^j := one_lt_pow₀ hp.one_lt he
      have hl' : p * p^j ≤ p^(2*s+1-j) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hp0 (by omega)
      unfold e
      rw [add_mul, one_mul] at hl
      omega
  have hd : d ≠ 1 := by omega
  have hf : F e d = 0 := by simp [F,Nat.choose_eq_zero_of_lt (by omega : e < d-1)]
  change G d e ≡ _ [ZMOD _]
  rw [G, B, hf, sub_zero, if_neg hd, add_zero]
  by_cases hj' : j = s
  · subst j
    have hpe : p ∣ e := dvd_mul_of_dvd_right (dvd_pow_self p hs.ne') _
    have he1 := hp.one_lt.trans_le (Nat.le_of_dvd he0 hpe)
    rw [if_pos rfl, if_neg he1.ne', sub_zero]
    have heq : d = u * p^(s+1) := by unfold d; rw [show 2*s+1-s=s+1 by omega]
    rw [← heq]
    exact F_first hp (by rw [heq]; exact dvd_mul_left _ _) hd0 he1 hpe heg.le
  · rw [if_neg hj']
    by_cases he : e = 1
    · simp [he,F]
    rw [if_neg he,sub_zero]
    refine F_mod hp ((pow_dvd_pow p (show s+2 ≤ 2*s+1-j by omega)).trans hdiv)
      hd0 (by omega) ?_
    by_cases hj0 : j = 0
    · have heq : e = v := by simp [e,hj0]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · have hdv : p ∣ e := dvd_mul_of_dvd_right (dvd_pow_self p hj0) _
      exact fun h => hp.not_dvd_one ((Nat.dvd_sub_iff_right he0 hdv).mp h)

lemma odd_block {u v p s : ℕ} (hp : p.Prime) (hu : 0 < u) (hup : u < p)
    (hv : 0 < v) (hvp : v < p) (hs : 0 < s) :
    (∑ j ∈ range (2*s+1+1), G (u*p^(2*s+1-j)) (v*p^j)) ≡
      (↑u - ↑v) * (p:ℤ)^(s+1) [ZMOD (p:ℤ)^(s+2)] := by
  let H := fun j => G (u*p^(2*s+1-j)) (v*p^j)
  have heq : (∑ j ∈ range (2*s+1+1), H j) =
      ∑ j ∈ range (s+1), (H j + H (2*s+1-j)) := by
    rw [show 2*s+1+1=s+1+(s+1) by omega, sum_range_add, sum_add_distrib]
    congr 1
    rw [← sum_range_reflect (fun j => H (s+1+j))]
    exact sum_congr rfl fun j hj => congrArg H (by have := mem_range.mp hj; omega)
  change (∑ j ∈ range (2*s+1+1), H j) ≡ _ [ZMOD _]
  rw [heq]
  have hh : (∑ j ∈ range (s+1), (H j + H (2*s+1-j))) ≡
      ∑ j ∈ range (s+1), ((if j = s then (↑(u*p^(s+1)) : ℤ) else 0) -
        (if j = s then (↑(v*p^(s+1)) : ℤ) else 0)) [ZMOD (p:ℤ)^(s+2)] := by
    apply Int.ModEq.sum
    intro j hj
    have hjs := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp [H]
    rw [show 2*s+1-(2*s+1-j) = j by omega, G_swap (u*p^j), ← sub_eq_add_neg]
    exact (G_high_low hp hu hv hvp hs hjs).sub (G_high_low hp hv hu hup hs hjs)
  simpa [sum_sub_distrib,sub_mul] using hh

lemma sigma_prime_to {p : ℕ} (hp : p.Prime) (L : ℕ) (hL : 0 < L) (h : 2*L < p) :
    ¬ p ∣ ∑ f ∈ L.divisors, f := by
  induction L using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow q r hq =>
    rw [Nat.sum_divisors_prime_pow hq]
    apply Nat.not_dvd_of_pos_of_lt
    · exact Finset.sum_pos (fun i _ => pow_pos hq.pos _) (nonempty_range_iff.mpr (by omega))
    · refine lt_of_le_of_lt ?_ h
      induction r with
      | zero => simp
      | succ r ih =>
        have hle : 2*q^r ≤ q^(r+1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ hq.two_le
        rw [sum_range_succ]
        have := ih (pow_pos hq.pos _) (by omega)
        omega
  | coprime a b ha hb hc ia ib =>
    have h1 := Nat.le_mul_of_pos_left b (by omega : 0 < a)
    have h2 := Nat.le_mul_of_pos_right a (by omega : 0 < b)
    rw [hc.sum_divisors_mul, hp.dvd_mul]
    exact not_or.mpr ⟨ia (by omega) (by omega), ib (by omega) (by omega)⟩

lemma odd_congruence {p k L s : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hL : 0 < L) (h3 : ¬3 ∣ L) (h : 3^(k+1)*L < p) :
    a (3^k*(L*p^(2*s+1))) - 1 ≡
      ((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f)) * (p : ℤ)^(s+1)
        [ZMOD (p:ℤ)^(s+2)] := by
  let t : ℕ := 3^(k+1)
  have ht : 3 ≤ t := by
    unfold t
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  change t*L < p at h
  have hp3 : 3 < p := by nlinarith
  have hLp : L < p := by nlinarith
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.ne
  have hc : ¬3 ∣ L*p^(2*s+1) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hcop : L.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hL hLp)).symm
  have hp0 := hp.pos
  rw [residual (by positivity) hc, sum_prime_factor hp hcop _ (fun f g => G (t*g) f)]
  have hh : (∑ z ∈ L.divisorsAntidiagonal, ∑ j ∈ range (2*s+1+1),
      G (t*(z.2*p^(2*s+1-j))) (z.1*p^j)) ≡
      ∑ z ∈ L.divisorsAntidiagonal, (↑(t*z.2) - ↑z.1) * (p : ℤ)^(s+1)
        [ZMOD (p:ℤ)^(s+2)] := by
    apply Int.ModEq.sum
    intro z hz
    have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
    have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
    have hf0 := Nat.pos_of_mem_divisors hf
    have hg0 := Nat.pos_of_mem_divisors hg
    have hfL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hf).1
    have hgL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hg).1
    simp_rw [← mul_assoc t]
    exact odd_block hp (Nat.mul_pos (by omega) hg0) ((Nat.mul_le_mul_left t hgL).trans_lt h)
      hf0 (by omega) hs
  rw [← sum_mul, sum_sub_distrib, Nat.sum_divisorsAntidiagonal' (fun _ g => (↑(t*g) : ℤ)),
    Nat.sum_divisorsAntidiagonal (fun f _ => (↑f : ℤ))] at hh
  simpa only [Nat.cast_mul, Nat.cast_sum, ← mul_sum, sub_mul, one_mul,t] using hh

theorem odd_large_prime {p k L s : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hL : 0 < L) (h3 : ¬3 ∣ L) (h : 3^(k+1)*L < p) :
    a (3^k*(L*p^(2*s+1))) ≠ 1 := by
  intro he
  have hh := odd_congruence hp hs hL h3 h
  have ht : 3 ≤ 3^(k+1) := by
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  have h2 : 2*L < p := by nlinarith
  have ht' : 3^(k+1) < p := by nlinarith
  rw [he, sub_self] at hh
  have hd := Int.modEq_zero_iff_dvd.mp hh.symm
  rw [pow_succ' (p:ℤ) (s+1), mul_dvd_mul_iff_right (by
    have := hp.pos
    positivity : (p:ℤ)^(s+1) ≠ 0), ← Nat.cast_one (R := ℤ),
    ← Nat.cast_sub (show 1 ≤ 3^(k+1) by omega), ← Nat.cast_mul, Int.natCast_dvd_natCast,
    hp.dvd_mul] at hd
  exact hd.elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (sigma_prime_to hp L hL h2)

def D (x y : ℕ) : ℤ := (-1 : ℤ)^(y-1) * ↑y * ↑(x.choose y)

lemma F_relate {x y : ℕ} (hy : 0 < y) :
    F x y * ((x : ℤ)-y+1) = D x y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  unfold F D
  simp only [Nat.succ_sub_one]
  by_cases h : j ≤ x
  · have hh := congrArg (fun a : ℕ => (a : ℤ)) (Nat.choose_succ_right_eq x j)
    simp only [Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at hh
    rw [Nat.cast_succ, show (x : ℤ) - (j+1)+1 = x-j by ring, mul_assoc, ← hh]
    ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : x < j),
      Nat.choose_eq_zero_of_lt (by omega : x < j+1)]

lemma F_second_dvd {x y p b : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hy0 : 0 < y) (h : p^b ∣ y) : (p:ℤ)^b ∣ F x y := by
  have hxy : (p:ℤ) ∣ (x:ℤ)-y := dvd_sub (by exact_mod_cast hx) (by exact_mod_cast hy)
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right b
    (b := (x : ℤ)-y+1)
  · intro hh
    have h1 := (dvd_add_right hxy).mp hh
    exact hp.not_dvd_one (by exact_mod_cast h1)
  rw [F_relate hy0, D]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by exact_mod_cast h) _) _

lemma D_scale {x y p s : ℕ} (hp : p.Prime) (hy : 0 < y) :
    D (x*p^s) (y*p^s) ≡ (p:ℤ)^s * D x y [ZMOD (p:ℤ)^(s+1)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hs : (-1 : ℤ)^(y*p^s-1) ≡ (-1 : ℤ)^(y-1) [ZMOD p] := by
    by_cases h : p = 2
    · subst p
      have h0 : (-1 : ℤ) ≡ 1 [ZMOD (↑(2 : ℕ) : ℤ)] := by decide
      simpa using (h0.pow (y*2^s-1)).trans (by simpa using (h0.pow (y-1)).symm)
    · have he : y*p^s-1 = (y-1)*p^s + (p^s-1) := by
        rw [Nat.sub_mul, one_mul]
        have := Nat.le_mul_of_pos_left (p^s) hy
        have : 0 < p^s := by positivity
        omega
      have hodd := (hp.odd_of_ne_two h).pow (n := s)
      have hev : Even (p^s-1) := by obtain ⟨a,ha⟩ := hodd; exact ⟨a,by omega⟩
      rw [he, pow_add, mul_comm (y-1), pow_mul, hodd.neg_one_pow, hev.neg_one_pow, mul_one]
  have hh := Choose.choose_pow_mul_pow_mul_modEq_choose (k := s) (a := x) (b := y) (p := p)
  rw [mul_comm (p^s) x, mul_comm (p^s) y] at hh
  have h := ((hs.mul_right (y:ℤ)).mul hh).mul_left' (c := (p:ℤ)^s)
  rw [D,D,Nat.cast_mul, Nat.cast_pow, pow_succ]
  convert h using 1
  ring

lemma F_scale {x y p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hy : 0 < y) :
    F (x*p^s) (y*p^s) ≡ (p:ℤ)^s * D x y [ZMOD (p:ℤ)^(s+1)] := by
  have hp0 := hp.pos
  have hd (n : ℕ) : p ∣ n*p^s := dvd_mul_of_dvd_right (dvd_pow_self _ hs.ne') _
  have hy' : 0 < y*p^s := by positivity
  apply Int.ModEq.trans _ (D_scale hp hy)
  rw [← F_relate hy', Int.modEq_iff_dvd, mul_add, mul_one, add_sub_cancel_right, pow_succ]
  exact mul_dvd_mul (F_second_dvd hp (hd x) (hd y) hy' (dvd_mul_left _ _))
    (dvd_sub (by exact_mod_cast hd x) (by exact_mod_cast hd y))

lemma prime_split_aux {p : ℕ} (hp : p.Prime) (a b : ℕ) (m n : ℕ)
    (ha : ¬p^a ∣ m) (hd : p^(a+b) ∣ m*n) : p^(b+1) ∣ n := by
  induction a generalizing m with
  | zero => simp at ha
  | succ a ih =>
    by_cases h : p ∣ m
    · obtain ⟨u,rfl⟩ := h
      rw [Nat.succ_add, pow_succ', mul_assoc] at hd
      refine ih u (fun h' => ha ?_) ((mul_dvd_mul_iff_left hp.pos.ne').mp hd)
      rw [pow_succ']
      exact mul_dvd_mul_left _ h'
    · apply ((hp.coprime_iff_not_dvd.mpr h).pow_left (b+1)).dvd_of_dvd_mul_left
      exact dvd_trans (pow_dvd_pow _ (by omega : b+1 ≤ a+1+b)) hd

lemma G_end {p s d e : ℕ} (hp : p.Prime) (hd : p^(2*s) ∣ d)
    (hd0 : 0 < d) (he : 0 < e) (he' : e < p^s) :
    G d e ≡ 0 [ZMOD (p:ℤ)^(s+1)] := by
  have h := Nat.le_of_dvd hd0 hd
  rw [mul_comm 2, pow_mul] at h
  have hx : e < d-1 := by
    have : e+1 < d := by nlinarith
    omega
  rw [G, B, if_neg (by omega : d ≠ 1), add_zero, show F e d = 0 by
    simp [F,Nat.choose_eq_zero_of_lt hx], sub_zero]
  by_cases h1 : e = 1
  · simp [h1,F]
  rw [if_neg h1, sub_zero, F, Int.modEq_zero_iff_dvd]
  apply dvd_mul_of_dvd_right
  suffices p^(s+1) ∣ d.choose (e-1) by exact_mod_cast this
  apply prime_split_aux hp s s (e-1) _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0.ne'
  rw [show e-1 = e-2+1 by omega, mul_comm, ← Nat.add_one_mul_choose_eq, ← two_mul]
  exact dvd_mul_of_dvd_left hd _

lemma G_both {p s d e : ℕ} (hp : p.Prime) (hs : 0 < s) (hd : p^s ∣ d)
    (he : p ∣ e) (hd0 : 0 < d) (he0 : 0 < e) :
    G d e ≡ 0 [ZMOD (p:ℤ)^s] := by
  have hd' := (dvd_pow_self p hs.ne').trans hd
  have h1 := hp.one_lt.trans_le (Nat.le_of_dvd he0 he)
  have h2 := hp.one_lt.trans_le (Nat.le_of_dvd hd0 hd')
  rw [G,if_neg h1.ne', if_neg h2.ne', sub_zero, add_zero, B, Int.modEq_zero_iff_dvd]
  apply dvd_sub _ (F_second_dvd hp he hd' hd0 hd)
  apply Int.modEq_zero_iff_dvd.mp (F_mod hp hd hd0 h1 _)
  exact fun hh => hp.not_dvd_one ((Nat.dvd_sub_iff_right he0 he).mp hh)

lemma G_outer {p s d e u v a b : ℕ} (hp : p.Prime)
    (ha : s < a) (ha' : 2*s ≤ a+b) (hu : 0 < u) (hv : 0 < v)
    (hv' : v < p^s) (hd : d = u*p^a) (he : e = v*p^b) :
    G d e ≡ 0 [ZMOD (p:ℤ)^(s+1)] := by
  subst d e
  have hp0 := hp.pos
  by_cases h : b = 0
  · rw [h,pow_zero,mul_one]
    exact G_end hp (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : 2*s ≤ a)) _)
      (by positivity) hv hv'
  exact G_both hp (by omega) (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) _)
    (dvd_mul_of_dvd_right (dvd_pow_self p h) _) (by positivity) (by positivity)

lemma even_block {p s u v : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hu : 0 < u) (hv : 0 < v) (hu' : u < p^s) (hv' : v < p^s) :
    (∑ j ∈ range (2*s+1), G (u*p^(2*s-j)) (v*p^j)) ≡
      (p:ℤ)^s * (D u v - D v u) [ZMOD (p:ℤ)^(s+1)] := by
  have hh : (∑ j ∈ range (2*s+1), G (u*p^(2*s-j)) (v*p^j)) ≡
      ∑ j ∈ range (2*s+1), (if j = s then (p:ℤ)^s * (D u v - D v u) else 0)
        [ZMOD (p:ℤ)^(s+1)] := by
    apply Int.ModEq.sum
    intro j hj
    have hj' := mem_range.mp hj
    split
    next h =>
      subst j
      have h1 := one_lt_pow₀ hp.one_lt hs.ne'
      rw [show 2*s-s=s by omega, G, if_neg (by nlinarith : v*p^s ≠ 1),
        if_neg (by nlinarith : u*p^s ≠ 1), sub_zero, add_zero, B, mul_sub]
      exact (F_scale hp hs hv).sub (F_scale hp hs hu)
    next h =>
      rcases lt_or_gt_of_ne h with h|h
      · exact G_outer (u := u) (a := 2*s-j) (b := j) hp (by omega) (by omega)
          hu hv hv' rfl rfl
      · rw [G_swap]
        simpa using (G_outer (a := j) (b := 2*s-j) hp h (by omega)
          hv hu hu' rfl rfl).neg
  simpa [show s < 2*s+1 by omega] using hh

def central (t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal, (D (t*z.2) z.1 - D z.1 (t*z.2))

lemma even_congruence {p k L s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 0 < s) (hL : 0 < L) (h3 : ¬3 ∣ L) (hcop : L.Coprime p)
    (h : 3^(k+1)*L < p^s) :
    a (3^k*(L*p^(2*s))) - 1 ≡
      (p:ℤ)^s * central (3^(k+1)) L [ZMOD (p:ℤ)^(s+1)] := by
  let t := 3^(k+1)
  have ht : 0 < t := by unfold t; positivity
  change t*L < p^s at h
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have hc : ¬3 ∣ L*p^(2*s) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hp0 := hp.pos
  rw [residual (by positivity) hc, sum_prime_factor hp hcop _ (fun f g => G (t*g) f),
    central, mul_sum]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
  have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
  have hf0 := Nat.pos_of_mem_divisors hf
  have hg0 := Nat.pos_of_mem_divisors hg
  have hfL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hf).1
  have hgL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hg).1
  simp_rw [← mul_assoc t]
  exact even_block hp hs (Nat.mul_pos ht hg0) hf0 ((Nat.mul_le_mul_left t hgL).trans_lt h)
    ((hfL.trans (Nat.le_mul_of_pos_left L ht)).trans_lt h)

theorem even_obstruction {p k L s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 0 < s) (hL : 0 < L) (h3 : ¬3 ∣ L) (hcop : L.Coprime p)
    (h : 3^(k+1)*L < p^s) (he : a (3^k*(L*p^(2*s))) = 1) :
    (p:ℤ) ∣ central (3^(k+1)) L := by
  have hh := even_congruence hp hp3 hs hL h3 hcop h
  rw [he, sub_self] at hh
  have hd := Int.modEq_zero_iff_dvd.mp hh.symm
  rw [pow_succ, mul_dvd_mul_iff_left (by
    have := hp.pos
    positivity : (p:ℤ)^s ≠ 0)] at hd
  exact hd

theorem even_pure {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 0 < s) (h : 3^(k+1) < p^s) : a (3^k*p^(2*s)) ≠ 1 := by
  intro he
  have hh := even_obstruction (L := 1) (k := k) hp hp3 hs (by decide) (by decide)
    (by simp) (by simpa using h) (by simpa using he)
  have ht : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (by omega)
  have hd : p ∣ 3^(k+1) := by
    simp [central,D,Nat.choose_eq_zero_of_lt ht] at hh
    exact_mod_cast hh
  exact hp3 ((Nat.prime_three.eq_one_or_self_of_dvd p
      (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)

lemma lift_poly {R : Type*} [CommRing R] {x y : R} {p : ℕ}
    (h : (p:R) ∣ x-y) (a : ℕ) :
    (p:R)^(a+1) ∣ x^(p^a) - y^(p^a) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [pow_succ p a, pow_mul, pow_mul, ← geom_sum₂_mul, pow_succ' (p:R) (a+1)]
    exact mul_dvd_mul (dvd_geom_sum₂_self ((dvd_pow_self _ (by omega : a+1 ≠ 0)).trans ih)) ih

lemma choose_lift {p x a : ℕ} (hp : p.Prime) (hx : p^a ∣ x) (y : ℕ) :
    (↑((x*p).choose (y*p)) : ℤ) ≡ ↑(x.choose y) [ZMOD (p:ℤ)^(a+1)] := by
  have hh : (p:ℤ[X]) ∣ (X+1)^p - (X^p+1) := by
    rw [← map_natCast (C : ℤ →+* ℤ[X]), C_dvd_iff_dvd_coeff]
    intro j
    rw [coeff_sub, coeff_X_add_one_pow, coeff_add, coeff_X_pow, coeff_one]
    rcases lt_trichotomy j p with hj|rfl|hj
    · rcases eq_or_ne j 0 with rfl|h
      · simp [hp.ne_zero.symm]
      · simp only [if_neg hj.ne, if_neg h, add_zero, sub_zero]
        exact_mod_cast hp.dvd_choose_self h hj
    · simp [hp.ne_zero]
    · simp [Nat.choose_eq_zero_of_lt hj,hj.ne',show j ≠ 0 by omega]
  have hh' : (p:ℤ[X])^(a+1) ∣ (X+1)^(x*p) - (expand ℤ p) ((X+1)^x) := by
    obtain ⟨m,rfl⟩ := hx
    rw [map_pow,map_add,expand_X,map_one, mul_comm _ p, pow_mul, pow_mul, pow_mul,
      ← geom_sum₂_mul]
    exact dvd_mul_of_dvd_right (lift_poly hh a) _
  rw [← map_natCast (C : ℤ →+* ℤ[X]), ← map_pow, C_dvd_iff_dvd_coeff] at hh'
  specialize hh' (y*p)
  rw [coeff_sub, coeff_expand_mul hp.pos, coeff_X_add_one_pow, coeff_X_add_one_pow] at hh'
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hh')

lemma F_both_dvd {p x y a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hx : p^a ∣ x) (hy : p^b ∣ y)
    (hx0 : 0 < x) (hy0 : 0 < y) :
    (p:ℤ)^max a b ∣ F x y := by
  have h1 := (dvd_pow_self p ha.ne').trans hx
  have h2 := (dvd_pow_self p hb.ne').trans hy
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact F_second_dvd hp h1 h2 hy0 hy
  · rw [max_eq_left h]
    exact Int.modEq_zero_iff_dvd.mp (F_mod hp hx hx0
      (hp.one_lt.trans_le (Nat.le_of_dvd hy0 h2))
      (fun h' => hp.not_dvd_one ((Nat.dvd_sub_iff_right hy0 h2).mp h')))

lemma F_D_mod {p x y a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hx : p^a ∣ x) (hy : p^b ∣ y)
    (hx0 : 0 < x) (hy0 : 0 < y) :
    F x y ≡ D x y [ZMOD (p:ℤ)^(a+b)] := by
  rw [← F_relate hy0, Int.modEq_iff_dvd, mul_add, mul_one, add_sub_cancel_right,
    show a+b = max a b + min a b by omega, pow_add]
  apply mul_dvd_mul (F_both_dvd hp ha hb hx hy hx0 hy0)
  exact dvd_sub (by exact_mod_cast (pow_dvd_pow p (min_le_left a b)).trans hx)
    (by exact_mod_cast (pow_dvd_pow p (min_le_right a b)).trans hy)

lemma F_lift {p x y a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hx : p^a ∣ x) (hy : p^b ∣ y)
    (hx0 : 0 < x) (hy0 : 0 < y) :
    F (x*p) (y*p) ≡ F x y * p [ZMOD (p:ℤ)^(a+b+1)] := by
  have hp0 := hp.pos
  have hx' : p^(a+1) ∣ x*p := by rw [pow_succ]; exact mul_dvd_mul_right hx _
  have hy' : p^(b+1) ∣ y*p := by rw [pow_succ]; exact mul_dvd_mul_right hy _
  have he : (-1 : ℤ)^(y*p-1) = (-1 : ℤ)^(y-1) := by
    have he' : (-1 : ℤ)^(y*p) = (-1 : ℤ)^y := by
      by_cases h : p = 2
      · subst p
        have hh : Even y := even_iff_two_dvd.mpr ((dvd_pow_self 2 hb.ne').trans hy)
        rw [pow_mul, hh.neg_one_pow, one_pow]
      · rw [mul_comm,pow_mul, (hp.odd_of_ne_two h).neg_one_pow]
    apply mul_right_cancel₀ (show (-1 : ℤ) ≠ 0 by decide)
    rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel (Nat.mul_pos hy0 hp0),
      Nat.sub_add_cancel hy0, he']
  apply (F_D_mod hp (by omega) (by omega) hx' hy' (by positivity) (by positivity)).of_dvd
    (pow_dvd_pow _ (by omega : a+b+1 ≤ a+1+(b+1))) |>.trans
  have hD : D (x*p) (y*p) ≡ D x y * p [ZMOD (p:ℤ)^(a+b+1)] := by
    unfold D
    rw [he, Nat.cast_mul, Int.modEq_iff_dvd]
    have h := mul_dvd_mul (show (p:ℤ)^b ∣ (y:ℤ) by exact_mod_cast hy)
      (choose_lift hp hx y).dvd
    rw [← pow_add,show b+(a+1)=a+b+1 by omega] at h
    convert! dvd_mul_of_dvd_left h (((-1:ℤ)^(y-1))*p) using 1
    ring
  apply hD.trans
  rw [pow_succ (p:ℤ) (a+b)]
  exact (F_D_mod hp ha hb hx hy hx0 hy0).symm.mul_right'

lemma G_lift {p x y a b : ℕ} (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hx : p^a ∣ x) (hy : p^b ∣ y)
    (hx0 : 0 < x) (hy0 : 0 < y) :
    G (x*p) (y*p) ≡ G x y * p [ZMOD (p:ℤ)^(a+b+1)] := by
  have h1 := hp.one_lt.trans_le (Nat.le_of_dvd hx0 ((dvd_pow_self p ha.ne').trans hx))
  have h2 := hp.one_lt.trans_le (Nat.le_of_dvd hy0 ((dvd_pow_self p hb.ne').trans hy))
  have h3 := h1.trans_le (Nat.le_mul_of_pos_right x hp.pos)
  have h4 := h2.trans_le (Nat.le_mul_of_pos_right y hp.pos)
  simp only [G,B,if_neg h1.ne',if_neg h2.ne',if_neg h3.ne',if_neg h4.ne',
    sub_zero,add_zero,sub_mul]
  apply (F_lift hp ha hb hx hy hx0 hy0).sub
  rw [add_comm a b]
  exact F_lift hp hb ha hy hx hy0 hx0

def inner (p r u v : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), G (u*p^(r-j+1)) (v*p^(j+1))

lemma inner_lift {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v) (r : ℕ) :
    inner p (r+2) u v ≡ inner p r u v * p [ZMOD (p:ℤ)^(r+3)] := by
  have hp0 := hp.pos
  rw [inner, sum_range_succ, sum_range_succ', inner, sum_mul]
  have h1 := G_both (d := u*p^(r+3)) (e := v*p) hp (by omega : 0 < r+3)
    (dvd_mul_left _ _) (dvd_mul_left _ _) (by positivity) (by positivity)
  have h2 := (G_both (d := v*p^(r+3)) (e := u*p) hp (by omega : 0 < r+3)
    (dvd_mul_left _ _) (dvd_mul_left _ _) (by positivity) (by positivity)).neg
  rw [← G_swap,neg_zero] at h2
  simp only [Nat.sub_zero, Nat.sub_self, zero_add, pow_one]
  suffices ho : (∑ j ∈ range (r+1), G (u*p^(r+2-(j+1)+1)) (v*p^(j+1+1))) ≡
      ∑ j ∈ range (r+1), G (u*p^(r-j+1)) (v*p^(j+1)) * p [ZMOD (p:ℤ)^(r+3)] by
    simpa only [add_zero] using (ho.add h1).add h2
  apply Int.ModEq.sum
  intro j hj
  have h := mem_range.mp hj
  have he : r+2-(j+1)+1=r-j+1+1 := by omega
  rw [he, pow_succ p (r-j+1), pow_succ p (j+1), ← mul_assoc, ← mul_assoc v,
    show r+3 = r-j+1+(j+1)+1 by omega]
  exact G_lift hp (by omega) (by omega) (dvd_mul_left _ _) (dvd_mul_left _ _)
    (by positivity) (by positivity)

lemma inner_persist {p u v m r : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (hm : m ≤ r+2) (hn : ¬ (p:ℤ)^m ∣ inner p r u v) (i : ℕ) :
    ¬ (p:ℤ)^(m+i) ∣ inner p (r+2*i) u v := by
  induction i with
  | zero => simpa using hn
  | succ i ih =>
    intro h
    rw [show r+2*(i+1) = r+2*i+2 by omega] at h
    have hh := Int.ModEq.trans
      ((inner_lift hp hu hv (r+2*i)).symm.of_dvd
        (pow_dvd_pow _ (by omega : m+(i+1) ≤ r+2*i+3)))
      (Int.modEq_zero_iff_dvd.mpr h)
    rw [Int.modEq_zero_iff_dvd, ← add_assoc, pow_succ,
      mul_dvd_mul_iff_right (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at hh
    exact ih hh

lemma inner_pure {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k r : ℕ) :
    a (3^k*p^(r+2)) - 1 =
      inner p r (3^(k+1)) 1 + G (3^(k+1)*p^(r+2)) 1 + G (3^(k+1)) (p^(r+2)) := by
  have h3 : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have hp0 := hp.pos
  rw [residual (by positivity) (fun hd => h3 (Nat.prime_three.dvd_of_dvd_pow hd)),
    Nat.sum_divisorsAntidiagonal (fun f g => G (3^(k+1)*g) f), Nat.sum_divisors_prime_pow hp,
    sum_range_succ, sum_range_succ', inner]
  simp only [Nat.pow_div (le_refl _) hp0,Nat.sub_self,pow_zero,Nat.div_one,mul_one,one_mul]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [Nat.pow_div (by omega) hp0,show r+2-(j+1)=r-j+1 by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma inner_two_seed : ¬(2:ℤ)^8 ∣ inner 2 7 3 1 := by
  simp only [inner, sum_range_succ, sum_range_zero, G, B, F]
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma G_unit {d : ℕ} (h : 2 < d) : G d 1 = 0 := by
  simp [G,B,F,show d ≠ 1 by omega,Nat.choose_eq_zero_of_lt (by omega : 1 < d-1)]

lemma G_tail {p a m d e : ℕ} (hp : p.Prime) (hd : p^(a+m) ∣ d)
    (he : 1 < e) (he' : e ≤ p^a) (hed : e+1 < d) :
    (p:ℤ)^(m+1) ∣ G d e := by
  rw [G, B, if_neg (by omega : d ≠ 1), if_neg he.ne', sub_zero, add_zero,
    show F e d = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : e < d-1)], sub_zero,F]
  apply dvd_mul_of_dvd_right
  suffices p^(m+1) ∣ d.choose (e-1) by exact_mod_cast this
  apply prime_split_aux hp a m (e-1) _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [show e-1 = e-2+1 by omega, mul_comm, ← Nat.add_one_mul_choose_eq]
  exact dvd_mul_of_dvd_left hd _

theorem pure_transfer {p k a r m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ht : 3^(k+1) ≤ p^a) (hm : a+m ≤ r+2) (hm0 : 0 < m)
    (hn : ¬(p:ℤ)^(m+1) ∣ inner p r (3^(k+1)) 1) (i : ℕ) :
    OMA.S_oeis_a268298.a (3^k*p^(r+2*i+2)) ≠ 1 := by
  have hp0 := hp.pos
  have ht0 : 2 < 3^(k+1) := by
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  have ha : 0 < a := by by_contra! h; simp [show a=0 by omega] at ht
  have hlt : 3^(k+1)+1 < p^(r+2*i+2) := by
    have hle := Nat.pow_le_pow_right hp0 (show a+1 ≤ r+2*i+2 by omega)
    rw [pow_succ] at hle
    have := hp.two_le
    nlinarith
  have hi := inner_persist hp (by omega : 0 < 3^(k+1)) (by decide : 0 < 1)
    (by omega : m+1 ≤ r+2) hn i
  have hh := G_tail hp (pow_dvd_pow _ (by omega : a+(m+i) ≤ r+2*i+2)) (by omega) ht hlt
  intro he
  have hh' := inner_pure hp hp3 k (r+2*i)
  rw [he,sub_self, G_unit (by nlinarith : 2 < 3^(k+1)*p^(r+2*i+2)),add_zero] at hh'
  apply hi
  rw [show m+1+i=m+i+1 by omega, show inner p (r+2*i) (3^(k+1)) 1 =
      -G (3^(k+1)) (p^(r+2*i+2)) by omega]
  rw [← G_swap]
  exact hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma two_small (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 7) : a (2^r) ≠ 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, r = j+2 := ⟨r-2,by omega⟩
  have hh := inner_pure Nat.prime_two (by decide) 0 j
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  intro h
  rw [h,sub_self] at hh
  have hj : j ≤ 5 := by omega
  interval_cases j <;>
    simp only [inner,sum_range_succ,sum_range_zero,G,B,F,
      Nat.choose_eq_descFactorial_div_factorial] at hh <;>
    exact absurd hh (by decide +kernel)

theorem power_two (r : ℕ) (hr : 0 < r) : a (2^r) ≠ 1 := by
  by_cases hr1 : r = 1
  · simpa [hr1] using prime_cofactor Nat.prime_two (by decide) 0
  by_cases hr7 : r ≤ 7
  · exact two_small r (by omega) hr7
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · have hs' : 2 ≤ s := by omega
    have hlt := Nat.pow_le_pow_right (by decide : 0 < 2) hs'
    have he := even_pure (k := 0) Nat.prime_two (by decide) (by omega : 0 < s)
      (by norm_num; omega)
    simpa [show r = 2*s by omega] using he
  · have he := pure_transfer (a := 2) (k := 0) (m := 7) (r := 7) Nat.prime_two
      (by decide) (by decide) (by decide) (by decide) inner_two_seed (s-4)
    rw [show 7+2*(s-4)+2=r by omega] at he
    simpa using he

theorem prime_power {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hr : 0 < r) :
    a (p^r) ≠ 1 := by
  by_cases hp2 : p = 2
  · subst p; exact power_two r hr
  have hgt : 3 < p := by have := hp.two_le; omega
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · have hs0 : 0 < s := by omega
    have hlt := Nat.pow_le_pow_right hp.pos hs0
    rw [pow_one] at hlt
    have he := even_pure (k := 0) hp hp3 hs0 (by simpa using hgt.trans_le hlt)
    simpa [show r=2*s by omega] using he
  · by_cases hs0 : s = 0
    · simpa [show r=1 by omega] using prime_cofactor hp hp3 0
    have he := odd_large_prime (k := 0) (L := 1) hp (by omega : 0 < s)
      (by decide) (by decide) (by simpa using hgt)
    simpa [hs] using he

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

lemma lcm_mono {m n : ℕ} (h : m ≤ n) : m.lcmUpto ≤ n.lcmUpto := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos _)
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.lcmUpto_ne_zero _)]
  intro p hp
  rw [Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  exact Nat.log_mono_right h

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

lemma six_step_floor (m w : ℕ) (hw : 0 < w) :
    (if w ≤ 6*m then 1 else 0) + (3*m/w + 2*m/w + 2*m/w) ≤
      (if w ≤ 2*m then 1 else 0) + (6*m/w + m/w) := by
  have h (a b : ℕ) (ha : 0 < a) : (a*b)/w/a = b/w := by
    rw [Nat.div_div_eq_div_mul, mul_comm w, Nat.mul_div_mul_left _ _ (by omega)]
  have h2 : (6*m/w)/2 = 3*m/w := by
    rw [show 6*m = 2*(3*m) by ring, h 2 _ (by decide)]
  have h3 : (6*m/w)/3 = 2*m/w := by
    rw [show 6*m = 3*(2*m) by ring, h 3 _ (by decide)]
  have h6 : (6*m/w)/6 = m/w := h 6 m (by decide)
  have hh (n : ℕ) : w ≤ n ↔ 1 ≤ n/w := by rw [Nat.le_div_iff_mul_le hw, one_mul]
  simp only [hh]
  split_ifs <;> omega

lemma six_step_dvd (m : ℕ) :
    (6*m).lcmUpto * ((3*m).factorial * (2*m).factorial * (2*m).factorial) ∣
      (2*m).lcmUpto * ((6*m).factorial * m.factorial) := by
  have h0 := Nat.lcmUpto_ne_zero (6*m)
  have h1 := Nat.lcmUpto_ne_zero (2*m)
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  let b := Nat.log p (6*m)+1
  have hb {x : ℕ} (h : x ≤ 6*m) : Nat.log p x < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right h)
  have h2 := Nat.factorial_ne_zero (2*m)
  have h3 := Nat.factorial_ne_zero (3*m)
  have h4 := Nat.factorial_ne_zero (6*m)
  have h5 := Nat.factorial_ne_zero m
  rw [Nat.factorization_mul h0 (mul_ne_zero (mul_ne_zero h3 h2) h2),
    Nat.factorization_mul (mul_ne_zero h3 h2) h2,Nat.factorization_mul h3 h2,
    Nat.factorization_mul h1 (mul_ne_zero h4 h5),Nat.factorization_mul h4 h5]
  simp only [Finsupp.add_apply, Nat.factorization_lcmUpto _ hp]
  rw [Nat.factorization_factorial hp (hb (show 3*m ≤ 6*m by omega)),
      Nat.factorization_factorial hp (hb (show 2*m ≤ 6*m by omega)),
      Nat.factorization_factorial hp (hb (show 6*m ≤ 6*m by omega)),
      Nat.factorization_factorial hp (hb (show m ≤ 6*m by omega)),
      log_by_count hp (hb (show 6*m ≤ 6*m by omega)),
      log_by_count hp (hb (show 2*m ≤ 6*m by omega))]
  simp only [← sum_add_distrib]
  exact sum_le_sum fun i _ => six_step_floor m _ (pow_pos hp.pos i)

lemma factorial_six (m : ℕ) :
    (6*m).factorial * m.factorial ≤
      108^m * ((3*m).factorial * (2*m).factorial * (2*m).factorial) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let a := (6*m+1)*(6*m+2)*(6*m+3)*(6*m+4)*(6*m+5)*(6*m+6)*(m+1)
    let b := (3*m+1)*(3*m+2)*(3*m+3)*((2*m+1)*(2*m+2))^2
    have h : a ≤ b * 108 := by
      dsimp [a,b]
      ring_nf
      gcongr <;> omega
    rw [show 6*(m+1)=6*m+6 by ring, show 3*(m+1)=3*m+3 by ring,
      show 2*(m+1)=2*m+2 by ring,pow_succ]
    simp only [Nat.factorial_succ]
    convert! Nat.mul_le_mul h ih using 1 <;> dsimp [a,b] <;> ring

lemma lcm_six (m : ℕ) : (6*m).lcmUpto ≤ 1728^m := by
  let t := (3*m).factorial * (2*m).factorial * (2*m).factorial
  have ht : 0 < t := by unfold t; positivity
  have h := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (by positivity)) (six_step_dvd m)
  apply (Nat.mul_le_mul_right_iff ht).mp
  calc
    _ ≤ _ := h
    _ ≤ 4^(2*m)*(108^m*t) := Nat.mul_le_mul (lcm_four _) (factorial_six _)
    _ = 1728^m*t := by rw [← mul_assoc, pow_mul, ← mul_pow]; rfl

lemma carry_iff {n k w : ℕ} (h : k ≤ n) (hw : 0 < w) :
    w ≤ k%w+(n-k)%w ↔ n%w < k%w := by
  have hs : n%w = (k%w+(n-k)%w)%w := by
    rw [← Nat.add_mod, Nat.add_sub_of_le h]
  rw [hs]
  by_cases hh : w ≤ k%w+(n-k)%w
  · have h1 := Nat.mod_lt k hw
    have h2 := Nat.mod_lt (n-k) hw
    rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega : k%w+(n-k)%w-w < w)]
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge hh)]
    omega

lemma choose_count {n k p b : ℕ} (hp : p.Prime) (h : k ≤ n) (hb : Nat.log p n < b) :
    (n.choose k).factorization p = ∑ i ∈ Ico 1 b, if n%(p^i)<k%(p^i) then 1 else 0 := by
  rw [Nat.factorization_choose hp h hb, count_filter_nat]
  congr 1
  exact filter_congr fun i _ => carry_iff h (pow_pos hp.pos _)

lemma rem_as {n a b d : ℕ} (he : n = a*d + b) (h : b < d) : n%d = b := by
  rw [he,mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

lemma common_carry {p q w : ℕ} (hp : 100 ≤ p) (hl : 107*p ≤ 20*q)
    (hu : 5*q ≤ 28*p) (hw : q/6 < w) (hc : q%w < (q/17)%w) :
    (3*q)%w < (p-1)%w ∧ q%w < (3*p-1)%w := by
  have hw0 : 0 < w := by omega
  rw [Nat.mod_eq_of_lt (by omega : q/17 < w)] at hc
  let j := q/w
  have hj : j < 6 := (Nat.div_lt_iff_lt_mul hw0).mpr (by omega)
  have he : q = j*w + q%w := by
    rw [mul_comm]
    exact (Nat.div_add_mod _ _).symm
  have hw' : 85*w > 16*q := by interval_cases j <;> norm_num at he <;> omega
  have h3 : 3*q%w = 3*(q%w) :=
    rem_as (a := 3*j) (by rw [mul_assoc, ← mul_add, ← he]) (by omega)
  rw [h3]
  have h' (n d : ℕ) (h : d*w + q%w < n) (h' : n < (d+1)*w) :
      q%w < n%w := by
    rw [rem_as (n := n) (d := w) (a := d) (b := n-d*w) (by omega) (by rw [add_mul,one_mul] at h'; omega)]
    omega
  constructor
  · rw [Nat.mod_eq_of_lt (by omega : p-1 < w)]; omega
  · apply h' _ (j/2) <;> interval_cases j <;> norm_num at * <;> omega

lemma common_dvd {p q : ℕ} (hp : 100 ≤ p) (hl : 107*p ≤ 20*q)
    (_hu : 5*q ≤ 28*p) (n k : ℕ) (hk : k ≤ n) (hn : n ≤ 3*q)
    (hc : ∀ w : ℕ, q/6 < w → q%w < (q/17)%w → n%w < k%w) :
    q.choose (q/17) ∣ (q/6).lcmUpto * n.choose k := by
  have hq : q/17 ≤ q := by omega
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.choose_ne_zero hq)
    (mul_ne_zero (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hk))]
  intro r hr
  let b := Nat.log r (3*q)+1
  have hb {x : ℕ} (h : x ≤ 3*q) : Nat.log r x < b := Nat.lt_succ_of_le (Nat.log_mono_right h)
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) (Nat.choose_ne_zero hk),
    Finsupp.add_apply,Nat.factorization_lcmUpto _ hr,choose_count hr hq (hb (by omega)),
    choose_count hr hk (hb hn), log_by_count hr (hb (by omega)),← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs <;> first | omega | exact False.elim (by grind)

lemma common_lower {p q : ℕ} (hp : 100 ≤ p) (hl : 107*p ≤ 20*q)
    (hu : 5*q ≤ 28*p)
    (he : (3*q).choose (p-1) = q.choose (3*p-1) + (p*q).choose 2) :
    q.choose (q/17) ≤ 1728^((q+35)/36) * (p*q)^2 := by
  have hA := common_dvd hp hl hu (3*q) (p-1) (by omega) le_rfl
    (fun _ h h' => (common_carry hp hl hu h h').1)
  have hB := common_dvd hp hl hu q (3*p-1) (by omega) (by omega)
    (fun _ h h' => (common_carry hp hl hu h h').2)
  rw [he, mul_add] at hA
  have h := (Nat.dvd_add_iff_right hB).mpr hA
  have h2 : 2 ≤ p*q := by nlinarith
  have h3 := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos h2)) h
  have h4 := (lcm_mono (by omega : q/6 ≤ 6*((q+35)/36))).trans (lcm_six _)
  exact h3.trans (Nat.mul_le_mul h4 (Nat.choose_le_pow _ _))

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

lemma binom_seventeen (q : ℕ) : 44^(q/17) ≤ (q+1)*q.choose (q/17) := by
  let h := q/17
  have hh := wt_lower (n := 17*h) (k := h) (by decide : 0 < 1) (by decide : 0 < 16)
    (by omega) (by omega) (by omega)
  rw [one_pow,mul_one, show 17*h-h = 16*h by omega,pow_mul, pow_mul] at hh
  have h' := Nat.pow_le_pow_left (by decide : 44*16^16 ≤ (1+16)^17) h
  rw [mul_pow] at h'
  rw [← mul_assoc] at hh
  have hl := (Nat.mul_le_mul_right_iff (by positivity : 0 < (16^16)^h)).mp (h'.trans hh)
  exact hl.trans (Nat.mul_le_mul (by omega) (Nat.choose_le_choose _ (by omega)))

lemma exp_44 (h : ℕ) (hh : 200 ≤ h) :
    1728^(17*h+51) * (17*(h+1))^180 < (44^36)^h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    have hl : 200*(17*(h+1+1)) ≤ 201*(17*(h+1)) := by omega
    have hp := Nat.pow_le_pow_left hl 180
    rw [mul_pow 200, mul_pow 201] at hp
    have hl' : 1728^17 * (17*(h+1+1))^180 ≤ 44^36 * (17*(h+1))^180 := by
      apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 200^180)).mp
      calc
        _ = 1728^17 * (200^180 * (17*(h+1+1))^180) := mul_left_comm _ _ _
        _ ≤ 1728^17 * (201^180 * (17*(h+1))^180) := Nat.mul_le_mul_left _ hp
        _ ≤ 200^180 * (44^36 * (17*(h+1))^180) := by
          rw [← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide +kernel)
    rw [show 17*(h+1)+51=17*h+51+17 by omega, pow_add, pow_succ (44^36)]
    calc
      _ ≤ 1728^(17*h+51) * (44^36 * (17*(h+1))^180) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ hl'
      _ = 1728^(17*h+51) * (17*(h+1))^180 * 44^36 := by rw [mul_comm (44^36), mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by positivity)

lemma common_impossible {p q : ℕ} (hp : 100 ≤ p) (hl : 107*p ≤ 20*q)
    (hu : 5*q ≤ 28*p) (hq : 3400 ≤ q) :
    (3*q).choose (p-1) ≠ q.choose (3*p-1) + (p*q).choose 2 := by
  intro he
  have hi := (binom_seventeen q).trans (Nat.mul_le_mul_left (q+1) (common_lower hp hl hu he))
  let h := q/17
  have h1 : q+1 ≤ 17*(h+1) := by omega
  have h2 : p*q ≤ (17*(h+1))^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : 44^h ≤ 1728^((q+35)/36) * (17*(h+1))^5 := by
    refine hi.trans ?_
    rw [mul_left_comm, show 5=1+2*2 by decide,pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _))
  have h4 := Nat.pow_le_pow_left h3 36
  rw [← pow_mul 44, mul_comm h, pow_mul 44, mul_pow, ← pow_mul 1728, ← pow_mul (17*(h+1))] at h4
  exact (not_le_of_gt (exp_44 h (by omega))) (h4.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by omega))))

lemma choose_step {k n : ℕ} (_hk : k ≤ n) :
    (n+1).choose k * (n+1-k) = n.choose k * (n+1) :=
  (Nat.choose_mul_succ_eq n k).symm

lemma triple_step {k n : ℕ} (hk : k ≤ n) :
    (n+3).choose k * ((n+1-k)*(n+2-k)*(n+3-k)) =
    n.choose k * ((n+1)*(n+2)*(n+3)) := by
  rw [mul_comm ((n+1-k)*(n+2-k)),← mul_assoc,choose_step (show k ≤ n+2 by omega)]
  rw [mul_comm (n+1-k),mul_right_comm,← mul_assoc,choose_step (show k ≤ n+1 by omega)]
  calc
    _ = ((n+1).choose k * (n+1-k)) * ((n+1+1)*(n+2+1)) := by ac_rfl
    _ = _ := by rw [choose_step hk]; simp only [show n+1+1=n+2 by omega,show n+2+1=n+3 by omega]; ring

lemma step_comparison {p q : ℕ} (hp : 5 ≤ p) (hq : 3*p ≤ q) :
    ((3*q+1)*(3*q+2)*(3*q+3))*(q+1-(3*p-1)) ≤
      (q+1)*((3*q+1-(p-1))*(3*q+2-(p-1))*(3*q+3-(p-1))) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hq
  rw [show q+1-(3*p-1)=v+2 by omega,
      show 3*q+1-(p-1)=8*p+3*v+2 by omega,
      show 3*q+2-(p-1)=8*p+3*v+3 by omega,
      show 3*q+3-(p-1)=8*p+3*v+4 by omega,hv,hu]
  rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
  push_cast
  ring_nf
  positivity

def A (p q : ℕ) := (3*q).choose (p-1)
def B' (p q : ℕ) := q.choose (3*p-1)

lemma ratio_step {p q : ℕ} (hp : 5 ≤ p) (hq : 3*p ≤ q) :
    A p (q+1) * B' p q ≤ A p q * B' p (q+1) := by
  let U := (3*q+1-(p-1))*(3*q+2-(p-1))*(3*q+3-(p-1))
  let V := q+1-(3*p-1)
  let X := (3*q+1)*(3*q+2)*(3*q+3)
  have hu : 0 < U := by
    unfold U
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hv : 0 < V := by unfold V; omega
  have hA : A p (q+1)*U = A p q*X := by
    unfold A
    rw [mul_add 3 q 1, mul_one]
    exact triple_step (by omega)
  have hB : B' p (q+1)*V = B' p q*(q+1) := choose_step (by omega)
  apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hu hv)).mp
  calc
    _ = A p (q+1)*U * (B' p q*V) := by ac_rfl
    _ = A p q*B' p q * (X*V) := by rw [hA]; ac_rfl
    _ ≤ A p q*B' p q * ((q+1)*U) := Nat.mul_le_mul_left _ (step_comparison hp hq)
    _ = A p q * U * (B' p (q+1) * V) := by rw [hB]; ac_rfl
    _ = _ := by ac_rfl

lemma ratio_mono {p q r : ℕ} (hp : 5 ≤ p) (hq : 3*p ≤ q) (hr : q ≤ r) :
    A p r * B' p q ≤ A p q * B' p r := by
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have h0 : 0 < B' p r := Nat.choose_pos (by omega)
    apply (Nat.mul_le_mul_right_iff h0).mp
    calc
      _ = A p (r+1) * B' p r * B' p q := by ac_rfl
      _ ≤ A p r * B' p (r+1) * B' p q :=
        Nat.mul_le_mul_right _ (ratio_step hp (by omega))
      _ = A p r * B' p q * B' p (r+1) := by ac_rfl
      _ ≤ A p q * B' p r * B' p (r+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

lemma quartic {p q : ℕ} (hp : 5 ≤ p) (hq : p ≤ q) : q^4 < A p q := by
  have h : (3*q).choose 4 ≤ A p q := by
    suffices ∀ i, 4 ≤ i → i ≤ p-1 → (3*q).choose 4 ≤ (3*q).choose i from
      this (p-1) (by omega) le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ i h ih =>
      intro h'
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  apply lt_of_lt_of_le _ h
  have hh := Nat.descFactorial_eq_factorial_mul_choose (3*q) 4
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero] at hh
  rw [show Nat.factorial 4 = 24 by decide] at hh
  have h2 : (2*q)^2 * (3*q-1) * (3*q) ≤ 24*((3*q).choose 4) := by
    rw [← hh, sq]
    simp only [mul_one, Nat.sub_zero]
    rw [mul_assoc (2*q*_),mul_assoc]
    gcongr <;> omega
  have hq0 : 0 < q := by omega
  nlinarith [show 0 < q^3 by positivity, Nat.mul_le_mul_left (q^3) (by omega : 2*q+1 ≤ 3*q-1)]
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

lemma far_size {p : ℕ} (hp : 5 ≤ p) :
    A p (9*p) < B' p (9*p) := by
  have hA : A p (9*p) ≤ 73^p := by
    have h := choose_prev_upper (n := 3*(9*p)) (c := 1) (by omega : 0 < p) (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 1) (a := 1) (b := 26) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hB : 300^p ≤ 18*(9*p+1)*B' p (9*p) := by
    have h := weight_lower (n := 9*p) (k := 3*p) (p := p) (c := 300)
      (d := 1) (a := 3) (b := 6) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := 9*p) (c := 3) (by omega : 0 < 3*p) (by omega) (by omega)
    apply h.trans
    unfold B'
    convert! Nat.mul_le_mul_right 6 (Nat.mul_le_mul_left (9*p+1) he) using 1
    ring
  have hg := exp_poly (a := 73) (b := 300) (c := 18) (k := 9)
    (by decide) (by decide) hp (by decide) (by decide)
  exact lt_of_le_of_lt hA (lt_of_mul_lt_mul_left (hg.trans_le hB) (Nat.zero_le _))

lemma upper_size {p q : ℕ} (hp : 640 ≤ p) (hl : 28*p ≤ 5*q) (hu : 5*q < 28*p+5) :
    A p q < B' p q := by
  have hA : A p q ≤ 45^p := by
    have h := choose_prev_upper (n := 3*q) (c := 1) (by omega : 0 < p)
      (by omega) (by omega)
    rw [one_mul] at h
    exact h.trans (weight_upper (d := 1) (a := 1) (b := 16) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide))
  have hB : 47^p ≤ 13*(6*p+1)*B' p q := by
    have h := weight_lower (n := q) (k := 3*p) (p := p) (c := 47)
      (d := 5) (a := 15) (b := 13) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := q) (c := 1) (by omega : 0 < 3*p) (by omega) (by omega)
    rw [one_mul] at he
    apply h.trans
    unfold B'
    convert! Nat.mul_le_mul_right 13 (Nat.mul_le_mul (by omega : q+1 ≤ 6*p+1) he) using 1
    ring
  have hg := exp_poly (a := 45) (b := 47) (c := 13) (k := 6)
    (by decide) (by decide) hp (by decide +kernel) (by decide)
  exact lt_of_le_of_lt hA (lt_of_mul_lt_mul_left (hg.trans_le hB) (Nat.zero_le _))

lemma lower_size {p q : ℕ} (hp : 640 ≤ p) (hl : 107*p < 20*q+20) (hu : 20*q ≤ 107*p) :
    2*B' p q < A p q := by
  have hB : B' p q ≤ 2*40^p := by
    have h := choose_prev_upper (n := q) (c := 2) (by omega : 0 < 3*p)
      (by omega) (by omega)
    apply h.trans
    exact Nat.mul_le_mul_left _ (weight_upper (d := 20) (a := 60) (b := 47) (p := p)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide +kernel))
  have hA : 42^p ≤ 240*(16*p+1)*A p q := by
    have h := weight_lower (n := 16*p) (k := p) (p := p) (c := 42)
      (d := 1) (a := 1) (b := 15) (by decide) (by decide) (by decide) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by decide)
    have he := choose_prev_lower (n := 16*p) (c := 16) (by omega : 0 < p) (by omega) (by omega)
    have h1 := he.trans (Nat.mul_le_mul_left 16 (Nat.choose_le_choose (p-1)
      (by omega : 16*p ≤ 3*q)))
    apply h.trans
    unfold A
    convert! Nat.mul_le_mul_right 15 (Nat.mul_le_mul_left (16*p+1) h1) using 1
    ring
  have hg := exp_poly (a := 40) (b := 42) (c := 960) (k := 16)
    (by decide) (by decide) hp (by decide +kernel) (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (240*(16*p+1)))
  refine lt_of_le_of_lt ?_ (hg.trans_le hA)
  convert! Nat.mul_le_mul_left (480*(16*p+1)) hB using 1 <;> ring

lemma F_residue {q d e : ℕ} (hq : q.Prime) (hd : q ∣ d) (hd0 : 0 < d)
    (he : 1 < e) (he' : e ≤ q) :
    F d e * (↑e - 1 : ℤ) ≡ -(d:ℤ) [ZMOD (q:ℤ)^2] := by
  have hc : q^1 ∣ d-1+1 := by rwa [pow_one,Nat.sub_add_cancel hd0]
  have hh := alt_choose hq hc (i := e-2) (by rw [pow_one]; omega)
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub (by omega : 1 ≤ e), F_mul hd0 he]
  have h := (hh.mul_left' (c := (d:ℤ))).neg
  rw [mul_one] at h
  exact h.of_dvd (by rw [sq]; exact mul_dvd_mul (by exact_mod_cast hd) dvd_rfl)

lemma F_odd (d : ℕ) {e : ℕ} (he : Odd e) :
    F d e = (d.choose (e-1) : ℤ) := by
  obtain ⟨k,rfl⟩ := he
  have h : Even (2*k+1-1) := ⟨k,by omega⟩
  rw [F,h.neg_one_pow,one_mul]

def cubic (p : ℕ) := 3*p^3+4-(4*p^2+15*p)

lemma semi_mod {p q : ℕ} (hp : 5 ≤ p) (hp' : Odd p) (hq : q.Prime) (h : 3*p < q)
    (he : (3*q).choose (p-1) = q.choose (3*p-1) + (p*q).choose 2) :
    q ∣ cubic p := by
  have hq0 := hq.pos
  have h1 := F_residue (e := p) hq (dvd_mul_left q 3) (by positivity) (by omega) (by omega)
  have h2 := F_residue (e := 3*p) hq (dvd_refl q) hq0 (by omega) (by omega)
  have h3 := F_residue (e := 3) hq (dvd_mul_left q p) (by positivity) (by omega) (by omega)
  rw [F_odd _ hp',he,Nat.cast_add] at h1
  rw [F_odd _ ((by decide : Odd 3).mul hp')] at h2
  rw [F_odd _ (by decide : Odd 3)] at h3
  norm_num only [Nat.cast_mul, Nat.cast_ofNat, show 3-1 = (2:ℕ) by decide,
    show (3:ℤ)-1=2 by decide] at h1 h2 h3
  have hh := ((h1.mul_right (2*(3*(p:ℤ)-1))).sub (h2.mul_right (2*((p:ℤ)-1)))).sub
    (h3.mul_right (((p:ℤ)-1)*(3*(p:ℤ)-1)))
  have heq : (q:ℤ)^2 ∣ (q:ℤ)*(3*(p:ℤ)^3+4-(4*(p:ℤ)^2+15*p)) := by
    convert! hh.dvd using 1
    ring
  rw [sq,mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)] at heq
  have hb : 4*p^2+15*p ≤ 3*p^3+4 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hp
    ring_nf
    omega
  rw [cubic, ← Int.natCast_dvd_natCast,Nat.cast_sub hb]
  push_cast
  exact heq
def fastC (n k : ℕ) := n.descFactorial k / k.factorial

def testPair (p q : ℕ) : Bool :=
  if cubic p % q = 0 then
    fastC (3*q) (p-1) != fastC q (3*p-1) + fastC (p*q) 2
  else true

def testRow (p : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => testPair p (3*p+2+2*i) && testRow p i

def testRows : ℕ → Bool
  | 0 => true
  | i+1 => (if Nat.Prime (5+2*i) then testRow (5+2*i) (3*(5+2*i)) else true) && testRows i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma finite_check : testRows 318 = true := by decide +kernel

lemma finite_row {p n i : ℕ} (h : testRow p n = true) (hi : i < n) :
    testPair p (3*p+2+2*i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testRow, Bool.and_eq_true] at h
    by_cases he : i = n
    · subst i; exact h.1
    exact ih h.2 (by omega)

lemma finite_rows {n i : ℕ} (h : testRows n = true) (hi : i < n)
    (hp : Nat.Prime (5+2*i)) :
    testRow (5+2*i) (3*(5+2*i)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testRows, Bool.and_eq_true] at h
    by_cases he : i = n
    · subst i
      simpa [hp] using h.1
    exact ih h.2 (by omega)

lemma small_neq {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp' : p < 640)
    (hq : q.Prime) (hl : 3*p < q) (hu : q < 9*p) (hc : q ∣ cubic p) :
    (3*q).choose (p-1) ≠ q.choose (3*p-1) + (p*q).choose 2 := by
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
  have h : testRow p (3*p) = true := by
    have h1 : p=5+2*(i-2) := by omega
    rw [h1]
    exact finite_rows finite_check (by omega) (by rwa [← h1])
  have h' := finite_row (i := j-3*i-2) h (by omega)
  rw [show 3*p+2+2*(j-3*i-2) = q by omega, testPair, if_pos (Nat.mod_eq_zero_of_dvd hc)] at h'
  simpa only [Nat.choose_eq_descFactorial_div_factorial, fastC, bne_iff_ne] using h'

lemma semi_ineq {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hq : q.Prime)
    (hl : 3*p < q) :
    A p q ≠ B' p q + (p*q).choose 2 := by
  intro he
  have ha : 0 < A p q := Nat.choose_pos (by omega)
  have hb : 0 < B' p q := Nat.choose_pos (by omega)
  have hAB : B' p q ≤ A p q := by omega
  have bound : ∀ r : ℕ, 3*p ≤ r → r ≤ q → A p r < B' p r → False := by
    intro r h1 h2 h3
    have h := ratio_mono hp5 h1 h2
    have ht := Nat.mul_le_mul_left (B' p r) hAB
    nlinarith [Nat.mul_lt_mul_of_pos_right h3 hb]
  by_cases h9 : 9*p ≤ q
  · exact bound _ (by omega) h9 (far_size hp5)
  by_cases h640 : p < 640
  · exact small_neq hp hp5 h640 hq hl (lt_of_not_ge h9)
      (semi_mod hp5 (hp.odd_of_ne_two (by omega)) hq hl he) he
  by_cases h5 : 28*p ≤ 5*q
  · exact bound ((28*p+4)/5) (by omega) (by omega) (upper_size (by omega) (by omega) (by omega))
  by_cases h20 : 107*p ≤ 20*q
  · exact common_impossible (by omega) h20 (by omega) (by omega) he
  have hq := quartic hp5 (by omega : p ≤ q)
  have hc : 2*(p*q).choose 2 < A p q := by
    have h := Nat.choose_succ_right_eq (p*q) 1
    rw [Nat.choose_one_right] at h
    rw [mul_comm 2,h]
    have h1 := Nat.mul_le_mul_right q (by omega : p ≤ q)
    rw [show q^4 = (q*q)*(q*q) by ring] at hq
    exact lt_of_le_of_lt (Nat.mul_le_mul h1 ((Nat.sub_le _ _).trans h1)) hq
  let r := 107*p/20
  have hr : q ≤ r := by unfold r; omega
  have h := ratio_mono hp5 hl.le hr
  have hl' := lower_size (by omega : 640 ≤ p) (by unfold r; omega : 107*p < 20*r+20)
    (by unfold r; omega)
  have hr0 : 0 < B' p r := Nat.choose_pos (by omega)
  have hl'' : A p q < 2*B' p q := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_right hl' hb, Nat.mul_lt_mul_of_pos_right hl'' hr0]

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


lemma binom_step_lo {n k x y : ℕ} (hk : k ≤ n) (h : (n+1-k)*x ≤ (n+1)*y) :
    x*n.choose k ≤ y*(n+1).choose k := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < n+1-k)).mp
  calc
    _ = n.choose k * ((n+1-k)*x) := by ac_rfl
    _ ≤ n.choose k * ((n+1)*y) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← mul_assoc, Nat.choose_mul_succ_eq]; ac_rfl

lemma binom_step_hi {n k x y : ℕ} (hk : k ≤ n) (h : (n+1)*x ≤ (n+1-k)*y) :
    x*(n+1).choose k ≤ y*n.choose k := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < n+1-k)).mp
  calc
    _ = (n+1).choose k * (n+1-k)*x := by ac_rfl
    _ = n.choose k * ((n+1)*x) := by rw [← Nat.choose_mul_succ_eq,mul_assoc]
    _ ≤ n.choose k * ((n+1-k)*y) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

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

lemma binom_iter_hi {n k x y : ℕ} (hk : k ≤ n) (m : ℕ)
    (h : ∀ i, i < m → (n+i+1)*x ≤ (n+i+1-k)*y) :
    x^m*(n+m).choose k ≤ y^m*n.choose k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hi := ih (fun i h' => h i (by omega))
    have hj := binom_step_hi (by omega : k ≤ n+m) (h m (by omega))
    rw [pow_succ,pow_succ,← add_assoc]
    calc
      _ = x^m*(x*(n+m+1).choose k) := by ac_rfl
      _ ≤ x^m*(y*(n+m).choose k) := Nat.mul_le_mul_left _ hj
      _ = y*(x^m*(n+m).choose k) := by ac_rfl
      _ ≤ y*(y^m*n.choose k) := Nat.mul_le_mul_left _ hi
      _ = _ := by ac_rfl

def H (a b : ℕ) := (4*b).choose (a-1)

lemma slope_one {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b < 2*a) :
    26*(4*a-b+1)*(4*b-a+5)^4 ≤ 25*b*(4*b+4)^4 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hab
  rw [← Nat.cast_le (α := ℤ),← sub_nonneg]
  push_cast [Nat.cast_sub (by omega : b ≤ 4*a), Nat.cast_sub (by omega : a ≤ 4*b)]
  rw [hv,hu]
  push_cast
  ring_nf
  positivity

lemma H_step {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b < 2*a) :
    26 * H (b+1) a * H a b ≤ 25 * H b a * H a (b+1) := by
  have h := binom_iter_lo (n := 4*b) (k := a-1) (x := 4*b+4) (y := 4*b-a+5)
    (by omega) 4 (by
      intro i hi
      rw [show 4*b+i+1-(a-1)=4*b-a+5-(3-i) by omega]
      have he : 4*b-a+5-(3-i)+(3-i)=4*b-a+5 := by omega
      nlinarith [Nat.mul_le_mul_left (3-i) (by omega : 4*b-a+5 ≤ 4*b+4),
        congrArg (fun z => z*(4*b+4)) he,
        congrArg (fun z => z*(4*b-a+5)) (show 4*b+i+1+(3-i)=4*b+4 by omega)])
  have he : H (b+1) a * b = H b a * (4*a-b+1) := by
    have h' := Nat.choose_succ_right_eq (4*a) (b-1)
    rwa [show 4*a-(b-1) = 4*a-b+1 by omega, show b-1+1=b by omega] at h'
  have hf : (4*b+4)^4 * H a b ≤ (4*b-a+5)^4 * H a (b+1) := by
    unfold H
    rw [mul_add 4 b 1,mul_one]
    exact h
  have h0 : 0 < b := by omega
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < b*(4*b+4)^4)).mp
  calc
    _ = 26 * (H (b+1) a * b) * ((4*b+4)^4 * H a b) := by ac_rfl
    _ ≤ 26 * (H b a * (4*a-b+1)) * ((4*b-a+5)^4 * H a (b+1)) := by
      rw [he]
      exact Nat.mul_le_mul_left _ hf
    _ = H b a * H a (b+1) * (26*(4*a-b+1)*(4*b-a+5)^4) := by ac_rfl
    _ ≤ H b a * H a (b+1) * (25*b*(4*b+4)^4) := Nat.mul_le_mul_left _ (slope_one ha hab hb)
    _ = _ := by ac_rfl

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

lemma H_first {a b : ℕ} (ha : 256 ≤ a) (hab : a ≤ b) (hb : b ≤ 2*a) :
    26^(b-a)*H b a ≤ 25^(b-a)*H a b := by
  have hh := ratio_iter (f := fun i => H i a) (g := H a) (x := 26) (y := 25)
    hab (fun i hi _ => Nat.choose_pos (by omega))
    (fun i hi hi' => H_step ha hi (by omega))
  rw [mul_right_comm (25^_)] at hh
  exact (Nat.mul_le_mul_right_iff (show 0 < H a a from Nat.choose_pos (by omega))).mp hh

lemma H_second_step_aux {a c u v x y : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a)
    (hv' : 0 < v) (hv : u*a ≤ (u-v)*(8*c)) (huv : v < u)
    (hw : x*c*u^8 ≤ y*(8*a-c+1)*v^8) :
    x*H a (2*(c+1))*H c (2*a) ≤ y*H a (2*c)*H (c+1) (2*a) := by
  have h := binom_iter_hi (n := 8*c) (k := a-1) (x := v) (y := u) (by omega) 8 (by
    intro i hi
    have h1 := Nat.mul_le_mul_left u (show a-1 ≤ a by omega)
    have h2 := Nat.mul_le_mul_right (8*c) (Nat.sub_add_cancel huv.le).le
    have h3 := Nat.mul_le_mul_right (i+1) huv.le
    have h4 := congrArg (fun z => z*u) (show 8*c+i+1-(a-1)+(a-1)=8*c+i+1 by omega)
    nlinarith)
  have he : H (c+1) (2*a)*c = H c (2*a)*(8*a-c+1) := by
    have h' := Nat.choose_succ_right_eq (8*a) (c-1)
    rw [show 8*a-(c-1) = 8*a-c+1 by omega, show c-1+1=c by omega] at h'
    unfold H
    rw [show 4*(2*a)=8*a by ring, Nat.add_sub_cancel]
    exact h'
  have hf : v^8 * H a (2*(c+1)) ≤ u^8 * H a (2*c) := by
    unfold H
    rw [show 4*(2*(c+1))=8*c+8 by ring, show 4*(2*c)=8*c by ring]
    exact h
  have hc0 : 0 < c := by omega
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < c*v^8)).mp
  calc
    _ = (x*c*H c (2*a))*(v^8 * H a (2*(c+1))) := by ac_rfl
    _ ≤ (x*c*H c (2*a))*(u^8 * H a (2*c)) := Nat.mul_le_mul_left _ hf
    _ = H a (2*c)*H c (2*a)*(x*c*u^8) := by ac_rfl
    _ ≤ H a (2*c)*H c (2*a)*(y*(8*a-c+1)*v^8) := Nat.mul_le_mul_left _ hw
    _ = y*H a (2*c)*(H c (2*a)*(8*a-c+1))*v^8 := by ac_rfl
    _ = _ := by rw [← he]; ac_rfl

lemma H_second_step {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a) :
    7*H a (2*(c+1))*H c (2*a) ≤ 6*H a (2*c)*H (c+1) (2*a) := by
  by_cases h : 8*c ≤ 5*a
  · apply H_second_step_aux (u := 4) (v := 3) ha hc hc' (by decide) (by omega) (by decide)
    norm_num
    omega
  · apply H_second_step_aux (u := 5) (v := 4) ha hc hc' (by decide) (by omega) (by decide)
    norm_num
    omega

lemma H_second {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a) :
    7^(a-c)*H c (2*a) ≤ 6^(a-c)*H a (2*c) := by
  have hh := ratio_iter (f := fun i => H a (2*i)) (g := fun i => H i (2*a))
    (x := 7) (y := 6) hc'.le (fun i hi hi' => Nat.choose_pos (by omega))
    (fun i hi hi' => H_second_step ha (by omega) hi')
  rw [mul_right_comm (7^_)] at hh
  exact (Nat.mul_le_mul_right_iff (show 0 < H a (2*a) from Nat.choose_pos (by omega))).mp hh

lemma H_last {a c : ℕ} (ha : 256 ≤ a) (hc : a ≤ 2*c) (hc' : c < a) :
    21*H c (2*a) ≤ 10*H a (2*c) := by
  have h := H_second_step_aux (u := 31) (v := 27) (c := a-1) (x := 21) (y := 10)
    ha (by omega) (by omega) (by decide) (by omega) (by decide) (by norm_num;omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a), mul_right_comm 21] at h
  have hj := (Nat.mul_le_mul_right_iff (show 0 < H a (2*a) from Nat.choose_pos (by omega))).mp h
  have hh := ratio_iter (f := fun i => H a (2*i)) (g := fun i => H i (2*a))
    (x := 1) (y := 1) (show c ≤ a-1 by omega) (fun i hi hi' => Nat.choose_pos (by omega))
    (fun i hi hi' => by
      have hs := H_second_step (c := i) ha (by omega) (by omega)
      simp only [one_mul]
      simp only [mul_assoc] at hs
      omega)
  simp only [one_pow,one_mul] at hh
  apply (Nat.mul_le_mul_right_iff (show 0 < H (a-1) (2*a) from Nat.choose_pos (by omega))).mp
  calc
    _ = (21*H (a-1) (2*a))*H c (2*a) := by ac_rfl
    _ ≤ (10*H a (2*(a-1)))*H c (2*a) := Nat.mul_le_mul_right _ hj
    _ ≤ _ := by rw [mul_assoc,mul_assoc];exact Nat.mul_le_mul_left _ hh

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

lemma H_both {a c : ℕ} (ha : 256 ≤ a) (hc : a < 2*c) (hc' : c < a) :
    100*(H (2*c) a + 2*H c (2*a)) < 99*H a (2*c) := by
  have hf := H_first ha hc.le (by omega)
  have hg : 0 < H a (2*c) := Nat.choose_pos (by omega)
  by_cases h : 8*c ≤ 7*a
  · have h₁ := ratio_bound (m := 1) (u := 26) (v := 25) (by decide) (by decide) (by omega)
      (by decide) hf
    have h₂ := ratio_bound (m := 32) (u := 100) (v := 1) (by decide) (by decide) (by omega)
      (by decide) (H_second ha hc.le hc')
    omega
  · have h₁ := ratio_bound (m := 192) (u := 100) (v := 1) (by decide) (by decide) (by omega)
      (by decide) hf
    have h₂ := H_last ha hc.le hc'
    omega

lemma grow_step {n j : ℕ} (hj : 8*j ≤ n) :
    2*(2*n).choose (j+1)*n.choose j ≤ 5*(2*n).choose j*n.choose (j+1) := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+1)).mp
  calc
    _ = 2*((2*n).choose (j+1)*(j+1))*n.choose j := by ac_rfl
    _ = (2*n).choose j*n.choose j*(2*(2*n-j)) := by rw [Nat.choose_succ_right_eq];ac_rfl
    _ ≤ (2*n).choose j*n.choose j*(5*(n-j)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [mul_assoc (5*_ ) _ (j+1), Nat.choose_succ_right_eq]; ac_rfl

lemma grow_lower {n j m : ℕ} (h : 4*(j+m) ≤ n) :
    3^m * n.choose j ≤ n.choose (j+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : 3*n.choose (j+m) ≤ n.choose (j+m+1) := by
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+m+1)).mp
      rw [Nat.choose_succ_right_eq,mul_right_comm]
      exact (by rw [mul_comm _ (n.choose _)]; exact Nat.mul_le_mul_left _ (by omega))
    rw [pow_succ',mul_assoc,← add_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans hs

lemma grow {l h u : ℕ} (hh : 1 ≤ h) (hl : 8*h ≤ l)
    (hu : u*5^(h-1) ≤ 3*6^(h-1)) :
    u*(2*l).choose (h-1) ≤ l.choose (2*h-1) := by
  have hj := ratio_iter (f := (2*l).choose) (g := l.choose) (x := 2) (y := 5)
    (show 0 ≤ h-1 by omega) (fun i hi hi' => Nat.choose_pos (by omega))
    (fun i hi hi' => grow_step (by omega))
  simp at hj
  have hk := grow_lower (j := h-1) (m := h) (n := l) (by omega)
  rw [show h-1+h=2*h-1 by omega] at hk
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(h-1))).mp
  calc
    _ = u*(2^(h-1)*(2*l).choose (h-1)) := by ac_rfl
    _ ≤ u*(5^(h-1)*l.choose (h-1)) := Nat.mul_le_mul_left _ hj
    _ ≤ (3*6^(h-1))*l.choose (h-1) := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hu
    _ = 2^(h-1)*(3^h*l.choose (h-1)) := by
      rw [show (6:ℕ)=2*3 by decide,mul_pow,show (3:ℕ)^h=3^(h-1)*3 by
        rw [← pow_succ,Nat.sub_add_cancel hh]]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hk

lemma grow_two {l h : ℕ} (hh : 1 ≤ h) (hl : 8*h ≤ l) :
    2*(2*l).choose (h-1) ≤ l.choose (2*h-1) :=
  grow hh hl (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))

lemma grow_big {l h : ℕ} (hh : 32 ≤ h) (hl : 8*h ≤ l) :
    200*(2*l).choose (h-1) ≤ l.choose (2*h-1) := by
  apply grow (by omega) hl
  rw [← Nat.add_sub_of_le (show 31 ≤ h-1 by omega),pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)


def mag (P s : ℕ) := (P/s).choose (s-1)
def subtotal (P v r : ℕ) := ∑ i ∈ range (r+1), mag P (v*2^i)

lemma mag_prod {P s l : ℕ} (hs : 0 < s) (he : P = s*l) :
    mag P s = l.choose (s-1) := by
  rw [mag,he,Nat.mul_div_cancel_left _ hs]

lemma mag_zero {P s : ℕ} (hs : P < s*(s-1)) : mag P s = 0 := by
  apply Nat.choose_eq_zero_of_lt
  rw [Nat.div_lt_iff_lt_mul (by nlinarith : 0 < s),mul_comm]
  exact hs

lemma mag_grow {P s : ℕ} (hs : 0 < s) (hd : 2*s ∣ P) (hl : 4*(2*s)^2 ≤ P) :
    2*mag P s ≤ mag P (2*s) := by
  obtain ⟨l,he⟩ := hd
  rw [mag_prod (by omega : 0 < 2*s) he,mag_prod hs (show P = s*(2*l) by rw [he];ring)]
  apply grow_two hs
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 2*s)).mp
  rw [← he]
  convert hl using 1
  ring

lemma mag_grow_big {P s : ℕ} (hs : 32 ≤ s) (hd : 2*s ∣ P) (hl : 4*(2*s)^2 ≤ P) :
    200*mag P s ≤ mag P (2*s) := by
  obtain ⟨l,he⟩ := hd
  rw [mag_prod (by omega : 0 < 2*s) he,mag_prod (by omega : 0 < s)
    (show P = s*(2*l) by rw [he];ring)]
  apply grow_big hs
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 2*s)).mp
  rw [← he]
  convert hl using 1
  ring

lemma subtotal_le {P v r : ℕ} (hv : 0 < v) (hd : v*2^r ∣ P) (hl : 4*(v*2^r)^2 ≤ P) :
    subtotal P v r ≤ 2*mag P (v*2^r) := by
  induction r with
  | zero => simp [subtotal]; omega
  | succ r ih =>
    rw [show v*2^(r+1)=2*(v*2^r) by ring] at hd hl ⊢
    have h := mag_grow (by positivity) hd hl
    have hh := ih (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
    rw [subtotal,sum_range_succ, show v*2^(r+1)=2*(v*2^r) by ring]
    unfold subtotal at hh
    omega

lemma subtotal_ge {P v r i : ℕ} (hi : i ≤ r) :
    mag P (v*2^i) ≤ subtotal P v r :=
  single_le_sum (f := fun j => mag P (v*2^j)) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

lemma subtotal_cut {P v r i : ℕ} (hi : i ≤ r)
    (hl : P < (2*(v*2^i))*(2*(v*2^i)-1)) :
    subtotal P v r = subtotal P v i := by
  induction r,hi using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have h : 2*(v*2^i) ≤ v*2^(r+1) := by
      rw [show 2*(v*2^i) = v*2^(i+1) by ring]
      gcongr;norm_num
    have hh := mag_zero (hl.trans_le (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)))
    rw [subtotal,sum_range_succ,hh,add_zero]
    exact ih

lemma subtotal_base {P v r : ℕ} : mag P v ≤ subtotal P v r := by
  simpa using subtotal_ge (P := P) (v := v) (Nat.zero_le r)

lemma subtotal_tail {P v r : ℕ} :
    subtotal P v (r+1) = mag P v + subtotal P (2*v) r := by
  rw [subtotal,sum_range_succ',subtotal,add_comm]
  simp only [pow_zero,mul_one]
  congr 1
  exact sum_congr rfl fun i _ => by rw [show v*2^(i+1)=2*v*2^i by ring]

lemma mag_base_le {P v r : ℕ} (hv : 0 < v) (hd : v*2^r ∣ P) (hl : 4*(v*2^r)^2 ≤ P) :
    mag P v ≤ mag P (v*2^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show v*2^(r+1)=2*(v*2^r) by ring] at hd hl ⊢
    have h := mag_grow (by positivity) hd hl
    have hh := ih (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
    omega

lemma opposite {P v a c i r : ℕ} (hv : 0 < v) (hi : i ≤ r) (he : v*2^i = 2*c)
    (ha : 256 ≤ a) (hc : a < 2*c) (hc' : c < a) (hP : P = 4*a*(2*c)) :
    100*subtotal P v r < 99*mag P a := by
  have hh := H_both ha hc hc'
  have hg : mag P a = H a (2*c) := mag_prod (by omega) (by rw [hP];ring)
  rw [hg]
  apply lt_of_le_of_lt _ hh
  apply Nat.mul_le_mul_left
  have h0 : 0 < c := by omega
  have hx : P < (2*(v*2^i))*(2*(v*2^i)-1) := by
    rw [he,hP,show 2*(2*c)=4*c by ring]
    nlinarith [Nat.mul_lt_mul_of_pos_left (show 2*a < 4*c-1 by omega) (by omega : 0 < 4*c)]
  have h2 : mag P (2*c) = H (2*c) a := mag_prod (by omega) (by rw [hP];ring)
  rw [subtotal_cut hi hx]
  cases i with
  | zero =>
    simp only [pow_zero,mul_one] at he
    simp [subtotal,he,h2]
  | succ i =>
    have h1 : v*2^i = c := by rw [pow_succ,← mul_assoc] at he;omega
    have hd : v*2^i ∣ P := ⟨8*a,by rw [h1,hP];ring⟩
    have hl : 4*(v*2^i)^2 ≤ P := by rw [h1,hP];nlinarith
    have h3 := subtotal_le hv hd hl
    rw [h1,mag_prod h0 (show P = c*(4*(2*a)) by rw [hP];ring)] at h3
    rw [subtotal,sum_range_succ,he,h2,add_comm]
    exact Nat.add_le_add_left h3 _

lemma main_term {P v a b i r : ℕ} (hv : 0 < v) (hi : i+1 ≤ r)
    (he : v*2^(i+1) = a) (ha : 256 ≤ a) (hab : a < b) (hP : P = 4*a*b) :
    mag P a ≤ subtotal P v r ∧ 200*mag P v ≤ mag P a := by
  refine ⟨he ▸ subtotal_ge (P := P) (v := v) hi,?_⟩
  rw [show v*2^(i+1)=2*(v*2^i) by ring] at he
  have hd : 2*(v*2^i) ∣ P := ⟨4*b, by rw [he,hP];ring⟩
  have hl : 4*(2*(v*2^i))^2 ≤ P := by rw [he,hP];nlinarith
  have h1 := mag_grow_big (by omega) hd hl
  have h2 := mag_base_le hv (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
  rw [he] at h1
  omega

lemma dyad_split {t s : ℕ} (ht : 3 ≤ t) (h3 : 3 ∣ t) :
    ∃ i ≤ s, t*2^i < 2*2^(s-i) ∧ 2^(s-i) < 2*(t*2^i) ∧ t*2^i ≠ 2^(s-i) ∨
      (i = 0 ∧ 2*2^s ≤ t) := by
  have ex : ∃ i, 2^(s-i) < 2*(t*2^i) :=
    ⟨s, by rw [Nat.sub_self,pow_zero];nlinarith [show 0 < 2^s by positivity]⟩
  let i := Nat.find ex
  have hi : i ≤ s := Nat.find_min' ex (by rw [Nat.sub_self,pow_zero];nlinarith [show 0 < 2^s by positivity])
  have hs : 2^(s-i) < 2*(t*2^i) := Nat.find_spec ex
  refine ⟨i,hi,?_⟩
  by_cases hz : i = 0 ∧ 2*2^s ≤ t
  · exact Or.inr hz
  have hn : ∀ n : ℕ, ¬3 ∣ 2^n := fun n h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hd : 3 ∣ t*2^i := dvd_mul_of_dvd_left h3 _
  refine Or.inl ⟨?_,hs, fun he => hn _ (he ▸ hd)⟩
  by_cases h0 : i = 0
  · simp [h0] at hz ⊢;omega
  have hh : ¬2^(s-(i-1)) < 2*(t*2^(i-1)) := Nat.find_min ex (show i-1 < i by omega)
  rw [show s-(i-1)=s-i+1 by omega,pow_succ',show 2*(t*2^(i-1))=t*2^i by
    rw [← mul_assoc,mul_comm 2 t,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i)]] at hh
  exact lt_of_le_of_ne (le_of_not_gt hh) (fun he => hn (s-i+1) (by rw [pow_succ',← he];exact hd))

lemma dyad_large {t s : ℕ} (ht : 3 ≤ t) (h3 : 3 ∣ t) (hts : t < 2^s)
    (hl : 524288 ≤ t*2^(s+3)) :
    subtotal (t*2^(s+3)) t (s+3) ≠ subtotal (t*2^(s+3)) 2 (s+2) + 2*mag (t*2^(s+3)) t := by
  obtain ⟨i,hi,h⟩ := dyad_split (s := s) ht h3
  rcases h with ⟨hu,hv,hn⟩ | ⟨_,h⟩
  · let x := t*2^i
    let y := 2^(s-i)
    let P := t*2^(s+3)
    have he : P = 4*x*(2*y) := by
      dsimp [P,x,y]
      rw [pow_add,← Nat.add_sub_of_le hi] -- replace s by i+(s-i)
      rw [Nat.add_sub_cancel_left,pow_add]
      ring
    change 524288 ≤ P at hl
    change x < 2*y at hu
    change y < 2*x at hv
    change x ≠ y at hn
    have ht0 : 0 < t := by omega
    change subtotal P t (s+3) ≠ subtotal P 2 (s+2) + 2*mag P t
    rcases lt_or_gt_of_ne hn.symm with hlt | hgt
    · have hx : 256 ≤ x := by nlinarith [Nat.mul_le_mul_left x hlt.le]
      have hi0 : 0 < i := by
        by_contra! hn
        have hz : i = 0 := by omega
        simp [x,y,hz] at hlt hv
        omega
      have h1 := opposite (by decide : 0 < 2) (by omega : s-i ≤ s+2) (rfl : 2*2^(s-i)=2*y)
        hx hu (by omega) he
      have h2 := main_term ht0 (by omega : i-1+1 ≤ s+3)
        (show t*2^(i-1+1)=x by rw [Nat.sub_add_cancel hi0]) hx hu he
      omega
    · have he' : P = 4*y*(2*x) := by rw [he];ring
      have hy : 256 ≤ y := by nlinarith [Nat.mul_le_mul_left y hgt.le]
      have hi' : 1 ≤ s-i := by
        by_contra! hn
        have hz : s-i=0 := by omega
        simp [y,hz] at hy
      have h1 := opposite ht0 (by omega : i+1 ≤ s+3)
        (show t*2^(i+1)=2*x by dsimp [x];ring) hy hv (by omega) he'
      have h2 := subtotal_ge (P := P) (v := 2) (by omega : s-i-1 ≤ s+2)
      rw [show 2*2^(s-i-1)=y by rw [← pow_succ',Nat.sub_add_cancel hi']] at h2
      omega
  · omega


def fastMag (P v : ℕ) := if P/v < v-1 then 0 else fastC (P/v) (v-1)

def fastSum (P v : ℕ) : ℕ → ℕ
  | 0 => fastMag P v
  | i+1 => fastSum P v i + fastMag P (v*2^(i+1))

lemma fastMag_eq (P v : ℕ) : fastMag P v = mag P v := by
  unfold fastMag mag
  split
  · exact (Nat.choose_eq_zero_of_lt (by assumption)).symm
  · exact (Nat.choose_eq_descFactorial_div_factorial _ _).symm

lemma fastSum_eq (P v r : ℕ) : fastSum P v r = subtotal P v r := by
  induction r with
  | zero => simp [fastSum,fastMag_eq,subtotal]
  | succ i ih =>
    rw [fastSum,ih,fastMag_eq,subtotal,subtotal,sum_range_succ _ (i+1)]

def dyadTest (k r : ℕ) : Bool :=
  let t := 3^(k+1)
  let P := t*2^(r+1)
  if P < 524288 then fastSum P t (r+1) != fastSum P 2 r + 2*fastMag P t else true

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma dyad_finite : ∀ k : Fin 11, ∀ r : Fin 17, dyadTest k r = true := by
  decide +kernel

lemma dyad_small {k r : ℕ} (hl : 3^(k+1)*2^(r+1) < 524288) :
    subtotal (3^(k+1)*2^(r+1)) (3^(k+1)) (r+1) ≠
      subtotal (3^(k+1)*2^(r+1)) 2 r + 2*mag (3^(k+1)*2^(r+1)) (3^(k+1)) := by
  have hk : k < 11 := by
    by_contra! h
    have h' : 3^12*2^1 ≤ 3^(k+1)*2^(r+1) := by gcongr <;> omega
    omega
  have hr : r < 17 := by
    by_contra! h
    have h' : 3^1*2^18 ≤ 3^(k+1)*2^(r+1) := by gcongr <;> omega
    omega
  have hh : dyadTest k r = true := dyad_finite ⟨k,hk⟩ ⟨r,hr⟩
  simpa only [dyadTest,if_pos hl,bne_iff_ne,fastSum_eq,fastMag_eq] using hh

lemma dyad_high {t r : ℕ} (ht : 3 ≤ t) (h : 2^r < 2*t-1) :
    subtotal (t*2^(r+1)) t (r+1) ≠ subtotal (t*2^(r+1)) 2 r + 2*mag (t*2^(r+1)) t := by
  have he : t*2^(r+1) = 2*t*2^r := by ring
  have hcut := subtotal_cut (P := t*2^(r+1)) (v := t) (Nat.zero_le (r+1)) (by
    rw [pow_zero,mul_one,he]
    exact Nat.mul_lt_mul_of_pos_left h (by omega))
  have hpos : 0 < mag (t*2^(r+1)) 2 := by
    rw [mag_prod (by decide : 0 < 2) (show t*2^(r+1)=2*(t*2^r) by ring)]
    apply Nat.choose_pos
    exact show 0 < t*2^r from Nat.mul_pos (by omega) (by positivity)
  have h₀ := subtotal_base (P := t*2^(r+1)) (v := 2) (r := r)
  simp [subtotal] at hcut
  unfold subtotal at *
  omega

lemma dyad_middle {t s : ℕ} (ht : 3 ≤ t) (h : 2^s < t) (h' : t < 2^(s+1))
    (hl : 524288 ≤ t*2^(s+3)) :
    subtotal (t*2^(s+3)) t (s+3) ≠ subtotal (t*2^(s+3)) 2 (s+2) + 2*mag (t*2^(s+3)) t := by
  let x := 2^(s+1)
  let P := t*2^(s+3)
  have hu : x < 2*t := by dsimp [x];rw [pow_succ'];omega
  change t < x at h'
  have he : P = 4*t*x := by unfold P x;ring
  change 524288 ≤ P at hl
  have hx : 5 ≤ x := by nlinarith
  have hcut := subtotal_cut (P := P) (v := t) (by omega : 1 ≤ s+3) (by
    rw [he,show 2*(t*2^1)=4*t by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have hz : subtotal P t 1 = mag P t + mag P (2*t) := by
    rw [subtotal_tail];simp [subtotal]
  have h1 : mag P (2*t) = (2*x).choose (2*t-1) := mag_prod (by omega) (by rw [he];ring)
  have h2 : mag P x = U x (2*t) := mag_prod (by omega) (by rw [he];ring)
  have h3 := subtotal_ge (P := P) (v := 2) (by omega : s ≤ s+2)
  rw [← pow_succ'] at h3
  change mag P x ≤ _ at h3
  have h4 := middle_gap hx hu (by omega)
  change subtotal P t (s+3) ≠ subtotal P 2 (s+2) + 2*mag P t
  omega

lemma dyad_neq (k r : ℕ) :
    subtotal (3^(k+1)*2^(r+1)) (3^(k+1)) (r+1) ≠
      subtotal (3^(k+1)*2^(r+1)) 2 r + 2*mag (3^(k+1)*2^(r+1)) (3^(k+1)) := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : 3 ∣ 3^(k+1) := by rw [pow_succ'];exact dvd_mul_right _ _
  have hn : ∀ i : ℕ, 3^(k+1) ≠ 2^i :=
    fun i he => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow (he ▸ h3))
  by_cases hl : 3^(k+1)*2^(r+1) < 524288
  · exact dyad_small hl
  push Not at hl
  match r with
  | 0 => exact dyad_high ht (by norm_num;omega)
  | 1 => exact dyad_high ht (by norm_num;omega)
  | s+2 =>
    rcases lt_or_gt_of_ne (hn s) with h | h
    · exact dyad_large ht h3 h hl
    rcases lt_or_gt_of_ne (hn (s+1)) with h' | h'
    · exact dyad_middle ht h h' hl
    · exact dyad_high ht (by rw [pow_succ'];omega)

def signedMag (P v : ℕ) : ℤ := F (P/v) v

lemma signed_even (P v : ℕ) (hv : 0 < v) :
    signedMag P (2*v) = -(mag P (2*v) : ℤ) := by
  have hh : Odd (2*v-1) := ⟨v-1,by omega⟩
  rw [signedMag,F,hh.neg_one_pow,neg_one_mul]
  rfl

lemma signed_total {P v : ℕ} (hv : Odd v) (r : ℕ) :
    (∑ i ∈ range (r+1+1), signedMag P (v*2^i)) =
      (mag P v : ℤ) - subtotal P (2*v) r := by
  have hv0 := hv.pos
  rw [sum_range_succ',pow_zero,mul_one,add_comm,sub_eq_add_neg]
  congr 1
  · exact F_odd _ hv
  rw [subtotal,Nat.cast_sum,← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show v*2^(i+1)=2*(v*2^i) by ring, signed_even P _ (by positivity),mul_assoc]

lemma dyad_formula (k r : ℕ) :
    a (3^k*2^(r+1)) - 1 =
      (subtotal (3^(k+1)*2^(r+1)) (3^(k+1)) (r+1) : ℤ) -
      subtotal (3^(k+1)*2^(r+1)) 2 r - 2*mag (3^(k+1)*2^(r+1)) (3^(k+1)) := by
  let t := 3^(k+1)
  let P := t*2^(r+1)
  have ht : Odd t := (show Odd 3 by decide).pow
  have ht0 := ht.pos
  have he : a (3^k*2^(r+1)) =
      (∑ j ∈ range (r+1+1), signedMag P (1*2^j)) -
      (∑ j ∈ range (r+1+1), signedMag P (t*2^j)) := by
    rw [paired (by positivity) (fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)),
      Nat.sum_divisorsAntidiagonal (fun f g => B (t*g) f),
      Nat.sum_divisors_prime_pow Nat.prime_two,← sum_range_reflect (fun j => signedMag P (t*2^j)),
      ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have he' : P = 2^j*(t*2^(r+1-j)) := by
      rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hj']
    rw [Nat.pow_div hj' (by decide : 0 < 2),Nat.add_sub_cancel,one_mul,
      signedMag,signedMag,he',Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel _ (by positivity)]
    rfl
  rw [he,signed_total (by decide : Odd 1),signed_total ht,mul_one,subtotal_tail]
  have hu : mag P 1 = 1 := by simp [mag]
  rw [hu]
  push_cast
  dsimp [P,t]
  ring

theorem cofactor_power_two (k r : ℕ) : a (3^k*2^(r+1)) ≠ 1 := by
  have h := dyad_formula k r
  have hh := dyad_neq k r
  omega



lemma high_odd {M k : ℕ} (hM : 1 < M) (h3 : ¬ 3 ∣ M) (ho : Odd M)
    (h : M < 3^(k+1)) : a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  have ht0 : 0 < t := by change 0 < 3^(k+1);omega
  have ht : Odd t := (show Odd 3 by decide).pow
  have hM0 : 0 < M := by omega
  change M < t at h
  have ht' : M < t-1 := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := ht
    omega
  intro he
  have hr := residual (k := k) hM0 h3
  rw [he,sub_self] at hr
  apply (ne_of_gt _ ) hr.symm
  apply sum_pos'
  · intro z hz
    obtain ⟨hd,he'⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have h1 := Nat.le_mul_of_pos_right z.1 hg
    have h2 := Nat.le_mul_of_pos_right t hg
    have hfo : Odd z.1 := (Nat.odd_mul.mp (hd.symm ▸ ho : Odd (z.1*z.2))).1
    change 0 ≤ G (t*z.2) z.1
    by_cases hu : z.1 = 1
    · rw [hu,G_unit (by omega)]
    rw [G,B,if_neg hu,if_neg (by omega : t*z.2 ≠ 1),F_odd _ hfo,F,
      Nat.choose_eq_zero_of_lt (by omega : z.1 < t*z.2-1)]
    simp
  · refine ⟨(M,1),Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hM0.ne'⟩,?_⟩
    change 0 < G (t*1) M
    rw [mul_one,G,B,if_neg hM.ne',if_neg (by omega : t ≠ 1),F_odd _ ho,F,
      Nat.choose_eq_zero_of_lt ht']
    have hh := Nat.choose_pos (show M-1 ≤ t by omega)
    simp [hh]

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

lemma signed_sparse {α : Type*} [DecidableEq α] {P : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) (hne : S.Nonempty)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hl : ∀ i ∈ S, 9*(z i)^2 ≤ P)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ)) :
    ∑ i ∈ S, w i ≠ 0 := by
  obtain ⟨j,hj,hm⟩ := S.exists_max_image z hne
  have hs : (S.erase j).image z ⊆ Ico 1 (z j) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',lt_of_le_of_ne (hm i hi')
      (fun he => hne' (hinj hi' hj he))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _))] at h1
  have hh := h1.trans_lt (mag_total (hpos j hj) (hl j hj))
  intro he
  have h2 := abs_sum_le_sum_abs w (S.erase j)
  have h3 := sum_erase_add S w hj
  rw [he] at h3
  rw [eq_neg_of_add_eq_zero_left h3,abs_neg,hmag j hj] at h2
  have h4 : (∑ i ∈ S.erase j, |w i|) = ∑ i ∈ S.erase j, (mag P (z i) : ℤ) :=
    sum_congr rfl (fun i hi => hmag i (mem_of_mem_erase hi))
  rw [h4,← Nat.cast_sum] at h2
  exact (not_le_of_gt hh) (by exact_mod_cast h2)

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

theorem sparse {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      9*(min (3^(k+1)*g) f)^2 ≤ 3^(k+1)*M) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal.erase (1,M)
  have hM0 : 0 < M := by omega
  have ht : 2 < t := by
    have : 0 < 3^k := by positivity
    dsimp [t];rw [pow_succ];omega
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hne : S.Nonempty := by
    refine ⟨(M,1),mem_erase.mpr ⟨by simp [hM.ne'],?_⟩⟩
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hM0.ne'⟩
  have hmem {z : ℕ × ℕ} (hz : z ∈ S) : z ∈ M.divisorsAntidiagonal := mem_of_mem_erase hz
  have hpos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < t*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hmem hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hmem hz))⟩
  have hl (z : ℕ × ℕ) (hz : z ∈ S) : 9*(min (t*z.2) z.1)^2 ≤ t*M := by
    have he := (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1
    apply h z.1 z.2 he
    have hn := (mem_erase.mp hz).1
    have hp := (hpos hz).2
    by_contra! h'
    have hu : z.1 = 1 := by omega
    rw [hu,one_mul] at he
    exact hn (Prod.ext hu he)
  intro he
  have hh := paired (k := k) hM0 h3
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM0.ne'⟩
  have h2 : B (t*M) 1 = 1 := by
    have hu := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hu
  rw [he,← sum_erase_add _ _ h1, h2] at hh
  apply signed_sparse (P := t*M) S (fun z => min (t*z.2) z.1) (fun z => B (t*z.2) z.1)
    hne ((min_inj (by omega) ht3 h3).mono (erase_subset _ _))
    (fun z hz => lt_min (hpos hz).1 (hpos hz).2) hl
    (fun z hz => abs_B_min (hpos hz).1 (hpos hz).2 (by
      rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];ring) (hl z hz))
  exact add_right_cancel (hh.symm.trans (zero_add _).symm)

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

lemma gap_sum {α : Type*} [DecidableEq α] {D l : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {j : α} (hj : j ∈ S) (hj' : z j = D)
    (hd : 2 ≤ D) (hl : 5*D ≤ 2*l)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hsmall : ∀ i ∈ S, z i = D ∨ z i ≤ D/2)
    (hmag : ∀ i ∈ S, |w i| = (mag (D*l) (z i) : ℤ)) :
    ∑ i ∈ S, w i ≠ 0 := by
  have hs : (S.erase j).image z ⊆ Ico 1 (D/2+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',Nat.lt_succ_of_le ((hsmall i hi').resolve_left
      (fun he => hne' (hinj hi' hj (he.trans hj'.symm))))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag (D*l)) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _)),sum_Ico_succ_top (by omega : 1 ≤ D/2)] at h1
  have hd' : 9*(D/2)^2 ≤ D*l := by
    nlinarith [Nat.pow_le_pow_left (by omega : 2*(D/2) ≤ D) 2,Nat.mul_le_mul_left D hl]
  have h2 := mag_total (by omega : 0 < D/2) hd'
  have h3 := last_term hd hl
  have hh : ∑ i ∈ S.erase j, mag (D*l) (z i) < mag (D*l) D := by omega
  intro he
  have h4 := abs_sum_le_sum_abs w (S.erase j)
  have h5 := sum_erase_add S w hj
  rw [he] at h5
  rw [eq_neg_of_add_eq_zero_left h5,abs_neg,hmag j hj,hj'] at h4
  have h6 : (∑ i ∈ S.erase j, |w i|) = ∑ i ∈ S.erase j, (mag (D*l) (z i) : ℤ) :=
    sum_congr rfl (fun i hi => hmag i (mem_of_mem_erase hi))
  rw [h6,← Nat.cast_sum] at h4
  exact (not_le_of_gt hh) (by exact_mod_cast h4)

theorem factor_gap {k M D l a₀ b₀ : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hd : 2 ≤ D) (hP : 3^(k+1)*M = D*l) (hgap : 5*D ≤ 2*l)
    (ha : 1 < a₀) (hab : a₀*b₀=M) (htop : min (3^(k+1)*b₀) a₀ = D)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      min (3^(k+1)*g) f = D ∨ min (3^(k+1)*g) f ≤ D/2) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal.erase (1,M)
  have hM0 : 0 < M := by omega
  have ht : 2 < t := by
    have : 0 < 3^k := by positivity
    dsimp [t];rw [pow_succ];omega
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hj : (a₀,b₀) ∈ S := mem_erase.mpr ⟨by simp [ha.ne'], Nat.mem_divisorsAntidiagonal.mpr ⟨hab,hM0.ne'⟩⟩
  have hmem {z : ℕ × ℕ} (hz : z ∈ S) : z ∈ M.divisorsAntidiagonal := mem_of_mem_erase hz
  have hpos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < t*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hmem hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hmem hz))⟩
  have hl (z : ℕ × ℕ) (hz : z ∈ S) : min (t*z.2) z.1 = D ∨ min (t*z.2) z.1 ≤ D/2 := by
    have he := (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1
    apply h z.1 z.2 he
    have hn := (mem_erase.mp hz).1
    have hp := (hpos hz).2
    by_contra! h'
    have hu : z.1 = 1 := by omega
    rw [hu,one_mul] at he
    exact hn (Prod.ext hu he)
  intro he
  have hh := paired (k := k) hM0 h3
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM0.ne'⟩
  have h2 : B (t*M) 1 = 1 := by
    have hu := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hu
  rw [he,← sum_erase_add _ _ h1, h2] at hh
  apply gap_sum S (fun z => min (t*z.2) z.1) (fun z => B (t*z.2) z.1)
    hj htop hd hgap ((min_inj (by omega) ht3 h3).mono (erase_subset _ _))
    (fun z hz => lt_min (hpos hz).1 (hpos hz).2) hl
  · intro z hz
    have hp : t*z.2*z.1 = D*l := by
      rw [← hP,← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];dsimp [t];ring
    rcases hl z hz with hh|hh
    · rw [hh];exact last_abs hd hgap hp hh
    apply abs_B_min (hpos hz).1 (hpos hz).2 hp.symm
    nlinarith [Nat.pow_le_pow_left (by omega : 2*min (t*z.2) z.1 ≤ D) 2,Nat.mul_le_mul_left D hgap]
  · exact add_right_cancel (hh.symm.trans (zero_add _).symm)

lemma dvd_small {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : a = b ∨ a ≤ b/2 := by
  obtain ⟨c,hc⟩ := h
  by_cases hc' : c = 1
  · simp [hc'] at hc;exact Or.inl hc.symm
  right
  have : 2 ≤ c := by
    by_contra! h
    rw [show c = 0 by omega,mul_zero] at hc;omega
  have := Nat.mul_le_mul_left a this
  omega

theorem high_cofactor_gap {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (h : 5*M ≤ 2*3^(k+1)) : a (3^k*M) ≠ 1 := by
  apply factor_gap hM h3 hM (mul_comm _ _) h hM (mul_one _) (by rw [mul_one];omega)
  intro f g he hf
  have hg : 0 < g := by nlinarith
  have hf' : f ≤ M := he ▸ Nat.le_mul_of_pos_right _ hg
  have h1 := Nat.le_mul_of_pos_right (3^(k+1)) hg
  rw [min_eq_right (by omega : f ≤ 3^(k+1)*g)]
  exact dvd_small (by omega) ⟨g,he.symm⟩

theorem large_prime_gap {k L p : ℕ} (hp : p.Prime) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (h : 5*(3^(k+1)*L) ≤ 2*p) : a (3^k*(L*p)) ≠ 1 := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by
    unfold t;rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have htL : 2 ≤ t*L := by nlinarith
  change 5*(t*L) ≤ 2*p at h
  apply factor_gap (by nlinarith) h3 htL (by dsimp [t];ring) h hp.one_lt (mul_comm p L)
    (min_eq_left (by change t*L ≤ p;omega))
  intro f g he hf
  have hg : 0 < g := by nlinarith
  change min (t*g) f = t*L ∨ min (t*g) f ≤ t*L/2
  rcases hp.dvd_or_dvd (he.symm ▸ dvd_mul_left p L : p ∣ f*g) with hd|hd
  · have hh := Nat.le_of_dvd (by omega : 0 < f) hd
    have h1 := Nat.mul_le_mul_left t ((Nat.mul_le_mul_left_iff hp.pos).mp (by nlinarith : p*g ≤ p*L))
    rw [min_eq_left (by omega : t*g ≤ f)]
    apply dvd_small (by omega)
    obtain ⟨x,hx⟩ := hd
    have heq : L=g*x := (Nat.mul_left_cancel hp.pos (by rw [hx] at he;nlinarith))
    exact ⟨x,by rw [heq];ring⟩
  · have hh := Nat.le_of_dvd hg hd
    have h1 := (Nat.mul_le_mul_left_iff hp.pos).mp (by nlinarith : p*f ≤ p*L)
    right
    have : min (t*g) f ≤ f := min_le_right _ _
    have := Nat.mul_le_mul_right L ht
    omega


lemma F_two (d : ℕ) {e : ℕ} (he : 0 < e) :
    F d (2*e) = -(↑(d.choose (2*e-1)) : ℤ) := by
  have ho : Odd (2*e-1) := ⟨e-1,by omega⟩
  rw [F,ho.neg_one_pow,neg_one_mul]

lemma F_upper (d e : ℕ) : F d e ≤ (d.choose (e-1) : ℤ) := by
  have he : |F d e| = (d.choose (e-1) : ℤ) := by simp [F,abs_mul]
  exact (le_abs_self _).trans_eq he

lemma even_start {l f : ℕ} (hf : 0 < f) (hl : 5*f ≤ l) :
    G (2*l) f + G l (2*f) < 0 := by
  have h : 2*(2*l).choose (f-1) ≤ l.choose (2*f-1) := by
    have hh := last_term (by omega : 2 ≤ 2*f) (by omega : 5*(2*f) ≤ 2*l)
    rw [Nat.mul_div_cancel_left f (by decide : 0 < 2),
      mag_prod hf (show 2*f*l=f*(2*l) by ring),mag_prod (by omega : 0 < 2*f) rfl] at hh
    exact hh
  have hp := Nat.choose_pos (by omega : f-1 ≤ 2*l)
  have hu := F_upper (2*l) f
  have h1 : F f (2*l) = 0 := by simp [F,Nat.choose_eq_zero_of_lt (by omega : f < 2*l-1)]
  have h2 : F (2*f) l = 0 := by simp [F,Nat.choose_eq_zero_of_lt (by omega : 2*f < l-1)]
  rw [G,G,B,B,h1,h2,F_two l hf, if_neg (by omega : 2*l ≠ 1),
    if_neg (by omega : 2*f ≠ 1),if_neg (by omega : l ≠ 1)]
  split <;> omega

lemma even_neg {d e : ℕ} (hd : 1 < d) (he : 0 < e)
    (h : Odd d ∨ 2*e < d-1) : G d (2*e) ≤ 0 := by
  have hf : 0 ≤ F (2*e) d := by
    rcases h with h|h
    · rw [F_odd _ h];positivity
    · simp [F,Nat.choose_eq_zero_of_lt h]
  rw [G,B,F_two d he,if_neg (by omega : 2*e ≠ 1),if_neg hd.ne']
  omega

lemma even_block_neg {t f g r : ℕ} (ht : Odd t) (ht3 : 3 ≤ t)
    (hf : 0 < f) (hg : Odd g) (hl : 5*f ≤ t*g*2^r)
    (h : f*g*2^(r+1) < 4*t) :
    ∑ j ∈ range (r+1+1), G (t*g*2^(r+1-j)) (f*2^j) < 0 := by
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.sub_zero,Nat.add_sub_cancel,zero_add,pow_zero,mul_one,pow_one]
  rw [show t*g*2^(r+1)=2*(t*g*2^r) by ring,mul_comm f 2,add_assoc,add_comm (G _ (2*f))]
  apply add_neg_of_nonpos_of_neg _ (even_start hf hl)
  apply sum_nonpos
  intro j hj
  have hj' := mem_range.mp hj
  have hg0 := hg.pos
  have ht0 := ht.pos
  rw [show f*2^(j+1+1)=2*(f*2^(j+1)) by ring]
  have hd : t ≤ t*g*2^(r+1-(j+1+1)) := (Nat.le_mul_of_pos_right _ hg0).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  apply even_neg (by omega) (by positivity)
  by_cases hz : r+1-(j+1+1)=0
  · left;rw [hz,pow_zero,mul_one];exact ht.mul hg
  right
  have hd' : 2*t ≤ t*g*2^(r+1-(j+1+1)) := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hg0)
      (show 2^1 ≤ 2^(r+1-(j+1+1)) from Nat.pow_le_pow_right (by decide) (by omega))
  have hu : f*2^(j+1+1+1) ≤ f*g*2^(r+1) := by
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hg0)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he : 2*(f*2^(j+1)) < 2*t := by
    rw [show f*2^(j+1+1+1)=2*(2*(f*2^(j+1))) by ring] at hu
    omega
  omega

lemma even_reduce {k L r : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L*2^(r+1))
    (h : ∀ f g : ℕ, f*g=L → 0 < f → Odd g →
      ∑ j ∈ range (r+1+1), G (3^(k+1)*g*2^(r+1-j)) (f*2^j) < 0) :
    a (3^k*(L*2^(r+1))) < 1 := by
  have hL0 := hL.pos
  apply sub_neg.mp
  rw [residual (by positivity) h3, sum_prime_factor Nat.prime_two
    (Nat.coprime_two_right.mpr hL) _ (fun f g => G (3^(k+1)*g) f)]
  apply sum_neg
  · intro z hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := (Nat.odd_mul.mp (he.symm ▸ hL : Odd (z.1*z.2))).2
    simp_rw [← mul_assoc (3^(k+1))]
    exact h z.1 z.2 he hf hg
  · exact ⟨(L,1),Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hL0.ne'⟩⟩

theorem even_high {k L r : ℕ} (hL : Odd L) (h3 : ¬3 ∣ L*2^(r+1))
    (hl : 5*L ≤ 3^(k+1)*2^r) (h : L*2^(r+1) ≤ 4*3^(k+1)) :
    a (3^k*(L*2^(r+1))) < 1 := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu : L*2^(r+1) < 4*3^(k+1) := by
    apply lt_of_le_of_ne h
    intro hh
    exact h3 (hh.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega : k+1 ≠ 0)) 4)
  apply even_reduce hL h3
  intro f g he hf hg
  apply even_block_neg ((show Odd 3 by decide).pow) ht hf hg _ (by rwa [he])
  have hh := (Nat.le_mul_of_pos_right f hg.pos).trans_eq he
  exact (Nat.mul_le_mul_left 5 hh).trans (hl.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hg.pos)))

theorem high_four {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 4 ∣ M)
    (h : 5*M ≤ 8*3^(k+1)) : a (3^k*M) < 1 := by
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := by omega
  obtain ⟨r,L,ho,hr⟩ := Nat.exists_eq_two_pow_mul_odd hu0.ne'
  have he : M = L*2^(r+1+1) := by rw [hu,hr];ring
  rw [he] at h3 h ⊢
  apply even_high ho h3 _ (by omega)
  have h1 := Nat.le_mul_of_pos_right L (by positivity : 0 < 2^r)
  have h2 := Nat.le_mul_of_pos_right (3^(k+1)) (by positivity : 0 < 2^r)
  rw [show L*2^(r+1+1)=4*(L*2^r) by ring] at h
  rw [pow_succ 2,← mul_assoc]
  omega

theorem high_eight {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hd : 8 ∣ M)
    (h : M ≤ 4*3^(k+1)) : a (3^k*M) < 1 := by
  obtain ⟨u,hu⟩ := hd
  have hu0 : 0 < u := by omega
  obtain ⟨r,L,ho,hr⟩ := Nat.exists_eq_two_pow_mul_odd hu0.ne'
  have he : M = L*2^(r+2+1) := by rw [hu,hr];ring
  rw [he] at h3 h ⊢
  apply even_high ho h3 _ h
  have h1 := Nat.le_mul_of_pos_right L (by positivity : 0 < 2^r)
  have h2 := Nat.le_mul_of_pos_right (3^(k+1)) (by positivity : 0 < 2^r)
  rw [show L*2^(r+2+1)=8*(L*2^r) by ring] at h
  rw [pow_add 2,← mul_assoc]
  omega

lemma choose_prime_factor {p x j : ℕ} (hp : p.Prime) (hj : ¬ p ∣ j) : p ∣ (x*p).choose j := by
  by_cases hx : x = 0
  · rw [hx,zero_mul,Nat.choose_eq_zero_of_lt (by
      by_contra! h
      exact hj (by rw [show j=0 by omega];simp))]
    exact dvd_zero _
  have hp0 := hp.pos
  have h1 : 0 < x*p := Nat.mul_pos (by omega) hp0
  have h2 : 0 < j := Nat.pos_of_ne_zero (by intro he;exact hj (he.symm ▸ dvd_zero _))
  have hh := F_mod (d := x*p) (b := 1) (e := j+1) hp (by simp) h1 (by omega) (by simpa using hj)
  rw [Int.modEq_zero_iff_dvd,F,Nat.add_sub_cancel,pow_one] at hh
  have h := (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh
  rcases h with h|h
  · have h' := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h
    simp only [dvd_neg] at h'
    exact (hp.not_dvd_one (by exact_mod_cast h')).elim
  · exact_mod_cast h

lemma choose_twodigit {p : ℕ} (hp : p.Prime) (x y : ℕ) :
    (↑((x*p).choose (y*p)) : ℤ) ≡ ↑(x.choose y) [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => simp
    | succ y => simp [Nat.choose_eq_zero_of_lt (by positivity : 0 < (y+1)*p)]
  | succ x ih =>
    cases y with
    | zero => simp
    | succ y =>
      rw [Nat.succ_mul,add_comm (x*p),Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum]
      let n := (y+1)*p
      have hnp : p ≤ n := Nat.le_mul_of_pos_left _ (by omega)
      have hh : (∑ i ∈ range (n+1), (↑(p.choose i*((x*p).choose (n-i))) : ℤ)) ≡
          (∑ i ∈ range (n+1),
            ((if i=0 then (↑(x.choose (y+1)) : ℤ) else 0) +
             (if i=p then ↑(x.choose y) else 0))) [ZMOD (p:ℤ)^2] := by
        apply Int.ModEq.sum
        intro i hi
        by_cases hi0 : i=0
        · simpa [hi0,hp.ne_zero.symm,n] using ih (y+1)
        by_cases hip : i=p
        · simpa [hip,hp.ne_zero,n,Nat.succ_mul] using ih y
        rw [if_neg hi0,if_neg hip,add_zero,Int.modEq_zero_iff_dvd]
        rcases lt_or_gt_of_ne hip with h|h
        · have hn : ¬ p ∣ n-i := fun hd => Nat.not_dvd_of_pos_of_lt (by omega) h
            ((Nat.dvd_sub_iff_right (by omega : i ≤ n) (dvd_mul_left p (y+1))).mp hd)
          rw [sq]
          exact_mod_cast mul_dvd_mul (hp.dvd_choose_self hi0 h) (choose_prime_factor hp hn)
        · simp [Nat.choose_eq_zero_of_lt h]
      rw [sum_add_distrib, sum_ite_eq',sum_ite_eq', if_pos (mem_range.mpr (by omega)),
        if_pos (mem_range.mpr (by omega))] at hh
      rw [Nat.choose_succ_succ',Nat.cast_add,add_comm (↑(x.choose y) : ℤ)]
      exact hh

lemma choose_twodigit_pow {p : ℕ} (hp : p.Prime) (x y s : ℕ) :
    (↑((x*p^s).choose (y*p^s)) : ℤ) ≡ ↑(x.choose y) [ZMOD (p:ℤ)^2] := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ p s,← mul_assoc,← mul_assoc]
    exact (choose_twodigit hp _ _).trans ih

lemma D_twodigit {p y : ℕ} (hp : p.Prime) (ho : Odd p) (hy : 0 < y) (x s : ℕ) :
    D (x*p^s) (y*p^s) ≡ (p:ℤ)^s*D x y [ZMOD (p:ℤ)^(s+2)] := by
  have hp0 := hp.pos
  have hh : (-1:ℤ)^(y*p^s-1) = (-1:ℤ)^(y-1) := by
    have he : y*p^s-1 = (y-1)*p^s + (p^s-1) := by
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left (p^s) hy
      have : 0 < p^s := by positivity
      omega
    have hodd := ho.pow (n := s)
    have hev : Even (p^s-1) := by obtain ⟨a,ha⟩ := hodd;exact ⟨a,by omega⟩
    rw [he,pow_add,mul_comm (y-1),pow_mul,hodd.neg_one_pow,hev.neg_one_pow,mul_one]
  rw [D,D,hh,Nat.cast_mul,Nat.cast_pow,pow_add]
  have hu := ((choose_twodigit_pow hp x y s).mul_left ((-1:ℤ)^(y-1)*y)).mul_left' (c := (p:ℤ)^s)
  convert! hu using 1
  ring

lemma G_twodigit {p u v s : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hv : 0 < v)
    (hs : 2 ≤ s) :
    G (u*p^s) (v*p^s) ≡ (p:ℤ)^s*(D u v-D v u) [ZMOD (p:ℤ)^(s+2)] := by
  have hp0 := hp.pos
  have h1 := one_lt_pow₀ hp.one_lt (by omega : s ≠ 0)
  rw [G,B,if_neg (by nlinarith : v*p^s ≠ 1),if_neg (by nlinarith : u*p^s ≠ 1),sub_zero,
    add_zero,mul_sub]
  have aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      F (x*p^s) (y*p^s) ≡ (p:ℤ)^s*D x y [ZMOD (p:ℤ)^(s+2)] := by
    apply Int.ModEq.trans _ (D_twodigit hp ho hy x s)
    exact (F_D_mod hp (by omega : 0 < s) (by omega : 0 < s) (dvd_mul_left _ _) (dvd_mul_left _ _)
      (by positivity) (by positivity)).of_dvd (pow_dvd_pow _ (by omega))
  exact (aux hu hv).sub (aux hv hu)

lemma G_next {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v) (hvp : v < p) :
    G (u*p^3) (v*p) ≡ ↑(u*p^3) [ZMOD (p:ℤ)^4] := by
  have h0 := hp.pos
  have h1 := hp.one_lt
  have hv' : 1 < v*p := by nlinarith
  have hv2 : v*p < p^2 := by nlinarith
  have hp2 : p^2 < p^3 := by exact pow_lt_pow_right₀ hp.one_lt (by decide)
  have hu' := Nat.le_mul_of_pos_left (p^3) hu
  rw [G,B,if_neg hv'.ne',if_neg (by omega : u*p^3 ≠ 1),
    show F (v*p) (u*p^3) = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : v*p < u*p^3-1)],
    sub_zero,sub_zero,add_zero]
  exact F_first hp (dvd_mul_left (p^3) u) (by positivity) hv' (dvd_mul_left _ _) (by omega)

lemma inner_four {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hv : 0 < v)
    (hup : u < p) (hvp : v < p) :
    inner p 2 u v ≡ (p:ℤ)^2*((D u v - D v u)+p*((u:ℤ)-v)) [ZMOD (p:ℤ)^4] := by
  have h := ((G_next hp hu hv hvp).add (G_twodigit hp ho hu hv (by decide : 2 ≤ 2))).sub
    (G_next hp hv hu hup)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,show 2-1=1 by decide,
    Nat.sub_self,Nat.sub_zero,pow_one]
  rw [G_swap (u*p) (v*p^3),← sub_eq_add_neg]
  convert! h using 1
  push_cast
  ring

lemma inner_deep {p u v s : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hv : 0 < v)
    (hup : u < p) (hvp : v < p) (hs : 2 ≤ s) :
    inner p (2*s-2) u v ≡ (p:ℤ)^s*((D u v-D v u)+p*((u:ℤ)-v)) [ZMOD (p:ℤ)^(s+2)] := by
  induction s, hs using Nat.le_induction with
  | base => exact inner_four hp ho hu hv hup hvp
  | succ s hs ih =>
    rw [show 2*(s+1)-2=2*s-2+2 by omega]
    have hh := inner_lift hp hu hv (2*s-2)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+2 ≤ 2*s-2+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^s),← pow_succ] at h
    exact h

lemma G_deep_end {p u v s : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (hvp : v < p) (hs : 2 ≤ s) :
    G (u*p^(2*s)) v ≡ 0 [ZMOD (p:ℤ)^(s+2)] := by
  have hp2 := hp.two_le
  have h1 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 2*s)
  have h2 := Nat.le_mul_of_pos_left (p^(2*s)) hu
  by_cases h : v = 1
  · rw [h,G_unit (by nlinarith)]
  rw [Int.modEq_zero_iff_dvd]
  exact G_tail (a := 1) (m := s+1) hp (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _)
    (by omega) (by simpa using hvp.le) (by nlinarith)

lemma deep_block {p u v s : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hv : 0 < v)
    (hup : u < p) (hvp : v < p) (hs : 2 ≤ s) :
    (∑ j ∈ range (2*s+1), G (u*p^(2*s-j)) (v*p^j)) ≡
      (p:ℤ)^s*((D u v-D v u)+p*((u:ℤ)-v)) [ZMOD (p:ℤ)^(s+2)] := by
  have h0 := G_deep_end hp hu hv hvp hs
  have h1 := (G_deep_end hp hv hu hup hs).neg
  rw [← G_swap,neg_zero] at h1
  have he : (∑ j ∈ range (2*s+1), G (u*p^(2*s-j)) (v*p^j)) =
      inner p (2*s-2) u v + G (u*p^(2*s)) v + G u (v*p^(2*s)) := by
    rw [sum_range_succ,show range (2*s)=range (2*s-2+1+1) by congr 1;omega,
      sum_range_succ',inner]
    simp only [Nat.sub_zero,Nat.sub_self,pow_zero,mul_one]
    congr 2
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show 2*s-(j+1)=2*s-2-j+1 by omega]
  rw [he]
  simpa only [add_zero] using ((inner_deep hp ho hu hv hup hvp hs).add h0).add h1

lemma deep_congruence {p k L s : ℕ} (hp : p.Prime) (hs : 2 ≤ s)
    (hL : 0 < L) (h3 : ¬3 ∣ L) (h : 3^(k+1)*L < p) :
    a (3^k*(L*p^(2*s))) - 1 ≡
      (p:ℤ)^s * (central (3^(k+1)) L +
        p*((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f)))
        [ZMOD (p:ℤ)^(s+2)] := by
  let t : ℕ := 3^(k+1)
  have ht : 3 ≤ t := by
    unfold t
    rw [pow_succ]
    have : 0 < 3^k := by positivity
    omega
  change t*L < p at h
  have hp3 : 3 < p := by nlinarith
  have hLp : L < p := by nlinarith
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.ne
  have hc : ¬3 ∣ L*p^(2*s) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hcop : L.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hL hLp)).symm
  have hp0 := hp.pos
  rw [residual (by positivity) hc, sum_prime_factor hp hcop _ (fun f g => G (t*g) f)]
  have hh : (∑ z ∈ L.divisorsAntidiagonal, ∑ j ∈ range (2*s+1),
      G (t*(z.2*p^(2*s-j))) (z.1*p^j)) ≡
      ∑ z ∈ L.divisorsAntidiagonal, (p:ℤ)^s * ((D (t*z.2) z.1 - D z.1 (t*z.2)) +
        p*(↑(t*z.2) - ↑z.1))
        [ZMOD (p:ℤ)^(s+2)] := by
    apply Int.ModEq.sum
    intro z hz
    have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
    have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
    have hf0 := Nat.pos_of_mem_divisors hf
    have hg0 := Nat.pos_of_mem_divisors hg
    have hfL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hf).1
    have hgL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hg).1
    simp_rw [← mul_assoc t]
    exact deep_block hp (hp.odd_of_ne_two (by omega)) (Nat.mul_pos (by omega) hg0) hf0
      ((Nat.mul_le_mul_left t hgL).trans_lt h) (by omega) hs
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib (f := fun z : ℕ × ℕ => (↑(t*z.2) : ℤ)),
    Nat.sum_divisorsAntidiagonal' (fun _ g => (↑(t*g) : ℤ)),
    Nat.sum_divisorsAntidiagonal (fun f _ => (↑f : ℤ))] at hh
  simpa only [central,Nat.cast_mul,Nat.cast_sum,← mul_sum,sub_mul,one_mul,t] using hh

theorem deep_obstruction {p k L s : ℕ} (hp : p.Prime) (hs : 2 ≤ s)
    (hL : 0 < L) (h3 : ¬3 ∣ L) (h : 3^(k+1)*L < p)
    (he : a (3^k*(L*p^(2*s))) = 1) :
    (p:ℤ)^2 ∣ central (3^(k+1)) L + p*((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f)) := by
  have hh := deep_congruence hp hs hL h3 h
  rw [he,sub_self] at hh
  have hd := Int.modEq_zero_iff_dvd.mp hh.symm
  rw [pow_add,mul_dvd_mul_iff_left (by
    have := hp.pos
    positivity : (p:ℤ)^s ≠ 0)] at hd
  exact hd

theorem deep_exact {p k L s : ℕ} (hp : p.Prime) (hs : 2 ≤ s)
    (hL : 0 < L) (h3 : ¬3 ∣ L) (h : 3^(k+1)*L < p)
    (he : a (3^k*(L*p^(2*s))) = 1) :
    (p:ℤ) ∣ central (3^(k+1)) L ∧ ¬(p:ℤ)^2 ∣ central (3^(k+1)) L := by
  have hd := deep_obstruction hp hs hL h3 h he
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  constructor
  · exact (dvd_add_left (dvd_mul_right _ _)).mp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd)
  intro hc
  have hh := (dvd_add_right hc).mp hd
  have h2 : 2*L < p := by nlinarith
  have ht' : 3^(k+1) < p := by nlinarith
  rw [sq,mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0),
    ← Nat.cast_one (R := ℤ),← Nat.cast_sub (show 1 ≤ 3^(k+1) by omega),
    ← Nat.cast_mul,Int.natCast_dvd_natCast,hp.dvd_mul] at hh
  exact hh.elim (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) (sigma_prime_to hp L hL h2)

theorem large_prime_power {p k L r : ℕ} (hp : p.Prime) (hr : 3 ≤ r)
    (hL : 0 < L) (h3 : ¬3 ∣ L) (h : 3^(k+1)*L < p)
    (hc : (central (3^(k+1)) L).natAbs < p) :
    a (3^k*(L*p^r)) ≠ 1 := by
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul]
    intro he
    obtain ⟨hd,hn⟩ := deep_exact hp (by omega) hL h3 h he
    apply hn
    by_cases hz : central (3^(k+1)) L = 0
    · rw [hz];exact dvd_zero _
    have hu := Int.natAbs_dvd_natAbs.mpr hd
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) hc hu).elim
  · rw [hs]
    exact odd_large_prime hp (by omega) hL h3 h


def interior (p r t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal, inner p r (t*z.2) z.1

lemma interior_lift {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (L r : ℕ) :
    interior p (r+2) t L ≡ interior p r t L * p [ZMOD (p:ℤ)^(r+3)] := by
  rw [interior, interior, sum_mul]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  exact inner_lift hp (Nat.mul_pos ht hg) hf r

lemma interior_persist {p t m r : ℕ} (hp : p.Prime) (ht : 0 < t) (L : ℕ)
    (hm : m ≤ r+2) (hn : ¬ (p:ℤ)^m ∣ interior p r t L) (i : ℕ) :
    ¬ (p:ℤ)^(m+i) ∣ interior p (r+2*i) t L := by
  induction i with
  | zero => simpa using hn
  | succ i ih =>
    intro h
    rw [show r+2*(i+1) = r+2*i+2 by omega] at h
    have hh := Int.ModEq.trans
      ((interior_lift hp ht L (r+2*i)).symm.of_dvd
        (pow_dvd_pow _ (by omega : m+(i+1) ≤ r+2*i+3)))
      (Int.modEq_zero_iff_dvd.mpr h)
    rw [Int.modEq_zero_iff_dvd, ← add_assoc, pow_succ,
      mul_dvd_mul_iff_right (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at hh
    exact ih hh

lemma ends_vanish {p u v r b m : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (hb : 2 < p^b) (hv' : v ≤ p^b) (hm : b+m ≤ r) (hm' : 0 < m) :
    G (u*p^r) v ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
  have hh := Nat.pow_le_pow_right hp.pos (by omega : b+1 ≤ r)
  rw [pow_succ] at hh
  have h1 := Nat.le_mul_of_pos_left (p^r) hu
  have h2 := hp.two_le
  by_cases h : v=1
  · rw [h,G_unit (by nlinarith)]
  exact Int.modEq_zero_iff_dvd.mpr (G_tail hp (dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _)
    (by omega) hv' (by nlinarith))

lemma split_inner (p r u v : ℕ) :
    (∑ j ∈ range (r+2+1), G (u*p^(r+2-j)) (v*p^j)) =
      inner p r u v + G (u*p^(r+2)) v + G u (v*p^(r+2)) := by
  rw [sum_range_succ,sum_range_succ',inner]
  simp only [Nat.sub_zero,Nat.sub_self,pow_zero,mul_one]
  congr 2
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [show r+2-(j+1)=r-j+1 by omega]

lemma reduce_interior {p k L r b m : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(r+2))
    (ht : 3^(k+1)*L ≤ p^b) (hm : b+m ≤ r+2) (hm' : 0 < m) :
    a (3^k*(L*p^(r+2))) - 1 ≡ interior p r (3^(k+1)) L [ZMOD (p:ℤ)^(m+1)] := by
  let t := 3^(k+1)
  have ht0 : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  change t*L ≤ p^b at ht
  have hb : 2 < p^b := by nlinarith
  have hp0 := hp.pos
  rw [residual (by positivity) h3,sum_prime_factor hp hc _ (fun f g => G (t*g) f),interior]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
  have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
  have hf0 := Nat.pos_of_mem_divisors hf
  have hg0 := Nat.pos_of_mem_divisors hg
  have hfL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hf).1
  have hgL := Nat.le_of_dvd hL (Nat.mem_divisors.mp hg).1
  have hu0 := Nat.mul_pos (by omega : 0 < t) hg0
  have h1 := ends_vanish hp hu0 hf0 hb (by nlinarith) hm hm'
  have h2 := (ends_vanish hp hf0 hu0 hb ((Nat.mul_le_mul_left _ hgL).trans ht) hm hm').neg
  rw [← G_swap,neg_zero] at h2
  simp_rw [← mul_assoc t]
  rw [split_inner]
  simpa only [add_zero] using ((Int.ModEq.refl (inner p r (t*z.2) z.1)).add h1).add h2

theorem mixed_transfer {p k L r b m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L)
    (ht : 3^(k+1)*L ≤ p^b) (hm : b+m ≤ r+2) (hm' : 0 < m)
    (hn : ¬ (p:ℤ)^(m+1) ∣ interior p r (3^(k+1)) L) (i : ℕ) :
    a (3^k*(L*p^(r+2*i+2))) ≠ 1 := by
  have hb : 0 < b := by
    by_contra! h
    rw [show b=0 by omega,pow_zero] at ht
    have h1 := one_lt_pow₀ (by decide : 1 < 3) (by omega : k+1 ≠ 0)
    nlinarith
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have h3' : ¬3 ∣ L*p^(r+2*i+2) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have h1 := reduce_interior hp hc hL h3' ht (by omega : b+(m+i) ≤ r+2*i+2) (by omega)
  intro he
  rw [he,sub_self] at h1
  apply interior_persist hp (by positivity) L (by omega) hn i
  rw [show m+1+i=m+i+1 by omega]
  exact Int.modEq_zero_iff_dvd.mp h1.symm

lemma two_anti (H : ℕ → ℕ → ℤ) :
    (∑ z ∈ Nat.divisorsAntidiagonal 2, H z.1 z.2) = H 1 2 + H 2 1 := by
  rw [Nat.sum_divisorsAntidiagonal H, Nat.Prime.divisors Nat.prime_two]
  simp

lemma interior_two (p r : ℕ) :
    interior p r 3 2 = inner p r 6 1 + inner p r 3 2 := by
  rw [interior,two_anti (fun f g => inner p r (3*g) f)]

lemma central_two : central 3 2 = 0 := by
  rw [central,two_anti (fun f g => D (3*g) f - D f (3*g))]
  decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma five_seed : (¬ (5:ℤ)^4 ∣ interior 5 3 3 2) ∧ (¬ (5:ℤ)^5 ∣ interior 5 4 3 2) := by
  simp only [interior_two,inner,sum_range_succ,sum_range_zero,G,B,F,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma double_power_formula {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (r : ℕ) : a (2*p^(r+2))-1 = interior p r 3 2 + G (6*p^(r+2)) 1 + G 6 (p^(r+2))
      + G (3*p^(r+2)) 2 + G 3 (2*p^(r+2)) := by
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have h3 : ¬3 ∣ 2*p^(r+2) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim (by decide)
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hc : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)
  have hp0 := hp.pos
  have h := residual (k := 0) (by positivity : 0 < 2*p^(r+2)) h3
  rw [pow_zero,one_mul,pow_one,sum_prime_factor hp hc _ (fun f g => G (3*g) f)] at h
  simp_rw [← mul_assoc 3,split_inner] at h
  rw [two_anti (fun f g => inner p r (3*g) f + G (3*g*p^(r+2)) f + G (3*g) (f*p^(r+2)))] at h
  rw [h,interior_two,one_mul,mul_one]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma five_small : a (2*5^3) ≠ 1 ∧ a (2*5^4) ≠ 1 := by
  constructor
  · intro h
    have he := double_power_formula (by decide : Nat.Prime 5) (by decide) (by decide) 1
    rw [h,sub_self] at he
    apply (show (0:ℤ) ≠ _ from ?_) he
    simp only [interior_two,inner,sum_range_succ,sum_range_zero,G,B,F,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  · intro h
    have he := double_power_formula (by decide : Nat.Prime 5) (by decide) (by decide) 2
    rw [h,sub_self] at he
    apply (show (0:ℤ) ≠ _ from ?_) he
    simp only [interior_two,inner,sum_range_succ,sum_range_zero,G,B,F,
      Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel

lemma five_many (r : ℕ) (hr : 3 ≤ r) : a (2*5^r) ≠ 1 := by
  have hp : Nat.Prime 5 := by decide
  by_cases h : r < 5
  · interval_cases r
    · exact five_small.1
    · exact five_small.2
  rcases Nat.even_or_odd r with ⟨i,hi⟩|⟨i,hi⟩
  · have hh := mixed_transfer (k := 0) (L := 2) (r := 4) (b := 2) (m := 4)
      hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      five_seed.2 (i-3)
    rw [pow_zero,one_mul,show 4+2*(i-3)+2=r by omega] at hh
    exact hh
  · have hh := mixed_transfer (k := 0) (L := 2) (r := 3) (b := 2) (m := 3)
      hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      five_seed.1 (i-2)
    rw [pow_zero,one_mul,show 3+2*(i-2)+2=r by omega] at hh
    exact hh

theorem twice_many {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 3 ≤ r) :
    a (2*p^r) ≠ 1 := by
  by_cases h : p = 5
  · subst p;exact five_many r hr
  have h7 : 7 ≤ p := by
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
    omega
  simpa using large_prime_power (k := 0) (L := 2) hp hr (by decide) (by decide)
    (by norm_num;omega) (by simp [central_two];omega)


lemma choose_twice (m k : ℕ) (hk : k ≤ m) :
    2^k*m.choose k ≤ (2*m).choose k := by
  induction k with
  | zero => simp
  | succ j ih =>
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+1)).mp
    rw [mul_assoc,Nat.choose_succ_right_eq,Nat.choose_succ_right_eq,pow_succ]
    calc
      _ = (2^j*m.choose j)*(2*(m-j)) := by ring
      _ ≤ _ := Nat.mul_le_mul (ih (by omega)) (by omega)

lemma square_interior {p : ℕ} (hp : 5 ≤ p) :
    4*(3*p).choose (2*p-1) ≤ (6*p).choose (p-1) := by
  have h := Nat.choose_succ_right_eq (3*p) (p-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),show 3*p-(p-1)=2*p+1 by omega] at h
  have h1 := Nat.choose_succ_right_eq (3*p) p
  rw [show 3*p-p=2*p by omega] at h1
  have h2 : (3*p).choose (p+1) ≤ 4*(3*p).choose (p-1) := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < p+1)).mp
    rw [h1]
    nlinarith
  have h3 := choose_twice (3*p) (p-1) (by omega)
  have h4 : 16 ≤ 2^(p-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ p-1)
  rw [← Nat.choose_symm (by omega : 2*p-1 ≤ 3*p),show 3*p-(2*p-1)=p+1 by omega,
    show 6*p=2*(3*p) by omega]
  nlinarith

lemma square_outer {p : ℕ} (hp : 5 ≤ p) :
    2*((2*p^2).choose 2 + 3*p^2) < (6*p).choose (p-1) := by
  have ha : (6*p).choose 4 ≤ (6*p).choose (p-1) := by
    have aux (j : ℕ) (hj : 4 ≤ j) (hu : j ≤ p-1) : (6*p).choose 4 ≤ (6*p).choose j := by
      induction j,hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact aux _ (by omega) le_rfl
  have h := Nat.descFactorial_eq_factorial_mul_choose (6*p) 4
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (2*p^2) 2
  rw [show Nat.factorial 4=24 by decide] at h
  rw [show Nat.factorial 2=2 by decide] at h2
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one] at h h2
  have hh : (5*p)^4 ≤ (6*p-3)*((6*p-2)*((6*p-1)*(6*p))) := by
    rw [show (5*p)^4=5*p*(5*p*(5*p*(5*p))) by ring]
    gcongr <;> omega
  have hu : 24*(2*((2*p^2).choose 2 + 3*p^2)) < (5*p)^4 := by
    have hp' : p^2 ≤ p^4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [Nat.mul_le_mul_right (2*p^2) (by omega : 2*p^2-1 ≤ 2*p^2)]
  omega

lemma G_F {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G d e = F d e := by
  rw [G,B,if_neg he.ne',if_neg (by omega : d ≠ 1),
    show F e d = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : e < d-1)]]
  ring

theorem twice_square {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    a (2*p^2) ≠ 1 := by
  have ho := hp.odd_of_ne_two (by omega)
  have h25 : 25 ≤ p^2 := by nlinarith
  have he := double_power_formula hp (by omega) (by omega) 0
  simp only [interior_two,inner,sum_range_one,Nat.sub_zero,pow_one,one_mul,Nat.zero_add] at he
  rw [G_F (by omega : 1 < p) (by omega : p+1 < 6*p),F_odd _ ho,
    G_F (by omega : 1 < 2*p) (by omega : 2*p+1 < 3*p), F_two _ (by omega),
    G_unit (by omega),G_swap 6,G_swap 3 (2*p^2),G_F (by decide : 1 < 6) (by omega),
    G_F (by decide : 1 < 2) (by omega),G_F (by decide : 1 < 3) (by omega),
    F_odd _ (by decide : Odd 3),F,F] at he
  norm_num [Nat.choose_one_right] at he
  simp only [← Nat.cast_pow] at he
  have h1 := square_interior hp5
  have h2 := square_outer hp5
  omega

theorem twice_prime_power {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (r : ℕ) :
    a (2*p^r) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p; rw [← pow_succ']; exact power_two (r+1) (by omega)
  have hp5 : 5 ≤ p := by
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    have := hp.two_le
    omega
  match r with
  | 0 => simpa using prime_cofactor Nat.prime_two (by decide) 0
  | 1 => simpa using double_prime hp hp5
  | 2 => exact twice_square hp hp5
  | n+3 => exact twice_many hp hp5 (by omega)


def boundary (p r t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal, (G (t*z.2*p^r) z.1 - G (z.1*p^r) (t*z.2))

lemma split_boundary {p k L : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (r : ℕ) (h3 : ¬3 ∣ L*p^(r+2)) :
    a (3^k*(L*p^(r+2)))-1 = interior p r (3^(k+1)) L + boundary p (r+2) (3^(k+1)) L := by
  have hp0 := hp.pos
  rw [residual (by positivity) h3,sum_prime_factor hp hc _ (fun f g => G (3^(k+1)*g) f),
    interior,boundary,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  simp_rw [← mul_assoc (3^(k+1))]
  rw [split_inner,G_swap (3^(k+1)*z.2),sub_eq_add_neg,add_assoc]

lemma interior_iter {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (L h i : ℕ) :
    interior p (h+2*i) t L ≡ (p:ℤ)^i * interior p h t L [ZMOD (p:ℤ)^(h+2+i)] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show h+2*(i+1)=h+2*i+2 by omega]
    have hh := interior_lift hp ht L (h+2*i)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : h+2+(i+1) ≤ h+2*i+3))).trans
    have hx := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^i),← pow_succ] at hx
    exact hx

theorem boundary_obstruction {p k L h i : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(h+2*i+2)) (he : a (3^k*(L*p^(h+2*i+2))) = 1) :
    (p:ℤ)^(h+2+i) ∣ (p:ℤ)^i * interior p h (3^(k+1)) L +
      boundary p (h+2*i+2) (3^(k+1)) L := by
  have hh := (interior_iter hp (by positivity : 0 < 3^(k+1)) L h i).add_right
    (boundary p (h+2*i+2) (3^(k+1)) L)
  rw [← split_boundary hp hc hL _ h3,he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm

lemma choose_front {p x y b m : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ x)
    (hx : 0 < x) (h1 : 1 < y) (hy : ¬p^b ∣ y-1) : (p:ℤ)^(m+1) ∣ F x y := by
  rw [F]
  apply dvd_mul_of_dvd_right
  suffices p^(m+1) ∣ x.choose (y-1) by exact_mod_cast this
  apply prime_split_aux hp b m _ _ hy
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  rw [show y-1=y-2+1 by omega,mul_comm,← Nat.add_one_mul_choose_eq]
  exact dvd_mul_of_dvd_left hd _

lemma choose_back {p x y b m : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ x)
    (hx : 0 < x) (hy : ¬p^b ∣ y+1) : (p:ℤ)^(m+1) ∣ F y x := by
  rw [F]
  apply dvd_mul_of_dvd_right
  suffices p^(m+1) ∣ y.choose (x-1) by exact_mod_cast this
  apply prime_split_aux hp b m _ _ hy
  rw [Nat.add_one_mul_choose_eq, Nat.sub_add_cancel hx]
  exact dvd_mul_of_dvd_right hd _

lemma lucas_prev {p r : ℕ} (hp : p.Prime) (x y : ℕ) :
    (↑((x*p^r+(p^r-1)).choose (y*p^r+(p^r-1))) : ℤ) ≡ ↑(x.choose y) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  let q := p^r
  have hq : 0 < q := by unfold q; positivity
  let n := y*q+(q-1)
  have hqn : q-1 ≤ n := Nat.le_add_left _ _
  have hc := Choose.choose_pow_mul_pow_mul_modEq_choose (p := p) (k := r) (a := x) (b := y)
  rw [mul_comm (p^r) x,mul_comm (p^r) y] at hc
  have ht : (∑ i ∈ range (n+1), (↑((q-1).choose i*((x*q).choose (n-i))) : ℤ)) ≡
      (∑ i ∈ range (n+1), if i=q-1 then (↑(x.choose y) : ℤ) else 0) [ZMOD (p:ℤ)] := by
    apply Int.ModEq.sum
    intro i hi
    by_cases h : i=q-1
    · simpa only [h,n,Nat.add_sub_cancel,Nat.choose_self,one_mul,if_true] using hc
    rw [if_neg h,Int.modEq_zero_iff_dvd]
    rcases lt_or_gt_of_ne h with h|h
    · have hn : ¬ q ∣ n-i := by
        rw [show n-i=y*q+(q-1-i) by dsimp [n];omega]
        exact fun hd => Nat.not_dvd_of_pos_of_lt (by omega) (by omega : q-1-i < q)
          ((Nat.dvd_add_right (dvd_mul_left q y)).mp hd)
      have hd : p ∣ (x*q).choose (n-i) := by
        by_cases hx : x = 0
        · rw [hx,zero_mul,Nat.choose_eq_zero_of_lt (by omega : 0 < n-i)]
          exact dvd_zero _
        have hh := choose_front (m := 0) (b := r) (x := x*q) (y := n-i+1) hp
          (dvd_mul_left q x) (Nat.mul_pos (Nat.pos_of_ne_zero hx) hq) (by omega) (by simpa using hn)
        rw [F,Nat.add_sub_cancel,pow_one] at hh
        rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh with h|h
        · have h' := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h
          rw [dvd_neg] at h'
          exact (hp.not_dvd_one (by exact_mod_cast h')).elim
        exact_mod_cast h
      exact_mod_cast dvd_mul_of_dvd_right hd ((q-1).choose i)
    · simp [Nat.choose_eq_zero_of_lt h]
  rw [sum_ite_eq',if_pos (mem_range.mpr (by omega))] at ht
  rw [add_comm (x*p^r),Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum]
  exact ht

lemma F_front_lucas {p r u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (hv : 0 < v) :
    F (u*p^r) v ≡ (if p^r ∣ v-1 then F u ((v-1)/p^r+1) else 0) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  split
  next hd =>
    obtain ⟨a,ha⟩ := hd
    have hh := Choose.choose_pow_mul_pow_mul_modEq_choose (p := p) (k := r) (a := u) (b := a)
    rw [mul_comm (p^r) u] at hh
    rw [F,F,ha,Nat.mul_div_cancel_left _ (by positivity),Nat.add_sub_cancel,pow_mul,
      (ho.pow (n := r)).neg_one_pow]
    exact hh.mul_left _
  next hd =>
    have h1 : 1 < v := by
      by_contra! h
      exact hd (by rw [show v=1 by omega];simp)
    exact Int.modEq_zero_iff_dvd.mpr (by
      simpa only [Nat.zero_add,Nat.add_zero,pow_one] using choose_front (m := 0) hp (dvd_mul_left _ u)
        (by positivity) h1 hd)

lemma F_back_lucas {p r u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) :
    F v (u*p^r) ≡ (if p^r ∣ v+1 then F ((v+1)/p^r-1) u else 0) [ZMOD (p:ℤ)] := by
  have hp0 := hp.pos
  have hq : 0 < p^r := by positivity
  have hx : u*p^r-1 = (u-1)*p^r+(p^r-1) := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left (p^r) hu
    omega
  split
  next hd =>
    obtain ⟨a,ha⟩ := hd
    have ha0 : 0 < a := by
      by_contra! h
      rw [show a=0 by omega,mul_zero] at ha
      omega
    have hv : v = (a-1)*p^r+(p^r-1) := by
      rw [Nat.sub_mul,one_mul,mul_comm a,← ha]
      have h := Nat.le_mul_of_pos_right (p^r) ha0
      omega
    have he : Even (p^r-1) := by
      obtain ⟨w,hw⟩ := ho.pow (n := r)
      exact ⟨w,by omega⟩
    rw [F,F,ha,Nat.mul_div_cancel_left _ hq,hv,hx,pow_add,he.neg_one_pow,mul_one,
      mul_comm (u-1) (p^r),pow_mul,(ho.pow (n := r)).neg_one_pow,mul_comm (p^r) (u-1)]
    exact (lucas_prev (r := r) hp (a-1) (u-1)).mul_left _
  next hd =>
    exact Int.modEq_zero_iff_dvd.mpr (by
      simpa only [Nat.zero_add,Nat.add_zero,pow_one] using choose_back (m := 0) hp (dvd_mul_left _ u) (by positivity) hd)

def reducedG (q u v : ℕ) : ℤ :=
  (if q ∣ v-1 then F u ((v-1)/q+1) else 0) -
    (if q ∣ v+1 then F ((v+1)/q-1) u else 0) - (if v=1 then 1 else 0)

lemma G_lucas {p r u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) :
    G (u*p^r) v ≡ reducedG (p^r) u v [ZMOD (p:ℤ)] := by
  have hq := one_lt_pow₀ hp.one_lt hr.ne'
  rw [G,B,if_neg (by nlinarith : u*p^r ≠ 1),add_zero,reducedG]
  exact ((F_front_lucas hp ho hu hv).sub (F_back_lucas hp ho hu)).sub (Int.ModEq.refl _)

def reduced (q t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal,
    (reducedG q (t*z.2) z.1 - reducedG q z.1 (t*z.2))

lemma reduced_block {p r u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r) :
    (∑ j ∈ range (r+1), G (u*p^(r-j)) (v*p^j)) ≡
      reducedG (p^r) u v - reducedG (p^r) v u [ZMOD (p:ℤ)] := by
  have hp0 := hp.pos
  have h := (G_lucas hp ho hu hv hr).sub (G_lucas hp ho hv hu hr)
  apply Int.ModEq.trans _ h
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [sum_range_succ,sum_range_succ']
  simp only [Nat.sub_zero,Nat.sub_self,pow_zero,mul_one,G_swap u (v*p^(i+1)),sub_eq_add_neg]
  have hh : (∑ j ∈ range i,G (u*p^(i+1-(j+1))) (v*p^(j+1))) ≡ 0 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]
    apply dvd_sum
    intro j hj
    have := mem_range.mp hj
    have h1 := G_both hp (by decide : 0 < 1)
      (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega : 1 ≤ i+1-(j+1))) u)
      (dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j+1 ≠ 0)) v)
      (by positivity) (by positivity)
    rw [pow_one,Int.modEq_zero_iff_dvd] at h1
    exact h1
  simpa only [zero_add] using (hh.add_right (G (u*p^(i+1)) v)).add_right (-G (v*p^(i+1)) u)

lemma reduced_congruence {p r k L : ℕ} (hp : p.Prime) (ho : Odd p) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^r) (hr : 0 < r) :
    a (3^k*(L*p^r)) - 1 ≡ reduced (p^r) (3^(k+1)) L [ZMOD (p:ℤ)] := by
  have hp0 := hp.pos
  rw [residual (by positivity) h3,sum_prime_factor hp hc _ (fun f g => G (3^(k+1)*g) f),
    reduced]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  simp_rw [← mul_assoc (3^(k+1))]
  exact reduced_block hp ho (by positivity) hf hr

theorem lucas_obstruction {p r k L : ℕ} (hp : p.Prime) (ho : Odd p) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^r) (hr : 0 < r) (he : a (3^k*(L*p^r))=1) :
    (p:ℤ) ∣ reduced (p^r) (3^(k+1)) L := by
  have hh := reduced_congruence (k := k) hp ho hc hL h3 hr
  rw [he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm


lemma reduced_unit {q u : ℕ} (hq : 2 < q) : reducedG q u 1 = 0 := by
  simp [reducedG,F,Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq]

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

def shortC (n k : ℕ) := if n<k then 0 else fastC n k

lemma choose_short (n k : ℕ) : n.choose k = shortC n k := by
  rw [shortC]
  split
  · exact Nat.choose_eq_zero_of_lt (by assumption)
  · exact Nat.choose_eq_descFactorial_div_factorial _ _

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

lemma G_odd_pos {u v : ℕ} (ho : Odd u) (hv : Odd v) (hv' : 1 < v) (huv : v < u) :
    0 < G u v := by
  have hh : v+1 < u := by
    obtain ⟨x,hx⟩ := ho
    obtain ⟨y,hy⟩ := hv
    omega
  rw [G_F hv' hh,F_odd _ hv]
  exact_mod_cast Nat.choose_pos (by omega : v-1 ≤ u)


lemma cutoff_bound {D l : ℕ} (hD : 3 ≤ D) : D ≤ 8*cutoff D l := by
  rw [cutoff];split_ifs <;> omega

lemma proper_divisor {M x y : ℕ} (he : x*y=M) (hy : 1 < y) :
    x ≤ M/M.minFac ∧ M.minFac ≤ y := by
  have hd : M.minFac ≤ y := Nat.minFac_le_of_dvd hy ⟨x,by rw [mul_comm];exact he.symm⟩
  exact ⟨(Nat.le_div_iff_mul_le (Nat.minFac_pos _)).mpr ((Nat.mul_le_mul_left _ hd).trans_eq he),hd⟩

theorem proper_required {M k : ℕ} (h3 : ¬3 ∣ M) (he : a (3^k*M)=1)
    (ht : 3*3^(k+1) ≤ 2*M) :
    cutoff (3^(k+1)) M < M/M.minFac := by
  have ht3 : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨x,y,hx,hy,hxy,hneg,hb⟩ := opposition h3 he (by omega : 1 < M) (by decide : 0 < 1)
    (mul_one M) (by rw [mul_one];omega) rfl ht3 ht
  have hy' : 1 < y := by
    by_contra! hn
    rw [show y=1 by omega,mul_one] at hxy
    rw [show y=1 by omega,hxy] at hneg
    exact (not_lt_of_ge (mul_self_nonneg _)) hneg
  exact hb.trans_le ((min_le_right _ _).trans (proper_divisor hxy hy').1)

theorem reverse_required {M k : ℕ} (h3 : ¬3 ∣ M) (ho : Odd M)
    (he : a (3^k*M)=1) (hQ : 3 ≤ M/M.minFac)
    (ht : 3*(M/M.minFac) ≤ 2*(3^(k+1)*M.minFac)) :
    cutoff (M/M.minFac) (3^(k+1)*M.minFac) < 3^(k+1) := by
  let Q := M/M.minFac
  let d := M.minFac
  let t := 3^(k+1)
  have heq : Q*d=M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  change 3*Q ≤ 2*(t*d) at ht
  change 3 ≤ Q at hQ
  have hd : 0 < d := Nat.minFac_pos _
  have ht' : Odd t := (show Odd 3 by decide).pow
  have hodd : Odd Q ∧ Odd d := Nat.odd_mul.mp (heq.symm ▸ ho)
  have hp : t*M = Q*(t*d) := by rw [← heq];ring
  obtain ⟨x,y,hx,hy,hxy,hneg,hb⟩ := opposition h3 he (by omega : 1 < Q) hd heq
    (min_eq_right (by change Q ≤ t*d;omega)) hp hQ ht
  have hpos := G_odd_pos (ht'.mul hodd.2) hodd.1 (by omega : 1 < Q) (by omega)
  have hy1 : y=1 := by
    by_contra hn
    obtain ⟨hxQ,hdy⟩ := proper_divisor hxy (by omega : 1 < y)
    have h1 : x < t*y := lt_of_lt_of_le (show x < t*d by change x ≤ Q at hxQ;omega)
      (Nat.mul_le_mul_left _ hdy)
    have hox : Odd x ∧ Odd y := Nat.odd_mul.mp (hxy.symm ▸ ho)
    have hp' := G_odd_pos (ht'.mul hox.2) hox.1 hx h1
    exact (not_lt_of_ge (mul_pos hp' hpos).le) hneg
  rw [hy1,mul_one] at hb
  exact hb.trans_le (min_le_left _ _)

lemma cutoff_separation {t Q d : ℕ} (ht : 3 ≤ t) (hd : 20 ≤ d) (h : t ≠ Q)
    (hc : cutoff t (Q*d) < Q) : t < Q := by
  have hh := Nat.mul_le_mul_left Q hd
  rw [cutoff] at hc
  split_ifs at hc <;> omega

lemma odd_of_large_minFac {M : ℕ} (hd : 20 ≤ M.minFac) : Odd M := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hh := Nat.minFac_le_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
  omega

theorem rough_window {M k : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (hd : 20 ≤ M.minFac)
    (he : a (3^k*M)=1) :
    (2*M < 3*3^(k+1) ∧ 3^(k+1) < M) ∨ 2*3^(k+1)*M.minFac^2 < 3*M := by
  let t := 3^(k+1)
  let Q := M/M.minFac
  let d := M.minFac
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ho := odd_of_large_minFac hd
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have htM : t < M := by
    rcases lt_trichotomy t M with h|h|h
    · exact h
    · exact (h3 (h ▸ ht3)).elim
    · exact (high_odd hM h3 ho h he).elim
  have hQd : Q*d=M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have hn : t ≠ Q := fun hh => h3 (dvd_trans (hh ▸ ht3 : 3 ∣ Q) ⟨d,hQd.symm⟩)
  by_cases hh : 2*M < 3*t
  · exact Or.inl ⟨hh,htM⟩
  right
  have hQ : t < Q := by
    apply cutoff_separation ht hd hn
    rw [hQd]
    exact proper_required h3 he (by change 3*t ≤ 2*M;omega)
  have h1 : 2*(t*d) < 3*Q := by
    by_contra! h
    have h2 := reverse_required h3 ho he (by change 3 ≤ Q;omega) h
    have h3' := cutoff_separation (by omega : 3 ≤ Q) hd hn.symm h2
    omega
  change 2*t*d^2 < 3*M
  nlinarith [Nat.mul_lt_mul_of_pos_right h1 (by change 0 < M.minFac;omega : 0 < d)]


def closePair (t M : ℕ) : Prop :=
  ∃ f g : ℕ, 1 < f ∧ 0 < g ∧ f*g=M ∧ 2*f < 3*(t*g) ∧ 2*(t*g) < 3*f

def crossing (t M : ℕ) : Prop :=
  ∃ x y : ℕ, x ∣ M ∧ y ∣ M ∧ 1 < x ∧ x^2 < t*M ∧ t*M < y^2 ∧ y < 20*x

lemma max_opposite {D l z : ℕ} (hz : z < D) (hc : cutoff D l < z) :
    l < 20*z := by
  rw [cutoff] at hc
  split_ifs at hc <;> omega

lemma cross_sign {x y z w t M : ℕ} (ho : Odd M) (ht : Odd t) (ht3 : 3 ∣ t)
    (h3 : ¬3 ∣ M) (hx : 1 < x) (hz : 1 < z) (hxy : x*y=M) (hzw : z*w=M)
    (hne : G (t*y) x * G (t*w) z < 0) :
    (x < t*y ∧ t*w < z) ∨ (z < t*w ∧ t*y < x) := by
  have aux {a b : ℕ} (ha : 1 < a) (hab : a*b=M) :
      (a < t*b ∧ 0 < G (t*b) a) ∨ (t*b < a ∧ G (t*b) a < 0) := by
    obtain ⟨ha',hb'⟩ := Nat.odd_mul.mp (hab.symm ▸ ho)
    have h0 := Nat.le_mul_of_pos_right t hb'.pos
    have h1 := Nat.le_of_dvd ht.pos ht3
    rcases lt_trichotomy a (t*b) with h|h|h
    · exact Or.inl ⟨h,G_odd_pos (ht.mul hb') ha' ha h⟩
    · exact (h3 (dvd_trans (show 3 ∣ a by rw [h];exact dvd_mul_of_dvd_left ht3 _) ⟨b,hab.symm⟩)).elim
    · right
      rw [G_swap]
      exact ⟨h,neg_neg_of_pos (G_odd_pos ha' (ht.mul hb') (by omega) h)⟩
  rcases aux hx hxy with h|h <;> rcases aux hz hzw with h'|h'
  · exact (not_lt_of_ge (mul_pos h.2 h'.2).le hne).elim
  · exact Or.inl ⟨h.1,h'.1⟩
  · exact Or.inr ⟨h'.1,h.1⟩
  · exact (not_lt_of_ge (mul_pos_of_neg_of_neg h.2 h'.2).le hne).elim

lemma cross_intro {x y z w t M : ℕ} (hx : 1 < x) (hz : 1 < z)
    (hxy : x*y=M) (hzw : z*w=M) (h1 : x < t*y) (h2 : t*w < z)
    (h3 : z < 20*x) : crossing t M := by
  refine ⟨x,z,⟨y,hxy.symm⟩,⟨w,hzw.symm⟩,hx,?_,?_,h3⟩
  · rw [← hxy];nlinarith [Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < x)]
  · rw [← hzw];nlinarith [Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < z)]

theorem odd_crossing {k M : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) : closePair (3^(k+1)) M ∨ crossing (3^(k+1)) M := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hM3 : 3 ≤ M := by obtain ⟨v,hv⟩ := ho;omega
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  have h0 : (M,1) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,by omega⟩
  obtain ⟨⟨f,g⟩,hj,hm⟩ := M.divisorsAntidiagonal.exists_max_image Z ⟨_,h0⟩
  have hfg : f*g=M := (Nat.mem_divisorsAntidiagonal.mp hj).1
  have hg : 0 < g := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hj)
  let D := min (t*g) f
  let l := max (t*g) f
  have hD : 3 ≤ D := (show 3 ≤ Z (M,1) by simp [Z,ht,hM3]).trans (hm _ h0)
  have hf : 1 < f := by dsimp [D] at hD;omega
  have hP : t*M = D*l := by
    rw [← hfg]
    unfold D l
    rcases le_total (t*g) f with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  by_cases hl : 2*l < 3*D
  · left
    refine ⟨f,g,hf,hg,hfg,?_⟩
    change 2*f < 3*(t*g) ∧ 2*(t*g) < 3*f
    dsimp [D,l] at hl
    omega
  right
  obtain ⟨x,y,hx,hy,hxy,hn,hc⟩ := opposition h3 he hf hg hfg (rfl : min (t*g) f = D)
    hP hD (by omega)
  have hi : (x,y) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hxy,by omega⟩
  have hz : Z (x,y) < D := by
    apply lt_of_le_of_ne (hm _ hi)
    intro hx'
    have hh : (x,y)=(f,g) := min_inj (by omega) ht3 h3 hi hj hx'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    exact (not_lt_of_ge (mul_self_nonneg _)) hn
  have hu := max_opposite hz hc
  change max (t*g) f < 20*min (t*y) x at hu
  rcases cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx hf hxy hfg hn with h|h
  · exact cross_intro hx hf hxy hfg h.1 h.2 (by omega)
  · apply cross_intro hf hx hfg hxy h.1 h.2
    have hu' : t*g < 20*(t*y) := by omega
    have hle : g < 20*y := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp (by nlinarith)
    exact (Nat.mul_lt_mul_right hy).mp (by nlinarith [Nat.mul_lt_mul_of_pos_left hle (by omega : 0 < f)])


theorem large_odd_prime {k L q : ℕ} (hq : q.Prime) (ho : Odd (L*q))
    (h3 : ¬3 ∣ L*q) (hk : 1 ≤ k) (hu : 3*(3^(k+1)*L) ≤ 2*q) :
    a (3^k*(L*q)) ≠ 1 := by
  let t := 3^(k+1)
  have ht : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  change 3*(t*L) ≤ 2*q at hu
  have hL := (Nat.odd_mul.mp ho).1.pos
  have hd : 3 ≤ t*L := by nlinarith
  have hlt : t*L < q := by omega
  intro he
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he hq.one_lt hL (mul_comm _ _)
    (min_eq_left hlt.le) (by change t*(L*q)=t*L*q;ring) hd hu
  have h1 : x < t*y := by
    rcases cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx hq.one_lt hxy (mul_comm q L) hn with h|h
    · exact h.1
    · exact (not_lt_of_ge hlt.le h.1).elim
  have hqxy : q ∣ x*y := hxy.symm ▸ dvd_mul_left q L
  have h2 : x ≤ L := by
    rcases hq.dvd_or_dvd hqxy with hd|hd
    · have hqx := Nat.le_of_dvd (by omega : 0 < x) hd
      have hyL : y ≤ L := (Nat.mul_le_mul_left_iff hq.pos).mp
        ((Nat.mul_le_mul_right _ hqx).trans_eq (hxy.trans (mul_comm _ _)))
      have := Nat.mul_le_mul_left t hyL
      omega
    · have hqy := Nat.le_of_dvd hy hd
      exact (Nat.mul_le_mul_right_iff hq.pos).mp ((Nat.mul_le_mul_left _ hqy).trans_eq hxy)
  have h3' := hb.trans_le (min_le_right _ _)
  have h4 := cutoff_bound (l := q) hd
  have h5 := Nat.mul_le_mul_right L ht
  change cutoff (t*L) q < x at h3'
  omega

lemma two_prime_min {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p*q).minFac = p := by
  have h1 := Nat.minFac_le_of_dvd hp.one_lt (dvd_mul_right p q)
  have h2 := Nat.minFac_prime (show p*q ≠ 1 by have := hp.one_lt; nlinarith)
  rcases h2.dvd_or_dvd (Nat.minFac_dvd _) with hd|hd
  · exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left h2.ne_one
  · have hh := (hq.eq_one_or_self_of_dvd _ hd).resolve_left h2.ne_one
    omega

theorem semiprime_window {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp20 : 20 ≤ p) (hpq : p < q) (he : a (3^k*(p*q)) = 1) :
    1 ≤ k ∧ ((2*(p*q) < 3*3^(k+1) ∧ 3^(k+1) < p*q) ∨
      (2*3^(k+1)*p < 3*q ∧ 2*q < 3*(3^(k+1)*p))) := by
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega,pow_zero,one_mul] at he
    exact semiprime hp hq (by omega) (by omega) hpq he
  have hm := two_prime_min hp hq hpq
  have hd := (show 20 ≤ (p*q).minFac by omega)
  have h3 : ¬3 ∣ p*q := fun h =>
    (by have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h;omega)
  refine ⟨hk,?_⟩
  rcases rough_window (by nlinarith) h3 hd he with h|h
  · exact Or.inl h
  right
  rw [hm] at h
  constructor
  · exact (Nat.mul_lt_mul_left hp.pos).mp (by nlinarith)
  · exact lt_of_not_ge (fun hu => large_odd_prime hq (odd_of_large_minFac hd) h3 hk hu he)


def exactF (d e : ℕ) : ℤ := if d < e-1 then 0 else
  (-1)^(e-1)*(fastC d (e-1) : ℤ)

lemma exactF_eq (x y : ℕ) : exactF x y = F x y := by
  rw [F,choose_short,shortC,exactF]
  split <;> simp

def summand (n d : ℕ) : ℤ :=
  if n%d = 0 then exactF (3*(n/d)) d - exactF (n/d) (3*d) else 0

def coefficient (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => coefficient n i + summand n (i+1)

lemma coefficient_formula (n b : ℕ) :
    coefficient n b = ∑ d ∈ Icc 1 b, summand n d := by
  induction b with
  | zero => simp [coefficient]
  | succ b ih =>
    rw [coefficient,ih,sum_Icc_succ_top (by omega : 1 ≤ b+1)]

lemma summand_cut {n d b : ℕ} (hn : 0 < n) (h : 3*n ≤ b^2) (hb : b < d) : summand n d = 0 := by
  have h1 : 3*(n/d) < d-1 := by
    by_contra! hh
    have hd : b ≤ 3*(n/d) := by omega
    have h2 := Nat.mul_div_le n d
    have hb0 : 0 < b := by
      by_contra! h0
      rw [show b=0 by omega] at h;omega
    nlinarith [Nat.mul_le_mul_left d hd]
  have h2 : n/d < 3*d-1 := by omega
  unfold summand exactF
  simp [h1,h2]

theorem coefficient_eq {n b : ℕ} (hn : 0 < n) (h : 3*n ≤ b^2) : a n = coefficient n b := by
  rw [divisor_sum hn]
  unfold B
  rw [sum_sub_distrib,
    Nat.sum_divisorsAntidiagonal' (fun x y => F (3*x) y),
    Nat.sum_divisorsAntidiagonal (fun x y => F y (3*x)), ← sum_sub_distrib]
  have he : n.divisors = (Icc 1 (max n b)).filter (fun d => n%d=0) := by
    ext d
    rw [Nat.mem_divisors,mem_filter,mem_Icc,Nat.dvd_iff_mod_eq_zero]
    constructor
    · intro hh
      have hd := Nat.dvd_of_mod_eq_zero hh.1
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn,(Nat.le_of_dvd hn hd).trans (le_max_left _ _)⟩,hh.1⟩
    · exact fun hh => ⟨hh.2,hn.ne'⟩
  rw [he,sum_filter,coefficient_formula]
  simp_rw [summand,exactF_eq]
  symm
  apply sum_subset (Icc_subset_Icc_right (le_max_right n b))
  intro d hd hd'
  have hh : b < d := by rw [mem_Icc] at hd hd';omega
  simpa only [summand,exactF_eq] using summand_cut hn h hh


def powerTest (n : ℕ) : ℕ → Bool
  | 0 => false
  | r+1 => n == 3^r || powerTest n r

def intervalTest (b start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => (coefficient (start+i) b != 1 || powerTest (start+i) 12) && intervalTest b start i

lemma powerTest_spec {n r : ℕ} (h : powerTest n r = true) : ∃ k : ℕ, n=3^k := by
  induction r with
  | zero => simp [powerTest] at h
  | succ r ih =>
    rw [powerTest,Bool.or_eq_true,beq_iff_eq] at h
    exact h.elim (fun he => ⟨r,he⟩) ih

lemma intervalTest_spec {b s len n : ℕ} (h : intervalTest b s len = true)
    (hs : s ≤ n) (hl : n < s+len) (hn : 0 < n) (hb : 3*n ≤ b^2) (he : a n=1) :
    ∃ k : ℕ, n=3^k := by
  rw [coefficient_eq hn hb] at he
  induction len with
  | zero => omega
  | succ i ih =>
    rw [intervalTest,Bool.and_eq_true] at h
    by_cases h1 : n=s+i
    · subst n
      apply powerTest_spec (r := 12)
      simpa only [he,bne_self_eq_false,Bool.false_or] using h.1
    · exact ih h.2 (by omega)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
lemma first_thousand : intervalTest 55 1 1000 = true := by decide +kernel

theorem checked_prefix {n : ℕ} (hn : 0 < n) (hu : n ≤ 1000) :
    a n=1 ↔ ∃ k : ℕ, n=3^k := by
  constructor
  · exact intervalTest_spec first_thousand hn (by omega) hn (by omega)
  · rintro ⟨k,rfl⟩
    exact power_three _


theorem mixed_later {p k L r b m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L)
    (ht : 3^(k+1)*L ≤ p^b) (hm : m+1 ≤ r+2) (hm' : 0 < m)
    (hn : ¬ (p:ℤ)^(m+1) ∣ interior p r (3^(k+1)) L) (i : ℕ) (hi : b+m ≤ r+2+i) :
    a (3^k*(L*p^(r+2*i+2))) ≠ 1 := by
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.symm
  have h3' : ¬3 ∣ L*p^(r+2*i+2) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have h1 := reduce_interior hp hc hL h3' ht (by omega : b+(m+i) ≤ r+2*i+2) (by omega)
  intro he
  rw [he,sub_self] at h1
  apply interior_persist hp (by positivity) L (by omega) hn i
  rw [show m+1+i=m+i+1 by omega]
  exact Int.modEq_zero_iff_dvd.mp h1.symm


lemma prime_anti {L : ℕ} (hp : L.Prime) (H : ℕ → ℕ → ℤ) :
    (∑ z ∈ L.divisorsAntidiagonal, H z.1 z.2) = H 1 L + H L 1 := by
  have h1 := hp.ne_one
  rw [Nat.sum_divisorsAntidiagonal H, hp.divisors]
  simp [h1.symm,Nat.div_self hp.pos]

lemma prime_interior {L : ℕ} (hp : L.Prime) (p r : ℕ) :
    interior p r 3 L = inner p r (3*L) 1 + inner p r 3 L := by
  rw [interior,prime_anti hp (fun f g => inner p r (3*g) f),mul_one]

lemma small_central {L : ℕ} (h : L=5 ∨ L=7) :
    central 3 L = if L=5 then -15 else -84 := by
  have hp : L.Prime := by rcases h with rfl|rfl <;> decide
  rw [central,prime_anti hp (fun f g => D (3*g) f - D f (3*g))]
  rcases h with rfl|rfl <;> decide

lemma seed_small {p L : ℕ} (hp : p.Prime) (hL : L=5 ∨ L=7) (hp5 : 5 ≤ p)
    (hne : p ≠ L) (hu : p ≤ 3*L) :
    ¬(p:ℤ)^3 ∣ interior p 1 3 L := by
  have hpL : L.Prime := by rcases hL with rfl|rfl <;> decide
  have hl : (L=5 ∧ (p=7 ∨ p=11 ∨ p=13)) ∨
      (L=7 ∧ (p=5 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19)) := by
    rcases hL with rfl|rfl <;> interval_cases p <;> first | omega | norm_num at hp
  rw [prime_interior hpL]
  rcases hl with ⟨rfl,(rfl|rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl|rfl)⟩ <;>
    simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel

lemma seeds_dyadic :
    (¬(2:ℤ)^2 ∣ interior 2 0 3 5) ∧ (¬(2:ℤ)^3 ∣ interior 2 1 3 5) ∧
    (¬(2:ℤ)^4 ∣ interior 2 2 3 7) ∧ (¬(2:ℤ)^9 ∣ interior 2 7 3 7) := by
  simp only [prime_interior (by decide : Nat.Prime 5),prime_interior (by decide : Nat.Prime 7),
    inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma dyadic_test :
    (∀ r : Fin 8, coefficient (5*2^r.val) 45 ≠ 1) ∧
    (∀ r : Fin 16, coefficient (7*2^r.val) 830 ≠ 1) := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
lemma prime_test : ∀ p : Fin 22, ∀ L : Fin 8, p.val.Prime →
    5 ≤ p.val → (L.val=5 ∨ L.val=7) →
    coefficient (L.val*p.val^2) 400 ≠ 1 ∧ coefficient (L.val*p.val^3) 400 ≠ 1 := by
  decide +kernel

lemma small_checks {p L : ℕ} (hp : p.Prime) (hL : L=5 ∨ L=7) (hp5 : 5 ≤ p)
    (hu : p ≤ 3*L) : a (L*p^2) ≠ 1 ∧ a (L*p^3) ≠ 1 := by
  have hp19 : p ≤ 19 := by
    by_contra! hn
    have hh : p=20 ∨ p=21 := by omega
    rcases hh with rfl|rfl <;> norm_num at hp
  have h1 := Nat.pow_le_pow_left (by omega : p ≤ 19) 3
  have h2 := Nat.pow_le_pow_left (by omega : p ≤ 19) 2
  have h3 : 3*(L*p^3) ≤ 400^2 := by nlinarith [Nat.mul_le_mul (by omega : L ≤ 7) h1]
  have h4 : 3*(L*p^2) ≤ 400^2 := by nlinarith [Nat.mul_le_mul (by omega : L ≤ 7) h2]
  have hL0 : 0 < L := by omega
  rw [coefficient_eq (by positivity) h4, coefficient_eq (by positivity) h3]
  exact prime_test ⟨p,by omega⟩ ⟨L,by omega⟩ hp hp5 hL

theorem five_dyadic (r : ℕ) : a (5*2^r) ≠ 1 := by
  by_cases h : r < 8
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 7)
    rw [coefficient_eq (by positivity) (by omega : 3*(5*2^r) ≤ 45^2)]
    exact dyadic_test.1 ⟨r,h⟩
  rcases Nat.even_or_odd r with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hh := mixed_later (k := 0) (L := 5) (r := 0) (b := 4) (m := 1)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.1 (i-1) (by omega)
    rw [pow_zero,one_mul,show 0+2*(i-1)+2=r by omega] at hh
    exact hh
  · have hh := mixed_later (k := 0) (L := 5) (r := 1) (b := 4) (m := 2)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.2.1 (i-1) (by omega)
    rw [pow_zero,one_mul,show 1+2*(i-1)+2=r by omega] at hh
    exact hh

theorem seven_dyadic (r : ℕ) : a (7*2^r) ≠ 1 := by
  by_cases h : r < 16
  · have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 15)
    rw [coefficient_eq (by positivity) (by omega : 3*(7*2^r) ≤ 830^2)]
    exact dyadic_test.2 ⟨r,h⟩
  rcases Nat.even_or_odd r with ⟨i,hi⟩ | ⟨i,hi⟩
  · have hh := mixed_later (k := 0) (L := 7) (r := 2) (b := 5) (m := 3)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.2.2.1 (i-2) (by omega)
    rw [pow_zero,one_mul,show 2+2*(i-2)+2=r by omega] at hh
    exact hh
  · have hh := mixed_later (k := 0) (L := 7) (r := 7) (b := 5) (m := 8)
      Nat.prime_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) seeds_dyadic.2.2.2 (i-4) (by omega)
    rw [pow_zero,one_mul,show 7+2*(i-4)+2=r by omega] at hh
    exact hh

lemma small_coprime {p L : ℕ} (hp : p.Prime) (hL : L=5 ∨ L=7)
    (hp5 : 5 ≤ p) (hne : p ≠ L) : L.Coprime p ∧ ¬(p:ℤ) ∣ central 3 L := by
  have hpl : L.Prime := by rcases hL with rfl|rfl <;> decide
  have hn : ¬p ∣ L := fun hd => hne ((hpl.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  refine ⟨(hp.coprime_iff_not_dvd.mpr hn).symm,?_⟩
  rw [small_central hL]
  rcases hL with rfl|rfl
  · rw [if_pos rfl,dvd_neg]
    have h : ¬p ∣ 15 := by
      rw [show 15=3*5 by decide,hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),hn⟩
    exact_mod_cast h
  · rw [if_neg (by decide),dvd_neg]
    have h : ¬p ∣ 84 := by
      rw [show 84=4*3*7 by decide,hp.dvd_mul,hp.dvd_mul]
      exact not_or.mpr ⟨not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩,hn⟩
    exact_mod_cast h

theorem small_cofactor_power {p L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hL : L=5 ∨ L=7) (r : ℕ) : a (L*p^r) ≠ 1 := by
  have hpl : L.Prime := by rcases hL with rfl|rfl <;> decide
  have hL3 : ¬3 ∣ L := by omega
  by_cases hp2 : p=2
  · subst p
    rcases hL with rfl|rfl
    · exact five_dyadic _
    · exact seven_dyadic _
  by_cases he : p=L
  · rw [← he,← pow_succ']
    exact prime_power hp hp3 (by omega)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨x,hx⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨hc,hn⟩ := small_coprime hp hL hp5 he
  by_cases hr : r < 2
  · interval_cases r
    · simpa using prime_cofactor hpl (by omega) 0
    · rw [pow_one]
      rcases lt_or_gt_of_ne he with h|h
      · rw [mul_comm];exact semiprime hp hpl hp3 (by omega) h
      · exact semiprime hpl hp (by omega) hp3 h
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · by_cases hu : 3*L < p^s
    · rw [hs,← two_mul]
      intro hh
      apply hn
      apply even_obstruction (k := 0) hp hp3 (by omega : 0 < s) hpl.pos hL3 hc hu
      simpa using hh
    · have hs' : s=1 := by
        by_contra h
        have hh : 5^2 ≤ p^s := by gcongr <;> omega
        omega
      rw [hs,hs']
      rw [hs',pow_one] at hu
      exact (small_checks hp hL hp5 (by omega)).1
  · rw [hs]
    by_cases hu : 3*L < p
    · simpa using odd_large_prime (k := 0) hp (by omega : 0 < s) hpl.pos hL3 hu
    by_cases hs' : s=1
    · rw [hs'];exact (small_checks hp hL hp5 (by omega)).2
    have hl : 3^(0+1)*L ≤ p^2 := by
      have hp25 : 25 ≤ p^2 := by nlinarith
      omega
    have hh := mixed_later (k := 0) (r := 1) (m := 2) hp hp3 hc hpl.pos hL3 hl
      (by decide) (by decide) (seed_small hp hL hp5 he (by omega)) (s-1) (by omega)
    rw [pow_zero,one_mul,show 1+2*(s-1)+2=2*s+1 by omega] at hh
    exact hh


def inverseRepr (p d : ℕ) : ℤ := (↑((d : ZMod p)⁻¹).val : ℤ)

lemma F_mul_upper {d e : ℕ} (he : 0 < e) :
    F d e * (↑(d+1) : ℤ) = -(↑e * F (d+1) (e+1)) := by
  have hh := congrArg (fun z : ℕ => (z:ℤ)) (Nat.add_one_mul_choose_eq d (e-1))
  rw [Nat.sub_add_cancel he] at hh
  simp only [Nat.cast_mul] at hh
  have hs : (-1:ℤ)^e = -(-1:ℤ)^(e-1) := by rw [← mul_neg_one ((-1:ℤ)^(e-1)),← pow_succ,Nat.sub_add_cancel he]
  rw [F,F,Nat.add_sub_cancel,hs]
  nth_rw 1 [mul_assoc,mul_comm (↑(d.choose (e-1)) : ℤ),hh]
  ring

def J (p u v : ℕ) : ℤ :=
  if v=1 then 0 else
  ↑u * (F ((v+1)/p) (u+1)*inverseRepr p (v+1) -
    F (u-1) ((v-2)/p+1)*inverseRepr p (v-1))

lemma weighted_pair {N K M J x l u d W : ℕ} (hx : d ≤ x) (hd : 0 < d)
    (hk : 0 < K) (hn : K < N) (hj : 0 < J) (hm : 2*J ≤ M) (hl : 0 < l)
    (h1 : M^M ≤ u*(J^J*(M-J)^(M-J))) (h2 : l*(K^K*(N-K)^(N-K)) ≤ N^N)
    (h3 : (W*N*(N-K))*(N*d+1)*u^d < l^d) (h4 : (d+1)*u ≤ d*l) :
    W*(M*x).choose (J*x-1) < (N*x).choose (K*x-1) := by
  have hx0 : 0 < x := by omega
  have hu := weight_upper (n:=M*x) (k:=J*x) (a:=J) (b:=M-J) (p:=x) (d:=1) (c:=u)
    (by decide) hj (by omega) (by ring) (by nlinarith)
    (by rw [Nat.add_sub_of_le (by omega : J ≤ M),mul_one]) (by rwa [Nat.add_sub_of_le (by omega : J ≤ M),pow_one])
  have hJ := choose_prev_upper (k:=J*x) (n:=M*x) (c:=1) (by positivity) (by nlinarith)
    (by rw [one_mul];have := Nat.mul_le_mul_right x hm;rw [mul_assoc] at this;omega)
  rw [one_mul] at hJ
  have hL := weight_lower (n:=N*x) (k:=K*x) (a:=K) (b:=N-K) (p:=x) (d:=1) (c:=l)
    (by decide) hk (by omega) (by ring) (by nlinarith)
    (by rw [Nat.add_sub_of_le hn.le,mul_one]) (by rw [Nat.add_sub_of_le hn.le,mul_one];omega)
    (by rw [← Nat.sub_mul];nlinarith) (by rw [← Nat.sub_mul];nlinarith)
    (by rwa [Nat.add_sub_of_le hn.le,pow_one])
  have hK := choose_prev_lower (k:=K*x) (n:=N*x) (c:=N) (by positivity) (by nlinarith)
    (by have := Nat.mul_le_mul_left N (Nat.le_mul_of_pos_left x hk);have hx1 := Nat.le_mul_of_pos_left x hk;have hx2 := Nat.mul_le_mul_right x hn.le;omega)
  have hE := exp_poly hd hl hx h3 h4
  have hN : 0 < N := by omega
  have hD : 0 < N-K := by omega
  apply (Nat.mul_lt_mul_left (by positivity : 0 < N*(N-K)*(N*x+1))).mp
  calc
    _ ≤ N*(N-K)*(N*x+1)*(W*u^x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hJ.trans hu))
    _ = W*N*(N-K)*(N*x+1)*u^x := by ring
    _ < l^x := hE
    _ ≤ (N*x+1)*(N*x).choose (K*x)*(N-K) := hL
    _ ≤ (N*x+1)*(N*(N*x).choose (K*x-1))*(N-K) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
    _ = _ := by ring

lemma before_general {p L x r s : ℕ} (hp : p.Prime) (hL : 1 < L) (hl : L < p)
    (hd : x ∣ L*p^r) (hx : x < L*p^s) :
    x ≤ (L/L.minFac)*p^s := by
  have hp0 := hp.pos
  have hL0 : 0 < L := by omega
  have hq : 1 ≤ L/L.minFac := Nat.div_pos (Nat.minFac_le hL0) (Nat.minFac_pos L)
  obtain ⟨d,z,hd',hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hz
  have hd0 := Nat.pos_of_dvd_of_pos hd' hL0
  have hdl := Nat.le_of_dvd hL0 hd'
  rcases lt_trichotomy i s with h|h|h
  · calc
      d*p^i ≤ p*p^i := Nat.mul_le_mul_right _ (by omega)
      _ ≤ p^s := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 h
      _ ≤ _ := Nat.le_mul_of_pos_left _ hq
  · subst i
    obtain ⟨u,hu⟩ := hd'
    have hu1 : 1 < u := by
      by_contra! hn
      interval_cases u <;> simp_all
    exact Nat.mul_le_mul_right _ (proper_divisor hu.symm hu1).1
  have hh : L*p^s ≤ p^i := (Nat.mul_le_mul_right _ hl.le).trans
    (by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 h)
  exact (hx.not_ge (hh.trans (Nat.le_mul_of_pos_left _ hd0))).elim

lemma exp_four_three : Real.exp (4/3) ≤ 4 := by
  by_contra! h
  have h1 := pow_lt_pow_left₀ h (by norm_num) (by decide : (3:ℕ) ≠ 0)
  have h2 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : (4:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul,show (↑(3:ℕ) : ℝ)*(4/3)=↑(4:ℕ)*1 by norm_num, Real.exp_nat_mul] at h1
  linarith

lemma exp_ratio8 {x y k : ℕ} (hx : 0 < x) (h : 3*k*y ≤ 4*x) :
    (x+y)^k ≤ 4*x^k := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy : (3:ℝ)*k*y ≤ 4*x := by exact_mod_cast h
  have hh : (k:ℝ)*((y:ℝ)/x) ≤ 4/3 := by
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
      exact mul_le_mul_of_nonneg_right ((Real.exp_monotone hh).trans exp_four_three) (by positivity)

lemma binom_compare8 {m n k : ℕ} (hkn : k < n) (hn : n ≤ m)
    (h : 3*k*(m-n) ≤ 4*(n-k)) :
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
  have ha := exp_ratio8 (by omega : 0 < n-k) h
  rw [show n-k+(m-n)=m-k by omega] at ha
  have hkn0 : 0 < n-k := by omega
  apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (n-k)^k)).mp
  exact hh.trans ((Nat.mul_le_mul_right (n.choose k) ha).trans_eq (by ac_rfl))

lemma mag_step8 {P j : ℕ} (hj : 0 < j) (h : 8*(j+1)^2 ≤ P) :
    3*mag P j ≤ 2*mag P (j+1) := by
  let n := P/(j+1)
  let m := P/j
  have hn : 8*(j+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr (by nlinarith)
  have hm : n ≤ m := Nat.div_le_div_left (by omega) hj
  have ha : j*m ≤ P := Nat.mul_div_le _ _
  have hb : P < (j+1)*(n+1) := Nat.lt_mul_div_succ P (by omega)
  have hd : j*(m-n) ≤ n+j := by
    rw [Nat.mul_sub,Nat.sub_le_iff_le_add]
    nlinarith
  have hx := binom_compare8 (m := m) (n := n) (k := j-1) (by omega) hm (by
    rw [mul_assoc]
    have hh := Nat.mul_le_mul_right (m-n) (show j-1 ≤ j by omega)
    omega)
  have he : n.choose j * j = n.choose (j-1)*(n-(j-1)) := by
    simpa only [Nat.sub_add_cancel hj] using Nat.choose_succ_right_eq n (j-1)
  rw [mag,mag,Nat.add_sub_cancel]
  change 3*m.choose (j-1) ≤ 2*n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [mul_assoc 2,he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 7*j ≤ n-(j-1))]

lemma mag_total8 {P d : ℕ} (hd : 0 < d) (h : 8*d^2 ≤ P) :
    ∑ i ∈ Ico 1 d, mag P i < 2*mag P d := by
  induction d, hd using Nat.le_induction with
  | base => simp [mag]
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := mag_step8 hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    omega



set_option maxRecDepth 4000 in
lemma three_five_base {d : ℕ} (hd : 0 < d) :
    3*(25*d).choose (3*d-1) < (15*d).choose (5*d-1) := by
  by_cases h : 40 ≤ d
  · exact weighted_pair (l:=14012) (u:=9635) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have hh : ∀ z : Fin 40, 0 < z.val →
      3*shortC (25*z.val) (3*z.val-1) < shortC (15*z.val) (5*z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact hh ⟨d,by omega⟩ hd

lemma ratio_persist {A B C D x y z : ℕ} (hx : 0 < x) (_hz : 0 < z)
    (hy : 0 < y) (h1 : y^5*C ≤ x^5*A) (h2 : x^3*B ≤ z^3*D)
    (h3 : z*x ≤ y^2) (h4 : y ≤ x) (h : 3*A < B) : 3*C < D := by
  have h5 : x^2*z^3 ≤ y^5 := by
    apply (Nat.mul_le_mul_left_iff hx).mp
    calc
      _ = (z*x)^3 := by ring
      _ ≤ (y^2)^3 := Nat.pow_le_pow_left h3 _
      _ = y*y^5 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h4
  apply (Nat.mul_lt_mul_left (by positivity : 0 < y^5)).mp
  apply (Nat.mul_lt_mul_left (by positivity : 0 < x^3)).mp
  calc
    _ = x^3*(3*(y^5*C)) := by ring
    _ ≤ x^3*(3*(x^5*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = x^5*(x^3*(3*A)) := by ring
    _ < x^5*(x^3*B) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h (by positivity)) (by positivity)
    _ ≤ x^5*(z^3*D) := Nat.mul_le_mul_left _ h2
    _ = x^3*(x^2*z^3*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)

lemma three_five_ratio {d R : ℕ} (hd : 0 < d) (hR : 5*d ≤ R) :
    3*(5*R).choose (3*d-1) < (3*R).choose (5*d-1) := by
  induction R,hR using Nat.le_induction with
  | base =>
    rw [← mul_assoc,← mul_assoc 3 5 d]
    exact three_five_base hd
  | succ R hR ih =>
    rw [Nat.mul_succ 5 R,Nat.mul_succ 3 R]
    let x := 5*R
    let y := x-(3*d-1)
    let z := x-2*(3*d-1)
    have he : y+(3*d-1)=5*R := by dsimp [y,x];omega
    have he' : z+2*(3*d-1)=5*R := by dsimp [z,x];omega
    refine ratio_persist (x:=5*R) (y:=y) (z:=z) (by omega) (by omega) (by omega)
      (binom_iter_hi (by omega) 5 ?_) (binom_iter_lo (by omega) 3 ?_) ?_ (by omega) ih
    · intro i hi
      have h1 : 5*R+i+1-(3*d-1)=y+(i+1) := by omega
      rw [h1];nlinarith
    · intro i hi
      have h1 : 3*R+i+1-(5*d-1)+(5*d-1) = 3*R+i+1 := by omega
      have h2 : 2*(3*d-1)*(3*R+i+1) ≤ 5*R*(5*d-1) := by
        have h3 : 3*d-1+1=3*d := by omega
        have h4 : 5*d-1+1=5*d := by omega
        nlinarith [Nat.mul_le_mul_left (2*(3*d-1)) (by omega : 3*R+i+1 ≤ 3*R+3),
          congrArg (fun z => z*(3*R+3)) h3,congrArg (fun z => z*R) h4]
      nlinarith [congrArg (fun z => z*(5*R)) h1,congrArg (fun z => z*(3*R+i+1)) he']
    · nlinarith


lemma three_five_total {R d : ℕ} (hd : 0 < d) (hR : 5*d ≤ R) :
    8*(3*d)^2 ≤ 5*d*(3*R) ∧
    ∑ i ∈ Ico 1 (3*d+1),mag (5*d*(3*R)) i < mag (5*d*(3*R)) (5*d) := by
  have hh : 8*(3*d)^2 ≤ 5*d*(3*R) := by nlinarith
  refine ⟨hh,?_⟩
  have h1 := mag_total8 (by omega) hh
  rw [sum_Ico_succ_top (by omega : 1 ≤ 3*d)]
  apply lt_trans (Nat.add_lt_add_right h1 _)
  rw [mag_prod (by omega : 0 < 3*d) (show 5*d*(3*R)=3*d*(5*R) by ring),
    mag_prod (by omega : 0 < 5*d) rfl]
  have := three_five_ratio hd hR
  omega

theorem odd_divisor_gap {M D R : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (heq : D*R=M)
    (hd : 3 ≤ D) (hr : D ≤ R) (hr' : R < 3*D)
    (hgap : (∀ y : ℕ, y ∣ M → y < D → 6*y ≤ D) ∨
      (5 ∣ D ∧ ∀ y : ℕ, y ∣ M → y < D → 5*y ≤ D)) :
    a M ≠ 1 := by
  intro he
  have he' : a (3^0*M)=1 := by simpa using he
  have hw {b : ℕ} (hs : 8*b^2 ≤ D*(3*R))
      (hc : ∑ i ∈ Ico 1 (b+1),mag (D*(3*R)) i < mag (D*(3*R)) D) :
      ∃ y : ℕ, y ∣ M ∧ y < D ∧ b < 3*y := by
    obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists8 h3 he' (by omega : 1 < D)
      (by omega : 0 < R) heq (min_eq_right (by norm_num;omega))
      (show 3^(0+1)*M=D*(3*R) by rw [← heq];ring) hd (by omega) hs hc
    have hx' : 3*y < x := by
      have h := cross_sign ho (by decide : Odd 3) (dvd_refl _) h3 hx (by omega : 1 < D) hxy heq hn
      omega
    have hy' : y < D := by
      by_contra! hh
      have h1 : R < x := by omega
      exact (Nat.mul_lt_mul_of_lt_of_le h1 hh hy).ne ((mul_comm R D).trans (heq.trans hxy.symm))
    exact ⟨y,⟨x,(mul_comm y x).trans hxy |>.symm⟩,hy',hb.trans_le (min_le_left _ _)⟩
  rcases hgap with h|⟨h5,h⟩
  · have hh := cutoff_estimate hd (by omega : 3*D ≤ 2*(3*R))
    obtain ⟨y,hy,hy',hb⟩ := hw (by have := hh.1;omega) hh.2
    have := h y hy hy'
    unfold cutoff at hb
    split_ifs at hb <;> omega
  obtain ⟨d,rfl⟩ := h5
  have hh := three_five_total (by omega : 0 < d) hr
  obtain ⟨y,hy,hy',hb⟩ := hw hh.1 hh.2
  have := h y hy hy'
  omega

theorem odd_factor_close {p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (hu : p < 3*L) (s : ℕ) :
    a (L*p^(2*s+1)) ≠ 1 := by
  have hp0 := hp.pos
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  have hc : ¬3 ∣ L*p^(2*s+1) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hd : 3 ≤ L*p^s := le_trans (by omega : 3 ≤ L) (Nat.le_mul_of_pos_right _ (by positivity))
  refine odd_divisor_gap (ho.mul (hp.odd_of_ne_two (by omega)).pow) hc
    (show L*p^s*p^(s+1)=L*p^(2*s+1) by rw [mul_assoc,← pow_add,show s+(s+1)=2*s+1 by omega])
    hd (by rw [pow_succ'];exact Nat.mul_le_mul_right _ hl.le)
    (by rw [pow_succ',← mul_assoc];exact Nat.mul_lt_mul_of_pos_right hu (by positivity)) ?_
  have hmf := Nat.minFac_prime hL.ne'
  have hmf5 : 5 ≤ L.minFac := by
    have hh := hmf.two_le
    have hn2 : L.minFac ≠ 2 := fun h =>
      Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (h ▸ Nat.minFac_dvd L))
    have hn3 : L.minFac ≠ 3 := fun h => h3 (h ▸ Nat.minFac_dvd L)
    obtain ⟨v,hv⟩ := hmf.odd_of_ne_two hn2
    omega
  have main (y : ℕ) (hy : y ∣ L*p^(2*s+1)) (hyl : y < L*p^s) :
      L.minFac*y ≤ L*p^s := by
    have hh := before_general hp hL hl hy hyl
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd L)]
  by_cases h : L.minFac=5
  · right
    exact ⟨dvd_mul_of_dvd_left (by rw [← h];exact Nat.minFac_dvd L) _,
      fun y hy hyl => by simpa only [h] using main y hy hyl⟩
  exact Or.inl (fun y hy hyl => (Nat.mul_le_mul_right y (by omega : 6 ≤ L.minFac)).trans
    (main y hy hyl))

theorem odd_factor_all {p L s : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (hs : 0 < s) :
    a (L*p^(2*s+1)) ≠ 1 := by
  rcases lt_trichotomy p (3*L) with h|h|h
  · exact odd_factor_close hp hL ho h3 hl h _
  · have hh := hp.eq_one_or_self_of_dvd L (show L ∣ p by rw [h];exact dvd_mul_left _ _)
    omega
  simpa using odd_large_prime (k:=0) hp hs (by omega : 0 < L) h3 h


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

lemma bin_monotone_half {n a b : ℕ} (ha : a ≤ b) (hb : 2*b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b,ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma large_odd_coprime {p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (r : ℕ) :
    Odd (L*p^r) ∧ ¬3 ∣ L*p^r := by
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  exact ⟨ho.mul (hp.odd_of_ne_two (by omega)).pow,
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))⟩

lemma prime_cofactor_pair {p x y L : ℕ} (hp : p.Prime) (hxy : x*y=L*p) :
    (p ∣ x ∧ y ∣ L) ∨ (p ∣ y ∧ x ∣ L) := by
  rcases hp.dvd_or_dvd (show p ∣ x*y by rw [hxy];exact dvd_mul_left _ _) with hx|hy
  · refine Or.inl ⟨hx,?_⟩
    obtain ⟨v,hv⟩ := hx
    exact ⟨v,Nat.mul_right_cancel hp.pos (by rw [← hxy,hv];ring)⟩
  refine Or.inr ⟨hy,?_⟩
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,Nat.mul_right_cancel hp.pos (by rw [← hxy,hv];ring)⟩

theorem larger_minFac {p L k : ℕ} (hp : p.Prime) (hL : 1 < L) (ho : Odd L)
    (h3 : ¬3 ∣ L) (hu : 3^(k+1)*L < p) (he : a (3^k*(L*p))=1) :
    3^(k+1) < L.minFac := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  change t*L < p at hu
  have hL0 : 0 < L := by omega
  have hl : L < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < t)) hu
  have h := large_odd_coprime hp hL ho h3 hl 1
  rw [pow_one] at h
  let q := L.minFac
  let g := L/q
  have hq : 3 ≤ q := by
    have hq2 : 2 ≤ q := (Nat.minFac_prime hL.ne').two_le
    by_contra! hn
    have hd : q ∣ L := Nat.minFac_dvd L
    rw [show q=2 by omega] at hd
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
  have hg : 0 < g := Nat.div_pos (Nat.minFac_le hL0) (Nat.minFac_pos L)
  have hlq : q*g=L := Nat.mul_div_cancel' (Nat.minFac_dvd L)
  have h9 : 9*(t*g) ≤ p*q := by
    calc
      _ ≤ q^2*(t*g) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = t*L*q := by rw [← hlq];ring
      _ ≤ p*q := Nat.mul_le_mul_right _ hu.le
  have hd : 3 ≤ t*g := ht.trans (Nat.le_mul_of_pos_right _ hg)
  have heq : p*q*g=L*p := by rw [mul_assoc,hlq,mul_comm]
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition (D:=t*g) h.2 he (by omega : 1 < p*q) hg heq
    (min_eq_left (by omega : t*g ≤ p*q)) (show t*(L*p)=t*g*(p*q) by rw [← heq];ring) hd (by omega)
  have h1 := cross_sign h.1 ((show Odd 3 by decide).pow) ht3 h.2 hx (by omega : 1 < p*q) hxy heq hn
  change (x < t*y ∧ t*g < p*q) ∨ (p*q < t*g ∧ t*y < x) at h1
  have hx' : x < t*y := by omega
  have hxl : x ≤ L := by
    rcases prime_cofactor_pair hp hxy with ⟨hp',hy'⟩|⟨_,hx'⟩
    · have := Nat.mul_le_mul_left t (Nat.le_of_dvd hL0 hy')
      have := Nat.le_of_dvd (by omega : 0 < x) hp'
      omega
    exact Nat.le_of_dvd hL0 hx'
  change cutoff (t*g) (p*q) < min (t*y) x at hb
  rw [cutoff,if_pos h9] at hb
  have htq : t ≤ q := (Nat.mul_le_mul_right_iff hg).mp (by rw [hlq];omega)
  change t < q
  exact lt_of_le_of_ne htq fun hh => h3 ((hh ▸ ht3 : 3 ∣ q).trans (Nat.minFac_dvd L))


set_option maxRecDepth 4000 in
lemma two_three_base {d : ℕ} (hd : 2 ≤ d) :
    4*(18*d).choose (2*d-1) < (12*d).choose (3*d-1) := by
  by_cases h : 40 ≤ d
  · exact weighted_pair (l:=852) (u:=534) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have hh : ∀ z : Fin 40, 2 ≤ z.val →
      4*shortC (18*z.val) (2*z.val-1) < shortC (12*z.val) (3*z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact hh ⟨d,by omega⟩ hd

lemma two_three_persist {A B C D x y z : ℕ} (hx : 0 < x)
    (hy : 0 < y) (h1 : y^3*C ≤ x^3*A) (h2 : x^2*B ≤ z^2*D)
    (h3 : z*x ≤ y^2) (h4 : y ≤ x) (h : 4*A < B) : 4*C < D := by
  have h5 : x*z^2 ≤ y^3 := by
    apply (Nat.mul_le_mul_left_iff hx).mp
    calc
      _ = (z*x)^2 := by ring
      _ ≤ (y^2)^2 := Nat.pow_le_pow_left h3 _
      _ = y*y^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h4
  apply (Nat.mul_lt_mul_left (by positivity : 0 < y^3)).mp
  apply (Nat.mul_lt_mul_left (by positivity : 0 < x^2)).mp
  calc
    _ = x^2*(4*(y^3*C)) := by ring
    _ ≤ x^2*(4*(x^3*A)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
    _ = x^3*(x^2*(4*A)) := by ring
    _ < x^3*(x^2*B) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h (by positivity)) (by positivity)
    _ ≤ x^3*(z^2*D) := Nat.mul_le_mul_left _ h2
    _ = x^2*(x*z^2*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h5)

lemma two_three_ratio {d R : ℕ} (hd : 2 ≤ d) (hR : 6*d ≤ R) :
    4*(3*R).choose (2*d-1) < (2*R).choose (3*d-1) := by
  induction R,hR using Nat.le_induction with
  | base =>
    rw [← mul_assoc,← mul_assoc 2 6 d]
    exact two_three_base hd
  | succ R hR ih =>
    rw [Nat.mul_succ 3 R,Nat.mul_succ 2 R]
    let x := 3*R
    let y := x-(2*d-1)
    let z := x-2*(2*d-1)
    have he : y+(2*d-1)=3*R := by dsimp [y,x];omega
    have he' : z+2*(2*d-1)=3*R := by dsimp [z,x];omega
    refine two_three_persist (x:=3*R) (y:=y) (z:=z) (by omega) (by omega)
      (binom_iter_hi (by omega) 3 ?_) (binom_iter_lo (by omega) 2 ?_) ?_ (by omega) ih
    · intro i hi
      have h1 : 3*R+i+1-(2*d-1)=y+(i+1) := by omega
      rw [h1];nlinarith
    · intro i hi
      have h1 : 2*R+i+1-(3*d-1)+(3*d-1) = 2*R+i+1 := by omega
      have h2 : 2*(2*d-1)*(2*R+i+1) ≤ 3*R*(3*d-1) := by
        have h3 : 2*d-1+1=2*d := by omega
        have h4 : 3*d-1+1=3*d := by omega
        nlinarith [Nat.mul_le_mul_left (2*(2*d-1)) (by omega : 2*R+i+1 ≤ 2*R+2),
          congrArg (fun z => z*(2*R+2)) h3,congrArg (fun z => z*R) h4]
      nlinarith [congrArg (fun z => z*(3*R)) h1,congrArg (fun z => z*(2*R+i+1)) he']
    · nlinarith


lemma even_opposing {p d k : ℕ} (hd : 2 ≤ d) (hu : 3^(k+1)*(2*d) < p)
    (h3 : ¬3 ∣ 2*d*p) (he : a (3^k*(2*d*p))=1) :
    ∃ x y : ℕ, x*y=2*d*p ∧ 2*d<x ∧ d<2*y ∧
      G (3^(k+1)*y) x * G (3^(k+1)*d) (2*p) < 0 := by
  let t := 3^(k+1)
  change t*(2*d)<p at hu
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht' : 3 ≤ t*d := ht.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < d))
  have h2 : 2*(t*d) < p := by nlinarith
  have h1 : 2*p*d=2*d*p := by ring
  have hP : t*(2*d*p)=t*d*(2*p) := by ring
  by_cases hk : k=0
  · have ht3 : t=3 := by unfold t;rw [hk];rfl
    rw [ht3] at hu
    have hh : 9*(2*d)^2 ≤ t*d*(2*p) := by rw [ht3];nlinarith [Nat.mul_le_mul_left d hu]
    have hc : ∑ i ∈ Ico 1 (2*d+1), mag (t*d*(2*p)) i < mag (t*d*(2*p)) (t*d) := by
      have h := mag_total (by omega) hh
      rw [sum_Ico_succ_top (by omega : 1 ≤ 2*d)]
      apply lt_trans (Nat.add_lt_add_right h _)
      rw [ht3,mag_prod (by omega : 0 < 2*d) (show 3*d*(2*p)=2*d*(3*p) by ring),
        mag_prod (by omega : 0 < 3*d) rfl]
      have := two_three_ratio hd (by omega : 6*d ≤ p)
      omega
    obtain ⟨x,y,_,_,hxy,hn,hb⟩ := opposing_exists8 (D:=t*d) h3 he (by omega) (by omega : 0 < d) h1
      (min_eq_left (by omega : t*d ≤ 2*p)) hP ht' (by omega) (by omega) hc
    change 2*d < min (t*y) x at hb
    rw [ht3] at hb
    exact ⟨x,y,hxy,by omega,by omega,hn⟩
  have ht9 : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  obtain ⟨x,y,_,_,hxy,hn,hb⟩ := opposition (D:=t*d) h3 he (by omega) (by omega : 0 < d) h1
    (min_eq_left (by omega : t*d ≤ 2*p)) hP ht' (by omega)
  change cutoff (t*d) (2*p) < min (t*y) x at hb
  have hs : t*d < 2*min (t*y) x := by unfold cutoff at hb; split_ifs at hb <;> omega
  refine ⟨x,y,hxy,by nlinarith [Nat.mul_le_mul_right d ht9,min_le_right (t*y) x],?_,hn⟩
  apply (Nat.mul_lt_mul_left (by omega : 0 < t)).mp
  rw [mul_left_comm];omega

lemma even_only_opponent {p d x y : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h3 : ¬3 ∣ 2*d*p) (hxy : x*y=2*d*p) (hx : 2*d<x) (hy : d<2*y) :
    (x=p ∧ y=2*d) ∨ (x=2*p ∧ y=d) := by
  obtain ⟨hpx,hyl⟩ := (prime_cofactor_pair hp hxy).resolve_right
    (fun h => hx.not_ge (Nat.le_of_dvd (by omega) h.2))
  obtain ⟨v,rfl⟩ := hpx
  have hv : y*v=2*d := by apply Nat.mul_right_cancel hp.pos;rw [← hxy];ring
  have hv4 : v < 4 := by
    by_contra! hh
    have := Nat.mul_le_mul_left y hh
    omega
  have hv3 : v ≠ 3 := by
    intro h
    apply h3
    rw [← hv,h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  interval_cases v
  · rw [mul_zero] at hv;omega
  · left;rw [mul_one] at hv ⊢;exact ⟨rfl,hv⟩
  · right;rw [mul_comm p];rw [Nat.mul_two] at hv;exact ⟨rfl,by omega⟩
  exact (hv3 rfl).elim

theorem even_four_general {p L k : ℕ} (hp : Odd p) (hL : 0 < L) (h4 : 4 ∣ L)
    (h3 : ¬3 ∣ L*p) (hu : 3^(k+1)*L < p)
    (hadj : ∀ x y : ℕ, x*y=L*p → L<x → L<4*y →
      (x=p ∧ y=L) ∨ (x=2*p ∧ 2*y=L)) :
    a (3^k*(L*p)) ≠ 1 := by
  intro he
  obtain ⟨a,rfl⟩ := h4
  rw [show 4*a=2*(2*a) by ring] at hu h3 he hadj
  have ht : 0 < 3^(k+1) := by positivity
  have h2 := Nat.le_mul_of_pos_left (2*(2*a)) ht
  obtain ⟨x,y,hxy,hx,hy,hn⟩ := even_opposing (by omega) hu h3 he
  have ha : 0 < a := by omega
  rcases hadj x y hxy hx (by omega) with ⟨hxx,hyy⟩|⟨hxx,hyy⟩
  · subst x y
    rw [G_swap (3^(k+1)*(2*(2*a))) _, G_swap (3^(k+1)*(2*a)) _,
      mul_left_comm (3^(k+1)) 2 (2*a),mul_left_comm (3^(k+1)) 2 a] at hn
    have hh := even_neg (by omega : 1 < p) (by positivity : 0 < 2*(3^(k+1)*a))
      (Or.inl hp)
    have hh' := even_neg (by omega : 1 < 2*p) (by positivity : 0 < 3^(k+1)*a)
      (Or.inr (by rw [mul_left_comm (3^(k+1)) 2 (2*a),mul_left_comm (3^(k+1)) 2 a] at hu;omega))
    exact (mul_nonneg (neg_nonneg.mpr hh) (neg_nonneg.mpr hh')).not_gt hn
  have hy' : y=2*a := by omega
  subst x y
  exact (mul_self_nonneg _).not_gt hn

theorem large_even_four {p L k : ℕ} (hp : p.Prime) (hL : 0 < L) (h4 : 4 ∣ L)
    (h3 : ¬3 ∣ L*p) (hu : 3^(k+1)*L < p) :
    a (3^k*(L*p)) ≠ 1 := by
  have ht : 0 < 3^(k+1) := by positivity
  have hv := Nat.le_mul_of_pos_left L ht
  obtain ⟨d,rfl⟩ := h4
  rw [show 4*d=2*(2*d) by ring] at hu h3 hv ⊢
  apply even_four_general (hp.odd_of_ne_two (by omega)) (by omega) (by omega) h3 hu
  intro x y hxy hx hy
  rcases even_only_opponent hp (by omega) h3 hxy hx (by omega) with h|⟨h1,h2⟩
  · exact Or.inl h
  exact Or.inr ⟨h1,by omega⟩


set_option maxRecDepth 4000 in
lemma twice_range_base {d : ℕ} (hd : 15 ≤ d) :
    4*(4*d).choose (2*d-1) < (8*d).choose (d-1) := by
  by_cases h : 80 ≤ d
  · simpa only [one_mul] using weighted_pair (N:=8) (K:=1) (M:=4) (J:=2) (W:=4) (l:=20)
      (u:=16) h (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have hh : ∀ z : Fin 80, 15 ≤ z.val →
      4*shortC (4*z.val) (2*z.val-1) < shortC (8*z.val) (z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact hh ⟨d,by omega⟩ hd

lemma twice_range_step {d p : ℕ} (hd : 15 ≤ d) (hp : 2*d ≤ p)
    (h : 4*(p+1).choose (2*d-1) < (2*(p+1)).choose (d-1)) :
    4*p.choose (2*d-1) < (2*p).choose (d-1) := by
  let x := p+1
  let y := x-(2*d-1)
  let z := x-(d-1)
  have hy : y+(2*d-1)=p+1 := by dsimp [y,x];omega
  have hz : z+(d-1)=p+1 := by dsimp [z,x];omega
  have h1 : x*y ≤ z^2 := by unfold x;nlinarith [Nat.mul_le_mul_left (p+1) (show y+(p+1) ≤ 2*z by omega)]
  have h2 := binom_iter_hi (n:=2*p) (k:=d-1) (x:=z) (y:=x) (by omega) 2 (by
    intro i hi
    have h3 : 2*p+i+1-(d-1)+(d-1)=2*p+i+1 := by omega
    unfold x
    nlinarith [congrArg (fun a => (p+1)*a) h3,congrArg (fun a => (2*p+i+1)*a) hz])
  have h3 := Nat.choose_mul_succ_eq p (2*d-1)
  change p.choose (2*d-1)*x=(p+1).choose (2*d-1)*y at h3
  rw [Nat.mul_succ] at h
  have hz0 : 0 < z := by omega
  apply (Nat.mul_lt_mul_left (by dsimp [x];positivity : 0 < x^2)).mp
  calc
    _ = x*y*(4*(p+1).choose (2*d-1)) := by linear_combination (norm:=ring) (4*x)*h3
    _ ≤ z^2*(4*(p+1).choose (2*d-1)) := Nat.mul_le_mul_right _ h1
    _ < _ := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (by positivity)) h2

lemma twice_range {d p : ℕ} (hd : 15 ≤ d) (hp : 2*d ≤ p) (hu : p ≤ 4*d) :
    4*p.choose (2*d-1) < (2*p).choose (d-1) := by
  induction hu using Nat.decreasingInduction with
  | self =>
    rw [← mul_assoc 2 4 d]
    exact twice_range_base hd
  | of_succ p _ ih => exact twice_range_step hd hp (ih (by omega))


lemma twice_peak {p D : ℕ} (hd : 15 ≤ D) (hp : 2*D < p) (hu : p ≤ 4*D) :
    2*|G (2*D) p| ≤ (↑((2*p).choose (D-1)):ℤ) := by
  have h := twice_range hd hp.le hu
  have h1 : (2*D).choose (p-1) ≤ 1 := by
    rcases eq_or_ne (2*D) (p-1) with h|h
    · rw [← h,Nat.choose_self]
    rw [Nat.choose_eq_zero_of_lt (by omega : 2*D < p-1)];omega
  have h2 := Nat.choose_pos (by omega : 2*D-1 ≤ p)
  rw [G,if_neg (by omega : p ≠ 1),if_neg (by omega : 2*D ≠ 1),sub_zero,add_zero,B]
  have hh := abs_sub (F (2*D) p) (F p (2*D))
  simp only [F,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast] at hh ⊢
  omega

def lucasC (l : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, n, i => shortC n i
  | fuel+1, n, i => shortC (n%l) (i%l) * lucasC l fuel (n/l) (i/l)

lemma lucasC_mod {l : ℕ} (hl : l.Prime) (fuel n i : ℕ) :
    (↑(n.choose i) : ℤ) ≡ ↑(lucasC l fuel n i) [ZMOD (l:ℤ)] := by
  have : Fact l.Prime := ⟨hl⟩
  induction fuel generalizing n i with
  | zero => rw [lucasC,← choose_short]
  | succ f ih =>
    apply (Choose.choose_modEq_choose_mod_mul_choose_div (n:=n) (k:=i) (p:=l)).trans
    rw [lucasC,← choose_short,Nat.cast_mul]
    exact (ih _ _).mul_left _

def lucasF (l d e : ℕ) : ℤ :=
  (-1:ℤ)^((e-1)%2) * ↑(lucasC l 15 d (e-1))

lemma lucasF_mod {l : ℕ} (hl : l.Prime) (d e : ℕ) :
    F d e ≡ lucasF l d e [ZMOD (l:ℤ)] := by
  have h : (-1:ℤ)^(e-1) = (-1:ℤ)^((e-1)%2) := by
    rcases Nat.even_or_odd (e-1) with he|he
    · rw [he.neg_one_pow,Nat.even_iff.mp he,pow_zero]
    rw [he.neg_one_pow,Nat.odd_iff.mp he,pow_one]
  rw [F,lucasF,h]
  exact (lucasC_mod hl _ _ _).mul_left _

def lucasG (l d e : ℕ) : ℤ :=
  lucasF l d e - lucasF l e d - (if e=1 then 1 else 0) + (if d=1 then 1 else 0)

lemma lucasG_mod {l : ℕ} (hl : l.Prime) (d e : ℕ) :
    G d e ≡ lucasG l d e [ZMOD (l:ℤ)] :=
  (((lucasF_mod hl d e).sub (lucasF_mod hl e d)).sub (Int.ModEq.refl _)).add (Int.ModEq.refl _)

lemma list_product_bounds {A B : ℕ} (l : List ℕ) (h : ∀ x ∈ l, A ≤ x ∧ x ≤ B) :
    A^l.length ≤ l.prod ∧ l.prod ≤ B^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := h a (List.mem_cons_self)
    obtain ⟨hu,hv⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.prod_cons,pow_succ',pow_succ' B]
    exact ⟨Nat.mul_le_mul ha hu,Nat.mul_le_mul hb hv⟩

lemma odd_step {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a < b) : a+1 < b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma nine_near_small {m l D : ℕ} (hm : 1 ≤ m) (hm' : m < 8) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (hD : m < D) (hD' : D ≤ 3*m) :
    2*(l*D/m).choose (m-1) ≤ l.choose (D-1) := by
  have h : ∀ i : Fin 8, ∀ j : Fin 9, ∀ k : Fin 22, let x:=i.val; let y:=9*x+j.val
      x < k.val → k.val ≤ 3*x →
        2*shortC (y*k.val/x) (x-1) ≤ shortC y (k.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  have hh := h ⟨m,hm'⟩ ⟨l-9*m,by omega⟩ ⟨D,by omega⟩ hD hD'
  dsimp only at hh
  rwa [Nat.add_sub_of_le hl] at hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma nine_far_bin {m : ℕ} (hm : 0 < m) :
    2*(54*m+139).choose (m-1) ≤ (9*m).choose (3*m-1) := by
  by_cases h : m < 20
  · have hh : ∀ i : Fin 20, 0 < i.val → 2*shortC (54*i.val+139) (i.val-1) ≤
        shortC (9*i.val) (3*i.val-1) := by decide +kernel
    rw [choose_short,choose_short]
    exact hh ⟨m,h⟩ hm
  have hh := weighted_pair (N:=9) (K:=3) (M:=61) (J:=1) (x:=m) (l:=307) (u:=165)
    (d:=20) (W:=2) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [one_mul] at hh
  exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))).trans hh.le



lemma nine_far {m D l : ℕ} (hm : 0 < m) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (hd : 3*m ≤ D) (hd' : 3*D ≤ 2*l) :
    2*(l*D/m).choose (m-1) ≤ l.choose (D-1) := by
  have h : l*D/m ≤ 54*m+139 := by
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    have hh := Nat.mul_le_mul_left l hd'
    nlinarith [Nat.pow_le_pow_left (by omega : l ≤ 9*m+8) 2]
  apply (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h)).trans
  apply (nine_far_bin hm).trans
  apply (Nat.choose_le_choose _ hl).trans
  by_cases hh : 2*(D-1) ≤ l
  · exact bin_monotone_half (by omega) hh
  rw [← Nat.choose_symm (by omega : D-1 ≤ l)]
  exact bin_monotone_half (by omega) (by omega)

lemma nine_increment {m l D : ℕ} (hm : 8 ≤ m) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (_hd : m ≤ D) :
    (l*(D+1)/m).choose (m-1) ≤ (l*D/m+10).choose (m-1) ∧ 9*D ≤ l*D/m := by
  have hm0 : 0 < m := by omega
  constructor
  · apply Nat.choose_le_choose
    rw [Nat.div_le_iff_le_mul_add_pred hm0,mul_add,mul_one,mul_add]
    have := Nat.mod_add_div (l*D) m
    have := Nat.mod_lt (l*D) hm0
    omega
  rw [Nat.le_div_iff_mul_le hm0]
  nlinarith [Nat.mul_le_mul_right D hl]

lemma nine_step_ratio {m n : ℕ} (hm : 0 < m) (hn : 9*m ≤ n) :
    2*(n+10).choose (m-1) ≤ 7*n.choose (m-1) := by
  have h := binom_iter_hi (n:=n) (k:=m-1) (x:=8) (y:=9) (by omega) 10
    (by intro i hi;omega)
  norm_num at h
  omega

lemma eighteen_step_ratio {m n : ℕ} (hm : 0 < m) (hn : 18*m ≤ n) :
    (n+10).choose (m-1) ≤ 2*n.choose (m-1) := by
  have h := binom_iter_hi (n:=n) (k:=m-1) (x:=17) (y:=18) (by omega) 10
    (by intro i hi;omega)
  norm_num at h
  omega


lemma nine_increase {l D x y : ℕ} (hd : 0 < D) (h : x*D ≤ y*(l-(D-1))) :
    x*l.choose (D-1) ≤ y*l.choose D := by
  have he := Nat.choose_succ_right_eq l (D-1)
  rw [Nat.sub_add_cancel hd] at he
  apply (Nat.mul_le_mul_right_iff hd).mp
  rw [mul_assoc y,he]
  nlinarith [Nat.mul_le_mul_left (l.choose (D-1)) h]

lemma nine_near {m D l : ℕ} (hm : 0 < m) (hl : 9*m ≤ l) (hl' : l < 9*m+9)
    (hd : m < D) (hd' : D ≤ 3*m) :
    2*(l*D/m).choose (m-1) ≤ l.choose (D-1) := by
  by_cases h : m < 8
  · exact nine_near_small hm h hl hl' hd hd'
  have hh (d : ℕ) (h1 : m ≤ d) (h2 : d ≤ 2*m) :
      2*(l*(d+1)/m).choose (m-1) ≤ 7*(l*d/m).choose (m-1) := by
    obtain ⟨hu,hv⟩ := nine_increment (by omega) hl hl' h1
    exact (Nat.mul_le_mul_left 2 hu).trans (nine_step_ratio hm (by omega))
  induction D,hd using Nat.le_induction with
  | base =>
    have h0 := hh _ le_rfl (by omega)
    rw [Nat.mul_div_cancel _ hm] at h0
    rw [Nat.succ_sub_one]
    exact h0.trans (by simpa using nine_increase (l:=l) (x:=7) (y:=1) hm (by omega))
  | succ d hd ih =>
    have ih' := ih (by omega)
    rw [Nat.add_sub_cancel]
    rcases le_or_gt d (2*m) with h|h
    · have hg := hh d (by omega) h
      have ht := nine_increase (l:=l) (x:=7) (y:=2) (by omega : 0 < d) (by omega)
      omega
    obtain ⟨hu,hv⟩ := nine_increment (by omega) hl hl' (by omega : m ≤ d)
    have hg := eighteen_step_ratio hm (by omega : 18*m ≤ l*d/m)
    have ht := nine_increase (l:=l) (x:=2) (y:=1) (by omega : 0 < d) (by omega)
    omega

lemma nine_cut {D l : ℕ} (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hu : l < 9*D) :
    9*(l/9)^2 ≤ D*l ∧
    ∑ i ∈ Ico 1 (l/9+1), mag (D*l) i < mag (D*l) D := by
  let m := l/9
  have h1 : 9*m ≤ l := by unfold m;omega
  have h2 : l < 9*m+9 := by unfold m;omega
  have hm : m < D := by omega
  have hb : 9*m^2 ≤ D*l := by nlinarith [Nat.mul_le_mul h1 hm.le]
  refine ⟨hb,?_⟩
  rw [mag_prod (by omega : 0 < D) rfl]
  by_cases hm0 : m=0
  · rw [show l/9=0 from hm0];simp;exact Nat.choose_pos (by omega)
  have ht := mag_total (Nat.pos_of_ne_zero hm0) hb
  rw [sum_Ico_succ_top (by omega : 1 ≤ m)]
  have he : 2*mag (D*l) m ≤ l.choose (D-1) := by
    rw [mag,mul_comm D l]
    rcases le_total D (3*m) with h|h
    · exact nine_near (by omega) h1 h2 hm h
    exact nine_far (by omega) h1 h2 h hl
  omega


theorem narrow_opposition {M k f g D l : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l) (hu : l<9*D) :
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧
      G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧ l < 9*min (3^(k+1)*y) x := by
  obtain ⟨x,y,hx,hy,hxy,hs,hz⟩ :=
    opposing_exists h3 he hf hg hfg hD hp hd hl (nine_cut hd hl hu).1 (nine_cut hd hl hu).2
  exact ⟨x,y,hx,hy,hxy,hs,by omega⟩

def densePair (t M : ℕ) : Prop :=
  ∃ f g x y : ℕ, 1 < f ∧ 0 < g ∧ f*g=M ∧ 1 < x ∧ 0 < y ∧ x*y=M ∧
    G (t*y) x * G (t*g) f < 0 ∧ min (t*y) x < min (t*g) f ∧ max (t*g) f < 9*min (t*y) x



theorem any_dense {k M : ℕ} (hM : 3 ≤ M) (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) : closePair (3^(k+1)) M ∨ densePair (3^(k+1)) M := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hM3 := hM
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  have h0 : (M,1) ∈ M.divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,by omega⟩
  obtain ⟨⟨f,g⟩,hj,hm⟩ := M.divisorsAntidiagonal.exists_max_image Z ⟨_,h0⟩
  have hfg : f*g=M := (Nat.mem_divisorsAntidiagonal.mp hj).1
  have hg : 0 < g := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hj)
  let D := min (t*g) f
  let l := max (t*g) f
  have hD : 3 ≤ D := (show 3 ≤ Z (M,1) by simp [Z,ht,hM3]).trans (hm _ h0)
  have hf : 1 < f := by dsimp [D] at hD;omega
  have hP : t*M = D*l := by
    rw [← hfg]
    unfold D l
    rcases le_total (t*g) f with h|h
    · rw [min_eq_left h,max_eq_right h];ring
    · rw [min_eq_right h,max_eq_left h];ring
  by_cases hl : 2*l < 3*D
  · left
    refine ⟨f,g,hf,hg,hfg,?_⟩
    change 2*f < 3*(t*g) ∧ 2*(t*g) < 3*f
    dsimp [D,l] at hl
    omega
  right
  have hu : l < 9*D := by
    by_contra! h
    refine sparse (by omega) h3 ?_ he
    intro a b hab _
    have hb := hm (a,b) (Nat.mem_divisorsAntidiagonal.mpr ⟨hab,by omega⟩)
    change min (t*b) a ≤ D at hb
    rw [hP]
    change 9*min (t*b) a ^ 2 ≤ D*l
    nlinarith [Nat.pow_le_pow_left hb 2,Nat.mul_le_mul_left D h]
  obtain ⟨x,y,hx,hy,hxy,hn,hc⟩ := narrow_opposition h3 he hf hg hfg (rfl : min (t*g) f = D)
    hP hD (by omega) hu
  have hi : (x,y) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hxy,by omega⟩
  have hz : Z (x,y) < D := by
    apply lt_of_le_of_ne (hm _ hi)
    intro hx'
    have hh : (x,y)=(f,g) := min_inj (by omega) ht3 h3 hi hj hx'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    exact (not_lt_of_ge (mul_self_nonneg _)) hn
  exact ⟨f,g,x,y,hf,hg,hfg,hx,hy,hxy,hn,hz,hc⟩

def crossNine (t M : ℕ) : Prop :=
  ∃ x y : ℕ, x ∣ M ∧ y ∣ M ∧ 1 < x ∧ x^2 < t*M ∧ t*M < y^2 ∧ y < 9*x

lemma cross_nine_intro {x y z w t M : ℕ} (hx : 1 < x) (hz : 1 < z)
    (hxy : x*y=M) (hzw : z*w=M) (h1 : x < t*y) (h2 : t*w < z)
    (h3 : z < 9*x) : crossNine t M := by
  refine ⟨x,z,⟨y,hxy.symm⟩,⟨w,hzw.symm⟩,hx,?_,?_,h3⟩
  · rw [← hxy];nlinarith [Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < x)]
  · rw [← hzw];nlinarith [Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < z)]

theorem odd_nine {k M : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) : closePair (3^(k+1)) M ∨ crossNine (3^(k+1)) M := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hM3 : 3 ≤ M := by obtain ⟨v,hv⟩ := ho;omega
  rcases any_dense hM3 h3 he with h|⟨f,g,x,y,hf,hg,hfg,hx,hy,hxy,hn,_,hu⟩
  · exact .inl h
  right
  change max (t*g) f < 9*min (t*y) x at hu
  rcases cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx hf hxy hfg hn with h|h
  · exact cross_nine_intro hx hf hxy hfg h.1 h.2 (by omega)
  · apply cross_nine_intro hf hx hfg hxy h.1 h.2
    have hu' : t*g < 9*(t*y) := by omega
    have hle : g < 9*y := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp (by nlinarith)
    exact (Nat.mul_lt_mul_right hy).mp (by nlinarith [Nat.mul_lt_mul_of_pos_left hle (by omega : 0 < f)])


lemma factor_lengths {M A B x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x*y=M)
    (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B) :
    x.primeFactorsList.length+y.primeFactorsList.length=M.primeFactorsList.length ∧
    A^x.primeFactorsList.length ≤ x ∧ x ≤ B^x.primeFactorsList.length ∧
    A^y.primeFactorsList.length ≤ y ∧ y ≤ B^y.primeFactorsList.length := by
  have hv {z : ℕ} (hz : 0 < z) (hd : z ∣ M) :
      A^z.primeFactorsList.length ≤ z ∧ z ≤ B^z.primeFactorsList.length := by
    have hh := list_product_bounds z.primeFactorsList (fun q hq =>
      h q (Nat.prime_of_mem_primeFactorsList hq) ((Nat.dvd_of_mem_primeFactorsList hq).trans hd))
    rwa [Nat.prod_primeFactorsList hz.ne'] at hh
  have hu := (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').length_eq
  rw [hxy,List.length_append] at hu
  exact ⟨hu.symm,(hv hx ⟨y,hxy.symm⟩).1,(hv hx ⟨y,hxy.symm⟩).2,
    hv hy ⟨x,hxy.symm.trans (mul_comm _ _)⟩⟩

def tailMass (P b : ℕ) : ℤ := ↑(∑ i ∈ Ico 1 (b+1), mag P i : ℕ)

lemma mass_lt {P b d : ℕ} (h : 9*d^2 ≤ P) (hb : b < d) :
    tailMass P b < mag P d := by
  unfold tailMass
  apply Nat.cast_lt.mpr
  exact lt_of_le_of_lt (sum_le_sum_of_subset (Ico_subset_Ico_right (by omega : b+1 ≤ d)))
    (mag_total (by omega) h)

lemma tailBound {M t b : ℕ} (h3 : ¬3 ∣ M) (ht : 2 < t) (ht3 : 3 ∣ t)
    (hb : 9*b^2 ≤ t*M) :
    |∑ z ∈ M.divisorsAntidiagonal, if min (t*z.2) z.1 ≤ b then G (t*z.2) z.1 else 0| ≤
      tailMass (t*M) b := by
  let S := M.divisorsAntidiagonal.filter fun z => min (t*z.2) z.1 ≤ b
  let Z := fun z : ℕ × ℕ => min (t*z.2) z.1
  have hs : S.image Z ⊆ Ico 1 (b+1) := by
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal h)
    have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h)
    exact mem_Ico.mpr ⟨lt_min (by positivity) h1,Nat.lt_succ_of_le h'⟩
  have h0 := sum_le_sum_of_subset (f:=mag (t*M)) hs
  rw [sum_image ((min_inj (by omega : 0 < t) ht3 h3).mono
    (show (S:Set (ℕ × ℕ)) ⊆ ↑M.divisorsAntidiagonal from filter_subset _ _))] at h0
  rw [← sum_filter]
  apply (abs_sum_le_sum_abs _ S).trans
  apply le_trans _ (Nat.cast_le.mpr h0 : (↑(∑ x ∈ S,mag (t*M) (Z x) : ℕ):ℤ) ≤ tailMass _ _)
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  have h1 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal h)
  have h2 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal h)
  exact abs_G_small ht h1 h2 (by rw [← (Nat.mem_divisorsAntidiagonal.mp h).1];ring)
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' 2)).trans hb)


def above (t b f g : ℕ) : ℤ := if min (t*g) f ≤ b then 0 else G (t*g) f

def chain (r u v : ℕ) : ℤ :=
  ∑ j ∈ range (r+1), G (v*2^(r-j)) (u*2^j)

lemma above_bound {k M b : ℕ} (h3 : ¬3 ∣ M) (hb : 9*b^2 ≤ 3^(k+1)*M)
    (he : a (3^k*M)=1) :
    |∑ z ∈ M.divisorsAntidiagonal, above (3^(k+1)) b z.1 z.2| ≤ tailMass (3^(k+1)*M) b := by
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hM : 0 < M := by omega
  have hs := residual (k:=k) hM h3
  have hh := tailBound h3 ht (dvd_pow_self 3 (by omega : k+1 ≠ 0)) hb
  have h : (∑ z ∈ M.divisorsAntidiagonal, above (3^(k+1)) b z.1 z.2) +
      (∑ z ∈ M.divisorsAntidiagonal, if min (3^(k+1)*z.2) z.1 ≤ b then
        G (3^(k+1)*z.2) z.1 else 0) = a (3^k*M)-1 := by
    rw [hs,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [above]
    split <;> ring
  rw [he,sub_self] at h
  rw [eq_neg_of_add_eq_zero_left h,abs_neg]
  exact hh

lemma split_product {x y L R : ℕ} (hx : 0 < x) (he : x*y=L*R) :
    ∃ f g u v : ℕ, f*g=L ∧ u*v=R ∧ x=f*u ∧ y=g*v := by
  obtain ⟨f,u,⟨g,hg⟩,⟨v,hv⟩,h⟩ := exists_dvd_and_dvd_of_dvd_mul (show x ∣ L*R from ⟨y,he.symm⟩)
  refine ⟨f,g,u,v,hg.symm,hv.symm,h,Nat.mul_left_cancel hx ?_⟩
  rw [he,hg,hv,h];ring

theorem any_length_window {k M L R A B : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hm : L*R=M) (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (he : a (3^k*M)=1) :
    ∃ i j : ℕ, i+j=L.primeFactorsList.length ∧ A^i < 9*3^(k+1)*R*B^j ∧
      3^(k+1)*A^j < 9*R*B^i := by
  let t := 3^(k+1)
  have ht : 0 < t := by unfold t;positivity
  by_contra hh
  refine sparse hM h3 ?_ he
  intro x y hxy hx
  have hx0 : 0 < x := by omega
  have hy := Nat.pos_of_mul_pos_left (by omega : 0 < x*y)
  have hr := Nat.pos_of_mul_pos_left (by omega : 0 < L*R)
  obtain ⟨f,g,u,v,hfg,huv,hf,hg⟩ := split_product hx0 (hxy.trans hm.symm)
  have hf' := Nat.pos_of_mul_pos_right (by omega : 0 < f*u)
  have hg' := Nat.pos_of_mul_pos_right (by omega : 0 < g*v)
  have hu := Nat.pos_of_mul_pos_left (by omega : 0 < f*u)
  have hv := Nat.pos_of_mul_pos_left (by omega : 0 < g*v)
  obtain ⟨h0,h1,h2,h3,h4⟩ := factor_lengths hf' hg' hfg h
  have hxu : x ≤ B^f.primeFactorsList.length*R := hf.trans_le
    (Nat.mul_le_mul h2 ((Nat.le_mul_of_pos_right u hv).trans_eq huv))
  have hyv : y ≤ B^g.primeFactorsList.length*R := hg.trans_le
    (Nat.mul_le_mul h4 ((Nat.le_mul_of_pos_left v hu).trans_eq huv))
  have hx' := h1.trans ((Nat.le_mul_of_pos_right f hu).trans_eq hf.symm)
  have hy' := h3.trans ((Nat.le_mul_of_pos_right g hv).trans_eq hg.symm)
  change 9*min (t*y) x ^2 ≤ t*M
  rw [← hxy,show t*(x*y)=x*(t*y) by ring]
  by_contra! hn
  have hx9 : x<9*(t*y) := by
    by_contra! h'
    exact hn.not_ge (by nlinarith [Nat.mul_le_mul_right (t*y) h',
      Nat.pow_le_pow_left (min_le_left (t*y) x) 2])
  have hy9 : t*y<9*x := by
    by_contra! h'
    exact hn.not_ge (by nlinarith [Nat.mul_le_mul_right x h',
      Nat.pow_le_pow_left (min_le_right (t*y) x) 2])
  apply hh
  refine ⟨_,_,h0,?_,?_⟩
  · change _ < 9*t*R*_
    nlinarith only [hx',hx9,Nat.mul_le_mul_left t hyv]
  change t*_ < _
  nlinarith only [hy9,hxu,Nat.mul_le_mul_left t hy']


theorem odd_any_length {k M L R A B s : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hm : L*R=M) (hA : 0 < A) (hB : 0 < B)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*s+1) (he : a (3^k*M)=1) :
    A^(s+1) < 9*3^(k+1)*R*B^s := by
  obtain ⟨i,j,hij,hi,hj⟩ := any_length_window hM h3 hm h he
  have ht : 0 < 3^(k+1) := by positivity
  rcases le_or_gt i s with h|h
  · have h0 := Nat.pow_le_pow_right hA (by omega : s+1 ≤ j)
    have h1 := Nat.pow_le_pow_right hB h
    exact (h0.trans (Nat.le_mul_of_pos_left _ ht)).trans_lt (hj.trans_le
      (Nat.mul_le_mul (Nat.mul_le_mul_right R (Nat.le_mul_of_pos_right _ ht)) h1))
  exact (Nat.pow_le_pow_right hA h).trans_lt (hi.trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by omega))))


def chainPart (P w r : ℕ) : ℤ :=
  (subtotal P w r : ℤ) - 2 * mag P w + if w = 1 then 1 else 0

def adjusted (P w : ℕ) : ℤ := signedMag P w - if w = 1 then 1 else 0

lemma adjusted_sum {w P r : ℕ} (hw : Odd w) (hr : 0 < r) :
    ∑ j ∈ range (r+1), adjusted P (w*2^j) = -chainPart P w r := by
  cases r with
  | zero => omega
  | succ r =>
    have h : ∀ i : ℕ, w*2^i = 1 ↔ i = 0 ∧ w = 1 := by
      intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [pow_succ,← mul_assoc]
        simp
    simp only [adjusted,sum_sub_distrib,h]
    rw [signed_total hw,chainPart,subtotal_tail]
    simp only [ite_and, sum_ite_eq', mem_range, Nat.succ_pos, if_true, Nat.cast_add]
    ring

lemma chain_value {u v r P : ℕ} (hu : Odd u) (hv : Odd v) (hr : 0 < r)
    (he : P = u*v*2^r) : chain r u v = chainPart P v r - chainPart P u r := by
  have hu0 := hu.pos
  have hv0 := hv.pos
  rw [← neg_sub_neg,← adjusted_sum hu hr,← adjusted_sum hv hr,
    ← sum_range_reflect (fun j => adjusted P (v*2^j)),← sum_sub_distrib,chain]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h : P = u*2^j*(v*2^(r-j)) := by
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hj',he]
  rw [Nat.add_sub_cancel,adjusted,adjusted,signedMag,signedMag,h,
    Nat.mul_div_cancel_left _ (by positivity),Nat.mul_div_cancel _ (by positivity),G,B]
  ring

lemma chainPart_bounds (P w r : ℕ) :
    -(subtotal P w r : ℤ) ≤ chainPart P w r ∧ chainPart P w r ≤ subtotal P w r := by
  have h := subtotal_base (P:=P) (v:=w) (r:=r)
  unfold chainPart
  split
  · subst w
    have hh : mag P 1 = 1 := by simp [mag]
    omega
  omega

lemma strong_grow {P s : ℕ} (hs : 41 ≤ s) (hd : 2*s ∣ P) (hl : 4*(2*s)^2 ≤ P) :
    400*mag P s ≤ mag P (2*s) := by
  obtain ⟨l,he⟩ := hd
  rw [mag_prod (by omega : 0 < 2*s) he,mag_prod (by omega : 0 < s)
    (show P = s*(2*l) by rw [he];ring)]
  apply grow (by omega)
  · apply (Nat.mul_le_mul_left_iff (by omega : 0 < 2*s)).mp
    rw [← he]
    convert hl using 1
    ring
  rw [← Nat.add_sub_of_le (show 40 ≤ s-1 by omega),pow_add,pow_add,← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)

lemma chainPart_lower {P v a b i r : ℕ} (hv : 0 < v) (hi : i+1 ≤ r)
    (he : v*2^(i+1) = a) (ha : 256 ≤ a) (hab : a < b) (hP : P = 4*a*b) :
    199*(mag P a : ℤ) ≤ 200*chainPart P v r := by
  have hs : mag P a ≤ subtotal P v r := he ▸ subtotal_ge (P := P) (v := v) hi
  rw [show v*2^(i+1)=2*(v*2^i) by ring] at he
  have hd : 2*(v*2^i) ∣ P := ⟨4*b, by rw [he,hP];ring⟩
  have hl : 4*(2*(v*2^i))^2 ≤ P := by rw [he,hP];nlinarith
  have h1 := strong_grow (by omega) hd hl
  have h2 := mag_base_le hv (dvd_trans (dvd_mul_left _ 2) hd) (by nlinarith)
  rw [he] at h1
  unfold chainPart
  split <;> omega

lemma mag_twice_bound {P a b : ℕ} (ha : 256 ≤ a) (hab : a < b) (hb : b < 2*a)
    (hP : P = 4*a*b) : 2*mag P (2*a) ≤ mag P a := by
  have h := twice_peak (D:=a) (p:=2*b) (by omega) (by omega) (by omega)
  rw [G_swap, G_F (by omega) (by omega), F_two _ (by omega),neg_neg,
    abs_of_nonneg (by positivity)] at h
  rw [mag_prod (by omega : 0 < 2*a) (show P = 2*a*(2*b) by rw [hP];ring),
    mag_prod (by omega : 0 < a) (show P = a*(2*(2*b)) by rw [hP];ring)]
  exact_mod_cast h

lemma chainPart_upper {P v a b i r : ℕ} (hv : 0 < v) (hi : i+1 ≤ r)
    (he : v*2^i = a) (ha : 256 ≤ a) (hab : a < b) (hb : b < 2*a)
    (hP : P = 4*a*b) : chainPart P v r ≤ 3*(mag P a : ℤ) := by
  apply (chainPart_bounds P v r).2.trans
  have h1 : v*2^(i+1)=2*a := by rw [← he];ring
  have hx : P < (2*(v*2^(i+1)))*(2*(v*2^(i+1))-1) := by
    rw [h1,hP,show 2*(2*a)=4*a by ring]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hh := subtotal_le (P:=P) (r:=i) hv
    (by rw [he,hP];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    (by rw [he,hP];nlinarith)
  rw [he] at hh
  rw [subtotal_cut hi hx,subtotal,sum_range_succ,h1]
  have h2 := mag_twice_bound ha hab hb hP
  unfold subtotal at hh
  omega

lemma chainPart_gap {P u v a b i j r : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hi : i+1+1 ≤ r) (hj : j+1 ≤ r) (he : u*2^(i+1)=a) (hf : v*2^(j+1)=b)
    (ha : 256 ≤ a) (hab : a < b) (hb : b < 2*a) (hP : P = 4*a*b) :
    (mag P a : ℤ) < 200*(chainPart P u r - chainPart P v r) ∧
    chainPart P u r - chainPart P v r ≤ 4*mag P a := by
  have h1 := chainPart_lower hu (by omega : i+1 ≤ r) he ha hab hP
  have h2 := chainPart_upper hu hi he ha hab hb hP
  rw [show v*2^(j+1) = 2*(v*2^j) by ring] at hf
  have h3 := opposite hv hj (show v*2^(j+1) = 2*(v*2^j) by ring)
    ha (by omega) (by omega) (show P=4*a*(2*(v*2^j)) by rwa [hf])
  have h4 := chainPart_bounds P v r
  omega


lemma not_three_pow2 {u : ℕ} (hu : ¬3 ∣ u) (i : ℕ) : ¬3 ∣ u*2^i := by
  intro hd
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
    ((Nat.prime_three.dvd_mul.mp hd).resolve_left hu))

lemma split_pair {u v s : ℕ} (hu : ¬3 ∣ u) (hv : 3 ∣ v)
    (hl : u ≤ 2*(v*2^s)) (hh : v ≤ 2*(u*2^s)) :
    ∃ i j : ℕ, i+j=s ∧ u*2^i < 2*(v*2^j) ∧ v*2^j < 2*(u*2^i) ∧ u*2^i ≠ v*2^j := by
  have hh' : v*2^(s-s) < 2*(u*2^s) := by
    rw [Nat.sub_self,pow_zero,mul_one]
    apply lt_of_le_of_ne hh
    intro he
    exact not_three_pow2 hu (s+1) (by rw [show u*2^(s+1)=2*(u*2^s) by ring,← he];exact hv)
  have ex : ∃ i, v*2^(s-i) < 2*(u*2^i) := ⟨s,hh'⟩
  let i := Nat.find ex
  have hi : i ≤ s := Nat.find_min' ex hh'
  have hd (j : ℕ) : 3 ∣ v*2^j := dvd_mul_of_dvd_left hv _
  refine ⟨i,s-i,Nat.add_sub_of_le hi,?_,Nat.find_spec ex,fun he =>
    not_three_pow2 hu i (he.symm ▸ hd (s-i))⟩
  apply lt_of_le_of_ne
  · by_cases h0 : i = 0
    · simpa [h0] using hl
    have hh' : ¬v*2^(s-(i-1)) < 2*(u*2^(i-1)) := Nat.find_min ex (show i-1 < i by omega)
    rw [show s-(i-1)=s-i+1 by omega, show v*2^(s-i+1)=2*(v*2^(s-i)) by ring,
      show 2*(u*2^(i-1))=u*2^i by
        rw [← mul_assoc,mul_comm 2 u,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i)]] at hh'
    exact le_of_not_gt hh'
  intro he
  exact not_three_pow2 hu i (by rw [he];exact dvd_mul_of_dvd_right (hd _) _)

lemma split_shift {u v r d : ℕ} (hu : ¬3 ∣ u) (hv : 3 ∣ v)
    (hl : 2^(2*d+1)*u ≤ v*2^r) (hh : 2^(2*d+1)*v ≤ u*2^r) :
    ∃ i j : ℕ, d ≤ i ∧ d ≤ j ∧ i+j+2=r ∧ u*2^i < 2*(v*2^j) ∧
      v*2^j < 2*(u*2^i) ∧ u*2^i ≠ v*2^j := by
  have hr : 2*d+2 ≤ r := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2*d+1 by omega)
    have h2 := hl.trans (Nat.mul_le_mul_left v h1)
    have h3 := hh.trans (Nat.mul_le_mul_left u h1)
    rw [mul_comm v] at h2
    rw [mul_comm u] at h3
    have he := Nat.eq_of_mul_eq_mul_left (by positivity) (le_antisymm h2 h3)
    exact hu (he.symm ▸ hv)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
  rw [hs,show 2*d+2+s=(2*d+1)+(s+1) by omega,pow_add 2 (2*d+1),pow_succ 2 s] at hl hh
  have hl' : u ≤ 2*(v*2^s) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(2*d+1))).mp
    convert hl using 1
    ring
  have hh' : v ≤ 2*(u*2^s) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(2*d+1))).mp
    convert hh using 1
    ring
  obtain ⟨i,j,hij,h1,h2,h3⟩ := split_pair hu hv hl' hh'
  refine ⟨i+d,j+d,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [pow_add,pow_add,← mul_assoc,← mul_assoc v,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  · rw [pow_add,pow_add,← mul_assoc,← mul_assoc u,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc v]
  exact fun he => h3 (Nat.eq_of_mul_eq_mul_right (by positivity) he)

structure Leader (P d w a : ℕ) (n : ℤ) : Prop where
  index : ∃ i, d ≤ i ∧ a = w*2^i
  lo : 4*a^2 < P
  hi : P < 8*a^2
  factor : a ∣ P
  lower : (mag P a : ℤ) < 200*n
  upper : n ≤ 4*mag P a

lemma Leader.pos {P d w a : ℕ} {n : ℤ} (h : Leader P d w a n) : 0 < n := by
  have := h.lower
  omega

lemma Leader.size {P d w a b : ℕ} {n : ℤ} (h : Leader P d w a n)
    (hb : 8*b^2 ≤ P) : b < a := by
  by_contra! hf
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)).trans hb)) h.hi

lemma make_leader {u v r d i j P : ℕ} (hu : Odd u) (hv : Odd v) (hd : 1 ≤ d)
    (hi : d ≤ i) (hj : d ≤ j) (hr : i+j+2=r)
    (he : u*2^i < v*2^j) (hf : v*2^j < 2*(u*2^i)) (hP : P = u*v*2^r)
    (hsize : 524288 ≤ P) : Leader P d u (u*2^i) (chainPart P u r - chainPart P v r) := by
  have h : P=4*(u*2^i)*(v*2^j) := by
    rw [hP,← hr,pow_add 2 (i+j),pow_add]
    ring
  have hp : 0 < u*2^i := Nat.mul_pos hu.pos (by positivity)
  have hlo : 4*(u*2^i)^2 < P := by rw [h];nlinarith
  have hhi : P < 8*(u*2^i)^2 := by rw [h];nlinarith
  have ha : 256 ≤ u*2^i := by nlinarith
  obtain ⟨h1,h2⟩ := chainPart_gap hu.pos hv.pos (i:=i-1) (j:=j-1) (r:=r)
    (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)])
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]) ha he hf h
  exact ⟨⟨i,hi,rfl⟩,hlo,hhi,⟨4*(v*2^j),by rw [h];ring⟩,h1,h2⟩

lemma chain_leader {u v r d P : ℕ} (hu : Odd u) (hv : Odd v) (hd : 1 ≤ d)
    (hu3 : ¬3 ∣ u) (hv3 : 3 ∣ v)
    (hl : 2^(2*d+1)*u ≤ v*2^r) (hh : 2^(2*d+1)*v ≤ u*2^r)
    (hP : P = u*v*2^r) (hsize : 524288 ≤ P) :
    (∃ a, Leader P d u a (-chain r u v)) ∨ (∃ a, Leader P d v a (chain r u v)) := by
  obtain ⟨i,j,hi,hj,hr,h1,h2,h3⟩ := split_shift hu3 hv3 hl hh
  rw [chain_value hu hv (by omega : 0 < r) hP,neg_sub]
  rcases lt_or_gt_of_ne h3 with h|h
  · exact Or.inl ⟨_,make_leader hu hv hd hi hj hr h h2 hP hsize⟩
  exact Or.inr ⟨_,make_leader hv hu hd hj hi (by omega) h h1 (by rwa [mul_comm v]) hsize⟩

lemma Leader.prox {P d w a e v b : ℕ} {n m : ℤ} (h : Leader P d w a n)
    (g : Leader P e v b m) : a^2 < 2*b^2 := by
  have := h.lo
  have := g.hi
  omega


set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma ratio_three_bins {z : ℕ} (hz : 43 ≤ z) :
    800*(44*z).choose (6*z-1) < (32*z).choose (8*z-1) ∧
    800*(46*z).choose (6*z-1) < (33*z).choose (8*z-1) ∧
    800*(48*z).choose (6*z-1) < (34*z).choose (8*z-1) := by
  by_cases h : z < 45
  · simp only [choose_short]
    interval_cases z <;> decide +kernel
  refine ⟨?_,?_,?_⟩
  · exact weighted_pair (l:=65314500) (u:=40853907) (d:=45) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact weighted_pair (l:=86644281) (u:=54394264) (d:=45) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact weighted_pair (l:=113829869) (u:=71482823) (d:=45) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)

lemma ratio_three_mag {P z : ℕ} (hz : 43 ≤ z) (hl : 4*(8*z)^2 < P)
    (hu : P < 8*(6*z)^2) (hd : 8*z ∣ P) (he : 6*z ∣ P) :
    800*mag P (6*z) < mag P (8*z) := by
  obtain ⟨l,el⟩ := hd
  obtain ⟨m,em⟩ := he
  have h1 : 32*z ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 8*z)).mp
    rw [← el]
    nlinarith
  have h2 : m ≤ 48*z := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 6*z)).mp
    rw [← em]
    nlinarith
  have h3 : 4*l=3*m := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*z)
    nlinarith
  rw [mag_prod (by omega : 0 < 6*z) em,mag_prod (by omega : 0 < 8*z) el]
  obtain ⟨ha,hb,hc⟩ := ratio_three_bins hz
  by_cases h : m ≤ 44*z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h))
      (ha.trans_le (Nat.choose_le_choose _ h1))
  by_cases h' : m ≤ 46*z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h'))
      (hb.trans_le (Nat.choose_le_choose _ (by omega)))
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ h2))
    (hc.trans_le (Nat.choose_le_choose _ (by omega)))

lemma leader_triple_ratio {P w a c : ℕ} {n m : ℤ}
    (ha : Leader P 1 w a n) (hc : Leader P 1 (3*w) c m) :
    ∃ z, a=8*z ∧ c=6*z := by
  obtain ⟨i,_,hi⟩ := ha.index
  obtain ⟨j,hj,hj'⟩ := hc.index
  have h1 := ha.prox hc
  have h2 := hc.prox ha
  have hil : j+2 ≤ i := by
    by_contra! h
    have h3 := Nat.mul_le_mul_left w
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j+1))
    have h4 : 3*a ≤ 2*c := by rw [hi,hj'];rw [pow_succ] at h3;nlinarith
    nlinarith [Nat.pow_le_pow_left h4 2]
  have hiu : i < j+3 := by
    by_contra! h
    have h3 := Nat.mul_le_mul_left w (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    have h4 : 8*c ≤ 3*a := by rw [hi,hj'];rw [pow_add] at h3;nlinarith
    nlinarith [Nat.pow_le_pow_left h4 2]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨w*2^k,?_,?_⟩
  · rw [hi,show i=3+k by omega,pow_add];ring
  rw [hj',hk,pow_add];ring

lemma leader_triple {P w a c : ℕ} {n m : ℤ} (hsize : 524288 ≤ P)
    (ha : Leader P 1 w a n) (hc : Leader P 1 (3*w) c m) : m < n := by
  obtain ⟨z,rfl,rfl⟩ := leader_triple_ratio ha hc
  have hs := hc.size (b:=256) (by omega)
  have hh := ratio_three_mag (by omega : 43 ≤ z) ha.lo hc.hi ha.factor hc.factor
  have := ha.lower
  have := hc.upper
  omega


lemma chain_residual {L k r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) :
    a (3^k*(L*2^r)) - 1 =
      ∑ z ∈ L.divisorsAntidiagonal, chain r z.1 (3^(k+1)*z.2) := by
  have := ho.pos
  rw [residual (by positivity) (not_three_pow2 h3 r),
    sum_prime_factor Nat.prime_two (Nat.coprime_two_right.mpr ho) r
      (fun f g => G (3^(k+1)*g) f)]
  simp only [chain,mul_assoc]

lemma chain_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (k r : ℕ) :
    a (3^k*(p*2^r)) - 1 =
      chain r 1 (3^(k+1)*p) + chain r p (3^(k+1)) := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  rw [chain_residual (hp.odd_of_ne_two hp2) h3,prime_anti hp
    (fun u v => chain r u (3^(k+1)*v)),mul_one]

lemma large_chain {L t r d P f g : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (ht : Odd t)
    (ht3 : 3 ∣ t) (hd : 1 ≤ d) (hl : 2^(2*d+1)*(t*L) ≤ 2^r)
    (hP : P = t*(L*2^r)) (hsize : 524288 ≤ P) (he : f*g=L) :
    (∃ a, Leader P d f a (-chain r f (t*g))) ∨
      (∃ a, Leader P d (t*g) a (chain r f (t*g))) := by
  have hf : f ∣ L := ⟨g,he.symm⟩
  have hg : g ∣ L := ⟨f,by rw [mul_comm,he]⟩
  have hfo := ho.of_dvd_nat hf
  have hgo := ho.of_dvd_nat hg
  have h1 : f ≤ t*L := (Nat.le_of_dvd ho.pos hf).trans (Nat.le_mul_of_pos_left L ht.pos)
  have h2 : t*g ≤ t*L := Nat.mul_le_mul_left _ (Nat.le_of_dvd ho.pos hg)
  apply chain_leader hfo (ht.mul hgo) hd (fun h => h3 (dvd_trans h hf))
    (dvd_mul_of_dvd_left ht3 _) _ _ _ hsize
  · exact ((Nat.mul_le_mul_left _ h1).trans hl).trans
      (Nat.le_mul_of_pos_left _ (ht.mul hgo).pos)
  · exact ((Nat.mul_le_mul_left _ h2).trans hl).trans (Nat.le_mul_of_pos_left _ hfo.pos)
  rw [hP,← he];ring

theorem chain_prime_large {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hl : 24*p ≤ 2^r) (hs : 524288 ≤ 3*(p*2^r)) : a (p*2^r) ≠ 1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have aux {f g : ℕ} := large_chain (f:=f) (g:=g) (hp.odd_of_ne_two hp2) h3 (by decide : Odd 3) (by decide)
    (by decide : 1 ≤ 1) (by norm_num;omega : 2^(2*1+1)*(3*p) ≤ 2^r) rfl hs
  have h1 := aux (one_mul p)
  have h2 := aux (mul_one p)
  rw [mul_one] at h2
  have h := chain_prime hp hp2 hp3 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at h
  rcases h1 with ⟨x,hx⟩|⟨x,hx⟩ <;> rcases h2 with ⟨y,hy⟩|⟨y,hy⟩
  · have := hx.pos
    have := hy.pos
    omega
  · have hh := leader_triple hs hx (m:=chain r p 3) (c:=y) (by rw [mul_one];exact hy)
    omega
  · have hh := leader_triple hs hy hx
    omega
  have := hx.pos
  have := hy.pos
  omega


def fastPart (P w r : ℕ) : ℤ :=
  (fastSum P w r : ℤ) - 2*fastMag P w + if w=1 then 1 else 0

def primeDyadTest (p r : ℕ) : Bool :=
  let P := 3*(p*2^r)
  if 5 ≤ p ∧ p%2=1 ∧ 24*p ≤ 2^r ∧ P < 524288 then
    fastPart P (3*p) r - fastPart P 1 r + (fastPart P 3 r - fastPart P p r) != 0
  else true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma prime_dyad_test : ∀ p : Fin 86, ∀ r : Fin 16, primeDyadTest p r = true := by
  decide +kernel


lemma chain_prime_small {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 24*p ≤ 2^r) (hs : 3*(p*2^r) < 524288) : a (p*2^r) ≠ 1 := by
  have hp' : p < 86 := by nlinarith [Nat.mul_le_mul_left p hl]
  have hr' : r < 16 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have h2 := Nat.mul_le_mul hp5 h1
    omega
  have hr : 0 < r := by
    cases r with
    | zero => simp at hl;omega
    | succ => omega
  have ho := hp.odd_of_ne_two (by omega)
  have ht := prime_dyad_test ⟨p,hp'⟩ ⟨r,hr'⟩
  dsimp only [primeDyadTest] at ht
  rw [if_pos ⟨hp5,Nat.odd_iff.mp ho,hl,hs⟩] at ht
  simp only [fastPart,fastSum_eq,fastMag_eq,bne_iff_ne] at ht
  have hh := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr
      (show 3*(p*2^r) = 1*(3*p)*2^r by ring),
    chain_value ho (by decide) hr (show 3*(p*2^r) = p*3*2^r by ring)] at hh
  unfold chainPart at hh
  exact fun he => ht (by simpa only [he,sub_self] using hh.symm)

theorem prime_dyad {p r : ℕ} (hp : p.Prime) (hl : 24*p ≤ 2^r) : a (p*2^r) ≠ 1 := by
  by_cases h2 : p=2
  · rw [h2,← pow_succ'];exact power_two _ (by omega)
  by_cases h3 : p=3
  · have hr : 0 < r := by
      cases r with
      | zero => simp [h3] at hl
      | succ => omega
    cases r with
    | zero => omega
    | succ r => simpa [h3] using cofactor_power_two 1 r
  have hp5 : 5 ≤ p := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h2
    have := hp.two_le
    omega
  rcases lt_or_ge (3*(p*2^r)) 524288 with h|h
  · exact chain_prime_small hp hp5 hl h
  exact chain_prime_large hp h2 h3 hl h


lemma card_anti_le (L : ℕ) : L.divisorsAntidiagonal.card ≤ L := by
  have h : L.divisorsAntidiagonal.card = L.divisors.card := by
    simpa using (Nat.sum_divisorsAntidiagonal (n:=L) (fun _ _ => (1:ℕ)))
  rw [h]
  have hs : L.divisors ⊆ Icc 1 L := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1⟩
  simpa using card_le_card hs


def rateNum (B : ℕ) := B^B

def rateDen (A B : ℕ) := A^A*(B-A)^(B-A)

lemma rate_num_pos {B : ℕ} (hb : 0 < B) : 0 < rateNum B := by
  unfold rateNum
  positivity

lemma rate_den_pos {A B : ℕ} (ha : 0 < A) (hb : A < B) : 0 < rateDen A B := by
  have : 0 < B-A := by omega
  unfold rateDen
  positivity

lemma rate_bin {A B D : ℕ} (ha : 0 < A) (hb : A < B) :
    (B*D).choose (A*D) * rateDen A B ^ D ≤ rateNum B ^ D ∧
    rateNum B ^ D ≤ (B*D+1) * ((B*D).choose (A*D) * rateDen A B ^ D) := by
  have he : A+(B-A) = B := by omega
  have hh : A*D ≤ B*D := Nat.mul_le_mul_right D hb.le
  have hu := wt_upper A (B-A) hh
  have hl := wt_lower ha (by omega : 0 < B-A) hh
    (by rw [← Nat.sub_mul];nlinarith) (by rw [← Nat.sub_mul];nlinarith)
  rw [he,← Nat.sub_mul,mul_assoc] at hu hl
  unfold rateNum rateDen
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul]
  exact ⟨hu,hl⟩

def scaledC (A B D : ℕ) := (B*D).choose (A*D-1)

lemma rate_prev {A B D Q : ℕ} (ha : 0 < A) (hb : A < B) (hd : 0 < D) (hq : B ≤ Q) :
    scaledC A B D * rateDen A B ^ D ≤ Q * rateNum B ^ D ∧
    rateNum B ^ D ≤ (Q*D+1) * Q * (scaledC A B D * rateDen A B ^ D) := by
  have hl : D ≤ A*D := Nat.le_mul_of_pos_left D ha
  have hu := Nat.mul_le_mul_right D hq
  have hs := Nat.mul_le_mul_right D (show A+1 ≤ B by omega)
  rw [add_mul,one_mul] at hs
  have hx : 0 < A*D := by positivity
  have h1 := choose_prev_upper hx (by omega : A*D ≤ B*D)
    (show A*D ≤ Q*(B*D-A*D+1) by have := Nat.mul_le_mul_left Q (by omega : D ≤ B*D-A*D+1);omega)
  have h2 := choose_prev_lower hx (by omega : A*D ≤ B*D)
    (show B*D-A*D+1 ≤ Q*(A*D) by have := Nat.mul_le_mul_left Q hl;omega)
  obtain ⟨h3,h4⟩ := rate_bin (D:=D) ha hb
  constructor
  · apply (Nat.mul_le_mul_right _ h1).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  apply h4.trans
  rw [mul_assoc (Q*D+1),← mul_assoc Q]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ h2)

lemma rate_bound {A B Q : ℕ} (ha : 0 < A) (hb : A < B) (hq : B ≤ Q) :
    rateNum B ≤ Q^Q ∧ rateDen A B ≤ (Q^Q)^2 := by
  have h (a : ℕ) (hh : a ≤ Q) : a^a ≤ Q^Q :=
    (Nat.pow_le_pow_left hh a).trans (Nat.pow_le_pow_right (by omega) hh)
  exact ⟨h B hq,by rw [rateDen,sq];exact Nat.mul_le_mul (h A (by omega)) (h _ (by omega))⟩



lemma rate_exp {Q W H K D : ℕ} (hh : 0 < H) (hk : H < K)
    (hd : 2*W*(Q+1)*H^2+1 < D) : W*(Q*D+1)*H^D < K^D := by
  have hd2 : 2 ≤ D := by omega
  have h1 : W*(Q*D+1)*H^2 < D.choose 2 := by
    rw [Nat.choose_two_right]
    have h2 := Nat.mul_le_mul_left D (show 2*W*(Q+1)*H^2+1 ≤ D-1 by omega)
    have h3 := Nat.mul_le_mul_left (W*H^2) (show Q*D+1 ≤ (Q+1)*D by nlinarith)
    have h4 : 2*(W*(Q*D+1)*H^2)+2 ≤ D*(D-1) := by nlinarith only [hd2,h2,h3]
    omega
  have hu := wt_upper 1 H hd2
  rw [one_pow,mul_one,add_comm] at hu
  have he := Nat.mul_lt_mul_of_pos_right h1 (show 0 < H^(D-2) by positivity)
  rw [mul_assoc _ (H^2),← pow_add,Nat.add_sub_of_le hd2] at he
  exact (he.trans_le hu).trans_le (Nat.pow_le_pow_left hk D)

def rateLimit (Q R : ℕ) := 2*(2*R*Q^2)*(Q+1)*((Q^Q)^3)^2+1

lemma rateLimit_pos (Q R : ℕ) : 1 ≤ rateLimit Q R := by unfold rateLimit;omega

lemma rate_cross {A B a b Q R D : ℕ} (ha : 0 < A) (hb : A < B) (hq : B ≤ Q)
    (ha' : 0 < a) (hb' : a < b) (hq' : b ≤ Q)
    (hlt : rateNum B*rateDen a b < rateNum b*rateDen A B)
    (hd : rateLimit Q R < D) :
    (2*R*Q^2)*(Q*D+1)*(rateNum B*rateDen a b)^D < (rateNum b*rateDen A B)^D := by
  apply rate_exp (Nat.mul_pos (rate_num_pos (by omega)) (rate_den_pos ha' hb')) hlt
  have hl : rateNum B*rateDen a b ≤ (Q^Q)^3 := by
    rw [pow_succ']
    exact Nat.mul_le_mul (rate_bound ha hb hq).1 (rate_bound ha' hb' hq').2
  apply lt_of_le_of_lt _ hd
  unfold rateLimit
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) _

lemma rate_sep {A B a b Q R D : ℕ} (ha : 0 < A) (hb : A < B) (hq : B ≤ Q)
    (ha' : 0 < a) (hb' : a < b) (hq' : b ≤ Q)
    (hlt : rateNum B*rateDen a b < rateNum b*rateDen A B)
    (hd : rateLimit Q R < D) : 2*R*scaledC A B D < scaledC a b D := by
  have hD : 0 < D := by omega
  have h1 := (rate_prev ha hb hD hq).1
  have h2 := (rate_prev ha' hb' hD hq').2
  have he := rate_cross ha hb hq ha' hb' hq' hlt hd
  have hq0 : 0 < Q := by omega
  have hv := rate_den_pos ha hb
  have hv' := rate_den_pos ha' hb'
  apply (Nat.mul_lt_mul_right
    (by positivity : 0 < (Q*D+1)*Q*(rateDen A B^D * rateDen a b^D))).mp
  calc
    _ = 2*R*(Q*D+1)*Q*(scaledC A B D*rateDen A B^D)*rateDen a b^D := by ring
    _ ≤ 2*R*(Q*D+1)*Q*(Q*rateNum B^D)*rateDen a b^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
    _ = 2*R*Q^2*(Q*D+1)*(rateNum B*rateDen a b)^D := by rw [mul_pow];ring
    _ < (rateNum b*rateDen A B)^D := he
    _ = rateNum b^D*rateDen A B^D := mul_pow _ _ _
    _ ≤ (Q*D+1)*Q*(scaledC a b D*rateDen a b^D)*rateDen A B^D := Nat.mul_le_mul_right _ h2
    _ = _ := by ring


lemma rate_val {A B : ℕ} (ha : 0 < A) (_hb : A < B) (hn : ¬3 ∣ B-A) :
    padicValNat 3 (rateNum B) = B*padicValNat 3 B ∧
    padicValNat 3 (rateDen A B) = A*padicValNat 3 A := by
  have hd : 0 < B-A := by omega
  unfold rateNum rateDen
  rw [padicValNat.mul (by positivity) (by positivity),padicValNat.pow,padicValNat.pow,
    padicValNat.pow,padicValNat.eq_zero_of_not_dvd hn,mul_zero,add_zero]
  exact ⟨rfl,rfl⟩

lemma rate_val_pair {f g t : ℕ} (hf : 0 < f) (hg : 0 < g) (ht : 0 < t)
    (hf3 : ¬3 ∣ f) (hg3 : ¬3 ∣ g) (ht3 : 3 ∣ t) :
    let A := min f (t*g)
    let B := max f (t*g)
    (padicValNat 3 (rateNum B) = t*g*padicValNat 3 t ∧ padicValNat 3 (rateDen A B) = 0) ∨
    (padicValNat 3 (rateNum B) = 0 ∧ padicValNat 3 (rateDen A B) = t*g*padicValNat 3 t) := by
  have htg : 3 ∣ t*g := dvd_mul_of_dvd_left ht3 _
  have hne : f ≠ t*g := fun h => hf3 (h.symm ▸ htg)
  have hd : padicValNat 3 (t*g) = padicValNat 3 t := by
    rw [padicValNat.mul ht.ne' hg.ne',padicValNat.eq_zero_of_not_dvd hg3,add_zero]
  dsimp only
  rcases lt_or_gt_of_ne hne with h|h
  · have hn : ¬3 ∣ t*g-f := fun h' => hf3 ((Nat.dvd_sub_iff_right h.le htg).mp h')
    obtain ⟨h1,h2⟩ := rate_val hf h hn
    rw [min_eq_left h.le,max_eq_right h.le,h1,h2,hd,padicValNat.eq_zero_of_not_dvd hf3,mul_zero]
    exact Or.inl ⟨rfl,rfl⟩
  have hn : ¬3 ∣ f-t*g := fun h' => hf3 ((Nat.dvd_sub_iff_left h.le htg).mp h')
  obtain ⟨h1,h2⟩ := rate_val (Nat.mul_pos ht hg) h hn
  rw [min_eq_right h.le,max_eq_left h.le,h1,h2,hd,padicValNat.eq_zero_of_not_dvd hf3,mul_zero]
  exact Or.inr ⟨rfl,rfl⟩

def rateA (t : ℕ) (z : ℕ × ℕ) := min z.1 (t*z.2)
def rateB (t : ℕ) (z : ℕ × ℕ) := max z.1 (t*z.2)

lemma rate_data {R t : ℕ} {z : ℕ × ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hz : z ∈ R.divisorsAntidiagonal) :
    0 < rateA t z ∧ rateA t z < rateB t z ∧ rateB t z ≤ t*R ∧
    ((padicValNat 3 (rateNum (rateB t z)) = t*z.2*padicValNat 3 t ∧
      padicValNat 3 (rateDen (rateA t z) (rateB t z)) = 0) ∨
    (padicValNat 3 (rateNum (rateB t z)) = 0 ∧
      padicValNat 3 (rateDen (rateA t z) (rateB t z)) = t*z.2*padicValNat 3 t)) := by
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  obtain ⟨he,hR⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have hf3 : ¬3 ∣ z.1 := fun h => h3 (by rw [← he];exact dvd_mul_of_dvd_left h _)
  have hg3 : ¬3 ∣ z.2 := fun h => h3 (by rw [← he];exact dvd_mul_of_dvd_right h _)
  have hne : z.1 ≠ t*z.2 := fun h => hf3 (by rw [h];exact dvd_mul_of_dvd_left ht3 _)
  unfold rateA rateB
  refine ⟨lt_min hf (by positivity),by omega,?_,rate_val_pair hf hg ht hf3 hg3 ht3⟩
  rw [← he]
  exact max_le ((Nat.le_mul_of_pos_right _ hg).trans (Nat.le_mul_of_pos_left _ ht))
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hf))

lemma rate_injective {R t : ℕ} {z y : ℕ × ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hz : z ∈ R.divisorsAntidiagonal) (hy : y ∈ R.divisorsAntidiagonal)
    (he : rateNum (rateB t z)*rateDen (rateA t y) (rateB t y) =
          rateNum (rateB t y)*rateDen (rateA t z) (rateB t z)) : z=y := by
  obtain ⟨ha,hb,_,hv⟩ := rate_data h3 ht ht3 hz
  obtain ⟨ha',hb',_,hv'⟩ := rate_data h3 ht ht3 hy
  have h := congrArg (padicValNat 3) he
  rw [padicValNat.mul (rate_num_pos (ha.trans hb)).ne' (rate_den_pos ha' hb').ne',
    padicValNat.mul (rate_num_pos (ha'.trans hb')).ne' (rate_den_pos ha hb).ne'] at h
  have h1 : t*z.2*padicValNat 3 t = t*y.2*padicValNat 3 t := by
    rcases hv with h1|h1 <;> rcases hv' with h2|h2 <;> omega
  have h2 := Nat.eq_of_mul_eq_mul_left ht
    (Nat.eq_of_mul_eq_mul_right (one_le_padicValNat_of_dvd ht.ne' ht3) h1)
  have h3' := (Nat.mem_divisorsAntidiagonal.mp hz).1
  rw [h2,← (Nat.mem_divisorsAntidiagonal.mp hy).1] at h3'
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right
    (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)) h3') h2


def scaledG (t D : ℕ) (z : ℕ × ℕ) := G (t*(z.2*D)) (z.1*D)

lemma abs_scaled_base {A B D : ℕ} (ha : 0 < A) (hb : A < B) (hd : 2 ≤ D) :
    |G (B*D) (A*D)| = (scaledC A B D : ℤ) := by
  have h := Nat.le_mul_of_pos_left D ha
  have h' := Nat.mul_le_mul_right D (show A+1 ≤ B by omega)
  rw [add_mul,one_mul] at h'
  rw [G_F (by omega) (by omega)]
  simp [F,abs_mul,scaledC]

lemma abs_scaled {z : ℕ × ℕ} {t D : ℕ} (ha : 0 < rateA t z)
    (hb : rateA t z < rateB t z) (hd : 2 ≤ D) :
    |scaledG t D z| = (scaledC (rateA t z) (rateB t z) D : ℤ) := by
  unfold rateA rateB at *
  rw [scaledG,← mul_assoc]
  rcases le_total z.1 (t*z.2) with h|h
  · simp only [min_eq_left h,max_eq_right h] at ha hb ⊢
    exact abs_scaled_base ha hb hd
  simp only [min_eq_right h,max_eq_left h] at ha hb ⊢
  rw [G_swap,abs_neg]
  exact abs_scaled_base ha hb hd

lemma scaled_separate {R t D : ℕ} {z y : ℕ × ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hz : z ∈ R.divisorsAntidiagonal) (hy : y ∈ R.divisorsAntidiagonal) (hne : z ≠ y)
    (hd : rateLimit (t*R) R < D) :
    2*(R:ℤ)*|scaledG t D z| < |scaledG t D y| ∨ 2*(R:ℤ)*|scaledG t D y| < |scaledG t D z| := by
  obtain ⟨ha,hb,hq,_⟩ := rate_data h3 ht ht3 hz
  obtain ⟨ha',hb',hq',_⟩ := rate_data h3 ht ht3 hy
  have hd' : 2 ≤ D := (Nat.succ_le_succ (rateLimit_pos _ _)).trans hd
  rw [abs_scaled ha hb hd',abs_scaled ha' hb' hd']
  rcases lt_or_gt_of_ne (mt (rate_injective h3 ht ht3 hz hy) hne) with h|h
  · left;exact_mod_cast rate_sep ha hb hq ha' hb' hq' h hd
  right;exact_mod_cast rate_sep ha' hb' hq' ha hb hq h hd


lemma separated_sum {α : Type*} (S : Finset α) (w : α → ℤ) {R : ℕ} (hr : S.card ≤ R)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      2*(R:ℤ)*|w x| < |w y| ∨ 2*(R:ℤ)*|w y| < |w x|) {i : α} (hi : i ∈ S) :
    |w i| ≤ 2*|∑ j ∈ S, w j| := by
  classical
  obtain ⟨m,hm,hmax⟩ := exists_max_image S (fun j => |w j|) ⟨i,hi⟩
  have hr0 : (0:ℤ) < R := by
    exact_mod_cast (card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)).trans_le hr
  have h1 : 2*(R:ℤ)*(∑ j ∈ S.erase m, |w j|) ≤ R*|w m| := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ S.erase m, |w m| := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hne,hj'⟩ := mem_erase.mp hj
        rcases hs j hj' m hm hne with h|h
        · exact h.le
        have h' := hmax j hj'
        nlinarith [abs_nonneg (w m)]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_le_card (erase_subset m S)).trans hr) (abs_nonneg _)
  have h2 : 2*(∑ j ∈ S.erase m, |w j|) ≤ |w m| := by
    apply (mul_le_mul_iff_right₀ hr0).mp
    linarith only [h1]
  have h3 := abs_sum_le_sum_abs w (S.erase m)
  have h4 := abs_sub (∑ j ∈ S, w j) (∑ j ∈ S.erase m, w j)
  rw [sum_erase_eq_sub hm,sub_sub_cancel] at h4
  rw [sum_erase_eq_sub hm] at h3
  have := hmax i hi
  omega

def scaledRegion (t b D R : ℕ) :=
  R.divisorsAntidiagonal.filter (fun z => b < min (t*(z.2*D)) (z.1*D))

lemma scaled_sum {t b D R : ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hd : rateLimit (t*R) R < D) {z : ℕ × ℕ} (hz : z ∈ scaledRegion t b D R) :
    |scaledG t D z| ≤ 2*|∑ y ∈ scaledRegion t b D R, scaledG t D y| := by
  have hsub : scaledRegion t b D R ⊆ R.divisorsAntidiagonal := filter_subset _ _
  exact separated_sum _ _ ((card_le_card hsub).trans (card_anti_le R))
    (fun _ hx _ hy hne => scaled_separate h3 ht ht3 (hsub hx) (hsub hy) hne hd) hz

def commonScale (t M b D : ℕ) : Prop :=
  ∀ x y : ℕ, x*y=M → b < min (t*y) x → D ∣ x ∧ D ∣ y

lemma above_scaled {t b D R : ℕ} (hd : 0 < D) (hc : commonScale t (R*D^2) b D) :
    (∑ z ∈ (R*D^2).divisorsAntidiagonal, above t b z.1 z.2) =
    ∑ z ∈ scaledRegion t b D R, scaledG t D z := by
  have h : (∑ z ∈ (R*D^2).divisorsAntidiagonal, above t b z.1 z.2) =
      ∑ z ∈ (R*D^2).divisorsAntidiagonal.filter (fun z => b < min (t*z.2) z.1), G (t*z.2) z.1 := by
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    unfold above;split_ifs <;> omega
  rw [h]
  symm
  refine sum_bij (fun z _ => (z.1*D,z.2*D)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨he,hr⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
      dsimp;rw [mul_mul_mul_comm,he,sq],by positivity⟩,hb⟩
  · intro z _ y _ he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.fst he))
      (Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.snd he))
  · rintro ⟨x,y⟩ hz
    obtain ⟨hz,hb⟩ := mem_filter.mp hz
    obtain ⟨he,hr⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    dsimp only at he hb
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hc x y he hb
    rw [mul_comm D] at hu hv
    subst x y
    rw [mul_mul_mul_comm,← sq] at he
    have hu' := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < D^2) he
    exact ⟨(u,v),mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
      ⟨hu',left_ne_zero_of_mul hr⟩,hb⟩,rfl⟩


lemma mass_twice_lt {P b d : ℕ} (h : 9*d^2 ≤ P) (hb : b+3 ≤ d) :
    2*tailMass P b < mag P d := by
  have h1 := mass_lt (d:=d-2) (b:=b) (P:=P) (by
    exact (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)).trans h) (by omega)
  have h2 := mag_step8 (P:=P) (j:=d-2) (by omega) (by
    exact (Nat.mul_le_mul (by decide : 8 ≤ 9)
      (Nat.pow_le_pow_left (by omega : d-2+1 ≤ d) 2)).trans h)
  have h3 := mag_step8 (P:=P) (j:=d-1) (by omega) (by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)];omega)
  rw [show d-2+1=d-1 by omega] at h2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h3
  omega

lemma region_lower {t b D R x y : ℕ} (h3 : ¬3 ∣ R) (ht : 0 < t) (ht3 : 3 ∣ t)
    (hd : rateLimit (t*R) R < D) (he : x*y=R) (hx : b+3 ≤ x*D) (hy : 9*x ≤ t*y) :
    2*tailMass (t*(R*D^2)) b < 2*|∑ z ∈ scaledRegion t b D R, scaledG t D z| := by
  have hr : R ≠ 0 := by intro h;apply h3;rw [h];exact dvd_zero _
  have hP : t*(R*D^2) = x*D*(t*(y*D)) := by rw [← he];ring
  have hy' : 9*(x*D) ≤ t*(y*D) := by
    rw [← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right D hy
  have hz : (x,y) ∈ scaledRegion t b D R := mem_filter.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨he,hr⟩,lt_min (by dsimp;omega) (by dsimp;omega)⟩
  have hs := scaled_sum h3 ht ht3 hd hz
  apply lt_of_lt_of_le _ hs
  have h : 9*(x*D)^2 ≤ t*(R*D^2) := by rw [hP];nlinarith
  have h1 := mass_twice_lt h hx
  rw [mag_prod (by omega : 0 < x*D) hP] at h1
  rw [scaledG]
  dsimp only
  rw [G_F (by omega) (by omega)]
  simpa [F,abs_mul] using h1

theorem scale_criterion {k b D R x y : ℕ} (h3 : ¬3 ∣ R*D^2)
    (hd : rateLimit (3^(k+1)*R) R < D) (he : x*y=R) (hx : b+3 ≤ x*D)
    (hy : 9*x ≤ 3^(k+1)*y) (hc : commonScale (3^(k+1)) (R*D^2) b D) :
    a (3^k*(R*D^2)) ≠ 1 := by
  intro h
  have hh := region_lower (fun hd' => h3 (dvd_mul_of_dvd_left hd' _)) (by positivity)
    (dvd_pow_self 3 (by omega : k+1 ≠ 0)) hd he hx hy
  have hb : 9*b^2 ≤ 3^(k+1)*(R*D^2) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b ≤ x*D) 2))
    rw [← he]
    nlinarith only [Nat.mul_le_mul_right (x*D^2) hy]
  have hu := above_bound h3 hb h
  rw [above_scaled (by omega) hc] at hu
  omega


lemma large_dvd_pow {p L r s x : ℕ} (hp : p.Prime) (hL : 0 < L) (hx : x ∣ L*p^r)
    (hl : L*p^s < x) : p^s ∣ x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hi : s < i := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul (Nat.le_of_dvd hL hu) (Nat.pow_le_pow_right hp.pos h))
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi.le) _

lemma prime_common {p L r t : ℕ} (hp : p.Prime) (hL : 0 < L) (ht : 0 < t) (s : ℕ) :
    commonScale t (L*p^r) (t*L*p^s) (p^s) := by
  intro x y he h
  rw [mul_assoc] at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨large_dvd_pow hp hL ⟨y,he.symm⟩ ((Nat.le_mul_of_pos_left _ ht).trans_lt h2),
    large_dvd_pow (r:=r) hp hL ⟨x,by rw [mul_comm y,he]⟩ ((Nat.mul_lt_mul_left ht).mp h1)⟩

lemma prime_scale {k p L h s c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hh : 3^(k+1)*L < p^h) (hc : 4 ≤ c) (hs : 3 ≤ p^s)
    (hd : rateLimit (3^(k+1)*(L*p^(2*h+c))) (L*p^(2*h+c)) < p^s) :
    a (3^k*(L*p^(2*h+c+2*s))) ≠ 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => h3 (by rw [h];exact dvd_zero _))
  have hpow : L*p^(2*h+c+2*s) = L*p^(2*h+c)*(p^s)^2 := by
    rw [pow_add p (2*h+c),mul_comm 2 s,pow_mul,mul_assoc]
  have hfree : ¬3 ∣ L*p^(2*h+c+2*s) := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_left h3))).symm
  have hcom := prime_common (r:=2*h+c+2*s) hp hL (by positivity : 0 < 3^(k+1)) s
  rw [hpow] at hfree hcom ⊢
  apply scale_criterion hfree hd (x:=p^h) (y:=L*p^(h+c)) _ _ _ hcom
  · rw [show 2*h+c=h+(h+c) by omega,pow_add p h];ring
  · have h1 := Nat.mul_le_mul_right (p^s) (Nat.succ_le_of_lt hh)
    rw [Nat.succ_mul] at h1
    omega
  have h1 : 9 ≤ p^c := by
    have h' := (Nat.pow_le_pow_left hp.two_le 4).trans (Nat.pow_le_pow_right hp.pos hc)
    omega
  rw [pow_add p h]
  calc
    _ ≤ p^c*p^h := Nat.mul_le_mul_right _ h1
    _ = p^h*p^c := mul_comm _ _
    _ ≤ L*(p^h*p^c) := Nat.le_mul_of_pos_left _ hL
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^(k+1))


def scaleExp (p t L h c : ℕ) :=
  Nat.log p (rateLimit (t*(L*p^(2*h+c))) (L*p^(2*h+c))) + 1

def exponentLimit (p t L : ℕ) : ℕ :=
  let h := Nat.log p (t*L) + 1
  2*h+4+2*max 2 (max (scaleExp p t L h 4) (scaleExp p t L h 5))

lemma scale_exp_suffices {p t L h c s : ℕ} (hp : p.Prime) (hs : scaleExp p t L h c ≤ s) :
    rateLimit (t*(L*p^(2*h+c))) (L*p^(2*h+c)) < p^s :=
  (Nat.lt_pow_succ_log_self hp.one_lt _).trans_le (Nat.pow_le_pow_right hp.pos hs)

theorem exponent_large {p k L r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hr : exponentLimit p (3^(k+1)) L ≤ r) : a (3^k*(L*p^r)) ≠ 1 := by
  let t := 3^(k+1)
  let h := Nat.log p (t*L)+1
  let s := (r-(2*h+4))/2
  change 2*h+4+2*max 2 (max (scaleExp p t L h 4) (scaleExp p t L h 5)) ≤ r at hr
  have hh : t*L < p^h := Nat.lt_pow_succ_log_self hp.one_lt _
  have hs : 2 ≤ s := by unfold s;omega
  have hs' : 3 ≤ p^s := by
    have h1 := (Nat.pow_le_pow_left hp.two_le 2).trans (Nat.pow_le_pow_right hp.pos hs)
    omega
  have he : r=2*h+4+2*s ∨ r=2*h+5+2*s := by unfold s;omega
  rcases he with h1|h1 <;> rw [h1]
  · exact prime_scale hp hp3 h3 hh (by decide) hs'
      (scale_exp_suffices hp (by unfold s;change scaleExp p t L h 4 ≤ _;omega))
  exact prime_scale hp hp3 h3 hh (by decide) hs'
    (scale_exp_suffices hp (by unfold s;change scaleExp p t L h 5 ≤ _;omega))


lemma large_dvd_succ {p L r s x : ℕ} (hp : p.Prime) (hL : 0 < L) (hx : x ∣ L*p^r)
    (hl : L*p^s < x) : p^(s+1) ∣ x := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp hx
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  have hi : s < i := by
    by_contra! h
    exact hl.not_ge (Nat.mul_le_mul (Nat.le_of_dvd hL hu) (Nat.pow_le_pow_right hp.pos h))
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _

lemma prime_common_succ {p L r t : ℕ} (hp : p.Prime) (hL : 0 < L) (ht : 0 < t) (s : ℕ) :
    commonScale t (L*p^r) (t*L*p^s) (p^(s+1)) := by
  intro x y he h
  rw [mul_assoc] at h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact ⟨large_dvd_succ hp hL ⟨y,he.symm⟩ ((Nat.le_mul_of_pos_left _ ht).trans_lt h2),
    large_dvd_succ (r:=r) hp hL ⟨x,by rw [mul_comm y,he]⟩ ((Nat.mul_lt_mul_left ht).mp h1)⟩

theorem even_scale {p L k s : ℕ} (hp : p.Prime) (h3 : ¬3 ∣ L*p^(2*(s+1)))
    (ht : 9 ≤ 3^(k+1)*L) (hl : 3^(k+1)*L+3 ≤ p)
    (hd : rateLimit (3^(k+1)*L) L < p^(s+1)) :
    a (3^k*(L*p^(2*(s+1)))) ≠ 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => h3 (by rw [h,zero_mul];exact dvd_zero _))
  have hc := prime_common_succ (r:=2*(s+1)) hp hL (by positivity : 0 < 3^(k+1)) s
  rw [mul_comm 2 (s+1),pow_mul] at h3 hc ⊢
  apply scale_criterion h3 hd (one_mul L) _ (by omega) hc
  have h1 := Nat.mul_le_mul_right (p^s) hl
  have hp' := pow_pos hp.pos s
  rw [one_mul,pow_succ' p]
  rw [add_mul] at h1
  omega

def primeLimit (t L : ℕ) := 3*(t*L)+rateLimit (t*L) L+3

lemma prime_free_pow {p L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L) (r : ℕ) :
    ¬3 ∣ L*p^r := by
  intro h
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h).resolve_left h3))).symm

theorem prime_bound_large {p L k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hr : 0 < r) (hl : primeLimit (3^(k+1)) L ≤ p) : a (3^k*(L*p^r)) ≠ 1 := by
  have hL : 0 < L := Nat.pos_of_ne_zero (fun h => h3 (by rw [h];exact dvd_zero _))
  unfold primeLimit at hl
  by_cases ht : 9 ≤ 3^(k+1)*L
  · rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
    · have hs' : 0 < s := by omega
      obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs'.ne'
      rw [hs,← two_mul]
      exact even_scale hp (prime_free_pow hp hp3 h3 _) ht (by omega)
        (lt_of_lt_of_le (by omega : rateLimit (3^(k+1)*L) L < p)
          (Nat.le_self_pow (by omega) _))
    rw [hs]
    by_cases h : s = 0
    · rw [h,mul_zero,zero_add,pow_one]
      apply large_prime_gap hp hL _ (by omega)
      simpa only [pow_one] using prime_free_pow hp hp3 h3 1
    exact odd_large_prime hp (by omega) hL h3 (by omega)
  have hk : k=0 := by
    by_contra h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
    have h2 := Nat.le_mul_of_pos_right (3^(k+1)) hL
    omega
  subst k
  norm_num at ht
  rw [pow_zero,one_mul]
  rcases (by omega : L=1 ∨ L=2) with rfl|rfl
  · rw [one_mul];exact prime_power hp hp3 hr
  exact twice_prime_power hp hp3 r


theorem factor_limits {p L k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (h3 : ¬3 ∣ L)
    (hr : 0 < r) (h : a (3^k*(L*p^r))=1) :
    p < primeLimit (3^(k+1)) L ∧ r < exponentLimit p (3^(k+1)) L :=
  ⟨lt_of_not_ge fun hl => prime_bound_large hp hp3 h3 hr hl h,
   lt_of_not_ge fun hl => exponent_large hp hp3 h3 hl h⟩

theorem finite_prime_powers {L : ℕ} (h3 : ¬3 ∣ L) (k : ℕ) :
    Set.Finite {z : ℕ × ℕ | z.1.Prime ∧ z.1 ≠ 3 ∧ 0 < z.2 ∧ a (3^k*(L*z.1^z.2)) = 1} := by
  let S := (range (primeLimit (3^(k+1)) L)).biUnion
    (fun p => (range (exponentLimit p (3^(k+1)) L)).image (fun r => (p,r)))
  apply S.finite_toSet.subset
  rintro ⟨p,r⟩ ⟨hp,hp3,hr,h⟩
  obtain ⟨h1,h2⟩ := factor_limits hp hp3 h3 hr h
  exact mem_biUnion.mpr ⟨p,mem_range.mpr h1,mem_image.mpr ⟨r,mem_range.mpr h2,rfl⟩⟩


lemma semi_variable {k p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hq3 : q ≠ 3) (h : p < q) :
    a (3^k*(p*q)) - 1 = G (3^(k+1)*q) p + G (3^(k+1)*p) q + G (3^(k+1)) (p*q) := by
  let t := 3^(k+1)
  have ht : 2 < t := by unfold t;rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have h1 := hp.one_lt
  have h2 : ¬3 ∣ p*q := by
    intro hd
    rcases Nat.prime_three.dvd_or_dvd hd with h'|h'
    · exact hp3 ((hp.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h').resolve_left (by decide)).symm
  have hc := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp0 h)).symm
  have he := residual (k := k) (by positivity : 0 < p*q) h2
  rw [← pow_one q,
    sum_prime_factor hq hc 1 (fun f g => G (3^(k+1)*g) f),pow_one] at he
  simp only [sum_range_succ,sum_range_zero,zero_add, tsub_zero, pow_one, tsub_self, pow_zero,
    mul_one] at he
  rw [Nat.sum_divisorsAntidiagonal (fun f g => G (3^(k+1)*(g*q)) f + G (3^(k+1)*g) (f*q)),
      hp.divisors,sum_insert (by simp [hp.ne_one.symm]), sum_singleton,
      Nat.div_self hp0,Nat.div_one,one_mul,mul_one,G_unit (show 2 < 3^(k+1)*(p*q) by exact ht.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))] at he
  rw [he]
  ring
/-- Equality up to a unit congruent to one modulo the indicated power. -/
def RelUnit (p h : ℕ) (x y : ℤ) : Prop :=
  ∃ c d : ℤ, ¬(p:ℤ) ∣ c ∧ ¬(p:ℤ) ∣ d ∧ c ≡ d [ZMOD (p:ℤ)^h] ∧ c*x=d*y

lemma RelUnit.refl {p h : ℕ} (hp : p.Prime) (x : ℤ) : RelUnit p h x x := by
  have h1 : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  exact ⟨1,1,h1,h1,Int.ModEq.refl _,rfl⟩

lemma RelUnit.symm {p h : ℕ} {x y : ℤ} (a : RelUnit p h x y) : RelUnit p h y x := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  exact ⟨d,c,hd,hc,e.symm,f.symm⟩

lemma RelUnit.trans {p h : ℕ} {x y z : ℤ} (a : RelUnit p h x y) (hp : p.Prime)
    (b : RelUnit p h y z) : RelUnit p h x z := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  obtain ⟨u,v,hu,hv,i,j⟩ := b
  have h' := Nat.prime_iff_prime_int.mp hp
  exact ⟨c*u,d*v,fun h => (h'.dvd_or_dvd h).elim hc hu,fun h => (h'.dvd_or_dvd h).elim hd hv,
    e.mul i,by linear_combination u*f+d*j⟩

lemma RelUnit.scale {p h : ℕ} {x y : ℤ} (a : RelUnit p h x y) (z : ℤ) :
    RelUnit p h (x*z) (y*z) := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  exact ⟨c,d,hc,hd,e,by rw [← mul_assoc,← mul_assoc,f]⟩

lemma RelUnit.cancel {p h : ℕ} {x y z : ℤ} (a : RelUnit p h (x*z) (y*z)) (hz : z ≠ 0) :
    RelUnit p h x y := by
  obtain ⟨c,d,hc,hd,e,f⟩ := a
  rw [← mul_assoc,← mul_assoc] at f
  exact ⟨c,d,hc,hd,e,mul_right_cancel₀ hz f⟩

lemma RelUnit.factor {p h : ℕ} {x y c d : ℤ} (hh : 0<h) (hn : ¬(p:ℤ) ∣ c)
    (he : c ≡ d [ZMOD (p:ℤ)^h]) (hf : c*x=d*y) : RelUnit p h x y := by
  have hd : ¬(p:ℤ) ∣ d := by
    intro hd
    exact hn (Int.modEq_zero_iff_dvd.mp ((he.of_dvd (dvd_pow_self _ hh.ne')).trans
      (Int.modEq_zero_iff_dvd.mpr hd)))
  exact ⟨c,d,hn,hd,he,hf⟩

lemma RelUnit.dvd {p h b : ℕ} {x y : ℤ} (a : RelUnit p h x y) (hp : p.Prime)
    (hy : (p:ℤ)^b ∣ y) : (p:ℤ)^b ∣ x := by
  obtain ⟨c,d,hc,_,_,e⟩ := a
  exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left b hc
    (by rw [e];exact dvd_mul_of_dvd_right hy d)

lemma RelUnit.modEq {p h b : ℕ} {x y : ℤ} (a : RelUnit p h x y) (hp : p.Prime)
    (hy : (p:ℤ)^b ∣ y) : x ≡ y [ZMOD (p:ℤ)^(h+b)] := by
  obtain ⟨c,d,hc,_,e,f⟩ := a
  rw [Int.modEq_iff_dvd]
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left _ hc
  rw [mul_sub,f,← sub_mul,pow_add]
  exact mul_dvd_mul e.symm.dvd hy


lemma F_down_step {u : ℕ} (hu : 0<u) (n : ℕ) :
    F (u-1) (n+1+1)*↑(n+1:ℕ) = F (u-1) (n+1)*(↑(n+1:ℕ)-(u:ℤ)) := by
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,pow_succ,mul_assoc,← Nat.cast_mul,
    Nat.choose_succ_right_eq]
  by_cases hn : n ≤ u-1
  · rw [Nat.cast_mul,Nat.cast_sub hn, Nat.cast_sub hu]
    push_cast
    ring
  rw [Nat.choose_eq_zero_of_lt (by omega : u-1<n)]
  simp

lemma F_up_step {u n : ℕ} (hu : u ≤ n+1) :
    F (n+1) (u+1)*(↑(n+1:ℕ)-(u:ℤ)) = F n (u+1)*↑(n+1:ℕ) := by
  rw [F,F,Nat.add_sub_cancel,← Nat.cast_sub hu,mul_assoc,mul_assoc,← Nat.cast_mul,
    ← Nat.cast_mul,Nat.choose_mul_succ_eq]

lemma rel_down_step {u p j : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (n : ℕ) :
    RelUnit p (j+1) (F (u*p-1) (n+1)) (F (u-1) (n/p+1)) := by
  have hp0 := hp.pos
  induction n with
  | zero => simp only [Nat.zero_div,F,Nat.add_sub_cancel,Nat.choose_zero_right];exact .refl hp _
  | succ n ih =>
    have h := F_down_step (Nat.mul_pos hu hp0) n
    rw [Nat.succ_div]
    by_cases h1 : p ∣ n+1
    · rw [if_pos h1]
      have he : n+1=(n/p+1)*p := by
        have he := Nat.div_mul_cancel h1
        rw [Nat.succ_div,if_pos h1] at he
        exact he.symm
      have h2 := F_down_step hu (n/p)
      have h3 : (↑(n+1:ℕ):ℤ) = ↑(n/p+1:ℕ)*p := by exact_mod_cast he
      apply RelUnit.cancel (z:=(↑(n+1:ℕ):ℤ)) _ (by positivity)
      rw [h,h3,Nat.cast_mul u,← sub_mul,← mul_assoc,← mul_assoc,h2]
      exact (ih.scale _).scale _
    rw [if_neg h1,add_zero]
    apply RelUnit.trans _ hp ih
    apply RelUnit.factor (by omega) (by exact_mod_cast h1 : ¬ (p:ℤ) ∣ ↑(n+1:ℕ))
      (d:=(↑(n+1:ℕ):ℤ)-↑(u*p:ℕ))
    · rw [Int.modEq_iff_dvd,sub_right_comm,sub_self,zero_sub,dvd_neg,pow_succ]
      exact_mod_cast mul_dvd_mul hd (dvd_refl p)
    rwa [mul_comm,mul_comm _ (F _ _)]

lemma rel_up_step {u p j : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p^j ∣ u) (n : ℕ) :
    RelUnit p (j+1) (F n (u*p+1)) (F (n/p) (u+1)) := by
  have hp0 := hp.pos
  rcases lt_or_ge n (u*p) with hl|hl
  · have h' : n/p<u := (Nat.div_lt_iff_lt_mul hp0).mpr hl
    rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_eq_zero_of_lt hl,
      Nat.choose_eq_zero_of_lt h',Nat.cast_zero,mul_zero,mul_zero]
    exact .refl hp _
  induction n,hl using Nat.le_induction with
  | base =>
    rw [Nat.mul_div_cancel _ hp0,F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.choose_self,Nat.choose_self,
      mul_comm u p,pow_mul,ho.neg_one_pow]
    exact .refl hp _
  | succ n hn ih =>
    have h := F_up_step (show u*p ≤ n+1 by omega)
    rw [Nat.succ_div]
    by_cases h1 : p ∣ n+1
    · rw [if_pos h1]
      have he := Nat.div_mul_cancel h1
      rw [Nat.succ_div,if_pos h1] at he
      have h2 := F_up_step (show u ≤ n/p+1 by
        have := (Nat.le_div_iff_mul_le hp0).mpr hn
        omega)
      have h3 : (↑(n+1:ℕ):ℤ) = ↑(n/p+1:ℕ)*p := by exact_mod_cast he.symm
      apply RelUnit.cancel (z:=(↑(n+1:ℕ):ℤ)-↑(u*p:ℕ)) _ (by omega)
      rw [h,h3,Nat.cast_mul u,← sub_mul,← mul_assoc,← mul_assoc,h2]
      exact (ih.scale _).scale _
    rw [if_neg h1,add_zero]
    apply RelUnit.trans _ hp ih
    apply RelUnit.symm
    apply RelUnit.factor (by omega) (by exact_mod_cast h1 : ¬ (p:ℤ) ∣ ↑(n+1:ℕ))
      (d:=(↑(n+1:ℕ):ℤ)-↑(u*p:ℕ))
    · rw [Int.modEq_iff_dvd,sub_right_comm,sub_self,zero_sub,dvd_neg,pow_succ]
      exact_mod_cast mul_dvd_mul hd (dvd_refl p)
    rw [mul_comm,mul_comm _ (F _ _),h]


theorem rel_down_pow {u p j : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (n b : ℕ) :
    RelUnit p (j+1) (F (u*p^b-1) (n+1)) (F (u-1) (n/p^b+1)) := by
  have hp0 := hp.pos
  induction b generalizing n with
  | zero => simp;exact .refl hp _
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    apply (rel_down_step hp (by positivity) (dvd_mul_of_dvd_left hd _) n).trans hp
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^b)] using ih (n/p)

theorem rel_up_pow {u p j : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p^j ∣ u) (n b : ℕ) :
    RelUnit p (j+1) (F n (u*p^b+1)) (F (n/p^b) (u+1)) := by
  induction b generalizing n with
  | zero => simp;exact .refl hp _
  | succ b ih =>
    rw [pow_succ,← mul_assoc]
    apply (rel_up_step hp ho (dvd_mul_of_dvd_left hd _) n).trans hp
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^b)] using ih (n/p)

lemma rel_front {u p j e : ℕ} (hp : p.Prime) (hu : 0<u) (hd : p^j ∣ u) (he : 1<e) (b : ℕ) :
    RelUnit p (j+1) (F (u*p^b) e * ((e:ℤ)-1))
      (F (u-1) ((e-2)/p^b+1)*(-↑(u*p^b:ℕ))) := by
  have hp0 := hp.pos
  have h := F_mul (by positivity : 0 < u*p^b) he
  rw [Nat.cast_sub (by omega : 1≤e),Nat.cast_one] at h
  rw [h,← neg_mul,mul_comm]
  simpa only [F,Nat.add_sub_cancel] using (rel_down_pow hp hu hd (e-2) b).scale (-↑(u*p^b:ℕ))

lemma rel_rear {u p j : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0<u) (hd : p^j ∣ u) (e b : ℕ) :
    RelUnit p (j+1) (F e (u*p^b) * ((e:ℤ)+1))
      (F ((e+1)/p^b) (u+1)*(-↑(u*p^b:ℕ))) := by
  have hp0 := hp.pos
  have h := F_mul_upper (d:=e) (by positivity : 0 < u*p^b)
  rw [Nat.cast_add,Nat.cast_one] at h
  rw [h,← neg_mul,mul_comm]
  exact (rel_up_pow hp ho hd (e+1) b).scale _


def frontBlock (b j W f g : ℕ) : ℤ :=
  if f=1 then 0 else
    F (3^j*g-1) ((f-2)/3^b+1) * (g:ℤ) * ↑(W/(f-1))
def rearBlock (b j W f g : ℕ) : ℤ :=
  if f=1 then 0 else
    F ((f+1)/3^b) (3^j*g+1) * (g:ℤ) * ↑(W/(f+1))

lemma rel_front_block {t f g b j W : ℕ} (ht : t=3^(b+j)) (hf : 1<f) (hg : 0<g)
    (hw : f-1 ∣ W) :
    RelUnit 3 (j+1) (F (t*g) f*W) (frontBlock b j W f g * (-(t:ℤ))) := by
  have h := (rel_front Nat.prime_three (by positivity : 0<3^j*g) (dvd_mul_right (3^j) g) hf b).scale
    (↑(W/(f-1):ℕ))
  have he : 3^j*g*3^b=t*g := by rw [ht,pow_add];ring
  rw [he,mul_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1≤f),
    ← Nat.cast_mul,Nat.mul_div_cancel' hw,Nat.cast_mul] at h
  rw [frontBlock,if_neg (by omega : f ≠ 1)]
  convert! h using 1
  ring

lemma rel_rear_block {t f g b j W : ℕ} (ht : t=3^(b+j)) (hf : 1<f) (hg : 0<g)
    (hw : f+1 ∣ W) :
    RelUnit 3 (j+1) (F f (t*g)*W) (rearBlock b j W f g * (-(t:ℤ))) := by
  have h := (rel_rear Nat.prime_three (by decide) (by positivity : 0<3^j*g) (dvd_mul_right (3^j) g) f b).scale
    (↑(W/(f+1):ℕ))
  have he : 3^j*g*3^b=t*g := by rw [ht,pow_add];ring
  rw [he,mul_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add,
    ← Nat.cast_mul,Nat.mul_div_cancel' hw,Nat.cast_mul] at h
  rw [rearBlock,if_neg (by omega : f ≠ 1)]
  convert! h using 1
  ring


lemma rel_mod_scale {j m t : ℕ} {x y : ℤ} (ht : t=3^(m+j))
    (h : RelUnit 3 (j+1) x (y*(-(t:ℤ)))) {a : ℕ} (hy : (3:ℤ)^a ∣ y) :
    x ≡ y*(-(t:ℤ)) [ZMOD (t:ℤ)*3^(j+1+a)] := by
  have hd : (3:ℤ)^(a+(m+j)) ∣ y*(-(t:ℤ)) := by
    rw [pow_add,ht,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_dvd_mul hy (dvd_neg.mpr (dvd_refl _))
  rw [show (t:ℤ)*3^(j+1+a)=(3:ℤ)^(j+1+(a+(m+j))) by
    rw [ht,Nat.cast_pow,Nat.cast_ofNat,show j+1+(a+(m+j))=m+j+(j+1+a) by omega,pow_add _ (m+j) (j+1+a)]]
  exact h.modEq Nat.prime_three hd

lemma rel_pair_sum {t u v w X Y Z : ℕ} {A B C : ℤ} (ht : 0<t)
    (ha : RelUnit 3 1 (A*u) ((X:ℤ)*(-(t:ℤ))))
    (hb : RelUnit 3 1 (B*v) ((Y:ℤ)*(-(t:ℤ))))
    (hc : RelUnit 3 1 (C*w) ((Z:ℤ)*(-(t:ℤ))))
    (he : A*u+B*v+C*w=0)
    {m : ℕ} (hx : 3^m ∣ X) (hy : 3^m ∣ Y) (hz : 3^m ∣ Z) (k : ℕ) (hk : t=3^k) :
    3^(m+1) ∣ X+Y+Z := by
  have h := ((rel_mod_scale (j:=0) (m:=k) hk ha (a:=m) (by exact_mod_cast hx)).add
    (rel_mod_scale hk hb (a:=m) (by exact_mod_cast hy))).add (rel_mod_scale hk hc (a:=m) (by exact_mod_cast hz))
  rw [he,← add_mul,← add_mul,Int.modEq_iff_dvd,sub_zero,mul_neg,dvd_neg,mul_comm _ (t:ℤ),
    mul_dvd_mul_iff_left (by omega : (t:ℤ) ≠ 0),show 0+1+m=m+1 by omega] at h
  exact_mod_cast h

lemma rel_pair_front {t f g k : ℕ} (hf : 1<f) (hg : 0<g) (hk : t=3^k) (w : ℕ) :
    RelUnit 3 1 (F (t*g) f * ↑((f-1)*w:ℕ))
      (F (g-1) ((f-2)/t+1) * ((g:ℤ)*w) * (-(t:ℤ))) := by
  have h := (rel_front Nat.prime_three hg (by simp : 3^0 ∣ g) hf k).scale (w:ℤ)
  rw [← hk,mul_comm g t,Nat.cast_mul] at h
  rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤f),Nat.cast_one,← mul_assoc]
  convert! h using 1
  ring

lemma rel_pair_rear {t M k : ℕ} (hk : t=3^k) (w : ℕ) :
    RelUnit 3 1 (-F M t * ↑((M+1)*w:ℕ))
      (↑(((M+1)/t)*w:ℕ) * (-(t:ℤ))) := by
  have h := (rel_rear Nat.prime_three (by decide) (by decide : 0<1) (by simp : 3^0 ∣ 1) M k).scale (-(w:ℤ))
  rw [← hk,one_mul,show F ((M+1)/t) (1+1) = -↑((M+1)/t:ℕ) by simp [F]] at h
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  convert! h using 1 <;> ring


def tripleRel (X Y Z : ℕ) : Prop :=
  ∀ m : ℕ, 3^m ∣ X → 3^m ∣ Y → 3^m ∣ Z → 3^(m+1) ∣ X+Y+Z

def middleTest (p q J : ℕ) : Prop :=
  tripleRel (2*q*(q-1)*(p*q+1)) (p*(p-1)^2*(p-2)*(p*q+1)) (2*(p-1)*(q-1)*J)

lemma rel_middle_shift {p q t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hpt : p<t)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t) :
    F (p-1) ((q-2)/t+1) * 2 = ↑((p-1)*(p-2):ℕ) := by
  have h : (q-2)/t=p-3 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,mul_comm p];omega
    rw [add_mul,one_mul,Nat.sub_mul,mul_comm p];omega
  have he : Even (p-3) := by obtain ⟨u,hu⟩ := ho;exact ⟨u-1,by omega⟩
  rw [h,F,Nat.add_sub_cancel,he.neg_one_pow,one_mul,← show p-1-2=p-3 by omega,
    Nat.choose_symm (by omega : 2 ≤ p-1)]
  exact_mod_cast (show (p-1).choose 2*2=(p-1)*(p-2) by
    rw [show 2=1+1 by rfl,Nat.choose_succ_right_eq,Nat.choose_one_right,show p-1-1=p-2 by omega])

theorem rel_middle {p q t k : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (ht : t=3^(k+1)) (hpt : p<t) (htq : t<q)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t) (he : a (3^k*(p*q))=1) :
    middleTest p q ((p*q+1)/t) := by
  let W := 2*(p-1)*(q-1)*(p*q+1)
  have h := semi_variable (k:=k) hp hq (by omega) (by omega) (by omega)
  rw [← ht,he,sub_self,G_F hp.one_lt (by nlinarith),G_F hq.one_lt (by omega),
    G_swap t,G_F (by omega : 1<t) (by nlinarith)] at h
  intro m hx hy hz
  refine rel_pair_sum (by omega : 0<t) (A:=F (t*q) p) (B:=F (t*p) q) (C:=-F (p*q) t)
    (u:=W) (v:=W) (w:=W) ?_ ?_ ?_ ?_ hx hy hz _ ht
  · have h1 := rel_pair_front hp.one_lt hq.pos ht (2*(q-1)*(p*q+1))
    rw [Nat.div_eq_of_lt (by omega : p-2<t),show F (q-1) (0+1)=1 by simp [F],one_mul] at h1
    convert! h1 using 1
    · unfold W;ring_nf
    push_cast;ring
  · have h2 := rel_pair_front hq.one_lt hp.pos ht (2*(p-1)*(p*q+1))
    have ha := rel_middle_shift hp5 (hp.odd_of_ne_two (by omega)) hpt hl hu
    convert! h2 using 1
    · unfold W;ring_nf
    push_cast at ha ⊢
    linear_combination (t:ℤ)*p*↑(p-1:ℕ)*((p:ℤ)*q+1)*ha
  · have h3 := rel_pair_rear (M:=p*q) ht (2*(p-1)*(q-1))
    convert! h3 using 1
    · unfold W;ring_nf
    push_cast;ring
  rw [← add_mul,← add_mul,← h,zero_mul]


def fiveMod (q t l : ℕ) : ℤ :=
  lucasG l (t*q) 5 + lucasG l (t*5) q + lucasG l t (5*q)

def fiveCheck (q t : ℕ) : Bool :=
  fiveMod q t 31 % 31 != 0 || fiveMod q t 29 % 29 != 0 ||
  fiveMod q t 23 % 23 != 0 || fiveMod q t 19 % 19 != 0

set_option maxRecDepth 13000 in
set_option maxHeartbeats 8000000 in
lemma fiveCheck_all : ∀ i : Fin 1667, ∀ a : Fin 2, ∀ b : Fin 7,
    let q := 6*i.val+4*a.val+1
    let t := 3^(b.val+2)
    5<q → q<5*t → t<5*q → min q t<2000 → fiveCheck q t=true := by
  decide +kernel

lemma fiveCheck_large {k q t : ℕ} (hq : q.Prime) (h5 : 5<q) (ht : t=3^(k+1)) (hk : 1 ≤ k)
    (hl : q<5*t) (hu : t<5*q) (he : a (3^k*(5*q))=1) : 2000 ≤ min q t := by
  by_contra! h
  have hq' : q<10000 := by omega
  have ht' : t<10000 := by omega
  have hk' : k<8 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 9 ≤ k+1)
    omega
  have h2 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3 : ¬3 ∣ q := by intro h;have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega
  obtain ⟨a,ha,ha'⟩ : ∃ a : ℕ, a<2 ∧ 6*(q/6)+4*a+1=q := by
    by_cases h' : q%6=1
    · exact ⟨0,by decide,by omega⟩
    exact ⟨1,by decide,by omega⟩
  have hx := fiveCheck_all ⟨q/6,by omega⟩ ⟨a,ha⟩ ⟨k-1,by omega⟩
  dsimp only at hx
  rw [ha',show k-1+2=k+1 by omega,← ht] at hx
  specialize hx h5 hl hu h
  have hv := semi_variable (k:=k) (by decide : Nat.Prime 5) hq (by decide) (by omega) h5
  rw [he,sub_self,← ht] at hv
  have hmod {l : ℕ} (hh : l.Prime) : fiveMod q t l % (l:ℤ)=0 := by
    have hd := ((lucasG_mod hh (t*q) 5).add (lucasG_mod hh (t*5) q)).add (lucasG_mod hh t (5*q))
    rw [← hv] at hd
    simpa only [fiveMod,Int.ModEq,Int.zero_emod] using hd.symm
  have h31 := hmod (by decide : Nat.Prime 31)
  have h29 := hmod (by decide : Nat.Prime 29)
  have h23 := hmod (by decide : Nat.Prime 23)
  have h19 := hmod (by decide : Nat.Prime 19)
  push_cast at h31 h29 h23 h19
  rw [fiveCheck,h31,h29,h23,h19] at hx
  contradiction


lemma five_residue {t b j q m : ℕ} {Y Z : ℤ} (h5 : 5<q) (ht : t=3^(b+j)) (hb : 3<3^b)
    (hy : F (3^j*5-1) ((q-2)/3^b+1)=Y) (hz : F ((5*q+1)/3^b) (3^j*1+1) = -Z)
    (he : F (t*q) 5+F (t*5) q-F (5*q) t=0)
    (h1 : (3:ℤ)^m ∣ (q:ℤ)*(q-1)*(5*q+1))
    (h2 : (3:ℤ)^m ∣ Y*20*(5*q+1))
    (h3 : (3:ℤ)^m ∣ Z*4*(q-1)) :
    (3:ℤ)^(j+1+m) ∣ (q:ℤ)*(q-1)*(5*q+1)+Y*20*(5*q+1)+Z*4*(q-1) := by
  let W := 4*(q-1)*(5*q+1)
  have hx : frontBlock b j W 5 q = (q:ℤ)*(q-1)*(5*q+1) := by
    rw [frontBlock,if_neg (by decide : (5:ℕ)≠1),Nat.div_eq_of_lt (by omega : 5-2<3^b),
      show F (3^j*q-1) (0+1)=1 by simp [F],show W/(5-1)=(q-1)*(5*q+1) by
        dsimp [W];rw [mul_assoc];exact Nat.mul_div_cancel_left _ (by decide)]
    push_cast [Nat.cast_sub (by omega : 1≤q)]
    ring
  have hy' : frontBlock b j W q 5 = Y*20*(5*q+1) := by
    rw [frontBlock,if_neg (by omega : q≠1),hy,show W/(q-1)=4*(5*q+1) by
      dsimp [W];rw [mul_assoc,mul_left_comm];exact Nat.mul_div_cancel_left _ (by omega)]
    push_cast;ring
  have hz' : rearBlock b j W (5*q) 1 = -(Z*4*(q-1)) := by
    rw [rearBlock,if_neg (by omega : 5*q≠1),hz,show W/(5*q+1)=4*(q-1) from
      Nat.mul_div_cancel _ (by omega)]
    push_cast [Nat.cast_sub (by omega : 1≤q)]
    ring
  have ha := rel_front_block (W:=W) ht (by decide : 1<5) (by omega : 0<q)
    (dvd_mul_of_dvd_left (dvd_mul_right 4 _) _)
  have hb' := rel_front_block (W:=W) ht (by omega : 1<q) (by decide : 0<5)
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hc := rel_rear_block (W:=W) ht (by omega : 1<5*q) (by decide : 0<1) (dvd_mul_left _ _)
  rw [hx] at ha
  rw [hy'] at hb'
  rw [hz',mul_one] at hc
  have hr := ((rel_mod_scale ht ha h1).add (rel_mod_scale ht hb' h2)).sub
    (rel_mod_scale ht hc (dvd_neg.mpr h3))
  rw [← add_mul,← sub_mul,he,zero_mul,← add_mul,← sub_mul,sub_neg_eq_add,
    Int.modEq_iff_dvd,sub_zero,mul_neg,dvd_neg,mul_comm _ (t:ℤ),
    mul_dvd_mul_iff_left (by rw [ht];positivity : (t:ℤ)≠0)] at hr
  exact hr


def fiveR (j : ℕ) (Y Z q : ℤ) : Prop :=
  ∀ m : Fin 3, (3:ℤ)^m.val ∣ q*(q-1)*(5*q+1) →
    (3:ℤ)^m.val ∣ Y*20*(5*q+1) → (3:ℤ)^m.val ∣ Z*4*(q-1) →
    (3:ℤ)^(j+1+m.val) ∣ q*(q-1)*(5*q+1)+Y*20*(5*q+1)+Z*4*(q-1)

lemma fiveR_test : ∀ a : Fin 81, ¬3 ∣ a.val →
    ¬fiveR 0 1 2 a.val ∧ ¬fiveR 1 (-3432) 7140 a.val ∧ ¬fiveR 1 (-3432) 7770 a.val := by
  unfold fiveR
  decide +kernel

lemma fiveR_reduce {q j : ℕ} {Y Z : ℤ} (hj : j ≤ 1) (h : fiveR j Y Z q) :
    fiveR j Y Z ↑(q%81) := by
  have he : (q:ℤ) ≡ ↑(q%81) [ZMOD (3:ℤ)^4] := by
    norm_num [Int.ModEq,Int.natCast_emod]
  have h1 := (he.mul (he.sub_right 1)).mul ((he.mul_left 5).add_right 1)
  have h2 := ((he.mul_left 5).add_right 1).mul_left (Y*20)
  have h3 := (he.sub_right 1).mul_left (Z*4)
  intro m hx hy hz
  have hd := pow_dvd_pow (3:ℤ) (show m.val ≤ 4 by omega)
  have hh := h m ((h1.of_dvd hd).dvd_iff.mpr hx) ((h2.of_dvd hd).dvd_iff.mpr hy)
    ((h3.of_dvd hd).dvd_iff.mpr hz)
  exact ((((h1.add h2).add h3).of_dvd (pow_dvd_pow _ (by omega : j+1+m.val≤4))).dvd_iff).mp hh


lemma five_mod_end {q t k : ℕ} (h5 : 5<q) (h3 : ¬3 ∣ q) (ht : t=3^(k+1))
    (hbig : 2000 ≤ min q t)
    (hl : 12*min q t<5*max q t) (hu : 2*max q t<5*min q t)
    (he : F (t*q) 5+F (t*5) q-F (5*q) t=0) : False := by
  obtain ⟨h0,h1,h2⟩ := fiveR_test ⟨q%81,by omega⟩ (by dsimp;omega)
  have hk : 3<3^k := by rw [pow_succ] at ht;omega
  by_cases h : q<t
  · have hy : (q-2)/3^(k+1)=0 := Nat.div_eq_of_lt (by omega)
    have hz : (5*q+1)/3^(k+1)=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    apply h0
    apply fiveR_reduce (by decide)
    intro m hx hy' hz'
    exact five_residue (b:=k+1) (j:=0) h5 ht (by omega)
      (by rw [hy];decide +kernel) (by rw [hz];decide +kernel) he hx hy' hz'
  rw [pow_succ] at ht
  have hy : (q-2)/3^k=7 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hz : (5*q+1)/3^k=36 ∨ (5*q+1)/3^k=37 := by
    have h36 := (Nat.le_div_iff_mul_le (by omega : 0<3^k)).mpr (by omega : 36*3^k ≤ 5*q+1)
    have h38 := (Nat.div_lt_iff_lt_mul (by omega : 0<3^k)).mpr (by omega : 5*q+1 < 38*3^k)
    omega
  rw [← pow_succ] at ht
  rcases hz with hz|hz
  · apply h1
    apply fiveR_reduce (by decide)
    intro m hx hy' hz'
    exact five_residue (b:=k) (j:=1) h5 ht hk
      (by rw [hy];decide +kernel) (by rw [hz];decide +kernel) he hx hy' hz'
  apply h2
  apply fiveR_reduce (by decide)
  intro m hx hy' hz'
  exact five_residue (b:=k) (j:=1) h5 ht hk
    (by rw [hy];decide +kernel) (by rw [hz];decide +kernel) he hx hy' hz'


lemma five_pair_eq {k q t : ℕ} (hq : q.Prime) (h5 : 5<q) (ht : t=3^(k+1)) (hk : 1 ≤ k)
    (he : a (3^k*(5*q))=1) :
    q<5*t ∧ t<5*q ∧ F (t*q) 5+F (t*5) q-F (5*q) t=0 := by
  have hq3 : ¬3 ∣ q := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega)
  have h3 : ¬3 ∣ 5*q := fun h => (Nat.prime_three.dvd_or_dvd h).elim (by decide) hq3
  have ht3 : 3 ∣ t := ht ▸ dvd_pow_self _ (by omega)
  have h9 : 9 ≤ t := by rw [ht];exact Nat.pow_le_pow_right (by decide : 0<3) (by omega : 2 ≤ k+1)
  have ho := hq.odd_of_ne_two (by omega)
  have ht' : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have hq' : q<5*t := by
    by_contra! h
    have hh : 5*t ≠ q := fun h' => hq3 (by rw [← h'];exact dvd_mul_of_dvd_right ht3 _)
    have hh' : 3^(k+1)*5<q := by rw [← ht,mul_comm];omega
    have := larger_minFac hq (by decide : 1<5) (by decide) (by decide) hh' he
    rw [(by decide : Nat.Prime 5).minFac_eq,← ht] at this
    omega
  have hl : t<5*q := by
    by_contra! h
    have hh : t ≠ 5*q := fun h' => h3 (h' ▸ ht3)
    exact high_odd (by omega : 1<5*q) h3 ((by decide : Odd 5).mul ho)
      (by rw [← ht];omega : 5*q < 3^(k+1)) he
  refine ⟨hq',hl,?_⟩
  have hs := semi_variable (k:=k) (by decide : Nat.Prime 5) hq (by decide) (by omega) h5
  rw [← ht,he,sub_self,G_F (by decide : 1<5) (by nlinarith),
    G_F hq.one_lt (odd_step ho (ht'.mul (by decide)) (by omega)),G_swap t,
    G_F (by omega : 1<t) (odd_step ht' ((by decide : Odd 5).mul ho) hl)] at hs
  omega


def fiveA (x y : ℕ) := (5*y).choose (x-1)

lemma five_error {x y : ℕ} (hx : 2000 ≤ x) (hl : x≤y) (hu : y<5*x) :
    100*(x*y).choose 4 < fiveA x y := by
  have hh {n : ℕ} (hn : 2000 ≤ n) : 100*(5*n^2)^4 < 5^(n-1) := by
    induction n,hn using Nat.le_induction with
    | base => decide +kernel
    | succ n hn ih =>
      rw [show n+1-1=n-1+1 by omega,pow_succ]
      apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0<5))
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hn
      ring_nf
      gcongr <;> omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 100 ((Nat.choose_le_pow _ _).trans
    (Nat.pow_le_pow_left (by nlinarith : x*y≤5*x^2) _))) ((hh hx).trans_le ?_)
  unfold fiveA
  simpa using (bin_lower_nat (n:=5*y) (k:=x-1) (a:=5) (b:=1) (by omega))

lemma five_step {x y : ℕ} (hx : 2000 ≤ x) (hl : x≤y) (hu : 5*y ≤ 6*x) :
    51*fiveA (y+1) x * fiveA x y ≥ 52*fiveA y x * fiveA x (y+1) := by
  have h := binom_iter_hi (n:=5*y) (k:=x-1) (x:=4) (y:=5) (by omega) 5 (by intro i hi;omega)
  have h1 : 4^5*fiveA x (y+1) ≤ 5^5*fiveA x y := by
    unfold fiveA;rw [mul_add,mul_one];exact h
  have h2 : fiveA (y+1) x*y=fiveA y x*(5*x-y+1) := by
    have h' := Nat.choose_succ_right_eq (5*x) (y-1)
    rw [show 5*x-(y-1)=5*x-y+1 by omega,show y-1+1=y by omega] at h'
    simpa only [fiveA,Nat.add_sub_cancel] using h'
  apply (Nat.mul_le_mul_left_iff (by omega : 0 < 4^5*y)).mp
  calc
    _ = 52*y*fiveA y x*(4^5*fiveA x (y+1)) := by ring
    _ ≤ 52*y*fiveA y x*(5^5*fiveA x y) := Nat.mul_le_mul_left _ h1
    _ = (52*y*5^5)*(fiveA y x*fiveA x y) := by ring
    _ ≤ (51*4^5*(5*x-y+1))*(fiveA y x*fiveA x y) := by exact Nat.mul_le_mul_right _ (by omega)
    _ = _ := by
      rw [show 4^5*y*(51*fiveA (y+1) x*fiveA x y) =
        51*4^5*(fiveA (y+1) x*y)*fiveA x y by ring,h2];ring

lemma five_early {x y : ℕ} (hx : 2000 ≤ x) (hl : x<y) (hu : 5*y ≤ 6*x) :
    51*fiveA y x ≥ 52*fiveA x y := by
  induction y,hl using Nat.le_induction with
  | base =>
    have h := five_step hx le_rfl (by omega)
    rw [mul_right_comm 52] at h
    exact (Nat.mul_le_mul_right_iff (show 0 < fiveA x x from Nat.choose_pos (by omega))).mp h
  | succ y hl ih =>
    have h := five_step hx (by omega : x≤y) (by omega)
    have hi : fiveA x y ≤ fiveA y x := by have := ih (by omega);omega
    rw [mul_right_comm 52] at h
    apply (Nat.mul_le_mul_right_iff (show 0 < fiveA x y from Nat.choose_pos (by omega))).mp
    exact (Nat.mul_le_mul_left _ hi).trans h


lemma five_upper {n p k d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (he : k*d = a*p) (hk : k ≤ n) (hn : n*d ≤ (a+b)*p)
    (hh : ((a+b)^(a+b))^2 ≤ c^d * (a^a*b^b)^2) : (n.choose k)^2 ≤ c^p := by
  have ht := Nat.pow_le_pow_left (wt_upper a b hk) d
  rw [mul_pow, mul_pow, ← pow_mul a, ← pow_mul b, ← pow_mul (a+b), he] at ht
  let r := (a+b)*p - n*d
  have hr : n*d+r = (a+b)*p := by unfold r; omega
  have hr' : (n-k)*d+r=b*p := by rw [Nat.sub_mul, he]; rw [add_mul] at hr; have := Nat.mul_le_mul_right d hk; omega
  have hi := Nat.mul_le_mul ht (Nat.pow_le_pow_left (show b ≤ a+b by omega) r)
  rw [mul_assoc (_ * _) (b^_), ← pow_add, hr', ← pow_add, hr] at hi
  have hu := Nat.pow_le_pow_left hh p
  rw [mul_pow,← pow_mul _ d p,mul_comm d p,pow_mul c] at hu
  rw [← pow_mul _ 2 p,← pow_mul _ 2 p,mul_comm 2 p,pow_mul _ p 2,pow_mul _ p 2,
    mul_pow _ _ p,← pow_mul _ (a+b) p,← pow_mul _ a p,← pow_mul _ b p] at hu
  have hf := (Nat.pow_le_pow_left hi 2).trans hu
  rw [mul_assoc,mul_pow,← pow_mul _ d 2,mul_comm d 2,pow_mul _ 2] at hf
  exact (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.mul_le_mul_right_iff (by positivity : 0 < (a^(a*p)*b^(b*p))^2)).mp hf)


lemma five_high {x y : ℕ} (hx : 2000 ≤ x) (hy : 5*x ≤ 2*y) (ho : Odd x) :
    2*fiveA y x < fiveA x y := by
  obtain ⟨s,rfl⟩ := ho
  have hs : 1000 ≤ s := by omega
  have h := weight_lower (n:=25*s) (k:=2*s) (a:=2) (b:=23) (d:=1) (c:=1063) (p:=s)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide +kernel)
  have hu : fiveA y (2*s+1) ≤ 32*1024^s := by
    have hh := Nat.choose_le_two_pow (5*(2*s+1)) (y-1)
    rw [show 5*(2*s+1)=5+10*s by omega,pow_add,pow_mul] at hh
    unfold fiveA;rw [show 5*(2*s+1)=5+10*s by omega];exact hh
  have hv : 1063^s ≤ 23*(25*s+1)*fiveA (2*s+1) y := by
    rw [fiveA,Nat.add_sub_cancel]
    exact h.trans (by rw [mul_comm _ 23,mul_assoc 23]; exact
      Nat.mul_le_mul_left 23 (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))))
  have he := exp_poly (a:=1024) (b:=1063) (c:=23*2*32) (k:=25) (by decide : 0<1000)
    (by decide) hs (by decide +kernel) (by decide)
  apply (Nat.mul_lt_mul_left (by omega : 0 < 23*(25*s+1))).mp
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hu)) ?_
  convert! he.trans_le hv using 1
  ring


lemma five_lower {x y d a b L : ℕ} (hx : 2000 ≤ x) (hd : 0<d) (ha : 0<a) (hb : 0<b)
    (hab : a+b=5*d) (hl : a*x<y*d) (hu : 5*y ≤ 12*x)
    (hw : L^d*(a^a*b^b)^2 ≤ ((a+b)^(a+b))^2) :
    L^x ≤ ((a+b)*(5*x)*fiveA y x)^2 := by
  let k := a*x/d
  have hk := Nat.div_mul_le_self (a*x) d
  change k*d ≤ a*x at hk
  have hk' : a*x<(k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  have hky : k<y := (Nat.div_lt_iff_lt_mul hd).mpr hl
  have hkn : k≤5*x-1 := by omega
  have hlo : k*b ≤ (5*x-1-k+1)*a := by
    have hh := congrArg (k*·) hab
    rw [show 5*x-1-k+1=5*x-k by omega,Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith
  have hup : (5*x-1-k)*a ≤ (k+1)*b := by
    have hh := congrArg ((k+1)*·) hab
    rw [show 5*x-1-k=5*x-(k+1) by omega,Nat.sub_mul]
    rw [Nat.sub_le_iff_le_add]
    nlinarith
  have hw' := wt_lower ha hb hkn hlo hup
  have hlt : (5*x-1).choose k ≤ fiveA y x := by
    apply (Nat.choose_le_choose k (by omega : 5*x-1≤5*x)).trans
    have hinc (i : ℕ) (hi : k≤ i) (hi' : i≤y-1) : (5*x).choose k ≤ (5*x).choose i := by
      induction i,hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hinc _ (by omega) le_rfl
  have h1 : (a+b)^(5*x) ≤ (a+b)*(5*x)*fiveA y x*(a^k*b^(5*x-1-k)) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 5*x)] at hw'
    rw [show 5*x=5*x-1+1 by omega,pow_succ']
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 5*x)]
    apply (Nat.mul_le_mul_left _ hw').trans
    convert! Nat.mul_le_mul_left ((a+b)*(5*x)*a^k*b^(5*x-1-k)) hlt using 1 <;> ring
  have ht : (5*x-1-k)*d ≤ b*x := by
    rw [show 5*x-1-k=5*x-(k+1) by omega,Nat.sub_mul]
    rw [Nat.sub_le_iff_le_add]
    nlinarith [congrArg (· * x) hab]
  have h2 := Nat.pow_le_pow_left h1 d
  rw [mul_pow,mul_pow (a^k),← pow_mul,← pow_mul,← pow_mul,show 5*x*d=(a+b)*x by rw [hab];ring,
    pow_mul (a+b)] at h2
  have h3 : ((a+b)^(a+b))^x ≤ ((a+b)*(5*x)*fiveA y x)^d*(a^a*b^b)^x := by
    refine h2.trans ?_
    rw [mul_pow (a^a),← pow_mul a a x,← pow_mul b b x]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right ha hk) (Nat.pow_le_pow_right hb ht))
  let s := (a+b)*(5*x)*fiveA y x
  let z := a^a*b^b
  have h4 : (L^x)^d*(z^x)^2 ≤ (s^2)^d*(z^x)^2 := calc
    _ = (L^d*z^2)^x := by rw [mul_pow (L^d),← pow_mul L x d,← pow_mul z x 2,← pow_mul L d x,← pow_mul z 2 x,mul_comm d x,mul_comm 2 x]
    _ ≤ (((a+b)^(a+b))^2)^x := Nat.pow_le_pow_left hw _
    _ = (((a+b)^(a+b))^x)^2 := by rw [← pow_mul _ 2 x,mul_comm 2 x,pow_mul _ x 2]
    _ ≤ (s^d*z^x)^2 := Nat.pow_le_pow_left h3 2
    _ = _ := by rw [mul_pow,← pow_mul _ d 2,mul_comm d 2,pow_mul _ 2 d]
  exact (Nat.pow_le_pow_iff_left hd.ne').mp
    ((Nat.mul_le_mul_right_iff (by dsimp [z];positivity : 0<(z^x)^2)).mp h4)


lemma five_exp {u l c x : ℕ} (hx : 2000 ≤ x)
    (h0 : (c*2000)^2*u^2000 < l^2000) (h1 : 2001^2*u ≤ 2000^2*l) :
    (c*x)^2*u^x < l^x := by
  induction x,hx using Nat.le_induction with
  | base => exact h0
  | succ x hx ih =>
    have hl : 0<l := Nat.pos_of_ne_zero fun h => by
      rw [h,zero_pow (by omega : x≠0)] at ih;exact Nat.not_lt_zero _ ih
    have h : (x+1)^2*u ≤ x^2*l := by
      apply (Nat.mul_le_mul_left_iff (by decide : 0<2000^2)).mp
      have ht := Nat.pow_le_pow_left (show 2000*(x+1)≤2001*x by omega) 2
      rw [mul_pow,mul_pow] at ht
      calc
        _ = 2000^2*(x+1)^2*u := by ring
        _ ≤ 2001^2*x^2*u := Nat.mul_le_mul_right _ ht
        _ = x^2*(2001^2*u) := by ring
        _ ≤ x^2*(2000^2*l) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    rw [pow_succ u,pow_succ l]
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right ih hl)
    convert! Nat.mul_le_mul_left (c^2*u^x) h using 1 <;> ring

lemma five_range {x y d a b e f L U : ℕ} (hx : 2000 ≤ x) (hxy : x<y) (hu : 5*y ≤ 12*x)
    (hd : 0<d) (ha : 0<a) (hb : 0<b) (he : 0<e) (hf : 0<f)
    (hab : a+b=5*d) (hl : a*x<y*d) (hr : 5*y*e ≤ (e+f)*x)
    (hw : L^d*(a^a*b^b)^2 ≤ ((a+b)^(a+b))^2)
    (hw' : ((e+f)^(e+f))^2 ≤ U^e*(e^e*f^f)^2)
    (h0 : (50*d*2000)^2*U^2000 < L^2000) (h1 : 2001^2*U ≤ 2000^2*L) :
    2*fiveA x y < fiveA y x := by
  have h2 := five_lower hx hd ha hb hab hl hu hw
  have h3 := five_upper he he hf (mul_comm x e) (by omega : x ≤ 5*y) hr hw'
  have hv : (fiveA x y)^2 ≤ U^x := by
    have h4 := choose_prev_upper (c:=1) (by omega : 0<x) (by omega : x≤5*y) (by omega)
    rw [one_mul] at h4
    exact (Nat.pow_le_pow_left h4 _).trans h3
  have hh := five_exp hx h0 h1
  apply (Nat.mul_lt_mul_left (by positivity : 0<(a+b)*(5*x))).mp
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  refine lt_of_le_of_lt ?_ (hh.trans_le h2)
  rw [hab]
  convert! Nat.mul_le_mul_left ((50*d*x)^2) hv using 1
  ring


set_option maxHeartbeats 4000000 in
lemma five_intervals {x y : ℕ} (hx : 2000 ≤ x) (hxy : x<y) (hl : 6*x<5*y) (hu : 5*y ≤ 12*x) :
    2*fiveA x y < fiveA y x := by
  by_cases h0 : 17*y ≤ 21*x
  · exact five_range (d:=5) (a:=6) (b:=19) (e:=17) (f:=88) (L:=247) (U:=238)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h1 : 17*y ≤ 22*x
  · exact five_range (d:=17) (a:=21) (b:=64) (e:=17) (f:=93) (L:=267) (U:=263)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h2 : 19*y ≤ 26*x
  · exact five_range (d:=17) (a:=22) (b:=63) (e:=19) (f:=111) (L:=304) (U:=297)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h3 : 17*y ≤ 25*x
  · exact five_range (d:=19) (a:=26) (b:=69) (e:=17) (f:=108) (L:=353) (U:=347)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h4 : 5*y ≤ 8*x
  · exact five_range (d:=17) (a:=25) (b:=60) (e:=1) (f:=7) (L:=427) (U:=416)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h5 : 9*y ≤ 16*x
  · exact five_range (d:=5) (a:=8) (b:=17) (e:=9) (f:=71) (L:=527) (U:=520)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h6 : 20*y ≤ 39*x
  · exact five_range (d:=9) (a:=16) (b:=29) (e:=4) (f:=35) (L:=670) (U:=632)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h7 : 6*y ≤ 13*x
  · exact five_range (d:=20) (a:=39) (b:=61) (e:=6) (f:=59) (L:=802) (U:=789)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  by_cases h8 : 3*y ≤ 7*x
  · exact five_range (d:=6) (a:=13) (b:=17) (e:=3) (f:=32) (L:=936) (U:=921)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  exact five_range (d:=3) (a:=7) (b:=8) (e:=1) (f:=11) (L:=1001) (U:=977)
      hx hxy hu (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by omega) (by omega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)


lemma five_arch {x y : ℕ} (hx : 2000 ≤ x) (hxy : x<y) (hy : y<5*x) (ho : Odd x)
    (he : fiveA x y = fiveA y x + (x*y).choose 4 ∨ fiveA y x = fiveA x y + (x*y).choose 4) :
    12*x<5*y ∧ 2*y<5*x := by
  have hh := five_error hx hxy.le hy
  constructor
  · by_contra! h
    by_cases h1 : 5*y ≤ 6*x
    · have := five_early hx hxy h1
      omega
    have := five_intervals hx hxy (by omega) h
    omega
  by_contra! h
  have := five_high hx h ho
  omega


theorem five_times_prime {q : ℕ} (hq : q.Prime) (h5 : 5<q) (k : ℕ) :
    a (3^k*(5*q)) ≠ 1 := by
  intro he
  by_cases hk : k=0
  · exact semiprime (by decide : Nat.Prime 5) hq (by decide) (by omega) h5 (by simpa [hk] using he)
  let t := 3^(k+1)
  have h3 : ¬3 ∣ q := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h;omega)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hn : q ≠ t := fun h => h3 (h ▸ ht3)
  obtain ⟨hq',ht',he'⟩ := five_pair_eq hq h5 (rfl : t=3^(k+1)) (by omega) he
  have hb := fiveCheck_large hq h5 (rfl : t=3^(k+1)) (by omega) hq' ht' he
  have ho := hq.odd_of_ne_two (by omega)
  have ho' : Odd t := (by decide : Odd 3).pow
  have heq := he'
  rw [F_odd _ (by decide : Odd 5),F_odd _ ho,F_odd _ ho',sub_eq_zero,← Nat.cast_add,
    Nat.cast_inj,mul_comm t 5,add_comm] at heq
  have hs : 12*min q t<5*max q t ∧ 2*max q t<5*min q t := by
    rcases lt_or_gt_of_ne hn with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      rw [min_eq_left h.le] at hb
      exact five_arch hb h ht' ho (.inr (by rw [mul_comm q t];exact heq.symm))
    rw [min_eq_right h.le,max_eq_left h.le]
    rw [min_eq_right h.le] at hb
    exact five_arch hb h hq' ho' (.inl heq.symm)
  exact five_mod_end h5 h3 rfl hb hs.1 hs.2 he'


lemma mag_four {P j : ℕ} (hj : 0 < j) (h : 18*(j+1)^2 ≤ P) :
    4*mag P j ≤ mag P (j+1) := by
  let n := P/(j+1)
  let m := P/j
  have hn : 18*(j+1) ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < j+1)).mpr (by nlinarith)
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
  change 4*m.choose (j-1) ≤ n.choose j
  apply (Nat.mul_le_mul_right_iff hj).mp
  rw [he]
  nlinarith [Nat.mul_le_mul_right j hx,
    Nat.mul_le_mul_left (n.choose (j-1)) (by omega : 17*j ≤ n-(j-1))]

lemma mag_total_four {P d : ℕ} (hd : 0 < d) (h : 18*d^2 ≤ P) :
    2*(∑ i ∈ Ico 1 d, mag P i) < mag P d := by
  induction d, hd using Nat.le_induction with
  | base => simp [mag]
  | succ d hd ih =>
    have hh := ih (by nlinarith)
    have h' := mag_four hd h
    rw [sum_Ico_succ_top (show 1 ≤ d from hd)]
    omega




lemma mag_asc {a b P : ℕ} (ha : 0 < a) (hab : a < b) (hb : 18*b^2 ≤ P) :
    mag P a < mag P b := by
  have h := single_le_sum (f:=mag P) (fun i _ => Nat.zero_le _) (show a ∈ Ico 1 b from mem_Ico.mpr ⟨ha,hab⟩)
  have h' := mag_total_four (by omega : 0 < b) hb
  omega

lemma mag_leader {α : Type*} [DecidableEq α] {P : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) (hne : S.Nonempty) (hinj : Set.InjOn z ↑S)
    (hpos : ∀ i ∈ S, 0 < z i ∧ z i ≤ P ∧ 0 < |w i|)
    (hmag : ∀ i ∈ S, 18*(z i)^2 ≤ P → |w i| = (mag P (z i) : ℤ))
    (he : ∑ i ∈ S, w i = 0) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ P < 18*(max (z i) (z j))^2 ∧
      |w j| ≤ |w i| ∧ |w i| ≤ 2*P*|w j| := by
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun i => |w i|) hne
  obtain ⟨hip,hiz,hwi⟩ := hpos i hi
  have hp : 0 < (P:ℤ) := by omega
  let T := (S.erase i).filter (fun j => 18*(max (z i) (z j))^2 ≤ P)
  have hsmall : 2*(∑ j ∈ T, |w j|) ≤ |w i| := by
    by_cases ht : 18*(z i)^2 ≤ P
    · have ht' (j : α) (hj : j ∈ T) : 18*(z j)^2 ≤ P :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)).trans (mem_filter.mp hj).2
      have hs : T.image z ⊆ Ico 1 (z i) := by
        intro a ha
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
        obtain ⟨hji,hj'⟩ := mem_erase.mp (mem_filter.mp hj).1
        refine mem_Ico.mpr ⟨(hpos j hj').1,?_⟩
        by_contra! hn
        have h := mag_asc hip (hn.lt_of_ne (fun h => hji (hinj hi hj' h).symm)) (ht' j hj)
        have h' := hm j hj'
        rw [hmag i hi ht,hmag j hj' (ht' j hj)] at h'
        omega
      have h1 := sum_le_sum_of_subset_of_nonneg (f:=mag P) hs (fun _ _ _ => Nat.zero_le _)
      rw [sum_image (hinj.mono (show (T:Set α) ⊆ ↑S from fun _ h => mem_of_mem_erase (mem_filter.mp h).1))] at h1
      have h2 := mag_total_four hip ht
      rw [hmag i hi ht,sum_congr (s₂:=T) (g:=fun j => (mag P (z j):ℤ)) rfl
        (fun j hj => hmag j (mem_of_mem_erase (mem_filter.mp hj).1) (ht' j hj)),← Nat.cast_sum]
      omega
    have ht' : T=∅ := eq_empty_of_forall_notMem fun j hj => ht
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)).trans (mem_filter.mp hj).2)
    rw [ht',sum_empty];omega
  by_contra! hn
  have hall (j : α) (hj : j ∈ S.erase i) :
      2*(P:ℤ)*|w j| ≤ 2*P*(if 18*(max (z i) (z j))^2 ≤ P then |w j| else 0) + (|w i|-1) := by
    obtain ⟨hne',hj'⟩ := mem_erase.mp hj
    split
    · omega
    next h =>
      have hh := hn i hi j hj' (Ne.symm hne') (by omega) (hm j hj')
      rw [mul_zero];omega
  have hcard : (↑(S.erase i).card:ℤ) ≤ P := by
    have h1 : (S.erase i).image z ⊆ Icc 1 P := by
      intro a ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
      have h := hpos j (mem_of_mem_erase hj)
      exact mem_Icc.mpr ⟨h.1,h.2.1⟩
    have h := card_le_card h1
    rw [card_image_of_injOn (hinj.mono (erase_subset i S)),Nat.card_Icc] at h
    omega
  have hsum := sum_le_sum hall
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hsum
  have ha := abs_sum_le_sum_abs w (S.erase i)
  have hh := sum_erase_add S w hi
  rw [he] at hh
  rw [eq_neg_of_add_eq_zero_left hh,abs_neg] at ha
  change 2*(P:ℤ)*_ ≤ 2*P*(∑ j ∈ T,|w j|) + _ at hsum
  nlinarith [mul_le_mul_of_nonneg_left hsmall hp.le,mul_le_mul_of_nonneg_left ha hp.le,
    mul_le_mul_of_nonneg_right hcard (show 0 ≤ |w i|-1 by omega)]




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

def magClose (P a b : ℕ) : Prop :=
  0<a ∧ a<b ∧ a ∣ P ∧ b ∣ P ∧ b<P/b ∧ P<18*b^2 ∧
  mag P a ≤ 4*P*mag P b ∧ mag P b ≤ 4*P*mag P a



noncomputable def binEntropy (a b : ℝ) :=
  b*Real.log b - a*Real.log a - (b-a)*Real.log (b-a)

noncomputable def entDiff (g h x y : ℝ) :=
  binEntropy (g*x) (h*y) - binEntropy (g*y) (h*x)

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

noncomputable def entSlope (g h x y : ℝ) :=
  h*(Real.log (h*y) - Real.log (h*y-g*x)) - g*(Real.log (h*x-g*y)-Real.log (g*y))

lemma entDiff_deriv {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y)
    (hgy : g*y < h*x) : HasDerivAt (entDiff g h x) (entSlope g h x y) y := by
  have hy := hx.trans_le hxy
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h' := (mul_le_mul_of_nonneg_left hxy hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy hh.le))
  have h1 := binEntropy_deriv (hasDerivAt_const y (g*x)) ((hasDerivAt_id' y).const_mul h) (mul_pos hg hx) h'
  have h2 := binEntropy_deriv ((hasDerivAt_id' y).const_mul g) (hasDerivAt_const y (h*x)) (mul_pos hg hy) hgy
  simpa only [zero_mul,zero_add,add_zero,mul_one] using! h1.sub h2




noncomputable def entCurve (g h x y : ℝ) :=
  g*(h*x)*((h+g)*(y-x))/(y*(h*x-g*y)*(h*y-g*x))

lemma entSlope_deriv {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y)
    (hgy : g*y < h*x) : HasDerivAt (entSlope g h x) (entCurve g h x y) y := by
  have hy := hx.trans_le hxy
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h1 := sub_pos.mpr ((mul_le_mul_of_nonneg_left hxy hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy hh.le)))
  have h2 := sub_pos.mpr hgy
  have dh := (hasDerivAt_id' y).const_mul h
  have dg := (hasDerivAt_id' y).const_mul g
  have d1 := ((dh.log (mul_pos hh hy).ne').sub ((dh.sub_const (g*x)).log h1.ne')).const_mul h
  have d2 := (((dg.const_sub (h*x)).log h2.ne').sub (dg.log (mul_pos hg hy).ne')).const_mul g
  convert! d1.sub d2 using 1
  unfold entCurve
  field_simp
  ring

lemma entCurve_bound {g h x y Y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x ≤ y)
    (hgy : g*y < h*x) (hyY : y ≤ Y) :
    g*(y-x)/Y^2 ≤ entCurve g h x y := by
  have hy := hx.trans_le hxy
  have hY := hy.trans_le hyY
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h1 := sub_pos.mpr ((mul_le_mul_of_nonneg_left hxy hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy hh.le)))
  have h2 := sub_pos.mpr hgy
  have h3 := sub_nonneg.mpr hxy
  have h4 : y*(h*x-g*y)*(h*y-g*x) ≤ Y*(h*x)*(h*Y) := by
    gcongr <;> nlinarith
  unfold entCurve
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ g*(y-x)*(Y*(h*x)*(h*Y)) := by gcongr
    _ = g*(h*x)*(h*(y-x))*Y^2 := by ring
    _ ≤ _ := by gcongr;linarith




lemma convex_of_slopes {D : Set ℝ} (hc : Convex ℝ D) (f f' f'' : ℝ → ℝ)
    (h1 : ∀ z ∈ D, HasDerivAt f (f' z) z)
    (h2 : ∀ z ∈ D, HasDerivAt f' (f'' z) z) (h3 : ∀ z ∈ D, 0 ≤ f'' z) :
    ConvexOn ℝ D f := by
  have hm : MonotoneOn f' D := monotoneOn_of_deriv_nonneg hc
    (fun z hz => (h2 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h2 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(h2 z (interior_subset hz)).deriv];exact h3 z (interior_subset hz))
  apply MonotoneOn.convexOn_of_deriv hc
    (fun z hz => (h1 z hz).continuousAt.continuousWithinAt)
    (fun z hz => (h1 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
  intro a ha b hb hab
  rw [(h1 a (interior_subset ha)).deriv,(h1 b (interior_subset hb)).deriv]
  exact hm (interior_subset ha) (interior_subset hb) hab

lemma ent_convex {g h x Y : ℝ} (hg : 0 < g) (hx : 0 < x) (hY : g*Y < h*x) :
    ConvexOn ℝ (Set.Icc x Y) (fun z => entDiff g h x z - g*(z-x)^3/(6*Y^2)) := by
  have hgy (z : ℝ) (hz : z ∈ Set.Icc x Y) := (mul_le_mul_of_nonneg_left hz.2 hg.le).trans_lt hY
  apply convex_of_slopes (convex_Icc _ _) _
    (fun z => entSlope g h x z - g*(z-x)^2/(2*Y^2))
    (fun z => entCurve g h x z - g*(z-x)/Y^2)
  · intro z hz
    have dh := (((((hasDerivAt_id' z).sub_const x).pow 3).const_mul g).div_const (6*Y^2))
    convert! (entDiff_deriv hg hx hz.1 (hgy z hz)).sub dh using 1
    simp only [Nat.cast_ofNat];ring
  · intro z hz
    have dh := (((((hasDerivAt_id' z).sub_const x).pow 2).const_mul g).div_const (2*Y^2))
    convert! (entSlope_deriv hg hx hz.1 (hgy z hz)).sub dh using 1
    simp only [Nat.cast_ofNat];ring
  intro z hz
  exact sub_nonneg.mpr (entCurve_bound hg hx hz.1 (hgy z hz) hz.2)




lemma ent_width {g h x u Y L : ℝ} (hg : 0 < g) (hx : 0 < x)
    (hu : x < u) (huY : u ≤ Y) (hY : g*Y < h*x)
    (h1 : -L ≤ entDiff g h x u) (h2 : entDiff g h x Y ≤ L) (hL : 0 ≤ L) :
    g*(u-x)^2*(Y-u) ≤ 12*L*Y^2 := by
  have hxy := hu.trans_le huY
  have hy := hx.trans hxy
  have ha := sub_pos.mpr hu
  have hb := sub_pos.mpr hxy
  have hc := sub_nonneg.mpr huY
  have hs := (ent_convex hg hx hY).secant_mono (Set.left_mem_Icc.mpr hxy.le)
    (show u ∈ Set.Icc x Y from ⟨hu.le,huY⟩) (Set.right_mem_Icc.mpr hxy.le)
    hu.ne' hxy.ne' huY
  rw [show entDiff g h x x=0 by unfold entDiff;ring,sub_self x,zero_pow (by decide : 3 ≠ 0),
    mul_zero,zero_div,sub_zero,sub_zero,sub_zero,div_le_div_iff₀ ha hb] at hs
  have ht : (-L-g*(u-x)^3/(6*Y^2))*(Y-x) ≤ (L-g*(Y-x)^3/(6*Y^2))*(u-x) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub h1 (le_refl _)) hb.le).trans
      (hs.trans (mul_le_mul_of_nonneg_right (sub_le_sub h2 (le_refl _)) ha.le))
  field_simp at ht
  apply (mul_le_mul_iff_left₀ hb).mp
  have he : 0 ≤ g*(u-x)*(Y-u)*(Y-x)^2 := by positivity
  have he' : 0 ≤ 6*L*Y^2*(Y-u) := by positivity
  linear_combination ht + he + he'




lemma ent_log_drop {x y u v : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hu : 0 < u) (hv : 0 < v)
    (hv1 : v ≤ 1) (hne : 0 ≤ x*(1-u)-y*(1-v)) :
    x*Real.log u - y*Real.log v ≤ -(x*(1-u)-y*(1-v)) := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have h2 := Real.log_le_sub_one_of_pos (div_pos one_pos hv)
  rw [Real.log_div hu.ne' hv.ne'] at h1
  rw [Real.log_div one_ne_zero hv.ne',Real.log_one] at h2
  have h3 := add_le_add (mul_le_mul_of_nonneg_left h1 hx.le)
    (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hxy))
  have hh : x*(u/v-1)+(y-x)*(1/v-1) ≤ -(x*(1-u)-y*(1-v)) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hv1 hne]
  linarith

lemma ent_fall {g h x y : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y)
    (hgy : g*y < h*x) (hs : h ≤ 36*g*(y-x)) :
    ∃ d : ℝ, HasDerivAt (fun z => entDiff g z x y) d h ∧ d ≤ -(1/36:ℝ) := by
  have hy := hx.trans hxy
  have hh : 0 < h := pos_of_mul_pos_left ((mul_pos hg hy).trans hgy) hx.le
  have h' := (mul_le_mul_of_nonneg_left hxy.le hg.le).trans_lt
    (hgy.trans_le (mul_le_mul_of_nonneg_left hxy.le hh.le))
  have h1 := binEntropy_deriv (hasDerivAt_const h (g*x)) ((hasDerivAt_id' h).mul_const y) (mul_pos hg hx) h'
  have h2 := binEntropy_deriv (hasDerivAt_const h (g*y)) ((hasDerivAt_id' h).mul_const x) (mul_pos hg hy) hgy
  refine ⟨_,h1.sub h2,?_⟩
  have he : x*(1-(h*x-g*y)/(h*x))-y*(1-(h*y-g*x)/(h*y)) = g*(y-x)/h := by
    field_simp;ring
  have hd : (1:ℝ)/36 ≤ g*(y-x)/h := by rw [div_le_div_iff₀ (by norm_num) hh];linarith
  have hl := ent_log_drop hx hxy.le (div_pos (sub_pos.mpr hgy) (mul_pos hh hx))
    (div_pos (sub_pos.mpr h') (mul_pos hh hy))
    ((div_le_one (mul_pos hh hy)).mpr (by nlinarith)) (by rw [he];linarith)
  rw [he,Real.log_div (sub_pos.mpr hgy).ne' (mul_pos hh hx).ne',
    Real.log_div (sub_pos.mpr h').ne' (mul_pos hh hy).ne'] at hl
  linarith




lemma ent_span {g a b x y L : ℝ} (hg : 0 < g) (hx : 0 < x) (hxy : x < y)
    (hgy : g*y < a*x) (hs : b ≤ 36*g*(y-x)) (hab : a ≤ b)
    (ha : entDiff g a x y ≤ L) (hb : -L ≤ entDiff g b x y) : b ≤ a+72*L := by
  let f := fun z => entDiff g z x y + z*(1/36:ℝ)
  have hd (z : ℝ) (hz : z ∈ Set.Icc a b) : ∃ d, HasDerivAt f d z ∧ d ≤ 0 := by
    obtain ⟨d,h,h'⟩ := ent_fall hg hx hxy
      (hgy.trans_le (mul_le_mul_of_nonneg_right hz.1 hx.le)) (hz.2.trans hs)
    exact ⟨_,h.add ((hasDerivAt_id' z).mul_const _),by linarith⟩
  have hm : AntitoneOn f (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro z hz;obtain ⟨d,h,_⟩ := hd z hz;exact h.continuousAt.continuousWithinAt
    · intro z hz;obtain ⟨d,h,_⟩ := hd z (interior_subset hz)
      exact h.differentiableAt.differentiableWithinAt
    intro z hz
    obtain ⟨d,h,h'⟩ := hd z (interior_subset hz)
    rwa [h.deriv]
  have h := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  unfold f at h
  linarith




lemma ent_rate_log {a b : ℕ} (ha : 0 < a) (hb : a < b) :
    Real.log ↑(rateNum b) - Real.log ↑(rateDen a b) = binEntropy a b := by
  have h : 0 < b-a := by omega
  unfold rateNum rateDen binEntropy
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_sub hb.le]
  ring

lemma ent_rate_cmp {P a b c d : ℕ} (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hd : c < d)
    (hab : P=a*b) (hcd : P=c*d) (hm : mag P a ≤ 4*P*mag P c) :
    binEntropy a b - binEntropy c d ≤ 4*Real.log (2*P:ℝ) := by
  have hp : 0 < P := by rw [hab];exact Nat.mul_pos ha (by omega)
  have h1 := (rate_prev (D:=1) ha hb (by decide) (show b ≤ P from hab.symm ▸ Nat.le_mul_of_pos_left b ha)).2
  have h2 := (rate_prev (D:=1) hc hd (by decide) (show d ≤ P from hcd.symm ▸ Nat.le_mul_of_pos_left d hc)).1
  simp only [scaledC,mul_one,pow_one] at h1 h2
  rw [mag_prod ha hab,mag_prod hc hcd] at hm
  have h3 : rateNum b*rateDen c d ≤ (2*P)^4*rateNum d*rateDen a b := by
    calc
      _ ≤ (P+1)*P*((4*P*d.choose (c-1))*rateDen a b)*rateDen c d :=
        (Nat.mul_le_mul_right _ h1).trans (by gcongr)
      _ = (P+1)*P*(4*P)*(d.choose (c-1)*rateDen c d)*rateDen a b := by ring
      _ ≤ (2*P)*P*(4*P)*(P*rateNum d)*rateDen a b := by gcongr;omega
      _ = 8*P^4*rateNum d*rateDen a b := by ring
      _ ≤ _ := by rw [mul_pow];gcongr;decide
  have h4 := rate_num_pos (by omega : 0 < b)
  have h5 := rate_den_pos ha hb
  have h6 := rate_num_pos (by omega : 0 < d)
  have h7 := rate_den_pos hc hd
  have h := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h3)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  rw [← ent_rate_log ha hb,← ent_rate_log hc hd]
  norm_num at h
  linarith




structure EntPair (N : ℕ) (L : ℝ) (g h x y : ℕ) : Prop where
  gpos : 0 < g
  xpos : 0 < x
  xy : x < y
  low : g*y < h*x
  high : h*x < 18*(g*y)
  bound : g*y*(h*x) ≤ N
  near : |entDiff g h x y| ≤ L

lemma mag_factor {P a b : ℕ} (_hp : 0 < P) (h : magClose P a b) :
    ∃ g h x y : ℕ, P=g*y*(h*x) ∧ a=g*x ∧ b=g*y ∧ 0 < g ∧ 0 < x ∧ x < y := by
  obtain ⟨ha,hab,haP,hbP,_⟩ := h
  let g := Nat.gcd a b
  have hg := Nat.gcd_pos_of_pos_left b ha
  have hx : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx0 : 0 < a/g := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
  have hxy : a/g < b/g := (Nat.mul_lt_mul_left hg).mp (by rwa [hx,hy])
  have hcop : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨v,hv⟩ := hbP
  have hd : a/g ∣ b/g*v := by
    apply (mul_dvd_mul_iff_left hg.ne').mp
    rw [hx,← mul_assoc,hy,← hv];exact haP
  obtain ⟨u,hu⟩ := hcop.dvd_of_dvd_mul_left hd
  exact ⟨g,u,a/g,b/g,by rw [hy,mul_comm u,← hu,← hv],hx.symm,hy.symm,hg,hx0,hxy⟩

lemma EntPair.height {N g h x y : ℕ} {L : ℝ} (e : EntPair N L g h x y) :
    0 < h ∧ g < h ∧ g*y ≤ N ∧ (g*y)^2 ≤ N ∧ h*x ≤ 18*(g*y) ∧ h ≤ 36*g*(y-x) := by
  have lo := e.low
  have hi := e.high
  have hx := e.xpos
  have hg := e.gpos
  have hxy := e.xy
  have h0 : 0 < h := Nat.pos_of_mul_pos_right (lt_trans (Nat.mul_pos hg (hx.trans hxy)) lo)
  have hh : g < h := (Nat.mul_lt_mul_right hx).mp
    ((Nat.mul_lt_mul_of_pos_left hxy hg).trans lo)
  have hz := (Nat.mul_le_mul_left _ lo.le).trans e.bound
  rw [← sq] at hz
  have h1 : x ≤ x*(y-x) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : y-x ≤ x*(y-x) := Nat.le_mul_of_pos_left _ hx
  have h3 := Nat.mul_le_mul_left (18*g) (show y ≤ 2*(x*(y-x)) by omega)
  refine ⟨h0,hh,?_,hz,hi.le,?_⟩
  · exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hz
  apply (Nat.mul_le_mul_right_iff hx).mp
  nlinarith only [h3,hi]

lemma EntPair.h_span {N g a b x y : ℕ} {L : ℝ}
    (e : EntPair N L g a x y) (e' : EntPair N L g b x y) (hab : a ≤ b) :
    (b:ℝ) ≤ a+72*L := by
  have hb : (b:ℝ) ≤ 36*g*((y:ℝ)-x) := by
    have h := e'.height.2.2.2.2.2
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast h
  exact ent_span (by exact_mod_cast e.gpos) (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast e.low) hb (by exact_mod_cast hab) (abs_le.mp e.near).2 (abs_le.mp e'.near).1

lemma EntPair.y_span {R g h x u y : ℕ} {L : ℝ}
    (e : EntPair (R^6) L g h x u) (e' : EntPair (R^6) L g h x y) (huy : u ≤ y)
    (hr : 0 < R) (hu : R^2 ≤ g*(u-x)) :
    (y:ℝ) ≤ u + 12*L*R^2/g := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hl := (abs_nonneg _).trans e.near
  have hw := ent_width hg (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast huy) (by exact_mod_cast e'.low) (abs_le.mp e.near).1 (abs_le.mp e'.near).2 hl
  have hu' : (R:ℝ)^2 ≤ g*((u:ℝ)-x) := by
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast hu
  have hy : (g*(y:ℝ))^2 ≤ (R:ℝ)^6 := by exact_mod_cast e'.height.2.2.2.1
  have h0 : (0:ℝ) ≤ (y:ℝ)-u := by exact_mod_cast sub_nonneg.mpr (show (u:ℝ) ≤ y by exact_mod_cast huy)
  rw [← sub_le_iff_le_add',le_div_iff₀ hg]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(R:ℝ)^4)).mp
  calc
    _ = ((R:ℝ)^2)^2 * (((y:ℝ)-u)*g) := by ring
    _ ≤ (g*((u:ℝ)-x))^2 * (((y:ℝ)-u)*g) := by gcongr
    _ = (g:ℝ)^2 * (g*((u:ℝ)-x)^2*(y-u)) := by ring
    _ ≤ (g:ℝ)^2 * (12*L*y^2) := by gcongr
    _ = 12*L*(g*(y:ℝ))^2 := by ring
    _ ≤ 12*L*R^6 := by gcongr
    _ = _ := by ring




lemma ent_cover {S : Finset ℕ} (I : Finset ℕ) (p : ℕ → ℕ → Prop) (cost : ℕ → ℝ)
    (hc : ∀ n ∈ S, ∃ i ∈ I, p i n)
    (hb : ∀ i ∈ I, ∀ T : Finset ℕ, (∀ n ∈ T, p i n) → (T.card:ℝ) ≤ cost i) :
    (S.card:ℝ) ≤ ∑ i ∈ I, cost i := by
  classical
  let V := fun i => S.filter (p i)
  have hs : S ⊆ I.biUnion V := by
    intro n hn
    obtain ⟨i,hi,h⟩ := hc n hn
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hn,h⟩⟩
  have h := (card_le_card hs).trans (card_biUnion_le)
  apply (Nat.cast_le.mpr h : (S.card:ℝ) ≤ ↑(∑ i ∈ I, (V i).card)).trans
  rw [Nat.cast_sum]
  exact sum_le_sum (fun i hi => hb i hi _ (fun n hn => (mem_filter.mp hn).2))

lemma ent_card_size {S : Finset ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → (j:ℝ) ≤ i+a) :
    (S.card:ℝ) ≤ a+1 := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp;linarith
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image id hne
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image id hne
  have hij : i ≤ j := hmin j hj
  have hsub : S ⊆ Icc i j := fun x hx => mem_Icc.mpr ⟨hmin x hx,hmax x hx⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : S.card + i ≤ j+1 := by omega
  have hc'' : (S.card:ℝ)+i ≤ j+1 := by exact_mod_cast hc'
  linarith [h i hi j hj hij]

lemma ent_card_image {S : Finset ℕ} (p : ℕ → Prop) (f : ℕ → ℕ) (a : ℝ)
    (hc : ∀ n ∈ S, ∃ i, p i ∧ 3*n=f i)
    (hb : ∀ T : Finset ℕ, (∀ i ∈ T, p i) → (T.card:ℝ) ≤ a) :
    (S.card:ℝ) ≤ a := by
  classical
  choose! j hj using hc
  have hi : Set.InjOn j S := by
    intro n hn m hm h
    have e := (hj n hn).2
    rw [h,← (hj m hm).2] at e
    omega
  rw [← card_image_of_injOn hi]
  apply hb
  intro i hi
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
  exact (hj n hn).1




lemma ent_h_card {N g x y : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair N L g i x y) :
    (T.card:ℝ) ≤ 72*L+1 := by
  apply ent_card_size (by positivity)
  exact fun i hi j hj hij => (ht i hi).h_span (ht j hj) hij




lemma ent_harm_cover {S : Finset ℕ} (K : ℕ) (p : ℕ → ℕ → Prop) (C : ℝ) (hc0 : 0 ≤ C)
    (hc : ∀ n ∈ S, ∃ i ∈ Icc 1 K, p i n)
    (hb : ∀ i ∈ Icc 1 K, ∀ T : Finset ℕ, (∀ n ∈ T, p i n) → (T.card:ℝ) ≤ C/i) :
    (S.card:ℝ) ≤ C*(1+Real.log K) := by
  apply (ent_cover (Icc 1 K) p (fun i => C/i) hc hb).trans
  simp_rw [div_eq_mul_inv]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc0
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log K

lemma ent_hyper_two {S : Finset ℕ} (K U : ℕ) (p : ℕ → ℕ → ℕ → Prop) (C : ℝ)
    (hc0 : 0 ≤ C) (hu : U ≤ K)
    (hc : ∀ n ∈ S, ∃ i j, 0 < i ∧ 0 < j ∧ i*j ≤ U ∧ p i j n)
    (hb : ∀ i j, ∀ T : Finset ℕ, (∀ n ∈ T, p i j n) → (T.card:ℝ) ≤ C) :
    (S.card:ℝ) ≤ U*C*(1+Real.log K) := by
  apply ent_harm_cover K (fun i n => ∃ j ∈ Icc 1 (U/i), p i j n) _ (by positivity)
  · intro n hn
    obtain ⟨i,j,hi,hj,he,h⟩ := hc n hn
    exact ⟨i,mem_Icc.mpr ⟨hi,(Nat.le_mul_of_pos_right i hj).trans (he.trans hu)⟩,j,
      mem_Icc.mpr ⟨hj,(Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm])⟩,h⟩
  intro i hi T ht
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  apply (ent_cover (Icc 1 (U/i)) (p i) (fun _ => C) ht (fun j _ => hb i j)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  rw [le_div_iff₀ (by positivity : (0:ℝ) < i),mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self U i) hc0

lemma ent_hyper_three {S : Finset ℕ} (K : ℕ) (p : ℕ → ℕ → ℕ → ℕ → Prop) (C : ℝ)
    (hc0 : 0 ≤ C) (hk : 1 ≤ K)
    (hc : ∀ n ∈ S, ∃ i j l, 0 < i ∧ 0 < j ∧ 0 < l ∧ i*(j*l) ≤ K ∧ p i j l n)
    (hb : ∀ i j l, ∀ T : Finset ℕ, (∀ n ∈ T, p i j l n) → (T.card:ℝ) ≤ C) :
    (S.card:ℝ) ≤ K*C*(1+Real.log K)*(1+Real.log K) := by
  have hk' : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hk)
  apply ent_harm_cover K (fun i n => ∃ j l, 0<j ∧ 0<l ∧ j*l ≤ K/i ∧ p i j l n) _ (by positivity)
  · intro n hn
    obtain ⟨i,j,l,hi,hj,hl,he,h⟩ := hc n hn
    exact ⟨i,mem_Icc.mpr ⟨hi,(Nat.le_mul_of_pos_right i (Nat.mul_pos hj hl)).trans he⟩,j,l,hj,hl,
      (Nat.le_div_iff_mul_le hi).mpr (by rwa [mul_comm]),h⟩
  intro i hi T ht
  have hi0 : 0 < i := (mem_Icc.mp hi).1
  apply (ent_hyper_two K (K/i) (p i) C hc0 (Nat.div_le_self _ _) ht (hb i)).trans
  rw [le_div_iff₀ (by positivity : (0:ℝ) < i),mul_right_comm,mul_right_comm _ C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.div_mul_le_self K i) hc0) (by positivity)




lemma choose_negative {d k : ℕ} (hd : 0 < d) (hk : Even k) :
    Ring.choose (-(d:ℤ)) k = ↑((d+k-1).choose k) := by
  rw [Ring.choose_neg,← Nat.cast_add,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ d+k),
    Ring.choose_natCast]
  have h : (k:ℤ).negOnePow=1 := Int.negOnePow_even _ (by exact_mod_cast hk)
  rw [h,one_smul]

lemma choose_neg_shift (n d k : ℕ) :
    (n.choose k:ℤ) = Ring.choose (-(d:ℤ)) k +
      ∑ j ∈ range k, ↑((n+d).choose (j+1))*Ring.choose (-(d:ℤ)) (k-(j+1)) := by
  have h := Ring.add_choose_eq k (Commute.all ((n:ℤ)+d) (-(d:ℤ)))
  rw [add_neg_cancel_right,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    Ring.choose_natCast,← Nat.cast_add] at h
  simp only [Ring.choose_natCast,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at h
  rw [add_comm] at h
  exact h

lemma choose_low_vanish {x k j d : ℕ} (hd : 2^(j+d) ∣ x) (hk : 0 < k)
    (hn : ¬ 2^(d+1) ∣ k) (hj : 0 < j) : (2:ℤ)^j ∣ (x.choose k:ℤ) := by
  suffices h : 2^j ∣ x.choose k by exact_mod_cast h
  have hh : 2^(d+1+(j-1)) ∣ k*x.choose k := by
    rw [show d+1+(j-1)=j+d by omega]
    cases x with
    | zero => simp [Nat.choose_eq_zero_of_lt hk]
    | succ x =>
      rw [mul_comm,show k=k-1+1 by omega,← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _
  simpa only [Nat.sub_add_cancel hj] using prime_split_aux Nat.prime_two _ _ _ _ hn hh




lemma choose_neg_drop {n d k j b : ℕ} (hd : 0 < d) (hk : Even k)
    (hj : 0 < j) (hb : k < 2^(b+1)) (h : 2^(j+b) ∣ n+d) :
    (n.choose k:ℤ) ≡ ↑((d+k-1).choose k) [ZMOD (2:ℤ)^j] := by
  rw [choose_neg_shift n d,choose_negative hd hk,Int.modEq_iff_dvd,
    sub_add_cancel_left,dvd_neg]
  apply dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_left
  exact choose_low_vanish h (by omega) (Nat.not_dvd_of_pos_of_lt
    (by omega) (by have := mem_range.mp hi;omega)) hj

lemma choose_mid_two {n b c : ℕ} (hn : n=2^(b+1)*c) (hn0 : 0 < n) :
    (n.choose (2^b):ℤ) ≡ 2*c [ZMOD 4] := by
  have hx : 0 < 2^b := by positivity
  have hh := Nat.add_one_mul_choose_eq (n-1) (2^b-1)
  rw [Nat.sub_add_cancel hn0,Nat.sub_add_cancel hx] at hh
  have he : n.choose (2^b)=2*c*(n-1).choose (2^b-1) := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [← hh]
    rw [hn,pow_succ]
    ring
  have hz := alt_choose Nat.prime_two (d:=n-1) (i:=2^b-1) (b:=b)
    (by rw [Nat.sub_add_cancel hn0,hn,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by omega)
  have h1 := (show (-1:ℤ) ≡ 1 [ZMOD 2] by decide).pow (2^b-1)
  rw [one_pow] at h1
  have hm := (h1.symm.mul_right (↑((n-1).choose (2^b-1)):ℤ)).trans hz
  rw [one_mul] at hm
  rw [he,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  simpa only [mul_one,show (2:ℤ)*2=4 by decide,Nat.cast_ofNat] using
    (hm.mul_left (c:ℤ)).mul_left' (c:=(2:ℤ))

lemma two_choose_scale (u v r : ℕ) :
    (v.choose (u*2^r):ℤ) ≡ ↑((v/2^r).choose u) [ZMOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div (n:=v) (k:=u*2^r*2) (p:=2)
    rw [Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.cast_ofNat] at h
    refine h.trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm 2 (2^r)] using ih (v/2)




lemma choose_neg_four {n i c : ℕ} (hi : 2 ≤ i) (hc : n+4=2^(i+2)*c) :
    (n.choose (3*2^i):ℤ) ≡ ↑((4+3*2^i-1).choose (3*2^i)) + 2*c [ZMOD 4] := by
  have hx : 4 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have hev : Even (2^i) := Even.pow_of_ne_zero (by decide : Even 2) (by omega)
  rw [choose_neg_shift n 4,choose_negative (by decide : 0 < 4) (hev.mul_left _)]
  apply Int.ModEq.add_left
  let f := fun j : ℕ => (↑((n+4).choose (j+1)):ℤ)*Ring.choose (-(↑(4:ℕ):ℤ)) (3*2^i-(j+1))
  let z := 2^(i+1)-1
  have hz : z+1=2^(i+1) := by unfold z;rw [pow_succ];omega
  have hzi : z ∈ range (3*2^i) := by rw [mem_range];rw [pow_succ] at hz;omega
  change (∑ j ∈ range (3*2^i), f j) ≡ _ [ZMOD _]
  rw [← sum_erase_add _ _ hzi]
  apply Int.ModEq.trans (b:= (0:ℤ)+2*c)
  · apply Int.ModEq.add
    · rw [Int.modEq_zero_iff_dvd]
      apply dvd_sum
      intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have hn : ¬2^(i+1) ∣ j+1 := by
        rintro ⟨a,ha⟩
        rw [mem_range] at hj
        rw [pow_succ] at hz ha
        rcases lt_or_ge a 2 with h|h
        · interval_cases a <;> simp at ha;omega
        have := Nat.mul_le_mul_left (2^i*2) h;omega
      exact dvd_mul_of_dvd_left (choose_low_vanish (j:=2)
        (by rw [add_comm 2,hc];exact dvd_mul_right _ _) (by omega) hn (by decide)) _
    unfold f
    rw [hz,show 3*2^i-2^(i+1)=2^i by rw [pow_succ];omega,choose_negative (by decide) hev]
    have h1 := choose_mid_two (b:=i+1) hc (by omega)
    have h2 : (↑((4+2^i-1).choose (2^i)):ℤ) ≡ 1 [ZMOD 2] := by
      have hl := two_choose_scale 1 (4+2^i-1) i
      rw [one_mul,Nat.choose_one_right,show (4+2^i-1)/2^i=1 by
        apply Nat.div_eq_of_lt_le <;> omega,Nat.cast_one] at hl
      exact hl
    apply (h1.mul_right _).trans
    simpa only [mul_one,mul_assoc,show (2:ℤ)*2=4 by decide] using
      (h2.mul_left (c:ℤ)).mul_left' (c:=(2:ℤ))
  rw [zero_add]




def twoDelta (p i j : ℕ) : ℤ :=
  3*↑((p*2^j).choose (3*2^i)) - ↑((3*p*2^j).choose (2^i))

def twoBase (i j : ℕ) : ℤ :=
  3*↑((2^j+3*2^i-1).choose (3*2^i)) - ↑((3*2^j+2^i-1).choose (2^i))

lemma two_parity {n : ℕ} :
    (n.choose 3:ℤ) ≡ (if n%4=3 then 1 else 0) [ZMOD 2] := by
  have h := lucasC_mod Nat.prime_two 2 n 3
  simp only [lucasC,← choose_short,Nat.cast_ofNat] at h
  apply h.trans
  norm_num
  have hu : (n:ℤ)%2 ≤ 1 := by omega
  have hv : ((n:ℤ)/2)%2 ≤ 1 := by omega
  have hu0 : 0 ≤ (n:ℤ)%2 := by omega
  have hv0 : 0 ≤ ((n:ℤ)/2)%2 := by omega
  interval_cases h1 : (n:ℤ)%2 <;> interval_cases h2 : ((n:ℤ)/2)%2 <;> split <;> first | omega | decide

lemma two_last {p u c : ℕ} (hu : 2 ≤ u) (hc : p+1=2^u*c) :
    twoDelta p (u+1) 1 ≡ twoBase (u+1) 1 + (if c%4=2 then 1 else 0) [ZMOD 2] := by
  have hx : 4 ≤ 2^u := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hc0 : 0 < c := by by_contra! hn;rw [show c=0 by omega,mul_zero] at hc;omega
  have h1 := two_choose_scale 3 (p*2^1) (u+1)
  have h2 := two_choose_scale 1 (3*p*2^1) (u+1)
  rw [one_mul,Nat.choose_one_right] at h2
  have h3 := two_choose_scale 1 (3*2^1+2^(u+1)-1) (u+1)
  rw [one_mul,Nat.choose_one_right,show (3*2^1+2^(u+1)-1)/2^(u+1)=1 by
    rw [pow_succ 2 u];apply Nat.div_eq_of_lt_le <;> omega,Nat.cast_one] at h3
  have h4 := two_choose_scale 3 (2^1+3*2^(u+1)-1) (u+1)
  rw [show (2^1+3*2^(u+1)-1)/2^(u+1)=3 by
    rw [pow_succ 2 u];apply Nat.div_eq_of_lt_le <;> omega,Nat.choose_self,Nat.cast_one] at h4
  have e1 : p*2^1/2^(u+1)=c-1 := by
    rw [pow_succ 2 u]
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,one_mul,mul_comm c,mul_right_comm (2^u) 2];omega
    rw [Nat.sub_add_cancel hc0,mul_comm c,mul_right_comm (2^u) 2];omega
  have e2 : 3*p*2^1/2^(u+1)=3*c-1 := by
    rw [pow_succ 2 u]
    have he : (3*c)*(2^u*2)=6*(2^u*c) := by ring
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul,one_mul,he];omega
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3*c),he];omega
  rw [e1] at h1
  rw [e2] at h2
  apply (((h1.trans two_parity).mul_left 3).sub h2).trans
  apply Int.ModEq.trans _ (((h4.mul_left 3).sub h3).add_right _).symm
  split_ifs <;> simp only [Int.ModEq] <;> omega




lemma two_next {p i c : ℕ} (hi : 2 ≤ i) (hc : p+1=2^i*c) :
    twoDelta p i 2 ≡ twoBase i 2 + 6*c [ZMOD 4] := by
  have h1 := choose_neg_four (n:=p*2^2) hi (c:=c) (by rw [pow_add];linear_combination (4:ℕ)*hc)
  have hd : 2^(2+i) ∣ 3*p*2^2 + 3*2^2 := by
    refine ⟨3*c,?_⟩
    rw [pow_add]
    linear_combination (12:ℕ)*hc
  have h2 := choose_neg_drop (by decide : 0 < 3*2^2)
    (Even.pow_of_ne_zero (by decide : Even 2) (by omega : i≠0))
    (by decide : 0 < 2) (pow_lt_pow_right₀ (by decide : 1< (2:ℕ)) (by omega : i < i+1)) hd
  unfold twoDelta twoBase
  convert! (h1.mul_left 3).sub h2 using 1
  ring_nf

lemma two_early {p u i j : ℕ} (hc : 2^u ∣ p+1) (hi : 0 < i) (hj : 3 ≤ j) (hu : i+j=u+2) :
    twoDelta p i j ≡ twoBase i j [ZMOD (2:ℤ)^j] := by
  have hd : 2^(j+(i+1)) ∣ p*2^j+2^j := by
    rw [← Nat.succ_mul,pow_add,mul_comm (p+1)]
    exact mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega : i+1 ≤ u)).trans hc)
  have hd' : 2^(j+i) ∣ 3*p*2^j+3*2^j := by
    rw [mul_assoc,← mul_add]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : j+i ≤ j+(i+1))).trans hd) _
  have hev := Even.pow_of_ne_zero (by decide : Even 2) hi.ne'
  have hb : 3*2^i<2^(i+1+1) := by rw [pow_succ,pow_succ];have := pow_pos (by decide : 0 < 2) i;omega
  exact ((choose_neg_drop (by positivity : 0 < 2^j) (hev.mul_left _) (by omega : 0 < j) hb hd).mul_left 3).sub
    (choose_neg_drop (by positivity : 0 < 3*2^j) hev (by omega)
      (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega : i < i+1)) hd')




lemma neg_choose_swap {d k : ℕ} (hd : 0 < d) (hk : 0 < k) :
    k*(d+k-1).choose k = d*(k+d-1).choose d := by
  have h := Nat.choose_succ_right_eq (d+k-1) (k-1)
  rw [Nat.sub_add_cancel hk,show d+k-1-(k-1)=d by omega,
    Nat.choose_symm_of_eq_add (show d+k-1=k-1+d by omega)] at h
  rw [add_comm k d,mul_comm, h,mul_comm]

lemma twoBase_swap (i j : ℕ) :
    (2:ℤ)^i*twoBase i j = -((2:ℤ)^j*twoBase j i) := by
  have h (i j : ℕ) : (2:ℤ)^i * (3*↑((2^j+3*2^i-1).choose (3*2^i))) =
      (2:ℤ)^j*↑((3*2^i+2^j-1).choose (2^j)) := by
    rw [← mul_assoc,mul_comm _ (3:ℤ)]
    exact_mod_cast neg_choose_swap (by positivity : 0 < 2^j) (by positivity : 0 < 3*2^i)
  unfold twoBase
  rw [mul_sub,mul_sub,h,h];ring

lemma twoBase_zero (u : ℕ) :
    ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoBase (i+1) (u-i+1) = 0 := by
  let f := fun i => (2:ℤ)^(i+1)*twoBase (i+1) (u-i+1)
  have h : (∑ i ∈ range (u+1), f i) = -∑ i ∈ range (u+1), f i := by
    conv_lhs => rw [← sum_range_reflect f]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    unfold f
    rw [show u+1-1-i=u-i by omega,show u-(u-i)=i by omega,twoBase_swap]
  change ∑ i ∈ range (u+1), f i = 0
  omega




lemma twoDelta_sum {p u c : ℕ} (hu : 2 ≤ u) (hc : p+1=2^u*c) :
    ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1) ≡
      (2:ℤ)^u*(6*c+2*(if c%4=2 then 1 else 0)) [ZMOD (2:ℤ)^(u+2)] := by
  have h0 := twoBase_zero u
  rw [sum_range_succ,show range u=range ((u-1)+1) by rw [Nat.sub_add_cancel (by omega : 1≤u)],
    sum_range_succ,Nat.sub_self,show u-(u-1)=1 by omega,Nat.sub_add_cancel (by omega : 1≤u)] at h0 ⊢
  have h1 := (two_last hu hc).mul_left' (c:=(2:ℤ)^(u+1))
  rw [← pow_succ] at h1
  have h2 := (two_next hu hc).mul_left' (c:=(2:ℤ)^u)
  rw [show (4:ℤ)=2^2 by decide,← pow_add] at h2
  have h3 : (∑ i ∈ range (u-1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1)) ≡
      ∑ i ∈ range (u-1), (2:ℤ)^(i+1)*twoBase (i+1) (u-i+1) [ZMOD (2:ℤ)^(u+2)] := by
    apply Int.ModEq.sum
    intro i hi
    rw [mem_range] at hi
    have hh := (two_early (show 2^u ∣ p+1 from ⟨c,hc⟩) (by omega : 0 < i+1)
      (by omega : 3 ≤ u-i+1) (by omega)).mul_left' (c:=(2:ℤ)^(i+1))
    rw [← pow_add,show i+1+(u-i+1)=u+2 by omega] at hh
    exact hh
  convert! (h3.add h2).add h1 using 1
  rw [pow_succ (2:ℤ) u] at h0 ⊢
  linear_combination -h0

lemma twoDelta_force {p u c : ℕ} (hu : 2 ≤ u) (hc : p+1=2^u*c)
    (hd : (2:ℤ)^(u+2) ∣ ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1)) :
    2^(u+2) ∣ p+1 := by
  have h := (twoDelta_sum hu hc).dvd_iff.mp hd
  rw [pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^u ≠ 0)] at h
  have h4 : 4 ∣ c := by split at h <;> norm_num at h <;> omega
  rw [hc,pow_add]
  exact mul_dvd_mul_left _ h4




lemma dy_front {u v i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hv : 0 < v)
    (hf : v*2^i+1 < u*2^j) :
    G (u*2^j) (v*2^i) ≡ -((v:ℤ)*2^i*↑((u*2^j).choose (v*2^i))) [ZMOD (2:ℤ)^(j+i)] := by
  have h : 2 ∣ v*2^i := dvd_mul_of_dvd_right (dvd_pow_self _ hi.ne') _
  have hy : 0 < v*2^i := by positivity
  have ho : Odd (v*2^i-1) := ⟨v*2^i/2-1,by omega⟩
  rw [G_F (by omega) hf]
  have hd := F_D_mod Nat.prime_two hj hi (dvd_mul_left _ u) (dvd_mul_left _ v)
    (by omega) hy
  rw [D,ho.neg_one_pow,Nat.cast_mul,Nat.cast_pow] at hd
  simpa using hd




lemma dy_pair {u p i j : ℕ} (hi : 0 < i) (hj : 0 < j) (he : i+j = u+2)
    (hp : 3*2^u < p) :
    G (3*p*2^j) (1*2^i) + G (3*2^i) (p*2^j) ≡
      (2:ℤ)^i * twoDelta p i j [ZMOD (2:ℤ)^(u+2)] := by
  have h1 := Nat.pow_le_pow_right (by decide : 0<2) (by omega : i≤u+1)
  rw [pow_succ] at h1
  have h2 := Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide : 0<2) hj)
  rw [pow_one] at h2
  have hf : 3*2^i+1 < p*2^j := by omega
  have hg : 1*2^i+1 < 3*p*2^j := by rw [mul_assoc]; omega
  have hh := (dy_front hi hj (by decide) hg).sub (dy_front hi hj (by decide) hf)
  rw [show j+i=u+2 by omega,one_mul,Nat.cast_one,Nat.cast_ofNat] at hh
  rw [G_swap (3*2^i),← sub_eq_add_neg,one_mul,twoDelta]
  convert! hh using 1
  ring

lemma dy_interior {u p : ℕ} (hp : p.Prime) (hf : 3*2^u < p) :
    interior 2 u 3 p ≡ ∑ i ∈ range (u+1), (2:ℤ)^(i+1)*twoDelta p (i+1) (u-i+1)
      [ZMOD (2:ℤ)^(u+2)] := by
  rw [interior,prime_anti hp (fun f g => inner 2 u (3*g) f),mul_one,inner,inner,
    ← sum_range_reflect (fun k => G (3*2^(u-k+1)) (p*2^(k+1))),← sum_add_distrib]
  apply Int.ModEq.sum
  intro i hi
  rw [mem_range] at hi
  rw [Nat.add_sub_cancel,show u-(u-i)=i by omega]
  exact dy_pair (by omega) (by omega) (by omega) hf




lemma dy_edge {p r : ℕ} (hr : 2≤r) (hp : p.Prime) (hp4 : p%4=3)
    (hf : p+1 < 3*2^r) :
    (2:ℤ)^(r-1) ∣ boundary 2 r 3 p + F (2^r) (3*p) := by
  have hk : 4 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0<2) hr
  have hh := hp.two_le
  have hk' : 4 < p*2^r := by nlinarith
  have ha : 2 < 3*p*2^r := by rw [mul_assoc];omega
  rw [boundary,prime_anti hp (fun f g => G (3*g*2^r) f - G (f*2^r) (3*g)),
    one_mul,mul_one,G_unit ha,G_F hh hf,G_F (by decide : 1<3) hk',G,B,
    if_neg (by omega : 3*p ≠ 1),if_neg (by omega : 2^r ≠ 1)]
  rw [show 0 - (F (2^r) (3*p) - F (3*p) (2^r) - 0 + 0) +
      (F (3*2^r) p - F (p*2^r) 3) + F (2^r) (3*p) =
      F (3*p) (2^r) + (F (3*2^r) p - F (p*2^r) 3) by ring]
  rw [show r-1=r-2+1 by omega]
  have hd : 2^(2+(r-2)) ∣ 2^r := by rw [Nat.add_sub_cancel' hr]
  exact dvd_add (choose_back Nat.prime_two hd (by omega) (by norm_num;omega))
    (dvd_sub (choose_front Nat.prime_two (dvd_mul_of_dvd_right hd 3) (by omega) hh
      (by norm_num;omega)) (choose_front Nat.prime_two (dvd_mul_of_dvd_right hd p)
        (by omega) (by decide) (by decide)))




lemma dy_interior_dvd {p u i : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (h3 : ¬3 ∣ p*2^(u+2*i+2)) (he : a (p*2^(u+2*i+2))=1)
    (hb : (2:ℤ)^(u+2+i) ∣ boundary 2 (u+2*i+2) 3 p) :
    (2:ℤ)^(u+2) ∣ interior 2 u 3 p := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hh := boundary_obstruction (k:=0) Nat.prime_two (Nat.coprime_two_right.mpr ho)
    hp.pos h3 (by simpa using he)
  norm_num at hh
  have hm := (dvd_add_left hb).mp hh
  rw [Nat.add_comm (u+2),pow_add,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^i ≠ 0)] at hm
  exact hm

theorem dy_digits {p s m : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) (hm : m ≤ s)
    (hb : (2:ℤ)^(s+m) ∣ boundary 2 (2*s) 3 p) (hf : 3*2^(2*m-2) < p) :
    2^(2*m) ∣ p+1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm0 : m=0
    · subst m
      norm_num
      omega
    rw [show 2*(m+1)-2=2*m by omega] at hf
    obtain ⟨c,hc⟩ := ih (by omega) (dvd_trans (pow_dvd_pow _ (by omega)) hb)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 2*m-2≤2*m))) hf)
    let i := s-(m+1)
    have hh : 2*m+2*i+2=2*s := by unfold i;omega
    have hd := dy_interior_dvd (u:=2*m) (i:=i) hp hp4 (by rw [hh];exact h3)
      (by rw [hh];exact he) (by rw [hh,show 2*m+2+i=s+(m+1) by unfold i;omega];exact hb)
    rw [Nat.mul_succ]
    exact twoDelta_force (by omega : 2≤2*m) hc ((dy_interior hp hf).dvd_iff.mp hd)




lemma sign_small {q u v : ℕ} (hq : 2 < q) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1) :
    2*u < q := by
  have hl : q ≤ v+1 := hs.elim (fun h => by have := Nat.le_of_dvd (by omega) h;omega)
    (Nat.le_of_dvd (by omega))
  by_contra! h
  rw [← mul_assoc] at hb
  exact (not_le.mpr hb) (Nat.mul_le_mul h (by omega))

lemma sign_mod {q u v : ℕ} (hv : 1 < v) (hd : q ∣ v-1) : u*v ≡ u [MOD q] := by
  symm
  rw [Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right u (by omega))]
  simpa [Nat.mul_sub] using dvd_mul_of_dvd_right hd u

lemma sign_plus {q u v : ℕ} (hd : q ∣ v+1) : u*v+u ≡ 0 [MOD q] := by
  rw [Nat.modEq_zero_iff_dvd,← Nat.mul_succ]
  exact dvd_mul_of_dvd_right hd _



lemma sign_residue {q u v : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1) :
    (u*v)%q=u ∨ (u*v)%q=q-u := by
  have hl := sign_small hq hv hb hs
  rcases hs with hs|hs
  · left
    exact Eq.trans (sign_mod (u:=u) hv hs) (Nat.mod_eq_of_lt (by omega : u < q))
  · right
    have hm : q-u+u ≡ 0 [MOD q] := by rw [Nat.sub_add_cancel (by omega),Nat.modEq_zero_iff_dvd]
    have hr := Nat.ModEq.add_right_cancel (Nat.ModEq.refl u) ((sign_plus hs).trans hm.symm)
    exact Eq.trans hr (Nat.mod_eq_of_lt (by omega : q-u<q))

lemma sign_unique {q u v a b : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1)
    (ha : 0 < a) (hb' : 1 < b) (he : a*b=u*v) (hs' : q ∣ b-1 ∨ q ∣ b+1) :
    b=v := by
  have hb2 : 2*(a*b)<q*(q-1) := by rwa [he]
  have h1 := sign_small hq hv hb hs
  have h2 := sign_small hq hb' hb2 hs'
  have h3 := sign_residue hq hu hv hb hs
  have h4 := sign_residue hq ha hb' hb2 hs'
  rw [he] at h4
  have h : a=u := by omega
  subst a
  exact Nat.eq_of_mul_eq_mul_left hu he




lemma sign_drop {q u v a b : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 1 < v)
    (hb : 2*(u*v)<q*(q-1)) (hs : q ∣ v-1 ∨ q ∣ v+1)
    (ha : 0 < a) (hb' : 0 < b) (he : a*b=u*v) (hne : b≠v) :
    reducedG q a b = 0 := by
  by_cases hb1 : b=1
  · subst b
    exact reduced_unit hq
  have hh : ¬(q ∣ b-1 ∨ q ∣ b+1) := fun hs' =>
    hne (sign_unique hq hu hv hb hs ha (by omega) he hs')
  rw [not_or] at hh
  simp [reducedG,hb1,hh.1,hh.2]

lemma sign_test {q t x y : ℕ} (hq : 2 < q) (ht : 0 < t)
    (hx : 1 < x) (hy : 0 < y) (h3 : ¬3 ∣ x) (ht3 : 3 ∣ t)
    (hb : 2*(t*(x*y))<q*(q-1)) (hs : q ∣ x-1 ∨ q ∣ x+1) :
    reduced q t (x*y) = reducedG q (t*y) x := by
  have hx0 : 0 < x := by omega
  rw [show t*(x*y)=t*y*x by ring] at hb
  have drop := fun {a b : ℕ} => sign_drop (a:=a) (b:=b) hq (by positivity : 0<t*y) hx hb hs
  have aux (z : ℕ × ℕ) (hz : z ∈ (x*y).divisorsAntidiagonal) :
      reducedG q z.1 (t*z.2)=0 := by
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact drop hf (by positivity) (by rw [mul_left_comm,he];ring)
      (fun h => h3 (h ▸ dvd_mul_of_dvd_left ht3 _))
  rw [reduced,sum_eq_single (x,y)]
  · have hm : (x,y) ∈ (x*y).divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr (show x*y=x*y ∧ x*y≠0 from ⟨rfl,by positivity⟩)
    rw [aux (x,y) hm,sub_zero]
  · intro z hz hn
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [aux z hz,sub_zero]
    refine drop (by positivity) hf (by rw [mul_assoc,mul_comm z.2,he];ring) ?_
    intro he'
    rw [he'] at he
    exact hn (Prod.ext he' (Nat.eq_of_mul_eq_mul_left hx0 he))
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩))




lemma sign_flip {q t x y : ℕ} (hq : 2 < q) (ht : 0 < t)
    (hx : 1 < t*x) (hy : 0 < y) (h3 : ¬3 ∣ y*x) (ht3 : 3 ∣ t)
    (hb : 2*(t*(y*x))<q*(q-1)) (hs : q ∣ t*x-1 ∨ q ∣ t*x+1) :
    reduced q t (y*x) = -reducedG q y (t*x) := by
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hx;omega)
  rw [show t*(y*x)=y*(t*x) by ring] at hb
  have drop := fun {a b : ℕ} => sign_drop (a:=a) (b:=b) hq hy hx hb hs
  have aux (z : ℕ × ℕ) (hz : z ∈ (y*x).divisorsAntidiagonal) :
      reducedG q (t*z.2) z.1=0 := by
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    refine drop (by positivity) hf (by rw [mul_assoc,mul_comm z.2,he];ring) ?_
    intro h
    rw [h] at he
    exact h3 (he ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht3 _) _)
  rw [reduced,sum_eq_single (y,x)]
  · have hm : (y,x) ∈ (y*x).divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩
    rw [aux (y,x) hm,zero_sub]
  · intro z hz hn
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [aux z hz,zero_sub,neg_eq_zero]
    refine drop hf (by positivity) (by rw [mul_left_comm,he];ring) ?_
    intro he'
    have hj := Nat.eq_of_mul_eq_mul_left ht he'
    rw [hj] at he
    exact hn (Prod.ext (Nat.eq_of_mul_eq_mul_right hx0 he) hj)
  · exact fun h => False.elim (h (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩))




theorem sign_large_prime {p r k L u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hr : 0 < r) (h3 : ¬3 ∣ L*p^r)
    (he : a (3^k*(L*p^r))=1) (hu : 0 < u) (hv : 1 < v)
    (h : u*v=3^(k+1)*L) (hb : 2*(u*v)<p^r*(p^r-1))
    (hs : p^r ∣ v-1 ∨ p^r ∣ v+1) (hd : v ∣ L ∨ 3^(k+1) ∣ v) :
    (p:ℤ) ∣ reducedG (p^r) u v := by
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  have hq : 2<p^r := lt_of_lt_of_le (by omega : 2<p) (Nat.le_self_pow hr.ne' p)
  have ht3 := dvd_pow_self 3 (by omega : k+1≠0)
  have ht : 0 < 3^(k+1) := by positivity
  have hL : 0 < L := Nat.pos_of_ne_zero (fun hz => h3 (by rw [hz,zero_mul];simp))
  have h3' : ¬3 ∣ L := fun h => h3 (dvd_mul_of_dvd_left h _)
  have hh := lucas_obstruction hp ho hc hL h3 hr he
  rw [h] at hb
  rcases hd with ⟨y,rfl⟩|⟨x,rfl⟩
  · have hy : 0 < y := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hL;omega)
    have h3v : ¬3 ∣ v := fun h => h3' (dvd_mul_of_dvd_left h _)
    rw [sign_test hq ht hv hy h3v ht3 hb hs] at hh
    rw [Nat.eq_of_mul_eq_mul_right (by omega : 0<v) (show u*v=3^(k+1)*y*v by rw [h];ring)]
    exact hh
  · have hx : 0 < x := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv;omega)
    rw [mul_left_comm] at h
    have hLx := Nat.eq_of_mul_eq_mul_left ht h
    rw [← hLx] at hb hh h3'
    rw [sign_flip hq ht hv hu h3' ht3 hb hs,dvd_neg] at hh
    exact hh




lemma sign_next {q : ℕ} (hq : 2 < q) (u : ℕ) :
    reducedG q u (q+1) = -(u:ℤ) := by
  have hh : ¬q ∣ q+1+1 := by
    rw [Nat.add_assoc,Nat.dvd_add_right (dvd_refl _)]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hq
  simp [reducedG,Nat.div_self (by omega : 0<q),hh,show q≠0 by omega,F]

theorem sign_next_prime {p r k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hr : 0 < r) (h3 : ¬3 ∣ L*p^r) (he : a (3^k*(L*p^r))=1)
    (hd : p^r+1 ∣ 3^(k+1)*L) (hv : p^r+1 ∣ L ∨ 3^(k+1) ∣ p^r+1) :
    p^r*(p^r-1) ≤ 2*(3^(k+1)*L) := by
  by_contra! hb
  obtain ⟨u,h⟩ := hd
  rw [mul_comm (p^r+1)] at h
  have hu : 0 < u := Nat.pos_of_ne_zero (by
    intro hu
    rw [hu,zero_mul] at h
    have hL : 0 < L := Nat.pos_of_ne_zero (fun hz => h3 (by rw [hz,zero_mul];simp))
    exact (by positivity : 0 < 3^(k+1)*L).ne h.symm)
  have hp2 := hp.two_le
  have hodd := Nat.odd_iff.mp ho
  have hq : 2<p^r := lt_of_lt_of_le (by omega : 2<p) (Nat.le_self_pow hr.ne' p)
  have hh := sign_large_prime hp ho hc hr h3 he hu (by omega : 1<p^r+1) h.symm
    (by rwa [← h]) (.inl (by simp)) hv
  rw [sign_next hq,dvd_neg] at hh
  have hh' : p ∣ u := by exact_mod_cast hh
  have hh'' : p ∣ 3^(k+1)*L := by rw [h];exact dvd_mul_of_dvd_left hh' _
  have hp3 : p≠3 := fun h => h3 (dvd_mul_of_dvd_right (by rw [h];exact dvd_pow_self 3 hr.ne' : 3 ∣ p^r) _)
  rcases hp.dvd_mul.mp hh'' with h'|h'
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h'))
  · exact (hp.coprime_iff_not_dvd.mp hc.symm) h'

lemma choose_top_step {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    n.choose k ≤ 2 * (n-1).choose k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.choose_succ_succ,Nat.succ_sub_one]
  have h := choose_prev_upper (by omega : 0 < i.succ) (by omega : i.succ ≤ m) (by omega : i.succ ≤ 1*(m-i.succ+1))
  rw [Nat.succ_sub_one,one_mul] at h
  omega

lemma choose_trim {n k b : ℕ} (hk : 1 < k) (hn : 2*k≤n)
    (hu : n≤6*k) (hb : b≤3) :
    n.choose k ≤ 48 * (n-b).choose (k-1) := by
  have h0 := choose_prev_lower (by omega : 0<k) (by omega : k≤n) (by omega : n-k+1≤6*k)
  have h1 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n)
  have h2 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1)
  have h3 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1-1)
  have h4 := Nat.choose_le_choose (k-1) (by omega : n-1-1-1≤n-b)
  omega

lemma rate_trim {A B D b : ℕ} (ha : 0<A) (hl : 2*A≤B) (hu : B≤6*A)
    (hd : 2≤D) (hb : b≤3) :
    rateNum B ^ D ≤ (B*D+1)*48*((B*D-b).choose (A*D-1)*rateDen A B ^ D) := by
  have h1 := (rate_bin (D:=D) ha (by omega : A<B)).2
  have h2 := choose_trim (by nlinarith : 1<A*D) (by nlinarith : 2*(A*D)≤B*D)
    (by nlinarith : B*D≤6*(A*D)) hb
  rw [mul_assoc (B*D+1),← mul_assoc 48]
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))




lemma rate_upper_two {A B D n : ℕ} (ha : 0 < A) (hl : 3*A ≤ 2*B)
    (hd : 0 < D) (hn : n ≤ B*D) :
    n.choose (A*D-1) * rateDen A B ^ D ≤ 2*rateNum B ^ D := by
  have hl' : 3*(A*D) ≤ 2*(B*D) := by nlinarith
  have h := choose_prev_upper (by positivity : 0 < A*D) (by omega : A*D ≤ B*D)
    (by omega : A*D ≤ 2*(B*D-A*D+1))
  have hh := (Nat.choose_le_choose _ hn).trans h
  apply (Nat.mul_le_mul_right _ hh).trans
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (rate_bin ha (by omega : A<B)).1

def rateFive (A B U V : ℕ) : Prop :=
  480*(B*64+1)*(U*rateDen A B)^64 < (rateNum B*V)^64 ∧
    65*(U*rateDen A B) ≤ 64*(rateNum B*V)

instance (A B U V : ℕ) : Decidable (rateFive A B U V) := by unfold rateFive;infer_instance

lemma rate_five {A B D b U V x : ℕ} (ha : 0 < A) (hl : 2*A ≤ B) (hu : B ≤ 6*A)
    (hd : 64 ≤ D) (hb : b ≤ 3) (hv : 0 < V)
    (hx : x*V^D ≤ 2*U^D) (hgap : rateFive A B U V) :
    5*x < (B*D-b).choose (A*D-1) := by
  have hr := rate_num_pos (by omega : 0 < B)
  have hr' := rate_den_pos ha (by omega : A < B)
  have h := exp_poly (by decide : 0<64) (by positivity : 0 < rateNum B*V) hd hgap.1 hgap.2
  have h2 := rate_trim ha hl hu (by omega : 2≤D) hb
  apply (Nat.mul_lt_mul_right (by positivity : 0 < (B*D+1)*48*(V^D*rateDen A B^D))).mp
  calc
    _ = 5*(B*D+1)*48*(x*V^D)*rateDen A B^D := by ring
    _ ≤ 5*(B*D+1)*48*(2*U^D)*rateDen A B^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 480*(B*D+1)*(U*rateDen A B)^D := by rw [mul_pow];ring
    _ < (rateNum B*V)^D := h
    _ = rateNum B ^ D * V^D := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h2
    _ = _ := by ring




lemma rate_twelve (D k : ℕ) :
    (12*D).choose k * 1^D ≤ 2*(2^12)^D := by
  rw [one_pow,mul_one,← pow_mul]
  by_cases hk : k ≤ 12*D
  · have h := wt_upper 1 1 hk
    simp only [one_pow,mul_one,show (1:ℕ)+1=2 by decide] at h
    omega
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  omega

lemma rate_middle {d D p : ℕ} (hd : d=5 ∨ d=8) (hD : 64 ≤ D) (hp : p+1=d*D) :
    5*(12*D).choose (p-1) < (3*p).choose (4*D-1) ∧
    5*(2*p).choose (6*D-1) < (3*p).choose (4*D-1) ∧
    5*(4*p).choose (3*D-1) < (3*p).choose (4*D-1) := by
  have ha : 0 < 4 := by decide
  have hb : 2*4 ≤ 3*d := by omega
  have hu : 3*d ≤ 6*4 := by omega
  have hh : 3*p=3*d*D-3 := by rw [mul_assoc,← hp];omega
  have hf : 2*p ≤ (2*d)*D := by rw [mul_assoc,← hp];omega
  have hg : 4*p ≤ (4*d)*D := by rw [mul_assoc,← hp];omega
  rw [hh]
  refine ⟨rate_five ha hb hu hD le_rfl (by decide) (rate_twelve _ _) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<6) (by omega) (by omega) hf) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<3) (by omega) (by omega) hg) ?_⟩ <;>
    rcases hd with rfl|rfl <;> decide +kernel

lemma rate_eleven {D p : ℕ} (hD : 64 ≤ D) (hp : p+1=11*D) :
    5*(3*p).choose (4*D-1) < (2*p).choose (6*D-1) := by
  rw [show 2*p=22*D-2 by omega]
  exact rate_five (by decide) (by decide) (by decide) hD (by decide)
    (rate_den_pos (by decide) (by decide))
    (rate_upper_two (by decide : 0<4) (by decide) (by omega)
      (by omega : 3*p ≤ 33*D)) (by decide +kernel)




lemma dy_value {r p D P : ℕ} (hp : p.Prime) (hr : 2^r=4*D) (hd : 1 ≤ D)
    (hlo : 4*D < p) (he : P = 3*(p*2^r)) :
    a (p*2^r) - 1 = 1 + (mag P p : ℤ) - subtotal P 1 r +
      subtotal P 3 r - 2*mag P 3 := by
  have hr0 : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,pow_zero] at hr;omega)
  have ho := hp.odd_of_ne_two (by omega)
  have hh := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr0
      (show P = 1*(3*p)*2^r by rw [he];ring),
    chain_value ho (by decide) hr0 (show P = p*3*2^r by rw [he];ring)] at hh
  have hc {w : ℕ} (hw : P < w*(w-1)) : subtotal P w r = 0 := by
    rw [subtotal_cut (Nat.zero_le r)]
    · simp [subtotal,mag_zero hw]
    rw [pow_zero,mul_one]
    exact hw.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hw : P < 3*p*(3*p-1) := by
    rw [he,hr,mul_comm p,mul_left_comm]
    have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 4*D < 3*p-1) (by omega : 0<3*p)
    nlinarith
  have hc' : subtotal P p r = mag P p := by
    rw [subtotal_cut (Nat.zero_le r)]
    · simp [subtotal]
    rw [pow_zero,mul_one,he,hr]
    have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 12*D < 2*(2*p-1)) (by omega : 0<p)
    nlinarith
  rw [hh]
  simp only [chainPart,hc hw,hc',mag_zero hw,show 3*p≠1 by omega,show p≠1 by omega,
    if_false,if_true,show (3:ℕ)≠1 by decide,show mag P 1=1 by simp [mag]]
  ring




lemma dy_three_bound {p D P j : ℕ} (hD : D=2^j) (hl : 4*D < p) (hu : p+1 < 12*D)
    (he : P = 3*(p*(4*D))) :
    subtotal P 3 (j+2) ≤ 2*mag P (3*D) + mag P (6*D) := by
  have hd : 0 < D := by rw [hD];positivity
  have hm : P = (3*D)*(4*p) := by rw [he];ring
  have hh := subtotal_le (r:=j) (v:=3) (P:=P) (by decide)
    (by rw [← hD,hm];exact dvd_mul_right _ _) (by rw [← hD,hm];nlinarith)
  rw [← hD] at hh
  rw [subtotal_cut (by omega : j+1≤j+2)]
  · rw [subtotal,sum_range_succ,pow_succ,← hD,show 3*(D*2)=6*D by ring]
    exact Nat.add_le_add_right hh _
  rw [pow_succ,← hD,he]
  have ht := Nat.mul_lt_mul_of_pos_right (show p < 2*(3*(D*2))-1 by omega) (by omega : 0<12*D)
  nlinarith

lemma dy_three_lower {P D j : ℕ} (hD : D=2^j) :
    mag P 3 + mag P (6*D) ≤ subtotal P 3 (j+2) := by
  rw [subtotal_tail]
  have hh := subtotal_ge (P:=P) (v:=2*3) (by omega : j ≤ j+1)
  rw [← hD] at hh
  exact Nat.add_le_add_left hh _




theorem dy_rate_test {p D j d : ℕ} (hp : p.Prime) (hD : D=2^j)
    (hl : 64 ≤ D) (hd : d=5 ∨ d=8 ∨ d=11) (he : p+1=d*D) :
    a (p*2^(j+2)) ≠ 1 := by
  have hr : 2^(j+2)=4*D := by rw [pow_add,← hD];ring
  have ht : 4*D < p ∧ p+1 < 12*D := by rcases hd with rfl|rfl|rfl <;> omega
  let P := 3*(p*(4*D))
  have hP : P=3*(p*2^(j+2)) := by rw [hr]
  have hh := dy_value hp hr (by omega) ht.1 hP
  have h1 : mag P (4*D) = (3*p).choose (4*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h2 : mag P (3*D) = (4*p).choose (3*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h3 : mag P (6*D) = (2*p).choose (6*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h4 : mag P p = (12*D).choose (p-1) :=
    mag_prod hp.pos (by unfold P;ring)
  intro ha
  rcases (show (d=5 ∨ d=8) ∨ d=11 by tauto) with h|rfl
  · have hu := dy_three_bound hD ht.1 ht.2 (P:=P) rfl
    have hc := subtotal_ge (P:=P) (v:=1) (le_refl (j+2))
    rw [one_mul,hr] at hc
    have hg := rate_middle h hl he
    have hpos : 0 < (12*D).choose (p-1) := Nat.choose_pos (by omega)
    omega
  · have hu := dy_three_lower (P:=P) hD
    have hdv : 1*2^(j+2) ∣ P := by rw [one_mul,hr,hP,hr];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hb : 8*(4*D)^2 ≤ P := by unfold P;nlinarith
    have hc := subtotal_le (by decide : 0<1) hdv (by rw [one_mul,hr];nlinarith)
    rw [one_mul,hr] at hc
    have hg := rate_eleven hl he
    have hl' := mag_total8 (by omega) hb
    have hu' := single_le_sum (f:=mag P) (fun _ _ => Nat.zero_le _)
      (show 3 ∈ Ico 1 (4*D) by rw [mem_Ico];omega)
    omega




lemma dy_six_calc {p : ℕ} (hp : p=79 ∨ p=127 ∨ p=175) :
    let P := 3*(p*2^6)
    1+(fastMag P p:ℤ)-fastSum P 1 6 + fastSum P 3 6 - 2*fastMag P 3 ≠ 0 := by
  rcases hp with rfl|rfl|rfl <;> decide +kernel

lemma dy_six {p : ℕ} (hp : p.Prime) (hh : p=79 ∨ p=127 ∨ p=175) :
    a (p*2^6) ≠ 1 := by
  have h := dy_six_calc hh
  simp only [fastSum_eq,fastMag_eq] at h
  rw [← dy_value hp (by decide : 2^6=4*16) (by decide) (by omega) rfl] at h
  exact sub_ne_zero.mp h

lemma dy_nine {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (he : p+1 = 9*a^2) :
    False := by
  let x := 3*a-1
  have hx : x+1=3*a := by unfold x;omega
  have h : p=x*(x+2) := by nlinarith
  have hd : x ∣ p := by rw [h];exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with hh|hh
  · omega
  · nlinarith




lemma dy_no_next {K p : ℕ} (hp : p.Prime) (hK : K.Coprime p)
    (hk : 64 ≤ K) (hl : K+1 < 3*p) (h3 : ¬3 ∣ p*K) (he : a (p*K)=1) :
    ¬p+1 ∣ 3*K := by
  intro hd
  have ho := hp.odd_of_ne_two (by omega)
  have hv : p+1 ∣ K ∨ 3 ∣ p+1 := by
    by_cases hh : 3 ∣ p+1
    · exact .inr hh
    exact .inl ((Nat.prime_three.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_left hd)
  have hh := sign_next_prime (k:=0) (r:=1) hp ho hK (by decide)
    (by simpa [mul_comm] using h3) (by simpa [mul_comm] using he)
    (by simpa using hd) (by simpa using hv)
  norm_num at hh
  have hp' : 20 < p := by omega
  nlinarith [Nat.mul_le_mul_left p (show 20 ≤ p-1 by omega)]

lemma dy_mod_three (s : ℕ) : 2^(2*s) % 3 = 1 := by
  have h := (show 2^2 ≡ 1 [MOD 3] by decide).pow s
  rw [← pow_mul,one_pow] at h
  exact h

lemma dy_coeff {K D p d : ℕ} (hp : p.Prime) (hk : 64 ≤ K)
    (ha : K=4*D) (hb : D%3=1) (hl : K+1 < 3*p) (hu : p+1<3*K)
    (hne : ¬p+1 ∣ 3*K) (he : p+1=D*d) :
    d=5 ∨ d=8 ∨ d=9 ∨ d=11 := by
  have h3 : ¬3 ∣ p := fun h => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  have hd : 2≤d := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D (show d≤1 by omega)
    omega
  have hd' : d<12 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  interval_cases d <;> first | omega | (exfalso;apply hne;first
    | exact ⟨6,by omega⟩ | exact ⟨4,by omega⟩ | exact ⟨2,by omega⟩)




lemma dy_middle {p s : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hs : 3 ≤ s)
    (hl : 2^(2*s)+1<3*p) (hu : p+1<3*2^(2*s))
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    2^(2*(s-1)) ∣ p+1 := by
  have hb := dy_edge (by omega : 2 ≤ 2*s) hp hp4 hu
  have h0 : F (2^(2*s)) (3*p)=0 := by
    simp [F,Nat.choose_eq_zero_of_lt (by omega : 2^(2*s)<3*p-1)]
  rw [h0,add_zero,show 2*s-1=s+(s-1) by omega] at hb
  apply dy_digits hp hp4 h3 he (by omega) hb
  have hh : 2^(2*s) = 2^(2*(s-1)-2)*16 := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 2*(s-1)-2+4=2*s by omega]
  omega

theorem dy_middle_exclusion {p s : ℕ} (hp : p.Prime) (hp4 : p%4=3) (hs : 3 ≤ s)
    (hl : 2^(2*s)+1<3*p) (h3 : ¬3 ∣ p*2^(2*s)) :
    a (p*2^(2*s)) ≠ 1 := by
  intro he
  have hk : 64 ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ 2*s)
  have hc := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left (2*s)
  have hn := dy_no_next hp hc hk hl h3 he
  have hu : p+1<3*2^(2*s) := by
    by_contra! h
    have hn1 : p+1≠3*2^(2*s) := fun h => hn (dvd_of_eq h)
    have hn2 : p≠3*2^(2*s) := fun h => h3 (by rw [h,mul_assoc];exact dvd_mul_right _ _)
    exact large_even_four (k:=0) hp (by omega : 0 < 2^(2*s))
      (pow_dvd_pow 2 (by omega : 2≤2*s)) (by rwa [mul_comm]) (by norm_num;omega)
      (by simpa [mul_comm] using he)
  obtain ⟨d,hd⟩ := dy_middle hp hp4 hs hl hu h3 he
  have hr : 2*s=2*(s-1)+2 := by omega
  have hh := dy_coeff hp hk (by rw [hr,pow_add,mul_comm];rfl) (dy_mod_three (s-1)) hl hu hn hd
  have hh' : d=5 ∨ d=8 ∨ d=11 := by
    rcases hh with h|h|rfl|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact (dy_nine (a:=2^(s-1)) hp (by exact Nat.one_le_pow _ _ (by decide))
        (by rw [← pow_mul,mul_comm (s-1),mul_comm 9];exact hd)).elim
    · exact .inr (.inr h)
  rw [hr] at he
  by_cases hs3 : s=3
  · subst s
    apply dy_six hp _ he
    norm_num at hd
    omega
  exact dy_rate_test hp rfl
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6 ≤ 2*(s-1))) hh' (hd.trans (mul_comm _ _)) he



lemma choose_trim6 {n k b : ℕ} (hk : 1 < k) (hn : 2*k+3≤n)
    (hu : n≤6*k) (hb : b≤6) :
    n.choose k ≤ 384 * (n-b).choose (k-1) := by
  have h0 := choose_prev_lower (by omega : 0<k) (by omega : k≤n) (by omega : n-k+1≤6*k)
  have h1 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n)
  have h2 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1)
  have h3 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-1-1)
  have h4 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-3)
  have h5 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-4)
  have h6 := choose_top_step (by omega : 0<k-1) (by omega : 2*(k-1)≤n-5)
  have h7 := Nat.choose_le_choose (k-1) (by omega : n-6≤n-b)
  norm_num [Nat.sub_sub] at h1 h2 h3 h4 h5 h6
  omega

lemma rate_trim6 {A B D b : ℕ} (ha : 0<A) (hl : 2*A<B) (hu : B≤6*A)
    (hd : 3≤D) (hb : b≤6) :
    rateNum B ^ D ≤ (B*D+1)*384*((B*D-b).choose (A*D-1)*rateDen A B ^ D) := by
  have h1 := (rate_bin (D:=D) ha (by omega : A<B)).2
  have h2 := choose_trim6 (by nlinarith : 1<A*D) (by nlinarith : 2*(A*D)+3≤B*D)
    (by nlinarith : B*D≤6*(A*D)) hb
  rw [mul_assoc (B*D+1),← mul_assoc 384]
  exact h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2))

def rateFive6 (A B U V : ℕ) : Prop :=
  3840*(B*64+1)*(U*rateDen A B)^64 < (rateNum B*V)^64 ∧
    65*(U*rateDen A B) ≤ 64*(rateNum B*V)

instance (A B U V : ℕ) : Decidable (rateFive6 A B U V) := by unfold rateFive6;infer_instance

lemma rate_five6 {A B D b U V x : ℕ} (ha : 0 < A) (hl : 2*A < B) (hu : B ≤ 6*A)
    (hd : 64 ≤ D) (hb : b ≤ 6) (hv : 0 < V)
    (hx : x*V^D ≤ 2*U^D) (hgap : rateFive6 A B U V) :
    5*x < (B*D-b).choose (A*D-1) := by
  have hr := rate_num_pos (by omega : 0 < B)
  have hr' := rate_den_pos ha (by omega : A < B)
  have h := exp_poly (by decide : 0<64) (by positivity : 0 < rateNum B*V) hd hgap.1 hgap.2
  have h2 := rate_trim6 ha hl hu (by omega : 3≤D) hb
  apply (Nat.mul_lt_mul_right (by positivity : 0 < (B*D+1)*384*(V^D*rateDen A B^D))).mp
  calc
    _ = 5*(B*D+1)*384*(x*V^D)*rateDen A B^D := by ring
    _ ≤ 5*(B*D+1)*384*(2*U^D)*rateDen A B^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 3840*(B*D+1)*(U*rateDen A B)^D := by rw [mul_pow];ring
    _ < (rateNum B*V)^D := h
    _ = rateNum B ^ D * V^D := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h2
    _ = _ := by ring




lemma rate_lower_five {D p : ℕ} (hd : 64 ≤ D) (he : p+1=5*D) :
    5*(48*D).choose (p-1)<(6*p).choose (8*D-1) ∧
    5*(4*p).choose (12*D-1)<(6*p).choose (8*D-1) ∧
    5*(8*p).choose (6*D-1)<(6*p).choose (8*D-1) := by
  rw [show 6*p=30*D-6 by omega]
  have hh := fun {U V x : ℕ} => rate_five6 (U:=U) (V:=V) (x:=x) (by decide : 0<8) (by decide : 2*8 < 30) (by decide) hd (le_refl 6)
  have h1 := rate_upper_two (by decide : 0<5) (by decide) (by omega : 0<D)
    (le_refl (48*D))
  have h2 : (48*D).choose (p-1) ≤ (48*D).choose (5*D-1) := by
    rw [show 5*D-1=p by omega]
    have h := choose_prev_upper (by omega : 0<p) (by omega : p≤48*D) (by omega : p≤1*(48*D-p+1))
    simpa using h
  refine ⟨hh (rate_den_pos (by decide) (by decide)) ((Nat.mul_le_mul_right _ h2).trans h1)
    (by decide +kernel),?_,?_⟩
  · exact hh (rate_den_pos (by decide) (by decide))
      (rate_upper_two (by decide : 0<12) (by decide) (by omega) (by omega : 4*p≤20*D))
      (by decide +kernel)
  · exact hh (rate_den_pos (by decide) (by decide))
      (rate_upper_two (by decide : 0<6) (by decide) (by omega) (by omega : 8*p≤40*D))
      (by decide +kernel)




lemma dy_short_upper {p r P : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0 < r)
    (he : P=3*(p*2^r)) (hl : P<2*(3*p)*(2*(3*p)-1)) :
    a (p*2^r)-1 ≤ 1+(mag P p:ℤ)-subtotal P 1 r + subtotal P 3 r := by
  have ho := hp.odd_of_ne_two (by omega)
  have hh := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at hh
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr
      (show P = 1*(3*p)*2^r by rw [he];ring),
    chain_value ho (by decide) hr (show P = p*3*2^r by rw [he];ring)] at hh
  have hc : subtotal P (3*p) r = mag P (3*p) := by
    rw [subtotal_cut (Nat.zero_le r)]
    · simp [subtotal]
    simpa using hl
  have h0 := subtotal_base (P:=P) (v:=p) (r:=r)
  simp only [chainPart,hc,show 3*p≠1 by omega,show p≠1 by omega,
    if_false,if_true,show (3:ℕ)≠1 by decide,show mag P 1=1 by simp [mag]] at hh
  omega

lemma dy_short_three {P D p j : ℕ} (hd : 64 ≤ D) (hj : D=2^j)
    (he : p+1=5*D) (hP : P=3*(p*(16*D))) :
    subtotal P 3 (j+4) ≤ 2*mag P (6*D) + mag P (12*D) := by
  have h1 : 3*2^(j+1)=6*D := by rw [pow_succ,← hj];ring
  have h2 : 3*2^(j+2)=12*D := by rw [pow_add,← hj];ring
  have hm : P=6*D*(8*p) := by rw [hP];ring
  have ht := subtotal_le (P:=P) (r:=j+1) (by decide : 0<3)
    (by rw [h1,hm];exact dvd_mul_right _ _) (by rw [h1,hm];nlinarith)
  rw [h1] at ht
  rw [subtotal_cut (by omega : j+2≤j+4)]
  · rw [subtotal,sum_range_succ,h2]
    exact Nat.add_le_add_right ht _
  rw [h2,hP]
  have hh := Nat.mul_le_mul_left D (show 10*D ≤ 2*(12*D)-1 by omega)
  nlinarith




theorem dy_short {p D j : ℕ} (hp : p.Prime) (hd : 64 ≤ D) (hj : D=2^j)
    (he : p+1=5*D) : a (p*2^(j+4)) ≠ 1 := by
  let P := 3*(p*(16*D))
  have hr : 2^(j+4)=16*D := by rw [pow_add,← hj];ring
  have hP : P=3*(p*2^(j+4)) := by rw [hr]
  have h : P<2*(3*p)*(2*(3*p)-1) := by
    unfold P
    have hh := Nat.mul_le_mul_left p (show 9*D ≤ 2*(3*p)-1 by omega)
    nlinarith
  have hh := dy_short_upper hp (by omega) (by omega) hP h
  have hu := dy_short_three hd hj he (P:=P) rfl
  have hl := subtotal_ge (P:=P) (v:=1) (by omega : j+3≤j+4)
  rw [one_mul,pow_add,← hj,show D*2^3=8*D by ring] at hl
  have h1 : mag P (8*D) = (6*p).choose (8*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h2 : mag P (6*D) = (8*p).choose (6*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h3 : mag P (12*D) = (4*p).choose (12*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h4 : mag P p = (48*D).choose (p-1) :=
    mag_prod hp.pos (by unfold P;ring)
  have hpos : 0 < (48*D).choose (p-1) := Nat.choose_pos (by omega)
  have hg := rate_lower_five hd he
  omega




def dyFew (p r : ℕ) : Prop :=
  let P := 3*(p*2^r)
  fastPart P (3*p) r - fastPart P 1 r + (fastPart P 3 r - fastPart P p r) ≠ 0

lemma dy_few {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr : 0<r) (hh : dyFew p r) :
    a (p*2^r) ≠ 1 := by
  have ho := hp.odd_of_ne_two (by omega)
  have ht := chain_prime hp (by omega) (by omega) 0 r
  simp only [pow_zero,one_mul,Nat.zero_add,pow_one] at ht
  rw [chain_value (by decide) ((by decide : Odd 3).mul ho) hr
      (show 3*(p*2^r) = 1*(3*p)*2^r by ring),
    chain_value ho (by decide) hr (show 3*(p*2^r) = p*3*2^r by ring)] at ht
  unfold chainPart at ht
  simp only [dyFew,fastPart,fastSum_eq,fastMag_eq] at hh
  exact sub_ne_zero.mp (ht ▸ hh : a (p*2^r)-1≠0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma dy_few_calc : dyFew 47 10 ∧ dyFew 79 8 ∧ dyFew 7 6 := by
  unfold dyFew
  decide +kernel




lemma dy_low_digit {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 4  ≤  s)
    (hl : 2^(2*s)<24*p) (hu : 3*p  ≤  2^(2*s)+1)
    (h3 : ¬3 ∣ p*2^(2*s)) (he : a (p*2^(2*s))=1) :
    (p+1)*64=3*2^(2*s) ∨ 2^(2*(s-2)) ∣ p+1 := by
  have hk : 256  ≤  2^(2*s) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ 2*s)
  have hp4 : p%4=3 := by omega
  have hb := dy_edge (by omega : 2 ≤ 2*s) hp hp4 (by omega : p+1 < 3*2^(2*s))
  have hh : 2^(3+(2*s-3)) ∣ 2^(2*s) := by rw [show 3+(2*s-3)=2*s by omega]
  have hb' := choose_front Nat.prime_two hh (by omega) (by omega : 1 < 3*p)
    (by norm_num;omega)
  rw [show 2*s-3+1=2*s-2 by omega] at hb'
  have hd : (2:ℤ)^(2*s-2) ∣ boundary 2 (2*s) 3 p :=
    (dvd_add_left hb').mp ((pow_dvd_pow _ (by omega : 2*s-2  ≤  2*s-1)).trans hb)
  have hw : 2^(2*s) = 2^(2*(s-3))*64 := by
    rw [show (64:ℕ)=2^6 by decide,← pow_add,show 2*(s-3)+6=2*s by omega]
  by_cases h : 64*p  ≤  3*2^(2*s)
  · left
    have hz : 2^(2*(s-3))=2^(2*(s-3)-2)*4 := by
      rw [show (4:ℕ)=2^2 by decide,← pow_add,show 2*(s-3)-2+2=2*(s-3) by omega]
    obtain ⟨d,hd'⟩ := dy_digits hp hp4 h3 he (by omega : s-3 ≤ s)
      ((pow_dvd_pow _ (by omega : s+(s-3)  ≤  2*s-2)).trans hd) (by omega)
    have h1 : 3  ≤  d := by
      by_contra! h'
      have := Nat.mul_le_mul_left (2^(2*(s-3))) (show d ≤ 2 by omega)
      omega
    have h2 : d ≤ 3 := by
      by_contra! h'
      have := Nat.mul_le_mul_left (2^(2*(s-3))) (show 4 ≤ d by omega)
      omega
    rw [show d=3 by omega] at hd'
    omega
  right
  have hz : 2*(s-2)-2=2*(s-3) := by omega
  exact dy_digits hp hp4 h3 he (by omega) (by rw [show s+(s-2)=2*s-2 by omega];exact hd)
    (by rw [hz];omega)




lemma dy_low_next {p r : ℕ} (hp : p.Prime) (hp8 : p%8=7)
    (h3 : ¬3 ∣ p*2^r) (he : a (p*2^r)=1) (hd : p+1 ∣ 3*2^r) :
    p*(p-1) ≤ 6*2^r := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  have hc := (Nat.coprime_two_left.mpr ho).pow_left r
  have hv : p+1 ∣ 2^r ∨ 3 ∣ p+1 := by
    by_cases hh : 3 ∣ p+1
    · exact .inr hh
    exact .inl ((Nat.prime_three.coprime_iff_not_dvd.mpr hh).symm.dvd_of_dvd_mul_left hd)
  have hh := sign_next_prime (k:=0) (r:=1) hp ho hc (by decide)
    (by simpa [mul_comm] using h3) (by simpa [mul_comm] using he)
    (by simpa using hd) (by simpa using hv)
  norm_num at hh
  omega

lemma dy_low_options {p D : ℕ} (hd : 16 ≤ D) (hm : D%3=1)
    (hl : 3*p ≤ 16*D+1) (hp : ¬3 ∣ p) (hw : D ∣ p+1) :
    p+1=2*D ∨ p+1=3*D ∨ p+1=5*D := by
  obtain ⟨d,he⟩ := hw
  have hu : d ≤ 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left D (show 6 ≤ d by omega)
    omega
  interval_cases d <;> omega

lemma dy_low_few : dyFew 31 8 ∧ dyFew 47 8 := by
  unfold dyFew
  decide +kernel




lemma dy_low_exclusion {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 4 ≤ s)
    (hl : 2^(2*s)<24*p) (hu : 3*p ≤ 2^(2*s)+1)
    (h3 : ¬3 ∣ p*2^(2*s)) : a (p*2^(2*s))≠1 := by
  intro he
  have h3p : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h _)
  have hk : 256 ≤ 2^(2*s) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ 2*s)
  have hk' : 16 ≤ 2^(2*(s-2)) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4 ≤ 2*(s-2))
  have hr : 2*s=2*(s-2)+4 := by omega
  have hz : 2^(2*s)=16*2^(2*(s-2)) := by rw [hr,pow_add,mul_comm];rfl
  have hb : p+1 ∣ 3*2^(2*s) → p ≤ 144 := by
    intro hd
    have hh := dy_low_next hp hp8 h3 he hd
    by_contra! h
    have := Nat.mul_le_mul_left p (show 144 ≤ p-1 by omega)
    nlinarith
  rcases dy_low_digit hp hp8 hs hl hu h3 he with hw|hw
  · have hp' := hb ⟨64,hw.symm⟩
    have hs' : s ≤ 5 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 12 ≤ 2*s)
      omega
    interval_cases s <;> norm_num at hw
    · omega
    rw [show p=47 by omega] at he
    exact dy_few (by decide) (by decide) (by decide) dy_few_calc.1 he
  have ho := dy_low_options hk' (dy_mod_three _) (by omega) h3p hw
  by_cases hs4 : s=4
  · subst s
    norm_num at ho
    rcases ho with h|h|h
    · rw [show p=31 by omega] at he
      exact dy_few (by decide) (by decide) (by decide) dy_low_few.1 he
    · rw [show p=47 by omega] at he
      exact dy_few (by decide) (by decide) (by decide) dy_low_few.2 he
    rw [show p=79 by omega] at he
    exact dy_few (by decide) (by decide) (by decide) dy_few_calc.2.1 he
  have hD : 64 ≤ 2^(2*(s-2)) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6 ≤ 2*(s-2))
  rcases (show (p+1=2*2^(2*(s-2)) ∨ p+1=3*2^(2*(s-2))) ∨ p+1=5*2^(2*(s-2)) by tauto) with h|h
  · have hd : p+1 ∣ 3*2^(2*s) := by
      rcases h with h|h
      · exact ⟨24,by omega⟩
      · exact ⟨16,by omega⟩
    have hh := dy_low_next hp hp8 h3 he hd
    have := Nat.mul_le_mul_left p (show 126 ≤ p-1 by omega)
    nlinarith [show 2^(2*s) ≤ 8*(p+1) by omega,show 127 ≤ p by omega]
  rw [hr] at he
  exact dy_short hp hD rfl h he




lemma dy_first_two {p s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : s ≤ 2) : a (p*2^(2*s)) ≠ 1 := by
  by_cases hs0 : s=0
  · subst s
    simpa using prime_cofactor hp hp3 0
  have h4 : 4 ∣ 2^(2*s) := pow_dvd_pow 2 (by omega : 2 ≤ 2*s)
  have h3 : ¬3 ∣ p*2^(2*s) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  by_cases hb : 3*2^(2*s)<p
  · simpa [mul_comm] using large_even_four (k:=0) hp (by positivity) h4 (by rwa [mul_comm]) hb
  have hl := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*s ≤ 4)
  have hh := Nat.mul_le_mul (by omega : p≤48) hl
  have hp0 := hp.pos
  intro he
  obtain ⟨k,hk⟩ := (checked_prefix (by positivity) (by omega : p*2^(2*s) ≤ 1000)).mp he
  have hd : 2 ∣ 3^k := hk ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : 2*s≠0)) p
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd)

theorem dy_seven {p : ℕ} (hp : p.Prime) (hp8 : p%8=7) (s : ℕ) :
    a (p*2^(2*s)) ≠ 1 := by
  have hp3 : p≠3 := by omega
  have h3 : ¬3 ∣ p*2^(2*s) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  by_cases hs : s ≤ 2
  · exact dy_first_two hp hp3 hs
  by_cases hl : 24*p ≤ 2^(2*s)
  · exact prime_dyad hp hl
  by_cases hu : 3*p ≤ 2^(2*s)+1
  · by_cases hs3 : s=3
    · subst s
      have hp7 : p=7 := by norm_num at hu h3;omega
      subst p
      exact dy_few hp (by decide) (by decide) dy_few_calc.2.2
    exact dy_low_exclusion hp hp8 (by omega) (by omega) hu h3
  exact dy_middle_exclusion hp (by omega) (by omega) (by omega) h3




lemma even_anti {M : ℕ} (hs : ¬IsSquare M) : Even M.divisorsAntidiagonal.card := by
  let S := M.divisorsAntidiagonal
  change Even S.card
  let p : ℕ × ℕ → Prop := fun z => z.1 < z.2
  have flip (z : ℕ × ℕ) (hz : z ∈ S) : z.swap ∈ S ∧ z.1≠z.2 := by
    obtain ⟨h1,h2⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm _ _).trans h1,h2⟩,?_⟩
    intro h
    rw [h] at h1
    exact hs ⟨_,h1.symm⟩
  have h : (S.filter p).card = (S.filter (fun z => ¬p z)).card := by
    refine card_bij' (fun z _ => z.swap) (fun z _ => z.swap) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(flip z h1).1,not_lt.mpr (le_of_lt h2)⟩
    · intro z hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(flip z h1).1,lt_of_le_of_ne (le_of_not_gt h2) (flip z h1).2.symm⟩
    · intros;rfl
    · intros;rfl
  rw [← card_filter_add_card_filter_not (s:=S) p,h]
  exact ⟨_,rfl⟩

lemma odd_zero_reduce {α : Type*} [DecidableEq α] (w : α → ℤ) (S : Finset α)
    (hs : Odd S.card) (he : ∑ z ∈ S, w z=0) :
    ∃ T ⊆ S, Odd T.card ∧ ∑ z ∈ T, w z=0 ∧ ∀ i ∈ T, ∀ j ∈ T, i≠j → w i+w j≠0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, ∀ j ∈ S, i≠j → w i+w j≠0
    · exact ⟨S,Subset.rfl,hs,he,h⟩
    push Not at h
    obtain ⟨i,hi,j,hj,hij,hij'⟩ := h
    have hj' := mem_erase.mpr ⟨Ne.symm hij,hj⟩
    have hodd : Odd ((S.erase i).erase j).card := by
      rw [card_erase_of_mem hj',card_erase_of_mem hi,Nat.odd_iff]
      rw [Nat.odd_iff] at hs
      have h1 := card_pos.mpr (show (S.erase i).Nonempty from ⟨j,hj'⟩)
      rw [card_erase_of_mem hi] at h1
      omega
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj'] at he
    have hsub := Finset.ssubset_of_ssubset_of_subset (erase_ssubset hj') (erase_subset i S)
    obtain ⟨T,hT,hh⟩ := ih _ hsub hodd (by omega)
    exact ⟨T,Subset.trans hT hsub.1,hh⟩




lemma fac_extend {a b P : ℕ} (hab : a ≤ b) (hb : b ≤ P) :
    ∃ v : ℕ, 0<v ∧ v ≤ P^(b-a) ∧ b.factorial=a.factorial*v := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨1,by decide,by simp,by simp⟩
  | succ b h ih =>
    obtain ⟨v,hv,hv',he⟩ := ih (by omega)
    refine ⟨v*(b+1),by positivity,?_,?_⟩
    · rw [show b+1-a=b-a+1 by omega,pow_succ]
      exact Nat.mul_le_mul hv' hb
    rw [Nat.factorial_succ,he];ring

lemma bin_ratio {A B k l P : ℕ} (h : B ≤ A) (hk : k ≤ l) (hl : l ≤ B) (hp : A ≤ P) :
    ∃ z : ℕ, 0 < z ∧ z ≤ P^(A-B+(l-k)) ∧ A.choose k ∣ B.choose l*z := by
  obtain ⟨x,hx,hx',he⟩ := fac_extend h hp
  obtain ⟨y,hy,hy',hf⟩ := fac_extend hk (by omega : l ≤ P)
  obtain ⟨w,_,_,hg⟩ := fac_extend (by omega : B-l ≤ A-k) (by omega : A-k ≤ P)
  refine ⟨x*y,by positivity,by rw [pow_add];exact Nat.mul_le_mul hx' hy',w,?_⟩
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ A by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial hl
  rw [hg,he,← h2,hf] at h1
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (B-l)))
  linear_combination -h1

lemma mag_ratio {a b P : ℕ} (h : magClose P a b) (hd : b ≤ 2*a) :
    ∃ z : ℕ, 0<z ∧ z ≤ P^(37*(b-a)) ∧ mag P a ∣ mag P b*z := by
  obtain ⟨ha,hab,h1,h2,hb,hP,_⟩ := h
  let A := P/a
  let B := P/b
  have he : a*A=P := Nat.mul_div_cancel' h1
  have hf : b*B=P := Nat.mul_div_cancel' h2
  have hba : B ≤ A := Nat.div_le_div_left hab.le ha
  have hb0 := ha.trans hab
  have hl : B ≤ 36*a := by
    apply (Nat.mul_le_mul_left_iff hb0).mp
    rw [hf]
    nlinarith
  have hgap : A-B ≤ 36*(b-a) := by
    apply (Nat.mul_le_mul_left_iff ha).mp
    have hh := Nat.mul_le_mul_right (b-a) hl
    zify [hab.le,hba] at hh he hf ⊢
    nlinarith
  obtain ⟨z,hz,hz',hw⟩ := bin_ratio hba (by omega : a-1 ≤ b-1) (by unfold B;omega)
    (Nat.div_le_self P a)
  exact ⟨z,hz,hz'.trans (Nat.pow_le_pow_right (by rw [← hf];exact Nat.mul_pos hb0 (hb0.trans hb) : 0<P) (by omega)),hw⟩




lemma mag_divides {P d e : ℕ} (hd : 0 < d) (he : 0 < e) (heq : P=d*e) (hne : d ≠ e) :
    mag P (min d e) ≤ P^2 ∨ (mag P (min d e):ℤ) ∣ B d e := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : P=x*y) :
      mag P x ≤ P^2 ∨ (mag P x:ℤ) ∣ B y x := by
    rw [mag_prod hx h]
    rcases eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|h2
    · left
      rw [← Nat.choose_symm (by omega : x-1 ≤ x+1),show x+1-(x-1)=2 by omega]
      have hu : x+1 ≤ P := h.symm ▸ Nat.le_mul_of_pos_left _ hx
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans ((Nat.mul_le_mul hu (by omega : x+1-1 ≤ P)).trans (by rw [sq]))
    right
    rw [B,F,F,Nat.choose_eq_zero_of_lt (by omega : x < y-1),Nat.cast_zero,mul_zero,sub_zero]
    exact dvd_mul_left _ _
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,show B d e = -B e d by unfold B;ring,dvd_neg]
    exact aux hd h heq
  rw [min_eq_right h.le]
  exact aux he h (heq.trans (mul_comm _ _))

lemma mag_pair_lower {a b P : ℕ} {v w : ℤ} (hp : 0 < P) (h : magClose P a b) (hd : b ≤ 2*a)
    (hv : mag P a ≤ P^2 ∨ (mag P a:ℤ) ∣ v)
    (hw : mag P b ≤ P^2 ∨ (mag P b:ℤ) ∣ w) (hne : v+w≠0) :
    (mag P a:ℤ) ≤ (2*P:ℤ)^(37*(b-a)) * |v+w| := by
  have h0 := h.2.1
  have hp' : 1 ≤ (P:ℤ) := by omega
  have h1 : 1 ≤ |v+w| := by have := abs_pos.mpr hne;omega
  have hl : (4*P:ℤ)*P^2 ≤ (2*P:ℤ)^(37*(b-a)) * |v+w| := by
    calc
      _ ≤ (2*P:ℤ)^3 := by nlinarith [show 0 ≤ (P:ℤ)^3 by positivity]
      _ ≤ _ := by
        rw [← mul_one ((2*P:ℤ)^3)]
        exact mul_le_mul (pow_le_pow_right₀ (by omega) (by omega)) h1 (by decide) (by positivity)
  rcases hv with hv|hv
  · apply le_trans _ hl
    exact le_trans (by exact_mod_cast hv : (mag P a:ℤ) ≤ (P:ℤ)^2)
      (le_mul_of_one_le_left (by positivity) (by omega))
  rcases hw with hw|hw
  · apply le_trans _ hl
    exact_mod_cast h.2.2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ hw)
  obtain ⟨z,hz,hz',hz''⟩ := mag_ratio h hd
  have h2 : (mag P a:ℤ) ∣ (v+w)*z := by
    rw [add_mul]
    apply dvd_add (dvd_mul_of_dvd_left hv _)
    exact dvd_trans (by exact_mod_cast hz'' : (mag P a:ℤ) ∣ mag P b*(z:ℤ)) (mul_dvd_mul hw (dvd_refl _))
  have h3 := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hne (by positivity : (z:ℤ)≠0))) (show (mag P a:ℤ) ∣ |(v+w)*z| by rcases le_total 0 ((v+w)*z) with h|h; rwa [abs_of_nonneg h];rwa [abs_of_nonpos h,dvd_neg])
  rw [abs_mul,Nat.abs_cast,mul_comm] at h3
  apply h3.trans
  gcongr
  exact_mod_cast hz'.trans (Nat.pow_le_pow_left (by omega : P≤2*P) _)




lemma tri_third {α : Type*} [DecidableEq α] {S : Finset α} {w : α → ℤ} {i j : α}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i≠j)
    (he : ∑ z ∈ S,w z=0) (hne : w i+w j≠0) :
    ∃ k ∈ S, k≠i ∧ k≠j ∧ |w i+w j| ≤ S.card*|w k| := by
  let T := (S.erase i).erase j
  have hj' := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj'] at he
  have hh : ∑ z ∈ T,w z=-(w i+w j) := by unfold T;omega
  have ht : T.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hh
    omega
  obtain ⟨k,hk,hm⟩ := T.exists_max_image (fun z => |w z|) ht
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  obtain ⟨hki,hk''⟩ := mem_erase.mp hk'
  refine ⟨k,hk'',hki,hkj,?_⟩
  have ht' := abs_sum_le_sum_abs w T
  rw [hh,abs_neg] at ht'
  refine ht'.trans ((sum_le_sum hm).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  gcongr
  exact (Subset.trans (erase_subset j _) (erase_subset i S))

def magThird (P a b c : ℕ) : Prop :=
  0 < c ∧ c≠a ∧ c≠b ∧ c ∣ P ∧ c<P/c ∧
    mag P a ≤ (2*P)^(37*(b-a)+1) * mag P c

lemma tri_mag {P a b c : ℕ} {v w u : ℤ} (hp : 0 < P) (h : magClose P a b) (hd : b ≤ 2*a)
    (hv : mag P a ≤ P^2 ∨ (mag P a:ℤ) ∣ v)
    (hw : mag P b ≤ P^2 ∨ (mag P b:ℤ) ∣ w) (hne : v+w≠0)
    (h1 : |v+w| ≤ P*|u|) (h2 : |u| ≤ 2*mag P c) :
    mag P a ≤ (2*P)^(37*(b-a)+1)*mag P c := by
  have hh := mag_pair_lower hp h hd hv hw hne
  have hr := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have ht := hh.trans (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [pow_succ,mul_assoc,mul_assoc,show 2*(P*mag P c)=P*(2*mag P c) by ring]
  exact_mod_cast ht



theorem tri_needed {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (he : a (3^k*M)=1) (hs : ¬IsSquare M) :
    ∃ i j, magClose (3* (3^k*M)) i j ∧
      (j ≤ 2*i → ∃ c, magThird (3*(3^k*M)) i j c) := by
  rw [← mul_assoc,← pow_succ']
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal.erase (1,M)
  have hM0 : 0 < M := by omega
  have ht : 2 < t := by
    have : 0 < 3^k := by positivity
    dsimp [t];rw [pow_succ];omega
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hmem {z : ℕ × ℕ} (hz : z ∈ S) : z ∈ M.divisorsAntidiagonal := mem_of_mem_erase hz
  have hpos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < t*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hmem hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hmem hz))⟩
  have hh := paired (k := k) hM0 h3
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM0.ne'⟩
  have h2 : B (t*M) 1 = 1 := by
    have hu := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hu
  rw [he,← sum_erase_add _ _ h1, h2] at hh

  let P := t*M
  let Z : ℕ × ℕ → ℕ := fun z => min (t*z.2) z.1
  let W : ℕ × ℕ → ℤ := fun z => B (t*z.2) z.1
  have hp : 0 < P := Nat.mul_pos (by omega) hM0
  have hd (z : ℕ × ℕ) (hz : z ∈ S) : P=t*z.2*z.1 := by
    unfold P;rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];ring
  have aux (z : ℕ × ℕ) (hz : z ∈ S) : Z z ∣ P ∧ Z z < P/Z z ∧ 0 < mag P (Z z) ∧
      (mag P (Z z):ℤ) ≤ |W z| ∧ |W z| ≤ 2*mag P (Z z) := by
    apply mag_unequal (hpos hz).1 (hpos hz).2 (hd z hz)
    intro h
    apply h3
    rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1,← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht3 _) _
  have hinj : Set.InjOn Z ↑S := (min_inj (by omega) ht3 h3).mono (erase_subset _ _)
  have hpos' (z : ℕ × ℕ) (hz : z ∈ S) : 0 < Z z ∧ Z z ≤ P ∧ 0 < |W z| := by
    obtain ⟨h,_,h1,h2,_⟩ := aux z hz
    exact ⟨lt_min (hpos hz).1 (hpos hz).2,Nat.le_of_dvd hp h,by omega⟩

  have hs' : Odd S.card := by
    have := even_anti hs
    rw [Nat.even_iff] at this
    have h0 := card_pos.mpr (show M.divisorsAntidiagonal.Nonempty from ⟨_,h1⟩)
    rw [Nat.odd_iff,show S=M.divisorsAntidiagonal.erase (1,M) by rfl,card_erase_of_mem h1]
    omega
  have hsum : ∑ z ∈ S,W z=0 := add_right_cancel (hh.symm.trans (zero_add _).symm)
  obtain ⟨T,hT,hod,hzero,hne⟩ := odd_zero_reduce W S hs' hsum
  have ht0 : T.Nonempty := card_pos.mp hod.pos
  have ht' : T.card ≤ P := (card_le_card
    (Subset.trans hT (erase_subset _ _))).trans ((card_anti_le M).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<t)))
  have hdv (z : ℕ × ℕ) (hz : z ∈ S) : mag P (Z z) ≤ P^2 ∨ (mag P (Z z):ℤ) ∣ W z := by
    apply mag_divides (hpos hz).1 (hpos hz).2 (hd z hz)
    intro h
    apply h3
    rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1,← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht3 _) _
  obtain ⟨i,hi,j,hj,hij,hp',hji,hw⟩ := mag_leader (P:=P) T Z W ht0 (hinj.mono hT)
    (fun z hz => hpos' z (hT hz))
    (fun z hz hl => abs_B_min (hpos (hT hz)).1 (hpos (hT hz)).2 (hd z (hT hz))
      (by unfold Z at hl;omega)) hzero
  obtain ⟨l,hl,hli,hlj,hl'⟩ := tri_third hi hj hij hzero (hne i hi j hj hij)
  have hl'' := hl'.trans (mul_le_mul_of_nonneg_right
    (show (T.card:ℤ) ≤ P by exact_mod_cast ht') (abs_nonneg _))
  have hn := hne i hi j hj hij
  replace hi := hT hi
  replace hj := hT hj
  replace hl := hT hl
  have hli' : Z l≠Z i := fun h => hli (hinj hl hi h)
  have hlj' : Z l≠Z j := fun h => hlj (hinj hl hj h)
  obtain ⟨hl1,hl2,_,_,hl5⟩ := aux l hl
  obtain ⟨hi1,hi2,hi3,hi4,hi5⟩ := aux i hi
  obtain ⟨hj1,hj2,hj3,hj4,hj5⟩ := aux j hj
  have ha : mag P (Z i) ≤ 4*P*mag P (Z j) := by
    have h : (mag P (Z i):ℤ) ≤ 4*P*mag P (Z j) := by
      nlinarith [mul_le_mul_of_nonneg_left hj5 (show (0:ℤ) ≤ P by omega)]
    exact_mod_cast h
  have hb : mag P (Z j) ≤ 4*P*mag P (Z i) := by
    have h : mag P (Z j) ≤ 2*mag P (Z i) := by omega
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  rcases lt_or_gt_of_ne (fun h => hij (hinj hi hj h) : Z i ≠ Z j) with h|h
  · rw [max_eq_right h.le] at hp'
    have hc : magClose P (Z i) (Z j) := ⟨(hpos' i hi).1,h,hi1,hj1,hj2,hp',ha,hb⟩
    exact ⟨_,_,hc,fun hu => ⟨Z l,(hpos' l hl).1,hli',hlj',hl1,hl2,
      tri_mag hp hc hu (hdv i hi) (hdv j hj) hn hl'' hl5⟩⟩
  rw [max_eq_left h.le] at hp'
  have hc : magClose P (Z j) (Z i) := ⟨(hpos' j hj).1,h,hj1,hi1,hi2,hp',hb,ha⟩
  rw [add_comm (W i)] at hn hl''
  exact ⟨_,_,hc,fun hu => ⟨Z l,(hpos' l hl).1,hlj',hli',hl1,hl2,
    tri_mag hp hc hu (hdv j hj) (hdv i hi) hn hl'' hl5⟩⟩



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




lemma bell_second {P T z : ℝ} (hz : 0<z) (hp : z^2 < P) (ht : z ≤ T) :
    ∃ d, HasDerivAt (fun t => -T*bellSlope (P/t^2)-2*t) d z ∧ 0 ≤ d := by
  have hP : 0<P := by nlinarith
  have hu : 1<P/z^2 := (one_lt_div (by positivity : 0<z^2)).mpr hp
  obtain ⟨d,hd,hd'⟩ := bell_slope_deriv hu
  have hr : HasDerivAt (fun t : ℝ => P/t^2) (-(2*(P/z^2)/z)) z := by
    convert! (hasDerivAt_const z P).div ((hasDerivAt_id' z).pow 2) (pow_ne_zero 2 hz.ne') using 1
    norm_num
    field_simp
  refine ⟨_,((hd.comp z hr).const_mul (-T)).sub ((hasDerivAt_id' z).const_mul 2),?_⟩
  have ht' := hz.trans_le ht
  have h := (div_le_iff₀ (by positivity : 0<P/z^2)).mp hd'
  have h1 := mul_le_mul_of_nonneg_left h ht'.le
  rw [mul_one] at h1
  field_simp at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg z)]

lemma bell_curve {P T a c : ℝ} (ha : 0 < a) (hc : c^2<P) (ht : c ≤ T) :
    ConvexOn ℝ (Set.Icc a c) (fun t => -T*bell P t-t^2) := by
  have h (z : ℝ) (hz : z ∈ Set.Icc a c) : z^2 < P := by
    have := ha.trans_le hz.1
    exact lt_of_le_of_lt (by gcongr;exact hz.2) hc
  let f' := fun t : ℝ => -T*bellSlope (P/t^2)-2*t
  apply convex_of_slopes (convex_Icc _ _) _ f' (deriv f')
  · intro z hz
    convert! ((bell_deriv (ha.trans_le hz.1) (h z hz)).const_mul (-T)).sub
      ((hasDerivAt_id' z).pow 2) using 1
    simp [f']
  · intro z hz
    obtain ⟨d,hd,_⟩ := bell_second (ha.trans_le hz.1) (h z hz) (hz.2.trans ht)
    rw [show deriv f' z=d from hd.deriv]
    exact hd
  intro z hz
  obtain ⟨d,hd,hd'⟩ := bell_second (ha.trans_le hz.1) (h z hz) (hz.2.trans ht)
  rwa [show deriv f' z=d from hd.deriv]




lemma bell_chord {P T a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hc : c^2<P) (ht : c ≤ T) :
    (b-a)*(c-b)*((b-a)+(c-b)) ≤
      T*((c-b)*(bell P b-bell P a)+(b-a)*(bell P b-bell P c)) := by
  have hac := hab.trans hbc
  have hs := (bell_curve ha hc ht).secant_mono (Set.left_mem_Icc.mpr hac.le)
    (show b ∈ Set.Icc a c from ⟨hab.le,hbc.le⟩) (Set.right_mem_Icc.mpr hac.le)
    hab.ne' hac.ne' hbc.le
  rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hac)] at hs
  linear_combination hs

lemma bell_distance {T d w L m n : ℝ} (ht : 0<T) (hd : 1 ≤ d) (hw : 0 ≤ w)
    (hl : 0 ≤ L) (hw' : w ≤ d^2) (hm : m ≤ 4*L) (hn : n ≤ 45*d*L)
    (hh : d*w*(d+w) ≤ T*(w*m+d*n)) : w^2 ≤ T*(49*d*L) := by
  have hd' : 0 < d := by linarith
  apply (mul_le_mul_iff_right₀ hd').mp
  have hh' : w*m+d*n ≤ d^2*(4*L)+d*(45*d*L) :=
    add_le_add ((mul_le_mul_of_nonneg_left hm hw).trans
      (mul_le_mul_of_nonneg_right hw' (by positivity))) (mul_le_mul_of_nonneg_left hn hd'.le)
  have he := hh.trans (mul_le_mul_of_nonneg_left hh' ht.le)
  linarith only [he,show 0 ≤ d^2*w by positivity]



lemma bell_rate_cmp {m P a b c d : ℕ} (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hd : c < d)
    (hab : P=a*b) (hcd : P=c*d) (hm : mag P a ≤ (2*P)^m*mag P c) :
    binEntropy a b - binEntropy c d ≤ (m+3:ℝ)*Real.log (2*P:ℝ) := by
  have hp : 0 < P := by rw [hab];exact Nat.mul_pos ha (by omega)
  have h1 := (rate_prev (D:=1) ha hb (by decide) (show b ≤ P from hab.symm ▸ Nat.le_mul_of_pos_left b ha)).2
  have h2 := (rate_prev (D:=1) hc hd (by decide) (show d ≤ P from hcd.symm ▸ Nat.le_mul_of_pos_left d hc)).1
  simp only [scaledC,mul_one,pow_one] at h1 h2
  rw [mag_prod ha hab,mag_prod hc hcd] at hm
  have h3 : rateNum b*rateDen c d ≤ (2*P)^(m+3)*rateNum d*rateDen a b := by
    calc
      _ ≤ (P+1)*P*(((2*P)^m*d.choose (c-1))*rateDen a b)*rateDen c d :=
        (Nat.mul_le_mul_right _ h1).trans (by gcongr)
      _ = (P+1)*P*((2*P)^m)*(d.choose (c-1)*rateDen c d)*rateDen a b := by ring
      _ ≤ (2*P)*P*((2*P)^m)*(P*rateNum d)*rateDen a b := by gcongr;omega
      _ = (2*P)^m*(2*P^3)*rateNum d*rateDen a b := by ring
      _ ≤ _ := by rw [pow_add, mul_pow 2 P 3];gcongr;decide
  have h4 := rate_num_pos (by omega : 0 < b)
  have h5 := rate_den_pos ha hb
  have h6 := rate_num_pos (by omega : 0 < d)
  have h7 := rate_den_pos hc hd
  have h := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr h3)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at h
  rw [← ent_rate_log ha hb,← ent_rate_log hc hd]
  norm_num at h
  linarith


lemma bell_eval {P a : ℕ} (ha : 0<a) (hd : a ∣ P) :
    bell P a = binEntropy a ↑(P/a) := by
  rw [bell, Nat.cast_div hd (by positivity)]



lemma bell_spread {P T a b c L W : ℝ} (ha : 0 < a) (hd : 1 ≤ b-a)
    (hc : 0 < c) (hbP : b^2<P) (hcP : c^2<P) (hP : P ≤ T^2) (hT : 0<T)
    (ht : T ≤ (b-a)^2) (hl : 0 ≤ L) (hh : |bell P a-bell P b| ≤ 4*L)
    (hn : bell P a-bell P c ≤ (37*(b-a)+4)*L)
    (hw : b-a ≤ W) (hw' : T*(49*(b-a)*L) ≤ W^2) :
    |c-a| ≤ 2*W ∧ |c-b| ≤ 2*W := by
  have ha' : a<b := by linarith
  have hb : b ≤ T := by nlinarith
  have hc' : c ≤ T := by nlinarith
  rw [abs_le] at hh
  have h1 : b < c → c-b ≤ W := by
    intro h
    have hs := bell_chord ha ha' h hcP hc'
    have h2 : bell P b-bell P c ≤ 45*(b-a)*L := by nlinarith [mul_le_mul_of_nonneg_right hd hl]
    have h3 := bell_distance hT hd (by linarith : 0 ≤ c-b) hl (by linarith)
      (by linarith : bell P b-bell P a ≤ 4*L) h2 hs
    nlinarith
  have h2 : c < a → a-c ≤ W := by
    intro h
    have hs := bell_chord hc h ha' hbP hb
    have h3 : bell P a-bell P c ≤ 45*(b-a)*L := by nlinarith [mul_le_mul_of_nonneg_right hd hl]
    have h4 := bell_distance hT hd (by linarith : 0 ≤ a-c) hl (by linarith) hh.2 h3
      (by convert! hs using 1 <;>ring)
    nlinarith
  rw [abs_le,abs_le]
  rcases lt_or_ge b c with h|h
  · specialize h1 h
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rcases lt_or_ge c a with h'|h'
  · specialize h2 h'
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩




lemma mag_spread {P a b c : ℕ} {T L W : ℝ} (hp : 0<P) (h : magClose P a b)
    (hh : magThird P a b c) (hP : (P:ℝ) ≤ T^2) (hT : 0<T)
    (ht : T ≤ ((b:ℝ)-a)^2) (hl : Real.log (2*P:ℝ) ≤ L)
    (hw : (b:ℝ)-a ≤ W) (hw' : T*(49*((b:ℝ)-a)*L) ≤ W^2) :
    |(c:ℝ)-a| ≤ 2*W ∧ |(c:ℝ)-b| ≤ 2*W := by
  obtain ⟨ha,hab,hda,hdb,hb,_,h1,h2⟩ := h
  obtain ⟨hc,_,_,hdc,hc',h3⟩ := hh
  have hb0 := ha.trans hab
  have ha' : a < P/a := hab.trans (hb.trans_le (Nat.div_le_div_left hab.le ha))
  have haP := (Nat.mul_div_cancel' hda).symm
  have hbP := (Nat.mul_div_cancel' hdb).symm
  have hcP := (Nat.mul_div_cancel' hdc).symm
  have hs {z : ℕ} (hz : 0 < z) (hz' : z < P/z) (he : P=z*(P/z)) : (z:ℝ)^2 < P := by
    have ht := Nat.mul_lt_mul_of_pos_left hz' hz
    rw [← he,← sq] at ht
    exact_mod_cast ht
  have hd : 1 ≤ (b:ℝ)-a := by exact le_sub_iff_add_le.mpr (by exact_mod_cast (by omega : 1+a≤b))
  apply bell_spread (by positivity) hd (by positivity) (hs hb0 hb hbP) (hs hc hc' hcP)
    hP hT ht ((Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*P))).trans hl)
    _ _ hw hw'
  · rw [bell_eval ha hda,bell_eval hb0 hdb,abs_le]
    constructor
    · linarith [ent_rate_cmp hb0 hb ha ha' hbP haP h2]
    exact (ent_rate_cmp ha ha' hb0 hb haP hbP h1).trans (by linarith)
  rw [bell_eval ha hda,bell_eval hc hdc]
  have h := bell_rate_cmp ha ha' hc hc' haP hcP h3
  push_cast [Nat.cast_sub hab.le] at h
  have hm := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 37*((b:ℝ)-a)+4)
  linarith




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

lemma bell_negative {u : ℝ} (hu : 1<u) (hu' : u ≤ 2) : bellSlope u ≤ -1 := by
  have hp : 0<u := by linarith
  have hm : 0<u-1 := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hm hp)
  rw [Real.log_div hm.ne' hp.ne'] at h1
  have hh := mul_le_mul_of_nonneg_left h1 hp.le
  rw [mul_sub _ (_/_) _,mul_div_cancel₀ _ hp.ne'] at hh
  unfold bellSlope
  linarith [Real.log_le_sub_one_of_pos hm]

lemma tune_start {g h x : ℝ} (hg : 0<g) (hh : g<h) (hx : 0<x) :
    entSlope g h x x = -(g * bellSlope (h/g)) := by
  have hh' := hg.trans hh
  have hp := sub_pos.mpr hh
  unfold entSlope bellSlope
  rw [← sub_mul,show h/g-1=(h-g)/g by field_simp,Real.log_mul hh'.ne' hx.ne',Real.log_mul hp.ne' hx.ne',
    Real.log_mul hg.ne' hx.ne', Real.log_div hp.ne' hg.ne',Real.log_div hh'.ne' hg.ne']
  field_simp
  ring




lemma tune_curve {g h x z : ℝ} (hg : 0<g) (hh : 2*g ≤ h) (hx : 0<x)
    (hz : x ≤ z) (hu : 2*z ≤ 3*x) :
    entCurve g h x z ≤ 16*g*(z-x)/x^2 := by
  have hh' : 0<h := by linarith
  have hz' := hx.trans_le hz
  have hp := sub_nonneg.mpr hz
  have h1 : h*x/4 ≤ h*x-g*z := by nlinarith
  have h2 : h*x/2 ≤ h*z-g*x := by nlinarith
  have h3 : x*(h*x/4)*(h*x/2) ≤ z*(h*x-g*z)*(h*z-g*x) := by
    exact mul_le_mul (mul_le_mul hz h1 (by positivity) hz'.le) h2 (by positivity)
      (mul_nonneg hz'.le ((by positivity : 0 ≤ h*x/4).trans h1))
  unfold entCurve
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h3) (by positivity)]
  calc
    _ ≤ g*(h*x)*((2*h)*(z-x))*x^2 := by gcongr;linarith
    _ = 16*g*(z-x)*(x*(h*x/4)*(h*x/2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

lemma tune_points {g h x y : ℝ} (hg : 0<g) (hx : 0<x) (hxy : x<y) (hgy : g*y<h*x) :
    ∃ u z, x<z ∧ z<u ∧ u<y ∧ entSlope g h x u =
      entDiff g h x y / (y-x) ∧ entSlope g h x u - entSlope g h x x =
      entCurve g h x z * (u-x) := by
  have hh (z : ℝ) (hz : z ∈ Set.Icc x y) := entDiff_deriv hg hx hz.1
    ((mul_le_mul_of_nonneg_left hz.2 hg.le).trans_lt hgy)
  obtain ⟨u,hu,h1⟩ := exists_hasDerivAt_eq_slope _ _ hxy
    (fun z hz => (hh z hz).continuousAt.continuousWithinAt)
    (fun z hz => hh z (Set.Ioo_subset_Icc_self hz))
  have h' (z : ℝ) (hz : z ∈ Set.Icc x u) := entSlope_deriv hg hx hz.1
    ((mul_le_mul_of_nonneg_left (hz.2.trans hu.2.le) hg.le).trans_lt hgy)
  obtain ⟨z,hz,h2⟩ := exists_hasDerivAt_eq_slope _ _ hu.1
    (fun z hz => (h' z hz).continuousAt.continuousWithinAt)
    (fun z hz => h' z (Set.Ioo_subset_Icc_self hz))
  rw [show entDiff g h x x = 0 by unfold entDiff;ring,sub_zero] at h1
  rw [eq_div_iff (sub_pos.mpr hu.1).ne'] at h2
  exact ⟨u,z,hz.1,hz.2,hu.2,h1,h2.symm⟩




lemma tune_main {g h x y L R : ℝ} (hg : 0<g) (hh : g<h) (hx : 0<x)
    (hxy : x<y) (hgy : g*y<h*x) (hr : 2≤R)
    (hf : |entDiff g h x y| ≤ L) (hl : L < g*(y-x)) (hd : R^4 ≤ g*(y-x))
    (hd' : R^2*(y-x) ≤ x) :
    |bellSlope (h/g)| *R^4 ≤ L+16 := by
  obtain ⟨u,z,hz,hzu,hu,h1,h2⟩ := tune_points hg hx hxy hgy
  rw [tune_start hg hh hx] at h2
  have hr0 : 0<R := by linarith
  have hr2 : 2*y ≤ 3*x := by nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ R^2 by nlinarith) (sub_nonneg.mpr hxy.le)]
  have hc := entCurve_bound hg hx hz.le
    ((mul_le_mul_of_nonneg_left (hzu.trans hu).le hg.le).trans_lt hgy) (hzu.trans hu).le
  have hc' := (show 0 ≤ g*(z-x)/y^2 from div_nonneg
    (mul_nonneg hg.le (sub_nonneg.mpr hz.le)) (sq_nonneg _)).trans hc
  have hlow := mul_nonneg hc' (sub_nonneg.mpr (hz.trans hzu).le)
  have ht : |entSlope g h x u| *(y-x) ≤ L := by
    rw [h1,abs_div,abs_of_pos (sub_pos.mpr hxy),div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
    exact hf
  have hm := (mul_lt_mul_iff_left₀ (sub_pos.mpr hxy)).mp (ht.trans_lt hl)
  have hh2 : 2*g ≤ h := by
    by_contra! hn
    have hh' := bell_negative ((one_lt_div hg).mpr hh) ((div_le_iff₀ hg).mpr hn.le)
    linarith [mul_le_mul_of_nonneg_left hh' hg.le,(abs_lt.mp hm).2]
  have hv := tune_curve hg hh2 hx hz.le (by linarith : 2*z ≤ 3*x)
  have hh' : entCurve g h x z*(u-x)*R^4 ≤ 16*g := by
    have hzx := sub_nonneg.mpr hz.le
    have hux := sub_nonneg.mpr (hz.trans hzu).le
    calc
      _ ≤ 16*g*(y-x)/x^2*(y-x)*R^4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (hv.trans (by gcongr;linarith)) (by linarith)
          hux (by have := sub_pos.mpr hxy;positivity)
      _ = 16*g*(R^2*(y-x))^2/x^2 := by ring
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        have := sub_pos.mpr hxy
        gcongr
  have ht' : |entSlope g h x u| *R^4 ≤ g*L := by
    apply (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht hg.le
  apply (mul_le_mul_iff_right₀ hg).mp
  rw [← mul_assoc,← abs_of_pos hg,← abs_mul,abs_of_pos hg,← abs_of_pos (by positivity : 0<R^4),
    ← abs_mul,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right (le_of_eq h2) (pow_nonneg hr0.le 4),
    congrArg (fun t => t*R^4) h2,hh',ht',mul_nonneg hlow (pow_nonneg hr0.le 4),
    mul_le_mul_of_nonneg_right (le_abs_self (entSlope g h x u)) (pow_nonneg hr0.le 4),
    mul_le_mul_of_nonneg_right (neg_le_abs (entSlope g h x u)) (pow_nonneg hr0.le 4),hg]




structure Tight (R : ℕ) (L : ℝ) (q : ℝ) : Prop where
  lo : 1 < q
  hi : q ≤ 36
  near : |bellSlope q| * (R:ℝ)^4 ≤ L+16

lemma Tight.span {R : ℕ} {L x y : ℝ} (hx : Tight R L x) (hy : Tight R L y) (hxy : x ≤ y) :
    (y-x)*(R:ℝ)^4 ≤ 72*(L+16) := by
  have hh := mul_le_mul_of_nonneg_right (bell_gap hx.lo hxy hy.hi) (by positivity : 0 ≤ (R:ℝ)^4)
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self (bellSlope y)) (by positivity : 0 ≤ (R:ℝ)^4)
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (bellSlope x)) (by positivity : 0 ≤ (R:ℝ)^4)
  linarith only [hh,h1,h2,hx.near,hy.near]

lemma EntPair.tight {R g h x y : ℕ} {L : ℝ} (e : EntPair (R^30) L g h x y)
    (hr : 2 ≤ R) (hl : L < (R:ℝ)^6)
    (ha : R^13 < g*x) (hd : R^9 < g*(y-x)) (hu : g*(y-x) ≤ R^11) :
    Tight R L ((h:ℝ)/g) := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have hx : (0:ℝ) < x := by exact_mod_cast e.xpos
  have hh : (g:ℝ) < h := by exact_mod_cast e.height.2.1
  have hr0 : 0<R := by omega
  have hr1 : 1 ≤ (R:ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hf : R^2*(y-x) ≤ x := by
    apply (Nat.mul_le_mul_left_iff e.gpos).mp
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hu).trans (by rw [← pow_add];exact ha.le)
  have hy : y ≤ 2*x := by
    have h := Nat.le_mul_of_pos_left (y-x) (by positivity : 0<R^2)
    omega
  have hb : h ≤ 36*g := by
    apply (Nat.mul_le_mul_right_iff e.xpos).mp
    have h1 := e.height.2.2.2.2.1
    nlinarith
  have hd' : (R:ℝ)^9 < g*((y:ℝ)-x) := by rw [← Nat.cast_sub e.xy.le];exact_mod_cast hd
  refine ⟨(one_lt_div hg).mpr hh,(div_le_iff₀ hg).mpr (by exact_mod_cast hb),
    tune_main hg hh hx (by exact_mod_cast e.xy) (by exact_mod_cast e.low) (by exact_mod_cast hr) e.near
      (hl.trans_le ((pow_le_pow_right₀ hr1 (by decide : 6 ≤ 9)).trans hd'.le))
      ((pow_le_pow_right₀ hr1 (by decide : 4 ≤ 9)).trans hd'.le) ?_⟩
  rw [← Nat.cast_sub e.xy.le];exact_mod_cast hf




lemma count_layer {α : Type*} [Nonempty α] {S : Finset ℕ} {U V : ℝ}
    (p : α → ℕ → Prop) (hv : 0 ≤ V)
    (hc : ∀ n ∈ S, ∃ i, p i n)
    (hi : ∀ I : Finset α, (∀ i ∈ I, ∃ n, p i n) → (I.card:ℝ) ≤ U)
    (hb : ∀ i, ∀ T : Finset ℕ, (∀ n ∈ T, p i n) → (T.card:ℝ) ≤ V) :
    (S.card:ℝ) ≤ U*V := by
  classical
  choose! f hf using hc
  let I := S.image f
  have hu : (I.card:ℝ) ≤ U := by
    apply hi
    intro i h
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact ⟨n,hf n hn⟩
  let B := fun i => S.filter (p i)
  have hs : S ⊆ I.biUnion B := fun n hn =>
    mem_biUnion.mpr ⟨f n,mem_image_of_mem _ hn,mem_filter.mpr ⟨hn,hf n hn⟩⟩
  have hh := (card_le_card hs).trans card_biUnion_le
  apply (Nat.cast_le.mpr hh : (S.card:ℝ) ≤ ↑(∑ i ∈ I,(B i).card)).trans
  rw [Nat.cast_sum]
  have hm := sum_le_sum (s:=I) (f:=fun i => ((B i).card:ℝ)) (g:=fun _ => V)
    (fun i _ => hb i _ fun n hn => (mem_filter.mp hn).2)
  rw [sum_const,nsmul_eq_mul] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right hu hv)

lemma count_split {S : Finset ℕ} {A B : ℝ} (p q : ℕ → Prop)
    (hc : ∀ n ∈ S, p n ∨ q n)
    (hp : ∀ T : Finset ℕ, (∀ n ∈ T, p n) → (T.card:ℝ) ≤ A)
    (hq : ∀ T : Finset ℕ, (∀ n ∈ T, q n) → (T.card:ℝ) ≤ B) :
    (S.card:ℝ) ≤ A+B := by
  classical
  rw [← card_filter_add_card_filter_not (s:=S) p,Nat.cast_add]
  exact add_le_add (hp _ fun _ h => (mem_filter.mp h).2)
    (hq _ fun _ h => (hc _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2)

structure SmallRatio (R : ℕ) (L : ℝ) (g h : ℕ) : Prop where
  pos : 0<g
  low : g<h
  small : g ≤ R^2
  cop : g.Coprime h
  tight : Tight R L ((h:ℝ)/g)

noncomputable def slopeCode (R : ℕ) (z : ℕ × ℕ) : ℕ := ⌊((z.2:ℝ)/z.1)*R^4⌋₊

lemma slope_sep {R : ℕ} {L : ℝ} {g h i j : ℕ}
    (a : SmallRatio R L g h) (b : SmallRatio R L i j)
    (he : h*i < j*g) :
    slopeCode R (g,h) < slopeCode R (i,j) := by
  have hg : 0 < (g:ℝ) := by exact_mod_cast a.pos
  have hi : 0 < (i:ℝ) := by exact_mod_cast b.pos
  have h1 : (h:ℝ)*i+1 ≤ j*g := by exact_mod_cast he
  have h2 : (g:ℝ)*i ≤ R^4 := by
    exact_mod_cast (by rw [show R^4=R^2*R^2 by ring];exact Nat.mul_le_mul a.small b.small : g*i ≤ R^4)
  have h3 : (h:ℝ)/g*R^4+1 ≤ (j:ℝ)/i*R^4 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R:ℝ)^4)]
  change ⌊(h:ℝ)/g*R^4⌋₊ < ⌊(j:ℝ)/i*R^4⌋₊
  exact Nat.le_floor (n:=⌊(h:ℝ)/g*R^4⌋₊+1) (by
    have := Nat.floor_le (by positivity : 0 ≤ (h:ℝ)/g*R^4)
    push_cast
    linarith)

lemma slope_inj {R : ℕ} {L : ℝ} {g h i j : ℕ}
    (a : SmallRatio R L g h) (b : SmallRatio R L i j)
    (he : slopeCode R (g,h)=slopeCode R (i,j)) :
    (g,h)=(i,j) := by
  rcases lt_trichotomy (h*i) (j*g) with ha|ha|ha
  · exact ((slope_sep a b ha).ne he).elim
  · have h1 : g ∣ i := a.cop.dvd_of_dvd_mul_left (by rw [ha];exact dvd_mul_left _ _)
    have h2 : i ∣ g := b.cop.dvd_of_dvd_mul_left (by rw [← ha];exact dvd_mul_left _ _)
    have h3 := Nat.dvd_antisymm h1 h2
    subst i
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right a.pos ha)
  exact ((slope_sep b a ha).ne he.symm).elim





lemma small_ratio_card {R : ℕ} {L : ℝ} (hl : 0 ≤ L)
    (I : Finset (ℕ × ℕ)) (hi : ∀ z ∈ I, SmallRatio R L z.1 z.2) :
    (I.card:ℝ) ≤ 72*(L+16)+2 := by
  have hinj : Set.InjOn (slopeCode R) I :=
    fun _ hz _ hw he => slope_inj (hi _ hz) (hi _ hw) he
  rw [← card_image_of_injOn hinj,show 72*(L+16)+2=72*(L+16)+1+1 by ring]
  apply ent_card_size (by positivity)
  intro i hi' j hj _
  obtain ⟨⟨g,h⟩,h1,rfl⟩ := mem_image.mp hi'
  obtain ⟨⟨a,b⟩,h2,rfl⟩ := mem_image.mp hj
  have hx : Tight R L ((h:ℝ)/g) := (hi _ h1).tight
  have hy : Tight R L ((b:ℝ)/a) := (hi _ h2).tight
  have h3 : ((b:ℝ)/a-h/g)*(R:ℝ)^4 ≤ 72*(L+16) := by
    rcases le_total ((h:ℝ)/g) ((b:ℝ)/a) with h|h
    · exact hx.span hy h
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity)).trans (by positivity)
  unfold slopeCode
  simp only
  linarith [Nat.floor_le (by positivity : 0 ≤ (b:ℝ)/a*R^4),Nat.lt_floor_add_one ((h:ℝ)/g*R^4)]

lemma tight_card {R g : ℕ} {L : ℝ} (hr : 0<R) (hg : 0<g) (hl : 0 ≤ L)
    (I : Finset ℕ) (hi : ∀ h ∈ I, Tight R L ((h:ℝ)/g)) :
    (I.card:ℝ) ≤ 72*(L+16)*g/(R:ℝ)^4+1 := by
  apply ent_card_size (by positivity)
  intro i hi' j hj hij
  have h := (hi _ hi').span (hi _ hj) (by gcongr)
  rw [← sub_div] at h
  rw [add_comm,← sub_le_iff_le_add]
  field_simp at h ⊢
  linarith




lemma divisor_window {g h : ℕ} (hh : h ≤ 36*g) :
    ((g*h).divisors.card:ℝ) ≤ 12*g := by
  let S := Icc 1 (6*g)
  have hs : (g*h).divisors ⊆ S ∪ S.image (fun i => g*h/i) := by
    intro i hi
    have hi' := Nat.pos_of_mem_divisors hi
    by_cases h : i ≤ 6*g
    · exact mem_union_left _ (mem_Icc.mpr ⟨hi',h⟩)
    obtain ⟨⟨j,hj⟩,hne⟩ := Nat.mem_divisors.mp hi
    have hj0 : 1 ≤ j := by
      by_contra! h
      rw [show j=0 by omega,mul_zero] at hj
      exact hne hj
    have hj' : j ≤ 6*g := by
      by_contra! h'
      nlinarith
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_Icc.mpr ⟨hj0,hj'⟩,by rw [hj,Nat.mul_div_cancel _ hj0]⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hu : (S.image (fun i => g*h/i)).card ≤ S.card := card_image_le
  have ht : S.card=6*g := by simp [S]
  exact_mod_cast (by omega : (g*h).divisors.card ≤ 12*g)

lemma small_ratio_reduce {R g h : ℕ} {L : ℝ} (hg : 0<g) (hh : g<h)
    (hs : g ≤ R^2) (ht : Tight R L ((h:ℝ)/g)) :
    ∃ i j m : ℕ, SmallRatio R L i j ∧ g=i*m ∧ h=j*m := by
  let m := g.gcd h
  have hm : 0 < m := Nat.gcd_pos_of_pos_left _ hg
  have hi : g/m*m=g := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hj : h/m*m=h := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hi0 : 0 < g/m := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at hi;omega)
  have hij : g/m < h/m := (Nat.mul_lt_mul_right hm).mp (by rw [hi,hj];exact hh)
  refine ⟨g/m,h/m,m,⟨hi0,hij,(Nat.div_le_self _ _).trans hs,
    Nat.coprime_div_gcd_div_gcd hm,?_⟩,hi.symm,hj.symm⟩
  have h1 : ((g/m:ℕ):ℝ)*m=g := by exact_mod_cast hi
  have h2 : ((h/m:ℕ):ℝ)*m=h := by exact_mod_cast hj
  rwa [← h1,← h2,mul_div_mul_right _ _ (by positivity : (m:ℝ)≠0)] at ht

lemma EntPair.y_wide {R g h x u y : ℕ} {L : ℝ}
    (e : EntPair (R^30) L g h x u) (e' : EntPair (R^30) L g h x y) (huy : u ≤ y)
    (hr : 0 < R) (hu : R^11 ≤ g*(u-x)) :
    (y:ℝ) ≤ u + 12*L*R^8/g := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have hr' : (0:ℝ) < R := by exact_mod_cast hr
  have hl := (abs_nonneg _).trans e.near
  have hw := ent_width hg (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast huy) (by exact_mod_cast e'.low) (abs_le.mp e.near).1 (abs_le.mp e'.near).2 hl
  have hu' : (R:ℝ)^11 ≤ g*((u:ℝ)-x) := by
    rw [← Nat.cast_sub e.xy.le];exact_mod_cast hu
  have hy : (g*(y:ℝ))^2 ≤ (R:ℝ)^30 := by exact_mod_cast e'.height.2.2.2.1
  have h0 : (0:ℝ) ≤ (y:ℝ)-u := by exact_mod_cast sub_nonneg.mpr (show (u:ℝ) ≤ y by exact_mod_cast huy)
  rw [← sub_le_iff_le_add',le_div_iff₀ hg]
  apply (mul_le_mul_iff_left₀ (by positivity : (0:ℝ)<(R:ℝ)^22)).mp
  calc
    _ = ((R:ℝ)^11)^2 * (((y:ℝ)-u)*g) := by ring
    _ ≤ (g*((u:ℝ)-x))^2 * (((y:ℝ)-u)*g) := by gcongr
    _ = (g:ℝ)^2 * (g*((u:ℝ)-x)^2*(y-u)) := by ring
    _ ≤ (g:ℝ)^2 * (12*L*y^2) := by gcongr
    _ = 12*L*(g*(y:ℝ))^2 := by ring
    _ ≤ 12*L*R^30 := by gcongr
    _ = _ := by ring


lemma ent_from_pair {P N a b : ℕ} {L : ℝ} (hp : 0 < P) (hN : P ≤ N)
    (hL : 4*Real.log (2*P:ℝ) ≤ L) (h : magClose P a b) :
    ∃ g h x y : ℕ, P=g*y*(h*x) ∧ a=g*x ∧ b=g*y ∧ EntPair N L g h x y := by
  obtain ⟨g,v,x,y,he,rfl,rfl,hg,hx,hxy⟩ := mag_factor hp h
  obtain ⟨ha,hab,_,_,hb,hp',hm,hm'⟩ := h
  have hb0 : 0 < g*y := by omega
  rw [he,Nat.mul_div_cancel_left _ hb0] at hb
  have hu : v*x < 18*(g*y) := by
    apply (Nat.mul_lt_mul_left hb0).mp
    rw [← he];nlinarith
  have ha' := hab.trans (hb.trans (Nat.mul_lt_mul_of_pos_left hxy (by
    exact Nat.pos_of_mul_pos_right (hb0.trans hb))))
  have he' : P=g*x*(v*y) := by rw [he];ring
  refine ⟨g,v,x,y,he,rfl,rfl,hg,hx,hxy,hb,hu,he ▸ hN,?_⟩
  unfold entDiff
  rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul]
  exact abs_le.mpr ⟨by linarith [(ent_rate_cmp hb0 hb ha ha' he he' hm').trans hL],
    (ent_rate_cmp ha ha' hb0 hb he' he hm).trans hL⟩



def squareOrTriple (n : ℕ) : Prop := ∃ m : ℕ, n=m^2 ∨ n=3*m^2

lemma square_or_triple {M : ℕ} (k : ℕ) (hm : IsSquare M) : squareOrTriple (3^k*M) := by
  obtain ⟨m,rfl⟩ := hm
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact ⟨3^j*m,.inl (by rw [pow_add];ring)⟩
  exact ⟨3^j*m,.inr (by rw [pow_succ,mul_comm 2 j,pow_mul];ring)⟩

theorem dy_digits_odd {p s m : ℕ} (hp : p.Prime) (hp8 : p%8=7)
    (h3 : ¬3 ∣ p*2^(2*s+1)) (he : a (p*2^(2*s+1))=1) (hm : m ≤ s)
    (hb : (2:ℤ)^(s+m+1) ∣ boundary 2 (2*s+1) 3 p) (hf : 3*2^(2*m-1) < p) :
    2^(2*m+1) ∣ p+1 := by
  induction m with
  | zero => norm_num;omega
  | succ m ih =>
    by_cases hm0 : m=0
    · subst m
      norm_num
      omega
    rw [show 2*(m+1)-1=2*m+1 by omega] at hf
    obtain ⟨c,hc⟩ := ih (by omega) (dvd_trans (pow_dvd_pow _ (by omega)) hb)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 2*m-1≤2*m+1))) hf)
    let i := s-(m+1)
    have hh : 2*m+1+2*i+2=2*s+1 := by unfold i;omega
    have hd := dy_interior_dvd (u:=2*m+1) (i:=i) hp (by omega) (by rw [hh];exact h3)
      (by rw [hh];exact he) (by rw [hh,show 2*m+1+2+i=s+(m+1)+1 by unfold i;omega];exact hb)
    rw [show 2*(m+1)+1=2*m+1+2 by omega]
    exact twoDelta_force (by omega : 2≤2*m+1) hc ((dy_interior hp hf).dvd_iff.mp hd)

lemma dy_mod_odd (s : ℕ) : 2^(2*s+1) % 3 = 2 := by
  rw [pow_succ]
  have := dy_mod_three s
  omega


lemma rate_five_late {A B D b U V x : ℕ} (ha : 0 < A) (hl : 2*A ≤ B) (hu : B ≤ 6*A)
    (hd : 128 ≤ D) (hb : b ≤ 3) (hv : 0 < V)
    (hx : x*V^D ≤ 2*U^D) (hgap : 480*(B*128+1)*(U*rateDen A B)^128 < (rateNum B*V)^128 ∧
    129*(U*rateDen A B) ≤ 128*(rateNum B*V)) :
    5*x < (B*D-b).choose (A*D-1) := by
  have hr := rate_num_pos (by omega : 0 < B)
  have hr' := rate_den_pos ha (by omega : A < B)
  have h := exp_poly (by decide : 0<128) (by positivity : 0 < rateNum B*V) hd hgap.1 hgap.2
  have h2 := rate_trim ha hl hu (by omega : 2≤D) hb
  apply (Nat.mul_lt_mul_right (by positivity : 0 < (B*D+1)*48*(V^D*rateDen A B^D))).mp
  calc
    _ = 5*(B*D+1)*48*(x*V^D)*rateDen A B^D := by ring
    _ ≤ 5*(B*D+1)*48*(2*U^D)*rateDen A B^D :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    _ = 480*(B*D+1)*(U*rateDen A B)^D := by rw [mul_pow];ring
    _ < (rateNum B*V)^D := h
    _ = rateNum B ^ D * V^D := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

lemma rate_seven {D p : ℕ} (hD : 64 ≤ D) (hp : p+1=7*D) :
    5*(12*D).choose (p-1) < (3*p).choose (4*D-1) ∧
    5*(2*p).choose (6*D-1) < (3*p).choose (4*D-1) ∧
    5*(4*p).choose (3*D-1) < (3*p).choose (4*D-1) := by
  have ha : 0 < 4 := by decide
  have hb : 2*4 ≤ 3*7 := by omega
  have hu : 3*7 ≤ 6*4 := by omega
  have hh : 3*p=3*7*D-3 := by rw [mul_assoc,← hp];omega
  have hf : 2*p ≤ (2*7)*D := by rw [mul_assoc,← hp];omega
  have hg : 4*p ≤ (4*7)*D := by rw [mul_assoc,← hp];omega
  rw [hh]
  refine ⟨rate_five ha hb hu hD le_rfl (by decide) (rate_twelve _ _) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<6) (by omega) (by omega) hf) ?_,
    rate_five ha hb hu hD le_rfl (rate_den_pos (by decide) (by omega))
      (rate_upper_two (by decide : 0<3) (by omega) (by omega) hg) ?_⟩ <;>
    decide +kernel


lemma rate_nine_ten {D p : ℕ} (hD : 128 ≤ D) (hp : p+1=9*D ∨ p+1=10*D) :
    5*(3*p).choose (4*D-1) < (2*p).choose (6*D-1) := by
  rcases hp with h|h
  · rw [show 2*p=18*D-2 by omega]
    exact rate_five_late (by decide) (by decide) (by decide) hD (by decide)
      (rate_den_pos (by decide) (by decide))
      (rate_upper_two (by decide : 0<4) (by decide) (by omega)
        (by omega : 3*p ≤ 27*D)) (by decide +kernel)
  rw [show 2*p=20*D-2 by omega]
  exact rate_five (by decide) (by decide) (by decide) (by omega : 64 ≤ D) (by decide)
    (rate_den_pos (by decide) (by decide))
    (rate_upper_two (by decide : 0<4) (by decide) (by omega)
      (by omega : 3*p ≤ 30*D)) (by decide +kernel)


theorem dy_odd_test {p D j d : ℕ} (hp : p.Prime) (hD : D=2^j)
    (hl : 128 ≤ D) (hd : d=7 ∨ d=9 ∨ d=10) (he : p+1=d*D) :
    a (p*2^(j+2)) ≠ 1 := by
  have hr : 2^(j+2)=4*D := by rw [pow_add,← hD];ring
  have ht : 4*D < p ∧ p+1 < 12*D := by rcases hd with rfl|rfl|rfl <;> omega
  let P := 3*(p*(4*D))
  have hP : P=3*(p*2^(j+2)) := by rw [hr]
  have hh := dy_value hp hr (by omega) ht.1 hP
  have h1 : mag P (4*D) = (3*p).choose (4*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h2 : mag P (3*D) = (4*p).choose (3*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h3 : mag P (6*D) = (2*p).choose (6*D-1) :=
    mag_prod (by omega) (by unfold P;ring)
  have h4 : mag P p = (12*D).choose (p-1) :=
    mag_prod hp.pos (by unfold P;ring)
  intro ha
  rcases hd with rfl|h
  · have hu := dy_three_bound hD ht.1 ht.2 (P:=P) rfl
    have hc := subtotal_ge (P:=P) (v:=1) (le_refl (j+2))
    rw [one_mul,hr] at hc
    have hg := rate_seven (by omega : 64 ≤ D) he
    have hpos : 0 < (12*D).choose (p-1) := Nat.choose_pos (by omega)
    omega
  · have hu := dy_three_lower (P:=P) hD
    have hdv : 1*2^(j+2) ∣ P := by rw [one_mul,hr,hP,hr];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hb : 4*(4*D)^2 ≤ P := by rcases h with rfl|rfl <;> unfold P <;> nlinarith
    have hc := subtotal_le (by decide : 0<1) hdv (by rw [one_mul,hr];nlinarith)
    rw [one_mul,hr] at hc

    have hg := rate_nine_ten hl (by rcases h with rfl|rfl <;> omega : p+1=9*D ∨ p+1=10*D)
    have hl' := mag_total8 (by omega : 0<2*D) (by nlinarith : 8*(2*D)^2 ≤ P)
    have hu' := single_le_sum (f:=mag P) (fun _ _ => Nat.zero_le _)
      (show 3 ∈ Ico 1 (2*D) by rw [mem_Ico];omega)
    rw [one_mul,hr,show 4*D=2*(2*D) by ring] at hdv
    have hj := mag_grow (by omega : 0<2*D) hdv (by nlinarith)
    rw [show 2*(2*D)=4*D by ring] at hj
    omega


lemma dy_odd_low_digit {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 4  ≤  s)
    (hl : 2^((2*s+1))<24*p) (hu : 3*p  ≤  2^((2*s+1))+1)
    (h3 : ¬3 ∣ p*2^((2*s+1))) (he : a (p*2^((2*s+1)))=1) :
    (p+1)*64=3*2^((2*s+1)) ∨ 2^((2*(s-2)+1)) ∣ p+1 := by
  have hk : 256  ≤  2^((2*s+1)) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8 ≤ (2*s+1))
  have hp4 : p%4=3 := by omega
  have hb := dy_edge (by omega : 2 ≤ (2*s+1)) hp hp4 (by omega : p+1 < 3*2^((2*s+1)))
  have hh : 2^(3+((2*s+1)-3)) ∣ 2^((2*s+1)) := by rw [show 3+((2*s+1)-3)=(2*s+1) by omega]
  have hb' := choose_front Nat.prime_two hh (by omega) (by omega : 1 < 3*p)
    (by norm_num;omega)
  rw [show (2*s+1)-3+1=(2*s+1)-2 by omega] at hb'
  have hd : (2:ℤ)^((2*s+1)-2) ∣ boundary 2 ((2*s+1)) 3 p :=
    (dvd_add_left hb').mp ((pow_dvd_pow _ (by omega : (2*s+1)-2  ≤  (2*s+1)-1)).trans hb)
  have hw : 2^((2*s+1)) = 2^((2*(s-3)+1))*64 := by
    rw [show (64:ℕ)=2^6 by decide,← pow_add,show (2*(s-3)+1)+6=(2*s+1) by omega]
  by_cases h : 64*p  ≤  3*2^((2*s+1))
  · left
    have hz : 2^((2*(s-3)+1))=2^(2*(s-3)-1)*4 := by
      rw [show (4:ℕ)=2^2 by decide,← pow_add,show 2*(s-3)-1+2=(2*(s-3)+1) by omega]
    obtain ⟨d,hd'⟩ := dy_digits_odd hp hp8 h3 he (by omega : s-3 ≤ s)
      ((pow_dvd_pow _ (by omega : s+(s-3)+1  ≤  (2*s+1)-2)).trans hd) (by omega)
    have h1 : 3  ≤  d := by
      by_contra! h'
      have := Nat.mul_le_mul_left (2^((2*(s-3)+1))) (show d ≤ 2 by omega)
      omega
    have h2 : d ≤ 3 := by
      by_contra! h'
      have := Nat.mul_le_mul_left (2^((2*(s-3)+1))) (show 4 ≤ d by omega)
      omega
    rw [show d=3 by omega] at hd'
    omega
  right
  have hz : 2*(s-2)-1=(2*(s-3)+1) := by omega
  exact dy_digits_odd hp hp8 h3 he (by omega) (by rw [show s+(s-2)+1=(2*s+1)-2 by omega];exact hd)
    (by rw [hz];omega)



set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_9_23 {p : ℕ} (hp : p.Prime) (hh : p=23 ∨ p=31) :
    a (p*2^9)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_7_7 {p : ℕ} (hp : p.Prime) (hh : p=7 ∨ p=23 ∨ p=31) :
    a (p*2^7)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_7_223 {p : ℕ} (hp : p.Prime) (hh : p=223 ∨ p=287 ∨ p=319) :
    a (p*2^7)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_5_7 {p : ℕ} (hp : p.Prime) (hh : p=7 ∨ p=23 ∨ p=31 ∨ p=47 ∨ p=71 ∨ p=79) :
    a (p*2^5)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma odd_few_3_7 {p : ℕ} (hp : p.Prime) (hh : p=7 ∨ p=23) :
    a (p*2^3)≠1 := by
  apply dy_few hp (by omega) (by decide)
  unfold dyFew
  rcases hh with rfl|rfl <;> decide +kernel



lemma dy_odd_low_options {p D : ℕ} (hd : 8 ≤ D) (hm : D%3=2)
    (hl : 3*p ≤ 16*D+1) (hp : ¬3 ∣ p) (hw : D ∣ p+1) :
    p+1=D ∨ p+1=3*D ∨ p+1=4*D := by
  obtain ⟨d,he⟩ := hw
  have hu : d ≤ 5 := by
    by_contra! h
    have := Nat.mul_le_mul_left D (show 6 ≤ d by omega)
    omega
  interval_cases d <;> omega

lemma dy_odd_low {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 3 ≤ s)
    (hl : 2^(2*s+1)<24*p) (hu : 3*p ≤ 2^(2*s+1)+1)
    (h3 : ¬3 ∣ p*2^(2*s+1)) : a (p*2^(2*s+1))≠1 := by
  have h3p : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h _)
  by_cases hs3 : s=3
  · subst s
    exact odd_few_7_7 hp (by norm_num at hu;omega)
  intro he
  have hk : 32 ≤ 2^(2*(s-2)+1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5 ≤ 2*(s-2)+1)
  have hr : 2*s+1=2*(s-2)+1+4 := by omega
  have hz : 2^(2*s+1)=16*2^(2*(s-2)+1) := by rw [hr,pow_add,mul_comm];rfl
  have hb : p+1 ∣ 3*2^(2*s+1) → p ≤ 144 := by
    intro hd
    have hh := dy_low_next hp hp8 h3 he hd
    by_contra! h
    have := Nat.mul_le_mul_left p (show 144 ≤ p-1 by omega)
    nlinarith
  rcases dy_odd_low_digit hp hp8 (by omega) hl hu h3 he with hw|hw
  · have hp' := hb ⟨64,hw.symm⟩
    have hs' : s ≤ 5 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 13 ≤ 2*s+1)
      omega
    interval_cases s <;> norm_num at hw
    · omega
    · exact odd_few_9_23 hp (by omega) he
    rw [show p=95 by omega] at hp
    exact (by decide : ¬Nat.Prime 95) hp
  have ho := dy_odd_low_options (by omega : 8 ≤ 2^(2*(s-2)+1)) (dy_mod_odd _) (by omega) h3p hw
  have hd : p+1 ∣ 3*2^(2*s+1) := by
    rcases ho with h|h|h
    · exact ⟨48,by omega⟩
    · exact ⟨16,by omega⟩
    exact ⟨12,by omega⟩
  have hh := dy_low_next hp hp8 h3 he hd
  have hp' : p < 127 := by
    by_contra! h
    have := Nat.mul_le_mul_left p (show 126 ≤ p-1 by omega)
    nlinarith [show 2^(2*s+1) ≤ 16*(p+1) by omega]
  have hs' : s=4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7 ≤ 2*(s-2)+1)
    omega
  subst s
  norm_num at ho
  have hn : p≠95 := fun h => (by decide : ¬Nat.Prime 95) (h ▸ hp)
  exact odd_few_9_23 hp (by omega) he


lemma dy_coeff_odd {K D p d : ℕ} (hp : p.Prime) (_hk : 64 ≤ K)
    (ha : K=4*D) (hb : D%3=2) (hl : K+1 < 3*p) (hu : p+1<3*K)
    (hne : ¬p+1 ∣ 3*K) (he : p+1=D*d) :
    d=7 ∨ d=9 ∨ d=10 := by
  have h3 : ¬3 ∣ p := fun h => (by omega : 3≠p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
  have hd : 2≤d := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D (show d≤1 by omega)
    omega
  have hd' : d<12 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left D h
    omega
  interval_cases d <;> first | omega | (exfalso;apply hne;first
    | exact ⟨3,by omega⟩ | exact ⟨4,by omega⟩ | exact ⟨2,by omega⟩)

lemma dy_middle_odd {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 3 ≤ s)
    (hl : 2^((2*s+1))+1<3*p) (hu : p+1<3*2^((2*s+1)))
    (h3 : ¬3 ∣ p*2^((2*s+1))) (he : a (p*2^((2*s+1)))=1) :
    2^((2*(s-1)+1)) ∣ p+1 := by
  have hb := dy_edge (by omega : 2 ≤ (2*s+1)) hp (by omega) hu
  have h0 : F (2^((2*s+1))) (3*p)=0 := by
    simp [F,Nat.choose_eq_zero_of_lt (by omega : 2^((2*s+1))<3*p-1)]
  rw [h0,add_zero,show (2*s+1)-1=s+(s-1)+1 by omega] at hb
  apply dy_digits_odd hp hp8 h3 he (by omega) hb
  have hh : 2^((2*s+1)) = 2^(2*(s-1)-1)*16 := by
    rw [show (16:ℕ)=2^4 by decide,← pow_add,show 2*(s-1)-1+4=(2*s+1) by omega]
  omega

theorem dy_middle_odd_exclusion {p s : ℕ} (hp : p.Prime) (hp8 : p%8=7) (hs : 3 ≤ s)
    (hl : 2^((2*s+1))+1<3*p) (h3 : ¬3 ∣ p*2^((2*s+1))) :
    a (p*2^((2*s+1))) ≠ 1 := by
  intro he
  have hk : 64 ≤ 2^((2*s+1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ (2*s+1))
  have hc := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_left ((2*s+1))
  have hn := dy_no_next hp hc hk hl h3 he
  have hu : p+1<3*2^((2*s+1)) := by
    by_contra! h
    have hn1 : p+1≠3*2^((2*s+1)) := fun h => hn (dvd_of_eq h)
    have hn2 : p≠3*2^((2*s+1)) := fun h => h3 (by rw [h,mul_assoc];exact dvd_mul_right _ _)
    exact large_even_four (k:=0) hp (by omega : 0 < 2^((2*s+1)))
      (pow_dvd_pow 2 (by omega : 2≤(2*s+1))) (by rwa [mul_comm]) (by norm_num;omega)
      (by simpa [mul_comm] using he)
  obtain ⟨d,hd⟩ := dy_middle_odd hp hp8 hs hl hu h3 he
  have hr : (2*s+1)=(2*(s-1)+1)+2 := by omega
  have hh := dy_coeff_odd hp hk (by rw [hr,pow_add,mul_comm];rfl) (dy_mod_odd (s-1)) hl hu hn hd

  rw [hr] at he
  by_cases hs3 : s=3
  · subst s
    apply odd_few_7_223 hp _ he
    norm_num at hd
    omega
  exact dy_odd_test hp rfl
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7 ≤ 2*(s-1)+1)) hh (hd.trans (mul_comm _ _)) he


theorem dy_odd_seven {p : ℕ} (hp : p.Prime) (hp8 : p%8=7) (s : ℕ) :
    a (p*2^(2*s+1)) ≠ 1 := by
  have hp3 : p≠3 := by omega
  have h3 : ¬3 ∣ p*2^(2*s+1) := by
    rw [Nat.prime_three.dvd_mul]
    exact not_or.mpr ⟨fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm,
      fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)⟩
  by_cases hs : s ≤ 2
  · by_cases hs0 : s=0
    · subst s
      simpa [mul_comm] using double_prime hp (by omega)
    by_cases hb : 3*2^(2*s+1)<p
    · simpa [mul_comm] using large_even_four (k:=0) hp (by positivity)
        (pow_dvd_pow 2 (by omega : 2 ≤ 2*s+1)) (by rwa [mul_comm]) hb
    have h3p : ¬3 ∣ p := fun h => h3 (dvd_mul_of_dvd_left h _)
    have h5p : ¬5 ∣ p := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
    have hs1 : 1 ≤ s := by omega
    interval_cases s <;> norm_num at hb
    · exact odd_few_3_7 hp (by omega)
    exact odd_few_5_7 hp (by by_cases h : p≤55 <;> by_cases hh : p≤87 <;> omega)
  by_cases hl : 24*p ≤ 2^(2*s+1)
  · exact prime_dyad hp hl
  by_cases hu : 3*p ≤ 2^(2*s+1)+1
  · exact dy_odd_low hp hp8 (by omega) (by omega) hu h3
  exact dy_middle_odd_exclusion hp hp8 (by omega) (by omega) h3

theorem dy_all_seven {p : ℕ} (hp : p.Prime) (hp8 : p%8=7) (r : ℕ) :
    a (p*2^r) ≠ 1 := by
  rcases (show r=2*(r/2) ∨ r=2*(r/2)+1 by omega) with h|h
  · rw [h]
    exact dy_seven hp hp8 _
  rw [h]
  exact dy_odd_seven hp hp8 _


lemma bin_entropy_scale {a b t : ℝ} (ha : 0<a) (hb : a<b) (ht : 0<t) :
    binEntropy (t*a) (t*b) = t*binEntropy a b := by
  unfold binEntropy
  rw [← mul_sub,Real.log_mul ht.ne' ha.ne',Real.log_mul ht.ne' (ha.trans hb).ne',
    Real.log_mul ht.ne' (sub_pos.mpr hb).ne']
  ring

lemma ent_diff_scale {g h x y t : ℝ} (hg : 0<g) (hx : 0<x) (hxy : x<y)
    (hl : g*y<h*x) (ht : 0<t) :
    entDiff g h (t*x) (t*y) = t*entDiff g h x y := by
  have hy := hx.trans hxy
  have hh := pos_of_mul_pos_left ((mul_pos hg hy).trans hl) hx.le
  have hl' := (mul_lt_mul_of_pos_left hxy hg).trans (hl.trans (mul_lt_mul_of_pos_left hxy hh))
  unfold entDiff
  rw [mul_left_comm g t,mul_left_comm h t,mul_left_comm g t,mul_left_comm h t,
    bin_entropy_scale (mul_pos hg hx) hl' ht, bin_entropy_scale (mul_pos hg hy) hl ht,mul_sub]

lemma local_ent_y {g h x u y L B : ℝ} (hg : 0<g) (hx : 0<x) (hu : x<u) (huy : u≤y)
    (hy : g*y<h*x) (hy' : y ≤ 18*u)
    (h1 : |entDiff g h x u| ≤ L) (h2 : |entDiff g h x y| ≤ L)
    (hu' : u^2 ≤ B*(u-x)^2) :
    g*(y-u) ≤ 3888*L*B := by
  have hl := (abs_nonneg _).trans h1
  have hw := ent_width hg hx hu huy hy (abs_le.mp h1).1 (abs_le.mp h2).2 hl
  have hu0 := hx.trans hu
  have hu1 := hu0.trans_le huy
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos (sub_pos.mpr hu))).mp
  calc
    _ = g*(u-x)^2*(y-u) := by ring
    _ ≤ 12*L*y^2 := hw
    _ ≤ 12*L*(18*u)^2 := by gcongr
    _ = 3888*L*u^2 := by ring
    _ ≤ 3888*L*(B*(u-x)^2) := by gcongr
    _ = _ := by ring


lemma local_ent_x {g h x v y L B : ℝ} (hg : 0<g) (hx : 0<x) (hu : v<y) (hxv : x≤v)
    (hy : g*y<h*x) (hy' : y ≤ 2*x)
    (h1 : |entDiff g h x y| ≤ L) (h2 : |entDiff g h v y| ≤ L)
    (hu' : y^2 ≤ B*(y-v)^2) :
    g*(v-x) ≤ 3888*L*B := by
  have hv := hx.trans_le hxv
  have hy0 := hv.trans hu
  have hh := pos_of_mul_pos_left ((mul_pos hg hy0).trans hy) hx.le
  let t := x/v
  have ht : 0<t := by unfold t;positivity
  have ht' : t ≤ 1 := (div_le_one hv).mpr hxv
  have ht0 : t*v=x := div_mul_cancel₀ x hv.ne'
  have ht1 : x<t*y := ht0 ▸ mul_lt_mul_of_pos_left hu ht
  have ht2 := mul_le_of_le_one_left hy0.le ht'
  have ht3 : |entDiff g h x (t*y)| ≤ L := by
    have hz := ent_diff_scale hg hv hu (hy.trans_le (by gcongr)) ht
    rw [ht0] at hz
    rw [hz,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans h2
  have ht4 : (t*y)^2 ≤ B*(t*y-x)^2 := by
    rw [← ht0,← mul_sub,mul_pow,mul_pow,mul_left_comm B]
    gcongr
  have ht5 : v-x ≤ y-t*y := by nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hu.le)]
  exact (mul_le_mul_of_nonneg_left ht5 hg.le).trans
    (local_ent_y hg hx ht1 ht2 hy (by linarith) ht3 h1 ht4)

structure LocalWing (g h L B x y : ℝ) : Prop where
  pos : 0<x
  lt : x<y
  near : y ≤ 2*x
  room : g*y < h*x
  err : |entDiff g h x y| ≤ L
  gap : g*(y-x) ≤ B ∨ y^2 ≤ B*(y-x)^2

def localBox (g h L B x y : ℝ) := LocalWing g h L B x y ∨ LocalWing g h L B y x


lemma local_card {g r L B : ℝ} {T : Finset ℕ} (hg : 0<g) (hr : 0<r)
    (hl : 1 ≤ L) (hb : g*r ≤ B)
    (ht : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → g*(r*j-r*i) ≤ 3888*L*B) :
    (T.card:ℝ) ≤ 3889*L*B/(g*r) := by
  have hb0 := (mul_pos hg hr).trans_le hb
  have hh : (T.card:ℝ) ≤ 3888*L*B/(g*r)+1 := by
    have hL : 0<L := by linarith
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith [ht i hi j hj hij]
  apply hh.trans
  field_simp
  nlinarith

lemma local_count {g h L B r y : ℝ} {T : Finset ℕ} (hg : 0<g) (hr : 0<r)
    (hl : 1 ≤ L) (hb : g*r ≤ B)
    (ht : ∀ i ∈ T, localBox g h L B (r*i) y) :
    (T.card:ℝ) ≤ 15556*L*B/(g*r) := by
  have hb0 := (mul_pos hg hr).trans_le hb
  have hb' : B ≤ 3888*L*B := by nlinarith
  let c := 3889*L*B/(g*r)
  rw [show 15556*L*B/(g*r) = (c+c)+(c+c) by unfold c;ring]
  apply count_split (fun i => LocalWing g h L B (r*i) y)
    (fun i => LocalWing g h L B y (r*i)) ht
  · intro S hs
    apply count_split (fun i => LocalWing g h L B (r*i) y ∧ g*(y-r*i) ≤ B)
      (fun i => LocalWing g h L B (r*i) y ∧ y^2 ≤ B*(y-r*i)^2)
      (fun i hi => (hs i hi).gap.imp (fun h => ⟨hs i hi,h⟩) (fun h => ⟨hs i hi,h⟩))
    · intro V hv
      apply local_card hg hr hl hb
      intro i hi j hj _
      exact (mul_le_mul_of_nonneg_left (by linarith [(hv j hj).1.lt]) hg.le).trans
        ((hv i hi).2.trans hb')
    intro V hv
    apply local_card hg hr hl hb
    intro i hi j hj hij
    have a := (hv i hi).1
    have b := (hv j hj).1
    exact local_ent_x hg a.pos b.lt (by gcongr) a.room a.near a.err b.err (hv j hj).2
  intro S hs
  apply count_split (fun i => LocalWing g h L B y (r*i) ∧ g*(r*i-y) ≤ B)
    (fun i => LocalWing g h L B y (r*i) ∧ (r*i)^2 ≤ B*(r*i-y)^2)
    (fun i hi => (hs i hi).gap.imp (fun h => ⟨hs i hi,h⟩) (fun h => ⟨hs i hi,h⟩))
  · intro V hv
    apply local_card hg hr hl hb
    intro i hi j hj _
    exact (mul_le_mul_of_nonneg_left (by linarith [(hv i hi).1.lt]) hg.le).trans
      ((hv j hj).2.trans hb')
  intro V hv
  apply local_card hg hr hl hb
  intro i hi j hj hij
  have a := (hv i hi).1
  have b := (hv j hj).1
  exact local_ent_y hg a.pos a.lt (by gcongr) b.room
    (by linarith [a.pos,a.lt,b.near]) a.err b.err (hv i hi).2


def localLeaf (R : ℕ) (L : ℝ) (g h z r s l n : ℕ) : Prop :=
  let B := 14*L*(R:ℝ)^36/(l*s)
  ∃ u : ℕ, (z*r+l=g*u ∨ z*r=g*u+l) ∧ (g:ℝ)*r ≤ B ∧
    ∃ t : ℕ, 3*n=g*h*(r*t)*(s*u) ∧ localBox g h L B (r*t : ℝ) (s*u : ℝ)

def localGroup (R : ℕ) (L : ℝ) (g h n : ℕ) : Prop :=
  ∃ z ∈ (g*h).divisors, ∃ r ∈ Icc 1 (R^24), ∃ s ∈ Icc 1 (R^24),
    ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n

def localCluster (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h, SmallRatio (R^2) L g h ∧ localGroup R L g h n

lemma local_leaf_card {R g h z r s l : ℕ} {L : ℝ} {S : Finset ℕ}
    (hl : 1 ≤ L) (hg : 0<g) (hr : 0<r)
    (hc : ∀ n ∈ S, localLeaf R L g h z r s l n) :
    (S.card:ℝ) ≤ 435568*L^2*(R:ℝ)^36/g/r/s/l := by
  let B := 14*L*(R:ℝ)^36/(l*s)
  have hL : 0<L := by linarith
  have hb : 0 ≤ B := by unfold B;positivity
  have hh : 2*(15556*L*B/((g:ℝ)*r))=435568*L^2*(R:ℝ)^36/g/r/s/l := by unfold B;ring
  rw [← hh]
  apply count_layer (fun (u n : ℕ) => (z*r+l=g*u ∨ z*r=g*u+l) ∧ (g:ℝ)*r ≤ B ∧
    ∃ t : ℕ, 3*n=g*h*(r*t)*(s*u) ∧ localBox g h L B (r*t : ℝ) (s*u : ℝ))
    (by positivity) hc
  · intro I hi
    have hh' : I ⊆ {(z*r+l)/g,(z*r-l)/g} := by
      intro i hi'
      obtain ⟨n,h,_⟩ := hi i hi'
      simp only [mem_insert,mem_singleton]
      rcases h with h|h
      · exact .inl (by rw [h,Nat.mul_div_cancel_left _ hg])
      exact .inr (by rw [h,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hg])
    exact_mod_cast (card_le_card hh').trans (card_le_two)
  intro u T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact ent_card_image (fun t => localBox g h L B (r*t : ℝ) (s*u : ℝ)) (fun t => g*h*(r*t)*(s*u)) _
    (fun m hm => by obtain ⟨t,he,h⟩ := (ht m hm).2.2;exact ⟨t,h,he⟩)
    (fun _ hh' => local_count (by positivity) (by positivity) hl (ht n hn).2.1 hh')


lemma local_sum {R g h z : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 1 ≤ L) (hg : 0<g)
    (hc : ∀ n ∈ S, ∃ r ∈ Icc 1 (R^24), ∃ s ∈ Icc 1 (R^24),
      ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n) :
    (S.card:ℝ) ≤ 435568*L^2*(R:ℝ)^36/g*(1+Real.log ↑(R^24))^3 := by
  have hp : 0 ≤ Real.log ↑(R^24) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 24 R hR)
  rw [pow_succ _ 2,sq (1+Real.log ↑(R^24)),← mul_assoc,← mul_assoc]
  apply ent_harm_cover (R^24) (fun r n => ∃ s ∈ Icc 1 (R^24),
    ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n) _ (by positivity) hc
  intro r hr T ht
  rw [mul_div_right_comm,mul_div_right_comm _ _ (r:ℝ)]
  apply ent_harm_cover (R^24) (fun s n => ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n)
    _ (by positivity) ht
  intro s _ V hv
  rw [mul_div_right_comm]
  apply ent_harm_cover (R^24) (fun l n => localLeaf R L g h z r s l n) _ (by positivity) hv
  intro l _ W hw
  exact local_leaf_card hL hg (mem_Icc.mp hr).1 hw

lemma local_group_card {R g h : ℕ} {L : ℝ} {S : Finset ℕ}
    (hR : 0<R) (hL : 1 ≤ L) (hs : SmallRatio (R^2) L g h)
    (hc : ∀ n ∈ S, localGroup R L g h n) :
    (S.card:ℝ) ≤ 5226816*L^2*(R:ℝ)^36*(1+Real.log ↑(R^24))^3 := by
  have hg := hs.pos
  have hh : h ≤ 36*g := by
    exact_mod_cast (div_le_iff₀ (by positivity : 0 < (g:ℝ))).mp hs.tight.hi
  apply (ent_cover (g*h).divisors (fun z n => ∃ r ∈ Icc 1 (R^24), ∃ s ∈ Icc 1 (R^24),
    ∃ l ∈ Icc 1 (R^24), localLeaf R L g h z r s l n)
    (fun _ => 435568*L^2*(R:ℝ)^36/g*(1+Real.log ↑(R^24))^3)
    hc (fun _ _ _ ht => local_sum hR hL hg ht)).trans
  rw [sum_const,nsmul_eq_mul]
  have hp : 0 ≤ Real.log ↑(R^24) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 24 R hR)
  apply (mul_le_mul_of_nonneg_right (divisor_window hh) (by positivity)).trans
  exact le_of_eq (by field_simp;ring)

lemma local_cluster_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hR : 0<R) (hL : 1 ≤ L)
    (hc : ∀ n ∈ S, localCluster R L n) :
    (S.card:ℝ) ≤ (72*(L+16)+2)*(5226816*L^2*(R:ℝ)^36*(1+Real.log ↑(R^24))^3) := by
  have hp : 0 ≤ Real.log ↑(R^24) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_pow 24 R hR)
  apply count_layer (fun (z : ℕ × ℕ) n => SmallRatio (R^2) L z.1 z.2 ∧ localGroup R L z.1 z.2 n)
    (by positivity)
  · intro n hn
    obtain ⟨g,h,hh⟩ := hc n hn
    exact ⟨(g,h),hh⟩
  · intro I hi
    exact small_ratio_card (by linarith : 0 ≤ L) I (fun z hz => (hi z hz).choose_spec.1)
  intro z T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact local_group_card hR hL (ht n hn).1 fun i hi => (ht i hi).2


lemma LocalWing.enlarge {g h L B D x y : ℝ} (w : LocalWing g h L D x y) (hD : D ≤ B) :
    LocalWing g h L B x y := by
  refine ⟨w.pos,w.lt,w.near,w.room,w.err,?_⟩
  exact w.gap.imp (fun hh => hh.trans hD)
    (fun hh => hh.trans (mul_le_mul_of_nonneg_right hD (sq_nonneg _)))

lemma local_ordered {R g h x y n c z r s : ℕ} {L D : ℝ}
    (he : 3*n=g*h*x*y) (hz : z ∣ g*h) (hp : 0 < g*h) (hc : c=z*r*s)
    (hl : r ≤ s) (hx : r ∣ x) (hy : s ∣ y) (hd : 0<c) (hu : c ≤ R^24)
    (hn : c ≠ g*y) (hgy : g*y ≤ R^24)
    (hw : |(c:ℝ)-g*y| * D ≤ 14*L*(R:ℝ)^36) (hD : (g:ℝ)*R^12 ≤ D)
    (ha : localBox g h L D x y) :
    localGroup R L g h n := by
  have hz0 := Nat.pos_of_dvd_of_pos hz hp
  have hr : 0 < r := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero,zero_mul] at hc;omega)
  have hs := hr.trans_le hl
  have hs' : s ≤ R^24 := (Nat.le_mul_of_pos_left s (Nat.mul_pos hz0 hr)).trans (hc ▸ hu)
  have hsq : r ≤ R^12 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul,sq]
    have h := Nat.le_mul_of_pos_left r hz0
    exact (Nat.mul_le_mul h hl).trans (hc ▸ hu)
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := hy
  let l := z*r-g*u+(g*u-z*r)
  have hh : z*r+l=g*u ∨ z*r=g*u+l := by unfold l;omega
  have h1 : 1 ≤ l := by
    have hh' : z*r≠g*u := fun h => hn (by rw [hc,h];ring)
    unfold l;omega
  have h2 : l ≤ R^24 := by
    have hh1 := (Nat.le_mul_of_pos_right (z*r) hs).trans (hc ▸ hu : z*r*s ≤ R^24)
    have hh2 : g*u ≤ R^24 := by
      rw [mul_left_comm] at hgy
      exact (Nat.le_mul_of_pos_left _ hs).trans hgy
    unfold l;omega
  have h3 : |(c:ℝ)-g*(↑(s*u):ℝ)| = (l:ℝ)*s := by
    rw [hc]
    push_cast
    rcases hh with h|h
    · have hh' : (z:ℝ)*r+l=g*u := by exact_mod_cast h
      rw [mul_left_comm (g:ℝ),← hh',show (z:ℝ)*r*s-s*(z*r+l)=-(l*s:ℝ) by ring,
        abs_neg,abs_of_nonneg (by positivity)]
    have hh' : (z:ℝ)*r=g*u+l := by exact_mod_cast h
    rw [hh',show ((g:ℝ)*u+l)*s-g*(s*u)=(l:ℝ)*s by ring,abs_of_nonneg (by positivity)]
  rw [h3] at hw
  have h4 : D ≤ 14*L*(R:ℝ)^36/((l:ℝ)*s) := (le_div_iff₀ (by positivity : 0 < (l:ℝ)*s)).mpr (by rw [mul_comm];exact hw)
  refine ⟨z,Nat.mem_divisors.mpr ⟨hz,hp.ne'⟩,r,mem_Icc.mpr ⟨hr,hl.trans hs'⟩,
    s,mem_Icc.mpr ⟨hs,hs'⟩,l,mem_Icc.mpr ⟨h1,h2⟩,u,hh,?_,t,he,?_⟩
  · exact le_trans (by exact_mod_cast Nat.mul_le_mul_left g hsq) (hD.trans h4)
  push_cast at ha
  exact ha.imp (fun h => h.enlarge h4) (fun h => h.enlarge h4)

lemma local_from {R g h x y n c : ℕ} {L D : ℝ}
    (he : 3*n=g*h*x*y) (hp : 0 < g*h) (hc : c ∣ 3*n)
    (hd : 0<c) (hu : c ≤ R^24) (h1 : c≠g*x) (h2 : c≠g*y)
    (hx : g*x ≤ R^24) (hy : g*y ≤ R^24)
    (hw : |(c:ℝ)-g*x| * D ≤ 14*L*(R:ℝ)^36) (hw' : |(c:ℝ)-g*y| * D ≤ 14*L*(R:ℝ)^36)
    (hD : (g:ℝ)*R^12 ≤ D) (ha : LocalWing g h L D x y) : localGroup R L g h n := by
  rw [he] at hc
  obtain ⟨v,s,hv,hs,he'⟩ := Nat.dvd_mul.mp hc
  obtain ⟨z,r,hz,hr,hz'⟩ := Nat.dvd_mul.mp hv
  rw [← hz'] at he'
  rcases le_total r s with h|h
  · exact local_ordered he hz hp he'.symm h hr hs hd hu h2 hy hw' hD (.inl ha)
  rw [mul_right_comm] at he
  exact local_ordered he hz hp (by rw [← he'];ring) h hs hr hd hu h1 hx hw hD (.inr ha)


lemma LocalWing.scale {g h L B x y m : ℝ} (hm : 0 < m) (w : LocalWing (g*m) (h*m) L B x y) :
    LocalWing g h L B (m*x) (m*y) := by
  refine ⟨mul_pos hm w.pos,mul_lt_mul_of_pos_left w.lt hm,?_,?_,?_,?_⟩
  · rw [mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left w.near hm.le
  · simpa only [mul_assoc] using w.room
  · simpa only [entDiff,mul_assoc] using w.err
  rw [← mul_sub]
  rcases w.gap with h|h
  · exact .inl (by rwa [← mul_assoc])
  right
  rw [mul_pow,mul_pow,mul_left_comm B]
  gcongr

lemma local_reduce {R g h x y n c : ℕ} {L D : ℝ} (he : 3*n=g*y*(h*x))
    (hg : 0<g) (hh : g<h) (hs : g ≤ (R^2)^2) (ht : Tight (R^2) L ((h:ℝ)/g))
    (hc : c ∣ 3*n) (hd : 0<c) (hu : c ≤ R^24) (h1 : c≠g*x) (h2 : c≠g*y)
    (hx : g*x ≤ R^24) (hy : g*y ≤ R^24)
    (hw : |(c:ℝ)-↑(g*x)| * D ≤ 14*L*(R:ℝ)^36) (hw' : |(c:ℝ)-↑(g*y)| * D ≤ 14*L*(R:ℝ)^36)
    (hD : (g:ℝ)*R^12 ≤ D) (ha : LocalWing g h L D x y) : localCluster R L n := by
  obtain ⟨i,j,m,hi,hg',hh'⟩ := small_ratio_reduce hg hh hs ht
  subst g h
  have he' : 3*n=i*j*(m*x)*(m*y) := by rw [he];ring
  have hi0 := hi.pos
  have hj := hi0.trans hi.low
  have hm : 0 < m := Nat.pos_of_mul_pos_left hg
  rw [mul_assoc] at h1 h2 hx hy
  push_cast at hw hw' ha
  simp only [mul_assoc (i:ℝ)] at hw hw'
  have hD' : (i:ℝ)*R^12 ≤ D := by
    apply le_trans _ hD
    gcongr
    exact Nat.le_mul_of_pos_right i hm
  refine ⟨i,j,hi,local_from he' (by positivity) hc hd hu h1 h2 hx hy
    (by push_cast;exact hw) (by push_cast;exact hw') hD' ?_⟩
  push_cast
  exact ha.scale (by positivity)


lemma local_weight {R d b A : ℝ} (hA : 0<A) (hd : A<d)
    (hb : A*d^2 < b^2) (hb' : b^2 ≤ R^48) :
    ∃ D, A ≤ D ∧ D ≤ R^16 ∧ d*D^2 ≤ R^48 ∧ (d ≤ D ∨ b^2 ≤ D*d^2) := by
  have hd0 := hA.trans hd
  let D := min d (b^2/d^2)
  have h1 : A ≤ D := le_min hd.le ((le_div_iff₀ (by positivity)).mpr hb.le)
  have h2 : D ≤ d := min_le_left _ _
  have h3 : D*d^2 ≤ b^2 := (le_div_iff₀ (by positivity : 0<d^2)).mp (min_le_right _ _)
  have hD := hA.trans_le h1
  have hh : d*D^2 ≤ R^48 := by
    apply le_trans _ (h3.trans hb')
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_pos hd0 hD).le]
  refine ⟨D,h1,?_,hh,?_⟩
  · apply (pow_le_pow_iff_left₀ hD.le (by positivity : 0 ≤ R^16) (by decide : 3≠0)).mp
    rw [← pow_mul]
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg D)] : D^3 ≤ d*D^2) hh
  unfold D
  rcases le_total d (b^2/d^2) with h|h
  · exact .inl (by rw [min_eq_left h])
  right
  rw [min_eq_right h,div_mul_cancel₀ _ (by positivity)]

lemma local_spread_radius {R d D L : ℝ} (hR : 0<R) (hl : 1 ≤ L) (hd0 : 0<d)
    (hd : d ≤ R^24) (hD : 0<D) (hh : d*D^2 ≤ R^48) :
    d ≤ 7*L*R^36/D ∧ R^24*(49*d*L) ≤ (7*L*R^36/D)^2 := by
  have hL : 0 < L := by linarith
  constructor
  · rw [le_div_iff₀ hD]
    apply le_trans _ (le_mul_of_one_le_left (by positivity : 0 ≤ R^36) (by linarith : 1 ≤ 7*L))
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = d*(d*D^2) := by ring
      _ ≤ R^24*R^48 := by gcongr
      _ = _ := by ring
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = 49*L*R^24*(d*D^2) := by ring
    _ ≤ 49*L^2*R^24*R^48 := by gcongr;nlinarith
    _ = _ := by ring


lemma local_branch {R g h x y : ℕ} {L : ℝ} (hR : 0 < R)
    (e : EntPair (R^48) L g h x y) (hne : y ≤ 2*x)
    (hn : ¬localBox g h L ((g:ℝ)*R^12) y x) :
    ∃ D, (g:ℝ)*R^12 ≤ D ∧ g ≤ (R^2)^2 ∧ (↑(g*y:ℕ)-↑(g*x:ℕ) : ℝ)*D^2 ≤ (R:ℝ)^48 ∧
      LocalWing g h L D x y := by
  have hg : (0:ℝ)<g := by exact_mod_cast e.gpos
  have hx : (0:ℝ)<x := by exact_mod_cast e.xpos
  have hxy : (x:ℝ)<y := by exact_mod_cast e.xy
  have hy : (y:ℝ) ≤ 2*x := by exact_mod_cast hne
  have hlow : (g:ℝ)*y<h*x := by exact_mod_cast e.low
  have ha : ¬((g:ℝ)*((y:ℝ)-x) ≤ g*R^12 ∨ (y:ℝ)^2 ≤ g*R^12*((y:ℝ)-x)^2) :=
    fun hh => hn (.inr ⟨hx,hxy,hy,hlow,e.near,hh⟩)
  push Not at ha
  have hh : (g:ℝ)*R^12*(g*((y:ℝ)-x))^2 < ((g:ℝ)*y)^2 := by
    rw [mul_pow,mul_pow,mul_left_comm]
    exact mul_lt_mul_of_pos_left ha.2 (by positivity)
  have hb : ((g:ℝ)*y)^2 ≤ (R:ℝ)^48 := by exact_mod_cast e.height.2.2.2.1
  obtain ⟨D,hD,hD',hw,hh'⟩ := local_weight (by positivity) ha.1 hh hb
  refine ⟨D,hD,?_,by push_cast;rw [← mul_sub];exact hw,hx,hxy,hy,hlow,e.near,?_⟩
  · have ht : (g:ℝ)*R^12 ≤ ((R:ℝ)^2)^2*R^12 :=
      hD.trans (hD'.trans (le_of_eq (by ring)))
    exact_mod_cast (mul_le_mul_iff_left₀ (by positivity : 0<(R:ℝ)^12)).mp ht
  rcases hh' with h1|h1
  · exact .inl h1
  rw [mul_pow,mul_pow,mul_left_comm D] at h1
  exact .inr ((mul_le_mul_iff_right₀ (by positivity : 0<(g:ℝ)^2)).mp h1)


lemma local_close {R g h x y n c : ℕ} {L : ℝ} (hr : 0<R)
    (hl : 1 ≤ L) (hp : 0 < 3*n) (hu : 3*n ≤ R^48) (hl' : Real.log (2*↑(3*n):ℝ) ≤ L)
    (he : 3*n=g*y*(h*x)) (e : EntPair (R^48) L g h x y)
    (hm : magClose (3*n) (g*x) (g*y)) (hh : magThird (3*n) (g*x) (g*y) c)
    (hd : R^12 < g*(y-x)) (hne : y ≤ 2*x)
    (ht : Tight (R^3) L ((h:ℝ)/g)) (hn : ¬localBox g h L ((g:ℝ)*R^12) y x) :
    localCluster R L n := by
  obtain ⟨D,hD,hg,hw,ha⟩ := local_branch hr e hne hn
  have hx := Nat.mul_le_mul_left g e.xy.le
  have hb : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact e.height.2.2.2.1)
  have hR : (0:ℝ)<R := by positivity
  have hg0 := e.gpos
  have hD' : 0 < D := (by positivity : 0 < (g:ℝ)*R^12).trans_le hD
  rw [Nat.mul_sub] at hd
  have hd0 : (R:ℝ)^12 < ↑(g*y:ℕ)-↑(g*x:ℕ) := by rw [← Nat.cast_sub hx];exact_mod_cast hd
  have hd1 : (↑(g*y:ℕ)-↑(g*x:ℕ) : ℝ) ≤ (R:ℝ)^24 := by
    rw [← Nat.cast_sub hx];exact_mod_cast (Nat.sub_le _ _).trans hb
  have hP : (↑(3*n):ℝ) ≤ ((R:ℝ)^24)^2 := by rw [← pow_mul];exact_mod_cast hu
  have ht' : (R:ℝ)^24 ≤ (↑(g*y:ℕ)-↑(g*x:ℕ) : ℝ)^2 := by
    rw [show (R:ℝ)^24=(R^12)^2 by ring]
    gcongr
  have hw' := local_spread_radius hR hl ((by positivity : (0:ℝ)<R^12).trans hd0) hd1 hD' hw
  have hz := mag_spread hp hm hh hP (by positivity) ht' hl' hw'.1 hw'.2
  have hy : c ≤ R^24 := by
    obtain ⟨_,_,_,hc,hc',_⟩ := hh
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [← pow_mul,sq]
    exact (Nat.mul_le_mul_left c hc'.le).trans ((Nat.mul_div_cancel' hc).le.trans hu)
  have ht2 : Tight (R^2) L ((h:ℝ)/g) := by
    refine ⟨ht.lo,ht.hi,le_trans ?_ ht.near⟩
    have h23 := Nat.pow_le_pow_right hr (by decide : 2≤3)
    gcongr
  rw [← mul_div_assoc,show (2:ℝ)*(7*L*R^36)=14*L*R^36 by ring] at hz
  exact local_reduce he hg0 e.height.2.1 hg ht2 hh.2.2.2.1 hh.1 hy hh.2.1 hh.2.2.1
    (hx.trans hb) hb ((le_div_iff₀ hD').mp hz.1) ((le_div_iff₀ hD').mp hz.2) hD ha


def localShort (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ g*(x*(y-x)) ≤ R^36

def localLong (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g h x y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ g ≤ R^12 ∧ x ≤ R^6*(y-x)

def localNarrow (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  ∃ g x, 0<g ∧ 0<x ∧ g ≤ R^12 ∧ g*x ≤ R^24 ∧
    ∃ h y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧ localBox g h L ((g:ℝ)*R^12) y x

lemma local_count_short {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0<R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, localShort R L n) :
    (S.card:ℝ) ≤ ↑(R^36)*(72*L+1)*(1+Real.log ↑(R^36))*(1+Real.log ↑(R^36)) := by
  apply ent_hyper_three (R^36)
    (fun g x d n => ∃ h, 3*n=g*(x+d)*(h*x) ∧ EntPair (R^48) L g h x (x+d))
    _ (by positivity) (Nat.succ_le_of_lt (by positivity))
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hp⟩ := hc n hn
    refine ⟨g,x,y-x,e.gpos,e.xpos,Nat.sub_pos_of_lt e.xy,hp,h,?_⟩
    rw [Nat.add_sub_of_le e.xy.le]
    exact ⟨he,e⟩
  intro g x d V hv
  apply ent_card_image (fun h => EntPair (R^48) L g h x (x+d)) (fun h => g*(x+d)*(h*x)) _
  · intro n hn;obtain ⟨h,he,e⟩ := hv n hn;exact ⟨h,e,he⟩
  exact ent_h_card hl

lemma local_short_choice {R g h x y : ℕ} {L : ℝ} (hr : 0<R)
    (e : EntPair (R^48) L g h x y)
    (hu : R^12 ≤ g ∨ g*(y-x) ≤ R^12) :
    g*(x*(y-x)) ≤ R^36 := by
  have hh := e.height
  have hg := e.gpos
  have hb : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact hh.2.2.2.1)
  rcases hu with hu|h
  · apply (Nat.mul_le_mul_left_iff (by positivity : 0 < R^12)).mp
    rw [← pow_add]
    apply le_trans _ e.bound
    calc
      _ ≤ h * (g*(x*y)) := by exact Nat.mul_le_mul (hu.trans hh.2.1.le) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      _ = _ := by ring
  · rw [mul_left_comm]
    have h1 := (Nat.le_mul_of_pos_left y hg).trans hb
    exact (Nat.mul_le_mul (e.xy.le.trans h1) h).trans (by rw [← pow_add])

def localCases (R : ℕ) (L : ℝ) (n : ℕ) : Prop :=
  localShort R L n ∨ localLong R L n ∨ localNarrow R L n ∨ localCluster R L n


lemma local_route {R n a b : ℕ} {L : ℝ} (hr : 2 ≤ R)
    (hp : 0 < 3*n) (hu : 3*n ≤ R^48) (hl : 1 ≤ L) (hl' : L < (R:ℝ)^12)
    (hlog : 4*Real.log (2*↑(3*n):ℝ) ≤ L)
    (hm : magClose (3*n) a b) (ht : b ≤ 2*a → ∃ c, magThird (3*n) a b c) :
    localCases R L n := by
  obtain ⟨g,h,x,y,he,rfl,rfl,e⟩ := ent_from_pair hp hu hlog hm
  have hr0 : 0<R := by omega
  have hb : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (by rw [← pow_mul];exact e.height.2.2.2.1)
  by_cases hs : R^12 ≤ g ∨ g*(y-x) ≤ R^12
  · exact .inl ⟨g,h,x,y,he,e,local_short_choice hr0 e hs⟩
  push Not at hs
  obtain ⟨hg,hd⟩ := hs
  right
  by_cases hf : x ≤ R^6*(y-x)
  · exact .inl ⟨g,h,x,y,he,e,hg.le,hf⟩
  have hy : y ≤ 2*x := by
    have := Nat.le_mul_of_pos_left (y-x) (by positivity : 0 < R^6)
    omega
  have hu' : h ≤ 36*g := by
    apply (Nat.mul_le_mul_right_iff e.xpos).mp
    nlinarith [e.height.2.2.2.2.1]
  have hg' : (0:ℝ)<g := by exact_mod_cast e.gpos
  have hd' : ((R:ℝ)^3)^4 ≤ g*((y:ℝ)-x) := by
    rw [← pow_mul,← Nat.cast_sub e.xy.le];exact_mod_cast hd.le
  have hr3 : (2:ℝ) ≤ (R:ℝ)^3 := by exact_mod_cast hr.trans (Nat.le_self_pow (by decide) _)
  have hT : Tight (R^3) L ((h:ℝ)/g) := by
    refine ⟨(one_lt_div hg').mpr (by exact_mod_cast e.height.2.1),
      (div_le_iff₀ hg').mpr (by exact_mod_cast hu'),?_⟩
    rw [Nat.cast_pow]
    apply tune_main hg' (by exact_mod_cast e.height.2.1) (by exact_mod_cast e.xpos)
      (by exact_mod_cast e.xy) (by exact_mod_cast e.low) hr3 e.near _ hd'
    · rw [← pow_mul,← Nat.cast_sub e.xy.le];exact_mod_cast (le_of_not_ge hf)
    rw [← pow_mul] at hd'
    exact hl'.trans_le hd'
  right
  by_cases hn : localBox g h L ((g:ℝ)*R^12) y x
  · exact .inl ⟨g,x,e.gpos,e.xpos,hg.le,(Nat.mul_le_mul_left _ e.xy.le).trans hb,h,y,he,hT,hn⟩
  obtain ⟨c,hc⟩ := ht (by nlinarith)
  exact .inr (local_close hr0 hl hp hu (by linarith) he e hm hc hd hy hT hn)


lemma local_far_y {R g h x u y : ℕ} {L : ℝ}
    (e : EntPair (R^48) L g h x u) (e' : EntPair (R^48) L g h x y) (huy : u ≤ y)
    (hr : 0 < R) (hu : x ≤ R^6*(u-x)) :
    (y:ℝ) ≤ u + 15552*L*R^12/g := by
  have hg : (0:ℝ) < g := by exact_mod_cast e.gpos
  have h1 : y ≤ 18*u := by
    apply (Nat.mul_le_mul_left_iff e.gpos).mp
    nlinarith [e'.low,e.high]
  have h2 : (u:ℝ)^2 ≤ (4*(R:ℝ)^12)*((u:ℝ)-x)^2 := by
    have hu' : u ≤ 2*R^6*(u-x) := by
      have h := Nat.le_mul_of_pos_left (u-x) (by positivity : 0 < R^6)
      rw [mul_assoc]
      have := e.xy
      omega
    have hu'' : (u:ℝ) ≤ 2*R^6*((u:ℝ)-x) := by
      rw [← Nat.cast_sub e.xy.le];exact_mod_cast hu'
    exact (pow_le_pow_left₀ (by positivity) hu'' 2).trans (le_of_eq (by ring))
  rw [← sub_le_iff_le_add',le_div_iff₀ hg,mul_comm]
  have h3 := local_ent_y hg (by exact_mod_cast e.xpos) (by exact_mod_cast e.xy)
    (by exact_mod_cast huy) (by exact_mod_cast e'.low) (by exact_mod_cast h1) e.near e'.near h2
  linarith

lemma local_far_card {R g h x : ℕ} {L : ℝ} (hr : 0<R) (hl : 0 ≤ L)
    (hg : 1 ≤ g) (hgr : g ≤ R^12)
    (T : Finset ℕ) (ht : ∀ i ∈ T, EntPair (R^48) L g h x i ∧ x ≤ R^6*(i-x)) :
    (T.card:ℝ) ≤ (15552*L+1)*R^12/g := by
  have h1 : (T.card:ℝ) ≤ 15552*L*R^12/g+1 := by
    apply ent_card_size (by positivity)
    intro i hi j hj hij
    exact local_far_y (ht i hi).1 (ht j hj).1 hij hr (ht i hi).2
  have h2 : (g:ℝ) ≤ (R:ℝ)^12 := by exact_mod_cast hgr
  apply h1.trans
  field_simp
  linarith


lemma local_long_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ n ∈ S, localLong R L n) :
    (S.card:ℝ) ≤ (18*R^24*((15552*L+1)*R^12)*(1+Real.log (18*R^24)))*(1+Real.log (R^12)) := by
  let U := 18*R^24
  have hu : 1 ≤ (U:ℝ) := by exact_mod_cast (show 1 ≤ U by unfold U;exact Nat.succ_le_of_lt (by positivity))
  have hu' := Real.log_nonneg hu
  have hu0 : (U:ℝ)=18*R^24 := by unfold U;push_cast;rfl
  rw [← hu0,← Nat.cast_pow R 12]
  apply ent_harm_cover (R^12) (fun g n => ∃ h x y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ x ≤ R^6*(y-x))
    _ (by positivity)
  · intro n hn
    obtain ⟨g,h,x,y,he,e,hg,hgap⟩ := hc n hn
    exact ⟨g,mem_Icc.mpr ⟨e.gpos,hg⟩,h,x,y,he,e,hgap⟩
  intro g hg T ht
  have h1 := mem_Icc.mp hg
  apply (ent_hyper_two (S:=T) U U
    (fun h x n => ∃ y, 3*n=g*y*(h*x) ∧ EntPair (R^48) L g h x y ∧ x ≤ R^6*(y-x))
    ((15552*L+1)*R^12/g) (by positivity) le_rfl _ _).trans
  · exact le_of_eq (by push_cast;ring)
  · intro n hn
    obtain ⟨h,x,y,he,e,hgap⟩ := ht n hn
    obtain ⟨hh,_,_,hb,hhx,_⟩ := e.height
    have h2 : g*y ≤ R^24 := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      (by rw [← pow_mul];exact hb)
    exact ⟨h,x,hh,e.xpos,hhx.trans (Nat.mul_le_mul_left _ h2),y,he,e,hgap⟩
  intro h x V hv
  apply ent_card_image (fun y => EntPair (R^48) L g h x y ∧ x ≤ R^6*(y-x)) (fun y => g*y*(h*x)) _
  · intro n hn;obtain ⟨y,he,e,hgap⟩ := hv n hn;exact ⟨y,⟨e,hgap⟩,he⟩
  exact local_far_card hr hl h1.1 h1.2



lemma local_narrow_row {R g x : ℕ} {L : ℝ} {S : Finset ℕ}
    (hr : 0 < R) (hl : 1 ≤ L) (hg : 0 < g) (hg' : g ≤ R^12)
    (hc : ∀ n ∈ S, ∃ h y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧
      localBox g h L ((g:ℝ)*R^12) y x) :
    (S.card:ℝ) ≤ (72*(L+16)+1)*(15556*L*(R:ℝ)^12) := by
  have hL : 0<L := by linarith
  apply count_layer (fun (h n : ℕ) => ∃ y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧
      localBox g h L ((g:ℝ)*R^12) y x) (by positivity) hc
  · intro I hi
    apply (tight_card (by positivity : 0<R^3) hg hL.le I _).trans
    · apply add_le_add _ le_rfl
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by rw [Nat.cast_pow,← pow_mul];exact_mod_cast hg') (by positivity)
    intro h hh
    obtain ⟨_,_,_,ht,_⟩ := hi h hh
    exact ht
  intro h T ht
  apply ent_card_image (fun y => localBox g h L ((g:ℝ)*R^12) y x) (fun y => g*y*(h*x))
  · intro n hn
    obtain ⟨y,he,_,hy⟩ := ht n hn
    exact ⟨y,hy,he⟩
  intro I hi
  have hb : (g:ℝ)*1 ≤ g*(R:ℝ)^12 := by
    gcongr
    exact_mod_cast Nat.one_le_pow 12 R hr
  have hh := local_count (h:=h) (y:=x) (T:=I) (by positivity) one_pos hl hb
    (fun i h => by rw [one_mul];exact hi i h)
  exact hh.trans (le_of_eq (by field_simp))

lemma local_narrow_card {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L)
    (hc : ∀ n ∈ S, localNarrow R L n) :
    (S.card:ℝ) ≤ ↑(R^24)*((72*(L+16)+1)*(15556*L*(R:ℝ)^12))*(1+Real.log ↑(R^24)) := by
  have hL : 0<L := by linarith
  apply ent_hyper_two (R^24) (R^24)
    (fun g x n => 0<g ∧ g ≤ R^12 ∧ ∃ h y, 3*n=g*y*(h*x) ∧ Tight (R^3) L ((h:ℝ)/g) ∧
      localBox g h L ((g:ℝ)*R^12) y x) _ (by positivity) le_rfl
  · intro n hn
    obtain ⟨g,x,hg,hx,hg',he,h⟩ := hc n hn
    exact ⟨g,x,hg,hx,he,hg,hg',h⟩
  intro g x T ht
  rcases T.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨n,hn⟩ := hne
  exact local_narrow_row hr hl (ht n hn).1 (ht n hn).2.1 fun n hn => (ht n hn).2.2


lemma local_raw {R : ℕ} {L : ℝ} {S : Finset ℕ} (hr : 0 < R) (hl : 1 ≤ L)
    (hc : ∀ n ∈ S, localCases R L n) :
    (S.card:ℝ) ≤ (R:ℝ)^36*(72*L+1)*(1+Real.log (R^36))*(1+Real.log (R^36)) +
      (18*R^24*((15552*L+1)*R^12)*(1+Real.log (18*R^24))*(1+Real.log (R^12)) +
      (R^24*((72*(L+16)+1)*(15556*L*R^12))*(1+Real.log (R^24)) +
      (72*(L+16)+2)*(5226816*L^2*R^36*(1+Real.log (R^24))^3))) := by
  apply count_split (localShort R L)
    (fun n => localLong R L n ∨ localNarrow R L n ∨ localCluster R L n) hc
  · intro T ht
    simpa only [Nat.cast_pow] using local_count_short hr (by linarith : 0 ≤ L) ht
  intro T ht
  apply count_split (localLong R L) (fun n => localNarrow R L n ∨ localCluster R L n)
    ht (fun _ h => local_long_card hr (by linarith : 0 ≤ L) h)
  intro U hu
  apply count_split (localNarrow R L) (localCluster R L) hu
  · intro V hv
    simpa only [Nat.cast_pow] using local_narrow_card hr hl hv
  intro V hv
  simpa only [Nat.cast_pow] using local_cluster_card hr hl hv

noncomputable def localLog (R : ℕ) := 16+4*Real.log (18*(R:ℝ)^48)

lemma localLog_bound {R : ℕ} (hr : 0<R) : 16 ≤ localLog R := by
  have h1 : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h := Real.log_nonneg (by linarith [one_le_pow₀ h1 (n:=48)] : 1 ≤ 18*(R:ℝ)^48)
  unfold localLog;linarith



lemma local_estimate {R : ℕ} {S : Finset ℕ} (hr : 0 < R)
    (hc : ∀ n ∈ S, localCases R (localLog R) n) :
    (S.card:ℝ) ≤ 800000000*(R:ℝ)^36*(localLog R)^6 := by
  let r := (R:ℝ)
  let L := localLog R
  have hr1 : 1 ≤ r := by unfold r;exact_mod_cast hr
  have hr0 : 0 < r := by linarith
  have hL : 16 ≤ L := localLog_bound hr
  have hl : 0 ≤ L := by linarith
  have hlog (i : ℕ) (hi : i ≤ 48) : 0 ≤ Real.log (r^i) ∧ 1+Real.log (r^i) ≤ L := by
    have h1 := Real.log_nonneg (one_le_pow₀ hr1 (n:=i))
    have h2 := Real.log_le_log (by positivity : 0<r^i) ((pow_le_pow_right₀ hr1 hi).trans
      (by linarith [one_le_pow₀ hr1 (n:=48)] : r^48 ≤ 18*r^48))
    exact ⟨h1,by change 1+Real.log (r^i) ≤ 16+4*Real.log (18*r^48);linarith⟩
  obtain ⟨ha,ha'⟩ := hlog 36 (by decide)
  obtain ⟨hb,hb'⟩ := hlog 24 (by decide)
  obtain ⟨hd,hd'⟩ := hlog 12 (by decide)
  have he := Real.log_nonneg (by linarith [one_le_pow₀ hr1 (n:=24)] : 1 ≤ 18*r^24)
  have he' : 1+Real.log (18*r^24) ≤ L := by
    have hh : Real.log (18*r^24) ≤ Real.log (18*r^48) := by gcongr;norm_num
    change _ ≤ 16+4*Real.log (18*r^48)
    linarith
  have h1 : 72*L+1 ≤ 73*L := by linarith
  have h2 : 15552*L+1 ≤ 15553*L := by linarith
  have h3 : 72*(L+16)+1 ≤ 145*L := by linarith
  have h4 : 72*(L+16)+2 ≤ 145*L := by linarith
  apply (local_raw hr (by linarith : 1 ≤ L) hc).trans
  change r^36*(72*L+1)*(1+Real.log (r^36))*(1+Real.log (r^36)) +
    (18*r^24*((15552*L+1)*r^12)*(1+Real.log (18*r^24))*(1+Real.log (r^12)) +
    (r^24*((72*(L+16)+1)*(15556*L*r^12))*(1+Real.log (r^24)) +
    (72*(L+16)+2)*(5226816*L^2*r^36*(1+Real.log (r^24))^3))) ≤ 800000000*r^36*L^6
  calc
    _ ≤ r^36*(73*L)*L*L + (18*r^24*(15553*L*r^12)*L*L +
        (r^24*(145*L*(15556*L*r^12))*L+(145*L)*(5226816*L^2*r^36*L^3))) := by
      gcongr
    _ = r^36*(2535647*L^3+757888320*L^6) := by ring
    _ ≤ _ := by
      rw [mul_assoc,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h1' : 1 ≤ L := by linarith
      linarith only [pow_le_pow_right₀ h1' (by decide : 3≤6),show 0 ≤ L^6 by positivity]


lemma local_square_card {R : ℕ} {S : Finset ℕ}
    (hc : ∀ n ∈ S, n ≤ R^48 ∧ squareOrTriple n) :
    (S.card:ℝ) ≤ 2*((R:ℝ)^24+1) := by
  let I := range (R^24+1)
  have h : S ⊆ I.image (fun m => m^2) ∪ I.image (fun m => 3*m^2) := by
    intro n hn
    obtain ⟨hu,m,hm⟩ := hc n hn
    have hl : m^2 ≤ R^48 := by omega
    have hi : m ∈ I := mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by rw [← pow_mul];exact hl)))
    rcases hm with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨m,hi,h.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨m,hi,h.symm⟩)
  have hh := (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [← two_mul,show I.card=R^24+1 from card_range _] at hh
  exact_mod_cast hh

lemma local_level {n R : ℕ} (hr : 2 ≤ R) (hR : localLog R < (R:ℝ)^12) (hu : 3*n ≤ R^48)
    (he : a n=1) : localCases R (localLog R) n ∨ squareOrTriple n := by
  by_cases hn : n=0
  · exact .inr ⟨0,.inl (by simp [hn])⟩
  obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 3 (by decide)
  by_cases hs : IsSquare M
  · rw [hnM]
    exact .inr (square_or_triple k hs)
  have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
  have hM1 : M≠1 := fun h => hs (by rw [h];exact ⟨1,rfl⟩)
  have h := tri_needed (k:=k) (by omega : 1<M) h3 (by rwa [← hnM]) hs
  rw [← hnM] at h
  obtain ⟨i,j,hm,ht⟩ := h
  have hl := localLog_bound (by omega : 0<R)
  refine .inl (local_route hr (by omega) hu (by linarith) hR ?_ hm ht)
  have h1 : (↑(3*n):ℝ) ≤ (R:ℝ)^48 := by exact_mod_cast hu
  have h2 := Real.log_le_log (by positivity : (0:ℝ) < 2*↑(3*n:ℕ))
    (by linarith [show (0:ℝ) ≤ R^48 by positivity] : 2*↑(3*n:ℕ) ≤ 18*(R:ℝ)^48)
  unfold localLog
  linarith

open Classical in
theorem level_three_quarters {N R : ℕ} (hr : 2 ≤ R) (hn : 3*N ≤ R^48) :
    (↑(#{n ∈ range N | a n = 1}):ℝ) ≤
      800000004*(R:ℝ)^36*(16+4*Real.log (18*(R:ℝ)^48))^6 := by
  let S := (range N).filter (fun n => a n = 1)
  let L := localLog R
  change (S.card:ℝ) ≤ 800000004*(R:ℝ)^36*L^6
  have hl : 16 ≤ L := localLog_bound (by omega)
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1≤R by omega)
  have hl' : 1 ≤ L := by linarith
  have hu (n : ℕ) (hn' : n ∈ S) : 3*n ≤ R^48 := by
    have := mem_range.mp (mem_filter.mp hn').1
    omega
  by_cases h : L < (R:ℝ)^12
  · have hc (n : ℕ) (hn' : n ∈ S) : localCases R L n ∨ (n ≤ R^48 ∧ squareOrTriple n) := by
      have h1 := hu n hn'
      exact (local_level hr h h1 (mem_filter.mp hn').2).imp_right (fun h => ⟨by omega,h⟩)
    apply (count_split _ _ hc (fun _ h => local_estimate (by omega) h)
      (fun _ h => local_square_card h)).trans
    have h1 := pow_le_pow_right₀ hr1 (by decide : 24 ≤ 36)
    have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ (R:ℝ)^36) (one_le_pow₀ hl' (n:=6))
    change 800000000*(R:ℝ)^36*L^6 + 2*((R:ℝ)^24+1) ≤ _
    linarith [one_le_pow₀ hr1 (n:=36)]
  have hs : S.card ≤ N := (card_le_card (filter_subset _ _)).trans (card_range _).le
  have h0 : (S.card:ℝ) ≤ (R:ℝ)^48 := by exact_mod_cast (show S.card ≤ R^48 by omega)
  apply h0.trans
  rw [show (48:ℕ)=36+12 by decide,pow_add]
  exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
    ((le_of_not_gt h).trans (le_self_pow₀ hl' (by decide))) (by positivity) (by positivity)



lemma not_power_three {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) :
    ¬ ∃ i : ℕ, 3^k*M=3^i := by
  rintro ⟨i,hi⟩
  have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hd : M ∣ 3^i := hi ▸ dvd_mul_left M (3^k)
  exact hM.ne' ((hc.pow_right i).eq_one_of_dvd hd)

/-- Restrictions on the factors of any putative counterexample. -/
structure Candidate (k M : ℕ) : Prop where
  nontrivial : 1 < M
  three_free : ¬3 ∣ M
  large : 1000 < 3^k*M
  composite : ¬M.Prime
  low : 2*3^(k+1) < 5*M
  odd_low : Odd M → 3^(k+1) < M
  four_low : 4 ∣ M → 8*3^(k+1) < 5*M
  eight_low : 8 ∣ M → 4*3^(k+1) < M
  odd_factors : Odd M → closePair (3^(k+1)) M ∨ crossing (3^(k+1)) M
  least_factor : 20 ≤ M.minFac →
    (2*M < 3*3^(k+1) ∧ 3^(k+1) < M) ∨ 2*3^(k+1)*M.minFac^2 < 3*M
  dense : ∃ f g : ℕ, f*g=M ∧ 1 < f ∧ 3^(k+1)*M < 9*(min (3^(k+1)*g) f)^2
  proper : 3*3^(k+1) ≤ 2*M → cutoff (3^(k+1)) M < M/M.minFac
  two_primes : ∀ p q : ℕ, p.Prime → q.Prime → p < q → M=p*q →
    1 ≤ k ∧ p ≠ 2 ∧ (20 ≤ p → (2*(p*q) < 3*3^(k+1) ∧ 3^(k+1) < p*q) ∨
      (2*3^(k+1)*p < 3*q ∧ 2*q < 3*(3^(k+1)*p)))
  small_left : k=0 → ∀ p r L : ℕ, p.Prime → (L=2 ∨ L=5 ∨ L=7) → M ≠ L*p^r
  large_factor : ∀ p L : ℕ, p.Prime → M=L*p → 2*p < 5*(3^(k+1)*L)
  lucas : ∀ p r L : ℕ, p.Prime → Odd p → L.Coprime p → 0 < r → M=L*p^r →
    (p:ℤ) ∣ reduced (p^r) (3^(k+1)) L
  odd_factor : ∀ p s L : ℕ, p.Prime → 0 < s → M=L*p^(2*s+1) → p ≤ 3^(k+1)*L
  even_deep : ∀ p s L : ℕ, p.Prime → 2 ≤ s → M=L*p^(2*s) → 3^(k+1)*L < p →
    (p:ℤ)^2 ∣ central (3^(k+1)) L + p*((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f))

  lifted : ∀ p h i L : ℕ, p.Prime → L.Coprime p → M=L*p^(h+2*i+2) →
    (p:ℤ)^(h+2+i) ∣ (p:ℤ)^i * interior p h (3^(k+1)) L + boundary p (h+2*i+2) (3^(k+1)) L
  paired_signs : ∀ f g D l : ℕ, 1 < f → 0 < g → f*g=M →
    min (3^(k+1)*g) f=D → 3^(k+1)*M=D*l → 3 ≤ D → 3*D ≤ 2*l →
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧ G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x
  odd_composite : k=0 → ∀ p L s : ℕ, p.Prime → 1 < L → L < p → Odd L →
    M=L*p^(2*s+1) → s=0 ∧ 3*L < p
  tight_pair : closePair (3^(k+1)) M ∨ densePair (3^(k+1)) M
  tight_cross : Odd M → closePair (3^(k+1)) M ∨ crossNine (3^(k+1)) M
  all_lengths : ∀ L R A B : ℕ, L*R=M → (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) →
    ∃ i j : ℕ, i+j=L.primeFactorsList.length ∧ A^i < 9*3^(k+1)*R*B^j ∧
      3^(k+1)*A^j < 9*R*B^i
  all_odd_lengths : ∀ L R A B s : ℕ, L*R=M → 0 < A → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*s+1 →
    A^(s+1) < 9*3^(k+1)*R*B^s
  dyad_prime : k=0 → ∀ p r : ℕ, p.Prime → M=p*2^r → 2^r < 24*p
  finite_bounds : ∀ p L r : ℕ, p.Prime → 0 < r → M=L*p^r →
    p < primeLimit (3^(k+1)) L ∧ r < exponentLimit p (3^(k+1)) L
  scale_window : ∀ b D R x y : ℕ, M=R*D^2 → x*y=R → b+3 ≤ x*D →
    9*x ≤ 3^(k+1)*y → commonScale (3^(k+1)) M b D → D ≤ rateLimit (3^(k+1)*R) R
  middle_pairs : ∀ p q t : ℕ, p.Prime → q.Prime → 5 ≤ p → M=p*q → t=3^(k+1) →
    p<t → t<q → 2*t<t*p+1-q → 2*(t*p+1-q)<5*t → middleTest p q ((p*q+1)/t)
  no_five : ∀ q : ℕ, q.Prime → 5<q → M≠5*q
  next_prime : ∀ p r L : ℕ, p.Prime → Odd p → L.Coprime p → 0 < r → M=L*p^r →
    p^r+1 ∣ 3^(k+1)*L → (p^r+1 ∣ L ∨ 3^(k+1) ∣ p^r+1) →
    p^r*(p^r-1) ≤ 2*(3^(k+1)*L)
  dyad_middle : k=0 → ∀ p s : ℕ, p.Prime → p%4=3 → 3 ≤ s → M=p*2^(2*s) → 3*p ≤ 2^(2*s)+1
  dyad_seven : k=0 → ∀ p s : ℕ, p.Prime → M=p*2^s → p%8≠7
  third_term : ¬IsSquare M → ∃ i j, magClose (3*(3^k*M)) i j ∧
    (j ≤ 2*i → ∃ c, magThird (3*(3^k*M)) i j c)

lemma candidate_of_eq {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (he : a (3^k*M)=1) :
    Candidate k M := by
  have hM0 : 0 < M := by omega
  have hnp : ¬M.Prime := by
    intro hp
    exact prime_cofactor hp (fun h => h3 (by rw [h])) k he
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have pos {L d : ℕ} (hh : M=L*d) : 0 < L := by
    by_contra! h;rw [show L=0 by omega,zero_mul] at hh;omega
  have cop {L d : ℕ} (hh : M=L*d) : ¬3 ∣ L := fun hd => h3 (hh.symm ▸ dvd_mul_of_dvd_left hd d)
  refine ⟨hM,h3,?_,hnp,?_,?_,?_,?_,fun ho => odd_crossing hM ho h3 he,
    fun hd => rough_window hM h3 hd he,?_,proper_required h3 he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · by_contra! hu
    exact not_power_three hM h3 ((checked_prefix (by positivity) hu).mp he)
  · exact lt_of_not_ge fun h => high_cofactor_gap hM h3 h he
  · intro ho
    rcases lt_trichotomy (3^(k+1)) M with h|h|h
    · exact h
    · exact (h3 (h ▸ ht3)).elim
    · exact (high_odd hM h3 ho h he).elim
  · intro hd
    exact lt_of_not_ge fun h => (high_four hM0 h3 hd h).ne he
  · intro hd
    exact lt_of_not_ge fun h => (high_eight hM0 h3 hd h).ne he
  · by_contra! hn
    exact sparse hM h3 hn he
  · intro p q hp hq hpq hx
    have hp3 : p ≠ 3 := fun h => cop hx (by rw [h])
    have hq3 : q ≠ 3 := fun h => h3 (by rw [hx,h];exact dvd_mul_left _ _)
    rw [hx] at he
    have hk : 1 ≤ k := by
      by_contra! h
      rw [show k=0 by omega,pow_zero,one_mul] at he
      exact semiprime hp hq hp3 hq3 hpq he
    refine ⟨hk,?_,fun h => (semiprime_window hp hq h hpq he).2⟩
    intro h
    rw [h] at he
    have h5 : 5 ≤ q := by
      obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
      omega
    exact cofactor_twice_prime hq h5 k he
  · intro hk p r L hp hL hx
    rw [hk,pow_zero,one_mul,hx] at he
    by_cases h : p=3
    · cases r with
      | zero =>
        rw [pow_zero,mul_one] at hx
        apply hnp
        rcases hL with rfl|rfl|rfl <;> rw [hx] <;> decide
      | succ r =>
        apply h3
        rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    rcases hL with rfl|hL
    · exact twice_prime_power hp h r he
    · exact small_cofactor_power hp h hL r he
  · intro p L hp hx
    exact lt_of_not_ge fun h => large_prime_gap hp (pos hx) (by rwa [← hx]) h (by rwa [← hx])
  · intro p r L hp ho hc hr hx
    exact lucas_obstruction hp ho hc (pos hx) (by rwa [← hx]) hr (by rwa [← hx])
  · intro p s L hp hs hx
    exact le_of_not_gt fun h => odd_large_prime hp hs (pos hx) (cop hx) h (by rwa [← hx])
  · intro p s L hp hs hx hh
    exact deep_obstruction hp hs (pos hx) (cop hx) hh (by rwa [← hx])

  · intro p h i L hp hc hx
    exact boundary_obstruction hp hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro f g D l hf hg heq hd hp hd3 hl
    exact opposition h3 he hf hg heq hd hp hd3 hl
  · intro hk p L s hp hL hl ho hx
    have hc := cop hx
    rw [hk,pow_zero,one_mul,hx] at he
    refine ⟨Classical.byContradiction fun h => odd_factor_all hp hL ho hc hl (by omega : 0 < s) he,?_⟩
    rcases lt_trichotomy p (3*L) with h|h|h
    · exact (odd_factor_close hp hL ho hc hl h s he).elim
    · have := hp.eq_one_or_self_of_dvd L (by rw [h];exact dvd_mul_left _ _)
      omega
    exact h
  · have h2 : M ≠ 2 := by intro h;exact hnp (h.symm ▸ Nat.prime_two)
    exact any_dense (by omega) h3 he
  · exact fun ho => odd_nine hM ho h3 he
  · exact fun _ _ _ _ hm h => any_length_window hM h3 hm h he
  · exact fun _ _ _ _ _ hm ha hb h hn => odd_any_length hM h3 hm ha hb h hn he
  · rintro rfl p r hp rfl
    exact lt_of_not_ge fun h => prime_dyad hp h (by simpa using he)
  · intro p L r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ hr.ne') _
    exact factor_limits hp hp3 (cop hx) hr (by rwa [← hx])
  · rintro b D R x y rfl hxy hx hy hc
    exact le_of_not_gt fun hd => scale_criterion h3 hd hxy hx hy hc he
  · rintro p q t hp hq hp5 rfl ht hpt htq hl hu
    exact rel_middle hp hq hp5 ht hpt htq hl hu he
  · rintro q hq h5 rfl
    exact five_times_prime hq h5 k he
  · rintro p r L hp ho hc hr rfl
    exact sign_next_prime hp ho hc hr h3 he
  · rintro rfl p s hp hp4 hs rfl
    exact le_of_not_gt fun h => dy_middle_exclusion hp hp4 hs h h3 (by simpa using he)
  · rintro rfl p s hp rfl hp8
    exact dy_all_seven hp hp8 s (by simpa using he)
  · exact tri_needed hM h3 he
/-- The remaining nonvanishing problem on the reduced set of factors. -/
def Remaining : Prop :=
  ∀ k M : ℕ, Candidate k M →
    ∑ z ∈ M.divisorsAntidiagonal, G (3^(k+1)*z.2) z.1 ≠ 0

theorem reduced_iff :
    (∀ n : ℕ, 0 < n → (a n = 1 ↔ ∃ k : ℕ, n = 3 ^ k)) ↔ Remaining := by
  constructor
  · intro h k M hc
    have hp : 0 < M := lt_trans Nat.zero_lt_one hc.nontrivial
    rw [← residual hp hc.three_free]
    exact sub_ne_zero.mpr fun he => not_power_three hc.nontrivial hc.three_free
      ((h _ (by positivity)).mp he)
  · intro h n hn
    constructor
    · intro he
      obtain ⟨k,M,h3,hnM⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 3 (by decide)
      by_cases hM : M=1
      · exact ⟨k,by rw [hnM,hM,mul_one]⟩
      have hM0 : 0 < M := Nat.pos_of_ne_zero (fun hx => h3 (by rw [hx];simp))
      rw [hnM] at he
      have hc := candidate_of_eq (by omega : 1 < M) h3 he
      exact (h k M hc (by rw [← residual hM0 h3,he,sub_self])).elim
    · rintro ⟨k,rfl⟩
      exact power_three _

theorem outside_candidates {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M) (hc : ¬Candidate k M) :
    a (3^k*M)=1 ↔ ∃ j : ℕ, 3^k*M=3^j := by
  constructor
  · intro he
    by_cases h : M=1
    · exact ⟨k,by rw [h,mul_one]⟩
    exact (hc (candidate_of_eq (by omega) h3 he)).elim
  · rintro ⟨j,hj⟩
    rw [hj]
    exact power_three _
end A268298
