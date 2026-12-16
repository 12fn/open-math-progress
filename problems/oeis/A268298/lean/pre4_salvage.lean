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

lemma inner_even {p t : ℕ} (hp : p.Prime) (ht : 1 < t) (i : ℕ) :
    inner p (2*i) t 1 ≡ (p:ℤ)^(i+1)*t [ZMOD (p:ℤ)^(i+2)] := by
  have ht0 : 0 < t := by omega
  have hp0 := hp.pos
  induction i with
  | zero =>
    have h := (F_scale (x := t) (y := 1) hp (by decide : 0 < 1) (by decide)).sub
      (F_scale (x := 1) (y := t) hp (by decide : 0 < 1) ht0)
    have hh := hp.one_lt
    simpa [inner,G,B,D,hh.ne',show t*p ≠ 1 by nlinarith,Nat.choose_eq_zero_of_lt ht] using h
  | succ i ih =>
    rw [show 2*(i+1)=2*i+2 by omega]
    have h := inner_lift hp ht0 (by decide : 0 < 1) (2*i)
    refine (h.of_dvd (pow_dvd_pow _ (by omega : i+1+2 ≤ 2*i+3))).trans ?_
    have hh := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm _ (t:ℤ),← pow_succ] at hh
    exact hh

lemma inner_endpoint {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (he : a (3^k*p^(r+2)) = 1) :
    3^(k+1) < p^(r+2) ∧ inner p r (3^(k+1)) 1 = F (p^(r+2)) (3^(k+1)) := by
  let t := 3^(k+1)
  have ho : Odd (p^(r+2)) := (hp.odd_of_ne_two hp2).pow
  have ht : Odd t := (show Odd 3 by decide).pow
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have h3 : ¬ 3 ∣ p^(r+2) := fun hd => hp3
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have h1 := one_lt_pow₀ hp.one_lt (by omega : r+2 ≠ 0)
  have hlt : t < p^(r+2) := by
    rcases lt_trichotomy t (p^(r+2)) with h|h|h
    · exact h
    · exact (h3 (h ▸ ht3)).elim
    · exact (high_odd h1 h3 ho h he).elim
  have hu := inner_pure hp hp3 k r
  have ht0 : 2 < t := Nat.lt_of_lt_of_le (by decide : 2 < 3) (Nat.le_of_dvd ht.pos ht3)
  have hg : G t (p^(r+2)) = -F (p^(r+2)) t := by
    have hlt' : t < p^(r+2)-1 := by
      obtain ⟨x,hx⟩ := ht
      obtain ⟨y,hy⟩ := ho
      omega
    rw [G,B,if_neg h1.ne', if_neg (by omega : t ≠ 1),show F t (p^(r+2)) = 0 by
      simp [F,Nat.choose_eq_zero_of_lt hlt']]
    simp
  rw [he,sub_self,G_unit (by change 2 < t*p^(r+2);nlinarith),hg] at hu
  exact ⟨hlt,by dsimp [t] at hu; omega⟩

lemma even_digit {p t s : ℕ} (hp : p.Prime) (hs : 0 < s) (ht : 1 < t)
    (hlt : t < p^(2*s)) (hp' : ¬ p ∣ t)
    (h : F (p^(2*s)) t ≡ (p:ℤ)^s*t [ZMOD (p:ℤ)^(s+1)]) :
    ∃ b : ℕ, t = 1+p^s*b ∧ 0 < b ∧ b < p^s ∧ p ∣ b+1 := by
  have hp0 := hp.pos
  have hq : (p:ℤ)^s ≠ 0 := by positivity
  have h₀ := (h.of_dvd (pow_dvd_pow (p:ℤ) (by omega : s ≤ s+1))).dvd_iff.mpr (dvd_mul_right _ _)
  obtain ⟨u,hu⟩ := h₀
  rw [hu,pow_succ] at h
  have hut := Int.ModEq.mul_left_cancel' hq h
  have hpu : ¬ (p:ℤ) ∣ u := fun hd => hp' (by exact_mod_cast hut.dvd_iff.mp hd)
  let R := (-1 : ℤ)^(t-2) * ↑((p^(2*s)-1).choose (t-2))
  have hr : R ≡ 1 [ZMOD (p:ℤ)] := alt_choose hp
    (show p^(2*s) ∣ p^(2*s)-1+1 by rw [Nat.sub_add_cancel (by omega : 1 ≤ p^(2*s))]) (by omega)
  have hh : u*(↑(t-1) : ℤ) = (p:ℤ)^s*(-R) := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,← hu,F_mul (by omega) ht,Nat.cast_pow, two_mul, pow_add]
    dsimp [R]
    simp only [mul_neg,mul_assoc,two_mul]
  have hd : p^s ∣ t-1 := by
    have hd' := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hpu
      (show (p:ℤ)^s ∣ u*↑(t-1) by rw [hh];exact dvd_mul_right _ _)
    exact_mod_cast hd'
  obtain ⟨b,hb⟩ := hd
  have hb' : (b:ℤ)*u = -R := by
    rw [hb,Nat.cast_mul,Nat.cast_pow,mul_left_comm,mul_comm u _] at hh
    exact mul_left_cancel₀ hq hh
  have htu : (t:ℤ) ≡ 1 [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd,← dvd_neg, neg_sub, ← Nat.cast_one,← Nat.cast_sub (by omega : 1 ≤ t)]
    exact_mod_cast (show p ∣ t-1 by rw [hb];exact dvd_mul_of_dvd_left (dvd_pow_self _ hs.ne') _)
  have hc := ((hut.trans htu).mul_left (b:ℤ)).symm
  rw [mul_one,hb'] at hc
  have hd' := (hc.trans hr.neg).dvd
  have hd'' : p ∣ b+1 := by
    rw [← dvd_neg,neg_sub,sub_neg_eq_add] at hd'
    exact_mod_cast hd'
  rw [two_mul,pow_add] at hlt
  refine ⟨b,by omega,?_,?_,hd''⟩
  · by_contra! hz
    simp [show b=0 by omega] at hb
    omega
  · exact (Nat.mul_lt_mul_left (by positivity : 0 < p^s)).mp (by omega)

theorem pure_even_obstruction {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 0 < s) (he : a (3^k*p^(2*s)) = 1) :
    ∃ b : ℕ, 3^(k+1) = 1+p^s*b ∧ 0 < b ∧ b < p^s ∧ p ∣ b+1 := by
  have ht : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (by omega)
  have hpt : ¬ p ∣ 3^(k+1) := fun hd => hp3
    ((Nat.prime_three.eq_one_or_self_of_dvd p (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [show 2*(i+1)=2*i+2 by omega] at he
  have hh := inner_endpoint hp hp3 hp2 he
  have hu := inner_even hp ht i
  rw [hh.2] at hu
  apply even_digit hp hs ht _ hpt
  · rw [show 2*(i+1)=2*i+2 by omega];exact hu
  · rw [show 2*(i+1)=2*i+2 by omega];exact hh.1

theorem cofactor_prime_square {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^2) ≠ 1 := by
  by_cases hp2 : p = 2
  · subst p; exact cofactor_power_two k 1
  have hp5 : 5 ≤ p := by
    have ho := hp.odd_of_ne_two hp2
    obtain ⟨x,hx⟩ := ho
    have := hp.two_le
    omega
  intro he
  obtain ⟨b,hb,hb0,hbp,hd⟩ := pure_even_obstruction hp hp3 hp2 (by decide : 0 < 1) he
  rw [pow_one] at hb hbp
  have hb1 : b+1 = p := by have := Nat.le_of_dvd (by omega : 0 < b+1) hd;omega
  have hx : p^2+1 = 3^(k+1)+p := by nlinarith
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at hb
    have := Nat.le_mul_of_pos_right p hb0;omega
  have h9 : 9 ∣ 3^(k+1) := pow_dvd_pow 3 (by omega : 2 ≤ k+1)
  have hh : (p%9)^2 % 9 + 1 ≡ p [MOD 9] := by
    rw [Nat.ModEq,Nat.add_mod _ 1,Nat.mod_mod,Nat.pow_mod (p%9),Nat.mod_mod,← Nat.pow_mod,
      ← Nat.add_mod,hx,Nat.add_mod,Nat.mod_eq_zero_of_dvd h9,zero_add,Nat.mod_mod]
  have ht : ¬ ∃ i : Fin 9, (i.val)^2 % 9 + 1 ≡ i.val [MOD 9] := by decide
  exact ht ⟨⟨p%9,Nat.mod_lt _ (by decide)⟩,hh.trans (Nat.mod_modEq _ _).symm⟩

lemma odd_prime_split {p s x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 1 < x) (h : p^s ∣ x^2-1) : p^s ≤ x+1 := by
  have he : x^2-1 = (x-1)*(x+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,← sq];omega
  rw [he] at h
  by_cases h1 : p ∣ x-1
  · have h2 : ¬ p ∣ x+1 := by
      intro hh
      have hd := Nat.dvd_sub hh h1
      rw [show x+1-(x-1)=2 by omega] at hd
      exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
    exact (Nat.le_of_dvd (by omega : 0 < x-1)
      (hp.prime.pow_dvd_of_dvd_mul_right s h2 h)).trans (by omega)
  · exact Nat.le_of_dvd (by omega : 0 < x+1) (hp.prime.pow_dvd_of_dvd_mul_left s h1 h)

theorem square_three_power {k s p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 0 < s) (hk : Even (k+1)) : a (3^k*p^(2*s)) ≠ 1 := by
  by_cases hp2 : p = 2
  · subst p; rw [show 2*s=2*s-1+1 by omega];exact cofactor_power_two k _
  intro he
  obtain ⟨b,hb,hb0,hbp,_⟩ := pure_even_obstruction hp hp3 hp2 hs he
  obtain ⟨i,hi⟩ := hk
  rw [hi,← two_mul,mul_comm 2 i,pow_mul] at hb
  have hx : 1 < 3^i := one_lt_pow₀ (by decide) (by omega)
  have hh := odd_prime_split (s := s) hp hp2 hx (by rw [hb, Nat.add_sub_cancel_left];exact dvd_mul_right _ _)
  have hq : 1 < p^s := one_lt_pow₀ hp.one_lt hs.ne'
  have hl : 3^i < p^s := by nlinarith [Nat.mul_le_mul_left (p^s) (by omega : b+1 ≤ p^s)]
  obtain ⟨v,hv⟩ := (hp.odd_of_ne_two hp2).pow (n := s)
  obtain ⟨w,hw⟩ := (show Odd 3 by decide).pow (n := i)
  omega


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

theorem high_cofactor {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (h : 9*M ≤ 3^(k+1)) :
    a (3^k*M) ≠ 1 := by
  apply sparse hM h3
  intro f g he hf
  have hg : 0 < g := by nlinarith
  have hi : min (3^(k+1)*g) f ≤ M := (min_le_right _ _).trans (he ▸ Nat.le_mul_of_pos_right _ hg)
  nlinarith [Nat.pow_le_pow_left hi 2,Nat.mul_le_mul_right M h]

theorem large_prime {k L p : ℕ} (hp : p.Prime) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (h : 9*(3^(k+1)*L) ≤ p) : a (3^k*(L*p)) ≠ 1 := by
  have hp0 := hp.one_lt
  apply sparse (by nlinarith) h3
  intro f g he hf
  have hg : 0 < g := by nlinarith
  have ht : 0 < 3^(k+1) := by positivity
  have hi : min (3^(k+1)*g) f ≤ 3^(k+1)*L := by
    rcases hp.dvd_or_dvd (he.symm ▸ dvd_mul_left p L : p ∣ f*g) with hd|hd
    · have hh := Nat.le_of_dvd (by omega : 0 < f) hd
      apply (min_le_left _ _).trans
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left_iff hp.pos).mp (by nlinarith))
    · have hh := Nat.le_of_dvd hg hd
      exact (min_le_right _ _).trans (le_trans
        ((Nat.mul_le_mul_left_iff hp.pos).mp (by nlinarith : p*f ≤ p*L))
        (Nat.le_mul_of_pos_left _ ht))
  nlinarith [Nat.pow_le_pow_left hi 2,Nat.mul_le_mul_right (3^(k+1)*L) h]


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

lemma middle_odd {x y : ℕ} (hx : 3 ≤ x) (ho : Odd x) (ho' : Odd y)
    (hy : x < y) (hu : y < 2*x) :
    G (2*x) y + G x (2*y) < 0 := by
  have hh : (2*x).choose (y-1) + 1 < (2*y).choose (x-1) := by
    by_cases h : 5 ≤ x
    · have hb := middle_gap h hy (by omega)
      unfold U at hb
      nlinarith
    have he : x=3 := by obtain ⟨v,hv⟩ := ho;omega
    have hf : y=5 := by obtain ⟨v,hv⟩ := ho';omega
    rw [he,hf];decide
  have hg : F y (2*x) ≥ -1 := by
    rw [F_two y (by omega)]
    rcases lt_or_eq_of_le (by omega : y ≤ 2*x-1) with hz|hz
    · simp [Nat.choose_eq_zero_of_lt hz]
    · simp [hz]
  rw [G,G,B,B,F_odd _ ho',F_odd _ ho,F_two x (by omega),
    if_neg (by omega : 2*x ≠ 1),if_neg (by omega : 2*y ≠ 1),
    if_neg (by omega : x ≠ 1),if_neg (by omega : y ≠ 1)]
  omega

theorem twice_middle {k L : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2)
    (h : 3^(k+1) < L) (h' : L < 2*3^(k+1)) : a (3^k*(L*2)) < 1 := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  apply even_reduce (r := 0) ho h3
  intro f g he hf hg
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,pow_zero,
    pow_one,mul_one,mul_comm f 2,mul_comm (3^(k+1)*g) 2]
  by_cases h1 : g = 1
  · rw [h1,mul_one] at he
    rw [he,h1,mul_one]
    exact middle_odd ht ((show Odd 3 by decide).pow) ho h h'
  have hg0 := hg.pos
  have hn : g ≠ 3 := by
    intro hq
    apply h3
    rw [← he,hq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hg5 : 5 ≤ g := by obtain ⟨v,hv⟩ := hg;omega
  apply even_start hf
  nlinarith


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

def avoids (p b y : ℕ) : Prop := y = 1 ∨ (¬p^b ∣ y-1) ∧ ¬p^b ∣ y+1

lemma avoid_end {p x y b m : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ x)
    (hx : 2 < x) (hy : 0 < y) (h : avoids p b y) :
    G x y ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
  rcases h with rfl|⟨h1,h2⟩
  · rw [G_unit hx]
  have hy' : 1 < y := by
    by_contra! ht
    exact h1 (by rw [show y=1 by omega];simp)
  rw [G,B,if_neg hy'.ne',if_neg (by omega : x ≠ 1),sub_zero,add_zero,Int.modEq_zero_iff_dvd]
  exact dvd_sub (choose_front hp hd (by omega) hy' h1) (choose_back hp hd (by omega) h2)

lemma boundary_vanish {p t L b m r : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hr : b+m ≤ r) (hp' : 2 < p^r)
    (ha : ∀ f ∈ L.divisors, avoids p b f ∧ avoids p b (t*f)) :
    boundary p r t L ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
  rw [boundary,Int.modEq_zero_iff_dvd]
  apply dvd_sum
  intro z hz
  have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
  have hg := Nat.snd_mem_divisors_of_mem_antidiagonal hz
  have hf0 := Nat.pos_of_mem_divisors hf
  have hu0 := Nat.mul_pos ht (Nat.pos_of_mem_divisors hg)
  have aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : avoids p b y) :
      (p:ℤ)^(m+1) ∣ G (x*p^r) y :=
    Int.modEq_zero_iff_dvd.mp (avoid_end hp (dvd_mul_of_dvd_right (pow_dvd_pow p hr) _)
      (hp'.trans_le (Nat.le_mul_of_pos_left (p^r) hx)) hy h)
  exact dvd_sub (aux hu0 hf0 (ha _ hf).1) (aux hf0 hu0 (ha _ hg).2)

lemma interior_zero {p t : ℕ} (hp : p.Prime) (ht : 0 < t) (L : ℕ) :
    interior p 0 t L ≡ (p:ℤ)*central t L [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.one_lt
  rw [interior,central,mul_sum]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have h0 := Nat.mul_pos ht hg
  have hh := (F_scale (x := t*z.2) hp (by decide : 0 < 1) hf).sub
    (F_scale (x := z.1) hp (by decide : 0 < 1) h0)
  simpa [inner,G,B,hp.ne_one,mul_sub] using hh

lemma interior_even {p t s : ℕ} (hp : p.Prime) (ht : 0 < t) (L : ℕ) (hs : 0 < s) :
    interior p (2*s-2) t L ≡ (p:ℤ)^s*central t L [ZMOD (p:ℤ)^(s+1)] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hh := interior_iter hp ht L 0 i
  rw [zero_add,zero_add,show 2+i=i+1+1 by omega] at hh
  rw [show 2*(i+1)-2=2*i by omega]
  apply hh.trans
  have h := (interior_zero hp ht L).mul_left' (c := (p:ℤ)^i)
  rw [← pow_add,← mul_assoc,← pow_succ] at h
  exact h

theorem even_general {p k L s : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(2*s)) (hs : 0 < s)
    (ha : ∀ f ∈ L.divisors, avoids p s f ∧ avoids p s (3^(k+1)*f))
    (he : a (3^k*(L*p^(2*s))) = 1) :
    (p:ℤ) ∣ central (3^(k+1)) L := by
  have hp2 : 2 < p^(2*s) := by
    have hh : 2^2 ≤ p^(2*s) := by have := hp.two_le;gcongr <;> omega
    omega
  have hh := (interior_even hp (by positivity : 0 < 3^(k+1)) L hs).add
    (boundary_vanish hp (by positivity) (by omega : s+s ≤ 2*s) hp2 ha)
  have hr : 2*s-2+2 = 2*s := by omega
  have h0 := split_boundary (k := k) hp hc hL (2*s-2) (by rwa [hr])
  rw [hr,he,sub_self] at h0
  rw [← h0, add_zero] at hh
  have hd := Int.modEq_zero_iff_dvd.mp hh.symm
  have hp0 := hp.pos
  rw [pow_succ, mul_dvd_mul_iff_left (by positivity : (p:ℤ)^s ≠ 0)] at hd
  exact hd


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


lemma avoid_product {q u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hd : q ∣ u*v+1) (h : u*v+1 < q^2) : ¬ q ∣ v-1 := by
  intro hv'
  have hu' : q ∣ u+1 := by
    have hh := Nat.dvd_sub hd (dvd_mul_of_dvd_left hv' u)
    rw [Nat.sub_mul,one_mul,mul_comm v u,show u*v+1-(u*v-u)=u+1 by
      have := Nat.le_mul_of_pos_right u (by omega : 0 < v)
      omega] at hh
    exact hh
  have h1 := Nat.le_of_dvd (by omega : 0 < u+1) hu'
  have h2 := Nat.le_of_dvd (by omega : 0 < v-1) hv'
  nlinarith [Nat.mul_le_mul_right u (by omega : q+1 ≤ v),Nat.mul_le_mul_right (q+1) h1]

lemma avoid_product' {q u v : ℕ} (hu : 1 < u) (hv : 1 < v)
    (hd : q ∣ u*v+1) (h : u*v+1 < q^2) : ¬ q ∣ v+1 := by
  intro hv'
  have hu' : q ∣ u-1 := by
    have hh := Nat.dvd_sub (dvd_mul_of_dvd_left hv' u) hd
    rw [add_mul,one_mul,mul_comm v u,show u*v+u-(u*v+1)=u-1 by omega] at hh
    exact hh
  exact avoid_product hv hu (by rwa [mul_comm]) (by rwa [mul_comm v u]) hu'

lemma reduced_unit {q u : ℕ} (hq : 2 < q) : reducedG q u 1 = 0 := by
  simp [reducedG,F,Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq]

lemma isolatedG {q u v : ℕ} (hq : 2 < q) (hu : 0 < u) (hv : 0 < v)
    (hd : q ∣ u*v+1) (h : u*v+1 < q^2) :
    reducedG q u v = if u=1 then -1 else 0 := by
  by_cases hu' : u=1
  · subst u
    rw [one_mul] at hd
    have h1 := Nat.le_of_dvd (by omega : 0 < v+1) hd
    have h2 : ¬q ∣ v-1 := by
      intro he
      have hh := Nat.dvd_sub hd he
      rw [show v+1-(v-1)=2 by omega] at hh
      exact Nat.not_dvd_of_pos_of_lt (by decide) hq hh
    simp [reducedG,h2,hd,show v ≠ 1 by omega,F]
  rw [if_neg hu']
  by_cases hv' : v=1
  · subst v;exact reduced_unit hq
  have h1 := avoid_product (by omega : 1 < u) (by omega : 1 < v) hd h
  have h2 := avoid_product' (by omega : 1 < u) (by omega : 1 < v) hd h
  simp [reducedG,h1,h2,hv']

theorem isolated_three {k M : ℕ} (hM : 0 < M) (h3 : ¬3 ∣ M)
    (hd : 3^(k+1) ∣ M+1) (h : M+1 < (3^(k+1))^2) :
    a (3^k*M) ≡ 0 [ZMOD 3] := by
  let t := 3^(k+1)
  have hq : 2 < t := by unfold t;rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hh : a (3^k*M)-1 ≡
      ∑ z ∈ M.divisorsAntidiagonal, (if z.2=1 then (-1:ℤ) else 0) [ZMOD 3] := by
    rw [residual hM h3]
    apply Int.ModEq.sum
    intro z hz
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have he : z.2*z.1 = M := (mul_comm _ _).trans (Nat.mem_divisorsAntidiagonal.mp hz).1
    rw [mul_comm (3^(k+1)),← isolatedG hq hg hf (by rwa [he]) (by rwa [he])]
    exact G_lucas Nat.prime_three (by decide) hg hf (by omega)
  rw [Nat.sum_divisorsAntidiagonal' (fun _ g => if g=1 then (-1:ℤ) else 0),
    sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hM.ne'⟩)] at hh
  simpa using hh.add_right 1

lemma reduced_single {q t L : ℕ} (hq : 2 < q) (ht : 1 < t) (hL : 0 < L)
    (hd : q ∣ t*L+1) (h : t*L+1 < q^2) : reduced q t L = 1 := by
  have he : reduced q t L =
      ∑ z ∈ L.divisorsAntidiagonal, (if z.1=1 then (1:ℤ) else 0) := by
    rw [reduced]
    refine sum_congr rfl fun z hz => ?_
    have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have hu : 1 < t*z.2 := by nlinarith
    have h1 : t*z.2*z.1 = t*L := by rw [← (Nat.mem_divisorsAntidiagonal.mp hz).1];ring
    have h2 : z.1*(t*z.2) = t*L := by rw [mul_comm];exact h1
    rw [isolatedG hq (by omega : 0 < t*z.2) hf (by rwa [h1]) (by rwa [h1]),
      isolatedG hq hf (by omega : 0 < t*z.2) (by rwa [h2]) (by rwa [h2]),
      if_neg hu.ne']
    split <;> simp
  rw [he,Nat.sum_divisorsAntidiagonal (fun f _ => if f=1 then (1:ℤ) else 0),
    sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hL.ne'⟩)]

theorem isolated_prime {p r k L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^r) (hr : 0 < r)
    (hd : p^r ∣ 3^(k+1)*L+1) (h : 3^(k+1)*L+1 < (p^r)^2) :
    a (3^k*(L*p^r)) ≡ 2 [ZMOD (p:ℤ)] := by
  have hh := reduced_congruence (k := k) hp (hp.odd_of_ne_two hp2) hc hL h3 hr
  have hq : 2 < p^r := by
    have h' : p ≤ p^r := Nat.le_of_dvd (pow_pos hp.pos _) (dvd_pow_self _ hr.ne')
    have := hp.two_le
    omega
  rw [reduced_single hq (one_lt_pow₀ (by decide : 1 < 3) (by omega)) hL hd h] at hh
  simpa using hh.add_right 1


lemma D_choose_p {p t : ℕ} (hp : p.Prime) (ho : Odd p) :
    D t p ≡ (p:ℤ)*↑(t/p) [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n := t) (k := p) (p := p)
  rw [Nat.mod_self,Nat.div_self hp.pos,Nat.choose_zero_right,Nat.choose_one_right] at hh
  have hv : Even (p-1) := by obtain ⟨v,hv⟩ := ho;exact ⟨v,by omega⟩
  rw [D,hv.neg_one_pow,one_mul,sq]
  simpa using hh.mul_left' (c := (p:ℤ))

lemma inner_three {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t) :
    inner p 1 t 1 ≡ (p:ℤ)^2*((t:ℤ)+↑(t/p)) [ZMOD (p:ℤ)^3] := by
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have ht0 : 0 < t := by omega
  have h1 : p+1 < t*p^2 := by nlinarith [Nat.le_mul_of_pos_left (p^2) ht0]
  have h2 : p^2+1 < t*p := by nlinarith
  have h3 := F_first (d := t*p^2) (b := 2) hp (dvd_mul_left _ _) (by positivity) hp1
    (dvd_refl _) (by nlinarith)
  have h4 := F_D_mod (x := t*p) (y := p^2) (a := 1) (b := 2) hp (by decide) (by decide)
    (by simp) (dvd_refl _) (by positivity) (by positivity)
  have h5 := D_twodigit hp ho hp0 t 1
  rw [pow_one,pow_one,← sq] at h5
  have h6 := (D_choose_p (t := t) hp ho).mul_left' (c := (p:ℤ))
  rw [← pow_succ'] at h6
  have hh := h3.add ((h4.trans h5).trans h6)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    pow_one,one_mul, G_F hp1 h1,G_F (by nlinarith : 1 < p^2) h2]
  convert! hh using 1
  push_cast
  ring

lemma inner_odd_digit {p t s : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p < t) (hs : 0 < s) :
    inner p (2*s-1) t 1 ≡ (p:ℤ)^(s+1)*((t:ℤ)+↑(t/p)) [ZMOD (p:ℤ)^(s+2)] := by
  induction s, hs using Nat.le_induction with
  | base => exact inner_three hp ho ht
  | succ s hs ih =>
    rw [show 2*(s+1)-1=2*s-1+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-1)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+2 ≤ 2*s-1+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^(s+1)),← pow_succ] at h
    exact h

lemma endpoint_digits {p t s b c : ℕ} (hp : p.Prime) (ht : 1 < t)
    (hlt : t < p^(b+s))
    (h : F (p^(b+s)) t ≡ (p:ℤ)^b*c [ZMOD (p:ℤ)^(b+1)]) :
    (p ∣ c ∧ ¬p^s ∣ t-1) ∨ (∃ v : ℕ, t-1=p^s*v ∧ p ∣ v*c+1) := by
  have hp0 := hp.pos
  have hq : (p:ℤ)^b ≠ 0 := by positivity
  obtain ⟨u,hu⟩ := (h.of_dvd (pow_dvd_pow (p:ℤ) (by omega : b ≤ b+1))).dvd_iff.mpr
    (dvd_mul_right _ _)
  rw [hu,pow_succ] at h
  have hut := Int.ModEq.mul_left_cancel' hq h
  let R := (-1 : ℤ)^(t-2) * ↑((p^(b+s)-1).choose (t-2))
  have hr : R ≡ 1 [ZMOD (p:ℤ)] := alt_choose hp
    (show p^(b+s) ∣ p^(b+s)-1+1 by rw [Nat.sub_add_cancel (by omega : 1 ≤ p^(b+s))]) (by omega)
  have hh : u*(↑(t-1) : ℤ) = (p:ℤ)^s*(-R) := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,← hu,F_mul (by omega) ht,Nat.cast_pow,pow_add (p:ℤ)]
    simp only [R,mul_neg,mul_assoc]
  by_cases hd : p^s ∣ t-1
  · right
    obtain ⟨v,hv⟩ := hd
    have hv' : (v:ℤ)*u = -R := by
      rw [hv,Nat.cast_mul,Nat.cast_pow,mul_left_comm,mul_comm u _] at hh
      exact mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0) hh
    have hc := (hut.mul_left (v:ℤ)).symm
    rw [hv'] at hc
    have hd' := (hc.trans hr.neg).dvd
    rw [← dvd_neg,neg_sub,sub_neg_eq_add] at hd'
    exact ⟨v,hv,by exact_mod_cast hd'⟩
  left
  refine ⟨?_,hd⟩
  by_contra hn
  have hpu : ¬ (p:ℤ) ∣ u := fun hd => hn (by exact_mod_cast hut.dvd_iff.mp hd)
  have hd' := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hpu
    (show (p:ℤ)^s ∣ u*↑(t-1) by rw [hh];exact dvd_mul_right _ _)
  exact hd (by exact_mod_cast hd')

theorem pure_odd_obstruction {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 0 < s) (he : a (3^k*p^(2*s+1)) = 1) :
    let t := 3^(k+1)
    p < t ∧ ((p ∣ t + t/p ∧ ¬p^s ∣ t-1) ∨ (∃ v : ℕ, t-1=p^s*v ∧ p ∣ v*(t+t/p)+1)) := by
  let t := 3^(k+1)
  have ht : 1 < t := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have hpt : p < t := by
    have ht' : t ≠ p := fun hh => hp3
      ((hp.eq_one_or_self_of_dvd 3 (hh ▸ dvd_pow_self 3 (by omega : k+1 ≠ 0))).resolve_left (by decide)).symm
    rcases lt_or_gt_of_ne ht' with h|h
    · have hh := odd_large_prime (L := 1) (k := k) hp hs (by decide) (by decide) (by simpa using h)
      exact (hh (by simpa using he)).elim
    · exact h
  refine ⟨hpt,?_⟩
  have h1 : 2*s-1+2 = 2*s+1 := by omega
  have hh := inner_endpoint (r := 2*s-1) (k := k) hp hp3 hp2 (by rwa [h1])
  have hi := inner_odd_digit hp (hp.odd_of_ne_two hp2) hpt hs
  rw [hh.2,h1] at hi
  apply endpoint_digits (b := s+1) hp ht
  · rw [h1] at hh;rw [show s+1+s=2*s+1 by omega];exact hh.1
  · rw [show s+1+s=2*s+1 by omega,Nat.cast_add];exact hi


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

lemma wide_abs {D l x y : ℕ} (hd : 128 ≤ D) (hl : 3*D ≤ 2*l) (hp : x*y = D*l)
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

lemma wide_sum {α : Type*} [DecidableEq α] {D l : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {j : α} (hj : j ∈ S) (hj' : z j = D)
    (hd : 128 ≤ D) (hl : 3*D ≤ 2*l)
    (hu : 2*l ≤ 5*D) (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hsmall : ∀ i ∈ S, z i = D ∨ z i ≤ ((D+7)/8))
    (hmag : ∀ i ∈ S, |w i| = (mag (D*l) (z i) : ℤ)) :
    ∑ i ∈ S, w i ≠ 0 := by
  have hs : (S.erase j).image z ⊆ Ico 1 (((D+7)/8)+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',Nat.lt_succ_of_le ((hsmall i hi').resolve_left
      (fun he => hne' (hinj hi' hj (he.trans hj'.symm))))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag (D*l)) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _)),sum_Ico_succ_top (by omega : 1 ≤ ((D+7)/8))] at h1
  have hd' : 9*(((D+7)/8))^2 ≤ D*l := by
    nlinarith [Nat.mul_le_mul (by omega : 3*((D+7)/8) ≤ D) (by omega : 3*((D+7)/8) ≤ l)]
  have h2 := mag_total (by omega : 0 < ((D+7)/8)) hd'
  have h3 := eight_final hd hl hu rfl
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

theorem wide_gap {k M D l a₀ b₀ : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hd : 128 ≤ D) (hP : 3^(k+1)*M = D*l) (hgap : 3*D ≤ 2*l) (hu : 2*l ≤ 5*D)
    (ha : 1 < a₀) (hab : a₀*b₀=M) (htop : min (3^(k+1)*b₀) a₀ = D)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      min (3^(k+1)*g) f = D ∨ min (3^(k+1)*g) f ≤ ((D+7)/8)) :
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
  have hl (z : ℕ × ℕ) (hz : z ∈ S) : min (t*z.2) z.1 = D ∨ min (t*z.2) z.1 ≤ ((D+7)/8) := by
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
    have hub := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hub
  rw [he,← sum_erase_add _ _ h1, h2] at hh
  apply wide_sum S (fun z => min (t*z.2) z.1) (fun z => B (t*z.2) z.1)
    hj htop hd hgap hu ((min_inj (by omega) ht3 h3).mono (erase_subset _ _))
    (fun z hz => lt_min (hpos hz).1 (hpos hz).2) hl
  · intro z hz
    have hp : t*z.2*z.1 = D*l := by
      rw [← hP,← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];dsimp [t];ring
    rcases hl z hz with hh|hh
    · rw [hh];exact wide_abs hd hgap hp hh
    apply abs_B_min (hpos hz).1 (hpos hz).2 hp.symm
    nlinarith [Nat.mul_le_mul (by omega : 3*min (t*z.2) z.1 ≤ D) (by omega : 3*min (t*z.2) z.1 ≤ l)]
  · exact add_right_cancel (hh.symm.trans (zero_add _).symm)


theorem prime_wide {p k s : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (hs : 0 < s)
    (hl : 3*p ≤ 2*3^(k+1)) (hu : 3^(k+1) ≤ 2*p) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  let t := 3^(k+1)
  change t ≤ 2*p at hu
  change 3*p ≤ 2*t at hl
  have hp0 := hp.pos
  have hM := one_lt_pow₀ hp.one_lt (by omega : 2*s+1 ≠ 0)
  have h3 : ¬ 3 ∣ p^(2*s+1) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hd : 128 ≤ p^(s+1) := by
    have : 17^2 ≤ p^(s+1) := by gcongr;omega
    omega
  have he : p^(s+1)*p^s = p^(2*s+1) := by rw [← pow_add,show s+1+s=2*s+1 by omega]
  have hh := Nat.mul_le_mul_right (p^s) hl
  have hh' := Nat.mul_le_mul_right (p^s) hu
  have hD : p^(s+1) = p*p^s := pow_succ' _ _
  apply wide_gap hM h3 hd (l := t*p^s)
    (by change t*_=_;rw [← he];ring) (by nlinarith) (by nlinarith)
    (by omega : 1 < p^(s+1)) he (min_eq_right (by change p^(s+1) ≤ t*p^s;nlinarith))
  intro f g hfg hf
  obtain ⟨j,hj,hjf⟩ := (Nat.dvd_prime_pow hp).mp (show f ∣ p^(2*s+1) from ⟨g,hfg.symm⟩)
  subst f
  have hg : g=p^(2*s+1-j) := by
    apply Nat.mul_left_cancel (by positivity : 0 < p^j)
    rw [hfg,← pow_add,Nat.add_sub_of_le hj]
  change min (t*g) (p^j) = _ ∨ min (t*g) (p^j) ≤ _
  rcases lt_trichotomy j (s+1) with h|h|h
  · right
    apply (min_le_right _ _).trans
    have h1 := Nat.pow_le_pow_right hp0 (by omega : j ≤ s)
    have h2 := Nat.mul_le_mul_right (p^s) hp17
    omega
  · left
    rw [hg,h,show 2*s+1-(s+1)=s by omega]
    exact min_eq_right (by nlinarith)
  · right
    apply (min_le_left _ _).trans
    have h1 : p*g ≤ p^s := by
      rw [hg,← pow_succ']
      exact Nat.pow_le_pow_right hp0 (by omega)
    have h2 := Nat.mul_le_mul_right g hu
    have h3 := Nat.mul_le_mul_right (p^s) hp17
    rw [mul_assoc] at h2
    omega


def shortC (n k : ℕ) := if n<k then 0 else fastC n k

lemma choose_short (n k : ℕ) : n.choose k = shortC n k := by
  rw [shortC]
  split
  · exact Nat.choose_eq_zero_of_lt (by assumption)
  · exact Nat.choose_eq_descFactorial_div_factorial _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma five_nine_seed : ¬ (5:ℤ)^9 ∣ inner 5 7 9 1 := by
  simp only [inner, sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma five_nine_low : inner 5 1 9 1 ≠ F (5^3) 9 ∧ inner 5 3 9 1 ≠ F (5^5) 9 ∧
    inner 5 5 9 1 ≠ F (5^7) 9 := by
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

theorem five_nine {s : ℕ} (hs : 0 < s) : a (3^1*5^(2*s+1)) ≠ 1 := by
  intro he
  have hp : Nat.Prime 5 := by decide
  rw [show 2*s+1=2*s-1+2 by omega] at he
  have hh := (inner_endpoint hp (by decide) (by decide) he).2
  by_cases h : s < 4
  · interval_cases s
    · exact five_nine_low.1 hh
    · exact five_nine_low.2.1 hh
    · exact five_nine_low.2.2 hh
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [show 2*s-1=7+2*i by omega] at hh
  apply inner_persist hp (by decide : 0 < 9) (by decide : 0 < 1) (by decide) five_nine_seed i
  change inner 5 (7+2*i) 9 1 = F (5^(7+2*i+2)) 9 at hh
  rw [hh]
  exact (pow_dvd_pow _ (by omega : 9+i ≤ 7+2*i+2)).trans
    (Int.modEq_zero_iff_dvd.mp (F_mod hp (dvd_refl (5^(7+2*i+2))) (by positivity)
      (by decide : 1 < 9) (by decide)))


lemma strip_first {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : p < 3^(k+1)) (hh : 3^(k+1) < 4*p)
    (hd : p ∣ 3^(k+1)+3^(k+1)/p) : 3^(k+1)=2*p-1 := by
  let t := 3^(k+1)
  let j := t/p
  change p < t at ht
  change t < 4*p at hh
  change p ∣ t+j at hd
  have h3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hj : j < 4 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hh
  have hj0 : 0 < j := Nat.div_pos ht.le hp.pos
  have hlow : j*p ≤ t := Nat.div_mul_le_self t p
  have hup : t < (j+1)*p := by rw [mul_comm];exact Nat.lt_mul_div_succ t hp.pos
  have hd' : p ∣ t+j-j*p := Nat.dvd_sub hd (dvd_mul_left p j)
  have h1 := Nat.le_of_dvd (by omega : 0 < t+j-j*p) hd'
  have he : t+j=(j+1)*p := by
    rw [add_mul,one_mul] at hup ⊢
    by_contra h
    have hd'' := Nat.dvd_sub hd' (dvd_refl p)
    have h2 := Nat.le_of_dvd (by omega : 0 < t+j-j*p-p) hd''
    omega
  have hn : ¬3 ∣ p := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)).symm
  change t=2*p-1
  interval_cases j <;> norm_num at he <;> omega

lemma strip_second {p k s v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 0 < s)
    (ht : p < 3^(k+1)) (hh : 3^(k+1) < 4*p)
    (he : 3^(k+1)-1=p^s*v) (hd : p ∣ v*(3^(k+1)+3^(k+1)/p)+1) : False := by
  let t := 3^(k+1)
  change p < t at ht
  change t < 4*p at hh
  change t-1=p^s*v at he
  change p ∣ v*(t+t/p)+1 at hd
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at he;omega)
  have hs1 : s=1 := by
    by_contra h
    have h1 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ s)
    have h2 := Nat.le_mul_of_pos_right (p^s) hv
    have h3 : p^2 < 4*p := by omega
    nlinarith
  rw [hs1,pow_one] at he
  have hv4 : v < 4 := (Nat.mul_lt_mul_left hp.pos).mp (by omega)
  have hv2 : v = 2 := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ : Odd t := (show Odd 3 by decide).pow
    interval_cases v <;> omega
  rw [hv2] at he hd
  have hj : t/p=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hj,show 2*(t+2)+1 = 4*p+7 by omega] at hd
  have hp7 := (Nat.dvd_add_right (dvd_mul_left p 4)).mp hd
  have h7 := ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hp7).resolve_left hp.ne_one
  have ht15 : t=15 := by omega
  by_cases hk : k=0
  · simp [t,hk] at ht15
  have h9 : 9 ∣ t := pow_dvd_pow 3 (by omega : 2 ≤ k+1)
  omega

lemma pure_odd_strip {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hs : 0 < s) (hh : 3^(k+1) < 4*p) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  intro he
  obtain ⟨ht,hd⟩ := pure_odd_obstruction hp (by omega) (by omega) hs he
  rcases hd with ⟨hd,_⟩|⟨v,hv,hv'⟩
  · have h := strip_first hp hp5 ht hh hd
    by_cases hp17 : 17 ≤ p
    · exact prime_wide hp hp17 hs (by omega) (by omega) he
    have hk : k < 3 := by
      by_contra! h3
      have hh : 3^4 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hp' : ¬p=14 := fun h' => (by decide : ¬Nat.Prime 14) (h' ▸ hp)
    interval_cases k <;> norm_num at h
    · omega
    · have h5 : p=5 := by omega
      subst p
      exact five_nine hs he
    · omega
  · exact strip_second hp hp5 hs ht hh hv hv'

theorem prime_power_strip {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : 0 < r) (hh : 3^(k+1) < 4*p) :
    a (3^k*p^r) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p;rw [← Nat.sub_add_cancel hr];exact cofactor_power_two k (r-1)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨x,hx⟩ := hp.odd_of_ne_two hp2
    omega
  rcases Nat.even_or_odd r with ⟨s,hs⟩ | ⟨s,hs⟩
  · rw [hs,← two_mul]
    by_cases h1 : s=1
    · subst s;exact cofactor_prime_square hp hp3 k
    have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ s)
    exact even_pure hp hp3 (by omega) (by nlinarith)
  · by_cases h1 : s=0
    · rw [hs,h1];simpa using prime_cofactor hp hp3 k
    rw [hs]
    exact pure_odd_strip hp hp5 (by omega) hh

theorem three_prime_power {p r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hr : 0 < r) : a (3*p^r) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p
    rw [← Nat.sub_add_cancel hr]
    simpa using cofactor_power_two 1 (r-1)
  have := hp.two_le
  simpa using prime_power_strip (k := 1) hp hp3 hr (by norm_num;omega)


lemma ratio_exclude {k M f₀ g₀ D l : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hd : 128 ≤ D) (hP : 3^(k+1)*M = D*l) (hl : 3*D ≤ 2*l)
    (hf : 1 < f₀) (he : f₀*g₀ = M) (htop : min (3^(k+1)*g₀) f₀ = D)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      min (3^(k+1)*g) f ≤ D ∧
        (min (3^(k+1)*g) f = D ∨ 20*min (3^(k+1)*g) f ≤ l)) :
    a (3^k*M) ≠ 1 := by
  by_cases h1 : 9*D ≤ l
  · apply sparse hM h3
    intro f g ha hb
    rw [hP]
    nlinarith [Nat.pow_le_pow_left (h f g ha hb).1 2,Nat.mul_le_mul_left D h1]
  by_cases h2 : 5*D ≤ 2*l
  · apply factor_gap hM h3 (by omega : 2 ≤ D) hP h2 hf he htop
    intro f g ha hb
    rcases (h f g ha hb).2 with h|h
    · exact Or.inl h
    · exact Or.inr (by omega)
  apply wide_gap hM h3 hd hP hl (by omega) hf he htop
  intro f g ha hb
  rcases (h f g ha hb).2 with h|h
  · exact Or.inl h
  · exact Or.inr (by omega)

lemma pure_spaced {p k r j : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p) (hj : j ≤ r)
    (f g : ℕ) (he : f*g=p^r) :
    min (3^(k+1)*g) f = min (3^(k+1)*p^(r-j)) (p^j) ∨
      20*min (3^(k+1)*g) f ≤ max (3^(k+1)*p^(r-j)) (p^j) := by
  obtain ⟨i,hi,hif⟩ := (Nat.dvd_prime_pow hp).mp (show f ∣ p^r from ⟨g,he.symm⟩)
  subst f
  have hp0 := hp.pos
  have hg : g=p^(r-i) := by
    apply Nat.mul_left_cancel (by positivity : 0 < p^i)
    rw [he,← pow_add,Nat.add_sub_of_le hi]
  subst g
  rcases lt_trichotomy i j with h|h|h
  · right
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ p*p^i := Nat.mul_le_mul hp20 (min_le_right _ _)
      _ ≤ p^j := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 h
  · rw [h];exact Or.inl rfl
  · right
    apply le_trans _ (le_max_left _ _)
    calc
      _ ≤ p*(3^(k+1)*p^(r-i)) := Nat.mul_le_mul hp20 (min_le_left _ _)
      _ ≤ _ := by
        rw [mul_left_comm,← pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by omega))

theorem pure_window {p k r : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p)
    (hr : 3 ≤ r) (ha : a (3^k*p^r) = 1) :
    4*p ≤ 3^(k+1) ∧ ∃ b m : ℕ, r=b+2*m ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  let t := 3^(k+1)
  have ht : 4*p ≤ t := by
    by_contra! hh
    exact prime_power_strip hp (by omega) (by omega) hh ha
  refine ⟨ht,?_⟩
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^r := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  let Z := fun i => min (t*p^(r-i)) (p^i)
  have h2 : 2 ∈ Icc 1 r := mem_Icc.mpr ⟨by decide,by omega⟩
  obtain ⟨j,hj,hmax⟩ := (Icc 1 r).exists_max_image Z ⟨2,h2⟩
  obtain ⟨hj0,hjr⟩ := mem_Icc.mp hj
  let l := max (t*p^(r-j)) (p^j)
  have hd : 128 ≤ Z j := by
    apply le_trans _ (hmax _ h2)
    have h1 : 20^2 ≤ p^2 := Nat.pow_le_pow_left hp20 _
    have h2' : p ≤ p^(r-2) := Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega))
    exact le_min (by nlinarith) (by omega)
  have hP : t*p^r = Z j*l := by
    unfold Z l
    rcases le_total (t*p^(r-j)) (p^j) with h|h
    · rw [min_eq_left h,max_eq_right h,mul_assoc,← pow_add,Nat.sub_add_cancel hjr]
    · rw [min_eq_right h,max_eq_left h,mul_comm (p^j),mul_assoc,← pow_add,Nat.sub_add_cancel hjr]
  have hl : 2*l < 3*Z j := by
    by_contra! hb
    apply ratio_exclude (one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)) h3 hd hP hb
      (one_lt_pow₀ hp.one_lt (by omega : j ≠ 0))
      (show p^j*p^(r-j) = p^r by rw [← pow_add,Nat.add_sub_of_le hjr]) rfl _ ha
    intro f g he hf
    refine ⟨?_,pure_spaced hp hp20 hjr f g he⟩
    obtain ⟨i,hi,hif⟩ := (Nat.dvd_prime_pow hp).mp (show f ∣ p^r from ⟨g,he.symm⟩)
    subst f
    have hi0 : 1 ≤ i := by
      by_contra! h;rw [show i=0 by omega,pow_zero] at hf;omega
    have hg : g=p^(r-i) := by
      apply Nat.mul_left_cancel (by positivity : 0 < p^i)
      rw [he,← pow_add,Nat.add_sub_of_le hi]
    rw [hg]
    exact hmax i (mem_Icc.mpr ⟨hi0,hi⟩)
  have h1 : 2*(t*p^(r-j)) < 3*p^j := by dsimp [l,Z] at hl;omega
  have h2' : 2*p^j < 3*(t*p^(r-j)) := by dsimp [l,Z] at hl;omega
  have hj' : r-j ≤ j := by
    by_contra! h
    have hle := Nat.pow_le_pow_right hp0 h.le
    have h0 : 0 < p^j := by positivity
    nlinarith
  refine ⟨j-(r-j),r-j,by omega,?_,?_⟩
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < p^(r-j))).mp
    rw [mul_assoc,mul_assoc 3,← pow_add,Nat.sub_add_cancel hj']
    exact h1
  · apply (Nat.mul_lt_mul_right (by positivity : 0 < p^(r-j))).mp
    rw [mul_assoc,mul_assoc 3,← pow_add,Nat.sub_add_cancel hj']
    exact h2'

theorem pure_cubic {p k r : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p) (hr : 0 < r)
    (hu : 3*3^(k+1) ≤ 2*p^3) : a (3^k*p^r) ≠ 1 := by
  intro ha
  by_cases hr' : 3 ≤ r
  · obtain ⟨ht,b,m,he,hb,hb'⟩ := pure_window hp hp20 hr' ha
    have hb2 : b < 3 := by
      by_contra! hn
      have hh := Nat.pow_le_pow_right hp.pos hn
      omega
    have hb0 : 2 ≤ b := by
      by_contra! hn
      have hh : p^b ≤ p := by simpa using Nat.pow_le_pow_right hp.pos (by omega : b ≤ 1)
      omega
    have hr2 : r = 2*(m+1) := by omega
    rw [hr2] at ha
    obtain ⟨v,hv,hv0,hvp,hd⟩ := pure_even_obstruction hp (by omega) (by omega)
      (by omega : 0 < m+1) ha
    have h1 := Nat.le_of_dvd (by omega : 0 < v+1) hd
    have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ m+1)
    have h3 : p^2*p ≤ p^(m+1)*(v+1) := Nat.mul_le_mul h2 h1
    have h4 := Nat.mul_le_mul_right v h2
    nlinarith [Nat.mul_le_mul_left (p^2) h1]
  · interval_cases r
    · rw [pow_one] at ha;exact prime_cofactor hp (by omega) k ha
    · exact cofactor_prime_square hp (by omega) k ha


lemma odd_high_transfer {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (ht : ¬p ∣ 3^(k+1)-1)
    (hn : ¬(p:ℤ)^(r+2) ∣ inner p r (3^(k+1)) 1) (i : ℕ) :
    a (3^k*p^(r+2*i+2)) ≠ 1 := by
  intro he
  have hp0 := hp.pos
  have hh := (inner_endpoint hp hp3 hp2 he).2
  apply inner_persist hp (by positivity) (by decide) (by omega) hn i
  rw [hh]
  exact (pow_dvd_pow _ (by omega : r+2+i ≤ r+2*i+2)).trans
    (Int.modEq_zero_iff_dvd.mp (F_mod hp (dvd_refl _) (by positivity)
      (one_lt_pow₀ (by decide) (by omega)) ht))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
lemma small_seeds : (inner 11 1 81 1 ≠ F (11^3) 81 ∧ ¬(11:ℤ)^5 ∣ inner 11 3 81 1) ∧
    (inner 17 1 81 1 ≠ F (17^3) 81 ∧ ¬(17:ℤ)^5 ∣ inner 17 3 81 1) := by
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel

set_option maxHeartbeats 3000000 in
lemma small_odd {p s : ℕ} (hp : p.Prime) (h : p=11 ∨ p=17) (hs : 0 < s) :
    a (3^3*p^(2*s+1)) ≠ 1 := by
  have hh : inner p 1 81 1 ≠ F (p^3) 81 ∧ ¬ (p:ℤ)^5 ∣ inner p 3 81 1 := by
    rcases h with rfl|rfl
    · exact small_seeds.1
    · exact small_seeds.2
  rw [show (81 : ℕ) = 3^(3+1) by decide] at hh
  by_cases h1 : s=1
  · subst s
    intro he
    exact hh.1 (inner_endpoint (r := 1) hp (by omega) (by omega) he).2
  rw [show 2*s+1=3+2*(s-2)+2 by omega]
  exact odd_high_transfer (k := 3) (r := 3) hp (by omega) (by omega) (by rcases h with rfl|rfl <;> decide) hh.2 _

def digitTest (p t : ℕ) : Prop :=
  p ∣ t+t/p ∨ (p ∣ t-1 ∧ p ∣ ((t-1)/p)*(t+t/p)+1) ∨
    (p^2 ∣ t-1 ∧ p ∣ ((t-1)/p^2)*(t+t/p)+1)

instance (p t : ℕ) : Decidable (digitTest p t) := by unfold digitTest;infer_instance

lemma small_digits : ∀ p : Fin 20, ∀ k : Fin 7,
    p.val.Prime → 5 ≤ p.val → 4*p.val ≤ 3^(k.val+1) →
    3*3^(k.val+1) ≤ 2*p.val^3 → digitTest p.val (3^(k.val+1)) →
    k.val=3 ∧ (p.val=11 ∨ p.val=17) := by
  decide +kernel

lemma small_cubic_odd {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp20 : p < 20)
    (hs : 0 < s) (ht : 4*p ≤ 3^(k+1)) (hu : 3*3^(k+1) ≤ 2*p^3) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  intro he
  have hk : k < 7 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 8 ≤ k+1)
    have h2 := Nat.pow_le_pow_left (by omega : p ≤ 19) 3
    omega
  have hd : digitTest p (3^(k+1)) := by
    obtain ⟨_,h⟩ := pure_odd_obstruction hp (by omega) (by omega) hs he
    rcases h with ⟨hh,_⟩ | ⟨v,hv,hv'⟩
    · exact Or.inl hh
    have hs' : s ≤ 2 := by
      by_contra! hn
      have h1 := Nat.pow_le_pow_right hp.pos (by omega : 3 ≤ s)
      have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro hz;rw [hz,mul_zero] at hv;omega)
      have h2 := Nat.le_mul_of_pos_right (p^s) hv0
      omega
    have h1 : p^s ∣ 3^(k+1)-1 ∧ p ∣ ((3^(k+1)-1)/p^s)*(3^(k+1)+3^(k+1)/p)+1 := by
      rw [hv,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
      exact ⟨dvd_mul_right _ _,hv'⟩
    right
    interval_cases s
    · left;simpa only [pow_one] using h1
    · right;exact h1
  obtain ⟨hk3,hh⟩ : k=3 ∧ (p=11 ∨ p=17) := small_digits ⟨p,hp20⟩ ⟨k,hk⟩ hp hp5 ht hu hd
  subst k
  exact small_odd hp hh hs he

theorem cofactor_cubic {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hr : 0 < r)
    (hu : 3*3^(k+1) ≤ 2*p^3) : a (3^k*p^r) ≠ 1 := by
  by_cases hp20 : 20 ≤ p
  · exact pure_cubic hp hp20 hr hu
  by_cases hp2 : p=2
  · subst p;rw [← Nat.sub_add_cancel hr];exact cofactor_power_two k _
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨x,hx⟩ := hp.odd_of_ne_two hp2
    omega
  by_cases ht : 3^(k+1) < 4*p
  · exact prime_power_strip hp hp3 hr ht
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul]
    by_cases h : s=1
    · subst s;exact cofactor_prime_square hp hp3 k
    intro he
    obtain ⟨v,hv,hv0,hvp,hd⟩ := pure_even_obstruction hp hp3 hp2 (by omega) he
    have h1 := Nat.le_of_dvd (by omega : 0 < v+1) hd
    have h2 := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ s)
    have h3 := Nat.mul_le_mul_right v h2
    nlinarith [Nat.mul_le_mul_left (p^2) h1,Nat.mul_le_mul_left (p^2) hp5]
  · rw [hs]
    by_cases h : s=0
    · subst s;simpa using prime_cofactor hp hp3 k
    exact small_cubic_odd hp hp5 (by omega) (by omega) (by omega) hu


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

theorem rough_high {M k : ℕ} (h3 : ¬3 ∣ M) (hd : 72 ≤ M.minFac)
    (hl : M/M.minFac ≤ 3^(k+1)) (hu : 3*3^(k+1) ≤ 2*M) :
    a (3^k*M) ≠ 1 := by
  intro he
  have hh := proper_required h3 he hu
  have hM := Nat.div_mul_le_self M M.minFac
  have hQ := Nat.mul_le_mul_left (M/M.minFac) hd
  by_cases h : 9*3^(k+1) ≤ M
  · rw [cutoff,if_pos h] at hh
    have heq : M/M.minFac = 3^(k+1) := by omega
    exact h3 (dvd_trans (show 3 ∣ M/M.minFac by rw [heq];exact dvd_pow_self _ (by omega))
      (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)))
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have := cutoff_bound (l := M) ht
  omega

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

lemma cancel_digit {p d : ℕ} {x c c₀ : ℤ} (hp : p.Prime) (hd : ¬p ∣ d)
    (h : x*d=p*c) (hc : c ≡ c₀ [ZMOD (p:ℤ)]) :
    x ≡ (p:ℤ)*(c₀*inverseRepr p d) [ZMOD (p:ℤ)^2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hdp : ¬ (p:ℤ) ∣ d := by exact_mod_cast hd
  have hx : (p:ℤ) ∣ x := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
    (show (p:ℤ) ∣ x*d by rw [h];exact dvd_mul_right _ _)).resolve_right hdp
  obtain ⟨z,rfl⟩ := hx
  rw [mul_assoc] at h
  have he := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) h
  rw [sq]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff,inverseRepr,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_eq_intCast_iff,← he,Int.cast_mul,Int.cast_natCast] at hc
  have hdn : (d : ZMod p) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← hc,mul_assoc,mul_inv_cancel₀ hdn,mul_one]

lemma lucas_minus_one {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (n : ℕ) :
    F (u*p-1) (n+1) ≡ F (u-1) (n/p+1) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have he : u*p-1=(u-1)*p+(p-1) := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.le_mul_of_pos_left p hu
    omega
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n := u*p-1) (k := n) (p := p)
  have hmod : (u*p-1)%p=p-1 := rem_as he (by omega)
  have hdiv : (u*p-1)/p=u-1 := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.sub_add_cancel hu];have := Nat.mul_pos hu hp0;omega)
  rw [hmod,hdiv] at hh
  have ha := alt_choose (d := p-1) (b := 1) (i := n%p) hp
    (by rw [pow_one,Nat.sub_add_cancel hp0]) (by rw [pow_one];exact Nat.mod_lt _ hp0)
  have hs : (-1:ℤ)^n = (-1:ℤ)^(n%p)*(-1:ℤ)^(n/p) := by
    calc
      _ = (-1:ℤ)^(n%p+p*(n/p)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,ho.neg_one_pow]
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,hs]
  apply (hh.mul_left _).trans
  rw [mul_mul_mul_comm]
  simpa only [one_mul] using ha.mul_right ((-1:ℤ)^(n/p)*↑((u-1).choose (n/p)))

lemma lucas_plus_one {p : ℕ} (hp : p.Prime) (ho : Odd p) (u v : ℕ) :
    F v (u*p+1) ≡ F (v/p) (u+1) [ZMOD (p:ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div (n := v) (k := u*p) (p := p)
  rw [Nat.mul_mod_left,Nat.mul_div_cancel _ hp.pos,Nat.choose_zero_right] at hh
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,mul_comm u p,pow_mul,ho.neg_one_pow,mul_comm p u]
  simpa using hh.mul_left ((-1:ℤ)^u)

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

lemma J_mod {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u)
    (hv : 0 < v) (ha : avoids p 1 v) :
    G (u*p) v ≡ (p:ℤ)*J p u v [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have h3 : 2 < p := by
    obtain ⟨i,hi⟩ := ho
    have := hp.two_le
    omega
  have h3' : 2 < u*p := by nlinarith
  rcases ha with h|⟨h1,h2⟩
  · rw [h,G_unit h3',J,if_pos rfl,mul_zero]
  rw [pow_one] at h1 h2
  have hv' : 1 < v := by
    by_contra! h
    exact h1 (by rw [show v=1 by omega];simp)
  have ha0 := lucas_minus_one hp ho hu (v-2)
  have ha' : F (u*p) v * (↑(v-1) : ℤ) = (p:ℤ)*(-↑u*F (u*p-1) (v-2+1)) := by
    rw [F_mul (by positivity) hv',F,Nat.add_sub_cancel,Nat.cast_mul]
    ring
  have hb' : F v (u*p) * (↑(v+1) : ℤ) = (p:ℤ)*(-↑u*F (v+1) (u*p+1)) := by
    rw [F_mul_upper (by positivity),Nat.cast_mul]
    ring
  have hfront := cancel_digit hp h1 ha' (ha0.mul_left (-(u:ℤ)))
  have hback := cancel_digit hp h2 hb' ((lucas_plus_one hp ho u (v+1)).mul_left (-(u:ℤ)))
  rw [G,B,if_neg hv'.ne',if_neg (by omega : u*p ≠ 1),sub_zero,add_zero,J,if_neg hv'.ne']
  convert! hfront.sub hback using 1
  ring

def combinedG (p u v : ℕ) : ℤ :=
  if v=1 ∨ (¬p ∣ v-1) ∧ ¬p ∣ v+1 then (p:ℤ)*J p u v else G (u*p) v

lemma combinedG_mod {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u)
    (hv : 0 < v) :
    G (u*p) v ≡ combinedG p u v [ZMOD (p:ℤ)^2] := by
  rw [combinedG]
  split
  next h => exact J_mod hp ho hu hv (by simpa [avoids] using h)
  next => rfl

def combined (p t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal,
    (combinedG p (t*z.2) z.1 - combinedG p z.1 (t*z.2))

def secondSum (p t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal,
    (J p (t*z.2) z.1 - J p z.1 (t*z.2))

lemma combined_congruence {p k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L*p) :
    a (3^k*(L*p)) - 1 ≡ combined p (3^(k+1)) L [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have hh := residual (k := k) (by positivity : 0 < L*p) h3
  rw [← pow_one p,sum_prime_factor hp hc _ (fun f g => G (3^(k+1)*g) f),pow_one] at hh
  rw [hh,combined]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  have hu : 0 < 3^(k+1)*z.2 := by positivity
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,pow_zero,
    pow_one,mul_one,← mul_assoc (3^(k+1))]
  rw [G_swap (3^(k+1)*z.2),← sub_eq_add_neg]
  exact (combinedG_mod hp ho hu hf).sub (combinedG_mod hp ho hf hu)

theorem combined_obstruction {p k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (he : a (3^k*(L*p)) = 1) : (p:ℤ)^2 ∣ combined p (3^(k+1)) L := by
  have hh := combined_congruence (k := k) hp ho hc hL h3
  rw [he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm

lemma combined_eq {p t L : ℕ}
    (ha : ∀ f ∈ L.divisors, avoids p 1 f ∧ avoids p 1 (t*f)) :
    combined p t L = (p:ℤ)*secondSum p t L := by
  rw [combined,secondSum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hf := (ha _ (Nat.fst_mem_divisors_of_mem_antidiagonal hz)).1
  have hg := (ha _ (Nat.snd_mem_divisors_of_mem_antidiagonal hz)).2
  simp only [avoids,pow_one] at hf hg
  rw [combinedG,combinedG,if_pos hf,if_pos hg,mul_sub]

theorem second_obstruction {p k L : ℕ} (hp : p.Prime) (ho : Odd p)
    (hc : L.Coprime p) (hL : 0 < L) (h3 : ¬3 ∣ L*p)
    (ha : ∀ f ∈ L.divisors, avoids p 1 f ∧ avoids p 1 (3^(k+1)*f))
    (he : a (3^k*(L*p)) = 1) : (p:ℤ) ∣ secondSum p (3^(k+1)) L := by
  have hh := combined_obstruction hp ho hc hL h3 he
  rwa [combined_eq ha,sq,mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0)] at hh


lemma sum_four_primes {x y z : ℕ} (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (ha : Nat.Coprime 4 x) (hb : (4*x).Coprime y) (hc : (4*x*y).Coprime z)
    (H : ℕ → ℕ → ℤ) :
    (∑ w ∈ (4*x*y*z).divisorsAntidiagonal, H w.1 w.2) =
      ∑ a ∈ range 3, ∑ b ∈ range 2, ∑ c ∈ range 2, ∑ d ∈ range 2,
        H (2^a*x^b*y^c*z^d) (2^(2-a)*x^(1-b)*y^(1-c)*z^(1-d)) := by
  have h1 : (∑ w ∈ (4*x*y*z).divisorsAntidiagonal, H w.1 w.2) =
      ∑ w ∈ (4*x*y).divisorsAntidiagonal, ∑ j ∈ range 2, H (w.1*z^j) (w.2*z^(1-j)) :=
    by simpa only [pow_one] using sum_prime_factor hz hc 1 H
  rw [h1]
  have h2 (A : ℕ → ℕ → ℤ) : (∑ w ∈ (4*x*y).divisorsAntidiagonal, A w.1 w.2) =
      ∑ w ∈ (4*x).divisorsAntidiagonal, ∑ j ∈ range 2, A (w.1*y^j) (w.2*y^(1-j)) :=
    by simpa only [pow_one] using sum_prime_factor hy hb 1 A
  have h3 (A : ℕ → ℕ → ℤ) : (∑ w ∈ (4*x).divisorsAntidiagonal, A w.1 w.2) =
      ∑ w ∈ Nat.divisorsAntidiagonal 4, ∑ j ∈ range 2, A (w.1*x^j) (w.2*x^(1-j)) :=
    by simpa only [pow_one] using sum_prime_factor hx ha 1 A
  have h4 (A : ℕ → ℕ → ℤ) : (∑ w ∈ Nat.divisorsAntidiagonal 4, A w.1 w.2) =
      ∑ j ∈ range 3, A (2^j) (2^(2-j)) := by
    simpa only [one_mul,show (2:ℕ)^2=4 by decide,show (2:ℕ)+1=3 by decide,Nat.divisorsAntidiagonal_one, sum_singleton] using
      sum_prime_factor Nat.prime_two (by decide : Nat.Coprime 1 2) 2 A
  rw [h2 (fun f g => ∑ j ∈ range 2,H (f*z^j) (g*z^(1-j))),
    h3 (fun f g => ∑ i ∈ range 2,∑ j ∈ range 2,H (f*y^i*z^j) (g*y^(1-i)*z^(1-j))),
    h4 (fun f g => ∑ b ∈ range 2,∑ c ∈ range 2,∑ d ∈ range 2,
      H (f*x^b*y^c*z^d) (g*x^(1-b)*y^(1-c)*z^(1-d)))]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma first_residue : combined 281 3 (4*5*7*67) ≡ 9273 [ZMOD (281:ℤ)^2] := by
  rw [combined,sum_four_primes (by decide : Nat.Prime 5) (by decide : Nat.Prime 7)
    (by decide : Nat.Prime 67) (by decide) (by decide) (by decide)
    (fun f g => combinedG 281 (3*g) f - combinedG 281 f (3*g))]
  simp only [sum_range_succ,sum_range_zero,combinedG,G,B,J,← exactF_eq]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
lemma second_residue : combined 67 9 (4*7*29*31) ≡ 1005 [ZMOD (67:ℤ)^2] := by
  rw [combined,sum_four_primes (by decide : Nat.Prime 7) (by decide : Nat.Prime 29)
    (by decide : Nat.Prime 31) (by decide) (by decide) (by decide)
    (fun f g => combinedG 67 (9*g) f - combinedG 67 f (9*g))]
  simp only [sum_range_succ,sum_range_zero,combinedG,G,B,J,← exactF_eq]
  decide +kernel

set_option maxRecDepth 5000 in
theorem first_example : a 2635780 - 1 ≡ 9273 [ZMOD (281:ℤ)^2] := by
  have h := combined_congruence (k := 0) (L := 4*5*7*67) (by decide : Nat.Prime 281)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 3^0*(4*5*7*67*281)=2635780 by decide,show (3:ℕ)^(0+1)=3 by decide] at h
  exact h.trans first_residue

set_option maxRecDepth 5000 in
theorem second_example : a 5059572 - 1 ≡ 1005 [ZMOD (67:ℤ)^2] := by
  have h := combined_congruence (k := 1) (L := 4*7*29*31) (by decide : Nat.Prime 67)
    (by decide) (by decide) (by decide) (by decide)
  rw [show 3^1*(4*7*29*31*67)=5059572 by decide, show (3:ℕ)^(1+1)=9 by decide] at h
  exact h.trans second_residue


lemma interior_half {p t s r : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hs : 0 < s) (hr : 2*s ≤ r+3) (L : ℕ) :
    (p:ℤ)^s ∣ interior p r t L := by
  have hp0 := hp.pos
  apply Finset.dvd_sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  apply Finset.dvd_sum
  intro j hj
  apply Int.modEq_zero_iff_dvd.mp
  by_cases h : s ≤ r-j+1
  · exact G_both hp hs (dvd_mul_of_dvd_right (pow_dvd_pow _ h) _)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) (by positivity) (by positivity)
  · rw [G_swap,Int.modEq_zero_iff_dvd,dvd_neg]
    exact Int.modEq_zero_iff_dvd.mp (G_both hp hs
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : s ≤ j+1)) _)
      (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) (by positivity) (by positivity))

theorem endpoint_half {p k L s r : ℕ} (hp : p.Prime) (hc : L.Coprime p)
    (hL : 0 < L) (h3 : ¬3 ∣ L*p^(r+2)) (hs : 0 < s) (hr : 2*s ≤ r+3)
    (he : a (3^k*(L*p^(r+2))) = 1) :
    (p:ℤ)^s ∣ boundary p (r+2) (3^(k+1)) L := by
  have h := split_boundary (k:=k) hp hc hL r h3
  rw [he,sub_self] at h
  exact (dvd_add_right (interior_half hp (by positivity : 0 < 3^(k+1)) hs hr L)).mp
    (by rw [← h];exact dvd_zero _)


set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma dyadic_pair :
    (¬(2:ℤ)^5 ∣ (2:ℤ)^2 * interior 2 1 3 25 + boundary 2 7 3 25) ∧
    (¬(2:ℤ)^4 ∣ (2:ℤ)^1 * interior 2 1 3 125 + boundary 2 5 3 125) := by
  simp only [interior,boundary,inner,G,B,F,choose_short]
  decide +kernel

theorem dyadic_pair_ne : a 3200 ≠ 1 ∧ a 4000 ≠ 1 := by
  constructor
  · intro he
    exact dyadic_pair.1 (boundary_obstruction (k:=0) (L:=25) (h:=1) (i:=2) Nat.prime_two
      (by decide) (by decide) (by decide) he)
  · intro he
    exact dyadic_pair.2 (boundary_obstruction (k:=0) (L:=125) (h:=1) (i:=1) Nat.prime_two
      (by decide) (by decide) (by decide) he)


lemma choose_tail {p a x i : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : p^a ∣ x) (hi : 2 ≤ i) : p^(a+2) ∣ p^i*x.choose i := by
  by_cases h : a+2 ≤ i
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
  have hp3 : 3 ≤ p := by obtain ⟨k,hk⟩ := ho;have := hp.two_le;omega
  have hbound (m : ℕ) : m+2 < p^(m+1) := by
    induction m with
    | zero => simp;omega
    | succ m ih => rw [pow_succ];nlinarith
  have hn : ¬p^(i-1) ∣ i := by
    intro hd
    have hl := Nat.le_of_dvd (by omega : 0 < i) hd
    have hu := hbound (i-2)
    rw [show i-2+1=i-1 by omega] at hu
    omega
  have hd : p^a ∣ i*x.choose i := by
    by_cases hx0 : x=0
    · simp [hx0,Nat.choose_eq_zero_of_lt (by omega : 0 < i)]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx0
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [mul_comm,← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hx _
  have hv := prime_split_aux hp (i-1) (a+1-i) _ _ hn
    (by rw [show i-1+(a+1-i)=a by omega];exact hd : p^(i-1+(a+1-i)) ∣ i*x.choose i)
  rw [show a+2=i+(a+1-i+1) by omega,pow_add]
  exact mul_dvd_mul_left _ hv

lemma frob_err_zero {p : ℕ} (hp : p.Prime) (A : ℤ[X]) (y : ℕ) :
    (((X+1)^p-(X^p+1)) * expand ℤ p A).coeff (y*p) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro z hz
  have he := mem_antidiagonal.mp hz
  by_cases h : p ∣ z.2
  · have hd := (Nat.dvd_add_left h).mp (show p ∣ z.1+z.2 by rw [he];exact dvd_mul_left _ _)
    rw [coeff_sub,coeff_X_add_one_pow,coeff_add,coeff_X_pow,coeff_one]
    rcases eq_or_ne z.1 0 with ha|ha
    · simp [ha,hp.ne_zero.symm]
    rcases eq_or_ne z.1 p with hb|hb
    · simp [hb,hp.ne_zero]
    have hu := Nat.le_of_dvd (by omega : 0 < z.1) hd
    simp [ha,hb,Nat.choose_eq_zero_of_lt (by omega : p < z.1)]
  · rw [coeff_expand hp.pos,if_neg h,mul_zero]

lemma choose_lift_strong {p x a : ℕ} (hp : p.Prime) (ho : Odd p) (hx : p^a ∣ x) (y : ℕ) :
    (↑((x*p).choose (y*p)) : ℤ) ≡ ↑(x.choose y) [ZMOD (p:ℤ)^(a+2)] := by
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
  let E : ℤ[X] := (X+1)^p - (X^p+1)
  let B : ℤ[X] := X^p+1
  have he : (X+1 : ℤ[X])^(x*p) = (E+B)^x := by
    rw [mul_comm,pow_mul,show E+B=(X+1)^p from sub_add_cancel _ _]
  have hb (m : ℕ) : B^m = expand ℤ p ((X+1)^m) := by
    rw [map_pow,map_add,expand_X,map_one]
  rw [← coeff_X_add_one_pow (R:=ℤ),he,add_pow,Polynomial.finsetSum_coeff,sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    hb x,coeff_expand_mul hp.pos,coeff_X_add_one_pow]
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  by_cases h : i=0
  · rw [h,zero_add,pow_one,hb,coeff_mul_natCast]
    unfold E
    rw [frob_err_zero hp,zero_mul];exact dvd_zero _
  have hd : (p:ℤ[X])^(a+2) ∣ E^(i+1)*B^(x-(i+1))*(x.choose (i+1) : ℤ[X]) := by
    rw [mul_right_comm]
    apply dvd_mul_of_dvd_left
    apply dvd_trans _ (mul_dvd_mul_right (pow_dvd_pow_of_dvd hh (i+1)) _)
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul]
    exact
      map_dvd (Nat.castRingHom ℤ[X]) (choose_tail hp ho hx (by omega : 2 ≤ i+1))
  rw [← map_natCast (C : ℤ →+* ℤ[X]), ← map_pow, C_dvd_iff_dvd_coeff] at hd
  exact hd _


lemma F_unshift_scale {p a x : ℕ} (hp : p.Prime) (ho : Odd p) (hx : p^a ∣ x) (y : ℕ) :
    F (x*p) (y*p+1) ≡ F x (y+1) [ZMOD (p:ℤ)^(a+2)] := by
  rw [F,F,Nat.add_sub_cancel,Nat.add_sub_cancel,mul_comm y p,pow_mul,ho.neg_one_pow,mul_comm p y]
  exact (choose_lift_strong hp ho hx y).mul_left _

lemma F_shift_id {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    F (x-1) y * (x:ℤ) = -(↑y * F x (y+1)) := by
  simpa only [Nat.sub_add_cancel hx] using F_mul_upper (d := x-1) hy

lemma F_shift_scale {p a y x : ℕ} (hp : p.Prime) (ho : Odd p)
    (hy : p^a ∣ y) (hy0 : 0 < y) (hx : 0 < x) :
    F (x*p-1) (y*p) ≡ F (x-1) y [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  obtain ⟨b,w,hw,hxw⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx.ne' p hp.one_lt.ne'
  have hs := F_unshift_scale hp ho (show p^b ∣ x from ⟨w,hxw⟩) y
  have he : F (x*p-1) (y*p) * (x:ℤ) = -(↑y * F (x*p) (y*p+1)) := by
    have hh := F_shift_id (Nat.mul_pos hx hp0) (Nat.mul_pos hy0 hp0)
    rw [Nat.cast_mul,Nat.cast_mul,mul_right_comm (y:ℤ),← mul_assoc,← neg_mul] at hh
    exact mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hh
  have hd := mul_dvd_mul (show (p:ℤ)^a ∣ (y:ℤ) by exact_mod_cast hy) hs.dvd
  rw [← pow_add,show a+(b+2)=a+2+b by omega,pow_add] at hd
  rw [Int.modEq_iff_dvd]
  apply (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right (a+2)
    (b := (w:ℤ)) (by exact_mod_cast hw)
  apply (mul_dvd_mul_iff_right (by positivity : (p:ℤ)^b ≠ 0)).mp
  rw [mul_assoc,mul_comm (w:ℤ), show (p:ℤ)^b*w=(x:ℤ) by exact_mod_cast hxw.symm,sub_mul,he,
      F_shift_id hx hy0]
  convert! dvd_neg.mpr hd using 1
  ring

lemma lucas_minus_power {p u : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (n r : ℕ) :
    F (u*p^r-1) (n+1) ≡ F (u-1) (n/p^r+1) [ZMOD (p:ℤ)] := by
  have hp0 := hp.pos
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    refine (lucas_minus_one hp ho (by positivity : 0 < u*p^r) n).trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^r)] using ih (n/p)

lemma lucas_plus_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (u v r : ℕ) :
    F v (u*p^r+1) ≡ F (v/p^r) (u+1) [ZMOD (p:ℤ)] := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    refine (lucas_plus_one hp ho _ _).trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^r)] using ih (v/p)

lemma cancel_many {p d r : ℕ} {x c c₀ : ℤ} (hp : p.Prime) (hd : ¬p ∣ d)
    (h : x*d=(p:ℤ)^r*c) (hc : c ≡ c₀ [ZMOD (p:ℤ)]) :
    x ≡ (p:ℤ)^r*(c₀*inverseRepr p d) [ZMOD (p:ℤ)^(r+1)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hx : (p:ℤ)^r ∣ x := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right r
    (b := (d:ℤ)) (by exact_mod_cast hd) (by rw [h];exact dvd_mul_right _ _)
  obtain ⟨z,rfl⟩ := hx
  rw [mul_assoc] at h
  have he := mul_left_cancel₀ (by positivity : (p:ℤ)^r ≠ 0) h
  rw [pow_succ]
  apply Int.ModEq.mul_left'
  rw [← ZMod.intCast_eq_intCast_iff,inverseRepr,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
  rw [← ZMod.intCast_eq_intCast_iff,← he,Int.cast_mul,Int.cast_natCast] at hc
  have hdn : (d : ZMod p) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  rw [← hc,mul_assoc,mul_inv_cancel₀ hdn,mul_one]


def frontDigit (p a u v : ℕ) : ℤ :=
  if p ∣ v-1 then F (u*p^a) ((v-1)/p+1) else
    (p:ℤ)^(a+1) * (-↑u * F (u-1) ((v-2)/p^(a+1)+1) * inverseRepr p (v-1))

def backDigit (p a u v : ℕ) : ℤ :=
  if p ∣ v+1 then F ((v+1)/p-1) (u*p^a) else
    (p:ℤ)^(a+1) * (-↑u * F ((v+1)/p^(a+1)) (u+1) * inverseRepr p (v+1))

def endpointDigit (p a u v : ℕ) : ℤ :=
  if v=1 then 0 else frontDigit p a u v - backDigit p a u v

lemma frontDigit_mod {p a u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u)
    (hv : 1 < v) :
    F (u*p^(a+1)) v ≡ frontDigit p a u v [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  rw [frontDigit]
  split
  next h =>
    have hh := F_unshift_scale hp ho (dvd_mul_left (p^a) u) ((v-1)/p)
    rwa [Nat.div_mul_cancel h,Nat.sub_add_cancel (by omega : 1 ≤ v),mul_assoc,← pow_succ] at hh
  next h =>
    refine cancel_many hp h ?_ ((lucas_minus_power hp ho hu (v-2) (a+1)).mul_left (-(u:ℤ)))
    rw [F_mul (by positivity) hv,F,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow]
    ring

lemma backDigit_mod {p a u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) :
    F v (u*p^(a+1)) ≡ backDigit p a u v [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  rw [backDigit]
  split
  next h =>
    have hv : 0 < (v+1)/p := Nat.div_pos (Nat.le_of_dvd (by omega) h) hp0
    have hh := F_shift_scale hp ho (dvd_mul_left (p^a) u) (by positivity) hv
    rwa [Nat.div_mul_cancel h,Nat.add_sub_cancel,mul_assoc,← pow_succ] at hh
  next h =>
    refine cancel_many hp h ?_ ((lucas_plus_power hp ho u (v+1) (a+1)).mul_left (-(u:ℤ)))
    rw [F_mul_upper (by positivity),Nat.cast_mul,Nat.cast_pow]
    ring

lemma endpointDigit_mod {p a u v : ℕ} (hp : p.Prime) (ho : Odd p)
    (hu : 0 < u) (hv : 0 < v) :
    G (u*p^(a+1)) v ≡ endpointDigit p a u v [ZMOD (p:ℤ)^(a+2)] := by
  have hp0 := hp.pos
  have hp3 : 3 ≤ p := by obtain ⟨m,hm⟩ := ho;have := hp.two_le;omega
  have h3 : 2 < u*p^(a+1) :=
    lt_of_lt_of_le (by omega : 2 < p) (Nat.le_of_dvd (by positivity)
      (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _))
  by_cases h : v=1
  · rw [h,G_unit h3,endpointDigit,if_pos rfl]
  rw [G,B,if_neg h,if_neg (by omega : u*p^(a+1) ≠ 1),sub_zero,add_zero,endpointDigit,if_neg h]
  exact (frontDigit_mod hp ho hu (by omega : 1 < v)).sub (backDigit_mod hp ho hu)

def threeDigit (k M : ℕ) : ℤ :=
  ∑ z ∈ M.divisorsAntidiagonal, endpointDigit 3 k z.2 z.1

theorem threeDigit_congruence {k M : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M) :
    a (3^k*M) - 1 ≡ threeDigit k M [ZMOD (3:ℤ)^(k+2)] := by
  rw [residual hm h3,threeDigit]
  apply Int.ModEq.sum
  intro z hz
  have hf := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
  have hg := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
  rw [mul_comm]
  exact endpointDigit_mod Nat.prime_three (by decide) hg hf

theorem threeDigit_obstruction {k M : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) : (3:ℤ)^(k+2) ∣ threeDigit k M := by
  have hh := threeDigit_congruence (k:=k) hm h3
  rw [he,sub_self] at hh
  exact Int.modEq_zero_iff_dvd.mp hh.symm


lemma front_exact_three {x g b m : ℕ} (hx : 1 < x)
    (hx' : x ≤ 3^(b+m)) (hg : ¬ 3 ∣ g) (hd : 3^b ∣ x-1) :
    ¬(3:ℤ)^(m+1) ∣ F (3^(b+m)*g) x := by
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro h;subst g;simp at hg)
  let y := 3^(b+m)*g
  have hy : 0 < y := by unfold y;positivity
  have hu := alt_choose (d := y-1) (i := x-2) (b:=b+m) Nat.prime_three
    (by rw [Nat.sub_add_cancel hy];exact dvd_mul_right _ _) (by omega)
  intro h
  have hh := mul_dvd_mul h (show (3:ℤ)^b ∣ (↑(x-1):ℤ) by exact_mod_cast hd)
  rw [F_mul hy hx, dvd_neg,← pow_add,show m+1+b=b+m+1 by omega,pow_succ] at hh
  unfold y at hh hu
  rw [Nat.cast_mul,Nat.cast_pow,← Nat.cast_ofNat (R:=ℤ) (n:=3),mul_assoc,
    mul_dvd_mul_iff_left (by positivity : (↑(3:ℕ):ℤ)^(b+m) ≠ 0)] at hh
  have h1 := ((Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_or_dvd hh).resolve_left
    (by exact_mod_cast hg)
  have hz := Int.modEq_zero_iff_dvd.mpr h1
  have hbad := hu.symm.trans hz
  exact (by decide : ¬(1:ℤ) ≡ 0 [ZMOD 3]) hbad

lemma other_three {y g b m : ℕ} (hy : 1 < y) (hg : 0 < g)
    (ht : 2 < 3^(b+m))
    (h1 : 3^(b+m)*g+1 < y ∨ ¬3^b ∣ y-1)
    (h2 : y+1 < 3^(b+m)*g ∨ ¬3^b ∣ y+1) :
    (3:ℤ)^(m+1) ∣ G (3^(b+m)*g) y := by
  have hd : 3^(b+m) ∣ 3^(b+m)*g := dvd_mul_right _ _
  have hx : 2 < 3^(b+m)*g := ht.trans_le (Nat.le_mul_of_pos_right _ hg)
  rw [G,B,if_neg hy.ne',if_neg (by omega : 3^(b+m)*g ≠ 1),sub_zero,add_zero]
  apply dvd_sub
  · rcases h1 with h|h
    · simp [F,Nat.choose_eq_zero_of_lt (by omega : 3^(b+m)*g < y-1)]
    exact choose_front Nat.prime_three hd (by omega) hy h
  · rcases h2 with h|h
    · simp [F,Nat.choose_eq_zero_of_lt (by omega : y < 3^(b+m)*g-1)]
    exact choose_back Nat.prime_three hd (by omega) h

theorem unique_three {k M x b : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hx : x ∣ M) (hx1 : 1 < x) (hxt : x ≤ 3^(k+1))
    (hx' : x+1 < 3^(k+1)*(M/x)) (hd : 3^b ∣ x-1)
    (hu : ∀ y : ℕ, y ∣ M → 1 < y → y ≠ x →
      (3^(k+1)*(M/y)+1 < y ∨ ¬3^b ∣ y-1) ∧ (y+1 < 3^(k+1)*(M/y) ∨ ¬3^b ∣ y+1)) :
    a (3^k*M) ≠ 1 := by
  have hle : b ≤ k+1 := by
    by_contra! hn
    have hb := Nat.pow_le_pow_right (by decide : 0 < 3) hn.le
    have hl := Nat.le_of_dvd (by omega : 0 < x-1) hd
    omega
  let m := k+1-b
  have hb : b+m=k+1 := by unfold m;omega
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hg : ¬3 ∣ M/x := fun h => h3 (h.trans (Nat.div_dvd_of_dvd hx))
  have hmod : a (3^k*M)-1 ≡ F (3^(k+1)*(M/x)) x [ZMOD (3:ℤ)^(m+1)] := by
    rw [residual hm h3,Nat.sum_divisorsAntidiagonal (fun f g => G (3^(k+1)*g) f)]
    apply Int.ModEq.trans (b := ∑ y ∈ M.divisors,
      if y=x then F (3^(k+1)*(M/x)) x else 0)
    · apply Int.ModEq.sum
      intro y hy
      have hy0 := Nat.pos_of_mem_divisors hy
      have hdy := (Nat.mem_divisors.mp hy).1
      have hv : 0 < M/y := Nat.div_pos (Nat.le_of_dvd hm hdy) hy0
      split
      next he => rw [he,G_F hx1 hx']
      next he =>
        by_cases hy1 : y=1
        · rw [hy1,G_unit (ht.trans_le (Nat.le_mul_of_pos_right _ (by simpa [hy1] using hv)))]
        obtain ⟨h1,h2⟩ := hu y hdy (by omega) he
        rw [Int.modEq_zero_iff_dvd,← hb]
        exact other_three (by omega) hv (by rwa [hb]) (by rwa [hb]) (by rwa [hb])
    · rw [sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨hx,hm.ne'⟩)]
  intro he
  rw [he,sub_self,← hb] at hmod
  exact front_exact_three hx1 (by rwa [hb]) hg hd (Int.modEq_zero_iff_dvd.mp hmod.symm)

lemma power_unique_three {k r p j b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hj : 0 < j) (hjr : j < r) (ht : p^(r-1) < 3^(k+1)) (hm : 3^(k+1) < p^r)
    (hd : 3^b ∣ p^j-1) (he : ¬ 3^b ∣ p^r+1)
    (hu : ∀ i : ℕ, 0 < i → i < r → i ≠ j → ¬3^b ∣ p^i-1) :
    a (3^k*p^r) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^r := fun hh => hp3
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hh)).resolve_left (by decide)).symm
  have hto : Odd (3^(k+1)) := (show Odd 3 by decide).pow
  have small (i : ℕ) (hi : i < r) : p^i+1 < 3^(k+1) := by
    have hv := Nat.pow_le_pow_right hp0 (by omega : i ≤ r-1)
    obtain ⟨v,hv'⟩ := ho.pow (n := i)
    obtain ⟨u,hu'⟩ := hto
    omega
  have high (i : ℕ) (hi : i < r) : p^i+1 < 3^(k+1)*(p^r/p^i) :=
    (small i hi).trans_le (Nat.le_mul_of_pos_right _ (Nat.div_pos
      (Nat.pow_le_pow_right hp0 hi.le) (by positivity)))
  refine unique_three (by positivity) h3 (pow_dvd_pow _ hjr.le) (one_lt_pow₀ hp.one_lt hj.ne')
    (by have := small j hjr;omega) (high j hjr) hd ?_
  intro y hy hy1 hyj
  obtain ⟨i,hir,rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
  rcases hir.eq_or_lt with h|h
  · subst i
    rw [Nat.div_self (by positivity : 0 < p^r),mul_one]
    refine ⟨Or.inl ?_,Or.inr he⟩
    obtain ⟨v,hv⟩ := ho.pow (n := r)
    obtain ⟨u,hu'⟩ := hto
    omega
  have hi : 0 < i := by by_contra! hh;rw [show i=0 by omega,pow_zero] at hy1;omega
  exact ⟨Or.inr (hu _ hi h (fun h' => hyj (by rw [h']))),Or.inl (high _ h)⟩


lemma three_period {p d i a : ℕ} (hp : 1 < p) (hp3 : ¬3 ∣ p) (hd : 0 < d)
    (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n) (hi : 0 < i) :
    3^(padicValNat 3 (p^d-1)+a) ∣ p^i-1 ↔ d*3^a ∣ i := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hh := one_lt_pow₀ hp hd.ne'
  have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
  by_cases h : d ∣ i
  · obtain ⟨z,rfl⟩ := h
    have hz : z ≠ 0 := by intro h;rw [h,mul_zero] at hi;omega
    have hx := one_lt_pow₀ hp hi.ne'
    have hv := padicValNat.pow_sub_pow (by decide : Odd 3) hh hd1
      (fun h' => hp3 (Nat.prime_three.dvd_of_dvd_pow h')) hz
    rw [one_pow,← pow_mul] at hv
    rw [padicValNat_dvd_iff_le (by omega : p^(d*z)-1 ≠ 0),hv,Nat.add_le_add_iff_left,
      mul_dvd_mul_iff_left hd.ne',padicValNat_dvd_iff_le hz]
  · constructor
    · intro hi'
      exact (h (hd2 i ((dvd_pow_self _ (by omega : padicValNat 3 (p^d-1)+a ≠ 0)).trans hi'))).elim
    · intro h'
      exact (h ((dvd_mul_right _ _).trans h')).elim

theorem high_power_gap {p k r d a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : d*3^a < r) (hj' : r ≤ 2*(d*3^a)) (he : ¬3 ∣ p^r+1)
    (ht : p^(r-1) < 3^(k+1)) (hm : 3^(k+1) < p^r) :
    OMA.S_oeis_a268298.a (3^k*p^r) ≠ 1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hpos := one_lt_pow₀ hp.one_lt hd.ne'
  have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
  have hv := three_period (a:=a) hp.one_lt h3 hd hd1 hd2 (by positivity : 0 < d*3^a)
  refine power_unique_three hp hp3 ho (by positivity) hj ht hm (hv.mpr (dvd_refl _))
    (fun h => he ((dvd_pow_self _ (by omega : padicValNat 3 (p^d-1)+a ≠ 0)).trans h)) ?_
  intro i hi hir hij h
  obtain ⟨z,hz⟩ := (three_period hp.one_lt h3 hd hd1 hd2 hi).mp h
  have hz2 : 2 ≤ z := by
    by_contra! h
    interval_cases z <;> simp_all only [mul_zero,mul_one] <;> omega
  have hle := Nat.mul_le_mul_left (d*3^a) hz2
  omega

lemma three_two_period {p : ℕ} (hp : 1 < p) (hm : p ≡ 2 [MOD 3]) :
    3 ∣ p^2-1 ∧ ∀ n : ℕ, 3 ∣ p^n-1 → 2 ∣ n := by
  have hh : p^2 ≡ 1 [MOD 3] := (hm.pow 2).trans (by decide)
  constructor
  · exact (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p^2)).mp hh.symm
  intro n hn
  rcases Nat.even_or_odd n with he|⟨j,hj⟩
  · exact even_iff_two_dvd.mp he
  have hx : p^n ≡ 2 [MOD 3] := by
    rw [hj,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (hh.pow j).mul hm
  have hy := (Nat.modEq_iff_dvd' (Nat.one_le_pow n p (by omega))).mpr hn
  exact (by decide : ¬1 ≡ 2 [MOD 3]) (hy.trans hx) |>.elim

lemma three_classes {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) : p ≡ 1 [MOD 3] ∨ p ≡ 2 [MOD 3] := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  rw [Nat.ModEq,Nat.ModEq]
  omega

theorem cofactor_fourth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^4) ≠ 1 := by
  by_cases hp2 : p=2
  · subst p;exact cofactor_power_two k 3
  have ho := hp.odd_of_ne_two hp2
  have hp1 := hp.one_lt
  intro he
  have hm := (inner_endpoint (r:=2) hp hp3 hp2 he).1
  obtain ⟨v,hv,hv0,hvp,hd⟩ := pure_even_obstruction hp hp3 hp2 (by decide : 0 < 2) he
  have ht : p^3 < 3^(k+1) := by
    suffices h : p ≤ v by rw [hv,pow_succ];exact Nat.lt_one_add_iff.mpr (Nat.mul_le_mul_left _ h)
    by_contra! hh
    have hv1 : v+1=p := le_antisymm hh (Nat.le_of_dvd (by omega) hd)
    have h3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
    have ht' : 3^(k+1)+p^2 = 1+p^3 := by rw [hv,← hv1];ring
    have hx : p^2 ≡ 1+p^3 [MOD 3] := by
      rw [← ht']
      simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr h3).symm.add_right (p^2)
    rcases three_classes hp hp3 with hc|hc
    · exact (by decide : ¬1^2 ≡ 1+1^3 [MOD 3])
        (((hc.pow 2).symm.trans hx).trans ((hc.pow 3).add_left 1))
    · exact (by decide : ¬2^2 ≡ 1+2^3 [MOD 3])
        (((hc.pow 2).symm.trans hx).trans ((hc.pow 3).add_left 1))
  rcases three_classes hp hp3 with hc|hc
  · have hd1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp1.le).mp hc.symm
    exact high_power_gap (a:=1) (r:=4) hp hp3 ho (by decide) hd1 (fun n _ => one_dvd n)
      (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 1^4+1)
        ((((hc.pow 4).add_right 1).dvd_iff (dvd_refl _)).mp hh)) ht hm he
  · obtain ⟨h1,h2⟩ := three_two_period hp1 hc
    exact high_power_gap (a:=0) (r:=4) hp hp3 ho (by decide) h1 h2
      (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 2^4+1)
        ((((hc.pow 4).add_right 1).dvd_iff (dvd_refl _)).mp hh)) ht hm he


lemma alt_many {d b m p : ℕ} (hp : p.Prime) (hd : p^(b+m) ∣ d+1)
    {i : ℕ} (hi : i < p^b) :
    (-1 : ℤ)^i * ↑(d.choose i) ≡ 1 [ZMOD (p:ℤ)^(m+1)] := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : (↑((d+1).choose (i+1)) : ℤ) ≡ 0 [ZMOD (p:ℤ)^(m+1)] := by
      apply Int.modEq_zero_iff_dvd.mpr
      suffices p^(m+1) ∣ (d+1).choose (i+1) by exact_mod_cast this
      refine prime_split_aux hp b m (i+1) _ (Nat.not_dvd_of_pos_of_lt (by omega) hi) ?_
      rw [mul_comm,← Nat.add_one_mul_choose_eq]
      exact dvd_mul_of_dvd_left hd _
    rw [Nat.choose_succ_succ', Nat.cast_add] at hh
    have ha := hh.mul_left ((-1 : ℤ)^i)
    rw [mul_add, mul_zero] at ha
    rw [pow_succ (-1:ℤ), mul_neg_one, neg_mul]
    apply Int.ModEq.trans _ (ih (by omega))
    rw [Int.modEq_iff_dvd, sub_neg_eq_add]
    exact Int.modEq_zero_iff_dvd.mp ha

lemma cube_side {k g y : ℕ} (hy : 1 < y) (h : y ≤ 3^k) (hg : 0 < g) :
    ∃ z : ℤ, z ≡ 1 [ZMOD 9] ∧
      F (3^(k+1)*g) y * ((y:ℤ)-1) = -(↑(3^(k+1) : ℕ)*g*z) := by
  have hd : 0 < 3^(k+1)*g := by positivity
  refine ⟨_,alt_many (d:=3^(k+1)*g-1) (b:=k) (m:=1) (i:=y-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel hd];exact dvd_mul_right _ _) (by omega),?_⟩
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ y),F_mul hd hy,Nat.cast_mul,Nat.cast_one]

lemma cube_end {k M : ℕ} (h : 3^(k+1) ≤ M+1) (h' : M+1 < 2*3^(k+1)) :
    ∃ u : ℤ, u ≡ 1 [ZMOD 3] ∧ F M (3^(k+1)) * ((M:ℤ)+1) = ↑(3^(k+1) : ℕ)*u := by
  have hv := (lucas_plus_power Nat.prime_three (by decide) 1 (M+1) (k+1)).neg
  have hd : (M+1)/3^(k+1)=1 := Nat.div_eq_of_lt_le (by simpa) h'
  rw [hd,one_mul,show -F 1 (1+1) = 1 by decide] at hv
  refine ⟨_,hv,?_⟩
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,F_mul_upper (by positivity),mul_neg]

def cubeExpr (p x y u : ℤ) : ℤ :=
  (p^2*(p+1)*x+p*y)*(p^2-p+1)+(p-1)*u

lemma cube_identity {p t A B C x y u : ℤ} (ht : t ≠ 0)
    (hx : A*(p-1)= -(t*p^2*x)) (hy : B*(p^2-1)= -(t*p*y))
    (hu : C*(p^3+1)=t*u) (he : A+B=C) : cubeExpr p x y u=0 := by
  apply mul_left_cancel₀ ht
  rw [mul_zero,cubeExpr]
  linear_combination (p+1)*(p^2-p+1)*hx + (p^2-p+1)*hy - (p-1)*hu -
    (p-1)*(p^3+1)*he

lemma cube_digit {p x y u : ℤ} (hx : x ≡ 1 [ZMOD 9]) (hy : y ≡ 1 [ZMOD 9])
    (hu : u ≡ 1 [ZMOD 3]) (he : cubeExpr p x y u=0) : p ≡ 7 [ZMOD 9] := by
  have h1 : cubeExpr p x y u ≡ cubeExpr (p%9) 1 1 (u%9) [ZMOD 9] := by
    have h : p ≡ p%9 [ZMOD 9] := by simp [Int.ModEq]
    have v : u ≡ u%9 [ZMOD 9] := by simp [Int.ModEq]
    have hr : (1:ℤ) ≡ 1 [ZMOD 9] := Int.ModEq.refl _
    exact ((((h.pow 2).mul (h.add hr)).mul hx).add (h.mul hy)).mul
      (((h.pow 2).sub h).add hr) |>.add ((h.sub hr).mul v)
  rw [he] at h1
  have h2 : u%9 ≡ 1 [ZMOD 3] := by
    apply Int.ModEq.trans _ hu
    exact (show u%9 ≡ u [ZMOD 9] by simp [Int.ModEq]).of_dvd (by decide)
  have hh : ∀ a b : Fin 9, (b.val:ℤ) ≡ 1 [ZMOD 3] →
      (0:ℤ) ≡ cubeExpr a.val 1 1 b.val [ZMOD 9] → (a.val:ℤ) = 7 := by decide +kernel
  have h3 := hh ⟨(p%9).toNat,by omega⟩ ⟨(u%9).toNat,by omega⟩
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg p (by decide : (9:ℤ) ≠ 0)),
    Int.toNat_of_nonneg (Int.emod_nonneg u (by decide : (9:ℤ) ≠ 0))] at h3
  exact h3 h2 h1

theorem cofactor_cube_digit {k p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) : p ≡ 7 [MOD 9] := by
  have hp2 : p ≠ 2 := by intro h;subst p;exact cofactor_power_two k 2 he
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨n,hn⟩ := hp.odd_of_ne_two hp2
    omega
  have hp0 := hp.pos
  have ht : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h =>
    cofactor_cubic hp hp3 (by decide : 0 < 3) h he
  have hk : p^2 ≤ 3^k := by
    rw [pow_succ 3 k] at ht
    nlinarith [Nat.mul_le_mul_left (p^2) hp5]
  have ht1 : p^2+1 < 3^(k+1) := by rw [pow_succ];nlinarith
  have hpp : p ≤ p^2 := by nlinarith
  have hpp' : 1 < p^2 := by omega
  obtain ⟨hlt,hinner⟩ := inner_endpoint (r:=1) hp hp3 hp2 he
  change 3^(k+1) < p^3 at hlt
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    pow_one,one_mul] at hinner
  have hg1 : p+1 < 3^(k+1)*p^2 := lt_of_lt_of_le (by omega : p+1 < 3^(k+1))
    (Nat.le_mul_of_pos_right _ (by positivity))
  have hg2 := ht1.trans_le (Nat.le_mul_of_pos_right (3^(k+1)) hp0)
  rw [G_F hp.one_lt hg1,G_F hpp' hg2] at hinner
  obtain ⟨x,hx,ex⟩ := cube_side hp.one_lt (hpp.trans hk) (by positivity : 0 < p^2)
  obtain ⟨y,hy,ey⟩ := cube_side hpp' hk hp0
  obtain ⟨u,hu,eu⟩ := cube_end (M:=p^3) (k:=k) (by omega) (by omega)
  rw [Nat.cast_pow p] at ex ey eu
  have h := cube_digit hx hy hu (cube_identity (p:=(p:ℤ)) (by positivity : (↑(3^(k+1):ℕ):ℤ) ≠ 0)
    ex ey eu hinner)
  exact_mod_cast (show (p:ℤ)%9=7%9 from h)


lemma one_exception {α : Type*} [DecidableEq α] {P Q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ a ∈ S, 0 < z a)
    (hq : 2 ≤ Q) (hs : 9*Q^2 ≤ P) (hi' : |w i| ≤ (mag P (Q-1) : ℤ))
    (hj' : |w j| = (mag P Q : ℤ))
    (hsmall : ∀ a ∈ S, a ≠ i → a ≠ j → z a ≤ Q-2 ∧ |w a| ≤ (mag P (z a) : ℤ)) :
    ∑ a ∈ S, w a ≠ 0 := by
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
  intro he
  rw [← sum_erase_add _ _ hj,← sum_erase_add _ _ (mem_erase.mpr ⟨hne,hi⟩)] at he
  change (∑ a ∈ T,w a) + w i + w j = 0 at he
  have h4 := abs_add_le (∑ a ∈ T,w a) (w i)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg,hj'] at h4
  omega

lemma central_small {D T Q : ℕ} (hq : 2 ≤ Q) (ht : Q ≤ T) (hd : 2*Q ≤ D)
    (hlt : T+1 < D) (hclose : D+3 ≤ T+Q) :
    |G D T| ≤ (mag (D*T) (Q-1) : ℤ) := by
  rw [G_F (by omega) hlt,F,abs_mul]
  simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
  rw [← Nat.choose_symm (by omega : T-1 ≤ D)]
  norm_cast
  apply le_trans _ (Nat.choose_le_choose (Q-1-1) (show D ≤ D*T/(Q-1) by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Q-1)]
    exact Nat.mul_le_mul_left D (by omega)))
  suffices ∀ i : ℕ, D-(T-1) ≤ i → i ≤ Q-1-1 →
      D.choose (D-(T-1)) ≤ D.choose i from this _ (by omega) le_rfl
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ i h ih =>
    intro h'
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem pair_exclude {k M f g u v D T Q : ℕ}
    (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 2 ≤ Q) (ht : Q < T) (hd : 2*Q ≤ D)
    (hbig : |G D T| ≤ (mag (D*T) (Q-1) : ℤ)) (hs : 9*Q^2 ≤ D*T)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x ≤ Q-2) :
    a (3^k*M) ≠ 1 := by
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
  intro he
  have hz := residual (k:=k) hm h3
  rw [he,sub_self] at hz
  refine one_exception M.divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) h1 h2 hn (min_inj (by omega) ht3 h3) ?_ hq hs ?_ ?_ ?_ hz.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change |G (3^(k+1)*g) f| ≤ _
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩
    · rwa [h,h']
    rw [h,h',G_swap,abs_neg];exact hbig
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

theorem near_exclude {k M f g u v D T Q : ℕ}
    (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 2 ≤ Q) (ht : Q < T) (hd : 2*Q ≤ D)
    (hlt : T+1 < D) (hclose : D+3 ≤ T+Q) (hs : 9*Q^2 ≤ D*T)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x ≤ Q-2) :
    a (3^k*M) ≠ 1 := by
  exact pair_exclude hm h3 hf hu hc huq hq ht hd (central_small hq ht.le hd hlt hclose) hs hsmall


lemma near_rest {p X Y A B j m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hA : 0 < A) (_hB : 0 < B) (h : X*Y=p^(j+1+m)) (hx : X ≠ p^(j+1)) (hx' : X ≠ p^j)
    (ht : B*p^m+2*p ≤ A*p^(j+1)) :
    min (A*X) (B*Y) ≤ A*p^j-2 := by
  have hp0 := hp.pos
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp (show X ∣ p^(j+1+m) from ⟨Y,h.symm⟩)
  have hi1 : i ≠ j+1 := fun e => hx (by rw [e])
  have hi2 : i ≠ j := fun e => hx' (by rw [e])
  rcases lt_or_ge i j with hlt|hge
  · apply le_trans (min_le_left _ _)
    have hh := Nat.mul_le_mul_left A (Nat.pow_le_pow_right hp0 hlt)
    rw [pow_succ,← mul_assoc] at hh
    have : 0 < A*p^i := by positivity
    have := Nat.mul_le_mul_left (A*p^i) hp5
    omega
  · apply le_trans (min_le_right _ _)
    have he : Y=p^(j+1+m-i) := by
      apply Nat.mul_left_cancel (by positivity : 0 < p^i)
      rw [h,← pow_add,Nat.add_sub_of_le hi]
    have hh := Nat.mul_le_mul_left B (Nat.pow_le_pow_right hp0 (by omega : j+1+m-i+1 ≤ m))
    rw [pow_succ,← he,← mul_assoc] at hh
    rw [pow_succ,← mul_assoc] at ht
    have hu : (B*Y+2)*p ≤ (A*p^j)*p := by rw [add_mul];omega
    have := (Nat.mul_le_mul_right_iff hp0).mp hu
    omega

lemma near_sizes {Q T p : ℕ} (hp : 5 ≤ p)
    (ht : T+2*p ≤ Q*p) (hc : Q*p+3 ≤ T+Q) :
    2 ≤ Q ∧ Q < T ∧ 2*Q ≤ Q*p ∧ T+1 < Q*p ∧ 9*Q^2 ≤ Q*p*T ∧ Q ≤ T*p := by
  have h := Nat.mul_le_mul_left Q hp
  have ht4 : 4*Q ≤ T := by omega
  exact ⟨by omega,by omega,by omega,by omega,
    by nlinarith [Nat.mul_le_mul h ht4],by nlinarith⟩

theorem near_left {p j m k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : 3^(k+1)*p^m+2*p ≤ p^(j+1)) (hc : p^(j+1)+3 ≤ 3^(k+1)*p^m+p^j) :
    a (3^k*p^(j+1+m)) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := near_sizes (Q:=p^j) (T:=3^(k+1)*p^m) hp5 (by rwa [← pow_succ]) (by rwa [← pow_succ])
  rw [← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he⟩ := hh
  refine near_exclude (by positivity) h3 (pow_add p (j+1) m).symm
    (show p^j*p^(m+1) = p^(j+1+m) by rw [← pow_add, show j+(m+1)=j+1+m by omega])
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by rw [pow_succ p m,← mul_assoc];exact he))
    hq hq' hd hl hc hs ?_
  intro x y heq hx hx'
  have hv := near_rest hp hp5 (by decide : 0 < 1) (by positivity : 0 < 3^(k+1))
    heq hx hx' (by simpa only [one_mul] using ht)
  rwa [one_mul,one_mul,min_comm] at hv

theorem near_right {p j m k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (ht : p^m+2*p ≤ 3^(k+1)*p^(j+1)) (hc : 3^(k+1)*p^(j+1)+3 ≤ p^m+3^(k+1)*p^j) :
    a (3^k*p^(j+1+m)) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := near_sizes (Q:=3^(k+1)*p^j) (T:=p^m) hp5
    (by rwa [mul_assoc,← pow_succ]) (by rwa [mul_assoc,← pow_succ])
  rw [mul_assoc (3^(k+1)) (p^j),← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he⟩ := hh
  refine near_exclude (by positivity) h3
    (show p^m*p^(j+1) = p^(j+1+m) by rw [← pow_add,add_comm])
    (show p^(m+1)*p^j = p^(j+1+m) by rw [← pow_add,show m+1+j=j+1+m by omega])
    (Or.inl ⟨rfl,rfl⟩) (min_eq_left (by rw [pow_succ p m];exact he))
    hq hq' hd hl hc hs ?_
  intro x y heq hx hx'
  have hy : y ≠ p^(j+1) := by
    intro h
    apply hx
    apply Nat.mul_right_cancel (by positivity : 0 < p^(j+1))
    rw [← h,heq,h,← pow_add,add_comm m]
  have hy' : y ≠ p^j := by
    intro h
    apply hx'
    apply Nat.mul_right_cancel (by positivity : 0 < p^j)
    rw [← h,heq,h,← pow_add,show m+1+j=j+1+m by omega]
  have hv := near_rest hp hp5 (by positivity : 0 < 3^(k+1)) (by decide : 0 < 1)
    ((mul_comm y x).trans heq) hy hy' (by simpa only [one_mul] using ht)
  rwa [one_mul] at hv


lemma even_first_excluded {p k s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hs : 2 ≤ s)
    (hv : 3^(k+1)=1+p^s*(p-1)) : a (3^k*p^(2*s)) ≠ 1 := by
  have hp0 := hp.pos
  have he : 3^(k+1)+p^s = 1+p^s*p := by
    rw [hv,add_assoc,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hp0]
  rcases Nat.even_or_odd s with ⟨m,hm⟩|⟨m,hm⟩
  · have h2 : p^2 ≡ 1 [MOD 3] := by
      rcases three_classes hp (by omega) with h|h <;> exact (h.pow 2).trans (by decide)
    have h1 : p^s ≡ 1 [MOD 3] := by
      rw [hm,← two_mul,pow_mul];simpa only [one_pow] using h2.pow m
    have ht := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega : k+1 ≠ 0))
    have hh := (ht.add h1).symm
    rw [he] at hh
    have hv' := hh.trans ((h1.mul_right p).add_left 1)
    have h3 : 3 ∣ p := by rw [Nat.ModEq] at hv';rw [Nat.dvd_iff_mod_eq_zero];omega
    exact ((by omega : p ≠ 3) ((hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm).elim
  have hm0 : 0 < m := by omega
  have hm1 : p ≤ p^m := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm0.ne')
  have hs1 : p ≤ p^s := Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega))
  have he' : 3^(k+1)*p^m+p^(s+m) = p^m+p^(s+m+1) := by
    rw [pow_succ p (s+m),pow_add p s m]
    linear_combination (norm := ring) (p^m)*he
  have hh : p^m+2*p ≤ p^(s+m) := by rw [pow_add];nlinarith
  rw [show 2*s=s+m+1+m by omega]
  exact near_left hp hp5 (by omega) (by omega)

theorem even_bound {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 2 ≤ s)
    (ha : a (3^k*p^(2*s))=1) :
    1+p^s*(2*p-1) ≤ 3^(k+1) := by
  have hp2 : p ≠ 2 := by
    intro h;subst p;exact cofactor_power_two k (2*s-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨v,hv,hv0,_,z,hz⟩ := pure_even_obstruction hp hp3 hp2 (by omega : 0 < s) ha
  have hz2 : 2 ≤ z := by
    by_contra! hn
    interval_cases z
    · rw [mul_zero] at hz;omega
    rw [mul_one] at hz
    exact even_first_excluded hp hp5 hs (by rwa [show p-1=v by omega]) ha
  rw [hv]
  have := Nat.mul_le_mul_left p hz2
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _


lemma near_square_odd {p l s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 0 < l) (ht : 3^l < p^(2*s)) (hd : p^s ∣ 3^l-1) : Odd l := by
  rcases Nat.even_or_odd l with ⟨m,hm⟩|ho
  · have hmo : Odd (3^m) := (by decide : Odd 3).pow
    have hpo : Odd (p^s) := (hp.odd_of_ne_two (by omega)).pow
    have hm1 : 1 < 3^m := one_lt_pow₀ (by decide) (by omega)
    rw [hm,pow_add,mul_comm 2,pow_mul] at ht
    have hlt : 3^m < p^s := by rw [sq] at ht;exact lt_of_not_ge fun h => ht.not_ge (Nat.mul_le_mul h h)
    obtain ⟨v,hv⟩ := hmo
    obtain ⟨w,hw⟩ := hpo
    have hprod : p^s ∣ (3^m-1)*(3^m+1) := by
      rw [hm,pow_add] at hd
      rwa [show (3^m-1)*(3^m+1)=3^m*3^m-1 by
        rw [Nat.sub_mul,one_mul,mul_add,mul_one];omega]
    by_cases h : p ∣ 3^m-1
    · have hn : ¬p ∣ 3^m+1 := by
        intro h'
        have hh := Nat.dvd_sub h' h
        rw [show 3^m+1-(3^m-1)=2 by omega] at hh
        have := Nat.le_of_dvd (by decide : 0 < 2) hh
        omega
      have := Nat.le_of_dvd (by omega : 0 < 3^m-1) (hp.prime.pow_dvd_of_dvd_mul_right s hn hprod)
      omega
    have := Nat.le_of_dvd (by omega : 0 < 3^m+1) (hp.prime.pow_dvd_of_dvd_mul_left s h hprod)
    omega
  exact ho

lemma divisor_square_growth {x d : ℕ} (hx : 9 ≤ x) (hd : 3 ≤ d) :
    ((x-1)*d)^2 < x^d := by
  have hh : d^2 ≤ x^(d-2) := by
    induction d,hd using Nat.le_induction with
    | base => simpa only [show 3-2=1 by decide,pow_one,show (3:ℕ)^2=9 by decide] using hx
    | succ d hd ih =>
      rw [show d+1-2=d-2+1 by omega,pow_succ]
      exact le_trans (by nlinarith : (d+1)^2 ≤ d^2*9) (Nat.mul_le_mul ih hx)
  rw [mul_pow]
  calc
    _ < x^2*d^2 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left (by omega) (by decide)) (by positivity)
    _ ≤ x^2*x^(d-2) := Nat.mul_le_mul_left _ hh
    _ = x^d := by rw [← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ d)]

lemma three_order_near {p l s : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hl : 0 < l) (hs : 0 < s) (ht : 3^l < p^(2*s)) (hd : p^s ∣ 3^l-1) :
    orderOf (3 : ZMod p) = l := by
  let e := orderOf (3 : ZMod p)
  have : Fact p.Prime := ⟨hp⟩
  have h3 : ¬p ∣ 3 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega)
  have hh := near_square_odd hp hp5 hl ht hd
  have hdiv : e ∣ l := by
    have hh' := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 3^l)).mpr
      ((dvd_pow_self p hs.ne').trans hd)
    apply orderOf_dvd_of_pow_eq_one
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh'.symm
  have he0 := Nat.pos_of_dvd_of_pos hdiv hl
  have he1 : 1 < 3^e := one_lt_pow₀ (by decide) he0.ne'
  have he : p ∣ 3^e-1 := by
    apply (Nat.modEq_iff_dvd' he1.le).mp
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact (pow_orderOf_eq_one (3:ZMod p)).symm
  have he2 : 2 ≤ e := by
    by_contra! h
    rw [show e=1 by omega,pow_one] at he
    have := Nat.le_of_dvd (by decide : 0 < 3-1) he
    omega
  obtain ⟨d,hed⟩ := hdiv
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hed;omega)
  by_cases hd1 : d=1
  · rw [hd1,mul_one] at hed;exact hed.symm
  have hd3 : 3 ≤ d := by
    obtain ⟨m,hm⟩ := hh
    by_contra! h
    rw [show d=2 by omega] at hed
    omega
  have hpow := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) he1 he
    (fun h => h3 (hp.dvd_of_dvd_pow h)) hd0.ne'
  rw [one_pow,← pow_mul,← hed] at hpow
  have h1 := (padicValNat_dvd_iff_le (by have := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hl.ne';omega :
    3^l-1 ≠ 0)).mp hd
  rw [hpow,← padicValNat.mul (by omega : 3^e-1 ≠ 0) hd0.ne'] at h1
  have hepos : 0 < 3^e-1 := by omega
  have h2 := (padicValNat_dvd_iff_le (by positivity : (3^e-1)*d ≠ 0)).mpr h1
  have hle := Nat.le_of_dvd (by positivity : 0 < (3^e-1)*d) h2
  have hlt := divisor_square_growth (Nat.pow_le_pow_right (by decide : 0 < 3) he2) hd3
  rw [← pow_mul,← hed] at hlt
  rw [mul_comm 2,pow_mul] at ht
  exact (hlt.not_ge (ht.le.trans (Nat.pow_le_pow_left hle 2))).elim

theorem even_order {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (ha : a (3^k*p^(2*s))=1) :
    Odd (k+1) ∧ orderOf (3 : ZMod p) = k+1 ∧ k+1 ∣ p-1 ∧ p^s ∣ 3^(p-1)-1 := by
  have hp2 : p ≠ 2 := by
    intro h;subst p;exact cofactor_power_two k (2*s-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    omega
  obtain ⟨v,hv,hv0,hvp,_⟩ := pure_even_obstruction hp hp3 hp2 hs ha
  have ht : 3^(k+1) < p^(2*s) := by
    rw [show 2*s=2*s-2+2 by omega] at ha ⊢
    exact (inner_endpoint hp hp3 hp2 ha).1
  have hd : p^s ∣ 3^(k+1)-1 := ⟨v,by omega⟩
  have ho := three_order_near hp hp5 (by omega) hs ht hd
  have h3 : ¬p ∣ 3 := fun h => (by have := Nat.le_of_dvd (by decide : 0 < 3) h;omega)
  have h3' : (3:ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 3 p).mp h3)
  have : Fact p.Prime := ⟨hp⟩
  have hl := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h3')
  rw [ho] at hl
  refine ⟨near_square_odd hp hp5 (by omega) ht hd,ho,hl,?_⟩
  obtain ⟨z,hz⟩ := hl
  have hm := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mpr hd
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 3))).mp
  rw [hz,pow_mul]
  simpa only [one_pow] using hm.pow z


def fermatTest (b : ℕ) : ℕ → Bool
  | 0 => ((3^(b-1)-1) % b^3 != 0)
  | n+1 => fermatTest b n && fermatTest (b+2^n) n

lemma fermatTest_ok {n b p : ℕ} (ht : fermatTest b n = true) (h : b ≤ p)
    (h' : p < b+2^n) : ¬ p^3 ∣ 3^(p-1)-1 := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at h'
    rw [show b=p by omega,fermatTest,bne_iff_ne] at ht
    exact mt Nat.dvd_iff_mod_eq_zero.mp ht
  | succ n ih =>
    rw [fermatTest,Bool.and_eq_true] at ht
    rw [pow_succ] at h'
    rcases lt_or_ge p (b+2^n) with h1|h1
    · exact ih ht.1 h h1
    exact ih ht.2 h1 (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma fermat_checked : fermatTest 5 14 = true := by decide +kernel

theorem even_restriction {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (ha : a (3^k*p^(2*s))=1) :
    3 ≤ s ∧ 16389 ≤ p ∧ p^3 ∣ 3^(p-1)-1 ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+2 ≤ b ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  have hs3 : 3 ≤ s := by
    by_contra! h
    interval_cases s
    · exact cofactor_prime_square hp hp3 k ha
    exact cofactor_fourth hp hp3 k ha
  have hp2 : p ≠ 2 := by
    intro h;subst p;exact cofactor_power_two k (2*s-1) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
    omega
  have hd := (pow_dvd_pow p hs3).trans (even_order hp hp3 hs ha).2.2.2
  have hp' : 16389 ≤ p := by
    by_contra! h
    exact fermatTest_ok fermat_checked hp5 (by omega) hd
  obtain ⟨_,b,m,hb,hb1,hb2⟩ := pure_window hp (by omega) (by omega) ha
  refine ⟨hs3,hp',hd,b,m,hb,?_,hb1,hb2⟩
  by_contra! h
  have h1 := Nat.pow_le_pow_right hp.pos (by omega : b ≤ s+1)
  have h2 := even_bound hp hp3 (by omega) ha
  rw [pow_succ] at h1
  have h3 := Nat.mul_le_mul_left (p^s) (by omega : 3*p ≤ 2*(2*p-1))
  nlinarith


lemma shifted_endpoint {p t s b : ℕ} {c : ℤ} (hp : p.Prime) (ht : 1 < t)
    (hlt : t < p^(b+s)) (hc : ¬(p:ℤ) ∣ c)
    (h : F (p^(b+s)) t ≡ (p:ℤ)^b*c [ZMOD (p:ℤ)^(b+1)]) :
    ∃ v : ℕ, t-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1 := by
  have hp0 := hp.pos
  have hq : (p:ℤ)^b ≠ 0 := by positivity
  obtain ⟨u,hu⟩ := (h.of_dvd (pow_dvd_pow (p:ℤ) (by omega : b ≤ b+1))).dvd_iff.mpr
    (dvd_mul_right _ _)
  rw [hu,pow_succ] at h
  have hut := Int.ModEq.mul_left_cancel' hq h
  let R := (-1:ℤ)^(t-2)*↑((p^(b+s)-1).choose (t-2))
  have hr : R ≡ 1 [ZMOD (p:ℤ)] := alt_choose hp
    (show p^(b+s) ∣ p^(b+s)-1+1 by rw [Nat.sub_add_cancel (by omega : 1 ≤ p^(b+s))]) (by omega)
  have hh : u*(↑(t-1) : ℤ) = (p:ℤ)^s*(-R) := by
    apply mul_left_cancel₀ hq
    rw [← mul_assoc,← hu,F_mul (by omega) ht,Nat.cast_pow,pow_add (p:ℤ)]
    simp only [R,mul_neg,mul_assoc]
  have hpu : ¬ (p:ℤ) ∣ u := fun hd => hc (hut.dvd_iff.mp hd)
  have hd := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left s hpu
    (show (p:ℤ)^s ∣ u*↑(t-1) by rw [hh];exact dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := (show p^s ∣ t-1 by exact_mod_cast hd)
  rw [hv,Nat.cast_mul,Nat.cast_pow,mul_left_comm,mul_comm u _] at hh
  have hv' := mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0) hh
  have hvc := (hut.mul_left (v:ℤ)).symm
  rw [hv'] at hvc
  have hd' := (hvc.trans hr.neg).dvd
  rw [← dvd_neg,neg_sub,sub_neg_eq_add] at hd'
  exact ⟨v,hv,hd'⟩

lemma prime_edge {p t q r : ℕ} (hp : p.Prime) (hq : q.Prime) (ht : 2 < t)
    (htp : t < p) (hqp : q < p) (hr : 2 ≤ r) :
    boundary p r t q ≡ -F (p^r) (t*q) [ZMOD (p:ℤ)^r] := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hq1 := hq.one_lt
  have ht0 : 0 < t := by omega
  have hh : t*q+1 < p^r := by
    have h1 := Nat.mul_le_mul (show t+1 ≤ p by omega) (show q+1 ≤ p by omega)
    have h2 := Nat.pow_le_pow_right hp.pos hr
    nlinarith
  have h1 : t+1 < q*p^r := by nlinarith [Nat.le_mul_of_pos_left (p^r) hq0]
  have h2 : q+1 < t*p^r := by nlinarith [Nat.le_mul_of_pos_left (p^r) ht0]
  have h3 : 2 < t*q*p^r := by nlinarith [Nat.le_mul_of_pos_right (t*q) (by positivity : 0 < p^r)]
  rw [boundary,prime_anti hq (fun f g => G (t*g*p^r) f - G (f*p^r) (t*g)),
    G_unit h3,one_mul,mul_one,G_F (by nlinarith : 1 < t*q) hh,G_F hq1 h2,G_F (by omega : 1 < t) h1]
  have ha := F_mod hp (dvd_mul_left (p^r) t) (by positivity) hq1
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < q-1) (by omega))
  have hb := F_mod hp (dvd_mul_left (p^r) q) (by positivity) (by omega : 1 < t)
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < t-1) (by omega))
  simpa only [sub_zero,zero_sub,add_zero] using (ha.sub hb).add_left (-F (p^r) (t*q))

theorem prime_interior_necessary {k p q s b : ℕ} {c : ℤ}
    (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hs : 0 < s) (hb : 0 < b)
    (hc : ¬(p:ℤ) ∣ c)
    (hi : interior p (b+s-2) (3^(k+1)) q ≡ (p:ℤ)^b*c [ZMOD (p:ℤ)^(b+1)])
    (ha : a (3^k*(q*p^(b+s)))=1) :
    ∃ v : ℕ, 3^(k+1)*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1 := by
  let t : ℕ := 3^(k+1)
  have ht : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have ht' : t < p := htp
  have h3 : ¬3 ∣ q*p^(b+s) := by
    intro h
    rcases Nat.prime_three.dvd_or_dvd h with h|h
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    exact (by omega : p ≠ 3) ((hp.eq_one_or_self_of_dvd 3
      (Nat.prime_three.dvd_of_dvd_pow h)).resolve_left (by decide)).symm
  have hr : b+s-2+2=b+s := by omega
  have hh := split_boundary (k:=k) hp (Nat.coprime_primes hq hp |>.mpr hqp.ne)
    hq.pos (b+s-2) (by rwa [hr])
  rw [hr,ha,sub_self] at hh
  have h0 := prime_edge hp hq ht ht' hqp (by omega : 2 ≤ b+s)
  have h1 := h0.of_dvd (pow_dvd_pow _ (by omega : b+1 ≤ b+s))
  have h2 := h1.symm.neg
  rw [neg_neg,← eq_neg_of_add_eq_zero_left hh.symm] at h2
  have hq0 := hq.pos
  refine shifted_endpoint hp (t:=t*q) (by nlinarith) ?_ hc (h2.trans hi)
  have hpow := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ b+s)
  nlinarith [Nat.mul_lt_mul_of_lt_of_le ht' hqp.le hp.pos]

lemma inner_small_mixed {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v)
    (_hu' : u < p) (hv' : v < p) :
    G (u*p^2) (v*p) ≡ (p:ℤ)^2*u [ZMOD (p:ℤ)^3] := by
  have hp0 := hp.one_lt
  have h1 : 1 < v*p := lt_of_lt_of_le hp0 (Nat.le_mul_of_pos_left _ hv)
  have h2 : v*p+1 < u*p^2 := by
    nlinarith [Nat.mul_le_mul_right p hv',Nat.le_mul_of_pos_left (p^2) hu]
  rw [G_F h1 h2]
  have hh := F_first hp (dvd_mul_left (p^2) u) (by positivity) h1 (dvd_mul_left p v)
    (by nlinarith)
  rw [Nat.cast_mul,Nat.cast_pow,mul_comm (u:ℤ)] at hh
  exact hh

lemma interior_mixed_odd {p q t s : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (ht : 0 < t) (htp : t < p) (hqp : q < p) (hp' : p < t*q) (hs : 0 < s) :
    interior p (2*s-1) t q ≡
      (p:ℤ)^(s+1)*((t:ℤ)*q+↑(t*q/p)+t-q) [ZMOD (p:ℤ)^(s+2)] := by
  have hq0 := hq.pos
  have hh := (inner_small_mixed hp ht hq0 htp hqp).sub (inner_small_mixed hp hq0 ht hqp htp)
  have h1 : inner p 1 t q ≡ (p:ℤ)^2*t-(p:ℤ)^2*q [ZMOD (p:ℤ)^3] := by
    simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      pow_one,G_swap (t*p) (q*p^2),← sub_eq_add_neg]
    exact hh
  have h2 := interior_iter hp ht q 1 (s-1)
  rw [show 1+2*(s-1)=2*s-1 by omega,show 1+2+(s-1)=s+2 by omega] at h2
  apply h2.trans
  rw [interior,prime_anti hq (fun f g => inner p 1 (t*g) f),mul_one]
  have h3 := ((inner_three hp ho hp').add h1).mul_left' (c := (p:ℤ)^(s-1))
  rw [← pow_add,show s-1+3=s+2 by omega] at h3
  convert! h3 using 1
  rw [show s+1=s-1+2 by omega,pow_add]
  push_cast
  ring

theorem prime_mixed_odd {p q k s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hs : 0 < s)
    (he : a (3^k*(q*p^(2*s+1)))=1) :
    let t : ℕ := 3^(k+1)
    let c := (t:ℤ)*q+↑(t*q/p)+t-q
    p < t*q ∧ ((p:ℤ) ∣ c ∨ ∃ v : ℕ, t*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1) := by
  let t : ℕ := 3^(k+1)
  have ht : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have ht' : t < p := htp
  have h3 : ¬3 ∣ q := fun h => hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hlt : p < t*q := by
    rcases lt_trichotomy p (t*q) with h|h|h
    · exact h
    · have h1 := hp.eq_one_or_self_of_dvd t (show t ∣ p by rw [h];exact dvd_mul_right _ _)
      omega
    exact (odd_large_prime hp hs hq.pos h3 h he).elim
  refine ⟨hlt,or_iff_not_imp_left.mpr fun hc => ?_⟩
  have hh := interior_mixed_odd hp (hp.odd_of_ne_two (by omega)) hq (by omega : 0 < t) ht' hqp hlt hs
  exact prime_interior_necessary (b:=s+1) hp hq hq3 htp hqp hs (by omega) hc
    (by rw [show s+1+s-2=2*s-1 by omega];exact hh)
    (by rwa [show s+1+s=2*s+1 by omega])

theorem prime_mixed_even {p q k s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hs : 0 < s)
    (he : a (3^k*(q*p^(2*s)))=1) :
    let t : ℕ := 3^(k+1)
    (p:ℤ) ∣ central t q ∨ ∃ v : ℕ, t*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*central t q+1 := by
  apply or_iff_not_imp_left.mpr
  intro hc
  exact prime_interior_necessary (b:=s) hp hq hq3 htp hqp hs hs hc
    (by rw [← two_mul];exact interior_even hp (by positivity) q hs) (by rwa [← two_mul])


lemma central_prime {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    2*central 3 q = -(q:ℤ)*(q-4)*(q+1) := by
  rw [central,prime_anti hq (fun f g => D (3*g) f - D f (3*g)),mul_one]
  have hq3 := Nat.descFactorial_eq_factorial_mul_choose q 3
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,
    show Nat.factorial 3=6 by decide] at hq3
  have h : ((q:ℤ)-2)*(((q:ℤ)-1)*q)=6*(q.choose 3:ℤ) := by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=2),← Nat.cast_one (R:=ℤ),
      ← Nat.cast_sub (by omega : 2 ≤ q),← Nat.cast_sub (by omega : 1 ≤ q)]
    exact_mod_cast hq3
  simp only [D,Nat.choose_eq_zero_of_lt (by omega : 1 < 3*q),
    Nat.choose_eq_zero_of_lt (by omega : 3 < q),Nat.choose_one_right,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,mul_zero]
  norm_num
  linear_combination h

lemma central_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p) :
    ¬(p:ℤ) ∣ central 3 q := by
  have hpp : q+1 < p := by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
    omega
  intro h
  have hh := dvd_mul_of_dvd_right h 2
  rw [central_prime hq hq5,neg_mul,neg_mul,dvd_neg,← Nat.cast_ofNat (R:=ℤ) (n:=4),
    ← Nat.cast_sub (by omega : 4 ≤ q)] at hh
  have hd : p ∣ q*(q-4)*(q+1) := by exact_mod_cast hh
  rw [hp.dvd_mul,hp.dvd_mul] at hd
  rcases hd with (h|h)|h <;> exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) h

lemma pair_v {p q v s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p)
    (hs : 0 < s) (he : 3*q-1=p^s*v) : v=2 ∧ 3*q=2*p+1 := by
  have hp0 := hp.pos
  have hv : 0 < v := by by_contra! hh;rw [show v=0 by omega,mul_zero] at he;omega
  have hs1 : s=1 := by
    by_contra h
    have h1 := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ s)
    have h2 := Nat.le_mul_of_pos_right (p^s) hv
    nlinarith [show p^s*v+1=3*q by omega]
  rw [hs1,pow_one] at he
  have hv3 : v < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨w,hw⟩ := hq.odd_of_ne_two (by omega)
  interval_cases v <;> simp only [mul_one,mul_comm p 2] at he <;> omega

lemma mixed_even_done {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p)
    (hs : 0 < s) : a (q*p^(2*s)) ≠ 1 := by
  intro he
  have hh := prime_mixed_even (k:=0) hp hq (by omega) (by norm_num;omega) hqp hs (by simpa using he)
  simp only [zero_add,pow_one] at hh
  obtain ⟨v,hv,hd⟩ := hh.resolve_left (central_unit hp hq hq5 hqp)
  obtain ⟨rfl,heq⟩ := pair_v hp hq hq5 hqp hs hv
  rw [Nat.cast_ofNat,central_prime hq hq5] at hd
  have hx : 3*(q:ℤ) ≡ 1 [ZMOD (p:ℤ)] := by
    rw [show 3*(q:ℤ)=2*p+1 by exact_mod_cast heq,Int.modEq_iff_dvd]
    convert! dvd_neg.mpr (dvd_mul_left (p:ℤ) 2) using 1
    ring
  have hy := ((hx.neg.mul (hx.sub (Int.ModEq.refl 12))).mul
    (hx.add (Int.ModEq.refl 3))).add (Int.ModEq.refl 27)
  have hw : (p:ℤ) ∣ 71 := by
    rw [← Int.modEq_zero_iff_dvd]
    apply Int.ModEq.trans (by convert! hy.symm using 1)
    rw [Int.modEq_zero_iff_dvd]
    convert! dvd_mul_of_dvd_right hd 27 using 1
    ring
  have hw' : p ∣ 71 := by exact_mod_cast hw
  have := ((show Nat.Prime 71 by decide).eq_one_or_self_of_dvd p hw').resolve_left hp.ne_one
  omega

lemma odd_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p) (hlt : p < 3*q) :
    ¬(p:ℤ) ∣ 3*q+↑(3*q/p:ℕ)+3-q := by
  intro h
  rw [show (3:ℤ)*q+↑(3*q/p:ℕ)+3-q=2*q+3+↑(3*q/p:ℕ) by ring] at h
  obtain ⟨w,hw⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨n,hn⟩ := hq.odd_of_ne_two (by omega)
  have hd : p ∣ 2*q+3+3*q/p := by exact_mod_cast h
  obtain ⟨m,hm⟩ := hd
  have h1 : (3*q/p=1 ∧ 3*q<2*p) ∨ (3*q/p=2 ∧ 2*p≤3*q) := by
    by_cases hh : 3*q<2*p
    · exact Or.inl ⟨Nat.div_eq_of_lt_le (by omega) (by omega),hh⟩
    exact Or.inr ⟨Nat.div_eq_of_lt_le (by omega) (by omega),by omega⟩
  have hm3 : m < 3 := by
    by_contra! h3
    have := Nat.mul_le_mul_left p h3
    omega
  interval_cases m <;> simp only [mul_zero,mul_one,mul_comm p 2] at hm <;> rcases h1 with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1] at hm <;> omega

lemma mixed_odd_done {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q < p)
    (hs : 0 < s) : a (q*p^(2*s+1)) ≠ 1 := by
  intro he
  have hh := prime_mixed_odd (k:=0) hp hq (by omega) (by norm_num;omega) hqp hs (by simpa using he)
  simp only [zero_add,pow_one,Nat.cast_ofNat] at hh
  obtain ⟨v,hv,hd⟩ := hh.2.resolve_left (odd_unit hp hq hq5 hqp hh.1)
  obtain ⟨rfl,heq⟩ := pair_v hp hq hq5 hqp hs hv
  rw [show 3*q/p=2 by exact Nat.div_eq_of_lt_le (by omega) (by omega)] at hd
  have hd' : p ∣ 4*q+11 := by
    suffices (p:ℤ) ∣ 4*q+11 by exact_mod_cast this
    push_cast at hd
    convert! hd using 1
    ring
  have h37 : p ∣ 37 := by
    have h1 := dvd_mul_of_dvd_right hd' 3
    rw [show 3*(4*q+11)=8*p+37 by omega] at h1
    exact (Nat.dvd_add_right (dvd_mul_left p 8)).mp h1
  have := ((show Nat.Prime 37 by decide).eq_one_or_self_of_dvd p h37).resolve_left hp.ne_one
  rw [show q=25 by omega] at hq
  exact (by decide : ¬Nat.Prime 25) hq

theorem larger_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hqp : q < p) (r : ℕ) :
    a (q*p^r) ≠ 1 := by
  by_cases hq2 : q=2
  · subst q;exact twice_prime_power hp hp3 r
  have hq5 : 5 ≤ q := by
    have := hq.two_le
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two hq2
    omega
  by_cases hr : r < 2
  · interval_cases r
    · simpa using prime_cofactor hq hq3 0
    rw [pow_one];exact semiprime hq hp hq3 hp3 hqp
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul];exact mixed_even_done hp hq hq5 hqp (by omega)
  rw [hs];exact mixed_odd_done hp hq hq5 hqp (by omega)


lemma odd_after {k M f g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (hf : 3 ≤ f) (hg : 0 < g)
    (heq : f*g=M) (hl : 3*f ≤ 2*(3^(k+1)*g)) (he : a (3^k*M)=1) :
    ∃ x y : ℕ, x*y=M ∧ f < x ∧ f < 8*(3^(k+1)*y) := by
  let t := 3^(k+1)
  have ht : 3 ∣ t := dvd_pow_self _ (by omega)
  have h1 : f < t*g := by dsimp [t];omega
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < f) hg heq
    (min_eq_right h1.le) (by rw [← heq];ring) hf hl
  have hh := cross_sign ho ((show Odd 3 by decide).pow) ht h3 hx (by omega : 1 < f) hxy heq hn
  have hx' : t*y < x := hh.resolve_left (fun h => h1.not_gt h.2) |>.2
  have hfx : f < x := by
    by_contra! h
    have hy' := (Nat.mul_le_mul_left_iff (by omega : 0 < f)).mp
      (show f*g ≤ f*y by rw [heq,← hxy];exact Nat.mul_le_mul_right _ h)
    have := Nat.mul_le_mul_left t hy'
    omega
  have h2 := hb.trans_le (min_le_left _ _)
  have h3' := cutoff_bound (l:=3^(k+1)*g) hf
  exact ⟨x,y,hxy,hfx,by dsimp [t] at *;omega⟩

lemma odd_before {k M f g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M) (hf : 1 < f) (hg : 0 < g)
    (heq : f*g=M) (hl : 3*(3^(k+1)*g) ≤ 2*f) (he : a (3^k*M)=1) :
    ∃ x y : ℕ, x*y=M ∧ x < f ∧ 3^(k+1)*g < 8*x := by
  let t := 3^(k+1)
  have ht : 3 ∣ t := dvd_pow_self _ (by omega)
  have ht3 : 3 ≤ t := Nat.le_of_dvd (by dsimp [t];positivity) ht
  have hd := ht3.trans (Nat.le_mul_of_pos_right t hg)
  have h1 : t*g < f := by change 3*(t*g) ≤ 2*f at hl;omega
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he hf hg heq
    (min_eq_left h1.le) (by rw [← heq];ring) hd hl
  have hh := cross_sign ho ((show Odd 3 by decide).pow) ht h3 hx hf hxy heq hn
  have hx' : x < t*y := hh.resolve_right (fun h => h1.not_gt h.1) |>.1
  have hfx : x < f := by
    by_contra! h
    have hy' := (Nat.mul_le_mul_left_iff (by omega : 0 < f)).mp
      (show f*y ≤ f*g by rw [heq,← hxy];exact Nat.mul_le_mul_right _ h)
    have := Nat.mul_le_mul_left t hy'
    omega
  have h2 := hb.trans_le (min_le_right _ _)
  have h3' := cutoff_bound (l:=f) hd
  exact ⟨x,y,hxy,hfx,by dsimp [t] at *;omega⟩

lemma before_qpow {p q x y r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (heq : x*y=q*p^r) (hx : x < q*p^s) : x ≤ p^s := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  rcases hq.dvd_or_dvd (show q ∣ x*y by rw [heq];exact dvd_mul_right _ _) with hd|hd
  · obtain ⟨z,rfl⟩ := hd
    rw [mul_assoc] at heq
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show z ∣ p^r from ⟨y,(Nat.mul_left_cancel hq0 heq).symm⟩)
    have hi : i < s := by
      by_contra! hh
      exact hx.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 hh))
    exact (Nat.mul_le_mul_right _ hqp.le).trans
      (by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 hi)
  · obtain ⟨z,rfl⟩ := hd
    rw [mul_left_comm] at heq
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
      (show x ∣ p^r from ⟨z,(Nat.mul_left_cancel hq0 heq).symm⟩)
    by_cases h : i ≤ s
    · exact Nat.pow_le_pow_right hp0 h
    have hh := Nat.pow_le_pow_right hp0 (by omega : s+1 ≤ i)
    rw [pow_succ'] at hh
    exact (hx.not_ge ((Nat.mul_le_mul_right _ hqp.le).trans hh)).elim

lemma odd_two_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q < p) (r : ℕ) : Odd (q*p^r) ∧ ¬3 ∣ q*p^r := by
  refine ⟨(hq.odd_of_ne_two (by omega)).mul ((hp.odd_of_ne_two (by omega)).pow),?_⟩
  intro h
  rcases Nat.prime_three.dvd_or_dvd h with h|h
  · have := (hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide);omega
  have := (hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).resolve_left (by decide)
  omega

theorem mixed_even_gap {k q p : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (ht : 8 ≤ 3^(k+1)) (hu : 3*3^(k+1) ≤ 2*q) (s : ℕ) :
    a (3^k*(q*p^(2*s))) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  obtain ⟨ho,h3⟩ := odd_two_prime hp hq (by omega) hqp (2*s)
  have hh : q*p^s*p^s=q*p^(2*s) := by rw [mul_assoc,← pow_add,two_mul]
  have hf : 1 < q*p^s := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  intro he
  obtain ⟨x,y,hxy,hx,hlt⟩ := odd_before ho h3 hf (by positivity) hh
    (by nlinarith [Nat.mul_le_mul_right (p^s) hu]) he
  have h := before_qpow hp hq hqp hxy hx
  have := Nat.mul_le_mul_right (p^s) ht
  omega

lemma mixed_odd_gap {k q p s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q < p) (ht : 8*3^(k+1) ≤ p) (hu : 3*p ≤ 2*(3^(k+1)*q)) :
    a (3^k*(q*p^(2*s+1))) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  obtain ⟨ho,h3⟩ := odd_two_prime hp hq hq5 hqp (2*s+1)
  have hh : p^(s+1)*(q*p^s)=q*p^(2*s+1) := by
    rw [mul_left_comm,← pow_add,show s+1+s=2*s+1 by omega]
  have hf : 3 ≤ p^(s+1) := le_trans (by omega : 3 ≤ p)
    (Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega)))
  intro he
  obtain ⟨x,y,hxy,hx,hlt⟩ := odd_after ho h3 hf (by positivity) hh
    (by rw [pow_succ];nlinarith [Nat.mul_le_mul_right (p^s) hu]) he
  have hy : y < q*p^s := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_lt_of_le hx h (lt_of_lt_of_le (by positivity : 0 < q*p^s) h)).ne (hh.trans hxy.symm)
  have h := before_qpow hp hq hqp ((mul_comm y x).trans hxy) hy
  rw [pow_succ,mul_comm (p^s),← mul_assoc] at hlt
  exact hlt.not_ge (Nat.mul_le_mul ht h)

lemma narrow_even_not_dvd {p n : ℕ} (hp : Odd p) (hn : Even n) (h1 : 0 < n)
    (h2 : n < 2*p) : ¬p ∣ n := by
  rintro ⟨w,rfl⟩
  have hw : w < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases w
  · rw [mul_zero] at h1;omega
  rw [mul_one] at hn
  exact Nat.not_even_iff_odd.mpr hp hn

theorem mixed_odd_large {k q p s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q < p) (ht : 8*3^(k+1) ≤ p) (hs : 0 < s) :
    a (3^k*(q*p^(2*s+1))) ≠ 1 := by
  let t : ℕ := 3^(k+1)
  have hto : Odd t := (show Odd 3 by decide).pow
  have hpo := hp.odd_of_ne_two (by omega)
  have hqo := hq.odd_of_ne_two (by omega)
  have hto' := hto.mul hqo
  change 8*t ≤ p at ht
  have htp : t < p := by have := hto.pos;omega
  intro he
  have hh := prime_mixed_odd hp hq (by omega) htp hqp hs he
  have hx : 2*(t*q) < 3*p :=
    lt_of_not_ge (fun hu => mixed_odd_gap hp hq hq5 hqp ht hu he)
  have h1 : p < t*q := hh.1
  have h2 : t*q/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h3 : Even (t*q-1) := by obtain ⟨n,hn⟩ := hto';exact ⟨n,by omega⟩
  rcases hh.2 with hd|⟨v,hv,_⟩
  · change (p:ℤ) ∣ (t:ℤ)*q+↑(t*q/p)+t-q at hd
    rw [h2] at hd
    have hqle : q ≤ t*q+1+t := by omega
    have h4 : p ∣ t*q+1+t-q := by
      rw [← Int.natCast_dvd_natCast, Nat.cast_sub hqle,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
      exact hd
    apply narrow_even_not_dvd hpo _ (by omega) (by omega) h4
    obtain ⟨u,hu⟩ := hto
    obtain ⟨w,hw⟩ := hqo
    obtain ⟨z,hz⟩ := hto'
    exact ⟨z+u+1-w,by omega⟩
  have hd : p ∣ t*q-1 := (dvd_pow_self p hs.ne').trans ⟨v,hv⟩
  exact narrow_even_not_dvd hpo h3 (by omega) (by omega) hd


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

lemma thirteen_weight {x : ℕ} (hx : 13 ≤ x) :
    2*(143*x).choose (9*x-1) < (99*x).choose (13*x-1) :=
  weighted_pair (l:=2^55) (u:=2^49) hx (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)


lemma scale_opposition {k p q s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hqp : q < p) (hl : 3*p ≤ 2*(3^(k+1)*q))
    (hs : 9*3^(k+1) ≤ q*p)
    (hc : 2*(q*p*p^s).choose (3^(k+1)*p^s-1) <
      (3^(k+1)*q*p^s).choose (p*p^s-1)) :
    a (3^k*(q*p^(2*s+1))) ≠ 1 := by
  let t : ℕ := 3^(k+1)
  let X := p^s
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hX : 0 < X := by unfold X;positivity
  have ht : 0 < t := by unfold t;positivity
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  obtain ⟨ho,h3⟩ := odd_two_prime hp hq hq5 hqp (2*s+1)
  have hh : p^(s+1)*(q*X)=q*p^(2*s+1) := by
    rw [mul_left_comm,← pow_add,show s+1+s=2*s+1 by omega]
  have hd : 3 ≤ p^(s+1) := le_trans (by omega : 3 ≤ p)
    (Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega)))
  have hbig : 3*p^(s+1) ≤ 2*(t*(q*X)) := by
    change 3*p ≤ 2*(t*q) at hl
    rw [pow_succ',← mul_assoc t q X,← mul_assoc,← mul_assoc 2]
    exact Nat.mul_le_mul_right _ hl
  let P := p^(s+1)*(t*(q*X))
  have heP : P=t*X*(q*p*X) := by unfold P X;rw [pow_succ];ring
  have hS : 9*(t*X)^2 ≤ P := by
    rw [heP,sq]
    change 9*t ≤ q*p at hs
    nlinarith only [Nat.mul_le_mul_right (t*X*X) hs]
  have hC : 2*mag P (t*X) < mag P (p^(s+1)) := by
    rw [mag_prod (by positivity : 0 < t*X) heP,mag_prod (by positivity : 0 < p^(s+1)) rfl,
      pow_succ' p s,← mul_assoc t q X]
    exact hc
  have hsum : ∑ i ∈ Ico 1 (t*X+1),mag P i < mag P (p^(s+1)) := by
    rw [sum_Ico_succ_top (show 1 ≤ t*X from Nat.mul_pos ht hX)]
    have := mag_total (by positivity) hS
    exact lt_trans (Nat.add_lt_add_right this _ ) (by rw [← two_mul];exact hC)
  intro he
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists h3 he (by omega : 1 < p^(s+1))
    (by positivity) hh (min_eq_right (by change p^(s+1) ≤ t*(q*X);omega))
    (by change t*(q*p^(2*s+1))=P;unfold P;rw [← hh];ring) hd hbig hS hsum
  have hsg := cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx
    (by omega : 1 < p^(s+1)) hxy hh hn
  have hx' : t*y < x := (hsg.resolve_left (fun h => by have hlt : t*(q*X) < p^(s+1) := h.2;omega)).2
  have hy' : X < y := (Nat.mul_lt_mul_left ht).mp (hb.trans_le (min_le_left _ _))
  have hp' : p^(s+1)<x := by
    by_contra! h
    have hQ := (Nat.mul_le_mul_left_iff (by positivity : 0 < p^(s+1))).mp
      (show p^(s+1)*(q*X) ≤ p^(s+1)*y by rw [hh,← hxy];exact Nat.mul_le_mul_right _ h)
    have := Nat.mul_le_mul_left t hQ
    omega
  have hyq : y < q*p^s := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_lt_of_le hp' h hy).ne (hh.trans hxy.symm)
  exact hy'.not_ge (before_qpow hp hq hqp ((mul_comm y x).trans hxy) hyq)

lemma thirteen_eleven {s : ℕ} (hs : 0 < s) :
    a (3^1*(11*13^(2*s+1))) ≠ 1 :=
  scale_opposition (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (thirteen_weight (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hs.ne')))


lemma inner_prime_sum {q : ℕ} (hq : q.Prime) (t p r : ℕ) :
    interior p r t q = inner p r (t*q) 1 + inner p r t q := by
  rw [interior,prime_anti hq (fun f g => inner p r (t*g) f),mul_one]

def NineCase (p q : ℕ) : Prop :=
  (p=13 ∧ (q=2 ∨ q=5)) ∨ (p=17 ∧ (q=5 ∨ q=7 ∨ q=11 ∨ q=13))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
lemma nine_seed {p q : ℕ} (h : NineCase p q) :
    ¬(p:ℤ)^5 ∣ interior p 3 9 q := by
  have hq : q.Prime := by
    rcases h with ⟨_,(rfl|rfl)⟩|⟨_,(rfl|rfl|rfl|rfl)⟩ <;> decide
  rw [inner_prime_sum hq]
  rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;>
    simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma nine_small {p q : ℕ} (h : NineCase p q) : a (3^1*(q*p^3)) ≠ 1 := by
  have hc : 3*(3^1*(q*p^3)) ≤ 760^2 := by
    rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide
  have hn : 0 < 3^1*(q*p^3) := by
    rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide
  rw [coefficient_eq hn hc]
  rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide +kernel

lemma prime_persist {k p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (htp : 3^(k+1) < p) (hqp : q < p) (hd : ¬p ∣ 3^(k+1)*q-1)
    (hn : ¬(p:ℤ)^(r+2) ∣ interior p r (3^(k+1)) q) (i : ℕ) :
    a (3^k*(q*p^(r+2*i+2))) ≠ 1 := by
  let t : ℕ := 3^(k+1)
  have ht : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have ht' : t < p := htp
  have h3 : ¬3 ∣ q*p^(r+2*i+2) := by
    intro h
    rcases Nat.prime_three.dvd_or_dvd h with h|h
    · exact hq3 ((hq.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    exact (by omega : p ≠ 3) ((hp.eq_one_or_self_of_dvd 3
      (Nat.prime_three.dvd_of_dvd_pow h)).resolve_left (by decide)).symm
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hh := split_boundary (k:=k) hp ((Nat.coprime_primes hq hp).mpr hqp.ne)
    hq.pos (r+2*i) h3
  have h1 := prime_edge hp hq ht ht' hqp (by omega : 2 ≤ r+2*i+2)
  have h2 := F_mod hp (dvd_refl (p^(r+2*i+2))) (by positivity) (by nlinarith : 1 < t*q) hd
  have h3' := (h1.trans h2.neg)
  rw [neg_zero,Int.modEq_zero_iff_dvd] at h3'
  intro he
  rw [he,sub_self] at hh
  apply interior_persist hp (by positivity) q le_rfl hn i
  rw [eq_neg_of_add_eq_zero_left hh.symm,dvd_neg]
  exact (pow_dvd_pow _ (by omega : r+2+i ≤ r+2*i+2)).trans h3'

lemma nine_later {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (h : NineCase p q) (hs : 0 < s) :
    a (3^1*(q*p^(2*s+1))) ≠ 1 := by
  by_cases h1 : s=1
  · rw [h1];exact nine_small h
  have hu : q ≠ 3 ∧ 9 < p ∧ q < p ∧ ¬ p ∣ 9*q-1 := by
    rcases h with ⟨rfl,(rfl|rfl)⟩|⟨rfl,(rfl|rfl|rfl|rfl)⟩ <;> decide
  rw [show 2*s+1=3+2*(s-2)+2 by omega]
  exact prime_persist (k:=1) hp hq hu.1 hu.2.1 hu.2.2.1 hu.2.2.2 (nine_seed h) (s-2)

lemma nine_seven {p q : ℕ} (h0 : (p=7 ∧ (q=2 ∨ q=5)) ∨ (p=5 ∧ q=2)) (r : ℕ) (hr : 2 ≤ r) : a (3^1*(q*p^r)) ≠ 1 := by
  have h1 : ¬(p:ℤ)^2 ∣ interior p 0 9 q ∧ ¬(p:ℤ)^3 ∣ interior p 1 9 q := by
    have hq : q.Prime := by rcases h0 with ⟨_,(rfl|rfl)⟩|⟨_,rfl⟩ <;> decide
    rw [inner_prime_sum hq,inner_prime_sum hq]
    rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;>
      simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel
  have h2 : p.Prime ∧ p ≠ 3 ∧ q.Coprime p ∧ 0 < q ∧ ¬3 ∣ q ∧ 9*q ≤ p^2 := by
    rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨hp,hp3,hc,hq,hq3,hle⟩ := h2
  by_cases h : r < 4
  · have hp0 := hp.pos
    rw [coefficient_eq (b:=125) (by positivity)
      (by interval_cases r <;> rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;> decide)]
    interval_cases r <;> rcases h0 with ⟨rfl,(rfl|rfl)⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rcases Nat.even_or_odd r with ⟨i,hi⟩|⟨i,hi⟩
  · rw [show r=0+2*(i-1)+2 by omega]
    exact mixed_later (k:=1) (r:=0) (b:=2) (m:=1) hp hp3 hc hq hq3 hle
      (by decide) (by decide) h1.1 (i-1) (by omega)
  rw [show r=1+2*(i-1)+2 by omega]
  exact mixed_later (k:=1) (r:=1) (b:=2) (m:=2) hp hp3 hc hq hq3 hle
    (by decide) (by decide) h1.2 (i-1) (by omega)


lemma unique_factor_digit {p q s : ℕ} (hp : 9 < p) (hq : 1 < q) (hqp : q < p)
    {c : ℤ} (h : ∃ v : ℕ, 9*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*c+1) (hs : 0 < s) :
    p ≤ 9*q-1 ∧ p ∣ 9*q-1 ∧ (p:ℤ) ∣ (↑((9*q-1)/p : ℕ))*c+1 := by
  obtain ⟨v,hv,hd⟩ := h
  have hd' : p^s ∣ 9*q-1 := ⟨v,hv⟩
  have h1 := Nat.le_of_dvd (by omega : 0 < 9*q-1) hd'
  have hs1 : s=1 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ s)
    have hlt : p^2 < 9*q := by omega
    nlinarith
  rw [hs1,pow_one] at hv hd' h1
  exact ⟨h1,hd',by rwa [hv,Nat.mul_div_cancel_left _ (by omega)]⟩

lemma nine_central {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3) (hu : q < 14) :
    central 9 q = (if q=2 then -54 else if q=5 then 675 else if q=7 then 315
      else if q=11 then -396 else -6318) := by
  interval_cases q <;> first | contradiction | norm_num at hq
  all_goals decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma nine_even_test : ∀ p : Fin 117, ∀ q : Fin 14,
    let P := p.val
    let Q := q.val
    let c : ℤ := if Q=2 then -54 else if Q=5 then 675 else if Q=7 then 315
      else if Q=11 then -396 else -6318
    9 < P → P.Prime → Q.Prime → Q ≠ 3 → Q < P →
      ¬(P:ℤ) ∣ c ∧ (P ∣ 9*Q-1 → ¬ (P:ℤ) ∣ ↑((9*Q-1)/P:ℕ)*c+1) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
lemma nine_odd_test : ∀ p : Fin 72, ∀ q : Fin 72,
    let P := p.val
    let Q := q.val
    let c : ℤ := (9:ℤ)*Q+↑(9*Q/P:ℕ)+9-Q
    9 < P → P.Prime → Q.Prime → Q ≠ 3 → Q < P → P < 9*Q →
    ((P:ℤ) ∣ c ∨ P ∣ 9*Q-1 ∧ (P:ℤ) ∣ ↑((9*Q-1)/P:ℕ)*c+1) →
      (P=13 ∧ Q=11) ∨ (P=13 ∧ (Q=2 ∨ Q=5)) ∨ (P=17 ∧ (Q=5 ∨ Q=7 ∨ Q=11 ∨ Q=13)) :=
  by decide +kernel

lemma nine_even {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hqp : q < p) (hp9 : 9 < p) (hs : 0 < s) :
    a (3^1*(q*p^(2*s))) ≠ 1 := by
  by_cases hu : 14 ≤ q
  · exact mixed_even_gap hp hq hqp (by decide) (by norm_num;omega) _
  intro he
  have h := prime_mixed_even hp hq hq3 (by norm_num;omega) hqp hs he
  change (p:ℤ) ∣ central 9 q ∨ ∃ v : ℕ, 9*q-1=p^s*v ∧ (p:ℤ) ∣ (v:ℤ)*central 9 q+1 at h
  rw [nine_central hq hq3 (by omega)] at h
  by_cases hh : p < 117
  · have hv := nine_even_test ⟨p,hh⟩ ⟨q,by omega⟩ hp9 hp hq hq3 hqp
    obtain ⟨_,h1,h2⟩ := unique_factor_digit hp9 hq.one_lt hqp (h.resolve_left hv.1) hs
    exact hv.2 h1 h2
  rcases h with h|h
  · have hn : p ∣ 2^2*3^5*5^2*7*11*13 := by
      apply Int.natCast_dvd_natCast.mp
      apply h.trans
      split_ifs <;> decide
    have hv : ∀ n : ℕ, 0 < n → n ≤ 13 → ¬p ∣ n := fun n hn hl =>
      Nat.not_dvd_of_pos_of_lt hn (by omega)
    simp only [hp.dvd_mul] at hn
    have h2 := hv 2 (by decide) (by decide)
    have h3 := hv 3 (by decide) (by decide)
    have h5 := hv 5 (by decide) (by decide)
    have h7 := hv 7 (by decide) (by decide)
    have h11 := hv 11 (by decide) (by decide)
    have h13 := hv 13 (by decide) (by decide)
    rcases hn with (((((h|h)|h)|h)|h)|h)
    · exact h2 (hp.dvd_of_dvd_pow h)
    · exact h3 (hp.dvd_of_dvd_pow h)
    · exact h5 (hp.dvd_of_dvd_pow h)
    all_goals contradiction
  have := (unique_factor_digit hp9 hq.one_lt hqp h hs).1
  omega

lemma nine_odd {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (hqp : q < p) (hp9 : 9 < p) (hs : 0 < s) :
    a (3^1*(q*p^(2*s+1))) ≠ 1 := by
  intro he
  have h := prime_mixed_odd hp hq hq3 (by norm_num;omega) hqp hs he
  norm_num only [Nat.reduceAdd,Nat.reducePow,Nat.cast_ofNat] at h
  have hu : p < 72 := by
    by_contra! hn
    have hq5 : 5 ≤ q := by
      have := h.1
      have := hq.two_le
      omega
    exact mixed_odd_large hp hq hq5 hqp hn hs he
  have hv := nine_odd_test ⟨p,hu⟩ ⟨q,by omega⟩ hp9 hp hq hq3 hqp h.1
  have hh := hv (h.2.imp_right fun hh => (unique_factor_digit hp9 hq.one_lt hqp hh hs).2)
  rcases hh with ⟨rfl,rfl⟩|h'
  · exact thirteen_eleven hs he
  exact nine_later hp hq h' hs he

theorem nine_larger_power {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hqp : q < p) (hr : 2 ≤ r) :
    a (3*(q*p^r)) ≠ 1 := by
  by_cases hp9 : 9 < p
  · rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
    · rw [hs,← two_mul];exact nine_even hp hq hq3 hqp hp9 (by omega)
    rw [hs];exact nine_odd hp hq hq3 hqp hp9 (by omega)
  have hq' := hq.two_le
  have hp' : p=5 ∨ p=7 := by interval_cases p <;> first | omega | norm_num at hp
  have hqu : q < 7 := by omega
  have hq'' : q=2 ∨ q=5 := by interval_cases q <;> first | omega | norm_num at hq
  exact nine_seven (by omega) r hr


lemma odd_top {p s u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u)
    (h : p < u) (h' : u < 2*p) (hs : 0 < s) :
    (∑ j ∈ range (2*s+1+1), G (u*p^(2*s+1-j)) (1*p^j)) ≡
      ((u:ℤ)+1)*(p:ℤ)^(s+1) [ZMOD (p:ℤ)^(s+2)] := by
  have h3 : 3 ≤ p := by obtain ⟨w,hw⟩ := ho;have := hp.two_le;omega
  have hd : ¬p ∣ u-1 := by
    refine narrow_even_not_dvd ho ?_ (by omega) (by omega)
    obtain ⟨w,hw⟩ := hu
    exact ⟨w,by omega⟩
  have hlt : u+1 < p^(2*s+1) := by
    have := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 2*s+1)
    nlinarith
  have h1 := (F_mod hp (dvd_refl (p^(2*s+1))) (by omega) (by omega : 1 < u) hd).of_dvd
    (pow_dvd_pow _ (by omega : s+2 ≤ 2*s+1))
  have h2 := inner_odd_digit hp ho h hs
  have h4 : u/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h4,Nat.cast_one,mul_comm ((p:ℤ)^(s+1))] at h2
  have he := split_inner p (2*s-1) u 1
  rw [show 2*s-1+2=2*s+1 by omega] at he
  rw [he,G_unit (by nlinarith : 2 < u*p^(2*s+1)),one_mul,
    G_swap u,G_F (by omega : 1 < u) hlt,add_zero,← sub_eq_add_neg]
  simpa only [sub_zero] using h2.sub h1

theorem odd_sigma {p k L s : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hL : 1 < L) (ho : Odd L) (h3 : ¬3 ∣ L)
    (hl : p < 3^(k+1)*L) (hu : 3^(k+1)*L < 2*p) :
    a (3^k*(L*p^(2*s+1))) - 1 ≡
      (((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f))+2) * (p : ℤ)^(s+1)
        [ZMOD (p:ℤ)^(s+2)] := by
  let t : ℕ := 3^(k+1)
  have ht : 3 ≤ t := by unfold t;rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  change p < t*L at hl
  change t*L < 2*p at hu
  have hLp : L < p := by nlinarith
  have hp3 : 3 < p := by
    have hL5 : 5 ≤ L := by
      obtain ⟨a,ha⟩ := ho
      omega
    omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) hp3.ne
  have hc : ¬3 ∣ L*p^(2*s+1) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hcop : L.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hLp)).symm
  have hp0 := hp.pos
  rw [residual (by positivity) hc,sum_prime_factor hp hcop _ (fun f g => G (t*g) f)]
  have hh : (∑ z ∈ L.divisorsAntidiagonal, ∑ j ∈ range (2*s+1+1),
      G (t*(z.2*p^(2*s+1-j))) (z.1*p^j)) ≡
      ∑ z ∈ L.divisorsAntidiagonal, (↑(t*z.2) - (↑z.1:ℤ) + (if z.1=1 then 2 else 0)) *
        (p:ℤ)^(s+1) [ZMOD (p:ℤ)^(s+2)] := by
    apply Int.ModEq.sum
    intro z hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have hf := Nat.fst_mem_divisors_of_mem_antidiagonal hz
    have hf0 := Nat.pos_of_mem_divisors hf
    have hg0 := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have hfL := Nat.le_of_dvd (by omega : 0 < L) (Nat.mem_divisors.mp hf).1
    simp_rw [← mul_assoc t]
    split
    next h =>
      rw [h,one_mul] at he
      rw [h,he,Nat.cast_one,show (↑(t*L):ℤ)-1+2=↑(t*L)+1 by ring]
      exact odd_top hp (hp.odd_of_ne_two (by omega)) (((show Odd 3 by decide).pow).mul ho) hl hu hs
    next h =>
      have htg : t*z.2 < p := by
        have h2 : 2*z.2 ≤ L := by rw [← he];exact Nat.mul_le_mul_right _ (by omega)
        nlinarith [Nat.mul_le_mul_left t h2]
      rw [add_zero]
      exact odd_block hp (Nat.mul_pos (by omega) hg0) htg hf0 (by omega) hs
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,Nat.sum_divisorsAntidiagonal' (fun _ g => (↑(t*g) : ℤ)),
    Nat.sum_divisorsAntidiagonal (fun f _ => (↑f : ℤ)),
    Nat.sum_divisorsAntidiagonal (fun f _ => if f=1 then (2:ℤ) else 0),
    sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩)] at hh
  simpa only [Nat.cast_mul,Nat.cast_sum,← mul_sum,sub_mul,one_mul,t] using hh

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

theorem mixed_after {p L k s : ℕ} (hp : p.Prime) (hL : 1 < L) (hl : L < p)
    (ho : Odd L) (h3 : ¬3 ∣ L) (ht : 8*3^(k+1)*(L/L.minFac) ≤ p)
    (hu : 3*p ≤ 2*(3^(k+1)*L)) :
    a (3^k*(L*p^(2*s+1))) ≠ 1 := by
  have hp0 := hp.pos
  have hL0 : 0 < L := by omega
  have hp5 : 5 ≤ p := by obtain ⟨v,hv⟩ := ho;omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  have hc : ¬3 ∣ L*p^(2*s+1) :=
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))
  have hh : p^(s+1)*(L*p^s)=L*p^(2*s+1) := by
    rw [mul_left_comm,← pow_add,show s+1+s=2*s+1 by omega]
  have hf : 3 ≤ p^(s+1) := le_trans (by omega : 3 ≤ p)
    (Nat.le_of_dvd (by positivity) (dvd_pow_self _ (by omega)))
  intro he
  obtain ⟨x,y,hxy,hx,hlt⟩ := odd_after (ho.mul (hp.odd_of_ne_two (by omega)).pow) hc hf
    (by positivity) hh (by rw [pow_succ];nlinarith [Nat.mul_le_mul_right (p^s) hu]) he
  have hy : y < L*p^s := by
    by_contra! h
    exact (Nat.mul_lt_mul_of_lt_of_le hx h (lt_of_lt_of_le (by positivity : 0 < L*p^s) h)).ne (hh.trans hxy.symm)
  have h := before_general hp hL hl (show y ∣ L*p^(2*s+1) by rw [← hxy]; exact dvd_mul_left _ _) hy
  rw [pow_succ,mul_comm (p^s),← mul_assoc] at hlt
  apply hlt.not_ge
  apply (Nat.mul_le_mul_left _ h).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ht

theorem sigma_restriction {p L k s : ℕ} (hp : p.Prime) (hs : 0 < s)
    (hL : 1 < L) (hl : L < p) (ho : Odd L) (h3 : ¬3 ∣ L)
    (ht : 8*3^(k+1)*(L/L.minFac) ≤ p) (he : a (3^k*(L*p^(2*s+1)))=1) :
    2*(3^(k+1)*L) < 3*p ∧
      2*p ∣ (3^(k+1)-1)*(∑ f ∈ L.divisors, f)+2 := by
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have hu : 2*(3^(k+1)*L) < 3*p := lt_of_not_ge fun h => mixed_after hp hL hl ho h3 ht h he
  have hp5 : 5 ≤ p := by obtain ⟨v,hv⟩ := ho;omega
  have hh : p < 3^(k+1)*L := by
    rcases lt_trichotomy p (3^(k+1)*L) with h|h|h
    · exact h
    · have h1 := hp.eq_one_or_self_of_dvd 3 (by rw [h];exact dvd_mul_of_dvd_left ht3 _)
      omega
    exact (odd_large_prime hp hs (by omega) h3 h he).elim
  refine ⟨hu,?_⟩
  have ht0 := pow_pos (by decide : 0 < 3) (k+1)
  have h1 := odd_sigma hp hs hL ho h3 hh (by omega)
  rw [he,sub_self] at h1
  have hv := Int.modEq_zero_iff_dvd.mp h1.symm
  rw [pow_succ' (p:ℤ) (s+1),mul_dvd_mul_iff_right (by positivity : (p:ℤ)^(s+1) ≠ 0),
    ← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ 3^(k+1))] at hv
  have hc : Nat.Coprime 2 p := Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))
  apply hc.mul_dvd_of_dvd_of_dvd
  · apply dvd_add _ (dvd_refl _)
    apply dvd_mul_of_dvd_left
    obtain ⟨v,hv⟩ := (show Odd 3 by decide).pow (n:=k+1)
    exact ⟨v,by omega⟩
  exact_mod_cast hv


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

lemma bin_size_lower {p t h x : ℕ} (hx : p^2 ≤ x) (hp : 256 ≤ p) (ht : t < (x*p))
    (hh : h+t=(x*p)+1) (he : (t*p).choose (x-1) ≤ 2*(x*p).choose h) :
    2*x < h := by
  by_contra! hn
  have hp2 : 256 ≤ x := by nlinarith
  have hp3 : 256*x ≤ (x*p) := by nlinarith [Nat.mul_le_mul_right x hp]
  have hp4 : 256*(x*p) ≤ (x*p^2) := by nlinarith [Nat.mul_le_mul_right ((x*p)) hp]
  have hu := bin_upper_nat (n:=(x*p)) (a:=136*p) (b:=100) (by omega : 0 < 2*x)
    (by exact le_of_eq (by ring))
  have hl := bin_lower_nat (a:=195*p^2) (b:=100) (k:=x) (n:=t*p) (by
    have ht' : (x*p^2) ≤ t*p+2*(x*p) := by nlinarith [Nat.mul_le_mul_right p (show (x*p) ≤ t+2*x by omega)]
    nlinarith [Nat.sub_add_cancel (show x ≤ t*p+1 by omega)])
  have hs := choose_prev_lower (n:=t*p) (c:=p^2) (by omega : 0 < x) (by
    nlinarith [Nat.mul_le_mul_right p (show (x*p) ≤ t+2*x by omega)]) (by
      have h4 : t*p ≤ (x*p^2) := by nlinarith [Nat.mul_le_mul_right p ht.le]
      rw [show p^2*x=(x*p^2) by ring]
      omega)
  have hm := he.trans (Nat.mul_le_mul_left 2 (bin_monotone_half hn (by omega)))
  have hu' := Nat.mul_le_mul_left (100^(2*x)) hm
  rw [mul_left_comm] at hu'
  replace hu' := hu'.trans (Nat.mul_le_mul_left _ hu)
  have hv := exp_poly (a:=18496) (b:=19500) (c:=2) (k:=1) (by decide : 0 < 256)
    (by decide) hp2 (by decide +kernel) (by decide)
  simp only [one_mul] at hv
  have hx := Nat.mul_lt_mul_of_pos_right hv (by positivity : 0 < (p^2)^x)
  rw [mul_assoc,← mul_pow,← mul_pow,show 18496*p^2=(136*p)^2 by ring,
    ← pow_mul,show 19500*p^2=100*(195*p^2) by ring,mul_pow 100] at hx
  apply hx.not_ge
  apply (Nat.mul_le_mul_left _ hl).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)).trans
  rw [show ∀ (a b c : ℕ),a*(a*(b*c))=b*(a^2*c) by intros;ring]
  rw [← pow_mul,mul_comm x 2]
  apply (Nat.mul_le_mul_left _ hu').trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma bin_size_upper {p t h x : ℕ} (hx : p^2 ≤ x) (hp : 256 ≤ p) (ho : Odd x) (ht : t < (x*p))
    (ht' : 2*(x*p) < 3*t) (hh : h+t=(x*p)+1)
    (he : ((x*p)).choose h ≤ 2*(t*p).choose (x-1)) :
    2*h < 5*x := by
  by_contra! hn
  obtain ⟨m,hm⟩ := ho
  have hp2 : 256 ≤ x := by nlinarith
  have hp3 : 256*x ≤ (x*p) := by nlinarith [Nat.mul_le_mul_right x hp]
  have hp4 : 256*(x*p) ≤ x*p^2 := by nlinarith [Nat.mul_le_mul_right ((x*p)) hp]
  have hm0 : 0 < m := by omega
  have h5 : 5*m ≤ h := by omega
  have hu := bin_upper_nat (n:=t*p) (a:=4*p^2) (b:=1) (by omega : 0 < 2*m)
    (by nlinarith [Nat.mul_le_mul_right p ht.le,Nat.mul_le_mul_right (p^2) (show x ≤ 2*m+1 by omega)])
  rw [one_pow,one_mul] at hu
  have hl := bin_lower_nat (n:=(x*p)) (a:=3*p) (b:=4) (k:=5*m) (by
    have hv : 2*m*p+p=(x*p) := by nlinarith
    nlinarith [Nat.sub_add_cancel (show 5*m ≤ (x*p)+1 by omega)])
  rw [show x-1=2*m by omega] at he
  have hc := ((bin_monotone_half h5 (by omega : 2*h ≤ (x*p))).trans he).trans
    (Nat.mul_le_mul_left 2 hu)
  have hh' := hl.trans (Nat.mul_le_mul_left _ hc)
  have hv : 4^5*(2*(4*p^2)^2) < (3*p)^5 := by
    nlinarith [Nat.mul_le_mul_right (p^4) hp,show 0 < p^4 by positivity]
  have hw := (Nat.pow_lt_pow_iff_left hm0.ne').mpr hv
  rw [mul_pow,mul_pow 2,← pow_mul,← pow_mul,← pow_mul] at hw
  exact hw.not_ge (hh'.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm0.ne')))))
lemma cube_size_lower {p t h : ℕ} (hp : 256 ≤ p) (ht : t < p^3)
    (hh : h+t=p^3+1) (he : (t*p).choose (p^2-1) ≤ (p^3).choose h) :
    2*p^2 < h := by
  apply bin_size_lower (x:=p^2) le_rfl hp ht hh
  exact he.trans (Nat.le_mul_of_pos_left _ (by decide))

lemma cube_size_upper {p t h : ℕ} (hp : 256 ≤ p) (ho : Odd p) (ht : t < p^3)
    (ht' : 2*p^3 < 3*t) (hh : h+t=p^3+1)
    (he : (p^3).choose h ≤ 2*(t*p).choose (p^2-1)) :
    2*h < 5*p^2 := by
  exact bin_size_upper (x:=p^2) le_rfl hp ho.pow ht ht' hh he


set_option maxHeartbeats 800000 in
lemma small_cube_check : ∀ i : Fin 15, ∀ j : Fin 17,
    let p := 18*i.val+7
    let t := 3^j.val
    2*p^3 < 3*t → t < p^3 → ¬ p ∣ t+t/p ∧ ¬ p ∣ t-1 := by decide +kernel

lemma cube_big {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) : 256 ≤ p := by
  by_contra! h
  have hc := cofactor_cube_digit hp hp3 he
  rw [Nat.ModEq] at hc
  have hp2 : p ≠ 2 := by omega
  have ht : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h =>
    cofactor_cubic hp hp3 (by decide : 0 < 3) h he
  have hlt : 3^(k+1) < p^3 := (inner_endpoint (r:=1) hp hp3 hp2 he).1
  have h17 : k+1 < 17 := by
    by_contra! hn
    have := Nat.pow_le_pow_left h.le 3
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hn
    omega
  obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2
  have hh := small_cube_check ⟨p/18,by omega⟩ ⟨k+1,h17⟩
  dsimp only at hh
  rw [show 18*(p/18)+7=p by omega] at hh
  obtain ⟨h1,h2⟩ := hh ht hlt
  rcases (pure_odd_obstruction (s:=1) hp hp3 hp2 (by decide) he).2 with h|⟨w,hw,_⟩
  · exact h1 h.1
  exact h2 ⟨w,by simpa using hw⟩

lemma cube_equation {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) :
    let t := 3^(k+1)
    t < p^3 ∧ 2*p^3 < 3*t ∧
    (t*p^2).choose (p-1)+(t*p).choose (p^2-1) = (p^3).choose (p^3+1-t) ∧
    2*p^2 < p^3+1-t ∧ 2*(p^3+1-t) < 5*p^2 := by
  let t := 3^(k+1)
  have hp' := cube_big hp hp3 he
  have hp0 := hp.pos
  have ho := hp.odd_of_ne_two (by omega)
  have ht : 2*p^3 < 3*t := lt_of_not_ge fun h =>
    cofactor_cubic hp hp3 (by decide : 0 < 3) h he
  obtain ⟨hlt,hinner⟩ := inner_endpoint (r:=1) hp hp3 (by omega) he
  change t < p^3 at hlt
  have ht0 : 0 < t := by unfold t;positivity
  have hp2 : 256 ≤ p^2 := by nlinarith
  have hp3' : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp']
  have h1 : p+1 < t*p^2 := by nlinarith [Nat.le_mul_of_pos_left (p^2) ht0]
  have h2 : p^2+1 < t*p := by nlinarith [Nat.le_mul_of_pos_right t hp0]
  change inner p 1 t 1 = F (p^3) t at hinner
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    pow_one,one_mul] at hinner
  rw [G_F hp.one_lt h1,G_F (by omega : 1 < p^2) h2,F_odd _ ho,F_odd _ ho.pow,
    F_odd _ ((show Odd 3 by decide).pow (n:=k+1)),
    Nat.choose_symm_of_eq_add (show p^3=t-1+(p^3+1-t) by omega)] at hinner
  have heq : (t*p^2).choose (p-1)+(t*p).choose (p^2-1) = (p^3).choose (p^3+1-t) := by
    exact_mod_cast hinner
  have h9 : 9*p^2 ≤ t*p := by nlinarith [Nat.le_mul_of_pos_right t hp0]
  have hm := mag_total (P:=p^2*(t*p)) (by positivity : 0 < p^2)
    (by nlinarith [Nat.mul_le_mul_left (p^2) h9])
  have hsmall := lt_of_le_of_lt (single_le_sum (f:=mag (p^2*(t*p))) (fun _ _ => Nat.zero_le _)
    (mem_Ico.mpr ⟨hp0,(by nlinarith : p < p^2)⟩)) hm
  rw [mag_prod hp0 (show p^2*(t*p)=p*(t*p^2) by ring),mag_prod (by positivity : 0 < p^2) rfl] at hsmall
  exact ⟨hlt,ht,heq,cube_size_lower (h:=p^3+1-t) hp' hlt (by omega) (by omega),
    cube_size_upper (h:=p^3+1-t) hp' ho hlt ht (by omega) (by omega)⟩


lemma cube_digit_simple {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 7 [MOD 9])
    (ht : 3 ∣ t) (ht' : ¬ p ∣ t) (hl : 2*p^2+t ≤ p^3)
    (hu : p^3 < 3*p^2+t) : ¬ p ∣ t+t/p := by
  intro hd
  have hp0 : 0 < p := by omega
  have hp3 : p ≡ 1 [MOD 3] := by rw [Nat.ModEq] at *;omega
  have h1 := Nat.mod_add_div t p
  have h2 := Nat.mod_lt t hp0
  have h3 : 0 < t%p := Nat.pos_of_ne_zero (mt Nat.dvd_iff_mod_eq_zero.mpr ht')
  have h4 : p^2 ≤ 3*p+t/p := by
    by_contra! hh
    have hv := Nat.mul_le_mul_left p hh
    nlinarith
  have h5 : 2*p+t/p < p^2 := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left p hh]
  let a := 3*p+t/p-p^2
  have ha : a+p^2=3*p+t/p := Nat.sub_add_cancel h4
  have hd' : p ∣ t%p+a := by
    apply (Nat.dvd_add_left (dvd_pow_self p (by decide : 2 ≠ 0))).mp
    rw [add_assoc,ha,add_left_comm]
    apply dvd_add (dvd_mul_left p 3)
    exact (Nat.dvd_add_left (dvd_mul_right p (t/p))).mp (by
      rw [add_right_comm, h1];exact hd)
  have hh : t%p+a=p := by
    obtain ⟨u,hu⟩ := hd'
    rcases lt_trichotomy u 1 with h|h|h
    · rw [show u=0 by omega,mul_zero] at hu;omega
    · rwa [h,mul_one] at hu
    have := Nat.mul_le_mul_left p h
    omega
  have hv := ((hp3.mul_right (t/p)).add_left (t%p))
  have hw := hp3.pow 2
  rw [h1] at hv
  rw [Nat.ModEq] at hv hw hp3
  omega

lemma cube_variables {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^3)=1) :
    ∃ v u : ℕ, 3^(k+1)=1+p*v ∧ v+2*p+u=p^2 ∧ 2*u<p ∧ u ≡ 3 [MOD 9] ∧ Odd u := by
  have hp' := cube_big hp hp3 he
  have hc := cofactor_cube_digit hp hp3 he
  obtain ⟨ht,ht',_,hl,hu⟩ := cube_equation hp hp3 he
  have hpt : ¬p ∣ 3^(k+1) := fun h =>
    (by have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h);omega)
  have h3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have h9 : 9 ∣ 3^(k+1) := by
    have hk : 2 ≤ k+1 := by
      by_contra! h
      rw [show k=0 by omega] at ht'
      have := Nat.pow_le_pow_left hp' 3
      omega
    exact pow_dvd_pow 3 hk
  have hn := cube_digit_simple hp' hc h3 hpt (by omega) (by omega)
  obtain ⟨v,hv,_⟩ := (pure_odd_obstruction (s:=1) hp hp3 (by omega) (by decide) he).2.resolve_left
    (fun h => hn h.1)
  rw [pow_one] at hv
  have heq : 3^(k+1)=1+p*v := by omega
  have hlo : 2*p^2+3^(k+1) ≤ p^3 := by omega
  have hup : 2*(p^3+1) < 5*p^2+2*3^(k+1) := by omega
  have hlt : v+2*p < p^2 := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    nlinarith
  obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le hlt.le
  have hpu : 2*u<p := by
    apply (Nat.mul_lt_mul_left hp.pos).mp
    nlinarith [congrArg (p * ·) hu']
  have hv9 : v ≡ 5 [MOD 9] := by
    have h := (hc.mul_right v).add_left 1
    rw [← heq] at h
    have h1 := h.symm.trans (Nat.modEq_zero_iff_dvd.mpr h9)
    have h2 := h1.mul_left 4
    rw [Nat.ModEq] at h2 ⊢
    simp only [mul_add,← mul_assoc, mul_zero] at h2
    omega
  have hu9 : u ≡ 3 [MOD 9] := by
    have h := hc.pow 2
    rw [Nat.ModEq] at h hc hv9 ⊢
    omega
  refine ⟨v,u,heq,hu'.symm,hpu,hu9,?_⟩
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b,hb⟩ := (by decide : Odd 3).pow (n:=k+1)
  obtain ⟨c,hc'⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=2)
  have hh : p*v=2*(a*v)+v := by rw [ha];ring
  exact ⟨u/2,by omega⟩


lemma constant_block {p b m w z : ℕ} (hp : p.Prime) (hw : 0 < w) (hwz : w ≤ z)
    (h : ∀ i : ℕ, w ≤ i → i < z → ¬p^b ∣ i) :
    F (p^(b+m)-1) w ≡ F (p^(b+m)-1) z [ZMOD (p:ℤ)^(m+1)] := by
  have hp0 := hp.pos
  induction z, hwz using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ z hz ih =>
    apply (ih (fun i hi hiz => h i hi (by omega))).trans
    have hd := Int.modEq_zero_iff_dvd.mpr (choose_front (b:=b) (m:=m) hp (dvd_refl (p^(b+m))) (by positivity) (by omega : 1 < z+1)
      (by simpa using h z hz (by omega)))
    have hh : F (p^(b+m)-1) (z+1) = F (p^(b+m)-1) z + F (p^(b+m)) (z+1) := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : p^(b+m) ≠ 0)
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z ≠ 0)
      rw [hm,hn]
      simp only [F,Nat.succ_sub_one,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
      ring
    rw [hh]
    simpa using hd.symm.add_left (F (p^(b+m)-1) z)

lemma three_signed {p : ℕ} (hp : p.Prime) :
    2*F (p-1) 3 ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have hp2 : 2 ≤ p := hp.two_le
  have hv := Nat.descFactorial_eq_factorial_mul_choose (p-1) 2
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,
    show Nat.factorial 2 = 2 by decide] at hv
  rw [F,show 3-1=2 by decide,show (-1:ℤ)^2=1 by decide,one_mul,← Nat.cast_ofNat (n:=2) (R:=ℤ),
    ← Nat.cast_mul,← hv,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one, Int.modEq_iff_dvd]
  exact ⟨-1,by push_cast;ring⟩

lemma cube_end_block {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hu' : u < p) :
    2*F (p^2-1) (2*p+u) ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have h := constant_block (b:=1) (m:=1) hp (by omega : 0 < 2*p+u) (by omega : 2*p+u ≤ 3*p) (by
    intro i h1 h2
    rw [pow_one]
    rintro ⟨w,rfl⟩
    rcases lt_or_ge w 3 with h|h
    · have := Nat.mul_le_mul_left p (show w ≤ 2 by omega);omega
    have := Nat.mul_le_mul_left p h;omega)
  have hs := F_shift_scale (a:=0) (y:=3) hp ho (by simp) (by decide) hp.pos
  rw [← sq] at hs
  apply ((h.trans hs).mul_left 2).trans
  exact three_signed hp

lemma cube_end_expansion {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u) (hu' : u < p) :
    2*(2*(p:ℤ)+u)*↑((p^3).choose (p*(2*p+u))) ≡
      (p:ℤ)^2*(2-3*(p:ℤ)) [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have hu0 : 0 < u := by obtain ⟨v,hv⟩ := hu;omega
  have hw : Odd (2*p+u) := (even_two.mul_right p).add_odd hu
  have he := (choose_lift_strong hp ho (dvd_refl (p^2)) (2*p+u)).mul_left (2*(2*(p:ℤ)+u))
  rw [← pow_succ,mul_comm (2*p+u)] at he
  apply he.trans
  have h := (cube_end_block hp ho hu0 hu').mul_left' (c:=(p:ℤ)^2)
  rw [← pow_add] at h
  have hh := F_shift_id (show 0 < p^2 by positivity) (by omega : 0 < 2*p+u)
  conv_rhs at hh => unfold F
  rw [Nat.add_sub_cancel,hw.neg_one_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,neg_one_mul,mul_neg,neg_neg] at hh
  rw [mul_assoc 2,← hh]
  convert! h using 1
  ring


lemma unit_cancel_mod {p r : ℕ} (hp : p.Prime) {x y d : ℤ} (hd : (p:ℤ) ∣ d-1)
    (h : x*d ≡ y*d [ZMOD (p:ℤ)^r]) : x ≡ y [ZMOD (p:ℤ)^r] := by
  have hn : ¬(p:ℤ) ∣ d := fun hd' => (Nat.prime_iff_prime_int.mp hp).not_dvd_one
    ((dvd_sub_right hd').mp hd)
  rw [Int.modEq_iff_dvd,← sub_mul] at h
  exact Int.modEq_iff_dvd.mpr ((Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_right _ hn h)

lemma cube_first {p t v : ℕ} (hp : p.Prime) (ho : Odd p) (ht : t=1+p*v) :
    (↑((t*p^2).choose (p-1)) : ℤ) ≡ (p:ℤ)^2*(1+p*((v:ℤ)+1)) [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have hd : 0 < t*p^2 := by positivity
  have hh := F_mul hd hp.one_lt
  rw [F_odd _ ho,Nat.cast_sub hp0,Nat.cast_one,Nat.cast_mul,Nat.cast_pow] at hh
  have h := (alt_many (d:=t*p^2-1) (b:=1) (m:=1) (i:=p-2) hp
    (by rw [Nat.sub_add_cancel hd];exact dvd_mul_left _ _) (by rw [pow_one];omega)).mul_left'
      (c:=(p:ℤ)^2)
  rw [← pow_add] at h
  have h1 := h.mul_left (t:ℤ)
  rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr hh] at h1
  apply unit_cancel_mod hp (d:=1-(p:ℤ)) ⟨-1,by ring⟩
  rw [← neg_sub (p:ℤ) 1,mul_neg]
  apply h1.trans
  rw [Int.modEq_iff_dvd,ht]
  exact ⟨-((v:ℤ)+1),by push_cast;ring⟩

lemma cube_choose_t {p t v : ℕ} (hp : p.Prime) (ht : t=1+p*v) (htp : p < t) :
    (↑(t.choose p):ℤ) ≡ (v:ℤ)*(1+p) [ZMOD (p:ℤ)^2] := by
  have h := (choose_twodigit hp v 1)
  rw [one_mul,Nat.choose_one_right,mul_comm v p,show p*v=t-1 by omega] at h
  have he := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_mul_succ_eq (t-1) p)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t),Nat.cast_mul,Nat.cast_mul,Nat.cast_sub htp.le] at he
  have h' := h.mul_right (t:ℤ)
  rw [he] at h'
  apply unit_cancel_mod hp (d:=(t:ℤ)-p) ⟨(v:ℤ)-1,by rw [ht];push_cast;ring⟩
  apply h'.trans
  rw [Int.modEq_iff_dvd,ht]
  exact ⟨(v:ℤ)*(v-1),by push_cast;ring⟩

lemma cube_second {p t v : ℕ} (hp : p.Prime) (ho : Odd p) (ht : t=1+p*v) (htp : p < t) :
    (↑((t*p).choose (p^2-1)):ℤ) ≡ (p:ℤ)^2*v [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have hh := F_relate (x:=t*p) (show 0 < p^2 by positivity)
  have hev : Even (p^2-1) := by obtain ⟨q,hq⟩ := ho.pow (n:=2);exact ⟨q,by omega⟩
  rw [F_odd _ ho.pow,D,hev.neg_one_pow,one_mul,Nat.cast_mul,Nat.cast_pow] at hh
  have hu := choose_twodigit hp t p
  rw [← sq] at hu
  have h := (hu.trans (cube_choose_t hp ht htp)).mul_left' (c:=(p:ℤ)^2)
  rw [← pow_add,← hh] at h
  apply unit_cancel_mod hp (d:=(t:ℤ)*p-p^2+1) ⟨(t:ℤ)-p,by ring⟩
  apply h.trans
  rw [Int.modEq_iff_dvd,ht]
  exact ⟨(v:ℤ)*(v-1),by push_cast;ring⟩


lemma cube_eliminate {p u v : ℤ} (hp : 0 < p) (hv : v+2*p+u=p^2)
    (he : 2*(2*p+u)*(p^2*(1+p*(v+1))+p^2*v) ≡ p^2*(2-3*p) [ZMOD p^4]) :
    p^2 ∣ 2*(u^2-u+1)+p*(8*u-9) := by
  obtain ⟨z,hz⟩ := he.dvd
  have h : 2-3*p-2*(2*p+u)*(1+p*(v+1)+v) = p^2*z := by
    apply mul_left_cancel₀ (by positivity : p^2 ≠ 0)
    linear_combination hz
  refine ⟨(1-p)*z+4*p+2*u-11-2*(2*p+u)*(v+1),?_⟩
  linear_combination (1-p)*h + 2*(2*p+u)*hv

lemma cube_impossible {p u : ℤ} (hp : p ≡ 7 [ZMOD 9]) (hu : u ≡ 3 [ZMOD 9])
    (hu0 : 0 < u) (hu' : 2*u < p) (hd : p^2 ∣ 2*(u^2-u+1)+p*(8*u-9)) : False := by
  obtain ⟨j,hj⟩ := hd
  have hu3 : 3 ≤ u := by rw [Int.ModEq] at hu;omega
  have hj0 : 0 < j := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) hn]
  have hj5 : j < 5 := by
    by_contra! hn
    nlinarith [mul_le_mul_of_nonneg_left hn (sq_nonneg p),mul_pos hu0 (show 0 < p-2*u by omega),
      mul_pos (by omega : 0 < p) (show 0 < p-2*u by omega)]
  have hc := ((((hu.pow 2).sub hu).add_right 1).mul_left 2).add
    (hp.mul ((hu.mul_left 8).sub_right 9))
  rw [hj] at hc
  have h := ((hp.pow 2).mul_right j).symm.trans hc
  rw [Int.ModEq] at h
  omega

theorem cofactor_cube {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^3) ≠ 1 := by
  intro he
  have hp' := cube_big hp hp3 he
  have ho := hp.odd_of_ne_two (by omega)
  have hc := cofactor_cube_digit hp hp3 he
  obtain ⟨v,u,hv,heq,hu,hu9,huo⟩ := cube_variables hp hp3 he
  obtain ⟨ht,ht',hh,_⟩ := cube_equation hp hp3 he
  have hu0 : 0 < u := by obtain ⟨r,hr⟩ := huo;omega
  have htp : p < 3^(k+1) := by
    have := Nat.pow_le_pow_left hp' 2
    nlinarith [Nat.mul_le_mul_right p this]
  have hpu : p^3+1-3^(k+1)=p*(2*p+u) := by
    have hl := congrArg (p * ·) heq
    rw [Nat.sub_eq_iff_eq_add (by omega)]
    nlinarith
  rw [hpu] at hh
  have h := ((cube_first hp ho hv).add (cube_second hp ho hv htp)).mul_left
    (2*(2*(p:ℤ)+u))
  rw [← Nat.cast_add,hh] at h
  have hd := cube_eliminate (p:=(p:ℤ)) (u:=(u:ℤ)) (v:=(v:ℤ)) (by omega)
    (by exact_mod_cast heq) (h.symm.trans (cube_end_expansion hp ho huo (by omega)))
  apply cube_impossible _ _ (by omega) (by omega) hd
  · exact_mod_cast hc
  · exact_mod_cast hu9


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

theorem two_term_window {k M f g u v D T Q p : ℕ}
    (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hu : u*v=M)
    (hc : (3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D))
    (huq : min (3^(k+1)*v) u=Q)
    (hq : 2 ≤ Q) (ht : Q < T) (_hd : 2*Q ≤ D)
    (hlt : T+1 < D) (hD : D=Q*p) (htD : 2*D < 3*T) (hp : 256 ≤ p) (hq2 : p^2 ≤ Q) (ho : Odd Q) (hs : 9*Q^2 ≤ D*T)
    (hsmall : ∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x ≤ Q-2)
    (he : a (3^k*M) = 1) : 2*Q < D+1-T ∧ 2*(D+1-T)<5*Q := by
  have hbig : |G D T| = (D.choose (D+1-T) : ℤ) := by
    rw [G_F (by omega) hlt,F,abs_mul]
    simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
    rw [Nat.choose_symm_of_eq_add (show D=T-1+(D+1-T) by omega)]
  have hgi : |G (3^(k+1)*g) f| = (D.choose (D+1-T) : ℤ) := by
    rcases hc with ⟨h,h'⟩|⟨h,h'⟩
    · rw [h,h'];exact hbig
    rw [h,h',G_swap,abs_neg];exact hbig
  have hh := two_term_compare hm h3 hf hu hc huq hq ht _hd hlt hs hsmall he
  rw [hgi,mag_prod (by omega : 0 < Q) (show D*T=Q*(T*p) by rw [hD];ring),hD] at hh
  rw [hD] at htD hlt ⊢
  exact ⟨bin_size_lower (h:=Q*p+1-T) hq2 hp (by omega : T<Q*p) (by omega) (by exact_mod_cast hh.1),
    bin_size_upper (h:=Q*p+1-T) hq2 hp ho (by omega : T<Q*p) htD (by omega) (by exact_mod_cast hh.2)⟩


lemma large_pair_sizes {Q T p : ℕ} (hp : 256 ≤ p) (hq : p^2 ≤ Q)
    (ht : T+2*p ≤ Q*p) (hc : 2*(Q*p) < 3*T) :
    2 ≤ Q ∧ Q < T ∧ 2*Q ≤ Q*p ∧ T+1 < Q*p ∧ 9*Q^2 ≤ Q*p*T ∧ Q ≤ T*p := by
  have h := Nat.mul_le_mul_left Q hp
  have hq2 : 2 ≤ Q := by nlinarith
  have ht4 : 4*Q ≤ T := by omega
  exact ⟨by omega,by omega,by omega,by omega,
    by nlinarith [Nat.mul_le_mul h ht4],by nlinarith⟩

theorem size_left {p j m k : ℕ} (hp : p.Prime) (hp5 : 256 ≤ p)
    (ht : 3^(k+1)*p^m+2*p ≤ p^(j+1)) (hc : 2*p^(j+1) < 3*(3^(k+1)*p^m))
    (hq2 : p^2 ≤ p^j) (he : a (3^k*p^(j+1+m)) = 1) :
    2*p^j < p^(j+1)+1-3^(k+1)*p^m ∧ 2*(p^(j+1)+1-3^(k+1)*p^m)<5*p^j := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := large_pair_sizes (Q:=p^j) (T:=3^(k+1)*p^m) hp5 hq2 (by rwa [← pow_succ]) (by rwa [← pow_succ])
  rw [← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he1⟩ := hh
  refine two_term_window (by positivity) h3 (pow_add p (j+1) m).symm
    (show p^j*p^(m+1) = p^(j+1+m) by rw [← pow_add, show j+(m+1)=j+1+m by omega])
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by rw [pow_succ p m,← mul_assoc];exact he1))
    hq hq' hd hl (by rw [pow_succ]) hc hp5 hq2 (hp.odd_of_ne_two (by omega)).pow hs ?_ he
  intro x y heq hx hx'
  have hv := near_rest hp (by omega) (by decide : 0 < 1) (by positivity : 0 < 3^(k+1))
    heq hx hx' (by simpa only [one_mul] using ht)
  rwa [one_mul,one_mul,min_comm] at hv

theorem size_right {p j m k : ℕ} (hp : p.Prime) (hp5 : 256 ≤ p)
    (ht : p^m+2*p ≤ 3^(k+1)*p^(j+1)) (hc : 2*(3^(k+1)*p^(j+1)) < 3*p^m)
    (hq2 : p^2 ≤ 3^(k+1)*p^j) (he : a (3^k*p^(j+1+m)) = 1) :
    2*(3^(k+1)*p^j) < 3^(k+1)*p^(j+1)+1-p^m ∧
    2*(3^(k+1)*p^(j+1)+1-p^m)<5*(3^(k+1)*p^j) := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p^(j+1+m) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hh := large_pair_sizes (Q:=3^(k+1)*p^j) (T:=p^m) hp5 hq2
    (by rwa [mul_assoc,← pow_succ]) (by rwa [mul_assoc,← pow_succ])
  rw [mul_assoc (3^(k+1)) (p^j),← pow_succ] at hh
  obtain ⟨hq,hq',hd,hl,hs,he1⟩ := hh
  refine two_term_window (by positivity) h3
    (show p^m*p^(j+1) = p^(j+1+m) by rw [← pow_add,add_comm])
    (show p^(m+1)*p^j = p^(j+1+m) by rw [← pow_add,show m+1+j=j+1+m by omega])
    (Or.inl ⟨rfl,rfl⟩) (min_eq_left (by rw [pow_succ p m];exact he1))
    hq hq' hd hl (by rw [pow_succ p j,mul_assoc]) hc hp5 hq2 (((by decide : Odd 3).pow).mul (hp.odd_of_ne_two (by omega)).pow) hs ?_ he
  intro x y heq hx hx'
  have hy : y ≠ p^(j+1) := by
    intro h
    apply hx
    apply Nat.mul_right_cancel (by positivity : 0 < p^(j+1))
    rw [← h,heq,h,← pow_add,add_comm m]
  have hy' : y ≠ p^j := by
    intro h
    apply hx'
    apply Nat.mul_right_cancel (by positivity : 0 < p^j)
    rw [← h,heq,h,← pow_add,show m+1+j=j+1+m by omega]
  have hv := near_rest hp (by omega) (by positivity : 0 < 3^(k+1)) (by decide : 0 < 1)
    ((mul_comm y x).trans heq) hy hy' (by simpa only [one_mul] using ht)
  rwa [one_mul] at hv


lemma shifted_repeated {p x y : ℕ} (hp : p.Prime) (ho : Odd p)
    (hx : 0 < x) (hy : 0 < y) (r : ℕ) :
    F (x*p^r-1) (y*p^r) ≡ F (x-1) y [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p r,← mul_assoc,← mul_assoc]
    exact (F_shift_scale (a:=0) hp ho (by simp) (by positivity) (by positivity)).trans ih

lemma top_block {p h r : ℕ} (hp : p.Prime) (ho : Odd p) (hl : 2*p^r < h)
    (hu : h ≤ 3*p^r) :
    2*F (p^(r+1)-1) h ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have ht := constant_block (m:=1) (b:=r) hp (by omega : 0 < h) hu (by
    intro i hi hi'
    rintro ⟨j,rfl⟩
    rcases lt_or_ge j 3 with hh|hh
    · have := Nat.mul_le_mul_left (p^r) (show j ≤ 2 by omega);omega
    have := Nat.mul_le_mul_left (p^r) hh;omega)
  have hs := shifted_repeated hp ho hp.pos (by decide : 0 < 3) r
  rw [← pow_succ'] at hs
  exact ((ht.trans hs).mul_left 2).trans (three_signed hp)


lemma third_choose_zero {p t : ℕ} (hp : p.Prime) (ht : p^2 < t) (hd : p^3 ∣ t-1) :
    (p:ℤ) ∣ (↑((t*p).choose (p^3)) : ℤ) := by
  have hp0 := hp.pos
  have h2 : 0 < p^2 := by positivity
  have h3 : p^2 < p^3 := pow_lt_pow_right₀ hp.one_lt (by decide)
  have h0 : 1 ≤ t := by omega
  have hu : p ∣ (t-1).choose (p^2) := by
    have hh := choose_front (m:=0) (b:=3) hp hd (by omega) (by omega : 1 < p^2+1)
      (by rw [Nat.add_sub_cancel];exact Nat.not_dvd_of_pos_of_lt h2 h3)
    rw [F,Nat.add_sub_cancel,pow_one] at hh
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hh with h|h
    · exact ((Nat.prime_iff_prime_int.mp hp).not_dvd_one
        (dvd_neg.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))).elim
    exact_mod_cast h
  have h1 := dvd_mul_of_dvd_left hu t
  rw [← Nat.sub_add_cancel h0] at h1
  rw [Nat.add_sub_cancel,Nat.choose_mul_succ_eq,Nat.sub_add_cancel h0] at h1
  have hn : ¬ p ∣ t-p^2 := by
    intro h
    have ht' := (Nat.dvd_sub_iff_left ht.le (dvd_pow_self p (by decide : 2 ≠ 0))).mp h
    exact hp.not_dvd_one ((Nat.dvd_sub_iff_right h0 ht').mp
      ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hd))
  have h2' := (hp.dvd_or_dvd h1).resolve_right hn
  have h := (choose_twodigit hp t (p^2)).of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
  rw [← pow_succ] at h
  exact h.dvd_iff.mpr (by exact_mod_cast h2')

lemma even_inner_seed {p t : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p^2 < t) (hd : p^3 ∣ t-1) :
    inner p 2 t 1 ≡ (p:ℤ)^2*(1+p) [ZMOD (p:ℤ)^4] := by
  have hp0 := hp.pos
  have h2 : 0 < p^2 := by positivity
  have ht0 : 0 < t := by omega
  have h3 : p^3+1 < t*p := by nlinarith [hp.one_lt]
  have hf := F_D_mod (x:=t*p) (a:=1) (b:=3) hp (by decide) (by decide) (by simp)
    (dvd_refl (p^3)) (by positivity) (by positivity)
  have hv : G (t*p) (p^3) ≡ 0 [ZMOD (p:ℤ)^4] := by
    rw [G_F (one_lt_pow₀ hp.one_lt (by decide)) h3]
    apply hf.trans
    rw [Int.modEq_zero_iff_dvd,D,Nat.cast_pow,mul_assoc,show (p:ℤ)^4=p^3*(p:ℤ) by ring]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ (third_choose_zero hp ht hd)) _
  have h := ((G_next hp ht0 (by decide : 0 < 1) hp.one_lt).add
    (G_twodigit hp ho ht0 (by decide : 0 < 1) (by decide : 2 ≤ 2))).add hv
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,show 2-1=1 by decide,
    Nat.sub_self,Nat.sub_zero,pow_one,one_mul] at h ⊢
  apply h.trans
  have hv' : D 1 t=0 := by
    rw [D,Nat.choose_eq_zero_of_lt (by nlinarith [hp.one_lt] : 1 < t)]
    simp
  rw [hv',D,Nat.choose_one_right,Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hd
  rw [show t=1+p^3*v by omega]
  exact ⟨-((p:ℤ)*v*(1+p)),by push_cast;norm_num;ring⟩

theorem even_inner_digit {p t s : ℕ} (hp : p.Prime) (ho : Odd p) (ht : p^2 < t)
    (hd : p^3 ∣ t-1) (hs : 2 ≤ s) :
    inner p (2*s-2) t 1 ≡ (p:ℤ)^s*(1+p) [ZMOD (p:ℤ)^(s+2)] := by
  induction s, hs using Nat.le_induction with
  | base => exact even_inner_seed hp ho ht hd
  | succ s hs ih =>
    rw [show 2*(s+1)-2=2*s-2+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-2)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+2 ≤ 2*s-2+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^s),← pow_succ] at h
    exact h


lemma even_top_congr {p k s w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hs : 3 ≤ s) (ht : p^2 < 3^(k+1)) (hw : p^s*w+3^(k+1)=p^(2*s)+1)
    (he : a (3^k*p^(2*s))=1) :
    F (p^(2*s)-1) (p^s*w) ≡ (w:ℤ)*(1+p) [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have ho := hp.odd_of_ne_two hp2
  obtain ⟨v,hv,_⟩ := pure_even_obstruction hp hp3 hp2 (by omega : 0 < s) he
  have hd : p^3 ∣ 3^(k+1)-1 := (pow_dvd_pow p hs).trans ⟨v,by omega⟩
  have hi := inner_endpoint (r:=2*s-2) hp hp3 hp2 (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at hi
  have hl := hi.1
  have h := even_inner_digit hp ho ht hd (by omega : 2 ≤ s)
  have hodd : Odd (p^s*w) := by
    obtain ⟨a,ha⟩ := ho.pow (n:=2*s)
    obtain ⟨b,hb⟩ := (by decide : Odd 3).pow (n:=k+1)
    exact ⟨a-b,by omega⟩
  rw [hi.2,F_odd _ ((by decide : Odd 3).pow (n:=k+1)),
    Nat.choose_symm_of_eq_add (show p^(2*s)=3^(k+1)-1+(p^s*w) by omega)] at h
  have hh := F_shift_id (by positivity : 0 < p^(2*s)) (by omega : 0 < p^s*w)
  conv_rhs at hh => unfold F
  rw [Nat.add_sub_cancel,hodd.neg_one_pow,neg_one_mul,mul_neg,neg_neg,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,show (p:ℤ)^(2*s)=(p:ℤ)^s*p^s by rw [← pow_add,two_mul]] at hh
  have h1 : F (p^(2*s)-1) (p^s*w)*(p:ℤ)^s = (w:ℤ)*↑((p^(2*s)).choose (p^s*w)) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0)
    linear_combination hh
  have h2 := h.mul_left (w:ℤ)
  rw [← h1,mul_comm _ ((p:ℤ)^s),mul_left_comm (w:ℤ),pow_add] at h2
  exact Int.ModEq.mul_left_cancel' (by positivity : (p:ℤ)^s ≠ 0) h2

lemma even_top_window {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 3 ≤ s)
    (ht : 2*p^(2*s) < 3*3^(k+1)) (he : a (3^k*p^(2*s))=1) :
    ∃ w : ℕ, p^s*w+3^(k+1)=p^(2*s)+1 ∧ 2*p^(s-1) < w ∧ 2*w < 5*p^(s-1) ∧
      2*((w:ℤ)*(1+p)) ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  obtain ⟨v,hv,_,hv',_⟩ := pure_even_obstruction hp hp3 (by omega) (by omega : 0 < s) he
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hv'.le
  have hw' : p^s*w+3^(k+1)=p^(2*s)+1 := by
    rw [two_mul,pow_add p,hv,hw];ring
  have hl : 2*p+1 ≤ p^s := by
    have := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ s)
    nlinarith
  have hlt : 3^(k+1)+2*p ≤ p^(2*s) := by
    have hh := Nat.mul_le_mul_left (p^s) hv'
    rw [Nat.mul_succ,← pow_add,← two_mul] at hh
    omega
  have hq := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ 2*s-1)
  have h := size_left (j:=2*s-1) (m:=0) (k:=k) hp (by omega)
    (by rw [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*s)];exact hlt)
    (by rw [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*s)];exact ht)
    hq (by rwa [Nat.add_zero,Nat.sub_add_cancel (by omega : 1 ≤ 2*s)])
  rw [pow_zero,mul_one,Nat.sub_add_cancel (by omega : 1 ≤ 2*s),
    show p^(2*s)+1-3^(k+1)=p^s*w by omega] at h
  have hbig : p^2 < 3^(k+1) := by
    have := Nat.pow_le_pow_right hp0 (by omega : 3 ≤ 2*s)
    nlinarith [Nat.mul_le_mul_right (p^2) hp']
  have hc := even_top_congr hp hp3 (by omega) hs hbig hw' he
  have hb := top_block hp (hp.odd_of_ne_two (by omega)) h.1 (by have := h.2;omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)] at hb
  have h1 := (hc.symm.mul_left 2).trans hb
  rw [show 2*s-1=s+(s-1) by omega,pow_add, mul_left_comm 2 (p^s) _,mul_left_comm 2 (p^s) w,
    mul_left_comm 5 (p^s) _,Nat.mul_lt_mul_left (by positivity : 0 < p^s),
    Nat.mul_lt_mul_left (by positivity : 0 < p^s)] at h
  exact ⟨w,hw',h.1,h.2,h1⟩


lemma top_digit_two {p w : ℤ} (h : 2*(w*(1+p)) ≡ 2-3*p [ZMOD p^2]) :
    2*w ≡ 2-5*p [ZMOD p^2] := by
  obtain ⟨v,hv⟩ := h.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨(1-p)*v-3-2*w,?_⟩
  linear_combination (1-p)*hv

lemma sixth_w {p w : ℕ} (hp : 256 ≤ p) (hl : 2*p^2 < w) (hu : 2*w < 5*p^2)
    (h : 2*((w:ℤ)*(1+p)) ≡ 2-3*(p:ℤ) [ZMOD (p:ℤ)^2]) :
    2*w+5*p=5*p^2+2 := by
  obtain ⟨v,hv⟩ := (top_digit_two h).symm.dvd
  have h1 : 256 ≤ (p:ℤ) := by omega
  have h2 : 2*(p:ℤ)^2 < w := by exact_mod_cast hl
  have h3 : 2*(w:ℤ) < 5*(p:ℤ)^2 := by exact_mod_cast hu
  have hv5 : v=5 := by
    rcases lt_trichotomy v 5 with hv'|hv'|hv'
    · nlinarith [mul_le_mul_of_nonneg_left (show v ≤ 4 by omega) (sq_nonneg (p:ℤ))]
    · exact hv'
    nlinarith [mul_le_mul_of_nonneg_left (show 6 ≤ v by omega) (sq_nonneg (p:ℤ))]
  rw [hv5] at hv
  exact_mod_cast (by linarith : 2*(w:ℤ)+5*p=5*(p:ℤ)^2+2)

theorem cofactor_sixth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^6) ≠ 1 := by
  intro he
  obtain ⟨_,hp',_,b,m,heq,hb,_,ht⟩ := even_restriction (s:=3) hp hp3 (by decide) he
  rw [show b=6 by omega] at ht
  obtain ⟨w,h1,h2,h3,h4⟩ := even_top_window (s:=3) hp hp3 (by decide) ht he
  have hw := sixth_w (by omega : 256 ≤ p) h2 h3 h4
  have hh : (p^3*(5*p^2+2)+2*3^(k+1)) = 2*(p^6+1)+p^3*(5*p) := by
    rw [← hw]
    change p^3*w+3^(k+1)=p^6+1 at h1
    linear_combination (norm:=ring) 2*h1
  have hx := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega : k+1 ≠ 0))
  rcases three_classes hp hp3 with h|h
  all_goals
    have hu := ((h.pow 3).mul (((h.pow 2).mul_left 5).add_right 2)).add (hx.mul_left 2)
    have hv := (((h.pow 6).add_right 1).mul_left 2).add ((h.pow 3).mul (h.mul_left 5))
    rw [hh] at hu
    have := hu.symm.trans hv
    revert this
    decide


theorem even_second_digit {p k s v : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 3 ≤ s)
    (ht : 3^(k+1) < p^(2*s-1)) (hv : 3^(k+1)=1+p^s*v)
    (he : a (3^k*p^(2*s))=1) : v+1 ≡ p [MOD p^2] := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have ho := hp.odd_of_ne_two (by omega)
  have ht0 : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have ht2 : p^2 < 3^(k+1) := by
    have h : 0 < v := by by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
    have := Nat.pow_le_pow_right hp0 (by omega : 2 ≤ s)
    have := Nat.le_mul_of_pos_right (p^s) h
    omega
  have hv' : v ≤ p^s := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < p^s)).mp
    rw [← pow_add,← two_mul]
    have := Nat.pow_le_pow_right hp0 (Nat.sub_le (2*s) 1)
    omega
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hv'
  have hw' : p^s*w+3^(k+1)=p^(2*s)+1 := by rw [two_mul,pow_add p,hv,hw];ring
  have h1 := even_top_congr hp hp3 (by omega) hs ht2 hw' he
  have h2 : F (p^(2*s)-1) (p^s*w) = F (p^(2*s)-1) (3^(k+1)) := by
    have hodd : Odd (p^s*w) := by
      obtain ⟨a,ha⟩ := ho.pow (n:=2*s)
      obtain ⟨b,hb⟩ := (by decide : Odd 3).pow (n:=k+1)
      exact ⟨a-b,by omega⟩
    have hw0 : 0 < p^s*w := by obtain ⟨j,hj⟩ := hodd;omega
    rw [F_odd _ hodd,F_odd _ ((by decide : Odd 3).pow (n:=k+1)),
      Nat.choose_symm_of_eq_add (show p^(2*s)-1=p^s*w-1+(3^(k+1)-1) by omega)]
  have h3 := alt_many (d:=p^(2*s)-1) (b:=2*s-1) (m:=1) hp
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s),Nat.sub_add_cancel (Nat.one_le_pow (2*s) p hp0)])
    (by omega : 3^(k+1)-1 < p^(2*s-1))
  rw [h2] at h1
  have h4 := h1.symm.trans h3
  obtain ⟨z,hz⟩ := h4.dvd
  have hvw : (p:ℤ)^2 ∣ (v:ℤ)+w := by
    exact_mod_cast (show p^2 ∣ v+w by rw [← hw];exact pow_dvd_pow _ (by omega))
  obtain ⟨y,hy⟩ := hvw
  suffices h : (v:ℤ)+1 ≡ p [ZMOD (p:ℤ)^2] by exact_mod_cast h
  rw [Int.modEq_iff_dvd]
  refine ⟨-(1-(p:ℤ))*z-y+w,?_⟩
  linear_combination -(1-(p:ℤ))*hz-hy

lemma even_middle_exclude {p k s m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 4 ≤ s) (hm : 2*s=s+2+2*m)
    (hl : 2*p^(s+2)<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^(s+2))
    (he : a (3^k*p^(2*s))=1) : False := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have hs0 : 0 < p^s := by positivity
  have ht : 3^(k+1)<p^(2*s-1) := by
    have h1 := Nat.pow_le_pow_right hp0 (by omega : s+2+1 ≤ 2*s-1)
    rw [pow_succ] at h1
    nlinarith [Nat.mul_le_mul_left (p^(s+2)) hp']
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) (by omega : 0 < s) he
  have hd := even_second_digit hp hp3 (by omega) ht hv he
  rw [pow_add p s 2] at hl hu
  have hv1 : p < v+1 := by
    by_contra! h
    have hh : 3*(v+1) ≤ 2*p^2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  have hv2 : v+1 < p+2*p^2 := by
    by_contra! h
    have hh : 3*p^2 ≤ 2*v := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hv1.le).mp hd.symm
  have hj1 : j=1 := by
    rcases lt_trichotomy j 1 with h|h|h
    · rw [show j=0 by omega,mul_zero] at hj;omega
    · exact h
    have := Nat.mul_le_mul_left (p^2) h
    omega
  rw [hj1,mul_one] at hj
  have hv' : v+1=p^2+p := by omega
  have h1 : 3^(k+1)+p^s=1+p^(s+2)+p^(s+1) := by
    rw [pow_add p s 2,pow_succ p s,hv]
    linear_combination (norm:=ring) p^s*hv'
  have h2 : 3^(k+1) ≥ p^(s+2)+2*p := by
    rw [pow_succ p s] at h1
    have := Nat.pow_le_pow_right hp0 (by omega : 1 ≤ s)
    rw [pow_one] at this
    nlinarith
  have h3 : 3^(k+1)*p+p*2 ≤ p^(s+2)*p+3^(k+1) := by
    have hh := congrArg (· * p) h1
    have hs1 : p^(s+1)*p=p^(s+2) := (pow_succ _ _).symm
    nlinarith
  apply near_right (j:=m-1) (m:=s+2+m) (k:=k) hp (by omega) _ _
    (by rw [show m-1+1+(s+2+m)=2*s by omega];exact he)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+2)]
    have := Nat.mul_le_mul_right (p^m) h2
    nlinarith [Nat.le_mul_of_pos_right (2*p) (by positivity : 0 < p^m)]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+2)]
  have hh : p^m=p*p^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hh,← mul_assoc,← mul_assoc]
  have := Nat.mul_le_mul_right (p^(m-1)) h3
  nlinarith [Nat.le_mul_of_pos_right (p*2) (by positivity : 0 < p^(m-1))]


lemma middle_odd_gap {k M D R : ℕ} (hk : 1 ≤ k) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hM : D*R=M) (hd : 3 ≤ D) (hr : D ≤ R) (hr' : R < 3^(k+1)*D)
    (he : a (3^k*M)=1) : ∃ y : ℕ, y ∣ M ∧ y<D ∧ D ≤ 3^(k+1)*y := by
  have ht : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  have h9 := Nat.mul_le_mul ht hr
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < D) (by omega : 0 < R)
    hM (min_eq_right (by omega)) (show 3^(k+1)*M = D*(3^(k+1)*R) by rw [← hM];ring) hd (by omega)
  have hh := cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx (by omega : 1 < D) hxy hM hn
  rw [cutoff,if_pos h9] at hb
  refine ⟨y,⟨x,by rw [← hxy,mul_comm]⟩,?_,by omega⟩
  by_contra! h
  have := Nat.mul_le_mul_left (3^(k+1)) h
  have h1 : R < x := by omega
  exact (Nat.mul_lt_mul_of_lt_of_le h1 h hy).ne ((mul_comm R D).trans (hM.trans hxy.symm))

lemma large_odd_coprime {p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (r : ℕ) :
    Odd (L*p^r) ∧ ¬3 ∣ L*p^r := by
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hcp : ¬3 ∣ p := fun hd =>
    (hp.eq_one_or_self_of_dvd 3 hd).elim (by decide) (by omega)
  exact ⟨ho.mul (hp.odd_of_ne_two (by omega)).pow,
    fun hd => (Nat.prime_three.dvd_or_dvd hd).elim h3
      (fun h' => hcp (Nat.prime_three.dvd_of_dvd_pow h'))⟩

lemma middle_odd_factor {p L k s : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (hl : L < p) (hu : p < 3^(k+1)*L)
    (he : a (3^k*(L*p^(2*s+1)))=1) : L.minFac ≤ 3^(k+1) := by
  by_cases hk : k=0
  · subst k
    rw [pow_zero,one_mul] at he
    exact (odd_factor_close hp hL ho h3 hl hu _ he).elim
  obtain ⟨ho',hc⟩ := large_odd_coprime hp hL ho h3 hl (2*s+1)
  have hp0 := hp.pos
  have hL5 : 5 ≤ L := by obtain ⟨v,hv⟩ := ho;omega
  have hd : 3 ≤ L*p^s := le_trans (by omega : 3 ≤ L) (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨y,hy,hy',hh⟩ := middle_odd_gap (by omega) ho' hc
    (show L*p^s*p^(s+1)=L*p^(2*s+1) by rw [mul_assoc,← pow_add,show s+(s+1)=2*s+1 by omega])
    hd (by rw [pow_succ'];exact Nat.mul_le_mul_right _ hl.le)
    (by rw [pow_succ' p,← mul_assoc];exact Nat.mul_lt_mul_of_pos_right hu (by positivity)) he
  have hb := before_general hp hL hl hy hy'
  have hv := Nat.mul_le_mul_left L.minFac hb
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.minFac_dvd L)] at hv
  exact (Nat.mul_le_mul_right_iff (Nat.pos_of_dvd_of_pos hy (by positivity))).mp (hv.trans hh)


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


lemma large_factor_rest {p L t x y : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ht : t < L.minFac) (hxy : x*y=L*p) (hx : x ≠ p) (hx' : x ≠ L) :
    min (t*y) x < L := by
  have hL0 : 0 < L := by omega
  rcases prime_cofactor_pair hp hxy with ⟨hpx,hy⟩|⟨_,hxl⟩
  · apply lt_of_le_of_lt (min_le_left _ _)
    obtain ⟨v,rfl⟩ := hpx
    have heq : y*v=L := by apply Nat.mul_right_cancel hp.pos;rw [← hxy];ring
    have hv : 1 < v := by
      by_contra! h
      interval_cases v <;> simp_all
    have h := ht.trans_le (proper_divisor heq hv).2
    have hy0 := Nat.pos_of_dvd_of_pos hy hL0
    exact (Nat.mul_lt_mul_of_pos_right h hy0).trans_eq ((mul_comm v y).trans heq)
  exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne (Nat.le_of_dvd hL0 hxl) hx')

theorem large_factor_window {k p L : ℕ} (hp : p.Prime) (hL : 1 < L)
    (ho : Odd L) (h3 : ¬3 ∣ L) (ht : 256 ≤ 3^(k+1)) (hu : 3^(k+1)*L < p)
    (he : a (3^k*(L*p))=1) :
    2*L < p+1-3^(k+1)*L ∧ 2*(p+1-3^(k+1)*L)<5*L := by
  have ht' := larger_minFac hp hL ho h3 hu he
  have hL0 : 0 < L := by omega
  have hl := ht'.trans_le (Nat.minFac_le hL0)
  have hlp := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < 3^(k+1))) hu
  have h := large_odd_coprime hp hL ho h3 hlp 1
  rw [pow_one] at h
  have h1 := separated_window h.1 h.2 (mul_comm p L) (rfl : L*p=L*p)
    (Or.inr (by exact ⟨rfl,rfl⟩)) (min_eq_right
      (show L ≤ 3^(k+1)*p by nlinarith)) (by omega) (Nat.mul_le_mul_right _ (by omega : 9 ≤ 3^(k+1))) ((Nat.mul_le_mul_right L ht).trans hu.le)
    hu (fun _ _ => large_factor_rest hp hL ht') he
  exact ⟨h1.2.2 (by nlinarith [h1.1,Nat.mul_le_mul_right L hl.le]),h1.2.1⟩


theorem rough_top {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (hd : 256 ≤ M.minFac)
    (hl : 2*M < 3*3^(k+1)) (he : a (3^k*M)=1) :
    2*(M/M.minFac) < M+1-3^(k+1) ∧ 2*(M+1-3^(k+1))<5*(M/M.minFac) := by
  let Q := M/M.minFac
  let d := M.minFac
  have ho := odd_of_large_minFac (by omega : 20 ≤ M.minFac)
  have ht : 3^(k+1)<M := by
    rcases lt_trichotomy (3^(k+1)) M with h|h|h
    · exact h
    · exact (h3 (by rw [← h];exact dvd_pow_self _ (by omega))).elim
    exact (high_odd hM h3 ho h he).elim
  have heq : Q*d=M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have hq1 : 1 < Q := by
    by_contra! h
    have hq : Q=1 := by
      have := Nat.div_pos (Nat.minFac_le (by omega : 0 < M)) (Nat.minFac_pos M)
      change 0 < Q at this;omega
    rw [hq,one_mul] at heq
    have hp : M.Prime := heq ▸ (Nat.minFac_prime hM.ne')
    exact prime_cofactor hp (fun h => h3 (by rw [h])) k he
  have hq := Nat.minFac_le_of_dvd hq1 (show Q ∣ M from ⟨d,heq.symm⟩)
  change d ≤ Q at hq
  change 256 ≤ d at hd
  have h256 : 256*Q ≤ M := by rw [← heq,mul_comm Q];exact Nat.mul_le_mul_right Q hd
  have h := separated_window ho h3 (mul_one M) heq
    (Or.inr ⟨mul_one (3^(k+1)),rfl⟩) (min_eq_right (show Q ≤ 3^(k+1)*d by
      have := Nat.le_mul_of_pos_right (3^(k+1)) (by omega : 0 < d);omega))
    (by omega) (by omega) h256 ht (by
      intro x y hxy hx hx'
      have hy : 1 < y := by
        by_contra! h
        interval_cases y <;> simp only [mul_zero,mul_one] at hxy <;> omega
      have hxQ : x ≤ Q := (proper_divisor hxy hy).1
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne hxQ hx')) he
  exact ⟨h.2.2 (by nlinarith),h.2.1⟩


lemma semi_middle_rest {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hxy : x*y=p*q) (hx : x ≠ q) (hx' : x ≠ p*q) : x ≤ p := by
  rcases prime_cofactor_pair hq hxy with ⟨_,hy⟩|⟨_,h⟩
  · rcases hp.eq_one_or_self_of_dvd y hy with h|h
    · rw [h,mul_one] at hxy;exact (hx' hxy).elim
    rw [h,mul_comm p q] at hxy
    exact (hx (Nat.mul_right_cancel hp.pos hxy)).elim
  exact Nat.le_of_dvd hp.pos h

theorem semiprime_tight {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hp' : 256 ≤ p) (ht : 256 ≤ 3^(k+1))
    (he : a (3^k*(p*q))=1) :
    let t := 3^(k+1)
    (t<p ∧ t*p<q ∧ 2*p < q+1-t*p ∧ 2*(q+1-t*p)<5*p) ∨
    (p<t ∧ t<q ∧ 2*t < t*p+1-q ∧ 2*(t*p+1-q)<5*t) ∨
    (q<t ∧ 2*q < p*q+1-t ∧ 2*(p*q+1-t)<5*q) := by
  have hmf := two_prime_min hp hq hpq
  have h3 : ¬3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by decide) (by omega)
  have h3' : ¬3 ∣ p*q := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
    omega
  have ho := hp.odd_of_ne_two (by omega)
  have h3t : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  rcases lt_trichotomy (3^(k+1)*p) q with h|h|h
  · have hl := larger_minFac hq hp.one_lt ho h3 h he
    rw [hp.minFac_eq] at hl
    exact Or.inl ⟨hl,h,large_factor_window hq hp.one_lt ho h3 ht h he⟩
  · have hh := hq.eq_one_or_self_of_dvd p (by rw [← h];exact dvd_mul_left _ _)
    omega
  have hp1 := middle_odd_factor (s:=0) hq hp.one_lt ho h3 hpq h (by simpa using he)
  rw [hp.minFac_eq] at hp1
  have hpt := lt_of_le_of_ne hp1 (fun hh => h3 (hh.symm ▸ h3t))
  right
  rcases (semiprime_window hp hq (by omega) hpq he).2 with ⟨hu,_⟩|⟨hu,_⟩
  · right
    have hh := rough_top (by nlinarith : 1 < p*q) h3' (by omega) hu he
    rw [hmf,Nat.mul_div_cancel_left _ hp.pos] at hh
    exact ⟨by nlinarith,hh⟩
  left
  rw [mul_assoc] at hu
  have hD := Nat.mul_le_mul_left (3^(k+1)) hp'
  rw [mul_comm (3^(k+1)) 256] at hD
  have hh := separated_window (ho.mul (hq.odd_of_ne_two (by omega))) h3' (mul_comm q p)
    (mul_one (p*q)) (Or.inl ⟨rfl,rfl⟩)
    (show min (3^(k+1)*1) (p*q)=3^(k+1) by rw [mul_one,min_eq_left (by nlinarith)])
    ht (by omega) hD h (by
      intro x y hxy hx hx'
      exact lt_of_le_of_lt (min_le_right _ _) ((semi_middle_rest hp hq hxy hx hx').trans_lt hpt)) he
  exact ⟨hpt,by omega,hh.2.2 (by nlinarith),hh.2.1⟩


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


lemma one_tail {α : Type*} [DecidableEq α] {P B : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {i j : α} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ a ∈ S, 0 < z a)
    (hb : 0 < B) (hs : 9*B^2 ≤ P) (hi' : 2*|w i| ≤ |w j|)
    (hj' : 4*(mag P B:ℤ) ≤ |w j|)
    (hsmall : ∀ a ∈ S, a ≠ i → a ≠ j → z a ≤ B ∧ |w a| ≤ (mag P (z a) : ℤ)) :
    ∑ a ∈ S, w a ≠ 0 := by
  let T := (S.erase j).erase i
  have hsub : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hT (a : α) (ha : a ∈ T) := hsmall a (hsub ha) (mem_erase.mp ha).1
    (mem_erase.mp (mem_erase.mp ha).2).1
  have hS : T.image z ⊆ Ico 1 (B+1) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    have hh := (hT a ha).1
    exact mem_Ico.mpr ⟨hpos a (hsub ha),by omega⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hS (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono hsub),sum_Ico_succ_top hb] at h1
  have h2 := mag_total hb hs
  have h3 : |∑ a ∈ T, w a| < 2*(mag P B:ℤ) := by
    apply lt_of_le_of_lt (abs_sum_le_sum_abs w T)
    apply lt_of_le_of_lt (sum_le_sum (s:=T) (fun a ha => (hT a ha).2))
    exact_mod_cast h1.trans_lt (show _ < 2*mag P B by rw [two_mul];exact Nat.add_lt_add_right h2 _)
  intro he
  rw [← sum_erase_add _ _ hj,← sum_erase_add _ _ (mem_erase.mpr ⟨hne,hi⟩)] at he
  change (∑ a ∈ T,w a) + w i + w j = 0 at he
  have h4 := abs_add_le (∑ a ∈ T,w a) (w i)
  rw [eq_neg_of_add_eq_zero_left he,abs_neg] at h4
  omega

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

lemma even_tail_small {p d x y t c : ℕ} (hp : p.Prime) (hd : 0 < d)
    (ht : 3 ≤ t) (hc : t*d=3*c) (hxy : x*y=2*d*p)
    (hx : x ≠ p) (hx' : x ≠ 2*p) : min (t*y) x ≤ 2*c := by
  rcases prime_cofactor_pair hp hxy with ⟨hpx,_⟩|⟨_,hxl⟩
  · obtain ⟨a,rfl⟩ := hpx
    have heq : y*a=2*d := by apply Nat.mul_right_cancel hp.pos;rw [← hxy];ring
    have ha : 3 ≤ a := by
      by_contra! hn
      interval_cases a
      · rw [mul_zero] at heq;omega
      · rw [mul_one] at hx;contradiction
      exact hx' (mul_comm _ _)
    apply le_trans (min_le_left _ _)
    have hy : 3*y ≤ 2*d := by nlinarith
    nlinarith [Nat.mul_le_mul_left t hy]
  exact le_trans (min_le_right _ _) ((Nat.le_of_dvd (by omega) hxl).trans (by nlinarith))


theorem even_twice_general {p d k : ℕ} (hp : 0 < p) (hd : 5 ≤ d)
    (h3 : ¬3 ∣ 2*d*p) (hl : 3^(k+1)*(2*d) < p) (hu : p ≤ 2*(3^(k+1)*(2*d)))
    (hsml : ∀ x y : ℕ, x*y=2*d*p → x ≠ p → x ≠ 2*p → x ≤ 2*d ∨ 3*y ≤ 2*d) :
    a (3^k*(2*d*p)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  let c := 3^k*d
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hc : t*d=3*c := by dsimp [t,c];rw [pow_succ',mul_assoc]
  have hc5 : 5 ≤ c := by nlinarith
  change t*(2*d)<p at hl
  change p ≤ 2*(t*(2*d)) at hu
  have hd2 : t*(2*d)=2*(3*c) := by nlinarith
  let P := 3*c*(2*p)
  have hP : P=t*(2*d*p) := by unfold P;rw [← hc];ring
  have hs : 9*(2*c)^2 ≤ P := by unfold P;nlinarith [Nat.mul_le_mul_left c (by omega : 6*c ≤ p)]
  have hd0 : 0 < d := by omega
  have hi : (p,2*d) ∈ (2*d*p).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _,by positivity⟩
  have hj : (2*p,d) ∈ (2*d*p).divisorsAntidiagonal :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨by dsimp;ring,by positivity⟩
  have hne : (p,2*d) ≠ (2*p,d) := by simp;omega
  have hw : |G (t*d) (2*p)| = (↑((2*p).choose (3*c-1)):ℤ) := by
    rw [hc,G_swap,abs_neg,G_F (by omega) (by omega),F,abs_mul]
    simp
  have hz := residual (k:=k) (by positivity : 0 < 2*d*p) h3
  rw [he,sub_self] at hz
  refine one_tail (2*d*p).divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) hi hj hne (min_inj (by omega) ht3 h3)
    ?_ (by omega : 0 < 2*c) hs ?_ ?_ ?_ hz.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change 2*|G (t*(2*d)) p| ≤ |G (t*d) (2*p)|
    rw [hw,hd2]
    exact twice_peak (by omega) (by omega) (by omega)
  · change _ ≤ |G (t*d) (2*p)|
    rw [hw,mag_prod (by omega : 0 < 2*c) (show P=2*c*(3*p) by unfold P;ring)]
    exact_mod_cast (two_three_ratio (by omega : 2 ≤ c) (by omega : 6*c ≤ p)).le
  · intro z hz hf' hu'
    have hx := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hy := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have heq := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have heq' : ∀ a b, a*b=2*d*p → z.1=a → z=(a,b) := by
      intro a b hab ha
      exact Prod.ext ha (Nat.eq_of_mul_eq_mul_left hx (by rw [heq,ha,hab]))
    have hxy := hsml z.1 z.2 heq (fun h => hf' (heq' p (2*d) (by ring) h))
      (fun h => hu' (heq' (2*p) d (by ring) h))
    have hh : min (t*z.2) z.1 ≤ 2*c := by
      rcases hxy with h|h
      · exact le_trans (min_le_right _ _) (by nlinarith)
      exact le_trans (min_le_left _ _) (by nlinarith [Nat.mul_le_mul_left t h])
    exact ⟨hh,abs_G_small (by omega : 2 < t) hx hy (by rw [hP,← heq];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hh 2)).trans hs)⟩

theorem large_even_twice {p d k : ℕ} (hp : p.Prime) (hd : 5 ≤ d)
    (h3 : ¬3 ∣ 2*d*p) (hl : 3^(k+1)*(2*d) < p) (hu : p ≤ 2*(3^(k+1)*(2*d))) :
    a (3^k*(2*d*p)) ≠ 1 := by
  apply even_twice_general hp.pos hd h3 hl hu
  intro x y heq hx hx'
  have hh := even_tail_small (t:=3) hp (by omega) (by decide) (rfl : 3*d=3*d) heq hx hx'
  omega


lemma top_side {t g y : ℕ} (hy : 1 < y) (ht : y+1<t) (hg : 0 < g) (k : ℕ)
    (h : y ≤ 3^k) (he : t=3^(k+2)) :
    ∃ z : ℤ, z ≡ 1 [ZMOD 27] ∧
      G (t*g) y * ((y:ℤ)-1) = -((t:ℤ)*g*z) := by
  have htg : y+1 < t*g := ht.trans_le (Nat.le_mul_of_pos_right _ hg)
  have hd : 0 < t*g := by omega
  refine ⟨_,alt_many (d:=t*g-1) (b:=k) (m:=2) (i:=y-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel hd,he];exact dvd_mul_right _ _) (by omega),?_⟩
  rw [G_F hy htg,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (by omega : 1 ≤ y),F_mul hd hy,
    Nat.cast_mul,Nat.cast_one]

lemma top_weight {p k r : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (h : 9*p^(r+1) ≤ 3^(k+1)) (ht : 2*p^(r+2)<3*3^(k+1))
    (he : a (3^k*p^(r+2))=1)
    (W V : ℤ) (w : ℕ → ℤ)
    (hw : ∀ i : ℕ, 0 < i → i ≤ r+1 → w i * ((p:ℤ)^i-1) = W)
    (hv : V*((p:ℤ)^(r+2)+1)=W) :
    ∃ u : ℤ, u ≡ 1 [ZMOD 3] ∧
      (∑ j ∈ range (r+1), w (j+1)*(p:ℤ)^(r-j+1)) + V*u ≡ 0 [ZMOD 27] := by
  let t := 3^(k+1)
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have hpow : 0 < p^(r+1) := by positivity
  have hk : k+1=k-1+2 := by
    by_cases h1 : k=0
    · rw [h1] at h;omega
    omega
  have h9 : p^(r+1) ≤ 3^(k-1) := by rw [hk,pow_add 3] at h;omega
  obtain ⟨hlt,hi⟩ := inner_endpoint hp hp3 hp2 he
  obtain ⟨u,hu,hu'⟩ := cube_end (M:=p^(r+2)) (k:=k) (by omega) (by omega)
  rw [Nat.cast_pow p] at hu'
  refine ⟨u,hu,?_⟩
  have ht0 : 0 < t := by unfold t;positivity
  have hs : (∑ j ∈ range (r+1), G (t*p^(r-j+1)) (1*p^(j+1))*W) ≡
      (∑ j ∈ range (r+1), -((t:ℤ)*(w (j+1)*(p:ℤ)^(r-j+1)))) [ZMOD (t:ℤ)*27] := by
    apply Int.ModEq.sum
    intro j hj
    have hj' := mem_range.mp hj
    have h1 := Nat.pow_le_pow_right hp0 (show j+1 ≤ r+1 by omega)
    obtain ⟨z,hz,hz'⟩ := top_side (t:=t) (one_lt_pow₀ hp1 (by omega : j+1 ≠ 0))
      (by unfold t;omega) (by positivity : 0 < p^(r-j+1)) (k-1) (h1.trans h9) (by unfold t;rw [hk])
    rw [Nat.cast_pow p,Nat.cast_pow p] at hz'
    rw [one_mul,← hw (j+1) (by omega) (by omega),mul_comm (w _),← mul_assoc,hz']
    have hh := (hz.mul_left (w (j+1)*(p:ℤ)^(r-j+1))).mul_left' (c:=(t:ℤ))
    convert! hh.neg using 1 <;> ring
  rw [← sum_mul,sum_neg_distrib,← mul_sum] at hs
  change inner p r (3^(k+1)) 1 * W ≡ _ [ZMOD _] at hs
  rw [hi,← hv,mul_comm V,← mul_assoc,hu'] at hs
  have h1 := hs.symm.neg
  rw [neg_neg] at h1
  have h2 := h1.add_right ((t:ℤ)*(V*u))
  rw [← mul_add,show -(↑(3^(k+1):ℕ)*u*V)+(t:ℤ)*(V*u)=0 by dsimp [t];ring] at h2
  exact Int.ModEq.mul_left_cancel' (by positivity : (t:ℤ) ≠ 0) (by rw [mul_zero];exact h2)


def wsum (w : ℤ → ℕ → ℤ) (r : ℕ) (x u : ℤ) : ℕ → ℤ
  | 0 => w x 0*u
  | i+1 => wsum w r x u i + w x (i+1)*x^(r-i+1)

lemma wsum_eq (w : ℤ → ℕ → ℤ) (r : ℕ) (x u : ℤ) (n : ℕ) :
    wsum w r x u n = (∑ j ∈ range n,w x (j+1)*x^(r-j+1)) + w x 0*u := by
  induction n with
  | zero => simp [wsum]
  | succ n ih => rw [wsum,ih,sum_range_succ,add_right_comm]

theorem weight_test {p k r c : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (h : 9*p^(r+1) ≤ 3^(k+1)) (ht : 2*p^(r+2)<3*3^(k+1))
    (hc : p ≡ c [MOD 3]) (w : ℤ → ℕ → ℤ)
    (hw : ∀ i : ℕ, 0 < i → i ≤ r+1 →
      w p i * ((p:ℤ)^i-1) = w p 0*((p:ℤ)^(r+2)+1))
    (hm : ∀ x y : ℤ, x ≡ y [ZMOD 27] → ∀ i : ℕ, i ≤ r+1 → w x i ≡ w y i [ZMOD 27])
    (hf : ∀ i j : Fin 27, i.val%3=c%3 → j.val%3=1 →
      ¬wsum w r i.val j.val (r+1) ≡ 0 [ZMOD 27]) :
    a (3^k*p^(r+2)) ≠ 1 := by
  intro he
  obtain ⟨u,hu,h0⟩ := top_weight hp hp3 hp2 h ht he _ (w p 0) (w p) hw rfl
  let i : Fin 27 := ⟨p%27,by omega⟩
  let j : Fin 27 := ⟨(u%27).toNat,by omega⟩
  have hi : (p:ℤ) ≡ i.val [ZMOD 27] := by dsimp [i];simp [Int.ModEq]
  have hj : u ≡ j.val [ZMOD 27] := by dsimp [j];simp [Int.ModEq];omega
  have hh := hf i j (by dsimp [i];rw [Nat.ModEq] at hc;omega)
    (by dsimp [j];rw [Int.ModEq] at hu;omega)
  apply hh
  rw [wsum_eq]
  apply Int.ModEq.trans _ h0
  refine Int.ModEq.add (Int.ModEq.sum ?_) ((hm _ _ hi 0 (by omega)).mul hj).symm
  intro z hz
  have := mem_range.mp hz
  exact ((hm _ _ hi (z+1) (by omega)).mul (hi.pow _)).symm


def eighthWeight (x : ℤ) (i : ℕ) :=
  let a := x+1
  let b := x^2+x+1
  let c := x^2+1
  let d := x^4+x^3+x^2+x+1
  let e := x^3+1
  let f := x^6+x^5+x^4+x^3+x^2+x+1
  let g := x^8+1
  match i with
  | 0 => a*b*c*d*e*f*(x-1)
  | 1 => a*b*c*d*e*f*g
  | 2 => b*c*d*e*f*g
  | 3 => a*c*d*e*f*g
  | 4 => b*d*e*f*g
  | 5 => a*b*c*e*f*g
  | 6 => a*c*d*f*g
  | _ => a*b*c*d*e*g

set_option maxHeartbeats 800000 in
lemma eighth_identity (x : ℤ) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 7) :
    eighthWeight x i*(x^i-1)=eighthWeight x 0*(x^8+1) := by
  interval_cases i <;> simp only [eighthWeight] <;> ring

lemma eighth_test : ∀ i j : Fin 27, i.val%3=1%3 → j.val%3=1 →
    ¬wsum eighthWeight 6 i.val j.val 7 ≡ 0 [ZMOD 27] := by decide +kernel

set_option maxHeartbeats 800000 in
lemma eighth_mod (x y : ℤ) (h : x ≡ y [ZMOD 27]) (i : ℕ) (hi : i ≤ 7) :
    eighthWeight x i ≡ eighthWeight y i [ZMOD 27] := by
  interval_cases i <;> simp only [eighthWeight] <;>
    repeat' first | exact h | exact Int.ModEq.refl _ | apply Int.ModEq.mul | apply Int.ModEq.add |
      apply Int.ModEq.sub | apply Int.ModEq.pow

theorem cofactor_eighth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^8) ≠ 1 := by
  intro he
  obtain ⟨_,hp',_,b,m,heq,hb,hu,ht⟩ := even_restriction (s:=4) hp hp3 (by decide) he
  have hb8 : b=8 := by
    by_contra! h
    have h6 : b=6 := by omega
    rw [h6] at heq hu ht
    exact even_middle_exclude (s:=4) hp hp3 (by decide) heq ht hu he
  rw [hb8] at ht
  have hm : 3^(k+1) < p^8 := (inner_endpoint (r:=6) hp hp3 (by omega) he).1
  have h9 : 9*p^7 ≤ 3^(k+1) := by
    nlinarith [Nat.mul_le_mul_right (p^7) hp']
  rcases three_classes hp hp3 with hc|hc
  · exact weight_test (r:=6) hp hp3 (by omega) h9 ht hc eighthWeight
      (eighth_identity _) eighth_mod eighth_test he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_power_gap (a:=1) (r:=8) hp hp3 (hp.odd_of_ne_two (by omega))
    (by decide) h1 h2 (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 2^8+1)
      ((((hc.pow 8).add_right 1).dvd_iff (dvd_refl _)).mp hh))
    (by change p^7 < _;have := pow_pos hp.pos 7;omega) hm he


def fifthWeight (x : ℤ) (i : ℕ) :=
  let a := x+1
  let b := x^2+x+1
  let c := x^2+1
  let d := x^4-x^3+x^2-x+1
  match i with
  | 0 => (x-1)*c*b
  | 1 => a*c*b*d
  | 2 => c*b*d
  | 3 => a*c*d
  | _ => b*d

lemma fifth_identity (x : ℤ) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 4) :
    fifthWeight x i*(x^i-1)=fifthWeight x 0*(x^5+1) := by
  interval_cases i <;> simp only [fifthWeight] <;> ring

lemma fifth_mod (x y : ℤ) (h : x ≡ y [ZMOD 27]) (i : ℕ) (hi : i ≤ 4) :
    fifthWeight x i ≡ fifthWeight y i [ZMOD 27] := by
  interval_cases i <;> simp only [fifthWeight] <;>
    repeat' first | exact h | exact Int.ModEq.refl _ | apply Int.ModEq.mul | apply Int.ModEq.add |
      apply Int.ModEq.sub | apply Int.ModEq.pow | apply Int.ModEq.neg

lemma fifth_test : ∀ i j : Fin 27, i.val%3=2%3 → j.val%3=1 →
    ¬wsum fifthWeight 3 i.val j.val 4 ≡ 0 [ZMOD 27] := by decide +kernel

def seventhWeight (x : ℤ) (i : ℕ) :=
  let a := x+1
  let b := x^2+x+1
  let c := x^2+1
  let d := x^4+x^3+x^2+x+1
  let e := x^3+1
  let g := x^7+1
  match i with
  | 0 => a*b*c*d*e*(x-1)
  | 1 => a*b*c*d*e*g
  | 2 => b*c*d*e*g
  | 3 => a*c*d*e*g
  | 4 => b*d*e*g
  | 5 => a*b*c*e*g
  | _ => a*c*d*g

set_option maxHeartbeats 600000 in
lemma seventh_identity (x : ℤ) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 6) :
    seventhWeight x i*(x^i-1)=seventhWeight x 0*(x^7+1) := by
  interval_cases i <;> simp only [seventhWeight] <;> ring

lemma seventh_mod (x y : ℤ) (h : x ≡ y [ZMOD 27]) (i : ℕ) (hi : i ≤ 6) :
    seventhWeight x i ≡ seventhWeight y i [ZMOD 27] := by
  interval_cases i <;> simp only [seventhWeight] <;>
    repeat' first | exact h | exact Int.ModEq.refl _ | apply Int.ModEq.mul | apply Int.ModEq.add |
      apply Int.ModEq.sub | apply Int.ModEq.pow

lemma seventh_test : ∀ i j : Fin 27, i.val%3=1%3 → j.val%3=1 →
    ¬wsum seventhWeight 5 i.val j.val 6 ≡ 0 [ZMOD 27] := by decide +kernel


theorem high_period_gap {p k r d a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : d*3^a < r) (hj' : r ≤ 2*(d*3^a)) (he : ¬d*3^a ∣ 2*r)
    (ht : p^(r-1) < 3^(k+1)) (hm : 3^(k+1) < p^r) :
    OMA.S_oeis_a268298.a (3^k*p^r) ≠ 1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hr : 0 < r := by omega
  have hh : ¬3^(padicValNat 3 (p^d-1)+a) ∣ p^r+1 := by
    intro h
    apply he
    apply (three_period hp.one_lt h3 hd hd1 hd2 (by omega : 0 < 2*r)).mp
    rw [two_mul,pow_add p]
    have hm := one_lt_pow₀ hp.one_lt hr.ne'
    rw [show p^r*p^r-1=(p^r+1)*(p^r-1) by
      rw [Nat.mul_sub, mul_one,add_mul,one_mul]
      have := Nat.le_mul_of_pos_right (p^r+1) (by omega : 0 < p^r)
      omega]
    exact dvd_mul_of_dvd_left h _
  have hv := three_period (a:=a) hp.one_lt h3 hd hd1 hd2 (by positivity : 0 < d*3^a)
  refine power_unique_three hp hp3 ho (by positivity) hj ht hm (hv.mpr (dvd_refl _))
    hh ?_
  intro i hi hir hij h
  obtain ⟨z,hz⟩ := (three_period hp.one_lt h3 hd hd1 hd2 hi).mp h
  have hz2 : 2 ≤ z := by
    by_contra! h
    interval_cases z <;> simp_all only [mul_zero,mul_one] <;> omega
  have hle := Nat.mul_le_mul_left (d*3^a) hz2
  omega


lemma small_odd_high : ∀ p : Fin 14, p.val.Prime → 5 ≤ p.val →
    ∀ i : Fin 18, ∀ s : Fin 4, 2 ≤ s.val →
    let t := 3^i.val
    2*p.val^(2*s.val+1)<3*t → t<p.val^(2*s.val+1) →
    ¬p.val ∣ t+t/p.val ∧ ¬p.val^s.val ∣ t-1 := by decide +kernel

lemma pow_odd_high {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 2 ≤ s) (hs' : s ≤ 3) (ht : 2*p^(2*s+1)<3*3^(k+1))
    (he : a (3^k*p^(2*s+1))=1) :
    14 ≤ p ∧ 9*p^(2*s) ≤ 3^(k+1) ∧ 3^(k+1)<p^(2*s+1) := by
  have hp2 : p ≠ 2 := by intro h;subst p;exact cofactor_power_two k _ he
  have hp5 : 5 ≤ p := by obtain ⟨v,hv⟩ := hp.odd_of_ne_two hp2;have := hp.two_le;omega
  have hlt : 3^(k+1)<p^(2*s+1) := by
    rw [show 2*s+1=2*s-1+2 by omega] at he ⊢
    exact (inner_endpoint hp hp3 hp2 he).1
  have h14 : 14 ≤ p := by
    by_contra! hn
    have hi : k+1 < 18 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) h
      have := (Nat.pow_le_pow_left hn.le (2*s+1)).trans
        (Nat.pow_le_pow_right (by decide : 0 < 14) (by omega : 2*s+1 ≤ 7))
      omega
    obtain ⟨h1,h2⟩ := small_odd_high ⟨p,hn⟩ hp hp5 ⟨k+1,hi⟩ ⟨s,by omega⟩ hs ht hlt
    rcases (pure_odd_obstruction hp hp3 hp2 (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
    · exact h1 h.1
    exact h2 ⟨v,hv⟩
  exact ⟨h14,by rw [pow_succ p] at ht;have := Nat.mul_le_mul_left (p^(2*s)) h14;omega,hlt⟩

theorem cofactor_fifth_top {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ht : 2*p^5<3*3^(k+1)) : a (3^k*p^5) ≠ 1 := by
  intro he
  obtain ⟨hp',h9,hm⟩ := pow_odd_high (s:=2) hp hp3 (by decide) (by decide) ht he
  rcases three_classes hp hp3 with hc|hc
  · have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    exact high_period_gap (a:=1) (r:=5) hp hp3 (hp.odd_of_ne_two (by omega))
      (by decide) h1 (fun _ _ => one_dvd _) (by decide) (by decide) (by decide)
      (by change p^4 < _;change 9*p^4 ≤ _ at h9;have := pow_pos hp.pos 4;omega) hm he
  exact weight_test (r:=3) hp hp3 (by omega) h9 ht hc fifthWeight
    (fifth_identity _) fifth_mod fifth_test he

theorem cofactor_seventh_top {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ht : 2*p^7<3*3^(k+1)) : a (3^k*p^7) ≠ 1 := by
  intro he
  obtain ⟨hp',h9,hm⟩ := pow_odd_high (s:=3) hp hp3 (by decide) (by decide) ht he
  rcases three_classes hp hp3 with hc|hc
  · exact weight_test (r:=5) hp hp3 (by omega) h9 ht hc seventhWeight
      (seventh_identity _) seventh_mod seventh_test he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_period_gap (a:=1) (r:=7) hp hp3 (hp.odd_of_ne_two (by omega))
    (by decide) h1 h2 (by decide) (by decide) (by decide)
    (by change p^6 < _;change 9*p^6 ≤ _ at h9;have := pow_pos hp.pos 6;omega) hm he


lemma choose_shift_pow {p a b x n k : ℕ} (hp : p.Prime)
    (hd : p^(a+b) ∣ x) (hk : k ≤ p^b) (ha : 0 < a) :
    (↑((x+n).choose k) : ℤ) ≡ ↑(n.choose k) [ZMOD (p:ℤ)^a] := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    Nat.choose_zero_right,Nat.sub_zero,one_mul,Nat.cast_add,Nat.cast_sum,
    Int.modEq_iff_dvd,sub_add_cancel_right,dvd_neg]
  apply dvd_sum
  intro i hi
  have hp0 := hp.pos
  have hi' := mem_range.mp hi
  have hl : i+1 < p^(b+1) := lt_of_le_of_lt (by omega : i+1 ≤ p^b)
    (pow_lt_pow_right₀ hp.one_lt (by omega))
  have h : p^a ∣ x.choose (i+1) := by
    have hv := prime_split_aux hp (b+1) (a-1) (i+1) (x.choose (i+1))
      (Nat.not_dvd_of_pos_of_lt (by omega) hl) (by
        rw [show b+1+(a-1)=a+b by omega]
        cases x with
        | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < i+1)]
        | succ x =>
          rw [mul_comm,← Nat.add_one_mul_choose_eq]
          exact dvd_mul_of_dvd_left hd _)
    rwa [Nat.sub_add_cancel ha] at hv
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_left (by exact_mod_cast h) _

lemma even_third_hi {p t a b : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^5 < t) (hd : p^5 ∣ t-1)
    (ha : 3 ≤ a) (hb : 5 ≤ b) (hab : a+b=10) :
    G (t*p^a) (p^b) ≡ (p:ℤ)^b * ↑((p^a).choose (p^b)) [ZMOD (p:ℤ)^8] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have hbig : p^b+1 < t*p^a := by
    have h1 := Nat.pow_le_pow_right hp0 (by omega : b+1 ≤ 5+a)
    rw [pow_succ,pow_add p 5] at h1
    have h2 := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < p^a)
    nlinarith [hp.one_lt,show 0 < p^b by positivity]
  rw [G_F (one_lt_pow₀ hp.one_lt (by omega)) hbig]
  apply ((F_D_mod hp (by omega : 0 < a) (by omega : 0 < b)
    (dvd_mul_left (p^a) t) (dvd_refl (p^b)) (by positivity) (by positivity)).of_dvd
    (pow_dvd_pow _ (by omega : 8 ≤ a+b))).trans
  have hev : Even (p^b-1) := by obtain ⟨v,hv⟩ := ho.pow (n:=b);exact ⟨v,by omega⟩
  rw [D,hev.neg_one_pow,one_mul,Nat.cast_pow]
  obtain ⟨v,hv⟩ := hd
  have h : (p:ℤ)^(8-b) ∣ ↑((p^a).choose (p^b)) - (↑((t*p^a).choose (p^b)) : ℤ) := by
    have ht' : t*p^a=p^(5+a)*v+p^a := by rw [show t=p^5*v+1 by omega,pow_add];ring
    rw [ht']
    exact (choose_shift_pow hp (b:=b)
      (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : 8-b+b ≤ 5+a)) v)
      le_rfl (by omega : 0 < 8-b)).dvd
  rw [Int.modEq_iff_dvd,← mul_sub,show (p:ℤ)^8=(p:ℤ)^b*p^(8-b) by
    rw [← pow_add,Nat.add_sub_of_le (by omega : b ≤ 8)]]
  exact mul_dvd_mul_left _ h

lemma even_third_lo {p t a b : ℕ} (hp : p.Prime)
    (ht : p^5 < t) (hd : p^5 ∣ t-1)
    (ha : 6 ≤ a) (hb : 3 ≤ b) (hab : a+b=10) :
    G (t*p^a) (p^b) ≡ (p:ℤ)^a [ZMOD (p:ℤ)^8] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have ht1 := Nat.pow_le_pow_right hp0 (by omega : b ≤ 5)
  have hd0 : 0 < t*p^a := by positivity
  have h1 : 1 < p^b := one_lt_pow₀ hp.one_lt (by omega)
  have hb' : p^b+1 < t*p^a := by
    nlinarith [one_lt_pow₀ hp.one_lt (by omega : a ≠ 0)]
  rw [G_F h1 hb']
  have hh := F_mul hd0 h1
  rw [Nat.cast_sub (by omega : 1 ≤ p^b),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_one] at hh
  have hz := alt_many (d:=t*p^a-1) (b:=b) (m:=2) hp
    (by rw [Nat.sub_add_cancel hd0];exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    (by omega : p^b-2 < p^b)
  have hm := (hz.mul_left' (c:=(p:ℤ)^a)).mul_left (t:ℤ)
  rw [← mul_assoc,← neg_eq_iff_eq_neg.mpr hh,← pow_add] at hm
  apply unit_cancel_mod hp (d:=1-(p:ℤ)^b)
    (by rw [sub_right_comm,sub_self,zero_sub,dvd_neg];exact dvd_pow_self _ (by omega))
  rw [← neg_sub ((p:ℤ)^b) 1,mul_neg]
  apply (hm.of_dvd (pow_dvd_pow _ (by omega : 8 ≤ a+(2+1)))).trans
  rw [Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hd
  rw [show t=p^5*v+1 by omega]
  push_cast
  rw [show (p:ℤ)^a * -(↑p^b-1) - (↑p^5*↑v+1)*(↑p^a*1) =
    -(↑p^(a+b)+↑p^(a+5)*(v:ℤ)) by rw [pow_add,pow_add];ring,dvd_neg]
  exact dvd_add (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)


lemma even_third_seed {p t : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^5 < t) (hd : p^5 ∣ t-1) :
    inner p 8 t 1 ≡ (p:ℤ)^5*(1+p+p^2) [ZMOD (p:ℤ)^8] := by
  have hp0 := hp.pos
  have ht0 : 0 < t := by omega
  have lo (a b : ℕ) (ha : 8 ≤ a) (hb : 0 < b) :
      G (t*p^a) (p^b) ≡ 0 [ZMOD (p:ℤ)^8] :=
    G_both hp (by decide) (dvd_mul_of_dvd_right (pow_dvd_pow _ ha) _)
      (dvd_pow_self _ hb.ne') (by positivity) (by positivity)
  have hi (a b : ℕ) (ha : 0 < a) (hb : 8 ≤ b) :
      G (t*p^a) (p^b) ≡ 0 [ZMOD (p:ℤ)^8] := by
    rw [G_swap]
    simpa only [neg_zero] using (G_both hp (by decide : 0 < 8) (pow_dvd_pow p hb)
      (dvd_mul_of_dvd_right (dvd_pow_self p ha.ne') t) (by positivity) (by positivity)).neg
  have h1 := (lo 9 1 (by decide) (by decide)).add (lo 8 2 (by decide) (by decide))
  have h2 := h1.add (even_third_lo (a:=7) (b:=3) hp ht hd (by decide) (by decide) (by decide))
  have h3 := h2.add (even_third_lo (a:=6) (b:=4) hp ht hd (by decide) (by decide) (by decide))
  have h4 := h3.add (even_third_hi (a:=5) (b:=5) hp ho ht hd (by decide) (by decide) (by decide))
  have h5 := h4.add (even_third_hi (a:=4) (b:=6) hp ho ht hd (by decide) (by decide) (by decide))
  have h6 := h5.add (even_third_hi (a:=3) (b:=7) hp ho ht hd (by decide) (by decide) (by decide))
  have h := (h6.add (hi 2 8 (by decide) (by decide))).add (hi 1 9 (by decide) (by decide))
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul] 
  rw [Nat.choose_self,Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 4 < 6)),
    Nat.choose_eq_zero_of_lt (pow_lt_pow_right₀ hp.one_lt (by decide : 3 < 7))] at h
  convert! h using 1
  push_cast
  ring

lemma even_third {p t s : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : p^5 < t) (hd : p^5 ∣ t-1) (hs : 5 ≤ s) :
    inner p (2*s-2) t 1 ≡ (p:ℤ)^s*(1+p+p^2) [ZMOD (p:ℤ)^(s+3)] := by
  induction s, hs using Nat.le_induction with
  | base => exact even_third_seed hp ho ht hd
  | succ s hs ih =>
    rw [show 2*(s+1)-2=2*s-2+2 by omega]
    have hh := inner_lift hp (by omega : 0 < t) (by decide : 0 < 1) (2*s-2)
    apply (hh.of_dvd (pow_dvd_pow _ (by omega : s+1+3 ≤ 2*s-2+3))).trans
    have h := ih.mul_right' (c := (p:ℤ))
    rw [← pow_succ,mul_right_comm ((p:ℤ)^s),← pow_succ] at h
    exact h

lemma signed_step {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    F (x-1) (y+1) = F (x-1) y + F x (y+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  simp only [F,Nat.succ_sub_one,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  ring

lemma second_block {p b t : ℕ} (hp : p.Prime) (ht : 0 < t) (hu : t ≤ 2*p^b) :
    ∃ e : ℕ, e ≤ 1 ∧ F (p^(b+2)-1) t ≡ 1-(p:ℤ)^2*e [ZMOD (p:ℤ)^3] := by
  have hp0 := hp.pos
  have hm : 0 < p^(b+2) := by positivity
  have h1 (j : ℕ) (hj : 0 < j) (h : j ≤ p^b) :
      F (p^(b+2)-1) j ≡ 1 [ZMOD (p:ℤ)^3] := by
    exact alt_many (m:=2) (b:=b) hp (by rw [Nat.sub_add_cancel hm]) (by omega)
  by_cases h : t ≤ p^b
  · exact ⟨0,by decide,by simpa using h1 t ht h⟩
  refine ⟨1,by decide,?_⟩
  have h0 : 0 < p^b := by positivity
  have hh := constant_block (m:=2) (b:=b) hp (by omega : 0 < p^b+1) (by omega : p^b+1 ≤ t)
    (by
      intro i hi hi'
      rintro ⟨j,rfl⟩
      rcases lt_or_ge j 2 with h|h
      · have := Nat.mul_le_mul_left (p^b) (show j ≤ 1 by omega);omega
      have := Nat.mul_le_mul_left (p^b) h;omega)
  have h2 := F_shift_id hm h0
  rw [Nat.cast_pow,Nat.cast_pow,pow_add (p:ℤ)] at h2
  have h3 : F (p^(b+2)) (p^b+1) = -(F (p^(b+2)-1) (p^b)*(p:ℤ)^2) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^b ≠ 0)
    linear_combination h2
  have h4 := h1 _ h0 le_rfl
  rw [signed_step hm h0,h3,← sub_eq_add_neg] at hh
  rw [Nat.cast_one,mul_one]
  exact hh.symm.trans (by simpa using h4.sub (h4.mul_right ((p:ℤ)^2)))


lemma even_third_residue {p k s v : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 5 ≤ s)
    (ht : 3^(k+1) ≤ 2*p^(2*s-2)) (hv : 3^(k+1)=1+p^s*v)
    (he : a (3^k*p^(2*s))=1) :
    ∃ e : ℕ, e ≤ 1 ∧ v+1 ≡ p+p^2*e [MOD p^3] := by
  let t := 3^(k+1)
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have hp2 : p ≠ 2 := by omega
  have ht1 : 1 < 3^(k+1) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
  have ht5 : p^5 < 3^(k+1) := by
    have h : 0 < v := by by_contra! h;rw [show v=0 by omega,mul_zero] at hv;omega
    have := Nat.pow_le_pow_right hp0 hs
    have := Nat.le_mul_of_pos_right (p^s) h
    omega
  have hd : p^5 ∣ 3^(k+1)-1 := (pow_dvd_pow p hs).trans ⟨v,by omega⟩
  have hi := inner_endpoint (r:=2*s-2) hp hp3 hp2 (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at hi
  have h := even_third hp (hp.odd_of_ne_two hp2) ht5 hd hs
  rw [hi.2] at h
  have heq := F_mul (by positivity : 0 < p^(2*s)) ht1
  change F (p^(2*s)) t * (↑(t-1) : ℤ) = -(↑(p^(2*s) : ℕ)*F (p^(2*s)-1) (t-1)) at heq
  have hv' : t-1=p^s*v := by unfold t;omega
  conv_lhs at heq => rw [hv',Nat.cast_mul,Nat.cast_pow]
  rw [Nat.cast_pow,two_mul,pow_add (p:ℤ)] at heq
  have h1 : F (p^(2*s)) t * (v:ℤ) = (p:ℤ)^s * (-F (p^(2*s)-1) (t-1)) := by
    apply mul_left_cancel₀ (by positivity : (p:ℤ)^s ≠ 0)
    rw [two_mul]
    linear_combination heq
  have hh := h.mul_right (v:ℤ)
  change F (p^(2*s)) t * (v:ℤ) ≡ _ [ZMOD _] at hh
  rw [h1,mul_assoc,pow_add (p:ℤ)] at hh
  have h2 := Int.ModEq.mul_left_cancel' (by positivity : (p:ℤ)^s ≠ 0) hh
  obtain ⟨e,he',h3⟩ := second_block (b:=2*s-2) hp (by unfold t;omega : 0 < t-1) (by unfold t;omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s)] at h3
  obtain ⟨z,hz⟩ := (h3.neg.symm.trans h2).dvd
  refine ⟨e,he',?_⟩
  suffices h : (v:ℤ)+1 ≡ (p:ℤ)+p^2*e [ZMOD (p:ℤ)^3] by exact_mod_cast h
  rw [Int.modEq_iff_dvd]
  refine ⟨((p:ℤ)-1)*z-v+e,?_⟩
  linear_combination ((p:ℤ)-1)*hz

lemma middle_three_size {p t v e s : ℕ} (hp : 256 ≤ p) (hs : 5 ≤ s)
    (hv : t=1+p^s*v) (he : e ≤ 1) (hmod : v+1 ≡ p+p^2*e [MOD p^3])
    (hl : 2*p^(s+3)<3*t) (hu : 2*t<3*p^(s+3)) :
    p^(s+3)+2*p ≤ t ∧ t*p+2*p ≤ p^(s+3)*p+t := by
  have hp0 : 0 < p := by omega
  have hps := Nat.pow_le_pow_right hp0 (by omega : 1 ≤ s)
  rw [pow_one] at hps
  have he2 := Nat.mul_le_mul_left (p^2) he
  rw [pow_add p s 3] at hl hu ⊢
  have hv1 : p+p^2*e < v+1 := by
    by_contra! h
    have hh : 3*(v+1) ≤ 2*p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  have hv2 : v+1 < (p+p^2*e)+2*p^3 := by
    by_contra! h
    have hh : 3*p^3 ≤ 2*v := by nlinarith
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hv1.le).mp hmod.symm
  have hj1 : j=1 := by
    rcases lt_trichotomy j 1 with h|h|h
    · rw [show j=0 by omega,mul_zero] at hj;omega
    · exact h
    have := Nat.mul_le_mul_left (p^3) h
    omega
  rw [hj1,mul_one] at hj
  have hv' : v+1=p^3+p+p^2*e := by omega
  have h1 : p^3+2 ≤ v := by omega
  have h2 : v*p+3 ≤ p^3*p+v := by
    interval_cases e <;> nlinarith [congrArg (· * p) hv']
  constructor
  · nlinarith [Nat.mul_le_mul_left (p^s) h1]
  nlinarith [Nat.mul_le_mul_left (p^s) h2,congrArg (· * p) hv]

theorem even_middle_three {p k s m : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hs : 5 ≤ s) (hm : 2*s=s+3+2*m)
    (hl : 2*p^(s+3)<3*3^(k+1)) (hu : 2*3^(k+1)<3*p^(s+3))
    (he : a (3^k*p^(2*s))=1) : False := by
  have hp0 := hp.pos
  have hp' := (even_restriction hp hp3 (by omega : 0 < s) he).2.1
  have ht : 3^(k+1) ≤ 2*p^(2*s-2) := by
    have := Nat.pow_le_pow_right hp0 (by omega : s+3 ≤ 2*s-2)
    omega
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) (by omega : 0 < s) he
  obtain ⟨e,he',heq⟩ := even_third_residue hp hp3 hs ht hv he
  obtain ⟨h2,h3⟩ := middle_three_size (by omega) hs hv he' heq hl hu
  apply near_right (j:=m-1) (m:=s+3+m) (k:=k) hp (by omega) _ _
    (by rw [show m-1+1+(s+3+m)=2*s by omega];exact he)
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+3)]
    have := Nat.mul_le_mul_right (p^m) h2
    nlinarith [Nat.le_mul_of_pos_right (2*p) (by positivity : 0 < p^m)]
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m),pow_add p (s+3)]
  have hh : p^m=p*p^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ m)]
  rw [hh,← mul_assoc,← mul_assoc]
  have := Nat.mul_le_mul_right (p^(m-1)) h3
  nlinarith [Nat.le_mul_of_pos_right (2*p) (by positivity : 0 < p^(m-1))]


theorem even_refined {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (he : a (3^k*p^(2*s))=1) :
    5 ≤ s ∧ 16389 ≤ p ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+4 ≤ b ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  obtain ⟨hs3,hp',_,b,m,hm,hb,hu,hl⟩ := even_restriction hp hp3 hs he
  have hs5 : 5 ≤ s := by
    by_contra! hh
    interval_cases s
    · exact cofactor_sixth hp hp3 k he
    exact cofactor_eighth hp hp3 k he
  refine ⟨hs5,hp',b,m,hm,?_,hu,hl⟩
  by_contra! hh
  rcases (by omega : b=s+2 ∨ b=s+3) with h|h
  · subst b
    exact even_middle_exclude hp hp3 (by omega) hm hl hu he
  subst b
  exact even_middle_three hp hp3 hs5 hm hl hu he

theorem cofactor_tenth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^10) ≠ 1 := by
  intro he
  obtain ⟨_,hp',b,m,heq,hb,_,ht⟩ := even_refined (s:=5) hp hp3 (by decide) he
  rw [show b=10 by omega] at ht
  have ho := hp.odd_of_ne_two (by omega)
  have hm : 3^(k+1) < p^10 := (inner_endpoint (r:=8) hp hp3 (by omega) he).1
  have h9 : p^9 < 3^(k+1) := by
    nlinarith [Nat.mul_le_mul_right (p^9) hp',pow_pos hp.pos 9]
  rcases three_classes hp hp3 with hc|hc
  · have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    exact high_period_gap (a:=2) (r:=10) hp hp3 ho (by decide) h1 (fun _ _ => one_dvd _)
      (by decide) (by decide) (by decide) h9 hm he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_period_gap (a:=1) (r:=10) hp hp3 ho (by decide) h1 h2
    (by decide) (by decide) (by decide) h9 hm he


lemma band_cancel {x y z a : ℕ} (ha : 0 < a)
    (hl : 2*(z*a)<x*a+1-y*a) (hu : 2*(x*a+1-y*a)<5*(z*a)) :
    y+2*z ≤ x ∧ 2*x < 2*y+5*z := by
  constructor
  · apply (Nat.mul_le_mul_right_iff ha).mp
    rw [add_mul,mul_assoc];omega
  apply (Nat.mul_lt_mul_right ha).mp
  rw [add_mul,mul_assoc,mul_assoc 2 y,mul_assoc 5 z];omega

lemma band_above {p t b : ℕ} (hp : 256 ≤ p) (hb : 3 ≤ b)
    (hl : p^b*p+2*t ≤ t*p) (hu : 2*(t*p) < 2*(p^b*p)+5*t) :
    p^b+2*p^(b-1)+3*p^(b-2) < t ∧ t < p^b+3*p^(b-1) := by
  have hp0 : 0 < p := by omega
  have hp1 : p^(b-1)*p=p^b := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have hp2 : p^(b-2)*p=p^(b-1) := by rw [← pow_succ,show b-2+1=b-1 by omega]
  have ht : p^b < t := by
    apply (Nat.mul_lt_mul_right hp0).mp
    have : 0 < t := by by_contra! h;rw [show t=0 by omega,zero_mul] at hu hl;omega
    omega
  have ht' : p^b+2*p^(b-1)<t := by
    apply (Nat.mul_lt_mul_right hp0).mp
    rw [add_mul,mul_assoc 2 _ p,hp1];omega
  constructor
  · apply (Nat.mul_lt_mul_right hp0).mp
    rw [add_mul,add_mul,mul_assoc 2 _ p,mul_assoc 3 _ p,hp1,hp2]
    omega
  by_contra! hn
  have h := Nat.mul_le_mul_right (p-3) hn
  rw [Nat.mul_sub,Nat.mul_sub,add_mul _ _ p,add_mul _ _ 3,mul_assoc 3 _ p,hp1] at h
  have h' := Nat.mul_le_mul_left (p^(b-1)) hp
  have := Nat.mul_le_mul_left t hp
  omega

theorem pure_band {p b m k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (hm : 0 < m) (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^b)
    (he : a (3^k*p^(b+2*m))=1) :
    let t := 3^(k+1)
    (t+2*p^(b-1)<p^b ∧ 2*p^b<2*t+5*p^(b-1)) ∨
    (p^b+2*p^(b-1)+3*p^(b-2) < t ∧ t < p^b+3*p^(b-1)) := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p^b := fun hd => by
    have := hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd);omega
  have ht3 : 3 ∣ 3^(k+1) := dvd_pow_self _ (by omega)
  obtain ⟨w,hw⟩ := (hp.odd_of_ne_two (by omega)).pow (n:=b)
  obtain ⟨z,hz⟩ := (by decide : Odd 3).pow (n:=k+1)
  have hm' : p ≤ p^m := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hm.ne')
  rcases lt_or_gt_of_ne (show 3^(k+1) ≠ p^b from fun h => hp3 (h ▸ ht3)) with h|h
  · left
    have h1 : 3^(k+1)+2 ≤ p^b := by omega
    have h2 : p^(b-1+m+1)=p^b*p^m := by rw [← pow_add,show b-1+m+1=b+m by omega]
    have hh := size_left (j:=b-1+m) (m:=m) (k:=k) hp hp'
      (by rw [h2];nlinarith [Nat.mul_le_mul_right (p^m) h1])
      (by rw [h2];nlinarith [Nat.mul_lt_mul_of_pos_right hl (by positivity : 0 < p^m)])
      (Nat.pow_le_pow_right hp0 (by omega))
      (by rw [show b-1+m+1+m=b+2*m by omega];exact he)
    rw [h2,pow_add p (b-1)] at hh
    have hc := band_cancel (by positivity : 0 < p^m) hh.1 hh.2
    exact ⟨lt_of_le_of_ne hc.1 (fun h => hp.not_dvd_one (by
      have ht' : p ∣ 3^(k+1) := (Nat.dvd_add_left (dvd_mul_of_dvd_right
        (dvd_pow_self p (by omega : b-1 ≠ 0)) 2)).mp (h.symm ▸ dvd_pow_self p (by omega : b ≠ 0))
      have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow ht')
      omega)),hc.2⟩
  right
  have h1 : p^b+2 ≤ 3^(k+1) := by omega
  have h2 : p^2 ≤ 3^(k+1) := (Nat.pow_le_pow_right hp0 (by omega : 2 ≤ b)).trans h.le
  have hh := size_right (j:=m-1) (m:=b+m) (k:=k) hp hp'
    (by rw [Nat.sub_add_cancel hm,pow_add p b];nlinarith [Nat.mul_le_mul_right (p^m) h1])
    (by rw [Nat.sub_add_cancel hm,pow_add p b];nlinarith [Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < p^m)])
    (h2.trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by rw [show m-1+1+(b+m)=b+2*m by omega];exact he)
  rw [Nat.sub_add_cancel hm,pow_add p b,
    show p^m=p*p^(m-1) by rw [← pow_succ',Nat.sub_add_cancel hm],
    ← mul_assoc (3^(k+1)) p,← mul_assoc (p^b) p] at hh
  have hc := band_cancel (by positivity : 0 < p^(m-1)) hh.1 hh.2
  exact band_above hp' hb hc.1 hc.2


lemma fourth_band_arith {p s v t e : ℕ} (hp : 256 ≤ p) (hs : 6 ≤ s)
    (hv : t=1+p^s*v) (he : e ≤ 1) (hmod : v+1 ≡ p+p^2*e [MOD p^3])
    (hl : 2*p^(s+4)<3*t)
    (h : (t+2*p^(s+3)<p^(s+4) ∧ 2*p^(s+4)<2*t+5*p^(s+3)) ∨
      (p^(s+4)+2*p^(s+3)+3*p^(s+2)<t ∧ t<p^(s+4)+3*p^(s+3))) : False := by
  have hp0 : 0 < p := by omega
  have hps := Nat.pow_le_pow_right hp0 (by omega : 1 ≤ s)
  rw [pow_one] at hps
  have hy : p+p^2*e ≤ 2*p^2 := by nlinarith [Nat.mul_le_mul_left (p^2) he]
  have hp2 : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  have hp3 : 256*p^3 ≤ p^4 := by nlinarith [Nat.mul_le_mul_right (p^3) hp]
  rw [pow_add p s 4] at hl h
  rw [pow_add p s 3,pow_add p s 2] at h
  have hv1 : p+p^2*e < v+1 := by
    by_contra! h
    have hh : 3*(v+1) ≤ 2*p^4 := by omega
    nlinarith [Nat.mul_le_mul_left (p^s) hh]
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hv1.le).mp hmod.symm
  have hje : v+1=p+p^2*e+p^3*j := by omega
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · have h3 : v+2*p^3 < p^4 := by
      apply (Nat.mul_lt_mul_left (by omega : 0 < p^s)).mp
      nlinarith
    have h4 : 2*p^4 ≤ 2*v+5*p^3 := by
      by_contra! hh
      nlinarith [Nat.mul_le_mul_left (p^s) hh]
    have hj2 : j+2<p := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^3)).mp
      rw [mul_add,← show p^4=p^3*p by ring]
      omega
    have := Nat.mul_le_mul_left (p^3) hj2
    rw [Nat.mul_succ, mul_add,← show p^4=p^3*p by ring] at this
    omega
  have h3 : p^4+2*p^3+3*p^2 ≤ v := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < p^s)).mp
    nlinarith
  have h4 : v < p^4+3*p^3 := by
    apply (Nat.mul_lt_mul_left (by omega : 0 < p^s)).mp
    nlinarith
  have hj2 : p+2<j := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^3)).mp
    rw [mul_add,← show p^4=p^3*p by ring];omega
  have := Nat.mul_le_mul_left (p^3) hj2
  rw [Nat.mul_succ,mul_add,← show p^4=p^3*p by ring] at this
  omega

theorem even_refined_four {p k s : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hs : 0 < s)
    (he : a (3^k*p^(2*s))=1) :
    6 ≤ s ∧ 16389 ≤ p ∧
    ∃ b m : ℕ, 2*s=b+2*m ∧ s+5 ≤ b ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1) := by
  obtain ⟨hs5,hp',b,m,hm,hb,hu,hl⟩ := even_refined hp hp3 hs he
  have hs6 : 6 ≤ s := by
    by_contra! hh
    rw [show s=5 by omega] at he
    exact cofactor_tenth hp hp3 k he
  refine ⟨hs6,hp',b,m,hm,?_,hu,hl⟩
  by_contra! hh
  rw [show b=s+4 by omega] at hu hl hm
  have ht : 3^(k+1) ≤ 2*p^(2*s-2) := by
    have := Nat.pow_le_pow_right hp.pos (by omega : s+4 ≤ 2*s-2)
    omega
  obtain ⟨v,hv,_,_,_⟩ := pure_even_obstruction hp hp3 (by omega) hs he
  obtain ⟨e,he',heq⟩ := even_third_residue hp hp3 hs5 ht hv he
  have h := pure_band hp (by omega) (by omega) (by omega : 0 < m) hl hu (by rwa [← hm])
  rw [show s+4-1=s+3 by omega,show s+4-2=s+2 by omega] at h
  exact fourth_band_arith (by omega) hs6 hv he' heq hl h
theorem cofactor_twelfth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^12) ≠ 1 := by
  intro he
  obtain ⟨_,hp',b,m,heq,hb,_,ht⟩ := even_refined_four (s:=6) hp hp3 (by decide) he
  rw [show b=12 by omega] at ht
  have ho := hp.odd_of_ne_two (by omega)
  have hm : 3^(k+1) < p^12 := (inner_endpoint (r:=10) hp hp3 (by omega) he).1
  have h9 : p^11 < 3^(k+1) := by
    nlinarith [Nat.mul_le_mul_right (p^11) hp',pow_pos hp.pos 11]
  rcases three_classes hp hp3 with hc|hc
  · have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    exact high_period_gap (a:=2) (r:=12) hp hp3 ho (by decide) h1 (fun _ _ => one_dvd _)
      (by decide) (by decide) (by decide) h9 hm he
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  exact high_power_gap (a:=1) (r:=12) hp hp3 ho (by decide) h1 h2
    (by decide) (by decide) (fun hh => (by decide : ¬3 ∣ 2^12+1)
      ((((hc.pow 12).add_right 1).dvd_iff (dvd_refl _)).mp hh)) h9 hm he


lemma digit_multiple {p t : ℕ} (hp : 0 < p) (hd : p ∣ t+t/p) :
    ∃ j : ℕ, t+(p-1)*(t%p)=p^2*j ∧ t ≤ p^2*j ∧ p^2*j < t+p^2 := by
  have h1 := Nat.mod_add_div t p
  have h2 := Nat.mod_lt t hp
  have hh : p ∣ t%p+t/p := (Nat.dvd_add_left (dvd_mul_right p (t/p))).mp (by
    rw [add_right_comm,h1];exact hd)
  obtain ⟨j,hj⟩ := hh
  have h : t+(p-1)*(t%p)=p^2*j := by
    rw [Nat.sub_mul,one_mul]
    have : t%p ≤ p*(t%p) := Nat.le_mul_of_pos_left _ hp
    nlinarith [Nat.sub_add_cancel this,congrArg (p * ·) hj]
  exact ⟨j,h,by omega,by nlinarith [Nat.mul_lt_mul_of_pos_left h2 hp,Nat.mul_le_mul_right (t%p) (Nat.sub_le p 1)]⟩

lemma odd_band_low {p t : ℕ} (hp : 256 ≤ p) (hu : t+2*p^2<p^3)
    (hl : 2*p^3<2*t+5*p^2) : ¬p^2 ∣ t-1 ∧ (p-1)^3<t := by
  have hh : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  constructor
  · rintro ⟨j,hj⟩
    have h : j+2 < p := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
      rw [mul_add,← show p^3=p^2*p by ring]
      omega
    have := Nat.mul_le_mul_left (p^2) h
    rw [Nat.mul_succ,mul_add,← show p^3=p^2*p by ring] at this
    nlinarith [show t=1+p^2*j by omega]
  have h : p^3+3*p=(p-1)^3+3*p^2+1 := by
    have hh : p-1+1=p := by omega
    generalize p-1=x at hh ⊢
    rw [← hh]
    ring
  nlinarith

lemma odd_band_high {p t : ℕ} (hp : 256 ≤ p) (ho : Odd p) (ht : Odd t)
    (hl : p^3+2*p^2+3*p<t) (hu : t<p^3+3*p^2) :
    ¬p^2 ∣ t-1 ∧ ¬p ∣ t+t/p := by
  obtain ⟨a,ha⟩ := ho
  obtain ⟨b,hb⟩ := ht
  constructor
  · rintro ⟨j,hj⟩
    have h : p+2<j := by
      apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
      rw [mul_add,← show p^3=p^2*p by ring]
      omega
    have := Nat.mul_le_mul_left (p^2) h
    rw [Nat.mul_succ,mul_add,← show p^3=p^2*p by ring] at this
    omega
  intro hd
  obtain ⟨j,hj,h1,h2⟩ := digit_multiple (by omega : 0 < p) hd
  have h3 : p+2 < j := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h4 : j < p+4 := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h5 : j=2*(a+2) := by omega
  rw [show p-1=2*a by omega,h5, mul_assoc, mul_left_comm (p^2) 2] at hj
  omega

lemma low_digit_divisor {p t : ℕ} (hp : 256 ≤ p) (hu : t+2*p^2<p^3)
    (hl : 2*p^3<2*t+5*p^2) (hd : p ∣ t+t/p) : p-1 ∣ t+1 := by
  obtain ⟨j,hj,h1,h2⟩ := digit_multiple (by omega : 0 < p) hd
  have h3 : p < j+3 := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h4 : j+1 < p := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h5 : p=j+2 := by omega
  have h6 : p-1 ∣ p^2*j+1 := by
    rw [h5,show j+2-1=j+1 by omega]
    exact ⟨j^2+3*j+1,by ring⟩
  apply (Nat.dvd_add_left (dvd_mul_right (p-1) (t%p))).mp
  rwa [add_right_comm,hj]

theorem odd_near_three {p s k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hs : 2 ≤ s)
    (hl : 2*p^3 < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^3)
    (he : a (3^k*p^(2*s+1))=1) :
    let t := 3^(k+1)
    (p-1)^3<t ∧ t+2*p^2<p^3 ∧ 2*p^3<2*t+5*p^2 ∧ p ≡ 2 [MOD 3] ∧
      p-1 ∣ t+1 ∧ ¬3 ∣ k+1 ∧ p ∣ t+t/p := by
  have ho := hp.odd_of_ne_two (by omega)
  have hto := (by decide : Odd 3).pow (n:=k+1)
  have hw := pure_band hp hp' (by decide : 3 ≤ 3) (by omega : 0 < s-1) hl hu
    (by rwa [show 3+2*(s-1)=2*s+1 by omega])
  have hv (hn : ¬p^2 ∣ 3^(k+1)-1) : p ∣ 3^(k+1)+3^(k+1)/p := by
    rcases (pure_odd_obstruction hp (by omega) (by omega) (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
    · exact h.1
    exact (hn ((pow_dvd_pow _ hs).trans ⟨v,hv⟩)).elim
  rcases hw with ⟨h1,h2⟩|⟨h1,h2⟩
  · change 3^(k+1)+2*p^2<p^3 at h1
    change 2*p^3<2*3^(k+1)+5*p^2 at h2
    obtain ⟨hn,ht⟩ := odd_band_low hp' h1 h2
    have hd := low_digit_divisor hp' h1 h2 (hv hn)
    refine ⟨ht,h1,h2,?_,hd,?_,hv hn⟩
    · rcases three_classes hp (by omega) with hc|hc
      · have h3 := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
        have h3' := h3.trans hd
        exact (Nat.prime_three.not_dvd_one ((Nat.dvd_add_right
          (dvd_pow_self _ (by omega : k+1 ≠ 0))).mp h3')).elim
      exact hc
    · rintro ⟨u,hu⟩
      rw [hu,mul_comm 3 u,pow_mul] at ht h1
      have h3 : 3^u<p := lt_of_not_ge (fun h => by have := Nat.pow_le_pow_left h 3;omega)
      exact ht.not_ge (Nat.pow_le_pow_left (by omega) _)
  have h := odd_band_high hp' ho hto (by simpa using h1) h2
  exact (h.2 (hv h.1)).elim


lemma five_adjacent {g : ℕ} (hg : 2 ≤ g) :
    (5*g).choose (3*g-1) ≤ 4*(5*g).choose (2*g-1) := by
  have h (j : ℕ) (hj : 2*g-1 ≤ j) : (5*g).choose (j+1) ≤ 2*(5*g).choose j := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < j+1)).mp
    rw [Nat.choose_succ_right_eq]
    nlinarith [Nat.mul_le_mul_left ((5*g).choose j) (by omega : 5*g-j ≤ 2*(j+1))]
  rw [← Nat.choose_symm (by omega : 3*g-1 ≤ 5*g),show 5*g-(3*g-1)=2*g+1 by omega]
  have h1 := h (2*g-1) le_rfl
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*g)] at h1
  have h2 := h (2*g) (by omega)
  omega

lemma fifteen_adjacent {g : ℕ} (hg : 4 ≤ g) :
    (15*g).choose (g-1) ≤ 20*(15*g).choose (g-2) := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < g-1)).mp
  have h := Nat.choose_succ_right_eq (15*g) (g-2)
  rw [show g-2+1=g-1 by omega] at h
  rw [h]
  nlinarith [Nat.mul_le_mul_left ((15*g).choose (g-2)) (by omega : 15*g-(g-2) ≤ 20*(g-1))]

set_option maxRecDepth 5000 in
lemma gap_five_compare {g : ℕ} (hg : 19 ≤ g) :
    (5*g).choose (3*g-1) ≤ (15*g).choose (g-2) := by
  by_cases h : 56 ≤ g
  · have h1 : 80*(5*g).choose (2*g-1) < (15*g).choose (1*g-1) :=
      weighted_pair (l:=39) (u:=29) h (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
    rw [one_mul] at h1
    have h2 := five_adjacent (by omega : 2 ≤ g)
    have h3 := fifteen_adjacent (by omega : 4 ≤ g)
    omega
  have ht : ∀ z : Fin 56, 19 ≤ z.val →
      shortC (5*z.val) (3*z.val-1) ≤ shortC (15*z.val) (z.val-2) := by decide +kernel
  rw [choose_short,choose_short]
  exact ht ⟨g,by omega⟩ hg

lemma gap_seven_compare {g : ℕ} (hg : 0 < g) :
    3*(21*g).choose (g-1) < (7*g).choose (3*g-1) := by
  by_cases h : 12 ≤ g
  · simpa only [one_mul] using weighted_pair (N:=7) (K:=3) (M:=21) (J:=1)
      (l:=119) (u:=56) (W:=3) h (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have ht : ∀ z : Fin 12, 0 < z.val →
      3*shortC (21*z.val) (z.val-1) < shortC (7*z.val) (3*z.val-1) := by decide +kernel
  rw [choose_short,choose_short]
  exact ht ⟨g,by omega⟩ hg


lemma gap_five_mag {g : ℕ} (hg : 19 ≤ g) :
    |G (5*g) (3*g)| ≤ (mag (5*g*(3*g)) (g-1) : ℤ) := by
  rw [G_F (by omega) (by omega),F,abs_mul]
  simp only [abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
  norm_cast
  rw [mag,show g-1-1=g-2 by omega]
  apply (gap_five_compare hg).trans
  exact Nat.choose_le_choose _ ((Nat.le_div_iff_mul_le (by omega : 0 < g-1)).mpr
    ((Nat.mul_le_mul_left (15*g) (Nat.sub_le g 1)).trans_eq (by ring)))

theorem gap_five {M g : ℕ} (h3 : ¬3 ∣ M) (heq : 5*g*g=M) (hg : 19 ≤ g)
    (h1 : ∀ x : ℕ, x ∣ M → x < 5*g → x ≤ g)
    (h2 : ∀ x : ℕ, x ∣ M → x < g → 5*x ≤ g) : a M ≠ 1 := by
  have hm : 0 < M := by rw [← heq];positivity
  suffices a (3^0*M) ≠ 1 by simpa using this
  refine pair_exclude (k:=0) (D:=5*g) (T:=3*g) (Q:=g) hm h3 heq ((mul_comm g _).trans heq)
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by norm_num;omega)) (by omega) (by omega)
    (by omega) (gap_five_mag hg) (by nlinarith) ?_
  intro x y hxy hx hx'
  have hd : x ∣ M := ⟨y,hxy.symm⟩
  have hy : y ∣ M := ⟨x,hxy.symm.trans (mul_comm _ _)⟩
  rcases lt_or_gt_of_ne hx with h|h
  · have := h2 x hd (lt_of_le_of_ne (h1 x hd h) hx')
    omega
  have hh : y < g := by
    by_contra! hn
    exact (Nat.mul_lt_mul_of_lt_of_le h hn (by omega : 0 < y)).ne (heq.trans hxy.symm)
  have := h2 y hy hh
  norm_num
  omega

lemma gap_negative {q g : ℕ} (hg : 0 < g) (hq : 7 ≤ q) :
    8*g^2 ≤ 3*g*(q*g) ∧
    (∑ i ∈ Ico 1 (g+1), mag (3*g*(q*g)) i) < mag (3*g*(q*g)) (3*g) := by
  have h9 : 9*g^2 ≤ 3*g*(q*g) := by nlinarith [Nat.mul_le_mul_right (g^2) hq]
  refine ⟨by omega,?_⟩
  by_cases h : q=7
  · subst q
    rw [sum_Ico_succ_top (by omega : 1 ≤ g)]
    have ht := mag_total hg h9
    rw [mag_prod hg (show 3*g*(7*g)=g*(21*g) by ring)] at ht ⊢
    rw [mag_prod (by omega : 0 < 3*g) rfl]
    have := gap_seven_compare hg
    omega
  have h8 : 8*g ≤ q*g := Nat.mul_le_mul_right _ (by omega)
  have hc : g ≤ cutoff (3*g) (q*g) := by unfold cutoff;split_ifs <;> omega
  apply lt_of_le_of_lt _ (cutoff_estimate (by omega : 3 ≤ 3*g) (by omega : 3*(3*g) ≤ 2*(q*g))).2
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) (fun _ _ _ => Nat.zero_le _)

theorem gap_seven {M q g : ℕ} (ho : Odd M) (h3 : ¬3 ∣ M)
    (heq : q*g*g=M) (hg : 0 < g) (hq : 7 ≤ q)
    (hgap : ∀ x : ℕ, x ∣ M → x < q*g → x ≤ g) : a M ≠ 1 := by
  intro he
  have he' : a (3^0*M)=1 := by simpa using he
  have h7 := Nat.mul_le_mul_right g hq
  have h := gap_negative hg hq
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists8 h3 he' (by omega : 1 < q*g) hg heq
    (min_eq_left (by norm_num;omega)) (show 3^(0+1)*M=3*g*(q*g) by rw [← heq];ring)
    (by omega) (by omega) h.1 h.2
  have hs := cross_sign ho (by decide : Odd 3) (dvd_refl _) h3 hx (by omega : 1 < q*g) hxy heq hn
  have hlt : x < q*g := by
    by_contra! hh
    have : g < y := by omega
    exact (Nat.mul_lt_mul_of_le_of_lt hh this (by omega : 0 < x)).ne (heq.trans hxy.symm)
  exact (hgap x ⟨y,hxy.symm⟩ hlt).not_gt (lt_of_lt_of_le hb (min_le_right _ _))


lemma group_previous {p q a r i s x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : q^a < p) (hi : 0 < i) (hia : i ≤ a)
    (hd : x ∣ q^a*p^r) (hx : x < q^i*p^s) : q*x ≤ q^i*p^s := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  obtain ⟨d,z,hd',hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hz
  obtain ⟨b,hb,rfl⟩ := (Nat.dvd_prime_pow hq).mp hd'
  rcases lt_trichotomy j s with hj'|hj'|hj'
  · have h1 : q^b*p^j ≤ p^s := calc
      _ ≤ p*p^j := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hq0 hb).trans h.le)
      _ ≤ _ := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 hj'
    exact Nat.mul_le_mul (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hi.ne')) h1
  · subst j
    have hbi := (Nat.mul_lt_mul_right (by positivity : 0 < p^s)).mp hx
    have hbi' : b < i := lt_of_not_ge (fun hh => hbi.not_ge (Nat.pow_le_pow_right hq0 hh))
    rw [← mul_assoc,← pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq0 hbi')
  · have h1 : q^i*p^s ≤ p^j := calc
      _ ≤ p*p^s := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hq0 hia).trans h.le)
      _ ≤ _ := by rw [← pow_succ'];exact Nat.pow_le_pow_right hp0 hj'
    exact (hx.not_ge (h1.trans (Nat.le_mul_of_pos_left _ (by positivity)))).elim

theorem group_square {p q i s k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hl : q^(2*i) < p) (hi : 0 < i) (ht : 3^(k+1)<q) :
    a (3^k*(q^(2*i)*p^(2*s))) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have ht3 : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ho := hq.odd_of_ne_two (by omega)
  have h5 : 5 ≤ q := by obtain ⟨v,hv⟩ := ho;omega
  have h3 : ¬3 ∣ q^(2*i) := fun h =>
    (hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).elim (by decide) (by omega)
  obtain ⟨ho',hc⟩ := large_odd_coprime hp (one_lt_pow₀ hq.one_lt (by omega : 2*i ≠ 0)) ho.pow h3 hl (2*s)
  let g := q^i*p^s
  have hqg : q ∣ g := dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') _
  have hg0 : 0 < g := by dsimp [g];positivity
  have hg := Nat.le_of_dvd hg0 hqg
  have heq : g*g=q^(2*i)*p^(2*s) := by dsimp [g];rw [two_mul,two_mul, pow_add,pow_add];ring
  have hh := fun x => @group_previous p q (2*i) (2*s) i s x hp hq hl hi (by omega)
  by_cases hk : k=0
  · rw [hk,pow_zero,one_mul]
    refine odd_divisor_gap ho' hc heq (by omega) le_rfl (by omega) ?_
    by_cases h : q=5
    · exact Or.inr ⟨h ▸ hqg,fun y hy hy' => by rw [← h];exact hh y hy hy'⟩
    exact Or.inl fun y hy hy' => (Nat.mul_le_mul_right y (by omega : 6 ≤ q)).trans (hh y hy hy')
  intro he
  obtain ⟨y,hy,hy',hy''⟩ := middle_odd_gap (by omega) ho' hc heq (by omega) le_rfl
    (by nlinarith : g < 3^(k+1)*g) he
  have hy0 := Nat.pos_of_dvd_of_pos hy (by positivity)
  exact (Nat.mul_lt_mul_of_pos_right ht hy0).not_ge ((hh y hy hy').trans hy'')


theorem group_odd {p q i s : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ q)
    (hl : q^(2*i+1) < p) (hi : 0 < i) (hs : 0 < s) :
    a (q^(2*i+1)*p^(2*s)) ≠ 1 := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have ho := hq.odd_of_ne_two (by omega)
  have h3 : ¬3 ∣ q^(2*i+1) := fun h =>
    (hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).elim (by decide) (by omega)
  obtain ⟨ho',hc⟩ := large_odd_coprime hp (one_lt_pow₀ hq.one_lt (by omega : 2*i+1 ≠ 0))
    ho.pow h3 hl (2*s)
  let g := q^i*p^s
  have hg : 19 ≤ g := by
    have h1 : q ≤ q^i := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hi.ne')
    have h2 : p ≤ p^s := Nat.le_of_dvd (by positivity) (dvd_pow_self _ hs.ne')
    have h3' : q^i ≤ q^(2*i+1) := Nat.pow_le_pow_right hq0 (by omega)
    exact le_trans (by decide : 19 ≤ 5*5) (Nat.mul_le_mul (by omega) (by omega))
  have heq : q*g*g=q^(2*i+1)*p^(2*s) := by
    dsimp [g];rw [pow_succ,two_mul,two_mul,pow_add,pow_add];ring
  have hgap (x : ℕ) (hd : x ∣ q^(2*i+1)*p^(2*s)) (hx : x < q*g) : x ≤ g := by
    apply (Nat.mul_le_mul_left_iff hq0).mp
    rw [show q*g=q^(i+1)*p^s by dsimp [g];rw [pow_succ',mul_assoc]] at hx ⊢
    exact group_previous hp hq hl (by omega) (by omega) hd hx
  by_cases h : q=5
  · have h2 (x : ℕ) (hd : x ∣ q^(2*i+1)*p^(2*s)) (hx : x < g) : 5*x ≤ g :=
      (Nat.mul_le_mul_right _ h5).trans (group_previous hp hq hl hi (by omega) hd hx)
    rw [h] at heq hgap h2 hc ⊢
    exact gap_five hc heq hg hgap h2
  have h7 : 7 ≤ q := by obtain ⟨v,hv⟩ := ho;omega
  exact gap_seven ho' hc heq (by omega) h7 hgap

theorem separated_powers {p q b r : ℕ} (hp : p.Prime) (hq : q.Prime) (h5 : 5 ≤ q)
    (hb : 0 < b) (hr : 2 ≤ r) (hl : q^b < p) :
    a (q^b*p^r) ≠ 1 := by
  have hqp : q < p := lt_of_le_of_lt (Nat.le_of_dvd (by positivity) (dvd_pow_self _ hb.ne')) hl
  rcases Nat.even_or_odd r with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,← two_mul]
    rcases Nat.even_or_odd b with ⟨i,hi⟩|⟨i,hi⟩
    · rw [hi,← two_mul] at hl ⊢
      simpa using group_square (s:=s) (k:=0) hp hq hl (by omega) (by norm_num;omega)
    rw [hi] at hl ⊢
    by_cases hi0 : i=0
    · simpa [hi0] using larger_power hp hq (by omega) (by omega) hqp (2*s)
    exact group_odd hp hq h5 hl (by omega) (by omega)
  rw [hs]
  exact odd_factor_all hp (one_lt_pow₀ hq.one_lt hb.ne') (hq.odd_of_ne_two (by omega)).pow
    (fun h => (hq.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h)).elim
      (by decide) (by omega)) hl (by omega)


lemma fifth_div_size {p t b : ℕ} (hp : 256 ≤ p)
    (ht : t+2*p^2+p*b=p^3+b) (hl : 2*p^3<2*t+5*p^2) :
    let U := p^2+2*p+b+4
    U ≤ (p^5+1)/t ∧ (p^5+1)/t < U+2 := by
  dsimp only
  have hp3 : 256*p^2 ≤ p^3 := by nlinarith [Nat.mul_le_mul_right (p^2) hp]
  have ht0 : 0 < t := by nlinarith
  have hb : 15*b ≤ 8*p := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left (p-1) hh,show p-1+1=p by omega,
      congrArg (fun x => x*b) (show p-1+1=p by omega : p-1+1=p),
      congrArg (fun x => x*p) (show p-1+1=p by omega : p-1+1=p)]
  have he : p^5+1+b^2+4*b =
      (p^2+2*p+b+4)*t+(3*b+8)*p^2+(b^2+2*b)*p+1 := by
    nlinarith only [congrArg (fun x => (p^2+2*p+b+4)*x) ht]
  have h1 : 3*(3*b+8) ≤ 5*p := by omega
  have h2 : 10*(b^2+2*b) ≤ 3*p^2 := by nlinarith [Nat.pow_le_pow_left hb 2]
  rw [Nat.le_div_iff_mul_le ht0,Nat.div_lt_iff_lt_mul ht0]
  constructor
  · nlinarith [Nat.mul_le_mul_right (p^2) (by omega : 8 ≤ 3*b+8)]
  nlinarith only [Nat.mul_le_mul_right (p^2) h1, Nat.mul_le_mul_right p h2,
    he,hl,hp3,show 256^2 ≤ p^2 from Nat.pow_le_pow_left hp _,Nat.zero_le (b^2),Nat.zero_le b]

lemma fifth_quotient {p t : ℕ} (hp : 256 ≤ p) (hc : p ≡ 2 [MOD 3]) (ht : 3 ∣ t)
    (hu : t+2*p^2<p^3) (hl : 2*p^3<2*t+5*p^2) (hd : p ∣ t+t/p) :
    ¬ (p^5+1)/t ≡ 2 [MOD 3] := by
  obtain ⟨j,hj,hj',hj''⟩ := digit_multiple (by omega : 0 < p) hd
  have h3 : p < j+3 := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h4 : j+1 < p := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < p^2)).mp
    rw [mul_add,← show p^3=p^2*p by ring];omega
  have h5 : p=j+2 := by omega
  have h6 : t+2*p^2+p*(t%p)=p^3+t%p := by
    have h7 := congrArg (fun x => x*(t%p)) (show p-1+1=p by omega)
    nlinarith [congrArg (fun x => p^2*x) h5]
  have hh := fifth_div_size hp h6 hl
  dsimp only at hh
  have ht3 : t ≡ 0 [MOD 3] := Nat.modEq_zero_iff_dvd.mpr ht
  have h7 := ((ht3.add ((hc.pow 2).mul_left 2)).add (hc.mul_right (t%p)))
  rw [h6] at h7
  have h8 := h7.symm.trans ((hc.pow 3).add_right (t%p))
  have h9 : t%p ≡ 0 [MOD 3] := by unfold Nat.ModEq at *;omega
  have h10 := (((hc.pow 2).add (hc.mul_left 2)).add h9).add_right 4
  unfold Nat.ModEq at *
  omega


def fifthPoly {R : Type*} [CommRing R] (p a b c d e : R) : R :=
  (p^4-p^3+p^2-p+1) *
    ((p^3-1)*(p^4+1)*((p+1)*p^4*a+p^3*b) +
      (p^2-1)*((p^4+1)*p^2*c+(p^3-1)*p*d)) +
    (p-1)*(p^3-1)*(p^4+1)*e

set_option maxHeartbeats 800000 in
lemma fifth_algebra {p t A B C D E a b c d e : ℤ} (ht : t ≠ 0)
    (h : A+B+C+D=E)
    (h1 : A*(p-1)=-(t*p^4*a)) (h2 : B*(p^2-1)=-(t*p^3*b))
    (h3 : C*(p^3-1)=-(t*p^2*c)) (h4 : D*(p^4+1)=-(t*p*d))
    (h5 : E*(p^5+1)=t*e) :
    fifthPoly p a b c d e = 0 := by
  apply mul_left_cancel₀ ht
  rw [mul_zero,fifthPoly]
  linear_combination
    -(p^2-1)*(p^4-p^3+p^2-p+1)*(p^3-1)*(p^4+1)*h +
    (p+1)*(p^4-p^3+p^2-p+1)*(p^3-1)*(p^4+1)*h1 +
    (p^4-p^3+p^2-p+1)*(p^3-1)*(p^4+1)*h2 +
    (p^2-1)*(p^4-p^3+p^2-p+1)*(p^4+1)*h3 +
    (p^2-1)*(p^4-p^3+p^2-p+1)*(p^3-1)*h4 -
    (p-1)*(p^3-1)*(p^4+1)*h5

lemma fifth_residue {p u : ℕ} {a b c d e : ℤ} (hc : p ≡ 2 [MOD 3])
    (hb : b ≡ 1 [ZMOD 3]) (he : e ≡ (u:ℤ) [ZMOD 3])
    (h : fifthPoly (p:ℤ) a b c d e = 0) : u ≡ 2 [MOD 3] := by
  have hh : ∀ x y z w : ZMod 3, fifthPoly 2 x 1 y z w = 0 → w = 2 := by decide +kernel
  have hp : (p : ZMod 3)=2 := by simpa using (ZMod.natCast_eq_natCast_iff p 2 3).mpr hc
  have hb' : (b : ZMod 3)=1 := by simpa using (ZMod.intCast_eq_intCast_iff b 1 3).mpr hb
  have he' : (e : ZMod 3)=(u : ZMod 3) := by simpa using (ZMod.intCast_eq_intCast_iff e (u:ℤ) 3).mpr he
  have h' := congrArg (fun x : ℤ => (x : ZMod 3)) h
  dsimp only [fifthPoly] at h'
  push_cast at h'
  rw [hp,hb',he'] at h'
  apply (ZMod.natCast_eq_natCast_iff u 2 3).mp
  simpa using hh a c d u h'


lemma front_shift {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G d e * ((e:ℤ)-1) = -(↑d * ((-1 : ℤ)^(e-2) * ↑((d-1).choose (e-2)))) := by
  simpa only [G_F he h,Nat.cast_sub (by omega : 1 ≤ e),Nat.cast_one] using
    (F_mul (by omega : 0 < d) he : F d e * _ = _)

lemma rear_shift {d e : ℕ} (he : 1 < e) (h : e+1 < d) :
    G e d * ((d:ℤ)+1) = -(↑e * (-F (d+1) (e+1))) := by
  rw [G_swap,G_F he h,neg_mul,← Nat.cast_one (R:=ℤ),← Nat.cast_add,
    F_mul_upper (by omega),mul_neg]

lemma rear_top {d k : ℕ} :
    ∃ z : ℤ, z ≡ (↑((d+1)/3^(k+1) : ℕ) : ℤ) [ZMOD 3] ∧
      F d (3^(k+1)) * ((d:ℤ)+1) = (↑(3^(k+1):ℕ) : ℤ)*z := by
  have hv := (lucas_plus_power Nat.prime_three (by decide) 1 (d+1) (k+1)).neg
  rw [one_mul,show -F ((d+1)/3^(k+1)) (1+1) = (↑((d+1)/3^(k+1):ℕ) : ℤ) by simp [F]] at hv
  refine ⟨_,hv,?_⟩
  rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,F_mul_upper (by positivity),mul_neg]

lemma fifth_three {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hu : 3^(k+1)+2*p^2<p^3)
    (hl : 2*p^3<2*3^(k+1)+5*p^2) (he : a (3^k*p^5)=1) :
    (p^5+1)/3^(k+1) ≡ 2 [MOD 3] := by
  let t := 3^(k+1)
  change t+2*p^2<p^3 at hu
  change 2*p^3<2*t+5*p^2 at hl
  have hp0 := hp.pos
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht' : p^2+1 < t := by nlinarith [Nat.mul_le_mul_right (p^2) hp']
  have h1 := front_shift (by omega : 1 < p)
    (show p+1<t*p^4 by nlinarith [Nat.le_mul_of_pos_left (p^4) (by omega : 0 < t),
      Nat.pow_le_pow_right hp0 (by decide : 2 ≤ 4)])
  have h2 := front_shift (by nlinarith : 1 < p^2)
    (show p^2+1<t*p^3 by nlinarith [Nat.le_mul_of_pos_right t (by positivity : 0 < p^3)])
  have h3 := front_shift (by nlinarith [Nat.mul_le_mul_right (p^2) hp'] : 1 < p^3)
    (show p^3+1<t*p^2 by nlinarith [Nat.mul_le_mul_right (p^2) (show p+1 ≤ t by nlinarith)])
  have h4 := rear_shift (by nlinarith : 1 < t*p)
    (show t*p+1 < p^4 by nlinarith [Nat.mul_lt_mul_of_pos_right hu hp0])
  obtain ⟨z,hz,h5⟩ := rear_top (d:=p^5) (k:=k)
  rw [Nat.cast_pow p] at h5
  change _ = (t:ℤ)*z at h5
  have h := (inner_endpoint (r:=3) hp (by omega) (by omega) he).2
  change inner p 3 t 1 = F (p^5) t at h
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,one_mul] at h
  norm_num only [Nat.reduceSub,Nat.reduceAdd,pow_one] at h
  have h2' := alt_choose (d:=t*p^3-1) (b:=k+1) (i:=p^2-2) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by positivity : 0 < t*p^3)];exact dvd_mul_right _ _) (by change _ < t;omega)
  simp only [Nat.cast_mul,Nat.cast_pow p] at h1 h2 h3 h4
  have hh := fifth_algebra (by positivity : (t:ℤ) ≠ 0) h h1 h2 h3 h4 h5
  exact fifth_residue hc h2' hz hh

lemma fifth_low {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hl : 2*p^3 < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^3)
    (he : a (3^k*p^5)=1) : False := by
  obtain ⟨_,h1,h2,hc,_,_,hd⟩ := odd_near_three (s:=2) hp hp' (by decide) hl hu he
  exact fifth_quotient hp' hc (dvd_pow_self _ (by omega : k+1 ≠ 0)) h1 h2 hd
    (fifth_three hp hp' hc h1 h2 he)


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

def lucasPure (l p r t : ℕ) : ℤ :=
  (∑ j ∈ range (r+1), lucasG l (t*p^(r-j+1)) (1*p^(j+1))) - lucasF l (p^(r+2)) t

theorem lucasPure_zero {p k r l : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2)
    (hl : l.Prime) (he : a (3^k*p^(r+2))=1) :
    lucasPure l p r (3^(k+1)) % (l:ℤ) = 0 := by
  have hx := (inner_endpoint hp hp3 hp2 he).2
  have h : inner p r (3^(k+1)) 1 - F (p^(r+2)) (3^(k+1)) ≡
      lucasPure l p r (3^(k+1)) [ZMOD (l:ℤ)] :=
    (Int.ModEq.sum (fun _ _ => lucasG_mod hl _ _)).sub (lucasF_mod hl _ _)
  rw [hx,sub_self] at h
  simpa only [Int.ModEq,Int.zero_emod] using h.symm

lemma fifth_checks : lucasPure 31 7 3 (3^6) % 31 ≠ 0 ∧
    lucasPure 31 7 3 (3^7) % 31 ≠ 0 ∧ lucasPure 31 11 3 (3^9) % 31 ≠ 0 ∧
    lucasPure 31 109 3 (3^13) % 31 ≠ 0 := by decide +kernel


set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
lemma small_fifth_test : ∀ i : Fin 256, i.val.Prime → 5 ≤ i.val →
    ∀ j : Fin 26, let p := i.val; let t := 3^j.val
    2*p^3<3*t → 3*t≤2*p^5 → (20≤p → 2*t<3*p^3) →
    (p ∣ t+t/p ∨ (p^2 ∣ t-1 ∧ p ∣ (t-1)/p^2*(t+t/p)+1)) →
    (p=7 ∧ j.val=6) ∨ (p=7 ∧ j.val=7) ∨ (p=11 ∧ j.val=9) ∨ (p=109 ∧ j.val=13) := by
  decide +kernel

lemma fifth_window {p k : ℕ} (hp : p.Prime) (hp' : 20 ≤ p) (ht : 3*3^(k+1) ≤ 2*p^5)
    (he : a (3^k*p^5)=1) : 2*3^(k+1)<3*p^3 := by
  obtain ⟨_,b,m,hm,h1,h2⟩ := pure_window hp hp' (by decide : 3 ≤ 5) he
  have hb : b ≤ 3 := by
    by_contra! h;rw [show b=5 by omega] at h2;omega
  have hh := Nat.pow_le_pow_right hp.pos hb
  omega

theorem cofactor_fifth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^5) ≠ 1 := by
  intro he
  have h5 : 5 ≤ p := by
    by_cases h : p=2
    · rw [h] at he;exact (cofactor_power_two k 4 he).elim
    have := hp.two_le
    obtain ⟨w,hw⟩ := hp.odd_of_ne_two h
    omega
  have ht : 3*3^(k+1) ≤ 2*p^5 := le_of_not_gt fun h => cofactor_fifth_top hp hp3 h he
  have hl : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h => cofactor_cubic hp hp3 (by decide : 0 < 5) h he
  have hu := fun h => fifth_window hp h ht he
  by_cases hp' : 256 ≤ p
  · exact fifth_low hp hp' hl (hu (by omega)) he
  have hk : k+1 < 26 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 5
    omega
  have htest := small_fifth_test ⟨p,by omega⟩ hp h5 ⟨k+1,hk⟩ hl ht hu
  have hh := (pure_odd_obstruction (s:=2) hp hp3 (by omega) (by decide) he).2
  have hc := lucasPure_zero (r:=3) (l:=31) hp hp3 (by omega) (by decide) he
  have hx : (p=7 ∧ k+1=6) ∨ (p=7 ∧ k+1=7) ∨ (p=11 ∧ k+1=9) ∨ (p=109 ∧ k+1=13) := by
    apply htest
    rcases hh with h|⟨v,hv,hv'⟩
    · exact Or.inl h.1
    refine Or.inr ⟨⟨v,hv⟩,?_⟩
    dsimp only
    rw [hv,Nat.mul_div_cancel_left _ (by positivity : 0 < p^2)]
    exact hv'
  rcases hx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] at hc
  · exact fifth_checks.1 hc
  · exact fifth_checks.2.1 hc
  · exact fifth_checks.2.2.1 hc
  exact fifth_checks.2.2.2 hc


lemma strong_exp_gap (h : ℕ) (hh : 200 ≤ h) :
    1728^(17*h+51) * 256^h * (17*(h+1))^36 < (44^36)^h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    have hl : 200*(17*(h+1+1)) ≤ 201*(17*(h+1)) := by omega
    have hp := Nat.pow_le_pow_left hl 36
    rw [mul_pow 200, mul_pow 201] at hp
    have hl' : 1728^17 * 256 * (17*(h+1+1))^36 ≤ 44^36 * (17*(h+1))^36 := by
      apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 200^36)).mp
      calc
        _ = 1728^17 * 256 * (200^36 * (17*(h+1+1))^36) := mul_left_comm _ _ _
        _ ≤ 1728^17 * 256 * (201^36 * (17*(h+1))^36) := Nat.mul_le_mul_left _ hp
        _ ≤ 200^36 * (44^36 * (17*(h+1))^36) := by
          rw [← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide +kernel)
    rw [show 17*(h+1)+51=17*h+51+17 by omega, pow_add, pow_succ (44^36), pow_succ 256]
    calc
      _ = 1728^(17*h+51)*256^h * (1728^17*256*(17*(h+1+1))^36) := by rw [mul_mul_mul_comm (1728^(17*h+51)) (1728^17) (256^h) 256, mul_assoc]
      _ ≤ 1728^(17*h+51) * 256^h * (44^36 * (17*(h+1))^36) := by
          exact Nat.mul_le_mul_left _ hl'
      _ = 1728^(17*h+51) * 256^h * (17*(h+1))^36 * 44^36 := by rw [mul_comm (44^36), ← mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by positivity)

lemma upper_size_twice {p q : ℕ} (hp : 640 ≤ p) (hl : 28*p ≤ 5*q) (hu : 5*q < 28*p+5) :
    2*A p q < B' p q := by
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
  have hg := exp_poly (a := 45) (b := 47) (c := 26) (k := 6)
    (by decide) (by decide) hp (by decide +kernel) (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (13*(6*p+1)))
  refine lt_of_le_of_lt ?_ (hg.trans_le hB)
  convert! Nat.mul_le_mul_left (26*(6*p+1)) hA using 1; ring


lemma ratio_bounds {p q : ℕ} (hp : 640 ≤ p) (hq : 3*p < q)
    (h1 : A p q ≤ 2*B' p q) (h2 : B' p q ≤ 2*A p q) :
    107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  have hB : 0 < B' p q := Nat.choose_pos (by omega)
  constructor
  · by_contra! hh
    let r := 107*p/20
    have hr := lower_size (q:=r) hp (by omega) (by omega)
    have ha := ratio_mono (p:=p) (q:=q) (r:=r) (by omega) (by omega) (by omega)
    have h := Nat.mul_lt_mul_of_pos_right hr hB
    nlinarith only [ha,h,Nat.mul_le_mul_right (B' p r) h1]
  · by_contra! hh
    let r := (28*p+4)/5
    have hr := upper_size_twice (q:=r) hp (by omega) (by omega)
    have ha := ratio_mono (p:=p) (q:=r) (r:=q) (by omega) (by omega) (by omega)
    have h := Nat.mul_lt_mul_of_pos_right hr hB
    nlinarith only [ha,h,Nat.mul_le_mul_right (B' p r) h2]


lemma small_middle_mag {p q b : ℕ} (hp : 1152 ≤ p) (hq : 5*q ≤ 28*p)
    (hb : b=p/384) : 2*mag (3*(p*q)) b ≤ (2^25)^b := by
  have hb3 : 3 ≤ b := by omega
  have hp' : p ≤ 512*b := by omega
  have hq' : q ≤ 6*(512*b) := by omega
  have hP : 3*(p*q)/b ≤ 4718592*b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul hp' hq']
  have hc := bin_upper_nat (n:=3*(p*q)/b) (b:=1) (a:=2^25) (by omega : 0 < b-1) (by omega)
  rw [one_pow,one_mul] at hc
  have h := Nat.mul_le_mul (by decide : 2 ≤ 2^25) hc
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  exact h

lemma middle_divisor {p q R : ℕ} (hp : 100 ≤ p) (hl : 107*p ≤ 20*q) (hu : 5*q ≤ 28*p)
    (hR : 0 < R) (he : A p q = B' p q+R ∨ B' p q = A p q+R) :
    q.choose (q/17) ≤ 1728^((q+35)/36)*R := by
  have hA : q.choose (q/17) ∣ (q/6).lcmUpto * A p q :=
    common_dvd hp hl hu (3*q) (p-1) (by omega) le_rfl (fun _ h h' => (common_carry hp hl hu h h').1)
  have hB : q.choose (q/17) ∣ (q/6).lcmUpto * B' p q :=
    common_dvd hp hl hu q (3*p-1) (by omega) (by omega) (fun _ h h' => (common_carry hp hl hu h h').2)
  have h : q.choose (q/17) ∣ (q/6).lcmUpto * R := by
    rcases he with he|he
    · rw [he,mul_add] at hA;exact (Nat.dvd_add_iff_right hB).mpr hA
    rw [he,mul_add] at hB;exact (Nat.dvd_add_iff_right hA).mpr hB
  have h4 := (lcm_mono (by omega : q/6 ≤ 6*((q+35)/36))).trans (lcm_six _)
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hR) h).trans (Nat.mul_le_mul_right _ h4)

lemma middle_arith {p q R : ℕ} (hp : 1152 ≤ p) (hq : 3*p < q) (hR : 0 < R)
    (he : A p q = B' p q+R ∨ B' p q = A p q+R)
    (hr : 2*R ≤ A p q) (hr' : R ≤ 2*mag (3*(p*q)) (p/384)) : False := by
  obtain ⟨hl,hu⟩ := ratio_bounds (by omega) hq (by omega) (by omega)
  have hv := middle_divisor (by omega) hl hu hR he
  let h := q/17
  have h1 : q+1 ≤ 17*(h+1) := by omega
  have h2 : 120*(p/384) ≤ h := by omega
  have h3 : R^36 ≤ 256^h := by
    apply le_trans (Nat.pow_le_pow_left (hr'.trans (small_middle_mag hp hu rfl)) 36)
    rw [show 256=2^8 by decide,← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 44^h ≤ 1728^((q+35)/36) * R * (17*(h+1)) :=
    (binom_seventeen q).trans ((Nat.mul_le_mul h1 hv).trans_eq (mul_comm _ _))
  have h5 := Nat.pow_le_pow_left h4 36
  rw [← pow_mul 44,mul_comm h,pow_mul 44,mul_pow,mul_pow,← pow_mul 1728] at h5
  exact (strong_exp_gap h (by omega)).not_ge (h5.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) h3)))


lemma small_sum_le {α : Type*} {P r : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ))
    (hu : ∀ i ∈ S, z i < r) :
    (∑ i ∈ S, w i).natAbs ≤ ∑ i ∈ Ico 1 r, mag P i := by
  have hs : S.image z ⊆ Ico 1 r := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_Ico.mpr ⟨hpos i hi,hu i hi⟩
  have hh := sum_le_sum_of_subset_of_nonneg (f:=mag P) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image hinj] at hh
  have h := abs_sum_le_sum_abs w S
  rw [sum_congr rfl hmag,← Nat.cast_sum,← Int.natCast_natAbs] at h
  exact le_trans (by exact_mod_cast h) hh

lemma middle_tail_lt {α : Type*} [DecidableEq α] {p q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hp : 1152 ≤ p) (hq : 3*p < q) (hne : S.Nonempty)
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag (3*(p*q)) (z i) : ℤ))
    (hu : ∀ i ∈ S, z i ≤ p/384) :
    (∑ i ∈ S,w i) + ↑(A p q) - ↑(B' p q) ≠ 0 := by
  let P := 3*(p*q)
  let R := (∑ i ∈ S,w i).natAbs
  have hs : 9*p^2 ≤ P := by dsimp [P];nlinarith
  have hh {x : ℕ} (hx : x ≤ p) : 9*x^2 ≤ P :=
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hx _)).trans hs
  have hne' := signed_sparse S z w hne hinj hpos
    (fun i hi => hh ((hu i hi).trans (by omega))) hmag
  have hr : 0 < R := Int.natAbs_pos.mpr hne'
  have h1 : R < mag P (p-1) := by
    apply lt_of_le_of_lt _ (mag_total (by omega : 0 < p-1) (hh (by omega)))
    exact small_sum_le S z w hinj hpos hmag (fun i hi => by have := hu i hi;omega)
  have h2 := mag_double (by omega : 0 < p-1) (P:=P) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),
    mag_prod (by omega : 0 < p) (show P=p*(3*q) by dsimp [P];ring)] at h2
  have h3 : 2*R ≤ A p q := by unfold A;omega
  have h5 := mag_total (by omega : 0 < p/384) (hh (by omega))
  have h6 : R ≤ 2*mag P (p/384) := by
    have hsum := small_sum_le (r:=p/384+1) S z w hinj hpos hmag
      (fun i hi => Nat.lt_succ_of_le (hu i hi))
    change R ≤ ∑ i ∈ Ico 1 (p/384+1), mag P i at hsum
    rw [sum_Ico_succ_top (by omega : 1 ≤ p/384)] at hsum
    omega
  intro he
  exact middle_arith hp hq hr (by unfold R;omega) h3 h6


theorem middle_product {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 1152 ≤ p)
    (hq : 3*p < q) (hgap : ∀ x : ℕ, x ∣ p*q → x < q → x=p ∨ 1152*x ≤ p) :
    a (p*q) ≠ 1 := by
  let M := p*q
  let S := ((M.divisorsAntidiagonal.erase (1,M)).erase (q,p)).erase (p,q)
  let Z := fun z : ℕ × ℕ => min (3*z.2) z.1
  let w := fun z : ℕ × ℕ => B (3*z.2) z.1
  have hM : 0 < M := by dsimp [M];nlinarith
  have hsub : S ⊆ M.divisorsAntidiagonal :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hne : S.Nonempty := by
    refine ⟨(M,1),mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,
      Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,hM.ne'⟩⟩⟩⟩⟩
    · intro h;have := (Prod.mk.inj h).2;omega
    · intro h;have := (Prod.mk.inj h).2;omega
    · intro h;have := (Prod.mk.inj h).1;dsimp [M] at this;nlinarith
  have hpos (z : ℕ × ℕ) (hz : z ∈ S) : 0 < 3*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by decide) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hsub hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hsub hz))⟩
  have hu (z : ℕ × ℕ) (hz : z ∈ S) : Z z ≤ p/384 := by
    have heq : z.1*z.2=p*q := (Nat.mem_divisorsAntidiagonal.mp (hsub hz)).1
    have hn := (mem_erase.mp hz).1
    have hn' := (mem_erase.mp (mem_erase.mp hz).2).1
    dsimp only [Z]
    by_cases hh : z.1 < q
    · rcases hgap z.1 ⟨z.2,heq.symm⟩ hh with h|h
      · rw [h] at heq
        exact (hn (Prod.ext h (Nat.mul_left_cancel (by omega : 0 < p) heq))).elim
      omega
    have hy : z.2 < q := by
      by_contra! h
      have := Nat.mul_le_mul (le_of_not_gt hh) h
      nlinarith
    rcases hgap z.2 ⟨z.1,heq.symm.trans (mul_comm _ _)⟩ hy with h|h
    · rw [h,mul_comm p q] at heq
      exact (hn' (Prod.ext (Nat.mul_right_cancel (by omega : 0 < p) heq) h)).elim
    omega
  have hmag (z : ℕ × ℕ) (hz : z ∈ S) : |w z| = (mag (3*(p*q)) (Z z) : ℤ) := by
    have hx : Z z ≤ p := (hu z hz).trans (by omega)
    have hxy : z.1*z.2=p*q := (Nat.mem_divisorsAntidiagonal.mp (hsub hz)).1
    exact abs_B_min (hpos z hz).1 (hpos z hz).2 (by rw [← hxy];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hx 2)).trans (by nlinarith))
  have ht := middle_tail_lt S Z w hp hq hne
    ((min_inj (by omega : 0 < 3) (dvd_refl _) h3).mono hsub) (fun z hz => lt_min (hpos z hz).1
      (hpos z hz).2) hmag hu
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM.ne'⟩
  have h2 : (q,p) ∈ M.divisorsAntidiagonal.erase (1,M) := mem_erase.mpr
    ⟨by intro h;have := (Prod.mk.inj h).1;omega,Nat.mem_divisorsAntidiagonal.mpr ⟨mul_comm _ _,hM.ne'⟩⟩
  have h3' : (p,q) ∈ (M.divisorsAntidiagonal.erase (1,M)).erase (q,p) := mem_erase.mpr
    ⟨by intro h;have := (Prod.mk.inj h).1;omega,mem_erase.mpr ⟨by intro h;have := (Prod.mk.inj h).1;omega,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hM.ne'⟩⟩⟩
  obtain ⟨hp',hq'⟩ := Nat.odd_mul.mp ho
  have h3p := (by decide : Odd 3).mul hp'
  have hlt : 3*p+1 < q := by obtain ⟨v,hv⟩ := h3p;obtain ⟨u,hu⟩ := hq';omega
  have hw1 : w (1,M) = 1 := by
    change B (3*M) 1=1
    simpa [G,sub_eq_zero,show 3*M ≠ 1 by omega] using G_unit (d:=3*M) (by omega)
  have hw2 : w (q,p) = -↑(B' p q) := by
    change B (3*p) q=_
    rw [B,F_odd q h3p,show F (3*p) q = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : 3*p<q-1)],
      zero_sub];rfl
  have hw3 : w (p,q) = ↑(A p q) := by
    change B (3*q) p=_
    rw [B,F_odd _ hp',show F p (3*q) = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : p<3*q-1)],
      sub_zero];rfl
  intro he
  have hh : a M = ∑ z ∈ M.divisorsAntidiagonal, w z := by simpa [w] using paired (k:=0) hM h3
  rw [← sum_erase_add _ _ h1,← sum_erase_add _ _ h2,← sum_erase_add _ _ h3',hw1,hw2,hw3] at hh
  change a M = (∑ z ∈ S,w z) + _ + _ + _ at hh
  change a M = 1 at he
  exact ht (by omega)


lemma middle_high {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 640 ≤ p)
    (hq : 6*p ≤ q) (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) :
    a (p*q) ≠ 1 := by
  have hg : 2*A p q < B' p q := by
    by_contra! h
    have hr := upper_size_twice (q:=(28*p+4)/5) hp (by omega) (by omega)
    have ha := ratio_mono (p:=p) (q:=(28*p+4)/5) (r:=q) (by omega) (by omega) (by omega)
    have hB : 0 < B' p q := Nat.choose_pos (by omega)
    have h' := Nat.mul_lt_mul_of_pos_right hr hB
    nlinarith only [ha,h',Nat.mul_le_mul_right (B' p ((28*p+4)/5)) h]
  have h9 : 9*p^2 ≤ 3*p*q := by nlinarith
  have hh : (∑ i ∈ Ico 1 (p+1), mag (3*p*q) i) < mag (3*p*q) (3*p) := by
    rw [sum_Ico_succ_top (by omega : 1 ≤ p)]
    have ht := mag_total (by omega : 0 < p) h9
    rw [mag_prod (by omega : 0 < p) (show 3*p*q=p*(3*q) by ring)] at ht ⊢
    rw [mag_prod (by omega : 0 < 3*p) rfl]
    unfold A B' at hg
    omega
  intro he
  have he' : a (3^0*(p*q))=1 := by simpa using he
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposing_exists h3 he' (by omega : 1 < q) (by omega : 0 < p)
    (mul_comm q p) (min_eq_left (by norm_num;omega)) (show 3^(0+1)*(p*q)=3*p*q by ring)
    (by omega) (by omega) h9 hh
  have hs := cross_sign ho (by decide : Odd 3) (dvd_refl _) h3 hx (by omega : 1 < q) hxy
    (mul_comm q p) hn
  have hlt : x < q := by
    by_contra! h
    have : p < y := by omega
    exact (Nat.mul_lt_mul_of_le_of_lt h this (by omega : 0 < x)).ne ((mul_comm q p).trans hxy.symm)
  exact (hadj x ⟨y,hxy.symm⟩ hlt).not_gt (lt_of_lt_of_le hb (min_le_right _ _))

theorem middle_force {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q)
    (hp : 1152 ≤ p) (hpq : p ≤ q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) (he : a (p*q)=1) :
    q < 6*p ∧ ∃ x : ℕ, x ∣ p*q ∧ x < p ∧ p < 1152*x := by
  refine ⟨lt_of_not_ge fun h => middle_high ho h3 (by omega) h hadj he,?_⟩
  by_contra! hh
  rcases lt_trichotomy q (3*p) with h|h|h
  · refine odd_divisor_gap ho h3 rfl (by omega) hpq h (Or.inl ?_) he
    intro x hx hx'
    have := hh x hx hx'
    omega
  · exact h3 (dvd_mul_of_dvd_right (show 3 ∣ q by rw [h];exact dvd_mul_right _ _) _)
  refine middle_product ho h3 hp h ?_ he
  intro x hx hx'
  exact (hadj x hx hx').eq_or_lt.imp_right (hh x hx)

theorem middle_rough {p q : ℕ} (hd : 6912 ≤ (p*q).minFac) (hp : 1 < p) (hpq : p ≤ q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) (he : a (p*q)=1) :
    ¬p.Prime ∧ ¬q.Prime := by
  have hp' := Nat.minFac_le_of_dvd hp (dvd_mul_right p q)
  have h3 : ¬3 ∣ p*q := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
    omega
  obtain ⟨hq,x,hx,hxp,hpx⟩ := middle_force (odd_of_large_minFac (by omega)) h3
    (by omega) hpq hadj he
  have hv {y : ℕ} (hxy : x ∣ y) (hy : x < y) (hy' : y ∣ p*q) : 6912*x ≤ y := by
    obtain ⟨z,hz⟩ := hxy
    have hz1 : 1 < z := by by_contra! hn;nlinarith
    have h := Nat.minFac_le_of_dvd hz1 ((show z ∣ y from ⟨x,hz.trans (mul_comm _ _)⟩).trans hy')
    exact (Nat.mul_le_mul_right x (hd.trans h)).trans_eq ((mul_comm _ _).trans hz.symm)
  have hx0 : 0 < x := by omega
  obtain ⟨z,hz⟩ := hx
  constructor
  · intro h
    have hnot : ¬p ∣ x := fun h' => hxp.not_ge (Nat.le_of_dvd hx0 h')
    have hxq := ((prime_cofactor_pair h (hz.symm.trans (mul_comm _ _))).resolve_left (fun hh => hnot hh.1)).2
    have := hv hxq (by omega) (dvd_mul_left _ _)
    omega
  intro h
  have hnot : ¬q ∣ x := fun h' => by have := Nat.le_of_dvd hx0 h';omega
  have hxp' := ((prime_cofactor_pair h hz.symm).resolve_left (fun hh => hnot hh.1)).2
  have := hv hxp' hxp (dvd_mul_right _ _)
  omega


lemma central_factors {M : ℕ} (hM : 1 < M) (hn : ¬M.Prime) :
    ∃ p q : ℕ, p*q=M ∧ 1 < p ∧ p ≤ q ∧ ∀ x : ℕ, x ∣ M → x < q → x ≤ p := by
  let S := M.divisorsAntidiagonal.filter fun z => z.1 ≤ z.2
  have hm : 0 < M := by omega
  have hd := Nat.minFac_prime hM.ne'
  obtain ⟨b,hb⟩ := Nat.minFac_dvd M
  have hb1 : 1 < b := by
    by_contra! h
    interval_cases b
    · simp at hb;omega
    rw [mul_one] at hb
    exact hn (by rwa [hb])
  have hmin : (M.minFac,b) ∈ S := mem_filter.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hb.symm,hm.ne'⟩,Nat.minFac_le_of_dvd hb1 ⟨M.minFac,
      hb.trans (mul_comm _ _)⟩⟩
  obtain ⟨⟨p,q⟩,hpq,hmax⟩ := S.exists_max_image Prod.fst ⟨_,hmin⟩
  have he : p*q=M := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hpq).1).1
  have hp : 1 < p := hd.one_lt.trans_le (hmax _ hmin)
  refine ⟨p,q,he,hp,(mem_filter.mp hpq).2,?_⟩
  rintro x ⟨y,hxy⟩ hx
  rcases le_total x y with h|h
  · exact hmax (x,y) (mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hxy.symm,hm.ne'⟩,h⟩)
  have hy : y ≤ p := hmax (y,x) (mem_filter.mpr
    ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨(mul_comm y x).trans hxy.symm,hm.ne'⟩,h⟩)
  exact ((Nat.mul_lt_mul_of_lt_of_le hx hy (by omega : 0 < p)).ne
    (hxy.symm.trans (he.symm.trans (mul_comm _ _)))).elim

lemma prime_triple_side {p q u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (he : p*q=u*v*w) (hp : 1 < p) (hq : 1 < q) : p.Prime ∨ q.Prime := by
  have side {x y : ℕ} (hx : 1 < x) (hd : x ∣ u*v) (h : x*y=u*v*w) : x.Prime ∨ y.Prime := by
    obtain ⟨d,hd⟩ := hd
    rcases prime_cofactor_pair hv hd.symm with ⟨_,hd'⟩|⟨_,hd'⟩
    · rcases hu.eq_one_or_self_of_dvd d hd' with h1|h1
      · rw [h1,mul_one] at hd
        have hy := Nat.mul_left_cancel (by omega : 0 < x) (show x*y=x*w by rw [h,hd])
        exact Or.inr (hy.symm ▸ hw)
      rw [h1,mul_comm u v] at hd
      exact Or.inl (by rwa [← Nat.mul_right_cancel hu.pos hd])
    exact Or.inl (by rwa [(hu.eq_one_or_self_of_dvd x hd').resolve_left hx.ne'])
  rcases prime_cofactor_pair hw he with ⟨_,hd⟩|⟨_,hd⟩
  · exact (side hq hd ((mul_comm _ _).trans he)).symm
  exact side hp hd he

theorem rough_triple {u v w : ℕ} (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
    (hu' : 6912 ≤ u) (hv' : 6912 ≤ v) (hw' : 6912 ≤ w) : a (u*v*w) ≠ 1 := by
  let M := u*v*w
  have hm : 1 < M := by dsimp [M];nlinarith [show 1 < u*v by nlinarith]
  have hn : ¬M.Prime := by
    intro h
    have hh := h.eq_one_or_self_of_dvd w (dvd_mul_left _ _)
    dsimp [M] at hh
    rcases hh with hh|hh <;> nlinarith [show 1 < u*v by nlinarith]
  have hd : 6912 ≤ M.minFac := by
    have h := Nat.minFac_prime hm.ne'
    rcases h.dvd_or_dvd (show M.minFac ∣ u*v*w from Nat.minFac_dvd M) with h1|h1
    · rcases h.dvd_or_dvd h1 with h2|h2
      · rw [(hu.eq_one_or_self_of_dvd _ h2).resolve_left h.ne_one];exact hu'
      rw [(hv.eq_one_or_self_of_dvd _ h2).resolve_left h.ne_one];exact hv'
    rw [(hw.eq_one_or_self_of_dvd _ h1).resolve_left h.ne_one];exact hw'
  obtain ⟨p,q,he,hp,hpq,hadj⟩ := central_factors hm hn
  have h := prime_triple_side hu hv hw he hp (by omega)
  intro ha
  change a M=1 at ha
  rw [← he] at hd hadj ha
  have hc := middle_rough hd hp hpq hadj ha
  exact h.elim hc.1 hc.2


lemma central_wide {p q k : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 1 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (he : a (3^k*(p*q))=1) :
    (k=0 ∧ q < 8*p) ∨ (1 ≤ k ∧ 2*q < 3*(3^(k+1)*p)) := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have htp : 3*p ≤ t*p := Nat.mul_le_mul_right _ ht
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  by_contra! h
  obtain ⟨hq,hco⟩ : 3*(t*p) ≤ 2*q ∧ p ≤ cutoff (t*p) q := by
    by_cases hk : k=0
    · have hq := h.1 hk
      have ht' : t=3 := by simp [t,hk]
      rw [ht',cutoff]
      split_ifs <;> omega
    have hq := h.2 (by omega : 1 ≤ k)
    have h9 : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
    have h9' := Nat.mul_le_mul_right p h9
    change 3*(t*p) ≤ 2*q at hq
    unfold cutoff;split_ifs <;> omega
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < q) (by omega : 0 < p)
    (mul_comm q p) (min_eq_left (by omega : t*p ≤ q)) (show t*(p*q)=t*p*q by ring)
    (by change 3 ≤ t*p;omega) hq
  have hs := cross_sign ho ((show Odd 3 by decide).pow) ht3 h3 hx (by omega : 1 < q) hxy
    (mul_comm q p) hn
  change (x < t*y ∧ t*p < q) ∨ (q < t*p ∧ t*y < x) at hs
  have hlt : x < q := by
    by_contra! hh
    have hlt' : t*p < t*y := by omega
    have hy' := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp hlt'
    exact (Nat.mul_lt_mul_of_le_of_lt hh hy' (by omega : 0 < x)).ne ((mul_comm q p).trans hxy.symm)
  exact (hadj x ⟨y,hxy.symm⟩ hlt).not_gt (hco.trans_lt (hb.trans_le (min_le_right _ _)))

theorem central_near {p q k : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 1 < p)
    (hpq : p ≤ q) (hk : 1 ≤ k) (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (he : a (3^k*(p*q))=1) :
    2*q < 3*(3^(k+1)*p) ∧
    (3^(k+1)*p < q ∨ ∃ x : ℕ, x ∣ p*q ∧ x<p ∧ p ≤ 3^(k+1)*x) := by
  have h := central_wide ho h3 hp hadj he
  refine ⟨(h.resolve_left (by omega)).2,?_⟩
  rcases lt_trichotomy (3^(k+1)*p) q with h|h|h
  · exact Or.inl h
  · have hq3 : 3 ∣ q := by rw [← h];exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _
    exact (h3 (dvd_mul_of_dvd_right hq3 _)).elim
  have hp3 : 3 ≤ p := by obtain ⟨v,hv⟩ := (Nat.odd_mul.mp ho).1;omega
  exact Or.inr (middle_odd_gap hk ho h3 rfl hp3 hpq h he)


lemma list_product_bounds {A B : ℕ} (l : List ℕ) (h : ∀ x ∈ l, A ≤ x ∧ x ≤ B) :
    A^l.length ≤ l.prod ∧ l.prod ≤ B^l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hb⟩ := h a (List.mem_cons_self)
    obtain ⟨hu,hv⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,List.prod_cons,pow_succ',pow_succ' B]
    exact ⟨Nat.mul_le_mul ha hu,Nat.mul_le_mul hb hv⟩

theorem odd_length_bound {M k s A B : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 0 < A) (hB : 0 < B) (h : ∀ x : ℕ, x.Prime → x ∣ M → A ≤ x ∧ x ≤ B)
    (hlen : M.primeFactorsList.length = 2*s+1) (he : a (3^k*M)=1) :
    (k=0 ∧ A^(s+1) < 8*B^s) ∨ (1 ≤ k ∧ 2*A^(s+1) < 3*(3^(k+1)*B^s)) := by
  have hn : ¬M.Prime := by
    intro h'
    exact prime_cofactor h' (fun e => h3 (by rw [e])) k he
  obtain ⟨p,q,hpq,hp,hle,hadj⟩ := central_factors hM hn
  have hv {x : ℕ} (hx : 0 < x) (hd : x ∣ M) :
      A^x.primeFactorsList.length ≤ x ∧ x ≤ B^x.primeFactorsList.length := by
    have hh := list_product_bounds x.primeFactorsList (fun y hy =>
      h y (Nat.prime_of_mem_primeFactorsList hy) ((Nat.dvd_of_mem_primeFactorsList hy).trans hd))
    rwa [Nat.prod_primeFactorsList hx.ne'] at hh
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hl := (Nat.perm_primeFactorsList_mul hp0.ne' hq0.ne').length_eq
  rw [hpq,List.length_append,hlen] at hl
  have hvp := hv hp0 ⟨q,hpq.symm⟩
  have hvq := hv hq0 ⟨p,hpq.symm.trans (mul_comm _ _)⟩
  have h1 : A^(s+1) ≤ q := by
    by_cases h'' : p.primeFactorsList.length ≤ s
    · exact (Nat.pow_le_pow_right hA (by omega)).trans hvq.1
    exact (Nat.pow_le_pow_right hA (by omega)).trans (hvp.1.trans hle)
  have h2 : p ≤ B^s := by
    by_cases h' : p.primeFactorsList.length ≤ s
    · exact hvp.2.trans (Nat.pow_le_pow_right hB h')
    exact hle.trans (hvq.2.trans (Nat.pow_le_pow_right hB (by omega)))
  rw [← hpq] at ho h3 he hadj
  rcases central_wide ho h3 hp hadj he with ⟨hk,hk'⟩|⟨hk,hk'⟩
  · exact Or.inl ⟨hk,by omega⟩
  exact Or.inr ⟨hk,(Nat.mul_le_mul_left _ h1).trans_lt
    (hk'.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)))⟩


lemma prime_side_gap {p q x : ℕ} (hpq : p ≤ q) (h : p.Prime ∨ q.Prime)
    (hx : x ∣ p*q) (hxp : x < p) : (p*q).minFac*x ≤ q := by
  have hv {y : ℕ} (hxy : x ∣ y) (hy : x < y) (hy' : y ∣ p*q) : (p*q).minFac*x ≤ y := by
    obtain ⟨z,hz⟩ := hxy
    have hz1 : 1 < z := by by_contra! hn;nlinarith
    have h := Nat.minFac_le_of_dvd hz1 ((show z ∣ y from ⟨x,hz.trans (mul_comm _ _)⟩).trans hy')
    exact (Nat.mul_le_mul_right x h).trans_eq ((mul_comm _ _).trans hz.symm)
  have hx0 := Nat.pos_of_dvd_of_pos hx (by nlinarith)
  obtain ⟨z,hz⟩ := hx
  rcases h with h|h
  · have hnot : ¬p ∣ x := fun h' => hxp.not_ge (Nat.le_of_dvd hx0 h')
    have hxq := ((prime_cofactor_pair h (hz.symm.trans (mul_comm _ _))).resolve_left (fun hh => hnot hh.1)).2
    exact hv hxq (by omega) (dvd_mul_left _ _)
  have hnot : ¬q ∣ x := fun h' => by have := Nat.le_of_dvd hx0 h';omega
  have hxp' := ((prime_cofactor_pair h hz.symm).resolve_left (fun hh => hnot hh.1)).2
  exact (hv hxp' hxp (dvd_mul_right _ _)).trans hpq

theorem central_separated {p q k : ℕ} (hp : 1 < p) (hpq : p ≤ q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) (h : p.Prime ∨ q.Prime)
    (hk : 1 ≤ k) (hd : 2*(3^(k+1))^2 ≤ (p*q).minFac) (he : a (3^k*(p*q))=1) :
    let t := 3^(k+1)
    t*p < q ∧ 2*q < 3*(t*p) ∧ (256 ≤ t → 2*p < q+1-t*p ∧ 2*(q+1-t*p) < 5*p) := by
  let t := 3^(k+1)
  have ht : 9 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have hd' : 2*t^2 ≤ (p*q).minFac := hd
  have hp' := Nat.minFac_le_of_dvd hp (dvd_mul_right p q)
  have ho := odd_of_large_minFac (by nlinarith : 20 ≤ (p*q).minFac)
  have h3 : ¬3 ∣ p*q := fun h => by
    have := Nat.minFac_le_of_dvd (by decide : 1 < 3) h
    nlinarith
  obtain ⟨hq,hq'⟩ := central_near ho h3 hp hpq hk hadj he
  change 2*q < 3*(t*p) at hq
  have hv (x : ℕ) (hx : x ∣ p*q) (hxp : x < p) : t*x < p := by
    have hb := (Nat.mul_le_mul_right x hd').trans (prime_side_gap hpq h hx hxp)
    by_contra! hh
    nlinarith only [Nat.mul_le_mul_left t hh,hb,hq, Nat.zero_le (t*p)]
  have htp : t*p < q := hq'.resolve_right (by rintro ⟨x,hx,hxp,hv'⟩;exact (hv x hx hxp).not_ge hv')
  refine ⟨htp,hq,?_⟩
  intro ht'
  change 256 ≤ t at ht'
  have hh := separated_window ho h3 (mul_comm q p) (rfl : p*q=p*q)
    (Or.inr ⟨rfl,rfl⟩) (min_eq_right (by nlinarith : p ≤ t*q)) (by nlinarith : 256 ≤ p)
    (Nat.mul_le_mul_right p ht) ((Nat.mul_le_mul_right p ht').trans htp.le) htp (by
      intro x y hxy hx hx'
      rcases lt_or_gt_of_ne hx with hxq|hxq
      · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne (hadj x ⟨y,hxy.symm⟩ hxq) hx')
      have hy : y < p := by
        by_contra! h'
        exact (Nat.mul_lt_mul_of_lt_of_le hxq h' (by omega : 0 < y)).ne ((mul_comm _ _).trans hxy.symm)
      exact lt_of_le_of_lt (min_le_left _ _) (hv y ⟨x,hxy.symm.trans (mul_comm _ _)⟩ hy)) he
  exact ⟨hh.2.2 (by nlinarith [Nat.mul_le_mul_right p (show t ≤ p by nlinarith)]),hh.2.1⟩


lemma swapped_sign_parity {x y u v : ℕ} (hy : 1 < y) (hv : 1 < v)
    (hx : y+1 < x) (hu : v+1 < u) (h : G y x * G v u < 0) :
    ¬(Even y ↔ Even v) := by
  rw [G_swap y x,G_swap v u,neg_mul_neg,G_F hy hx,G_F hv hu] at h
  intro hh
  rcases Nat.even_or_odd y with he|ho
  · obtain ⟨i,hi⟩ := hh.mp he
    obtain ⟨j,hj⟩ := he
    rw [hi,hj,← two_mul,← two_mul,F_two _ (by omega : 0 < j),F_two _ (by omega : 0 < i)] at h
    exact (mul_nonneg_of_nonpos_of_nonpos (by simp) (by simp)).not_gt h
  have hv' : Odd v := Nat.not_even_iff_odd.mp (fun he => Nat.not_even_iff_odd.mpr ho (hh.mpr he))
  rw [F_odd _ ho,F_odd _ hv'] at h
  exact (mul_nonneg (by positivity) (by positivity)).not_gt h

lemma central_upper {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (hq : 5*(3^(k+1)*p) ≤ 2*q) (he : a (3^k*(p*q))=1) :
    ∃ y : ℕ, y ∣ p*q ∧ y < p ∧ p < 2*y ∧ ¬(Even y ↔ Even p) := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have htp : 3*p ≤ t*p := Nat.mul_le_mul_right _ ht
  change 5*(t*p) ≤ 2*q at hq
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < q) hp (mul_comm q p)
    (min_eq_left (by omega : t*p ≤ q)) (show t*(p*q)=t*p*q by ring)
    (by change 3 ≤ t*p;omega) (by change 3*(t*p) ≤ 2*q;omega)
  change cutoff (t*p) q < min (t*y) x at hb
  have h1 : t*p < 2*min (t*y) x := by unfold cutoff at hb;split_ifs at hb <;> omega
  have hxq : q ≤ x := le_of_not_gt fun h => by have := hadj x ⟨y,hxy.symm⟩ h;omega
  have hyp : y ≤ p := (Nat.mul_le_mul_left_iff (by omega : 0 < q)).mp
    ((Nat.mul_le_mul_right y hxq).trans_eq (hxy.trans (mul_comm _ _)))
  have hty := Nat.mul_le_mul_left t hyp
  have hto := Nat.le_mul_of_pos_right t hy
  have hn' := swapped_sign_parity (by omega : 1 < t*y) (by omega : 1 < t*p)
    (by omega : t*y+1 < x) (by omega : t*p+1 < q) hn
  have ht' : ¬Even t := Nat.not_even_iff_odd.mpr ((by decide : Odd 3).pow)
  rw [Nat.even_mul,Nat.even_mul,or_iff_right ht',or_iff_right ht'] at hn'
  refine ⟨y,⟨x,hxy.symm.trans (mul_comm _ _)⟩,lt_of_le_of_ne hyp (fun h => hn' (by rw [h])),?_,hn'⟩
  apply (Nat.mul_lt_mul_left (by omega : 0 < t)).mp
  rw [mul_left_comm]
  omega


lemma central_odd_right {p q : ℕ} (hp : 0 < p) (hq : 2*p < q)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p) : Odd q := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨u,hu⟩
  have hd : u ∣ q := ⟨2,by omega⟩
  have := hadj u (hd.trans (dvd_mul_left _ _)) (by omega)
  omega

theorem central_even_window {d R k : ℕ} (h3 : ¬3 ∣ 2*d*R)
    (hd : 5 ≤ d) (hl : 3^(k+1)*(2*d)<R)
    (hadj : ∀ x : ℕ, x ∣ 2*d*R → x < R → x ≤ 2*d)
    (hprev : ∀ x : ℕ, x ∣ 2*d*R → x < 2*d → x=d ∨ 2*x ≤ d)
    (he : a (3^k*(2*d*R))=1) :
    Odd d ∧ 2*(3^(k+1)*(2*d)) < R ∧ 2*R < 5*(3^(k+1)*(2*d)) := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl' := Nat.mul_le_mul_right (2*d) ht
  have ho := central_odd_right (by omega) (by omega) hadj
  have htop (x y : ℕ) (hxy : x*y=2*d*R) (hx : 2*d<x) (hy : 2*d<4*y) :
      (x=R ∧ y=2*d) ∨ (x=2*R ∧ 2*y=2*d) := by
    have hR : R ≤ x := le_of_not_gt (fun h => hx.not_ge (hadj x ⟨y,hxy.symm⟩ h))
    have hy' : y ≤ 2*d := (Nat.mul_le_mul_left_iff (by omega : 0 < R)).mp
      ((Nat.mul_le_mul_right y hR).trans_eq (hxy.trans (mul_comm _ _)))
    rcases hy'.eq_or_lt with h|h
    · subst y
      exact Or.inl ⟨Nat.mul_right_cancel (by omega : 0 < 2*d) (hxy.trans (mul_comm _ _)),rfl⟩
    have hy'' := (hprev y ⟨x,hxy.symm.trans (mul_comm _ _)⟩ h).resolve_right (by omega)
    subst y
    exact Or.inr ⟨Nat.mul_right_cancel (by omega : 0 < d) (by rw [hxy];ring),rfl⟩
  refine ⟨?_,?_,?_⟩
  · apply Nat.not_even_iff_odd.mp
    rintro ⟨z,hz⟩
    exact even_four_general ho (by omega) ⟨z,by omega⟩ h3 hl htop he
  · by_contra! hu
    refine even_twice_general (by omega) hd h3 hl hu ?_ he
    intro x y hxy hx hx'
    by_contra! hh
    exact (htop x y hxy hh.1 (by omega)).elim (fun h => hx h.1) (fun h => hx' h.1)
  · by_contra! hu
    obtain ⟨y,hy,hy',hjy,_⟩ := central_upper h3 (by omega) hadj hu he
    rcases hprev y hy hy' with h|h <;> omega

theorem central_even_four {d R k : ℕ} (h3 : ¬3 ∣ 4*d*R)
    (hd : 0 < d) (hl : 3^(k+1)*(4*d)<R)
    (hadj : ∀ x : ℕ, x ∣ 4*d*R → x < R → x ≤ 4*d)
    (he : a (3^k*(4*d*R))=1) :
    ∃ y : ℕ, y ∣ 4*d*R ∧ Odd y ∧ d<y ∧ y<4*d := by
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl' := Nat.mul_le_mul_right (4*d) ht
  have ho := central_odd_right (by omega) (by omega) hadj
  rw [show 4*d=2*(2*d) by ring] at h3 hl hadj he ⊢
  obtain ⟨x,y,hxy,hx,hy,hn⟩ := even_opposing (by omega) hl h3 he
  have hR : R ≤ x := le_of_not_gt (fun h => hx.not_ge (hadj x ⟨y,hxy.symm⟩ h))
  have hy' : y ≤ 2*(2*d) := (Nat.mul_le_mul_left_iff (by omega : 0 < R)).mp
    ((Nat.mul_le_mul_right y hR).trans_eq (hxy.trans (mul_comm _ _)))
  have hh : y ≠ 2*(2*d) := by
    intro h;subst y
    have h' := Nat.mul_right_cancel (by omega : 0 < 2*(2*d)) (hxy.trans (mul_comm _ _))
    subst x
    rw [G_swap (3^(k+1)*(2*(2*d))) _, G_swap (3^(k+1)*(2*d)) _,
      mul_left_comm (3^(k+1)) 2 (2*d),mul_left_comm (3^(k+1)) 2 d] at hn
    have h1 := even_neg (by omega : 1 < R) (by positivity : 0 < 2*(3^(k+1)*d)) (Or.inl ho)
    have h2 := even_neg (by omega : 1 < 2*R) (by positivity : 0 < 3^(k+1)*d)
      (Or.inr (by rw [mul_left_comm (3^(k+1)) 2 (2*d),mul_left_comm (3^(k+1)) 2 d] at hl;omega))
    exact (mul_nonneg (neg_nonneg.mpr h1) (neg_nonneg.mpr h2)).not_gt hn
  refine ⟨y,⟨x,hxy.symm.trans (mul_comm _ _)⟩,?_,by omega,by omega⟩
  have h1 := Nat.mul_le_mul_left (3^(k+1)) (show y+1 ≤ 2*(2*d) by omega)
  rw [Nat.mul_succ] at h1
  have h2 := Nat.mul_le_mul_left (3^(k+1)) (show 2*d ≤ 2*(2*d) by omega)
  have h3' := Nat.mul_le_mul_left y ht
  have h4 := Nat.mul_le_mul_right y ht
  have h5 := Nat.mul_le_mul_right (2*d) ht
  have hpar := swapped_sign_parity (by omega) (by omega) (by omega) (by omega) hn
  apply Nat.not_even_iff_odd.mp
  intro h
  exact hpar (iff_of_true (h.mul_left _) ((even_two.mul_right d).mul_left _))


theorem central_ratio {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (he : a (3^k*(p*q))=1) : 2*q < 5*(3^(k+1)*p) := by
  by_contra! hq
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  obtain ⟨y,hy,hyp,hpy,hpar⟩ := central_upper h3 hp hadj hq he
  rcases Nat.even_or_odd p with h|h
  · have hyo : Odd y := Nat.not_even_iff_odd.mp (fun h' => hpar (iff_of_true h' h))
    have hd : 2*y ∣ p*q := (Nat.coprime_two_left.mpr hyo).mul_dvd_of_dvd_of_dvd
      (dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _) hy
    exact hpy.not_ge (hadj _ hd (by omega))
  have hyo : Odd y := by
    obtain ⟨v,hv⟩ := hy
    exact (Nat.odd_mul.mp (hv ▸ h.mul ho : Odd (y*v))).1
  exact hpar (iff_of_false (Nat.not_even_iff_odd.mpr hyo) (Nat.not_even_iff_odd.mpr h))

theorem central_four {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h4 : 4 ∣ p*q) (he : a (3^k*(p*q))=1) : q < 3^(k+1)*p := by
  rcases lt_trichotomy q (3^(k+1)*p) with h|h|h
  · exact h
  · have hq3 : 3 ∣ q := by rw [h];exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _
    exact (h3 (dvd_mul_of_dvd_right hq3 _)).elim
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  have hc : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr ho).pow_left 2
  obtain ⟨d,rfl⟩ := hc.dvd_of_dvd_mul_right h4
  obtain ⟨y,hy,hyo,hy',hy''⟩ := central_even_four h3 (by omega) h hadj he
  have hc' : Nat.Coprime 4 y := (Nat.coprime_two_left.mpr hyo).pow_left 2
  have hd : 4*y ∣ 4*d*q := hc'.mul_dvd_of_dvd_of_dvd h4 hy
  have hx := hadj (2*y) (dvd_trans (by exact ⟨2,by ring⟩ : 2*y ∣ 4*y) hd) (by omega)
  have hx' := hadj (4*y) hd (by omega)
  omega


lemma central_small_odd {p q y : ℕ} (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h : 2*p < q) (hy : y ∣ p*q) (ho : Odd y) (hyp : y ≤ p) (n : ℕ) (hd : 2^n ∣ p*q) :
    2^n*y ≤ p := by
  induction n with
  | zero => simpa using hyp
  | succ n ih =>
    have hh := ih ((pow_dvd_pow 2 (by omega : n ≤ n+1)).trans hd)
    have hv := ((Nat.coprime_two_left.mpr ho).pow_left (n+1)).mul_dvd_of_dvd_of_dvd hd hy
    exact hadj _ hv (by rw [pow_succ',mul_assoc];omega)

lemma central_opponent_sign {p q x y t n : ℕ}
    (hadj : ∀ z : ℕ, z ∣ p*q → z < q → z ≤ p)
    (h : 2*p < q) (ht : t*p < 4*q) (hd : 2^n ∣ p*q)
    (hxy : x*y=p*q) (hx : p<x) (hy : p < 2^n*y) (ht0 : 0 < t) :
    0 ≤ G (t*y) x := by
  have hxq : q ≤ x := le_of_not_gt (fun hh => hx.not_ge (hadj x ⟨y,hxy.symm⟩ hh))
  have hyp : y ≤ p := (Nat.mul_le_mul_left_iff (by omega : 0 < q)).mp
    ((Nat.mul_le_mul_right y hxq).trans_eq (hxy.trans (mul_comm _ _)))
  have hey : Even y := by
    by_contra hno
    exact hy.not_ge (central_small_odd hadj h ⟨x,hxy.symm.trans (mul_comm _ _)⟩
      (Nat.not_even_iff_odd.mp hno) hyp n hd)
  have hy0 : 0 < y := by by_contra! h';rw [show y=0 by omega,mul_zero] at hy;omega
  have he : Odd x ∨ t*y<x-1 := by
    rcases Nat.even_or_odd x with ⟨a,ha⟩|ho
    · right
      have ha' : q ≤ a := le_of_not_gt fun hh => by
        have hv := hadj a ((show a ∣ x from ⟨2,by omega⟩).trans ⟨y,hxy.symm⟩) hh
        omega
      have h2 : 2*y ≤ p := (Nat.mul_le_mul_right_iff (by omega : 0 < q)).mp (by
        nlinarith [Nat.mul_le_mul_right y ha'])
      have h3 := Nat.mul_le_mul_left t h2
      obtain ⟨w,hw⟩ := hey.mul_left t
      rw [mul_left_comm] at h3;omega
    exact Or.inl ho
  obtain ⟨u,hu⟩ := hey.mul_left t
  have hut := Nat.mul_pos ht0 hy0
  rw [G_swap,neg_nonneg,hu,← two_mul]
  rw [hu,← two_mul] at he
  exact even_neg (by omega) (by omega) he

lemma central_stride {p q k n c u : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p)
    (hadj : ∀ z : ℕ, z ∣ p*q → z < q → z ≤ p)
    (hd : 2^n ∣ p*q) (hc : 2^n=2*c) (hu : p=c*u)
    (h : 2*p < q) (ht : 3^(k+1)*p < 4*q) (ht' : 2*c ≤ 3^(k+1))
    (hl : 5*(3^(k+1)*u) ≤ 2*(c*q)) (he : a (3^k*(p*q))=1) : False := by
  let t := 3^(k+1)
  have ht3 : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ hp : 0 < c*u)
  have htu := Nat.le_mul_of_pos_right t hu0
  change 5*(t*u) ≤ 2*(c*q) at hl
  have heq : c*q*u=p*q := by rw [hu];ring
  obtain ⟨x,y,hx,hy,hxy,hn,hb⟩ := opposition h3 he (by omega : 1 < c*q) hu0 heq
    (min_eq_left (by omega : t*u ≤ c*q)) (show t*(p*q)=t*u*(c*q) by rw [hu];ring)
    (by change 3 ≤ t*u;omega) (by change 3*(t*u) ≤ 2*(c*q);omega)
  change cutoff (t*u) (c*q) < min (t*y) x at hb
  have hv : t*u < 2*min (t*y) x := by unfold cutoff at hb;split_ifs at hb <;> omega
  have hpy : p < 2^n*y := by
    have hu' : u < 2*y := (Nat.mul_lt_mul_left (by omega : 0 < t)).mp (by rw [mul_left_comm];omega)
    have hc0 : 0 < c := Nat.pos_of_mul_pos_right (hu ▸ hp : 0 < c*u)
    rw [hc,hu, mul_comm 2 c,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hu' hc0
  have hpx : p < x := by
    change 2*c ≤ t at ht'
    nlinarith [Nat.mul_le_mul_right u ht',min_le_right (t*y) x]
  have h1 := central_opponent_sign hadj h ht hd hxy hpx hpy (by positivity)
  have h2 := central_opponent_sign hadj h ht hd heq (by nlinarith)
    (by rw [hc];nlinarith) (by positivity)
  exact (mul_nonneg h1 h2).not_gt hn

theorem central_four_tight {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p) (hk : 1 ≤ k)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h4 : 4 ∣ p*q) (he : a (3^k*(p*q))=1) : 8*q < 5*(3^(k+1)*p) := by
  by_contra! h
  have ht : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  have hc : Nat.Coprime 4 q := (Nat.coprime_two_left.mpr ho).pow_left 2
  obtain ⟨u,hu⟩ := (show 2 ∣ 4 by decide).trans (hc.dvd_of_dvd_mul_right h4)
  exact central_stride (n:=2) h3 hp hadj h4 rfl hu (by omega) (by omega) (by omega)
    (by nlinarith [congrArg (fun x => 3^(k+1)*x) hu]) he

theorem central_eight_tight {p q k : ℕ} (h3 : ¬3 ∣ p*q) (hp : 0 < p) (hk : 1 ≤ k)
    (hadj : ∀ x : ℕ, x ∣ p*q → x < q → x ≤ p)
    (h8 : 8 ∣ p*q) (he : a (3^k*(p*q))=1) : 4*q < 3^(k+1)*p := by
  by_contra! h
  have ht : 9 ≤ 3^(k+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
  have hh := Nat.mul_le_mul_right p ht
  have ho := central_odd_right hp (by omega) hadj
  have hc : Nat.Coprime 8 q := (Nat.coprime_two_left.mpr ho).pow_left 3
  obtain ⟨u,hu⟩ := (show 4 ∣ 8 by decide).trans (hc.dvd_of_dvd_mul_right h8)
  have hlt : 3^(k+1)*p < 4*q := lt_of_le_of_ne h (by
    intro h'
    have hd : 3 ∣ 4*q := h' ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : k+1 ≠ 0)) _
    exact h3 (dvd_mul_of_dvd_right ((Nat.prime_three.dvd_or_dvd hd).resolve_left (by decide)) _))
  exact central_stride (n:=3) h3 hp hadj h8 rfl hu (by omega) hlt (by omega)
    (by nlinarith [congrArg (fun x => 3^(k+1)*x) hu]) he


set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma small_seventh_test : ∀ i : Fin 256, i.val.Prime → 5 ≤ i.val →
    ∀ j : Fin 36, let p := i.val; let t := 3^j.val
    2*p^3<3*t → 3*t≤2*p^7 → (20≤p → 2*t<3*p^3 ∨ (2*t<3*p^5 ∧ 2*p^5<3*t)) →
    (p ∣ t+t/p ∨ (p^3 ∣ t-1 ∧ p ∣ (t-1)/p^3*(t+t/p)+1)) →
    lucasPure 23 p 5 t % 23 ≠ 0 := by decide +kernel

theorem seventh_restriction {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^7)=1) :
    256 ≤ p ∧ (2*3^(k+1)<3*p^3 ∨ (2*3^(k+1)<3*p^5 ∧ 2*p^5<3*3^(k+1))) := by
  have h5 : 5 ≤ p := by
    by_cases h : p=2
    · rw [h] at he;exact (cofactor_power_two k 6 he).elim
    have := hp.two_le
    obtain ⟨w,hw⟩ := hp.odd_of_ne_two h
    omega
  have ht : 3*3^(k+1) ≤ 2*p^7 := le_of_not_gt fun h => cofactor_seventh_top hp hp3 h he
  have hl : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h => cofactor_cubic hp hp3 (by decide : 0 < 7) h he
  have hu (h : 20 ≤ p) : 2*3^(k+1)<3*p^3 ∨ (2*3^(k+1)<3*p^5 ∧ 2*p^5<3*3^(k+1)) := by
    obtain ⟨_,b,m,hm,h1,h2⟩ := pure_window hp h (by decide : 3 ≤ 7) he
    by_cases hb : b=5
    · subst b;exact Or.inr ⟨h1,h2⟩
    have hb' : b ≤ 3 := by
      by_contra! hn;rw [show b=7 by omega] at h2;omega
    have := Nat.pow_le_pow_right hp.pos hb'
    exact Or.inl (by omega)
  by_cases hp' : 256 ≤ p
  · exact ⟨hp',hu (by omega)⟩
  have hk : k+1 < 36 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 7
    omega
  have htest := small_seventh_test ⟨p,by omega⟩ hp h5 ⟨k+1,hk⟩ hl ht hu
  have hh := (pure_odd_obstruction (s:=3) hp hp3 (by omega) (by decide) he).2
  have hc := lucasPure_zero (r:=5) (l:=23) hp hp3 (by omega) (by decide) he
  exfalso
  refine htest ?_ hc
  rcases hh with h|⟨v,hv,hv'⟩
  · exact Or.inl h.1
  refine Or.inr ⟨⟨v,hv⟩,?_⟩
  dsimp only
  rw [hv,Nat.mul_div_cancel_left _ (by positivity : 0 < p^3)]
  exact hv'


lemma ten_gap_remainder (h : ℕ) (hh : 100 ≤ h) :
    4^(6*h+3)*2^h*(10*(h+1))^3 < (25^3)^h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h hh ih =>
    have he : (4^6*2)*(10*(h+1+1))^3 ≤ (25^3)*(10*(h+1))^3 := by
      obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hh
      ring_nf
      gcongr <;> omega
    rw [show 6*(h+1)+3=6*h+3+6 by omega,pow_add,pow_succ 2,pow_succ (25^3),
      mul_mul_mul_comm (4^(6*h+3)) (4^6) (2^h) 2, mul_assoc (4^(6*h+3)*2^h)]
    calc
      _ ≤ 4^(6*h+3)*2^h*((25^3)*(10*(h+1))^3) := Nat.mul_le_mul_left _ he
      _ = _ := by rw [mul_comm (25^3), ← mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 25^3)

lemma double_remainder {t q E : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hE : 0 < E) (hs : E^3 ≤ 2^(q/10))
    (he : V t q = U t q + E ∨ U t q = V t q + E) : False := by
  have hA : q.choose (q/10) ∣ (q/5).lcmUpto * U t q :=
    double_dvd (by omega : t-1 ≤ 2*q) le_rfl (fun _ h h' => (double_carry ht hl hu h h').1)
  have hB : q.choose (q/10) ∣ (q/5).lcmUpto * V t q :=
    double_dvd (by omega : 2*t-1 ≤ q) (by omega) (fun _ h h' => (double_carry ht hl hu h h').2)
  have h : q.choose (q/10) ∣ (q/5).lcmUpto * E := by
    rcases he with h|h
    · rw [h,mul_add] at hB;exact (Nat.dvd_add_iff_right hA).mpr hB
    rw [h,mul_add] at hA;exact (Nat.dvd_add_iff_right hB).mpr hA
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) hE) h
  let m := q/10
  have h1 := wt_lower (n := 10*m) (k := m) (by decide : 0 < 1) (by decide : 0 < 9)
    (by omega) (by omega) (by omega)
  rw [one_pow,mul_one, show 10*m-m = 9*m by omega,pow_mul, pow_mul] at h1
  have h' := Nat.pow_le_pow_left (by decide : 25*9^9 ≤ (1+9)^10) m
  rw [mul_pow] at h'
  rw [← mul_assoc] at h1
  have hm := (Nat.mul_le_mul_right_iff (by positivity : 0 < (9^9)^m)).mp (h'.trans h1)
  have hq := (Nat.choose_le_choose m (by omega : 10*m ≤ q)).trans hh
  have hv : 25^m ≤ 4^(2*m+1)*E*(10*(m+1)) := by
    apply (hm.trans (Nat.mul_le_mul_left _ hq)).trans
    rw [mul_comm (10*m+1)]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _
      ((lcm_four _).trans (Nat.pow_le_pow_right (by decide) (by omega)))) (by omega)
  have hw := Nat.pow_le_pow_left hv 3
  rw [pow_right_comm 25,mul_pow,mul_pow,← pow_mul 4,show (2*m+1)*3=6*m+3 by omega] at hw
  exact (ten_gap_remainder m (by omega)).not_ge (hw.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)))

lemma double_mag_remainder {t q b E : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hb : b=t/192)
    (he : E ≤ 2*mag (2*t*q) b) : E^3 ≤ 2^(q/10) := by
  have hb3 : 3 ≤ b := by omega
  have ht' : t ≤ 256*b := by omega
  have hq' : q ≤ 5*(256*b) := by omega
  have hP : 2*t*q/b ≤ 655360*b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht') hq']
  have hc := bin_upper_nat (n:=2*t*q/b) (b:=1) (a:=2^22) (by omega : 0 < b-1) (by omega)
  rw [one_pow,one_mul] at hc
  have h := Nat.mul_le_mul (by decide : 2 ≤ 2^22) hc
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  apply (Nat.pow_le_pow_left (he.trans h) 3).trans
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem double_window_with_tail {t q E : ℕ} (ht : 729 ≤ t) (hl : 9*t ≤ 2*q)
    (hu : 5*q ≤ 24*t) (hE : 0 < E) (hs : E ≤ 2*mag (2*t*q) (t/192)) :
    V t q ≠ U t q + E ∧ U t q ≠ V t q + E := by
  have h := double_remainder ht hl hu hE (double_mag_remainder ht hl hu rfl hs)
  exact ⟨fun he => h (Or.inl he),fun he => h (Or.inr he)⟩


lemma UV_pure_step {t q : ℕ} (ht : 3 ≤ t) (hq : 2*t ≤ q) :
    U t (q+1)*V t q ≤ U t q*V t (q+1) := by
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
  · apply (Nat.mul_le_mul_right_iff (Nat.mul_pos hx hy)).mp
    calc
      _ = U t (q+1)*X * (V t q*Y) := by ac_rfl
      _ = U t q*V t q * (Z*Y) := by rw [hA]; ac_rfl
      _ ≤ U t q*V t q * ((q+1)*X) := Nat.mul_le_mul_left _ hs
      _ = U t q * X * (V t (q+1) * Y) := by rw [hB]; ac_rfl
      _ = _ := by ac_rfl
lemma UV_pure_mono {t q r : ℕ} (ht : 3 ≤ t) (hq : 2*t ≤ q) (hr : q ≤ r) :
    U t r*V t q ≤ U t q*V t r := by
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    have h0 : 0 < V t r := Nat.choose_pos (by omega)
    apply (Nat.mul_le_mul_right_iff h0).mp
    calc
      _ = U t (r+1)*V t r * V t q := by ac_rfl
      _ ≤ U t r*V t (r+1)*V t q :=
        Nat.mul_le_mul_right _ (UV_pure_step ht (by omega))
      _ = U t r*V t q*V t (r+1) := by ac_rfl
      _ ≤ U t q*V t r*V t (r+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

lemma UV_low_half {t q : ℕ} (ht : 729 ≤ t) (hl : 9*t < 2*q+2) (hu : 2*q ≤ 9*t) :
    2*V t q < U t q := by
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
  have hg := exp_poly (a := 221) (b := 230) (c := 144) (k := 9)
    (by decide) (by decide) ht (by decide +kernel) (by decide)
  rw [show 230=23*10 by decide, mul_pow] at hg
  have hh' := (Nat.mul_le_mul_left (144*(9*t+1)) hh).trans_lt hg
  rw [← mul_assoc] at hh'
  have h' := (lt_of_mul_lt_mul_right hh' (Nat.zero_le _)).trans_le hU
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (72*(9*t+1)))
  convert! h' using 1
  ring

lemma UV_high_half {t q : ℕ} (ht : 729 ≤ t) (hl : 24*t ≤ 5*q) (hu : 5*q < 24*t+5) :
    2*U t q < V t q := by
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
  have hg := exp_poly (a := 25) (b := 26) (c := 56) (k := 5)
    (by decide) (by decide) ht (by decide +kernel) (by decide)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (28*(5*t+1)))
  refine lt_of_le_of_lt ?_ (hg.trans_le hV)
  convert! Nat.mul_le_mul_left (56*(5*t+1)) hU using 1
  ring


theorem double_tail_exclude {t q E : ℕ} (ht : 729 ≤ t) (hq : 2*t ≤ q) (hE : 0 < E)
    (hE' : 2*E ≤ U t q) (hs : E ≤ 2*mag (2*t*q) (t/192))
    (he : V t q = U t q + E ∨ U t q = V t q + E) : False := by
  have hV : 0 < V t q := Nat.choose_pos (by omega)
  have hl : 9*t ≤ 2*q := by
    by_contra! h
    let r := 9*t/2
    have hr := UV_low_half (q:=r) ht (by omega) (by omega)
    have ha := UV_pure_mono (t:=t) (q:=q) (r:=r) (by omega) hq (by omega)
    have hb := Nat.mul_lt_mul_of_pos_right hr hV
    have hc : U t q ≤ 2*V t q := by omega
    nlinarith only [ha,hb,Nat.mul_le_mul_right (V t r) hc]
  have hu : 5*q ≤ 24*t := by
    by_contra! h
    let r := (24*t+4)/5
    have hr := UV_high_half (q:=r) ht (by omega) (by omega)
    have ha := UV_pure_mono (t:=t) (q:=r) (r:=q) (by omega) (by omega) (by omega)
    have hb := Nat.mul_lt_mul_of_pos_right hr hV
    have hc : V t q ≤ 2*U t q := by omega
    nlinarith only [ha,hb,Nat.mul_le_mul_right (V t r) hc]
  have hh := double_window_with_tail ht hl hu hE hs
  exact he.elim hh.1 hh.2


lemma mag_four_steps {j P : ℕ} (hj : 0 < j) (h : 8*(j+4)^2 ≤ P) :
    81*mag P j ≤ 16*mag P (j+4) := by
  have h1 := mag_step8 hj (P:=P) (by nlinarith)
  have h2 := mag_step8 (by omega : 0 < j+1) (P:=P) (by nlinarith)
  have h3 := mag_step8 (by omega : 0 < j+2) (P:=P) (by nlinarith)
  have h4 := mag_step8 (by omega : 0 < j+3) h
  linear_combination 27*h1+18*h2+12*h3+8*h4

lemma small_remainder {α : Type*} [DecidableEq α] {P b u : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hP : 8*u^2 ≤ P) (hb : 0 < b) (hb' : b+5 ≤ u) (hbP : 9*b^2 ≤ P)
    (hne : S.Nonempty) (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag P (z i) : ℤ)) (hu : ∀ i ∈ S, z i ≤ b) :
    let E := (∑ i ∈ S,w i).natAbs
    0 < E ∧ 2*E ≤ mag P u ∧ E ≤ 2*mag P b := by
  have hne' := signed_sparse S z w hne hinj hpos (fun i hi =>
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (hu i hi) 2)).trans hbP) hmag
  refine ⟨Int.natAbs_pos.mpr hne',?_,?_⟩
  · have h := small_sum_le (r:=u-4) S z w hinj hpos hmag
      (fun i hi => by have := hu i hi;omega)
    have h1 := mag_total8 (by omega : 0 < u-4) (P:=P)
      ((Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.sub_le u 4) 2)).trans hP)
    have h2 := mag_four_steps (by omega : 0 < u-4) (P:=P)
      (by rwa [Nat.sub_add_cancel (by omega : 4 ≤ u)])
    rw [Nat.sub_add_cancel (by omega : 4 ≤ u)] at h2
    omega
  have h := small_sum_le (r:=b+1) S z w hinj hpos hmag
    (fun i hi => Nat.lt_succ_of_le (hu i hi))
  rw [sum_Ico_succ_top (show 1 ≤ b from hb)] at h
  have := mag_total hb hbP
  omega


theorem two_peak_tail {k M f g x y u b : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hx : x*y=M) (hf1 : 1 < f) (hx1 : 1 < x) (hne : f ≠ x)
    (hw : ∃ c : ℕ, c ∣ M ∧ 1<c ∧ c ≠ f ∧ c ≠ x)
    (hb : 0<b) (hbu : b+5 ≤ u) (hP : 8*u^2 ≤ 3^(k+1)*M) (hbP : 9*b^2 ≤ 3^(k+1)*M)
    (hs : ∀ c d : ℕ, c*d=M → c ≠ f → c ≠ x → min (3^(k+1)*d) c ≤ b)
    (he : a (3^k*M)=1) :
    let t := 3^(k+1)
    let E := (G (t*g) f + G (t*y) x).natAbs
    0 < E ∧ 2*E ≤ mag (t*M) u ∧ E ≤ 2*mag (t*M) b := by
  let t := 3^(k+1)
  let S := ((M.divisorsAntidiagonal.erase (1,M)).erase (f,g)).erase (x,y)
  let z := fun v : ℕ × ℕ => min (t*v.2) v.1
  let w := fun v : ℕ × ℕ => G (t*v.2) v.1
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hsub : S ⊆ M.divisorsAntidiagonal :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hS : S.Nonempty := by
    obtain ⟨c,⟨d,hd⟩,hc,h1,h2⟩ := hw
    exact ⟨(c,d),mem_erase.mpr ⟨fun h => h2 (Prod.mk.inj h).1,mem_erase.mpr
      ⟨fun h => h1 (Prod.mk.inj h).1,mem_erase.mpr ⟨fun h => hc.ne' (Prod.mk.inj h).1,
        Nat.mem_divisorsAntidiagonal.mpr ⟨hd.symm,hm.ne'⟩⟩⟩⟩⟩
  have hv (v : ℕ × ℕ) (h : v ∈ S) :
      1 < v.1 ∧ 0 < v.2 ∧ v.1*v.2=M ∧ z v ≤ b := by
    have hd := (Nat.mem_divisorsAntidiagonal.mp (hsub h)).1
    have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hsub h))
    have hb' := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hsub h))
    have hd' : ∀ a b, a*b=M → v.1=a → v=(a,b) := by
      intro a b hab ha'
      exact Prod.ext ha' (Nat.eq_of_mul_eq_mul_left ha (by rw [hd,ha',hab]))
    obtain ⟨hnx,h'⟩ := mem_erase.mp h
    obtain ⟨hnf,h'⟩ := mem_erase.mp h'
    have hnu : v.1 ≠ 1 := fun hh => (mem_erase.mp h').1 (hd' 1 M (one_mul _) hh)
    exact ⟨by omega,hb',hd,hs _ _ hd (fun hh => hnf (hd' f g hf hh)) (fun hh => hnx (hd' x y hx hh))⟩
  have hmag (v : ℕ × ℕ) (h : v ∈ S) : |w v| = (mag (t*M) (z v) : ℤ) := by
    obtain ⟨h1,h2,hd,hz⟩ := hv v h
    have h3' : 1 < t*v.2 := lt_of_lt_of_le (by omega : 1 < t) (Nat.le_mul_of_pos_right _ h2)
    dsimp [w,z]
    rw [G,if_neg h1.ne',if_neg h3'.ne',sub_zero,add_zero]
    exact abs_B_min (by omega) (by omega) (by rw [← hd];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hz 2)).trans hbP)
  have hh := small_remainder S z w hP hb hbu hbP hS ((min_inj (by omega) ht3 h3).mono hsub)
    (fun v h => lt_min (Nat.mul_pos (by omega) (hv v h).2.1) (by have := (hv v h).1;omega))
    hmag (fun v h => (hv v h).2.2.2)
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hm.ne'⟩
  have h2 : (f,g) ∈ M.divisorsAntidiagonal.erase (1,M) := mem_erase.mpr
    ⟨fun h => hf1.ne' (Prod.mk.inj h).1,Nat.mem_divisorsAntidiagonal.mpr ⟨hf,hm.ne'⟩⟩
  have h3' : (x,y) ∈ (M.divisorsAntidiagonal.erase (1,M)).erase (f,g) := mem_erase.mpr
    ⟨fun h => hne (Prod.mk.inj h).1.symm,mem_erase.mpr ⟨fun h => hx1.ne' (Prod.mk.inj h).1,
      Nat.mem_divisorsAntidiagonal.mpr ⟨hx,hm.ne'⟩⟩⟩
  have hz : ∑ v ∈ M.divisorsAntidiagonal,w v = 0 := (residual (k:=k) hm h3).symm.trans (sub_eq_zero.mpr he)
  have hw1 : w (1,M) = 0 := G_unit (by change 2 < t*M;nlinarith)
  rw [← sum_erase_add _ _ h1,← sum_erase_add _ _ h2,← sum_erase_add _ _ h3',hw1] at hz
  change (∑ v ∈ S,w v) + G (t*y) x + G (t*g) f + 0 = 0 at hz
  have ha : ∑ v ∈ S,w v = -(G (t*g) f + G (t*y) x) := by omega
  rw [ha,Int.natAbs_neg] at hh
  exact hh


theorem double_peaks {k M f g x y u q : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hx : x*y=M) (hf1 : 1 < f) (hx1 : 1 < x) (hne : f ≠ x)
    (hw : ∃ c : ℕ, c ∣ M ∧ 1<c ∧ c ≠ f ∧ c ≠ x)
    (hu : 729 ≤ u) (hq : 4*u ≤ q) (hP : 3^(k+1)*M=2*u*q)
    (hzu : min (3^(k+1)*g) f = u) (hzv : min (3^(k+1)*y) x = 2*u)
    (hs : ∀ c d : ℕ, c*d=M → c ≠ f → c ≠ x → min (3^(k+1)*d) c ≤ u/192) :
    a (3^k*M) ≠ 1 := by
  intro he
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have h8 : 8*u^2 ≤ 3^(k+1)*M := by rw [hP];nlinarith
  have h9 : 9*(u/192)^2 ≤ 3^(k+1)*M := by
    nlinarith [Nat.pow_le_pow_left (show 2*(u/192) ≤ u by omega) 2]
  have h := two_peak_tail (u:=u) hm h3 hf hx hf1 hx1 hne hw (by omega : 0 < u/192)
    (by omega) h8 h9 hs he
  dsimp only at h
  rw [hP,mag_prod (by omega : 0 < u) (show 2*u*q=u*(2*q) by ring)] at h
  have hg : 0 < g := Nat.pos_of_mul_pos_left (hf.symm ▸ hm : 0 < f*g)
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hx.symm ▸ hm : 0 < x*y)
  have hU := abs_G_big ht hf1 hg (by omega : 3 ≤ u) (by omega : 3*u ≤ 2*(2*q))
    (by rw [show u*(2*q)=2*u*q by ring,← hP,← hf];ring) hzu
  have hV := abs_G_big ht hx1 hy (by omega : 3 ≤ 2*u) (by omega : 3*(2*u) ≤ 2*q)
    (by rw [← hP,← hx];ring) hzv
  rw [mag_prod (by omega : 0 < u) rfl] at hU
  rw [mag_prod (by omega : 0 < 2*u) rfl] at hV
  refine double_tail_exclude hu (by omega : 2*u ≤ q) h.1 h.2.1 h.2.2 ?_
  unfold U V
  rw [← Int.natCast_natAbs] at hU hV
  omega


theorem central_double {d R k : ℕ} (h3 : ¬3 ∣ 2*d*R) (hk : 384 ≤ 3^(k+1))
    (hd : 5 ≤ d) (hl : 3^(k+1)*(2*d)<R)
    (hadj : ∀ x : ℕ, x ∣ 2*d*R → x < R → x ≤ 2*d)
    (hprev : ∀ x : ℕ, x ∣ 2*d*R → x < 2*d → x=d ∨ 192*x ≤ d) :
    a (3^k*(2*d*R)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  obtain ⟨_,hR,_⟩ := central_even_window h3 hd hl hadj (by
    intro x hx hx';have := hprev x hx hx';omega) he
  change 384 ≤ t at hk
  change 2*(t*(2*d)) < R at hR
  rw [mul_left_comm t 2] at hR
  have htu : 729 ≤ t*d := le_trans (by decide : 729 ≤ 384*5) (Nat.mul_le_mul hk hd)
  have hp : 0 < d := by omega
  have hp' : 0 < R := by omega
  have hP : t*(2*d*R)=2*(t*d)*R := by ring
  refine double_peaks (k:=k) (by positivity) h3 (show 2*R*d=2*d*R by ring)
    (mul_comm R (2*d)) (by omega) (by omega) (by omega)
    ⟨2,⟨d*R,by ring⟩,by decide,by omega,by omega⟩ htu (by omega) hP
    (min_eq_left (by omega : t*d ≤ 2*R)) (by change min (t*(2*d)) R = _;rw [mul_left_comm];omega)
    ?_ he
  intro x y hxy hx hx'
  have ht : 384*d ≤ t*d := Nat.mul_le_mul_right d hk
  by_cases h : x<R
  · have h1 := hadj x ⟨y,hxy.symm⟩ h
    exact le_trans (min_le_right _ _) (by omega)
  have hy : y ≤ 2*d := (Nat.mul_le_mul_left_iff hp').mp
    ((Nat.mul_le_mul_right y (le_of_not_gt h)).trans_eq (hxy.trans (mul_comm _ _)))
  have hy' : y ≠ 2*d := by
    intro hv;subst y;exact hx' (Nat.mul_right_cancel (by omega : 0 < 2*d) (hxy.trans (mul_comm _ _)))
  have hyd : y ≠ d := by
    intro hv;subst y;exact hx (Nat.mul_right_cancel hp (by rw [hxy];ring))
  have h2 := (hprev y ⟨x,hxy.symm.trans (mul_comm _ _)⟩ (lt_of_le_of_ne hy hy')).resolve_left hyd
  apply le_trans (min_le_left _ _)
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 192)]
  exact le_trans (le_of_eq (by change t*y*192=t*(192*y);ring)) (Nat.mul_le_mul_left _ h2)

lemma rough_twice_gap {d x : ℕ} (hd : 1 < d) (hf : 384 ≤ d.minFac)
    (hx : x ∣ 2*d) (hx' : x < 2*d) : x=d ∨ 192*x ≤ d := by
  obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  have hi' := Nat.prime_two.eq_one_or_self_of_dvd i hi
  by_cases h : j=d
  · subst j;rcases hi' with rfl|rfl
    · exact Or.inl (one_mul _)
    exact (lt_irrefl _ hx').elim
  have hj' : j < d := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hj) h
  obtain ⟨v,hv⟩ := hj
  have hv' : 1 < v := by by_contra! hn;nlinarith
  have hm := (proper_divisor hv.symm hv').2
  right
  rcases hi' with rfl|rfl <;> nlinarith [Nat.mul_le_mul_left j (hf.trans hm)]


lemma near_central_ratio {u i : ℕ} (hu : 384 ≤ u) (hi : u ≤ i+3) (hi' : i < u) :
    9*(2*u).choose (i+1) ≤ 10*(2*u).choose i := by
  apply (Nat.mul_le_mul_right_iff (by omega : 0 < i+1)).mp
  rw [mul_assoc,Nat.choose_succ_right_eq]
  nlinarith only [Nat.mul_le_mul_left ((2*u).choose i) (by omega : 9*(2*u-i) ≤ 10*(i+1))]

lemma near_central_size {u q : ℕ} (hu : 384 ≤ u) (hq : u<q) :
    2*((2*u).choose u+1) ≤ (2*q).choose (u-1) := by
  have h1 := near_central_ratio hu (by omega : u ≤ u-1+3) (by omega)
  have h2 := near_central_ratio hu (by omega : u ≤ u-2+3) (by omega)
  have h3 := near_central_ratio hu (by omega : u ≤ u-3+3) (by omega)
  have h4 := Nat.choose_le_middle 1 (2*u)
  rw [Nat.choose_one_right,show 2*u/2=u by omega] at h4
  rw [show u-1+1=u by omega] at h1
  rw [show u-2+1=u-1 by omega] at h2
  rw [show u-3+1=u-2 by omega] at h3
  apply le_trans _ (Nat.choose_le_choose _ (show 2*u+1+1 ≤ 2*q by omega))
  have h5 := Nat.choose_succ_succ' (2*u+1) (u-2)
  have h6 := Nat.choose_succ_succ' (2*u) (u-3)
  have h7 := Nat.choose_succ_succ' (2*u) (u-2)
  rw [show u-2+1=u-1 by omega] at h5 h7
  rw [show u-3+1=u-2 by omega] at h6
  omega

lemma twice_peak_all {q u : ℕ} (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4*u) :
    2*|G (2*u) q| ≤ (↑((2*q).choose (u-1)):ℤ) := by
  by_cases h : 2*u < q
  · exact twice_peak (by omega) h hq'
  by_cases hh : q=2*u
  · rw [hh,G,B,sub_self,if_neg (by omega : 2*u ≠ 1)];simp
  have h1 := Nat.choose_le_middle (q-1) (2*u)
  rw [show 2*u/2=u by omega] at h1
  have h2 : q.choose (2*u-1) ≤ 1 := by
    rcases eq_or_lt_of_le (by omega : q ≤ 2*u-1) with hq|hq
    · rw [← hq,Nat.choose_self]
    rw [Nat.choose_eq_zero_of_lt hq];omega
  rw [G,if_neg (by omega : q ≠ 1),if_neg (by omega : 2*u ≠ 1),sub_zero,add_zero,B]
  have h3 := abs_sub (F (2*u) q) (F q (2*u))
  simp only [F,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast] at h3 ⊢
  have := near_central_size hu hq
  omega


lemma below_thirtytwo {q u b : ℕ} (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4*u)
    (hb : b=u/32) : 4*mag (2*u*q) b ≤ (2*q).choose (u-1) := by
  have hb3 : 3 ≤ b := by omega
  have hu' : u ≤ 40*b := by omega
  have hP : 2*u*q/b ≤ 12800*b := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul_left 2 hu') (show q ≤ 4*(40*b) by omega)]
  have hc := bin_upper_nat (n:=2*u*q/b) (b:=1) (a:=2^16) (by omega : 0 < b-1) (by omega)
  rw [one_pow,one_mul] at hc
  have h := Nat.mul_le_mul (by decide : 4 ≤ 2^16) hc
  rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ b),← pow_mul] at h
  have hh := bin_lower_nat (n:=2*q) (b:=1) (k:=u-1) (a:=2) (by omega)
  rw [one_pow,one_mul] at hh
  exact h.trans ((Nat.pow_le_pow_right (by decide) (by omega : 16*b ≤ u-1)).trans hh)

theorem close_pair_exclude {k M f g x y u q : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hx : x*y=M) (hne : f ≠ x) (hu : 384 ≤ u) (hq : u < q) (hq' : q ≤ 4*u)
    (hP : 3^(k+1)*M=2*u*q)
    (hzu : |G (3^(k+1)*g) f| = |G (2*q) u|) (hzv : |G (3^(k+1)*y) x| = |G (2*u) q|)
    (hs : ∀ c d : ℕ, c*d=M → c ≠ f → c ≠ x → min (3^(k+1)*d) c ≤ u/32) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hi : (x,y) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hx,hm.ne'⟩
  have hj : (f,g) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨hf,hm.ne'⟩
  have hij : (x,y) ≠ (f,g) := fun h => hne (Prod.mk.inj h).1.symm
  have hmag : |G (t*g) f| = (↑((2*q).choose (u-1)) : ℤ) := by
    rw [show t=3^(k+1) by rfl,hzu,G_F (by omega) (by omega),F,abs_mul]
    simp
  have h9 : 9*(u/32)^2 ≤ 2*u*q := by nlinarith [Nat.pow_le_pow_left (by omega : 4*(u/32) ≤ u) 2]
  intro he
  have hzero := residual (k:=k) hm h3
  rw [he,sub_self] at hzero
  refine one_tail M.divisorsAntidiagonal (fun z => min (t*z.2) z.1)
    (fun z => G (t*z.2) z.1) hi hj hij (min_inj (by omega) ht3 h3)
    ?_ (by omega : 0 < u/32) h9 ?_ ?_ ?_ hzero.symm
  · intro z hz
    exact lt_min (Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors
      (Nat.snd_mem_divisors_of_mem_antidiagonal hz)))
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
  · change 2*|G (3^(k+1)*y) x| ≤ |G (t*g) f|
    rw [hzv,hmag]
    exact twice_peak_all hu hq hq'
  · change _ ≤ |G (t*g) f|
    rw [hmag]
    exact_mod_cast below_thirtytwo hu hq hq' rfl
  · intro z hz hx' hf'
    have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz)
    have hb := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz)
    have heq := (Nat.mem_divisorsAntidiagonal.mp hz).1
    have heq' : ∀ a b, a*b=M → z.1=a → z=(a,b) := by
      intro a b hab ha'
      exact Prod.ext ha' (Nat.eq_of_mul_eq_mul_left ha (by rw [heq,ha',hab]))
    have hh := hs z.1 z.2 heq (fun h => hf' (heq' f g hf h)) (fun h => hx' (heq' x y hx h))
    exact ⟨hh,abs_G_small (by omega : 2 < t) ha hb (by rw [← hP,← heq];dsimp [t];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hh 2)).trans h9)⟩


lemma divisor_twice_bound {d x : ℕ} (hd : 1 < d) (hx : x ∣ 2*d)
    (hx' : x ≠ 2*d) (hx'' : x ≠ d) : d.minFac*x ≤ 2*d := by
  obtain ⟨i,j,hi,hj,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  have hi' := Nat.prime_two.eq_one_or_self_of_dvd i hi
  have hj' : j ≠ d := by
    intro h;subst j;rcases hi' with rfl|rfl
    · exact hx'' (one_mul _)
    exact hx' rfl
  have hjlt := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < d) hj) hj'
  obtain ⟨v,hv⟩ := hj
  have hv' : 1 < v := by by_contra! hn;nlinarith
  have hm := (proper_divisor hv.symm hv').2
  rcases hi' with rfl|rfl <;> nlinarith [Nat.mul_le_mul_left j hm]

lemma twice_rough_large {d k : ℕ} (hd : 729 ≤ d) (hf : 384 ≤ d.minFac)
    (h3 : ¬3 ∣ 2*d) (ht : d < 3^(k+1)) : a (3^k*(2*d)) ≠ 1 := by
  let t := 3^(k+1)
  change d < t at ht
  have hs (x y : ℕ) (hxy : x*y=2*d) (hx : x ≠ d) (hx' : x ≠ 2*d) :
      min (t*y) x ≤ d/192 := by
    have h := divisor_twice_bound (by omega) (show x ∣ 2*d from ⟨y,hxy.symm⟩) hx' hx
    have := Nat.mul_le_mul_right x hf
    omega
  have hP : t*(2*d)=2*d*t := mul_comm _ _
  by_cases h : 4*d ≤ t
  · refine double_peaks (k:=k) (by positivity) h3 (mul_comm d 2) (mul_one _)
      (by omega) (by omega) (by omega) ⟨2,⟨d,rfl⟩,by decide,by omega,by omega⟩ hd h hP
      (min_eq_right (by omega : d ≤ t*2)) (min_eq_right (by omega : 2*d ≤ t*1)) hs
  refine close_pair_exclude (k:=k) (by positivity) h3 (mul_comm d 2) (mul_one _)
    (by omega) (by omega : 384 ≤ d) ht (by omega) hP ?_ ?_ ?_
  · rw [mul_comm _ 2]
  · rw [mul_one,G_swap,abs_neg]
  intro x y hxy hx hx'
  exact (hs x y hxy hx hx').trans (by omega)

lemma twice_rough_small {d k : ℕ} (h3 : ¬3 ∣ 2*d) (ht : 3^(k+1) < d)
    (hf : 384*d ≤ d.minFac*3^(k+1)) :
    a (3^k*(2*d)) ≠ 1 := by
  let t := 3^(k+1)
  change t < d at ht
  change 384*d ≤ d.minFac*t at hf
  have ht0 : 0 < t := by dsimp [t];positivity
  have hd : 0 < d := by omega
  have hk : 729 ≤ t := by
    have h : 384 ≤ t := (Nat.mul_le_mul_right_iff hd).mp
      (hf.trans ((Nat.mul_le_mul_right t (Nat.minFac_le hd)).trans_eq (mul_comm d t)))
    by_cases hl : 6 ≤ k+1
    · exact Nat.pow_le_pow_right (by decide : 0 < 3) hl
    have : t ≤ 3^5 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
    omega
  have hs (x y : ℕ) (hxy : x*y=2*d) (hx : x ≠ 2*d) (hx' : x ≠ d) :
      min (t*y) x ≤ t/192 := by
    have h := divisor_twice_bound (by omega) (show x ∣ 2*d from ⟨y,hxy.symm⟩) hx hx'
    have h' : x*192 ≤ t := (Nat.mul_le_mul_left_iff (Nat.minFac_pos d)).mp (by
      nlinarith only [hf,h])
    exact le_trans (min_le_right _ _) ((Nat.le_div_iff_mul_le (by decide : 0 < 192)).mpr h')
  have hP : t*(2*d)=2*t*d := by ring
  by_cases h : 4*t ≤ d
  · refine double_peaks (k:=k) (by positivity) h3 (mul_one _) (mul_comm d 2)
      (by omega) (by omega) (by omega) ⟨2,⟨d,rfl⟩,by decide,by omega,by omega⟩ hk h hP
      (by change min (t*1) (2*d) = t;omega) (by change min (t*2) d=2*t;omega) hs
  refine close_pair_exclude (k:=k) (by positivity) h3 (mul_one _) (mul_comm d 2)
    (by omega) (by omega : 384 ≤ t) ht (by omega) hP ?_ ?_ ?_
  · rw [mul_one,G_swap,abs_neg]
  · rw [mul_comm _ 2]
  intro x y hxy hx hx'
  exact (hs x y hxy hx hx').trans (by omega)

theorem twice_rough {d k : ℕ} (hd : 1 < d) (hf : 384 ≤ d.minFac)
    (h3 : ¬3 ∣ 2*d) (he : a (3^k*(2*d))=1) :
    3^(k+1) < d ∧ d.minFac*3^(k+1)<384*d := by
  have hm := Nat.minFac_le (by omega : 0 < d)
  have hd' : 729 ≤ d := by
    obtain ⟨v,hv⟩ := Nat.minFac_dvd d
    have hv1 : 1 < v := by
      by_contra! h
      have heq : d=d.minFac := by rcases Nat.eq_zero_or_pos v with h'|h'
                                  · rw [h'] at hv;omega
                                  rw [show v=1 by omega,mul_one] at hv;exact hv
      have hp : d.Prime := by simpa only [← heq] using Nat.minFac_prime hd.ne'
      exact cofactor_twice_prime hp (by omega) k he
    have hv' := (proper_divisor hv.symm hv1).2
    exact le_trans (by decide : 729 ≤ 384*384) ((Nat.mul_le_mul hf (hf.trans hv')).trans_eq hv.symm)
  have ht : 3^(k+1) < d := by
    rcases lt_trichotomy (3^(k+1)) d with h|h|h
    · exact h
    · exact (h3 (dvd_mul_of_dvd_right (show 3 ∣ d by rw [← h];exact dvd_pow_self _ (by omega)) _)).elim
    exact (twice_rough_large hd' hf h3 h he).elim
  exact ⟨ht,lt_of_not_ge fun h => twice_rough_small h3 ht h he⟩

theorem central_double_prime {d p k : ℕ} (hp : p.Prime) (hd : 1 < d) (hf : 384 ≤ d.minFac)
    (hk : 384 ≤ 3^(k+1)) (h3 : ¬3 ∣ 2*d*p) (hl : 3^(k+1)*(2*d)<p) :
    a (3^k*(2*d*p)) ≠ 1 := by
  have hdm := Nat.minFac_le (by omega : 0 < d)
  have hdp : 2*d < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) hl
  have hdv (x : ℕ) (hx : x ∣ 2*d*p) (h : x<p) : x ∣ 2*d := by
    have hx0 := Nat.pos_of_dvd_of_pos hx (Nat.mul_pos (by omega) hp.pos)
    obtain ⟨y,hy⟩ := hx
    exact ((prime_cofactor_pair hp hy.symm).resolve_left
      (fun hh => h.not_ge (Nat.le_of_dvd hx0 hh.1))).2
  exact central_double h3 hk (by omega) hl
    (fun x hx h => Nat.le_of_dvd (by omega) (hdv x hx h))
    (fun x hx h => rough_twice_gap hd hf (hdv x hx (h.trans hdp)) h)


lemma end_ratio {K u v : ℕ} (hk : 2 ≤ K) (hk' : K^K ≤ 3*(K-1)^K)
    (hu : 0 < u) (hv : u ≤ v) (hb : 4*v ≤ K*u) :
    (K*v).choose (u-1) ≤ (K*u).choose (v-1) := by
  induction v, hv using Nat.le_induction with
  | base => exact le_rfl
  | succ v hv ih =>
    have hh := ih (by omega)
    have hp := Nat.mul_le_mul_left K hv
    have h := binom_iter_hi (n := K*v) (k := u-1) (x := K-1) (y := K)
      (by omega) K (by
        intro i hi
        rw [Nat.mul_sub,mul_one]
        have he : K*v+i+1-(u-1)+(u-1) = K*v+i+1 := by omega
        have h1 := Nat.mul_le_mul_left K (by omega : u-1 ≤ v)
        have h2 := congrArg (fun w => w*K) he
        change (_ + _)*K = _ at h2
        rw [add_mul] at h2
        rw [mul_comm K (u-1)] at h1
        omega)
    have hl : (K*(v+1)).choose (u-1) ≤ 3*(K*v).choose (u-1) := by
      rw [mul_add,mul_one]
      apply (Nat.mul_le_mul_left_iff (by exact pow_pos (by omega : 0 < K-1) K)).mp
      refine h.trans ?_
      rw [← mul_assoc,mul_comm _ 3]
      exact Nat.mul_le_mul_right _ hk'
    have hr : 3*(K*u).choose (v-1) ≤ (K*u).choose (v+1-1) := by
      apply (Nat.mul_le_mul_right_iff (by omega : 0 < v)).mp
      rw [Nat.add_sub_cancel,← Nat.sub_add_cancel (by omega : 1 ≤ v)] -- normalize v
      rw [Nat.choose_succ_right_eq]
      rw [show v-1+1=v by omega]
      nlinarith [Nat.mul_le_mul_left ((K*u).choose (v-1)) (by omega : 3*v ≤ K*u-(v-1))]
    omega


lemma end_terms {K u v : ℕ} (hk : K=8 ∨ K=16)
    (hu : 0 < u) (hv : u ≤ v) (ho : Odd v) (hb : 4*v ≤ K*u) :
    G (K*v) u + G v (K*u) ≤ 0 := by
  have hk0 : 2 ≤ K := by omega
  have hk1 : K^K ≤ 3*(K-1)^K := by rcases hk with rfl|rfl <;> decide
  have hi := end_ratio hk0 hk1 hu hv hb
  have hv1 : 1 < v ∨ v=1 := by omega
  have hp := Nat.mul_le_mul_left K hv
  rw [G_swap v]
  rcases hv1 with hv1|rfl
  · rw [G_F hv1 (by omega),F_odd _ ho]
    rcases eq_or_lt_of_le (show 1 ≤ u from hu) with hu|hu
    · rw [← hu,G_unit (by omega)];omega
    · rw [G_F hu (by omega)]
      have := F_upper (K*v) u
      omega
  · rw [show u=1 by omega];omega

lemma strict_slope {a b : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hb : b < 2*a) :
    (4*a-b+1)*(4*b-a+5)^4 < b*(4*b+4)^4 := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hab
  rw [← Nat.cast_lt (α := ℤ),← sub_pos]
  push_cast [Nat.cast_sub (by omega : b ≤ 4*a), Nat.cast_sub (by omega : a ≤ 4*b)]
  rw [hv,hu]
  push_cast
  ring_nf
  positivity


lemma H_strict_step {a b : ℕ} (ha : 81 ≤ a) (hab : a ≤ b) (hb : b < 2*a)
    (h' : H b a ≤ H a b) : H (b+1) a < H a (b+1) := by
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
  have hp : 0 < H a b := Nat.choose_pos (by omega)
  have hb0 : 0 < b := by omega
  have hh : 0 < (4*b-a+5)^4 := by positivity
  apply (mul_lt_mul_iff_left₀ (Nat.mul_pos hb0 hh)).mp
  calc
    _ = (H (b+1) a * b) * (4*b-a+5)^4 := by rw [mul_assoc]
    _ ≤ H a b * ((4*a-b+1)*(4*b-a+5)^4) := by
      rw [he,mul_assoc]
      exact Nat.mul_le_mul_right _ h'
    _ < H a b * (b*(4*b+4)^4) := Nat.mul_lt_mul_of_pos_left (strict_slope ha hab hb) hp
    _ = b*((4*b+4)^4 * H a b) := by ac_rfl
    _ ≤ b*((4*b-a+5)^4 * H a (b+1)) := Nat.mul_le_mul_left _ hf
    _ = _ := by ac_rfl

lemma H_strict {a b : ℕ} (ha : 81 ≤ a) (hab : a < b) (hb : b ≤ 2*a) :
    H b a < H a b := by
  induction b, hab using Nat.le_induction with
  | base => exact H_strict_step ha le_rfl (by omega) le_rfl
  | succ b hb' ih => exact H_strict_step ha (by omega) hb (ih (by omega)).le

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma H_twentyseven {a : ℕ} (hl : 27 < a) (hu : a < 54) : H 54 a < H a 54 := by
  have h : ∀ i : Fin 54, 27 < i.val →
      shortC (4*i.val) 53 < shortC (4*54) (i.val-1) := by decide +kernel
  unfold H
  simp only [choose_short]
  exact h ⟨a,hu⟩ hl


lemma penultimate {a v : ℕ} (hv : 27 ≤ v) (hl : a < v) (hu : v < 2*a) :
    G (4*v) (2*a) + G (2*v) (4*a) < 0 := by
  have h := middle_gap (by omega : 5 ≤ 2*a) (by omega : 2*a < 2*v) (by omega)
  unfold U at h
  rw [show 2*(2*a)=4*a by omega,show 2*(2*v)=4*v by omega] at h
  rw [G_F (by omega) (by omega), F_two _ (by omega), G_swap (2*v),
    G_F (by omega) (by omega), F_two _ (by omega)]
  omega

lemma last_three {a v : ℕ} (hv : v=27 ∨ 81 ≤ v) (ha : Even a) (hl : a < 2*v)
    (hu : v < 2*a) (hne : a ≠ v) :
    G (8*v) a + G (4*v) (2*a) + G (2*v) (4*a) < 0 := by
  have hv' : 27 ≤ v := by omega
  rcases lt_or_gt_of_ne hne with h|h
  · have hi := penultimate hv' h hu
    obtain ⟨z,hz⟩ := ha
    rw [← two_mul] at hz; subst a
    have hj := even_neg (by omega : 1 < 8*v) (by omega : 0 < z) (.inr (by omega))
    omega
  have hi : H (2*v) a < H a (2*v) := by
    rcases hv with rfl|hv
    · exact H_twentyseven h hl
    · exact H_strict (by omega) hl (by omega)
  have hj := even_neg (by omega : 1 < 4*v) (by omega : 0 < a) (.inr (by omega))
  unfold H at hi
  rw [show 4*(2*v)=8*v by omega] at hi
  rw [G_F (by omega) (by omega),G_swap (2*v),
    G_F (d := 4*a) (by omega) (by omega), F_two _ (by omega)]
  obtain ⟨z,hz⟩ := ha
  rw [← two_mul] at hz; subst a
  rw [F_two _ (by omega)]
  omega


lemma long_prefix {u v s : ℕ} (hu : 0 < u) (hl : u*2^(s+2)<2*v) :
    ∑ j ∈ range (s+2), G (v*2^(s+5-j)) (u*2^j) < 0 := by
  have hv : 0 < v := by omega
  have hu' : u ≤ u*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have hv' : v ≤ v*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have h0 : 5*u ≤ v*2^(s+4) := by
    rw [show u*2^(s+2)=4*(u*2^s) by ring] at hl
    rw [show v*2^(s+4)=16*(v*2^s) by ring];omega
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.sub_zero,zero_add,pow_zero,mul_one,pow_one]
  rw [show v*2^(s+5)=2*(v*2^(s+4)) by ring,mul_comm u 2,add_assoc,add_comm (G _ (2*u))]
  apply add_neg_of_nonpos_of_neg _ (even_start hu h0)
  apply sum_nonpos
  intro j hj
  have hj' := mem_range.mp hj
  have h1 : 4*v ≤ v*2^(s+5-(j+1+1)) := by
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (show 2^2 ≤ _ from Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : u*2^(j+1+1) ≤ u*2^(s+2) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  rw [show u*2^(j+1+1)=2*(u*2^(j+1)) by ring] at h2 ⊢
  exact even_neg (by omega) (by positivity) (.inr (by omega))


lemma dyadic_tail (u v s : ℕ) :
    (∑ j ∈ range (s+3+1), G (v*2^(s+3-j)) (u*2^j)) =
      (∑ j ∈ range s, G (v*2^(s+3-j)) (u*2^j)) +
      G (8*v) (u*2^s) + G (4*v) (2*(u*2^s)) + G (2*v) (4*(u*2^s)) +
      G v (8*(u*2^s)) := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,
    show s+3-s=3 by omega,show s+3-(s+1)=2 by omega,show s+3-(s+2)=1 by omega,
    Nat.sub_self,pow_zero,mul_one]
  ring_nf

lemma dyadic_low {u v s : ℕ} (hu : 0 < u) (hv : v=27 ∨ 81 ≤ v) (ho : Odd v)
    (hl : u*2^s < 2*v) (hh : v < 2*(u*2^s)) (hz : s=0 → u<v) :
    ∑ j ∈ range (s+3+1), G (v*2^(s+3-j)) (u*2^j) < 0 := by
  rw [dyadic_tail]
  have hv0 : 27 ≤ v := by omega
  cases s with
  | zero =>
    simp only [sum_range_zero,zero_add,pow_zero,mul_one] at *
    have he := end_terms (K:=8) (.inl rfl) hu (hz trivial).le ho (by omega)
    have hg := penultimate hv0 (hz trivial) hh
    omega
  | succ s =>
    have he : Even (u*2^(s+1)) := by rw [pow_succ,← mul_assoc];exact even_two.mul_left _
    have hi := last_three hv he hl hh (fun h => (by obtain ⟨w,hw⟩ := he;obtain ⟨z,hz⟩ := ho;omega))
    cases s with
    | zero =>
      norm_num only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,pow_zero,mul_one,
        pow_one,show (2:ℕ)^4=16 by decide] at *
      have h := end_terms (K:=16) (.inr rfl) hu (by omega) ho (by omega)
      rw [mul_comm v 16,show 8*(u*2)=16*u by omega]
      omega
    | succ s =>
      have h0 := long_prefix (s:=s) hu hl
      have h1 := even_neg (by omega : 1 < v) (by positivity : 0 < 4*(u*2^(s+2))) (.inl ho)
      rw [show 2*(4*(u*2^(s+2)))=8*(u*2^(s+2)) by ring] at h1
      rw [show s+1+1=s+2 by omega,show s+2+3=s+5 by omega]
      rw [show s+1+1=s+2 by omega] at hi
      omega


lemma dyadic_all {u v s : ℕ} (hu : 0 < u) (hv : v=27 ∨ 81 ≤ v) (ho : Odd v)
    (hl : u*2^s < 2*v) (hz : s=0 → u<v) :
    ∑ j ∈ range (s+3+1), G (v*2^(s+3-j)) (u*2^j) < 0 := by
  rcases lt_or_ge v (2*(u*2^s)) with h|h
  · exact dyadic_low hu hv ho hl h hz
  obtain ⟨z,hz'⟩ := ho
  have h0 : 2*(u*2^s)<v := by omega
  have hi : u ≤ u*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have hj : v ≤ v*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := even_block_neg (f:=u) (g:=1) (r:=s+2) (t:=v) ⟨z,hz'⟩ (by omega) hu
    (by decide) (by rw [show v*1*2^(s+2)=4*(v*2^s) by ring];omega)
    (by rw [show u*1*2^(s+2+1)=8*(u*2^s) by ring];omega)
  simpa only [mul_one] using h1

lemma dyadic_range {k L s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2^(s+3))
    (hk : 2 ≤ k) (hl : L*2^s < 2*3^(k+1)) (hz : s=0 → L<3^(k+1)) :
    a (3^k*(L*2^(s+3))) < 1 := by
  apply even_reduce (r:=s+2) ho h3
  intro f g he hf hg
  have h1 := (Nat.le_mul_of_pos_right _ hg.pos).trans_eq he
  have h2 := Nat.le_mul_of_pos_right (3^(k+1)) hg.pos
  apply dyadic_all (s:=s) hf _ (((show Odd 3 by decide).pow).mul hg)
    ((Nat.mul_le_mul_right _ h1).trans_lt (hl.trans_le (Nat.mul_le_mul_left _ h2)))
    (fun hs => h1.trans_lt ((hz hs).trans_le h2))
  rcases eq_or_lt_of_le hk with rfl|hk
  · obtain ⟨w,hw⟩ := hg
    norm_num
    omega
  · exact .inr ((show 3^4 ≤ 3^(k+1) by exact Nat.pow_le_pow_right (by decide) (by omega)).trans h2)


theorem high_dyadic {k M : ℕ} (h3 : ¬3 ∣ M) (hl : 1000 < 3^k*M)
    (h8 : 8 ∣ M) (h : M ≤ 16*3^(k+1)) (hz : 16 ∣ M ∨ M ≤ 8*3^(k+1)) :
    a (3^k*M) < 1 := by
  have hk : 2 ≤ k := by
    by_contra! hk
    interval_cases k <;> norm_num at * <;> omega
  have hM : 0 < M := Nat.pos_of_mul_pos_left (by omega : 0 < 3^k*M)
  obtain ⟨u,hu⟩ := h8
  have hu0 : 0 < u := by omega
  obtain ⟨s,L,ho,hs⟩ := Nat.exists_eq_two_pow_mul_odd hu0.ne'
  have he : M=L*2^(s+3) := by rw [hu,hs];ring
  have he' : M=8*(L*2^s) := by rw [he];ring
  have hd := dvd_pow_self 3 (by omega : k+1 ≠ 0)
  rw [he] at h3 ⊢
  apply dyadic_range ho h3 hk
  · have h1 : M ≠ 16*3^(k+1) := by
      intro hh
      apply h3
      rw [← he,hh]
      exact dvd_mul_of_dvd_right hd _
    omega
  intro h0
  rw [h0,pow_zero,mul_one] at he'
  have h1 : M ≠ 8*3^(k+1) := by
    intro hh
    apply h3
    rw [← he,hh]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨z,hz'⟩ := ho
  omega


lemma null_shift {x y b m : ℕ} (hx : 0 < x) (hy : 1 < y)
    (hd : 3^(b+m) ∣ x) (hn : ¬3^(b+1) ∣ y-1)
    (hz : (3:ℤ) ∣ F (x-1) (y-1)) :
    (3:ℤ)^(m+1) ∣ F x y := by
  have h : (3:ℤ)^(b+1+m) ∣ F x y * ↑(y-1) := by
    rw [F_mul hx hy,dvd_neg,show b+1+m=b+m+1 by omega,pow_succ]
    apply mul_dvd_mul (by exact_mod_cast hd : (3:ℤ)^(b+m) ∣ x)
    simpa only [F, show y-1-1=y-2 by omega] using hz
  have h' := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,mul_comm,Int.natAbs_natCast,Int.natAbs_pow] at h'
  have hh := prime_split_aux Nat.prime_three (b+1) m _ _ hn h'
  apply Int.natAbs_dvd_natAbs.mp
  simpa using hh

lemma null_three {y g b m : ℕ} (hy : 1 < y) (hg : 0 < g)
    (ht : 2 < 3^(b+m))
    (h1 : 3^(b+m)*g+1 < y ∨ ¬3^b ∣ y-1 ∨
      (¬3^(b+1) ∣ y-1) ∧ (3:ℤ) ∣ F (3^(b+m)*g-1) (y-1))
    (h2 : y+1 < 3^(b+m)*g ∨ ¬3^b ∣ y+1) :
    (3:ℤ)^(m+1) ∣ G (3^(b+m)*g) y := by
  rcases h1 with h|h|⟨h,h'⟩
  · exact other_three hy hg ht (.inl h) h2
  · exact other_three hy hg ht (.inr h) h2
  have hd : 3^(b+m) ∣ 3^(b+m)*g := dvd_mul_right _ _
  have hx : 2 < 3^(b+m)*g := ht.trans_le (Nat.le_mul_of_pos_right _ hg)
  rw [G,B,if_neg hy.ne',if_neg (by omega : 3^(b+m)*g ≠ 1),sub_zero,add_zero]
  apply dvd_sub (null_shift (by omega) hy hd h h')
  rcases h2 with h|h
  · simp [F,Nat.choose_eq_zero_of_lt (by omega : y < 3^(b+m)*g-1)]
  exact choose_back Nat.prime_three hd (by omega) h


lemma null_power {p k r j b : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hj : 0 < j) (hjr : j < r) (ht : p^j < 3^(k+1)) (hd : 3^b ∣ p^j-1)
    (hu : ∀ i, 0 < i → i ≤ r → i ≠ j →
      (3^(k+1)*p^(r-i)+1 < p^i ∨ ¬3^b ∣ p^i-1 ∨
        (¬3^(b+1) ∣ p^i-1) ∧ (3:ℤ) ∣ F (3^(k+1)*p^(r-i)-1) (p^i-1)) ∧
      (p^i+1 < 3^(k+1)*p^(r-i) ∨ ¬3^b ∣ p^i+1)) :
    a (3^k*p^r) ≠ 1 := by
  have hp0 := hp.pos
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' (u : ℕ) : ¬3 ∣ p^u := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  have ht' : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hx := one_lt_pow₀ hp.one_lt hj.ne'
  have hb : b ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h.le
    have := Nat.le_of_dvd (by omega : 0 < p^j-1) hd
    omega
  let m := k+1-b
  have hm : b+m=k+1 := by dsimp [m];omega
  have hj' : p^j+1 < 3^(k+1)*p^(r-j) := by
    obtain ⟨z,hz⟩ := ho.pow (n:=j)
    obtain ⟨w,hw⟩ := (show Odd 3 by decide).pow (n:=k+1)
    have := Nat.le_mul_of_pos_right (3^(k+1)) (by positivity : 0 < p^(r-j))
    omega
  have hmod : a (3^k*p^r)-1 ≡ F (3^(k+1)*p^(r-j)) (p^j) [ZMOD (3:ℤ)^(m+1)] := by
    rw [residual (by positivity) (h3' _), Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp]
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r+1),
      if i=j then F (3^(k+1)*p^(r-j)) (p^j) else 0)
    · apply Int.ModEq.sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.pow_div (by omega : i ≤ r) hp0]
      split
      next he => rw [he,G_F hx hj']
      next he =>
        by_cases h0 : i=0
        · rw [h0,pow_zero,G_unit (ht'.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))]
        obtain ⟨h1,h2⟩ := hu i (by omega) (by omega) he
        rw [Int.modEq_zero_iff_dvd,← hm]
        exact null_three (b:=b) (one_lt_pow₀ hp.one_lt h0) (by positivity)
          (by rwa [hm]) (by rwa [hm]) (by rwa [hm])
    · rw [sum_ite_eq',if_pos (mem_range.mpr (by omega : j < r+1))]
  intro he
  rw [he,sub_self,← hm] at hmod
  exact front_exact_three hx (by rw [hm];exact ht.le) (h3' _) hd (Int.modEq_zero_iff_dvd.mp hmod.symm)


lemma last_floor {p t b : ℕ} (hp : 5 ≤ p) (hb : 0 < b)
    (hl : p^b*p+2*t ≤ t*p) (hu : 2*(t*p)<2*(p^b*p)+5*t) :
    (p^(b+1)-2)/t = p-3 := by
  have hp0 : 0 < p := by omega
  have hbp := Nat.le_of_dvd (by positivity : 0 < p^b) (dvd_pow_self p hb.ne')
  have ht : 5 ≤ t := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_right (by omega : t < p^b) hp0
    omega
  apply Nat.div_eq_of_lt_le
  · rw [pow_succ,mul_comm _ t,Nat.mul_sub]
    have := Nat.mul_le_mul_left t hp
    omega
  · rw [pow_succ,mul_comm _ t,mul_add,Nat.mul_sub,mul_one]
    have := Nat.mul_le_mul_left t hp
    omega

lemma last_lucas {p k b : ℕ} (hp : 5 ≤ p) (hb : 0 < b)
    (hl : p^b*p+2*3^(k+1) ≤ 3^(k+1)*p)
    (hu : 2*(3^(k+1)*p)<2*(p^b*p)+5*3^(k+1)) (hc : ¬3 ∣ p) :
    (3:ℤ) ∣ F (3^(k+1)*p-1) (p^(b+1)-1) := by
  have hp0 : 0 < p := by omega
  have he := Nat.le_of_dvd (by positivity : 0 < p^(b+1)) (dvd_pow_self p (by omega))
  have hh := lucas_minus_power Nat.prime_three (by decide) hp0 (p^(b+1)-2) (k+1)
  rw [mul_comm p,show p^(b+1)-2+1=p^(b+1)-1 by omega,last_floor hp hb hl hu] at hh
  apply hh.dvd_iff.mpr
  rw [F,Nat.add_sub_cancel,← show p-1-2=p-3 by omega, Nat.choose_symm (by omega : 2 ≤ p-1)]
  apply dvd_mul_of_dvd_right
  suffices 3 ∣ (p-1).choose 2 by exact_mod_cast this
  have hh' : 3 ∣ (p-1).choose 2*2 := by
    rw [show 2=1+1 by rfl,Nat.choose_succ_right_eq,Nat.choose_one_right]
    exact Nat.prime_three.dvd_mul.mpr (by omega)
  exact (Nat.prime_three.dvd_mul.mp hh').resolve_right (by decide)


lemma period_null {p k r j d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : j=d*3^w) (hjr : j<r) (ht : p^j < 3^(k+1))
    (hfront : ∀ i, 2*j ≤ i → i ≤ r → 3^(k+1)*p^(r-i)+1 < p^i ∨
      i=2*j ∧ (3:ℤ) ∣ F (3^(k+1)*p^(r-i)-1) (p^i-1))
    (hback : ∀ i, 0 < i → i ≤ r → j ∣ 2*i → ¬j ∣ i → p^i+1 < 3^(k+1)*p^(r-i)) :
    a (3^k*p^r) ≠ 1 := by
  have hj0 : 0 < j := by rw [hj];positivity
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  let B := padicValNat 3 (p^d-1)+w
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ j ∣ i := by
    rw [hj]
    exact three_period hp.one_lt h3 hd hd1 hd2 hi
  apply null_power hp hp3 ho hj0 hjr ht ((per j hj0).mpr (dvd_refl _))
  intro i hi hir hij
  constructor
  · by_cases hx : j ∣ i
    · have h2 : 2*j ≤ i := by
        obtain ⟨u,rfl⟩ := hx
        have h2 : 2 ≤ u := by
          by_contra! h
          interval_cases u <;> simp_all only [mul_zero,mul_one] <;> omega
        rw [mul_comm 2]; exact Nat.mul_le_mul_left _ h2
      rcases hfront i h2 hir with h|⟨h,h'⟩
      · exact .inl h
      refine .inr (.inr ⟨?_,h'⟩)
      rw [h,show B+1=padicValNat 3 (p^d-1)+(w+1) by dsimp [B];omega,
        three_period hp.one_lt h3 hd hd1 hd2 (by omega : 0 < 2*j),pow_succ,← mul_assoc,← hj]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    exact .inr (.inl (mt (per _ hi).mp hx))
  apply or_iff_not_imp_right.mpr
  intro hn'
  have hn := not_not.mp hn'
  have he := one_lt_pow₀ hp.one_lt hi.ne'
  have hji : j ∣ 2*i := by
    apply (per _ (by omega : 0 < 2*i)).mp
    rw [two_mul,pow_add p,show p^i*p^i-1=(p^i+1)*(p^i-1) by
      rw [Nat.mul_sub,mul_one,add_mul,one_mul];have := Nat.le_mul_of_pos_right (p^i+1) (by omega : 0 < p^i);omega]
    exact dvd_mul_of_dvd_left hn _
  have hji' : ¬j ∣ i := by
    intro h
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    have hv := dvd_pow_self 3 (by dsimp [B];omega : B ≠ 0)
    have := hv.trans ((per _ hi).mpr h)
    have := hv.trans hn
    omega
  exact hback i hi hir hji hji'


lemma odd_step {a b : ℕ} (ha : Odd a) (hb : Odd b) (h : a < b) : a+1 < b := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  omega

lemma band_early {p b m i t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hto : Odd t)
    (hl : 2*p^b < 3*t) (hi : i < b+m) : p^i+1 < t*p^(b+2*m-i) := by
  have hp0 : 0 < p := by omega
  apply odd_step ho.pow (hto.mul ho.pow)
  have h := Nat.pow_le_pow_right hp0 (by omega : i+1 ≤ b+(b+2*m-i))
  rw [pow_succ,pow_add] at h
  have hh := Nat.mul_lt_mul_of_pos_right hl (by positivity : 0 < p^(b+2*m-i))
  rw [mul_assoc,mul_assoc 3] at hh
  have := Nat.mul_le_mul_left (p^i) hp
  omega

lemma band_late {p b m i t : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hto : Odd t)
    (hu : 2*t < 3*p^b) (hi : b+m ≤ i) (hi' : i ≤ b+2*m)
    (h : b+m < i ∨ t < p^b) : t*p^(b+2*m-i)+1 < p^i := by
  have hp0 : 0 < p := by omega
  apply odd_step (hto.mul ho.pow) ho.pow
  rcases h with h|h
  · have h' := Nat.pow_le_pow_right hp0 (by omega : b+(b+2*m-i)+1 ≤ i)
    rw [pow_succ,pow_add] at h'
    have hh := Nat.mul_lt_mul_of_pos_right hu (by positivity : 0 < p^(b+2*m-i))
    rw [mul_assoc,mul_assoc 3] at hh
    have := Nat.mul_le_mul_left (p^b*p^(b+2*m-i)) hp
    omega
  have hh := Nat.mul_lt_mul_of_pos_right h (by positivity : 0 < p^(b+2*m-i))
  rw [← pow_add] at hh
  exact hh.trans_le (Nat.pow_le_pow_right hp0 (by omega))

lemma null_at_boundary {p b k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (ht : p^b < 3^(k+1)) (hu : 2*3^(k+1)<3*p^b)
    (he : a (3^k*p^(b+2))=1) : (3:ℤ) ∣ F (3^(k+1)*p-1) (p^(b+1)-1) := by
  have h1 := odd_step ((hp.odd_of_ne_two (by omega)).pow)
    ((by decide : Odd 3).pow) ht
  have h2 : p^2 ≤ 3^(k+1) := (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ b)).trans ht.le
  have hh := size_right (j:=0) (m:=b+1) (k:=k) hp hp'
    (by rw [pow_succ p b,pow_one];nlinarith [Nat.mul_le_mul_right p h1])
    (by rw [pow_succ p b,pow_one];nlinarith [Nat.mul_lt_mul_of_pos_right hu hp.pos])
    (by simpa using h2) (by rw [show 0+1+(b+1)=b+2 by omega];exact he)
  rw [pow_zero,mul_one,pow_one,pow_succ p b] at hh
  exact last_lucas (by omega) (by omega) (by omega) (by omega)
    (fun h => by have := hp.eq_one_or_self_of_dvd 3 h;omega)


theorem period_band {p k b m j d w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hb : 3 ≤ b)
    (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^b)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hj : j=d*3^w) (hjb : j<b) (hjm : b+m ≤ 2*j)
    (ha : b+m<2*j ∨ 3^(k+1)<p^b ∨ m=1)
    (hb' : d=1 ∨ 2*(b+2*m)<3*j ∨ 3*j<2*(b+m) ∧ 2*(b+2*m)<5*j) :
    a (3^k*p^(b+2*m)) ≠ 1 := by
  intro he
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  have hpt : p^j < 3^(k+1) := by
    have hh := Nat.pow_le_pow_right hp.pos (by omega : j+1 ≤ b)
    rw [pow_succ] at hh
    by_contra! hn
    have hh' := Nat.mul_le_mul_right p hn
    have := Nat.mul_le_mul_left (3^(k+1)) hp'
    omega
  refine period_null hp (by omega) ho hd hd1 hd2 hj (by omega) hpt ?_ ?_ he
  · intro i hi hir
    by_cases hx : b+m < i ∨ 3^(k+1)<p^b
    · exact .inl (band_late (by omega) ho hto hu (by omega) hir hx)
    have hm : m=1 := by omega
    have ht : p^b < 3^(k+1) := by
      have h3 := dvd_pow_self 3 (by omega : k+1 ≠ 0)
      have hn : 3^(k+1) ≠ p^b := by
        intro h
        have := hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow (h ▸ h3 : 3 ∣ p^b))
        omega
      omega
    right
    refine ⟨by omega,?_⟩
    rw [show b+2*m-i=1 by omega,pow_one,show i=b+1 by omega]
    rw [hm] at he
    exact null_at_boundary hp hp' hb ht hu he
  intro i hi hir hji hn
  have hj0 : 0 < j := by rw [hj];positivity
  apply band_early (by omega) ho hto hl
  rcases hb' with h|h
  · exfalso
    rw [hj,h,one_mul] at hn hji
    exact hn ((Nat.Coprime.pow_right _ (show Nat.Coprime 2 3 by decide)).symm.dvd_of_dvd_mul_left hji)
  obtain ⟨z,hz⟩ := hji
  have hz5 : z < 5 := by
    by_contra! hh
    have := Nat.mul_le_mul_left j hh
    omega
  have hne (x : ℕ) (he' : z=2*x) : False := by
    rw [he',mul_left_comm] at hz
    exact hn ⟨x,by omega⟩
  interval_cases z <;> first | omega | exact (hne 1 rfl).elim | exact (hne 2 rfl).elim


lemma one_period_band {p k b m w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 1 [MOD 3]) (hb : 3 ≤ b) (hl : 2*p^b < 3*3^(k+1)) (hu : 2*3^(k+1) < 3*p^b)
    (hjb : 3^w < b) (hjm : b+m ≤ 2*3^w)
    (ha : b+m<2*3^w ∨ 3^(k+1)<p^b ∨ m=1) :
    a (3^k*p^(b+2*m)) ≠ 1 := by
  have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
  exact period_band (w:=w) hp hp' hb hl hu (by decide : 0 < 1) h1
    (fun _ _ => one_dvd _) (one_mul _).symm hjb hjm ha (.inl rfl)

theorem seventh_class {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (he : a (3^k*p^7)=1) : p ≡ 2 [MOD 3] := by
  obtain ⟨hp',hh⟩ := seventh_restriction hp hp3 he
  rcases hh with hu|⟨hu,hl⟩
  · have hl : 2*p^3 < 3*3^(k+1) := lt_of_not_ge fun h =>
      cofactor_cubic hp hp3 (by decide : 0 < 7) h he
    exact (odd_near_three (s:=3) hp hp' (by decide) hl hu he).2.2.2.1
  rcases three_classes hp hp3 with hc|hc
  · exact (one_period_band (w:=1) (m:=1) hp hp' hc (by decide) hl hu
      (by decide) (by decide) (by omega) he).elim
  exact hc


lemma shift_last {g : ℕ} (hg : 0 < g) (l : ℕ) :
    F (3^l*g-1) (3^l) ≡ 1 [ZMOD 9] := by
  induction l with
  | zero => simp [F]
  | succ l ih =>
    have hh := F_shift_scale (x:=3^l*g) (y:=3^l) (a:=0) Nat.prime_three
      (by decide) (by simp) (by positivity) (by positivity)
    rw [pow_succ,mul_right_comm]
    exact hh.trans ih

lemma shift_upper {k g y : ℕ} (hg : 0 < g) (hl : 2*3^k < y)
    (hu : y ≤ 3^(k+1)) : F (3^(k+1)*g-1) y ≡ 1 [ZMOD 9] := by
  suffices ∀ z, y ≤ z → z ≤ 3^(k+1) →
      F (3^(k+1)*g-1) y ≡ F (3^(k+1)*g-1) z [ZMOD 9] from
    (this _ hu le_rfl).trans (shift_last hg _)
  intro z hz hz'
  induction z,hz using Nat.le_induction with
  | base => exact Int.ModEq.refl _
  | succ z hz ih =>
    have hd : ¬3^k ∣ z := by
      rintro ⟨w,rfl⟩
      rw [pow_succ] at hz'
      rcases lt_or_ge w 3 with h|h
      · have := Nat.mul_le_mul_left (3^k) (by omega : w ≤ 2)
        omega
      have := Nat.mul_le_mul_left (3^k) h
      omega
    have h := choose_front (b:=k) (m:=1) Nat.prime_three (dvd_mul_right (3^(k+1)) g)
      (by positivity) (by omega : 1 < z+1) (by simpa using hd)
    apply (ih (by omega)).trans
    rw [signed_step (by positivity) (by omega),Int.modEq_iff_dvd,add_sub_cancel_left]
    exact h

lemma shift_good {k g y : ℕ} (hg : 0 < g) (hy : 1 < y) (hu : y ≤ 3^(k+1))
    (hb : y ≤ 3^k ∨ 2*3^k+1 < y) :
    F (3^(k+1)*g-1) (y-1) ≡ 1 [ZMOD 9] := by
  rcases hb with hb|hb
  · rw [F]
    exact alt_many (b:=k) (m:=1) Nat.prime_three
      (by rw [Nat.sub_add_cancel (by positivity : 0 < 3^(k+1)*g)];exact dvd_mul_right _ _) (by omega)
  exact shift_upper hg (by omega) (by omega)


lemma cube_mod_nine {x : ℤ} (hx : x ≡ 1 [ZMOD 3]) :
    x^3 ≡ 1 [ZMOD 9] ∧ x^2+x+1 ≡ 3 [ZMOD 9] := by
  obtain ⟨z,hz⟩ := hx.symm.dvd
  rw [show x=1+3*z by omega]
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨-(z+3*z^2+3*z^3),by ring⟩
  · exact Int.modEq_iff_dvd.mpr ⟨-(z+z^2),by ring⟩

lemma geom_mod_nine {x : ℤ} {n : ℕ} (hx : x ≡ 1 [ZMOD 3])
    (hn : x ≡ 1 [ZMOD 9] ∨ 3 ∣ n) :
    (∑ i ∈ range n, x^i) ≡ n [ZMOD 9] := by
  rcases hn with h|⟨l,rfl⟩
  · simpa using (Int.ModEq.sum (s:=range n) (fun i _ => h.pow i))
  obtain ⟨h,h'⟩ := cube_mod_nine hx
  induction l with
  | zero => simp
  | succ l ih =>
    rw [mul_add,mul_one,sum_range_add]
    have hs : (∑ i ∈ range 3, x^(3*l+i)) ≡ 3 [ZMOD 9] := by
      simp only [pow_add,← mul_sum,pow_mul]
      have hh := (h.pow l).mul h'
      rw [one_pow,one_mul] at hh
      simpa [sum_range_succ,add_comm,add_left_comm,add_assoc] using hh
    simpa only [Nat.cast_add,Nat.cast_ofNat] using ih.add hs

lemma geom_weight {x : ℤ} {n : ℕ} (hx : x ≡ 1 [ZMOD 3])
    (hn : x ≡ 1 [ZMOD 9] ∨ 3 ∣ n) :
    (∑ i ∈ range n, x^i) ≡ n*x [ZMOD 9] := by
  apply (geom_mod_nine hx hn).trans
  rcases hn with h|⟨l,rfl⟩
  · simpa using (h.symm.mul_left (n:ℤ))
  obtain ⟨z,hz⟩ := hx.symm.dvd
  rw [Int.modEq_iff_dvd,show x=1+3*z by omega]
  push_cast
  exact ⟨l*z,by ring⟩


lemma scaled_good {t g y n : ℕ} (hy : 1 < y) (hu : y+1 < t*g)
    (hz : F (t*g-1) (y-1) ≡ 1 [ZMOD 9])
    (hx : (y:ℤ) ≡ 1 [ZMOD 3]) (hn : (y:ℤ) ≡ 1 [ZMOD 9] ∨ 3 ∣ n) :
    ((y:ℤ)^n-1)*G (t*g) y ≡ -(t:ℤ)*g*y*n [ZMOD 9*t] := by
  have hh : G (t*g) y*((y:ℤ)-1) = -((t:ℤ)*g*F (t*g-1) (y-1)) := by
    simpa only [F,show y-1-1=y-2 by omega,Nat.cast_mul] using (front_shift hy hu)
  rw [← geom_sum_mul,mul_assoc,mul_comm _ (G _ _),hh]
  have he := ((geom_weight hx hn).mul hz).mul_left (-(g:ℤ))
  rw [mul_one] at he
  obtain ⟨z,hz'⟩ := he.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨z,?_⟩
  linear_combination (t:ℤ)*hz'

lemma period_weight {p k u l r n : ℕ} (hp : 1 < p) (ho : Odd p) (hu : 0 < u)
    (hd : 3 ∣ p^u-1) (hl : 0 < l) (hr : u*l ≤ r) (hn : l*n=840)
    (ht : p^(u*l) < 3^(k+1)) (hz : p^(u*l) ≤ 3^k ∨ 2*3^k+1 < p^(u*l)) :
    ((p:ℤ)^(u*840)-1)*G (3^(k+1)*p^(r-u*l)) (p^(u*l)) ≡
      -(↑(3^(k+1) : ℕ):ℤ)*p^r*n [ZMOD 9*↑(3^(k+1):ℕ)] := by
  have hp0 : 0 < p := by omega
  have hx := one_lt_pow₀ hp (show u*l ≠ 0 by positivity)
  have hh : p^(u*l)+1<3^(k+1)*p^(r-u*l) :=
    (odd_step ho.pow ((by decide : Odd 3).pow) ht).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : (p:ℤ)^u ≡ 1 [ZMOD 3] := by
    have hv := one_lt_pow₀ hp hu.ne'
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,← Nat.cast_pow,← Nat.cast_one (R:=ℤ),
      ← Nat.cast_sub (by omega : 1 ≤ p^u)]
    exact_mod_cast hd
  have h3 : (↑(p^(u*l)) : ℤ) ≡ 1 [ZMOD 3] := by
    rw [Nat.cast_pow,pow_mul];simpa using hc.pow l
  have h9 : (↑(p^(u*l)) : ℤ) ≡ 1 [ZMOD 9] ∨ 3 ∣ n := by
    rcases Nat.prime_three.dvd_mul.mp (show 3 ∣ l*n by rw [hn];decide) with ⟨z,hz'⟩|h
    · left
      rw [Nat.cast_pow,pow_mul,hz',pow_mul]
      simpa using (cube_mod_nine hc).1.pow z
    exact .inr h
  have hs := scaled_good hx hh (shift_good (by positivity) hx ht.le hz) h3 h9
  rw [Nat.cast_pow p (u*l),← pow_mul,mul_assoc u,hn,Nat.cast_pow p,
    mul_assoc _ ((p:ℤ)^(r-u*l)),← pow_add,Nat.sub_add_cancel hr] at hs
  exact hs


lemma scaled_other_three {k b g y : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g)
    (hd : (3:ℤ)^(b+1) ∣ D)
    (h1 : 3^(k+1)*g+1 < y ∨ ¬3^b ∣ y-1)
    (h2 : y+1 < 3^(k+1)*g ∨ ¬3^b ∣ y+1) :
    D*G (3^(k+1)*g) y ≡ 0 [ZMOD 9*↑(3^(k+1):ℕ)] := by
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,
    show 9*(3:ℤ)^(k+1)=3^(k+3) by ring]
  rcases lt_or_ge (k+1) b with hb|hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+3 ≤ b+1)).trans hd) _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  rw [hm] at ht h1 h2
  rw [hm]
  have hi := mul_dvd_mul hd (other_three hy hg ht h1 h2)
  rw [← pow_add,show b+1+(m+1)=k+3 by omega] at hi
  exact hi

lemma factor_weight {p d w u : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (h : u=d*3^w) : (3:ℤ)^(padicValNat 3 (p^d-1)+w+1) ∣ (p:ℤ)^(u*840)-1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hu : 0 < u := by rw [h];positivity
  have h' := (three_period (a:=w+1) (i:=u*840) hp.one_lt h3 hd hd1 hd2 (by positivity)).mpr
    (by rw [pow_succ,← mul_assoc,← h];exact mul_dvd_mul_left _ (by decide))
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
    add_assoc _ w]
  exact_mod_cast h'


lemma sum_at_multiples {f : ℕ → ℤ} {r u L : ℕ} {c z : ℤ}
    (hu : 0 < u) (hr : u*L ≤ r)
    (h0 : ∀ i, i ≤ r → (∀ j, j < L → i ≠ u*(j+1)) → f i ≡ 0 [ZMOD z])
    (h1 : ∀ j, j < L → f (u*(j+1)) ≡ c*↑(840/(j+1):ℕ) [ZMOD z]) :
    (∑ i ∈ range (r+1), f i) ≡ c*↑(∑ j ∈ range L, 840/(j+1):ℕ) [ZMOD z] := by
  let S := (range L).image (fun j => u*(j+1))
  have hs : S ⊆ range (r+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ (mem_range.mp hj)).trans hr))
  have hh : (∑ i ∈ range (r+1), f i) ≡ ∑ i ∈ S, f i [ZMOD z] := by
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r+1), if i ∈ S then f i else 0)
    · apply Int.ModEq.sum
      intro i hi
      split
      · exact Int.ModEq.refl _
      next hh =>
        exact h0 i (by have := mem_range.mp hi;omega)
          (fun j hj he => hh (mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩))
    rw [← sum_filter,show (range (r+1)).filter (fun i => i ∈ S)=S by
      ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)]
  apply hh.trans
  unfold S
  rw [sum_image (by
    intro a _ b _ h
    exact Nat.succ.inj ((Nat.mul_left_cancel hu) h)),Nat.cast_sum,mul_sum]
  exact Int.ModEq.sum fun j hj => h1 j (mem_range.mp hj)

lemma sum_weights {L : ℕ} (h : L=6 ∨ L=8) : ¬9 ∣ ∑ j ∈ range L, 840/(j+1) := by
  rcases h with rfl|rfl <;> decide


theorem weight_period {p k r u L d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (he : u=d*3^w) (hL : L=6 ∨ L=8) (hr : u*L ≤ r)
    (ht : p^(u*L) < 3^(k+1)) (hz : p^(u*L) ≤ 3^k ∨ 2*3^k+1 < p^(u*L))
    (h1 : ∀ i, u*(L+1) ≤ i → i ≤ r → 3^(k+1)*p^(r-i)+1 < p^i)
    (h2 : ∀ i, u*L < i → i ≤ r → p^i+1 < 3^(k+1)*p^(r-i) ∨ ¬3 ∣ p^i+1) :
    a (3^k*p^r) ≠ 1 := by
  have hu : 0 < u := by rw [he];positivity
  have hp0 := hp.pos
  have hp' : 3 ≤ p := by have := hp.two_le;obtain ⟨a,ha⟩ := ho;omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' : ¬3 ∣ p^r := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  let t := 3^(k+1)
  let D := (p:ℤ)^(u*840)-1
  let Z : ℤ := 9*t
  let B := padicValNat 3 (p^d-1)+w
  have hd' : (3:ℤ)^(B+1) ∣ D := factor_weight hp hp3 hd hd1 hd2 he
  have hb : 0 < B := by
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    dsimp [B];omega
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ u ∣ i := by
    rw [he];exact three_period hp.one_lt h3 hd hd1 hd2 hi
  have hmain : D*(a (3^k*p^r)-1) ≡
      (-(t:ℤ)*p^r)*↑(∑ j ∈ range L, 840/(j+1) : ℕ) [ZMOD Z] := by
    rw [residual (by positivity) h3', Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp,mul_sum]
    apply sum_at_multiples hu hr
    · intro i hi hn
      rw [Nat.pow_div hi hp0]
      by_cases h0 : i=0
      · have h3t : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
        rw [h0,pow_zero,G_unit (h3t.trans_le (Nat.le_mul_of_pos_right _ (by positivity))),mul_zero]
      apply scaled_other_three (one_lt_pow₀ hp.one_lt h0) (by positivity) hd'
      · by_cases h : u ∣ i
        · obtain ⟨v,rfl⟩ := h
          have hv : L+1 ≤ v := by
            by_contra! hh
            have hv0 : 0 < v := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h0)
            exact hn (v-1) (by omega) (by rw [Nat.sub_add_cancel hv0])
          exact .inl (h1 _ (Nat.mul_le_mul_left u hv) hi)
        exact .inr (mt (per i (by omega)).mp h)
      rcases le_or_gt i (u*L) with hi'|hi'
      · left
        exact (odd_step ho.pow ((by decide : Odd 3).pow)
          ((Nat.pow_le_pow_right hp0 hi').trans_lt ht)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
      exact (h2 i hi' hi).imp_right (fun hh h => hh ((dvd_pow_self 3 hb.ne').trans h))
    intro j hj
    have hi := Nat.mul_le_mul_left u (show j+1 ≤ L from hj)
    rw [Nat.pow_div (hi.trans hr) hp0]
    apply period_weight hp.one_lt ho hu ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) (hi.trans hr) _
      ((Nat.pow_le_pow_right hp0 hi).trans_lt ht)
    · rcases hi.eq_or_lt with hh|hh
      · rwa [hh]
      left
      have h := Nat.pow_le_pow_right hp0 (by omega : u*(j+1)+1 ≤ u*L)
      rw [pow_succ] at h
      rw [pow_succ] at ht
      have := Nat.mul_le_mul_left (p^(u*(j+1))) hp'
      omega
    have hh : j < 8 := by omega
    interval_cases j <;> decide
  intro ha
  rw [ha,sub_self,mul_zero] at hmain
  have ht0 : (t:ℤ) ≠ 0 := by unfold t;positivity
  have hh := hmain.dvd
  dsimp only [Z] at hh
  rw [sub_zero,neg_mul,neg_mul,dvd_neg,mul_assoc,mul_comm 9,mul_dvd_mul_iff_left ht0] at hh
  have hnat : 9 ∣ p^r*(∑ j ∈ range L, 840/(j+1) : ℕ) := by exact_mod_cast hh
  exact sum_weights hL (((Nat.prime_three.coprime_iff_not_dvd.mpr h3').pow_left 2).dvd_of_dvd_mul_left hnat)


lemma null_at_square {p k b : ℕ} (hp : 5 ≤ p) (ho : Odd p) (hc : p ≡ 2 [MOD 3]) (hb : 0 < b)
    (ht : 3^(k+1) < p^b) (hl : 2*p^b<3*3^(k+1)) :
    (3:ℤ) ∣ F (3^(k+1)*p^2-1) (p^b-1) := by
  have hp0 : 0 < p := by omega
  have hv := Nat.le_of_dvd (by positivity : 0 < p^b) (dvd_pow_self p hb.ne')
  have hq : p^b-2 < 2*3^(k+1) := by omega
  have hf : (p^b-2)/3^(k+1)=1 := by
    have ho' := odd_step ((by decide : Odd 3).pow) ho.pow ht
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hh := lucas_minus_power Nat.prime_three (by decide) (by positivity : 0 < p^2) (p^b-2) (k+1)
  rw [mul_comm (p^2),show p^b-2+1=p^b-1 by omega,hf] at hh
  apply hh.dvd_iff.mpr
  have hx := (Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ p^2)).mp
    (show 1 ≡ p^2 [MOD 3] from ((hc.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])).symm)
  simp only [F,Nat.add_sub_cancel,Nat.choose_one_right,pow_one,neg_mul,one_mul,dvd_neg]
  exact_mod_cast hx

lemma weight_top_twelve {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (ht : p^12 < 3^(k+1)) (hu : 3^(k+1)<p^14)
    (hz : p^12 ≤ 3^k ∨ 2*3^k+1 < p^12) : a (3^k*p^14) ≠ 1 := by
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  apply weight_period (w:=0) (u:=2) (L:=6) hp (by omega) ho (by decide) h1 h2
    rfl (.inl rfl) (by decide) ht hz
  · intro i hi hi'
    rw [show i=14 by omega,Nat.sub_self,pow_zero,mul_one]
    exact odd_step hto ho.pow hu
  intro i hi hi'
  rcases (by omega : i=13 ∨ i=14) with rfl|rfl
  · left
    apply odd_step ho.pow (hto.mul ho.pow)
    rw [show 14-13=1 by decide,pow_one,pow_succ p 12]
    exact Nat.mul_lt_mul_of_pos_right ht hp.pos
  exact .inr (fun h => (by decide : ¬3 ∣ 2^14+1)
    ((((hc.pow 14).add_right 1).dvd_iff (dvd_refl _)).mp h))


lemma lower_twelve {p k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (ht : 3^(k+1)<p^12) (hl : 2*p^12<3*3^(k+1)) : a (3^k*p^14) ≠ 1 := by
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have ho := hp.odd_of_ne_two (by omega)
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  have h6 : p^6 < 3^(k+1) := by
    have := Nat.pow_le_pow_right hp.pos (by decide : 7 ≤ 12)
    rw [pow_succ p 6] at this
    have := Nat.mul_le_mul_left (p^6) hp'
    omega
  apply period_null (w:=1) (j:=6) hp (by omega) ho (by decide) h1 h2 rfl (by decide) h6
  · intro i hi hir
    rcases (by omega : i=12 ∨ 13 ≤ i) with rfl|hi'
    · exact .inr ⟨rfl,null_at_square (by omega) ho hc (by decide : 0 < 12) ht hl⟩
    exact .inl (band_late (b:=12) (m:=1) (by omega) ho hto (by omega) hi' hir (.inr ht))
  intro i hi hir hd hn
  have : i=3 ∨ i=9 := by omega
  exact band_early (b:=12) (m:=1) (by omega) ho hto hl (by omega)

theorem cofactor_fourteenth {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (k : ℕ) :
    a (3^k*p^14) ≠ 1 := by
  intro he
  obtain ⟨_,hp',b,m,hm,hb,hu,hl⟩ := even_refined_four (s:=7) hp hp3 (by decide) he
  have ht : 3^(k+1) < p^14 := (inner_endpoint (r:=12) hp hp3 (by omega) he).1
  rcases three_classes hp hp3 with hc|hc
  · apply one_period_band (w:=2) (m:=m) hp (by omega) hc (by omega) hl hu
      (by omega) (by omega) (by omega)
    rw [← hm];exact he
  have h3 : 3^(k+1) ≠ p^12 := by
    intro h
    have h' : 3 ∣ p^12 := h ▸ dvd_pow_self _ (by omega : k+1 ≠ 0)
    have := hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow h')
    omega
  rcases (by omega : b=12 ∨ b=14) with rfl|rfl
  · rcases lt_or_gt_of_ne h3 with h|h
    · exact lower_twelve hp (by omega) hc h hl he
    apply weight_top_twelve hp (by omega) hc h ht _ he
    have h' := pure_band (m:=1) hp (by omega) (by decide) (by decide) hl hu he
    have h11 := Nat.mul_le_mul_left (p^11) hp'
    rw [← pow_succ,show 11+1=12 by rfl] at h11
    rw [pow_succ 3] at h
    norm_num only [Nat.reduceSub] at h'
    rw [pow_succ 3] at h'
    have := pow_pos hp.pos 11
    omega
  have h12 := Nat.pow_le_pow_right hp.pos (by decide : 13 ≤ 14)
  rw [pow_succ p 12] at h12
  have := Nat.mul_le_mul_left (p^12) hp'
  rw [pow_succ 3] at hl
  exact weight_top_twelve hp (by omega) hc (by rw [pow_succ 3];omega) ht (.inl (by omega)) he


lemma geom_three (x : ℤ) (n : ℕ) :
    (∑ i ∈ range (3*n), x^i) = (∑ i ∈ range n, x^i)*(1+x^n+x^(2*n)) := by
  by_cases hx : x=1
  · simp [hx];ring
  apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
  rw [geom_sum_mul,mul_right_comm,geom_sum_mul,mul_comm 3 n,pow_mul,mul_comm 2 n,pow_mul]
  ring

lemma geom_tower {a b n : ℕ} {x : ℤ} (ha : 0 < a)
    (hx : (3:ℤ)^a ∣ x-1) (hn : 3^b ∣ n) :
    (∑ i ∈ range n, x^i) ≡ n [ZMOD (3:ℤ)^(a+b)] := by
  induction b generalizing n with
  | zero =>
    have h : x ≡ 1 [ZMOD (3:ℤ)^a] := (Int.modEq_iff_dvd.mpr hx).symm
    simpa using (Int.ModEq.sum (s:=range n) (fun i _ => h.pow i))
  | succ b ih =>
    obtain ⟨k,hk⟩ := hn
    rw [pow_succ',mul_assoc] at hk
    let m := 3^b*k
    have hm : 3^b ∣ m := dvd_mul_right _ _
    have hi := ih hm
    have hdiv : (3:ℤ)^b ∣ ∑ i ∈ range m, x^i :=
      (hi.of_dvd (pow_dvd_pow _ (by omega : b ≤ a+b))).dvd_iff.mpr (by exact_mod_cast hm)
    have he := mul_dvd_mul hdiv hx
    rw [geom_sum_mul,← pow_add,add_comm b] at he
    have h3 : (3:ℤ) ∣ x^m-1 := (dvd_pow_self _ (by omega : a+b ≠ 0)).trans he
    have h4 : (3:ℤ) ∣ x^m+2 := by omega
    have hh : 1+x^m+x^(2*m) ≡ 3 [ZMOD (3:ℤ)^(a+(b+1))] := by
      apply Int.ModEq.symm
      rw [Int.modEq_iff_dvd,← add_assoc,pow_succ,
        show 1+x^m+x^(2*m)-3=(x^m-1)*(x^m+2) by ring]
      exact mul_dvd_mul he h4
    rw [hk,geom_three]
    apply (hh.mul_left (∑ i ∈ range m, x^i)).trans
    rw [← add_assoc,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_comm 3]
    exact hi.mul_right'


def harmonicBase : ℕ := 79211881234889091923261227200

lemma harmonic_dvd {l : ℕ} (hl : 0 < l) (hu : l ≤ 68) : l ∣ harmonicBase := by
  have h : ∀ i : Fin 69, 0 < i.val → i.val ∣ harmonicBase := by decide +kernel
  exact h ⟨l,by omega⟩ hl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma harmonic_check {L : ℕ} (hl : 0 < L) (hu : L ≤ 68)
    (h : L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) :
    ¬81 ∣ ∑ i ∈ range L, harmonicBase/(i+1) := by
  let f : ℕ → ℕ := Nat.rec 0 (fun i z => z+harmonicBase/(i+1))
  have he (n : ℕ) : (∑ i ∈ range n, harmonicBase/(i+1)) = f n := by
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ,ih]
  have htest : ∀ i : Fin 69, 0 < i.val → (i.val ≠ 2 ∧ i.val ≠ 7 ∧ i.val ≠ 22) →
      ¬81 ∣ f i.val := by unfold f;decide +kernel
  rw [he]
  exact htest ⟨L,by omega⟩ hl h

lemma geom_power_dvd {l a : ℕ} {x : ℤ} (hx : (3:ℤ) ∣ x-1) (ha : 3^a ∣ l) :
    (3:ℤ)^(1+a) ∣ x^l-1 := by
  have h := geom_tower (by decide : 0 < 1) (by simpa using hx : (3:ℤ)^1 ∣ x-1) ha
  have hd : (3:ℤ)^a ∣ ∑ i ∈ range l, x^i :=
    (h.of_dvd (pow_dvd_pow _ (by omega : a ≤ 1+a))).dvd_iff.mpr (by exact_mod_cast ha)
  rw [← geom_sum_mul,add_comm,pow_succ]
  exact mul_dvd_mul hd hx

lemma geom_harmonic {x : ℤ} {l n : ℕ} (hx : (3:ℤ) ∣ x-1) (hn : l*n=harmonicBase) :
    (∑ i ∈ range n, (x^l)^i) ≡ n*x^l [ZMOD 81] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpos : l*n ≠ 0 := by rw [hn];decide
  have h : 3 ≤ padicValNat 3 l + padicValNat 3 n := by
    rw [← padicValNat.mul (left_ne_zero_of_mul hpos) (right_ne_zero_of_mul hpos),
      ← padicValNat_dvd_iff_le hpos,hn]
    decide
  have h1 := geom_power_dvd hx (show 3^(padicValNat 3 l) ∣ l from pow_padicValNat_dvd)
  have h2 : 3^(padicValNat 3 n) ∣ n := pow_padicValNat_dvd
  have h3 := geom_tower (by omega : 0 < 1+padicValNat 3 l) h1 h2
  have hh : (81:ℤ) ∣ 3^(1+padicValNat 3 l + padicValNat 3 n) :=
    pow_dvd_pow 3 (show 4 ≤ 1+padicValNat 3 l + padicValNat 3 n by omega)
  apply (h3.of_dvd hh).trans
  rw [Int.modEq_iff_dvd,show (n:ℤ)*x^l-n=(x^l-1)*n by ring]
  apply hh.trans
  rw [pow_add]
  exact mul_dvd_mul h1 (by exact_mod_cast h2)


lemma harmonic_good {t g y n : ℕ} (hy : 1 < y) (hu : y+1 < t*g)
    (hz : F (t*g-1) (y-1) ≡ 1 [ZMOD 81])
    (hgeom : (∑ i ∈ range n, (y:ℤ)^i) ≡ n*y [ZMOD 81]) :
    ((y:ℤ)^n-1)*G (t*g) y ≡ -(t:ℤ)*g*y*n [ZMOD 81*t] := by
  have hh : G (t*g) y*((y:ℤ)-1) = -((t:ℤ)*g*F (t*g-1) (y-1)) := by
    simpa only [F,show y-1-1=y-2 by omega,Nat.cast_mul] using (front_shift hy hu)
  rw [← geom_sum_mul,mul_assoc,mul_comm _ (G _ _),hh]
  have he := (hgeom.mul hz).mul_left (-(g:ℤ))
  rw [mul_one] at he
  obtain ⟨z,hz'⟩ := he.dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨z,?_⟩
  linear_combination (t:ℤ)*hz'

lemma harmonic_weight {p k u l r n : ℕ} (hp : 1 < p) (ho : Odd p) (hu : 0 < u)
    (hd : 3 ∣ p^u-1) (hl : 0 < l) (hr : u*l ≤ r) (hn : l*n=harmonicBase)
    (ht : 27*p^(u*l) ≤ 3^(k+1)) :
    ((p:ℤ)^(u*harmonicBase)-1)*G (3^(k+1)*p^(r-u*l)) (p^(u*l)) ≡
      -(↑(3^(k+1) : ℕ):ℤ)*p^r*n [ZMOD 81*↑(3^(k+1):ℕ)] := by
  have hp0 : 0 < p := by omega
  have hx := one_lt_pow₀ hp (show u*l ≠ 0 by positivity)
  have hh : p^(u*l)+1<3^(k+1)*p^(r-u*l) :=
    (odd_step ho.pow ((by decide : Odd 3).pow) (by omega)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have hc : (3:ℤ) ∣ (p:ℤ)^u-1 := by
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp0)]
    exact_mod_cast hd
  have hgeom := geom_harmonic hc hn
  rw [← pow_mul] at hgeom
  have hz : F (3^(k+1)*p^(r-u*l)-1) (p^(u*l)-1) ≡ 1 [ZMOD 81] := by
    have hk : 3 ≤ k+1 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1 ≤ 2)
      omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
    have hh' : 3^(k+1)=27*3^m := by rw [hm,pow_add];rfl
    rw [hh'] at ht
    have hl' := (Nat.mul_le_mul_left_iff (by decide : 0 < 27)).mp ht
    rw [F]
    exact alt_many (b:=m) (m:=3) Nat.prime_three
      (by rw [Nat.sub_add_cancel (by positivity : 0 < 3^(k+1)*p^(r-u*l)),add_comm m,← hm]
          exact dvd_mul_right _ _) (by omega)
  have hs := harmonic_good hx hh hz (n:=n) (by simpa only [Nat.cast_pow] using hgeom)
  rw [Nat.cast_pow p (u*l),← pow_mul,mul_assoc u,hn,Nat.cast_pow p,
    mul_assoc _ ((p:ℤ)^(r-u*l)),← pow_add,Nat.sub_add_cancel hr] at hs
  exact hs


lemma harmonic_other {k b g y : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g)
    (hd : (3:ℤ)^(b+3) ∣ D)
    (h1 : 3^(k+1)*g+1 < y ∨ ¬3^b ∣ y-1)
    (h2 : y+1 < 3^(k+1)*g ∨ ¬3^b ∣ y+1) :
    D*G (3^(k+1)*g) y ≡ 0 [ZMOD 81*↑(3^(k+1):ℕ)] := by
  rw [Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,
    show 81*(3:ℤ)^(k+1)=3^(k+5) by ring]
  rcases lt_or_ge (k+1) b with hb|hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+5 ≤ b+3)).trans hd) _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  rw [hm] at ht h1 h2
  rw [hm]
  have hi := mul_dvd_mul hd (other_three hy hg ht h1 h2)
  rw [← pow_add,show b+3+(m+1)=k+5 by omega] at hi
  exact hi

lemma harmonic_factor {p d w u : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (h : u=d*3^w) : (3:ℤ)^(padicValNat 3 (p^d-1)+w+3) ∣ (p:ℤ)^(u*harmonicBase)-1 := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have hu : 0 < u := by rw [h];positivity
  have h' := (three_period (a:=w+3) (i:=u*harmonicBase) hp.one_lt h3 hd hd1 hd2 (by exact Nat.mul_pos hu (by decide))).mpr
    (by rw [pow_add 3 w,← mul_assoc,← h];exact mul_dvd_mul_left _ (by decide))
  rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
    add_assoc _ w]
  exact_mod_cast h'

lemma harmonic_sum {f : ℕ → ℤ} {r u L : ℕ} {c z : ℤ}
    (hu : 0 < u) (hr : u*L ≤ r)
    (h0 : ∀ i, i ≤ r → (∀ j, j < L → i ≠ u*(j+1)) → f i ≡ 0 [ZMOD z])
    (h1 : ∀ j, j < L → f (u*(j+1)) ≡ c*↑(harmonicBase/(j+1):ℕ) [ZMOD z]) :
    (∑ i ∈ range (r+1), f i) ≡ c*↑(∑ j ∈ range L, harmonicBase/(j+1):ℕ) [ZMOD z] := by
  let S := (range L).image (fun j => u*(j+1))
  have hs : S ⊆ range (r+1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ (mem_range.mp hj)).trans hr))
  have hh : (∑ i ∈ range (r+1), f i) ≡ ∑ i ∈ S, f i [ZMOD z] := by
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r+1), if i ∈ S then f i else 0)
    · apply Int.ModEq.sum
      intro i hi
      split
      · exact Int.ModEq.refl _
      next hh =>
        exact h0 i (by have := mem_range.mp hi;omega)
          (fun j hj he => hh (mem_image.mpr ⟨j,mem_range.mpr hj,he.symm⟩))
    rw [← sum_filter,show (range (r+1)).filter (fun i => i ∈ S)=S by
      ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)]
  apply hh.trans
  unfold S
  rw [sum_image (by
    intro a _ b _ h
    exact Nat.succ.inj ((Nat.mul_left_cancel hu) h)),Nat.cast_sum,mul_sum]
  exact Int.ModEq.sum fun j hj => h1 j (mem_range.mp hj)


theorem harmonic_period {p k r u L d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (he : u=d*3^w) (hL : 0 < L) (hL' : L ≤ 68) (hgood : L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) (hr : u*L ≤ r)
    (ht : 27*p^(u*L) ≤ 3^(k+1))
    (h1 : ∀ i, u*(L+1) ≤ i → i ≤ r → 3^(k+1)*p^(r-i)+1 < p^i)
    (h2 : ∀ i, u*L < i → i ≤ r → p^i+1 < 3^(k+1)*p^(r-i) ∨ ¬3^(padicValNat 3 (p^d-1)+w) ∣ p^i+1) :
    a (3^k*p^r) ≠ 1 := by
  have hu : 0 < u := by rw [he];positivity
  have hp0 := hp.pos
  have hp' : 3 ≤ p := by have := hp.two_le;obtain ⟨a,ha⟩ := ho;omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' : ¬3 ∣ p^r := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  let t := 3^(k+1)
  let D := (p:ℤ)^(u*harmonicBase)-1
  let Z : ℤ := 81*t
  let B := padicValNat 3 (p^d-1)+w
  have hd' : (3:ℤ)^(B+3) ∣ D := harmonic_factor hp hp3 hd hd1 hd2 he
  have hb : 0 < B := by
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    dsimp [B];omega
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ u ∣ i := by
    rw [he];exact three_period hp.one_lt h3 hd hd1 hd2 hi
  have hmain : D*(a (3^k*p^r)-1) ≡
      (-(t:ℤ)*p^r)*↑(∑ j ∈ range L, harmonicBase/(j+1) : ℕ) [ZMOD Z] := by
    rw [residual (by positivity) h3', Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp,mul_sum]
    apply harmonic_sum hu hr
    · intro i hi hn
      rw [Nat.pow_div hi hp0]
      by_cases h0 : i=0
      · have h3t : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
        rw [h0,pow_zero,G_unit (h3t.trans_le (Nat.le_mul_of_pos_right _ (by positivity))),mul_zero]
      apply harmonic_other (one_lt_pow₀ hp.one_lt h0) (by positivity) hd'
      · by_cases h : u ∣ i
        · obtain ⟨v,rfl⟩ := h
          have hv : L+1 ≤ v := by
            by_contra! hh
            have hv0 : 0 < v := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h0)
            exact hn (v-1) (by omega) (by rw [Nat.sub_add_cancel hv0])
          exact .inl (h1 _ (Nat.mul_le_mul_left u hv) hi)
        exact .inr (mt (per i (by omega)).mp h)
      rcases le_or_gt i (u*L) with hi'|hi'
      · left
        exact (odd_step ho.pow ((by decide : Odd 3).pow)
          ((Nat.pow_le_pow_right hp0 hi').trans_lt (by have := pow_pos hp0 (u*L);omega))).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
      exact h2 i hi' hi
    intro j hj
    have hi := Nat.mul_le_mul_left u (show j+1 ≤ L from hj)
    rw [Nat.pow_div (hi.trans hr) hp0]
    apply harmonic_weight hp.one_lt ho hu ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) (hi.trans hr)
    · exact Nat.mul_div_cancel' (harmonic_dvd (by omega) (by omega))
    exact (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp0 hi)).trans ht
  intro ha
  rw [ha,sub_self,mul_zero] at hmain
  have ht0 : (t:ℤ) ≠ 0 := by unfold t;positivity
  have hh := hmain.dvd
  dsimp only [Z] at hh
  rw [sub_zero,neg_mul,neg_mul,dvd_neg,mul_assoc,mul_comm 81,mul_dvd_mul_iff_left ht0] at hh
  have hnat : 81 ∣ p^r*(∑ j ∈ range L, harmonicBase/(j+1) : ℕ) := by exact_mod_cast hh
  exact harmonic_check hL hL' hgood (((Nat.prime_three.coprime_iff_not_dvd.mpr h3').pow_left 4).dvd_of_dvd_mul_left hnat)


lemma harmonic_length (N : ℕ) (hN : 23 ≤ N) :
    ∃ w L : ℕ, 23 ≤ L ∧ L ≤ 68 ∧ 3^w*L ≤ N ∧ N < 3^w*(L+1) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ 68
    · exact ⟨0,N,hN,h,by simp,by simp⟩
    obtain ⟨w,L,hl,hu,h1,h2⟩ := ih (N/3) (by omega) (by omega)
    refine ⟨w+1,L,hl,hu,?_,?_⟩ <;> rw [pow_succ',mul_assoc] <;> omega

theorem harmonic_top {p k r d : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hr : d < r) (ht : 27*p^(r-1) ≤ 3^(k+1)) (hu : 3^(k+1) < p^r)
    (he : ¬3 ∣ p^r+1) (ha : (r-1)/d ≠ 2 ∧ (r-1)/d ≠ 7 ∧ (r-1)/d ≠ 22) :
    a (3^k*p^r) ≠ 1 := by
  let N := (r-1)/d
  have hN : 0 < N := Nat.div_pos (by omega) hd
  obtain ⟨w,L,hl,hL,hg,h1,h2⟩ : ∃ w L : ℕ, 0 < L ∧ L ≤ 68 ∧
      (L ≠ 2 ∧ L ≠ 7 ∧ L ≠ 22) ∧ 3^w*L ≤ N ∧ N < 3^w*(L+1) := by
    by_cases h : 23 ≤ N
    · obtain ⟨w,L,hl,hL,h1,h2⟩ := harmonic_length N h
      exact ⟨w,L,by omega,hL,by omega,h1,h2⟩
    exact ⟨0,N,hN,by omega,ha,by simp,by simp⟩
  have hlow := (Nat.le_div_iff_mul_le hd).mp h1
  have hhigh := (Nat.div_lt_iff_lt_mul hd).mp h2
  rw [mul_comm _ d,← mul_assoc] at hlow hhigh
  have hto : Odd (3^(k+1)) := (by decide : Odd 3).pow
  apply harmonic_period (w:=w) hp hp3 ho hd hd1 hd2 rfl hl hL hg (by omega)
    ((Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp.pos hlow)).trans ht)
  · intro i hi hir
    rw [show i=r by omega,Nat.sub_self,pow_zero,mul_one]
    exact odd_step hto ho.pow hu
  intro i _ hir
  rcases hir.eq_or_lt with rfl|h
  · have h1 := one_lt_pow₀ hp.one_lt hd.ne'
    have hb := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    exact .inr (fun h => he ((dvd_pow_self 3 (by omega : padicValNat 3 (p^d-1)+w ≠ 0)).trans h))
  left
  have hh := Nat.pow_le_pow_right hp.pos (by omega : i ≤ r-1)
  have := pow_pos hp.pos i
  have hp0 := hp.pos
  exact (odd_step ho.pow hto (by omega)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))


theorem harmonic_pure {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (p ≡ 1 [MOD 3] ∧ (r=8 ∨ r=23)) ∨
    (p ≡ 2 [MOD 3] ∧ (Odd r ∨ r=16 ∨ r=46)) := by
  have hu : 3^(k+1) < p^r := by
    have h := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
      (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
  have ht : 27*p^(r-1) ≤ 3^(k+1) := by
    have h := Nat.mul_le_mul_left (p^(r-1)) hp'
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    omega
  have ho := hp.odd_of_ne_two (by omega)
  rcases three_classes hp (by omega) with hc|hc
  · refine .inl ⟨hc,?_⟩
    have h1 : 3 ∣ p^1-1 := by rw [pow_one];exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp hc.symm
    have h2 := hc.pow r
    rw [one_pow,Nat.ModEq] at h2
    by_contra! hn
    exact harmonic_top hp (by omega) ho (by decide : 0 < 1) h1 (fun _ _ => one_dvd _)
      (by omega) ht hu (by omega) (by omega) he
  refine .inr ⟨hc,?_⟩
  rcases Nat.even_or_odd r with ⟨m,hm⟩|hm
  · obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
    have h3 := ((hc.pow 2).trans (by decide : 2^2 ≡ 1 [MOD 3])).pow m
    rw [one_pow,← pow_mul,two_mul,← hm,Nat.ModEq] at h3
    by_contra! hn
    exact harmonic_top hp (by omega) ho (by decide : 0 < 2) h1 h2
      (by omega) ht hu (by omega) (by omega) he
  exact .inl hm


lemma harmonic_front {p k r u L d w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (he : u=d*3^w) (hL : 0 < L) (hL' : L ≤ 68) (hr : u*L ≤ r-1)
    (ht : 27*p^(r-1) ≤ 3^(k+1))
    (hr' : r-1 < u*(L+1)) (hr0 : 1 < r) (ha : a (3^k*p^r)=1) :
    ((p:ℤ)^(u*harmonicBase)-1)*F (p^r) (3^(k+1)) ≡
      (-(↑(3^(k+1):ℕ):ℤ)*p^r)*↑(∑ j ∈ range L, harmonicBase/(j+1) : ℕ)
        [ZMOD 81*↑(3^(k+1):ℕ)] := by
  have hu : 0 < u := by rw [he];positivity
  have hp0 := hp.pos
  have hp' : 3 ≤ p := by have := hp.two_le;obtain ⟨a,ha⟩ := ho;omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  have h3' : ¬3 ∣ p^r := fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)
  let t := 3^(k+1)
  let D := (p:ℤ)^(u*harmonicBase)-1
  let Z : ℤ := 81*t
  let B := padicValNat 3 (p^d-1)+w
  have hd' : (3:ℤ)^(B+3) ∣ D := harmonic_factor hp hp3 hd hd1 hd2 he
  have hb : 0 < B := by
    have hh := one_lt_pow₀ hp.one_lt hd.ne'
    have := one_le_padicValNat_of_dvd (by omega : p^d-1 ≠ 0) hd1
    dsimp [B];omega
  have per (i : ℕ) (hi : 0 < i) : 3^B ∣ p^i-1 ↔ u ∣ i := by
    rw [he];exact three_period hp.one_lt h3 hd hd1 hd2 hi
  have hsum : (∑ i ∈ range (r-1+1), G (3^(k+1)*(p^r/p^i)) (p^i)) =
      F (p^r) (3^(k+1)) := by
    have hh := residual (k:=k) (by positivity) h3'
    have ht' : 3^(k+1) < p^r := by
      have h := (inner_endpoint (r:=r-2) hp hp3 (by omega) (k:=k)
        (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
      rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
    have ht0 : 1 < 3^(k+1) := one_lt_pow₀ (by decide) (by omega)
    rw [ha,sub_self,Nat.sum_divisorsAntidiagonal (fun x y => G (3^(k+1)*y) x),
      Nat.sum_divisors_prime_pow hp,sum_range_succ,Nat.div_self (by positivity : 0 < p^r),
      mul_one,G_swap (3^(k+1)),G_F ht0 (odd_step ((by decide : Odd 3).pow) ho.pow ht')] at hh
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg];exact hh.symm)
  rw [← hsum,mul_sum]
  apply harmonic_sum hu hr
  · intro i hi hn
    rw [Nat.pow_div (by omega : i ≤ r) hp0]
    by_cases h0 : i=0
    · have h3t : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
      rw [h0,pow_zero,G_unit (h3t.trans_le (Nat.le_mul_of_pos_right _ (by positivity))),mul_zero]
    apply harmonic_other (one_lt_pow₀ hp.one_lt h0) (by positivity) hd'
    · by_cases h : u ∣ i
      · obtain ⟨v,rfl⟩ := h
        have hv : L+1 ≤ v := by
          by_contra! hh
          have hv0 : 0 < v := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h0)
          exact hn (v-1) (by omega) (by rw [Nat.sub_add_cancel hv0])
        have := Nat.mul_le_mul_left u hv;omega
      exact .inr (mt (per i (by omega)).mp h)
    left
    exact (odd_step ho.pow ((by decide : Odd 3).pow)
      ((Nat.pow_le_pow_right hp0 hi).trans_lt (by have := pow_pos hp0 (r-1);omega))).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  intro j hj
  have hi := Nat.mul_le_mul_left u (show j+1 ≤ L from hj)
  have hi' : u*(j+1) ≤ r := by omega
  rw [Nat.pow_div hi' hp0]
  apply harmonic_weight hp.one_lt ho hu ((dvd_pow_self 3 hb.ne').trans ((per u hu).mpr (dvd_refl _))) (by omega) hi'
  · exact Nat.mul_div_cancel' (harmonic_dvd (by omega) (by omega))
  exact (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp0 (hi.trans hr))).trans ht


def harmonicNat (L : ℕ) := ∑ j ∈ range L, harmonicBase/(j+1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma odd_harmonic_check {L : ℕ} (hL : 0 < L) (hu : L ≤ 68)
    (h : 81 ∣ (2*L+1)*harmonicNat L+2*harmonicBase) :
    L=8 ∨ L=23 ∨ L=25 ∨ L=66 := by
  let f : ℕ → ℕ := Nat.rec 0 (fun i z => z+harmonicBase/(i+1))
  have he (n : ℕ) : harmonicNat n = f n := by
    unfold harmonicNat
    induction n with
    | zero => simp [f]
    | succ n ih => rw [sum_range_succ,ih]
  have htest : ∀ i : Fin 69, 0 < i.val →
      81 ∣ (2*i.val+1)*f i.val+2*harmonicBase →
      i.val=8 ∨ i.val=23 ∨ i.val=25 ∨ i.val=66 := by unfold f;decide +kernel
  rw [he] at h
  exact htest ⟨L,by omega⟩ hL h

lemma harmonic_transfer {n H : ℕ} {z : ℤ} (hn : 0 < n)
    (hz : z ≡ -(n:ℤ) [ZMOD (3:ℤ)^(1+padicValNat 3 n)])
    (hh : z*H ≡ 2*(harmonicBase:ℤ) [ZMOD 81]) :
    81 ∣ n*H+2*harmonicBase := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let a := padicValNat 3 n
  have h27 : (27:ℤ) ∣ z*H := (hh.of_dvd (by decide : (27:ℤ) ∣ 81)).dvd_iff.mpr (by decide)
  have hdiv : (3:ℤ)^(3-a) ∣ H := by
    by_cases ha : 3 ≤ a
    · rw [Nat.sub_eq_zero_of_le ha,pow_zero];exact one_dvd _
    have hne : ¬3^(1+a) ∣ z.natAbs := by
      intro h
      have h' : (3:ℤ)^(1+a) ∣ z := Int.natAbs_dvd_natAbs.mp (by simpa using h)
      have h'' := dvd_neg.mp (hz.dvd_iff.mp h')
      have h''' : 3^(1+a) ∣ n := by exact_mod_cast h''
      have := (padicValNat_dvd_iff_le hn.ne').mp h'''
      change 1+a ≤ a at this
      omega
    have h27' := Int.natAbs_dvd_natAbs.mpr h27
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h27'
    have h := prime_split_aux Nat.prime_three (1+a) (2-a) _ H hne
      (by rw [show 1+a+(2-a)=3 by omega];exact h27')
    rw [show 2-a+1=3-a by omega] at h
    exact_mod_cast h
  have hd := mul_dvd_mul hz.dvd hdiv
  rw [← pow_add,sub_mul] at hd
  have hm : -(n:ℤ)*H ≡ z*H [ZMOD 81] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr
      ((pow_dvd_pow 3 (show 4 ≤ 1+padicValNat 3 n+(3-a) by dsimp [a];omega)).trans hd))
  have hi := (hm.trans hh).dvd
  rw [neg_mul,sub_neg_eq_add,add_comm] at hi
  exact_mod_cast hi


lemma odd_endpoint_algebra {y f z t : ℤ} {n H : ℕ} (hn : 0 < n)
    (hy : y ≡ 1 [ZMOD 3]) (hy' : y ≠ 1) (ht : t ≠ 0) (hz : z ≡ 1 [ZMOD 3])
    (hf : f*(1-y^n)=t*z)
    (hh : ((y^2)^harmonicBase-1)*f ≡ t*y^n*H [ZMOD 81*t]) :
    81 ∣ n*H+2*harmonicBase := by
  let E := ∑ i ∈ range n, y^i
  let A := ∑ i ∈ range harmonicBase, (y^2)^i
  have e : E*(y-1) = y^n-1 := geom_sum_mul _ _
  have wa : A*(y^2-1) = (y^2)^harmonicBase-1 := geom_sum_mul _ _
  have h : -E*y^n*H ≡ A*(y+1)*z [ZMOD 81] := by
    rw [← wa] at hh
    obtain ⟨b,hb⟩ := hh.dvd
    rw [Int.modEq_iff_dvd]
    refine ⟨b*E,?_⟩
    apply mul_left_cancel₀ ht
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy')
    have he : f*(E*(y-1)) = -(t*z) := by rw [e];linear_combination -hf
    linear_combination E*(y-1)*hb + A*(y^2-1)*he
  have ha : A ≡ harmonicBase [ZMOD 81] := by
    have h1 := hy.pow 2
    rw [one_pow] at h1
    have ha' := geom_tower (x:=y^2) (by decide : 0 < 1) (by simpa using h1.symm.dvd) (by decide : 3^3 ∣ harmonicBase)
    exact ha'
  have h2 : A*(y+1)*z ≡ 2*(harmonicBase:ℤ) [ZMOD 81] := by
    apply ((ha.mul_right _).mul_right _).trans
    have hz' := ((hy.add_right 1).mul hz).dvd
    norm_num at hz'
    have h3 := mul_dvd_mul (by decide : (27:ℤ) ∣ (harmonicBase:ℤ)) hz'
    rw [Int.modEq_iff_dvd]
    rw [mul_sub,mul_comm (harmonicBase:ℤ) 2,← mul_assoc] at h3
    exact h3
  have h0 := Int.modEq_iff_dvd.mp hy.symm
  have h3 := geom_tower (by decide : 0 < 1) h0 (show 3^(padicValNat 3 n) ∣ n from pow_padicValNat_dvd)
  have h4 := Int.modEq_iff_dvd.mpr (geom_power_dvd h0 (show 3^(padicValNat 3 n) ∣ n from pow_padicValNat_dvd))
  apply harmonic_transfer hn _ (h.trans h2)
  simpa using h3.neg.mul h4.symm


lemma odd_top_length {p k r w L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hc : p ≡ 2 [MOD 3]) (hr : 1 < r) (ht : 27*p^(r-1) ≤ 3^(k+1))
    (hu : 3^(k+1) < p^r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1)
    (hL : 0 < L) (hL' : L ≤ 68) (hn : r=3^w*(2*L+1)) :
    L=8 ∨ L=23 ∨ L=25 ∨ L=66 := by
  have hw0 : 0 < 3^w := by positivity
  have heq : r=2*3^w*L+3^w := by rw [hn];ring
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have h := harmonic_front (w:=w) (u:=2*3^w) hp hp3 ho (by decide) h1 h2
    rfl hL hL' (by omega) ht (by rw [mul_add,mul_one];omega) hr he
  let t := 3^(k+1)
  let y := -((p:ℤ)^(3^w))
  have ht0 : 2 < t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hyn : (p:ℤ)^r = -y^(2*L+1) := by
    dsimp [y]
    rw [Odd.neg_pow (show Odd (2*L+1) from ⟨L,rfl⟩),neg_neg,← pow_mul,← hn]
  have hy2 : (p:ℤ)^(2*3^w*harmonicBase)=(y^2)^harmonicBase := by
    dsimp [y]
    rw [neg_sq,← pow_mul,← pow_mul]
    ring
  have hy : y ≡ 1 [ZMOD 3] := by
    have hy' : (p:ℤ) ≡ -1 [ZMOD 3] := by
      have hx : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
      exact hx.trans (by decide)
    have ho' : Odd (3^w) := (by decide : Odd 3).pow
    simpa only [y,ho'.neg_one_pow,neg_neg] using (hy'.pow (3^w)).neg
  obtain ⟨z,hz,hf⟩ := rear_top (d:=p^r) (k:=k)
  have hv : (p^r+1)/3^(k+1)=1 := Nat.div_eq_of_lt_le (by omega) (by dsimp [t] at ht0;omega)
  rw [hv,Nat.cast_one] at hz
  rw [Nat.cast_pow p,hyn,neg_add_eq_sub] at hf
  rw [hy2,hyn,neg_mul_neg] at h
  have hy' : y ≠ 1 := by
    dsimp [y]
    have : (0:ℤ) ≤ (p:ℤ)^(3^w) := by positivity
    omega
  exact odd_harmonic_check hL hL'
    (odd_endpoint_algebra (by omega) hy hy' (by positivity) hz hf h)


lemma period_plus {p d w i : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hd : 0 < d) (hd1 : 3 ∣ p^d-1) (hd2 : ∀ n : ℕ, 3 ∣ p^n-1 → d ∣ n)
    (hi : 0 < i) (h : 3^(padicValNat 3 (p^d-1)+w) ∣ p^i+1) :
    d*3^w ∣ 2*i := by
  have h3 : ¬3 ∣ p := fun h => hp3 ((hp.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
  apply (three_period hp.one_lt h3 hd hd1 hd2 (by omega : 0 < 2*i)).mp
  rw [two_mul,pow_add p]
  have hm := one_lt_pow₀ hp.one_lt hi.ne'
  rw [show p^i*p^i-1=(p^i+1)*(p^i-1) by
    rw [Nat.mul_sub, mul_one,add_mul,one_mul]
    have := Nat.le_mul_of_pos_right (p^i+1) (by omega : 0 < p^i)
    omega]
  exact dvd_mul_of_dvd_left h _

theorem odd_harmonic_force {p k r w L : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ho : Odd p)
    (hc : p ≡ 2 [MOD 3]) (hr : Odd r) (ht : 27*p^(r-1) ≤ 3^(k+1))
    (hu : 3^(k+1) < p^r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1)
    (hL : 23 ≤ L) (hL' : L ≤ 68) (hlo : 2*3^w*L ≤ r-1) (hhi : r-1<2*3^w*(L+1)) :
    r=3^w*(2*L+1) := by
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  have hw : 0 < 3^w := by positivity
  have hv : 0 < 2*3^w*L := by positivity
  have hd : 3^w ∣ r := by
    by_contra h
    refine harmonic_period (w:=w) hp hp3 ho (by decide) h1 h2 rfl (by omega) hL'
      (by omega) (by omega) ((Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right hp.pos hlo)).trans ht) ?_ ?_ he
    · intro i hi hi'
      rw [show i=r by omega,Nat.sub_self,pow_zero,mul_one]
      exact odd_step ((by decide : Odd 3).pow) ho.pow hu
    intro i _ hi
    rcases hi.eq_or_lt with rfl|hi
    · right
      intro ha
      exact h ((mul_dvd_mul_iff_left (by decide : (2:ℕ) ≠ 0)).mp
        (period_plus hp hp3 (by decide) h1 h2 (by omega) ha))
    left
    have hh := Nat.pow_le_pow_right hp.pos (by omega : i ≤ r-1)
    have hp0 := hp.pos
    have := pow_pos hp0 i
    exact (odd_step ho.pow ((by decide : Odd 3).pow) (by omega)).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hr0 : 0 < r := hr.pos
  obtain ⟨n,hn⟩ := hd
  have hn' : Odd n := (Nat.odd_mul.mp (hn ▸ hr : Odd (3^w*n))).2
  rw [show 2*3^w*L=3^w*(2*L) by ring] at hlo
  rw [show 2*3^w*(L+1)=3^w*(2*(L+1)) by ring] at hhi
  have hn1 : 2*L<n := (Nat.mul_lt_mul_left hw).mp (by omega)
  have hn2 : n ≤ 2*(L+1) := (Nat.mul_le_mul_left_iff hw).mp (by omega)
  obtain ⟨z,hz⟩ := hn'
  rw [hn,show n=2*L+1 by omega]


theorem top_pattern {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (p ≡ 1 [MOD 3] ∧ r=23) ∨ (p ≡ 2 [MOD 3] ∧
      (r=16 ∨ r=46 ∨ r=17 ∨ ∃ w, r=3^w*47 ∨ r=3^w*51 ∨ r=3^w*133)) := by
  have hp3 : p ≠ 3 := by omega
  have hu : 3^(k+1) < p^r := by
    have h := (inner_endpoint (r:=r-2) hp hp3 (by omega) (k:=k)
      (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)] at h
  have ht : 27*p^(r-1) ≤ 3^(k+1) := by
    have h := Nat.mul_le_mul_left (p^(r-1)) hp'
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
    omega
  have ho := hp.odd_of_ne_two (by omega)
  rcases harmonic_pure hp hp' hr hl he with ⟨hc,h⟩|⟨hc,h⟩
  · rcases h with rfl|h
    · exact (cofactor_eighth hp hp3 k he).elim
    exact .inl ⟨hc,h⟩
  refine .inr ⟨hc,?_⟩
  rcases h with h|h|h
  · let N := (r-1)/2
    have hn : r=2*N+1 := by dsimp [N];obtain ⟨z,hz⟩ := h;omega
    by_cases hN : 23 ≤ N
    · obtain ⟨w,L,h1,h2,h3,h4⟩ := harmonic_length _ hN
      have hlo : 2*3^w*L ≤ r-1 := by rw [mul_assoc];omega
      have hhi : r-1<2*3^w*(L+1) := by rw [mul_assoc];omega
      have h5 := odd_harmonic_force hp hp3 ho hc h ht hu hl he h1 h2 hlo hhi
      have h6 := odd_top_length hp hp3 ho hc (by omega) ht hu hl he (by omega) h2 h5
      right;right;right
      refine ⟨w,?_⟩
      rcases h6 with h6|rfl|rfl|rfl
      · omega
      · exact .inl h5
      · exact .inr (.inl h5)
      exact .inr (.inr h5)
    have h5 := odd_top_length (w:=0) (L:=N) hp hp3 ho hc (by omega) ht hu hl he
      (by omega) (by omega) (by simpa using hn)
    exact .inr (.inr (.inl (by omega)))
  · exact .inl h
  exact .inr (.inl h)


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

lemma length_spacing {A B s i j : ℕ} (hA : 0 < A) (hB : A ≤ B)
    (hg : 9*B^s ≤ A^(s+1)) (hi : i ≤ s) (hj : i < j) : 9*B^i ≤ A^j := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add,← mul_assoc,show i+v+1=i+1+v by omega,pow_add A] at hg
  apply le_trans _ (Nat.pow_le_pow_right hA (by omega : i+1 ≤ j))
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < A^v)).mp
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB v)).trans hg)

lemma close_lengths {A B s i j u v x y z w : ℕ} (hA : 0 < A) (hB : A ≤ B)
    (hg : 9*B^s ≤ A^(s+1)) (hn : i+j ≤ 2*s+2) (hn' : i+j=u+v)
    (hx : A^i ≤ x) (hx' : x ≤ B^i) (hy : A^j ≤ y) (hy' : y ≤ B^j)
    (hz : A^u ≤ z) (hz' : z ≤ B^u) (hw : A^v ≤ w) (hw' : w ≤ B^v)
    (hxz : x < 9*z) (hzx : z < 9*x) (hyw : y < 9*w) (hwy : w < 9*y) : i=u := by
  by_contra hn''
  rcases lt_or_gt_of_ne hn'' with h|h
  · by_cases hl : i ≤ s
    · have := length_spacing hA hB hg hl h;omega
    have := length_spacing hA hB hg (by omega : v ≤ s) (by omega : v < j);omega
  by_cases hl : u ≤ s
  · have := length_spacing hA hB hg hl h;omega
  have := length_spacing hA hB hg (by omega : j ≤ s) (by omega : j < v);omega


theorem length_window {k M A B s : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 0 < A) (hB : A ≤ B) (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B)
    (hn : M.primeFactorsList.length ≤ 2*s+2) (hg : 9*B^s ≤ A^(s+1))
    (he : a (3^k*M)=1) :
    ∃ i j : ℕ, i+j=M.primeFactorsList.length ∧
      2*A^i < 3*(3^(k+1)*B^j) ∧ 2*(3^(k+1)*A^j) < 3*B^i := by
  let t := 3^(k+1)
  have ht : 0 < t := by dsimp [t];positivity
  rcases odd_nine hM ho h3 he with ⟨f,g,hf,hg',hfg,h1,h2⟩|⟨x,z,hx,hz,hx1,h1,h2,h3'⟩
  · obtain ⟨h0,ha,hb,hc,hd⟩ := factor_lengths (by omega) hg' hfg h
    have := Nat.mul_le_mul_left (3^(k+1)) hc
    have := Nat.mul_le_mul_left (3^(k+1)) hd
    exact ⟨_,_,h0,by omega,by omega⟩
  obtain ⟨y,hy⟩ := hx
  obtain ⟨w,hw⟩ := hz
  have hy0 := Nat.pos_of_mul_pos_left (by omega : 0 < x*y)
  have hw0 := Nat.pos_of_mul_pos_left (by omega : 0 < z*w)
  have hx0 : 0 < x := by omega
  have hz0 := Nat.pos_of_mul_pos_right (by omega : 0 < z*w)
  have hxy : x < 3^(k+1)*y := by rw [hy] at h1;nlinarith
  have hzw : 3^(k+1)*w < z := by rw [hw] at h2;nlinarith
  have hxz : x < z := by nlinarith
  have hyw : y < 9*w := by
    apply (Nat.mul_lt_mul_left hx0).mp
    rw [← hy,hw]
    nlinarith [Nat.mul_lt_mul_of_pos_right h3' hw0]
  have hwy : w < y := by
    apply (Nat.mul_lt_mul_left hx0).mp
    rw [← hy,hw]
    exact Nat.mul_lt_mul_of_pos_right hxz hw0
  obtain ⟨h0,hx,hx',hy',hy''⟩ := factor_lengths hx0 hy0 hy.symm h
  obtain ⟨h0',hz,hz',hw',hw''⟩ := factor_lengths hz0 hw0 hw.symm h
  have hh := close_lengths hA hB hg (h0.le.trans hn) (h0.trans h0'.symm)
    hx hx' hy' hy'' hz hz' hw' hw'' (by omega) h3' hyw (by omega)
  have hh' : y.primeFactorsList.length=w.primeFactorsList.length := by omega
  rw [← hh] at hz'
  rw [← hh'] at hw'
  have := Nat.mul_le_mul_left (3^(k+1)) hy''
  have := Nat.mul_le_mul_left (3^(k+1)) hw'
  exact ⟨_,_,h0,by omega,by omega⟩


theorem even_length_bound {k M A B s : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 0 < A) (hB : A ≤ B) (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B)
    (hn : M.primeFactorsList.length = 2*s+2) (hg : 9*B^s ≤ A^(s+1))
    (hc : B^(s+1) ≤ 2*A^(s+1)) (he : a (3^k*M)=1) :
    2*A^(s+2) < 3*(3^(k+1)*B^s) := by
  obtain ⟨i,j,hij,hl,hu⟩ := length_window hM ho h3 hA hB h hn.le hg he
  have hb : 0 < B := by omega
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hi : s+2 ≤ i := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_right hb (by omega : i ≤ s+1)
    have := Nat.mul_le_mul ht (Nat.pow_le_pow_right hA (by omega : s+1 ≤ j))
    omega
  exact (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hA hi)).trans_lt
    (hl.trans_le (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega)))))

theorem balanced_length {k M A B n : ℕ} (hM : 1 < M) (ho : Odd M) (h3 : ¬3 ∣ M)
    (hA : 18 ≤ A) (hB : A ≤ B) (h : ∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B)
    (hn : M.primeFactorsList.length=n) (hc : B^(n/2) ≤ 2*A^(n/2))
    (he : a (3^k*M)=1) : A^(2-n%2) < 3*3^(k+1) := by
  have ha : 0 < A := by omega
  have hb : 0 < B := by omega
  have hn0 : 0 < n := by
    by_contra! hn0
    have hnil := List.length_eq_zero_iff.mp (show M.primeFactorsList.length=0 by omega)
    have := Nat.prod_primeFactorsList (by omega : M ≠ 0)
    rw [hnil,List.prod_nil] at this;omega
  rcases Nat.even_or_odd n with hne|hne
  · obtain ⟨s,hs⟩ : ∃ s, n=2*s+2 := by obtain ⟨v,hv⟩ := hne;exact ⟨v-1,by omega⟩
    rw [show n/2=s+1 by omega] at hc
    have hcb : B^s ≤ 2*A^s := by
      rw [pow_succ,pow_succ,← mul_assoc] at hc
      exact (Nat.mul_le_mul_right_iff ha).mp ((Nat.mul_le_mul_left _ hB).trans hc)
    have hg : 9*B^s ≤ A^(s+1) := by
      rw [pow_succ];have := Nat.mul_le_mul_left (A^s) hA;omega
    have hh := even_length_bound hM ho h3 ha hB h (hn.trans hs) hg hc he
    rw [show 2-n%2=2 by omega]
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 2*A^s)).mp
    rw [pow_add] at hh
    nlinarith only [hh,Nat.mul_le_mul_left (3^(k+1)) hcb]
  obtain ⟨s,hs⟩ := hne
  rw [show n/2=s by omega] at hc
  rw [show 2-n%2=1 by omega,pow_one]
  have hh := odd_length_bound hM ho h3 ha hb h (by omega : M.primeFactorsList.length=2*s+1) he
  have ht := Nat.mul_le_mul_left (A^s) hA
  have hx := pow_pos ha s
  rcases hh with ⟨_,h'⟩|⟨_,h'⟩
  · rw [pow_succ] at h';omega
  rw [pow_succ A] at h'
  apply (Nat.mul_lt_mul_left hx).mp
  nlinarith only [h',Nat.mul_le_mul_left (3^(k+1)) hc]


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

lemma chain_cut {t f g r b : ℕ} (h : 2^r*min (t*g) f ≤ b ∨ b < min (t*g) f) :
    (∑ j ∈ range (r+1), above t b (f*2^j) (g*2^(r-j))) =
      if b < min (t*g) f then chain r f (t*g) else 0 := by
  split
  next h' =>
    apply sum_congr rfl
    intro j _
    rw [above,← mul_assoc t,if_neg]
    have h1 := Nat.le_mul_of_pos_right (t*g) (by positivity : 0 < 2^(r-j))
    have h2 := Nat.le_mul_of_pos_right f (by positivity : 0 < 2^j)
    omega
  next h' =>
    have h0 := h.resolve_right h'
    apply sum_eq_zero
    intro j hj
    rw [above,← mul_assoc t,if_pos]
    have hj' := mem_range.mp hj
    rw [mul_min,mul_comm _ (t*g),mul_comm _ f] at h0
    have h1 := Nat.mul_le_mul_left (t*g) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r-j ≤ r))
    have h2 := Nat.mul_le_mul_left f (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ r))
    omega


lemma even_margin {l f : ℕ} (hf : 0 < f) (hl : 5*f ≤ l) :
    G (2*l) f + G l (2*f) ≤ -(↑((2*l).choose (f-1)):ℤ) := by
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

lemma even_block_margin {t f g r : ℕ} (ht : Odd t) (ht3 : 3 ≤ t)
    (hf : 0 < f) (hg : Odd g) (hl : 5*f ≤ t*g*2^r)
    (h : f*g*2^(r+1) < 4*t) :
    ∑ j ∈ range (r+1+1), G (t*g*2^(r+1-j)) (f*2^j) ≤
      -(↑((2*(t*g*2^r)).choose (f-1)):ℤ) := by
  rw [sum_range_succ',sum_range_succ']
  simp only [Nat.sub_zero,Nat.add_sub_cancel,zero_add,pow_zero,mul_one,pow_one]
  rw [show t*g*2^(r+1)=2*(t*g*2^r) by ring,mul_comm f 2,add_assoc,add_comm (G _ (2*f))]
  apply le_trans _ (even_margin hf hl)
  apply add_le_of_nonpos_left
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


lemma chain_mass_neg {u v b r : ℕ} (hu : b < u) (hv : Odd v) (hv' : 3 ≤ v)
    (hl : 5*u ≤ v*2^r) (hh : u*2^(r+1) < 4*v) :
    tailMass (u*v*2^(r+1)) b < -1*chain (r+1) u v := by
  have h := even_block_margin (f:=u) (g:=1) (r:=r) hv hv' (by omega) (by decide)
    (by rwa [mul_one]) (by rwa [mul_one])
  simp only [mul_one] at h
  have hp : u*v*2^(r+1)=u*(2*(v*2^r)) := by ring
  have hm := mass_lt (P:=u*v*2^(r+1)) (by rw [hp];nlinarith [Nat.mul_le_mul_left u hl]) hu
  rw [mag_prod (by omega : 0 < u) hp] at hm
  unfold chain
  omega

lemma chain_mass_pos {u v b : ℕ} (hb : b < u/2) (hu : 15 ≤ u) (ho : Odd u)
    (hl : 2*u < v) (hh : v ≤ 4*u) :
    tailMass (u*v*2^1) b < 1*chain 1 u v := by
  have ht := twice_peak hu hl hh
  have hf : G (2*v) u = (↑((2*v).choose (u-1)):ℤ) := by
    rw [G_F (by omega) (by omega),F_odd _ ho]
  have h := last_term (D:=u) (l:=2*v) (by omega) (by omega)
  rw [mag_prod (by omega : 0 < u) (show u*(2*v)=u*(2*v) by rfl)] at h
  have h' : 9*(u/2)^2 ≤ u*(2*v) := by
    nlinarith [Nat.pow_le_pow_left (by omega : 2*(u/2) ≤ u) 2]
  have hm := mass_lt h' hb
  have hs : chain 1 u v = G (2*v) u - G (2*u) v := by
    simp only [chain,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
      pow_one,pow_zero,mul_one,mul_comm u 2,mul_comm v 2]
    rw [G_swap v,sub_eq_add_neg]
  rw [hs,hf,show u*v*2^1=u*(2*v) by ring]
  have := le_abs_self (G (2*u) v)
  omega


lemma chain_sum {L r t b : ℕ} (ho : Odd L)
    (hh : ∀ f g : ℕ, f*g=L → 2^r*min (t*g) f ≤ b ∨ b < min (t*g) f) :
    (∑ z ∈ (L*2^r).divisorsAntidiagonal, above t b z.1 z.2) =
    ∑ z ∈ L.divisorsAntidiagonal.filter (fun z => b < min (t*z.2) z.1),
      chain r z.1 (t*z.2) := by
  rw [sum_prime_factor Nat.prime_two (Nat.coprime_two_right.mpr ho) r (above t b),sum_filter]
  apply sum_congr rfl
  intro z hz
  exact chain_cut (hh z.1 z.2 (Nat.mem_divisorsAntidiagonal.mp hz).1)

lemma signed_sum_lt {α : Type*} [DecidableEq α] (S : Finset α) (F : α → ℤ)
    {B c : ℤ} (hc : |c|=1) (hb : 0 ≤ B) (hs : S.Nonempty)
    (h : ∀ i ∈ S, B < c*F i) : B < |∑ z ∈ S, F z| := by
  obtain ⟨i,hi⟩ := hs
  have hd := single_le_sum (f:=fun z => c*F z) (fun z hz => hb.trans (h z hz).le) hi
  rw [← mul_sum] at hd
  have hh := hd.trans (le_abs_self _)
  rw [abs_mul,hc,one_mul] at hh
  exact (h i hi).trans_le hh


theorem chain_exclude {k L r b : ℕ} {c : ℤ} (ho : Odd L) (h3 : ¬3 ∣ L*2^r)
    (hb : 9*b^2 ≤ 3^(k+1)*(L*2^r)) (hc : |c|=1)
    (hn : ∃ f g : ℕ, f*g=L ∧ b < min (3^(k+1)*g) f)
    (hh : ∀ f g : ℕ, f*g=L → 2^r*min (3^(k+1)*g) f ≤ b ∨
      b < min (3^(k+1)*g) f ∧ tailMass (3^(k+1)*(L*2^r)) b < c*chain r f (3^(k+1)*g)) :
    a (3^k*(L*2^r)) ≠ 1 := by
  intro he
  let t := 3^(k+1)
  let S := L.divisorsAntidiagonal.filter fun z => b < min (t*z.2) z.1
  let B := tailMass (t*(L*2^r)) b
  have h0 : 0 ≤ B := Int.natCast_nonneg _
  have hs (z : ℕ × ℕ) (hz : z ∈ S) : B < c*chain r z.1 (t*z.2) := by
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    have hv := Nat.le_mul_of_pos_left (min (t*z.2) z.1) (by positivity : 0 < 2^r)
    exact ((hh _ _ (Nat.mem_divisorsAntidiagonal.mp hz).1).resolve_left
      (not_le_of_gt (lt_of_lt_of_le hz' hv))).2
  have ha := above_bound h3 hb he
  have hsum := chain_sum (r:=r) (t:=3^(k+1)) (b:=b) ho (fun f g h => (hh f g h).imp_right And.left)
  rw [hsum] at ha
  obtain ⟨f,g,hfg,hb'⟩ := hn
  have hz : (f,g) ∈ S := mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨hfg,ho.pos.ne'⟩,hb'⟩
  exact (signed_sum_lt S (fun z => chain r z.1 (t*z.2)) hc h0 ⟨_,hz⟩ hs).not_ge ha


lemma half_split {L A B s : ℕ} (hl : 0 < L)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*s) :
    ∃ f g : ℕ, f*g=L ∧ A^s ≤ f ∧ A^s ≤ g := by
  let l := L.primeFactorsList
  have h0 : l.length = 2*s := hn
  refine ⟨(l.take s).prod,(l.drop s).prod,?_,?_,?_⟩
  · rw [← List.prod_append,List.take_append_drop]
    exact Nat.prod_primeFactorsList hl.ne'
  · have hh := list_product_bounds (A:=A) (B:=B) (l.take s) (fun x hx =>
      h x (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hx))
        (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_take hx)))
    rw [List.length_take,h0,min_eq_left (by omega : s ≤ 2*s)] at hh
    exact hh.1
  · have hh := list_product_bounds (A:=A) (B:=B) (l.drop s) (fun x hx =>
      h x (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop hx))
        (Nat.dvd_of_mem_primeFactorsList (List.mem_of_mem_drop hx)))
    rw [List.length_drop,h0,show 2*s-s=s by omega] at hh
    exact hh.1

lemma length_blocks {L A B s r t f g : ℕ} (hl : 0 < L) (ht : 0 < t) (hb : 0 < B)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1)) (he : f*g=L) :
    2^r*min (t*g) f ≤ 2^r*(t*B^s) ∨
      (A^(s+1) ≤ f ∧ f ≤ B^(s+1) ∧ A^(s+1) ≤ g ∧ g ≤ B^(s+1)) := by
  have hf := Nat.pos_of_mul_pos_right (he.symm ▸ hl : 0 < f*g)
  have hg := Nat.pos_of_mul_pos_left (he.symm ▸ hl : 0 < f*g)
  obtain ⟨h0,h1,h2,h3,h4⟩ := factor_lengths hf hg he h
  rw [hn] at h0
  by_cases hu : f.primeFactorsList.length ≤ s
  · exact .inl (Nat.mul_le_mul_left _ ((min_le_right _ _).trans
      ((h2.trans (Nat.pow_le_pow_right hb hu)).trans (Nat.le_mul_of_pos_left _ ht))))
  by_cases hv : g.primeFactorsList.length ≤ s
  · exact .inl (Nat.mul_le_mul_left _ ((min_le_left _ _).trans
      (Nat.mul_le_mul_left _ (h4.trans (Nat.pow_le_pow_right hb hv)))))
  rw [show f.primeFactorsList.length=s+1 by omega] at h1 h2
  rw [show g.primeFactorsList.length=s+1 by omega] at h3 h4
  exact .inr ⟨h1,h2,h3,h4⟩


theorem chain_length {k L r A B s : ℕ} {c : ℤ} (ho : Odd L) (h3 : ¬3 ∣ L*2^r)
    (hr : 1 ≤ r) (hB : 0 < B) (hc : |c|=1)
    (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1))
    (hgap : 2*(2^r*(3^(k+1)*B^s))+2 ≤ A^(s+1))
    (hh : ∀ f g : ℕ, Odd f → Odd g → A^(s+1) ≤ f → f ≤ B^(s+1) →
      A^(s+1) ≤ g → g ≤ B^(s+1) →
      tailMass (f*(3^(k+1)*g)*2^r) (2^r*(3^(k+1)*B^s)) < c*chain r f (3^(k+1)*g)) :
    a (3^k*(L*2^r)) ≠ 1 := by
  let t := 3^(k+1)
  let b := 2^r*(t*B^s)
  change 2*b+2 ≤ A^(s+1) at hgap
  have ht : 3 ≤ t := by unfold t;rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht0 : 0 < t := by omega
  obtain ⟨f,g,hfg,hf,hg⟩ := half_split ho.pos h hn
  have hbe (x y : ℕ) (hx : A^(s+1) ≤ x) (hy : A^(s+1) ≤ y) : b < min (t*y) x := by
    have := Nat.le_mul_of_pos_left y ht0
    omega
  have hb : 9*b^2 ≤ t*(L*2^r) := by
    have hr' : 2 ≤ 2^r := show 2^1 ≤ 2^r from Nat.pow_le_pow_right (by decide) hr
    have hq := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 2*b ≤ f)
      (by omega : 2*b ≤ g)) (Nat.mul_le_mul ht hr')
    rw [hfg] at hq
    nlinarith
  refine chain_exclude ho h3 hb hc ⟨f,g,hfg,hbe _ _ hf hg⟩ ?_
  intro x y hxy
  rcases length_blocks (r:=r) ho.pos ht0 hB h hn hxy with h0|⟨h1,h2,h3,h4⟩
  · exact .inl h0
  have he := Nat.odd_mul.mp (hxy.symm ▸ ho : Odd (x*y))
  right
  refine ⟨hbe _ _ h1 h3,?_⟩
  rw [show 3^(k+1)*(L*2^r) = x*(3^(k+1)*y)*2^r by rw [← hxy];ring]
  exact hh x y he.1 he.2 h1 h2 h3 h4


theorem chain_length_neg {k L r A B s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2^(r+1))
    (hB : 0 < B) (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1))
    (hgap : 2*(2^(r+1)*(3^(k+1)*B^s))+2 ≤ A^(s+1))
    (hl : 5*B^(s+1) ≤ 3^(k+1)*A^(s+1)*2^r)
    (hu : B^(s+1)*2^(r+1) < 4*(3^(k+1)*A^(s+1))) :
    a (3^k*(L*2^(r+1))) ≠ 1 := by
  apply chain_length (c:=-1) ho h3 (by omega) hB (by decide) h hn hgap
  intro f g hf hg h1 h2 h3 h4
  have ht : 3 ≤ 3^(k+1) := by rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hh := Nat.mul_le_mul_left (3^(k+1)) h3
  apply chain_mass_neg (by omega) (((by decide : Odd 3).pow).mul hg)
    (ht.trans (Nat.le_mul_of_pos_right _ hg.pos))
  · exact (Nat.mul_le_mul_left _ h2).trans (hl.trans (Nat.mul_le_mul_right _ hh))
  exact (Nat.mul_le_mul_right _ h2).trans_lt (hu.trans_le (Nat.mul_le_mul_left _ hh))

theorem chain_length_pos {L A B s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2)
    (hB : 0 < B) (h : ∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B)
    (hn : L.primeFactorsList.length=2*(s+1))
    (hgap : 12*B^s+2 ≤ A^(s+1)) (ha : 15 ≤ A^(s+1))
    (hl : 3*B^(s+1) ≤ 4*A^(s+1)) : a (L*2) ≠ 1 := by
  rw [← one_mul (L*2)]
  apply chain_length (k:=0) (r:=1) (c:=1) ho h3 (by decide) hB (by decide) h hn (by norm_num;omega)
  intro f g hf hg h1 h2 h3 h4
  norm_num only [Nat.reduceAdd,pow_one]
  exact chain_mass_pos (by omega) (by omega) hf (by omega) (by omega)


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


lemma exp_quad {a b c k n : ℕ} (hb : 0 < b) (hn : 150 ≤ n)
    (h0 : c*(k+1)*150^2*a^150 < b^150) (hs : 151^2*a ≤ 150^2*b) :
    c*n*(k*n+1)*a^n < b^n := by
  have h : c*(k+1)*n^2*a^n < b^n := by
    induction n,hn using Nat.le_induction with
    | base => exact h0
    | succ n hn ih =>
      have hh : (n+1)^2*a ≤ n^2*b := by
        have h1 := Nat.mul_le_mul_right a
          (Nat.pow_le_pow_left (by omega : 150*(n+1) ≤ 151*n) 2)
        have h2 := Nat.mul_le_mul_left (n^2) hs
        nlinarith only [h1,h2]
      rw [pow_succ a,pow_succ b]
      calc
        _ = c*(k+1)*a^n*((n+1)^2*a) := by ring
        _ ≤ c*(k+1)*a^n*(n^2*b) := Nat.mul_le_mul_left _ hh
        _ = c*(k+1)*n^2*a^n*b := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_right ih hb
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_right
  calc
    _ ≤ c*n*(k*n+n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

lemma slope_quad {u l z : ℕ} (hz : 150 ≤ z) (hs : 151^2*u ≤ 150^2*l) :
    (z+1)*u ≤ z*l := by
  have h := Nat.mul_le_mul_right u (by omega : 150*(z+1) ≤ 151*z)
  nlinarith [Nat.mul_le_mul_left z hs]

lemma quad_weight {N M z l u : ℕ} (hz : 150 ≤ z)
    (hn : 8 < N) (hm : 2*6 ≤ M) (hl : 0 < l)
    (h1 : M^M ≤ u*(6^6*(M-6)^(M-6))) (h2 : l*(8^8*(N-8)^(N-8)) ≤ N^N)
    (h3 : (800*N*(N-8))*(N+1)*150^2*u^150 < l^150) (h4 : 151^2*u ≤ 150^2*l) :
    800*z*(M*z).choose (6*z-1) < (N*z).choose (8*z-1) := by
  apply weighted_pair (l:=l) (u:=u) le_rfl (by omega) (by decide) hn (by decide) hm
    hl h1 h2 _ (slope_quad hz h4)
  rw [show 800*z*N*(N-8) = 800*N*(N-8)*z by ring]
  exact exp_quad hl hz h3 h4

lemma quad_bins {z : ℕ} (hz : 150 ≤ z) :
    800*z*(46*z).choose (6*z-1) < (32*z).choose (8*z-1) ∧
    800*z*(48*z).choose (6*z-1) < (33*z).choose (8*z-1) := by
  constructor
  · exact quad_weight (l:=65314500) (u:=54394264) hz (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  exact quad_weight (l:=86644281) (u:=71482823) hz (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

lemma quad_mags {P z c : ℕ} (hz : 150 ≤ z) (hc : c ≤ 6*z) (hl : 4*(8*z)^2 < P)
    (hu : P < 8*c^2) (hd : 8*z ∣ P) (he : c ∣ P) :
    800*z*mag P c < mag P (8*z) := by
  obtain ⟨l,el⟩ := hd
  obtain ⟨m,em⟩ := he
  have hc0 : 0 < c := by nlinarith
  have h1 : 32*z ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 8*z)).mp
    rw [← el]
    nlinarith
  have h2 : m < 8*c := by
    apply (Nat.mul_lt_mul_left hc0).mp
    rw [← em]
    nlinarith
  rw [mag_prod hc0 em,mag_prod (by omega : 0 < 8*z) el]
  have hm (N : ℕ) (h : m ≤ N) (h' : 12*z ≤ N) : m.choose (c-1) ≤ N.choose (6*z-1) :=
    (Nat.choose_le_choose _ h).trans (bin_monotone_half (by omega) (by omega))
  obtain ⟨ha,hb⟩ := quad_bins hz
  by_cases h : m ≤ 46*z
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hm _ h (by omega)))
      (ha.trans_le (Nat.choose_le_choose _ h1))
  have hl' : 33*z ≤ l := by
    apply (Nat.mul_le_mul_left_iff (by omega : 0 < 8*z)).mp
    rw [← el]
    nlinarith [Nat.mul_le_mul (by omega : 46*z ≤ 8*c) (by omega : 46*z ≤ m)]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hm (48*z) (by omega) (by omega)))
    (hb.trans_le (Nat.choose_le_choose _ hl'))


lemma Leader.eight {P w a : ℕ} {n : ℤ} (h : Leader P 3 w a n) : 8 ∣ a := by
  obtain ⟨i,hi,he⟩ := h.index
  rw [he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hi) _

lemma Leader.near {P w v a c L : ℕ} {n m : ℤ} (h : Leader P 3 w a n)
    (g : Leader P 3 v c m) (hs : 11520000 ≤ P) (hl : 512*L^2 ≤ P)
    (hn : n ≤ L*m) : 3*a < 4*c := by
  obtain ⟨z,rfl⟩ := h.eight
  have hz := h.size (b:=1200) (by omega)
  have hL : L ≤ z := by
    by_contra! hh
    nlinarith [h.hi]
  by_contra! hh
  have h1 := quad_mags (by omega : 150 ≤ z) (by omega : c ≤ 6*z)
    h.lo g.hi h.factor g.factor
  have h2 : 800*z*(mag P c : ℤ) < mag P (8*z) := by exact_mod_cast h1
  have h3 : n ≤ z*m := hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) g.pos.le)
  have h4 := mul_le_mul_of_nonneg_left g.upper (by positivity : (0:ℤ) ≤ z)
  linarith [h.lower]


lemma extreme_cost {α : Type*} (S : Finset α) (w : α → ℤ) (he : ∑ i ∈ S,w i = 0)
    {j : α} (hj : j ∈ S) {c : ℤ} (hc : ∀ i ∈ S, w i ≤ c) :
    -w j ≤ (S.card:ℤ)*c := by
  classical
  have hh := sum_le_sum (s:=S) hc
  rw [he,sum_const,nsmul_eq_mul] at hh
  have hs : (0:ℤ) < S.card := by exact_mod_cast card_pos.mpr ⟨j,hj⟩
  have hpos : 0 ≤ c := by nlinarith
  have hh' := sum_le_sum (s:=S.erase j) (f:=w) (g:=fun _ => c)
    (fun i hi => hc i (mem_of_mem_erase hi))
  rw [sum_const,nsmul_eq_mul,sum_erase_eq_sub hj,he,zero_sub] at hh'
  exact hh'.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast card_le_card (erase_subset j S)) hpos)

lemma balanced_extremes {α : Type*} (S : Finset α) (w : α → ℤ)
    (he : ∑ i ∈ S,w i = 0) (hne : S.Nonempty) (hn : ∀ i ∈ S, w i ≠ 0) :
    ∃ i ∈ S, ∃ j ∈ S, w i < 0 ∧ 0 < w j ∧
      -w i ≤ S.card*w j ∧ w j ≤ S.card*(-w i) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image S w hne
  obtain ⟨j,hj,hmax⟩ := exists_max_image S w hne
  have h1 := extreme_cost S w he hi hmax
  have h2 := extreme_cost S (fun x => -w x) (by rw [sum_neg_distrib,he,neg_zero]) hj
    (c:=-w i) (fun x hx => neg_le_neg (hmin x hx))
  rw [neg_neg] at h2
  have h3 : 0 < w j := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℤ) S.card) h
    have := hmin j hj
    have := hn j hj
    omega
  have h4 : w i < 0 := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℤ) S.card)
      (neg_nonpos.mpr h)
    omega
  exact ⟨i,hi,j,hj,h4,h3,h1,h2⟩

lemma card_anti_le (L : ℕ) : L.divisorsAntidiagonal.card ≤ L := by
  have h : L.divisorsAntidiagonal.card = L.divisors.card := by
    simpa using (Nat.sum_divisorsAntidiagonal (n:=L) (fun _ _ => (1:ℕ)))
  rw [h]
  have hs : L.divisors ⊆ Icc 1 L := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2) (Nat.mem_divisors.mp hi).1⟩
  simpa using card_le_card hs


def nearDyad (t L : ℕ) : Prop :=
  ∃ f g i j : ℕ, f ∣ L ∧ g ∣ L ∧ f*g ≠ L ∧
    3*(f*2^i) < 4*(t*g*2^j) ∧ 3*(t*g*2^j) < 4*(f*2^i)

lemma make_near {L t r P x y u v a c : ℕ} (hL : 0 < L) (he : x*y=L) (hf : u*v=L)
    (hl : 512*L^2 ≤ P) (hs : 11520000 ≤ P)
    (ha : Leader P 3 x a (-chain r x (t*y))) (hc : Leader P 3 (t*v) c (chain r u (t*v)))
    (h1 : -chain r x (t*y) ≤ L.divisorsAntidiagonal.card*chain r u (t*v))
    (h2 : chain r u (t*v) ≤ L.divisorsAntidiagonal.card*(-chain r x (t*y))) : nearDyad t L := by
  have h0 := ha.pos
  have h0' := hc.pos
  have hne : x*v ≠ L := by
    intro h
    have hx : 0 < x := Nat.pos_of_dvd_of_pos (show x ∣ L from ⟨y,he.symm⟩) hL
    have hv : 0 < v := Nat.pos_of_dvd_of_pos (show v ∣ L from ⟨u,by rw [mul_comm,hf]⟩) hL
    have hy := Nat.eq_of_mul_eq_mul_left hx (he.trans h.symm)
    have hu := Nat.eq_of_mul_eq_mul_right hv (hf.trans h.symm)
    rw [hy] at h0
    rw [hu] at h0'
    omega
  have hcard : (L.divisorsAntidiagonal.card:ℤ) ≤ L := by exact_mod_cast card_anti_le L
  have h3 := ha.near hc hs hl (h1.trans (mul_le_mul_of_nonneg_right hcard h0'.le))
  have h4 := hc.near ha hs hl (h2.trans (mul_le_mul_of_nonneg_right hcard h0.le))
  obtain ⟨i,_,rfl⟩ := ha.index
  obtain ⟨j,_,rfl⟩ := hc.index
  exact ⟨x,v,i,j,⟨y,he.symm⟩,⟨u,by rw [mul_comm,hf]⟩,hne,h3,h4⟩

lemma sum_near {L t r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (ht : Odd t)
    (ht3 : 3 ∣ t) (hb : 128*(t*L) ≤ 2^r) (hs : 11520000 ≤ t*(L*2^r))
    (he : ∑ z ∈ L.divisorsAntidiagonal, chain r z.1 (t*z.2) = 0) : nearDyad t L := by
  have ht' : 3 ≤ t := Nat.le_of_dvd ht.pos ht3
  have hl : 512*L^2 ≤ t*(L*2^r) := by
    have hh := Nat.mul_le_mul_left (t*L) hb
    have hm := Nat.pow_le_pow_left (Nat.mul_le_mul_right L ht') 2
    nlinarith only [hh,hm,Nat.zero_le (L^2)]
  have h := ho.pos
  have hne : L.divisorsAntidiagonal.Nonempty :=
    ⟨(L,1),Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,h.ne'⟩⟩
  have aux {f g : ℕ} := large_chain (f:=f) (g:=g) ho h3 ht ht3
    (by decide : 1 ≤ 3) hb rfl (by omega : 524288 ≤ t*(L*2^r))
  have hn (z : ℕ × ℕ) (hz : z ∈ L.divisorsAntidiagonal) : chain r z.1 (t*z.2) ≠ 0 := by
    rcases aux (Nat.mem_divisorsAntidiagonal.mp hz).1 with ⟨a,ha⟩|⟨a,ha⟩ <;>
      have := ha.pos <;> omega
  obtain ⟨x,hx,y,hy,hx',hy',h1,h2⟩ := balanced_extremes _ _ he hne hn
  have ex := (Nat.mem_divisorsAntidiagonal.mp hx).1
  have ey := (Nat.mem_divisorsAntidiagonal.mp hy).1
  rcases aux ex with ⟨a,ha⟩|⟨a,ha⟩
  · rcases aux ey with ⟨c,hc⟩|⟨c,hc⟩
    · have := hc.pos;omega
    exact make_near h ex ey hl hs ha hc h1 h2
  have := ha.pos
  omega

theorem chain_near {L k r : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L) (hb : 128*(3^(k+1)*L) ≤ 2^r)
    (hs : 11520000 ≤ 3^(k+1)*(L*2^r)) (he : a (3^k*(L*2^r))=1) :
    nearDyad (3^(k+1)) L := by
  apply sum_near ho h3 ((by decide : Odd 3).pow) (dvd_pow_self _ (by omega : k+1 ≠ 0)) hb hs
  rw [← chain_residual ho h3,he,sub_self]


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


def quotientGeom (x n : ℕ) := ((x+243)^n-1)/(x+242)

def shortGeom (x n : ℕ) := quotientGeom (x%243) (n%486) % 243

set_option maxHeartbeats 2000000 in
lemma geom_unit_test : ∀ x : Fin 243, x.val%3 ≠ 0 →
    quotientGeom x.val 486 % 243 = 0 := by decide +kernel

def geoTable (p W r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => geoTable p W r i + p^(r-(i+1))*shortGeom (p^(i+1)) (W/(i+1))

def geoValue (p W r : ℕ) : ℕ :=
  (p^r+1) * geoTable p W r (r-1) + (p-1)*shortGeom p W

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_23 : ∀ x : Fin 243, x.val%3=1 →
    geoValue (x.val+243) 232792560 23 % 243 ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_46 : ∀ x : Fin 243, x.val%3=2 →
    geoValue (x.val+243) 9419588158802421600 46 % 243 ≠ 0 := by decide +kernel


def geom243 (x n : ℕ) := ∑ i ∈ range n, x^i

lemma quotient_geom_eq (x n : ℕ) : quotientGeom x n = geom243 (x+243) n := by
  have h := geom_sum_mul_add (x+242) n
  apply Nat.div_eq_of_eq_mul_left (by omega)
  unfold geom243
  rw [show x+243=x+242+1 by omega,← h,Nat.add_sub_cancel]

lemma quotient_geom_mod {x y : ℕ} (h : x ≡ y [MOD 243]) (n : ℕ) :
    quotientGeom (x%243) n ≡ geom243 y n [MOD 243] := by
  rw [quotient_geom_eq,geom243,geom243]
  have hh : x%243+243 ≡ y [MOD 243] := by unfold Nat.ModEq at *;omega
  exact Nat.ModEq.sum (fun i _ => hh.pow i)

lemma geom243_period {x : ℕ} (h : ¬3 ∣ x) (n k : ℕ) :
    geom243 x (n+486*k) ≡ geom243 x n [MOD 243] := by
  have h1 : geom243 x 486 ≡ 0 [MOD 243] := by
    apply (quotient_geom_mod (Nat.ModEq.refl x) 486).symm.trans
    exact geom_unit_test ⟨x%243,by omega⟩ (by dsimp;omega)
  induction k with
  | zero => simp;exact Nat.ModEq.refl _
  | succ k ih =>
    rw [Nat.mul_succ,← add_assoc]
    have he (m : ℕ) : geom243 x (m+486) = geom243 x m + x^m * geom243 x 486 := by
      unfold geom243
      rw [sum_range_add,mul_sum]
      simp only [pow_add]
    rw [he]
    simpa only [mul_zero,add_zero] using ih.add (h1.mul_left (x^(n+486*k)))

lemma short_geom {x y : ℕ} (h : ¬3 ∣ y) (hx : x ≡ y [MOD 243]) (n : ℕ) :
    shortGeom x n ≡ geom243 y n [MOD 243] := by
  have hh := geom243_period h (n%486) (n/486)
  rw [Nat.mod_add_div] at hh
  apply Nat.ModEq.trans _ hh.symm
  unfold shortGeom Nat.ModEq
  rw [Nat.mod_mod]
  exact quotient_geom_mod hx _

def geoWeight (p W i : ℕ) : ℤ := ∑ j ∈ range (W/i), ((p:ℤ)^i)^j

lemma geoWeight_eq {W i : ℕ} (hi : i ∣ W) (p : ℕ) :
    geoWeight p W i * ((p:ℤ)^i-1) = (p:ℤ)^W-1 := by
  rw [geoWeight,geom_sum_mul,← pow_mul,Nat.mul_div_cancel' hi]

lemma geoWeight_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (W i : ℕ) :
    (↑(shortGeom (x^i) (W/i)):ℤ) ≡ geoWeight p W i [ZMOD 243] := by
  have hh := short_geom (fun h' => h (Nat.prime_three.dvd_of_dvd_pow h')) (hx.pow i) (W/i)
  unfold geom243 at hh
  unfold geoWeight
  exact_mod_cast hh

lemma geoTable_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (W r n : ℕ) :
    (↑(geoTable x W r n):ℤ) ≡
    ∑ j ∈ range n, (p:ℤ)^(r-(j+1))*geoWeight p W (j+1) [ZMOD 243] := by
  induction n with
  | zero => rw [geoTable,sum_range_zero,Nat.cast_zero]
  | succ n ih =>
    rw [geoTable,sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have he : (x:ℤ) ≡ p [ZMOD 243] := by exact_mod_cast hx
    exact ih.add ((he.pow _).mul (geoWeight_mod h hx _ _))

def geoExact (p W r : ℕ) : ℤ :=
  ((p:ℤ)^r+1)*(∑ j ∈ range (r-1), (p:ℤ)^(r-(j+1))*geoWeight p W (j+1)) + ((p:ℤ)^W-1)

lemma geoValue_mod {x p : ℕ} (h : ¬3 ∣ p) (hx : x ≡ p [MOD 243]) (hx' : 0 < x)
    (W r : ℕ) : (↑(geoValue x W r):ℤ) ≡ geoExact p W r [ZMOD 243] := by
  have he : (x:ℤ) ≡ p [ZMOD 243] := by exact_mod_cast hx
  have h1 := geoWeight_mod h hx W 1
  have h2 := geoWeight_eq (one_dvd W) p
  rw [pow_one,Nat.div_one] at h1
  rw [pow_one] at h2
  rw [geoValue,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_one,Nat.cast_sub hx',Nat.cast_one,geoExact,← h2,mul_comm (geoWeight _ _ _)]
  exact (((he.pow _).add_right 1).mul (geoTable_mod h hx _ _ _)).add ((he.sub_right 1).mul h1)

lemma geo_nonzero {p W r c : ℕ} (h : ¬3 ∣ p) (hc : p%3=c)
    (ht : ∀ x : Fin 243, x.val%3=c → geoValue (x.val+243) W r % 243 ≠ 0) :
    ¬geoExact p W r ≡ 0 [ZMOD 243] := by
  intro he
  have hh := (geoValue_mod (x:=p%243+243) h (by unfold Nat.ModEq;omega) (by omega) W r).trans he
  have hz : geoValue (p%243+243) W r ≡ 0 [MOD 243] := by exact_mod_cast hh
  exact ht ⟨p%243,by omega⟩ (by dsimp;omega) hz


lemma geo_end {M t b : ℕ} (ht : t=3^(b+2)) (hm : t ≤ M+1) (hh : 9*(M+1-t) ≤ t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*9] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e ≤ 3^b := by
    rw [ht,pow_add] at hh
    unfold e;rw [ht,pow_add];omega
  have h1 := choose_shift_pow (x:=t) (n:=e) (a:=2) Nat.prime_three
    (by rw [ht,add_comm 2]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma geo_end_mod {M t b p W : ℕ} (ht : t=3^(b+2)) (hm : t ≤ M+1) (hh : 9*(M+1-t) ≤ t)
    (hp : ¬3 ∣ p) (hw : 18 ∣ W) :
    F M t * ((M:ℤ)+1) * ((p:ℤ)^W-1) ≡ (t:ℤ)*((p:ℤ)^W-1) [ZMOD (t:ℤ)*243] := by
  have htest : ∀ i : Fin 27, i.val%3 ≠ 0 → i.val^18 ≡ 1 [MOD 27] := by decide +kernel
  have h1 : p^18 ≡ 1 [MOD 27] :=
    ((show p ≡ p%27 [MOD 27] by unfold Nat.ModEq;omega).pow 18).trans
      (htest ⟨p%27,by omega⟩ (by dsimp;omega))
  have h2 : (p:ℤ)^W ≡ 1 [ZMOD 27] := by
    obtain ⟨v,rfl⟩ := hw
    rw [pow_mul]
    have h' : (p:ℤ)^18 ≡ 1 [ZMOD 27] := by exact_mod_cast h1
    simpa using h'.pow v
  obtain ⟨w,hw'⟩ := (Int.modEq_iff_dvd.mp h2.symm)
  have he := geo_end ht hm hh
  obtain ⟨v,hv⟩ := he.dvd
  rw [Int.modEq_iff_dvd,hw']
  exact ⟨v*w,by linear_combination 27*w*hv⟩


lemma geo_term {p b W t i m : ℕ} (hp : 1 < p) (hi : 0 < i) (hw : i ∣ W)
    (ht : t=3^(b+4)) (hl : p^i ≤ 3^b) :
    G (t*p^m) (p^i)*((p:ℤ)^W-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p W i)) [ZMOD (t:ℤ)*243] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp hi.ne'
  have h2 : p^i+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [ht,pow_add];omega
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq hw p,mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^i-2) (b:=b) (m:=4) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  have h := ((hh.mul_left ((p:ℤ)^m*geoWeight p W i)).mul_left' (c:=(t:ℤ))).neg
  convert! h using 1 <;> ring

lemma geo_front {p b W t r : ℕ} (hp : 1 < p) (ht : t=3^(b+4))
    (hl : p^(r+1) ≤ 3^b) (hw : ∀ i, 0 < i → i ≤ r+1 → i ∣ W) :
    inner p r t 1 * ((p:ℤ)^W-1) ≡
      -((t:ℤ)*(∑ j ∈ range (r+1),(p:ℤ)^(r+2-(j+1))*geoWeight p W (j+1)))
        [ZMOD (t:ℤ)*243] := by
  rw [inner,sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro j hj
  have h := mem_range.mp hj
  rw [one_mul,show r+2-(j+1)=r-j+1 by omega]
  exact geo_term hp (by omega) (hw _ (by omega) h) ht
    ((Nat.pow_le_pow_right (by omega) h).trans hl)

lemma geo_join {t F' P W S : ℤ} (ht : t ≠ 0)
    (h1 : F'*P*W ≡ t*W [ZMOD t*243])
    (h2 : F'*W ≡ -(t*S) [ZMOD t*243]) : P*S+W ≡ 0 [ZMOD 243] := by
  apply Int.ModEq.mul_left_cancel' ht
  have h3 := (h2.mul_left P).symm
  rw [show P*(F'*W)=F'*P*W by ring] at h3
  have h4 := (h3.trans h1).symm.add_left (t*(P*S))
  convert! h4 using 1 <;> ring

lemma geo_result {p k r W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hl : 2*p^(r+2) < 3*3^(k+1)) (hw : ∀ i, 0 < i → i ≤ r+1 → i ∣ W)
    (hw' : 18 ∣ W) (he : a (3^k*p^(r+2))=1) : geoExact p W (r+2) ≡ 0 [ZMOD 243] := by
  have hp3 : p ≠ 3 := by omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r+2 ≠ 0)
  have hmin : (p^(r+2)).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact ((Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _)))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rwa [hmin]) hl he).2
  rw [hmin,pow_succ p (r+1),Nat.mul_div_cancel _ hp.pos,← pow_succ] at hu
  have h1 := Nat.mul_le_mul_left (p^(r+1)) hp'
  rw [← pow_succ] at h1
  have hp0 := hp.pos
  have hpos := pow_pos hp0 (r+1)
  have ht : 81*p^(r+1) ≤ 3^(k+1) := by omega
  have hk : 4 ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1 ≤ 3)
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 4] at hb
  have h2 := geo_front hp.one_lt (t:=3^(k+1)) (b:=b) (by rw [hb])
    (by rw [hb,pow_add 3 b] at ht;omega) hw
  obtain ⟨ht',hi⟩ := inner_endpoint hp hp3 (by omega) he
  rw [hi] at h2
  change 2*(p^(r+2)+1-3^(k+1))<5*p^(r+1) at hu
  have h3' := geo_end_mod (M:=p^(r+2)) (t:=3^(k+1)) (b:=b+2)
    (by rw [show b+2+2=k+1 by omega]) (by omega) (by omega) h3 hw'
  rw [Nat.cast_pow p] at h3'
  exact geo_join (by positivity) h3' h2


set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma small_23_test : ∀ i : Fin 256, let p := i.val
    5 ≤ p → p%2=1 → p%3=1 → ∀ j : Fin 120, let t := 3^j.val
    2*p^23<3*t → t<p^23 → ¬(p ∣ t+t/p ∨ p^11 ∣ t-1) := by decide +kernel

theorem top_23 {p k : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hc : p ≡ 1 [MOD 3])
    (hl : 2*p^23<3*3^(k+1)) : a (3^k*p^23) ≠ 1 := by
  intro he
  have hp3 : p ≠ 3 := by omega
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  by_cases h : 256 ≤ p
  · have hd : ∀ i : Fin 23, 0 < i.val → i.val ∣ 232792560 := by decide +kernel
    exact geo_nonzero h3 hc geom_test_23
      (geo_result (r:=21) hp h hl (fun i hi hu => hd ⟨i,by omega⟩ hi) (by decide) he)
  have hu : 3^(k+1) < p^23 := (inner_endpoint (r:=21) hp hp3 (by omega) he).1
  have hk : k+1<120 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 23
    omega
  apply small_23_test ⟨p,by omega⟩ hp' (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hc
    ⟨k+1,hk⟩ hl hu
  rcases (pure_odd_obstruction (s:=11) hp hp3 (by omega) (by decide) he).2 with h1|⟨v,hv,_⟩
  · exact Or.inl h1.1
  exact Or.inr ⟨v,hv⟩

theorem top_46 {p k : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^46<3*3^(k+1)) : a (3^k*p^46) ≠ 1 := by
  intro he
  have hh := (even_restriction (s:=23) hp hp3 (by decide) he).2.1
  have h3 : ¬3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hd : ∀ i : Fin 46, 0 < i.val → i.val ∣ 9419588158802421600 := by decide +kernel
  exact geo_nonzero h3 hc geom_test_46
    (geo_result (r:=44) hp (by omega) hl (fun i hi hu => hd ⟨i,by omega⟩ hi) (by decide) he)


def geoOddValue (p W r : ℕ) :=
  geoTable p W r (r-1) + (p^r-1)*shortGeom (p^(2*r)) (W/(2*r))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_17 : ∀ x : Fin 243, x.val%3=2 →
    geoOddValue (x.val+243) 12252240 17 % 243 ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_47 : ∀ x : Fin 243, x.val%3=2 →
    geoOddValue (x.val+243) 442720643463713815200 47 % 243 ≠ 0 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma geom_test_51 : ∀ x : Fin 243, x.val%3=2 →
    geoOddValue (x.val+243) 3099044504245996706400 51 % 81 ≠ 0 := by decide +kernel


def geoLast (p W r : ℕ) : ℤ := ((p:ℤ)^r-1)*geoWeight p W (2*r)

def geoOddExact (p W r : ℕ) : ℤ :=
  (∑ j ∈ range (r-1), (p:ℤ)^(r-(j+1))*geoWeight p W (j+1)) + geoLast p W r

lemma odd_geo_nonzero {p W r m : ℕ} (hc : p ≡ 2 [MOD 3]) (hm : m ∣ 243)
    (ht : ∀ x : Fin 243, x.val%3=2 → geoOddValue (x.val+243) W r % m ≠ 0) :
    ¬geoOddExact p W r ≡ 0 [ZMOD (m:ℤ)] := by
  intro he
  have hh : p%3=2 := hc
  have h : ¬3 ∣ p := by omega
  let x := p%243+243
  have hx : x ≡ p [MOD 243] := by dsimp [x,Nat.ModEq];omega
  have hx' : 0 < x := by dsimp [x];omega
  have hxm : (x:ℤ) ≡ p [ZMOD 243] := by exact_mod_cast hx
  have hv : (↑(geoOddValue x W r):ℤ) ≡ geoOddExact p W r [ZMOD 243] := by
    rw [geoOddValue,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ hx'),
      Nat.cast_pow,Nat.cast_one,geoOddExact,geoLast]
    exact (geoTable_mod h hx W r _).add
      (((hxm.pow r).sub_right 1).mul (geoWeight_mod h hx _ _))
  have hz := (hv.of_dvd (by exact_mod_cast hm : (m:ℤ) ∣ 243)).trans he
  have hz' : geoOddValue x W r ≡ 0 [MOD m] := by exact_mod_cast hz
  exact ht ⟨p%243,by omega⟩ (by dsimp;omega) (by simpa using (show _ % m = _ % m from hz'))

lemma geoLast_eq {p W r : ℕ} (h : 2*r ∣ W) :
    ((p:ℤ)^r+1)*geoLast p W r = (p:ℤ)^W-1 := by
  rw [geoLast,← geoWeight_eq h p,show (p:ℤ)^(2*r)=((p:ℤ)^r)^2 by rw [mul_comm 2,pow_mul]]
  ring

lemma geoLast_nine {p W r : ℕ} (h : ¬3 ∣ p) (hd : 9 ∣ W/(2*r)) : (9:ℤ) ∣ geoLast p W r := by
  have h1 : p^2 ≡ 1 [MOD 3] := by
    rcases (by omega : p%3=1 ∨ p%3=2) with h'|h'
    · exact ((show p ≡ 1 [MOD 3] from h').pow 2).trans (by decide)
    exact ((show p ≡ 2 [MOD 3] from h').pow 2).trans (by decide)
  have hx : (p:ℤ)^(2*r) ≡ 1 [ZMOD 3] := by
    rw [pow_mul]
    have h' : (p:ℤ)^2 ≡ 1 [ZMOD 3] := by exact_mod_cast h1
    simpa using h'.pow r
  have hg := geom_tower (x:=(p:ℤ)^(2*r)) (a:=1) (b:=2)
    (by decide) (by rw [pow_one];exact hx.symm.dvd) hd
  exact dvd_mul_of_dvd_right ((hg.of_dvd (by decide : (9:ℤ) ∣ 3^(1+2))).dvd_iff.mpr
    (by exact_mod_cast hd)) _

lemma geo_end_three {M t b : ℕ} (ht : t=3^(b+3)) (hm : t ≤ M+1) (hh : 27*(M+1-t) ≤ t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*27] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e ≤ 3^b := by
    rw [ht,pow_add] at hh
    unfold e;rw [ht,pow_add];omega
  have h1 := choose_shift_pow (x:=t) (n:=e) (a:=3) Nat.prime_three
    (by rw [ht,add_comm 3]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma geo_odd_end {p W r t b : ℕ} (ht : t=3^(b+3)) (hm : t ≤ p^r+1)
    (hh : 27*(p^r+1-t) ≤ t) (hp : ¬3 ∣ p) (hw : 2*r ∣ W) (hd : 9 ∣ W/(2*r)) :
    F (p^r) t*((p:ℤ)^W-1) ≡ (t:ℤ)*geoLast p W r [ZMOD (t:ℤ)*243] := by
  have he := geo_end_three ht hm hh
  rw [Nat.cast_pow p] at he
  obtain ⟨w,hw'⟩ := geoLast_nine hp hd
  obtain ⟨v,hv⟩ := he.dvd
  rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) hw,hw']
  exact ⟨v*w,by linear_combination 9*w*hv⟩


lemma stride_sum {u r n : ℕ} {f : ℕ → ℤ} {z : ℤ} (hu : 0 < u) (hr : r=u*n)
    (h0 : ∀ i, 0 < i → i < r → ¬u ∣ i → f i ≡ 0 [ZMOD z]) :
    (∑ j ∈ range (r-1), f (j+1)) ≡ ∑ j ∈ range (n-1), f (u*(j+1)) [ZMOD z] := by
  let S := (range (n-1)).image fun j => u*(j+1)-1
  have hs : S ⊆ range (r-1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := mem_range.mp hj
    have := Nat.mul_lt_mul_of_pos_left (by omega : j+1<n) hu
    have huj : 0 < u*(j+1) := by positivity
    exact mem_range.mpr (by omega)
  have h : (∑ j ∈ range (r-1), f (j+1)) ≡ ∑ j ∈ S, f (j+1) [ZMOD z] := by
    apply Int.ModEq.trans (b:= ∑ i ∈ range (r-1), if i ∈ S then f (i+1) else 0)
    · apply Int.ModEq.sum
      intro i hi
      split
      · exact Int.ModEq.refl _
      next hn =>
        have h := mem_range.mp hi
        apply h0 _ (by omega) (by omega)
        rintro ⟨v,hv⟩
        have hv0 : 0 < v := Nat.pos_of_mul_pos_left (by omega : 0 < u*v)
        have hv' : v < n := (Nat.mul_lt_mul_left hu).mp (by omega)
        exact hn (mem_image.mpr ⟨v-1,mem_range.mpr (by omega),
          by rw [Nat.sub_add_cancel hv0,← hv,Nat.add_sub_cancel]⟩)
    rw [← sum_filter,show (range (r-1)).filter (fun i => i ∈ S)=S by
      ext i;rw [mem_filter];exact and_iff_right_of_imp (fun h => hs h)]
  apply h.trans
  unfold S
  rw [sum_image (by
    intro a _ b _ h
    dsimp only at h
    have ha : 0 < u*(a+1) := by positivity
    have hb : 0 < u*(b+1) := by positivity
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hu (by omega : u*(a+1)=u*(b+1))))]
  apply Int.ModEq.sum
  intro j _
  rw [Nat.sub_add_cancel (by positivity : 0 < u*(j+1))]

lemma stride_geo_term {p b t W u n j : ℕ} (hp : 1 < p) (hu : 0 < u)
    (ht : t=3^(b+4)) (hj : j < n-1) (hw : j+1 ∣ W) (hl : p^(u*n-1) ≤ 3^b) :
    G (t*p^(u*n-u*(j+1))) (p^(u*(j+1))) * (((↑(p^u : ℕ) : ℤ))^W-1) ≡
      -((t:ℤ)*((↑(p^u : ℕ) : ℤ)^(n-(j+1))*geoWeight (p^u) W (j+1)))
        [ZMOD (t:ℤ)*243] := by
  have h1 : u*(j+1) ≤ u*n-1 := by
    have := Nat.mul_lt_mul_of_pos_left (by omega : j+1<n) hu
    omega
  have h := geo_term (m:=u*n-u*(j+1)) hp (by positivity : 0 < u*(j+1))
    (mul_dvd_mul_left u hw) ht ((Nat.pow_le_pow_right (by omega) h1).trans hl)
  have he : geoWeight (p^u) W (j+1) = geoWeight p (u*W) (u*(j+1)) := by
    rw [geoWeight,geoWeight,Nat.mul_div_mul_left _ _ hu,Nat.cast_pow,← pow_mul]
  rw [he,Nat.cast_pow,← pow_mul,← pow_mul,Nat.mul_sub]
  exact h

lemma stride_inner {p r t : ℕ} (hr : 2 ≤ r) :
    inner p (r-2) t 1 = ∑ j ∈ range (r-1), G (t*p^(r-(j+1))) (p^(j+1)) := by
  rw [inner,show r-2+1=r-1 by omega]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [one_mul,show r-2-j+1=r-(j+1) by omega]


lemma stride_front {p b W u t n m : ℕ} (hp : 1 < p) (hu : 0 < u) (hn : 2 ≤ u*n)
    (ht : t=3^(b+4)) (hl : p^(u*n-1) ≤ 3^b) (hm : m ∣ 243)
    (hw : ∀ i, 0 < i → i < n → i ∣ W)
    (h0 : ∀ i, 0 < i → i < u*n → ¬u ∣ i →
      G (t*p^(u*n-i)) (p^i)*((↑(p^u : ℕ) : ℤ)^W-1) ≡ 0 [ZMOD (t:ℤ)*m]) :
    inner p (u*n-2) t 1 * ((↑(p^u : ℕ) : ℤ)^W-1) ≡
      -((t:ℤ)*(∑ j ∈ range (n-1),(↑(p^u : ℕ) : ℤ)^(n-(j+1))*geoWeight (p^u) W (j+1)))
        [ZMOD (t:ℤ)*m] := by
  rw [stride_inner hn,sum_mul,mul_sum,← sum_neg_distrib]
  apply (stride_sum (f:=fun i => G (t*p^(u*n-i)) (p^i)*((↑(p^u : ℕ) : ℤ)^W-1)) hu rfl h0).trans
  apply Int.ModEq.sum
  intro j hj
  have h := mem_range.mp hj
  exact (stride_geo_term hp hu ht h (hw _ (by omega) (by omega)) hl).of_dvd
    (mul_dvd_mul_left _ (by exact_mod_cast hm : (m:ℤ) ∣ 243))

lemma stride_cancel {t D S V F' z : ℤ} (ht : t ≠ 0)
    (h1 : F'*D ≡ -(t*S) [ZMOD t*z]) (h2 : F'*D ≡ t*V [ZMOD t*z]) :
    S+V ≡ 0 [ZMOD z] := by
  apply Int.ModEq.mul_left_cancel' ht
  have h := (h2.symm.trans h1).add_left (t*S)
  rwa [← mul_add,add_neg_cancel,← mul_zero t] at h

lemma top_fine {p r k : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 2 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    ∃ b : ℕ, 3^(k+1)=3^(b+4) ∧ p^(r-1) ≤ 3^b ∧ 27*(p^r+1-3^(k+1)) ≤ 3^(k+1) := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rwa [hmin]) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [hr'] at h1
  have hpos := pow_pos hp.pos (r-1)
  have ht : 81*p^(r-1) ≤ 3^(k+1) := by omega
  have hk : 4 ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : k+1 ≤ 3)
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 4] at hb
  exact ⟨b,by rw [hb],by rw [hb,pow_add 3 b] at ht;omega,by omega⟩

lemma stride_result {p k n u W m : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hu : 0 < u) (hn : 2 ≤ u*n) (hl : 2*p^(u*n)<3*3^(k+1))
    (hw : ∀ i, 0 < i → i < n → i ∣ W) (hwn : 2*n ∣ W) (hd : 9 ∣ W/(2*n))
    (hm : m ∣ 243)
    (h0 : ∀ i, 0 < i → i < u*n → ¬u ∣ i →
      G (3^(k+1)*p^(u*n-i)) (p^i)*((↑(p^u : ℕ) : ℤ)^W-1) ≡ 0 [ZMOD (↑(3^(k+1):ℕ):ℤ)*m])
    (he : a (3^k*p^(u*n))=1) : geoOddExact (p^u) W n ≡ 0 [ZMOD (m:ℤ)] := by
  obtain ⟨b,hb,hs,he'⟩ := top_fine hp hp' hn hl he
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hf := stride_front hp.one_lt hu hn hb hs hm hw h0
  have hi := inner_endpoint (r:=u*n-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hn])
  rw [Nat.sub_add_cancel hn] at hi
  rw [hi.2,pow_mul p u] at hf
  rw [pow_mul p u] at hi he'
  have hh := geo_odd_end (p:=p^u) (b:=b+1) (t:=3^(k+1))
    hb (by omega : 3^(k+1) ≤ (p^u)^n+1) he'
    (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hwn hd
  exact stride_cancel (by positivity) hf (hh.of_dvd
    (mul_dvd_mul_left _ (by exact_mod_cast hm : (m:ℤ) ∣ 243)))


lemma geo_off {p k w n W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hw : 0 < W) (hW : 54 ∣ W) (hl : 2*p^(3^w*n)<3*3^(k+1))
    (i : ℕ) (hi : 0 < i) (hi' : i < 3^w*n) (hn : ¬3^w ∣ i) :
    G (3^(k+1)*p^(3^w*n-i)) (p^i)*((↑(p^(3^w) : ℕ) : ℤ)^W-1) ≡ 0
      [ZMOD (↑(3^(k+1):ℕ):ℤ)*↑(81:ℕ)] := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  let B := padicValNat 3 (p^2-1)+w
  have hd : (3:ℤ)^(B+3) ∣ (p:ℤ)^(3^w*W)-1 := by
    have h3 : 2*3^(w+3) ∣ 3^w*W := by
      rw [pow_add,show 2*(3^w*3^3)=3^w*54 by ring]
      exact mul_dvd_mul_left _ hW
    have hv := (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2
      (by positivity : 0 < 3^w*W)).mpr h3
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
      show B+3=padicValNat 3 (p^2-1)+(w+3) by unfold B;omega]
    exact_mod_cast hv
  rw [Nat.cast_pow p,← pow_mul,mul_comm (G _ _),Nat.cast_ofNat,mul_comm _ (81:ℤ)]
  apply harmonic_other (one_lt_pow₀ hp.one_lt hi.ne') (by positivity) hd
  · right
    intro h
    exact hn (dvd_trans (dvd_mul_left _ 2) ((three_period hp.one_lt hp3
      (by decide : 0 < 2) h1 h2 hi).mp h))
  left
  have hu := Nat.pow_le_pow_right hp.pos hi'
  rw [pow_succ] at hu
  have hpos := pow_pos hp.pos i
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith

theorem top_51 {p k w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*51)<3*3^(k+1)) : a (3^k*p^(3^w*51)) ≠ 1 := by
  intro he
  have hd : ∀ i : Fin 51, 0 < i.val → i.val ∣ 3099044504245996706400 := by decide +kernel
  have hh : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,hi⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [hi,pow_succ,pow_mul]
    have h : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h.pow i).mul_right 2
  have hw := pow_pos (by decide : 0 < 3) w
  exact odd_geo_nonzero hh (by decide : 81 ∣ 243) geom_test_51
    (stride_result hp hp' hw (by omega) hl (fun i hi hu => hd ⟨i,hu⟩ hi)
      (by decide) (by decide) (by decide)
      (geo_off hp hp' hc (by decide) (by decide) hl) he)


set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
lemma small_17_test : ∀ i : Fin 256, let p := i.val
    5 ≤ p → p%2=1 → p%3=2 → ∀ j : Fin 90, let t := 3^j.val
    2*p^17<3*t → t<p^17 → ¬(p ∣ t+t/p ∨ p^8 ∣ t-1) := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 9000000 in
lemma small_47_test : ∀ i : Fin 256, let p := i.val
    5 ≤ p → p%2=1 → p%3=2 → ∀ j : Fin 240, let t := 3^j.val
    2*p^47<3*t → t<p^47 → ¬(p ∣ t+t/p ∨ p^23 ∣ t-1) := by decide +kernel


theorem top_17 {p k : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^17<3*3^(k+1)) : a (3^k*p^17) ≠ 1 := by
  intro he
  have hp3 : p ≠ 3 := by omega
  by_cases h : 256 ≤ p
  · have hd : ∀ i : Fin 17, 0 < i.val → i.val ∣ 12252240 := by decide +kernel
    have hh := stride_result (u:=1) (n:=17) (W:=12252240) (m:=243)
      hp h (by decide) (by decide) (by simpa using hl)
      (fun i hi hu => hd ⟨i,hu⟩ hi) (by decide) (by decide) (by decide)
      (fun i _ _ hn => (hn (one_dvd i)).elim) (by simpa using he)
    rw [pow_one] at hh
    exact odd_geo_nonzero hc (by decide) geom_test_17 hh
  have hu : 3^(k+1) < p^17 := (inner_endpoint (r:=15) hp hp3 (by omega) he).1
  have hk : k+1<90 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 17
    omega
  apply small_17_test ⟨p,by omega⟩ hp' (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hc
    ⟨k+1,hk⟩ hl hu
  rcases (pure_odd_obstruction (s:=8) hp hp3 (by omega) (by decide) he).2 with h1|⟨v,hv,_⟩
  · exact Or.inl h1.1
  exact Or.inr ⟨v,hv⟩

theorem top_47 {p k : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^47<3*3^(k+1)) : a (3^k*p^47) ≠ 1 := by
  intro he
  have hp3 : p ≠ 3 := by omega
  by_cases h : 256 ≤ p
  · have hd : ∀ i : Fin 47, 0 < i.val → i.val ∣ 442720643463713815200 := by decide +kernel
    have hh := stride_result (u:=1) (n:=47) (W:=442720643463713815200) (m:=243)
      hp h (by decide) (by decide) (by simpa using hl)
      (fun i hi hu => hd ⟨i,hu⟩ hi) (by decide) (by decide) (by decide)
      (fun i _ _ hn => (hn (one_dvd i)).elim) (by simpa using he)
    rw [pow_one] at hh
    exact odd_geo_nonzero hc (by decide) geom_test_47 hh
  have hu : 3^(k+1) < p^47 := (inner_endpoint (r:=45) hp hp3 (by omega) he).1
  have hk : k+1<240 := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have := Nat.pow_le_pow_left (by omega : p ≤ 255) 47
    omega
  apply small_47_test ⟨p,by omega⟩ hp' (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))) hc
    ⟨k+1,hk⟩ hl hu
  rcases (pure_odd_obstruction (s:=23) hp hp3 (by omega) (by decide) he).2 with h1|⟨v,hv,_⟩
  · exact Or.inl h1.1
  exact Or.inr ⟨v,hv⟩



def sumWeights (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumWeights W i + W/(i+1)

lemma sumWeights_eq (W L : ℕ) :
    sumWeights W L = ∑ i ∈ range L, W/(i+1) := by
  induction L with
  | zero => simp [sumWeights]
  | succ i ih => rw [sumWeights,ih,sum_range_succ]

def tallW1269 : ℕ := 229731161216890347880946873829648207797167360633731124334799294326244958098867517334706380745988724398711669391676090753617724786542891981693542825174627892497413419144963660403818198359669560034654865833040301189533363471370554309681375343100224809253772239688463971270080000

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma tall_factor_1269 : ∀ l : Fin 635, 0 < l.val → l.val ∣ tallW1269 := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma tall_test_1269 :
    ¬3^(5+1) ∣ sumWeights tallW1269 634 + 2*(tallW1269/1269) := by
  decide +kernel


def tallW10773 : ℕ := 7243628638506995055893263880598902057131709983027061689172198732761176430612698462909237192986097015170742300204670297115613706089773695049793595215474720350919077723753010522239197251687465824924710019796075952429731922591180874447374516708985397783270361487081610817185396743181687992001009080286168190466083250223269694686007843141111324815815930780796809212011638700307152638256848864881097161298325656288246318208453118251566941766768416345716563704412035095952946107210972484074312317960616698694483219948366966072390837465420100468082801814779671131829416344662546858678395163246955125916328573267258944808343915732213203733123733921142036319340244370357426143116768670348890453001569456745989728461480561169253174782655979473235363661873483205882422799436180822831809301710071893945919796311336886016915797324759088894892612793718889127131819134771652545609185119841472646163364371033775625827169362278716125886213377502972367565106896742847633544657033640834145182771725513771932418314665219519558994940823050044421007938834911078127180616805114915094958586040380593713198087667982930388097436656184892903142842424404163671388601424494581333100277862911072658601218610298356665389373298725160395182537544039594196834699622334180585340443691981322970531151456320105390584178282845594325853495553509570241810220213380746998878651974233249932768560286748911771248660735764373588609098700108421819151119148638997129513509215316313262416923996385816711811647351616982274782744535319054750958522229382473399502096600751085932420570213488614123807682976038794877596725270284158779191383062233072245134220678996603286241834427629380435280377267411372375322070845077908829684453209501209467069397050560937598335593524620894039136778915250764286531869259282117382166324131355567250860207271661274481638729259886541086471168057059894064410432139607963133200101258749738423495723386348614688553718412283423290867384026595277787926477978204590350563985314367920010938182566053473277113575973795166668967199998635775726867374078958832539054128304954883097482444851646517440888055383495839532939824453898230122207203824063207902871858175475812532602728703523560951209063653974866678010106588692975109543960580580035037675486851189970798930655729004078449231824565249892261030225939565390039951183636800309386452118307183347200000

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma tall_factor_10773 : ∀ l : Fin 5387, 0 < l.val → l.val ∣ tallW10773 := by
  decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
lemma tall_test_10773 :
    ¬3^(7+1) ∣ sumWeights tallW10773 5386 + 2*(tallW10773/10773) := by
  decide +kernel


lemma geom_tall {x : ℤ} {l n j : ℕ} (hx : (3:ℤ) ∣ x-1)
    (hn : 0 < l*n) (hw : 3^j ∣ l*n) :
    (∑ i ∈ range n, (x^l)^i) ≡ n [ZMOD (3:ℤ)^(j+1)] ∧
    (3:ℤ)^(j+1) ∣ (x^l-1)*n := by
  have h : j ≤ padicValNat 3 l + padicValNat 3 n := by
    rw [← padicValNat.mul (left_ne_zero_of_mul hn.ne') (right_ne_zero_of_mul hn.ne'),
      ← padicValNat_dvd_iff_le hn.ne']
    exact hw
  have h1 := geom_power_dvd hx (show 3^(padicValNat 3 l) ∣ l from pow_padicValNat_dvd)
  have h2 : 3^(padicValNat 3 n) ∣ n := pow_padicValNat_dvd
  have h3 := geom_tower (by omega : 0 < 1+padicValNat 3 l) h1 h2
  have hh : (3:ℤ)^(j+1) ∣ 3^(1+padicValNat 3 l + padicValNat 3 n) :=
    pow_dvd_pow 3 (by omega)
  refine ⟨h3.of_dvd hh,hh.trans ?_⟩
  rw [pow_add]
  exact mul_dvd_mul h1 (by exact_mod_cast h2)

lemma geom_tall_mul {x : ℤ} {l n j : ℕ} (hx : (3:ℤ) ∣ x-1)
    (hn : 0 < l*n) (hw : 3^j ∣ l*n) :
    (∑ i ∈ range n, (x^l)^i) ≡ n*x^l [ZMOD (3:ℤ)^(j+1)] := by
  obtain ⟨he,hd⟩ := geom_tall hx hn hw
  apply he.trans
  rw [Int.modEq_iff_dvd,show (n:ℤ)*x^l-n=(x^l-1)*n by ring]
  exact hd

lemma tall_last {p j W n : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) :
    geoLast p (2*W) n ≡ (p:ℤ)^n*(2*↑(W/n : ℕ)) [ZMOD (3:ℤ)^(j+1)] := by
  have hx : (p:ℤ) ≡ -1 [ZMOD 3] := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hp
    exact h.trans (by decide)
  have hx2 : (3:ℤ) ∣ (p:ℤ)^2-1 := by
    have hh := hx.pow 2
    rw [show (-1:ℤ)^2=1 by decide] at hh
    exact hh.symm.dvd
  have hx' : (3:ℤ) ∣ -(p:ℤ)-1 := by simpa using hx.neg.symm.dvd
  have h0 : 0 < n*(W/n) := by rwa [Nat.mul_div_cancel' hd]
  have h1 : 3^j ∣ n*(W/n) := by rwa [Nat.mul_div_cancel' hd]
  have he := (geom_tall hx2 h0 h1).1
  have hh := (geom_tall hx' h0 h1).2
  rw [hn.neg_pow] at hh
  rw [geoLast,geoWeight,Nat.mul_div_mul_left _ _ (by decide : 0 < 2),pow_mul]
  apply (he.mul_left _).trans
  rw [Int.modEq_iff_dvd]
  convert! dvd_neg.mpr hh using 1
  ring


lemma geo_end_precise {M t b j : ℕ} (hj : 0 < j) (ht : t=3^(b+j)) (hm : t ≤ M+1) (hh : 3^j*(M+1-t) ≤ t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*3^j] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e ≤ 3^b := by
    rw [ht,pow_add,mul_comm (3^b)] at hh
    unfold e;rw [ht,pow_add,mul_comm (3^b)]
    exact (Nat.mul_le_mul_left_iff (by positivity : 0 < 3^j)).mp hh
  have h1 := choose_shift_pow (x:=t) (n:=e) (a:=j) Nat.prime_three
    (by rw [ht,add_comm j]) he' hj
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma tall_rear {p j W n t b : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) (hw' : 3 ∣ W/n) (hj : 0 < j) (ht : t=3^(b+j))
    (hm : t ≤ p^n+1) (hh : 3^j*(p^n+1-t) ≤ t) :
    F (p^n) t*((p:ℤ)^(2*W)-1) ≡
      (t:ℤ)*((p:ℤ)^n*(2*↑(W/n : ℕ))) [ZMOD (t:ℤ)*3^(j+1)] := by
  have h1 := geo_end_precise hj ht hm hh
  rw [Nat.cast_pow p] at h1
  have h2 := tall_last hp hn hW hw hd
  have hv : (3:ℤ) ∣ geoLast p (2*W) n :=
    (h2.of_dvd (dvd_pow_self _ (by omega : j+1 ≠ 0))).dvd_iff.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by exact_mod_cast hw') _) _)
  apply Int.ModEq.trans _ (h2.mul_left' (c:=(t:ℤ)))
  rw [← geoLast_eq (p:=p) (mul_dvd_mul_left 2 hd),Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := h1.dvd
  rw [hv,pow_succ]
  exact ⟨u*v,by linear_combination 3*v*hu⟩


lemma tall_other {k b g y j : ℕ} {D : ℤ} (hy : 1 < y) (hg : 0 < g)
    (hd : (3:ℤ)^(b+j) ∣ D) (h1 : ¬3^b ∣ y-1) (h2 : y+1 < 3^(k+1)*g) :
    G (3^(k+1)*g) y*D ≡ 0 [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  rw [mul_comm (G _ _),Int.modEq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  rcases lt_or_ge (k+1) b with hb|hb
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : k+1+(j+1) ≤ b+j)).trans hd) _
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hb
  have ht : 2 < 3^(k+1) := by rw [pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  rw [hm] at ht h2 ⊢
  have hi := mul_dvd_mul hd (other_three hy hg ht (.inr h1) (.inl h2))
  rw [← pow_add,show b+j+(m+1)=b+m+(j+1) by omega] at hi
  exact hi

lemma tall_off {p k w r W j : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hw : 0 < W) (hW : 3^j ∣ W) (hl : 2*p^r<3*3^(k+1))
    (i : ℕ) (hi : 0 < i) (hi' : i < r) (hn : ¬2*3^w ∣ i) :
    G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1) ≡ 0
      [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  let B := padicValNat 3 (p^2-1)+w
  have hd : (3:ℤ)^(B+j) ∣ (p:ℤ)^(2*3^w*W)-1 := by
    have h3 : 2*3^(w+j) ∣ 2*3^w*W := by
      rw [pow_add,← mul_assoc]
      exact mul_dvd_mul_left _ hW
    have hv := (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2
      (by positivity : 0 < 2*3^w*W)).mpr h3
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
      show B+j=padicValNat 3 (p^2-1)+(w+j) by unfold B;omega]
    exact_mod_cast hv
  apply tall_other (one_lt_pow₀ hp.one_lt hi.ne') (by positivity) hd
    (mt (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2 hi).mp hn)
  have hu := Nat.pow_le_pow_right hp.pos hi'
  rw [pow_succ] at hu
  have hpos := pow_pos hp.pos i
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith


lemma tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u) (hj : 0 < j)
    (ht : t=3^(b+j)) (hl : p^(r-1) ≤ 3^b) (hw : 0 < W) (hw' : 3^j ∣ W)
    (hx : (3:ℤ) ∣ (p:ℤ)^u-1) (h1 : 0 < l) (h2 : u*l<r) (hd : l ∣ W) :
    G (t*p^(r-u*l)) (p^(u*l))*((p:ℤ)^(u*W)-1) ≡
      -((t:ℤ)*(p:ℤ)^r)*↑(W/l:ℕ) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h3 := one_lt_pow₀ hp (by positivity : u*l ≠ 0)
  have h4 := (Nat.pow_le_pow_right hp0 (by omega : u*l ≤ r-1)).trans hl
  have h5 : p^(u*l)+1 < t*p^(r-u*l) := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    rw [ht,pow_add]
    nlinarith
  have h6 := front_shift h3 h5
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h6
  have h7 := alt_many (d:=t*p^(r-u*l)-1) (i:=p^(u*l)-2) (b:=b) (m:=j) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^(r-u*l)),ht];exact dvd_mul_right _ _) (by omega)
  have hh := geom_tall_mul (l:=l) (n:=W/l) (j:=j) hx
    (by rwa [Nat.mul_div_cancel' hd]) (by rwa [Nat.mul_div_cancel' hd])
  rw [← pow_mul] at hh
  have he : (p:ℤ)^(u*W)-1=((p:ℤ)^(u*l)-1)*(∑ i ∈ range (W/l), ((p:ℤ)^(u*l))^i) := by
    rw [mul_comm _ (∑ _ ∈ _,_),geom_sum_mul,← pow_mul,mul_assoc,Nat.mul_div_cancel' hd]
  rw [he,← mul_assoc,h6]
  have h := ((h7.mul hh).mul_left ((p:ℤ)^(r-u*l))).mul_left' (c:=(t:ℤ))
  rw [one_mul, Nat.cast_ofNat,mul_left_comm _ (↑(W/l:ℕ) : ℤ),← pow_add,Nat.sub_add_cancel h2.le] at h
  convert! h.neg using 1 <;> ring

lemma stride_range {u r L : ℕ} {f : ℕ → ℤ} {z : ℤ} (hu : 0 < u) (hr : u*L<r)
    (hr' : r≤u*(L+1)) (h0 : ∀ i, 0 < i → i < r → ¬u ∣ i → f i ≡ 0 [ZMOD z]) :
    (∑ j ∈ range (r-1), f (j+1)) ≡ ∑ i ∈ range L, f (u*(i+1)) [ZMOD z] := by
  let g := fun i => if i<r then f i else 0
  have h := stride_sum (f:=g) (n:=L+1) hu rfl (z:=z) (by
    intro i hi _ hn
    unfold g
    split
    · exact h0 i hi (by assumption) hn
    exact Int.ModEq.refl _)
  have h1 : (∑ j ∈ range (u*(L+1)-1), g (j+1)) = ∑ j ∈ range (r-1), f (j+1) := by
    simp only [g]
    rw [← sum_filter,show (range (u*(L+1)-1)).filter (fun j => j+1<r) = range (r-1) by
      ext i;simp only [mem_filter,mem_range];omega]
  rw [h1,Nat.add_sub_cancel] at h
  apply h.trans
  apply Int.ModEq.sum
  intro j hj
  have h' := Nat.mul_le_mul_left u (show j+1 ≤ L from mem_range.mp hj)
  rw [show g (u*(j+1))=f (u*(j+1)) from if_pos (h'.trans_lt hr)]


lemma tall_front {p k j b w r L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj : 0 < j) (ht : 3^(k+1)=3^(b+j))
    (hl : p^(r-1) ≤ 3^b) (hg : 2*p^r<3*3^(k+1)) (hr : 2 ≤ r)
    (h1 : 2*3^w*L<r) (h2 : r≤2*3^w*(L+1))
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W) :
    inner p (r-2) (3^(k+1)) 1 * ((p:ℤ)^(2*3^w*W)-1) ≡
      -((↑(3^(k+1):ℕ):ℤ)*(p:ℤ)^r)*↑(sumWeights W L)
       [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hx : (3:ℤ) ∣ (p:ℤ)^(2*3^w)-1 := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    have h' := ((h.pow 2).trans (by decide : (2:ℤ)^2 ≡ 1 [ZMOD 3])).pow (3^w)
    rw [one_pow,← pow_mul] at h'
    exact h'.symm.dvd
  rw [stride_inner hr,sum_mul,sumWeights_eq,Nat.cast_sum,mul_sum]
  apply (stride_range (f:=fun i => G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1))
    (by positivity) h1 h2 (tall_off hp hp' hc hw hw' hg)).trans
  apply Int.ModEq.sum
  intro i hi
  have hi' : i+1 ≤ L := mem_range.mp hi
  exact tall_term hp.one_lt (by positivity) hj ht hl hw hw' hx (by omega)
    ((Nat.mul_le_mul_left _ hi').trans_lt h1) (hd _ (by omega) hi')

lemma tall_fine {p r k j : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 2 ≤ r)
    (hj : 5 ≤ 3^j) (hpj : 3^(j+1) ≤ p)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    ∃ b : ℕ, 3^(k+1)=3^(b+j) ∧ p^(r-1) ≤ 3^b ∧ 3^j*(p^r+1-3^(k+1)) ≤ 3^(k+1) := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rwa [hmin]) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  rw [pow_succ'] at hpj
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hpj
  rw [hr'] at h1
  have hpos := pow_pos hp.pos (r-1)
  have ht : 3^j*p^(r-1) ≤ 3^(k+1) := by nlinarith only [h1,hl,Nat.zero_le (3^(k+1))]
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_right _ hpos).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  refine ⟨b,by rw [hb],?_,?_⟩
  · rw [hb,pow_add 3 b,mul_comm (3^b)] at ht
    exact (Nat.mul_le_mul_left_iff (by positivity : 0 < 3^j)).mp ht
  have h2 := Nat.mul_le_mul_left (3^j) hu.le
  have h3' := Nat.mul_le_mul_right (p^(r-1)) hj
  have h4 : p^r+1 ≤ (p^r+1-3^(k+1))+3^(k+1) := by omega
  nlinarith only [h1,h2,h3',h4,hu]


theorem tall_top {p k r n w j L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj : 0 < j) (hj' : 5 ≤ 3^j) (hpj : 3^(j+1) ≤ p)
    (hr : r=3^w*n) (hr' : 2 ≤ r) (hn : n=2*L+1)
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W)
    (hd' : n ∣ W) (h3 : 3 ∣ W/n)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    3^(j+1) ∣ sumWeights W L+2*(W/n) := by
  obtain ⟨b,hb,hs,hu⟩ := tall_fine hp hp' hr' hj' hpj hl he
  have h0 := pow_pos (by decide : 0 < 3) w
  have h1 : r=2*3^w*L+3^w := by rw [hr,hn];ring
  have hf := tall_front hp hp' hc hj hb hs hl hr' (w:=w) (L:=L) (by omega)
    (by rw [mul_add,mul_one];omega) hw hw' hd
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr'])
  rw [Nat.sub_add_cancel hr'] at hi
  rw [hi.2,neg_mul,mul_assoc (↑(3^(k+1):ℕ):ℤ) ((p:ℤ)^r)] at hf
  have hx : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,h⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [h,pow_succ,pow_mul]
    have h' : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h'.pow i).mul_right 2
  have hx' : (p^(3^w))^n=p^r := by rw [← pow_mul,← hr]
  have hg := tall_rear hx (show Odd n from ⟨L,hn⟩) hw hw' hd' h3 hj hb
    (by rw [hx'];exact hi.1.le.trans (by omega)) (by rwa [hx'])
  rw [hx',Nat.cast_pow p,← pow_mul,← pow_mul,← hr,show 3^w*(2*W)=2*3^w*W by ring] at hg
  have h := stride_cancel (by positivity) hf hg
  rw [← mul_add,Int.modEq_zero_iff_dvd] at h
  have h' : 3^(j+1) ∣ p^r*(sumWeights W L+2*(W/n)) := by exact_mod_cast h
  have hp3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  exact (((Nat.prime_three.coprime_iff_not_dvd.mpr hp3).pow_left (j+1)).pow_right r).dvd_of_dvd_mul_left h'

theorem top_1269 {p k w : ℕ} (hp : p.Prime) (hp' : 729 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*1269)<3*3^(k+1)) : a (3^k*p^(3^w*1269)) ≠ 1 := by
  intro he
  have hr : 2 ≤ 3^w*1269 := by have := pow_pos (by decide : 0 < 3) w;omega
  exact tall_test_1269 (tall_top (j:=5) (w:=w) (n:=1269) (L:=634) hp (by omega) hc (by decide) (by decide)
    (by omega)  rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_1269 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he)

theorem top_10773 {p k w : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*10773)<3*3^(k+1)) : a (3^k*p^(3^w*10773)) ≠ 1 := by
  intro he
  have hr : 2 ≤ 3^w*10773 := by have := pow_pos (by decide : 0 < 3) w;omega
  exact tall_test_10773 (tall_top (j:=7) (w:=w) (n:=10773) (L:=5386) hp (by omega) hc (by decide) (by decide)
    (by omega)  rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_10773 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he)


theorem top_progressions {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ (∃ w, r=3^(w+1)*47 ∧ (729 ≤ p → w<2)) ∨
      (p<256 ∧ ∃ w, r=3^w*51) ∨ ∃ w, r=3^w*133 ∧ (6561 ≤ p → w<4)) := by
  rcases top_pattern hp hp' hr hl he with ⟨hc,rfl⟩|⟨hc,h⟩
  · exact (top_23 hp (by omega) hc hl he).elim
  refine ⟨hc,?_⟩
  rcases h with rfl|rfl|rfl|⟨w,h|h|h⟩
  · exact .inl rfl
  · exact (top_46 hp (by omega) hc hl he).elim
  · exact (top_17 hp (by omega) hc hl he).elim
  · subst r
    cases w with
    | zero => exact (top_47 hp (by omega) hc (by simpa using hl) (by simpa using he)).elim
    | succ w =>
      refine .inr (.inl ⟨w,rfl,?_⟩)
      intro hp''
      by_contra! hw
      have heq : 3^(w+1)*47=3^(w-2)*1269 := by
        rw [show w+1=w-2+3 by omega,pow_add];ring
      rw [heq] at he hl
      exact top_1269 hp hp'' hc hl he
  · subst r
    exact .inr (.inr (.inl ⟨lt_of_not_ge fun h => top_51 hp h hc hl he,w,rfl⟩))
  subst r
  refine .inr (.inr (.inr ⟨w,rfl,?_⟩))
  intro hp''
  by_contra! hw
  have heq : 3^w*133=3^(w-4)*10773 := by
    rw [show (10773:ℕ)=3^4*133 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel hw]
  rw [heq] at he hl
  exact top_10773 hp hp'' hc hl he

theorem top_seven {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=133 ∨ r=141 ∨ r=399 ∨ r=423 ∨ r=1197 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_progressions hp (by omega) hr hl he
  refine ⟨hc,?_⟩
  rcases h with h|⟨w,rfl,hw⟩|⟨h,_⟩|⟨w,rfl,hw⟩
  · exact .inl h
  · have := hw (by omega);interval_cases w <;> decide
  · omega
  have := hw hp'
  interval_cases w <;> decide



def testGeom (m x n : ℕ) :=
  let z := x%m+m
  (z^(n%(2*m))-1)/(z-1)%m

def longTable (m p W r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => longTable m p W r i + p^(r-(i+1))*testGeom m (p^(i+1)) (W/(i+1))

def longValue (m p W r : ℕ) :=
  longTable m p W r (r-1) + (p^r-1)*testGeom m (p^(2*r)) (W/(2*r))

def longW133 : ℕ := 1749342047920660916901891145781670987072592322134428432000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_133 : ∀ l : Fin 133, 0 < l.val → l.val ∣ longW133 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_133 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(4+2)) x.val longW133 133 % 3^(4+2) ≠ 0 := by
  decide +kernel


def longW141 : ℕ := 33312720618553145840562713089120360606823375590405920630576000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_141 : ∀ l : Fin 141, 0 < l.val → l.val ∣ longW141 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_141 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(4+2)) x.val longW141 141 % 3^(4+2) ≠ 0 := by
  decide +kernel


def longW399 : ℕ := 59667938474323557926610970384107539796305717355014061670120366929881205532187367293878763402540062687069192396177530529433679744512785143511161505144900493481243179036448000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_399 : ∀ l : Fin 399, 0 < l.val → l.val ∣ longW399 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_399 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(5+2)) x.val longW399 399 % 3^(5+2) ≠ 0 := by
  decide +kernel


def longW1197 : ℕ := 166045590840579933429780486873780167933956690261850540744350828500818145297408390691479485037543595544948614930790818727730202133201615408655184427288856770150742275250313290203519915039094525800505597778939000155688956613845347991119158905511993312086276025083051320655381117069829733861016744061354666779126361215610120549935793855065796226695600373857524464125132002303813817717210365084292558837391571714531566242685654809425924202401879573703291656851224824420004279129679463741763175612079679638193311117137280000

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma long_factor_1197 : ∀ l : Fin 1197, 0 < l.val → l.val ∣ longW1197 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma long_test_1197 : ∀ x : Fin 9, x.val%3=2 →
    longValue (3^(6+2)) x.val longW1197 1197 % 3^(6+2) ≠ 0 := by
  decide +kernel


lemma three_lift_diff {x y : ℤ} {d : ℕ} (hd : 0 < d)
    (h : x ≡ y [ZMOD (3:ℤ)^d]) : x^3 ≡ y^3 [ZMOD (3:ℤ)^(d+1)] := by
  have h1 : (3:ℤ) ∣ y-x := (h.of_dvd (dvd_pow_self _ hd.ne')).dvd
  have h2 : (3:ℤ) ∣ y^2+y*x+x^2 := by
    obtain ⟨v,hv⟩ := h1
    rw [show y=3*v+x by omega]
    exact ⟨3*v^2+3*v*x+x^2,by ring⟩
  rw [Int.modEq_iff_dvd,pow_succ,show y^3-x^3=(y-x)*(y^2+y*x+x^2) by ring]
  exact mul_dvd_mul h.dvd h2

lemma three_power_diff {x y : ℤ} {d i a : ℕ} (hd : 0 < d)
    (h : x ≡ y [ZMOD (3:ℤ)^d]) (hi : 3^a ∣ i) :
    x^i ≡ y^i [ZMOD (3:ℤ)^(d+a)] := by
  induction a generalizing i with
  | zero => exact h.pow i
  | succ a ih =>
    rw [pow_succ'] at hi
    obtain ⟨v,rfl⟩ := hi
    rw [mul_assoc 3, mul_comm 3, pow_mul x _ 3,pow_mul y _ 3]
    exact three_lift_diff (d:=d+a) (by omega) (ih (i:=3^a*v) (dvd_mul_right _ _))

lemma geom_triple_diff {x y : ℤ} {d : ℕ}
    (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3])
    (h : x ≡ y [ZMOD (3:ℤ)^d]) :
    (3:ℤ) ∣ 1+x+x^2 ∧ 1+x+x^2 ≡ 1+y+y^2 [ZMOD (3:ℤ)^(d+1)] := by
  constructor
  · exact ((hx.add_left 1).add (hx.pow 2)).dvd_iff.mpr (by decide)
  have hh : (3:ℤ) ∣ 1+x+y := ((hx.add_left 1).add hy).dvd_iff.mpr (by decide)
  rw [Int.modEq_iff_dvd,pow_succ 3,show 1+y+y^2-(1+x+x^2)=(y-x)*(1+x+y) by ring]
  exact mul_dvd_mul h.dvd hh

lemma geom_lift {x y : ℤ} {m b d : ℕ} (hx : x ≡ 1 [ZMOD 3]) (hy : y ≡ 1 [ZMOD 3])
    (h : x ≡ y [ZMOD (3:ℤ)^d]) (hm : 3^b ∣ m) :
    (3:ℤ)^b ∣ (∑ i ∈ range m, x^i) ∧
    (∑ i ∈ range m, x^i) ≡ ∑ i ∈ range m, y^i [ZMOD (3:ℤ)^(d+b)] := by
  induction b generalizing m with
  | zero =>
    exact ⟨by simp,Int.ModEq.sum fun i _ => h.pow i⟩
  | succ b ih =>
    rw [pow_succ'] at hm
    obtain ⟨v,rfl⟩ := hm
    let n := 3^b*v
    obtain ⟨hd,he⟩ := ih (m:=n) (dvd_mul_right _ _)
    have hx' : x^n ≡ 1 [ZMOD 3] := by simpa using hx.pow n
    have hy' : y^n ≡ 1 [ZMOD 3] := by simpa using hy.pow n
    obtain ⟨h1,h2⟩ := geom_triple_diff hx' hy' (h.pow n)
    have h3 := (geom_triple_diff hy' hx' (h.symm.pow n)).1
    rw [mul_assoc 3,geom_three,geom_three, mul_comm 2 n, pow_mul x n 2,pow_mul y n 2]
    constructor
    · rw [pow_succ 3]
      exact mul_dvd_mul hd h1
    apply Int.ModEq.trans (b:=(∑ i ∈ range n, x^i)*(1+y^n+(y^n)^2))
    · rw [Int.modEq_iff_dvd,← mul_sub,show d+b.succ=b+(d+1) by omega,pow_add 3 b]
      exact mul_dvd_mul hd h2.dvd
    rw [Int.modEq_iff_dvd,← sub_mul,show d+b.succ=d+b+1 by omega,pow_succ 3]
    exact mul_dvd_mul he.dvd h3


lemma geom_two_expand (x : ℤ) (n : ℕ) :
    (∑ i ∈ range (2*n), x^i) = (1+x)*(∑ i ∈ range n, (x^2)^i) := by
  by_cases h : x=1
  · subst x;simp
  apply mul_right_cancel₀ (sub_ne_zero.mpr h)
  rw [geom_sum_mul,mul_comm (1+x),mul_assoc,show (1+x)*(x-1)=x^2-1 by ring,
    geom_sum_mul,pow_mul]

lemma geo_product_lift {x y X Y : ℤ} {d b : ℕ}
    (h : x ≡ y [ZMOD (3:ℤ)^d]) (hd : (3:ℤ)^b ∣ X)
    (h' : X ≡ Y [ZMOD (3:ℤ)^(d+b)]) :
    x*X ≡ y*Y [ZMOD (3:ℤ)^(d+b)] := by
  apply Int.ModEq.trans _ (h'.mul_left y)
  rw [Int.modEq_iff_dvd,← sub_mul,pow_add]
  exact mul_dvd_mul h.dvd hd

lemma geom_lift_even {x y : ℤ} {m b d : ℕ} (hx : x^2 ≡ 1 [ZMOD 3])
    (hy : y^2 ≡ 1 [ZMOD 3]) (h : x ≡ y [ZMOD (3:ℤ)^d]) (hm : 3^b ∣ m)
    (he : Even m) :
    (3:ℤ)^b ∣ (∑ i ∈ range m, x^i) ∧
    (∑ i ∈ range m, x^i) ≡ ∑ i ∈ range m, y^i [ZMOD (3:ℤ)^(d+b)] := by
  obtain ⟨n,rfl⟩ := he
  rw [← two_mul] at hm ⊢
  have hn := ((show Nat.Coprime 3 2 by decide).pow_left b).dvd_of_dvd_mul_left hm
  obtain ⟨h1,h2⟩ := geom_lift hx hy (h.pow 2) hn
  rw [geom_two_expand,geom_two_expand]
  exact ⟨dvd_mul_of_dvd_right h1 _,geo_product_lift (h.add_left 1) h1 h2⟩

lemma geo_weight_lift {p q W i j d : ℕ} (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3])
    (hq : (q:ℤ)^2 ≡ 1 [ZMOD 3]) (h : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d])
    (hd : 0 < d) (hw : 0 < W) (hW : 3^j ∣ W) (he : Even W) (hi : i ∣ W)
    {X Y : ℤ} (hxy : X ≡ Y [ZMOD (3:ℤ)^(d+padicValNat 3 i)]) :
    X*geoWeight p W i ≡ Y*geoWeight q W i [ZMOD (3:ℤ)^(j+d)] := by
  let a := padicValNat 3 i
  let b := padicValNat 3 (W/i)
  have hi' := Nat.mul_div_cancel' hi
  have hpos : i*(W/i) ≠ 0 := by rw [hi'];omega
  have hle : j ≤ a+b := by
    dsimp [a,b]
    rw [← padicValNat.mul (left_ne_zero_of_mul hpos) (right_ne_zero_of_mul hpos),
      hi',← padicValNat_dvd_iff_le hw.ne']
    exact hW
  have h1 := three_power_diff hd h (show 3^a ∣ i from pow_padicValNat_dvd)
  have h2 : 3^b ∣ W/i := pow_padicValNat_dvd
  have h3 : (3:ℤ)^b ∣ geoWeight p W i ∧
      geoWeight p W i ≡ geoWeight q W i [ZMOD (3:ℤ)^(d+a+b)] := by
    by_cases hm : Even i
    · obtain ⟨s,hs⟩ := hm
      rw [← two_mul] at hs
      have hp' : (p:ℤ)^i ≡ 1 [ZMOD 3] := by rw [hs,pow_mul];simpa using hp.pow s
      have hq' : (q:ℤ)^i ≡ 1 [ZMOD 3] := by rw [hs,pow_mul];simpa using hq.pow s
      exact geom_lift hp' hq' h1 h2
    have hm' : Even (W/i) := by
      have hh : Even (i*(W/i)) := by rwa [hi']
      exact (Nat.even_mul.mp hh).resolve_left hm
    have hp' : ((p:ℤ)^i)^2 ≡ 1 [ZMOD 3] := by
      rw [← pow_mul,mul_comm i,pow_mul];simpa using hp.pow i
    have hq' : ((q:ℤ)^i)^2 ≡ 1 [ZMOD 3] := by
      rw [← pow_mul,mul_comm i,pow_mul];simpa using hq.pow i
    exact geom_lift_even hp' hq' h1 h2 hm'
  exact (geo_product_lift hxy h3.1 h3.2).of_dvd
    (pow_dvd_pow _ (by omega : j+d ≤ d+a+b))


lemma geo_transfer {p q W j d r : ℕ} (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3])
    (hq : (q:ℤ)^2 ≡ 1 [ZMOD 3]) (h : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d])
    (hd : 0 < d) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W) :
    (q:ℤ)^r*geoOddExact p W r ≡ (p:ℤ)^r*geoOddExact q W r [ZMOD (3:ℤ)^(j+d)] := by
  have he : Even W := even_iff_two_dvd.mpr (dvd_trans (dvd_mul_right _ _) hr)
  unfold geoOddExact
  rw [mul_add,mul_add,mul_sum,mul_sum]
  apply Int.ModEq.add
  · apply Int.ModEq.sum
    intro a ha
    have h1 := mem_range.mp ha
    let i := a+1
    have h2 : i < r := by unfold i;omega
    rw [← mul_assoc,← mul_assoc]
    apply geo_weight_lift hp hq h hd hw hW he (hi i (by unfold i;omega) h2)
    have h3 := (three_power_diff hd h.symm
      (show 3^(padicValNat 3 i) ∣ i from pow_padicValNat_dvd)).mul_left
        ((p:ℤ)^(r-i)*(q:ℤ)^(r-i))
    convert! h3 using 1
    · change (q:ℤ)^r*p^(r-i) = _
      rw [mul_assoc,← pow_add,Nat.sub_add_cancel h2.le,mul_comm]
    · change (p:ℤ)^r*q^(r-i) = _
      rw [mul_right_comm,← pow_add,Nat.sub_add_cancel h2.le]
  rw [geoLast,geoLast,← mul_assoc,← mul_assoc]
  apply geo_weight_lift hp hq h hd hw hW he hr
  have h3 : 3^(padicValNat 3 (2*r)) ∣ r :=
    ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left pow_padicValNat_dvd
  have h4 := three_power_diff hd h h3
  rw [Int.modEq_iff_dvd]
  convert! h4.dvd using 1
  ring


lemma geom_cycle {x B : ℕ} (hx : (x:ℤ)^2 ≡ 1 [ZMOD 3]) (n : ℕ) :
    geom243 x n ≡ geom243 x (n%(2*3^B)) [MOD 3^B] := by
  have h1 : (3:ℤ)^B ∣ ∑ i ∈ range (2*3^B), (x:ℤ)^i :=
    (geom_lift_even (d:=1) hx hx (Int.ModEq.refl _) (dvd_mul_left _ 2)
      (even_two.mul_right _)).1
  have h2 : geom243 x (2*3^B) ≡ 0 [MOD 3^B] := by
    rw [Nat.modEq_zero_iff_dvd,geom243]
    exact_mod_cast h1
  have h3 (j k : ℕ) : geom243 x (j+2*3^B*k) ≡ geom243 x j [MOD 3^B] := by
    induction k with
    | zero => rw [mul_zero,add_zero]
    | succ k ih =>
      rw [Nat.mul_succ,← add_assoc]
      have he (m : ℕ) : geom243 x (m+2*3^B) = geom243 x m + x^m * geom243 x (2*3^B) := by
        unfold geom243
        rw [sum_range_add,mul_sum]
        simp only [pow_add]
      rw [he]
      simpa only [mul_zero,add_zero] using ih.add (h2.mul_left (x^(j+2*3^B*k)))
  simpa only [Nat.mod_add_div] using h3 (n%(2*3^B)) (n/(2*3^B))

lemma test_geom_eq {x B : ℕ} (hb : 0 < B) (hx : (x:ℤ)^2 ≡ 1 [ZMOD 3]) (n : ℕ) :
    (↑(testGeom (3^B) x n):ℤ) ≡ ∑ i ∈ range n,(x:ℤ)^i [ZMOD (3:ℤ)^B] := by
  let m := 3^B
  let z := x%m+m
  have hm : 1 < m := one_lt_pow₀ (by decide) hb.ne'
  have hz : 1 < z := by unfold z;omega
  have he : z ≡ x [MOD m] := by
    unfold z Nat.ModEq
    rw [Nat.add_mod_right,Nat.mod_mod]
  have hh : testGeom m x n ≡ geom243 x n [MOD m] := by
    apply Nat.ModEq.trans _ (geom_cycle hx n (B:=B)).symm
    change (z^(n%(2*m))-1)/(z-1)%m ≡ geom243 x (n%(2*m)) [MOD m]
    rw [← geom_sum_mul_of_one_le hz.le,Nat.mul_div_cancel _ (by omega : 0 < z-1)]
    apply Nat.ModEq.trans (Nat.mod_modEq _ _)
    exact Nat.ModEq.sum fun i _ => he.pow i
  unfold geom243 m at hh
  exact_mod_cast hh

lemma long_geom_weight {p B : ℕ} (hb : 0 < B) (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3]) (W i : ℕ) :
    (↑(testGeom (3^B) (p^i) (W/i)):ℤ) ≡ geoWeight p W i [ZMOD (3:ℤ)^B] := by
  have hx : (↑(p^i:ℕ):ℤ)^2 ≡ 1 [ZMOD 3] := by
    rw [Nat.cast_pow,← pow_mul,mul_comm i,pow_mul];simpa using hp.pow i
  simpa only [Nat.cast_pow,geoWeight] using test_geom_eq hb hx (W/i)

lemma long_table_mod {p B : ℕ} (hb : 0 < B) (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3]) (W r n : ℕ) :
    (↑(longTable (3^B) p W r n):ℤ) ≡ ∑ j ∈ range n, (p:ℤ)^(r-(j+1))*geoWeight p W (j+1)
      [ZMOD (3:ℤ)^B] := by
  induction n with
  | zero => rw [longTable,sum_range_zero,Nat.cast_zero]
  | succ n ih =>
    rw [longTable,sum_range_succ,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    exact ih.add ((long_geom_weight hb hp W _).mul_left _)

lemma long_value_mod {p B : ℕ} (hb : 0 < B) (hp : (p:ℤ)^2 ≡ 1 [ZMOD 3])
    (hp' : 0 < p) (W r : ℕ) :
    (↑(longValue (3^B) p W r):ℤ) ≡ geoOddExact p W r [ZMOD (3:ℤ)^B] := by
  rw [longValue,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_pow _ _ hp'),
    Nat.cast_pow,Nat.cast_one,geoOddExact,geoLast]
  exact (long_table_mod hb hp _ _ _).add ((long_geom_weight hb hp _ _).mul_left _)


lemma long_nonzero {p W j r : ℕ} (hp : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W)
    (ht : ∀ x : Fin 9, x.val%3=2 → longValue (3^(j+2)) x.val W r % 3^(j+2) ≠ 0) :
    ¬geoOddExact p W r ≡ 0 [ZMOD (3:ℤ)^(j+2)] := by
  intro h
  let q := p%9
  have hp3 : p%3=2 := hp
  have hq3 : q%3=2 := by dsimp [q];omega
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hp).pow 2).trans (by decide)
  have h2 : (q:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (q:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast (show q ≡ 2 [MOD 3] from hq3)).pow 2).trans
      (by decide)
  have he : (p:ℤ) ≡ q [ZMOD (3:ℤ)^2] := by
    have h' : p ≡ q [MOD 3^2] := (Nat.mod_modEq p 9).symm
    exact_mod_cast h'
  have hg := geo_transfer h1 h2 he (by decide) hw hW hi hr
  have hv := (long_value_mod (by omega : 0 < j+2) h2 (by omega) W r).mul_left ((p:ℤ)^r)
  have h3 := (hv.trans hg.symm).trans (h.mul_left ((q:ℤ)^r))
  rw [mul_zero,Int.modEq_zero_iff_dvd] at h3
  have h4 : 3^(j+2) ∣ p^r*longValue (3^(j+2)) q W r := by exact_mod_cast h3
  have h5 := (((Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ p)).pow_left (j+2)).pow_right r).dvd_of_dvd_mul_left h4
  exact ht ⟨q,by unfold q;omega⟩ hq3 (Nat.dvd_iff_mod_eq_zero.mp h5)


lemma long_geo_term {p b W t i m j : ℕ} (hj : 0 < j) (hp : 1 < p) (hi : 0 < i) (hw : i ∣ W)
    (ht : t=3^(b+j)) (hl : p^i ≤ 3^b) :
    G (t*p^m) (p^i)*((p:ℤ)^W-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p W i)) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp hi.ne'
  have h2 : p^i+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hj
    rw [ht,pow_add];nlinarith
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq hw p,mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^i-2) (b:=b) (m:=j) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  have h := ((hh.mul_left ((p:ℤ)^m*geoWeight p W i)).mul_left' (c:=(t:ℤ))).neg
  rw [Nat.cast_ofNat] at h
  convert! h using 1 <;> ring


lemma long_front {p b W t r j : ℕ} (hp : 1 < p) (hj : 0 < j) (ht : t=3^(b+j))
    (hr : 2 ≤ r) (hl : p^(r-1) ≤ 3^b) (hw : ∀ i, 0 < i → i < r → i ∣ W) :
    inner p (r-2) t 1 * ((p:ℤ)^W-1) ≡
      -((t:ℤ)*(∑ i ∈ range (r-1),(p:ℤ)^(r-(i+1))*geoWeight p W (i+1)))
        [ZMOD (t:ℤ)*3^(j+1)] := by
  rw [stride_inner hr,sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro i hi
  have h := mem_range.mp hi
  exact long_geo_term hj hp (by omega) (hw _ (by omega) (by omega)) ht
    ((Nat.pow_le_pow_right (by omega) h).trans hl)


theorem long_top {p k W j r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hpj : 3^(j+2) ≤ p) (hj : 5 ≤ 3^(j+1)) (hr' : 2 ≤ r)
    (hc : p ≡ 2 [MOD 3]) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W) (hd : 9 ∣ W/(2*r))
    (ht : ∀ x : Fin 9, x.val%3=2 → longValue (3^(j+2)) x.val W r % 3^(j+2) ≠ 0)
    (hl : 2*p^r<3*3^(k+1)) : a (3^k*p^r) ≠ 1 := by
  intro he
  have h3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  obtain ⟨b,hb,hs,hu⟩ := tall_fine hp hp' hr' hj hpj hl he
  have hf := long_front hp.one_lt (by omega) hb hr' hs hi
  have hi' := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr'])
  rw [Nat.sub_add_cancel hr'] at hi'
  rw [hi'.2] at hf
  have hm := geo_end_precise (by omega) hb (by omega : 3^(k+1) ≤ p^r+1) hu
  rw [Nat.cast_pow p] at hm
  have hv := dvd_trans (by decide : (3:ℤ) ∣ 9) (geoLast_nine h3 hd)
  have he' : F (p^r) (3^(k+1))*((p:ℤ)^W-1) ≡
      (↑(3^(k+1):ℕ):ℤ)*geoLast p W r [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+2)] := by
    rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) hr]
    obtain ⟨v,hv⟩ := hv
    obtain ⟨u,hu⟩ := hm.dvd
    rw [hv,pow_succ (3:ℤ) (j+1)]
    exact ⟨u*v,by linear_combination 3*v*hu⟩
  exact long_nonzero hc hw hW hi hr ht (stride_cancel (by positivity) hf he')

theorem top_three_left {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=423 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_seven hp hp' hr hl he
  refine ⟨hc,?_⟩
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · exact (long_top (j:=4) (W:=longW133) (r:=133) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_133 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_133 hl he).elim
  · exact (long_top (j:=4) (W:=longW141) (r:=141) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_141 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_141 hl he).elim
  · exact (long_top (j:=5) (W:=longW399) (r:=399) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_399 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_399 hl he).elim
  · omega
  · exact (long_top (j:=6) (W:=longW1197) (r:=1197) hp (by omega) (by omega)
      (by decide) (by decide) hc (by decide) (by decide)
      (fun i hi hu => long_factor_1197 ⟨i,hu⟩ hi)
      (by decide) (by decide) long_test_1197 hl he).elim
  · omega


def hugeW : ℕ := 149902718611021940101712145751441034744376980264877489822330514848016970825879187560622329127891575809286062793165084374518371472865021444386604301163277733264328879830869088237779466433296347407675454135263907012761077003733380986913657665445487351333097461043992187682306835148892997347243226907089615350912183474633506373328889439522768660683322476764287646821535671168023233715824376784503795298434413277590671938366586333178676069171709476641860553783705348806278635983935806194355773833358597483857989687268801416482490271739688206692749863362718688303728815110818858296662211858179416379393800514632454279564028729077206346318440962519692247570567021870619970422500969914073147358801170959498296547716994237990732852869667665706901832362879254546127374458494003823647762541611425353374060048668984681117896760625239239609919146503189542618341795069384229576120737050596902180772007493131202485971114024621099549653617398965540580142816152560052400835482490619457339966692510336353141999856754834549107489217930372834141929222764926691494222239670413405436894380674984174542032730777359070907616198019902623880838113739862544123101404894162648663281500981092520263180132185494248974498200368433878738791367502445392064454519467526808889417790146552435086113575172693746326905087912604569465176549816710484937216823833948965121758803501785743014421297552606341440900061915562657542998712043070166672475882018737863032900666494679400583818300086575805793804170982419895891385775679757599415567505499178979688960150847963815221485099227046883851229369600000

def blockRem (m x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | b+1, n => (blockRem m x b (n/64))^64 * x^(n%64) % m

def binaryGeom (m x n : ℕ) :=
  let z := x%m+m
  (blockRem (m*(z-1)) z 4 (n%(2*m))-1)/(z-1)

def bigTable (m p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bigTable m p i + p^(3591-(i+1))*binaryGeom m (p^(i+1)) (hugeW/(i+1))

def bigValue (m p : ℕ) :=
  bigTable m p 3590 + (p^3591-1)*binaryGeom m (p^7182) (hugeW/7182)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
lemma big_test_start : bigValue (3^9) 2 % 3^9 ≠ 0 ∧ bigValue (3^9) 8 % 3^9 ≠ 0 := by
  decide +kernel


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 18000 in
lemma big_factor : ∀ i : Fin 3591, 0 < i.val → i.val ∣ hugeW := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma big_test_mid : ∀ i : Fin 81, i.val%9=5 → i.val%27 ≠ 14 →
    bigValue (3^11) i.val % 3^11 ≠ 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
lemma big_test_last : ∀ i : Fin 243, i.val%27=14 →
    bigValue (3^12) i.val % 3^12 ≠ 0 := by decide +kernel


lemma block_rem_eq {m x b n : ℕ} (hm : 1 < m) (hn : n < 64^b) :
    blockRem m x b n = x^n%m := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero] at hn
    rw [blockRem,show n=0 by omega,pow_zero,Nat.mod_eq_of_lt hm]
  | succ b ih =>
    rw [pow_succ] at hn
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mpr hn
    rw [blockRem,ih h]
    have hh := ((Nat.mod_modEq (x^(n/64)) m).pow 64).mul_right (x^(n%64))
    rw [← pow_mul,← pow_add,mul_comm _ 64,Nat.div_add_mod] at hh
    exact hh

lemma geom_division {m z : ℕ} (hm : 1 < m) (hz : 2 < z) (n : ℕ) :
    (z^n%(m*(z-1))-1)/(z-1) = (z^n-1)/(z-1)%m := by
  let a := (z^n-1)/(z-1)
  have he : z^n = a*(z-1)+1 := by
    have hh : z-1 ∣ z^n-1 := by
      rw [← geom_sum_mul_of_one_le (by omega : 1 ≤ z)]
      exact dvd_mul_left _ _
    dsimp [a]
    rw [Nat.div_mul_cancel hh,Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))]
  have h0 : a%m*(z-1)+1 < m*(z-1) := by
    have hh := Nat.mul_le_mul_right (z-1) (show (a%m).succ ≤ m from Nat.mod_lt a (by omega))
    rw [Nat.succ_mul] at hh
    omega
  have h1 : z^n = a%m*(z-1)+1+m*(z-1)*(a/m) := by
    rw [he]
    have hh := congrArg (fun k => k*(z-1)) (Nat.mod_add_div a m)
    rw [← hh];ring
  conv_lhs => rw [h1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0,Nat.add_sub_cancel,
    Nat.mul_div_cancel _ (by omega : 0 < z-1)]

lemma binary_geom_eq {m : ℕ} (hm : 2 < m) (hm' : 2*m ≤ 64^4) (x n : ℕ) :
    binaryGeom m x n = testGeom m x n := by
  let z := x%m+m
  have hz : 2 < z := by unfold z;omega
  have hl : 1 < m*(z-1) := lt_of_lt_of_le (by omega : 1 < m) (Nat.le_mul_of_pos_right _ (by omega))
  dsimp only [binaryGeom,testGeom]
  rw [block_rem_eq hl ((Nat.mod_lt n (by omega : 0 < 2*m)).trans_le hm')]
  exact geom_division (by omega) hz _

lemma big_value_eq {m : ℕ} (hm : 2 < m) (hm' : 2*m ≤ 64^4) (p : ℕ) :
    bigValue m p = longValue m p hugeW 3591 := by
  have h (i : ℕ) : bigTable m p i = longTable m p hugeW 3591 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [bigTable,longTable,ih,binary_geom_eq hm hm']
  rw [bigValue,longValue,h,binary_geom_eq hm hm']


set_option exponentiation.threshold 4000 in
lemma exact_test_3591 {p d : ℕ} (hp : p ≡ 2 [MOD 3]) (hd : 0 < d) (hd' : d ≤ 5)
    (h : geoOddExact p hugeW 3591 ≡ 0 [ZMOD (3:ℤ)^12]) :
    bigValue (3^(7+d)) (p%3^d) % 3^(7+d) = 0 := by
  let q := p%3^d
  have hp3 : p%3=2 := hp
  have hq3 : q%3=2 := by
    unfold q
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hd.ne'),hp3]
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hp).pow 2).trans (by decide)
  have h2 : (q:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (q:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast (show q ≡ 2 [MOD 3] from hq3)).pow 2).trans
      (by decide)
  have he : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d] := by
    exact_mod_cast (Nat.mod_modEq p (3^d)).symm
  have hg := geo_transfer (W:=hugeW) (j:=7) (r:=3591) h1 h2 he hd (by decide) (by decide)
    (fun i hi hu => big_factor ⟨i,hu⟩ hi) (by decide)
  have hv := (long_value_mod (by omega : 0 < 7+d) h2 (by omega) hugeW 3591).mul_left ((p:ℤ)^3591)
  have h3 := (hv.trans hg.symm).trans
    ((h.of_dvd (pow_dvd_pow 3 (by omega : 7+d ≤ 12))).mul_left ((q:ℤ)^3591))
  rw [mul_zero,Int.modEq_zero_iff_dvd] at h3
  have h4 : 3^(7+d) ∣ p^3591*longValue (3^(7+d)) q hugeW 3591 := by exact_mod_cast h3
  have h5 := (((Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ p)).pow_left (7+d)).pow_right 3591).dvd_of_dvd_mul_left h4
  have hm := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 7+d ≤ 12)
  have hm' := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ 7+d)
  rw [big_value_eq (by omega) (by omega)]
  exact Nat.dvd_iff_mod_eq_zero.mp h5

lemma big_nonzero {p : ℕ} (hp : p ≡ 2 [MOD 3]) :
    ¬geoOddExact p hugeW 3591 ≡ 0 [ZMOD (3:ℤ)^12] := by
  intro h
  have hp3 : p%3=2 := hp
  have h1 : p%9=5 := by
    have h2 : bigValue (3^9) (p%9) % 3^9=0 := exact_test_3591 (d:=2) hp (by decide) (by decide) h
    rcases (by omega : p%9=2 ∨ p%9=5 ∨ p%9=8) with hh|hh|hh
    · rw [hh] at h2
      exact (big_test_start.1 h2).elim
    · exact hh
    rw [hh] at h2
    exact (big_test_start.2 h2).elim
  have h2 : p%27=14 := by
    by_contra hh
    exact big_test_mid ⟨p%81,by omega⟩ (by dsimp;omega) (by dsimp;omega)
      (exact_test_3591 (d:=4) hp (by decide) (by decide) h)
  exact big_test_last ⟨p%243,by omega⟩ (by dsimp;omega)
    (exact_test_3591 (d:=5) hp (by decide) (by decide) h)


lemma choose_shift_lt {p a b x n k : ℕ} (hp : p.Prime)
    (hd : p^(a+b) ∣ x) (hk : k < p^(b+1)) (ha : 0 < a) :
    (↑((x+n).choose k) : ℤ) ≡ ↑(n.choose k) [ZMOD (p:ℤ)^a] := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',
    Nat.choose_zero_right,Nat.sub_zero,one_mul,Nat.cast_add,Nat.cast_sum,
    Int.modEq_iff_dvd,sub_add_cancel_right,dvd_neg]
  apply dvd_sum
  intro i hi
  have hp0 := hp.pos
  have hi' := mem_range.mp hi
  have hl : i+1 < p^(b+1) := by omega
  have h : p^a ∣ x.choose (i+1) := by
    have hv := prime_split_aux hp (b+1) (a-1) (i+1) (x.choose (i+1))
      (Nat.not_dvd_of_pos_of_lt (by omega) hl) (by
        rw [show b+1+(a-1)=a+b by omega]
        cases x with
        | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < i+1)]
        | succ x =>
          rw [mul_comm,← Nat.add_one_mul_choose_eq]
          exact dvd_mul_of_dvd_left hd _)
    rwa [Nat.sub_add_cancel ha] at hv
  rw [Nat.cast_mul]
  exact dvd_mul_of_dvd_left (by exact_mod_cast h) _


lemma big_end_shift {M t b : ℕ} (ht : t=3^(b+1+7)) (hm : t ≤ M+1) (hh : 2187*(M+1-t) < t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*3^8] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e < 3^(b+1) := by
    have h : t=3^(b+1)*2187 := by rw [ht,pow_add 3 (b+1)];rfl
    unfold e;omega
  have h1 := choose_shift_lt (x:=t) (n:=e) (a:=8) Nat.prime_three
    (by rw [ht,show b+1+7=8+b by omega]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,
    Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))

lemma big_weight {p i : ℕ} (hc : p ≡ 2 [MOD 3]) (hi : Even i)
    (h : 81 ∣ hugeW/i) : (3:ℤ)^4 ∣ geoWeight p hugeW i := by
  obtain ⟨n,rfl⟩ := hi
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hc).pow 2).trans (by decide)
  have h2 : (p:ℤ)^(n+n) ≡ 1 [ZMOD 3] := by
    rw [← two_mul,pow_mul]
    simpa using h1.pow n
  exact (geom_lift (b:=4) (d:=1) h2 h2 (Int.ModEq.refl _) h).1

lemma endpoint_3591 {p t b : ℕ} (hc : p ≡ 2 [MOD 3]) (ht : t=3^(b+1+7))
    (hm : t ≤ p^3591+1) (hh : 2187*(p^3591+1-t) < t) :
    F (p^3591) t*((p:ℤ)^hugeW-1) ≡ (t:ℤ)*geoLast p hugeW 3591 [ZMOD (t:ℤ)*3^12] := by
  have he := big_end_shift ht hm hh
  rw [Nat.cast_pow p] at he
  have hv : (3:ℤ)^4 ∣ geoLast p hugeW 3591 :=
    dvd_mul_of_dvd_right (big_weight hc (by decide) (by decide)) _
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := he.dvd
  rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) (r:=3591) (by decide),hv]
  exact ⟨u*v,by linear_combination 81*v*hu⟩


lemma front_last_3591 {p b t m : ℕ} (hp : 1 < p) (hc : p ≡ 2 [MOD 3])
    (ht : t=3^(b+7)) (hl : p^3590 ≤ 3^b) :
    G (t*p^m) (p^3590)*((p:ℤ)^hugeW-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p hugeW 3590)) [ZMOD (t:ℤ)*3^12] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp (show 3590 ≠ 0 by decide)
  have h2 : p^3590+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [ht,pow_add];omega
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq (by decide : 3590 ∣ hugeW) p,
    mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^3590-2) (b:=b) (m:=7) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  have hv := big_weight (i:=3590) hc (by decide) (by decide)
  rw [Int.modEq_iff_dvd]
  obtain ⟨u,hu⟩ := hh.dvd
  obtain ⟨v,hv⟩ := hv
  change geoWeight p hugeW 3590 = _ at hv
  rw [Nat.cast_ofNat] at hu
  rw [hv]
  exact ⟨-((p:ℤ)^m*u*v),by linear_combination -81*(t:ℤ)*(p:ℤ)^m*v*hu⟩

set_option exponentiation.threshold 4000 in
lemma front_3591 {p b t : ℕ} (hp : 6561 ≤ p) (hc : p ≡ 2 [MOD 3])
    (ht : t=3^(b+7)) (hl : p^3590 ≤ 3^b) :
    inner p (3591-2) t 1 * ((p:ℤ)^hugeW-1) ≡
      -((t:ℤ)*(∑ i ∈ range (3591-1),(p:ℤ)^(3591-(i+1))*geoWeight p hugeW (i+1)))
        [ZMOD (t:ℤ)*3^12] := by
  have hp0 : 0 < p := by omega
  have hb : 4 ≤ b := by
    have hh : 6561 ≤ 3^b := hp.trans ((Nat.le_self_pow (by decide : 3590 ≠ 0) p).trans hl)
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b ≤ 3)
    omega
  rw [stride_inner (by decide),sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro i hi
  have h := mem_range.mp hi
  by_cases he : i+1=3590
  · rw [he];exact front_last_3591 (by omega) hc ht hl
  have h' := Nat.pow_le_pow_right hp0 (by omega : i+1 ≤ 3589)
  have hx : p^(i+1)*81 ≤ p^3590 := by
    rw [show (3590:ℕ)=3589+1 by decide,pow_succ p 3589]
    exact Nat.mul_le_mul h' (by omega)
  have hb' : p^(i+1) ≤ 3^(b-4) := by
    have hh := hx.trans hl
    apply (Nat.mul_le_mul_right_iff (by decide : 0 < 81)).mp
    rwa [show (81:ℕ)=3^4 by decide,← pow_add,Nat.sub_add_cancel hb]
  exact long_geo_term (by decide : 0 < 11) (by omega) (by omega)
    (big_factor ⟨i+1,by omega⟩ (by dsimp;omega))
    (by rw [ht,show b-4+11=b+7 by omega]) hb'


lemma strict_top_gap {p r k : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 2 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    2187*(p^r+1-3^(k+1)) < 3^(k+1) := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rw [hmin];omega) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [hr'] at h1
  omega

set_option exponentiation.threshold 4000 in
theorem top_3591 {p k : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^3591<3*3^(k+1)) : a (3^k*p^3591) ≠ 1 := by
  intro he
  have hu := strict_top_gap hp hp' (by decide : 2 ≤ 3591) hl he
  obtain ⟨b,hb,hs,_⟩ := tall_fine (j:=7) hp (by omega) (by decide : 2 ≤ 3591)
    (by decide) hp' hl he
  have hb0 : 0 < b := by
    have h1 := Nat.le_self_pow (by decide : 3591-1 ≠ 0) p
    by_contra! h
    rw [show b=0 by omega,pow_zero] at hs
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  have hf := front_3591 hp' hc hb hs
  have hi := inner_endpoint (r:=3589) hp (by omega) (by omega) he
  rw [hi.2] at hf
  have hg := endpoint_3591 hc hb (hi.1.le.trans (Nat.le_succ _)) hu
  exact big_nonzero hc (stride_cancel (by positivity) hf hg)

theorem top_pair {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=423) := by
  obtain ⟨hc,h⟩ := top_three_left hp hp' hr hl he
  exact ⟨hc,by rcases h with h|h|rfl;exact .inl h;exact .inr h;exact (top_3591 hp hp' hc hl he).elim⟩


lemma weighted_front_shift {y t g b j U : ℕ} (hy : 1 < y) (hg : 0 < g)
    (ht : t=3^(b+j)) (hs : y < t) (h : y ≤ 3^b ∨ 3^j ∣ U) :
    let z := (-1:ℤ)^(y-2)*↑((t*g-1).choose (y-2))
    z*U ≡ U [ZMOD (3:ℤ)^(j+1)] := by
  dsimp only
  rcases h with h|h
  · have hh := alt_many (d:=t*g-1) (i:=y-2) (b:=b) (m:=j) Nat.prime_three
      (by rw [Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < t) hg),ht]
          exact dvd_mul_right _ _) (by omega)
    simpa only [Nat.cast_ofNat,one_mul] using hh.mul_right (U:ℤ)
  have hh := alt_many (d:=t*g-1) (i:=y-2) (b:=b+j) (m:=0) Nat.prime_three
    (by rw [Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < t) hg),ht,Nat.add_zero]
        exact dvd_mul_right _ _) (by omega)
  rw [Int.modEq_iff_dvd,pow_succ',show (U:ℤ)-(-1:ℤ)^(y-2)*↑((t*g-1).choose (y-2))*U = (1-(-1:ℤ)^(y-2)*↑((t*g-1).choose (y-2)))*U
    by ring]
  exact mul_dvd_mul (by simpa using hh.dvd) (by exact_mod_cast h)


lemma weighted_tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u)
    (ht : t=3^(b+j)) (hl : p^(r-2) ≤ 3^b) (hw : 0 < W) (hw' : 3^j ∣ W)
    (hx : (3:ℤ) ∣ (p:ℤ)^u-1) (h1 : 0 < l) (h2 : u*l<r) (hd : l ∣ W)
    (hr : 3 ∣ r) (ht' : p^(r-1)+1<t) :
    G (t*p^(r-u*l)) (p^(u*l))*((p:ℤ)^(u*W)-1) ≡
      -((t:ℤ)*(p:ℤ)^r)*↑(W/l:ℕ) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h3 := one_lt_pow₀ hp (by positivity : u*l ≠ 0)
  have h4 := Nat.pow_le_pow_right hp0 (by omega : u*l ≤ r-1)
  have h5 : p^(u*l)+1 < t*p^(r-u*l) := by
    exact lt_of_lt_of_le (by omega : p^(u*l)+1<t) (Nat.le_mul_of_pos_right _ (by positivity))
  have h6 := front_shift h3 h5
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h6
  have h7 := weighted_front_shift (U:=W/l) h3 (by positivity : 0 < p^(r-u*l)) ht
    (by omega) (by
      by_cases h : u*l ≤ r-2
      · exact .inl ((Nat.pow_le_pow_right hp0 h).trans hl)
      right
      have hc : ¬3 ∣ l := fun h' => by have := dvd_mul_of_dvd_right h' u;omega
      apply ((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_left j).dvd_of_dvd_mul_left
      rwa [Nat.mul_div_cancel' hd])
  have hh := geom_tall_mul (l:=l) (n:=W/l) (j:=j) hx
    (by rwa [Nat.mul_div_cancel' hd]) (by rwa [Nat.mul_div_cancel' hd])
  rw [← pow_mul] at hh
  have he : (p:ℤ)^(u*W)-1=((p:ℤ)^(u*l)-1)*(∑ i ∈ range (W/l), ((p:ℤ)^(u*l))^i) := by
    rw [mul_comm _ (∑ _ ∈ _,_),geom_sum_mul,← pow_mul,mul_assoc,Nat.mul_div_cancel' hd]
  rw [he,← mul_assoc,h6]
  dsimp only at h7
  have hv := h7.mul_right ((p:ℤ)^(u*l))
  rw [mul_assoc] at hv
  have h := (((hh.mul_left _).trans hv).mul_left ((p:ℤ)^(r-u*l))).mul_left' (c:=(t:ℤ))
  rw [mul_left_comm _ (↑(W/l:ℕ) : ℤ),← pow_add,Nat.sub_add_cancel h2.le] at h
  convert! h.neg using 1 <;> ring


lemma uniform_front {p k j b w r L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (h3 : 3 ∣ r) (ht' : p^(r-1)+1<3^(k+1)) (ht : 3^(k+1)=3^(b+j))
    (hl : p^(r-2) ≤ 3^b) (hg : 2*p^r<3*3^(k+1)) (hr : 2 ≤ r)
    (h1 : 2*3^w*L<r) (h2 : r≤2*3^w*(L+1))
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W) :
    inner p (r-2) (3^(k+1)) 1 * ((p:ℤ)^(2*3^w*W)-1) ≡
      -((↑(3^(k+1):ℕ):ℤ)*(p:ℤ)^r)*↑(sumWeights W L)
       [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hx : (3:ℤ) ∣ (p:ℤ)^(2*3^w)-1 := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    have h' := ((h.pow 2).trans (by decide : (2:ℤ)^2 ≡ 1 [ZMOD 3])).pow (3^w)
    rw [one_pow,← pow_mul] at h'
    exact h'.symm.dvd
  rw [stride_inner hr,sum_mul,sumWeights_eq,Nat.cast_sum,mul_sum]
  apply (stride_range (f:=fun i => G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1))
    (by positivity) h1 h2 (tall_off hp hp' hc hw hw' hg)).trans
  apply Int.ModEq.sum
  intro i hi
  have hi' : i+1 ≤ L := mem_range.mp hi
  exact weighted_tall_term hp.one_lt (by positivity) ht hl hw hw' hx (by omega)
    ((Nat.mul_le_mul_left _ hi').trans_lt h1) (hd _ (by omega) hi') h3 ht'

lemma end_five_shift {M t b : ℕ} (ht : t=3^(b+1+4)) (hm : t ≤ M+1) (hh : 81*(M+1-t) < t) :
    F M t * ((M:ℤ)+1) ≡ (t:ℤ) [ZMOD (t:ℤ)*3^5] := by
  let e := M+1-t
  have ho : Odd t := by rw [ht];exact (by decide : Odd 3).pow
  have he : t+e=M+1 := Nat.add_sub_of_le hm
  have he' : e < 3^(b+1) := by
    have h : t=3^(b+1)*81 := by rw [ht,pow_add 3 (b+1)];rfl
    unfold e;omega
  have h1 := choose_shift_lt (x:=t) (n:=e) (a:=5) Nat.prime_three
    (by rw [ht,show b+1+4=5+b by omega]) he' (by decide)
  rw [Nat.choose_self,Nat.cast_one,← Nat.choose_symm_add] at h1
  rw [he] at h1
  have h2 := Nat.add_one_mul_choose_eq M (t-1)
  rw [Nat.sub_add_cancel ho.pos] at h2
  rw [F_odd _ ho,mul_comm _ ((M:ℤ)+1),← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h2,
    Nat.cast_mul,mul_comm _ (t:ℤ)]
  simpa using h1.mul_left' (c:=(t:ℤ))


lemma uniform_rear {p j W n t b : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) (hw' : 3^(j-4) ∣ W/n) (hj : 5 ≤ j) (ht : t=3^(b+j))
    (hm : t ≤ p^n+1) (hh : 81*(p^n+1-t) < t) :
    F (p^n) t*((p:ℤ)^(2*W)-1) ≡
      (t:ℤ)*((p:ℤ)^n*(2*↑(W/n : ℕ))) [ZMOD (t:ℤ)*3^(j+1)] := by
  have h1 := end_five_shift (b:=b+j-5) (by rw [ht,show b+j-5+1+4=b+j by omega]) hm hh
  rw [Nat.cast_pow p] at h1
  have h2 := tall_last hp hn hW hw hd
  have hv : (3:ℤ)^(j-4) ∣ geoLast p (2*W) n :=
    (h2.of_dvd (pow_dvd_pow _ (by omega : j-4 ≤ j+1))).dvd_iff.mpr
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (by exact_mod_cast hw') _) _)
  apply Int.ModEq.trans _ (h2.mul_left' (c:=(t:ℤ)))
  rw [← geoLast_eq (p:=p) (mul_dvd_mul_left 2 hd),Int.modEq_iff_dvd]
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := h1.dvd
  rw [hv,show j+1=5+(j-4) by omega,pow_add (3:ℤ) 5]
  exact ⟨u*v,by linear_combination 3^(j-4)*v*hu⟩


lemma uniform_gap {p r k j : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 2 ≤ r)
    (hj : j ≤ 7) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    81*(p^r+1-3^(k+1)) < 3^(k+1) ∧ p^(r-1)+1 < 3^(k+1) ∧
    ∃ b : ℕ, 3^(k+1)=3^(b+j) ∧ p^(r-2) ≤ 3^b := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rw [hmin];omega) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [hr'] at h1

  have hp0 := hp.pos
  have hpos := pow_pos hp0 (r-1)
  refine ⟨by omega,by omega,?_⟩
  have h2 := Nat.mul_le_mul_left (p^(r-2)) hp'
  rw [← pow_succ,show r-2+1=r-1 by omega] at h2
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have h3' := Nat.mul_le_mul_left (p^(r-2)) hj'
  have ht : p^(r-2)*3^j ≤ 3^(k+1) := by omega
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (pow_pos hp0 (r-2))).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  refine ⟨b,by rw [hb],?_⟩
  rw [hb,pow_add 3 b] at ht
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^j)).mp ht


theorem uniform_top {p k r n w j L W : ℕ} (hp : p.Prime) (hp' : 256 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj : 5 ≤ j) (hj' : j ≤ 7) (hn3 : 3 ∣ n)
    (hr : r=3^w*n) (hr' : 2 ≤ r) (hn : n=2*L+1)
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W)
    (hd' : n ∣ W) (h3 : 3^(j-4) ∣ W/n)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    3^(j+1) ∣ sumWeights W L+2*(W/n) := by
  obtain ⟨hu,hp1,b,hb,hs⟩ := uniform_gap hp hp' hr' hj' hl he
  have hd3 : 3 ∣ r := by rw [hr];exact dvd_mul_of_dvd_right hn3 _
  have h0 := pow_pos (by decide : 0 < 3) w
  have h1 : r=2*3^w*L+3^w := by rw [hr,hn];ring
  have hf := uniform_front hp hp' hc hd3 hp1 hb hs hl hr' (w:=w) (L:=L) (by omega)
    (by rw [mul_add,mul_one];omega) hw hw' hd
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr'])
  rw [Nat.sub_add_cancel hr'] at hi
  rw [hi.2,neg_mul,mul_assoc (↑(3^(k+1):ℕ):ℤ) ((p:ℤ)^r)] at hf
  have hx : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,h⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [h,pow_succ,pow_mul]
    have h' : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h'.pow i).mul_right 2
  have hx' : (p^(3^w))^n=p^r := by rw [← pow_mul,← hr]
  have hg := uniform_rear hx (show Odd n from ⟨L,hn⟩) hw hw' hd' h3 hj hb
    (by rw [hx'];exact hi.1.le.trans (by omega)) (by rwa [hx'])
  rw [hx',Nat.cast_pow p,← pow_mul,← pow_mul,← hr,show 3^w*(2*W)=2*3^w*W by ring] at hg
  have h := stride_cancel (by positivity) hf hg
  rw [← mul_add,Int.modEq_zero_iff_dvd] at h
  have h' : 3^(j+1) ∣ p^r*(sumWeights W L+2*(W/n)) := by exact_mod_cast h
  have hp3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  exact (((Nat.prime_three.coprime_iff_not_dvd.mpr hp3).pow_left (j+1)).pow_right r).dvd_of_dvd_mul_left h'

theorem uniform_1269 {p k w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*1269)<3*3^(k+1)) : a (3^k*p^(3^w*1269)) ≠ 1 := by
  intro he
  have hr : 2 ≤ 3^w*1269 := by have := pow_pos (by decide : 0 < 3) w;omega
  exact tall_test_1269 (uniform_top (j:=5) (w:=w) (n:=1269) (L:=634) hp (by omega) hc (by decide) (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_1269 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he)

theorem uniform_10773 {p k w : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*10773)<3*3^(k+1)) : a (3^k*p^(3^w*10773)) ≠ 1 := by
  intro he
  have hr : 2 ≤ 3^w*10773 := by have := pow_pos (by decide : 0 < 3) w;omega
  exact tall_test_10773 (uniform_top (j:=7) (w:=w) (n:=10773) (L:=5386) hp (by omega) hc (by decide) (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_10773 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he)


def windowTest (p r : ℕ) : Bool :=
  let M := p^r
  let t := 3^(Nat.log 3 M)
  decide (2*M < 3*t → ¬(p ∣ t+t/p ∨ p^(r/2) ∣ t-1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
lemma check_3591 : ∀ i : Fin 1093, 256 ≤ 6*i.val+5 →
    windowTest (6*i.val+5) 3591 = true := by decide +kernel


set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma check_other_windows : ∀ i : Fin 1093, 256 ≤ 6*i.val+5 →
    let p := 6*i.val+5
    windowTest p 133 = true ∧ windowTest p 141 = true ∧ windowTest p 399 = true ∧
    windowTest p 423 = true ∧ windowTest p 1197 = true := by decide +kernel


theorem uniform_seven {p k r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=133 ∨ r=141 ∨ r=399 ∨ r=423 ∨ r=1197 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_progressions hp (by omega) hr hl he
  refine ⟨hc,?_⟩
  rcases h with h|⟨w,rfl,_⟩|⟨h,_⟩|⟨w,rfl,_⟩
  · exact .inl h
  · by_cases hw : w<2
    · interval_cases w <;> decide
    have heq : 3^(w+1)*47=3^(w-2)*1269 := by
      rw [show w+1=w-2+3 by omega,pow_add];ring
    rw [heq] at he hl
    exact (uniform_1269 hp hp' hc hl he).elim
  · omega
  by_cases hw : w<4
  · interval_cases w <;> decide
  have heq : 3^w*133=3^(w-4)*10773 := by
    rw [show (10773:ℕ)=3^4*133 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 4 ≤ w)]
  rw [heq] at he hl
  exact (uniform_10773 hp hp' hc hl he).elim

lemma odd_window_fail {p k r : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hr : 7 ≤ r) (ho : Odd r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) : windowTest p r ≠ true := by
  obtain ⟨s,rfl⟩ := ho
  have hu := (inner_endpoint (r:=2*s+1-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ 2*s+1)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ 2*s+1)] at hu
  have hk := Nat.log_eq_of_pow_le_of_lt_pow hu.le
    (show p^(2*s+1)<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  rw [windowTest,hk,show (2*s+1)/2=s by omega]
  intro hh
  apply of_decide_eq_true hh hl
  rcases (pure_odd_obstruction hp (by omega) (by omega) (by omega : 0 < s) he).2 with h|⟨v,hv,_⟩
  · exact Or.inl h.1
  exact Or.inr ⟨v,hv⟩

theorem upper_pair {p k r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ 6561 ≤ p ∧ (r=16 ∨ r=423) := by
  obtain ⟨hc,h⟩ := uniform_seven hp hp' hr hl he
  by_cases hbig : 6561 ≤ p
  · exact ⟨hc,hbig,(top_pair hp hbig hr hl he).2⟩
  exfalso
  have h2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3=2 := hc
  have hi : 6*(p/6)+5=p := by omega
  let i : Fin 1093 := ⟨p/6,by omega⟩
  have hh := check_other_windows i (by dsimp [i];omega)
  have hh' := check_3591 i (by dsimp [i];omega)
  dsimp only [i] at hh hh'
  rw [hi] at hh hh'
  rcases h with rfl|h
  · have hh := (even_restriction (s:=8) hp (by omega) (by decide) he).2.1
    omega
  apply odd_window_fail hp (by omega) hr _ hl he
  · obtain ⟨ha,hb,hc,hd,hf⟩ := hh
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact hf
    exact hh'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide


def liftTable (m p W r : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => liftTable m p W r i + p^(r-(i+1))*binaryGeom m (p^(i+1)) (W/(i+1))

def liftValue (m p W r : ℕ) :=
  liftTable m p W r (r-1) + (p^r-1)*binaryGeom m (p^(2*r)) (W/(2*r))

lemma lift_value_eq {m : ℕ} (hm : 2 < m) (hm' : 2*m ≤ 64^4) (p W r : ℕ) :
    liftValue m p W r = longValue m p W r := by
  have h (i : ℕ) : liftTable m p W r i = longTable m p W r i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [liftTable,longTable,ih,binary_geom_eq hm hm']
  rw [liftValue,longValue,h,binary_geom_eq hm hm']

lemma lift_test {p d r W j : ℕ} (hp : p ≡ 2 [MOD 3]) (hd : 0 < d) (hd' : j+d ≤ 11)
    (hj : 0 < j) (hw : 0 < W) (hW : 3^j ∣ W)
    (hi : ∀ i, 0 < i → i < r → i ∣ W) (hr : 2*r ∣ W)
    (h : geoOddExact p W r ≡ 0 [ZMOD (3:ℤ)^11]) :
    liftValue (3^(j+d)) (p%3^d) W r % 3^(j+d) = 0 := by
  let q := p%3^d
  have hp3 : p%3=2 := hp
  have hq3 : q%3=2 := by
    unfold q
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 hd.ne'),hp3]
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hp).pow 2).trans (by decide)
  have h2 : (q:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (q:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast (show q ≡ 2 [MOD 3] from hq3)).pow 2).trans
      (by decide)
  have he : (p:ℤ) ≡ q [ZMOD (3:ℤ)^d] := by
    exact_mod_cast (Nat.mod_modEq p (3^d)).symm
  have hg := geo_transfer h1 h2 he hd hw hW hi hr
  have hv := (long_value_mod (by omega : 0 < j+d) h2 (by omega) W r).mul_left ((p:ℤ)^r)
  have h3 := (hv.trans hg.symm).trans
    ((h.of_dvd (pow_dvd_pow 3 (by omega : j+d ≤ 11))).mul_left ((q:ℤ)^r))
  rw [mul_zero,Int.modEq_zero_iff_dvd] at h3
  have h4 : 3^(j+d) ∣ p^r*longValue (3^(j+d)) q W r := by exact_mod_cast h3
  have h5 := (((Nat.prime_three.coprime_iff_not_dvd.mpr
    (by omega : ¬3 ∣ p)).pow_left (j+d)).pow_right r).dvd_of_dvd_mul_left h4
  have hm := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j+d ≤ 11)
  have hm' := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ j+d)
  rw [lift_value_eq (by omega) (by omega)]
  exact Nat.dvd_iff_mod_eq_zero.mp h5

def liftW16 : ℕ := 1441440

set_option maxRecDepth 6000 in
lemma lift_factor_16 : ∀ i : Fin 16, 0 < i.val → i.val ∣ liftW16 := by decide +kernel

def liftW423 : ℕ := 1726254535626991402141837030862017565327892043446089940314981195457969400079232433011388333892793982922217655863129953971168508558438239788035734077158184050253388128711313736844768000

set_option maxRecDepth 6000 in
lemma lift_factor_423 : ∀ i : Fin 423, 0 < i.val → i.val ∣ liftW423 := by decide +kernel



set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_4_2 : ∀ u : Fin 27,
    liftValue (3^6) (2+3*u.val) liftW16 16 % 3^6=0 →
      (2+3*u.val)=32 ∨ (2+3*u.val)=56 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_7_32 : ∀ u : Fin 27,
    liftValue (3^9) (32+81*u.val) liftW16 16 % 3^9=0 →
      (32+81*u.val)=275 ∨ (32+81*u.val)=704 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_7_56 : ∀ u : Fin 27,
    liftValue (3^9) (56+81*u.val) liftW16 16 % 3^9=0 →
      (56+81*u.val)=275 ∨ (56+81*u.val)=704 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_9_275 : ∀ u : Fin 9,
    liftValue (3^11) (275+2187*u.val) liftW16 16 % 3^11=0 →
      (275+2187*u.val)=275 ∨ (275+2187*u.val)=13826 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_16_9_704 : ∀ u : Fin 9,
    liftValue (3^11) (704+2187*u.val) liftW16 16 % 3^11=0 →
      (704+2187*u.val)=275 ∨ (704+2187*u.val)=13826 := by decide +kernel

theorem lift_residue_16 {p : ℕ} (hc : p ≡ 2 [MOD 3])
    (h : geoOddExact p liftW16 16 ≡ 0 [ZMOD (3:ℤ)^11]) :
    p%19683=275 ∨ p%19683=13826 := by
  have h1 : p%3=2 := hc
  have ht (d : ℕ) (hd : 0 < d) (hd' : 2+d ≤ 11) :=
    lift_test (j:=2) hc hd hd' (by decide) (by decide) (by decide)
      (fun i hi hu => lift_factor_16 ⟨i,hu⟩ hi) (by decide) h
  have h4 : p%81=32 ∨ p%81=56 := by
    have htest := ht 4 (by decide) (by decide)
    rcases h1 with hh
    · let u : Fin 27 := ⟨p%81/3,by omega⟩
      have hu : p%81=2+3*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_4_2 u (by rw [← hu];exact htest)
  have h7 : p%2187=275 ∨ p%2187=704 := by
    have htest := ht 7 (by decide) (by decide)
    rcases h4 with hh|hh
    · let u : Fin 27 := ⟨p%2187/81,by omega⟩
      have hu : p%2187=32+81*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_7_32 u (by rw [← hu];exact htest)
    · let u : Fin 27 := ⟨p%2187/81,by omega⟩
      have hu : p%2187=56+81*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_7_56 u (by rw [← hu];exact htest)
  have h9 : p%19683=275 ∨ p%19683=13826 := by
    have htest := ht 9 (by decide) (by decide)
    rcases h7 with hh|hh
    · let u : Fin 9 := ⟨p%19683/2187,by omega⟩
      have hu : p%19683=275+2187*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_9_275 u (by rw [← hu];exact htest)
    · let u : Fin 9 := ⟨p%19683/2187,by omega⟩
      have hu : p%19683=704+2187*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_16_9_704 u (by rw [← hu];exact htest)
  exact h9

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_3_2 : ∀ u : Fin 9,
    liftValue (3^8) (2+3*u.val) liftW423 423 % 3^8=0 →
      (2+3*u.val)=8 ∨ (2+3*u.val)=20 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_5_8 : ∀ u : Fin 9,
    liftValue (3^10) (8+27*u.val) liftW423 423 % 3^10=0 →
      (8+27*u.val)=116 ∨ (8+27*u.val)=155 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_5_20 : ∀ u : Fin 9,
    liftValue (3^10) (20+27*u.val) liftW423 423 % 3^10=0 →
      (20+27*u.val)=116 ∨ (20+27*u.val)=155 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_6_116 : ∀ u : Fin 3,
    liftValue (3^11) (116+243*u.val) liftW423 423 % 3^11=0 →
      (116+243*u.val)=155 ∨ (116+243*u.val)=359 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma pair_test_423_6_155 : ∀ u : Fin 3,
    liftValue (3^11) (155+243*u.val) liftW423 423 % 3^11=0 →
      (155+243*u.val)=155 ∨ (155+243*u.val)=359 := by decide +kernel

theorem lift_residue_423 {p : ℕ} (hc : p ≡ 2 [MOD 3])
    (h : geoOddExact p liftW423 423 ≡ 0 [ZMOD (3:ℤ)^11]) :
    p%729=155 ∨ p%729=359 := by
  have h1 : p%3=2 := hc
  have ht (d : ℕ) (hd : 0 < d) (hd' : 5+d ≤ 11) :=
    lift_test (j:=5) hc hd hd' (by decide) (by decide) (by decide)
      (fun i hi hu => lift_factor_423 ⟨i,hu⟩ hi) (by decide) h
  have h3 : p%27=8 ∨ p%27=20 := by
    have htest := ht 3 (by decide) (by decide)
    rcases h1 with hh
    · let u : Fin 9 := ⟨p%27/3,by omega⟩
      have hu : p%27=2+3*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_3_2 u (by rw [← hu];exact htest)
  have h5 : p%243=116 ∨ p%243=155 := by
    have htest := ht 5 (by decide) (by decide)
    rcases h3 with hh|hh
    · let u : Fin 9 := ⟨p%243/27,by omega⟩
      have hu : p%243=8+27*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_5_8 u (by rw [← hu];exact htest)
    · let u : Fin 9 := ⟨p%243/27,by omega⟩
      have hu : p%243=20+27*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_5_20 u (by rw [← hu];exact htest)
  have h6 : p%729=155 ∨ p%729=359 := by
    have htest := ht 6 (by decide) (by decide)
    rcases h5 with hh|hh
    · let u : Fin 3 := ⟨p%729/243,by omega⟩
      have hu : p%729=116+243*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_6_116 u (by rw [← hu];exact htest)
    · let u : Fin 3 := ⟨p%729/243,by omega⟩
      have hu : p%729=155+243*u.val := by dsimp [u];omega
      rw [hu]
      exact pair_test_423_6_155 u (by rw [← hu];exact htest)
  exact h6


lemma pair_weight {p i W a : ℕ} (hc : p ≡ 2 [MOD 3]) (hi : Even i)
    (h : 3^a ∣ W/i) : (3:ℤ)^a ∣ geoWeight p W i := by
  obtain ⟨n,rfl⟩ := hi
  have h1 : (p:ℤ)^2 ≡ 1 [ZMOD 3] :=
    ((show (p:ℤ) ≡ 2 [ZMOD 3] by exact_mod_cast hc).pow 2).trans (by decide)
  have h2 : (p:ℤ)^(n+n) ≡ 1 [ZMOD 3] := by
    rw [← two_mul,pow_mul]
    simpa using h1.pow n
  exact (geom_lift (d:=1) h2 h2 (Int.ModEq.refl _) h).1

lemma pair_16_weights {p : ℕ} (hc : p ≡ 2 [MOD 3]) :
    (3:ℤ)^3 ∣ geoWeight p liftW16 15 ∧ (3:ℤ)^3 ∣ geoLast p liftW16 16 := by
  have h1 : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
  constructor
  · have h2 : (p:ℤ)^15-1 ≡ 1 [ZMOD 3] := ((h1.pow 15).sub_right 1).trans (by decide)
    have h3 : (3:ℤ)^3 ∣ geoWeight p liftW16 15*((p:ℤ)^15-1) := by
      rw [geoWeight_eq (by decide)]
      have hh : (3:ℤ) ∣ (p:ℤ)^2-1 :=
        Int.modEq_zero_iff_dvd.mp (((h1.pow 2).sub_right 1).trans (by decide))
      have hd := geom_power_dvd (l:=liftW16/2) (a:=2) hh (by decide)
      rwa [← pow_mul,Nat.mul_div_cancel' (by decide : 2 ∣ liftW16)] at hd
    have hcop : IsCoprime (3:ℤ) ((p:ℤ)^15-1) := by
      obtain ⟨u,hu⟩ := h2.dvd
      exact ⟨u,1,by linear_combination -hu⟩
    exact hcop.pow_left.dvd_of_dvd_mul_right h3
  · have hd : (3:ℤ) ∣ (p:ℤ)^16-1 :=
      Int.modEq_zero_iff_dvd.mp (((h1.pow 16).sub_right 1).trans (by decide))
    rw [geoLast,pow_succ' (3:ℤ) 2]
    exact mul_dvd_mul hd (pair_weight hc (by decide) (by decide))

lemma pair_423_weights {p : ℕ} (hc : p ≡ 2 [MOD 3]) :
    (3:ℤ)^3 ∣ geoWeight p liftW423 422 ∧ (3:ℤ)^3 ∣ geoLast p liftW423 423 := by
  exact ⟨pair_weight hc (by decide) (by decide),
    dvd_mul_of_dvd_right (pair_weight hc (by decide) (by decide)) _⟩


lemma pair_last {p b t m i W : ℕ} (hp : 1 < p) (hi : 0 < i) (hd : i ∣ W)
    (hv : (3:ℤ)^3 ∣ geoWeight p W i)
    (ht : t=3^(b+7)) (hl : p^i ≤ 3^b) :
    G (t*p^m) (p^i)*((p:ℤ)^W-1) ≡
      -((t:ℤ)*((p:ℤ)^m*geoWeight p W i)) [ZMOD (t:ℤ)*3^11] := by
  have hp0 : 0 < p := by omega
  have h1 := one_lt_pow₀ hp (show i ≠ 0 by omega)
  have h2 : p^i+1 < t*p^m := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
    rw [ht,pow_add];omega
  have h3 := front_shift h1 h2
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h3
  rw [← geoWeight_eq (hd) p,
    mul_comm (geoWeight _ _ _),← mul_assoc,h3]
  have hh := alt_many (d:=t*p^m-1) (i:=p^i-2) (b:=b) (m:=7) Nat.prime_three
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ t*p^m),ht];exact dvd_mul_right _ _) (by omega)
  rw [Int.modEq_iff_dvd]
  obtain ⟨u,hu⟩ := hh.dvd
  obtain ⟨v,hv⟩ := hv
  rw [Nat.cast_ofNat] at hu
  rw [hv]
  exact ⟨-((p:ℤ)^m*u*v),by linear_combination -27*(t:ℤ)*(p:ℤ)^m*v*hu⟩

lemma pair_front {p b t r W : ℕ} (hp : 6561 ≤ p) (hr : 2 ≤ r)
    (hw : ∀ i, 0 < i → i < r → i ∣ W) (hv : (3:ℤ)^3 ∣ geoWeight p W (r-1))
    (ht : t=3^(b+7)) (hl : p^(r-1) ≤ 3^b) :
    inner p (r-2) t 1 * ((p:ℤ)^W-1) ≡
      -((t:ℤ)*(∑ i ∈ range (r-1),(p:ℤ)^(r-(i+1))*geoWeight p W (i+1)))
        [ZMOD (t:ℤ)*3^11] := by
  have hp0 : 0 < p := by omega
  have hb : 3 ≤ b := by
    have hh := (Nat.le_self_pow (by omega : r-1 ≠ 0) p).trans hl
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : b ≤ 2)
    omega
  rw [stride_inner hr,sum_mul,mul_sum,← sum_neg_distrib]
  apply Int.ModEq.sum
  intro i hi
  have h := mem_range.mp hi
  by_cases he : i+1=r-1
  · rw [he];exact pair_last (by omega) (by omega) (hw _ (by omega) (by omega)) hv ht hl
  have hx : p^(i+1)*27 ≤ p^(r-1) := by
    apply (Nat.mul_le_mul_left (p^(i+1)) (show 27 ≤ p by omega)).trans
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp0 (by omega)
  have hb' : p^(i+1) ≤ 3^(b-3) := by
    have hh := hx.trans hl
    apply (Nat.mul_le_mul_right_iff (by decide : 0 < 27)).mp
    rwa [show (27:ℕ)=3^3 by decide,← pow_add,Nat.sub_add_cancel hb]
  exact long_geo_term (by decide : 0 < 10) (by omega) (by omega)
    (hw (i+1) (by omega) (by omega)) (by rw [ht,show b-3+10=b+7 by omega]) hb'


lemma pair_exact {p k r W : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 2 ≤ r)
    (hw : ∀ i, 0 < i → i < r → i ∣ W) (hd : 2*r ∣ W)
    (hv : (3:ℤ)^3 ∣ geoWeight p W (r-1) ∧ (3:ℤ)^3 ∣ geoLast p W r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    geoOddExact p W r ≡ 0 [ZMOD (3:ℤ)^11] := by
  have hu := strict_top_gap hp hp' hr hl he
  obtain ⟨b,hb,hs,_⟩ := tall_fine (j:=7) hp (by omega) hr (by decide) hp' hl he
  have hb0 : 0 < b := by
    have h1 := Nat.le_self_pow (by omega : r-1 ≠ 0) p
    by_contra! h
    rw [show b=0 by omega,pow_zero] at hs
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0.ne'
  have hf := pair_front hp' hr hw hv.1 hb hs
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel hr])
  rw [Nat.sub_add_cancel hr] at hi
  rw [hi.2] at hf
  have hg := big_end_shift hb (hi.1.le.trans (Nat.le_succ _)) hu
  rw [Nat.cast_pow p] at hg
  apply stride_cancel (by positivity) hf
  obtain ⟨w,hw⟩ := hv.2
  obtain ⟨u,hu'⟩ := hg.dvd
  rw [Int.modEq_iff_dvd,← geoLast_eq (p:=p) hd,hw]
  exact ⟨u*w,by linear_combination 27*w*hu'⟩

theorem upper_residues {p k r : ℕ} (hp : p.Prime) (hp' : 256 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    6561 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359))) := by
  obtain ⟨hc,hbig,h⟩ := upper_pair hp hp' hr hl he
  refine ⟨hbig,?_⟩
  rcases h with rfl|rfl
  · exact .inl ⟨rfl,lift_residue_16 hc (pair_exact hp hbig (by decide)
      (fun i hi hu => lift_factor_16 ⟨i,hu⟩ hi) (by decide) (pair_16_weights hc) hl he)⟩
  exact .inr ⟨rfl,lift_residue_423 hc (pair_exact hp hbig (by decide)
    (fun i hi hu => lift_factor_423 ⟨i,hu⟩ hi) (by decide) (pair_423_weights hc) hl he)⟩


lemma forty_growth {p : ℕ} (hp : 41 ≤ p) : (3*p^2)^3 < 2^p := by
  induction p,hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 p]
    have h : (10*(p+1))^6 ≤ (11*p)^6 := Nat.pow_le_pow_left (by omega) _
    nlinarith only [h,ih,show 0 ≤ p^6 by positivity]

lemma forty_upper {p Q t : ℕ} (hp : 41 ≤ p) (hQ : 0 < Q) (ht : t < Q*p) :
    ((t*p).choose Q)^3 < 2^(Q*p) := by
  have h := bin_upper_nat (n:=t*p) (a:=3*p^2) (b:=1) hQ (by
    nlinarith only [Nat.mul_le_mul_right p ht.le,show 0 ≤ Q*p^2 by positivity])
  rw [one_pow,one_mul] at h
  apply (Nat.pow_le_pow_left h 3).trans_lt
  rw [← pow_mul,mul_comm Q 3,pow_mul, mul_comm Q p,pow_mul]
  exact Nat.pow_lt_pow_left (forty_growth hp) hQ.ne'

lemma forty_lower {M e : ℕ} (hM : 2900 ≤ M) (hl : 2*M ≤ 29*e) (hu : 2*e ≤ M) :
    2^M < (M.choose e)^3 := by
  let x := M/29
  have hx : 100 ≤ x := by unfold x;omega
  have hh := weight_lower (n:=29*x) (k:=2*x) (a:=2) (b:=27) (c:=1400) (p:=x) (d:=1)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide)
  have h := exp_poly (k:=29) (c:=27) (a:=1024) (b:=1400) (by decide : 0 < 100)
    (by decide) hx (by decide) (by decide)
  have h1 : 1024^x < (29*x).choose (2*x) := by
    apply (Nat.mul_lt_mul_left (by positivity : 0 < 27*(29*x+1))).mp
    exact (h.trans_le hh).trans_eq (by ring)
  have h2 : (29*x).choose (2*x) ≤ M.choose e :=
    (Nat.choose_le_choose (2*x) (by unfold x;omega : 29*x ≤ M)).trans
      (bin_monotone_half (by unfold x;omega) hu)
  apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left (h1.trans_le h2) (by decide : 3 ≠ 0))
  rw [show (1024:ℕ)=2^10 by decide,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold x;omega)


lemma forty_gap {M k : ℕ} (hM : 2900 ≤ M) (hp : 41 ≤ M.minFac)
    (h3 : ¬3 ∣ M) (hl : 2*M<3*3^(k+1)) (ht : 3^(k+1)<M)
    (he : a (3^k*M)=1) : 81*(M+1-3^(k+1)) < 6*3^(k+1) := by
  by_contra! hn
  let Q := M/M.minFac
  let t := 3^(k+1)
  change 2*M<3*t at hl
  change t<M at ht
  change 6*t ≤ 81*(M+1-t) at hn
  have hq : 0 < Q := Nat.div_pos (Nat.minFac_le (by omega : 0 < M)) (by omega)
  have hQ : Q*M.minFac=M := Nat.div_mul_cancel (Nat.minFac_dvd M)
  have hm := Nat.mul_le_mul_left Q hp
  rw [hQ] at hm
  have hb : 9*(Q+1)^2 ≤ t*M := by
    rw [show 9*(Q+1)^2=3*(Q+1)*(3*(Q+1)) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hab := above_bound (b:=Q) h3 (le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_succ Q) 2)) hb) he
  have hall : (∑ z ∈ M.divisorsAntidiagonal, above t Q z.1 z.2) = G t M := by
    rw [sum_eq_single (M,1)]
    · simp only [above,mul_one,if_neg (by omega : ¬min t M ≤ Q)]
    · rintro ⟨x,y⟩ hxy hne
      have hx := (Nat.mem_divisorsAntidiagonal.mp hxy).1
      simp only at hx ⊢
      have hy : 1 < y := by
        by_contra! h
        interval_cases y
        · rw [mul_zero] at hx;omega
        rw [mul_one] at hx
        exact hne (by rw [hx])
      exact if_pos ((min_le_right _ _).trans (proper_divisor hx hy).1)
    · exact fun h => (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _,by omega⟩)).elim
  have hg := hab.trans_lt (mass_lt hb (Nat.lt_succ_self Q))
  rw [hall,G_swap,abs_neg,G_F (by omega : 1 < t) (by omega : t+1<M),
    F_odd _ (show Odd t from (by decide : Odd 3).pow),Nat.abs_cast,mag,Nat.add_sub_cancel] at hg
  have hd : t*M/(Q+1) ≤ t*M.minFac := by
    apply Nat.div_le_of_le_mul
    calc
      _ = Q*(t*M.minFac) := by rw [← mul_assoc Q,mul_comm Q t,mul_assoc,hQ]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hbin := (Nat.cast_lt.mp hg).le.trans (Nat.choose_le_choose Q hd)
  rw [← Nat.choose_symm (by omega : t-1 ≤ M),show M-(t-1)=M+1-t by omega] at hbin
  have h1 := forty_lower (e:=M+1-t) hM (by omega) (by omega)
  have h2 := forty_upper hp hq (show t < Q*M.minFac by omega)
  rw [hQ] at h2
  exact (h1.trans_le (Nat.pow_le_pow_left hbin 3)).asymm h2


def stepResidue : ℕ → ℕ
  | 1 => 82
  | 3 => 28
  | 4 => 109
  | 5 => 28
  | _ => 1

lemma step_update {h x y : ℕ} (hh : h < 5)
    (h1 : (81+(h+1))*x=y*(h+1)) (hx : x ≡ stepResidue h [MOD 243]) :
    y ≡ stepResidue (h+1) [MOD 243] := by
  interval_cases h <;> norm_num [stepResidue,Nat.ModEq] at * <;> omega

lemma forty_step {t b e : ℕ} (ht : t=3^(b+4)) (he : e<6*3^b) :
    (t+e).choose e ≡ stepResidue (e/3^b) [MOD 243] := by
  induction e with
  | zero => simp [stepResidue,Nat.ModEq]
  | succ i ih =>
    have hh := ih (by omega)
    by_cases hd : 3^b ∣ i+1
    · have hp := pow_pos (by decide : 0 < 3) b
      have heq := Nat.mul_div_cancel' hd
      rw [Nat.succ_div_of_dvd hd] at heq ⊢
      have hlt := (Nat.div_lt_iff_lt_mul hp).mpr he
      rw [Nat.succ_div_of_dvd hd] at hlt
      apply step_update (by omega) _ hh
      apply Nat.mul_left_cancel hp
      have h := Nat.add_one_mul_choose_eq (t+i) i
      have h1 : 3^b*(81+(i/3^b+1))=t+i+1 := by
        rw [mul_add,heq,ht,pow_add 3 b];ring
      rw [← mul_assoc,h1,h,← add_assoc,mul_left_comm (3^b),heq]
    rw [Nat.succ_div_of_not_dvd hd,← add_assoc,Nat.choose_succ_succ]
    have h := prime_split_aux Nat.prime_three b 4 (i+1) ((t+i).choose (i+1)) hd (by
      rw [mul_comm,Nat.choose_succ_right_eq,Nat.add_sub_cancel,← ht]
      exact dvd_mul_left _ _)
    exact (hh.add (show (t+i).choose (i+1) ≡ 0 [MOD 243] from Nat.modEq_zero_iff_dvd.mpr h)).trans
      (by rw [add_zero])


lemma forty_tall_term {p b j W u r t l : ℕ} (hp : 1 < p) (hu : 0 < u)
    (ht : t=3^(b+j)) (hl : p^(r-3) ≤ 3^b) (hw : 0 < W) (hw' : 3^j ∣ W)
    (hx : (3:ℤ) ∣ (p:ℤ)^u-1) (h1 : 0 < l) (h2 : u*l<r) (hd : l ∣ W)
    (hr : 3 ∣ r) (ht' : p^(r-1)+1<t) :
    G (t*p^(r-u*l)) (p^(u*l))*((p:ℤ)^(u*W)-1) ≡
      -((t:ℤ)*(p:ℤ)^r)*↑(W/l:ℕ) [ZMOD (t:ℤ)*3^(j+1)] := by
  have hp0 : 0 < p := by omega
  have h3 := one_lt_pow₀ hp (by positivity : u*l ≠ 0)
  have h4 := Nat.pow_le_pow_right hp0 (by omega : u*l ≤ r-1)
  have h5 : p^(u*l)+1 < t*p^(r-u*l) := by
    exact lt_of_lt_of_le (by omega : p^(u*l)+1<t) (Nat.le_mul_of_pos_right _ (by positivity))
  have h6 := front_shift h3 h5
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at h6
  have h7 := weighted_front_shift (U:=W/l) h3 (by positivity : 0 < p^(r-u*l)) ht
    (by omega) (by
      by_cases h : u*l ≤ r-3
      · exact .inl ((Nat.pow_le_pow_right hp0 h).trans hl)
      right
      have hc : ¬3 ∣ l := fun h' => by have := dvd_mul_of_dvd_right h' u;omega
      apply ((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_left j).dvd_of_dvd_mul_left
      rwa [Nat.mul_div_cancel' hd])
  have hh := geom_tall_mul (l:=l) (n:=W/l) (j:=j) hx
    (by rwa [Nat.mul_div_cancel' hd]) (by rwa [Nat.mul_div_cancel' hd])
  rw [← pow_mul] at hh
  have he : (p:ℤ)^(u*W)-1=((p:ℤ)^(u*l)-1)*(∑ i ∈ range (W/l), ((p:ℤ)^(u*l))^i) := by
    rw [mul_comm _ (∑ _ ∈ _,_),geom_sum_mul,← pow_mul,mul_assoc,Nat.mul_div_cancel' hd]
  rw [he,← mul_assoc,h6]
  dsimp only at h7
  have hv := h7.mul_right ((p:ℤ)^(u*l))
  rw [mul_assoc] at hv
  have h := (((hh.mul_left _).trans hv).mul_left ((p:ℤ)^(r-u*l))).mul_left' (c:=(t:ℤ))
  rw [mul_left_comm _ (↑(W/l:ℕ) : ℤ),← pow_add,Nat.sub_add_cancel h2.le] at h
  convert! h.neg using 1 <;> ring
lemma forty_off {p k w r W j : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hw : 0 < W) (hW : 3^j ∣ W) (hl : 2*p^r<3*3^(k+1))
    (i : ℕ) (hi : 0 < i) (hi' : i < r) (hn : ¬2*3^w ∣ i) :
    G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1) ≡ 0
      [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hp0 := hp.pos
  have hp3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  obtain ⟨h1,h2⟩ := three_two_period hp.one_lt hc
  let B := padicValNat 3 (p^2-1)+w
  have hd : (3:ℤ)^(B+j) ∣ (p:ℤ)^(2*3^w*W)-1 := by
    have h3 : 2*3^(w+j) ∣ 2*3^w*W := by
      rw [pow_add,← mul_assoc]
      exact mul_dvd_mul_left _ hW
    have hv := (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2
      (by positivity : 0 < 2*3^w*W)).mpr h3
    rw [← Nat.cast_pow,← Nat.cast_one (R:=ℤ),← Nat.cast_sub (Nat.one_le_pow _ p hp.pos),
      show B+j=padicValNat 3 (p^2-1)+(w+j) by unfold B;omega]
    exact_mod_cast hv
  apply tall_other (one_lt_pow₀ hp.one_lt hi.ne') (by positivity) hd
    (mt (three_period hp.one_lt hp3 (by decide : 0 < 2) h1 h2 hi).mp hn)
  have hu := Nat.pow_le_pow_right hp.pos hi'
  rw [pow_succ] at hu
  have hpos := pow_pos hp.pos i
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith
lemma forty_front {p k j b w r L W : ℕ} (hp : p.Prime) (hp' : 41 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (h3 : 3 ∣ r) (ht' : p^(r-1)+1<3^(k+1)) (ht : 3^(k+1)=3^(b+j))
    (hl : p^(r-3) ≤ 3^b) (hg : 2*p^r<3*3^(k+1)) (hr : 2 ≤ r)
    (h1 : 2*3^w*L<r) (h2 : r≤2*3^w*(L+1))
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W) :
    inner p (r-2) (3^(k+1)) 1 * ((p:ℤ)^(2*3^w*W)-1) ≡
      -((↑(3^(k+1):ℕ):ℤ)*(p:ℤ)^r)*↑(sumWeights W L)
       [ZMOD (↑(3^(k+1):ℕ):ℤ)*3^(j+1)] := by
  have hx : (3:ℤ) ∣ (p:ℤ)^(2*3^w)-1 := by
    have h : (p:ℤ) ≡ 2 [ZMOD 3] := by exact_mod_cast hc
    have h' := ((h.pow 2).trans (by decide : (2:ℤ)^2 ≡ 1 [ZMOD 3])).pow (3^w)
    rw [one_pow,← pow_mul] at h'
    exact h'.symm.dvd
  rw [stride_inner hr,sum_mul,sumWeights_eq,Nat.cast_sum,mul_sum]
  apply (stride_range (f:=fun i => G (3^(k+1)*p^(r-i)) (p^i)*((p:ℤ)^(2*3^w*W)-1))
    (by positivity) h1 h2 (forty_off hp hp' hc hw hw' hg)).trans
  apply Int.ModEq.sum
  intro i hi
  have hi' : i+1 ≤ L := mem_range.mp hi
  exact forty_tall_term hp.one_lt (by positivity) ht hl hw hw' hx (by omega)
    ((Nat.mul_le_mul_left _ hi').trans_lt h1) (hd _ (by omega) hi') h3 ht'


lemma forty_rear {p j W n t : ℕ} (hp : p ≡ 2 [MOD 3]) (hn : Odd n) (hW : 0 < W)
    (hw : 3^j ∣ W) (hd : n ∣ W) (ht : Odd t) :
    F (p^n) t*((p:ℤ)^(2*W)-1) ≡
      (t:ℤ)*((p:ℤ)^n*(2*↑(W/n : ℕ)*↑((p^n+1).choose t))) [ZMOD (t:ℤ)*3^(j+1)] := by
  have h1 : F (p^n) t*((p:ℤ)^n+1)=(t:ℤ)*↑((p^n+1).choose t) := by
    have h := Nat.add_one_mul_choose_eq (p^n) (t-1)
    rw [Nat.sub_add_cancel ht.pos] at h
    rw [F_odd _ ht,← Nat.cast_pow,mul_comm _ ((↑(p^n:ℕ):ℤ)+1),
      ← Nat.cast_one (R:=ℤ),← Nat.cast_add,← Nat.cast_mul,h,Nat.cast_mul,mul_comm]
  have h2 := ((tall_last hp hn hW hw hd).mul_right (↑((p^n+1).choose t):ℤ)).mul_left' (c:=(t:ℤ))
  rw [← geoLast_eq (p:=p) (mul_dvd_mul_left 2 hd),← mul_assoc,h1]
  convert! h2 using 1 <;> ring

lemma forty_residue {M k : ℕ} (hM : 2900 ≤ M) (hp : 41 ≤ M.minFac)
    (h3 : ¬3 ∣ M) (hl : 2*M<3*3^(k+1)) (ht : 3^(k+1)<M)
    (he : a (3^k*M)=1) :
    ∃ u : Fin 6, (M+1).choose (3^(k+1)) ≡ stepResidue u.val [MOD 243] := by
  have hg := forty_gap hM hp h3 hl ht he
  have hk : 4 ≤ k+1 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) h.le
    omega
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 4 b] at hb
  let e := M+1-3^(k+1)
  have h1 : e < 6*3^b := by
    have h : 3^(k+1)=3^b*81 := by rw [hb,pow_add];rfl
    unfold e;omega
  have h2 := forty_step (t:=3^(k+1)) (by rw [hb]) h1
  rw [← Nat.choose_symm_add,show 3^(k+1)+e=M+1 from Nat.add_sub_of_le (by omega)] at h2
  exact ⟨⟨_,(Nat.div_lt_iff_lt_mul (by positivity)).mpr h1⟩,h2⟩


lemma forty_data {p r k j : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hj : j ≤ 7) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    (∃ u : Fin 6, (p^r+1).choose (3^(k+1)) ≡ stepResidue u.val [MOD 243]) ∧
    p^(r-1)+1 < 3^(k+1) ∧ ∃ b : ℕ, 3^(k+1)=3^(b+j) ∧ p^(r-3) ≤ 3^b := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hp0 := hp.pos
  have ht := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at ht
  have hsize : 2900 ≤ p^r := le_trans (by decide : 2900 ≤ 41^7)
    ((Nat.pow_le_pow_left hp' 7).trans (Nat.pow_le_pow_right hp0 hr))
  have hu := forty_residue hsize (by rw [hmin];omega)
    (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh)) hl ht he
  have h1 := Nat.mul_le_mul_left (p^(r-1)) hp'
  rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)] at h1
  have h0 := Nat.mul_le_mul_left (p^(r-2)) hp'
  rw [← pow_succ,show r-2+1=r-1 by omega] at h0
  have hpos := pow_pos hp0 (r-1)
  refine ⟨hu,by omega,?_⟩
  have h2 := Nat.mul_le_mul_left (p^(r-3)) hp'
  rw [← pow_succ,show r-3+1=r-2 by omega] at h2
  have hj' := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  have h3' := Nat.mul_le_mul_left (p^(r-3)) hj'
  have ht : p^(r-3)*3^j ≤ 3^(k+1) := by omega
  have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (pow_pos hp0 (r-3))).trans ht)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm j b] at hb
  refine ⟨b,by rw [hb],?_⟩
  rw [hb,pow_add 3 b] at ht
  exact (Nat.mul_le_mul_right_iff (by positivity : 0 < 3^j)).mp ht
theorem forty_top {p k r n w j L W : ℕ} (hp : p.Prime) (hp' : 41 ≤ p)
    (hc : p ≡ 2 [MOD 3]) (hj' : j ≤ 7) (hn3 : 3 ∣ n)
    (hr : r=3^w*n) (hr' : 7 ≤ r) (hn : n=2*L+1)
    (hw : 0 < W) (hw' : 3^j ∣ W) (hd : ∀ i, 0 < i → i ≤ L → i ∣ W)
    (hd' : n ∣ W) (h3 : 3^(j+1) ∣ (W/n)*243)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    ∃ u : Fin 6, 3^(j+1) ∣ sumWeights W L+2*(W/n)*stepResidue u.val := by
  obtain ⟨hu,hp1,b,hb,hs⟩ := forty_data hp hp' hr' hj' hl he
  have hd3 : 3 ∣ r := by rw [hr];exact dvd_mul_of_dvd_right hn3 _
  have h0 := pow_pos (by decide : 0 < 3) w
  have h1 : r=2*3^w*L+3^w := by rw [hr,hn];ring
  have hf := forty_front hp hp' hc hd3 hp1 hb hs hl (by omega) (w:=w) (L:=L) (by omega)
    (by rw [mul_add,mul_one];omega) hw hw' hd
  have hi := inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at hi
  rw [hi.2,neg_mul,mul_assoc (↑(3^(k+1):ℕ):ℤ) ((p:ℤ)^r)] at hf
  have hx : p^(3^w) ≡ 2 [MOD 3] := by
    obtain ⟨i,h⟩ := (show Odd (3^w) from (by decide : Odd 3).pow)
    apply (hc.pow _).trans
    rw [h,pow_succ,pow_mul]
    have h' : 2^2 ≡ 1 [MOD 3] := by decide
    simpa using (h'.pow i).mul_right 2
  have hx' : (p^(3^w))^n=p^r := by rw [← pow_mul,← hr]
  have hg := forty_rear hx (show Odd n from ⟨L,hn⟩) hw hw' hd'
    (show Odd (3^(k+1)) from (by decide : Odd 3).pow)
  rw [hx',Nat.cast_pow p,← pow_mul,← pow_mul,← hr,show 3^w*(2*W)=2*3^w*W by ring] at hg
  have h := stride_cancel (by positivity) hf hg
  rw [← mul_add,Int.modEq_zero_iff_dvd] at h
  have h' : 3^(j+1) ∣ p^r*(sumWeights W L+2*(W/n)*(p^r+1).choose (3^(k+1))) := by exact_mod_cast h
  have hp3 : ¬3 ∣ p := by rw [Nat.ModEq] at hc;omega
  have hdv := (((Nat.prime_three.coprime_iff_not_dvd.mpr hp3).pow_left (j+1)).pow_right r).dvd_of_dvd_mul_left h'
  obtain ⟨u,hu⟩ := hu
  refine ⟨u,?_⟩
  have hstep := Nat.ModEq.of_dvd h3 (hu.mul_left' (c:=W/n))
  have hf' := (hstep.mul_left 2).add_left (sumWeights W L)
  rw [← mul_assoc 2,← mul_assoc 2] at hf'
  exact (hf'.dvd_iff (dvd_refl _)).mp hdv


def tallW51 : ℕ := 26771144400

lemma tall_factor_51 : ∀ l : Fin 26, 0 < l.val → l.val ∣ tallW51 := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma forty_test_51 : ∀ u : Fin 6,
    ¬3^(2+1) ∣ sumWeights tallW51 25 + 2*(tallW51/51)*stepResidue u.val := by
  decide +kernel

theorem forty_51 {p k w : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*51)<3*3^(k+1)) : a (3^k*p^(3^w*51)) ≠ 1 := by
  intro he
  have hr : 7 ≤ 3^w*51 := by have := pow_pos (by decide : 0 < 3) w;omega
  obtain ⟨u,hu⟩ := forty_top (j:=2) (w:=w) (n:=51) (L:=25) hp hp' hc (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_51 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he
  exact forty_test_51 u hu

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma forty_test_1269 : ∀ u : Fin 6,
    ¬3^(5+1) ∣ sumWeights tallW1269 634 + 2*(tallW1269/1269)*stepResidue u.val := by
  decide +kernel

theorem forty_1269 {p k w : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*1269)<3*3^(k+1)) : a (3^k*p^(3^w*1269)) ≠ 1 := by
  intro he
  have hr : 7 ≤ 3^w*1269 := by have := pow_pos (by decide : 0 < 3) w;omega
  obtain ⟨u,hu⟩ := forty_top (j:=5) (w:=w) (n:=1269) (L:=634) hp hp' hc (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_1269 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he
  exact forty_test_1269 u hu

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
lemma forty_test_10773 : ∀ u : Fin 6,
    ¬3^(7+1) ∣ sumWeights tallW10773 5386 + 2*(tallW10773/10773)*stepResidue u.val := by
  decide +kernel

theorem forty_10773 {p k w : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hc : p ≡ 2 [MOD 3])
    (hl : 2*p^(3^w*10773)<3*3^(k+1)) : a (3^k*p^(3^w*10773)) ≠ 1 := by
  intro he
  have hr : 7 ≤ 3^w*10773 := by have := pow_pos (by decide : 0 < 3) w;omega
  obtain ⟨u,hu⟩ := forty_top (j:=7) (w:=w) (n:=10773) (L:=5386) hp hp' hc (by decide)
    (by decide) rfl hr (by decide) (by decide) (by decide)
    (fun i hi hu => tall_factor_10773 ⟨i,by omega⟩ hi)
    (by decide) (by decide) hl he
  exact forty_test_10773 u hu
theorem forty_seven {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=133 ∨ r=141 ∨ r=399 ∨ r=423 ∨ r=1197 ∨ r=3591) := by
  obtain ⟨hc,h⟩ := top_progressions hp (by omega) hr hl he
  refine ⟨hc,?_⟩
  rcases h with h|⟨w,rfl,_⟩|⟨_,w,rfl⟩|⟨w,rfl,_⟩
  · exact .inl h
  · by_cases hw : w<2
    · interval_cases w <;> decide
    have heq : 3^(w+1)*47=3^(w-2)*1269 := by
      rw [show w+1=w-2+3 by omega,pow_add];ring
    rw [heq] at he hl
    exact (forty_1269 hp hp' hc hl he).elim
  · exact (forty_51 hp hp' hc hl he).elim
  by_cases hw : w<4
  · interval_cases w <;> decide
  have heq : 3^w*133=3^(w-4)*10773 := by
    rw [show (10773:ℕ)=3^4*133 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega : 4 ≤ w)]
  rw [heq] at he hl
  exact (forty_10773 hp hp' hc hl he).elim



def fortyTest (p r : ℕ) : Bool :=
  let M := p^r
  let t := 3^(Nat.log 3 M)
  windowTest p r || decide (6*t ≤ 81*(M+1-t))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 30000000 in
lemma check_forty_windows : ∀ i : Fin 43, 41 ≤ 6*i.val+5 →
    let p := 6*i.val+5
    fortyTest p 133 = true ∧ fortyTest p 141 = true ∧ fortyTest p 399 = true ∧
    fortyTest p 423 = true ∧ fortyTest p 1197 = true ∧ fortyTest p 3591 = true := by
  decide +kernel

lemma forty_window_fail {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (ho : Odd r) (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) : fortyTest p r ≠ true := by
  have hu := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at hu
  have hk := Nat.log_eq_of_pow_le_of_lt_pow hu.le
    (show p^r<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  have hsize : 2900 ≤ p^r := le_trans (by decide : 2900 ≤ 41^7)
    ((Nat.pow_le_pow_left hp' 7).trans (Nat.pow_le_pow_right hp.pos hr))
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime (by omega : p^r ≠ 1)
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hg := forty_gap hsize (by omega) (fun h => h3 (Nat.prime_three.dvd_of_dvd_pow h)) hl hu he
  simp [fortyTest,hk,not_le_of_gt hg,odd_window_fail hp (by omega) hr ho hl he]


theorem forty_main {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    6561 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359))) := by
  by_cases hbig : 256 ≤ p
  · exact upper_residues hp hbig hr hl he
  obtain ⟨hc,h⟩ := forty_seven hp hp' hr hl he
  exfalso
  have h2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3=2 := hc
  have hi : 6*(p/6)+5=p := by omega
  let i : Fin 43 := ⟨p/6,by omega⟩
  have hh := check_forty_windows i (by dsimp [i];omega)
  dsimp only [i] at hh
  rw [hi] at hh
  rcases h with rfl|h
  · have hh := (even_restriction (s:=8) hp (by omega) (by decide) he).2.1
    omega
  apply forty_window_fail hp (by omega) hr _ hl he
  · obtain ⟨ha,hb,hc,hd,hf,hh'⟩ := hh
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact hf
    exact hh'
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide


def largeWindowTest (p r : ℕ) : Bool :=
  let M := p^r
  decide (5*p^(r-1) ≤ 2*(M+1-3^(Nat.log 3 M)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
lemma large_check_16 : ∀ i : Fin 729,
    largeWindowTest (19683*i.val+275) 16 = true ∧
    largeWindowTest (19683*i.val+13826) 16 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
lemma large_check_423 : ∀ u : Fin 3, ∀ i : Fin 729,
    let v := u.val*729+i.val
    largeWindowTest (729*v+155) 423 = true ∧
    largeWindowTest (729*v+359) 423 = true := by decide +kernel


lemma large_window_fail {p k r : ℕ} (hp : p.Prime) (hp' : 6561 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) : largeWindowTest p r ≠ true := by
  have h3 : ¬3 ∣ p := fun h => (by omega : p ≠ 3)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  have hM := one_lt_pow₀ hp.one_lt (by omega : r ≠ 0)
  have hmin : (p^r).minFac=p := by
    have h := Nat.minFac_prime hM.ne'
    exact (Nat.prime_dvd_prime_iff_eq h hp).mp (h.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hu := (rough_top hM (fun hh => h3 (Nat.prime_three.dvd_of_dvd_pow hh))
    (by rw [hmin];omega) hl he).2
  have hr' : p^(r-1)*p=p^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  rw [hmin,Nat.div_eq_of_eq_mul_left hp.pos hr'.symm] at hu
  have ht := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at ht
  have hk := Nat.log_eq_of_pow_le_of_lt_pow ht.le
    (show p^r<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
  simp [largeWindowTest,hk,not_le_of_gt hu]

theorem top_limit {p k r : ℕ} (hp : p.Prime) (hp' : 41 ≤ p) (hr : 7 ≤ r)
    (hl : 2*p^r<3*3^(k+1)) (he : a (3^k*p^r)=1) :
    1594323 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359))) := by
  obtain ⟨hbig,h⟩ := forty_main hp hp' hr hl he
  refine ⟨?_,h⟩
  by_contra! hsmall
  apply large_window_fail hp hbig hr hl he
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · have h1 := large_check_16 ⟨p/19683,by omega⟩
    dsimp only at h1
    rcases h with h|h
    · rw [show 19683*(p/19683)+275=p by omega] at h1;exact h1.1
    rw [show 19683*(p/19683)+13826=p by omega] at h1
    exact h1.2
  have h1 := large_check_423 ⟨p/729/729,by omega⟩ ⟨p/729%729,by omega⟩
  dsimp only at h1
  rw [show p/729/729*729+p/729%729=p/729 by omega] at h1
  rcases h with h|h
  · rw [show 729*(p/729)+155=p by omega] at h1
    exact h1.1
  rw [show 729*(p/729)+359=p by omega] at h1
  exact h1.2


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
theorem variable_cubic {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hpq : p < q) (k : ℕ) (ht : t=3^(k+1))
    (h : t*p+1 < q) (he : a (3^k*(p*q))=1) :
    (q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1) := by
  have ht' : 2 < t := by rw [ht,pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp1 := hp.one_lt
  have htp := Nat.le_mul_of_pos_right t hp0
  have hx := semi_variable (k:=k) hp hq hp3 hq3 hpq
  rw [← ht,he,sub_self,G_swap (t*p) q,G_swap t (p*q),G_F hp1 (by nlinarith),
    G_F (by omega : 1 < t*p) h,G_F (by omega : 1 < t) (by nlinarith)] at hx
  have h1 := F_residue (e:=p) hq (dvd_mul_left q t) (by positivity) hp1 hpq.le
  have h2 := F_residue (e:=t*p) hq (dvd_refl q) hq0 (by omega) (by omega)
  have h3 := F_residue (e:=t) hq (dvd_mul_left q p) (by positivity) (by omega) (by omega)
  rw [show F (t*q) p=F q (t*p)+F (p*q) t by omega,Nat.cast_mul] at h1
  rw [Nat.cast_mul] at h2 h3
  have hh := ((h1.mul_right (((t:ℤ)-1)*(t*p-1))).sub
    (h2.mul_right (((t:ℤ)-1)*(p-1)))).sub (h3.mul_right (((p:ℤ)-1)*(t*p-1)))
  apply (mul_dvd_mul_iff_left (by positivity : (q:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hh.dvd using 1
  ring


lemma semi_digit {p u : ℕ} (hp : p.Prime) (ho : Odd p) (hu : Odd u) (n : ℕ) :
    F n (u*p)*((n:ℤ)+1) ≡ (p:ℤ)*(u*↑(((n+1)/p).choose u)) [ZMOD (p:ℤ)^2] := by
  have hl := lucas_plus_one hp ho u (n+1)
  conv_rhs at hl => rw [F,Nat.add_sub_cancel,hu.neg_one_pow,neg_one_mul]
  have h := (hl.mul_left (-(u:ℤ))).mul_left' (c:=(p:ℤ))
  rw [sq,← Nat.cast_one (R:=ℤ),← Nat.cast_add,F_mul_upper (Nat.mul_pos hu.pos hp.pos),Nat.cast_mul]
  convert! h using 1 <;> ring

theorem variable_digit {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : p ≠ 3) (hq3 : q ≠ 3) (hpq : p < q) (k : ℕ) (ht : t=3^(k+1))
    (htp : t < p) (h : t*p+1 < q) (he : a (3^k*(p*q))=1) :
    let J := (t*q+1)/p
    let K := (q+1)/p
    (p:ℤ) ∣ ((t:ℤ)-1)*J*(q+1)-(t-1)*t*↑(K.choose t)*(t*q+1)+q*(t*q+1)*(q+1) := by
  have ht' : 2 < t := by rw [ht,pow_succ'];have := pow_pos (by decide : 0 < 3) k;omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp1 := hp.one_lt
  have htp' := Nat.le_mul_of_pos_right t hp0
  have hx := semi_variable (k:=k) hp hq hp3 hq3 hpq
  rw [← ht,he,sub_self,G_swap (t*p) q,G_swap t (p*q),G_F hp1 (by nlinarith),
    G_F (by omega : 1 < t*p) h,G_F (by omega : 1 < t) (by nlinarith)] at hx
  have ho := hp.odd_of_ne_two (by omega)
  have h1 := semi_digit hp ho (by decide : Odd 1) (t*q)
  rw [one_mul,Nat.choose_one_right,Nat.cast_one,one_mul,Nat.cast_mul,
    show F (t*q) p=F q (t*p)+F (p*q) t by omega] at h1
  have h2 := semi_digit hp ho (show Odd t by rw [ht];exact (by decide : Odd 3).pow) q
  have h3 := F_residue (e:=t) hp (dvd_mul_right p q) (by positivity) (by omega) htp.le
  rw [Nat.cast_mul] at h3
  have hh := ((h1.mul_right (((t:ℤ)-1)*(q+1))).sub
    (h2.mul_right (((t:ℤ)-1)*(t*q+1)))).sub (h3.mul_right (((t:ℤ)*q+1)*(q+1)))
  dsimp only
  apply (mul_dvd_mul_iff_left (by positivity : (p:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hh.dvd using 1
  ring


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
  no_isolated_three : 3^(k+1) ∣ M+1 → (3^(k+1))^2 ≤ M+1
  pure : ∀ p r : ℕ, p.Prime → 0 < r → M=p^r →
    p ≠ 2 ∧ 7 ≤ r ∧ 2*p^3 < 3*3^(k+1) ∧
      (20 ≤ p → ∃ b m : ℕ, r=b+2*m ∧ 2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1))
  two_primes : ∀ p q : ℕ, p.Prime → q.Prime → p < q → M=p*q →
    1 ≤ k ∧ p ≠ 2 ∧ (20 ≤ p → (2*(p*q) < 3*3^(k+1) ∧ 3^(k+1) < p*q) ∨
      (2*3^(k+1)*p < 3*q ∧ 2*q < 3*(3^(k+1)*p)))
  small_left : k=0 → ∀ p r L : ℕ, p.Prime → (L=2 ∨ L=5 ∨ L=7) → M ≠ L*p^r
  large_factor : ∀ p L : ℕ, p.Prime → M=L*p → 2*p < 5*(3^(k+1)*L)
  lucas : ∀ p r L : ℕ, p.Prime → Odd p → L.Coprime p → 0 < r → M=L*p^r →
    (p:ℤ) ∣ reduced (p^r) (3^(k+1)) L
  no_isolated : ∀ p r L : ℕ, p.Prime → p ≠ 2 → L.Coprime p → 0 < r → M=L*p^r →
    p^r ∣ 3^(k+1)*L+1 → (p^r)^2 ≤ 3^(k+1)*L+1
  odd_factor : ∀ p s L : ℕ, p.Prime → 0 < s → M=L*p^(2*s+1) → p ≤ 3^(k+1)*L
  even_factor : ∀ p s L : ℕ, p.Prime → L.Coprime p → 0 < s → M=L*p^(2*s) →
    (∀ f ∈ L.divisors, avoids p s f ∧ avoids p s (3^(k+1)*f)) →
      (p:ℤ) ∣ central (3^(k+1)) L
  even_deep : ∀ p s L : ℕ, p.Prime → 2 ≤ s → M=L*p^(2*s) → 3^(k+1)*L < p →
    (p:ℤ)^2 ∣ central (3^(k+1)) L + p*((↑(3^(k+1) : ℕ) - 1) * ↑(∑ f ∈ L.divisors, f))

  endpoints : ∀ p r L s : ℕ, p.Prime → L.Coprime p → M=L*p^(r+2) →
    0 < s → 2*s ≤ r+3 → (p:ℤ)^s ∣ boundary p (r+2) (3^(k+1)) L
  lifted : ∀ p h i L : ℕ, p.Prime → L.Coprime p → M=L*p^(h+2*i+2) →
    (p:ℤ)^(h+2+i) ∣ (p:ℤ)^i * interior p h (3^(k+1)) L + boundary p (h+2*i+2) (3^(k+1)) L
  simple_factor : ∀ p L : ℕ, p.Prime → Odd p → L.Coprime p → M=L*p →
    (p:ℤ)^2 ∣ combined p (3^(k+1)) L
  paired_signs : ∀ f g D l : ℕ, 1 < f → 0 < g → f*g=M →
    min (3^(k+1)*g) f=D → 3^(k+1)*M=D*l → 3 ≤ D → 3*D ≤ 2*l →
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧ G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x
  three_digits : (3:ℤ)^(k+2) ∣ threeDigit k M
  odd_composite : k=0 → ∀ p L s : ℕ, p.Prime → 1 < L → L < p → Odd L →
    M=L*p^(2*s+1) → s=0 ∧ 3*L < p
  even_class : ∀ p s : ℕ, p.Prime → 0 < s → M=p^(2*s) →
    8 ≤ s ∧ 16389 ≤ p ∧ Odd (k+1) ∧ orderOf (3:ZMod p)=k+1 ∧ k+1 ∣ p-1 ∧
    p^s ∣ 3^(p-1)-1 ∧ ∃ b m : ℕ, 2*s=b+2*m ∧ s+5 ≤ b ∧
      2*3^(k+1)<3*p^b ∧ 2*p^b<3*3^(k+1)
  larger_power_factor : ∀ p q r : ℕ, p.Prime → q.Prime → q < p → 2 ≤ r → M=q*p^r →
    2 ≤ k ∧ (Even r → 2*q < 3*3^(k+1)) ∧ (Odd r → p < 8*3^(k+1))
  sigma_factor : ∀ p L s : ℕ, p.Prime → 1 < L → L < p → Odd L → 0 < s →
    M=L*p^(2*s+1) → 8*3^(k+1)*(L/L.minFac) ≤ p →
    2*(3^(k+1)*L) < 3*p ∧ 2*p ∣ (3^(k+1)-1)*(∑ f ∈ L.divisors, f)+2
  middle_factor : ∀ p L s : ℕ, p.Prime → 1 < L → Odd L → L < p → M=L*p^(2*s+1) →
    (p < 3^(k+1)*L ∧ L.minFac ≤ 3^(k+1)) ∨
    (s=0 ∧ 3^(k+1)*L < p ∧ 3^(k+1) < L.minFac ∧
      (256 ≤ 3^(k+1) → 2*L < p+1-3^(k+1)*L ∧ 2*(p+1-3^(k+1)*L)<5*L))
  large_even : ∀ p L : ℕ, p.Prime → Even L → M=L*p → 3^(k+1)*L<p →
    ¬4 ∣ L ∧ 2*(3^(k+1)*L)<p
  high_rough : 256 ≤ M.minFac → 2*M < 3*3^(k+1) →
    2*(M/M.minFac) < M+1-3^(k+1) ∧ 2*(M+1-3^(k+1))<5*(M/M.minFac)
  separated : ∀ f g u v D T Q : ℕ, Odd M → f*g=M → u*v=M →
    ((3^(k+1)*g=D ∧ f=T) ∨ (3^(k+1)*g=T ∧ f=D)) → min (3^(k+1)*v) u=Q →
    256 ≤ Q → 9*Q ≤ T → 256*Q ≤ D → T < D →
    (∀ x y : ℕ, x*y=M → x ≠ f → x ≠ u → min (3^(k+1)*y) x < Q) →
    2*D < 3*T ∧ 2*(D+1-T) < 5*Q ∧ (D ≤ 2*Q^2 → 2*Q < D+1-T)
  two_prime_gap : ∀ p q : ℕ, p.Prime → q.Prime → p < q → 256 ≤ p → 256 ≤ 3^(k+1) →
    M=p*q → let t := 3^(k+1)
    (t<p ∧ t*p<q ∧ 2*p < q+1-t*p ∧ 2*(q+1-t*p)<5*p) ∨
    (p<t ∧ t<q ∧ 2*t < t*p+1-q ∧ 2*(t*p+1-q)<5*t) ∨
    (q<t ∧ 2*q < p*q+1-t ∧ 2*(p*q+1-t)<5*q)
  short_odd : ∀ p : ℕ, p.Prime → M=p^5 ∨ M=p^7 → 3*3^(k+1) ≤ 2*M
  pure_size : ∀ p b m : ℕ, p.Prime → 256 ≤ p → 3 ≤ b → 0 < m →
    2*p^b < 3*3^(k+1) → 2*3^(k+1) < 3*p^b → M=p^(b+2*m) →
    let t := 3^(k+1)
    (t+2*p^(b-1)<p^b ∧ 2*p^b<2*t+5*p^(b-1)) ∨
    (p^b+2*p^(b-1)+3*p^(b-2) < t ∧ t < p^b+3*p^(b-1))
  near_cube : ∀ p s : ℕ, p.Prime → 256 ≤ p → 2 ≤ s →
    2*p^3 < 3*3^(k+1) → 2*3^(k+1) < 3*p^3 → M=p^(2*s+1) →
    let t := 3^(k+1)
    (p-1)^3<t ∧ t+2*p^2<p^3 ∧ 2*p^3<2*t+5*p^2 ∧ p ≡ 2 [MOD 3] ∧
      p-1 ∣ t+1 ∧ ¬3 ∣ k+1 ∧ p ∣ t+t/p
  grouped : k=0 → ∀ p q b r : ℕ, p.Prime → q.Prime → 5 ≤ q → 0 < b → 2 ≤ r →
    q^b < p → M ≠ q^b*p^r
  grouped_square : ∀ p q i s : ℕ, p.Prime → q.Prime → 0 < i → q^(2*i)<p →
    M=q^(2*i)*p^(2*s) → q ≤ 3^(k+1)
  middle : Odd M → ∀ p q : ℕ, p*q=M → 1 < p → p ≤ q →
    (∀ x : ℕ, x ∣ M → x < q → x ≤ p) →
    let t := 3^(k+1)
    (k=0 → q < 8*p ∧ (1152 ≤ p → q < 6*p ∧ ∃ x : ℕ, x ∣ M ∧ x<p ∧ p < 1152*x) ∧
      (6912 ≤ M.minFac → ¬p.Prime ∧ ¬q.Prime)) ∧
    (1 ≤ k → 2*q < 3*(t*p) ∧ (t*p < q ∨ ∃ x : ℕ, x ∣ M ∧ x<p ∧ p ≤ t*x)) ∧
    (1 ≤ k → 2*t^2 ≤ M.minFac → p.Prime ∨ q.Prime →
       t*p < q ∧ (256 ≤ t → 2*p < q+1-t*p ∧ 2*(q+1-t*p) < 5*p))
  triple : k=0 → ∀ u v w : ℕ, u.Prime → v.Prime → w.Prime →
    6912 ≤ u → 6912 ≤ v → 6912 ≤ w → M ≠ u*v*w
  odd_length : Odd M → ∀ A B s : ℕ, 0 < A → 0 < B →
    (∀ x : ℕ, x.Prime → x ∣ M → A ≤ x ∧ x ≤ B) → M.primeFactorsList.length = 2*s+1 →
    (k=0 ∧ A^(s+1) < 8*B^s) ∨ (1 ≤ k ∧ 2*A^(s+1) < 3*(3^(k+1)*B^s))
  seventh : ∀ p : ℕ, p.Prime → M=p^7 → p ≡ 2 [MOD 3] ∧ 256 ≤ p ∧
    (2*3^(k+1)<3*p^3 ∨ (2*3^(k+1)<3*p^5 ∧ 2*p^5<3*3^(k+1)))
  central_bounds : ∀ p q : ℕ, p*q=M → 0 < p →
    (∀ x : ℕ, x ∣ M → x < q → x ≤ p) →
    let t := 3^(k+1)
    2*q < 5*(t*p) ∧ (4 ∣ M → q < t*p) ∧ (1 ≤ k → 4 ∣ M → 8*q < 5*(t*p)) ∧
      (1 ≤ k → 8 ∣ M → 4*q < t*p)
  central_even : ∀ d R : ℕ, 2*d*R=M → 5 ≤ d → 3^(k+1)*(2*d)<R →
    (∀ x : ℕ, x ∣ M → x < R → x ≤ 2*d) →
    (∀ x : ℕ, x ∣ M → x < 2*d → x=d ∨ 2*x ≤ d) →
    Odd d ∧ 2*(3^(k+1)*(2*d)) < R ∧ 2*R < 5*(3^(k+1)*(2*d))
  twice_gap : ∀ d : ℕ, M=2*d → 1 < d → 384 ≤ d.minFac →
    3^(k+1) < d ∧ d.minFac*3^(k+1)<384*d
  double_gap : ∀ d R : ℕ, M=2*d*R → 384 ≤ 3^(k+1) → 5 ≤ d → 3^(k+1)*(2*d)<R →
    (∀ x : ℕ, x ∣ M → x < R → x ≤ 2*d) →
      ∃ x : ℕ, x ∣ M ∧ x < 2*d ∧ x ≠ d ∧ d < 192*x
  double_prime : ∀ d p : ℕ, M=2*d*p → p.Prime → 1 < d → 384 ≤ d.minFac →
    384 ≤ 3^(k+1) → p ≤ 3^(k+1)*(2*d)
  dyadic : 8 ∣ M → 8*3^(k+1) < M ∧ (16 ∣ M → 16*3^(k+1) < M)
  harmonic : ∀ p r : ℕ, p.Prime → 41 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    (p ≡ 1 [MOD 3] ∧ r=23) ∨ (p ≡ 2 [MOD 3] ∧
      (r=16 ∨ r=46 ∨ r=17 ∨ ∃ w : ℕ, r=3^w*47 ∨ r=3^w*51 ∨ r=3^w*133))
  period_one : ∀ p b m w : ℕ, p.Prime → 256 ≤ p → p ≡ 1 [MOD 3] → 3 ≤ b →
    M=p^(b+2*m) → 2*p^b < 3*3^(k+1) → 2*3^(k+1) < 3*p^b → 3^w < b →
    2*3^w < b+m ∨ (b+m=2*3^w ∧ p^b ≤ 3^(k+1) ∧ m ≠ 1)
  tight_pair : closePair (3^(k+1)) M ∨ densePair (3^(k+1)) M
  tight_cross : Odd M → closePair (3^(k+1)) M ∨ crossNine (3^(k+1)) M
  balanced : Odd M → ∀ A B n : ℕ, 18 ≤ A → A ≤ B →
    (∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B) → M.primeFactorsList.length=n →
    B^(n/2) ≤ 2*A^(n/2) → A^(2-n%2) < 3*3^(k+1)
  rough_length : Odd M → ∀ A B s : ℕ, 0 < A → A ≤ B →
    (∀ q : ℕ, q.Prime → q ∣ M → A ≤ q ∧ q ≤ B) → M.primeFactorsList.length ≤ 2*s+2 →
    9*B^s ≤ A^(s+1) → ∃ i j : ℕ, i+j=M.primeFactorsList.length ∧
      2*A^i < 3*(3^(k+1)*B^j) ∧ 2*(3^(k+1)*A^j) < 3*B^i
  all_lengths : ∀ L R A B : ℕ, L*R=M → (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) →
    ∃ i j : ℕ, i+j=L.primeFactorsList.length ∧ A^i < 9*3^(k+1)*R*B^j ∧
      3^(k+1)*A^j < 9*R*B^i
  all_odd_lengths : ∀ L R A B s : ℕ, L*R=M → 0 < A → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*s+1 →
    A^(s+1) < 9*3^(k+1)*R*B^s
  block_neg : ∀ L r A B s : ℕ, M=L*2^(r+1) → Odd L → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*(s+1) →
    5*B^(s+1) ≤ 3^(k+1)*A^(s+1)*2^r → B^(s+1)*2^(r+1) < 4*(3^(k+1)*A^(s+1)) →
    A^(s+1) < 2*(2^(r+1)*(3^(k+1)*B^s))+2
  block_pos : k=0 → ∀ L A B s : ℕ, M=L*2 → Odd L → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*(s+1) →
    15 ≤ A^(s+1) → 3*B^(s+1) ≤ 4*A^(s+1) → A^(s+1) < 12*B^s+2
  dyad_prime : k=0 → ∀ p r : ℕ, p.Prime → M=p*2^r → 2^r < 24*p
  dyad_near : ∀ L r : ℕ, M=L*2^r → Odd L → 128*(3^(k+1)*L) ≤ 2^r →
    11520000 ≤ 3^(k+1)*M → nearDyad (3^(k+1)) L
  finite_bounds : ∀ p L r : ℕ, p.Prime → 0 < r → M=L*p^r →
    p < primeLimit (3^(k+1)) L ∧ r < exponentLimit p (3^(k+1)) L
  scale_window : ∀ b D R x y : ℕ, M=R*D^2 → x*y=R → b+3 ≤ x*D →
    9*x ≤ 3^(k+1)*y → commonScale (3^(k+1)) M b D → D ≤ rateLimit (3^(k+1)*R) R
  top_classes : ∀ p r : ℕ, p.Prime → 41 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ (∃ w, r=3^(w+1)*47 ∧ (729 ≤ p → w<2)) ∨
      (p<256 ∧ ∃ w, r=3^w*51) ∨ ∃ w, r=3^w*133 ∧ (6561 ≤ p → w<4))
  top_two : ∀ p r : ℕ, p.Prime → 6561 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    p ≡ 2 [MOD 3] ∧ (r=16 ∨ r=423)
  top_limit_bound : ∀ p r : ℕ, p.Prime → 41 ≤ p → 7 ≤ r → M=p^r → 2*M<3*3^(k+1) →
    1594323 ≤ p ∧ ((r=16 ∧ (p%19683=275 ∨ p%19683=13826)) ∨
      (r=423 ∧ (p%729=155 ∨ p%729=359)))
  far_two : ∀ p q t : ℕ, p.Prime → q.Prime → p < q → M=p*q → t=3^(k+1) → t*p+1 < q →
    ((q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1)) ∧
    (t < p → (p:ℤ) ∣ ((t:ℤ)-1)*↑((t*q+1)/p : ℕ)*(q+1)-
      (t-1)*t*↑(((q+1)/p).choose t)*(t*q+1)+q*(t*q+1)*(q+1))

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
    fun hd => rough_window hM h3 hd he,?_,proper_required h3 he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · intro hd
    by_contra! hh
    have h := isolated_three hM0 h3 hd hh
    rw [he] at h
    exact (by decide : ¬ (1:ℤ) ≡ 0 [ZMOD 3]) h
  · intro p r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_pow_self _ hr.ne'
    rw [hx] at he
    have hr3 : 7 ≤ r := by
      by_contra! h
      interval_cases r
      · rw [pow_one] at he;exact prime_cofactor hp hp3 k he
      · exact cofactor_prime_square hp hp3 k he
      · exact cofactor_cube hp hp3 k he
      · exact cofactor_fourth hp hp3 k he
      · exact cofactor_fifth hp hp3 k he
      exact cofactor_sixth hp hp3 k he
    exact ⟨fun h => cofactor_power_two k (r-1) (by rwa [Nat.sub_add_cancel hr,← h]),
      hr3,lt_of_not_ge fun h => cofactor_cubic hp hp3 hr h he,
      fun h => (pure_window hp h (by omega : 3 ≤ r) he).2⟩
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
  · intro p r L hp hp2 hc hr hx hd
    by_contra! h
    have hh := isolated_prime hp hp2 hc (pos hx) (by rwa [← hx]) hr hd h
    rw [← hx,he,Int.modEq_iff_dvd,show (2:ℤ)-1=1 by norm_num] at hh
    exact hp.not_dvd_one (by exact_mod_cast hh)
  · intro p s L hp hs hx
    exact le_of_not_gt fun h => odd_large_prime hp hs (pos hx) (cop hx) h (by rwa [← hx])
  · intro p s L hp hc hs hx hv
    exact even_general hp hc (pos hx) (by rwa [← hx]) hs hv (by rwa [← hx])
  · intro p s L hp hs hx hh
    exact deep_obstruction hp hs (pos hx) (cop hx) hh (by rwa [← hx])

  · intro p r L s hp hc hx hs hr
    exact endpoint_half hp hc (pos hx) (by rwa [← hx]) hs hr (by rwa [← hx])
  · intro p h i L hp hc hx
    exact boundary_obstruction hp hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro p L hp ho hc hx
    exact combined_obstruction hp ho hc (pos hx) (by rwa [← hx]) (by rwa [← hx])
  · intro f g D l hf hg heq hd hp hd3 hl
    exact opposition h3 he hf hg heq hd hp hd3 hl
  · exact threeDigit_obstruction hM0 h3 he
  · intro hk p L s hp hL hl ho hx
    have hc := cop hx
    rw [hk,pow_zero,one_mul,hx] at he
    refine ⟨Classical.byContradiction fun h => odd_factor_all hp hL ho hc hl (by omega : 0 < s) he,?_⟩
    rcases lt_trichotomy p (3*L) with h|h|h
    · exact (odd_factor_close hp hL ho hc hl h s he).elim
    · have := hp.eq_one_or_self_of_dvd L (by rw [h];exact dvd_mul_left _ _)
      omega
    exact h
  · intro p s hp hs hx
    have hp3 : p ≠ 3 := by intro h;apply h3;rw [hx,h];exact dvd_pow_self _ (by omega)
    rw [hx] at he
    obtain ⟨hs6,hp',hh⟩ := even_refined_four hp hp3 hs he
    obtain ⟨h1,h2,h3',h4⟩ := even_order hp hp3 hs he
    have hs7 : 7 ≤ s := by
      by_contra! h
      rw [show s=6 by omega] at he
      exact cofactor_twelfth hp hp3 k he
    have hs8 : 8 ≤ s := by
      by_contra! h
      rw [show s=7 by omega] at he
      exact cofactor_fourteenth hp hp3 k he
    exact ⟨hs8,hp',h1,h2,h3',h4,hh⟩
  · intro p q r hp hq hqp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hq3 : q ≠ 3 := fun h => cop hx (by rw [h])
    rw [hx] at he
    have hk : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · exact larger_power hp hq hp3 hq3 hqp r (by simpa using he)
      exact nine_larger_power hp hq hp3 hq3 hqp hr he
    have ht : 8 ≤ 3^(k+1) := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ k+1)
      omega
    refine ⟨hk,?_,?_⟩
    · rintro ⟨s,hs⟩
      exact lt_of_not_ge fun h => mixed_even_gap hp hq hqp ht h s (by rwa [two_mul,← hs])
    · rintro ⟨s,hs⟩
      rw [hs] at he
      by_contra! h
      by_cases h2 : q=2
      · subst q
        exact odd_large_prime hp (by omega : 0 < s) (by decide : 0 < 2) (by decide) (by omega) he
      have h5 : 5 ≤ q := by have := hq.two_le;obtain ⟨w,hw⟩ := hq.odd_of_ne_two h2;omega
      exact mixed_odd_large hp hq h5 hqp h (by omega) he
  · intro p L s hp hL hl ho hs hx ht
    exact sigma_restriction hp hs hL hl ho (cop hx) ht (by rwa [← hx])
  · intro p L s hp hL ho hl hx
    have hc := cop hx
    rw [hx] at he
    rcases lt_trichotomy p (3^(k+1)*L) with h|h|h
    · exact Or.inl ⟨h,middle_odd_factor hp hL ho hc hl h he⟩
    · have := hp.eq_one_or_self_of_dvd L (by rw [h];exact dvd_mul_left _ _)
      omega
    right
    have hs : s=0 := Classical.byContradiction fun hn =>
      odd_large_prime hp (by omega : 0 < s) (by omega) hc h he
    subst s
    rw [show 2*0+1=1 by decide,pow_one] at he
    exact ⟨rfl,h,larger_minFac hp hL ho hc h he,fun ht => large_factor_window hp hL ho hc ht h he⟩
  · intro p L hp heven hx hu
    have h4 := fun h => large_even_four hp (pos hx) h (by rwa [← hx]) hu (by rwa [← hx])
    refine ⟨h4,?_⟩
    obtain ⟨d,hd⟩ := even_iff_two_dvd.mp heven
    subst L
    have hc := cop hx
    have h5 : 5 ≤ p := by
      have ht : 3 ≤ 3^(k+1) := Nat.le_of_dvd (by positivity) ht3
      have := pos hx
      have hh := Nat.mul_le_mul_right (2*d) ht
      omega
    by_cases hd : d=1
    · rw [hd,mul_one] at hx
      exact (cofactor_twice_prime hp h5 k (by rwa [← hx])).elim
    have hd5 : 5 ≤ d := by
      have hh : ¬ 2 ∣ d := fun h => h4 (mul_dvd_mul_left 2 h)
      have := pos hx
      omega
    exact lt_of_not_ge fun h => large_even_twice hp hd5 (by rwa [← hx]) hu h (by rwa [← hx])
  · intro hd hl
    exact rough_top hM h3 hd hl he
  · intro f g u v D T Q ho hf hu hc huq hq ht hd hdt hs
    exact separated_window ho h3 hf hu hc huq hq ht hd hdt hs he
  · intro p q hp hq hpq hp' ht hx
    exact semiprime_tight hp hq hpq hp' ht (by rwa [← hx])
  · intro p hp hx
    by_contra! h
    rcases hx with hx|hx <;> rw [hx] at he h h3
    · exact cofactor_fifth_top hp (by intro e;rw [e] at h3;exact h3 (by decide)) h he
    exact cofactor_seventh_top hp (by intro e;rw [e] at h3;exact h3 (by decide)) h he
  · intro p b m hp hp' hb hm hl hu hx
    exact pure_band hp hp' hb hm hl hu (by rwa [← hx])
  · intro p s hp hp' hs hl hu hx
    exact odd_near_three hp hp' hs hl hu (by rwa [← hx])
  · intro hk p q b r hp hq h5 hb hr hl hx
    rw [hk,pow_zero,one_mul,hx] at he
    exact separated_powers hp hq h5 hb hr hl he
  · intro p q i s hp hq hi hl hx
    rw [hx] at he
    exact le_of_not_gt fun ht => group_square hp hq hl hi ht he
  · intro ho p q hpq hp hl hadj
    rw [← hpq] at he h3 ho hadj ⊢
    refine ⟨?_,fun hk => central_near ho h3 hp hl hk hadj he,?_⟩
    · intro hk
      have hq := ((central_wide ho h3 hp hadj he).resolve_right (by omega)).2
      rw [hk,pow_zero,one_mul] at he
      exact ⟨hq,fun h => middle_force ho h3 h hl hadj he,fun h => middle_rough h hp hl hadj he⟩
    intro hk hd h
    have hh := central_separated hp hl hadj h hk hd he
    exact ⟨hh.1,hh.2.2⟩
  · intro hk u v w hu hv hw hu' hv' hw' hx
    rw [hk,pow_zero,one_mul,hx] at he
    exact rough_triple hu hv hw hu' hv' hw' he
  · intro ho A B s hA hB hh hlen
    exact odd_length_bound hM ho h3 hA hB hh hlen he
  · intro p hp hx
    have hp3 : p ≠ 3 := by intro h;apply h3;rw [hx,h];decide
    rw [hx] at he
    exact ⟨seventh_class hp hp3 he,seventh_restriction hp hp3 he⟩
  · intro p q hpq hp hadj
    rw [← hpq] at he h3 hadj ⊢
    exact ⟨central_ratio h3 hp hadj he,fun h => central_four h3 hp hadj h he,
      fun hk h => central_four_tight h3 hp hk hadj h he,
      fun hk h => central_eight_tight h3 hp hk hadj h he⟩
  · intro d R hx hd hl hadj hprev
    rw [← hx] at he h3 hadj hprev
    exact central_even_window h3 hd hl hadj hprev he
  · rintro d rfl hd hf
    exact twice_rough hd hf h3 he
  · rintro d R rfl hk hd hl hadj
    by_contra! h
    exact central_double h3 hk hd hl hadj
      (fun x hx hu => or_iff_not_imp_left.mpr (h x hx hu)) he
  · rintro d p rfl hp hd hf hk
    exact le_of_not_gt fun hl => central_double_prime hp hd hf hk h3 hl he
  · intro hd
    have hl : 1000 < 3^k*M := by
      by_contra! hu
      exact not_power_three hM h3 ((checked_prefix (by positivity) hu).mp he)
    exact ⟨lt_of_not_ge fun h => (high_dyadic h3 hl hd (by omega) (.inr h)).ne he,
      fun h16 => lt_of_not_ge fun h => (high_dyadic h3 hl hd h (.inl h16)).ne he⟩
  · rintro p r hp hp' hr rfl hl
    exact top_pattern hp hp' hr hl he
  · rintro p b m w hp hp' hc hb rfl hl hu hj
    by_contra! hn
    exact one_period_band hp hp' hc hb hl hu hj (by omega) (by omega) he
  · have h2 : M ≠ 2 := by intro h;exact hnp (h.symm ▸ Nat.prime_two)
    exact any_dense (by omega) h3 he
  · exact fun ho => odd_nine hM ho h3 he
  · exact fun ho _ _ _ hA hB h hn hc => balanced_length hM ho h3 hA hB h hn hc he
  · exact fun ho _ _ _ hA hB h hn hg => length_window hM ho h3 hA hB h hn hg he
  · exact fun _ _ _ _ hm h => any_length_window hM h3 hm h he
  · exact fun _ _ _ _ _ hm ha hb h hn => odd_any_length hM h3 hm ha hb h hn he
  · rintro L r A B s rfl ho hB h hn hl hu
    exact lt_of_not_ge fun hg => chain_length_neg ho h3 hB h hn hg hl hu he
  · rintro rfl L A B s rfl ho hB h hn ha hl
    exact lt_of_not_ge fun hg => chain_length_pos ho h3 hB h hn hg ha hl (by simpa using he)
  · rintro rfl p r hp rfl
    exact lt_of_not_ge fun h => prime_dyad hp h (by simpa using he)
  · rintro L r rfl ho hb hs
    exact chain_near ho (fun hd => h3 (dvd_mul_of_dvd_left hd _)) hb hs he
  · intro p L r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ hr.ne') _
    exact factor_limits hp hp3 (cop hx) hr (by rwa [← hx])
  · rintro b D R x y rfl hxy hx hy hc
    exact le_of_not_gt fun hd => scale_criterion h3 hd hxy hx hy hc he
  · rintro p r hp hp' hr rfl hl
    exact top_progressions hp hp' hr hl he
  · rintro p r hp hp' hr rfl hl
    exact top_pair hp hp' hr hl he
  · rintro p r hp hp' hr rfl hl
    exact top_limit hp hp' hr hl he
  · rintro p q t hp hq hpq rfl ht hh
    have hp3 : p ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_right _ _)
    have hq3 : q ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_left _ _)
    exact ⟨variable_cubic hp hq hp3 hq3 hpq k ht hh he,
      fun htp => variable_digit hp hq hp3 hq3 hpq k ht htp hh he⟩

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
