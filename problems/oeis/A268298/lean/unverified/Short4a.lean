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


def reducedG (q u v : ℕ) : ℤ :=
  (if q ∣ v-1 then F u ((v-1)/q+1) else 0) -
    (if q ∣ v+1 then F ((v+1)/q-1) u else 0) - (if v=1 then 1 else 0)

def reduced (q t L : ℕ) : ℤ :=
  ∑ z ∈ L.divisorsAntidiagonal,
    (reducedG q (t*z.2) z.1 - reducedG q z.1 (t*z.2))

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


lemma prime_anti {L : ℕ} (hp : L.Prime) (H : ℕ → ℕ → ℤ) :
    (∑ z ∈ L.divisorsAntidiagonal, H z.1 z.2) = H 1 L + H L 1 := by
  have h1 := hp.ne_one
  rw [Nat.sum_divisorsAntidiagonal H, hp.divisors]
  simp [h1.symm,Nat.div_self hp.pos]

def inverseRepr (p d : ℕ) : ℤ := (↑((d : ZMod p)⁻¹).val : ℤ)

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

lemma lucas_plus_power {p : ℕ} (hp : p.Prime) (ho : Odd p) (u v r : ℕ) :
    F v (u*p^r+1) ≡ F (v/p^r) (u+1) [ZMOD (p:ℤ)] := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← mul_assoc]
    refine (lucas_plus_one hp ho _ _).trans ?_
    simpa only [Nat.div_div_eq_div_mul,mul_comm p (p^r)] using ih (v/p)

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

lemma inner_prime_sum {q : ℕ} (hq : q.Prime) (t p r : ℕ) :
    interior p r t q = inner p r (t*q) 1 + inner p r t q := by
  rw [interior,prime_anti hq (fun f g => inner p r (t*g) f),mul_one]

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


def tableMod (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def avoidsBlock (D x : ℕ) : ℝ := if D.Coprime x then 1 else 0

lemma tableMod_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) : 0 < tableMod S :=
  Finset.prod_pos (fun p hp => (hs p hp).pos)

lemma tableMod_coprime (S : Finset ℕ) (x : ℕ) :
    (tableMod S).Coprime x ↔ ∀ p ∈ S, Nat.Coprime p x := by
  induction S using Finset.induction_on with
  | empty => simp [tableMod]
  | @insert p S hp ih =>
    rw [tableMod,prod_insert hp,Nat.coprime_mul_iff_left,← tableMod,ih]
    simp

lemma tableMod_avoid (S : Finset ℕ) (x : ℕ) :
    ∏ p ∈ S, avoidsBlock p x = avoidsBlock (tableMod S) x := by
  simp only [avoidsBlock,prod_boole,tableMod_coprime]

lemma tableMod_totient {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (↑(tableMod S).totient:ℝ) = (tableMod S:ℝ) * ∏ p ∈ S, (1-1/(p:ℝ)) := by
  induction S using Finset.induction_on with
  | empty => simp [tableMod]
  | @insert p S hp ih =>
    have h1 := hs p (mem_insert_self _ _)
    have h2 : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hc : Nat.Coprime p (tableMod S) := by
      apply Nat.Coprime.symm
      rw [tableMod_coprime]
      exact fun q hq => (Nat.coprime_primes (h2 q hq) h1).mpr (by rintro rfl;contradiction)
    rw [show tableMod (insert p S)=p*tableMod S from prod_insert hp,Nat.totient_mul hc,
      Nat.cast_mul,Nat.cast_mul,ih h2,Nat.totient_prime h1,Nat.cast_sub h1.pos,
      Nat.cast_one,prod_insert hp]
    have h3 : (p:ℝ) ≠ 0 := by exact_mod_cast h1.ne_zero
    field_simp

lemma avoidsBlock_sum (D j : ℕ) :
    ∑ x ∈ range (j*D), avoidsBlock D x = (j:ℝ)*D.totient := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    simp only [avoidsBlock,add_comm (j*D),Nat.coprime_add_mul_right_right,
      sum_boole,Nat.totient_eq_card_coprime]

lemma tableMod_mean {S : Finset ℕ} {B : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : tableMod S ∣ B) :
    ∑ x ∈ range B, ∏ p ∈ S, avoidsBlock p x = (B:ℝ)*∏ p ∈ S, (1-1/(p:ℝ)) := by
  obtain ⟨j,rfl⟩ := hd
  simp_rw [tableMod_avoid]
  rw [mul_comm (tableMod S),avoidsBlock_sum,tableMod_totient hs,Nat.cast_mul,mul_assoc]


lemma avoidsBlock_mul (p x y : ℕ) :
    avoidsBlock p (x*y) = avoidsBlock p x * avoidsBlock p y := by
  simp only [avoidsBlock,Nat.coprime_mul_iff_right]
  split_ifs <;> first | rfl | norm_num <;> tauto

lemma tableMod_pair {S : Finset ℕ} {B : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : tableMod S ∣ B) :
    ∑ z ∈ range B ×ˢ range B, ∏ p ∈ S, avoidsBlock p (z.1*z.2) =
      (B:ℝ)^2*∏ p ∈ S, (1-1/(p:ℝ))^2 := by
  rw [sum_product]
  simp_rw [avoidsBlock_mul,prod_mul_distrib,← mul_sum,← sum_mul]
  rw [tableMod_mean hs hd,← sq,mul_pow,prod_pow]

def tableWeight (S : Finset ℕ) (c : ℝ) (n : ℕ) :=
  ∏ p ∈ S, ((1-c)*avoidsBlock p n+c)

lemma tableWeight_mean {α : Type*} {S : Finset ℕ} {U : Finset α}
    (f : α → ℕ) (c L : ℝ) (g : ℕ → ℝ)
    (h : ∀ T ⊆ S, ∑ i ∈ U, ∏ p ∈ T, avoidsBlock p (f i) = L*∏ p ∈ T, g p) :
    ∑ i ∈ U, tableWeight S c (f i) = L*∏ p ∈ S, ((1-c)*g p+c) := by
  simp only [tableWeight,prod_add,prod_mul_distrib]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,← mul_sum,h T (mem_powerset.mp hT)]
  ring

lemma tableWeight_pos (S : Finset ℕ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    0 < tableWeight S c n := by
  apply prod_pos
  intro i _
  rw [avoidsBlock]
  split <;> linarith

lemma tableWeight_inv (S : Finset ℕ) {c : ℝ} (n : ℕ) :
    (tableWeight S c n)⁻¹ = tableWeight S c⁻¹ n := by
  rw [tableWeight,← prod_inv_distrib,tableWeight]
  apply prod_congr rfl
  intro i _
  rw [avoidsBlock]
  split
  · rw [mul_one,mul_one,sub_add_cancel,sub_add_cancel,inv_one]
  simp


lemma weighted_card (U : Finset ℕ) (W : ℕ → ℝ) (hw : ∀ n, 0 < W n) :
    (U.card:ℝ)^2 ≤ (∑ n ∈ U, W n)*(∑ n ∈ U, (W n)⁻¹) := by
  have h := sum_mul_sq_le_sq_mul_sq U (fun i => Real.sqrt (W i))
    (fun i => Real.sqrt (W i)⁻¹)
  have h1 (i : ℕ) : Real.sqrt (W i) * Real.sqrt (W i)⁻¹ = 1 := by
    rw [Real.sqrt_inv,mul_inv_cancel₀ (Real.sqrt_pos.2 (hw i)).ne']
  simp only [h1,Real.sq_sqrt (hw _).le,Real.sq_sqrt (inv_nonneg.mpr (hw _).le),
    sum_const,nsmul_eq_mul,mul_one] at h
  exact h

lemma weighted_image {α : Type*} (U : Finset α) (f : α → ℕ) (W : ℕ → ℝ) (hw : ∀ n, 0 ≤ W n) :
    ∑ n ∈ U.image f, W n ≤ ∑ i ∈ U, W (f i) := by
  rw [← sum_fiberwise_of_maps_to (g:=f) (t:=U.image f) (fun i hi => mem_image_of_mem f hi)]
  apply sum_le_sum
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
  exact single_le_sum (f:=fun x => W (f x)) (fun j _ => hw (f j)) (mem_filter.mpr ⟨hi,rfl⟩)

def tableEntries (B : ℕ) := (range B ×ˢ range B).image (fun z => z.1*z.2)

lemma tableEntries_sub (B : ℕ) : tableEntries B ⊆ range (B^2) := by
  intro n hn
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hn
  obtain ⟨hx,hy⟩ := mem_product.mp h
  rw [sq]
  exact mem_range.mpr (Nat.mul_lt_mul_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy))

lemma tableEntries_weighted (B : ℕ) (W : ℕ → ℝ) (hw : ∀ n, 0 < W n) :
    ((tableEntries B).card:ℝ)^2 ≤
      (∑ n ∈ range (B^2), W n) * (∑ z ∈ range B ×ˢ range B, (W (z.1*z.2))⁻¹) := by
  apply (weighted_card _ _ hw).trans
  apply mul_le_mul
  · exact sum_le_sum_of_subset_of_nonneg (tableEntries_sub B) (fun x _ _ => (hw x).le)
  · exact weighted_image _ _ (fun n => (W n)⁻¹) (fun n => inv_nonneg.mpr (hw n).le)
  · exact sum_nonneg (fun n _ => inv_nonneg.mpr (hw n).le)
  exact sum_nonneg (fun n _ => (hw n).le)


noncomputable def tableLoss (p : ℕ) : ℝ :=
  ((1-3/2)*(1-1/(p:ℝ))+3/2)*((1-(3/2:ℝ)⁻¹)*(1-1/(p:ℝ))^2+(3/2:ℝ)⁻¹)

lemma tableEntries_prod {S : Finset ℕ} {B : ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (hd : tableMod S ∣ B) :
    ((tableEntries B).card:ℝ)^2 ≤ (B:ℝ)^4 * ∏ p ∈ S, tableLoss p := by
  have sub {T : Finset ℕ} (ht : T ⊆ S) : tableMod T ∣ B :=
    (prod_dvd_prod_of_subset _ _ (fun p => p) ht).trans hd
  have h1 := tableWeight_mean (S:=S) (U:=range (B^2)) (fun n => n) (3/2)
    (↑(B^2:ℕ):ℝ) (fun p => 1-1/(p:ℝ))
    (fun T ht => tableMod_mean (fun p hp => hs p (ht hp)) (dvd_pow (sub ht) (by decide)))
  have h2 := tableWeight_mean (S:=S) (U:=range B ×ˢ range B)
    (fun z => z.1*z.2) (3/2:ℝ)⁻¹ ((B:ℝ)^2) (fun p => (1-1/(p:ℝ))^2)
    (fun T ht => tableMod_pair (fun p hp => hs p (ht hp)) (sub ht))
  have h := tableEntries_weighted B _ (tableWeight_pos S (by norm_num : (0:ℝ)<3/2))
  simp_rw [tableWeight_inv] at h
  rw [h1,h2,Nat.cast_pow] at h
  unfold tableLoss
  rw [prod_mul_distrib]
  convert! h using 1
  ring

lemma tableLoss_est {p : ℕ} (hp : Nat.Prime p) :
    0 ≤ tableLoss p ∧ tableLoss p ≤ 1-1/(p:ℝ)/8 := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : (0:ℝ) ≤ 1/p := by positivity
  have h : tableLoss p = 1-(1/(p:ℝ))/6+(1/(p:ℝ))^3/6 := by unfold tableLoss;ring
  rw [h]
  constructor
  · nlinarith [pow_nonneg h3 3]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 h2 2) h3]

noncomputable def recipMass (S : Finset ℕ) := ∑ p ∈ S, 1/(p:ℝ)

lemma tableLoss_prod {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (1+recipMass S/8) * (∏ p ∈ S, tableLoss p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [recipMass]
  | @insert p S hp ih =>
    have h := hs p (mem_insert_self _ _)
    have hs' : ∀ q ∈ S, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hu := prod_nonneg (s:=S) (f:=tableLoss) (fun q hq => (tableLoss_est (hs' q hq)).1)
    have ha : 0 ≤ recipMass S := sum_nonneg fun _ _ => by positivity
    rw [show recipMass (insert p S)=1/(p:ℝ)+recipMass S from sum_insert hp,
      prod_insert hp,← mul_assoc]
    apply le_trans _ (ih hs')
    apply mul_le_mul_of_nonneg_right _ hu
    apply (mul_le_mul_of_nonneg_left (tableLoss_est h).2 (by positivity :
      0 ≤ 1+(1/(p:ℝ)+recipMass S)/8)).trans
    have hh : (0:ℝ) ≤ 1/p := by positivity
    generalize (1:ℝ)/p=x at hh ⊢
    nlinarith [mul_nonneg ha hh]


lemma recip_mass_large (H : ℝ) : ∃ S : Finset ℕ,
    (∀ p ∈ S, Nat.Prime p) ∧ H < recipMass S := by
  have h (n : ℕ) : ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ (n:ℝ) ≤ 2*recipMass S := by
    induction n with
    | zero => exact ⟨∅,by simp,by simp [recipMass]⟩
    | succ n ih =>
      obtain ⟨S,hs,hn⟩ := ih
      let k := S.sup id + 1
      let T := (4 ^ (k.primesBelow.card+1)).succ.primesBelow \ k.primesBelow
      have ht : 1/2 ≤ recipMass T := one_half_le_sum_primes_ge_one_div k
      have ht' : ∀ p ∈ T, Nat.Prime p :=
        fun p hp => (Nat.mem_primesBelow.mp (mem_sdiff.mp hp).1).2
      have hd : Disjoint S T := by
        apply disjoint_left.mpr
        intro p hp hp'
        have h1 : p ≤ S.sup id := le_sup (f:=id) hp
        exact (mem_sdiff.mp hp').2 (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le h1,hs p hp⟩)
      refine ⟨S ∪ T,fun p hp => (mem_union.mp hp).elim (hs p) (ht' p),?_⟩
      rw [show recipMass (S ∪ T)=recipMass S+recipMass T from sum_union hd,Nat.cast_succ]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2*H)
  obtain ⟨S,hs,hl⟩ := h n
  exact ⟨S,hs,by linarith⟩

theorem tableDecay {ε : ℝ} (he : 0 < ε) : ∃ D : ℕ, 0 < D ∧
    ∀ B : ℕ, D ∣ B → ((tableEntries B).card:ℝ) ≤ ε * (B:ℝ)^2 := by
  obtain ⟨S,hs,hh⟩ := recip_mass_large (8/ε^2)
  refine ⟨tableMod S, tableMod_pos hs,?_⟩
  have h1 : (∏ p ∈ S, tableLoss p) ≤ ε^2 := by
    have h2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hh
    have h3 : 0 ≤ ∏ p ∈ S, tableLoss p := prod_nonneg fun p hp => (tableLoss_est (hs p hp)).1
    have h4 : 0 < 1+recipMass S/8 := by linarith [show 0 ≤ 8/ε^2 by positivity]
    exact (mul_le_mul_iff_right₀ h4).mp ((tableLoss_prod hs).trans (by nlinarith))
  intro B hd
  have h2 := (tableEntries_prod hs hd).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  exact h2.trans_eq (by ring)


lemma product_size_of_min {x y : ℕ} (h : x*y < 9*(min x y)^2) :
    x^2 ≤ 9*(x*y) ∧ y^2 ≤ 9*(x*y) := by
  have h1 : x*y ≤ 9*x^2 :=
    h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left _ _) 2))
  have h2 : x*y ≤ 9*y^2 :=
    h.le.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_right _ _) 2))
  have h0 : x*y≠0 := by
    intro hh
    rcases mul_eq_zero.mp hh with h'|h' <;> simp [h'] at h
  have hx := Nat.pos_of_ne_zero (left_ne_zero_of_mul h0)
  have hy := Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)
  have h3 : x ≤ 9*y := (Nat.mul_le_mul_right_iff hy).mp (by nlinarith)
  have h4 : y ≤ 9*x := (Nat.mul_le_mul_left_iff hx).mp (by nlinarith)
  constructor <;> nlinarith

lemma power_product (k : ℕ) :
    ∃ x y : ℕ, x*y=3^(k+1) ∧ x^2 ≤ 9*3^(k+1) ∧ y^2 ≤ 9*3^(k+1) := by
  rcases Nat.even_or_odd (k+1) with ⟨i,h⟩|⟨i,h⟩
  · refine ⟨3^i,3^i,?_,?_⟩ <;> rw [h,pow_add]; constructor <;> nlinarith
  refine ⟨3^i,3^i*3,?_,?_⟩ <;> rw [h,pow_succ 3 (2*i),two_mul,pow_add 3 i] <;>
    first | (solve | ring) | constructor <;> nlinarith

theorem solution_product {n : ℕ} (he : a n=1) :
    ∃ x y : ℕ, x*y=3*n ∧ x^2 ≤ 27*n ∧ y^2 ≤ 27*n := by
  by_cases h0 : n=0
  · exact ⟨0,0,by simp [h0]⟩
  obtain ⟨k,M,h3,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 3 (by decide)
  have hm : 0 < M := Nat.pos_of_ne_zero (by intro h;apply h3;rw [h];exact dvd_zero _)
  by_cases hM : M=1
  · obtain ⟨x,y,hx,h1,h2⟩ := power_product k
    rw [pow_succ' 3 k] at hx h1 h2
    rw [hM,mul_one]
    exact ⟨x,y,hx,by omega⟩
  have h : ¬∀ f g : ℕ, f*g=M → 1 < f →
      9*(min (3^(k+1)*g) f)^2 ≤ 3^(k+1)*M :=
    fun h => sparse (by omega : 1 < M) h3 h he
  push Not at h
  obtain ⟨f,g,hfg,_,hl⟩ := h
  have hxy : 3^(k+1)*g*f=3^(k+1)*M := by rw [← hfg];ring
  rw [← hxy] at hl
  have hh := product_size_of_min hl
  rw [hxy,pow_succ' 3 k,mul_assoc 3 (3^k) M] at hh
  rw [pow_succ' 3 k,mul_assoc 3 (3^k) M] at hxy
  exact ⟨_,_,hxy,by omega⟩


lemma square_cover {N D : ℕ} (hd : 0 < D) (hn : D^2 ≤ N) :
    ∃ B : ℕ, D ∣ B ∧ Nat.sqrt N < B ∧ B^2 ≤ 4*N := by
  let K := Nat.sqrt N
  have h1 : D ≤ K := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have h2 := Nat.mod_lt K hd
  have h3 := Nat.mod_add_div K D
  refine ⟨D*(K/D+1),dvd_mul_right _ _,?_,?_⟩
  · rw [mul_add,mul_one]
    change K < _
    omega
  have h4 : D*(K/D+1) ≤ 2*K := by rw [mul_add,mul_one];omega
  apply (Nat.pow_le_pow_left h4 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left 4 (by simpa [K,sq] using (Nat.le_sqrt.mp (le_refl (Nat.sqrt N))))

lemma table_count {N B : ℕ} (hB : Nat.sqrt (27*N)<B) :
    #{n ∈ range N | a n = 1} ≤ (tableEntries B).card := by
  apply card_le_card_of_injOn (fun n => 3*n)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨x,y,hxy,hx,hy⟩ := solution_product h2
    have h := Nat.mul_le_mul_left 27 (mem_range.mp h1).le
    have aux (u : ℕ) (hu : u^2 ≤ 27*N) : u ∈ range B :=
      mem_range.mpr (lt_of_le_of_lt (Nat.le_sqrt.mpr (by simpa [sq] using hu)) hB)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨aux _ (hx.trans h),aux _ (hy.trans h)⟩,hxy⟩
  · intro x _ y _ h;dsimp only at h;omega

theorem level_density_bound {ε : ℝ} (he : 0 < ε) : ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (↑(#{n ∈ range N | a n = 1}):ℝ) ≤ ε*N := by
  obtain ⟨D,hd,h⟩ := tableDecay (by positivity : 0 < ε/108)
  refine ⟨D^2,?_⟩
  intro N hn
  obtain ⟨B,hm,hB,hu⟩ := square_cover hd (by omega : D^2 ≤ 27*N)
  have h1 : (B:ℝ)^2 ≤ 108*N := by exact_mod_cast (show B^2 ≤ 108*N by omega)
  have h2 := (Nat.cast_le (α:=ℝ)).mpr (table_count hB)
  apply (h2.trans (h B hm)).trans
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]


open Filter in
theorem level_density_zero :
    Tendsto (fun N : ℕ => (↑(#{n ∈ range N | a n = 1}):ℝ) / N) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨M,h⟩ := level_density_bound (half_pos he)
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with N hN hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr (h N hN)).trans_lt (half_lt_self he)

open Filter Classical in
theorem counterexample_density_zero :
    Tendsto (fun N : ℕ =>
      (↑(#{n ∈ range N | 0 < n ∧ ¬(a n = 1 ↔ ∃ k : ℕ, n=3^k)}):ℝ) / N)
        atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds level_density_zero
    (fun n => by dsimp only; positivity) ?_
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h,_,he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨h,?_⟩
  by_contra h1
  apply he
  exact ⟨fun hh => (h1 hh).elim,by rintro ⟨k,rfl⟩;exact power_three _⟩


lemma narrow_tail {α : Type*} [DecidableEq α] {p q : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ)
    (hp : 640 ≤ p) (hq : 3*p < q) 
    (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hmag : ∀ i ∈ S, |w i| = (mag (3*(p*q)) (z i) : ℤ))
    (hu : ∀ i ∈ S, z i ≤ p-2) :
    (∑ i ∈ S,w i) + ↑(A p q) - ↑(B' p q) = 0 → 107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  let P := 3*(p*q)
  let R := (∑ i ∈ S,w i).natAbs
  have hs : 9*p^2 ≤ P := by dsimp [P];nlinarith
  have hh {x : ℕ} (hx : x ≤ p) : 9*x^2 ≤ P :=
    (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hx _)).trans hs
  have h1 : R < mag P (p-1) := by
    apply lt_of_le_of_lt _ (mag_total (by omega : 0 < p-1) (hh (by omega)))
    exact small_sum_le S z w hinj hpos hmag (fun i hi => by have := hu i hi;omega)
  have h2 := mag_double (by omega : 0 < p-1) (P:=P) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ p)])
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p),
    mag_prod (by omega : 0 < p) (show P=p*(3*q) by dsimp [P];ring)] at h2
  have h3 : 2*R ≤ A p q := by unfold A;omega
  intro he
  apply ratio_bounds hp hq
  · unfold R at h3;omega
  unfold R at h3;omega

theorem middle_narrow {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 640 ≤ p)
    (hq : 3*p < q) (hgap : ∀ x : ℕ, x ∣ p*q → x < q → x=p ∨ 6*x ≤ p) :
    a (p*q)=1 → 107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  let M := p*q
  let S := ((M.divisorsAntidiagonal.erase (1,M)).erase (q,p)).erase (p,q)
  let Z := fun z : ℕ × ℕ => min (3*z.2) z.1
  let w := fun z : ℕ × ℕ => B (3*z.2) z.1
  have hM : 0 < M := by dsimp [M];nlinarith
  have hsub : S ⊆ M.divisorsAntidiagonal :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hpos (z : ℕ × ℕ) (hz : z ∈ S) : 0 < 3*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by decide) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hsub hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hsub hz))⟩
  have hu (z : ℕ × ℕ) (hz : z ∈ S) : Z z ≤ p-2 := by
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
  have ht := narrow_tail S Z w hp hq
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




lemma pq_three_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p) :
    ¬3 ∣ p*q^2 := by
  intro h
  rcases Nat.prime_three.dvd_or_dvd h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h;omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
    (Nat.prime_three.dvd_of_dvd_pow h)
  omega

lemma pq_equation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) :
    G (3*(p*q)) q + G (3*p) (q^2) + G (3*q^2) p + G (3*q) (p*q) + G 3 (p*q^2)=0 := by
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp))
  have h := residual (k:=0) (Nat.mul_pos hp.pos (pow_pos hq.pos 2)) (pq_three_free hp hq hq5 hqp)
  rw [pow_zero,one_mul,he,sub_self,pow_one,
    sum_prime_factor hq hc 2 (fun x y => G (3*y) x),
    prime_anti hp (fun f g => ∑ j ∈ range (2+1), G (3*(g*q^(2-j))) (f*q^j))] at h
  simp only [sum_range_succ,sum_range_zero,zero_add,tsub_zero,show 2-1=1 by decide, tsub_self,
    pow_zero,pow_one,mul_one,one_mul,G_unit (by have := Nat.mul_pos hp.pos (pow_pos hq.pos 2);omega : 2<3*(p*q^2))] at h
  omega

def pqLucas (p q l : ℕ) : ℤ :=
  lucasG l (3*(p*q)) q + lucasG l (3*p) (q^2) + lucasG l (3*q^2) p +
    lucasG l (3*q) (p*q) + lucasG l 3 (p*q^2)

lemma pq_lucas {p q l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) (hl : l.Prime) : pqLucas p q l % (l:ℤ)=0 := by
  have h := ((((lucasG_mod hl (3*(p*q)) q).add (lucasG_mod hl (3*p) (q^2))).add
    (lucasG_mod hl (3*q^2) p)).add (lucasG_mod hl (3*q) (p*q))).add (lucasG_mod hl 3 (p*q^2))
  rw [pq_equation hp hq hq5 hqp he] at h
  simpa only [Int.ModEq,Int.zero_emod,pqLucas] using h.symm


def pqSafe (p q : ℕ) : Bool :=
  pqLucas p q 31 % 31 != 0 || pqLucas p q 29 % 29 != 0 || pqLucas p q 23 % 23 != 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
lemma pq_small_check : ∀ j : Fin 48, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 288, j.val < i.val → j.val^2 < 8*i.val →
    (i.val ≤ 6*j.val ∨ (j.val=5 ∧ i.val < 200)) → i.val.Prime → pqSafe i.val j.val=true := by
  decide +kernel

lemma pq_first {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) (hl : q^2 < 8*p) (hu : p < 8*q^2) :
    6*q<p ∧ 7 ≤ q ∧ ¬(q=47 ∧ p=643) := by
  have hn : pqSafe p q ≠ true := by
    have hx {l : ℕ} (hl : l.Prime) := pq_lucas hp hq hq5 hqp he hl
    have h1 := hx (by decide : Nat.Prime 31)
    have h2 := hx (by decide : Nat.Prime 29)
    have h3 := hx (by decide : Nat.Prime 23)
    push_cast at h1 h2 h3
    rw [pqSafe,h1,h2,h3]
    decide
  have hh : ¬(q=47 ∧ p=643) := by rintro ⟨rfl,rfl⟩;exact hn (by decide +kernel)
  have h' : 6*q<p := by
    by_contra! h
    have hq48 : q<48 := by nlinarith
    exact hn (pq_small_check ⟨q,hq48⟩ hq5 hq ⟨p,by omega⟩ hqp hl (.inl h) hp)
  refine ⟨h',?_,hh⟩
  by_contra! h
  have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h5 : q=5 := by omega
  subst q
  exact hn (pq_small_check ⟨5,by decide⟩ hq5 hq ⟨p,by omega⟩ hqp hl (.inr ⟨rfl,by dsimp;omega⟩) hp)


def pqPolynomial (q U V I J : ℕ) : ℤ :=
  let A := (q:ℤ)-1
  let B := 3*(q:ℤ)-1
  ((q:ℤ)^2*A*B-6*q*B+2*q*A)*U*V-6*I*A*B*V+2*J*A*B*U

def pqHigh (q : ℕ) : ℤ := pqPolynomial q (q^2-1) (3*q^2-1) 1 1
def pqLow (p q : ℕ) : ℤ := pqPolynomial q (q^2+1) (3*q^2+1)
  (fastC ((q^2+1)/p) 3) ((3*q^2+1)/p)

lemma pq_polynomial {p q U V I J : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1)
    (hI : G (3*p) (q^2)*U ≡ -3*(p:ℤ)*I [ZMOD (p:ℤ)^2])
    (hJ : G (3*q^2) p*V ≡ (p:ℤ)*J [ZMOD (p:ℤ)^2]) :
    (p:ℤ) ∣ pqPolynomial q U V I J := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have heq := pq_equation hp hq hq5 (by omega) he
  rw [G_F hq.one_lt (by nlinarith),G_swap (3*q),G_F (by omega : 1<3*q) (by nlinarith),
    G_swap 3,G_F (by decide : 1<3) (by nlinarith [show 25 ≤ q^2 by nlinarith])] at heq
  have ha := F_residue (e:=q) hp (dvd_mul_of_dvd_right (dvd_mul_right p q) 3)
    (by positivity) hq.one_lt (by omega)
  have hb := F_residue (e:=3*q) hp (dvd_mul_right p q) (by positivity) (by omega) (by omega)
  have hc := F_residue (e:=3) hp (dvd_mul_right p (q^2)) (by positivity) (by omega) (by omega)
  push_cast at ha hb hc
  let A := (q:ℤ)-1
  let B := 3*(q:ℤ)-1
  have hd := ((((ha.mul_right (2*B*U*V)).add (hI.mul_right (2*A*B*V))).add
    (hJ.mul_right (2*A*B*U))).sub (hb.mul_right (2*A*U*V))).sub (hc.mul_right (A*B*U*V))
  apply (mul_dvd_mul_iff_left (by positivity : (p:ℤ) ≠ 0)).mp
  rw [← sq]
  convert! hd.dvd using 1
  unfold pqPolynomial A B
  dsimp only
  linear_combination 2*((q:ℤ)-1)*(3*q-1)*U*V*heq

lemma pq_high_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 3*q^2<p) : (p:ℤ) ∣ pqHigh q := by
  have hp0 := hp.pos
  have hq0 := hq.pos
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  have h3 := (by decide : Odd 3).mul (hq'.pow (n:=2))
  have h1 : 1 < q^2 := by nlinarith
  apply pq_polynomial hp hq hq5 hqp he
  · have hd := F_residue (e:=q^2) hp (dvd_mul_left p 3) (by positivity) h1 (by omega)
    rw [G_F h1 (by omega),Nat.cast_sub h1.le,Nat.cast_one,mul_one]
    rw [Nat.cast_mul,Nat.cast_ofNat,← neg_mul] at hd
    exact hd
  have hd := F_residue (e:=3*q^2) hp (dvd_refl _) hp0 (by omega) h.le
  rw [G_swap,G_F (by omega) (odd_step h3 hp' h),Nat.cast_sub (by omega : 1 ≤ 3*q^2),
    Nat.cast_one,neg_mul,mul_one]
  simpa only [neg_neg] using hd.neg

lemma pq_low_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 3*p<q^2) : (p:ℤ) ∣ pqLow p q := by
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  have h3 := (by decide : Odd 3).mul hp'
  apply pq_polynomial hp hq hq5 hqp he
  · have hd := semi_digit hp hp' (by decide : Odd 3) (q^2)
    rw [G_swap,G_F (by omega) (odd_step h3 hq'.pow h),Nat.cast_add,Nat.cast_one,neg_mul,
      fastC,← Nat.choose_eq_descFactorial_div_factorial]
    rw [Nat.cast_ofNat] at hd
    convert! hd.neg using 1
    ring
  have hd := semi_digit hp hp' (by decide : Odd 1) (3*q^2)
  rw [G_F hp.one_lt (by omega),Nat.cast_add,Nat.cast_one]
  simpa only [one_mul,Nat.choose_one_right,Nat.cast_one] using hd


def pqT (N p : ℕ) : Bool :=
  p%2 == 0 || p%3 == 0 || N%p != 0

def pqLine (q i N : ℕ) : Bool :=
  let x := q*i
  pqT N (x+1) && pqT N (x+4) && pqT N (x+(q-1)) &&
    pqT N (x+q/3) && pqT N (x+(q/3+1)) && pqT N (x+2*q/3) && pqT N (x+(2*q/3+1))

def pqTable (q x N : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => pqLine q (x+i) N && pqTable q x N i

def pqLowFixed (q : ℕ) := pqPolynomial q (q^2+1) (3*q^2+1) 10 16

def pqHighRow (q : ℕ) := pqTable q (107*q/20) (pqHigh q).natAbs 290
def pqLowRow (q : ℕ) := pqTable q (5*q/28) (pqLowFixed q).natAbs (q/100+2)

def pqTestRow (q : ℕ) : Prop :=
  100 ≤ q → q.Coprime (Nat.factorial 83) → (q < 1152 → pqHighRow q=true) ∧ pqLowRow q=true

instance (q : ℕ) : Decidable (pqTestRow q) := by unfold pqTestRow;infer_instance



set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_0 : ∀ i : Fin 64,
    pqTestRow (6*(0+i.val)+1) ∧ pqTestRow (6*(0+i.val)+5) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_64 : ∀ i : Fin 64,
    pqTestRow (6*(64+i.val)+1) ∧ pqTestRow (6*(64+i.val)+5) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_128 : ∀ i : Fin 64,
    pqTestRow (6*(128+i.val)+1) ∧ pqTestRow (6*(128+i.val)+5) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_192 : ∀ i : Fin 320,
    pqTestRow (6*(192+i.val)+1) ∧ pqTestRow (6*(192+i.val)+5) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_512 : ∀ i : Fin 320,
    pqTestRow (6*(512+i.val)+1) ∧ pqTestRow (6*(512+i.val)+5) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
lemma pq_rows_832 : ∀ i : Fin 320,
    pqTestRow (6*(832+i.val)+1) ∧ pqTestRow (6*(832+i.val)+5) := by decide +kernel


def pqRest (q p : ℕ) : Bool :=
  p%2 == 0 || p%3 == 0 || (q==47 && p==643) ||
    ((3*q^2 >= p || 8*q^2 <= p || (pqHigh q).natAbs%p != 0) &&
     (3*p >= q^2 || 8*p <= q^2 || (pqLow p q).natAbs%p != 0))

def pqShort (q i : ℕ) : Bool :=
  let x := q*i
  pqRest q (x+1) && pqRest q (x+4) && pqRest q (x+(q-1)) &&
    pqRest q (x+q/3) && pqRest q (x+(q/3+1)) && pqRest q (x+2*q/3) && pqRest q (x+(2*q/3+1))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 18000000 in
lemma pq_shorts : ∀ j : Fin 100, 7 ≤ j.val → j.val.Prime →
    ∀ i : Fin 800, pqShort j.val i.val=true := by decide +kernel


def pqRemainder (p q : ℕ) : Prop :=
  p%q=1 ∨ p%q=4 ∨ p%q=q-1 ∨ p%q=q/3 ∨ p%q=q/3+1 ∨ p%q=2*q/3 ∨ p%q=2*q/3+1

lemma pq_remainder {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^2)=1) : pqRemainder p q := by
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp)
  have h0 := pq_three_free hp hq hq5 hqp
  by_contra hn
  unfold pqRemainder at hn
  have hm := Nat.mod_lt p hq.pos
  have hp1 : ¬q ∣ p-1 := by
    intro h
    have h' := ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr h).symm
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<q)] at h'
    omega
  have hp2 : ¬q ∣ p+1 := by
    intro h
    have hh : q ∣ p%q+1 := by
      rw [← Nat.mod_add_div p q,add_right_comm,Nat.dvd_add_left (dvd_mul_right q (p/q))] at h
      exact h
    have := Nat.le_of_dvd (by omega : 0<p%q+1) hh
    omega
  have h31 : ¬q ∣ 3*p-1 := by
    intro h
    have h' : 3*(p%q) ≡ 1 [MOD q] :=
      ((Nat.mod_modEq p q).mul_left 3).trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 3*p)).mpr h).symm
    have h2 := Nat.mod_add_div (3*(p%q)) q
    rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1<q)] at h'
    rw [h'] at h2
    have h3 : 3*(p%q)/q ≤ 2 := by
      have h4 := (Nat.div_lt_iff_lt_mul hq.pos).mpr (by omega : 3*(p%q)<3*q)
      omega
    generalize 3*(p%q)/q = z at h2 h3
    interval_cases z <;> omega
  have h32 : ¬q ∣ 3*p+1 := by
    intro h
    have h' : q ∣ 3*(p%q)+1 := ((Nat.mod_modEq p q).mul_left 3 |>.add_right 1).dvd_iff
      (dvd_refl _) |>.mpr h
    obtain ⟨z,hz⟩ := h'
    have hz' : z ≤ 2 := by
      by_contra! hh
      nlinarith
    interval_cases z <;> omega
  have h := even_general (k:=0) hq hc hp.pos h0 (by decide : 0 < 1) (by
    intro f hf
    rcases hp.eq_one_or_self_of_dvd f (Nat.mem_divisors.mp hf).1 with rfl|rfl
    · exact ⟨.inl rfl,.inr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by simp;omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by simp;omega)⟩⟩
    simp only [avoids,Nat.zero_add,pow_one]
    exact ⟨.inr ⟨hp1,hp2⟩,.inr ⟨h31,h32⟩⟩) (by simpa using he)
  have hd := dvd_mul_of_dvd_right h (2:ℤ)
  rw [pow_one,central_prime hp (by omega),neg_mul,neg_mul,dvd_neg] at hd
  have hd' : q ∣ p*(p-4)*(p+1) := by
    rw [← Int.natCast_dvd_natCast,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 4 ≤ p)]
    push_cast
    exact hd
  have h4 := (hq.dvd_or_dvd ((hq.dvd_or_dvd hd').resolve_right hp2)).resolve_left
    (fun h => hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have h' := ((Nat.modEq_iff_dvd' (by omega : 4 ≤ p)).mpr h4).symm
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : 4<q)] at h'
  omega


lemma pq_table_member {q x N len i : ℕ} (h : pqTable q x N len=true)
    (hl : x ≤ i) (hu : i<x+len) : pqLine q i N=true := by
  induction len with
  | zero => omega
  | succ l ih =>
    rw [pqTable,Bool.and_eq_true] at h
    rcases (by omega : i=x+l ∨ i<x+l) with h'|h'
    · rw [h',h.1]
    exact ih h.2 h'

lemma pq_line_member {p q : ℕ} {T : ℕ → Bool} (hr : pqRemainder p q)
    (h : let x := q*(p/q)
         (T (x+1) && T (x+4) && T (x+(q-1)) && T (x+q/3) &&
         T (x+(q/3+1)) && T (x+2*q/3) && T (x+(2*q/3+1))) = true) : T p=true := by
  simp only [Bool.and_eq_true] at h
  have h1 : T (q*(p/q)+p%q)=true := by
    obtain ⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩ := h
    rcases hr with h|h|h|h|h|h|h <;> rw [h] <;> assumption
  rwa [Nat.div_add_mod] at h1

lemma pq_exclude {p q x len : ℕ} {N : ℤ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hr : pqRemainder p q) (hd : (p:ℤ) ∣ N)
    (h : pqTable q x N.natAbs len=true)
    (hl : x ≤ p/q) (hu : p/q<x+len) : False := by
  have h1 := pq_line_member (T:=pqT N.natAbs) hr (pq_table_member h hl hu)
  have h2 : N.natAbs%p=0 := Nat.mod_eq_zero_of_dvd (by exact Int.natAbs_dvd_natAbs.mpr hd)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hn : p%3≠0 := fun h => (by omega : 3≠p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h))
  simp [pqT,h2,ho,hn] at h1


lemma pq_adjacent {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p)
    (h : (u=p ∧ v=q^2) ∨ (u=q^2 ∧ v=p))
    (x : ℕ) (hd : x ∣ u*v) (hx : x<v) : x=u ∨ x ≤ q := by
  have hm : u*v=p*q^2 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  rw [hm] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
  have h1 := hp.one_lt
  have h2 := hq.one_lt
  have hn : p ≤ p*q^2 := Nat.le_mul_of_pos_right _ (by positivity)
  rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl <;> interval_cases j <;>
    (try simp only [pow_zero,pow_one,mul_one,one_mul] at *) <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | omega | right;nlinarith

lemma pq_bounds {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (h : (u=p ∧ v=q^2) ∨ (u=q^2 ∧ v=p)) (huv : u<v) (he : a (p*q^2)=1) :
    7 ≤ q ∧ 6*q<p ∧ ¬(q=47 ∧ p=643) ∧ 3*u<v ∧ v<8*u ∧
      q<6912 ∧ (u=q^2 → q<1152) ∧ (100 ≤ q → 107*u ≤ 20*v ∧ 5*v ≤ 28*u) := by
  have hm : u*v=p*q^2 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have h3 : ¬3 ∣ u*v := by rw [hm];exact pq_three_free hp hq hq5 hqp
  have ho : Odd (u*v) := by
    rw [hm]
    exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)).pow
  have hq2 : q ≤ q^2 := Nat.le_self_pow (by decide) _
  have hqu : q ≤ u := by omega
  have ha := pq_adjacent hp hq hqp h
  have hadj : ∀ x : ℕ, x ∣ u*v → x<v → x ≤ u := by
    intro x hx hv
    have := ha x hx hv
    omega
  have he' : a (u*v)=1 := by rwa [hm]
  have h8 := (central_wide (k:=0) ho h3 (by omega) hadj (by simpa using he')).resolve_right (by omega)
  obtain ⟨h6,hq7,hn⟩ := pq_first hp hq hq5 hqp he (by omega) (by omega)
  have h6' : 6*q ≤ u := by
    have : 6*q≤q^2 := by nlinarith
    omega
  have h3u : 3*u<v := by
    by_contra! h3'
    have hv : v ≠ 3*u := fun h => h3 (dvd_mul_of_dvd_right (show 3∣v by rw [h];exact dvd_mul_right _ _) _)
    exact odd_divisor_gap ho h3 rfl (by omega) huv.le (by omega) (.inl (by
      intro x hx hu;have := ha x hx (hu.trans huv);omega)) he'
  refine ⟨hq7,h6,hn,h3u,h8.2,?_,?_,?_⟩
  · by_contra! hh
    exact rough_triple hp hq hq (by omega) hh hh (by rwa [mul_assoc,← sq])
  · intro hu
    by_contra! hh
    obtain ⟨_,x,hx,hxu,hux⟩ := middle_force ho h3 (by omega) huv.le hadj he'
    have := ha x hx (hxu.trans huv)
    nlinarith [show x≤q by omega]
  intro hh
  apply middle_narrow ho h3 (by nlinarith [show v<8*u by omega,show q^2≤v by omega]) h3u _ he'
  intro x hx hv
  have := ha x hx hv
  omega


lemma pq_small_result {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq7 : 7 ≤ q) (hu : q<100)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (hn : ¬(q=47 ∧ p=643))
    (h : (3*p < q^2 ∧ q^2 < 8*p) ∨ (3*q^2 < p ∧ p < 8*q^2)) : False := by
  have h0 : 0<q := by omega
  have hi : p/q < 800 := (Nat.div_lt_iff_lt_mul h0).mpr (by nlinarith [show p<8*q^2 by omega])
  have hr := pq_remainder hp hq (by omega) (by omega) he
  have h1 := pq_line_member (T:=pqRest q) hr (pq_shorts ⟨q,hu⟩ hq7 hq ⟨p/q,hi⟩)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p%3≠0 := fun h => (by omega : 3≠p)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h))
  simp only [pqRest,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h1
  rcases h with h|h
  · have hd := pq_low_dvd hp hq (by omega) hqp he h.1
    have hd' : (pqLow p q).natAbs%p=0 := Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr hd)
    omega
  have hd := pq_high_dvd hp hq (by omega) hqp he h.1
  have hd' : (pqHigh q).natAbs%p=0 := Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr hd)
  omega

lemma pq_low_result {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq100 : 100 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 107*p ≤ 20*q^2 ∧ 5*q^2 ≤ 28*p)
    (hh : pqLowRow q=true) : False := by
  have hq0 := hq.pos
  have hp0 := hp.pos
  have hd := pq_low_dvd hp hq (by omega) hqp he (by omega)
  have hi : (q^2+1)/p=5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hj : (3*q^2+1)/p=16 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [pqLow,hi,hj,show fastC 5 3=10 by decide] at hd
  apply pq_exclude hp (by omega) (pq_remainder hp hq (by omega) (by omega) he) hd hh
  · apply (Nat.le_div_iff_mul_le hq0).mpr
    have hx := Nat.mul_le_mul_right q (Nat.div_mul_le_self (5*q) 28)
    nlinarith
  apply (Nat.div_lt_iff_lt_mul hq0).mpr
  have h1 := Nat.mul_le_mul_right q (by omega : 5*q ≤ 28*(5*q/28)+27)
  have h2 := Nat.mul_le_mul_right q (by omega : q ≤ 100*(q/100)+99)
  nlinarith

lemma pq_high_result {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq100 : 100 ≤ q)
    (hqp : 6*q<p) (he : a (p*q^2)=1) (h : 107*q^2 ≤ 20*p ∧ 5*p ≤ 28*q^2)
    (hq' : q<1152) (hh : pqHighRow q=true) : False := by
  have hq0 := hq.pos
  have hd := pq_high_dvd hp hq (by omega) hqp he (by nlinarith)
  apply pq_exclude hp (by omega) (pq_remainder hp hq (by omega) (by omega) he) hd hh
  · apply (Nat.le_div_iff_mul_le hq0).mpr
    have hx := Nat.mul_le_mul_right q (Nat.div_mul_le_self (107*q) 20)
    nlinarith
  apply (Nat.div_lt_iff_lt_mul hq0).mpr
  have h1 := Nat.mul_le_mul_right q (by omega : 107*q ≤ 20*(107*q/20)+19)
  nlinarith


lemma pq_range {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (hr : 100 ≤ q → q<6912 → pqTestRow q) :
    a (p*q^2)≠1 := by
  intro he
  rcases lt_trichotomy p (q^2) with h|h|h
  · obtain ⟨h1,h2,h3,h4,h5,h6,_,h7⟩ := pq_bounds hp hq hq5 hqp (.inl ⟨rfl,rfl⟩) h he
    by_cases hq' : 100 ≤ q
    · exact pq_low_result hp hq hq' h2 he (h7 hq') (hr hq' h6 hq' (hq.coprime_factorial_of_lt (by omega))).2
    exact pq_small_result hp hq h1 (by omega) h2 he h3 (.inl ⟨h4,h5⟩)
  · have h' : q ∣ p := by rw [h];exact dvd_pow_self _ (by decide)
    exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h')
  obtain ⟨h1,h2,h3,h4,h5,h6,hq',h7⟩ := pq_bounds hp hq hq5 hqp (.inr ⟨rfl,rfl⟩) h he
  by_cases hh : 100 ≤ q
  · exact pq_high_result hp hq hh h2 he (h7 hh) (hq' rfl) ((hr hh h6 hh (hq.coprime_factorial_of_lt (by omega))).1 (hq' rfl))
  exact pq_small_result hp hq h1 (by omega) h2 he h3 (.inr ⟨h4,h5⟩)

lemma pq_two {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    a (p*2^2) ≠ 1 := by
  have h3 : ¬3 ∣ 4*p := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      ((Nat.prime_three.dvd_or_dvd h).resolve_left (by decide))).symm
  rw [mul_comm]
  by_cases h : 12<p
  · simpa using large_even_four (k:=0) hp (by decide) (dvd_refl _) h3 (by simpa)
  have hp0 := hp.pos
  have h1 : 1 < 4*p := by omega
  change a (4*p) ≠ 1
  intro he
  obtain ⟨i,hi⟩ := (checked_prefix (by omega) (by omega)).mp he
  cases i with
  | zero => simp at hi
  | succ i => exact h3 (hi.symm ▸ dvd_pow_self _ (Nat.succ_ne_zero _))


lemma pq_rows_all {q : ℕ} (hq : q.Prime) (hl : 100 ≤ q) (hu : q<6912) :
    pqTestRow q := by
  have h2 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3 : ¬3 ∣ q := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
    omega
  have h : q=6*(q/6)+1 ∨ q=6*(q/6)+5 := by omega
  have hh : pqTestRow (6*(q/6)+1) ∧ pqTestRow (6*(q/6)+5) := by
    by_cases h4 : q/6 < 64
    · have hr := pq_rows_0 ⟨q/6-0,by omega⟩
      dsimp only at hr
      rwa [show 0+(q/6-0)=q/6 by omega] at hr
    by_cases h5 : q/6 < 128
    · have hr := pq_rows_64 ⟨q/6-64,by omega⟩
      dsimp only at hr
      rwa [show 64+(q/6-64)=q/6 by omega] at hr
    by_cases h6 : q/6 < 192
    · have hr := pq_rows_128 ⟨q/6-128,by omega⟩
      dsimp only at hr
      rwa [show 128+(q/6-128)=q/6 by omega] at hr
    by_cases h7 : q/6 < 512
    · have hr := pq_rows_192 ⟨q/6-192,by omega⟩
      dsimp only at hr
      rwa [show 192+(q/6-192)=q/6 by omega] at hr
    by_cases h8 : q/6 < 832
    · have hr := pq_rows_512 ⟨q/6-512,by omega⟩
      dsimp only at hr
      rwa [show 512+(q/6-512)=q/6 by omega] at hr
    have hr := pq_rows_832 ⟨q/6-832,by omega⟩
    dsimp only at hr
    rwa [show 832+(q/6-832)=q/6 by omega] at hr
  rcases h with h|h
  · rw [h];exact hh.1
  rw [h];exact hh.2

theorem prime_times_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    a (p*q^2)=1 ↔ p=3 ∧ q=3 := by
  constructor
  · intro he
    by_cases hp3 : p=3
    · subst p
      exact ⟨rfl,by
        by_contra hn
        exact cofactor_prime_square hq hn 1 (by simpa using he)⟩
    by_cases hq3 : q=3
    · subst q
      exact (prime_cofactor hp hp3 2 (by rwa [mul_comm])).elim
    rcases lt_trichotomy p q with h|h|h
    · exact (larger_power hq hp hq3 hp3 h 2 he).elim
    · subst q
      exact (cofactor_cube hp hp3 0 (by simpa [pow_succ',pow_two] using he)).elim
    by_cases hq2 : q=2
    · subst q
      exact (pq_two hp hp3 he).elim
    have hq5 : 5 ≤ q := by have := hq.two_le;have := Nat.odd_iff.mp (hq.odd_of_ne_two hq2);omega
    exact (pq_range hp hq hq5 h (pq_rows_all hq) he).elim
  rintro ⟨rfl,rfl⟩
  exact power_three 3


set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
lemma pq_eight : ¬(7:ℤ)^8 ∣ interior 7 6 3 11 := by
  rw [inner_prime_sum (by decide : Nat.Prime 11)]
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel


lemma pq_free {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (r : ℕ) : ¬3 ∣ p*q^r := by
  intro h
  rcases Nat.prime_three.dvd_or_dvd h with h|h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h;omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
    (Nat.prime_three.dvd_of_dvd_pow h)
  omega

lemma pq_seed {p q b i l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hl : 1 ≤ l) (hi : l ≤ i+1) (ha : avoids q l p) (ha' : avoids q l (3*p))
    (he : a (p*q^(b+2*i+2))=1) : (q:ℤ)^(b+2) ∣ interior q b 3 p := by
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have h3 := pq_free hp hq hq5 hqp (b+2*i+2)
  have hs := split_boundary (k:=0) hq hc hp.pos (b+2*i) h3
  rw [pow_zero,one_mul,pow_one,he,sub_self] at hs
  have hq' : 5 ≤ q^l := hq5.trans (Nat.le_self_pow (by omega) _)
  have hav : ∀ f ∈ p.divisors, avoids q l f ∧ avoids q l (3*f) := by
    intro f hf
    rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mem_divisors hf) with rfl|rfl
    · exact ⟨.inl rfl,.inr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩⟩
    exact ⟨ha,ha'⟩
  have hb := boundary_vanish (m:=b+1+i) (r:=b+2*i+2) hq (by decide : 0<3)
    (by omega) (lt_of_lt_of_le (by omega : 2<q) (Nat.le_self_pow (by omega) _)) hav
  rw [Int.modEq_zero_iff_dvd,show b+1+i+1=b+2+i by omega] at hb
  by_contra h
  apply interior_persist hq (by decide : 0<3) p (le_refl _) h i
  rw [show interior q (b+2*i) 3 p = -boundary q (b+2*i+2) 3 p by omega]
  exact dvd_neg.mpr hb

lemma pq_seed_lt {p q b i l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hl : 1 ≤ l) (hi : l ≤ i+1) (h : 3*p+1 < q^l)
    (he : a (p*q^(b+2*i+2))=1) : (q:ℤ)^(b+2) ∣ interior q b 3 p := by
  exact pq_seed hp hq hq5 hqp hl hi
    (.inr ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩)
    (.inr ⟨Nat.not_dvd_of_pos_of_lt (by omega) (by omega),Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩) he

lemma pq_seed_auto {p q b i : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (hi : 2 ≤ i)
    (he : a (p*q^(b+2*i+2))=1) : (q:ℤ)^(b+2) ∣ interior q b 3 p :=
  pq_seed_lt hp hq hq5 hqp (by decide : 1≤3) (by omega) (by nlinarith [Nat.mul_le_mul_right (q^2) hq5]) he

lemma pq_power_bounds {p q u v z r : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (hu : 3 ≤ u) (huv : u<v) (hz : z≤u) (hm : u*v=p*q^r)
    (ha : ∀ x : ℕ, x ∣ u*v → x<v → x=u ∨ x≤z) (he : a (p*q^r)=1) :
    v<8*u ∧ (6*z ≤ u → 3*u<v) ∧ (640 ≤ u → v<6*u) := by
  have h3 : ¬3 ∣ u*v := by rw [hm];exact pq_free hp hq hq5 hqp r
  have ho : Odd (u*v) := by
    rw [hm]
    exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)).pow
  have hadj : ∀ x : ℕ, x ∣ u*v → x<v → x ≤ u := by
    intro x hx hv
    have := ha x hx hv
    omega
  have he' : a (u*v)=1 := by rwa [hm]
  have h8 := (central_wide (k:=0) ho h3 (by omega) hadj (by simpa using he')).resolve_right (by omega)
  refine ⟨h8.2,?_,fun h => lt_of_not_ge fun h' => middle_high ho h3 h h' hadj he'⟩
  intro hz6
  by_contra! h3'
  have hv : v ≠ 3*u := fun h => h3 (dvd_mul_of_dvd_right (show 3∣v by rw [h];exact dvd_mul_right _ _) _)
  exact odd_divisor_gap ho h3 rfl hu huv.le (by omega) (.inl (by
    intro x hx hu;have := ha x hx (hu.trans huv);omega)) he'


def pqMod (p q r l : ℕ) : ℤ :=
  (∑ i ∈ range (r+1), lucasG l (3*(p*q^(r-i))) (1*q^i)) +
  (∑ i ∈ range (r+1), lucasG l (3*(1*q^(r-i))) (p*q^i))

lemma pq_mod {p q r l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^r)=1) (hl : l.Prime) : pqMod p q r l % (l:ℤ)=0 := by
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have h := residual (k:=0) (Nat.mul_pos hp.pos (pow_pos hq.pos r)) (pq_free hp hq hq5 hqp r)
  rw [pow_zero,one_mul,he,sub_self,pow_one,
    sum_prime_factor hq hc r (fun x y => G (3*y) x),
    prime_anti hp (fun f g => ∑ j ∈ range (r+1), G (3*(g*q^(r-j))) (f*q^j))] at h
  suffices 0 ≡ pqMod p q r l [ZMOD (l:ℤ)] by simpa only [Int.ModEq,Int.zero_emod] using this.symm
  rw [h,pqMod]
  exact (Int.ModEq.sum (fun _ _ => lucasG_mod hl _ _)).add (Int.ModEq.sum (fun _ _ => lucasG_mod hl _ _))

def pqTry (p q r j l : ℕ) : Bool := pqMod p q r j % (j:ℤ) != 0 || pqMod p q r l % (l:ℤ) != 0

lemma pq_fail {p q r j l : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (he : a (p*q^r)=1) (hj : j.Prime) (hl : l.Prime) : pqTry p q r j l ≠ true := by
  rw [pqTry,pq_mod hp hq hq5 hqp he hj,pq_mod hp hq hq5 hqp he hl]
  simp


set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
lemma pq_test_odd : ∀ j : Fin 29, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 225, j.val < i.val → i.val < j.val^2 → i.val < 8*j.val → i.val.Prime →
      pqTry i.val j.val 3 41 29=true ∧ pqTry i.val j.val 5 41 29=true := by
  decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 5000000 in
lemma pq_test_even : ∀ j : Fin 18, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 103, j.val < i.val → i.val < j.val^2 → i.val < 6*j.val → j.val^2 < 8*i.val → i.val.Prime →
      pqTry i.val j.val 4 31 17=true ∧ pqTry i.val j.val 6 31 17=true := by
  decide +kernel


theorem middle_third {p q : ℕ} (ho : Odd (p*q)) (h3 : ¬3 ∣ p*q) (hp : 640 ≤ p)
    (hq : 3*p < q) (hgap : ∀ x : ℕ, x ∣ p*q → x < q → x=p ∨ 3*x+2 ≤ p) :
    a (p*q)=1 → 107*p ≤ 20*q ∧ 5*q ≤ 28*p := by
  let M := p*q
  let S := ((M.divisorsAntidiagonal.erase (1,M)).erase (q,p)).erase (p,q)
  let Z := fun z : ℕ × ℕ => min (3*z.2) z.1
  let w := fun z : ℕ × ℕ => B (3*z.2) z.1
  have hM : 0 < M := by dsimp [M];nlinarith
  have hsub : S ⊆ M.divisorsAntidiagonal :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hpos (z : ℕ × ℕ) (hz : z ∈ S) : 0 < 3*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by decide) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hsub hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hsub hz))⟩
  have hu (z : ℕ × ℕ) (hz : z ∈ S) : Z z ≤ p-2 := by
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
  have ht := narrow_tail S Z w hp hq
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




lemma pq_odd_adj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (hp2 : p<q^2)
    (s x : ℕ) (hd : x ∣ q^(s+2)*(p*q^(s+1))) (hx : x<p*q^(s+1)) :
    x=q^(s+2) ∨ x≤p*q^s := by
  rw [show q^(s+2)*(p*q^(s+1))=p*q^(2*s+3) by ring] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
  have h0 := hq.pos
  rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl
  · rw [one_mul] at *
    rcases lt_trichotomy j (s+2) with h|h|h
    · right
      exact (Nat.pow_le_pow_right h0 (show j ≤ s+1 by omega)).trans
        (by rw [pow_succ'];gcongr)
    · exact .inl (by rw [h])
    exfalso
    exact (not_lt.mpr (calc
      p*q^(s+1) ≤ q^2*q^(s+1) := by gcongr
      _ ≤ q^j := by rw [← pow_add]; exact Nat.pow_le_pow_right h0 (by omega))) hx
  right
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right h0
  by_contra! h
  exact (not_lt.mpr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h0 h))) hx

lemma pq_odd_shape {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (he : a (p*q^(2*s+3))=1) :
    p<8*q ∧ (q^2 ≤ 6*p ∨ 3*q<p) ∧ (640 ≤ q^(s+2) → p<6*q ∧
      (3*p+2 ≤ q^2 → 3*q<p → 107*q ≤ 20*p ∧ 5*p ≤ 28*q)) := by
  have h0 := hq.pos
  have h1 := pow_pos h0 s
  have h2 := pow_pos h0 (s+1)
  have hm : q^(s+2)*(p*q^(s+1))=p*q^(2*s+3) := by ring
  have ha := pq_odd_adj hp hq hqp hp2 s
  have hl : 3 ≤ q^(s+2) := le_trans (by omega : 3≤q) (Nat.le_self_pow (by omega) _)
  have huv : q^(s+2)<p*q^(s+1) := by rw [pow_succ'];gcongr
  have hz : p*q^s ≤ q^(s+2) := by rw [pow_add,mul_comm];gcongr
  obtain ⟨h8,h3,h6⟩ := pq_power_bounds hp hq hq5 hqp hl huv hz hm ha he
  have hb {m : ℕ} (h : p*q^(s+1)< m*q^(s+2)) : p< m*q := by
    rw [pow_succ' q (s+1),← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h (by omega)
  have hd (h : 3*q^(s+2)<p*q^(s+1)) : 3*q<p := by
    rw [pow_succ' q (s+1),← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h (by omega)
  refine ⟨hb h8,or_iff_not_imp_left.mpr (fun h => hd (h3 ?_)),fun hh => ⟨hb (h6 hh),?_⟩⟩
  · rw [← mul_assoc,show q^(s+2)=q^2*q^s by ring]
    gcongr;omega
  intro h hp3
  have ho : Odd (q^(s+2)*(p*q^(s+1))) := by
    rw [hm];exact (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)).pow
  have hn : ¬3 ∣ q^(s+2)*(p*q^(s+1)) := by rw [hm];exact pq_free hp hq hq5 hqp _
  have hg : 3*(p*q^s)+2 ≤ q^(s+2) := by
    rw [show q^(s+2)=q^2*q^s by ring]
    nlinarith [Nat.mul_le_mul_right (q^s) h]
  have hv : 3*q^(s+2)<p*q^(s+1) := by
    rw [pow_succ' q (s+1),← mul_assoc];gcongr
  obtain ⟨ha1,ha2⟩ := middle_third ho hn hh hv (by
    intro x hx hy;have := ha x hx hy;omega) (by rwa [hm])
  rw [pow_succ' q (s+1),← mul_assoc,← mul_assoc] at ha1 ha2
  exact ⟨le_of_mul_le_mul_right ha1 h2, le_of_mul_le_mul_right ha2 h2⟩


lemma pq_odd_choose {q : ℕ} (hq : q.Prime) (ho : Odd q) (p : ℕ) :
    D (p*q) (3*q^2) ≡ (q:ℤ)^2*(3*↑((p/q).choose 3)) [ZMOD (q:ℤ)^3] := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 := hq.pos
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div (n:=p*q) (k:=3*q*q) (p:=q)
  have h2 := Choose.choose_modEq_choose_mod_mul_choose_div (n:=p) (k:=3*q) (p:=q)
  rw [Nat.mul_mod_left,Nat.mul_mod_left,Nat.mul_div_cancel _ h0,Nat.mul_div_cancel _ h0,Nat.choose_zero_right,Nat.cast_one,one_mul] at h1
  rw [Nat.mul_mod_left,Nat.mul_div_cancel _ h0,Nat.choose_zero_right,Nat.cast_one,one_mul] at h2
  rw [mul_assoc,← sq] at h1
  have he : Even (3*q^2-1) := by
    obtain ⟨v,hv⟩ := (by decide : Odd 3).mul (ho.pow (n:=2))
    exact ⟨v,by omega⟩
  rw [D,he.neg_one_pow,one_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_comm 3,mul_assoc]
  have h := ((h1.trans h2).mul_left 3).mul_left' (c:=(q:ℤ)^2)
  rw [← pow_succ] at h
  exact h

lemma pq_odd_lead {p q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (h : 3*q<p) :
    inner q 1 3 p ≡ -((q:ℤ)^2*(3*↑((p/q).choose 3))) - ↑(p*q^2) [ZMOD (q:ℤ)^3] := by
  have ho := hq.odd_of_ne_two (by omega)
  have h0 := hq.pos
  have hp0 : 0<p := by omega
  have h1 : 3*q^2+1 < p*q := by nlinarith
  have h2 : 3*q+1 < p*q^2 := by nlinarith [Nat.le_mul_of_pos_right p (by positivity : 0<q^2)]
  have h3 := F_first (d:=p*q^2) (b:=2) (e:=3*q) hq (dvd_mul_left _ _) (by positivity)
    (by omega) (dvd_mul_left _ _) (by nlinarith)
  have h4 := F_D_mod (x:=p*q) (y:=3*q^2) (a:=1) (b:=2) hq (by decide) (by decide)
    (by simp) (dvd_mul_left _ _) (by positivity) (by positivity)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,pow_one]
  rw [G_swap,G_swap (3*q),G_F (by nlinarith : 1<3*q^2) h1,G_F (by omega : 1<3*q) h2,← sub_eq_add_neg]
  exact (h4.trans (pq_odd_choose hq ho p)).neg.sub h3

def pqOddTest (p q : ℕ) : Prop :=
  if 3*q<p then (q:ℤ) ∣ 2*(p:ℤ)+↑(3*p/q)-3*↑((p/q).choose 3)
  else (q:ℤ)^3 ∣ (q:ℤ)^2*(↑(3*p)+↑(3*p/q))+inner q 1 3 p

lemma pq_odd_test {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (h : (q:ℤ)^3 ∣ interior q 1 3 p) : pqOddTest p q := by
  have h0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 := inner_three hq (hq.odd_of_ne_two (by omega)) (by omega : q < 3*p)
  rw [inner_prime_sum hp] at h
  rw [← Int.modEq_zero_iff_dvd] at h
  rw [pqOddTest]
  split
  next hh =>
    have h2 := (h1.add (pq_odd_lead hq hq5 hh)).symm.trans h
    have h3 : (q:ℤ)^3 ∣ (q:ℤ)^2*(2*(p:ℤ)+↑(3*p/q)-3*↑((p/q).choose 3)) := by
      convert! Int.modEq_zero_iff_dvd.mp h2 using 1
      push_cast
      ring
    rwa [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero 2 h0)] at h3
  exact Int.modEq_zero_iff_dvd.mp ((h1.add_right _).symm.trans h)


lemma pq_between {q x k : ℕ} (hl : k*q<x) (hu : x<(k+1)*q) : ¬ q ∣ x := by
  rintro ⟨m,rfl⟩
  rw [mul_comm q m] at hl hu
  have := lt_of_mul_lt_mul_right hl (Nat.zero_le _)
  have := lt_of_mul_lt_mul_right hu (Nat.zero_le _)
  omega

lemma pq_odd_big {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (h29 : 29 ≤ q)
    (hl : 107*q ≤ 20*p) (hu : 5*p ≤ 28*q) (he : a (p*q^(2*s+3))=1) : False := by
  have h0 := hq.pos
  have h1 : avoids q 1 p := by
    rw [avoids,pow_one]
    exact .inr ⟨pq_between (k:=5) (by omega) (by omega),pq_between (k:=5) (by omega) (by omega)⟩
  have h2 : avoids q 1 (3*p) := by
    rw [avoids,pow_one]
    exact .inr ⟨pq_between (k:=16) (by omega) (by omega),pq_between (k:=16) (by omega) (by omega)⟩
  rw [show 2*s+3=1+2*s+2 by omega] at he
  have hh := pq_odd_test hp hq (by omega) (by omega)
    (pq_seed hp hq (by omega) (by omega) (by decide) (by omega) h1 h2 he)
  have h5 : p/q=5 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have h16 : 3*p/q=16 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [pqOddTest,if_pos (by omega : 3*q<p),h5,h16,show Nat.choose 5 3=10 by decide] at hh
  have hd : q ∣ 2*(p-7) := by
    have : (q:ℤ) ∣ ↑(2*(p-7):ℕ) := by
      convert! hh using 1
      omega
    exact_mod_cast this
  exact pq_between (x:=p-7) (k:=5) (q:=q) (by omega) (by omega)
    ((hq.dvd_or_dvd hd).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))


def pqOddExceptions (p q : ℕ) : Prop :=
  (p=19 ∧ q=7) ∨ (p=31 ∧ q=7) ∨ (p=23 ∧ q=11)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
lemma pq_odd_finite : ∀ j : Fin 29, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 225, j.val < i.val → i.val < j.val^2 → i.val < 8*j.val →
    (j.val^2 ≤ 6*i.val ∨ 3*j.val< i.val) → i.val.Prime → pqOddTest i.val j.val →
      pqOddExceptions i.val j.val ∨ (19 ≤ j.val ∧
        (6*j.val ≤ i.val ∨ (3*i.val+2 ≤ j.val^2 ∧ 3*j.val< i.val ∧ 20*i.val<107*j.val))) := by
  simp only [pqOddTest,pqOddExceptions,inner,sum_range_succ,sum_range_zero,G,B,F,choose_short,ite_prop_iff_or]
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
lemma pq_odd_five {p q : ℕ} (hp : p.Prime) (h : pqOddExceptions p q) :
    avoids q 2 p ∧ avoids q 2 (3*p) ∧ ¬(q:ℤ)^5 ∣ interior q 3 3 p := by
  rw [inner_prime_sum hp]
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [avoids,inner,sum_range_succ,sum_range_zero,G,B,F,choose_short] <;> decide +kernel


theorem pq_odd_done {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (s : ℕ) : a (p*q^(2*s+3))≠1 := by
  intro he
  obtain ⟨h8,h3,h6⟩ := pq_odd_shape hp hq hq5 hqp hp2 he
  by_cases h29 : 29≤q
  · have hu : 640 ≤ q^(s+2) := le_trans (by nlinarith : 640 ≤ q^2)
      (Nat.pow_le_pow_right hq.pos (by omega))
    obtain ⟨hh,hw⟩ := h6 hu
    obtain ⟨hl,hr⟩ := hw (by nlinarith) (by rcases h3 with h|h <;> nlinarith)
    exact pq_odd_big hp hq h29 hl hr he
  by_cases hs : s<2
  · obtain ⟨h1,h2⟩ := pq_test_odd ⟨q,by omega⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h8 hp
    interval_cases s
    · exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 41) (by decide : Nat.Prime 29) h1
    exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 41) (by decide : Nat.Prime 29) h2
  have he' := he
  rw [show 2*s+3=1+2*s+2 by omega] at he'
  have ht := pq_odd_test hp hq hq5 hqp (pq_seed_auto hp hq hq5 hqp hp2 (by omega) he')
  have hx := pq_odd_finite ⟨q,by omega⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h8 h3 hp ht
  dsimp only at hx
  rcases hx with h|⟨h19,h⟩
  · obtain ⟨ha,hb,hn⟩ := pq_odd_five hp h
    rw [show 2*s+3=3+2*(s-1)+2 by omega] at he
    exact hn (pq_seed hp hq hq5 hqp (by decide) (by omega) ha hb he)
  have hu : 640 ≤ q^(s+2) := le_trans (by norm_num : 640 ≤ 19^3)
    ((Nat.pow_le_pow_left h19 _).trans (Nat.pow_le_pow_right hq.pos (by omega)))
  obtain ⟨hh,hw⟩ := h6 hu
  rcases h with h|⟨h1,h2,h3'⟩
  · omega
  exact h3'.not_ge (hw h1 h2).1


lemma G_next_sq {p u v : ℕ} (hp : p.Prime) (hu : 0 < u) (hv : 0 < v) (hvp : v < p^2) :
    G (u*p^3) (v*p) ≡ ↑(u*p^3) [ZMOD (p:ℤ)^4] := by
  have h0 := hp.pos
  have h1 := hp.one_lt
  have hv' : 1 < v*p := by nlinarith
  have hv2 : v*p+1 < p^3 := by nlinarith [Nat.mul_le_mul_right p hvp]
  have hp2 : p^2 < p^3 := by exact pow_lt_pow_right₀ hp.one_lt (by decide)
  have hu' := Nat.le_mul_of_pos_left (p^3) hu
  rw [G,B,if_neg hv'.ne',if_neg (by omega : u*p^3 ≠ 1),
    show F (v*p) (u*p^3) = 0 by simp [F,Nat.choose_eq_zero_of_lt (by omega : v*p < u*p^3-1)],
    sub_zero,sub_zero,add_zero]
  exact F_first hp (dvd_mul_left (p^3) u) (by positivity) hv' (dvd_mul_left _ _) (by omega)

lemma inner_four_sq {p u v : ℕ} (hp : p.Prime) (ho : Odd p) (hu : 0 < u) (hv : 0 < v)
    (hup : u < p^2) (hvp : v < p^2) :
    inner p 2 u v ≡ (p:ℤ)^2*((D u v - D v u)+p*((u:ℤ)-v)) [ZMOD (p:ℤ)^4] := by
  have h := ((G_next_sq hp hu hv hvp).add (G_twodigit hp ho hu hv (by decide : 2 ≤ 2))).sub
    (G_next_sq hp hv hu hup)
  simp only [inner,sum_range_succ,sum_range_zero,zero_add,show 2-1=1 by decide,
    Nat.sub_self,Nat.sub_zero,pow_one]
  rw [G_swap (u*p) (v*p^3),← sub_eq_add_neg]
  convert! h using 1
  push_cast
  ring


lemma pq_fourth_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (h : 3*p<q^2) (hd : (q:ℤ)^4 ∣ interior q 2 3 p) :
    (q:ℤ)^2 ∣ (↑p+1)*(4*↑q-↑p*(↑p-4)) := by
  have ho := hq.odd_of_ne_two (by omega)
  have hp0 := hp.pos
  have h0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have h1 := inner_four_sq hq ho (by omega : 0<3*p) (by decide : 0<1) h (by omega)
  have h2 := inner_four_sq hq ho (by decide : 0<3) hp0 (by omega) (by omega)
  have h3 : interior q 2 3 p ≡ (q:ℤ)^2*(central 3 p+q*(2*(p:ℤ)+2)) [ZMOD (q:ℤ)^4] := by
    rw [inner_prime_sum hp,central,prime_anti hp (fun f g => D (3*g) f - D f (3*g)),mul_one]
    convert! h1.add h2 using 1
    push_cast
    ring
  have h4 := Int.modEq_zero_iff_dvd.mp (h3.symm.trans (Int.modEq_zero_iff_dvd.mpr hd))
  rw [show 4=2+2 by decide,pow_add,mul_dvd_mul_iff_left (pow_ne_zero 2 h0)] at h4
  have h5 := dvd_mul_of_dvd_right h4 2
  rw [mul_add,central_prime hp (by omega)] at h5
  convert! h5 using 1
  ring

lemma pq_second_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (h : (q:ℤ)^2 ∣ interior q 0 3 p) : q ∣ p-4 ∨ q ∣ p+1 := by
  have h0 : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hh := Int.modEq_zero_iff_dvd.mp ((interior_zero hq (by decide : 0<3) p).symm.trans
    (Int.modEq_zero_iff_dvd.mpr h))
  rw [sq,mul_dvd_mul_iff_left h0] at hh
  have ht := dvd_mul_of_dvd_right hh 2
  rw [central_prime hp (by omega),neg_mul,neg_mul,dvd_neg,← Nat.cast_ofNat (R:=ℤ) (n:=4),
    ← Nat.cast_sub (by omega : 4 ≤ p)] at ht
  have hd : q ∣ p*(p-4)*(p+1) := by exact_mod_cast ht
  rw [hq.dvd_mul,hq.dvd_mul,Nat.prime_dvd_prime_iff_eq hq hp] at hd
  exact hd.imp_left (fun h => h.resolve_left hqp.ne)


lemma pq_even_algebra {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h18 : 18 ≤ q) (hqp : q<p)
    (h8 : q^2 < 8*p) (h : 3*p<q^2)
    (h2 : (q:ℤ)^2 ∣ (↑p+1)*(4*↑q-↑p*(↑p-4))) : False := by
  have hh := Nat.prime_iff_prime_int.mp hq
  have hn : ¬(q:ℤ) ∣ (p:ℤ) := by
    exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp.ne)
  have hq4 : (q:ℤ) ∣ 4*↑q := dvd_mul_left _ _
  have hd : (q:ℤ) ∣ (p:ℤ)-4 := by
    by_contra h'
    have hu : ¬(q:ℤ) ∣ 4*↑q-↑p*(↑p-4) := by
      rw [dvd_sub_right hq4,hh.dvd_mul]
      simp [hn,h']
    have hv := hh.pow_dvd_of_dvd_mul_right 2 hu h2
    have hw : q^2 ∣ p+1 := by exact_mod_cast hv
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hw
  have he : ¬(q:ℤ) ∣ (p:ℤ)+1 := by
    intro he'
    have h5 : (q:ℤ) ∣ 5 := by convert! dvd_sub he' hd using 1;ring
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<q) (by exact_mod_cast h5)
  have hy := hh.pow_dvd_of_dvd_mul_left 2 he h2
  have hz : (q:ℤ)^2 ∣ 4*((p:ℤ)-4-q) := by
    convert! dvd_neg.mpr (dvd_add hy (pow_dvd_pow_of_dvd hd 2)) using 1
    ring
  have hu : ¬(q:ℤ) ∣ 4 := by exact_mod_cast Nat.not_dvd_of_pos_of_lt (by decide : 0<4) (by omega : 4<q)
  have hw := hh.pow_dvd_of_dvd_mul_left 2 hu hz
  have hl : q+4<p := by nlinarith
  have hv : q^2 ∣ p-4-q := by
    rw [← Nat.cast_ofNat (R:=ℤ) (n:=4),← Nat.cast_sub (by omega : 4≤p),
      ← Nat.cast_sub (by omega : q≤p-4)] at hw
    exact_mod_cast hw
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hv


lemma pq_avoid_front {p q : ℕ} (h18 : 18 ≤ q) (hqp : q<p)
    (h1 : q ∣ p-4 ∨ q ∣ p+1) : ¬q ∣ p-1 ∧ ¬q ∣ 3*p-1 := by
  constructor
  · intro h
    rcases h1 with h1|h1
    · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub h h1)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub h1 h)
  intro h
  rcases h1 with h1|h1
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub h (dvd_mul_of_dvd_right h1 3))
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (Nat.dvd_sub (dvd_mul_of_dvd_right h1 3) h)

set_option maxHeartbeats 800000 in
lemma pq_four_front {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h18 : 18 ≤ q) (hqp : q<p)
    (h : 3*p+1<q^2) (he : a (p*q^4)=1) : (q:ℤ)^4 ∣ interior q 2 3 p := by
  have hq5 : 5 ≤ q := by omega
  have hd := pq_seed_lt (b:=0) (i:=1) hp hq hq5 hqp (by decide) (by decide) h he
  obtain ⟨hp1,hp3⟩ := pq_avoid_front h18 hqp (pq_second_mod hp hq hq5 hqp hd)
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have hs := split_boundary (k:=0) hq hc hp.pos 2 (pq_free hp hq hq5 hqp 4)
  rw [pow_zero,one_mul,pow_one,show 2+2=4 by decide,he,sub_self] at hs
  have hq4 : 3*p+1<q^4 := h.trans_le (Nat.pow_le_pow_right hq.pos (by decide))
  have hb {u v : ℕ} (hu : 0<u) (hv : 1<v) (hv' : v≤3*p) (hn : ¬q ∣ v-1) :
      (q:ℤ)^4 ∣ G (u*q^4) v := by
    rw [G_F hv (by have := Nat.le_mul_of_pos_left (q^4) hu;omega)]
    exact Int.modEq_zero_iff_dvd.mp (F_mod hq (dvd_mul_left _ _) (by have := hq.pos;positivity) hv hn)
  rw [show interior q 2 3 p = -boundary q 4 3 p by omega,dvd_neg,boundary,
    prime_anti hp (fun f g => G (3*g*q^4) f - G (f*q^4) (3*g)),one_mul,mul_one,
    G_unit (show 2<3*p*q^4 by have := Nat.le_mul_of_pos_left (q^4) (by omega : 0<3*p);omega)]
  have hq0 := hb (by decide : 0<1) (by omega : 1<3*p) le_rfl hp3
  rw [one_mul] at hq0
  exact dvd_add (dvd_sub (dvd_zero _) hq0)
    (dvd_sub (hb (by decide) (by omega) (by omega) hp1) (hb hp.pos (by decide) (by omega)
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))))


lemma pq_even_adj {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q<p) (hp2 : p<q^2)
    (s x : ℕ) (hd : x ∣ p*q^s*q^(s+2)) (hx : x<q^(s+2)) :
    x=p*q^s ∨ x≤q^(s+1) := by
  rw [show p*q^s*q^(s+2)=p*q^(2*s+2) by ring] at hd
  obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
  have h0 := hq.pos
  rcases hp.eq_one_or_self_of_dvd b hb with rfl|rfl
  · rw [one_mul] at *
    right
    apply Nat.pow_le_pow_right h0
    by_contra! h
    exact hx.not_ge (Nat.pow_le_pow_right h0 h)
  rcases lt_trichotomy j s with h|h|h
  · right
    exact (Nat.mul_le_mul_right _ hp2.le).trans
      (by rw [← pow_add];exact Nat.pow_le_pow_right h0 (by omega))
  · exact .inl (by rw [h])
  exfalso
  exact hx.not_ge (calc
    q^(s+2) = q*q^(s+1) := pow_succ' _ _
    _ ≤ b*q^j := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right h0 h))

lemma pq_even_shape {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (he : a (p*q^(2*s+2))=1) :
    q^2<8*p ∧ ((q<18 ∧ p<6*q) ∨ (18≤q ∧ 3*p+1<q^2)) := by
  have h0 := hq.pos
  have h1 := pow_pos h0 s
  have hm : p*q^s*q^(s+2)=p*q^(2*s+2) := by ring
  have hu : 3 ≤ p*q^s := le_trans (by omega : 3 ≤ p) (Nat.le_mul_of_pos_right _ h1)
  have huv : p*q^s < q^(s+2) := by rw [pow_add,mul_comm p];gcongr
  have hz : q^(s+1) ≤ p*q^s := by rw [pow_succ'];gcongr
  obtain ⟨h8,h3,_⟩ := pq_power_bounds hp hq hq5 hqp hu huv hz hm (pq_even_adj hp hq hqp hp2 s) he
  rw [show q^(s+2)=q^2*q^s by ring,← mul_assoc] at h8
  refine ⟨lt_of_mul_lt_mul_right h8 (by omega),?_⟩
  by_cases hh : p<6*q
  · by_cases hq' : q<18
    · exact .inl ⟨hq',hh⟩
    right
    exact ⟨by omega,by nlinarith⟩
  have ht := h3 (by rw [pow_succ',← mul_assoc];gcongr;omega)
  rw [show q^(s+2)=q^2*q^s by ring,← mul_assoc] at ht
  have hlt := lt_of_mul_lt_mul_right ht (by omega)
  have hq' : 18 ≤ q := by by_contra! h; nlinarith
  exact .inr ⟨hq',odd_step ((by decide : Odd 3).mul (hp.odd_of_ne_two (by omega)))
    (hq.odd_of_ne_two (by omega)).pow hlt⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma pq_even_finite : ∀ j : Fin 18, 5 ≤ j.val → j.val.Prime →
    ∀ i : Fin 103, j.val < i.val → i.val < j.val^2 → i.val < 6*j.val → j.val^2 < 8*i.val →
      (j.val ∣ i.val-4 ∨ j.val ∣ i.val+1) → i.val.Prime →
      (i.val=11 ∧ j.val=7) ∨
      ¬(j.val:ℤ)^4 ∣ inner j.val 2 (3*i.val) 1 + inner j.val 2 3 i.val := by
  simp only [inner,sum_range_succ,sum_range_zero,G,B,F,choose_short]
  decide +kernel


lemma pq_even_low {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (h8 : q^2<8*p) (h18 : q<18) (h6 : p<6*q) (hs : 1≤ s)
    (he : a (p*q^(2*s+2))=1) : False := by
  by_cases hs3 : s<3
  · obtain ⟨h1,h2⟩ := pq_test_even ⟨q,h18⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h6 h8 hp
    interval_cases s
    · exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 31) (by decide : Nat.Prime 17) h1
    exact pq_fail hp hq hq5 hqp he (by decide : Nat.Prime 31) (by decide : Nat.Prime 17) h2
  have h2 := pq_seed_auto (b:=0) (i:=s) hp hq hq5 hqp hp2 (by omega) (by simpa using he)
  have h4 := pq_seed_auto (b:=2) (i:=s-1) hp hq hq5 hqp hp2 (by omega)
    (by rwa [show 2+2*(s-1)+2=2*s+2 by omega])
  rw [inner_prime_sum hp] at h4
  obtain ⟨hp',hq'⟩ := (pq_even_finite ⟨q,h18⟩ hq5 hq ⟨p,by omega⟩ hqp hp2 h6 h8
    (pq_second_mod hp hq hq5 hqp h2) hp).resolve_right (not_not.mpr h4)
  dsimp only at hp' hq'
  subst p q
  rw [show 2*s+2=6+2*(s-3)+2 by omega] at he
  exact pq_eight (pq_seed hp hq hq5 hqp (by decide : 1≤1) (by omega)
    (by unfold avoids;decide) (by unfold avoids;decide) he)


theorem pq_even_done {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hqp : q<p)
    (hp2 : p<q^2) (hs : 1 ≤ s) : a (p*q^(2*s+2))≠1 := by
  intro he
  obtain ⟨h8,h⟩ := pq_even_shape hp hq hq5 hqp hp2 he
  rcases h with ⟨h18,h6⟩|⟨h18,h⟩
  · exact pq_even_low hp hq hq5 hqp hp2 h8 h18 h6 hs he
  apply pq_even_algebra hp hq h18 hqp h8 (by omega)
  apply pq_fourth_mod hp hq hq5 hqp (by omega)
  by_cases hs1 : s=1
  · subst s;exact pq_four_front hp hq h18 hqp h he
  exact pq_seed_lt (b:=2) (i:=s-1) hp hq hq5 hqp (by decide) (by omega) h
    (by rwa [show 2+2*(s-1)+2=2*s+2 by omega])

theorem prime_between_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqp : q<p) (hp2 : p<q^2) (r : ℕ) : a (p*q^r)≠1 := by
  by_cases hr : r<3
  · interval_cases r
    · simpa using prime_cofactor hp (by omega) 0
    · simpa [mul_comm] using larger_power hp hq (by omega) (by omega) hqp 1
    intro he
    have := ((prime_times_square hp hq).mp he).1
    omega
  rcases Nat.even_or_odd r with ⟨s,rfl⟩|⟨s,rfl⟩
  · rw [show s+s=2*(s-1)+2 by omega]
    exact pq_even_done hp hq hq5 hqp hp2 (by omega)
  rw [show 2*s+1=2*(s-1)+3 by omega]
  exact pq_odd_done hp hq hq5 hqp hp2 (s-1)


lemma chain_injective {q x y f i j : ℕ} (hq : q.Prime)
    (hx : x=f*q^i) (hy : y=f*q^j) (hl : x<q*y) (hu : y<q*x) : x=y := by
  have hlt {a b : ℕ} (h : f*q^a<q*(f*q^b)) : a≤b := by
    by_contra! hh
    rw [mul_left_comm,← pow_succ'] at h
    exact h.not_ge (Nat.mul_le_mul_left f (Nat.pow_le_pow_right hq.pos hh))
  rw [hx,hy] at hl hu
  rw [hx,hy,le_antisymm (hlt hl) (hlt hu)]

lemma chain_count {L q r : ℕ} (hq : q.Prime) (hL : 0<L) (S : Finset ℕ)
    (hd : ∀ x ∈ S, x ∣ L*q^r) (hs : ∀ x ∈ S, ∀ y ∈ S, x < q*y) :
    S.card ≤ L.divisors.card := by
  have h (x : ℕ) (hx : x ∈ S) : ∃ f : ℕ, f ∈ L.divisors ∧ ∃ i : ℕ, x=f*q^i := by
    obtain ⟨b,c,hb,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (hd x hx)
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp hc
    exact ⟨b,Nat.mem_divisors.mpr ⟨hb,hL.ne'⟩,j,rfl⟩
  choose! f hf hi using h
  apply Finset.card_le_card_of_injOn f hf
  intro x hx y hy he
  obtain ⟨i,hx'⟩ := hi x hx
  obtain ⟨j,hy'⟩ := hi y hy
  rw [he] at hx'
  exact chain_injective hq hx' hy' (hs x hx y hy) (hs y hy x hx)

lemma chain_triple {L q r x u v : ℕ} (hq : q.Prime) (hL : 0<L)
    (hm : u*v=L*q^r) (hx : x ∣ u*v) (hxu : x<u) (huv : u<v) (hvx : v<q*x) :
    3 ≤ L.divisors.card := by
  have hd : ∀ z ∈ ({x,u,v} : Finset ℕ), z ∣ L*q^r := by
    rw [← hm]
    simp [hx]
  have hs (z : ℕ) (hz : z ∈ ({x,u,v} : Finset ℕ)) : x≤z ∧ z≤v := by
    simp at hz;omega
  have hc := chain_count hq hL _ hd (by
    intro i hi j hj
    exact (hs i hi).2.trans_lt (hvx.trans_le (Nat.mul_le_mul_left _ (hs j hj).1)))
  simpa [hxu.ne,huv.ne,(hxu.trans huv).ne] using hc

lemma chain_four {L q r x u v y : ℕ} (hq : q.Prime) (hL : 0<L)
    (hm : u*v=L*q^r) (hxy : x*y=u*v) (hxu : x<u) (huv : u<v) (hyx : y<q*x) :
    4 ≤ L.divisors.card := by
  have hvy : v<y := by
    by_contra! h
    have := Nat.mul_lt_mul_of_lt_of_le hxu h (by omega : 0<v)
    omega
  have hd : ∀ z ∈ ({x,u,v,y} : Finset ℕ), z ∣ L*q^r := by
    rw [← hm]
    have h1 : x ∣ u*v := ⟨y,hxy.symm⟩
    have h2 : y ∣ u*v := ⟨x,hxy.symm.trans (mul_comm _ _)⟩
    simp [h1,h2]
  have hs (z : ℕ) (hz : z ∈ ({x,u,v,y} : Finset ℕ)) : x≤z ∧ z≤y := by
    simp at hz;omega
  have hc := chain_count hq hL _ hd (by
    intro i hi j hj
    exact (hs i hi).2.trans_lt (hyx.trans_le (Nat.mul_le_mul_left _ (hs j hj).1)))
  simpa [hxu.ne,huv.ne,(hxu.trans huv).ne,hvy.ne,(huv.trans hvy).ne,(hxu.trans (huv.trans hvy)).ne] using hc


lemma chain_bounds {L q r u v c d : ℕ} (hq : q.Prime) (hL : 0<L)
    (hm : u*v=L*q^r) (huv : u<v) (hv : v<c*u)
    (hx : ∃ x : ℕ, x ∣ u*v ∧ x<u ∧ u<d*x) :
    (c*d ≤ q → 3 ≤ L.divisors.card) ∧ (c*d^2 ≤ q → 4 ≤ L.divisors.card) := by
  obtain ⟨x,hx,hxu,hux⟩ := hx
  have hvx : v<c*d*x := hv.trans_le (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hux.le)
  constructor
  · exact fun h => chain_triple hq hL hm hx hxu huv (hvx.trans_le (Nat.mul_le_mul_right x h))
  intro h
  obtain ⟨y,hy⟩ := hx
  have hxy : x*y<x*(q*x) := calc
    x*y = u*v := hy.symm
    _ < d*x*(c*d*x) := Nat.mul_lt_mul_of_lt_of_le hux hvx.le (by omega)
    _ = x*(c*d^2*x) := by ring
    _ ≤ x*(q*x) := by gcongr
  exact chain_four hq hL hm hy.symm hxu huv (lt_of_mul_lt_mul_left hxy (by omega))

theorem chain_center {L q r : ℕ} (hq : q.Prime) (hL : 0<L)
    (ho : Odd (L*q^r)) (h3 : ¬3 ∣ L*q^r) (hl : 10616832 ≤ L*q^r)
    (hn : ∀ z : ℕ, z^2 ≠ L*q^r) (he : a (L*q^r)=1) :
    (6912 ≤ q → 3 ≤ L.divisors.card) ∧ (7962624 ≤ q → 4 ≤ L.divisors.card) ∧
      (108 ≤ q → L.divisors.card ≤ 3 → ∃ u v : ℕ, u*v=L*q^r ∧ 3*u<v ∧ v<6*u) := by
  have hnp : ¬(L*q^r).Prime := fun h => prime_cofactor h
    (by intro h';exact h3 (h' ▸ dvd_refl _)) 0 (by simpa using he)
  obtain ⟨u,v,hm,hu,huv,ha⟩ := central_factors (by omega) hnp
  have hu' : u<v := huv.lt_of_ne (by rintro rfl;exact hn u (by rwa [sq]))
  rw [← hm] at ho h3 hl he ha
  have h8 := (central_wide (k:=0) ho h3 hu ha (by simpa using he)).resolve_right (by omega)
  have h1152 : 1152 ≤ u := by
    by_contra! h
    have : v<9216 := by omega
    nlinarith [Nat.mul_le_mul h this.le]
  obtain ⟨h6,hx⟩ := middle_force ho h3 h1152 huv ha he
  obtain ⟨h1,h2⟩ := chain_bounds hq hL hm hu' h6 hx
  refine ⟨h1,h2,?_⟩
  intro hq' hcard
  refine ⟨u,v,hm,?_,h6⟩
  by_contra! h
  have hv : v<3*u := h.lt_of_ne (by
    intro h'; exact h3 (dvd_mul_of_dvd_right (show 3 ∣ v by rw [h'];exact dvd_mul_right _ _) _))
  have hx6 : ∃ x : ℕ, x ∣ u*v ∧ x<u ∧ u<6*x := by
    by_contra! hh
    exact odd_divisor_gap ho h3 rfl (by omega) huv hv (.inl hh) he
  have := (chain_bounds hq hL hm hu' hv hx6).2 hq'
  omega


lemma prime_pair_nonsquare {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (ha : Odd a) (x : ℕ) : x^2 ≠ p^a*q^b := by
  intro hx
  have h := congrArg (fun n : ℕ => n.factorization p) hx
  have hp0 := hp.pos
  have hq0 := hq.pos
  simp only [Nat.factorization_mul (by positivity : p^a ≠ 0) (by positivity : q^b ≠ 0),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    hp.factorization_self,hq.factorization,Finsupp.single_eq_of_ne hne,mul_zero,add_zero,mul_one] at h
  obtain ⟨u,hu⟩ := ha
  omega

theorem rough_prime_times_power {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hbig : 6912 ≤ q) (r : ℕ) : a (p*q^r)≠1 := by
  rcases lt_trichotomy p q with h|h|h
  · exact larger_power hq hp (by omega) hp3 h r
  · subst p
    rw [← pow_succ']
    exact prime_power hq (by omega) (by omega)
  by_cases hr : r=0
  · simpa [hr] using prime_cofactor hp hp3 0
  have h1 : q ≤ q^r := Nat.le_self_pow hr _
  have hl : 10616832 ≤ p*q^r := by nlinarith [Nat.mul_le_mul hbig (hbig.trans h1)]
  have hn : ∀ z : ℕ, z^2 ≠ p*q^r := by
    simpa only [pow_one] using prime_pair_nonsquare (a:=1) (b:=r) hp hq h.ne' (by decide)
  intro he
  have hc := (chain_center hq hp.pos ((hp.odd_of_ne_two (by omega)).mul
    (hq.odd_of_ne_two (by omega)).pow) (pq_free hp hq (by omega) h r) hl hn he).1 hbig
  rw [hp.divisors] at hc
  have := hp.one_lt
  simp [show (1:ℕ) ≠ p by omega] at hc

theorem rough_square_times_odd {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hbig : 7962624 ≤ q) (hr : Odd r) : a (p^2*q^r)≠1 := by
  by_cases h : p=q
  · subst p
    rw [← pow_add];exact prime_power hq (by omega) (by omega)
  have h1 : q ≤ q^r := Nat.le_self_pow hr.pos.ne' _
  have hl : 10616832 ≤ p^2*q^r := by nlinarith [Nat.mul_le_mul (by nlinarith : 25≤p^2) (hbig.trans h1)]
  have hn : ∀ z : ℕ, z^2 ≠ p^2*q^r := by
    rw [mul_comm]
    exact prime_pair_nonsquare hq hp (Ne.symm h) hr
  have h3 : ¬3 ∣ p^2*q^r := by
    intro he
    rcases Nat.prime_three.dvd_or_dvd he with h|h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  intro he
  have hc := (chain_center hq (pow_pos hp.pos _) ((hp.odd_of_ne_two (by omega)).pow.mul
    (hq.odd_of_ne_two (by omega)).pow) h3 hl hn he).2.1 hbig
  rw [Nat.divisors_prime_pow hp,card_map,card_range] at hc
  omega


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

lemma rel_difference {b j t W f g m : ℕ} (ht : t=3^(b+j)) (ht3 : 2<t)
    (hf : 0<f) (hg : 0<g) (hw : 1<f → f-1 ∣ W ∧ f+1 ∣ W)
    (h1 : (3:ℤ)^m ∣ frontBlock b j W f g) (h2 : (3:ℤ)^m ∣ rearBlock b j W f g) :
    G (t*g) f*W ≡ (frontBlock b j W f g - rearBlock b j W f g)*(-(t:ℤ))
      [ZMOD (t:ℤ)*3^(j+1+m)] := by
  have hh := ht3.trans_le (Nat.le_mul_of_pos_right _ hg)
  by_cases he : f=1
  · simp [he,frontBlock,rearBlock,G_unit hh]
  have hf1 : 1<f := by omega
  rw [G,if_neg he,if_neg (by omega : t*g ≠ 1),sub_zero,add_zero,B,sub_mul,sub_mul]
  exact (rel_mod_scale ht (rel_front_block ht hf1 hg (hw hf1).1) h1).sub
    (rel_mod_scale ht (rel_rear_block ht hf1 hg (hw hf1).2) h2)

theorem relative_sum {M k b j W m : ℕ} (hM : 0<M) (h3 : ¬3 ∣ M)
    (hb : k+1=b+j) (hw : ∀ f : ℕ, f ∣ M → 1<f → f-1 ∣ W ∧ f+1 ∣ W)
    (hd : ∀ f g : ℕ, f*g=M →
      (3:ℤ)^m ∣ frontBlock b j W f g ∧ (3:ℤ)^m ∣ rearBlock b j W f g)
    (he : a (3^k*M)=1) :
    (3:ℤ)^(j+1+m) ∣ ∑ z ∈ M.divisorsAntidiagonal,
      (frontBlock b j W z.1 z.2 - rearBlock b j W z.1 z.2) := by
  let t := 3^(k+1)
  have ht : t=3^(b+j) := by rw [← hb]
  have ht3 : 2<t := by dsimp [t];rw [pow_succ'];have := pow_pos (by decide : 0<3) k;omega
  have hh : (∑ z ∈ M.divisorsAntidiagonal, G (t*z.2) z.1*W) ≡
      (∑ z ∈ M.divisorsAntidiagonal, (frontBlock b j W z.1 z.2 - rearBlock b j W z.1 z.2)*(-(t:ℤ)))
      [ZMOD (t:ℤ)*3^(j+1+m)] := by
    apply Int.ModEq.sum
    intro z hz
    have h := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact rel_difference ht ht3 (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hz))
      (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hz))
      (hw _ ⟨_,h.symm⟩) (hd _ _ h).1 (hd _ _ h).2
  have hr := residual (k:=k) hM h3
  rw [he,sub_self] at hr
  rw [← sum_mul,← sum_mul,← hr,zero_mul,Int.modEq_iff_dvd,sub_zero,mul_neg,dvd_neg,
    mul_comm _ (t:ℤ),mul_dvd_mul_iff_left (by omega : (t:ℤ)≠0)] at hh
  exact hh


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


set_option exponentiation.threshold 2200 in
lemma five_exp {u l c x : ℕ} (hx : 2000 ≤ x)
    (h0 : (c*2000)^2*u^2000 < l^2000) (h1 : 2001^2*u ≤ 2000^2*l) :
    (c*x)^2*u^x < l^x := by
  induction x,hx using Nat.le_induction with
  | base => exact h0
  | succ x hx ih =>
    have hl : 0<l := by by_contra! h;rw [show l=0 by omega,zero_pow (by decide : 2000≠0)] at h0;omega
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
  large_factor : ∀ p L : ℕ, p.Prime → M=L*p → 2*p < 5*(3^(k+1)*L)
  odd_factor : ∀ p s L : ℕ, p.Prime → 0 < s → M=L*p^(2*s+1) → p ≤ 3^(k+1)*L
  paired_signs : ∀ f g D l : ℕ, 1 < f → 0 < g → f*g=M →
    min (3^(k+1)*g) f=D → 3^(k+1)*M=D*l → 3 ≤ D → 3*D ≤ 2*l →
    ∃ x y : ℕ, 1 < x ∧ 0 < y ∧ x*y=M ∧ G (3^(k+1)*y) x * G (3^(k+1)*g) f < 0 ∧
      cutoff D l < min (3^(k+1)*y) x
  odd_composite : k=0 → ∀ p L s : ℕ, p.Prime → 1 < L → L < p → Odd L →
    M=L*p^(2*s+1) → s=0 ∧ 3*L < p
  middle_factor : ∀ p L s : ℕ, p.Prime → 1 < L → Odd L → L < p → M=L*p^(2*s+1) →
    (p < 3^(k+1)*L ∧ L.minFac ≤ 3^(k+1)) ∨
    (s=0 ∧ 3^(k+1)*L < p ∧ 3^(k+1) < L.minFac ∧
      (256 ≤ 3^(k+1) → 2*L < p+1-3^(k+1)*L ∧ 2*(p+1-3^(k+1)*L)<5*L))
  tight_pair : closePair (3^(k+1)) M ∨ densePair (3^(k+1)) M
  tight_cross : Odd M → closePair (3^(k+1)) M ∨ crossNine (3^(k+1)) M
  all_lengths : ∀ L R A B : ℕ, L*R=M → (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) →
    ∃ i j : ℕ, i+j=L.primeFactorsList.length ∧ A^i < 9*3^(k+1)*R*B^j ∧
      3^(k+1)*A^j < 9*R*B^i
  all_odd_lengths : ∀ L R A B s : ℕ, L*R=M → 0 < A → 0 < B →
    (∀ q : ℕ, q.Prime → q ∣ L → A ≤ q ∧ q ≤ B) → L.primeFactorsList.length=2*s+1 →
    A^(s+1) < 9*3^(k+1)*R*B^s
  finite_bounds : ∀ p L r : ℕ, p.Prime → 0 < r → M=L*p^r →
    p < primeLimit (3^(k+1)) L ∧ r < exponentLimit p (3^(k+1)) L
  scale_window : ∀ b D R x y : ℕ, M=R*D^2 → x*y=R → b+3 ≤ x*D →
    9*x ≤ 3^(k+1)*y → commonScale (3^(k+1)) M b D → D ≤ rateLimit (3^(k+1)*R) R
  far_two : ∀ p q t : ℕ, p.Prime → q.Prime → p < q → M=p*q → t=3^(k+1) → t*p+1 < q →
    ((q:ℤ) ∣ ((p:ℤ)-t)*(p+t-1)*(t*p-1)+(p-1)*(t-1)) ∧
    (t < p → (p:ℤ) ∣ ((t:ℤ)-1)*↑((t*q+1)/p : ℕ)*(q+1)-
      (t-1)*t*↑(((q+1)/p).choose t)*(t*q+1)+q*(t*q+1)*(q+1))
  no_prime_square : k=0 → ∀ p q : ℕ, p.Prime → q.Prime → M≠p*q^2
  between_powers : k=0 → ∀ p q r : ℕ, p.Prime → q.Prime → 5 ≤ q → q<p → p<q^2 → M≠p*q^r
  chain_counts : k=0 → ∀ L q r : ℕ, q.Prime → 0<L → Odd M → M=L*q^r →
    10616832 ≤ M → (∀ z : ℕ, z^2 ≠ M) →
    (6912 ≤ q → 3 ≤ L.divisors.card) ∧ (7962624 ≤ q → 4 ≤ L.divisors.card) ∧
      (108 ≤ q → L.divisors.card ≤ 3 → ∃ u v : ℕ, u*v=M ∧ 3*u<v ∧ v<6*u)
  repeated_prime : k=0 → ∀ p q r : ℕ, p.Prime → q.Prime → M=p*q^r → q<6912
  square_odd_power : k=0 → ∀ p q r : ℕ, p.Prime → q.Prime → 5 ≤ p → Odd r → M=p^2*q^r → q<7962624
  relative : ∀ b j W m : ℕ, k+1=b+j →
    (∀ f : ℕ, f ∣ M → 1<f → f-1 ∣ W ∧ f+1 ∣ W) →
    (∀ f g : ℕ, f*g=M →
      (3:ℤ)^m ∣ frontBlock b j W f g ∧ (3:ℤ)^m ∣ rearBlock b j W f g) →
    (3:ℤ)^(j+1+m) ∣ ∑ z ∈ M.divisorsAntidiagonal,
      (frontBlock b j W z.1 z.2 - rearBlock b j W z.1 z.2)
  middle_pairs : ∀ p q t : ℕ, p.Prime → q.Prime → 5 ≤ p → M=p*q → t=3^(k+1) →
    p<t → t<q → 2*t<t*p+1-q → 2*(t*p+1-q)<5*t → middleTest p q ((p*q+1)/t)
  no_five : ∀ q : ℕ, q.Prime → 5<q → M≠5*q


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
    fun hd => rough_window hM h3 hd he,?_,proper_required h3 he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
  · intro p L hp hx
    exact lt_of_not_ge fun h => large_prime_gap hp (pos hx) (by rwa [← hx]) h (by rwa [← hx])
  · intro p s L hp hs hx
    exact le_of_not_gt fun h => odd_large_prime hp hs (pos hx) (cop hx) h (by rwa [← hx])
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
  · have h2 : M ≠ 2 := by intro h;exact hnp (h.symm ▸ Nat.prime_two)
    exact any_dense (by omega) h3 he
  · exact fun ho => odd_nine hM ho h3 he
  · exact fun _ _ _ _ hm h => any_length_window hM h3 hm h he
  · exact fun _ _ _ _ _ hm ha hb h hn => odd_any_length hM h3 hm ha hb h hn he
  · intro p L r hp hr hx
    have hp3 : p ≠ 3 := by
      intro h;apply h3;rw [hx,h];exact dvd_mul_of_dvd_right (dvd_pow_self _ hr.ne') _
    exact factor_limits hp hp3 (cop hx) hr (by rwa [← hx])
  · rintro b D R x y rfl hxy hx hy hc
    exact le_of_not_gt fun hd => scale_criterion h3 hd hxy hx hy hc he
  · rintro p q t hp hq hpq rfl ht hh
    have hp3 : p ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_right _ _)
    have hq3 : q ≠ 3 := fun h => h3 (by rw [h];exact dvd_mul_left _ _)
    exact ⟨variable_cubic hp hq hp3 hq3 hpq k ht hh he,
      fun htp => variable_digit hp hq hp3 hq3 hpq k ht htp hh he⟩
  · rintro rfl p q hp hq rfl
    obtain ⟨h,_⟩ := (prime_times_square hp hq).mp (by simpa using he)
    exact h3 (by rw [h];exact dvd_mul_right _ _)
  · rintro rfl p q r hp hq hq5 hqp hp2 rfl
    exact prime_between_powers hp hq hq5 hqp hp2 r (by simpa using he)
  · rintro rfl L q r hq hL ho rfl hl hn
    exact chain_center hq hL ho h3 hl hn (by simpa using he)
  · rintro rfl p q r hp hq rfl
    by_contra! h
    exact rough_prime_times_power hp hq (fun h' => h3 (by rw [h'];exact dvd_mul_right _ _)) h r
      (by simpa using he)
  · rintro rfl p q r hp hq hp5 hr rfl
    by_contra! h
    exact rough_square_times_odd hp hq hp5 h hr (by simpa using he)
  · intro b j W m hb hw hd
    exact relative_sum hM0 h3 hb hw hd he
  · rintro p q t hp hq hp5 rfl ht hpt htq hl hu
    exact rel_middle hp hq hp5 ht hpt htq hl hu he
  · rintro q hq h5 rfl
    exact five_times_prime hq h5 k he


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
