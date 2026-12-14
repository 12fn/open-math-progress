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

lemma opposing_exists {M k f g D l b : ℕ} (h3 : ¬3 ∣ M)
    (he : a (3^k*M)=1) (hf : 1 < f) (hg : 0 < g) (hfg : f*g=M)
    (hD : min (3^(k+1)*g) f = D) (hp : 3^(k+1)*M = D*l)
    (hd : 3 ≤ D) (hl : 3*D ≤ 2*l)
    (hb : 9*b^2 ≤ D*l) (hc : ∑ i ∈ Ico 1 (b+1), mag (D*l) i < mag (D*l) D) :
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
    apply abs_G_small ht (by omega) h2
    · rw [← hp,← hz'];dsimp [t];ring
    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ht' z hz) 2)).trans hb
  have hj : |w (f,g)| = (mag (D*l) D : ℤ) :=
    abs_G_big ht hf hg hd hl (by rw [← hp,← hfg];dsimp [t];ring) hD
  rw [hj] at hw
  rw [← Nat.cast_sum] at hle
  exact (not_le_of_gt (hh.trans_lt hc)) (by exact_mod_cast hw.trans hle)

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
    p ≠ 2 ∧ 3 ≤ r ∧ 2*p^3 < 3*3^(k+1) ∧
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
    fun hd => rough_window hM h3 hd he,?_,proper_required h3 he,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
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
    have hr3 : 3 ≤ r := by
      by_contra! h
      interval_cases r
      · rw [pow_one] at he;exact prime_cofactor hp hp3 k he
      · exact cofactor_prime_square hp hp3 k he
    exact ⟨fun h => cofactor_power_two k (r-1) (by rwa [Nat.sub_add_cancel hr,← h]),
      hr3,lt_of_not_ge fun h => cofactor_cubic hp hp3 hr h he,
      fun h => (pure_window hp h hr3 he).2⟩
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
