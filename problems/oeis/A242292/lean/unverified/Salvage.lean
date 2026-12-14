import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292

namespace PrimeCollision

open OMA.S_oeis_a242292 Finset

theorem short_relation {k n T D : ℕ} (hk : D ≤ k) (hkn : k < n)
    (hD : 0 < D) (hN : n ≤ T * D) :
    ∃ a b e : ℕ, 0 < a ∧ a ≤ T ∧ 0 < b ∧ b ≤ T ∧ e < D ∧
      (a * k = b * n + e ∨ b * n = a * k + e) := by
  have hn : 0 < n := by omega
  let f (i : ℕ) := (i * k % n) / D
  have hf : Set.MapsTo f (range (T + 1)) (range T) := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hD).mpr ((Nat.mod_lt _ hn).trans_le hN))
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range T).card < (range (T+1)).card) hf
  obtain ⟨i,j,hij,hj,hfij⟩ : ∃ i j, i < j ∧ j ≤ T ∧ f i = f j := by
    simp only [mem_range] at hx hy
    rcases lt_or_gt_of_ne hxy with h|h
    · exact ⟨x, y, h, by omega, heq⟩
    · exact ⟨y, x, h, by omega, heq.symm⟩
  have hq := Nat.div_le_div_right (c := n) (Nat.mul_le_mul_right k hij.le)
  have hqt : j * k / n ≤ T := Nat.div_le_of_le_mul (by
    rw [mul_comm n]; exact Nat.mul_le_mul hj hkn.le)
  have hi := Nat.div_add_mod (i * k % n) D
  have hj' := Nat.div_add_mod (j * k % n) D
  unfold f at hfij
  rw [hfij] at hi
  have hi' := Nat.mod_lt (i*k % n) hD
  have hj'' := Nat.mod_lt (j*k % n) hD
  let a := j - i
  let b := j * k / n - i * k / n
  have ha : 0 < a := Nat.sub_pos_of_lt hij
  have hak : D ≤ a*k := hk.trans (Nat.le_mul_of_pos_left k ha)
  have hr : a*k + i*k % n = b*n + j*k % n := by
    have h1 : a*k + i*k = j*k := by rw [← Nat.add_mul, Nat.sub_add_cancel hij.le]
    have h2 : b*n + n*(i*k/n) = n*(j*k/n) := by
      rw [mul_comm b, ← Nat.mul_add, Nat.sub_add_cancel hq]
    have hiq := Nat.div_add_mod (i*k) n
    have hjq := Nat.div_add_mod (j*k) n
    omega
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, zero_mul] at hr
    omega
  have hat : a ≤ T := (Nat.sub_le j i).trans hj
  have hbt : b ≤ T := (Nat.sub_le _ _).trans hqt
  rcases le_total (a*k) (b*n) with h|h
  · exact ⟨a,b,b*n-a*k,ha,hat,hb,hbt,by omega,Or.inr (by omega)⟩
  · exact ⟨a,b,a*k-b*n,ha,hat,hb,hbt,by omega,Or.inl (by omega)⟩

theorem shift_ne {x y a b e L T : ℕ} (hx : x ≤ 2^L) (hy : 0 < y)
    (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
    (hbig : (L*T)^T < y) (hr : a*x = b*y + e) :
    x^a ≠ 2^e * y^b := by
  intro h
  have h2 : 2^e ≤ 2^(L*T) := calc
    _ ≤ 2^e * y^b := Nat.le_mul_of_pos_right _ (pow_pos hy b)
    _ = x^a := h.symm
    _ ≤ (2^L)^a := Nat.pow_le_pow_left hx a
    _ ≤ (2^L)^T := Nat.pow_le_pow_right (by positivity) ha
    _ = _ := (pow_mul _ _ _).symm
  have hel := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have hd : y ∣ x^a := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have hm : a*x ≡ e [MOD y] := by
    rw [hr, add_comm, Nat.add_modEq_left_iff]
    exact dvd_mul_left _ _
  have hdiv : y ∣ e^a := by
    apply ((hm.pow a).dvd_iff (dvd_refl _)).mp
    rw [mul_pow]
    exact dvd_mul_of_dvd_right hd _
  exact (Nat.le_of_dvd (pow_pos he a) hdiv).not_gt
    (((Nat.pow_le_pow_right he ha).trans (Nat.pow_le_pow_left hel T)).trans_lt hbig)

theorem unshifted_ne {k n a b T : ℕ} (hkn : k < n) (ha : a ≤ T)
    (hb : 0 < b) (hbig : T^T < k) (hr : a*k = b*n) :
    k^a ≠ n^b := by
  have hba : b < a := by
    by_contra! h
    exact (Nat.mul_le_mul_right k h).not_gt
      (hr.symm ▸ Nat.mul_lt_mul_of_pos_left hkn hb : b*k < a*k)
  have hn : n ≤ T*k := calc
    _ ≤ b*n := Nat.le_mul_of_pos_left _ hb
    _ = a*k := hr.symm
    _ ≤ T*k := Nat.mul_le_mul_right _ ha
  have hk : 0 < k := by omega
  have hT : 0 < T := by omega
  have hlt : n^b < k^a := calc
    _ ≤ (T*k)^b := Nat.pow_le_pow_left hn b
    _ = T^b * k^b := mul_pow _ _ _
    _ < k * k^b := Nat.mul_lt_mul_of_pos_right
      ((Nat.pow_le_pow_right hT (by omega : b ≤ T)).trans_lt hbig) (pow_pos hk b)
    _ = k^(b+1) := (pow_succ' _ _).symm
    _ ≤ k^a := Nat.pow_le_pow_right hk hba
  exact hlt.ne'

theorem shift_mod {p x y a b e : ℕ} (hx : x ≡ 2^x [MOD p]) (hy : y ≡ 2^y [MOD p])
    (hr : a*x = b*y + e) : x^a ≡ 2^e * y^b [MOD p] := by
  calc
    _ ≡ (2^x)^a [MOD p] := hx.pow _
    _ = 2^e * (2^y)^b := by
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm x, mul_comm y, hr, add_comm]
    _ ≡ _ [MOD p] := (hy.symm.pow _).mul_left _

theorem pow_congr {x p : ℕ} (h : p ∣ 2^x - x) : x ≡ 2^x [MOD p] :=
  (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h

theorem shared_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hL : 0 < L) (hlog : n ≤ 2^L) (hN : n ≤ T*D) (hD : (L*T)^T < D) :
    p ≤ 2^D * n^T := by
  have hn := hk.trans hkn
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hD0 : 0 < D := by omega
  by_cases hsmall : k < D
  · calc
      p ≤ 2^k - k := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk
      _ ≤ 2^k := Nat.sub_le _ _
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hsmall.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hn T)
  have hkd := le_of_not_gt hsmall
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := short_relation hkd hkn hD0 hN
  by_contra! hlarge
  have hka : k^a ≤ n^T :=
    (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haT)
  have hnb : n^b ≤ n^T := Nat.pow_le_pow_right hn hbT
  have hu : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hlarge
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
  have hbig := hD.trans_le hkd
  have hne : a*k = b*n → k^a ≠ n^b :=
    unshifted_ne hkn haT hb ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left T hL) T).trans_lt hbig)
  rcases hr with hr|hr
  · have hh := (shift_mod (pow_congr hpk) (pow_congr hpn) hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul hw hnb).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · simp only [pow_zero, one_mul, add_zero] at hh hr
      exact hne hr hh
    · exact shift_ne (hkn.le.trans hlog) hn haT hb he' (hbig.trans hkn) hr hh
  · have hh := (shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · simp only [pow_zero, one_mul, add_zero] at hh hr
      exact hne hr.symm hh.symm
    · exact shift_ne hlog hk hbT ha he' hbig hr hh

theorem primitive_of_large {n p D T L : ℕ} (hp : p.Prime) (hpn : p ∣ 2^n - n)
    (hL : 0 < L) (hlog : n ≤ 2^L) (hN : n ≤ T*D) (hD : (L*T)^T < D)
    (hpD : 2^D * n^T < p) : Prim n p := by
  refine ⟨hp, hpn, ?_⟩
  intro k hk hkn hpk
  exact hpD.not_ge (shared_bound hk hkn hpk hpn hL hlog hN hD)

theorem many_factors {n D T L : ℕ}
    (hL : 0 < L) (hlog : n ≤ 2^L) (hN : n ≤ T*D) (hD : (L*T)^T < D)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n - n ≤ (2^D * n^T) ^ (2^n - n).primeFactorsList.length := by
  have hne := (Nat.sub_pos_of_lt (Nat.lt_two_pow_self (n := n))).ne'
  have hm : ∀ p ∈ (2^n - n).primeFactorsList, p ≤ 2^D * n^T := by
    intro p hp
    obtain ⟨hp',hd⟩ := (Nat.mem_primeFactorsList hne).mp hp
    by_contra! hl
    exact h ⟨p, primitive_of_large hp' hd hL hlog hN hD hl⟩
  simpa only [Nat.prod_primeFactorsList hne] using
    List.prod_le_pow_card (2^n - n).primeFactorsList (2^D * n^T) hm

theorem primitive_of_few {n D T L r : ℕ} (hn : 0 < n)
    (hL : 0 < L) (hlog : n ≤ 2^L) (hN : n ≤ T*D) (hD : (L*T)^T < D)
    (hr : (2^n - n).primeFactorsList.length ≤ r)
    (hsize : (D + L*T)*r + 1 < n) : ∃ p : ℕ, Prim n p := by
  by_contra h
  have hb := many_factors hL hlog hN hD h
  have h2 : 2^n - n ≤ 2^((D + L*T)*r) := calc
    _ ≤ _ := hb
    _ ≤ (2^D * n^T)^r := Nat.pow_le_pow_right (by positivity) hr
    _ ≤ (2^D * (2^L)^T)^r := Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog T)) r
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul]
  have h4 : 2*n ≤ 2^n := by
    clear * - n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ m => omega
  have h5 := Nat.pow_lt_pow_right (by decide : 1 < 2) hsize
  rw [pow_succ] at h5
  omega

theorem power_ratio_step {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) :
    (m+1)^k < k * m^k := by
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hmr : (k : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : 0 < (k : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := by linarith
  have hu : (m:ℝ)+1 ≤ Real.exp (1/k) * m := calc
    _ = (1/(m:ℝ) + 1) * m := by field_simp; ring
    _ ≤ (1/(k:ℝ) + 1) * m := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hm0.le
  have hv : ((m:ℝ)+1)^k < (k:ℝ) * m^k := calc
    _ ≤ (Real.exp (1/k) * m)^k := by gcongr
    _ = Real.exp 1 * (m:ℝ)^k := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hk0.ne']
    _ < _ := mul_lt_mul_of_pos_right (by linarith [Real.exp_one_lt_d9]) (by positivity)
  exact_mod_cast hv

theorem power_ratio {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) : n^k < k^n := by
  induction n, hkn using Nat.le_induction with
  | base => rw [pow_succ' k k]; exact power_ratio_step hk le_rfl
  | succ m hm ih =>
    rw [pow_succ' k m]
    exact (power_ratio_step hk (by omega : k ≤ m)).trans_le (Nat.mul_le_mul_left _ ih.le)

theorem negative_shift_ne {k n a b e : ℕ} (hk : 3 ≤ k) (hkn : k < n)
    (hb : 0 < b) (hr : b*n = a*k + e) : n^b ≠ 2^e*k^a := by
  intro heq
  have hlt : (n^k)^b * k^e < (k^n)^b * (2^k)^e :=
    Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (power_ratio hk hkn) hb.ne')
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by positivity)
  have he : (n^k)^b * k^e = (k^n)^b * (2^k)^e := by
    rw [← pow_mul, mul_comm k b, pow_mul, heq, mul_pow, ← pow_mul k a,
      mul_assoc, ← pow_add, ← hr, ← pow_mul k n, mul_comm n b,
      mul_comm ((2^e)^k), ← pow_mul, ← pow_mul, mul_comm e k]
  exact hlt.ne he

theorem flat_factor_ne {n k a b e q : ℕ} (hk : 0 < k) (hkn : k < n) (hb : 0 < b)
    (hq : ¬ q ∣ 2) (hq1 : n.factorization q = 1) (hr : a*k = b*n+e) :
    k^a ≠ 2^e * n^b := by
  intro he
  have hn := hk.trans hkn
  have hba : b < a := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right k h
    have h2 := Nat.mul_lt_mul_of_pos_left hkn hb
    omega
  have hv := congrArg (fun x : ℕ => x.factorization q) he
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^e ≠ 0)
    (by positivity : n^b ≠ 0), Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, hq1, Nat.factorization_eq_zero_of_not_dvd hq,
    mul_zero, mul_one, zero_add] at hv
  have : 0 < k.factorization q := Nat.pos_of_mul_pos_left (hv.symm ▸ hb : 0 < a*k.factorization q)
  have := Nat.le_mul_of_pos_right a this
  omega

theorem radical_bound {x y a b e L T : ℕ} (hx : x ≤ 2^L) (hy : 0 < y)
    (ha : a ≤ T) (hb : 0 < b) (he : 0 < e)
    (hr : a*x = b*y + e)
    (ha0 : 0 < a) (h : x^a = 2^e * y^b) : (∏ p ∈ y.primeFactors, p) ≤ L*T := by
  have h2 : 2^e ≤ 2^(L*T) := calc
    _ ≤ 2^e * y^b := Nat.le_mul_of_pos_right _ (pow_pos hy b)
    _ = x^a := h.symm
    _ ≤ (2^L)^a := Nat.pow_le_pow_left hx a
    _ ≤ (2^L)^T := Nat.pow_le_pow_right (by positivity) ha
    _ = _ := (pow_mul _ _ _).symm
  have hel := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have hd : y ∣ x^a := by
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have hm : a*x ≡ e [MOD y] := by
    rw [hr, add_comm, Nat.add_modEq_left_iff]
    exact dvd_mul_left _ _
  have hdiv : y ∣ e^a := by
    apply ((hm.pow a).dvd_iff (dvd_refl _)).mp
    rw [mul_pow]
    exact dvd_mul_of_dvd_right hd _
  have hsub := Nat.primeFactors_mono hdiv (pow_pos he a).ne'
  rw [Nat.primeFactors_pow _ ha0.ne'] at hsub
  have hydiv := (prod_dvd_prod_of_subset _ _ (fun z : ℕ => z) hsub).trans
    (Nat.prod_primeFactors_dvd e)
  exact (Nat.le_of_dvd he hydiv).trans hel

theorem refined_bound {n k p D T L : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hlog : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hgood : L*T < ∏ q ∈ n.primeFactors, q ∨
      ∃ q : ℕ, ¬ q ∣ 2 ∧ n.factorization q = 1) :
    p ≤ 2^D * n^T := by
  have hn := hk.trans hkn
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hD0 : 0 < D := by omega
  by_cases hsmall : k < D
  · calc
      p ≤ 2^k - k := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk
      _ ≤ 2^k := Nat.sub_le _ _
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hsmall.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hn T)
  have hkd := le_of_not_gt hsmall
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := short_relation hkd hkn hD0 hN
  by_contra! hlarge
  have hka : k^a ≤ n^T :=
    (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haT)
  have hnb : n^b ≤ n^T := Nat.pow_le_pow_right hn hbT
  have hu : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hlarge
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
  have hk3 := hD.trans hkd
  have hneg : ∀ d, b*n = a*k+d → n^b ≠ 2^d*k^a := fun _ => negative_shift_ne hk3 hkn hb
  rcases hr with hr|hr
  · have hh := (shift_mod (pow_congr hpk) (pow_congr hpn) hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul hw hnb).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact hneg 0 (by omega) (by simpa using hh.symm)
    rcases hgood with hrad|⟨q,hq,hq1⟩
    · exact hrad.not_ge (radical_bound (hkn.le.trans hlog) hn haT hb he' hr ha hh)
    · exact flat_factor_ne hk hkn hb hq hq1 hr hh
  · exact hneg e hr ((shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge))

theorem lift_shared {p k n a b e v : ℕ} (hp : p.Prime) (hkp : k < p)
    (hk : 0 < k) (ha : 0 < a) (hap : a < p)
    (hd : p ∣ 2^k-k) (hn : p^v ∣ 2^n-n)
    (hr : a*k = b*n+e) (he : k^a = 2^e * n^b) :
    p^v ∣ 2^k-k := by
  have hm : k^a ≡ (2^k)^a [MOD p^v] := by
    rw [he, ← pow_mul, mul_comm k, hr, add_comm, pow_add, mul_comm b, pow_mul]
    exact ((pow_congr hn).pow b).mul_left _
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left Nat.lt_two_pow_self.le a)).mp hm
  rw [← geom_sum₂_mul_of_ge Nat.lt_two_pow_self.le a, mul_comm] at hdiv
  refine (Nat.Coprime.pow_left v (hp.coprime_iff_not_dvd.mpr ?_)).dvd_of_dvd_mul_right hdiv
  have hs : (∑ i ∈ range a, (2^k)^i * k^(a-1-i)) ≡
      ∑ _i ∈ range a, k^(a-1) [MOD p] := by
    apply Nat.ModEq.sum
    intro i hi
    have hi' := mem_range.mp hi
    calc
      _ ≡ k^i * k^(a-1-i) [MOD p] := ((pow_congr hd).symm.pow i).mul_right _
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ a-1)]
  rw [sum_const, card_range, smul_eq_mul] at hs
  intro hv
  have hx := (hs.dvd_iff (dvd_refl _)).mp hv
  rcases hp.dvd_mul.mp hx with h|h
  · exact hap.not_ge (Nat.le_of_dvd ha h)
  · exact hkp.not_ge (Nat.le_of_dvd hk (hp.dvd_of_dvd_pow h))

def Related (n k : ℕ) : Prop :=
  3 ≤ k ∧ k < n ∧ ∃ a b e : ℕ, 0 < a ∧ 0 < b ∧ 0 < e ∧
    a*k = b*n+e ∧ k^a = 2^e * n^b

theorem normalize_relation {n k q : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hd : q ∣ n) :
    let t := k.factorization q
    let l := n.factorization q
    0 < t ∧ t < l ∧ ∃ h : ℕ, 0 < h ∧ l*k = t*n+h ∧ k^l = 2^h*n^t := by
  obtain ⟨hk,hkn,a,b,e,ha,hb,he,hr,hh⟩ := hr
  have hn : 0 < n := by omega
  have hba : b < a := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right k h
    have h2 := Nat.mul_lt_mul_of_pos_left hkn hb
    omega
  let t := k.factorization q
  let l := n.factorization q
  have hl : 0 < l := (hq.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using hd : q^1 ∣ n)
  have hv : a*t = b*l := by
    have h := congrArg (fun x : ℕ => x.factorization q) hh
    simp only [Nat.factorization_mul (by positivity : (2:ℕ)^e ≠ 0)
      (by positivity : n^b ≠ 0), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.factorization_eq_zero_of_not_dvd hq2,
      mul_zero, zero_add] at h
    exact h
  have ht : 0 < t := Nat.pos_of_mul_pos_left (by rw [hv]; positivity : 0 < a*t)
  have htl : t < l := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [hv]
    exact Nat.mul_lt_mul_of_pos_right hba hl
  have hrel : a*(l*k) = a*(t*n) + l*e := calc
    _ = l*(a*k) := by ring
    _ = _ := by rw [hr, mul_add, ← mul_assoc a, hv]; ring
  have hpos : t*n < l*k := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [hrel]
    exact Nat.lt_add_of_pos_right (by positivity)
  let h := l*k - t*n
  have hdef : l*k = t*n+h := (Nat.add_sub_of_le hpos.le).symm
  have heq : a*h = l*e := by
    rw [hdef, mul_add] at hrel
    exact Nat.add_left_cancel hrel
  refine ⟨ht, htl, h, Nat.sub_pos_of_lt hpos, hdef, ?_⟩
  apply (Nat.pow_left_strictMono ha.ne').injective
  calc
    (k^l)^a = (k^a)^l := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (2^h*n^t)^a := by
      rw [hh, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm e, ← heq, ← hv, mul_comm h, mul_comm t]

theorem related_size {n k q L u : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hd : q ∣ n)
    (hL : n ≤ 2^L) (hu : L^2 < 2^u)
    (hbig : (L^2)^(4*u) < n) (hlarge : 4*u*L^2 < n) :
    k.factorization q < u ∧ 2*u*k ≤ n := by
  let t := k.factorization q
  let l := n.factorization q
  obtain ⟨ht,htl,h,hh,hr',he⟩ := normalize_relation hr hq hq2 hd
  change l*k = t*n+h at hr'
  have hkn := hr.2.1
  have hn : 0 < n := by omega
  have hl : 0 < l := ht.trans htl
  have hlL : l ≤ L := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    exact (Nat.pow_le_pow_left hq.two_le l).trans
      ((Nat.le_of_dvd hn ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)).trans hL)
  have hmax : h ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
      _ = k^l := he.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hkn.le.trans hL) l).trans
        (Nat.pow_le_pow_right (by positivity) hlL)
      _ = _ := by rw [← pow_mul, sq]
  have he_dvd : n^t ∣ h^l := by
    have hdv : n^t ∣ k^l := by rw [he]; exact dvd_mul_left _ _
    rw [Nat.dvd_pow_iff_ceilRoot_dvd hl.ne'] at hdv ⊢
    have hdv' := (Nat.dvd_pow_iff_ceilRoot_dvd hl.ne').mp (Nat.pow_dvd_pow n htl.le)
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_of_dvd_right hdv' _)
  have hq_dvd : q^t ∣ h := by
    have hk : 0 < k := by have := hr.1; omega
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right
      ((hq.pow_dvd_iff_le_factorization hk.ne').mpr le_rfl) _) (dvd_mul_of_dvd_right
      ((hq.pow_dvd_iff_le_factorization hn.ne').mpr htl.le) _)
  have htu : t < u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.pow_le_pow_left hq.two_le t).trans (Nat.le_of_dvd hh hq_dvd)).trans_lt
      (hmax.trans_lt hu))
  have hlt : 4*u*t < l := by
    by_contra! hle
    have hbad : n^t < n^t := calc
      _ ≤ h^l := Nat.le_of_dvd (by positivity) he_dvd
      _ ≤ (L^2)^l := Nat.pow_le_pow_left hmax l
      _ ≤ (L^2)^(4*u*t) := Nat.pow_le_pow_right (hh.trans_le hmax) hle
      _ = ((L^2)^(4*u))^t := pow_mul _ _ _
      _ < n^t := Nat.pow_lt_pow_left hbig ht.ne'
    exact hbad.false
  refine ⟨htu, ?_⟩
  have h1 := Nat.mul_le_mul_right n hlt
  have h2 := (Nat.mul_le_mul_left (4*u) hmax).trans_lt hlarge
  have h3 : 4*u*t*n + 4*u*h = 2*(l*(2*u*k)) := by
    calc
      _ = 4*u*(t*n+h) := by ring
      _ = _ := by rw [← hr']; ring
  apply Nat.le_of_mul_le_mul_left _ hl
  rw [Nat.succ_mul] at h1
  omega

theorem ratio_strict {k j : ℕ} (hk : 2 ≤ k) (hkj : k < j) : j*2^k < k*2^j := by
  induction j, hkj using Nat.le_induction with
  | base =>
    rw [pow_succ, ← mul_assoc, mul_right_comm k]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  | succ m hm ih =>
    rw [pow_succ, ← mul_assoc]
    have := Nat.mul_le_mul_right (2^k) (show m+1 ≤ m*2 by omega)
    rw [mul_right_comm m] at this
    exact this.trans_lt (Nat.mul_lt_mul_of_pos_right ih (by decide))

theorem related_unique {n k j q : ℕ} (hr : Related n k) (hs : Related n j)
    (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hd : q ∣ n)
    (ht : k.factorization q = j.factorization q) : k = j := by
  let l := n.factorization q
  let t := j.factorization q
  obtain ⟨ht1,htl,h1,_,ha,he⟩ := normalize_relation hr hq hq2 hd
  obtain ⟨_,_,h2,_,hb,hf⟩ := normalize_relation hs hq hq2 hd
  rw [ht] at ha he
  have hl : 0 < l := ht1.trans htl
  have hxy : h1+j*l = h2+k*l := by rw [mul_comm j, mul_comm k, ha, hb]; omega
  have hz : k*2^j = j*2^k := by
    apply (Nat.pow_left_strictMono hl.ne').injective
    change (k*2^j)^l = (j*2^k)^l
    change k^l = 2^h1 * n^t at he
    change j^l = 2^h2 * n^t at hf
    rw [mul_pow, mul_pow, he, hf, ← pow_mul, ← pow_mul, mul_right_comm _ (n^t),
      mul_right_comm _ (n^t), ← pow_add, ← pow_add, hxy]
  rcases lt_trichotomy k j with h|h|h
  · exact ((ratio_strict (le_trans (by decide) hr.1) h).ne hz.symm).elim
  · exact h
  · exact ((ratio_strict (le_trans (by decide) hs.1) h).ne hz).elim

theorem no_power_two {n k p D T : ℕ} (hr : Related n k)
    (hp : 2^D*n^T < p) (hkn : D ≤ k) (hN : n ≤ T*D)
    (hpk : p ∣ 2^k-k) (hpn : p ∣ 2^n-n)
    (hpow : ∃ j : ℕ, n = 2^j) : False := by
  obtain ⟨hk,hnk,a,b,e,ha,_,_,_,hh⟩ := hr
  have hn : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hd : k ∣ n := by
    obtain ⟨j, hj⟩ := hpow
    have hkp : k ∣ 2^(e+j*b) := by
      rw [pow_add, pow_mul, ← hj, ← hh]
      exact dvd_pow_self _ ha.ne'
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hkp
    rw [hi, hj] at hnk ⊢
    exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnk).le
  let r := n/k
  have hnr : k*r = n := Nat.mul_div_cancel' hd
  have hrT : r ≤ T := Nat.div_le_of_le_mul (hN.trans (by
    rw [mul_comm k T]; exact Nat.mul_le_mul_left T hkn))
  have hnn : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hp
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hmod : k^r ≡ n [MOD p] := by
    have hm := (pow_congr hpk).pow r
    rw [← pow_mul, hnr] at hm
    exact hm.trans (pow_congr hpn).symm
  have hx := hmod.eq_of_lt_of_lt
    (((Nat.pow_le_pow_left hnk.le r).trans (Nat.pow_le_pow_right hn hrT)).trans_lt hnn)
    ((Nat.le_self_pow hT.ne' _).trans_lt hnn)
  apply (power_ratio hk hnk).ne
  calc
    n^k = (k^r)^k := congrArg (fun i => i^k) hx.symm
    _ = k^n := by rw [← pow_mul, mul_comm, hnr]

theorem large_prime_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hp : p.Prime) (hTn : T ≤ n) (hlarge : 2^D*n^T < p) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k ∧
      ∀ v : ℕ, p^v ∣ 2^n-n → p^v ∣ 2^k-k := by
  have hn := hk.trans hkn
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hD0 : 0 < D := by omega
  by_cases hsmall : k < D
  · exfalso
    apply hlarge.not_ge
    calc
      p ≤ 2^k - k := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk
      _ ≤ 2^k := Nat.sub_le _ _
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hsmall.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hn T)
  have hkd := le_of_not_gt hsmall
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := short_relation hkd hkn hD0 hN
  have hka : k^a ≤ n^T :=
    (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haT)
  have hnb : n^b ≤ n^T := Nat.pow_le_pow_right hn hbT
  have hu : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hlarge
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
  have hk3 := hD.trans hkd
  have hneg : ∀ d, b*n = a*k+d → n^b ≠ 2^d*k^a := fun _ => negative_shift_ne hk3 hkn hb
  rcases hr with hr|hr
  · have hh := (shift_mod (pow_congr hpk) (pow_congr hpn) hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul hw hnb).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (hneg 0 (by omega) (by simpa using hh.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,hh⟩
    have hnp : n < p := (Nat.le_self_pow hT.ne' _).trans_lt hu
    exact ⟨no_power_two hrel hlarge hkd hN hpk hpn, hrel,
      fun _ hv => lift_shared hp (hkn.trans hnp) hk ha ((haT.trans hTn).trans_lt hnp)
        hpk hv hr hh⟩
  · exact (hneg e hr ((shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge))).elim

theorem related_sum {n L u : ℕ} (hn : 0 < n) (hpow : ¬ ∃ j : ℕ, n = 2^j)
    (hL : n ≤ 2^L) (hu : L^2 < 2^u)
    (hbig : (L^2)^(4*u) < n) (hlarge : 4*u*L^2 < n)
    {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n := by
  obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
    by_contra! h
    refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
  have hu0 : 0 < u := by
    by_contra! he
    have : u = 0 := by omega
    rw [this, pow_zero] at hu
    have : L = 0 := by nlinarith
    rw [this, pow_zero] at hL
    exact hpow ⟨0,by omega⟩
  have hb := fun k hk => related_size (hs k hk) hq hq2 hd hL hu hbig hlarge
  have hc : s.card ≤ u := by
    simpa using card_le_card_of_injOn (s := s) (t := range u)
      (fun k => k.factorization q) (fun k hk => mem_range.mpr (hb k hk).1)
      (fun k hk j hj ht => related_unique (hs k hk) (hs j hj) hq hq2 hd ht)
  apply Nat.le_of_mul_le_mul_left _ hu0
  rw [← mul_assoc, mul_comm u 2, Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ s, n := sum_le_sum fun k hk => (hb k hk).2
    _ = s.card*n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

def smallPrimes (m B : ℕ) : Finset ℕ := m.primeFactors.filter (· ≤ B)

def smallCount (m B : ℕ) : ℕ := ∑ p ∈ smallPrimes m B, m.factorization p

theorem cover_estimate {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
    (h : ∀ p v : ℕ, p.Prime → B < p → p ∣ m → p^v ∣ m → p^v ∣ A) :
    m ≤ A * B ^ smallCount m B := by
  let s := smallPrimes m B
  let F (p : ℕ) := p ^ m.factorization p
  have hd : m ∣ A * ∏ p ∈ s, F p := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p v hp hv
    rcases Nat.eq_zero_or_pos v with rfl|hv'
    · simp
    have hpm := dvd_trans (dvd_pow_self p hv'.ne') hv
    by_cases hB : B < p
    · exact dvd_mul_of_dvd_left (h p v hp hB hpm hv) _
    have hps : p ∈ s := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩, le_of_not_gt hB⟩
    exact dvd_mul_of_dvd_right
      ((Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm.ne').mp hv)).trans
      (Finset.dvd_prod_of_mem F hps)) _
  have hpos : 0 < ∏ p ∈ s, F p := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  apply (Nat.le_of_dvd (Nat.mul_pos hA hpos) hd).trans
  apply Nat.mul_le_mul_left
  unfold smallCount
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun p hp => Nat.pow_le_pow_left (mem_filter.mp hp).2 _

theorem small_prime_mass {n L u D T : ℕ} (hn : 0 < n)
    (hL : n ≤ 2^L) (hu : L^2 < 2^u)
    (hbig : (L^2)^(4*u) < n) (hlarge : 4*u*L^2 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * (2^D*n^T) ^ smallCount (2^n-n) (2^D*n^T) := by
  classical
  let s := (range n).filter fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j
  have hs : 2 * ∑ k ∈ s, k ≤ n := by
    by_cases hpow : ∃ j : ℕ, n = 2^j
    · simp [s,hpow]
    · exact related_sum hn hpow hL hu hbig hlarge (fun k hk => (mem_filter.mp hk).2.1)
  let A := ∏ k ∈ s, (2^k-k)
  have hA : 0 < A := prod_pos fun k _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hAb : A ≤ 2^(n/2) := calc
    _ ≤ ∏ k ∈ s, 2^k := prod_le_prod' fun k _ => Nat.sub_le _ _
    _ = 2^(∑ k ∈ s, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (cover_estimate (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hA ?_)
    (Nat.mul_le_mul_right _ hAb)
  intro p v hp hpB hpn hpv
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,hlift⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  exact (hlift v hpv).trans (Finset.dvd_prod_of_mem (fun k => 2^k-k)
    (show k ∈ s from mem_filter.mpr ⟨mem_range.mpr hkn,hrel,hpow⟩))

theorem related_data {n k q L : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬ q ∣ 2) (hd : q ∣ n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L) (hbig : L^5 < n) :
    2*k ≤ n ∧ L^2 < 2^(k.factorization 2) ∧
    ∃ t h : ℕ, 0 < t ∧ t ≤ n.factorization q ∧ h ≤ L^2 ∧
      n.factorization q * k = t*n+h ∧ k^(n.factorization q) = 2^h * n^t := by
  let t := k.factorization q
  let l := n.factorization q
  obtain ⟨ht,htl,h,hh,hr',he⟩ := normalize_relation hr hq hq2 hd
  change l*k = t*n+h at hr'
  have hkn := hr.2.1
  have hn : 0 < n := by omega
  have hl : 0 < l := ht.trans htl
  have hlL : l ≤ L := by
    refine (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ?_
    exact (Nat.pow_le_pow_left hq.two_le l).trans
      ((Nat.le_of_dvd hn ((hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl)).trans hL)
  have hmax : h ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
      _ = k^l := he.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hkn.le.trans hL) l).trans
        (Nat.pow_le_pow_right (by positivity) hlL)
      _ = _ := by rw [← pow_mul, sq]
  have he_dvd : n^t ∣ h^l := by
    have hdv : n^t ∣ k^l := by rw [he]; exact dvd_mul_left _ _
    rw [Nat.dvd_pow_iff_ceilRoot_dvd hl.ne'] at hdv ⊢
    have hdv' := (Nat.dvd_pow_iff_ceilRoot_dvd hl.ne').mp (Nat.pow_dvd_pow n htl.le)
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_of_dvd_right hdv' _)
  have hL0 : 0 < L := by omega
  have h4 : L^4 < n := (Nat.pow_le_pow_right hL0 (by decide : 4 ≤ 5)).trans_lt hbig
  have hlt : 2*t < l := by
    by_contra! hle
    have hbad : n^t < n^t := calc
      _ ≤ h^l := Nat.le_of_dvd (by positivity) he_dvd
      _ ≤ (L^2)^l := Nat.pow_le_pow_left hmax l
      _ ≤ (L^2)^(2*t) := Nat.pow_le_pow_right (hh.trans_le hmax) hle
      _ = (L^4)^t := by rw [pow_mul, ← pow_mul L 2 2]
      _ < n^t := Nat.pow_lt_pow_left h4 ht.ne'
    exact hbad.false
  have hhalf : 2*k ≤ n := by
    have h1 := Nat.mul_le_mul_right n hlt
    rw [Nat.succ_mul, mul_assoc] at h1
    have h2 : 2*h ≤ n := calc
      _ ≤ L*L^2 := Nat.mul_le_mul hL2 hmax
      _ = L^3 := (pow_succ' L 2).symm
      _ ≤ L^4 := Nat.pow_le_pow_right hL0 (by decide)
      _ ≤ n := h4.le
    apply Nat.le_of_mul_le_mul_left _ hl
    rw [mul_left_comm, hr']
    omega
  refine ⟨hhalf, ?_, t,h,ht,htl.le,hmax,hr',he⟩
  have hk : 0 < k := by have := hr.1; omega
  let w := k / 2^k.factorization 2
  have hw : w ∣ k := Nat.ordCompl_dvd k 2
  have hcop : w.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hk.ne').symm
  have hdn : w ∣ n := by
    have hh' := pow_dvd_pow_of_dvd hw l
    rw [he] at hh'
    have hdn' := ((hcop.pow_left l).pow_right h).dvd_of_dvd_mul_left hh'
    exact (Nat.pow_dvd_pow_iff hl.ne').mp (hdn'.trans (Nat.pow_dvd_pow n htl.le))
  have hwh : w ∣ h := by
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_right hdn _)
  have hwb := (Nat.le_of_dvd hh hwh).trans hmax
  by_contra! hsmall
  have hk4 : k ≤ L^4 := calc
    _ = 2^k.factorization 2*w := (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
    _ ≤ L^2 * L^2 := Nat.mul_le_mul hsmall hwb
    _ = _ := by ring
  have hbad : n ≤ L^5 := calc
    _ ≤ t*n := Nat.le_mul_of_pos_left n ht
    _ ≤ l*k := by omega
    _ ≤ L * L^4 := Nat.mul_le_mul hlL hk4
    _ = _ := (pow_succ' L 4).symm
  exact hbig.not_ge hbad

theorem small_diff_eq {x y b : ℕ} (hx : b ∣ x) (hy : b ∣ y)
    (h1 : x < y+b) (h2 : y < x+b) : x = y := by
  have hxy := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hx hy) (by omega : x-y < b)
  have hyx := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hy hx) (by omega : y-x < b)
  omega

theorem related_eq {n k j q L : ℕ} (hr : Related n k) (hs : Related n j)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L) (hbig : L^5 < n) : k = j := by
  obtain ⟨_,hk,t,h,ht,htl,hh,h1,h2⟩ := related_data hr hq hq2 hd hL hL2 hbig
  obtain ⟨_,hj,s,g,hs',hsl,hg,g1,g2⟩ := related_data hs hq hq2 hd hL hL2 hbig
  let l := n.factorization q
  have hl : 0 < l := ht.trans_le htl
  let b := 2 ^ min (k.factorization 2) (j.factorization 2)
  have hb : L^2 < b := by
    unfold b
    rcases le_total (k.factorization 2) (j.factorization 2) with hv|hv
    · rwa [min_eq_left hv]
    · rwa [min_eq_right hv]
  have hbk : b ∣ k := (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd k 2)
  have hbj : b ∣ j := (Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (Nat.ordProj_dvd j 2)
  change l*k = t*n+h at h1
  change l*j = s*n+g at g1
  have h3 : l*(s*k) = s*t*n + s*h := by rw [mul_left_comm, h1]; ring
  have g3 : l*(t*j) = s*t*n + t*g := by rw [mul_left_comm, g1]; ring
  have hh' : s*h < l*b := (Nat.mul_le_mul hsl hh).trans_lt (Nat.mul_lt_mul_of_pos_left hb hl)
  have hg' : t*g < l*b := (Nat.mul_le_mul htl hg).trans_lt (Nat.mul_lt_mul_of_pos_left hb hl)
  have he : s*k = t*j := by
    apply small_diff_eq (dvd_mul_of_dvd_right hbk _) (dvd_mul_of_dvd_right hbj _)
    · apply Nat.lt_of_mul_lt_mul_left (a := l)
      rw [mul_add]; omega
    · apply Nat.lt_of_mul_lt_mul_left (a := l)
      rw [mul_add]; omega
  rw [he] at h3
  have he' : s*h = t*g := by omega
  have h4 : k^s = j^t := by
    apply (Nat.pow_left_strictMono hl.ne').injective
    change (k^s)^l = (j^t)^l
    change k^l = 2^h*n^t at h2
    change j^l = 2^g*n^s at g2
    rw [← pow_mul, mul_comm s l, pow_mul, ← pow_mul j, mul_comm t l, pow_mul j,
      h2, g2, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm h, he', mul_comm g, mul_comm t s]
  have h5 : k^j = j^k := by
    apply (Nat.pow_left_strictMono hs'.ne').injective
    change (k^j)^s = (j^k)^s
    rw [← pow_mul, mul_comm j s, pow_mul, h4, ← pow_mul, ← he, ← pow_mul j k, mul_comm k s]
  rcases lt_trichotomy k j with hkj|hkj|hkj
  · exact ((power_ratio hr.1 hkj).ne h5.symm).elim
  · exact hkj
  · exact ((power_ratio hs.1 hkj).ne h5).elim

theorem related_sum_sharp {n L : ℕ} (hn : 0 < n) (hpow : ¬ ∃ j : ℕ, n = 2^j)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L)
    (hbig : L^5 < n)
    {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) : 2 * ∑ k ∈ s, k ≤ n := by
  obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
    by_contra! h
    refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
  have hc : s.card ≤ 1 := card_le_one.mpr fun k hk j hj =>
    related_eq (hs k hk) (hs j hj) hq hq2 hd hL hL2 hbig
  rw [mul_sum]
  calc
    _ ≤ ∑ _k ∈ s, n := sum_le_sum fun k hk =>
      (related_data (hs k hk) hq hq2 hd hL hL2 hbig).1
    _ = s.card*n := by simp
    _ ≤ 1*n := Nat.mul_le_mul_right _ hc
    _ = _ := one_mul n

theorem small_prime_mass_sharp {n L D T : ℕ} (hn : 0 < n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L)
    (hbig : L^5 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * (2^D*n^T) ^ smallCount (2^n-n) (2^D*n^T) := by
  classical
  let s := (range n).filter fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j
  have hs : 2 * ∑ k ∈ s, k ≤ n := by
    by_cases hpow : ∃ j : ℕ, n = 2^j
    · simp [s,hpow]
    · exact related_sum_sharp hn hpow hL hL2 hbig (fun k hk => (mem_filter.mp hk).2.1)
  let A := ∏ k ∈ s, (2^k-k)
  have hA : 0 < A := prod_pos fun k _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hAb : A ≤ 2^(n/2) := calc
    _ ≤ ∏ k ∈ s, 2^k := prod_le_prod' fun k _ => Nat.sub_le _ _
    _ = 2^(∑ k ∈ s, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (cover_estimate (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hA ?_)
    (Nat.mul_le_mul_right _ hAb)
  intro p v hp hpB hpn hpv
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,hlift⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  exact (hlift v hpv).trans (Finset.dvd_prod_of_mem (fun k => 2^k-k)
    (show k ∈ s from mem_filter.mpr ⟨mem_range.mpr hkn,hrel,hpow⟩))

theorem small_count_lower {n L D T : ℕ} (hn : 0 < n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L) (hbig : L^5 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    n ≤ n/2 + (D+L*T) * smallCount (2^n-n) (2^D*n^T) + 1 := by
  let r := smallCount (2^n-n) (2^D*n^T)
  have hm := small_prime_mass_sharp hn hL hL2 hbig hN hD hT h
  have h4 : 2*n ≤ 2^n := by
    clear * - n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ m => omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2^n-n)*2 := by omega
    _ ≤ 2^(n/2) * (2^D*n^T)^r * 2 := Nat.mul_le_mul_right _ hm
    _ ≤ 2^(n/2) * (2^D*(2^L)^T)^r * 2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_succ]

end PrimeCollision
namespace PrimeCollision

def checkUp (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | r+1 => f (r+1) && checkUp f r

def goodA (l t i h A : ℕ) : Bool :=
  if A ≤ 1 ∨ h % A ≠ 0 then true else
    let k := 2^i*A
    let n := (l*k-h)/t
    decide (k < 3 ∨ n ≤ k ∨ l*k ≠ t*n+h ∨ k^l ≠ 2^h*n^t)

def goodJ (l t i j : ℕ) : Bool :=
  let h := l*i-t*j
  if h < 3^t ∨ h % 2^min i j ≠ 0 then true
  else checkUp (goodA l t i h) h

def okRelations : Bool :=
  checkUp (fun l => checkUp (fun t => if l ≤ t then true else
    checkUp (fun i => checkUp (fun j => goodJ l t i (j-1)) 25) 24) 5) 15

theorem checkUp_spec {f : ℕ → Bool} {m i : ℕ} (h : checkUp f m = true)
    (hi : 0 < i) (hle : i ≤ m) : f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkUp, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hle with rfl|hlt
    · exact h.1
    · exact ih h.2 (by omega)

theorem checked_ne (hc : okRelations = true)
    {l t i j h A k n : ℕ}
    (hl : l ≤ 15) (ht : 0 < t) (ht5 : t ≤ 5) (htl : t < l)
    (hi : 0 < i) (hi24 : i ≤ 24) (hj : j ≤ 24)
    (hh : h = l*i-t*j) (hb : 3^t ≤ h) (hd : 2^min i j ∣ h)
    (ha : 1 < A) (had : A ∣ h) (hk : k = 2^i*A)
    (hk3 : 3 ≤ k) (hkn : k < n) (hr : l*k = t*n+h) : k^l ≠ 2^h*n^t := by
  unfold okRelations at hc
  have h1 := checkUp_spec hc (ht.trans htl) hl
  have h2 := checkUp_spec h1 ht ht5
  rw [if_neg (not_le.mpr htl)] at h2
  have h3 := checkUp_spec h2 hi hi24
  have h4 := checkUp_spec h3 (Nat.succ_pos j) (Nat.succ_le_succ hj)
  change goodJ l t i j = true at h4
  unfold goodJ at h4
  dsimp only at h4
  rw [← hh, if_neg (by simp [hb.not_gt, Nat.mod_eq_zero_of_dvd hd])] at h4
  have h5 := checkUp_spec h4 (by omega : 0 < A) (Nat.le_of_dvd
    ((by positivity : 0 < 3^t).trans_le hb) had)
  unfold goodA at h5
  have hn : (l*k-h)/t = n := by rw [hr,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ ht]
  simp only [if_neg (by simp [ha.not_ge, Nat.mod_eq_zero_of_dvd had] :
    ¬(A ≤ 1 ∨ h % A ≠ 0)), ← hk, hn, decide_eq_true_eq] at h5
  exact ((h5.resolve_left hk3.not_gt).resolve_left hkn.not_ge).resolve_left (not_not.mpr hr)

theorem factor_bound {n q L : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hb : n ≤ q^L) : n.factorization q ≤ L :=
  (Nat.pow_le_pow_iff_right hq.one_lt).mp
    ((Nat.le_of_dvd hn (Nat.ordProj_dvd n q)).trans hb)

theorem no_small_relation (hc : okRelations = true) {n k q : ℕ}
    (hr : Related n k) (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hN : n ≤ 2^24) : False := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  let i := k.factorization 2
  let j := n.factorization 2
  let A := k / 2^i
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hl : 0 < l := ht.trans htl
  have hk3 := hr.1
  have hkn := hr.2.1
  have hk : 0 < k := by omega
  have hn := hk.trans hkn
  have hi24 : i ≤ 24 := factor_bound hk Nat.prime_two (hkn.le.trans hN)
  have hj24 : j ≤ 24 := factor_bound hn Nat.prime_two hN
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have : q ≠ 2 := fun he => hq2 (by rw [he])
    omega
  have hl15 : l ≤ 15 := by
    by_contra! hbad
    have hz : 3^16 ≤ (2:ℕ)^24 := calc
      _ ≤ 3^l := Nat.pow_le_pow_right (by decide) hbad
      _ ≤ q^l := Nat.pow_le_pow_left hq3 l
      _ ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n q)
      _ ≤ _ := hN
    exact (by decide : ¬3^16 ≤ (2:ℕ)^24) hz
  have hv : l*i = h + t*j := by
    have hm := congrArg (fun x : ℕ => x.factorization 2) h2
    simp only [Nat.factorization_mul (by positivity : (2:ℕ)^h ≠ 0)
      (by positivity : n^t ≠ 0), Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_eq_same, mul_one] at hm
    exact hm
  have hi : 0 < i := Nat.pos_of_mul_pos_left (by rw [hv]; omega : 0 < l*i)
  have hqk : q^t ∣ k := Nat.ordProj_dvd k q
  have hqn : q^t ∣ n := (Nat.pow_dvd_pow q htl.le).trans (Nat.ordProj_dvd n q)
  have hdiv {d : ℕ} (hd1 : d ∣ k) (hd2 : d ∣ n) : d ∣ h := by
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hb : 3^t ≤ h := (Nat.pow_le_pow_left hq3 t).trans (Nat.le_of_dvd hh (hdiv hqk hqn))
  have ht5 : t ≤ 5 := by
    by_contra! hbad
    have hbad' := (Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ t from hbad)).trans hb
    have := Nat.mul_le_mul hl15 hi24
    omega
  have hd' : 2^min i j ∣ h := hdiv
    ((Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd k 2))
    ((Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (Nat.ordProj_dvd n 2))
  have hw : A ∣ k := Nat.ordCompl_dvd k 2
  have hcop : A.Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hk.ne').symm
  have hdn : A ∣ n := by
    have hh' := pow_dvd_pow_of_dvd hw l
    rw [h2] at hh'
    have hdn' := ((hcop.pow_left l).pow_right h).dvd_of_dvd_mul_left hh'
    exact (Nat.pow_dvd_pow_iff hl.ne').mp (hdn'.trans (Nat.pow_dvd_pow n htl.le))
  have heq : k = 2^i * A := (Nat.ordProj_mul_ordCompl_eq_self k 2).symm
  have ha : 1 < A := by
    have hqk' := dvd_trans (dvd_pow_self q ht.ne') hqk
    rw [heq] at hqk'
    have hx : q ∣ A := (hq.dvd_mul.mp hqk').resolve_left fun hd2 => hq2 (hq.dvd_of_dvd_pow hd2)
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_mul_pos_left (heq ▸ hk : 0 < 2^i*A)) hx)
  exact checked_ne hc hl15 ht ht5 htl hi hi24 hj24 (show h = l*i-t*j by omega) hb hd' ha
    (hdiv hw hdn) heq hk3 hkn h1 h2

theorem log_fifth_estimate {d : ℕ} (hd : 24 ≤ d) : (d+1)^5 < 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2))
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
    ring_nf
    omega

theorem sum_bound (hc : okRelations = true) {n : ℕ} (hn : 0 < n)
    (hpow : ¬ ∃ j : ℕ, n = 2^j) {s : Finset ℕ} (hs : ∀ k ∈ s, Related n k) :
    2 * ∑ k ∈ s, k ≤ n := by
  by_cases hN : n ≤ 2^24
  · obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
      by_contra! h
      refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
      intro q hq hd
      exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
    have hempty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
      no_small_relation hc (hs k hk) hq hq2 hd hN
    simp [hempty]
  · have hd := Nat.le_log_of_pow_le (by decide : 1 < 2) (le_of_not_ge hN)
    exact related_sum_sharp hn hpow (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
      (by omega) ((log_fifth_estimate hd).trans_le (Nat.pow_log_le_self 2 hn.ne')) hs

open OMA.S_oeis_a242292 Finset

theorem uniform_mass (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * (2^D*n^T) ^ smallCount (2^n-n) (2^D*n^T) := by
  classical
  let s := (range n).filter fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j
  have hs : 2 * ∑ k ∈ s, k ≤ n := by
    by_cases hpow : ∃ j : ℕ, n = 2^j
    · simp [s,hpow]
    · exact sum_bound hc hn hpow (fun k hk => (mem_filter.mp hk).2.1)
  let A := ∏ k ∈ s, (2^k-k)
  have hA : 0 < A := prod_pos fun k _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hAb : A ≤ 2^(n/2) := calc
    _ ≤ ∏ k ∈ s, 2^k := prod_le_prod' fun k _ => Nat.sub_le _ _
    _ = 2^(∑ k ∈ s, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (cover_estimate (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hA ?_)
    (Nat.mul_le_mul_right _ hAb)
  intro p v hp hpB hpn hpv
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,hlift⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  exact (hlift v hpv).trans (Finset.dvd_prod_of_mem (fun k => 2^k-k)
    (show k ∈ s from mem_filter.mpr ⟨mem_range.mpr hkn,hrel,hpow⟩))

theorem uniform_count (hc : okRelations = true) {n L D T : ℕ} (hn : 0 < n)
    (hL : n ≤ 2^L)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    n ≤ n/2 + (D+L*T) * smallCount (2^n-n) (2^D*n^T) + 1 := by
  let r := smallCount (2^n-n) (2^D*n^T)
  have hm := uniform_mass hc hn hN hD hT h
  have h4 : 2*n ≤ 2^n := by
    clear * - n
    induction n with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ m => omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2^n-n)*2 := by omega
    _ ≤ 2^(n/2) * (2^D*n^T)^r * 2 := Nat.mul_le_mul_right _ hm
    _ ≤ 2^(n/2) * (2^D*(2^L)^T)^r * 2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_succ]

def smallPart (m B : ℕ) : ℕ := ∏ p ∈ smallPrimes m B, p ^ m.factorization p

theorem cover_part {m B A : ℕ} (hm : 0 < m) (hA : 0 < A)
    (h : ∀ p v : ℕ, p.Prime → B < p → p ∣ m → p^v ∣ m → p^v ∣ A) :
    m ≤ A * smallPart m B := by
  let s := smallPrimes m B
  let F (p : ℕ) := p ^ m.factorization p
  have hd : m ∣ A * ∏ p ∈ s, F p := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p v hp hv
    rcases Nat.eq_zero_or_pos v with rfl|hv'
    · simp
    have hpm := dvd_trans (dvd_pow_self p hv'.ne') hv
    by_cases hB : B < p
    · exact dvd_mul_of_dvd_left (h p v hp hB hpm hv) _
    have hps : p ∈ s := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩, le_of_not_gt hB⟩
    exact dvd_mul_of_dvd_right
      ((Nat.pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hm.ne').mp hv)).trans
      (Finset.dvd_prod_of_mem F hps)) _
  have hpos : 0 < ∏ p ∈ s, F p := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  exact Nat.le_of_dvd (Nat.mul_pos hA hpos) hd

theorem uniform_part (hc : okRelations = true) {n D T : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ 2^(n/2) * smallPart (2^n-n) (2^D*n^T) := by
  classical
  let s := (range n).filter fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j
  have hs : 2 * ∑ k ∈ s, k ≤ n := by
    by_cases hpow : ∃ j : ℕ, n = 2^j
    · simp [s,hpow]
    · exact sum_bound hc hn hpow (fun k hk => (mem_filter.mp hk).2.1)
  let A := ∏ k ∈ s, (2^k-k)
  have hA : 0 < A := prod_pos fun k _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hAb : A ≤ 2^(n/2) := calc
    _ ≤ ∏ k ∈ s, 2^k := prod_le_prod' fun k _ => Nat.sub_le _ _
    _ = 2^(∑ k ∈ s, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans (cover_part (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hA ?_)
    (Nat.mul_le_mul_right _ hAb)
  intro p v hp hpB hpn hpv
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,hlift⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  exact (hlift v hpv).trans (Finset.dvd_prod_of_mem (fun k => 2^k-k)
    (show k ∈ s from mem_filter.mpr ⟨mem_range.mpr hkn,hrel,hpow⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem relations_test : okRelations = true := by decide +kernel
end PrimeCollision
namespace PrimeCollision
open OMA.S_oeis_a242292

def term (n : ℕ) := 2^n-n

def blockProd (s : ℕ) : ℕ → ℕ
  | 0 => term s
  | d+1 => blockProd s d * blockProd (s+2^d) d

def sweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      (Nat.gcd w (term s))^s % (term s) != 0
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    sweep s d (w % left) && sweep t d (w * left % blockProd t d)

theorem term_dvd_block {n s d : ℕ} (h : s ≤ n) (h' : n < s+2^d) :
    term n ∣ blockProd s d := by
  induction d generalizing s with
  | zero =>
    rw [pow_zero] at h'
    rw [show n = s by omega, blockProd]
  | succ d ih =>
    rw [blockProd]
    rw [pow_succ] at h'
    by_cases hn : n < s+2^d
    · exact dvd_mul_of_dvd_left (ih h hn) _
    · exact dvd_mul_of_dvd_right (ih (le_of_not_gt hn) (by omega)) _

theorem leaf_certificate {w n : ℕ} (h : ¬∃ p : ℕ, Prim n p)
    (hw : ∀ p : ℕ, p.Prime → p ∣ term n →
      (∃ k, 0 < k ∧ k < n ∧ p ∣ term k) → p ∣ w) :
    (Nat.gcd w (term n))^n % term n = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p v hp hd
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp
  have hpn := dvd_trans (dvd_pow_self p hv.ne') hd
  have hprim : ∃ k, 0 < k ∧ k < n ∧ p ∣ term k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  have hw' := Nat.dvd_gcd (hw p hp hpn hprim) hpn
  have hpos : 0 < term n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hvn : v ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (((Nat.pow_le_pow_left hp.two_le v).trans (Nat.le_of_dvd hpos hd)).trans (Nat.sub_le _ _))
  exact (Nat.pow_dvd_pow _ hvn).trans (pow_dvd_pow_of_dvd hw' _)

theorem sweep_sound {n s d w : ℕ}
    (hlo : s ≤ n) (hhi : n < s+2^d)
    (hw : ∀ p k, p ∣ term n → 0 < k → k < s → p ∣ term k → p ∣ w)
    (hs : sweep s d w = true) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ) := by
  induction d generalizing s w with
  | zero =>
    rw [pow_zero] at hhi
    have hsn : s = n := by omega
    subst s
    have h0 : (Nat.gcd w (term n))^n % term n = 0 := by
      refine leaf_certificate h ?_
      rintro p _ hp ⟨k,hk,hkn,hd⟩
      exact hw p k hp hk hkn hd
    simpa [sweep,h0,or_assoc] using hs
  | succ d ih =>
    rw [sweep] at hs
    obtain ⟨hsL,hsR⟩ := Bool.and_eq_true_iff.mp hs
    rw [pow_succ] at hhi
    by_cases hmid : n < s+2^d
    · refine ih hlo hmid ?_ hsL
      intro p k hp hk hks hd
      exact (Nat.dvd_mod_iff (hp.trans (term_dvd_block hlo hmid))).mpr (hw p k hp hk hks hd)
    · have ht := le_of_not_gt hmid
      have hu : n < s+2^d+2^d := by omega
      refine ih ht hu ?_ hsR
      intro p k hp hk hks hd
      apply (Nat.dvd_mod_iff (hp.trans (term_dvd_block ht hu))).mpr
      by_cases hl : k < s
      · exact dvd_mul_of_dvd_left (hw p k hp hk hl hd) _
      · exact dvd_mul_of_dvd_right (hd.trans (term_dvd_block (le_of_not_gt hl) hks)) _

theorem prefix_by_sweep {d : ℕ} (hd : sweep 1 d 1 = true) {n : ℕ}
    (hn : 0 < n) (hup : n ≤ 2^d) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ) :=
  sweep_sound hn (by omega : n < 1 + 2^d)
    (by intro p k _ hk h1; omega) hd h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sweep_test : sweep 1 15 1 = true := by decide +kernel

theorem prefix_32768 {n : ℕ} (hn : 0 < n) (hup : n ≤ 32768)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) :=
  prefix_by_sweep sweep_test hn hup h

/-- A sufficient condition referring only to the factorization of the current term. -/
theorem of_small_part
    (hs : ∀ n : ℕ, 32768 < n → ∃ T D : ℕ, T ≤ n ∧ 3 ≤ D ∧ n ≤ T*D ∧
      2^(n/2)*smallPart (2^n-n) (2^D*n^T) < 2^n-n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 32768 with hle|hgt
  · exact prefix_32768 hn hle h
  obtain ⟨T,D,hT,hD,hN,hsize⟩ := hs n hgt
  exact (hsize.not_ge (uniform_part relations_test hn hN hD hT h)).elim

theorem of_small_count
    (hs : ∀ n : ℕ, 32768 < n → ∃ T D L : ℕ, T ≤ n ∧ 3 ≤ D ∧ n ≤ T*D ∧
      n ≤ 2^L ∧ n/2 + (D+L*T)*smallCount (2^n-n) (2^D*n^T) + 1 < n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 32768 with hle|hgt
  · exact prefix_32768 hn hle h
  obtain ⟨T,D,L,hT,hD,hN,hL,hsize⟩ := hs n hgt
  exact (hsize.not_ge (uniform_count relations_test hn hL hN hD hT h)).elim

end PrimeCollision
namespace PrimeCollision
open OMA.S_oeis_a242292

theorem primitive_by_period {n p d : ℕ} (hp : p.Prime) (hnp : n ≤ p)
    (hpn : p ∣ 2^n - n) (hd : 0 < d) (hper : (2:ℕ)^d ≡ 1 [MOD p])
    (hcheck : ∀ r : Fin d, let k := 2^r.val % p
      0 < k → k < n → k % d ≠ r.val) : Prim n p := by
  refine ⟨hp,hpn,?_⟩
  intro k hk hkn hdv
  have hmod : (2:ℕ)^k ≡ 2^(k%d) [MOD p] := by
    conv_lhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hper.pow (k/d)).mul_left (2^(k%d))
  have heq : 2^(k%d) % p = k := by
    have heq' := (pow_congr hdv).trans hmod
    exact Eq.trans heq'.symm (Nat.mod_eq_of_lt (hkn.trans_le hnp))
  have hbad := hcheck ⟨k%d, Nat.mod_lt k hd⟩
  dsimp only at hbad
  rw [heq] at hbad
  exact hbad hk hkn rfl

theorem primitive_65536 : Prim 65536 92737 := by
  apply primitive_by_period (d := 63)
  · norm_num
  · decide
  · decide +kernel
  · decide
  · decide
  · decide +kernel

set_option exponentiation.threshold 65536 in
theorem count_obstruction {T D L : ℕ} (hN : 65536 ≤ T*D) (hL : 65536 ≤ 2^L) :
    65536 ≤ 65536/2 + (D+L*T)*smallCount (2^65536-65536) (2^D*65536^T) + 1 := by
  have hl : 16 ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hL
  have hd : 0 < D := Nat.pos_of_mul_pos_left (by omega : 0 < T*D)
  have hB : 2 ≤ 2^D * 65536^T :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  let m : ℕ := 2^65536-65536
  have hm : 0 < m := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have h16 : 2^16 ∣ m := Nat.dvd_sub
    (Nat.pow_dvd_pow _ (by decide : 16 ≤ 65536)) (by decide)
  have hv := (Nat.prime_two.pow_dvd_iff_le_factorization hm.ne').mp h16
  have h2m : 2 ∣ m := (dvd_pow_self 2 (by decide : 16 ≠ 0)).trans h16
  have hmem : 2 ∈ smallPrimes m (2^D*65536^T) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2m,hm.ne'⟩, hB⟩
  have hc : 16 ≤ smallCount m (2^D*65536^T) :=
    hv.trans (Finset.single_le_sum (f := fun p => m.factorization p)
      (fun _ _ => Nat.zero_le _) hmem)
  have hsum : 2048 ≤ D + L*T := by
    have := Nat.mul_le_mul_right T hl
    nlinarith [sq_nonneg ((D:ℤ)-16*T)]
  exact le_trans (by decide : 65536 ≤ 65536/2 + 2048*16 + 1)
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hsum hc) _) _)

end PrimeCollision
-- The comparison of hit differences is inspired by the answer by fedja at https://mathoverflow.net/a/255471.

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset

theorem pair_count {S : Finset ℕ} {g : ℕ → ℕ} {R : ℕ}
    (hb : ∀ x ∈ S, ∀ y ∈ S, x < y → g (y-x) < R)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S, x < y → u < v →
      g (y-x) = g (v-u) → x = u ∧ y = v) :
    S.card*S.card ≤ S.card + R*2 := by
  let f (p : ℕ × ℕ) := if p.1 < p.2 then (g (p.2-p.1),true) else (g (p.1-p.2),false)
  have hc : S.offDiag.card ≤ (range R ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,y⟩ hp
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      change x ≠ y at hxy
      simp only [f, SetLike.mem_coe, mem_product, mem_range, mem_univ, and_true]
      split_ifs with h
      · exact hb x hx y hy h
      · exact hb y hy x hx (by omega)
    · rintro ⟨x,y⟩ hp ⟨u,v⟩ hq he
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      obtain ⟨hu,hv,huv⟩ := mem_offDiag.mp hq
      change x ≠ y at hxy
      change u ≠ v at huv
      simp only [f] at he
      split_ifs at he with h1 h2 h3 <;> simp only [Prod.mk.injEq,
        Bool.true_eq_false, Bool.false_eq_true, and_false, and_true] at he ⊢
      · exact hi x hx y hy u hu v hv h1 h2 he
      · exact (hi y hy x hx v hv u hu (by omega) (by omega) he).symm
  rw [offDiag_card, card_product, card_range, show (univ : Finset Bool).card = 2 by decide] at hc
  omega

theorem pair_mod {x y u v M : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (hle : y-x ≤ v-u) :
    2^(v-u-(y-x)) * (y*u) ≡ x*v [MOD M] := by
  have h1 : y ≡ 2^(y-x) * x [MOD M] := by
    apply (pow_congr hy).trans
    conv_lhs => rw [← Nat.sub_add_cancel hxy.le, pow_add]
    exact (pow_congr hx).symm.mul_left _
  have h2 : v ≡ 2^(v-u) * u [MOD M] := by
    apply (pow_congr hv).trans
    conv_lhs => rw [← Nat.sub_add_cancel huv.le, pow_add]
    exact (pow_congr hu).symm.mul_left _
  apply ((h1.mul_right u).mul_left _).trans
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm _ x, mul_assoc]
  exact h2.symm.mul_left _

theorem equal_gap {x y u v M R : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (he : y-x = v-u) (hd : y-x < R) (hx1 : x-u < R) (hu1 : u-x < R)
    (hM : R*R ≤ M) : x = u ∧ y = v := by
  wlog hl : x ≤ u generalizing x y u v
  · obtain ⟨h1,h2⟩ := this hu hv hx hy huv hxy he.symm (by omega) hu1 hx1 (by omega)
    exact ⟨h1.symm,h2.symm⟩
  have hm := pair_mod hx hy hu hv hxy huv he.le
  rw [← he, Nat.sub_self, pow_zero, one_mul] at hm
  have hdf : y*u = x*v + (u-x)*(y-x) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hl
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hxy.le
    rw [show v = x+a+b by omega, ha, hb, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    ring
  have hdv : M ∣ (u-x)*(y-x) := by
    rw [hdf, Nat.add_modEq_left_iff] at hm
    exact hm
  have hlt := (Nat.mul_lt_mul_of_lt_of_le hu1 hd.le (by omega : 0 < R)).trans_le hM
  have h0 := Nat.eq_zero_of_dvd_of_lt hdv hlt
  have := (mul_eq_zero.mp h0).resolve_right (by omega)
  omega

theorem block_low {S : Finset ℕ} {j M c : ℕ} (hM : 2^(4*j) ≤ M)
    (hd : ∀ x ∈ S, M ∣ 2^x-x) (hc : ∀ x ∈ S, x / 4^j = c) :
    S.card ≤ 2 * 2^j := by
  have hclose : ∀ x ∈ S, ∀ y ∈ S, y-x < 4^j := by
    intro x hx y hy
    have h1 := Nat.div_mul_le_self x (4^j)
    have h2 := Nat.lt_div_mul_add (a := y) (by positivity : 0 < 4^j)
    rw [hc x hx] at h1
    rw [hc y hy] at h2
    have : 0 < 4^j := by positivity
    omega
  have hpair : S.card*S.card ≤ S.card + 4^j*2 := by
    refine pair_count (g := id) (fun x hx y hy _ => hclose x hx y hy) ?_
    intro x hx y hy u hu v hv hxy huv he
    refine equal_gap (hd x hx) (hd y hy) (hd u hu) (hd v hv) hxy huv he
      (hclose x hx y hy) (hclose u hu x hx) (hclose x hx u hu) ?_
    rw [← mul_pow]
    rw [pow_mul] at hM
    exact hM
  rw [show (4:ℕ)^j = (2^j)^2 by rw [← pow_mul, mul_comm, pow_mul]; rfl] at hpair
  have hpos := Nat.one_le_pow j 2 (by decide)
  nlinarith

theorem low_hits {S : Finset ℕ} {j m M : ℕ} (hjm : j ≤ m)
    (hM : 2^(4*j) ≤ M) (hx : ∀ x ∈ S, x < 4^m)
    (hd : ∀ x ∈ S, M ∣ 2^x-x) :
    S.card ≤ 2 * 2^j * 4^(m-j) := by
  have hf : ∀ x ∈ S, x / 4^j ∈ range (4^(m-j)) := by
    intro x h
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hjm]
    exact hx x h
  have hb : ∀ c ∈ range (4^(m-j)), (S.filter fun x => x / 4^j = c).card ≤ 2*2^j := by
    intro c _
    exact block_low hM (fun x h => hd x (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  simpa using card_le_mul_card_image_of_maps_to (f := fun x => x/4^j) hf _ hb

theorem large_gap {x y u v M m b : ℕ} (hx : M ∣ 2^x-x) (hy : M ∣ 2^y-y)
    (hu : M ∣ 2^u-u) (hv : M ∣ 2^v-v) (hxy : x < y) (huv : u < v)
    (hyb : y < 4^m) (hvb : v < 4^m) (hsep : Odd x ∧ Odd v ∨ v < 2*u)
    (hM : 2^(max (8*m) b) ≤ M)
    (hle : y-x ≤ v-u) (hclose : 2*(v-u-(y-x)) < b) :
    x = u ∧ y = v := by
  let a := v-u-(y-x)
  have hex : a + 4*m < max (8*m) b := by dsimp [a]; omega
  have hsize : 2^a * (4^m*4^m) < M := by
    rw [← mul_pow, show (4:ℕ)*4 = 2^4 by decide, ← pow_mul, ← pow_add]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hex).trans_le hM
  have hsmall : 4^m*4^m < M :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a)).trans_lt hsize
  have heq := (pair_mod hx hy hu hv hxy huv hle).eq_of_lt_of_lt
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul hyb.le (huv.trans hvb).le)).trans_lt hsize)
    ((Nat.mul_le_mul (hxy.trans hyb).le hvb.le).trans_lt hsmall)
  have ha : a = 0 := by
    by_contra hne
    rcases hsep with ⟨ho,hvO⟩|hlt
    · have h2 : 2 ∣ x*v := by
        rw [← heq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ hne) _
      exact (Nat.not_even_iff_odd.mpr (ho.mul hvO)) (even_iff_two_dvd.mpr h2)
    · have hlt' : x*v < 2^a * (y*u) := calc
        _ ≤ y*v := Nat.mul_le_mul_right v hxy.le
        _ < y*(2*u) := Nat.mul_lt_mul_of_pos_left hlt (by omega)
        _ = 2*(y*u) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_self_pow hne _)
      exact hlt'.ne heq.symm
  dsimp [a] at ha
  exact equal_gap hx hy hu hv hxy huv (by omega) (by omega) (by omega) (by omega) hsmall.le

def Separated (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ u ∈ S, ∀ v ∈ S, Odd x ∧ Odd v ∨ v < 2*u

theorem high_hits {S : Finset ℕ} {j m M : ℕ} (hjm : j ≤ m)
    (hM : 2^(max (8*m) (4^j)) ≤ M) (hx : ∀ x ∈ S, x < 4^m)
    (ho : Separated S) (hd : ∀ x ∈ S, M ∣ 2^x-x) :
    S.card ≤ 4 * 2^(m-j) := by
  let g := fun d : ℕ => 2*d / 4^j
  have hf : ∀ x ∈ S, ∀ y ∈ S, x < y → g (y-x) < 2*4^(m-j) := by
    intro x _ y hy _
    unfold g
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_assoc, ← pow_add, Nat.sub_add_cancel hjm]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.sub_le y x).trans_lt (hx y hy)) (by decide)
  have hg : ∀ d e, g d = g e → 2*(e-d) < 4^j := by
    intro d e he
    have h1 := Nat.div_mul_le_self (2*d) (4^j)
    have h2 := Nat.lt_div_mul_add (a := 2*e) (by positivity : 0 < 4^j)
    unfold g at he
    rw [he] at h1
    have : 0 < 4^j := by positivity
    omega
  have hc : S.card*S.card ≤ S.card + 2*4^(m-j)*2 := by
    apply pair_count hf
    intro x hx' y hy u hu v hv hxy huv he
    rcases le_total (y-x) (v-u) with hle|hle
    · exact large_gap (hd x hx') (hd y hy) (hd u hu) (hd v hv) hxy huv
        (hx y hy) (hx v hv) (ho x hx' u hu v hv) hM hle (hg _ _ he)
    · obtain ⟨h1,h2⟩ := large_gap (hd u hu) (hd v hv) (hd x hx') (hd y hy) huv hxy
        (hx v hv) (hx y hy) (ho u hu x hx' y hy) hM hle (hg _ _ he.symm)
      exact ⟨h1.symm,h2.symm⟩
  rw [show (4:ℕ)^(m-j) = (2^(m-j))^2 by rw [← pow_mul, mul_comm, pow_mul]; rfl] at hc
  have hpos := Nat.one_le_pow (m-j) 2 (by decide)
  nlinarith

def wt (p x : ℕ) := Nat.log 2 (p ^ (2^x-x).factorization p)

theorem wt_bound (p x : ℕ) : wt p x ≤ x := by
  have hn : 0 < 2^x-x := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hp := Nat.le_of_dvd hn (Nat.ordProj_dvd (2^x-x) p)
  exact (Nat.log_mono_right (b := 2) (hp.trans (Nat.sub_le _ _))).trans
    (Nat.log_pow (by decide) _).le

theorem common_power {S : Finset ℕ} {p b : ℕ} (hp : p.Prime)
    (hb : ∀ x ∈ S, b ≤ wt p x) :
    ∃ M : ℕ, 2^b ≤ M ∧ ∀ x ∈ S, M ∣ 2^x-x := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨2^b,le_rfl,by simp [h]⟩
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun x => (2^x-x).factorization p) h
  refine ⟨p^(2^a-a).factorization p, ?_,?_⟩
  · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (hb a ha)).trans
      (Nat.pow_log_le_self _ (pow_ne_zero _ hp.ne_zero))
  · intro x hx
    exact (Nat.pow_dvd_pow _ (hmin x hx)).trans (Nat.ordProj_dvd _ p)

theorem weight_levels {w m : ℕ} (hw : w < 4^m) :
    w ≤ (∑ j ∈ range m, if 16*j ≤ w then 16 else 0) +
      ∑ j ∈ range m, if max (8*m) (4^j) ≤ w then 4^(j+1) else 0 := by
  by_cases h : w < 16*m
  · apply le_add_right
    let a := w/16+1
    have ham : a ≤ m := by omega
    calc
      _ ≤ a*16 := by omega
      _ = ∑ _j ∈ range a, 16 := by simp
      _ = ∑ j ∈ range a, if 16*j ≤ w then 16 else 0 := by
        apply sum_congr rfl
        intro j hj
        have := mem_range.mp hj
        unfold a at this
        rw [if_pos (by omega)]
      _ ≤ _ := sum_le_sum_of_subset (range_mono ham)
  · apply le_add_left
    let j := Nat.log 4 w
    rcases Nat.eq_zero_or_pos w with rfl|h0
    · exact Nat.zero_le _
    have hj : j < m := Nat.log_lt_of_lt_pow h0.ne' hw
    have hmax : max (8*m) (4^j) ≤ w := max_le (by omega) (Nat.pow_log_le_self _ h0.ne')
    apply le_trans _ (single_le_sum (f := fun j => if max (8*m) (4^j) ≤ w then 4^(j+1) else 0)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr hj))
    rw [if_pos hmax]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 4) w).le

theorem low_sum_bound {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) :
    (∑ x ∈ S, ∑ j ∈ range m, if 16*j ≤ wt p x then 16 else 0) ≤ 64 * 4^m := by
  rw [sum_comm]
  let f := fun j : ℕ => 16 * (2 * 2^j * 4^(m-j))
  calc
    _ ≤ ∑ j ∈ range m, f j := by
      apply sum_le_sum
      intro j hj
      let U := S.filter (fun x => 16*j ≤ wt p x)
      obtain ⟨M,hM,hd⟩ := common_power (S := U) (b := 16*j) hp
        (fun _ h => (mem_filter.mp h).2)
      have hc := low_hits (mem_range.mp hj).le
        ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4*j ≤ 16*j)).trans hM)
        (fun x h => hx x (mem_filter.mp (show x ∈ U from h)).1) hd
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left 16 hc
    _ ≤ ∑ j ∈ range m, (64*2^m) * 2^(m-1-j) := by
      apply sum_le_sum
      intro j hj
      have hjm := mem_range.mp hj
      have ha : (4:ℕ)^(m-j) = 2^(m-j)*2^(m-j) := by rw [← mul_pow]; rfl
      unfold f
      rw [ha]
      apply le_of_eq
      have he : (2:ℕ)^j * 2^(m-j) = 2^m := by rw [← pow_add, Nat.add_sub_of_le hjm.le]
      have hf : (2:ℕ)^(m-j) = 2^(m-1-j)*2 := by
        rw [← pow_succ, show m-1-j+1=m-j by omega]
      calc
        _ = 32 * (2^j * 2^(m-j)) * 2^(m-j) := by ring
        _ = (64*2^m) * 2^(m-1-j) := by rw [he,hf]; ring
    _ ≤ _ := by
      rw [← mul_sum, sum_range_reflect (fun j => (2:ℕ)^j), Nat.geomSum_eq (by decide : 2 ≤ 2)]
      simp only [Nat.reduceSub, Nat.div_one]
      calc
        _ ≤ 64 * 2^m * 2^m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = _ := by rw [mul_assoc, ← mul_pow]; rfl

theorem high_sum_bound {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∑ x ∈ S, ∑ j ∈ range m, if max (8*m) (4^j) ≤ wt p x then 4^(j+1) else 0)
      ≤ 16 * 4^m := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range m, (16*2^m) * 2^j := by
      apply sum_le_sum
      intro j hj
      let U := S.filter (fun x => max (8*m) (4^j) ≤ wt p x)
      obtain ⟨M,hM,hd⟩ := common_power (S := U) (b := max (8*m) (4^j)) hp
        (fun _ h => (mem_filter.mp h).2)
      have hc := high_hits (mem_range.mp hj).le hM
        (fun x h => hx x (mem_filter.mp (show x ∈ U from h)).1)
        (fun x h u hu v hv => ho x (mem_filter.mp h).1 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) hd
      rw [← sum_filter, sum_const, smul_eq_mul]
      apply (Nat.mul_le_mul_right _ hc).trans
      have he : (2:ℕ)^(m-j) * 2^j = 2^m := by rw [← pow_add, Nat.sub_add_cancel (mem_range.mp hj).le]
      have ha : (4:ℕ)^j = 2^j*2^j := by rw [← mul_pow]; rfl
      rw [pow_succ, ha, ← he]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, Nat.geomSum_eq (by decide : 2 ≤ 2)]
      simp only [Nat.reduceSub, Nat.div_one]
      calc
        _ ≤ 16 * 2^m * 2^m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = _ := by rw [mul_assoc, ← mul_pow]; rfl

theorem weight_sum {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∑ x ∈ S, wt p x) ≤ 80 * 4^m := by
  have h := sum_le_sum (s := S) (fun x h => weight_levels ((wt_bound p x).trans_lt (hx x h)))
  rw [sum_add_distrib] at h
  apply h.trans
  exact (Nat.add_le_add (low_sum_bound hp hx) (high_sum_bound hp hx ho)).trans (by omega)

theorem prime_contribution {S : Finset ℕ} {m p : ℕ} (hp : p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    p^(∏ x ∈ S, (2^x-x)).factorization p ≤ 2^(81 * 4^m) := by
  have hs : S.card ≤ 4^m := by
    simpa using card_le_card (show S ⊆ range (4^m) from fun x h => mem_range.mpr (hx x h))
  have hm := weight_sum hp hx ho
  rw [Nat.factorization_prod_apply (fun x _ => (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),
    ← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ x ∈ S, 2^(wt p x + 1) := by
      apply prod_le_prod'
      intro x _
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    _ = 2^(∑ x ∈ S, (wt p x + 1)) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem product_lower {S : Finset ℕ} {b : ℕ} (hb : ∀ x ∈ S, b+1 ≤ x) :
    2^(b*S.card) ≤ ∏ x ∈ S, (2^x-x) := by
  rw [pow_mul, ← prod_const]
  apply prod_le_prod'
  intro x h
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (hb x h)
  rw [pow_succ] at h1
  have h2 : 2*x ≤ 2^x := by
    clear * - x
    induction x with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      cases m with
      | zero => decide
      | succ m => omega
  omega

theorem support_bound {S : Finset ℕ} {m b : ℕ} (hx : ∀ x ∈ S, x < 4^m)
    (ho : Separated S) (hb : ∀ x ∈ S, b+1 ≤ x) :
    b*S.card ≤ 81 * 4^m * (∏ x ∈ S, (2^x-x)).primeFactors.card := by
  let P := ∏ x ∈ S, (2^x-x)
  have hP : P ≠ 0 := (prod_pos (s := S) (f := fun x => 2^x-x)
    (fun _ _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self)).ne'
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ P := product_lower hb
    _ = ∏ p ∈ P.primeFactors, p^P.factorization p :=
      Nat.prod_primeFactors_pow_factorization hP
    _ ≤ ∏ _p ∈ P.primeFactors, 2^(81*4^m) :=
      prod_le_prod' fun _ h => prime_contribution (Nat.prime_of_mem_primeFactors h) hx ho
    _ = _ := by rw [prod_const, ← pow_mul]

def slice (m : ℕ) : Finset ℕ := (range (4^m)).image fun i => 2*(4^m+i)+1

def termsProd (s : Finset ℕ) := ∏ x ∈ s, (2^x-x)

theorem termsProd_pos (s : Finset ℕ) : 0 < termsProd s :=
  prod_pos (fun _ _ => Nat.sub_pos_of_lt Nat.lt_two_pow_self)

theorem slice_bounds {x m : ℕ} (hx : x ∈ slice m) :
    x < 4^(m+1) ∧ Odd x ∧ 2*4^m+1 ≤ x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  rw [mem_range] at hi
  rw [pow_succ]
  exact ⟨by omega, ⟨_,rfl⟩, by omega⟩

theorem slice_support (m : ℕ) :
    4^m ≤ 162 * (termsProd (slice m)).primeFactors.card := by
  have hc : (slice m).card = 4^m := by
    unfold slice
    rw [card_image_iff.mpr, card_range]
    intro x _ y _ hxy
    dsimp at hxy
    omega
  have h := support_bound (S := slice m) (m := m+1) (b := 2*4^m)
    (fun x hx => (slice_bounds hx).1) (fun x hx _ _ v hv => Or.inl ⟨(slice_bounds hx).2.1,(slice_bounds hv).2.1⟩)
    (fun x hx => (slice_bounds hx).2.2)
  rw [hc, pow_succ] at h
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 * 4^m)
  apply h.trans
  unfold termsProd
  exact le_of_eq (by ring)

theorem earlier_support {r : ℕ} (hr : 0 < r) :
    Nat.log 2 r * (termsProd (Icc 1 r)).primeFactors.card ≤ 2 * r^2 := by
  let d := Nat.log 2 r
  let P := termsProd (Icc 1 r)
  let large := P.primeFactors.filter fun p => ¬p < 2^d
  have hP : P ≤ 2^(r*r) := by
    calc
      _ ≤ ∏ _x ∈ Icc 1 r, 2^r := prod_le_prod' fun x hx =>
        (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_Icc.mp hx).2)
      _ = _ := by simp [Nat.card_Icc, pow_mul]
  have hlarge : d * large.card ≤ r*r := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ large, 2^d := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ large, p := prod_le_prod' fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ P := Nat.le_of_dvd (termsProd_pos _) ((prod_dvd_prod_of_subset large P.primeFactors
        (fun p => p) (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
      _ ≤ _ := hP
  have hsmall : (P.primeFactors.filter fun p => p < 2^d).card ≤ r := by
    apply le_trans _ (Nat.pow_log_le_self 2 hr.ne')
    conv_rhs => rw [← card_range (2 ^ Nat.log 2 r)]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hcard := card_filter_add_card_filter_not (s := P.primeFactors) (fun p => p < 2^d)
  change d*P.primeFactors.card ≤ _
  rw [← hcard, mul_add]
  exact (Nat.add_le_add (Nat.mul_le_mul (Nat.log_le_self 2 r) hsmall) hlarge).trans
    (by rw [sq,two_mul])

theorem gap_bound {r m : ℕ} (hr : 0 < r) (hsize : 324*r^2 < Nat.log 2 r * 4^m) :
    ∃ n p : ℕ, r < n ∧ n < 4^(m+1) ∧ Prim n p := by
  have hc : (termsProd (Icc 1 r)).primeFactors.card <
      (termsProd (slice m)).primeFactors.card := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left (Nat.log 2 r) ((slice_support m).trans (Nat.mul_le_mul_left 162 h))
    rw [mul_left_comm (Nat.log 2 r)] at h1
    have h2 := hsize.trans_le (h1.trans (Nat.mul_le_mul_left _ (earlier_support hr)))
    linarith
  obtain ⟨p,hp,hp0⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨x,hx,hdiv⟩ := ((Nat.prime_iff.mp hp').dvd_finsetProd_iff
    (S := slice m) (fun x => 2^x-x)).mp hd
  obtain ⟨hx1,_,hx2⟩ := slice_bounds hx
  have hhit : ∃ k : ℕ, 0 < k ∧ p ∣ 2^k-k := ⟨x,by omega,hdiv⟩
  let n := Nat.find hhit
  obtain ⟨hn,hpn⟩ := Nat.find_spec hhit
  have hrn : r < n := by
    by_contra! hle
    exact hp0 (Nat.mem_primeFactors.mpr ⟨hp',hpn.trans (dvd_prod_of_mem
      (fun x => 2^x-x) (show n ∈ Icc 1 r from mem_Icc.mpr ⟨hn,hle⟩)),(termsProd_pos _).ne'⟩)
  exact ⟨n,p,hrn,(Nat.find_min' hhit (show 0 < x ∧ p ∣ 2^x-x from ⟨by omega,hdiv⟩)).trans_lt hx1,
    hp',hpn,fun k hk hkn hd' => Nat.find_min hhit hkn ⟨hk,hd'⟩⟩

theorem quadratic_window {r : ℕ} (hr : 2 ≤ r) :
    ∃ n p : ℕ, r < n ∧ n * Nat.log 2 r < 5184 * r^2 ∧ Prim n p := by
  let d := Nat.log 2 r
  let w := 324 * r^2 / d
  have hd : 0 < d := Nat.log_pos (by decide) hr
  have hw : 0 < w := Nat.div_pos (by
    have h1 : d ≤ r := Nat.log_le_self _ _
    nlinarith) hd
  let m := Nat.log 4 w + 1
  have hsize : 324 * r^2 < d * 4^m := by
    rw [mul_comm d, ← Nat.div_lt_iff_lt_mul hd]
    exact Nat.lt_pow_succ_log_self (by decide) w
  obtain ⟨n,p,hn,hx,hp⟩ := gap_bound (by omega : 0 < r) hsize
  refine ⟨n,p,hn,?_,hp⟩
  calc
    n*d < 4^(m+1)*d := Nat.mul_lt_mul_of_pos_right hx hd
    _ = 16*(4^Nat.log 4 w*d) := by unfold m; rw [pow_succ, pow_succ]; ring
    _ ≤ 16*(w*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hw.ne'))
    _ ≤ 16*(324*r^2) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

def qPart (Q : Finset ℕ) (m : ℕ) := ∏ p ∈ Q, p ^ m.factorization p

theorem sum_qPart_bound {S Q : Finset ℕ} {m : ℕ} (hp : ∀ p ∈ Q, p.Prime)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∏ x ∈ S, qPart Q (2^x-x)) ≤ 2^(81*4^m*Q.card) := by
  unfold qPart
  rw [prod_comm, pow_mul, ← prod_const]
  apply prod_le_prod'
  intro p h
  have h1 := prime_contribution (hp p h) hx ho
  rw [Nat.factorization_prod_apply (fun x _ => (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),
    ← prod_pow_eq_pow_sum] at h1
  exact h1

theorem concentrated_bound {S Q : Finset ℕ} {m b : ℕ}
    (hp : ∀ p ∈ Q, p.Prime)
    (hx : ∀ x ∈ S, 4^m ≤ x ∧ x < 2*4^m)
    (hmass : ∀ x ∈ S, 2^b ≤ qPart Q (2^x-x)) :
    b*S.card ≤ 324*4^m*Q.card := by
  have h1 : ∀ x ∈ S, x < 4^(m+1) := by
    intro x h
    have := hx x h
    rw [pow_succ]
    omega
  have h2 : Separated S := by
    intro x _ u hu v hv
    exact Or.inr ((hx v hv).2.trans_le (Nat.mul_le_mul_left _ (hx u hu).1))
  have h := (prod_le_prod' hmass).trans (sum_qPart_bound hp h1 h2)
  rw [prod_const, ← pow_mul, pow_succ 4, show 81*(4^m*4) = 324*4^m by ring] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem concentration_card {S Q : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hp : ∀ p ∈ Q, p.Prime)
    (hx : ∀ x ∈ S, 4^m ≤ x ∧ x < 2*4^m)
    (hmass : ∀ x ∈ S, 2^(4^(m-1)) ≤ qPart Q (2^x-x)) :
    S.card ≤ 1296*Q.card := by
  have h := concentrated_bound hp hx hmass
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4^(m-1))
  apply h.trans
  apply le_of_eq
  rw [show (4:ℕ)^m = 4^(m-1)*4 by rw [← pow_succ, Nat.sub_add_cancel hm]]
  ring

def heavy (m : ℕ) : Finset ℕ :=
  (Ico (4^m) (2*4^m)).filter fun x => 2^(4^(m-1)) ≤
    qPart (2*4^m).primesLE (2^x-x)

theorem heavy_card {m : ℕ} (hm : 0 < m) :
    (heavy m).card ≤ 1296*(2*4^m).primeCounting := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  exact concentration_card hm (fun _ h => (Nat.mem_primesLE.mp h).2)
    (fun x h => mem_Ico.mp (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)

noncomputable def good (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter (fun k => 0 < k ∧ ∃ p, Prim k p)

theorem mem_good {N k : ℕ} : k ∈ good N ↔ k < N ∧ 0 < k ∧ ∃ p, Prim k p := by
  classical
  simp [good]

theorem prime_first {S : Finset ℕ} {p N : ℕ}
    (hS : ∀ x ∈ S, 0 < x ∧ x < N)
    (hp : p ∈ (termsProd S).primeFactors) :
    ∃ k ∈ good N, p ∈ (2^k-k).primeFactors := by
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨x,hx,hdiv⟩ := ((Nat.prime_iff.mp hp').dvd_finsetProd_iff
    (S := S) (fun x => 2^x-x)).mp hd
  have hhit : ∃ k : ℕ, 0 < k ∧ p ∣ 2^k-k := ⟨x,(hS x hx).1,hdiv⟩
  let n := Nat.find hhit
  obtain ⟨hn,hpn⟩ := Nat.find_spec hhit
  have hnN : n < N := (Nat.find_min' hhit ⟨(hS x hx).1,hdiv⟩).trans_lt (hS x hx).2
  have hprim : Prim n p := ⟨hp',hpn,fun k hk hkn hd' => Nat.find_min hhit hkn ⟨hk,hd'⟩⟩
  exact ⟨n,mem_good.mpr ⟨hnN,hn,p,hprim⟩,Nat.mem_primeFactors.mpr
    ⟨hp',hpn,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩⟩

def bigFactors (m k : ℕ) : Finset ℕ := (2^k-k).primeFactors.filter fun p => 2^m ≤ p

theorem big_count (m k : ℕ) : m*(bigFactors m k).card ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  have ht : 0 < 2^k-k := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  calc
    _ = ∏ _p ∈ bigFactors m k, 2^m := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ bigFactors m k, p := prod_le_prod' fun p h => (mem_filter.mp h).2
    _ ≤ 2^k-k := Nat.le_of_dvd ht ((prod_dvd_prod_of_subset (bigFactors m k)
      (2^k-k).primeFactors (fun p => p) (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ _ := Nat.sub_le _ _

theorem support_from_good {S : Finset ℕ} {N : ℕ} (m : ℕ)
    (hS : ∀ x ∈ S, 0 < x ∧ x < N) :
    m * (termsProd S).primeFactors.card ≤ m*2^m + ∑ k ∈ good N, k := by
  have hsub : (termsProd S).primeFactors ⊆ range (2^m) ∪ (good N).biUnion (bigFactors m) := by
    intro p hp
    obtain ⟨k,hk,hpk⟩ := prime_first hS hp
    rcases lt_or_ge p (2^m) with h|h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hpk,h⟩⟩)
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at h
  apply (Nat.mul_le_mul_left _ h).trans
  rw [mul_add]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
  rw [mul_sum]
  exact sum_le_sum fun k _ => big_count m k

theorem weighted_good {m : ℕ} (hm : 11 ≤ m) :
    m*4^m ≤ 1296 * ∑ k ∈ good (4^m), k := by
  have hx : ∀ x ∈ slice (m-1), 0 < x ∧ x < 4^m := by
    intro x h
    obtain ⟨h1,_,h2⟩ := slice_bounds h
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h1
    exact ⟨by omega,h1⟩
  have h := support_from_good m hx
  have hl := Nat.mul_le_mul_left m (slice_support (m-1))
  rw [mul_left_comm m 162] at hl
  have h1 := Nat.mul_le_mul_left 8 (hl.trans (Nat.mul_le_mul_left _ h))
  have he : 4^(m-1)*4 = 4^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have h2 : 1296*2^m ≤ (4:ℕ)^m := by
    rw [show (4:ℕ)^m = 2^m*2^m by rw [← mul_pow]; rfl]
    exact Nat.mul_le_mul_right _ ((by decide : 1296 ≤ 2^11).trans
      (Nat.pow_le_pow_right (by decide) hm))
  have h3 := Nat.mul_le_mul_left m h2
  have h4 := congrArg (fun x : ℕ => m*x) he
  linarith

theorem limited_sum (a B t : ℕ) :
    (∑ j ∈ range t, if a*4^j < B then a*4^j else 0) ≤ 2*B := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases h : a*4^t < B
    · calc
        _ ≤ ∑ j ∈ range (t+1), a*4^j :=
          sum_le_sum (fun j _ => by split_ifs <;> omega)
        _ = a*(∑ j ∈ range (t+1),4^j) := (mul_sum ..).symm
        _ ≤ a*(2*4^t) := by
          apply Nat.mul_le_mul_left
          rw [Nat.geomSum_eq (by decide : 2 ≤ 4), pow_succ]
          omega
        _ ≤ _ := by linarith
    · rw [sum_range_succ, if_neg h, add_zero]
      exact ih

theorem scaled_good {M j : ℕ} (hM : 11 ≤ M) (hj : j < M) :
    M*4^(2*M) ≤ 1296 * ∑ k ∈ good (4^(2*M)),
      if k*4^j < 4^(2*M) then k*4^j else 0 := by
  let m := 2*M-j
  have hm : M ≤ m := by unfold m; omega
  have he : (4:ℕ)^(2*M) = 4^m*4^j := by rw [← pow_add, show m+j=2*M by unfold m; omega]
  have hs : good (4^m) ⊆ good (4^(2*M)) := by
    intro k hk
    obtain ⟨h1,h2⟩ := mem_good.mp hk
    rw [he]
    exact mem_good.mpr ⟨h1.trans_le (Nat.le_mul_of_pos_right _ (by positivity)),h2⟩
  calc
    _ ≤ m * 4^m * 4^j := by rw [he,← mul_assoc]; gcongr
    _ ≤ (1296 * ∑ k ∈ good (4^m), k)*4^j :=
      Nat.mul_le_mul_right _ (weighted_good (hM.trans hm))
    _ = 1296 * ∑ k ∈ good (4^m), if k*4^j < 4^(2*M) then k*4^j else 0 := by
      rw [mul_assoc, sum_mul]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [if_pos (by rw [he]; exact Nat.mul_lt_mul_of_pos_right (mem_good.mp hk).1 (by positivity))]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset hs)

theorem good_count {M : ℕ} (hM : 11 ≤ M) :
    M^2 ≤ 2592 * (good (4^(2*M))).card := by
  let B := 4^(2*M)
  apply Nat.le_of_mul_le_mul_right _ (by unfold B; positivity : 0 < B)
  calc
    _ = ∑ _j ∈ range M, M*B := by rw [sum_const,card_range,smul_eq_mul,sq,mul_assoc]
    _ ≤ ∑ j ∈ range M, 1296 * ∑ k ∈ good B, if k*4^j < B then k*4^j else 0 :=
      sum_le_sum fun j hj => scaled_good hM (mem_range.mp hj)
    _ = 1296 * ∑ k ∈ good B, ∑ j ∈ range M, if k*4^j < B then k*4^j else 0 :=
      by rw [← mul_sum,sum_comm]
    _ ≤ 1296 * ∑ _k ∈ good B, 2*B :=
      Nat.mul_le_mul_left _ (sum_le_sum fun k _ => limited_sum k B M)
    _ = 2592 * (good B).card * B := by rw [sum_const,smul_eq_mul]; ring

theorem part_eq (B z : ℕ) (hz : z ≠ 0) : smallPart z B = qPart B.primesLE z := by
  have hs : smallPrimes z B ⊆ B.primesLE := by
    intro p hp
    obtain ⟨hf,hb⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hb,Nat.prime_of_mem_primeFactors hf⟩
  apply prod_subset hs
  intro p h h'
  have ha := Nat.mem_primesLE.mp h
  have hd : ¬p ∣ z := fun hdiv => h' (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨ha.2,hdiv,hz⟩,ha.1⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd,pow_zero]

def medium (m n B : ℕ) : Finset ℕ :=
  ((2^n-n).primeFactors.filter fun p => 2*4^m < p ∧ p ≤ B)

theorem split_part {m n B : ℕ} (hB : 2*4^m ≤ B) :
    smallPart (2^n-n) B =
    qPart (medium m n B) (2^n-n) * qPart (2*4^m).primesLE (2^n-n) := by
  have hn := (Nat.sub_pos_of_lt (Nat.lt_two_pow_self (n := n))).ne'
  have hs : smallPrimes (2^n-n) (2*4^m) ⊆ smallPrimes (2^n-n) B := by
    intro p h
    obtain ⟨hf,h⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hf,h.trans hB⟩
  have he : medium m n B = smallPrimes (2^n-n) B \ smallPrimes (2^n-n) (2*4^m) := by
    ext p
    simp only [medium, smallPrimes, mem_filter, mem_sdiff]
    rw [lt_iff_not_ge]
    tauto
  rw [← part_eq _ _ hn,he]
  exact (prod_sdiff (f := fun p => p^(2^n-n).factorization p) hs).symm

theorem medium_necessary (hc : okRelations = true)
    {m n D T : ℕ} (hm : 0 < m) (hx : 4^m ≤ n ∧ n < 2*4^m)
    (hlight : n ∉ heavy m) (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (hnp : ¬∃ p, Prim n p) :
    2^(4^(m-1)-1) ≤ qPart (medium m n (2^D*n^T)) (2^n-n) ∧
    ∀ p ∈ medium m n (2^D*n^T), ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
  have hn : 0 < n := (by positivity : 0 < 4^m).trans_le hx.1
  have ht := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hB : 2*4^m ≤ 2^D*n^T :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (hx.1.trans (Nat.le_self_pow ht.ne' n))
  have hmass := uniform_part hc hn hN hD hT hnp
  rw [split_part hB] at hmass
  have hlt : qPart (2*4^m).primesLE (2^n-n) < 2^(4^(m-1)) :=
    lt_of_not_ge fun h => hlight (mem_filter.mpr ⟨mem_Ico.mpr hx,h⟩)
  constructor
  · by_contra! hmid
    have hlow : 2*n ≤ 2^n := by
      clear * - n
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ]
        cases n with
        | zero => decide
        | succ n => omega
    have hx' : 4^(m-1)*4 ≤ n := by
      rw [← pow_succ,Nat.sub_add_cancel hm]; exact hx.1
    have hpow : 2^(n/2)*(2^(4^(m-1)-1)*2^(4^(m-1))) * 2 ≤ 2^n := by
      rw [← pow_add, ← pow_add, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by have : 0 < 4^(m-1) := pow_pos (by decide) _; omega)
    have h1 := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_lt_of_le hmid hlt.le (by positivity)) (by positivity : 0 < 2^(n/2))
    omega
  · intro p hp
    have h := (mem_filter.mp hp).1
    by_contra! hbad
    exact hnp ⟨p,Nat.prime_of_mem_primeFactors h,Nat.dvd_of_mem_primeFactors h,hbad⟩

theorem pi_bound (m : ℕ) : m * (2*4^m).primeCounting ≤ 5*4^m := by
  let S := (2*4^m).primesLE
  let big := S.filter fun p => ¬p < 2^m
  have hl : m * big.card ≤ 4 * 4^m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ big, 2^m := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ big, p := prod_le_prod' fun p hp => le_of_not_gt (mem_filter.mp hp).2
      _ ≤ ∏ p ∈ S, p := prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
        (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_lt.le)
      _ ≤ 4^(2*4^m) := primorial_le_four_pow _
      _ = _ := by rw [show (4:ℕ)^(2*4^m) = (2^2)^(2*4^m) by rfl, ← pow_mul]; ring
  have hs : (S.filter fun p => p < 2^m).card ≤ 2^m := by
    conv_rhs => rw [← card_range (2^m)]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hsmall : m * (S.filter fun p => p < 2^m).card ≤ 4^m := by
    apply (Nat.mul_le_mul Nat.lt_two_pow_self.le hs).trans
    rw [← mul_pow]; exact le_rfl
  rw [← Nat.primesLE_card_eq_primeCounting,
    ← card_filter_add_card_filter_not (s := S) (fun p => p < 2^m), mul_add]
  exact (Nat.add_le_add hsmall hl).trans (by omega)

theorem heavy_sparse {m : ℕ} (hm : 0 < m) : m * (heavy m).card ≤ 6480*4^m := by
  apply (Nat.mul_le_mul_left m (heavy_card hm)).trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ (pi_bound m)).trans (by omega)

def oddCount (m : ℕ) := ∑ p ∈ m.primeFactors.erase 2, m.factorization p

theorem two_part {n : ℕ} (hn : 0 < n) :
    2^(2^n-n).factorization 2 ≤ n := by
  have h1 := Nat.ordProj_dvd (2^n-n) 2
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h1
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h2.trans (Nat.sub_le _ _))
  have h4 := Nat.dvd_sub (Nat.pow_dvd_pow 2 h3) h1
  rw [Nat.sub_sub_self Nat.lt_two_pow_self.le] at h4
  exact Nat.le_of_dvd hn h4

theorem odd_part_bound {n B r : ℕ} (hn : 0 < n) (hB : 0 < B)
    (hr : oddCount (2^n-n) ≤ r) :
    smallPart (2^n-n) B ≤ n*B^r := by
  let z := 2^n-n
  let S := smallPrimes z B
  let f (p : ℕ) := p ^ z.factorization p
  have hf : 0 < f 2 := by unfold f; positivity
  have hsep : smallPart z B ≤ f 2 * ∏ p ∈ S.erase 2, f p := by
    by_cases h2 : 2 ∈ S
    · exact le_of_eq (mul_prod_erase _ _ h2).symm
    · rw [erase_eq_of_notMem h2]
      exact Nat.le_mul_of_pos_left _ hf
  have hs : S.erase 2 ⊆ z.primeFactors.erase 2 := erase_subset_erase _ (filter_subset _ _)
  apply hsep.trans
  apply Nat.mul_le_mul (two_part hn)
  calc
    _ ≤ ∏ p ∈ S.erase 2, B ^ z.factorization p := by
      apply prod_le_prod'
      intro p hp
      exact Nat.pow_le_pow_left (mem_filter.mp (mem_erase.mp hp).2).2 _
    _ = B^(∑ p ∈ S.erase 2, z.factorization p) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hB ((sum_le_sum_of_subset hs).trans hr)

theorem prefix_relation_bound (hc : okRelations = true)
    {n D T : ℕ} (hn : 0 < n) (hn24 : n ≤ 2^24)
    (hN : n ≤ T*D) (hD : 3 ≤ D) (hT : T ≤ n)
    (h : ¬ ∃ p : ℕ, Prim n p) :
    2^n-n ≤ smallPart (2^n-n) (2^D*n^T) := by
  have hq := cover_part (m := 2^n-n) (B := 2^D*n^T)
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (by decide : 0 < 1)
  rw [one_mul] at hq
  apply hq
  intro p v hp hpB hpn _
  exfalso
  obtain ⟨k,hk,hkn,hpk⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
    by_contra! hh
    exact h ⟨p,hp,hpn,hh⟩
  obtain ⟨hpow,hrel,_⟩ := large_prime_structure hk hkn hpk hpn hN hD hp hT hpB
  apply hpow
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro q hprime hd
  by_contra he
  exact no_small_relation hc hrel hprime
    (fun hd' => he ((Nat.prime_two.dvd_iff_eq hprime.ne_one).mp hd').symm) hd hn24

theorem count_consequence {n L T D A r : ℕ} (hn : 0 < n) (hl : n ≤ 2^L)
    (hr : oddCount (2^n-n) ≤ r)
    (hbound : 2^n-n ≤ 2^A * smallPart (2^n-n) (2^D*n^T)) :
    n ≤ A + (L + (D+L*T)*r) + 1 := by
  have h2 : 2*n ≤ 2^n := by
    clear * - n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ]
      cases n with
      | zero => decide
      | succ n => omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ (2^n-n)*2 := by omega
    _ ≤ 2^A * smallPart (2^n-n) (2^D*n^T) * 2 := Nat.mul_le_mul_right _ hbound
    _ ≤ 2^A * (n * (2^D*n^T)^r) * 2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (odd_part_bound hn (by positivity) hr))
    _ ≤ 2^A * (2^L * (2^D*(2^L)^T)^r) * 2 := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_add, ← pow_succ]

theorem affine_log {n u v j : ℕ}
    (hb : u*(j+1)+v < 2^j) (hn : 2^j ≤ n) :
    u*(Nat.log 2 n+1)+v < n := by
  have hh : ∀ d : ℕ, j ≤ d → u*(d+1)+v < 2^d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => exact hb
    | succ d hd ih =>
      rw [pow_succ]
      have h1 := Nat.le_mul_of_pos_right u (by omega : 0 < d+1)
      rw [Nat.mul_succ u (d+1)]
      omega
  exact (hh _ (Nat.le_log_of_pow_le (by decide) hn)).trans_le
    (Nat.pow_log_le_self _ ((by positivity : 0 < 2^j).trans_le hn).ne')

theorem odd_factors_32 (hc : okRelations = true)
    {n : ℕ} (hn : 65536 < n) (h : ¬ ∃ p : ℕ, Prim n p) :
    32 ≤ oddCount (2^n-n) := by
  by_contra! hr
  have hr31 : oddCount (2^n-n) ≤ 31 := by omega
  have hn0 : 0 < n := by omega
  have hl : n ≤ 2^(Nat.log 2 n+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  by_cases hsmall : n ≤ 2^24
  · have hb := prefix_relation_bound hc hn0 hsmall
      (by omega : n ≤ 62 * (n/62+1)) (by omega) (by omega) h
    have h1 := count_consequence (A := 0) hn0 hl hr31 (by simpa using hb)
    have h2 := affine_log (u := 3846) (v := 64) (j := 16) (by decide)
      (show 2^16 ≤ n by omega)
    omega
  · have hb := uniform_part hc hn0
      (by omega : n ≤ 124 * (n/124+1)) (by omega) (by omega) h
    have h1 := count_consequence hn0 hl hr31 hb
    have h2 := affine_log (u := 15380) (v := 128) (j := 24) (by decide)
      (show 2^24 ≤ n by omega)
    omega

theorem div_choice {n T : ℕ} (ht : 0 < T) (h : 3*T ≤ n) :
    n ≤ T*(n/T+1) ∧ 3 ≤ n/T+1 ∧ T ≤ n ∧ T*(n/T+1) ≤ n+T := by
  have hu := Nat.lt_mul_div_succ n ht
  have hd := (Nat.le_div_iff_mul_le ht).mpr h
  have h1 := Nat.mul_div_le n T
  rw [Nat.mul_succ] at hu ⊢
  omega

theorem growing_bound (hc : okRelations = true) {n L r : ℕ} (hn : 0 < n)
    (hl : n ≤ 2^L) (hr : 0 < r) (hcount : oddCount (2^n-n) ≤ r)
    (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ (16*r^2+4)*L + 4*r+4 := by
  have hL : n ≤ 1 ∨ 0 < L := by
    rcases Nat.eq_zero_or_pos L with he|he
    · simpa [he] using hl
    · exact Or.inr he
  rcases hL with h1|h1
  · omega
  by_cases hsmall : 3*(4*r) ≤ n
  · obtain ⟨hN,hD,hT,hT'⟩ := div_choice (by omega) hsmall
    have hbound := uniform_part hc hn hN hD hT h
    have h2 := count_consequence hn hl hcount hbound
    linarith only [h2,hT',show 2*(n/2) ≤ n by omega]
  · have hh := Nat.le_mul_of_pos_right (16*r^2+4) h1
    nlinarith only [hh,hsmall,hr]

theorem growing_prefix (hc : okRelations = true) {n L r : ℕ} (hn : 0 < n)
    (hl : n ≤ 2^L) (hr : 0 < r) (hcount : oddCount (2^n-n) ≤ r)
    (hsmall : n ≤ 2^24) (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ (4*r^2+2)*L + 2*r+2 := by
  rcases Nat.eq_zero_or_pos L with rfl|hL
  · simp at hl; omega
  by_cases hs : 3*(2*r) ≤ n
  · obtain ⟨hN,hD,hT,hT'⟩ := div_choice (by omega) hs
    have hbound := prefix_relation_bound hc hn hsmall hN hD hT h
    have h2 := count_consequence (A := 0) hn hl hcount (by simpa using hbound)
    linarith only [h2,hT']
  · have hh := Nat.le_mul_of_pos_right (4*r^2+2) hL
    nlinarith only [hh,hs,hr]

theorem modulus_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hlarge : 2^D*n^T < p) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k := by
  have hn := hk.trans hkn
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hD0 : 0 < D := by omega
  by_cases hsmall : k < D
  · exfalso
    apply hlarge.not_ge
    calc
      p ≤ 2^k - k := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk
      _ ≤ 2^k := Nat.sub_le _ _
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hsmall.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hn T)
  have hkd := le_of_not_gt hsmall
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := short_relation hkd hkn hD0 hN
  have hka : k^a ≤ n^T :=
    (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haT)
  have hnb : n^b ≤ n^T := Nat.pow_le_pow_right hn hbT
  have hu : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hlarge
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
  have hk3 := hD.trans hkd
  have hneg : ∀ d, b*n = a*k+d → n^b ≠ 2^d*k^a := fun _ => negative_shift_ne hk3 hkn hb
  rcases hr with hr|hr
  · have hh := (shift_mod (pow_congr hpk) (pow_congr hpn) hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul hw hnb).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (hneg 0 (by omega) (by simpa using hh.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,hh⟩
    exact ⟨no_power_two hrel hlarge hkd hN hpk hpn, hrel⟩
  · exact (hneg e hr ((shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge))).elim

def overlap (n k : ℕ) := Nat.gcd (2^n-n) (2^k-k)

theorem overlap_pos (n k : ℕ) : 0 < overlap n k :=
  Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

def hugeOverlaps (n B : ℕ) := (Ico 1 n).filter fun k => B < overlap n k

theorem total_huge (hc : okRelations = true) {n T D : ℕ} (hn : 0 < n)
    (hN : n ≤ T*D) (hD : 3 ≤ D) :
    ∏ k ∈ hugeOverlaps n (2^D*n^T), overlap n k ≤ 2^(n/2) := by
  let S := hugeOverlaps n (2^D*n^T)
  have hrel : ∀ k ∈ S, (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k := by
    intro k hk
    obtain ⟨hx,hg⟩ := mem_filter.mp hk
    obtain ⟨h0,h1⟩ := mem_Ico.mp hx
    exact modulus_structure h0 h1 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) hN hD hg
  have hsum : 2 * ∑ k ∈ S, k ≤ n := by
    rcases S.eq_empty_or_nonempty with h|⟨i,hi⟩
    · simp [h]
    · exact sum_bound hc hn (hrel i hi).1 (fun k hk => (hrel k hk).2)
  calc
    _ ≤ ∏ k ∈ S, 2^k := prod_le_prod' fun k _ =>
      (Nat.gcd_le_right _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _)
    _ = 2^(∑ k ∈ S, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

open scoped Classical in
noncomputable def suppliers (n A B : ℕ) :=
  (Ico 1 n).filter fun k => overlap n k ≤ B ∧ ∃ p : ℕ, A < p ∧ p ∣ 2^n-n ∧ Prim k p

def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p

theorem rad_covered {n A B : ℕ} (hn : 0 < n) (h : ¬∃ p : ℕ, Prim n p) :
    rad (2^n-n) ∣ primorial A * (∏ k ∈ hugeOverlaps n B, overlap n k)
      * ∏ k ∈ suppliers n A B, overlap n k := by
  classical
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hsmall : p ≤ A
  · have hm : p ∈ (range (A+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q => q) hm) _) _
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩)
    fun he => h ⟨p,he ▸ hprim⟩
  have hp' : p ∣ overlap n k := Nat.dvd_gcd hpn hpk
  have hmem : k ∈ Ico 1 n := mem_Ico.mpr ⟨hk,hkn⟩
  rcases lt_or_ge B (overlap n k) with hgt|hle
  · have hs : k ∈ hugeOverlaps n B := mem_filter.mpr ⟨hmem,hgt⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _) _
  · have hs : k ∈ suppliers n A B :=
      mem_filter.mpr ⟨hmem,hle,p,by omega,hpn,hprim⟩
    exact dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _

theorem rad_bound (hc : okRelations = true) {n L D T : ℕ} (A : ℕ)
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (h : ¬∃ p : ℕ, Prim n p) :
    rad (2^n-n) ≤ 2^(2*A + n/2 + (D+L*T)*(suppliers n A (2^D*n^T)).card) := by
  classical
  let B := 2^D*n^T
  have hpos : ∀ S : Finset ℕ, 0 < ∏ k ∈ S, overlap n k :=
    fun S => prod_pos fun k _ => overlap_pos _ _
  have hsup : ∏ k ∈ suppliers n A B, overlap n k ≤
      2^((D+L*T)*(suppliers n A B).card) := by
    calc
      _ ≤ ∏ _k ∈ suppliers n A B, 2^(D+L*T) := by
        apply prod_le_prod'
        intro k hk
        apply (show overlap n k ≤ B from (mem_filter.mp hk).2.1).trans
        rw [pow_add,pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL T)
      _ = _ := by rw [prod_const,pow_mul 2 (D+L*T)]
  have hpr : primorial A ≤ 2^(2*A) := by
    rw [pow_mul]; exact primorial_le_four_pow _
  rw [pow_add, pow_add 2 (2*A)]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (primorial_pos A) (hpos _)) (hpos _))
    (rad_covered hn h)).trans (Nat.mul_le_mul (Nat.mul_le_mul hpr (total_huge hc hn hN hD)) hsup)

theorem many_suppliers (hc : okRelations = true) {n L D T : ℕ}
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p : ℕ, Prim n p) :
    n ≤ 4*(D+L*T)*(suppliers n (n/16) (2^D*n^T)).card := by
  have hb := hr.trans (Nat.pow_le_pow_left (rad_bound hc (n/16) hn hL hN hD h) 8)
  rw [← pow_mul] at hb
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  rw [mul_assoc 4]
  omega

def oddPart (n : ℕ) := n / 2^n.factorization 2

theorem odd_witness {n : ℕ} (hn : 0 < n) (h : ¬∃ j : ℕ, n = 2^j) :
    ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
  by_contra! hh
  refine h ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro q hq hd
  exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh'; exact hh q hq hh' hd)).symm

theorem odd_transfer {n k q : ℕ} (hr : Related n k) (hq : q.Prime) (hq2 : ¬q ∣ 2)
    (hd : q ∣ k) : q ∣ n := by
  obtain ⟨_,_,a,b,e,ha,_,_,_,h⟩ := hr
  have hqk := hd.trans (dvd_pow_self k ha.ne')
  rw [h] at hqk
  rcases hq.dvd_mul.mp hqk with h1|h1
  · exact (hq2 (hq.dvd_of_dvd_pow h1)).elim
  · exact hq.dvd_of_dvd_pow h1

theorem three_scale (l : ℕ) : l*2^l ≤ 3^l := by
  by_cases hl : l < 2
  · interval_cases l <;> decide
  have hl' : 2 ≤ l := by omega
  clear hl
  induction l,hl' using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ,pow_succ 3]
    calc
      _ = ((l+1)*2)*2^l := by ring
      _ ≤ (l*3)*2^l := Nat.mul_le_mul_right _ (by omega)
      _ = l*2^l*3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem scale_from_k {n k q L : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hkL : k ≤ 2^L) :
    let t := k.factorization q
    let l := n.factorization q
    0 < t ∧ t < l ∧ l ≤ L ∧
    ∃ h : ℕ, h ≤ L^2 ∧ l*k = t*n+h ∧ k^l = 2^h*n^t := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hk3 := hr.1
  have hkn := hr.2.1
  have hn : 0 < n := by omega
  have hl : 0 < l := ht.trans htl
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have : q ≠ 2 := fun he => hq2 (by rw [he])
    omega
  have hlL : l ≤ L := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply Nat.le_of_mul_le_mul_left _ hl
    calc
      _ ≤ 3^l := three_scale _
      _ ≤ q^l := Nat.pow_le_pow_left hq3 _
      _ ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd _ _)
      _ ≤ t*n := Nat.le_mul_of_pos_left _ ht
      _ ≤ l*k := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hkL
  refine ⟨ht,htl,hlL,h,?_,h1,h2⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
    _ = k^l := h2.symm
    _ ≤ (2^L)^L := (Nat.pow_le_pow_left hkL l).trans
      (Nat.pow_le_pow_right (by positivity) hlL)
    _ = _ := by rw [← pow_mul, sq]

theorem odd_bounds {n k q L : ℕ} (hr : Related n k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n)
    (hL : n ≤ 2^L) (hL2 : 2 ≤ L) (hbig : L^5 < n) :
    let t := k.factorization q
    let l := n.factorization q
    0 < t ∧ t < l ∧ l ≤ L ∧ oddPart k ≤ L^2 ∧ L^3 < oddPart n ∧
    ∃ h : ℕ, h ≤ L^2 ∧ l*k = t*n+h ∧ k^l = 2^h*n^t := by
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  let t := k.factorization q
  let l := n.factorization q
  change l*k = t*n+h at h1
  change k^l = 2^h*n^t at h2
  have hk3 := hr.1
  have hkn := hr.2.1
  have hk : 0 < k := by omega
  have hn := hk.trans hkn
  have hl : 0 < l := ht.trans htl
  have hlL : l ≤ L := factor_bound hn hq (hL.trans (Nat.pow_le_pow_left hq.two_le _))
  have hmax : h ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^h*n^t := Nat.le_mul_of_pos_right _ (pow_pos hn t)
      _ = k^l := h2.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hkn.le.trans hL) l).trans
        (Nat.pow_le_pow_right (by positivity) hlL)
      _ = _ := by rw [← pow_mul, sq]
  have hdiv {d : ℕ} (hd1 : d ∣ k) (hd2 : d ∣ n) : d ∣ h := by
    rw [show h = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  refine ⟨ht,htl,hlL,?_,?_,h,hmax,h1,h2⟩
  · have hw : oddPart k ∣ k := Nat.ordCompl_dvd k 2
    have hcop : (oddPart k).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hk.ne').symm
    have hdn : oddPart k ∣ n := by
      have hh' := pow_dvd_pow_of_dvd hw l
      rw [h2] at hh'
      have hdn' := ((hcop.pow_left l).pow_right h).dvd_of_dvd_mul_left hh'
      exact (Nat.pow_dvd_pow_iff hl.ne').mp (hdn'.trans (Nat.pow_dvd_pow n htl.le))
    exact (Nat.le_of_dvd hh (hdiv hw hdn)).trans hmax
  · have hi := (related_data hr hq hq2 hd hL hL2 hbig).2.1
    have hx : 2^n.factorization 2 ≤ L^2 := by
      have hm := hdiv
        ((Nat.pow_dvd_pow 2 (min_le_left (k.factorization 2) (n.factorization 2))).trans
          (Nat.ordProj_dvd k 2))
        ((Nat.pow_dvd_pow 2 (min_le_right _ _)).trans (Nat.ordProj_dvd n 2))
      have hb := (Nat.le_of_dvd hh hm).trans hmax
      rcases le_total (k.factorization 2) (n.factorization 2) with hle|hle
      · rw [min_eq_left hle] at hb; exact (hi.not_ge hb).elim
      · rwa [min_eq_right hle] at hb
    by_contra! hsmall
    apply hbig.not_ge
    calc
      n = 2^n.factorization 2 * oddPart n := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
      _ ≤ L^2*L^3 := Nat.mul_le_mul hx hsmall
      _ = _ := by ring

theorem reverse_aux {n m k q L : ℕ} (hr : Related n k) (hs : Related m k)
    (hq : q.Prime) (hq2 : ¬q ∣ 2) (hd : q ∣ n) (hd' : q ∣ m)
    (hkL : k ≤ 2^L) (ha : L^3 < oddPart n)
    (hle : n.factorization q ≤ m.factorization q) : n = m := by
  let l := n.factorization q
  let s := m.factorization q
  let t := k.factorization q
  obtain ⟨ht,htl,hll,h,hh,h1,h2⟩ := scale_from_k hr hq hq2 hd hkL
  obtain ⟨_,_,hsl,g,hg,g1,g2⟩ := scale_from_k hs hq hq2 hd' hkL
  have hl : 0 < l := ht.trans htl
  have hs0 : 0 < s := hl.trans_le hle
  have hn : 0 < n := (by decide : 0 < 3) |>.trans_le (hr.1.trans hr.2.1.le)
  have han : oddPart n ∣ n := Nat.ordCompl_dvd n 2
  have ham : oddPart n ∣ m := by
    have hcop : (oddPart n).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hn.ne').symm
    have hdiv : (oddPart n)^t ∣ k^l := by
      rw [h2]
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd han t) _
    have hdiv' := hdiv.trans (Nat.pow_dvd_pow k hle)
    rw [g2] at hdiv'
    exact (Nat.pow_dvd_pow_iff ht.ne').mp (((hcop.pow_left t).pow_right g).dvd_of_dvd_mul_left hdiv')
  have hh' : s*h < oddPart n := ((Nat.mul_le_mul hsl hh).trans (by
    rw [← pow_succ'] : L*L^2 ≤ L^3)).trans_lt ha
  have hg' : l*g < oddPart n := ((Nat.mul_le_mul hll hg).trans (by
    rw [← pow_succ'] : L*L^2 ≤ L^3)).trans_lt ha
  change l*k = t*n+h at h1
  change s*k = t*m+g at g1
  have hb : t*(s*n) + s*h = t*(l*m) + l*g := by
    calc
      _ = s*(t*n+h) := by ring
      _ = l*(t*m+g) := by rw [← h1,← g1]; ring
      _ = _ := by ring
  have he : s*h = l*g := by
    have h3 := congrArg (fun u => u % oddPart n) hb
    rw [Nat.add_mod, Nat.add_mod (t*(l*m)),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right han s) t),
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ham l) t),
      zero_add, zero_add, Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hh', Nat.mod_eq_of_lt hg'] at h3
    exact h3
  rw [he] at hb
  have he' := Nat.eq_of_mul_eq_mul_left ht (Nat.add_right_cancel hb)
  change s*n = l*m at he'
  have hpow : n^s = m^l := by
    apply (Nat.pow_left_strictMono ht.ne').injective
    change (n^s)^t = (m^l)^t
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(s*h))
    change k^l = 2^h*n^t at h2
    change k^s = 2^g*m^t at g2
    calc
      _ = (k^l)^s := by rw [h2,mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm h,mul_comm s t]
      _ = (k^s)^l := by rw [← pow_mul,← pow_mul, mul_comm]
      _ = _ := by rw [g2,mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm g, he,mul_comm l t]
  have hpow' : n^m = m^n := by
    apply (Nat.pow_left_strictMono hs0.ne').injective
    change (n^m)^s = (m^n)^s
    rw [← pow_mul, mul_comm m s, pow_mul, hpow, ← pow_mul, ← he', ← pow_mul m n, mul_comm n s]
  have hn3 := hr.1.trans hr.2.1.le
  have hm3 := hs.1.trans hs.2.1.le
  rcases lt_trichotomy n m with hlt|he|hgt
  · exact ((power_ratio hn3 hlt).ne hpow'.symm).elim
  · exact he
  · exact ((power_ratio hm3 hgt).ne hpow').elim

theorem reverse_common {n m k L : ℕ} (hr : Related n k) (hs : Related m k)
    (hpow : ¬∃ j : ℕ, n = 2^j) (hkL : k ≤ 2^L)
    (ha : L^3 < oddPart n) (hb : L^3 < oddPart m) : n = m := by
  have hn := hr.2.1
  obtain ⟨q,hq,hq2,hd⟩ := odd_witness (by omega) hpow
  have ht := (normalize_relation hr hq hq2 hd).1
  have hqk : q ∣ k := (dvd_pow_self q ht.ne').trans (Nat.ordProj_dvd k q)
  have hd' := odd_transfer hs hq hq2 hqk
  rcases le_total (n.factorization q) (m.factorization q) with h|h
  · exact reverse_aux hr hs hq hq2 hd hd' hkL ha h
  · exact (reverse_aux hs hr hq hq2 hd' hd hkL hb h).symm

theorem related_reverse {n m k L : ℕ} (hr : Related n k) (hs : Related m k)
    (hpow : ¬∃ j : ℕ, n = 2^j)
    (hL : n ≤ 2^L) (hL' : m ≤ 2^L) (hL2 : 2 ≤ L)
    (hbig : L^5 < n) (hbig' : L^5 < m) : n = m := by
  obtain ⟨q,hq,hq2,hd⟩ := odd_witness (by omega) hpow
  have ht := (normalize_relation hr hq hq2 hd).1
  have hqk : q ∣ k := (dvd_pow_self q ht.ne').trans (Nat.ordProj_dvd k q)
  have hd' := odd_transfer hs hq hq2 hqk
  exact reverse_common hr hs hpow (hr.2.1.le.trans hL)
    (odd_bounds hr hq hq2 hd hL hL2 hbig).2.2.2.2.1
    (odd_bounds hs hq hq2 hd' hL' hL2 hbig').2.2.2.2.1

open scoped Classical in
noncomputable def exceptional (L : ℕ) :=
  (Ioc (L^5) (2^L)).filter fun n => (¬∃ j : ℕ, n = 2^j) ∧ ∃ k : ℕ, Related n k

theorem exceptional_sparse {L : ℕ} (hL2 : 2 ≤ L) :
    (exceptional L).card ≤ (L+1)*L^2 := by
  classical
  let S := exceptional L
  have hw : ∀ n ∈ S, ∃ k, Related n k :=
    fun _ h => (mem_filter.mp h).2.2
  choose! f hf using hw
  let g := fun n => ((f n).factorization 2, oddPart (f n))
  let R := range (L+1) ×ˢ Icc 1 (L^2)
  have hmap : Set.MapsTo g S R := by
    intro n hn
    obtain ⟨hx,hpow,_⟩ := mem_filter.mp hn
    obtain ⟨hbig,hL⟩ := mem_Ioc.mp hx
    obtain ⟨q,hq,hq2,hd⟩ := odd_witness (by omega) hpow
    have hr := hf n hn
    have hk : 0 < f n := lt_of_lt_of_le (by decide) hr.1
    have hi := factor_bound hk Nat.prime_two (hr.2.1.le.trans hL)
    have hb := (odd_bounds hr hq hq2 hd hL hL2 hbig).2.2.2.1
    have ha : 0 < oddPart (f n) := Nat.pos_of_mul_pos_left (a := 2^(f n).factorization 2) (by
      change 0 < 2^(f n).factorization 2 * (f n / 2^(f n).factorization 2)
      exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm ▸ hk)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_Icc.mpr ⟨ha,hb⟩⟩
  have hinj : Set.InjOn g S := by
    intro n hn m hm he
    obtain ⟨hx,hpow,_⟩ := mem_filter.mp hn
    obtain ⟨hbig,hL⟩ := mem_Ioc.mp hx
    obtain ⟨hbig',hL'⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    have hfm : f n = f m := by
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      calc
        f n = 2^(f n).factorization 2 * oddPart (f n) :=
          (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
        _ = 2^(f m).factorization 2 * oddPart (f m) := by rw [h1,h2]
        _ = _ := Nat.ordProj_mul_ordCompl_eq_self _ _
    exact related_reverse (hfm ▸ hf n hn) (hf m hm) hpow hL hL' hL2 hbig hbig'
  simpa [R,Nat.card_Icc] using card_le_card_of_injOn (s := S) (t := R) g hmap hinj

theorem outside_exceptional {n L D T p : ℕ} (hbig : L^5 < n) (hL : n ≤ 2^L)
    (hgood : n ∉ exceptional L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hp : p.Prime) (hpn : p ∣ 2^n-n) (hpB : 2^D*n^T < p) : Prim n p := by
  classical
  refine ⟨hp,hpn,?_⟩
  intro k hk hkn hpk
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn hpk hpn hN hD hpB
  exact hgood (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hbig,hL⟩,hpow,k,hr⟩)

theorem local_bounds (hc : okRelations = true) {n k : ℕ}
    (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j) :
    oddPart k ≤ (Nat.log 2 n+1)^2 ∧ (Nat.log 2 n+1)^3 < oddPart n := by
  have hkn := hr.2.1
  have hn : 0 < n := by omega
  obtain ⟨q,hq,hq2,hd⟩ := odd_witness hn hpow
  have hsmall : 2^24 < n := lt_of_not_ge (no_small_relation hc hr hq hq2 hd)
  have hd24 := Nat.le_log_of_pow_le (by decide : 1 < 2) hsmall.le
  have h := odd_bounds hr hq hq2 hd (Nat.lt_pow_succ_log_self (by decide) n).le
    (by omega) ((log_fifth_estimate hd24).trans_le (Nat.pow_log_le_self 2 hn.ne'))
  exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩

theorem reverse_global (hc : okRelations = true) {n m k : ℕ}
    (hr : Related n k) (hs : Related m k)
    (hn : ¬∃ j : ℕ, n = 2^j) (hm : ¬∃ j : ℕ, m = 2^j) : n = m := by
  let L := min (Nat.log 2 n+1) (Nat.log 2 m+1)
  have hkL : k ≤ 2^L := by
    rw [show 2^L = min (2^(Nat.log 2 n+1)) (2^(Nat.log 2 m+1)) from
      (show Monotone (fun i : ℕ => (2:ℕ)^i) from fun _ _ h => Nat.pow_le_pow_right (by decide) h).map_min]
    exact le_min (hr.2.1.le.trans (Nat.lt_pow_succ_log_self (by decide) _).le)
      (hs.2.1.le.trans (Nat.lt_pow_succ_log_self (by decide) _).le)
  exact reverse_common hr hs hn hkL
    ((Nat.pow_le_pow_left (min_le_left _ _) 3).trans_lt (local_bounds hc hr hn).2)
    ((Nat.pow_le_pow_left (min_le_right _ _) 3).trans_lt (local_bounds hc hs hm).2)

open scoped Classical in
noncomputable def allExceptional (L : ℕ) :=
  (Ico 1 (2^L)).filter fun n => (¬∃ j : ℕ, n = 2^j) ∧ ∃ k : ℕ, Related n k

theorem allExceptional_sparse (hc : okRelations = true) (L : ℕ) :
    (allExceptional L).card ≤ (L+1)*L^2 := by
  classical
  let S := allExceptional L
  have hw : ∀ n ∈ S, ∃ k, Related n k :=
    fun _ h => (mem_filter.mp h).2.2
  choose! f hf using hw
  let g := fun n => ((f n).factorization 2, oddPart (f n))
  let R := range (L+1) ×ˢ Icc 1 (L^2)
  have hmap : Set.MapsTo g S R := by
    intro n hn
    obtain ⟨hx,hpow,_⟩ := mem_filter.mp hn
    obtain ⟨hbig,hL⟩ := mem_Ico.mp hx
    have hr := hf n hn
    have hk : 0 < f n := lt_of_lt_of_le (by decide) hr.1
    have hi := factor_bound hk Nat.prime_two (hr.2.1.le.trans hL.le)
    have hnl : Nat.log 2 n+1 ≤ L := (Nat.log_lt_of_lt_pow (show n ≠ 0 by omega) hL)
    have hb := (local_bounds hc hr hpow).1.trans (Nat.pow_le_pow_left hnl 2)
    have ha : 0 < oddPart (f n) := Nat.pos_of_mul_pos_left (a := 2^(f n).factorization 2) (by
      change 0 < 2^(f n).factorization 2 * (f n / 2^(f n).factorization 2)
      exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm ▸ hk)
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi),mem_Icc.mpr ⟨ha,hb⟩⟩
  have hinj : Set.InjOn g S := by
    intro n hn m hm he
    have hpown := (mem_filter.mp hn).2.1
    have hpowm := (mem_filter.mp hm).2.1
    have hfm : f n = f m := by
      obtain ⟨h1,h2⟩ := Prod.mk.inj he
      calc
        f n = 2^(f n).factorization 2 * oddPart (f n) :=
          (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
        _ = 2^(f m).factorization 2 * oddPart (f m) := by rw [h1,h2]
        _ = _ := Nat.ordProj_mul_ordCompl_eq_self _ _
    exact reverse_global hc (hfm ▸ hf n hn) (hf m hm) hpown hpowm
  simpa [R,Nat.card_Icc] using card_le_card_of_injOn (s := S) (t := R) g hmap hinj

theorem outside_allExceptional {n L D T p : ℕ} (hn : 0 < n) (hL : n < 2^L)
    (hgood : n ∉ allExceptional L) (hN : n ≤ T*D) (hD : 3 ≤ D)
    (hp : p.Prime) (hpn : p ∣ 2^n-n) (hpB : 2^D*n^T < p) : Prim n p := by
  classical
  refine ⟨hp,hpn,?_⟩
  intro k hk hkn hpk
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn hpk hpn hN hD hpB
  exact hgood (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hL⟩,hpow,k,hr⟩)

def First (n m : ℕ) : Prop :=
  0 < n ∧ m ∣ 2^n-n ∧ ∀ i : ℕ, 0 < i → i < n → ¬m ∣ 2^i-i

theorem before_mersenne {r d : ℕ} (hd : 2 ≤ d) (hr : r < d) :
    2^r < mersenne d := by
  have h : 2^(r+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) hr
  have h4 : 2^2 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
  rw [pow_succ] at h
  have := succ_mersenne d
  omega

theorem mer_reduce (k d : ℕ) : 2^k ≡ 2^(k%d) [MOD mersenne d] := by
  have hper : 2^d ≡ 1 [MOD mersenne d] :=
    Nat.ModEq.symm ((Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : (1:ℕ) ≤ 2) : 1 ≤ 2^d)).mpr (dvd_refl _))
  conv_lhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul]
  simpa only [one_pow,mul_one] using (hper.pow (k/d)).mul_left (2^(k%d))

theorem mer_iff {d k : ℕ} (hd : 2 ≤ d) (hk : k < mersenne d) :
    mersenne d ∣ 2^k-k ↔ ∃ r : ℕ, 0 < r ∧ r < d ∧ k = 2^r ∧ d ∣ 2^r-r := by
  have hd0 : 0 < d := by omega
  constructor
  · intro h
    have hr := Nat.mod_lt k hd0
    have he := ((pow_congr h).trans (mer_reduce k d)).eq_of_lt_of_lt hk (before_mersenne hd hr)
    have hh : d ∣ 2^(k%d) - k%d := by
      rw [← he]
      exact Nat.dvd_sub_mod _
    refine ⟨k%d,?_,hr,he,hh⟩
    by_contra! hle
    rw [show k%d = 0 by omega, pow_zero, Nat.sub_zero] at hh
    have := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega
  · rintro ⟨r,_,hr,rfl,hh⟩
    have he : 2^r % d = r := Eq.trans (pow_congr hh).symm (Nat.mod_eq_of_lt hr)
    apply (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mp
    have h := mer_reduce (2^r) d
    rw [he] at h
    exact h.symm

theorem First.mersenne_first {n d : ℕ} (h : First n d) (hnd : n < d) :
    First (2^n) (mersenne d) := by
  have hn := h.1
  have hd : 2 ≤ d := by omega
  have hlt := before_mersenne hd hnd
  refine ⟨by positivity,(mer_iff hd hlt).mpr ⟨_,hn,hnd,rfl,h.2.1⟩,?_⟩
  intro k _ hk hdiv
  obtain ⟨r,hr,_,he,hrd⟩ := (mer_iff hd (hk.trans hlt)).mp hdiv
  rw [he] at hk
  exact h.2.2 _ hr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk) hrd

theorem mersenne_primitive {n d : ℕ} (h : First n d) (hnd : n < d)
    (hp : (mersenne d).Prime) : Prim (2^n) (mersenne d) :=
  ⟨hp,(h.mersenne_first hnd).2⟩

theorem first_of_finite {n d : ℕ} (hn : 0 < n) (hd : d ∣ 2^n-n)
    (h : ∀ k : Fin n, 0 < k.val → ¬ d ∣ 2^k.val-k.val) : First n d :=
  ⟨hn,hd,fun k hk hkn => h ⟨k,hkn⟩ hk⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mersenne_2203 : Prim (2^1277) (mersenne 2203) := by
  apply mersenne_primitive _ (by decide)
  · apply lucas_lehmer_sufficiency _ (by decide)
    norm_num
  · apply first_of_finite (by decide) (by decide +kernel)
    decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mersenne_2281 : Prim (2^1277) (mersenne 2281) := by
  apply mersenne_primitive _ (by decide)
  · apply lucas_lehmer_sufficiency _ (by decide)
    norm_num
  · apply first_of_finite (by decide) (by decide +kernel)
    decide +kernel

theorem two_at_1277 :
    ∃ p q : ℕ, p < q ∧ Prim (2^1277) p ∧ Prim (2^1277) q :=
  ⟨_,_,mersenne_lt_mersenne.mpr (by decide : 2203 < 2281),mersenne_2203,mersenne_2281⟩

theorem term_mono : Monotone (fun k : ℕ => 2^k-k) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pow_succ]
  have := Nat.lt_two_pow_self (n := n)
  omega

theorem first_large_divisor {m d : ℕ} (hm : 0 < m) (hd : d ∣ 2^m-m)
    (hlarge : 2^(m-1)-(m-1) < d) : First m d := by
  refine ⟨hm,hd,?_⟩
  intro k _ hk hd'
  have hh : 2^k-k ≤ 2^(m-1)-(m-1) := term_mono (by omega : k ≤ m-1)
  exact hlarge.not_ge ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hd').trans hh)

theorem exp_growth {m : ℕ} (hm : 4 ≤ m) : 4*m ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

theorem first_half {m : ℕ} (hm : 4 ≤ m) (he : Even m) :
    First (2^m) (mersenne ((2^m-m)/2)) := by
  have hh := exp_growth hm
  have hd : 2 ∣ 2^m-m := Nat.dvd_sub (dvd_pow_self _ (by omega)) (even_iff_two_dvd.mp he)
  have hs : 2^(m-1)*2 = 2^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  exact First.mersenne_first (first_large_divisor (by omega)
    (Nat.div_dvd_of_dvd hd) (by omega)) (by omega)

theorem first_full {m : ℕ} (hm : 3 ≤ m) :
    First (2^m) (mersenne (2^m-m)) := by
  have hh : 2*m < 2^m := by
    rcases eq_or_lt_of_le hm with rfl|hlt
    · decide
    · have := exp_growth hlt; omega
  have hs : 2^(m-1)*2 = 2^m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  exact First.mersenne_first (first_large_divisor (by omega) (dvd_refl _) (by omega)) (by omega)

theorem truncated_high {S : Finset ℕ} {m p c : ℕ} (hp : p.Prime) (hcm : c ≤ m)
    (hx : ∀ x ∈ S, x < 4^m) (ho : Separated S) :
    (∑ x ∈ S, ∑ j ∈ range c, if max (8*m) (4^j) ≤ wt p x then 4^(j+1) else 0)
      ≤ 16 * 2^m * 2^c := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range c, (16*2^m) * 2^j := by
      apply sum_le_sum
      intro j hj
      let U := S.filter (fun x => max (8*m) (4^j) ≤ wt p x)
      obtain ⟨M,hM,hd⟩ := common_power (S := U) (b := max (8*m) (4^j)) hp
        (fun _ h => (mem_filter.mp h).2)
      have hc := high_hits ((mem_range.mp hj).le.trans hcm) hM
        (fun x h => hx x (mem_filter.mp (show x ∈ U from h)).1)
        (fun x h u hu v hv => ho x (mem_filter.mp h).1 u (mem_filter.mp hu).1 v (mem_filter.mp hv).1) hd
      rw [← sum_filter, sum_const, smul_eq_mul]
      apply (Nat.mul_le_mul_right _ hc).trans
      have he : (2:ℕ)^(m-j) * 2^j = 2^m := by rw [← pow_add, Nat.sub_add_cancel ((mem_range.mp hj).le.trans hcm)]
      have ha : (4:ℕ)^j = 2^j*2^j := by rw [← mul_pow]; rfl
      rw [pow_succ, ha, ← he]
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, Nat.geomSum_eq (by decide : 2 ≤ 2)]
      simp only [Nat.reduceSub, Nat.div_one]
      calc
        _ ≤ 16 * 2^m * 2^c := Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem truncated_weight {w m c : ℕ} (hw : w < 4^c) :
    w + 1 ≤ 16*m + 1 + ∑ j ∈ range c, if max (8*m) (4^j) ≤ w then 4^(j+1) else 0 := by
  by_cases h : w ≤ 16*m
  · omega
  have hn : 0 < w := by omega
  let j := Nat.log 4 w
  have hj : j < c := Nat.log_lt_of_lt_pow hn.ne' hw
  have hmax : max (8*m) (4^j) ≤ w := max_le (by omega) (Nat.pow_log_le_self _ hn.ne')
  have hs := single_le_sum (f := fun j => if max (8*m) (4^j) ≤ w then 4^(j+1) else 0)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)
  rw [if_pos hmax] at hs
  have ht : w < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  omega

theorem four_as_two (m : ℕ) : (4:ℕ)^m = 2^(2*m) := by rw [pow_mul]; rfl

theorem trimmed_mass {p m : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hp0 : 2^(8*m) ≤ p) (hx : ∀ x ∈ S, x < 4^(8*m)) (ho : Separated S)
    (hw : ∀ x ∈ S, wt p x < 4^(6*m)) :
    p^(termsProd S).factorization p ≤ 2^((256*m+18)*2^(14*m)) := by
  let U := S.filter fun x => p ∣ 2^x-x
  have hu : ∀ x ∈ U, x ∈ S := fun _ h => (mem_filter.mp h).1
  have hu' : ∀ x ∈ U, x < 4^(8*m) := fun _ h => hx _ (hu _ h)
  have hc : U.card ≤ 2*2^(14*m) := by
    have h := low_hits (by omega : 2*m ≤ 8*m) (by
      rw [show 4*(2*m)=8*m by ring]; exact hp0 : 2^(4*(2*m)) ≤ p)
      hu' (fun x h => (mem_filter.mp h).2)
    rw [four_as_two, mul_assoc, ← pow_add, show 2*m+2*(8*m-2*m)=14*m by omega] at h
    exact h
  have hh := truncated_high hp (by omega : 6*m ≤ 8*m) hu'
    (fun x h u hu1 v hv => ho x (hu _ h) u (hu _ hu1) v (hu _ hv))
  rw [mul_assoc, ← pow_add, show 8*m+6*m=14*m by ring] at hh
  have hsum : ∑ x ∈ U, (wt p x + 1) ≤ (256*m+18)*2^(14*m) := by
    have hm := sum_le_sum (s := U) (fun x h =>
      truncated_weight (m := 8*m) (hw x (hu x h)))
    conv_rhs at hm => rw [sum_add_distrib, sum_const, smul_eq_mul]
    exact hm.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ hc) hh).trans (le_of_eq (by ring)))
  unfold termsProd
  rw [Nat.factorization_prod_apply (fun x _ => (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),
    ← prod_pow_eq_pow_sum]
  calc
    _ = ∏ x ∈ U, p^(2^x-x).factorization p := by
      symm
      apply prod_subset (filter_subset _ _)
      intro x hx hx'
      have hd : ¬p ∣ 2^x-x := fun hd => hx' (mem_filter.mpr ⟨hx,hd⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
    _ ≤ ∏ x ∈ U, 2^(wt p x+1) := prod_le_prod' fun x _ =>
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
    _ = 2^(∑ x ∈ U, (wt p x+1)) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hsum

def Peak (m x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 4^(6*m) ≤ wt p x

def supportBefore (N : ℕ) := (termsProd (Ico 1 N)).primeFactors

theorem within_support {S : Finset ℕ} {N : ℕ} (h : S ⊆ Ico 1 N) :
    (termsProd S).primeFactors ⊆ supportBefore N := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp,hd.trans (prod_dvd_prod_of_subset S (Ico 1 N)
    (fun x => 2^x-x) h),(termsProd_pos _).ne'⟩

theorem nonpeak_sum {m : ℕ} {S : Finset ℕ} (hx : ∀ x ∈ S, x < 4^(8*m))
    (ho : Separated S) (hw : ∀ x ∈ S, ¬ Peak m x) :
    termsProd S ≤ 2^(81*4^(8*m)*2^(8*m) +
      ((256*m+18)*2^(14*m))*(termsProd S).primeFactors.card) := by
  let A := (termsProd S).primeFactors
  let B := A.filter fun p => p < 2^(8*m)
  let C := A.filter fun p => ¬ p < 2^(8*m)
  have hb : B.card ≤ 2^(8*m) := by
    conv_rhs => rw [← card_range (2^(8*m))]
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have hc : C.card ≤ A.card := card_le_card (filter_subset _ _)
  let f (p : ℕ) := p^(termsProd S).factorization p
  have ha : termsProd S = ∏ p ∈ A, f p := Nat.prod_primeFactors_pow_factorization (termsProd_pos _).ne'
  have h1 : ∏ p ∈ B, f p ≤ 2^(81*4^(8*m)*2^(8*m)) := by
    calc
      _ ≤ ∏ _p ∈ B, 2^(81*4^(8*m)) := prod_le_prod' fun p hp =>
        prime_contribution (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) hx ho
      _ = 2^(81*4^(8*m)*B.card) := by rw [prod_const,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hb)
  have h2 : ∏ p ∈ C, f p ≤ 2^(((256*m+18)*2^(14*m))*A.card) := by
    calc
      _ ≤ ∏ _p ∈ C, 2^((256*m+18)*2^(14*m)) := by
        apply prod_le_prod'
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        exact trimmed_mass hp' (le_of_not_gt (mem_filter.mp hp).2) hx ho
          (fun x h => lt_of_not_ge fun h' => hw x h ⟨_,hp',h'⟩)
      _ = 2^(((256*m+18)*2^(14*m))*C.card) := by rw [prod_const,← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)
  rw [pow_add]
  apply le_trans _ (Nat.mul_le_mul h1 h2)
  exact le_of_eq (ha.trans (prod_filter_mul_prod_filter_not (s := A) (fun p => p < 2^(8*m)) f).symm)

theorem nonpeak_count {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ}
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < X)
    (ho : Separated S) (hw : ∀ x ∈ S, ¬Peak m x) :
    2^m*S.card ≤ 81*2^(10*m) + (256*m+18)*(supportBefore X).card := by
  have hsub : S ⊆ Ico 1 X := by
    intro x h
    have := hx x h
    exact mem_Ico.mpr ⟨le_trans (Nat.le_add_left 1 _) this.1,this.2⟩
  have hcard := card_le_card (within_support hsub)
  have he : 4^(8*m) = (2:ℕ)^(16*m) := by rw [four_as_two]; ring
  have hx' : ∀ x ∈ S, x < 4^(8*m) := fun x h => by rw [he]; exact (hx x h).2.trans_le hX
  have hl := (product_lower (b := 2^(15*m)) (fun x h => (hx x h).1)).trans
    (nonpeak_sum hx' ho hw)
  have hb := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl
  rw [he] at hb
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(14*m))
  calc
    _ = 2^(15*m)*S.card := by rw [← mul_assoc,← pow_add,show 14*m+m=15*m by ring]
    _ ≤ _ := hb
    _ ≤ 81*2^(16*m)*2^(8*m) +
        (256*m+18)*2^(14*m)*(supportBefore X).card :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hcard) _
    _ = _ := by
      rw [mul_add (2^(14*m)), mul_assoc 81, ← pow_add,
        mul_left_comm (2^(14*m)) 81, ← pow_add, show 16*m+8*m=14*m+10*m by ring]
      ring

theorem nonpeak_cover {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ}
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < X)
    (hw : ∀ x ∈ S, ¬Peak m x) :
    2^m*S.card ≤ 16*m * (81*2^(10*m) + (256*m+18)*(supportBefore X).card) := by
  let f (x : ℕ) := Nat.log 2 x
  have hmap : ∀ x ∈ S, f x ∈ range (16*m) := by
    intro x h
    have := hx x h
    exact mem_range.mpr (Nat.log_lt_of_lt_pow (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le this.1))) (this.2.trans_le hX))
  have hsub : S ⊆ (range (16*m)).biUnion fun j => S.filter (fun x => f x = j) :=
    fun x h => mem_biUnion.mpr ⟨f x,hmap x h,mem_filter.mpr ⟨h,rfl⟩⟩
  apply (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply le_trans _ (le_of_eq (show (∑ _j ∈ range (16*m), (81*2^(10*m) + (256*m+18)*(supportBefore X).card)) = _ by rw [sum_const,smul_eq_mul,card_range]))
  apply sum_le_sum
  intro j _
  apply nonpeak_count hX (fun x h => hx x (mem_filter.mp h).1) _
    (fun x h => hw x (mem_filter.mp h).1)
  intro x _ u hu v hv
  right
  have hu' := hx u (mem_filter.mp hu).1
  have h1 := Nat.pow_log_le_self 2 (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le hu'.1)) : u ≠ 0)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) v
  change 2^f u ≤ u at h1
  change v < 2^(f v+1) at h2
  rw [(mem_filter.mp hu).2] at h1
  rw [(mem_filter.mp hv).2,pow_succ] at h2
  omega

theorem peak_cut {m : ℕ} (hm : 2 ≤ m) :
    2^(10*m)+16*m*2^(6*m) < (4:ℕ)^(6*m) := by
  have hu : 16*m ≤ 2^(4*m) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Nat.mul_succ 4, pow_add]
      omega
  calc
    _ ≤ 2^(10*m)+2^(4*m)*2^(6*m) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _
    _ = 2^(10*m+1) := by rw [← pow_add, show 4*m+6*m=10*m by ring,pow_succ]; omega
    _ < _ := by rw [four_as_two]; exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem index_of_peak {p m x : ℕ}
    (hw : 4^(6*m) ≤ wt p x) : p ∣ 2^x-x := by
  by_contra hd
  simp [wt,Nat.factorization_eq_zero_of_not_dvd hd] at hw

theorem high_modulus {m n k M : ℕ} (hm : 2 ≤ m)
    (hk : 0 < k) (hkn : k < n) (hn : n < 2^(16*m))
    (hpk : M ∣ 2^k-k) (hpn : M ∣ 2^n-n) (hb : 2^(4^(6*m)) ≤ M) :
    n ∈ allExceptional (16*m) := by
  classical
  have hN : n ≤ 2^(6*m)*2^(10*m) := by
    rw [← pow_add,show 6*m+10*m=16*m by ring]
    exact hn.le
  have hD : 3 ≤ 2^(10*m) :=
    le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hB : 2^(2^(10*m))*n^(2^(6*m)) < M := by
    calc
      _ ≤ 2^(2^(10*m))*(2^(16*m))^(2^(6*m)) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn.le _)
      _ = 2^(2^(10*m)+16*m*2^(6*m)) := by rw [← pow_mul,← pow_add]
      _ < _ := (Nat.pow_lt_pow_right (by decide : 1 < 2) (peak_cut hm)).trans_le hb
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn hpk hpn hN hD hB
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hk.trans hkn,hn⟩,hpow,k,hr⟩

theorem peak_exclusion {m n k p : ℕ} (hm : 2 ≤ m)
    (hk : 0 < k) (hkn : k < n) (hn : n < 2^(16*m))
    (hp : p.Prime) (hk' : 4^(6*m) ≤ wt p k) (hn' : 4^(6*m) ≤ wt p n) :
    n ∈ allExceptional (16*m) := by
  obtain ⟨M,hM,hd⟩ := common_power (S := {k,n}) hp (b := 4^(6*m)) (by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption)
  exact high_modulus hm hk hkn hn (hd k (by simp)) (hd n (by simp)) hM

theorem peak_count {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ} (hm : 2 ≤ m)
    (hx : ∀ x ∈ S, 0 < x ∧ x < X)
    (he : ∀ x ∈ S, x ∉ allExceptional (16*m))
    (h : ∀ x ∈ S, Peak m x) :
    S.card ≤ (supportBefore X).card := by
  classical
  unfold Peak at h
  choose! f hf using h
  have hmap : Set.MapsTo f S (supportBefore X) := by
    intro x h
    have hd := index_of_peak (hf x h).2
    have hmem : x ∈ Ico 1 X := mem_Ico.mpr (hx x h)
    exact Nat.mem_primeFactors.mpr ⟨(hf x h).1,hd.trans (dvd_prod_of_mem
      (fun u => 2^u-u) hmem),(termsProd_pos _).ne'⟩
  have hinj : Set.InjOn f S := by
    intro x ha y hb heq
    rcases lt_trichotomy x y with hlt|he'|hgt
    · exact (he y hb (peak_exclusion hm (hx x ha).1 hlt ((hx y hb).2.trans_le hX)
        (hf x ha).1 (hf x ha).2 (heq.symm ▸ (hf y hb).2))).elim
    · exact he'
    · exact (he x ha (peak_exclusion hm (hx y hb).1 hgt ((hx x ha).2.trans_le hX)
        (hf y hb).1 (hf y hb).2 (heq ▸ (hf x ha).2))).elim
  exact card_le_card_of_injOn f hmap hinj

theorem nonpeak_few {m X : ℕ} (hX : X ≤ 2^(16*m)) {S : Finset ℕ}
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < X)
    (hw : ∀ x ∈ S, ¬Peak m x)
    (hP : (supportBefore X).card ≤ 2^(16*m)) :
    S.card ≤ 16*m*(256*m+99)*2^(15*m) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
  apply (nonpeak_cover hX hx hw).trans
  have hb : 2^(10*m) ≤ (2:ℕ)^(16*m) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 16*m * (81*2^(16*m) + (256*m+18)*2^(16*m)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hb) (Nat.mul_le_mul_left _ hP))
    _ = 16*m*(256*m+99)*(2^m*2^(15*m)) := by
      rw [← pow_add, show m+15*m=16*m by ring]
      ring
    _ = _ := by ring

theorem near_linear_any (hc : okRelations = true) {m X : ℕ} (hX : X ≤ 2^(16*m)) (hm : 2 ≤ m) :
    X ≤ (supportBefore X).card +
      (16*m+1)*(16*m)^2 + (2^(15*m)+1) + 16*m*(256*m+99)*2^(15*m) := by
  classical
  by_cases hP : (supportBefore X).card ≤ X
  · let U := Ico (2^(15*m)+1) X
    let E := allExceptional (16*m)
    let S := U.filter (fun x => ¬Peak m x)
    let R := (U \ E).filter (Peak m)
    have hsub : range X ⊆ R ∪ E ∪ range (2^(15*m)+1) ∪ S := by
      intro x hx
      have hx' := mem_range.mp hx
      by_cases hsmall : x < 2^(15*m)+1
      · exact mem_union_left _ (mem_union_right _ (mem_range.mpr hsmall))
      have hxU : x ∈ U := mem_Ico.mpr ⟨le_of_not_gt hsmall,hx'⟩
      by_cases hpeak : Peak m x
      · by_cases he : x ∈ E
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ he))
        · have hr : x ∈ R := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxU,he⟩,hpeak⟩
          exact mem_union_left _ (mem_union_left _ (mem_union_left _ hr))
      · exact mem_union_right _ (mem_filter.mpr ⟨hxU,hpeak⟩)
    have hr : R.card ≤ (supportBefore X).card := by
      apply peak_count hX hm
      · intro x hx
        obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le h1),h2⟩
      · exact fun x hx => (mem_sdiff.mp (mem_filter.mp hx).1).2
      · exact fun x hx => (mem_filter.mp hx).2
    have he := allExceptional_sparse hc (16*m)
    have hs := nonpeak_few (S := S) hX (fun x h => mem_Ico.mp (mem_filter.mp h).1)
      (fun x h => (mem_filter.mp h).2) (hP.trans hX)
    have h1 := card_le_card hsub
    rw [card_range] at h1
    exact ((h1.trans (card_union_le _ _)).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add hr he)) (card_range _).le)) hs))
  · exact (lt_of_not_ge hP).le.trans (le_trans (Nat.le_add_right _ _) (le_trans
      (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
theorem near_linear (hc : okRelations = true) {m : ℕ} (hm : 2 ≤ m) :
    2^(16*m) ≤ (supportBefore (2^(16*m))).card +
      (16*m+1)*(16*m)^2 + (2^(15*m)+1) + 16*m*(256*m+99)*2^(15*m) :=
  near_linear_any hc le_rfl hm

theorem big_exponent {m x p : ℕ} (hm : 3 ≤ m)
    (hx : 0 < x) (hx' : x < 2^(16*m)) (he : x ∉ allExceptional (16*m))
    (h : ¬∃ p, Prim x p) (hp : p.Prime) (hw : 4^(6*m) ≤ wt p x) :
    2^(3*m-1) ≤ (2^x-x).factorization p ∧
    ∀ k : ℕ, 0 < k → k < x → ¬ p^(2^x-x).factorization p ∣ 2^k-k := by
  let v := (2^x-x).factorization p
  have hv : 2^(4^(6*m)) ≤ p^v := (Nat.pow_le_pow_right (by decide : 0 < 2) hw).trans
    (Nat.pow_log_le_self _ (pow_ne_zero _ hp.ne_zero))
  constructor
  · have hN : x ≤ 2^(7*m)*2^(9*m) := by
      rw [← pow_add,show 7*m+9*m=16*m by ring]
      exact hx'.le
    have hD : 3 ≤ 2^(9*m) := (by decide : 3 ≤ 2^2).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hpB : p ≤ 2^(2^(9*m))*x^(2^(7*m)) := le_of_not_gt fun hgt =>
      h ⟨p,outside_allExceptional hx hx' he hN hD hp (index_of_peak hw) hgt⟩
    have hu : 16*m ≤ 2^(2*m) := by
      clear * - m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        rw [Nat.mul_succ 2, pow_add]
        omega
    have hpb : p ≤ 2^(2^(9*m+1)) := by
      calc
        _ ≤ 2^(2^(9*m))*(2^(16*m))^(2^(7*m)) :=
          hpB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx'.le _))
        _ = 2^(2^(9*m)+16*m*2^(7*m)) := by rw [← pow_mul,← pow_add]
        _ ≤ _ := by
          apply Nat.pow_le_pow_right (by decide)
          have ht := Nat.mul_le_mul_right (2^(7*m)) hu
          rw [← pow_add,show 2*m+7*m=9*m by ring] at ht
          rw [pow_succ]
          omega
    have h1 := hv.trans (Nat.pow_le_pow_left hpb v)
    rw [← pow_mul, four_as_two, show 2*(6*m)=9*m+1+(3*m-1) by omega,
      pow_add 2 (9*m+1)] at h1
    exact Nat.le_of_mul_le_mul_left ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1)
      (by positivity)
  · intro k hk hkx hd
    exact he (high_modulus (by omega) hk hkx hx' hd (Nat.ordProj_dvd _ _) hv)

theorem support_from_first (m : ℕ) :
    16*m*(supportBefore (2^(16*m))).card ≤
      (16*m+(good (2^(16*m))).card)*2^(16*m) := by
  let N := 2^(16*m)
  have h := support_from_good (S := Ico 1 N) (N := N) (16*m) (fun x h => mem_Ico.mp h)
  apply h.trans
  rw [add_mul]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k ∈ good N, N := sum_le_sum fun k h => (mem_good.mp h).1.le
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem bad_count (hc : okRelations = true) {m : ℕ} {S : Finset ℕ} (hm : 3 ≤ m)
    (hx : ∀ x ∈ S, 2^(15*m)+1 ≤ x ∧ x < 2^(16*m))
    (hbad : ∀ x ∈ S, ¬∃ p, Prim x p)
    (hval : ∀ x ∈ S, ∀ p : ℕ, p.Prime → (2^x-x).factorization p < 2^(3*m-1)) :
    S.card ≤ (16*m+1)*(16*m)^2 + (16*m*81*2^(9*m) +
      (256*m+18)*(16*m+(good (2^(16*m))).card)*2^(15*m)) := by
  let E := allExceptional (16*m)
  let T := S \ E
  have ht : T ⊆ S := sdiff_subset
  have hnp : ∀ x ∈ T, ¬Peak m x := by
    intro x h
    have hxs := ht h
    obtain ⟨hl,hu⟩ := hx x hxs
    rintro ⟨p,hp,hw⟩
    have hx0 := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_le hl)
    exact (hval x hxs p hp).not_ge
      (big_exponent hm hx0 hu (mem_sdiff.mp h).2 (hbad x hxs) hp hw).1
  have hsub : S ⊆ E ∪ T := by
    intro x h
    by_cases he : x ∈ E
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,he⟩)
  apply ((card_le_card hsub).trans (card_union_le _ _)).trans
  apply Nat.add_le_add (allExceptional_sparse hc _)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
  apply (nonpeak_cover (m := m) le_rfl (S := T) (fun x h => hx x (ht h)) hnp).trans
  rw [mul_add, mul_left_comm (16*m) (256*m+18)]
  apply (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_left _ (support_from_first m))).trans
  apply le_of_eq
  rw [mul_add (2^m),mul_left_comm (2^m) (16*m*81),← pow_add,
    mul_left_comm (2^m) ((256*m+18)*(16*m+(good (2^(16*m))).card)), ← pow_add,
    show m+9*m=10*m by ring, show m+15*m=16*m by ring]
  ring

def nearOne (n a H : ℕ) :=
  (Ico 1 n).filter fun k => a*k%n < H ∨ n < a*k%n+H

def nearSet (n R H : ℕ) := (Icc 1 R).biUnion (fun a => nearOne n a H)

theorem fiber_estimate {S : Finset ℕ} {a H : ℕ} (ha : 0 < a)
    (hd : ∀ x ∈ S, ∀ y ∈ S, a*y ≤ a*x+H) :
    S.card ≤ H/a+1 := by
  rcases S.eq_empty_or_nonempty with he|hs
  · simp [he]
  let b := S.min' hs
  have hsub : S ⊆ Icc b (b+H/a) := by
    intro x hx
    have hb : b ≤ x := min'_le _ _ hx
    have h1 := hd b (min'_mem _ hs) x hx
    have h2 : x-b ≤ H/a := by
      rw [Nat.le_div_iff_mul_le ha, mul_comm, Nat.mul_sub]
      omega
    exact mem_Icc.mpr ⟨hb,by omega⟩
  exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; generalize H/a = r; omega)

theorem one_near_card {a H : ℕ} (n : ℕ) (ha : 0 < a) (hah : a ≤ H) :
    (nearOne n a H).card ≤ 4*H := by
  let f (k : ℕ) := a*k/n
  let L := (Ico 1 n).filter fun k => a*k%n < H
  let U := (Ico 1 n).filter fun k => n < a*k%n+H
  have hm : ∀ k ∈ Ico 1 n, f k ∈ range a := by
    intro k hk
    have hkn := (mem_Ico.mp hk).2
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr
      (Nat.mul_lt_mul_of_pos_left hkn ha))
  have hdiff {x y : ℕ} (he : f x = f y) (hd : a*y%n ≤ a*x%n+H) :
      a*y ≤ a*x+H := by
    have h1 := Nat.div_add_mod (a*x) n
    have h2 := Nat.div_add_mod (a*y) n
    unfold f at he
    rw [he] at h1
    omega
  have hl : L.card ≤ 2*H := by
    have hb : ∀ c ∈ range a, (L.filter fun x => f x = c).card ≤ H/a+1 := by
      intro c _
      apply fiber_estimate ha
      intro x hx y hy
      apply hdiff ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      have hh : a*y%n < H := (mem_filter.mp (mem_filter.mp hy).1).2
      omega
    have hv := card_le_mul_card_image_of_maps_to (f := f)
      (fun x (h : x ∈ L) => hm x (mem_filter.mp h).1) _ hb
    rw [card_range, Nat.succ_mul] at hv
    have := Nat.div_mul_le_self H a
    omega
  have hu : U.card ≤ 2*H := by
    have hb : ∀ c ∈ range a, (U.filter fun x => f x = c).card ≤ H/a+1 := by
      intro c _
      apply fiber_estimate ha
      intro x hx y hy
      apply hdiff ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      have hh : n < a*x%n+H := (mem_filter.mp (mem_filter.mp hx).1).2
      have := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
      exact (Nat.mod_lt _ (by omega : 0 < n)).le.trans hh.le
    have hv := card_le_mul_card_image_of_maps_to (f := f)
      (fun x (h : x ∈ U) => hm x (mem_filter.mp h).1) _ hb
    rw [card_range, Nat.succ_mul] at hv
    have := Nat.div_mul_le_self H a
    omega
  have hs : nearOne n a H = L ∪ U := by
    ext x
    simp only [nearOne,L,U,mem_filter,mem_union]
    tauto
  rw [hs]
  exact (card_union_le _ _).trans (by omega)

theorem near_card {R H : ℕ} (n : ℕ) (hr : R ≤ H) :
    (nearSet n R H).card ≤ 4*R*H := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ Icc 1 R, 4*H := sum_le_sum fun a h =>
      one_near_card n (mem_Icc.mp h).1 ((mem_Icc.mp h).2.trans hr)
    _ = _ := by rw [sum_const,Nat.card_Icc,smul_eq_mul]; simp; ring

theorem no_power_two_ratio {n k p D T : ℕ} (hr : Related n k)
    (hp : 2^D*n^T < p) (hN : n ≤ T*k)
    (hpk : p ∣ 2^k-k) (hpn : p ∣ 2^n-n)
    (hpow : ∃ j : ℕ, n = 2^j) : False := by
  obtain ⟨hk,hnk,a,b,e,ha,_,_,_,hh⟩ := hr
  have hn : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hd : k ∣ n := by
    obtain ⟨j, hj⟩ := hpow
    have hkp : k ∣ 2^(e+j*b) := by
      rw [pow_add, pow_mul, ← hj, ← hh]
      exact dvd_pow_self _ ha.ne'
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hkp
    rw [hi, hj] at hnk ⊢
    exact pow_dvd_pow _ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hnk).le
  let r := n/k
  have hnr : k*r = n := Nat.mul_div_cancel' hd
  have hrT : r ≤ T := Nat.div_le_of_le_mul (hN.trans (by
    rw [mul_comm k T]))
  have hnn : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hp
  have hT : 0 < T := Nat.pos_of_mul_pos_right (hn.trans_le hN)
  have hmod : k^r ≡ n [MOD p] := by
    have hm := (pow_congr hpk).pow r
    rw [← pow_mul, hnr] at hm
    exact hm.trans (pow_congr hpn).symm
  have hx := hmod.eq_of_lt_of_lt
    (((Nat.pow_le_pow_left hnk.le r).trans (Nat.pow_le_pow_right hn hrT)).trans_lt hnn)
    ((Nat.le_self_pow hT.ne' _).trans_lt hnn)
  apply (power_ratio hk hnk).ne
  calc
    n^k = (k^r)^k := congrArg (fun i => i^k) hx.symm
    _ = k^n := by rw [← pow_mul, mul_comm, hnr]

theorem near_short {n k H R : ℕ} (h : k ∈ nearSet n R H) (hkd : H ≤ k) :
    ∃ a b e : ℕ, 0 < a ∧ a ≤ R ∧ 0 < b ∧ b ≤ R ∧ e < H ∧
      (a*k = b*n+e ∨ b*n = a*k+e) := by
  obtain ⟨a,ha,h⟩ := mem_biUnion.mp h
  obtain ⟨ha1,haR⟩ := mem_Icc.mp ha
  obtain ⟨hk,h⟩ := mem_filter.mp h
  have hkn := (mem_Ico.mp hk).2
  have hn : 0 < n := by omega
  have hq := (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mul_lt_mul_of_pos_left hkn ha1)
  have h1 := Nat.div_add_mod (a*k) n
  rw [mul_comm n] at h1
  rcases h with h|h
  · have hb : 0 < a*k/n := by
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0,zero_mul] at h1
      have := Nat.le_mul_of_pos_left k ha1
      omega
    exact ⟨a,_,_,ha1,haR,hb,hq.le.trans haR,h,Or.inl h1.symm⟩
  · have hrem := Nat.mod_lt (a*k) hn
    refine ⟨a,a*k/n+1,n-a*k%n,ha1,haR,Nat.succ_pos _,hq.trans_le haR,by omega,Or.inr ?_⟩
    rw [Nat.succ_mul]
    omega

theorem near_structure {n k p D T : ℕ} (hk : 0 < k) (hkn : k < n)
    (hpk : p ∣ 2^k - k) (hpn : p ∣ 2^n - n)
    (hnear : k ∈ nearSet n T D) (hD : 3 ≤ D)
    (hlarge : 2^D*n^T < p) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k := by
  have hn := hk.trans hkn

  have hD0 : 0 < D := by omega
  by_cases hsmall : k < D
  · exfalso
    apply hlarge.not_ge
    calc
      p ≤ 2^k - k := Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk
      _ ≤ 2^k := Nat.sub_le _ _
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hsmall.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ (pow_pos hn T)
  have hkd := le_of_not_gt hsmall
  obtain ⟨a,b,e,ha,haT,hb,hbT,he,hr⟩ := near_short hnear hkd
  have hT : 0 < T := ha.trans_le haT
  have hka : k^a ≤ n^T :=
    (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haT)
  have hnb : n^b ≤ n^T := Nat.pow_le_pow_right hn hbT
  have hu : n^T < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^D)).trans_lt hlarge
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.le
  have hk3 := hD.trans hkd
  have hneg : ∀ d, b*n = a*k+d → n^b ≠ 2^d*k^a := fun _ => negative_shift_ne hk3 hkn hb
  rcases hr with hr|hr
  · have hh := (shift_mod (pow_congr hpk) (pow_congr hpn) hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul hw hnb).trans_lt hlarge)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (hneg 0 (by omega) (by simpa using hh.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,hh⟩
    have hN : n ≤ T*k :=
      (Nat.le_mul_of_pos_left _ hb).trans ((Nat.le_add_right (b*n) e).trans
        (hr ▸ Nat.mul_le_mul_right k haT : b*n+e ≤ T*k))
    exact ⟨no_power_two_ratio hrel hlarge hN hpk hpn, hrel⟩
  · exact (hneg e hr ((shift_mod (pow_congr hpn) (pow_congr hpk) hr).eq_of_lt_of_lt
      (hnb.trans_lt hu) ((Nat.mul_le_mul hw hka).trans_lt hlarge))).elim

open scoped Classical in
noncomputable def relSet (n : ℕ) :=
  (Ico 1 n).filter fun k => Related n k ∧ ¬ ∃ j : ℕ, n = 2^j

def nearSmall (n H R : ℕ) :=
  (nearSet n R H).filter fun k => overlap n k ≤ 2^H*n^R

theorem all_rel_product (hc : okRelations = true) {n : ℕ} (hn : 0 < n) :
    ∏ k ∈ relSet n, overlap n k ≤ 2^(n/2) := by
  classical
  have hs : 2 * ∑ k ∈ relSet n, k ≤ n := by
    rcases (relSet n).eq_empty_or_nonempty with h|⟨j,hj⟩
    · simp [h]
    · exact sum_bound hc hn (mem_filter.mp hj).2.2 (fun k hk => (mem_filter.mp hk).2.1)
  calc
    _ ≤ ∏ k ∈ relSet n, 2^k := prod_le_prod' fun k _ =>
      (Nat.gcd_le_right _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _)
    _ = 2^(∑ k ∈ relSet n, k) := prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem prime_sources {n A D T H R : ℕ}
    (hn : 0 < n) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ∣ primorial A * (∏ k ∈ relSet n, overlap n k) *
      (∏ k ∈ nearSmall n H R, overlap n k) *
      ∏ k ∈ suppliers n A (2^D*n^T) \ nearSet n R H, overlap n k := by
  classical
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hsmall : p ≤ A
  · have hm : p ∈ (range (A+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q => q) hm) _) _) _
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩) fun he => h ⟨p,he ▸ hprim⟩
  have hp' : p ∣ overlap n k := Nat.dvd_gcd hpn hpk
  have hmem : k ∈ Ico 1 n := mem_Ico.mpr ⟨hk,hkn⟩
  by_cases he : k ∈ relSet n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ he)) _) _) _
  by_cases hnear : k ∈ nearSet n R H
  · have hs : k ∈ nearSmall n H R := by
      refine mem_filter.mpr ⟨hnear,le_of_not_gt ?_⟩
      intro hgt
      obtain ⟨hpow,hr⟩ := near_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        hnear hH hgt
      exact he (mem_filter.mpr ⟨hmem,hr,hpow⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _) _
  · have hle : overlap n k ≤ 2^D*n^T := by
      by_contra! hgt
      obtain ⟨hpow,hr⟩ := modulus_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        hN hD hgt
      exact he (mem_filter.mpr ⟨hmem,hr,hpow⟩)
    have hs : k ∈ suppliers n A (2^D*n^T) \ nearSet n R H :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hmem,hle,p,by omega,hpn,hprim⟩,hnear⟩
    exact dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _

theorem overlap_prod {n L D T Z : ℕ} {S : Finset ℕ}
    (hL : n ≤ 2^L) (hz : S.card ≤ Z) (hs : ∀ k ∈ S, overlap n k ≤ 2^D*n^T) :
    ∏ k ∈ S, overlap n k ≤ 2^((D+L*T)*Z) := by
  calc
    _ ≤ ∏ _k ∈ S, 2^(D+L*T) := by
      apply prod_le_prod'
      intro k hk
      rw [pow_add,pow_mul]
      exact (hs k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL T))
    _ = 2^((D+L*T)*S.card) := by rw [prod_const, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hz)

theorem split_sources_bound (hc : okRelations = true) {n L D T H R : ℕ} (A : ℕ)
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (hR : R ≤ H) (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ≤ 2^(2*A+n/2+(H+L*R)*(4*R*H)+
      (D+L*T)*(suppliers n A (2^D*n^T) \ nearSet n R H).card) := by
  classical
  have hpos : ∀ S : Finset ℕ, 0 < ∏ k ∈ S, overlap n k :=
    fun S => prod_pos fun k _ => overlap_pos _ _
  have hfar : ∏ k ∈ suppliers n A (2^D*n^T) \ nearSet n R H, overlap n k ≤
      2^((D+L*T)*(suppliers n A (2^D*n^T) \ nearSet n R H).card) :=
    overlap_prod hL le_rfl (fun _ hk => (mem_filter.mp (mem_sdiff.mp hk).1).2.1)
  have hnear : ∏ k ∈ nearSmall n H R, overlap n k ≤ 2^((H+L*R)*(4*R*H)) := by
    apply overlap_prod hL
    · exact (card_le_card (filter_subset _ _)).trans (near_card _ hR)
    · exact fun _ h => (mem_filter.mp h).2
  have hpr : primorial A ≤ 2^(2*A) := by
    rw [pow_mul]; exact primorial_le_four_pow _
  rw [pow_add,pow_add 2 (2*A+n/2),pow_add 2 (2*A)]
  exact (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (primorial_pos A) (hpos _))
    (hpos _)) (hpos _)) (prime_sources hn hN hD hH h)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpr (all_rel_product hc hn)) hnear) hfar)

theorem many_far (hc : okRelations = true) {n L D T H R : ℕ}
    (hn : 0 < n) (hL : n ≤ 2^L) (hN : n ≤ T*D) (hD : 3 ≤ D) (hH : 3 ≤ H)
    (hR : R ≤ H) (hsize : 64*R*H*(H+L*R) ≤ n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    n ≤ 4*(D+L*T)*(suppliers n (n/32) (2^D*n^T) \ nearSet n R H).card := by
  have hb := hr.trans (Nat.pow_le_pow_left
    (split_sources_bound hc (n/32) hn hL hN hD hH hR h) 8)
  rw [← pow_mul] at hb
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hb
  have h2 : 16*((H+L*R)*(4*R*H)) ≤ n := by
    rw [show 16*((H+L*R)*(4*R*H))=64*R*H*(H+L*R) by ring]; exact hsize
  rw [mul_assoc 4]
  omega

def bits (n : ℕ) := Nat.log 2 n + 1
def orderLimit (n : ℕ) := Nat.sqrt (n / bits n)
def gapLimit (n : ℕ) := n / orderLimit n + 1
def denomLimit (n : ℕ) := Nat.nthRoot 3 (n / (128 * bits n ^ 2))
def bandWidth (n : ℕ) := bits n * denomLimit n
def primeLimit (n : ℕ) := 2^gapLimit n * n^orderLimit n

def distant (n : ℕ) :=
  ((Ico 1 n) \ nearSet n (denomLimit n) (bandWidth n)).filter fun k => n/32 < overlap n k

theorem sq_log_estimate {d : ℕ} (hd : 16 ≤ d) : 128*(d+1)^2 ≤ 2^d := by
  induction d,hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ 2]
    nlinarith

theorem param_bounds {n : ℕ} (hn : 65536 < n) :
    n ≤ 2^bits n ∧ n ≤ orderLimit n * gapLimit n ∧ 3 ≤ gapLimit n ∧ orderLimit n ≤ n ∧
    3 ≤ bandWidth n ∧ denomLimit n ≤ bandWidth n ∧
    64*denomLimit n*bandWidth n*(bandWidth n+bits n*denomLimit n) ≤ n := by
  have hn0 : 0 < n := by omega
  have hd := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^16 ≤ n by omega)
  have hl : 17 ≤ bits n := Nat.succ_le_succ hd
  have hl0 : 0 < bits n := by omega
  have hs : 128*bits n^2 ≤ n := (sq_log_estimate hd).trans (Nat.pow_log_le_self _ hn0.ne')
  have ht : 3 ≤ orderLimit n := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le hl0).mpr
    nlinarith only [hl,hs]
  have h3t : 3*orderLimit n ≤ n :=
    (Nat.mul_le_mul_right _ ht).trans ((Nat.sqrt_le (n/bits n)).trans (Nat.div_le_self _ _))
  obtain ⟨hN,hD,hT,_⟩ := div_choice (by omega) h3t
  have hu : 1 ≤ denomLimit n := by
    apply (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr
    rw [one_pow]
    exact Nat.div_pos hs (by positivity)
  have hw : bits n ≤ bandWidth n := Nat.le_mul_of_pos_right _ hu
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le, hN,hD,hT,by omega,
    Nat.le_mul_of_pos_left _ hl0,?_⟩
  have hr : denomLimit n^3 ≤ n / (128*bits n^2) := Nat.pow_nthRoot_le (Or.inl (by decide))
  apply le_trans _ ((Nat.le_div_iff_mul_le (by positivity : 0 < 128*bits n^2)).mp hr)
  unfold bandWidth
  exact le_of_eq (by ring)

def TailObstruction (n : ℕ) : Prop :=
  32 ≤ oddCount (2^n-n) ∧
  n ≤ (16*oddCount (2^n-n)^2+4)*bits n + 4*oddCount (2^n-n)+4 ∧
  2^n-n ≤ 2^(n/2)*smallPart (2^n-n) (primeLimit n) ∧
  (rad (2^n-n)^8 < 2^(7*n) ∨ n ≤ 4*(gapLimit n+bits n*orderLimit n)*(distant n).card)

theorem tail_obstruction (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (h : ¬∃ p, Prim n p) : TailObstruction n := by
  classical
  obtain ⟨hL,hN,hD,hT,hH,hR,hsize⟩ := param_bounds hn
  have hr := odd_factors_32 hc hn h
  have hn0 : 0 < n := by omega
  refine ⟨hr,growing_bound hc hn0 hL (by omega) le_rfl h,
    uniform_part hc hn0 hN hD hT h,?_⟩
  rcases lt_or_ge (rad (2^n-n)^8) (2^(7*n)) with hlt|hge
  · exact Or.inl hlt
  right
  apply (many_far hc hn0 hL hN hD hH hR hsize hge h).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro k hk
  obtain ⟨hk,hfar⟩ := mem_sdiff.mp hk
  obtain ⟨hx,_,p,hp,hpn,hprim⟩ := mem_filter.mp hk
  have hd : p ∣ overlap n k := Nat.dvd_gcd hpn hprim.2.1
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hfar⟩,hp.trans_le
    (Nat.le_of_dvd (overlap_pos _ _) hd)⟩

end PrimeCollision
namespace PrimeCollision
open OMA.S_oeis_a242292
def fastLeaf (m g n : ℕ) : Bool :=
  (decide (g < m) && Nat.gcd (m/g) g == 1) || g^n % m != 0

def fastSweep (s : ℕ) : ℕ → ℕ → Bool
  | 0, w => s == 1 || s == 5 || s == 16 ||
      fastLeaf (term s) (Nat.gcd w (term s)) s
  | d+1, w =>
    let left := blockProd s d
    let t := s+2^d
    fastSweep s d (w % left) && fastSweep t d (w * left % blockProd t d)
theorem fastLeaf_false {g m n : ℕ} (hgm : g ∣ m)
    (h : g^n % m = 0) : fastLeaf m g n = false := by
  have hnot : g < m → Nat.gcd (m/g) g ≠ 1 := by
    intro hlt hcop
    have hc : (m/g).Coprime g := hcop
    have hdv : m/g ∣ g^n := (Nat.div_dvd_of_dvd hgm).trans (Nat.dvd_of_mod_eq_zero h)
    have h1 := (hc.pow_right n).eq_one_of_dvd hdv
    have he := Nat.mul_div_cancel' hgm
    rw [h1, mul_one] at he
    exact hlt.ne he
  simpa [fastLeaf,h] using hnot

theorem fast_implies_sweep {s d w : ℕ} (h : fastSweep s d w = true) :
    sweep s d w = true := by
  induction d generalizing s w with
  | zero =>
    simp only [fastSweep, sweep, Bool.or_eq_true] at h ⊢
    rcases h with h|h
    · exact Or.inl h
    right
    by_contra! he
    simp only [bne_iff_ne, ne_eq, not_not] at he
    rw [fastLeaf_false (Nat.gcd_dvd_right _ _) he] at h
    contradiction
  | succ d ih =>
    rw [fastSweep] at h
    rw [sweep]
    exact Bool.and_eq_true_iff.mpr ⟨ih (Bool.and_eq_true_iff.mp h).1,
      ih (Bool.and_eq_true_iff.mp h).2⟩
def mergeRem (P A B : ℕ) : ℕ := ((A % P)*(B % P)) % P

def w49 : ℕ := mergeRem (blockProd 49153 13) (blockProd 1 15) (blockProd 32769 14)
def w57 : ℕ :=
  let P := blockProd 57345 13
  mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c32 : fastSweep 32769 14 (blockProd 1 15) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c49 : fastSweep 49153 13 w49 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c57 : fastSweep 57345 13 w57 = true := by decide +kernel
theorem mergeRem_dvd {p P A B : ℕ} (hp : p ∣ P) (h : p ∣ A ∨ p ∣ B) :
    p ∣ mergeRem P A B := by
  apply (Nat.dvd_mod_iff hp).mpr
  rcases h with h|h
  · exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hp).mpr h) _
  · exact dvd_mul_of_dvd_right ((Nat.dvd_mod_iff hp).mpr h) _

theorem checked_upper_aux
    (h32 : fastSweep 32769 14 (blockProd 1 15) = true)
    (h49 : fastSweep 49153 13 w49 = true)
    (h57 : fastSweep 57345 13 w57 = true)
    {n : ℕ} (hn : 32769 ≤ n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  by_cases h1 : n < 49153
  · refine sweep_sound hn (by omega : n < 32769+2^14) ?_ (fast_implies_sweep h32) h
    intro p k _ hk hks hd
    exact hd.trans (term_dvd_block hk (by omega))
  by_cases h2 : n < 57345
  · have hn' : 49153 ≤ n := by omega
    have hhi : n < 49153+2^13 := by omega
    refine sweep_sound hn' hhi ?_ (fast_implies_sweep h49) h
    intro p k hpn hk hks hd
    apply mergeRem_dvd (hpn.trans (term_dvd_block hn' hhi))
    by_cases hlow : k < 32769
    · exact Or.inl (hd.trans (term_dvd_block hk (by omega)))
    · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
  · have hn' : 57345 ≤ n := by omega
    have hhi : n < 57345+2^13 := by omega
    refine sweep_sound hn' hhi ?_ (fast_implies_sweep h57) h
    intro p k hpn hk hks hd
    have hp := hpn.trans (term_dvd_block hn' hhi)
    apply mergeRem_dvd hp
    by_cases hlow : k < 49153
    · left
      apply mergeRem_dvd hp
      by_cases h0 : k < 32769
      · exact Or.inl (hd.trans (term_dvd_block hk (by omega)))
      · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))
    · exact Or.inr (hd.trans (term_dvd_block (by omega) (by omega)))

theorem prefix_65536 {n : ℕ} (hn : 0 < n) (hup : n ≤ 65536)
    (h : ¬∃ p : ℕ, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  by_cases h0 : n ≤ 32768
  · exact prefix_32768 hn h0 h
  exact checked_upper_aux c32 c49 c57 (by omega) hup h

theorem of_oddCount_le_31 {n : ℕ} (hn : 0 < n)
    (hr : oddCount (2^n-n) ≤ 31) (h : ¬∃ p : ℕ, Prim n p) :
    n ∈ ({1,5,16} : Finset ℕ) := by
  rcases le_or_gt n 65536 with hle|hgt
  · exact prefix_65536 hn hle h
  have := odd_factors_32 relations_test hgt h
  omega

theorem reduced_tail (hs : ∀ n : ℕ, 65536 < n → ¬TailObstruction n) :
    ∀ n : ℕ, 0 < n → (¬∃ p : ℕ, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 65536 with hle|hgt
  · exact prefix_65536 hn hle h
  · exact (hs n hgt (tail_obstruction relations_test hgt h)).elim
end PrimeCollision

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset

def strips (n k : ℕ) :=
  let W := ∏ j ∈ Ico 1 k, overlap n j
  overlap n k / Nat.gcd (overlap n k) (W^n)

def freshDistant (n : ℕ) :=
  ((Ico 1 n) \ nearSet n (denomLimit n) (bandWidth n)).filter fun k => n/32 < strips n k

theorem prime_survives {p n k : ℕ} (h : Prim k p) (hd : p ∣ 2^n-n) :
    p ∣ strips n k := by
  let W := ∏ j ∈ Ico 1 k, overlap n j
  let g := Nat.gcd (overlap n k) (W^n)
  have h1 : ¬ p ∣ g := by
    intro hp
    have h2 : p ∣ W := h.1.dvd_of_dvd_pow (hp.trans (Nat.gcd_dvd_right _ _))
    obtain ⟨j,hj,hdiv⟩ := ((Nat.prime_iff.mp h.1).dvd_finsetProd_iff
      (S := Ico 1 k) (overlap n)).mp h2
    exact h.2.2 j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 (hdiv.trans (Nat.gcd_dvd_right _ _))
  have h2 : p ∣ g * strips n k := by
    change p ∣ g * (overlap n k / g)
    rw [Nat.mul_div_cancel' (show g ∣ overlap n k from Nat.gcd_dvd_left _ _)]
    exact Nat.dvd_gcd hd h.2.1
  exact (h.1.dvd_mul.mp h2).resolve_left h1

theorem many_fresh (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    n ≤ 4*(gapLimit n+bits n*orderLimit n)*(freshDistant n).card := by
  classical
  obtain ⟨hL,hN,hD,_,hH,hR,hsize⟩ := param_bounds hn
  apply (many_far hc (by omega : 0 < n) hL hN hD hH hR hsize hr h).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro k hk
  obtain ⟨hk,hfar⟩ := mem_sdiff.mp hk
  obtain ⟨hx,_,p,hp,hpn,hprim⟩ := mem_filter.mp hk
  have hs : 0 < strips n k := by
    unfold strips
    dsimp only
    have hg := Nat.gcd_pos_of_pos_left ((∏ j ∈ Ico 1 k, overlap n j)^n) (overlap_pos n k)
    exact Nat.div_pos (Nat.gcd_le_left _ (overlap_pos n k)) hg
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hfar⟩,
    hp.trans_le (Nat.le_of_dvd hs (prime_survives hprim hpn))⟩

structure Rows (n k a b c d r s : ℕ) : Prop where
  first : a*k = b*n+r
  second : d*n = c*k+s
  det : a*d = b*c+1

theorem Rows.swap {n k a b c d r s : ℕ} (w : Rows n k a b c d r s) :
    Rows k n d c b a s r :=
  ⟨w.second,w.first,by rw [mul_comm d, w.det, mul_comm b]⟩

theorem Rows.linear {n k a b c d r s : ℕ} (w : Rows n k a b c d r s) :
    k = r*d+s*b := by
  have h1 := congrArg (fun i : ℕ => i*d) w.first
  have h2 := congrArg (fun i : ℕ => i*b) w.second
  have h3 := congrArg (fun i : ℕ => i*k) w.det
  linarith only [h1,h2,h3]

theorem Rows.recover {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hc : M.Coprime k)
    (h1 : k^a ≡ 2^r*n^b [MOD M]) (h2 : n^d ≡ 2^s*k^c [MOD M]) :
    M ∣ 2^k-k := by
  have ht : k^(a*d) ≡ 2^(r*d+s*b)*k^(b*c) [MOD M] := by
    calc
      _ ≡ (2^r*n^b)^d [MOD M] := by rw [pow_mul]; exact h1.pow _
      _ = 2^(r*d)*(n^d)^b := by rw [mul_pow,← pow_mul,← pow_mul,← pow_mul, mul_comm b d]
      _ ≡ 2^(r*d)*(2^s*k^c)^b [MOD M] := (h2.pow b).mul_left _
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul, mul_comm c b, pow_add, mul_assoc]
  rw [w.det,← w.linear,pow_succ'] at ht
  apply (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mp
  exact Nat.ModEq.cancel_right_of_coprime (hc.pow_right _).gcd_eq_one ht

theorem Rows.test {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hk : M.Coprime k) (hn : M.Coprime n) :
    M ∣ overlap n k ↔ (k^a ≡ 2^r*n^b [MOD M]) ∧ (n^d ≡ 2^s*k^c [MOD M]) := by
  constructor
  · intro h
    have h1 := pow_congr (h.trans (Nat.gcd_dvd_right _ _))
    have h2 := pow_congr (h.trans (Nat.gcd_dvd_left _ _))
    exact ⟨shift_mod h1 h2 w.first,shift_mod h2 h1 w.second⟩
  · rintro ⟨h1,h2⟩
    exact Nat.dvd_gcd (w.swap.recover hn h2 h1) (w.recover hk h1 h2)

theorem Rows.step {n k a b c d r s : ℕ} (w : Rows n k a b c d r s)
    (hrs : s ≤ r) : Rows n k (a+c) (b+d) c d (r-s) s := by
  refine ⟨?_,w.second,?_⟩
  · rw [add_mul,add_mul,w.first,w.second]
    omega
  · rw [add_mul,add_mul,w.det, mul_comm c d]; omega

theorem Rows.limits {n k a b c d r s H : ℕ} (w : Rows n k a b c d r s)
    (hr : H ≤ r) (hs : H ≤ s) : (a+c)*H ≤ n ∧ (b+d)*H ≤ k := by
  have h1 := w.linear
  have h2 := w.swap.linear
  rw [add_mul,add_mul, mul_comm a H, mul_comm c H, mul_comm b H, mul_comm d H]
  constructor
  · exact (Nat.add_le_add (Nat.mul_le_mul_right a hs) (Nat.mul_le_mul_right c hr)).trans h2.ge
  · exact (Nat.add_le_add (Nat.mul_le_mul_right b hs) (Nat.mul_le_mul_right d hr)).trans
      (by rw [add_comm]; exact h1.ge)

theorem descend_rows {n k H : ℕ} (hkn : k < n) (hH : 0 < H)
    (z a b c d r s : ℕ) (hz : r+s ≤ z) (w : Rows n k a b c d r s)
    (ha : a*H ≤ n) (hb : b*H ≤ n) (hc : c*H ≤ n) (hd : d*H ≤ n) :
    ∃ a b c d r s : ℕ, Rows n k a b c d r s ∧
      a*H ≤ n ∧ b*H ≤ n ∧ c*H ≤ n ∧ d*H ≤ n ∧ (r < H ∨ s < H) := by
  induction z generalizing a b c d r s with
  | zero => exact ⟨_,_,_,_,_,_,w,ha,hb,hc,hd,by omega⟩
  | succ z ih =>
    by_cases ht : r < H ∨ s < H
    · exact ⟨_,_,_,_,_,_,w,ha,hb,hc,hd,ht⟩
    obtain ⟨h1,h2⟩ := w.limits (by omega : H ≤ r) (by omega)
    rcases le_total s r with hle|hle
    · exact ih _ _ _ _ _ _ (by show r-s+s ≤ z; omega)
        (w.step hle) h1 (h2.trans hkn.le) hc hd
    · exact ih _ _ _ _ _ _ (by show r+(s-r) ≤ z; omega)
        (w.swap.step hle).swap ha hb (by rw [add_comm]; exact h1)
        (by rw [add_comm]; exact h2.trans hkn.le)

theorem short_rows {n k H : ℕ} (hkn : k < n) (hH : 0 < H) (hHn : H ≤ n) :
    ∃ a b c d r s : ℕ, Rows n k a b c d r s ∧
      a*H ≤ n ∧ b*H ≤ n ∧ c*H ≤ n ∧ d*H ≤ n ∧ (r < H ∨ s < H) :=
  descend_rows hkn hH (k+n) 1 0 0 1 k n le_rfl
    ⟨by simp,by simp,by simp⟩ (by simpa) (by simp) (by simp) (by simpa)

theorem bounded_rows {n k R H : ℕ} (hk : 0 < k) (hkn : k < n)
    (hH : 0 < H) (hR : 0 < R) (hsize : H*R ≤ n) (hf : k ∉ nearSet n R H) :
    ∃ a b c d r s : ℕ, Rows n k a b c d r s ∧
      a ≤ n/H ∧ b ≤ n/H ∧ c ≤ n/H ∧ d ≤ n/H ∧
      r ≤ n/R ∧ s ≤ n/R ∧ (r < H ∨ s < H) := by
  have hHn := (Nat.le_mul_of_pos_right H hR).trans hsize
  obtain ⟨a,b,c,d,r,s,w,ha,hb,hc,hd,ht⟩ := short_rows hkn hH hHn
  have hh : H ≤ n/R := (Nat.le_div_iff_mul_le hR).mpr hsize
  have hdet := w.det
  have hap : 0 < a := Nat.pos_of_mul_pos_right (by omega : 0 < a*d)
  have hdp : 0 < d := Nat.pos_of_mul_pos_left (by omega : 0 < a*d)
  have hmn : ∀ j, 1 ≤ j → j ≤ R → H ≤ j*k%n ∧ j*k%n+H ≤ n := by
    intro j h1 h2
    have hh : ¬ (j*k%n < H ∨ n < j*k%n+H) := fun h => hf
      (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨h1,h2⟩,mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,h⟩⟩)
    exact ⟨le_of_not_gt fun h => hh (Or.inl h),le_of_not_gt fun h => hh (Or.inr h)⟩
  refine ⟨_,_,_,_,_,_,w,(Nat.le_div_iff_mul_le hH).mpr ha,(Nat.le_div_iff_mul_le hH).mpr hb,
    (Nat.le_div_iff_mul_le hH).mpr hc,(Nat.le_div_iff_mul_le hH).mpr hd,?_,?_,ht⟩
  · rcases ht with h|h
    · exact h.le.trans hh
    have hc0 : 0 < c := by
      by_contra! h0
      have he := w.second
      rw [Nat.eq_zero_of_le_zero h0,zero_mul,zero_add] at he
      have := Nat.le_mul_of_pos_left n hdp
      omega
    have hrc : R ≤ c := by
      by_contra! hle
      obtain ⟨h1,h2⟩ := hmn c hc0 hle.le
      have hmod : (c*k%n+s)%n = 0 := by
        rw [Nat.mod_add_mod,← w.second,Nat.mul_mod_left]
      have hl : c*k%n+s < n := by omega
      rw [Nat.mod_eq_of_lt hl] at hmod
      omega
    apply (Nat.le_div_iff_mul_le hR).mpr
    exact (Nat.mul_le_mul_left r hrc).trans ((Nat.le_add_left _ _).trans w.swap.linear.ge)
  · rcases ht with h|h
    · have hra : R ≤ a := by
        by_contra! hle
        have h1 := (hmn a hap hle.le).1
        rw [w.first,add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (h.trans_le hHn)] at h1
        omega
      apply (Nat.le_div_iff_mul_le hR).mpr
      exact (Nat.mul_le_mul_left s hra).trans ((Nat.le_add_right _ _).trans w.swap.linear.ge)
    · exact h.le.trans hh

def diffNat (x y : ℕ) : ℕ := x-y+(y-x)

theorem diffNat_mod {x y M : ℕ} : M ∣ diffNat x y ↔ x ≡ y [MOD M] := by
  unfold diffNat
  rcases le_total x y with he|he
  · rw [Nat.sub_eq_zero_of_le he, zero_add,Nat.modEq_iff_dvd' he]
  · rw [Nat.sub_eq_zero_of_le he, add_zero, Nat.ModEq.comm,Nat.modEq_iff_dvd' he]

def pairedGcd (n k a b c d r s : ℕ) :=
  Nat.gcd (diffNat (k^a) (2^r*n^b)) (diffNat (n^d) (2^s*k^c))

theorem hit_coprime {M k : ℕ} (h : M ∣ 2^k-k) (hc : M.Coprime 2) :
    M.Coprime k := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpk
  have hd : p ∣ 2^k := by
    have hh := Nat.dvd_add (hpm.trans h) hpk
    rwa [Nat.sub_add_cancel Nat.lt_two_pow_self.le] at hh
  have hh := Nat.dvd_gcd hpm (hp.dvd_of_dvd_pow hd)
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

theorem Rows.odd_pair {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s) :
    M ∣ oddPart (overlap n k) ↔ M.Coprime (2*k*n) ∧ M ∣ pairedGcd n k a b c d r s := by
  let G := overlap n k
  have hg : 0 < G := overlap_pos _ _
  have hd : oddPart G ∣ G := Nat.ordCompl_dvd G 2
  have hcop : (oddPart G).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hg.ne').symm
  unfold pairedGcd
  rw [Nat.dvd_gcd_iff, diffNat_mod,diffNat_mod,Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right]
  constructor
  · intro h
    have hm := h.trans hd
    have h2 := hcop.coprime_dvd_left h
    have hk := hit_coprime (hm.trans (Nat.gcd_dvd_right _ _)) h2
    have hn := hit_coprime (hm.trans (Nat.gcd_dvd_left _ _)) h2
    exact ⟨⟨⟨h2,hk⟩,hn⟩,(w.test hk hn).mp hm⟩
  · rintro ⟨⟨⟨h2,hk⟩,hn⟩,hc⟩
    apply (h2.pow_right (G.factorization 2)).dvd_of_dvd_mul_left
    change M ∣ 2^G.factorization 2 * (G / 2^G.factorization 2)
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd G 2)]
    exact (w.test hk hn).mpr hc

theorem oddPart_iff {x M : ℕ} (hx : 0 < x) :
    M ∣ oddPart x ↔ M.Coprime 2 ∧ M ∣ x := by
  have hc : (oddPart x).Coprime 2 := (Nat.coprime_ordCompl Nat.prime_two hx.ne').symm
  constructor
  · intro h
    exact ⟨hc.coprime_dvd_left h,h.trans (Nat.ordCompl_dvd x 2)⟩
  · rintro ⟨h,h1⟩
    apply (h.pow_right (x.factorization 2)).dvd_of_dvd_mul_left
    exact (Nat.ordProj_mul_ordCompl_eq_self x 2).symm ▸ h1

theorem Rows.paired_divisor {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hodd : M ∣ oddPart (2^n-n)) :
    M ∣ pairedGcd n k a b c d r s ↔ M ∣ 2^k-k := by
  obtain ⟨h2,hpn⟩ := (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mp hodd
  have hn := hit_coprime hpn h2
  unfold pairedGcd
  rw [Nat.dvd_gcd_iff,diffNat_mod,diffNat_mod]
  constructor
  · rintro ⟨h1,h2'⟩
    have ha : 0 < a := Nat.pos_of_mul_pos_right (by rw [w.det]; omega : 0 < a*d)
    have hk : M.Coprime k := by
      apply Nat.coprime_of_dvd
      intro p hp hd hpk
      have he := (h1.of_dvd hd).dvd_iff (dvd_refl p)
      have hpr := he.mp (hpk.trans (dvd_pow_self _ ha.ne'))
      have hc := (h2.pow_right r).mul_right (hn.pow_right b)
      have hbad := Nat.dvd_gcd hd hpr
      rw [hc.gcd_eq_one] at hbad
      exact hp.not_dvd_one hbad
    exact w.recover hk h1 h2'
  · intro hpk
    exact (w.test (hit_coprime hpk h2) hn).mp (Nat.dvd_gcd hpn hpk)

theorem Rows.exact_gcd {n k a b c d r s : ℕ} (w : Rows n k a b c d r s) :
    Nat.gcd (oddPart (2^n-n)) (pairedGcd n k a b c d r s) = oddPart (overlap n k) := by
  apply Nat.dvd_antisymm
  · have h1 := Nat.gcd_dvd_left (oddPart (2^n-n)) (pairedGcd n k a b c d r s)
    have h2 := (w.paired_divisor h1).mp (Nat.gcd_dvd_right _ _)
    obtain ⟨hc,hn⟩ := (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mp h1
    exact (oddPart_iff (overlap_pos _ _)).mpr ⟨hc,Nat.dvd_gcd hn h2⟩
  · obtain ⟨hc,hd⟩ := (oddPart_iff (overlap_pos n k)).mp (dvd_refl _)
    have hn : oddPart (overlap n k) ∣ oddPart (2^n-n) :=
      (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mpr
        ⟨hc,hd.trans (Nat.gcd_dvd_left _ _)⟩
    exact Nat.dvd_gcd hn ((w.paired_divisor hn).mpr (hd.trans (Nat.gcd_dvd_right _ _)))

def rowCompute (n k H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,a,b,c,d,r,s => pairedGcd n k a b c d r s
  | z+1,a,b,c,d,r,s =>
    if r < H ∨ s < H then pairedGcd n k a b c d r s
    else if s ≤ r then rowCompute n k H z (a+c) (b+d) c d (r-s) s
    else rowCompute n k H z a b (c+a) (d+b) r (s-r)

def pairResult (n H k : ℕ) := rowCompute n k H (n+k) 1 0 0 1 k n

theorem rowCompute_witness {n k a b c d r s : ℕ} (H z : ℕ) (w : Rows n k a b c d r s) :
    ∃ i j l t u v : ℕ, Rows n k i j l t u v ∧
      rowCompute n k H z a b c d r s = pairedGcd n k i j l t u v := by
  induction z generalizing a b c d r s with
  | zero => exact ⟨_,_,_,_,_,_,w,rfl⟩
  | succ z ih =>
    rw [rowCompute]
    split
    · exact ⟨_,_,_,_,_,_,w,rfl⟩
    · split
      · exact ih (w.step (by assumption))
      · exact ih (w.swap.step (by omega)).swap

theorem pairResult_correct {M n H k : ℕ} (hd : M ∣ oddPart (2^n-n)) :
    M ∣ pairResult n H k ↔ M ∣ 2^k-k := by
  obtain ⟨a,b,c,d,r,s,w,he⟩ := rowCompute_witness H (n+k)
    (show Rows n k 1 0 0 1 k n from ⟨by simp,by simp,by simp⟩)
  unfold pairResult
  rw [he]
  exact w.paired_divisor hd

theorem prim_odd_dvd {n p : ℕ} (hn : 2 < n) (hp : Prim n p) :
    p ∣ oddPart (2^n-n) := by
  have he : ¬p ∣ 2 := hp.2.2 2 (by decide) hn
  exact (oddPart_iff (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).mpr
    ⟨hp.1.coprime_iff_not_dvd.mpr he,hp.2.1⟩

def pairProduct (n H : ℕ) := ∏ k ∈ Ico 1 n, pairResult n H k

theorem paired_criterion {n : ℕ} (hn : 2 < n) (H : ℕ) :
    (∃ p, Prim n p) ↔ ¬oddPart (2^n-n) ∣ (pairProduct n H)^n := by
  constructor
  · rintro ⟨p,hp⟩ hd
    have h1 := prim_odd_dvd hn hp
    have h2 := hp.1.dvd_of_dvd_pow (h1.trans hd)
    obtain ⟨k,hk,h3⟩ := ((Nat.prime_iff.mp hp.1).dvd_finsetProd_iff
      (S := Ico 1 n) (pairResult n H)).mp h2
    exact hp.2.2 k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 ((pairResult_correct h1).mp h3)
  · intro h
    by_contra! hnone
    apply h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p v hp hd
    rcases Nat.eq_zero_or_pos v with rfl|hv
    · simp
    have hpodd := (dvd_pow_self p hv.ne').trans hd
    have hterm := hd.trans (Nat.ordCompl_dvd (2^n-n) 2)
    have hpn := hpodd.trans (Nat.ordCompl_dvd (2^n-n) 2)
    obtain ⟨k,hk,hkn,hdiv⟩ : ∃ k, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
      by_contra! hh
      exact hnone p ⟨hp,hpn,hh⟩
    have hpw : p ∣ pairProduct n H := ((pairResult_correct hpodd).mpr hdiv).trans
      (dvd_prod_of_mem (pairResult n H) (mem_Ico.mpr ⟨hk,hkn⟩))
    have hvn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp.two_le v).trans
        ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hterm).trans (Nat.sub_le _ _)))
    exact (Nat.pow_dvd_pow _ hvn).trans (pow_dvd_pow_of_dvd hpw n)

def distantMass (n : ℕ) := ∏ k ∈ freshDistant n, strips n k

theorem distant_cover {n : ℕ} (hn : 65536 < n) (h : ¬∃ p, Prim n p) :
    rad (2^n-n) ∣ primorial (n/32) * (∏ k ∈ relSet n, overlap n k) *
      (∏ k ∈ nearSmall n (bandWidth n) (denomLimit n), overlap n k) * distantMass n := by
  classical
  have hn0 : 0 < n := by omega
  have hH := (param_bounds hn).2.2.2.2.1
  apply prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp))
  intro p hp
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hsmall : p ≤ n/32
  · have hm : p ∈ (range (n/32+1)).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hsmall),hp⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_prod_of_mem (fun q => q) hm) _) _) _
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn0,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn0,hpn⟩) fun he => h ⟨p,he ▸ hprim⟩
  have hp' : p ∣ overlap n k := Nat.dvd_gcd hpn hpk
  have hmem : k ∈ Ico 1 n := mem_Ico.mpr ⟨hk,hkn⟩
  by_cases he : k ∈ relSet n
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ he)) _) _) _
  by_cases hnear : k ∈ nearSet n (denomLimit n) (bandWidth n)
  · have hs : k ∈ nearSmall n (bandWidth n) (denomLimit n) := by
      refine mem_filter.mpr ⟨hnear,le_of_not_gt ?_⟩
      intro hgt
      obtain ⟨hpow,hr⟩ := near_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
        hnear hH hgt
      exact he (mem_filter.mpr ⟨hmem,hr,hpow⟩)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp'.trans (dvd_prod_of_mem _ hs)) _) _
  · have hsur := prime_survives hprim hpn
    have hs : 0 < strips n k := by
      unfold strips
      dsimp only
      exact Nat.div_pos (Nat.gcd_le_left _ (overlap_pos n k))
        (Nat.gcd_pos_of_pos_left _ (overlap_pos n k))
    have hfd : k ∈ freshDistant n := mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨hmem,hnear⟩,(lt_of_not_ge hsmall).trans_le (Nat.le_of_dvd hs hsur)⟩
    exact dvd_mul_of_dvd_right (hsur.trans (dvd_prod_of_mem (strips n) hfd)) _

theorem distant_compare {n J : ℕ} (hn : 65536 < n) (h : ¬∃ p, Prim n p)
    (hrel : ∏ k ∈ relSet n, overlap n k ≤ 2^J) :
    rad (2^n-n)^8 ≤ 2^(n+8*J)*distantMass n^8 := by
  obtain ⟨hL,_,_,_,_,hR,hsize⟩ := param_bounds hn
  have hpos : ∀ S : Finset ℕ, 0 < ∏ k ∈ S, overlap n k :=
    fun S => prod_pos fun k _ => overlap_pos _ _
  have hF : 0 < distantMass n := prod_pos fun k hk =>
    lt_of_le_of_lt (Nat.zero_le _) (mem_filter.mp hk).2
  let H := bandWidth n
  let R := denomLimit n
  have hnear : ∏ k ∈ nearSmall n H R, overlap n k ≤ 2^((H+bits n*R)*(4*R*H)) := by
    apply overlap_prod hL
    · exact (card_le_card (filter_subset _ _)).trans (near_card _ hR)
    · exact fun _ h => (mem_filter.mp h).2
  have hpr : primorial (n/32) ≤ 2^(2*(n/32)) := by rw [pow_mul]; exact primorial_le_four_pow _
  have hb := (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (primorial_pos _) (hpos _))
    (hpos _)) hF) (distant_cover hn h)).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hpr hrel) hnear))
  apply (Nat.pow_le_pow_left hb 8).trans
  rw [mul_pow, ← pow_add, ← pow_add, ← pow_mul]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  have h2 : 16*((H+bits n*R)*(4*R*H)) ≤ n := by
    rw [show 16*((H+bits n*R)*(4*R*H))=64*R*H*(H+bits n*R) by ring]
    exact hsize
  omega

theorem distant_bound (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (h : ¬∃ p, Prim n p) :
    rad (2^n-n)^8 ≤ 2^(5*n)*distantMass n^8 := by
  apply (distant_compare hn h (all_rel_product hc (by omega))).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

theorem distant_generic {n L : ℕ} (hn : 65536 < n) (hL : n < 2^L)
    (he : n ∉ allExceptional L) (h : ¬∃ p, Prim n p) :
    rad (2^n-n)^8 ≤ 2^n*distantMass n^8 := by
  classical
  have hempty : relSet n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨_,hr,hpow⟩ := mem_filter.mp hk
    exact he (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,hL⟩,hpow,k,hr⟩)
  have h0 : ∏ k ∈ relSet n, overlap n k ≤ 2^0 := by simp [hempty]
  simpa using distant_compare hn h h0

theorem large_distant_mass (hc : okRelations = true) {n : ℕ} (hn : 65536 < n)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    2^n ≤ distantMass n^4 := by
  have h1 := hr.trans (distant_bound hc hn h)
  have h2 : (2^n)^2 ≤ (distantMass n^4)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(5*n))
    rw [← pow_mul,← pow_add,show 5*n+n*2=7*n by ring,← pow_mul]
    exact h1
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h2

theorem generic_large_mass {n L : ℕ} (hn : 65536 < n) (hL : n < 2^L)
    (he : n ∉ allExceptional L)
    (hr : 2^(7*n) ≤ rad (2^n-n)^8) (h : ¬∃ p, Prim n p) :
    2^(3*n) ≤ distantMass n^4 := by
  have h1 := hr.trans (distant_generic hn hL he h)
  have h2 : (2^(3*n))^2 ≤ (distantMass n^4)^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
    rw [← pow_mul,← pow_add,show n+3*n*2=7*n by ring,← pow_mul]
    exact h1
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h2

def squareBase (z : ℕ) := ∏ p ∈ z.primeFactors, p^(z.factorization p / 2)

theorem squareBase_dvd {z : ℕ} (hz : 0 < z) : squareBase z ^ 2 ∣ z := by
  unfold squareBase
  rw [← prod_pow]
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization hz.ne'
  conv_rhs => rw [he]
  apply prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_mul]
  exact Nat.pow_dvd_pow _ (Nat.div_mul_le_self _ _)

theorem rad_squareBase {z : ℕ} (hz : 0 < z) : z ≤ rad z * squareBase z ^ 2 := by
  unfold rad squareBase
  rw [← prod_pow, ← prod_mul_distrib]
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization hz.ne'
  conv_lhs => rw [he]
  apply prod_le_prod'
  intro p hp
  rw [← pow_mul,← pow_succ']
  exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (by omega)

theorem square_if_low {n : ℕ} (hn : 8 ≤ n) (hr : rad (2^n-n)^8 < 2^(7*n)) :
    ∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
  let z := 2^n-n
  have hz : 0 < z := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hlow : 2^(n-1) ≤ z := by
    have h1 := Nat.lt_two_pow_self (n := n-1)
    have h2 : 2^(n-1)*2 = 2^n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    unfold z; omega
  refine ⟨_,squareBase_dvd hz,?_⟩
  have h1 := Nat.pow_le_pow_left (hlow.trans (rad_squareBase hz)) 8
  rw [mul_pow,← pow_mul,← pow_mul] at h1
  have h2 : 0 < squareBase z := prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  change 2^(n-8) < squareBase z^16
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(7*n))
  rw [← pow_add,show 7*n+(n-8) = (n-1)*8 by omega]
  exact h1.trans_lt (Nat.mul_lt_mul_of_pos_right hr (pow_pos h2 16))

theorem square_or_mass (hc : okRelations = true) {n : ℕ} (hn : 81920 < n)
    (h : ¬∃ p, Prim n p) :
    2^n ≤ distantMass n^4 ∨ ∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
  rcases lt_or_ge (rad (2^n-n)^8) (2^(7*n)) with hr|hr
  · exact Or.inr (square_if_low (by omega) hr)
  · exact Or.inl (large_distant_mass hc (by omega) hr h)

theorem square_or_generic_mass {n L : ℕ} (hn : 81920 < n) (hL : n < 2^L)
    (he : n ∉ allExceptional L) (h : ¬∃ p, Prim n p) :
    2^(3*n) ≤ distantMass n^4 ∨ ∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
  rcases lt_or_ge (rad (2^n-n)^8) (2^(7*n)) with hr|hr
  · exact Or.inr (square_if_low (by omega) hr)
  · exact Or.inl (generic_large_mass (by omega) hL he hr h)

theorem tail_by_square_mass (hc : okRelations = true)
    (hs : ∀ n : ℕ, 81920 < n → TailObstruction n →
      (∀ q : ℕ, q^2 ∣ 2^n-n → q^16 ≤ 2^(n-8)) ∧
      (distantMass n^4 < 2^n ∨
        (n ∉ allExceptional (bits n) ∧ distantMass n^4 < 2^(3*n))))
    {n : ℕ} (hn : 81920 < n) : ∃ p, Prim n p := by
  by_contra h
  obtain ⟨hsq,hsize⟩ := hs n hn (tail_obstruction hc (by omega) h)
  have hnot : ¬∃ q : ℕ, q^2 ∣ 2^n-n ∧ 2^(n-8) < q^16 := by
    rintro ⟨q,hd,hq⟩
    exact hq.not_ge (hsq q hd)
  rcases hsize with hlt|⟨he,hlt⟩
  · exact hlt.not_ge ((square_or_mass hc hn h).resolve_right hnot)
  · exact hlt.not_ge ((square_or_generic_mass hn
      (Nat.lt_pow_succ_log_self (by decide) n) he h).resolve_right hnot)
theorem square_zero_expansion {R : Type*} [CommRing R] {x : R} (h : x*x = 0)
    (a : ℕ) : (1-x)^a = 1 - (a:R)*x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (a:R)*h

theorem Rows.lift_linear {R : Type*} [CommRing R] {n k a b c d r s : ℕ}
    (w : Rows n k a b c d r s) (hn : IsUnit (n:R)) (hk : IsUnit (k:R))
    {x y : R} (hx : (1-x)*(k:R)^a = 2^r*(n:R)^b)
    (hy : (1-y)*(n:R)^d = 2^s*(k:R)^c)
    (hxx : x*x = 0) (hyy : y*y = 0) (hxy : x*y = 0) :
    (2:R)^n = (n:R) ↔ (c:R)*x + (a:R)*y = 0 := by
  have hpow : (1-x)^c*(1-y)^a*(n:R) = (2:R)^n := by
    apply ((hk.pow (a*c)).mul (hn.pow (b*c))).mul_right_cancel
    calc
      _ = ((1-x)*(k:R)^a)^c * ((1-y)*(n:R)^d)^a := by
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm d a,w.det,pow_succ]
        ring
      _ = _ := by
        rw [hx,hy,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
          mul_comm c a, show (2:R)^n = 2^(s*a+r*c) from congrArg (fun i => (2:R)^i) w.swap.linear,
          pow_add]
        ring
  rw [square_zero_expansion hxx,square_zero_expansion hyy] at hpow
  have he : (1-(c:R)*x)*(1-(a:R)*y) = 1-((c:R)*x+(a:R)*y) := by
    linear_combination (c:R)*(a:R)*hxy
  rw [he] at hpow
  rw [← hpow]
  constructor
  · intro hh
    have h1 : 1-((c:R)*x+(a:R)*y) = 1 := hn.mul_right_cancel (by simpa using hh)
    exact sub_eq_self.mp h1
  · intro hh; rw [hh,sub_zero,one_mul]

theorem mod_multiple {M u v : ℕ} (h : M ∣ diffNat u v) :
    (M : ZMod (M^2)) ∣ (u : ZMod (M^2)) - v := by
  have hm := Nat.modEq_iff_dvd.mp (diffNat_mod.mp h).symm
  obtain ⟨z,hz⟩ := hm
  refine ⟨(z : ZMod (M^2)),?_⟩
  have hc := congrArg (fun a : ℤ => (a : ZMod (M^2))) hz
  push_cast at hc
  exact hc

theorem mod_product_zero {M : ℕ} {x y : ZMod (M^2)} (hx : (M : ZMod (M^2)) ∣ x)
    (hy : (M : ZMod (M^2)) ∣ y) : x*y = 0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [mul_mul_mul_comm, ← sq, ← Nat.cast_pow, ZMod.natCast_self,zero_mul]

theorem Rows.double {n k a b c d r s M : ℕ} (w : Rows n k a b c d r s)
    (hn : M.Coprime n) (hk : M.Coprime k)
    (hg : M ∣ pairedGcd n k a b c d r s) :
    let A : ZMod (M^2) := (k:ZMod (M^2))^a - 2^r*(n:ZMod (M^2))^b
    let B : ZMod (M^2) := (n:ZMod (M^2))^d - 2^s*(k:ZMod (M^2))^c
    M^2 ∣ 2^n-n ↔ c*A*(n:ZMod (M^2))^d + a*B*(k:ZMod (M^2))^a = 0 := by
  intro A B
  let R := ZMod (M^2)
  have hu : IsUnit (n:R) := (ZMod.isUnit_iff_coprime _ _).mpr (hn.symm.pow_right _)
  have hv : IsUnit (k:R) := (ZMod.isUnit_iff_coprime _ _).mpr (hk.symm.pow_right _)
  obtain ⟨x,hx⟩ := (hv.pow a).exists_right_inv
  obtain ⟨y,hy⟩ := (hu.pow d).exists_right_inv
  have hA : (M:R) ∣ A := by
    have h := mod_multiple (hg.trans (Nat.gcd_dvd_left _ _))
    push_cast at h
    exact h
  have hB : (M:R) ∣ B := by
    have h := mod_multiple (hg.trans (Nat.gcd_dvd_right _ _))
    push_cast at h
    exact h
  have hx' : (1-A*x)*(k:R)^a = 2^r*(n:R)^b := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm x,hx,mul_one]
    unfold A R; ring
  have hy' : (1-B*y)*(n:R)^d = 2^s*(k:R)^c := by
    rw [sub_mul,one_mul,mul_assoc,mul_comm y,hy,mul_one]
    unfold B R; ring
  have hax := dvd_mul_of_dvd_left hA x
  have hby := dvd_mul_of_dvd_left hB y
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.lt_two_pow_self.le,
    Nat.cast_pow,Nat.cast_ofNat,sub_eq_zero,w.lift_linear hu hv hx' hy'
      (mod_product_zero hax hax) (mod_product_zero hby hby) (mod_product_zero hax hby)]
  let z : R := (k:R)^a * (n:R)^d
  have hz : IsUnit z := (hv.pow a).mul (hu.pow d)
  have he : ((c:R)*(A*x) + (a:R)*(B*y))*z =
      (c:R)*A*(n:R)^d + (a:R)*B*(k:R)^a := by
    unfold z
    linear_combination ((c:R)*A*(n:R)^d)*hx + ((a:R)*B*(k:R)^a)*hy
  rw [← he]
  exact ⟨fun h => by rw [h,zero_mul],fun h => hz.mul_right_cancel (by simpa using h)⟩
def noHit (p n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, w => decide (n ≤ i) || w != i % p
  | d+1, i, w => noHit p n d i w &&
      noHit p n d (i+2^d) ((w * (2^(2^d)%p)) % p)

theorem noHit_ok {d i w p n k : ℕ} (hw : w = 2^i%p)
    (hcheck : noHit p n d i w = true) (hi : i ≤ k) (hk : k < i+2^d) (hkn : k < n) :
    ¬ p ∣ 2^k-k := by
  induction d generalizing i w with
  | zero =>
    rw [pow_zero] at hk
    have he : i = k := by omega
    subst i
    intro hd
    have he' : 2^k%p = k%p := (pow_congr hd).symm
    simp [noHit,hw,he',hkn.not_ge] at hcheck
  | succ d ih =>
    rw [noHit] at hcheck
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hcheck
    rw [pow_succ] at hk
    rcases lt_or_ge k (i+2^d) with h|h
    · exact ih hw hl hi h
    · exact ih (by rw [hw,pow_add,Nat.mul_mod (2^i) (2^(2^d))]) hr h (by omega)

theorem prim_by_scan {n p d : ℕ} (hp : p.Prime) (hd : p ∣ 2^n-n)
    (hn : n ≤ 1+2^d) (hs : noHit p n d 1 (2%p) = true) : Prim n p :=
  ⟨hp,hd,fun _ hk hk' => noHit_ok (by simp : 2%p = 2^1%p) hs hk (hk'.trans_le hn) hk'⟩

set_option maxHeartbeats 0 in
theorem witness_131072 : Prim 131072 681487 := by
  apply prim_by_scan (d := 17)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel

set_option maxHeartbeats 0 in
theorem witness_131073 : Prim 131073 407969 := by
  apply prim_by_scan (d := 17)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel

set_option maxHeartbeats 0 in
theorem witness_262144 : Prim 262144 262127 := by
  apply prim_by_scan (d := 18)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel

def extraW0 : ℕ :=
  let P := blockProd 65537 12
  (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC0 : fastSweep 65537 12 extraW0 = true := by decide +kernel

theorem block_65537_aux (hc : fastSweep 65537 12 extraW0 = true)
    {n : ℕ} (hn : 65537 ≤ n) (hu : n ≤ 69632)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  have hhi : n < 65537+2^12 := by omega
  refine sweep_sound hn hhi ?_ (fast_implies_sweep hc) h
  intro p k hpn hk hks hd
  have hP := hpn.trans (term_dvd_block hn hhi)
  unfold extraW0
  dsimp only
  apply mergeRem_dvd hP
  by_cases h57345 : 57345 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h57345 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h49153 : 49153 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h49153 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h32769 : 32769 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h32769 (by omega)))
  left
  exact hd.trans (term_dvd_block hk (by omega))

theorem extend_69632
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 65536 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 65537 12 extraW0 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 69632)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) := by
  by_cases hle : x ≤ 65536
  · exact hprev hx hle h
  · exact block_65537_aux hc (by omega) hu h

theorem prefix_69632 {x : ℕ} (hx : 0 < x) (hu : x ≤ 69632)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) :=
  extend_69632 (fun hx hu h => prefix_65536 hx hu h) extraC0 hx hu h

def extraW1 : ℕ :=
  let P := blockProd 69633 12
  (mergeRem P (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13)) (blockProd 65537 12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC1 : fastSweep 69633 12 extraW1 = true := by decide +kernel

theorem block_69633_aux (hc : fastSweep 69633 12 extraW1 = true)
    {n : ℕ} (hn : 69633 ≤ n) (hu : n ≤ 73728)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  have hhi : n < 69633+2^12 := by omega
  refine sweep_sound hn hhi ?_ (fast_implies_sweep hc) h
  intro p k hpn hk hks hd
  have hP := hpn.trans (term_dvd_block hn hhi)
  unfold extraW1
  dsimp only
  apply mergeRem_dvd hP
  by_cases h65537 : 65537 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h65537 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h57345 : 57345 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h57345 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h49153 : 49153 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h49153 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h32769 : 32769 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h32769 (by omega)))
  left
  exact hd.trans (term_dvd_block hk (by omega))

theorem extend_73728
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 69632 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 69633 12 extraW1 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 73728)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) := by
  by_cases hle : x ≤ 69632
  · exact hprev hx hle h
  · exact block_69633_aux hc (by omega) hu h

theorem prefix_73728 {x : ℕ} (hx : 0 < x) (hu : x ≤ 73728)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) :=
  extend_73728 (fun hx hu h => prefix_69632 hx hu h) extraC1 hx hu h

def extraW2 : ℕ :=
  let P := blockProd 73729 12
  (mergeRem P (mergeRem P (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13)) (blockProd 65537 12)) (blockProd 69633 12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC2 : fastSweep 73729 12 extraW2 = true := by decide +kernel

theorem block_73729_aux (hc : fastSweep 73729 12 extraW2 = true)
    {n : ℕ} (hn : 73729 ≤ n) (hu : n ≤ 77824)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  have hhi : n < 73729+2^12 := by omega
  refine sweep_sound hn hhi ?_ (fast_implies_sweep hc) h
  intro p k hpn hk hks hd
  have hP := hpn.trans (term_dvd_block hn hhi)
  unfold extraW2
  dsimp only
  apply mergeRem_dvd hP
  by_cases h69633 : 69633 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h69633 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h65537 : 65537 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h65537 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h57345 : 57345 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h57345 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h49153 : 49153 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h49153 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h32769 : 32769 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h32769 (by omega)))
  left
  exact hd.trans (term_dvd_block hk (by omega))

theorem extend_77824
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 73728 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 73729 12 extraW2 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) := by
  by_cases hle : x ≤ 73728
  · exact hprev hx hle h
  · exact block_73729_aux hc (by omega) hu h

theorem prefix_77824 {x : ℕ} (hx : 0 < x) (hu : x ≤ 77824)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) :=
  extend_77824 (fun hx hu h => prefix_73728 hx hu h) extraC2 hx hu h

def extraW3 : ℕ :=
  let P := blockProd 77825 12
  (mergeRem P (mergeRem P (mergeRem P (mergeRem P (mergeRem P (mergeRem P (blockProd 1 15) (blockProd 32769 14)) (blockProd 49153 13)) (blockProd 57345 13)) (blockProd 65537 12)) (blockProd 69633 12)) (blockProd 73729 12))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraC3 : fastSweep 77825 12 extraW3 = true := by decide +kernel

theorem block_77825_aux (hc : fastSweep 77825 12 extraW3 = true)
    {n : ℕ} (hn : 77825 ≤ n) (hu : n ≤ 81920)
    (h : ¬∃ p, Prim n p) : n ∈ ({1,5,16} : Finset ℕ) := by
  have hhi : n < 77825+2^12 := by omega
  refine sweep_sound hn hhi ?_ (fast_implies_sweep hc) h
  intro p k hpn hk hks hd
  have hP := hpn.trans (term_dvd_block hn hhi)
  unfold extraW3
  dsimp only
  apply mergeRem_dvd hP
  by_cases h73729 : 73729 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h73729 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h69633 : 69633 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h69633 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h65537 : 65537 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h65537 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h57345 : 57345 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h57345 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h49153 : 49153 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h49153 (by omega)))
  left
  apply mergeRem_dvd hP
  by_cases h32769 : 32769 ≤ k
  · exact Or.inr (hd.trans (term_dvd_block h32769 (by omega)))
  left
  exact hd.trans (term_dvd_block hk (by omega))

theorem extend_81920
    (hprev : ∀ {x : ℕ}, 0 < x → x ≤ 77824 → (¬∃ p, Prim x p) → x ∈ ({1,5,16} : Finset ℕ))
    (hc : fastSweep 77825 12 extraW3 = true)
    {x : ℕ} (hx : 0 < x) (hu : x ≤ 81920)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) := by
  by_cases hle : x ≤ 77824
  · exact hprev hx hle h
  · exact block_77825_aux hc (by omega) hu h

theorem prefix_81920 {x : ℕ} (hx : 0 < x) (hu : x ≤ 81920)
    (h : ¬∃ p, Prim x p) : x ∈ ({1,5,16} : Finset ℕ) :=
  extend_81920 (fun hx hu h => prefix_77824 hx hu h) extraC3 hx hu h

theorem of_square_mass
    (hs : ∀ n : ℕ, 81920 < n → TailObstruction n →
      (∀ q : ℕ, q^2 ∣ 2^n-n → q^16 ≤ 2^(n-8)) ∧
      (distantMass n^4 < 2^n ∨
        (n ∉ allExceptional (bits n) ∧ distantMass n^4 < 2^(3*n)))) :
    ∀ n : ℕ, 0 < n → (¬∃ p, Prim n p) → n ∈ ({1,5,16} : Finset ℕ) := by
  intro n hn h
  rcases le_or_gt n 81920 with hle|hgt
  · exact prefix_81920 hn hle h
  · exact (h (tail_by_square_mass relations_test hs hgt)).elim

end PrimeCollision

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset
set_option maxHeartbeats 0 in
theorem big_prime_lifts :
    80464 < (88607 : ℕ) ∧ Prim 38480 88607 ∧
    ¬ 88607^2 ∣ (2^38480-38480 : ℕ) ∧ 88607^2 ∣ (2^80464-80464 : ℕ) ∧
    ¬ 88607^3 ∣ (2^80464-80464 : ℕ) := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  apply prim_by_scan (d := 16)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel

end PrimeCollision

namespace PrimeCollision

open Finset

def icoeff (B : ℕ) (D : Finset ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  (-1:ℤ)^(B-j) * (B.choose j : ℤ) * ∏ u ∈ D, ((j:ℤ)+t-u)

def isum (B : ℕ) (D : Finset ℕ) (t x y : ℤ) : ℤ :=
  ∑ j ∈ range (B+1), icoeff B D t j * x^j * y^(B-j)

theorem icoeff_shift (B : ℕ) (D : Finset ℕ) (t : ℤ) (j : ℕ) :
    ((j+1:ℕ):ℤ) * icoeff (B+1) D t (j+1) =
      ((B+1:ℕ):ℤ) * icoeff B D (t+1) j := by
  have he := congrArg (fun u : ℕ => (u:ℤ)) (Nat.add_one_mul_choose_eq B j)
  simp only [Int.natCast_mul] at he
  unfold icoeff
  rw [Nat.add_sub_add_right]
  have hprod : (∏ u ∈ D, (((j+1:ℕ):ℤ) + t - u)) = ∏ u ∈ D, ((j:ℤ) + (t+1) - u) := by
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  rw [hprod]
  linear_combination -((-1:ℤ)^(B-j) * ∏ u ∈ D, ((j:ℤ)+(t+1)-u)) * he

theorem isum_step (B : ℕ) {D : Finset ℕ} {u : ℕ} (hu : u ∉ D) (t x y : ℤ) :
    isum (B+1) (insert u D) t x y =
      (B+1:ℤ)*x*isum B D (t+1) x y + (t-u)*isum (B+1) D t x y := by
  have h : ∀ j, icoeff (B+1) (insert u D) t j =
      (j:ℤ)*icoeff (B+1) D t j + (t-u)*icoeff (B+1) D t j := by
    intro j
    unfold icoeff
    rw [prod_insert hu]
    ring
  unfold isum
  conv_lhs => simp only [h, add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ', mul_sum]
    simp only [Int.natCast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j _
    rw [icoeff_shift, pow_succ, Nat.add_sub_add_right, Int.natCast_add, Int.natCast_one]
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

theorem isum_dvd (B : ℕ) (D : Finset ℕ) (t x y : ℤ) :
    (x-y)^(B-D.card) ∣ isum B D t x y := by
  induction D using Finset.induction_on generalizing B t with
  | empty =>
    have h : isum B ∅ t x y = (x-y)^B := by
      rw [sub_eq_add_neg, add_pow]
      unfold isum
      apply sum_congr rfl
      intro j _
      simp only [icoeff,prod_empty,mul_one]
      rw [show -y = -1*y by ring,mul_pow]
      ring
    simp [h]
  | @insert u D hu ih =>
    cases B with
    | zero => simp
    | succ B =>
      rw [isum_step B hu, card_insert_of_notMem hu,Nat.add_sub_add_right]
      exact dvd_add (dvd_mul_of_dvd_right (ih B _) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : B-D.card ≤ B+1-D.card)).trans (ih (B+1) _)) _)

theorem icoeff_vanish {B j : ℕ} {D : Finset ℕ} (hj : j ∈ D) :
    icoeff B D 0 j = 0 := by
  unfold icoeff
  rw [prod_eq_zero hj (by simp), mul_zero]

theorem icoeff_nonzero {B j : ℕ} {D : Finset ℕ} (hj : j ∉ D) (hb : j ≤ B) :
    icoeff B D 0 j ≠ 0 := by
  unfold icoeff
  apply mul_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by decide)) (Int.natCast_ne_zero.mpr (Nat.choose_pos hb).ne')
  apply prod_ne_zero_iff.mpr
  intro u hu
  have : j ≠ u := fun e => hj (e ▸ hu)
  simp [sub_eq_zero, this]


theorem factor_prod_size {B j : ℕ} {D : Finset ℕ} (hj : j ≤ B)
    (hd : D ⊆ range (B+1)) :
    (∏ u ∈ D, ((j:ℤ)+0-u)).natAbs ≤ B^D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert u D hu ih =>
    have hub := mem_range.mp (hd (mem_insert_self _ _))
    rw [prod_insert hu, card_insert_of_notMem hu, Int.natAbs_mul, pow_succ']
    apply Nat.mul_le_mul (by omega)
    exact ih ((subset_insert _ _).trans hd)

theorem icoeff_size {B j n : ℕ} {D : Finset ℕ} (hj : j ≤ B)
    (hd : D ⊆ range (B+1)) (hb : B ≤ n) (hn : 0 < n) (hc : D.card ≤ B) :
    (icoeff B D 0 j).natAbs ≤ 2^B*n^B := by
  unfold icoeff
  rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) ((factor_prod_size hj hd).trans
    ((Nat.pow_le_pow_left hb D.card).trans (Nat.pow_le_pow_right hn hc)))



structure IGrid (n k v B H A W : ℕ) (D : Finset ℕ) (f t : ℕ → ℕ) : Prop where
  sub : D ⊆ range (B+1)
  cards : D.card + v ≤ B
  center : H ∉ D
  small : H ≤ B
  fcenter : f H = H
  tcenter : t H = 0
  valid : ∀ j ≤ B, j ∉ D → f j ≤ B ∧ t j ≤ W ∧ (j ≠ H → A < t j) ∧
    j*k+H*n = H*k + f j*n + t j

def iterm (B : ℕ) (D : Finset ℕ) (k n : ℕ) (f t : ℕ → ℕ) (j : ℕ) : ℤ :=
  icoeff B D 0 j * 2^(t j) * (k:ℤ)^(B-j) * (n:ℤ)^(f j)

def iaux (B : ℕ) (D : Finset ℕ) (k n : ℕ) (f t : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range (B+1), iterm B D k n f t j

variable {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ}

theorem IGrid.term_bound (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hkn : k < n) (hn : n ≤ 2^L) {j : ℕ} (hj : j ≤ B) (_hd : j ∉ D) :
    (iterm B D k n f t j).natAbs ≤ 2^(B+L*B+t j+L*(B-j)+L*f j) := by
  have hc := icoeff_size hj hg.sub hb (by omega : 0 < n) (by have := hg.cards; omega)
  unfold iterm
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (2:ℤ).natAbs = 2 by rfl]
  simp only [pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))) le_rfl)
    (Nat.pow_le_pow_left (hkn.le.trans hn) _)) (Nat.pow_le_pow_left hn _)

theorem IGrid.center_bound (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hkn : k < n) (hn : n ≤ 2^L) :
    (iterm B D k n f t H).natAbs ≤ 2^(B+2*L*B) := by
  apply (hg.term_bound hb hkn hn hg.small hg.center).trans
  rw [hg.fcenter,hg.tcenter,show B+L*B+0+L*(B-H)+L*H = B+2*L*B by
    rw [add_assoc,← Nat.mul_add, Nat.sub_add_cancel hg.small]; ring]

theorem IGrid.size (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hkn : k < n) (hn : n ≤ 2^L) :
    (iaux B D k n f t).natAbs ≤ 2^(2*B+3*L*B+W) := by
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2^(B+3*L*B+W)) ?_).trans ?_)
  · intro j hj
    have hj' : j ≤ B := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases hd : j ∈ D
    · simp [iterm,icoeff_vanish hd]
    apply (hg.term_bound hb hkn hn hj' hd).trans
    apply Nat.pow_le_pow_right (by decide)
    obtain ⟨hf,ht,_⟩ := hg.valid j hj' hd
    have := Nat.mul_le_mul_left L (Nat.sub_le B j)
    nlinarith only [Nat.mul_le_mul_left L hf,ht,this]
  · rw [card_range,smul_eq_mul, show 2*B+3*L*B+W = B+(B+3*L*B+W) by omega,pow_add 2 B]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self


theorem IGrid.ne_zero (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hk : 0 < k) (hkn : k < n) (hn : n ≤ 2^L) (ha : B+2*L*B ≤ A) :
    iaux B D k n f t ≠ 0 := by
  let F := iterm B D k n f t
  have hz : F H ≠ 0 := by
    have hc := icoeff_nonzero hg.center hg.small
    have hn' := hk.trans hkn
    unfold F iterm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc (by positivity)) (by positivity)) (by positivity)
  have hd : (2:ℤ)^(A+1) ∣ ∑ j ∈ (range (B+1)).erase H, F j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hjh,hb'⟩ := mem_erase.mp hj
    by_cases he : j ∈ D
    · simp [F,iterm,icoeff_vanish he]
    have ht := (hg.valid j (Nat.le_of_lt_succ (mem_range.mp hb')) he).2.2.1 hjh
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ ht) _) _) _
  intro he
  have hd' : (2:ℤ)^(A+1) ∣ F H := by
    apply (dvd_add_right hd).mp
    rw [sum_erase_add _ _ (mem_range.mpr (Nat.lt_succ_of_le hg.small))]
    change _ ∣ iaux B D k n f t
    rw [he]
    exact dvd_zero _
  have hd'' := Int.natAbs_dvd_natAbs.mpr hd'
  rw [Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hd''
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le ha)).not_ge
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd'').trans (hg.center_bound hb hkn hn))



theorem int_exp_dvd {a p : ℕ} (h : p ∣ 2^a-a) :
    (p:ℤ) ∣ 2^a - (a:ℤ) := by
  have hd := Int.natCast_dvd_natCast.mpr h
  rw [Int.ofNat_sub Nat.lt_two_pow_self.le,Int.natCast_pow] at hd
  exact hd

theorem IGrid.modEq (hg : IGrid n k v B H A W D f t) {r : ℕ}
    (hr : r ∣ 2^n-n) :
    (2:ℤ)^(H*k)*iaux B D k n f t ≡
      2^(H*n)*isum B D 0 (2^k) k [ZMOD (r:ℤ)] := by
  have hn : (n:ℤ) ≡ 2^n [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr (int_exp_dvd hr)
  unfold iaux isum
  rw [mul_sum,mul_sum]
  apply Int.ModEq.sum
  intro j hj
  by_cases hd : j ∈ D
  · simp [iterm,icoeff_vanish hd]
  have he := (hg.valid j (Nat.le_of_lt_succ (mem_range.mp hj)) hd).2.2.2
  unfold iterm
  rw [← mul_assoc]
  refine ((hn.pow (f j)).mul_left _).trans ?_
  have he' : (2:ℤ)^(H*k)*2^(t j)*(2^n)^(f j) = 2^(H*n)*(2^k)^j := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    rw [mul_comm n,mul_comm k j]
    omega
  rw [show (2:ℤ)^(H*k)*(icoeff B D 0 j * 2^(t j) * (k:ℤ)^(B-j))*(2^n)^(f j) =
    (2^(H*k)*2^(t j)*(2^n)^(f j)) * (icoeff B D 0 j * (k:ℤ)^(B-j)) by ring,he']
  ring_nf
  exact Int.ModEq.refl _



theorem IGrid.dvd (hg : IGrid n k v B H A W D f t) {p : ℕ}
    (hp : p.Coprime 2) (hk : p ∣ 2^k-k) (hn : p^v ∣ 2^n-n) :
    p^v ∣ (iaux B D k n f t).natAbs := by
  have h : ((p^v:ℕ):ℤ) ∣ isum B D 0 (2^k) k := by
    rw [Int.natCast_pow]
    have hcard := hg.cards
    exact ((pow_dvd_pow _ (by omega : v ≤ B-D.card)).trans
      (pow_dvd_pow_of_dvd (int_exp_dvd hk) _)).trans (isum_dvd _ _ _ _ _)
  have hd := Int.modEq_zero_iff_dvd.mp ((hg.modEq hn).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)))
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hh
  exact ((hp.pow_left v).pow_right _).dvd_of_dvd_mul_left hh

theorem IGrid.bound (hg : IGrid n k v B H A W D f t) {p : ℕ}
    (hp : p.Coprime 2) (hk : p ∣ 2^k-k) (hn : p^v ∣ 2^n-n) (hb : B ≤ n)
    (hk' : 0 < k) (hkn : k < n) (hl : n ≤ 2^L) (ha : B+2*L*B ≤ A) :
    p^v ≤ 2^(2*B+3*L*B+W) :=
  (Nat.le_of_dvd (Int.natAbs_pos.mpr (hg.ne_zero hb hk' hkn hl ha))
    (hg.dvd hp hk hn)).trans (hg.size hb hkn hl)



theorem igrid_of_points {S : Finset ℕ} (hsub : S ⊆ range (B+1)) (hcard : v < S.card)
    (hh : H ≤ B) (hpts : ∀ j ∈ S, ∃ g w : ℕ, g ≤ B ∧ w ≤ W ∧ A < w ∧
      j*k+H*n = H*k + g*n + w) :
    ∃ D f t, IGrid n k v B H A W D f t := by
  let T := insert H S
  have ht : H ∈ T := mem_insert_self _ _
  have ht' : T ⊆ range (B+1) := insert_subset (mem_range.mpr (by omega)) hsub
  let R (j g w : ℕ) := g ≤ B ∧ w ≤ W ∧ (j ≠ H → A < w) ∧
    j*k+H*n = H*k + g*n + w ∧ (j = H → g = H ∧ w = 0)
  have he : ∀ j, ∃ g w, j ∈ T → R j g w := by
    intro j
    by_cases he : j = H
    · subst j
      exact ⟨H,0,fun _ => ⟨hh,by omega,by simp,by simp,by simp⟩⟩
    by_cases hs : j ∈ S
    · obtain ⟨g,w,hg,hw,ha,h⟩ := hpts j hs
      exact ⟨g,w,fun _ => ⟨hg,hw,fun _ => ha,h,by simp [he]⟩⟩
    exact ⟨0,0,fun h => False.elim (by simp [T,he,hs] at h)⟩
  choose f t h using he
  refine ⟨range (B+1) \ T,f,t,sdiff_subset,?_,by simp [ht],hh,
    ((h H ht).2.2.2.2 rfl).1,((h H ht).2.2.2.2 rfl).2,?_⟩
  · have := card_le_card (subset_insert H S)
    rw [card_sdiff_of_subset ht',card_range]
    have hc := card_le_card ht'
    rw [card_range] at hc
    unfold T at hc
    unfold T
    omega
  intro j hj hd
  have h1 := h j (by
    by_contra hn
    exact hd (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩))
  exact ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1⟩

theorem ibin {h q : ℕ} (hn : 0 < n) (hh : 0 < h) (hcov : n ≤ q*h) (v k : ℕ) :
    ∃ S : Finset ℕ, ∃ i₀ : ℕ, v < S.card ∧ i₀ ≤ v*q ∧
      ∀ i ∈ S, i ≤ v*q ∧ i₀*k%n ≤ i*k%n ∧ i*k%n < i₀*k%n + h := by
  let F (i : ℕ) := i*k%n/h
  have hf : ∀ i ∈ range (v*q+1), F i ∈ range q := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr ((Nat.mod_lt _ hn).trans_le hcov))
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (by simp [mul_comm] : (range q).card*v < (range (v*q+1)).card)
  let S := (range (v*q+1)).filter fun i => F i = y
  obtain ⟨i₀,h₀,hmin⟩ := exists_min_image S (fun i => i*k%n) (card_pos.mp (lt_of_le_of_lt v.zero_le hy))
  obtain ⟨h₀',h₀y⟩ := mem_filter.mp h₀
  refine ⟨S,i₀,hy,Nat.le_of_lt_succ (mem_range.mp h₀'),?_⟩
  intro i hi
  obtain ⟨hi',hiy⟩ := mem_filter.mp hi
  refine ⟨Nat.le_of_lt_succ (mem_range.mp hi'),hmin i hi,?_⟩
  have e₀ := Nat.div_add_mod (i₀*k%n) h
  have e := Nat.div_add_mod (i*k%n) h
  have := Nat.mod_lt (i*k%n) hh
  unfold F at h₀y hiy
  rw [h₀y] at e₀
  rw [hiy] at e
  omega


theorem shifted_grid {h q x y z w d : ℕ} (hkn : k < n) (hh : 0 < h)
    (hcov : n ≤ q*h) (hx : x ≤ 2*(v*q)) (hy : y ≤ 2*(v*q))
    (hz : z ≤ 2*(v*q)) (hw : w ≤ 2*(v*q))
    (he : x*k+w*n=y*k+z*n+d) (hd : A < d) (hd' : d ≤ A+h) :
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) A (A+2*h) D f t := by
  obtain ⟨S,i₀,hS,hi₀,hs⟩ := ibin (Nat.zero_lt_of_lt hkn) hh hcov v k
  let H := 3*(v*q)
  let J (i : ℕ) := H+x+i-(y+i₀)
  have hj (i : ℕ) : J i+(y+i₀) = H+x+i := Nat.sub_add_cancel (by unfold H; omega)
  have hsub : S.image J ⊆ range (6*(v*q)+1) := by
    intro j hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    have := (hs i hi).1
    apply mem_range.mpr
    unfold J H
    omega
  have hc : v < (S.image J).card := by
    rw [card_image_of_injOn]
    · exact hS
    intro a _ b _ h
    have := hj a
    have := hj b
    omega
  refine igrid_of_points hsub hc (by omega) ?_
  intro j hj'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
  obtain ⟨hie,hlo,hhi⟩ := hs i hi
  have h₀ : i₀*k/n ≤ v*q := Nat.div_le_of_le_mul
    (by rw [mul_comm n]; exact Nat.mul_le_mul hi₀ hkn.le)
  have h₁ : i*k/n ≤ v*q := Nat.div_le_of_le_mul
    (by rw [mul_comm n]; exact Nat.mul_le_mul hie hkn.le)
  let g := H+z+i*k/n-(w+i₀*k/n)
  let t := d+i*k%n-i₀*k%n
  have hlow : w+i₀*k/n ≤ H := (Nat.add_le_add hw h₀).trans (by unfold H; omega)
  have hhigh : H+z+i*k/n ≤ 6*(v*q) := (Nat.add_le_add (Nat.add_le_add_left hz H) h₁).trans (by unfold H; omega)
  have hg : g+(w+i₀*k/n) = H+z+i*k/n := Nat.sub_add_cancel (hlow.trans ((Nat.le_add_right H z).trans (Nat.le_add_right _ _)))
  have ht : t+i₀*k%n = d+i*k%n := Nat.sub_add_cancel (by omega)
  refine ⟨g,t,(Nat.sub_le _ _).trans hhigh,by omega,by omega,?_⟩
  change J i*k+H*n = H*k + g*n + t
  linear_combination k * (hj i) - n * hg - ht + he +
    Nat.div_add_mod (i₀*k) n - Nat.div_add_mod (i*k) n



theorem multiplied_grid {h q x y z w e : ℕ} (hkn : k < n) (hh : 0 < h)
    (hcov : n ≤ q*h) (hv : 0 < v) (hx : x ≤ q) (hy : y ≤ q)
    (hz : z ≤ q) (hw : w ≤ q) (he : x*k+w*n=y*k+z*n+e)
    (hlo : 16*q*L < e) (hhi : e < h) :
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  let A := 16*(v*q)*L
  let m := A/e+1
  have he' : 0 < e := by omega
  have hme : m ≤ v := (Nat.div_lt_iff_lt_mul he').mpr (by
    unfold A
    rw [show 16*(v*q)*L = v*(16*q*L) by ring]
    exact Nat.mul_lt_mul_of_pos_left hlo hv)
  have hmul (i : ℕ) (hi : i ≤ q) : m*i ≤ 2*(v*q) :=
    (Nat.mul_le_mul hme hi).trans (by omega)
  apply shifted_grid hkn hh hcov (hmul _ hx) (hmul _ hy) (hmul _ hz) (hmul _ hw) (d := m*e)
  · linear_combination m * he
  · change A < (A/e+1)*e
    rw [mul_comm]
    exact Nat.lt_mul_div_succ A he'
  · unfold m A
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hhi.le

theorem short_grid_or_related {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  have hn := hk.trans hkn
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hnL
    omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hn.trans_le hnq)
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hqL := Nat.le_mul_of_pos_right q hl
  have hqk : q < k := by nlinarith only [hek,hqL,hq]
  have hk3 : 3 ≤ k := by nlinarith only [hek,hqL,hq]
  by_cases hkh : k < h
  · right
    exact multiplied_grid hkn hh hnq hv (show 1 ≤ q from hq) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by simp) (by nlinarith only [hek,hqL,hq]) hkh
  obtain ⟨a,b,e,ha,haq,hb,hbq,he,hr⟩ := short_relation (le_of_not_gt hkh) hkn hh hnq
  by_cases hde : 16*q*L < e
  · right
    rcases hr with hr|hr
    · exact multiplied_grid hkn hh hnq hv haq (Nat.zero_le _) hbq (Nat.zero_le _)
        (by simpa using hr) hde he
    · exact multiplied_grid hkn hh hnq hv (Nat.zero_le _) haq (Nat.zero_le _) hbq
        (by simpa using hr) hde he
  have hub : 2^e*n^q < p := by
    apply lt_of_le_of_lt _ hlarge
    calc
      _ ≤ 2^e*(2^L)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL _)
      _ = 2^(e+L*q) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hde,hqL,hq])
  have hu : n^q < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e)).trans_lt hub
  have hka := (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haq)
  have hnb := Nat.pow_le_pow_right hn hbq
  have hpn' := (dvd_pow_self p hv.ne').trans hpn
  have hkp : k < p := hkn.trans ((Nat.le_self_pow hq.ne' _).trans_lt hu)
  left
  rcases hr with hr|hr
  · have h := (shift_mod (pow_congr hpk) (pow_congr hpn') hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul_left _ hnb).trans_lt hub)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (negative_shift_ne hk3 hkn hb (a := a) (e := 0) (by omega)
        (by simpa using h.symm)).elim
    exact ⟨⟨hk3,hkn,a,b,e,ha,hb,he',hr,h⟩,
      lift_shared hp hkp hk ha ((haq.trans hqk.le).trans_lt hkp) hpk hpn hr h⟩
  · exact (negative_shift_ne hk3 hkn hb hr
      ((shift_mod (pow_congr hpn') (pow_congr hpk) hr).eq_of_lt_of_lt
        (hnb.trans_lt hu) ((Nat.mul_le_mul_left _ hka).trans_lt hub))).elim



theorem lifted_power_bound {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨ p^v ≤ 2^(4*h) := by
  rcases short_grid_or_related hnL hk hkn hp hv hq hnq hlarge hpk hpn with he|⟨D,f,t,hg⟩
  · exact Or.inl he
  right
  have hlo : 2^(80*(v*q)*L) < p^v := by
    rw [show 80*(v*q)*L = (80*q*L)*v by ring,pow_mul]
    exact Nat.pow_lt_pow_left hlarge hv.ne'
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hl : 2 ≤ L := by
    by_contra! he
    have h := hnL.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 1))
    norm_num at h
    have : k = 1 := by omega
    rw [this] at hpk
    norm_num at hpk
    exact hp.ne_one hpk
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hsmall := Nat.le_of_dvd (by decide : 0 < 2) hd
    have : 0 < 80*q*L := by positivity
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 80*q*L from this)
    omega)
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hu : p^v ≤ 2^(40*(v*q)*L+2*h) :=
    (hg.bound hcp hpk hpn (by nlinarith only [hbn,hel]) hk hkn hnL
      (by nlinarith only [hel])).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hu)
  exact hu.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hh]))

end PrimeCollision

namespace PrimeCollision
namespace ZeroGrid

open Polynomial Finset
open scoped Polynomial.Bivariate
noncomputable section

def degX (f : ℚ[X][Y]) := (Bivariate.swap f).natDegree

theorem coeff_swap (f : ℚ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp [coeff_monomial, *]

theorem degX_coeff (f : ℚ[X][Y]) (j : ℕ) : (f.coeff j).natDegree ≤ degX f := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

theorem degX_mul {f g : ℚ[X][Y]} (hf : f ≠ 0) (hg : g ≠ 0) :
    degX (f*g) = degX f + degX g := by
  unfold degX
  rw [map_mul,natDegree_mul (by simpa using hf) (by simpa using hg)]

def translate (a b : ℚ) (f : ℚ[X][Y]) : ℚ[X][Y] :=
  (f.map (taylorAlgHom a).toRingHom).comp (C (C b)*Y)

theorem translate_coeff (a b : ℚ) (f : ℚ[X][Y]) (j : ℕ) :
    (translate a b f).coeff j = taylor a (f.coeff j) * C b ^ j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold translate at *
    rw [Polynomial.map_add,add_comp,coeff_add,hf,hg,coeff_add,map_add,add_mul]
  | monomial m c =>
    unfold translate
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      mul_comp,C_comp,pow_comp,X_comp,mul_pow,← mul_assoc,← C_pow,← C_mul,coeff_C_mul_X_pow]
    by_cases he : m = j
    · subst m
      simp
    · simp [Ne.symm he]

theorem translate_eval (a b x y : ℚ) (f : ℚ[X][Y]) :
    (translate a b f).evalEval x y = f.evalEval (x+a) (b*y) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold translate at *
    rw [Polynomial.map_add,add_comp,evalEval_add,hf,hg,evalEval_add]
  | monomial m c =>
    unfold translate
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      mul_comp,C_comp,pow_comp,X_comp]
    simp [evalEval_C,taylor_eval]


theorem deg_translate (a b : ℚ) (f : ℚ[X][Y]) :
    (translate a b f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [translate_coeff,coeff_eq_zero_of_natDegree_lt hj,map_zero,zero_mul]

theorem deg_trans_coeff (a b : ℚ) (f : ℚ[X][Y]) (j : ℕ) :
    ((translate a b f).coeff j).natDegree ≤ degX f := by
  rw [translate_coeff,← C_pow]
  apply natDegree_mul_le.trans
  rw [natDegree_taylor,natDegree_C,add_zero]
  exact degX_coeff f _

theorem sylvester_bound (a b : ℚ) (f : ℚ[X][Y]) :
    (resultant f (translate a b f)).natDegree ≤ 2 * degX f * f.natDegree := by
  let g := translate a b f
  have hentry : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ degX f := by
    intro i j
    induction j using Fin.addCases
    · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact deg_trans_coeff _ _ _ _
      · simp
    · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact degX_coeff _ _
      · simp
  rw [resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun i _ => hentry (σ i) i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (degX f) (deg_translate a b f)]


theorem translate_not_dvd {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1)
    {f : ℚ[X][Y]} {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
    ¬ f ∣ translate a b f := by
  have hn : f ≠ 0 := by intro e; simp [e] at hi
  have hne : translate a b f ≠ 0 := by
    intro e
    have he := congrArg (fun p : ℚ[X][Y] => p.coeff i) e
    simp only [translate_coeff,coeff_zero] at he
    exact (mul_ne_zero (by simpa using hi) (pow_ne_zero _ (by simpa using hb.ne'))) he
  rintro ⟨g,hg⟩
  have hg' : g ≠ 0 := by intro e; simp [e] at hg; contradiction
  have hdeg := deg_translate a b f
  rw [hg,natDegree_mul hn hg'] at hdeg
  have hgc := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  have he (r : ℕ) (hr : f.coeff r ≠ 0) : b^r = (g.coeff 0).leadingCoeff := by
    have he := translate_coeff a b f r
    rw [hg,hgc,coeff_mul_C] at he
    have hh := congrArg leadingCoeff he
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_pow,leadingCoeff_C] at hh
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hr) hh.symm
  exact hij (pow_right_injective₀ hb hb1 ((he i hi).trans (he j hj).symm))

theorem resultant_nonzero {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1)
    {f : ℚ[X][Y]} (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
    resultant f (translate a b f) ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ := algebraMap ℚ[X] K
  have hφ := IsFractionRing.injective ℚ[X] K
  have hp := hf.isPrimitive hdeg
  have hir : Irreducible (f.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hnd := translate_not_dvd a hb hb1 hi hj hij
  have hc : IsCoprime (f.map φ) ((translate a b f).map φ) :=
    hir.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hnd)
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])


theorem resultant_root {x y a b : ℚ} {f : ℚ[X][Y]} (hdeg : f.natDegree ≠ 0)
    (hf : f.evalEval x y = 0) (hg : f.evalEval (x+a) (b*y) = 0) :
    (resultant f (translate a b f)).IsRoot x := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f (translate a b f)
    le_rfl le_rfl (Or.inl hdeg)
  have h := congrArg (evalEval x y) he
  rw [evalEval_add,evalEval_mul,evalEval_mul,translate_eval,hf,hg,evalEval_C,zero_mul,
    zero_mul,zero_add] at h
  exact h.symm

def square (m : ℕ) := range m ×ˢ range m
def xx (n : ℕ) (i : ℕ × ℕ) : ℕ := i.1 + i.2*n
def yy (n : ℕ) (i : ℕ × ℕ) : ℕ := 2^i.1 * n^i.2
def diff (m : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (u.2.1+m-u.1.1,u.2.2+m-u.1.2)
def zeros (n m : ℕ) (f : ℚ[X][Y]) : Finset (ℕ × ℕ) :=
  (square m).filter fun i => f.evalEval (xx n i : ℚ) (yy n i : ℚ) = 0

variable {n m q : ℕ} {i j : ℕ × ℕ} {f : ℚ[X][Y]}

theorem mem_square : i ∈ square m ↔ i.1 < m ∧ i.2 < m := by simp [square]

theorem xx_inj (hm : m ≤ n) (hi : i ∈ square m) (hj : j ∈ square m)
    (he : xx n i = xx n j) : i = j := by
  have hi' := (mem_square.mp hi).1
  have hj' := (mem_square.mp hj).1
  have hn : 0 < n := by omega
  have e := congrArg (· % n) he
  unfold xx at *
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (hi'.trans_le hm),Nat.mod_eq_of_lt (hj'.trans_le hm)] at e
  rw [e] at he
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel he))

theorem yy_pos (hn : 0 < n) (i : ℕ × ℕ) : 0 < yy n i := by unfold yy; positivity

theorem yy_le_aux (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (he : yy n i = yy n j) : i.2 ≤ j.2 := by
  by_contra! h
  have hdv : q ∣ n^(i.2-j.2) := hd.trans (dvd_pow_self _ (by omega))
  unfold yy at he
  rw [← Nat.sub_add_cancel h.le,pow_add,← mul_assoc] at he
  have hh := Nat.eq_of_mul_eq_mul_right (pow_pos hn j.2) he
  exact hq2 (hq.dvd_of_dvd_pow (hh ▸ dvd_mul_of_dvd_right hdv _ : q ∣ 2^j.1))

theorem yy_inj (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (he : yy n i = yy n j) : i = j := by
  have h := le_antisymm (yy_le_aux hn hq hd hq2 he) (yy_le_aux hn hq hd hq2 he.symm)
  unfold yy at he
  rw [h] at he
  exact Prod.ext (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right (pow_pos hn _) he)) h

theorem diff_eq {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u.1 ∈ square m) (hv : v.1 ∈ square m)
    (he : diff m u = diff m v) : u.2 + v.1 = v.2 + u.1 := by
  rw [mem_square] at hu hv
  simp only [diff,Prod.mk.injEq] at he
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega


theorem xx_add (i j : ℕ × ℕ) (n : ℕ) : xx n (i+j) = xx n i + xx n j := by
  simp only [xx,Prod.fst_add,Prod.snd_add]
  ring

theorem yy_add (i j : ℕ × ℕ) (n : ℕ) : yy n (i+j) = yy n i * yy n j := by
  simp only [yy,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem diff_coords {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hn : 0 < n)
    (hu : u.1 ∈ square m) (hv : v.1 ∈ square m) (he : diff m u = diff m v) :
    (xx n v.1 : ℚ) + ((xx n u.2 : ℚ) - xx n u.1) = xx n v.2 ∧
    (yy n u.2 : ℚ) / yy n u.1 * yy n v.1 = yy n v.2 := by
  have hx := congrArg (xx n) (diff_eq hu hv he)
  have hy := congrArg (yy n) (diff_eq hu hv he)
  rw [xx_add,xx_add] at hx
  rw [yy_add,yy_add] at hy
  constructor
  · have : (xx n u.2 : ℚ) + xx n v.1 = xx n v.2 + (xx n u.1 : ℚ) := by exact_mod_cast hx
    linarith only [this]
  · rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (yy_pos hn u.1).ne')]
    exact_mod_cast hy

theorem fiber_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
    ((zeros n m f).offDiag.filter fun u => diff m u = c).card ≤ 2 * degX f * f.natDegree := by
  let F := (zeros n m f).offDiag.filter fun u => diff m u = c
  have hF (u) (hu : u ∈ F) : u.1 ∈ square m ∧ u.2 ∈ square m ∧ u.1 ≠ u.2 ∧ diff m u = c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃,hc⟩
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with h|⟨u,hu⟩
  · simp [h]
  let a := (xx n u.2 : ℚ) - xx n u.1
  let b := (yy n u.2 : ℚ) / yy n u.1
  have hb : 0 < b := div_pos (by exact_mod_cast yy_pos hn _) (by exact_mod_cast yy_pos hn _)
  have hb1 : b ≠ 1 := by
    intro he
    have he1 := (div_eq_one_iff_eq (by exact_mod_cast (yy_pos hn u.1).ne')).mp he
    exact (hF u hu).2.2.1 (yy_inj hn hq hd hq2 (by exact_mod_cast he1.symm))
  let R := resultant f (translate a b f)
  have hR : R ≠ 0 := resultant_nonzero a hb hb1 hf hdeg hr hs hrs
  refine le_trans ?_ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans (sylvester_bound a b f)))
  apply card_le_card_of_injOn (fun v => (xx n v.1 : ℚ))
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    obtain ⟨he₁,he₂⟩ := diff_coords hn (hF u hu).1 (hF v hv).1
      ((hF u hu).2.2.2.trans (hF v hv).2.2.2.symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hR).mpr
    apply resultant_root hdeg (mem_filter.mp h₁).2
    unfold a b
    rw [he₁,he₂]
    exact (mem_filter.mp h₂).2
  intro v hv w hw he
  have he' : v.1 = w.1 := xx_inj hm (hF v hv).1 (hF w hw).1 (Nat.cast_injective (R := ℚ) he)
  have hsum := diff_eq (hF v hv).1 (hF w hw).1 ((hF v hv).2.2.2.trans (hF w hw).2.2.2.symm)
  rw [he'] at hsum
  exact Prod.ext he' (add_right_cancel hsum)


theorem pair_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (zeros n m f).card * (zeros n m f).card - (zeros n m f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (zeros n m f).offDiag, diff m u ∈ square (2*m) := by
    intro u hu
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hu
    have := mem_square.mp (mem_filter.mp h₂).1
    apply mem_square.mpr
    unfold diff
    constructor <;> dsimp <;> omega
  have h := card_le_mul_card_image_of_maps_to hm' _ (fun c _ => fiber_bound hn hm hq hd hq2
    hf hdeg hr hs hrs c)
  rw [offDiag_card, square,card_product,card_range] at h
  exact h.trans_eq (by ring)

theorem single_bound (hn : 0 < n) (hm : m ≤ n) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree) :
    (zeros n m f).card ≤ degX f := by
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have he : f = C (f.coeff f.natDegree)*Y^f.natDegree := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · exact by_contra fun hj => ‹j ≠ f.natDegree› (h j hj)
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff f.natDegree).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn (fun i => (xx n i : ℚ))
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [he,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X] at hi'
    exact Multiset.mem_toFinset.mpr ((mem_roots hlead).mpr
      ((mul_eq_zero.mp hi').resolve_right (pow_ne_zero _ (by exact_mod_cast (yy_pos hn i).ne'))))
  intro i hi j hj heq
  exact xx_inj hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.cast_injective (R := ℚ) heq)

theorem pair_arithmetic {z A B R : ℕ} (hb : 0 < B) (hp : z*z-z ≤ 8*m*m*A*B) (hr : 0 < R) :
    R*z ≤ (2*m+R)*(A+R^2*B) := by
  have hz : (z-1)^2 ≤ 8*m*m*A*B := by
    rcases z with _|z
    · simp
    rw [Nat.succ_sub_one]
    exact le_trans (show z^2 ≤ z.succ*z.succ-z.succ by
      rw [Nat.le_sub_iff_add_le (Nat.le_mul_of_pos_left _ (by omega))]
      nlinarith) hp
  have he : R*(z-1) ≤ 2*m*(A+R^2*B) := by
    apply le_of_not_gt
    intro h
    apply (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (R^2) hz).trans (by
      nlinarith only [Nat.zero_le ((2*m*A)^2),Nat.zero_le ((2*m*R^2*B)^2)])
  have hu : R ≤ R*(A+R^2*B) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [add_mul]
  exact le_trans (show R*z ≤ R*(z-1)+R by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))
    (Nat.add_le_add he hu)

theorem irreducible_zeros (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(zeros n m f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) ((single_bound hn hm hf.ne_zero h).trans (by omega))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hj)
    omega
  exact pair_arithmetic hdeg (pair_bound hn hm hq hd hq2 hf hdeg.ne' hj
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem zero_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(zeros n m f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : zeros n m x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (xx n i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : zeros n m (p*a) ⊆ zeros n m p ∪ zeros n m a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    have h₁ := irreducible_zeros hn hm hq hd hq2 hp.irreducible hr
    have h₂ := ih ha
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem grid_nonzero (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ square m, f.evalEval (xx n i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : zeros n m f = square m := filter_true_of_mem h
  have hu := zero_bound hn hm hq hd hq2 hr f hf
  rw [he,square,card_product,card_range] at hu
  exact hbig.not_ge hu



end
end ZeroGrid
end PrimeCollision

namespace PrimeCollision.ZeroGrid
open Finset

def delta (d : ℕ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | r+1, f => delta d r (fun x => f (x+d) - f x)

theorem delta_add (d r : ℕ) (f g : ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => f y + g y) x = delta d r f x + delta d r g x := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,delta,← ih]
    congr 2
    funext i
    ring

theorem delta_mul (d r : ℕ) (c : ℤ) (f : ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => c*f y) x = c*delta d r f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,← ih]
    simp only [mul_sub]

theorem delta_sum {ι : Type} (d r : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, delta d r (f i) x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [delta, ← sum_sub_distrib]
    exact ih (fun i y => f i (y+d)-f i y)

theorem delta_all {d r : ℕ} {M : ℤ} (hd : 0 < d) (f : ℕ → ℤ)
    (h : ∀ x, M ∣ delta d r f x) (hi : ∀ x < d*r, M ∣ f x) :
    ∀ x, M ∣ f x := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih =>
    have he : ∀ x, M ∣ f (x+d)-f x := by
      apply ih (fun x => f (x+d)-f x) h
      intro x hx
      rw [Nat.mul_succ] at hi
      exact dvd_sub (hi _ (by omega)) (hi _ (by omega))
    intro x
    induction x using Nat.strong_induction_on with
    | h x hx =>
      by_cases hxd : x < d
      · exact hi x (hxd.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
      have hh := he (x-d)
      rw [Nat.sub_add_cancel (by omega)] at hh
      exact (dvd_sub_left (hx (x-d) (by omega))).mp hh

def basisSeq (a b x : ℕ) : ℤ := (x:ℤ)^a * 2^(x*b)

theorem basis_step (a b d x : ℕ) :
    basisSeq a b (x+d) - basisSeq a b x =
      ((2:ℤ)^(d*b)-1)*basisSeq a b x +
        ∑ i ∈ range a, ((d:ℤ)^(a-i)*(a.choose i:ℤ)*2^(d*b))*basisSeq i b x := by
  unfold basisSeq
  rw [Nat.add_mul,pow_add,Int.natCast_add,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,Nat.choose_self,Int.natCast_one,mul_one]
  rw [add_mul,sum_mul]
  have he : ∑ i ∈ range a, (x:ℤ)^i * (d:ℤ)^(a-i) * (a.choose i:ℤ) * (2^(x*b)*2^(d*b)) =
      ∑ i ∈ range a, ((d:ℤ)^(a-i)*(a.choose i:ℤ)*2^(d*b))*((x:ℤ)^i*2^(x*b)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  ring


theorem delta_dvd {p d : ℕ} (hd : (p:ℤ) ∣ 2^d-1)
    (a b w r : ℕ) (hr : a+w ≤ r) (x : ℕ) :
    (p:ℤ)^w ∣ delta d r (basisSeq a b) x := by
  induction r generalizing w a with
  | zero =>
    rw [show w = 0 by omega,pow_zero]
    exact one_dvd _
  | succ r ih =>
    rcases w with _|w
    · simp
    have hpow : (p:ℤ) ∣ 2^(d*b)-1 := by
      rw [pow_mul]
      exact hd.trans (sub_one_dvd_pow_sub_one _ _)
    rw [delta]
    simp_rw [basis_step]
    rw [delta_add,delta_mul,delta_sum]
    apply dvd_add
    · rw [pow_succ']
      exact mul_dvd_mul hpow (ih a w (by omega))
    apply dvd_sum
    intro i hi
    have := mem_range.mp hi
    rw [delta_mul]
    exact dvd_mul_of_dvd_right (ih i (w+1) (by omega)) _

abbrev Coef (T S : ℕ) := Fin T × Fin S → ℤ

def polyVal {T S : ℕ} (c : Coef T S) (x y : ℕ) : ℤ :=
  ∑ i, c i * ((x:ℤ)^(i.1.val) * (y:ℤ)^(i.2.val))

theorem poly_exp {T S : ℕ} (c : Coef T S) (x : ℕ) :
    polyVal c x (2^x) = ∑ i, c i * basisSeq i.1.val i.2.val x := by
  simp [polyVal,basisSeq,pow_mul]

theorem poly_all {T S p w d : ℕ} (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d) (c : Coef T S)
    (hi : ∀ x < d*(T+w), (p:ℤ)^w ∣ polyVal c x (2^x)) :
    ∀ x, (p:ℤ)^w ∣ polyVal c x (2^x) := by
  refine delta_all hd' (fun x => polyVal c x (2^x)) ?_ hi
  intro x
  simp_rw [poly_exp]
  rw [delta_sum]
  apply dvd_sum
  intro i _
  rw [delta_mul]
  exact dvd_mul_of_dvd_right (delta_dvd hd _ _ w _ (Nat.add_le_add_right i.1.isLt.le _) x) _



theorem poly_sub {T S : ℕ} (a b : Coef T S) (x y : ℕ) :
    polyVal (a-b) x y = polyVal a x y - polyVal b x y := by
  simp [polyVal,sub_mul,sum_sub_distrib]

theorem poly_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1)
    (hd' : 0 < d) (hcard : (p^w)^(d*(T+w)) < Z^(T*S)) :
    ∃ c : Coef T S, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ Z) ∧
      ∀ x, (p:ℤ)^w ∣ polyVal c x (2^x) := by
  have : NeZero (p^w) := ⟨(pow_pos hp _).ne'⟩
  let liftC (a : Fin T × Fin S → Fin Z) : Coef T S := fun i => ((a i).val:ℤ)
  let F (a : Fin T × Fin S → Fin Z) (i : Fin (d*(T+w))) : ZMod (p^w) :=
    (polyVal (liftC a) i.val (2^i.val) : ℤ)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod]
    exact hcard)
  refine ⟨liftC a - liftC b,?_,?_,poly_all hd hd' _ ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) i)
  · intro i
    simp only [Pi.sub_apply,liftC]
    omega
  intro x hx
  rw [poly_sub,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun he ⟨x,hx⟩

theorem poly_bound {T S x y Z X Y : ℕ} {c : Coef T S}
    (hc : ∀ i, (c i).natAbs ≤ Z) (hx : x ≤ X) (hy : y ≤ Y) (hx' : 0 < X) (hy' : 0 < Y) :
    (polyVal c x y).natAbs ≤ T*S*(Z*(X^T * Y^S)) := by
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Z*(X^T*Y^S)) ?_).trans_eq ?_)
  · intro i _
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hc _) (Nat.mul_le_mul
      ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hx' i.1.isLt.le))
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hy' i.2.isLt.le)))
  · simp

theorem poly_mod {T S M x y z : ℕ} (c : Coef T S) (h : y ≡ z [MOD M]) :
    polyVal c x y ≡ polyVal c x z [ZMOD (M:ℤ)] := by
  apply Int.ModEq.sum
  intro i _
  exact (((Int.natCast_modEq_iff.mpr h).pow _).mul_left _).mul_left _



end PrimeCollision.ZeroGrid

namespace PrimeCollision.ZeroGrid
open Polynomial Finset
open scoped Polynomial.Bivariate
noncomputable section

variable {T S p n m w d Z R : ℕ}

def bpoly (c : Coef T S) : ℚ[X][Y] :=
  ∑ i, monomial i.2.val (monomial i.1.val (c i : ℚ))

theorem bcoeff (c : Coef T S) (j : Fin T × Fin S) :
    ((bpoly c).coeff j.2.val).coeff j.1.val = (c j : ℚ) := by
  unfold bpoly
  rw [finsetSum_coeff,finsetSum_coeff]
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_monomial]
    split
    next he =>
      have hne : i.1.val ≠ j.1.val := fun h => hij (Prod.ext (Fin.ext h) (Fin.ext he))
      rw [coeff_monomial,if_neg hne]
    next => simp
  · simp

theorem bpoly_nonzero {c : Coef T S} (hc : c ≠ 0) : bpoly c ≠ 0 := by
  intro h
  apply hc
  funext j
  have := bcoeff c j
  simp [h] at this
  change c j = 0
  exact_mod_cast this.symm

theorem bpoly_X (c : Coef T S) : degX (bpoly c) ≤ T := by
  unfold degX bpoly
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [Bivariate.swap_monomial_monomial]
  exact (natDegree_monomial_le _).trans i.1.isLt.le

theorem bpoly_Y (c : Coef T S) : (bpoly c).natDegree ≤ S := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans i.2.isLt.le

theorem bpoly_eval (c : Coef T S) (x y : ℕ) :
    (bpoly c).evalEval (x:ℚ) (y:ℚ) = (polyVal c x y : ℚ) := by
  unfold bpoly polyVal
  rw [evalEval_finsetSum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,evalEval_mul,evalEval_C,eval_monomial,evalEval_pow,evalEval_X]
  push_cast
  ring


theorem grid_congr (h : p^w ∣ 2^n-n) (i : ℕ × ℕ) :
    yy n i ≡ 2^(xx n i) [MOD p^w] := by
  have he := (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h
  unfold xx yy
  rw [pow_add,mul_comm i.2,pow_mul]
  exact (he.pow _).mul_left _

theorem grid_upper (hn : 0 < n) (hm : m ≤ n) {i : ℕ × ℕ} (hi : i ∈ square m) :
    xx n i ≤ n^2 ∧ yy n i ≤ 2^m*n^m := by
  obtain ⟨h1,h2⟩ := mem_square.mp hi
  unfold xx yy
  constructor
  · calc
      _ ≤ n + i.2 * n := Nat.add_le_add_right (h1.le.trans hm) _
      _ = (i.2 + 1) * n := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (h2.trans_le hm)
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1.le)
      (Nat.pow_le_pow_right hn h2.le)

theorem grid_modulus_bound {q : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2) (hr : 0 < R)
    (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hcard : (p^w)^(d*(T+w)) < Z^(T*S))
    (hbig : (2*m+R)*(T + R^2*S) < R*(m*m)) (h : p^w ∣ 2^n-n) :
    p^w ≤ T*S*(Z*((n^2)^T * (2^m*n^m)^S)) := by
  obtain ⟨c,hc,hsize,he⟩ := poly_exists hp hd hd' hcard
  obtain ⟨i,hi,hi'⟩ := grid_nonzero hn hm hq hqn hq2 hr (bpoly_nonzero hc)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X c)
      (Nat.mul_le_mul_left _ (bpoly_Y c)))).trans_lt hbig)
  rw [bpoly_eval] at hi'
  have hne : polyVal c (xx n i) (yy n i) ≠ 0 := fun h0 => hi' (by rw [h0,Int.cast_zero])
  have hv := he (xx n i)
  rw [← Int.natCast_pow] at hv
  have hdv := Int.modEq_zero_iff_dvd.mp ((poly_mod (x := xx n i) c (grid_congr h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hv))
  have hdv' := Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.natAbs_natCast] at hdv'
  obtain ⟨hx,hy⟩ := grid_upper hn hm hi
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdv').trans
    (poly_bound hsize hx hy (by positivity) (by positivity))



theorem square_parameters {L : ℕ} (hs : S = 40*d*L) (hs' : 0 < S)
    (hl : 0 < L) (hr : R = 6*S) (ht : T = R^2*S) (hm : m = R^2)
    (hwt : w ≤ 16*L*T) :
    (2*m+R)*(T+R^2*S) < R*(m*m) ∧ w*(d*(T+w)) < (w/2+1)*(T*S) := by
  have ht' : 0 < T := by rw [ht,hr]; positivity
  constructor
  · rw [hm,ht,hr]
    have hp : 0 < (S:ℕ)^4 := by positivity
    nlinarith only [hp,Nat.mul_le_mul_left (S^4) (show 1 ≤ S from hs')]
  calc
    w*(d*(T+w)) ≤ (w/2+1)*2*(d*(T+w)) := Nat.mul_le_mul_right _ (by omega)
    _ < (w/2+1)*(T*S) := by
      rw [mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      have hd' : 0 < d := by by_contra! he; simp [hs,Nat.eq_zero_of_le_zero he] at hs'
      rw [hs]
      nlinarith only [Nat.mul_le_mul_left d hwt,Nat.mul_le_mul_left (d*T) hl,
        (show 0 < d*T by positivity)]

theorem square_size {L : ℕ} (hl : 0 < L) (hl' : n ≤ 2^L) (hs : 0 < S)
    (hm : 0 < m) (ht : T = m*S) :
    T*S*(Z*((n^2)^T * (2^m*n^m)^S)) ≤ Z*2^(6*L*T) := by
  have ht' : 0 < T := by rw [ht]; positivity
  have h1 : T*S ≤ 2^(2*L*T) := by
    have hs' : S ≤ T := by rw [ht]; exact Nat.le_mul_of_pos_left _ hm
    apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self.le : T ≤ 2^T)
      (Nat.lt_two_pow_self.le : S ≤ 2^S))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hs',Nat.le_mul_of_pos_left T hl])
  have h2 : (n^2)^T ≤ 2^(2*L*T) := by
    rw [pow_mul 2 (2*L),mul_comm 2 L,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hl' _) _
  have h3 : (2^m*n^m)^S ≤ 2^(2*L*T) := by
    rw [ht,← mul_assoc,pow_mul 2 (2*L*m),pow_mul 2 (2*L),mul_comm 2 L,pow_mul,sq,mul_pow (2^L) (2^L)]
    have hu : 2 ≤ 2^L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L from hl)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_left hl' _)) _
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))).trans_eq ?_
  rw [show 6*L*T = 2*L*T + (2*L*T + 2*L*T) by ring, pow_add, pow_add]
  ring



theorem square_cancel {L : ℕ} (hp : p ≤ 2^L) (hl : 0 < L) (ht : 0 < T)
    (hh : p^w ≤ p^(w/2+1)*2^(6*L*T)) (hp' : 0 < p) : p^w < 2^(16*L*T) := by
  have hleft := Nat.pow_le_pow_left hh 2
  rw [sq (p^w),mul_pow,← pow_mul,← pow_mul] at hleft
  have he : p^((w/2+1)*2) ≤ p^w * 2^(2*L) := by
    rw [mul_comm 2 L,pow_mul 2 L]
    exact (Nat.pow_le_pow_right hp' (by omega : (w/2+1)*2 ≤ w+2)).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2))
  apply Nat.lt_of_mul_lt_mul_left (a := p^w)
  apply lt_of_le_of_lt (hleft.trans (Nat.mul_le_mul_right _ he))
  rw [mul_assoc,← pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith only [hl,Nat.le_mul_of_pos_right L ht])



theorem short_period_bound {q v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hp : 2 ≤ p) (hpn : p ≤ n) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*d^3*L^4) := by
  let S := 40*d*L
  let R := 6*S
  let m := R^2
  let T := m*S
  let w := min v (16*L*T)
  have hs : 0 < S := by unfold S; positivity
  have hr : 0 < R := by unfold R; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 < T := by unfold T; positivity
  have hp' : 0 < p := by omega
  rw [show 36864000*d^3*L^4 = 16*L*T by unfold T m R S; ring]
  by_cases hmn : m ≤ n
  · obtain ⟨hbig,hsmall⟩ := square_parameters (d := d) (T := T) (R := R) (m := m)
      rfl hs hl rfl rfl rfl (show w ≤ 16*L*T from min_le_right _ _)
    have hc : (p^w)^(d*(T+w)) < (p^(w/2+1))^(T*S) := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right hp hsmall
    have hh := grid_modulus_bound hn hmn hq hqn hq2 hr hp' hd hd' hc hbig
      ((pow_dvd_pow _ (min_le_left v (16*L*T))).trans h)
    have hw := square_cancel (hpn.trans hnL) hl ht (hh.trans
      (square_size hl hnL hs hm rfl)) hp'
    have hw' : w < 16*L*T := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp w).trans_lt hw)
    have hwe : w = v := by unfold w at *; omega
    rwa [hwe] at hw
  · have hu : n < 16*L*T := (lt_of_not_ge hmn).trans_le ((Nat.le_mul_of_pos_right m hs).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
    exact ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h).trans
      (Nat.sub_le _ _)).trans_lt (Nat.pow_lt_pow_right (by decide) hu)



theorem power_of_two_case {j v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2^d-1) (hd' : 0 < d) (hn : n = 2^j) (h : p^v ∣ 2^n-n) :
    p^v ≤ (2^d-1)*(n-j) := by
  have hnj : j < n := hn.symm ▸ Nat.lt_two_pow_self
  have he : 2^n-n = 2^j*(2^(n-j)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hnj.le,← hn]
  have hnp : ¬ p ∣ 2 := fun e => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp e).symm
  rw [he] at h
  have hh := (((hp.coprime_iff_not_dvd.mpr hnp).pow_left v).pow_right j).dvd_of_dvd_mul_left h
  have h1 : p^v ∣ (2^d)^(n-j)-1^(n-j) := by
    rw [one_pow,← pow_mul,mul_comm d,pow_mul]
    exact hh.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have : Fact p.Prime := ⟨hp⟩
  have hx : 1 < 2^d := Nat.one_lt_two_pow hd'.ne'
  have hnj' := (Nat.sub_pos_of_lt hnj).ne'
  have hu := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hx hnj')).ne').mp h1
  rw [padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hx hd (fun h => hnp (hp.dvd_of_dvd_pow h))
    hnj'] at hu
  apply (Nat.pow_le_pow_right hp.pos hu).trans
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) pow_padicValNat_dvd)
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hnj) pow_padicValNat_dvd)

theorem period_bound {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2^d-1)
    (hd' : 0 < d) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*d^3*L^4) := by
  by_cases hn' : ∃ j : ℕ, n = 2^j
  · obtain ⟨j,hj⟩ := hn'
    have hdl : d + L < 36864000*d^3*L^4 := by
      have hu : d*L ≤ d^3*L^4 := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
        (Nat.le_self_pow (by decide) _)
      have hv := Nat.le_mul_of_pos_left L hd'
      have hw := Nat.le_mul_of_pos_right d hl
      rw [mul_assoc]
      omega
    apply lt_of_le_of_lt (power_of_two_case hp hp2 hd hd' hj h)
    exact (Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hnL)).trans_lt
      (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) hdl)
  have hw : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ∣ 2 := by
    by_contra! hh
    refine hn' ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hh q hq hd)).symm
  obtain ⟨q,hq,hqn,hq2⟩ := hw
  apply short_period_bound hn hl hnL hq hqn hq2 hp.two_le hpn _ hd' h
  have h' := Int.natCast_dvd_natCast.mpr hd
  rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide)),Int.natCast_pow,Int.natCast_one] at h'
  exact h'



theorem odd_prime_bound {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*(p-1)^3*L^4) := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm
  exact period_bound hn hl hnL hp hp2 hpn
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he) (Nat.sub_pos_of_lt hp.one_lt) h

end
end PrimeCollision.ZeroGrid

namespace PrimeCollision.ZeroGrid

open Finset Polynomial
open scoped Polynomial.Bivariate
noncomputable section

variable {n d A J m q : ℕ} {i j : ℕ × ℕ} {f : ℚ[X][Y]}

def lattice (n d A J : ℕ) : Finset (ℕ × ℕ) :=
  ((range (A*d)) ×ˢ range J).filter fun i => d ∣ xx n i

theorem lat_mem : i ∈ lattice n d A J ↔ i.1 < A*d ∧ i.2 < J ∧ d ∣ xx n i := by
  simp [lattice,and_assoc]

theorem lat_sub (ha : A*d ≤ n) (hj : J ≤ n) : lattice n d A J ⊆ square n := by
  intro i hi
  obtain ⟨h1,h2,_⟩ := lat_mem.mp hi
  exact mem_square.mpr ⟨h1.trans_le ha,h2.trans_le hj⟩

theorem lat_card (hd : 0 < d) : A*J ≤ (lattice n d A J).card := by
  let r (j : ℕ) := (d-j*n%d)%d
  have hr (j : ℕ) : r j < d := Nat.mod_lt _ hd
  have hr' (j : ℕ) : d ∣ r j + j*n := by
    apply Nat.dvd_of_mod_eq_zero
    unfold r
    rw [Nat.mod_add_mod,← Nat.add_mod_mod]
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hd).le,Nat.mod_self]
  let F (i : ℕ × ℕ) := (r i.2+d*i.1,i.2)
  have h : (range A ×ˢ range J).card ≤ (lattice n d A J).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_product.mp hi
      apply lat_mem.mpr
      dsimp [F,xx]
      refine ⟨?_,mem_range.mp hj,?_⟩
      · have he := Nat.mul_le_mul_left d (show i.1+1 ≤ A from mem_range.mp hi)
        rw [Nat.mul_succ,mul_comm d A] at he
        have := hr i.2
        omega
      · rw [add_right_comm]
        exact dvd_add (hr' _) (dvd_mul_right _ _)
    intro i _ j _ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h,hj⟩ := h
    rw [hj] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)) hj
  simpa using h

def deltas (n d A J : ℕ) := (lattice n d A J).offDiag.image (diff n)

theorem delta_props (ha : A*d ≤ n) (hj : J ≤ n) (hi : i ∈ deltas n d A J) :
    n < i.1+A*d ∧ i.1 < n+A*d ∧ n < i.2+J ∧ i.2 < n+J ∧
    xx n i ≡ xx n (n,n) [MOD d] := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hu
  obtain ⟨h1a,h1b,h1c⟩ := lat_mem.mp h1
  obtain ⟨h2a,h2b,h2c⟩ := lat_mem.mp h2
  refine ⟨by simp only [diff]; omega,by simp only [diff]; omega,
    by simp only [diff]; omega,by simp only [diff]; omega,?_⟩
  have e : diff n u + u.1 = (n,n) + u.2 := by
    ext <;> simp only [diff,Prod.fst_add,Prod.snd_add] <;> omega
  have he := congrArg (xx n) e
  rw [xx_add,xx_add] at he
  have h := congrArg (· % d) he
  rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h1c,add_zero,Nat.mod_mod,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd h2c,add_zero,Nat.mod_mod] at h



theorem deltas_card (ha : A*d ≤ n) (hj : J ≤ n) (hd : 0 < d) :
    (deltas n d A J).card ≤ 4*(A*J) := by
  let F (i : ℕ × ℕ) := ((i.1+A*d-n)/d,i.2+J-n)
  have h : (deltas n d A J).card ≤ (range (2*A) ×ˢ range (2*J)).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨h1,h2,h3,h4,_⟩ := delta_props ha hj hi
      simp only [F,mem_coe,mem_product,mem_range]
      rw [Nat.div_lt_iff_lt_mul hd,mul_assoc]
      constructor <;> omega
    intro i hi j hj' he
    obtain ⟨h1,h2,h3,h4,h5⟩ := delta_props ha hj hi
    obtain ⟨k1,k2,k3,k4,k5⟩ := delta_props ha hj hj'
    simp only [F,Prod.mk.injEq] at he
    have e : i.2 = j.2 := by omega
    have hcon : i.1 ≡ j.1 [MOD d] := by
      have h := h5.trans k5.symm
      unfold xx at h
      rw [e] at h
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
    have hmod : (i.1+A*d-n)%d = (j.1+A*d-n)%d := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl n)
      rw [Nat.sub_add_cancel h1.le,Nat.sub_add_cancel k1.le]
      exact hcon.add_right _
    have e₁ := Nat.div_add_mod (i.1+A*d-n) d
    have e₂ := Nat.div_add_mod (j.1+A*d-n) d
    rw [he.1,hmod] at e₁
    exact Prod.ext (by omega) e
  rw [card_product,card_range,card_range] at h
  exact h.trans_eq (by ring)

def hits (n d A J : ℕ) (f : ℚ[X][Y]) :=
  (lattice n d A J).filter fun i => f.evalEval (xx n i : ℚ) (yy n i : ℚ) = 0

theorem hits_sub (ha : A*d ≤ n) (hj : J ≤ n) : hits n d A J f ⊆ zeros n n f :=
  filter_subset_filter _ (lat_sub ha hj)

theorem hits_pair (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (hits n d A J f).card * (hits n d A J f).card - (hits n d A J f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (hits n d A J f).offDiag, diff n u ∈ deltas n d A J := by
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
    exact mem_image.mpr ⟨u,mem_offDiag.mpr
      ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃⟩,rfl⟩
  have h : (hits n d A J f).offDiag.card ≤ 2*degX f*f.natDegree*(deltas n d A J).card := by
    apply card_le_mul_card_image_of_maps_to hm'
    intro c _
    apply le_trans _ (fiber_bound hn le_rfl hq hqn hq2 hf hdeg hr hs hrs c)
    apply card_le_card
    apply filter_subset_filter
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
    exact mem_offDiag.mpr ⟨hits_sub ha hj h₁,hits_sub ha hj h₂,h₃⟩
  rw [offDiag_card] at h
  exact (h.trans (Nat.mul_le_mul_left _ (deltas_card ha hj hd))).trans_eq (by rw [hm]; ring)


theorem irreducible_hits (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(hits n d A J f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) (((card_le_card (hits_sub ha hj)).trans (single_bound hn le_rfl hf.ne_zero h)).trans (by omega))
  push Not at h
  obtain ⟨j,hcoef,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hcoef)
    omega
  exact pair_arithmetic hdeg (hits_pair hn ha hj hd' hm hq hd hq2 hf hdeg.ne' hcoef
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem hits_bound (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(hits n d A J f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : hits n d A J x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (xx n i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p hane hp ih =>
    have hsub : hits n d A J (p*a) ⊆ hits n d A J p ∪ hits n d A J a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero hane,natDegree_mul hp.ne_zero hane]
    have h₁ := irreducible_hits hn ha hj hd' hm hq hd hq2 hp.irreducible hr
    have h₂ := ih hane
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem lattice_nonzero (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ lattice n d A J, f.evalEval (xx n i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : hits n d A J f = lattice n d A J := filter_true_of_mem h
  have hu := hits_bound hn ha hj hd' hm hq hd hq2 hr f hf
  rw [he] at hu
  rw [← hm] at hbig
  exact hbig.not_ge ((Nat.mul_le_mul_left R (lat_card hd')).trans hu)

end
end PrimeCollision.ZeroGrid

namespace PrimeCollision.ZeroGrid
open Finset
noncomputable section

theorem delta_at_mul (d r : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    delta 1 r (fun t => f (d*t)) x = delta d r f (d*x) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,← ih]
    simp only [Nat.mul_succ]

theorem poly_class {T S p w d : ℕ} (hd : (p:ℤ) ∣ 2^d-1) (c : Coef T S)
    (hi : ∀ x < T+w, (p:ℤ)^w ∣ polyVal c (d*x) (2^(d*x))) :
    ∀ x, d ∣ x → (p:ℤ)^w ∣ polyVal c x (2^x) := by
  rintro _ ⟨x,rfl⟩
  refine delta_all (r := T+w) (by decide : 0 < 1)
    (fun x => polyVal c (d*x) (2^(d*x))) ?_ (by simpa using hi) x
  intro t
  rw [delta_at_mul d _ (fun x => polyVal c x (2^x))]
  simp_rw [poly_exp]
  rw [delta_sum]
  apply dvd_sum
  intro i _
  rw [delta_mul]
  exact dvd_mul_of_dvd_right (delta_dvd hd _ _ w _ (Nat.add_le_add_right i.1.isLt.le _) _) _

theorem class_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1)
    (hcard : (p^w)^(T+w) < Z^(T*S)) :
    ∃ c : Coef T S, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ Z) ∧
      ∀ x, d ∣ x → (p:ℤ)^w ∣ polyVal c x (2^x) := by
  have : NeZero (p^w) := ⟨(pow_pos hp _).ne'⟩
  let liftC (a : Fin T × Fin S → Fin Z) : Coef T S := fun i => ((a i).val:ℤ)
  let F (a : Fin T × Fin S → Fin Z) (i : Fin (T+w)) : ZMod (p^w) :=
    (polyVal (liftC a) (d*i.val) (2^(d*i.val)) : ℤ)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod]
    exact hcard)
  refine ⟨liftC a - liftC b,?_,?_,poly_class hd _ ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) i)
  · intro i
    simp only [Pi.sub_apply,liftC]
    omega
  intro x hx
  rw [poly_sub,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun he ⟨x,hx⟩


variable {n p d A J T S Z m w R c : ℕ}

theorem class_modulus_bound {q : ℕ} (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n)
    (hm : A*J = m*m) (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2) (hr : 0 < R)
    (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hcard : (p^w)^(T+w) < Z^(T*S))
    (hbig : (2*m+R)*(T + R^2*S) < R*(m*m)) (h : p^w ∣ 2^n-n) :
    p^w ≤ T*S*(Z*((n^2)^T * (2^(A*d)*n^J)^S)) := by
  obtain ⟨a,hc,hsize,he⟩ := class_exists hp hd hcard
  obtain ⟨i,hi,hi'⟩ := lattice_nonzero hn ha hj hd' hm hq hqn hq2 hr (bpoly_nonzero hc)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X a)
      (Nat.mul_le_mul_left _ (bpoly_Y a)))).trans_lt hbig)
  rw [bpoly_eval] at hi'
  have hne : polyVal a (xx n i) (yy n i) ≠ 0 := fun h0 => hi' (by rw [h0,Int.cast_zero])
  obtain ⟨h1,h2,h3⟩ := lat_mem.mp hi
  have hv := he (xx n i) h3
  rw [← Int.natCast_pow] at hv
  have hdv := Int.modEq_zero_iff_dvd.mp ((poly_mod (x := xx n i) a (grid_congr h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hv))
  have hdv' := Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.natAbs_natCast] at hdv'
  have hx := (grid_upper hn le_rfl (lat_sub ha hj hi)).1
  have hy : yy n i ≤ 2^(A*d)*n^J := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1.le)
    (Nat.pow_le_pow_right hn h2.le)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdv').trans
    (poly_bound hsize hx hy (by positivity) (by positivity))



theorem class_size (hp : 2 ≤ p) (hc : 0 < c) (hn : n ≤ p^c) (_hs : 0 < S)
    (hj : 0 < J) (ht : T = J*S) (hy : 2^(A*d) ≤ p^(c*J)) :
    T*S*(Z*((n^2)^T * (2^(A*d)*n^J)^S)) ≤ Z*p^(6*c*T) := by
  have hp' : 0 < p := by omega
  have h1 : T*S ≤ p^(2*c*T) := by
    have hs' : S ≤ T := by rw [ht]; exact Nat.le_mul_of_pos_left _ hj
    have hn' (i : ℕ) : i ≤ p^i := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
    apply le_trans (Nat.mul_le_mul (hn' T) (hn' S))
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp' (by nlinarith only [hs',Nat.le_mul_of_pos_left T hc])
  have h2 : (n^2)^T ≤ p^(2*c*T) := by
    rw [pow_mul p (2*c),mul_comm 2 c,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _
  have h3 : (2^(A*d)*n^J)^S ≤ p^(2*c*T) := by
    rw [ht,← mul_assoc,pow_mul p (2*c*J),show 2*c*J = c*J+c*J by ring,pow_add]
    have hyl : n^J ≤ p^(c*J) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn J
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hy hyl) _
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))).trans_eq ?_
  rw [show 6*c*T = 2*c*T + (2*c*T + 2*c*T) by ring, pow_add, pow_add]
  ring

theorem class_power {q b v : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hp : 2 ≤ p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hc : 0 < c) (hnc : n ≤ p^c) (hb : 0 < b) (hdb : 2^d ≤ p^(c*b^2))
    (h : p^v ∣ 2^n-n) : v < 36864000*c^4*b^2 := by
  let S := 40*c
  let A := (6*S)^2
  let J := A*b^2
  let R := 6*S*b
  let m := A*b
  let T := J*S
  let w := min v (16*c*T)
  have hp' : 0 < p := by omega
  have hs : 0 < S := by unfold S; positivity
  have ha : 0 < A := by unfold A; positivity
  have hj : 0 < J := by unfold J; positivity
  have hr : 0 < R := by unfold R; positivity
  have ht : 0 < T := by unfold T; positivity
  have hm : A*J = m*m := by unfold J m; ring
  have hy : 2^(A*d) ≤ p^(c*J) := by
    rw [mul_comm A d,pow_mul,show c*J = c*b^2*A by unfold J; ring,pow_mul]
    exact Nat.pow_le_pow_left hdb _
  rw [show 36864000*c^4*b^2 = 16*c*T by unfold T J A S; ring]
  by_cases hfit : A*d ≤ n ∧ J ≤ n
  · have hbig : (2*m+R)*(T+R^2*S) < R*(m*m) := by
      unfold T J m A R
      have hu := Nat.mul_le_mul_right (S^4*b^3) (show 1 ≤ S from hs)
      nlinarith only [hu,show 0 < S^4*b^3 by positivity]
    have hwt : w ≤ 16*c*T := min_le_right _ _
    have hsmall : 2*(T+w) < T*S := by
      unfold S
      nlinarith only [Nat.le_mul_of_pos_left T hc,hwt,ht]
    have hcard : (p^w)^(T+w) < (p^(w/2+1))^(T*S) := by
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_lt_pow_right hp
      apply lt_of_le_of_lt (Nat.mul_le_mul_right (T+w) (by omega : w ≤ (w/2+1)*2))
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hsmall (by omega)
    have hu := class_modulus_bound hn hfit.1 hfit.2 hm hq hqn hq2 hr hp' hd hd' hcard hbig
      ((pow_dvd_pow _ (min_le_left v (16*c*T))).trans h)
    have hv := hu.trans (class_size hp hc hnc hs hj rfl hy)
    rw [← pow_add] at hv
    have he := (Nat.pow_le_pow_iff_right hp).mp hv
    have : 0 < c*T := by positivity
    have hw : w < 16*c*T := by rw [mul_assoc 6] at he; rw [mul_assoc 16]; omega
    unfold w at hw
    omega
  have he : 2^n ≤ p^(c*J) := by
    by_cases hh : J ≤ n
    · have hdn : n < A*d := by omega
      exact (Nat.pow_le_pow_right (by decide) hdn.le).trans hy
    · exact (Nat.pow_le_pow_left hp n).trans (Nat.pow_le_pow_right hp'
        ((le_of_not_ge hh).trans (Nat.le_mul_of_pos_left _ hc)))
  have hle := ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h).trans
    (Nat.sub_le _ _)).trans he
  have hvt := (Nat.pow_le_pow_iff_right hp).mp hle
  exact hvt.trans_lt (by
    have h1 : J ≤ T := Nat.le_mul_of_pos_right _ hs
    nlinarith only [Nat.mul_le_mul_left c h1,show 0 < c*T by positivity])



theorem period_sqrt {L : ℕ} (hl : 0 < L) (d : ℕ) :
    ∃ b : ℕ, 0 < b ∧ d < L*b^2 ∧ L*b^2 ≤ 4*(d+L) := by
  let a := Nat.sqrt (d/L)
  refine ⟨a+1,by omega,?_,?_⟩
  · rw [mul_comm L,← Nat.div_lt_iff_lt_mul hl,sq]
    exact Nat.lt_succ_sqrt _
  have he : a*a ≤ d/L := Nat.sqrt_le _
  have hd := (Nat.mul_le_mul_right L he).trans (Nat.div_mul_le_self _ _)
  have hu : (a+1)^2 ≤ 4*(a*a+1) := by nlinarith [Nat.zero_le ((a-1)^2)]
  nlinarith only [Nat.mul_le_mul_left L hu,hd]

theorem linear_period {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2^d-1)
    (hd' : 0 < d) (hc : 0 < c) (hpc : 2^L ≤ p^c) (h : p^v ∣ 2^n-n) :
    p^v ≤ 2^(147456000*c^4*(d+L)) := by
  by_cases hn' : ∃ j : ℕ, n = 2^j
  · obtain ⟨j,hj⟩ := hn'
    refine (power_of_two_case hp hp2 hd hd' hj h).trans
      ((Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hnL)).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))
  have hw : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ∣ 2 := by
    by_contra! hh
    refine hn' ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hh q hq hd)).symm
  obtain ⟨q,hq,hqn,hq2⟩ := hw
  obtain ⟨b,hb,hdb,hb'⟩ := period_sqrt hl d
  have he : 2^d ≤ p^(c*b^2) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hdb.le).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hpc _
  have h' := Int.natCast_dvd_natCast.mpr hd
  rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide)),Int.natCast_pow,Int.natCast_one] at h'
  have hv := class_power hn hq hqn hq2 hp.two_le h' hd' hc (hnL.trans hpc) hb he h
  apply (Nat.pow_le_pow_left (hpn.trans hnL) v).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_left L hv.le,Nat.mul_le_mul_left (36864000*c^4) hb']



end
end PrimeCollision.ZeroGrid

namespace PrimeCollision
open Finset
theorem eighth_power_log {m : ℕ} (hm : 128 ≤ m) : (4*m)^8 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hu := Nat.pow_le_pow_left (show 128*(4*(m+1)) ≤ 129*(4*m) by omega) 8
    rw [mul_pow 128,mul_pow 129] at hu
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128^8)
    refine hu.trans ((Nat.mul_le_mul (by decide : 129^8 ≤ 128^8*2) ih).trans_eq ?_)
    rw [mul_assoc,pow_succ' 2 m]

theorem cube_low {m p : ℕ} (hm : 128 ≤ m) (hp : p^8 < 2^(4*m)) :
    p^3*(4*m)^4 ≤ 4^m := by
  have hp' : p^2 ≤ 2^m := by
    apply le_of_not_gt
    intro h
    have h' := Nat.pow_lt_pow_left h (by decide : (4:ℕ) ≠ 0)
    rw [← pow_mul,← pow_mul,mul_comm m] at h'
    exact h'.not_ge hp.le
  apply le_of_not_gt
  intro h
  apply (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
  rw [mul_pow,← pow_mul,← pow_mul,show 3*2 = 2*3 by rfl,pow_mul p 2]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hp' 3) (eighth_power_log hm)).trans_eq
  rw [← pow_mul,← pow_add,show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul]
  congr 1
  ring

theorem low_bound {n p m : ℕ} (hm : 128 ≤ m) (hl : 4^m ≤ n) (hu : n ≤ 4^(2*m))
    (hp : p.Prime) (hpm : p ≤ 4^m) :
    p^(2^n-n).factorization p ≤ 2^(1300000000000*4^m) := by
  have hn : 0 < n := hp.pos.trans_le (hpm.trans hl)
  have h1 : 0 < 4*m := by omega
  have h2 : n ≤ 2^(4*m) := hu.trans_eq (by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul]; congr 1; ring)
  have h3 : 4*m ≤ 4^m := by
    have he := eighth_power_log hm
    exact (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans
      (he.trans (Nat.pow_le_pow_left (by decide) _))
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn).trans (h2.trans (Nat.pow_le_pow_right (by decide)
      (h3.trans (Nat.le_mul_of_pos_left _ (by decide)))))
  by_cases h : p^8 < 2^(4*m)
  · apply (ZeroGrid.odd_prime_bound hn h1 h2 hp hp2 (hpm.trans hl)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (cube_low hm h))
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn h1 h2 hp hp2 (hpm.trans hl) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 8) (le_of_not_gt h) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega



theorem low_mass {n m : ℕ} (hm : 128 ≤ m) (hl : 4^m ≤ n) (hu : n ≤ 4^(2*m)) :
    (smallPart (2^n-n) (4^m))^m ≤ 2^(6500000000000*(4^m)^2) := by
  let S := smallPrimes (2^n-n) (4^m)
  have hsub : S ⊆ (2*4^m).primesLE := by
    intro p hp
    obtain ⟨hp,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hp⟩
  have hc : m*S.card ≤ 5*4^m := by
    have he := card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting] at he
    exact (Nat.mul_le_mul_left _ he).trans (pi_bound m)
  unfold smallPart
  calc
    _ ≤ (∏ _p ∈ S, 2^(1300000000000*4^m))^m := by
      apply Nat.pow_le_pow_left
      apply prod_le_prod'
      intro p hp
      exact low_bound hm hl hu (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2
    _ = 2^((1300000000000*4^m)*(m*S.card)) := by rw [prod_const,← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hc).trans_eq (by ring))

theorem low_eighth {n m : ℕ} (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) :
    (smallPart (2^n-n) (4^m))^8 < 2^n := by
  have hm' : 128 ≤ m := by omega
  have hl' : 4^m ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : m ≤ 2*m-2)).trans hl.le
  have hbig : (4^m)^2 < n*16 := by
    rw [← pow_mul,mul_comm m,← Nat.sub_add_cancel (by omega : 2 ≤ 2*m),pow_add]
    exact Nat.mul_lt_mul_of_pos_right hl (by decide)
  apply lt_of_not_ge
  intro h
  have h1 := Nat.pow_le_pow_left h m
  rw [← pow_mul,← pow_mul,mul_comm 8,pow_mul _ m] at h1
  have h2 := h1.trans (Nat.pow_le_pow_left (low_mass hm' hl' hu) _)
  rw [← pow_mul] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := Nat.mul_le_mul_left n hm
  norm_num at h4
  nlinarith only [h3,h4,hbig]



theorem large_factor {n m : ℕ} (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^n-n ∧ n < p^2 := by
  by_contra! h
  have hn : 2 ≤ n := by have := Nat.one_le_pow (2*m-2) 4 (by decide); omega
  have h1 : smallPrimes (2^n-n) (4^m) = (2^n-n).primeFactors := by
    apply filter_true_of_mem
    intro p hp
    have hle := (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).trans hu
    rw [mul_comm 2 m,pow_mul] at hle
    exact le_of_not_gt (fun he => (Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)).not_ge hle)
  have he := low_eighth hm hl hu
  unfold smallPart at he
  rw [h1,← Nat.prod_primeFactors_pow_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'] at he
  have h2 : 2^(n-1) ≤ 2^n-n := by
    have h3 : n ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (show n-1+1 ≤ 2^(n-1) from Nat.lt_two_pow_self)
    have h4 : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  apply he.not_ge
  refine le_trans ?_ (Nat.pow_le_pow_left h2 8)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)




end PrimeCollision

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

def Above (A M : ℕ) := ∀ p, p.Prime → p ∣ M → A < p

theorem Above.coprime {M A i : ℕ} (ha : Above A M) (hi : 0 < i) (hi' : i ≤ A) :
    M.Coprime i := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpi
  exact (ha _ hp hpm).not_ge ((Nat.le_of_dvd hi hpi).trans hi')

theorem into_gcd_power {M u v : ℕ} (h : M ∣ u^v) : M ∣ (u.gcd M)^v :=
  (Nat.dvd_gcd h (dvd_refl M)).trans (gcd_pow_left_dvd_pow_gcd (a := u) (b := M))

theorem composite_lift {M k n a b e v : ℕ} (hc : M.Coprime 2)
    (ha : 0 < a) (ha' : Above a M) (hM : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n)
    (hr : a*k = b*n+e) (he : k^a = 2^e * n^b) :
    M ∣ 2^k-k := by
  have hm : k^a ≡ (2^k)^a [MOD M] := by
    rw [he, ← pow_mul, mul_comm k, hr, add_comm, pow_add, mul_comm b, pow_mul]
    exact ((pow_congr hn).pow b).mul_left _
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left Nat.lt_two_pow_self.le a)).mp hm
  rw [← geom_sum₂_mul_of_ge Nat.lt_two_pow_self.le a, mul_comm] at hdiv
  refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_of_dvd ?_) hdiv
  intro p hp hpm
  have hd := hp.dvd_of_dvd_pow (hpm.trans hM)
  have hs : (∑ i ∈ range a, (2^k)^i * k^(a-1-i)) ≡
      ∑ _i ∈ range a, k^(a-1) [MOD p] := by
    apply Nat.ModEq.sum
    intro i hi
    have hi' := mem_range.mp hi
    calc
      _ ≡ k^i * k^(a-1-i) [MOD p] := ((pow_congr hd).symm.pow i).mul_right _
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ a-1)]
  rw [sum_const, card_range, smul_eq_mul] at hs
  intro hv
  have hx := (hs.dvd_iff (dvd_refl _)).mp hv
  rcases hp.dvd_mul.mp hx with h|h
  · exact (ha' p hp hpm).not_ge (Nat.le_of_dvd ha h)
  · have hd' := hp.dvd_of_dvd_pow h
    have hh := dvd_add hd hd'
    rw [Nat.sub_add_cancel Nat.lt_two_pow_self.le] at hh
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (hp.dvd_of_dvd_pow hh)) hc

theorem IGrid.dvd_any {n k v B H A W M g : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ}
    (hg : IGrid n k v B H A W D f t) (hp : M.Coprime 2) (hk : g ∣ 2^k-k)
    (hn : M ∣ 2^n-n) (hM : M ∣ g^v) :
    M ∣ (iaux B D k n f t).natAbs := by
  have h : (M:ℤ) ∣ isum B D 0 (2^k) k := by
    apply (Int.natCast_dvd_natCast.mpr hM).trans
    rw [Int.natCast_pow]
    have hcard := hg.cards
    exact ((pow_dvd_pow _ (by omega : v ≤ B-D.card)).trans
      (pow_dvd_pow_of_dvd (int_exp_dvd hk) _)).trans (isum_dvd _ _ _ _ _)
  have hd := Int.modEq_zero_iff_dvd.mp ((hg.modEq hn).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)))
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hh
  exact (hp.pow_right _).dvd_of_dvd_mul_left hh

theorem composite_grid {n k M p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hc : M.Coprime 2) (haM : Above q M) (hM : M ∣ (2^k-k)^v) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : M ∣ 2^n-n) (hpn' : p ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k ∧ M ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  have hn := hk.trans hkn
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hnL
    omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hn.trans_le hnq)
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hqL := Nat.le_mul_of_pos_right q hl
  have hqk : q < k := by nlinarith only [hek,hqL,hq]
  have hk3 : 3 ≤ k := by nlinarith only [hek,hqL,hq]
  by_cases hkh : k < h
  · right
    exact multiplied_grid hkn hh hnq hv (show 1 ≤ q from hq) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by simp) (by nlinarith only [hek,hqL,hq]) hkh
  obtain ⟨a,b,e,ha,haq,hb,hbq,he,hr⟩ := short_relation (le_of_not_gt hkh) hkn hh hnq
  by_cases hde : 16*q*L < e
  · right
    rcases hr with hr|hr
    · exact multiplied_grid hkn hh hnq hv haq (Nat.zero_le _) hbq (Nat.zero_le _)
        (by simpa using hr) hde he
    · exact multiplied_grid hkn hh hnq hv (Nat.zero_le _) haq (Nat.zero_le _) hbq
        (by simpa using hr) hde he
  have hub : 2^e*n^q < p := by
    apply lt_of_le_of_lt _ hlarge
    calc
      _ ≤ 2^e*(2^L)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL _)
      _ = 2^(e+L*q) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hde,hqL,hq])
  have hu : n^q < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e)).trans_lt hub
  have hka := (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haq)
  have hnb := Nat.pow_le_pow_right hn hbq
  left
  rcases hr with hr|hr
  · have h := (shift_mod (pow_congr hpk) (pow_congr hpn') hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul_left _ hnb).trans_lt hub)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (negative_shift_ne hk3 hkn hb (a := a) (e := 0) (by omega)
        (by simpa using h.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,h⟩
    have hnqk : n ≤ q*k :=
      (Nat.le_mul_of_pos_left _ hb).trans ((by omega : b*n ≤ a*k).trans (Nat.mul_le_mul_right k haq))
    exact ⟨no_power_two_ratio hrel hub hnqk hpk hpn',hrel,
      composite_lift hc ha (fun r hr hd => haq.trans_lt (haM r hr hd)) hM hpn hr h⟩
  · exact (negative_shift_ne hk3 hkn hb hr
      ((shift_mod (pow_congr hpn') (pow_congr hpk) hr).eq_of_lt_of_lt
        (hnb.trans_lt hu) ((Nat.mul_le_mul_left _ hka).trans_lt hub))).elim






theorem group_bound {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2) (ha : Above q M)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k ∧ M ∣ 2^k-k) ∨ M ≤ 2^(max (80*q*L*v) (4*h)) := by
  by_cases hu : M ≤ 2^(max (80*q*L*v) (4*h))
  · exact Or.inr hu
  have hlo : 2^(80*(v*q)*L) < M := by
    rw [show 80*(v*q)*L = 80*q*L*v by ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)).trans_lt (lt_of_not_ge hu)
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hm
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hm
    exact hu (hle.trans (Nat.one_le_pow _ _ (by decide)))
  let g := (2^k-k).gcd M
  have hm' : M ∣ g^v := into_gcd_power hm
  have hgm : g ∣ M := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  have hlarge : 2^(80*q*L) < g := by
    have hgv := hlo.trans_le (Nat.le_of_dvd (pow_pos hg v) hm')
    rw [show 80*(v*q)*L = 80*q*L*v by ring,pow_mul] at hgv
    exact lt_of_not_ge (fun h => hgv.not_ge (Nat.pow_le_pow_left h _))
  have hgk : g ∣ 2^k-k := Nat.gcd_dvd_left _ _
  rcases composite_grid hnL hk hkn hc ha hm hv hq hnq hlarge hgk hn (hgm.trans hn) with
    he|⟨D,f,t,hgrid⟩
  · exact Or.inl he
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hb : 6*(v*q) ≤ n := by nlinarith only [hbn,hel]
  have hnz := hgrid.ne_zero hb hk hkn hnL (by nlinarith only [hel])
  have hlim : M ≤ 2^(40*(v*q)*L+2*h) :=
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (hgrid.dvd_any hc hgk hn hm')).trans
      (hgrid.size hb hkn hnL)).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hlim)
  exact Or.inr (hlim.trans (Nat.pow_le_pow_right (by decide) (le_max_of_le_right
    (by nlinarith only [hh]))))





open scoped Classical
noncomputable def suppliedPrimes (n A k : ℕ) : Finset ℕ :=
  (2^n-n).primeFactors.filter fun p => A < p ∧ Prim k p

noncomputable def suppliedPart (n A k : ℕ) : ℕ :=
  ∏ p ∈ suppliedPrimes n A k, p^(2^n-n).factorization p

def exponentRatio (n k p : ℕ) : ℕ :=
  ((2^n-n).factorization p-1) / (2^k-k).factorization p + 1

noncomputable def growth (n A k : ℕ) : ℕ :=
  (suppliedPrimes n A k).sup (exponentRatio n k)

theorem supplied_dvd (n A k : ℕ) : suppliedPart n A k ∣ 2^n-n := by
  let z := 2^n-n
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'
  exact (prod_dvd_prod_of_subset (suppliedPrimes n A k) z.primeFactors
    (fun p => p^z.factorization p) (filter_subset _ _)).trans (dvd_of_eq he.symm)

theorem prime_supplied {n A k p : ℕ} (hp : p.Prime) (h : p ∣ suppliedPart n A k) :
    p ∈ suppliedPrimes n A k := by
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hq' := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  rw [← (hq'.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)]
  exact hq

theorem supplied_above (n A k : ℕ) : Above A (suppliedPart n A k) := by
  intro p hp h
  exact (mem_filter.mp (prime_supplied hp h)).2.1

theorem growth_ge {n A k p : ℕ} (hp : p ∈ suppliedPrimes n A k) :
    (2^n-n).factorization p ≤ growth n A k * (2^k-k).factorization p := by
  have hprim := (mem_filter.mp hp).2.2
  have hu : 0 < (2^k-k).factorization p :=
    (hprim.1.dvd_iff_one_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hprim.2.1
  have hlo : exponentRatio n k p ≤ growth n A k := le_sup hp
  have he := Nat.lt_mul_div_succ ((2^n-n).factorization p-1) hu
  apply le_trans _ (Nat.mul_le_mul_right _ hlo)
  rw [mul_comm]
  unfold exponentRatio
  omega

theorem supplied_power (n A k : ℕ) : suppliedPart n A k ∣ (2^k-k)^growth n A k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp
  have hs := prime_supplied hp ((dvd_pow_self p ha.ne').trans hpa)
  have he := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
    (hpa.trans (supplied_dvd n A k))
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),Nat.factorization_pow]
  exact he.trans (growth_ge hs)

theorem supplied_pos (n A k : ℕ) : 0 < suppliedPart n A k :=
  Nat.pos_of_dvd_of_pos (supplied_dvd n A k) (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

open scoped Classical in
noncomputable def sourceSet (n A : ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun k => (suppliedPrimes n A k).Nonempty

theorem supplied_cover {n A : ℕ} (hn : 0 < n) (h : ¬ ∃ p, Prim n p) :
    2^n-n ≤ (∏ k ∈ sourceSet n A, suppliedPart n A k)*smallPart (2^n-n) A := by
  apply cover_part (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (prod_pos fun k _ => supplied_pos n A k)
  intro p v hp ha hpn hpv
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩)
    fun he => h ⟨p,he ▸ hprim⟩
  have hs : p ∈ suppliedPrimes n A k := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,ha,hprim⟩
  have hK : k ∈ sourceSet n A := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,p,hs⟩
  exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hpv)).trans
      ((dvd_prod_of_mem (fun p => p^(2^n-n).factorization p) hs).trans
        (dvd_prod_of_mem (suppliedPart n A) hK))




theorem bit_choice {b v n A L : ℕ} (hb : b ≤ n) (hv : 0 < v) (hl : 2 ≤ L)
    (ha : n ≤ A^2) (hbig : 2048*n*L*v < b^2) :
    ∃ q h : ℕ, 0 < q ∧ q ≤ A ∧ n ≤ q*h ∧ max (80*q*L*v) (4*h) < b := by
  have hbn : 2048*n < b^2 := lt_of_le_of_lt
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans (Nat.le_mul_of_pos_right _ hv)) hbig
  have hb16 : 16 ≤ b := by nlinarith
  let h := b/8
  let q := n/h+1
  have hh : 0 < h := by unfold h; omega
  have hq : 0 < q := Nat.succ_pos _
  have hqh : n ≤ q*h := by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hh).le
  have hqb : q*b ≤ 17*n := by
    have he : q*h ≤ n+h := by
      unfold q
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have h1 : b ≤ 16*h := by unfold h; omega
    have h2 : 8*h ≤ b := by unfold h; omega
    nlinarith only [he,h2,hb,Nat.mul_le_mul_left q h1]
  have hqA : q ≤ A := by
    have hn : 0 < n := by omega
    have h1 : q^2*n ≤ n^2 := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2048)
      have h2 := Nat.pow_le_pow_left hqb 2
      nlinarith only [h2,Nat.mul_le_mul_left (q^2) hbn.le,sq_nonneg n]
    rw [sq n] at h1
    exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
      ((Nat.le_of_mul_le_mul_right h1 hn).trans ha))
  refine ⟨q,h,hq,hqA,hqh,max_lt ?_ (by unfold h; omega)⟩
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  nlinarith only [Nat.mul_le_mul_right (80*L*v) hqb,hbig,Nat.zero_le (n*L*v)]



noncomputable def sourceBits (n A k : ℕ) := Nat.log 2 (suppliedPart n A k) + 1

noncomputable def lightSources (n A L : ℕ) :=
  (sourceSet n A).filter fun k => sourceBits n A k ^ 2 ≤ 2048*n*L*growth n A k

theorem heavy_source {n A k L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (hk : k ∈ sourceSet n A) (h : k ∉ lightSources n A L) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k ∧ suppliedPart n A k ∣ 2^k-k := by
  have hbig : 2048*n*L*growth n A k < sourceBits n A k ^ 2 :=
    lt_of_not_ge (fun he => h (mem_filter.mpr ⟨hk,he⟩))
  obtain ⟨hk',p,hp⟩ := mem_filter.mp hk
  obtain ⟨hk0,hkn⟩ := mem_Ico.mp hk'
  have hpos := supplied_pos n A k
  have hb : sourceBits n A k ≤ n := by
    have he := (Nat.pow_log_le_self 2 hpos.ne').trans
      (Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (supplied_dvd n A k))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (he.trans_lt (Nat.sub_lt (by positivity) (by omega)))
  have hv : 0 < growth n A k :=
    lt_of_lt_of_le (show 0 < exponentRatio n k p from Nat.succ_pos _) (le_sup hp)
  obtain ⟨q,h,hq,hqa,hqn,hmax⟩ := bit_choice hb hv hl ha hbig
  have hc := (supplied_above n A k).coprime (by decide : 0 < 2) ha2
  have hq' : Above q (suppliedPart n A k) := fun p hp hd => hqa.trans_lt (supplied_above n A k p hp hd)
  rcases group_bound hnL hl hk0 hkn hc hq' hq hqn (supplied_power n A k) (supplied_dvd n A k)
    with he|hle
  · exact he
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 hpos.ne').trans hle)
  unfold sourceBits at hmax
  -- Equality with the exact power of two must be excluded by oddness.
  have heq : max (80*q*L*growth n A k) (4*h) = Nat.log 2 (suppliedPart n A k) := by omega
  rw [heq] at hle
  have hp2 : 0 < Nat.log 2 (suppliedPart n A k) := by
    rw [← heq]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpow := le_antisymm hle (Nat.pow_log_le_self 2 hpos.ne')
  have hd : 2 ∣ suppliedPart n A k := hpow.symm ▸ dvd_pow_self 2 hp2.ne'
  exact ((supplied_above n A k 2 Nat.prime_two hd).not_ge ha2).elim



noncomputable def lightBits (n A L : ℕ) := ∑ k ∈ lightSources n A L, sourceBits n A k

noncomputable def growthTotal (n A : ℕ) := ∑ k ∈ sourceSet n A, growth n A k

theorem light_bits_square (n A L : ℕ) :
    (lightBits n A L)^2 ≤ 2048*n*L*(sourceSet n A).card*growthTotal n A := by
  let S := lightSources n A L
  have hsub : S ⊆ sourceSet n A := filter_subset _ _
  have hsq : (lightBits n A L)^2 ≤ S.card * ∑ k ∈ S, (sourceBits n A k)^2 := by
    simpa [lightBits,S] using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (sourceBits n A)
  have hsum : ∑ k ∈ S, (sourceBits n A k)^2 ≤ 2048*n*L*growthTotal n A := by
    unfold growthTotal
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset hsub)
    exact sum_le_sum fun k hk => (mem_filter.mp hk).2
  exact (hsq.trans (Nat.mul_le_mul (card_le_card hsub) hsum)).trans_eq (by ring)

theorem growth_cover (hc : okRelations = true) {n A L : ℕ}
    (hn : 0 < n) (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (h : ¬ ∃ p, Prim n p) :
    2^n-n ≤ 2^(n/2 + lightBits n A L) * smallPart (2^n-n) A := by
  let S := lightSources n A L
  let E := sourceSet n A \ S
  have hsub : S ⊆ sourceSet n A := filter_subset _ _
  have hE (k) (hk : k ∈ E) := heavy_source hl hnL ha ha2
    (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  have hsum : 2*(∑ k ∈ E,k) ≤ n := by
    rcases E.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    exact sum_bound hc hn (hE i hi).1 (fun k hk => (hE k hk).2.1)
  have he : ∏ k ∈ E, suppliedPart n A k ≤ 2^(n/2) := by
    calc
      _ ≤ ∏ k ∈ E, 2^k := prod_le_prod' fun k hk =>
        (Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (hE k hk).2.2).trans (Nat.sub_le _ _)
      _ = _ := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : ∏ k ∈ S, suppliedPart n A k ≤ 2^lightBits n A L := by
    calc
      _ ≤ ∏ k ∈ S, 2^sourceBits n A k := prod_le_prod' fun k _ =>
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (suppliedPart n A k)).le
      _ = _ := prod_pow_eq_pow_sum _ _ _
  refine (supplied_cover hn h).trans (Nat.mul_le_mul_right _ ?_)
  rw [← prod_sdiff hsub, pow_add]
  exact Nat.mul_le_mul he hs


end PrimeCollision

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

theorem growth_lower (hc : okRelations = true) {n A L : ℕ}
    (hn : 8 ≤ n) (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (hsmall : (smallPart (2^n-n) A)^8 < 2^n)
    (h : ¬ ∃ p, Prim n p) :
    n < 32768*L*(sourceSet n A).card*growthTotal n A := by
  have he := growth_cover hc (by omega : 0 < n) hl hnL ha ha2 h
  have h2 : 2^(n-1) ≤ 2^n-n := by
    have h3 : n ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (show n-1+1 ≤ 2^(n-1) from Nat.lt_two_pow_self)
    have h4 : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have h3 := Nat.pow_le_pow_left (h2.trans he) 8
  rw [mul_pow,← pow_mul,← pow_mul] at h3
  have h4 := h3.trans_lt (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  rw [← pow_add] at h4
  have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  have h6 : n < 4*lightBits n A L := by omega
  have h7 := Nat.pow_lt_pow_left h6 (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow] at h7
  have h8 := h7.trans_le (Nat.mul_le_mul_left _ (light_bits_square n A L))
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  nlinarith only [h8]

theorem growth_obstruction (hc : okRelations = true) {n m : ℕ}
    (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) (h : ¬ ∃ p, Prim n p) :
    n < 131072*m*(sourceSet n (4^m)).card*growthTotal n (4^m) := by
  have h1 : n ≤ 2^(4*m) := hu.trans_eq (by
    rw [show 4*m = 2*(2*m) by ring,pow_mul 2 2]; rfl)
  have h2 : n ≤ (4^m)^2 := by rw [← pow_mul,mul_comm m]; exact hu
  have h3 : 8 ≤ n := le_trans (by decide : 8 ≤ 4^2)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2*m-2)).trans hl.le)
  have h4 : 2 ≤ 4^m := (show 2 ≤ 4 by decide).trans (Nat.le_self_pow (by omega) _)
  exact (growth_lower hc h3 (by omega : 2 ≤ 4*m) h1 h2 h4 (low_eighth hm hl hu) h).trans_eq (by ring)

end PrimeCollision

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section

def term (u : ℝ) (j : ℕ) : ℝ := u^j / j.factorial
def trunc (u : ℝ) (k : ℕ) := ∑ j ∈ range k, term u j

theorem term_sum (u : ℝ) : HasSum (term u) (exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp u

theorem term_pos {u : ℝ} (hu : 0 ≤ u) (j : ℕ) : 0 ≤ term u j := by
  unfold term
  positivity

theorem trunc_le {u : ℝ} (hu : 0 ≤ u) (k : ℕ) : trunc u k ≤ exp u := by
  have hs := (hasSum_nat_add_iff' k).mpr (term_sum u)
  apply sub_nonneg.mp
  change 0 ≤ exp u - ∑ j ∈ range k, term u j
  rw [← hs.tsum_eq]
  exact tsum_nonneg (fun i => term_pos hu _)

theorem tail_bound {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (2:ℝ)^k * (exp u - trunc u k) ≤ exp u ^ 2 := by
  have hs := ((hasSum_nat_add_iff' k).mpr (term_sum u)).mul_left ((2:ℝ)^k)
  have hs' := (hasSum_nat_add_iff' k).mpr (term_sum (2*u))
  have h : (2:ℝ)^k * (exp u - trunc u k) ≤ exp (2*u) - trunc (2*u) k := by
    refine hasSum_le (fun i => ?_) hs hs'
    unfold term
    rw [mul_pow,mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) (by omega)) (by positivity)) (by positivity)
  rw [sq,← Real.exp_add,← two_mul]
  exact h.trans (sub_le_self _ (sum_nonneg (fun i _ => term_pos (by positivity) _)))

def scale (v s : ℕ) : ℝ := s*(Real.log 2 / v)

theorem scale_pos (v s : ℕ) : 0 ≤ scale v s := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold scale
  positivity

theorem exp_bound {v s x D : ℕ} (hv : 0 < v) (hs : s*x ≤ v*D) :
    exp (scale v s*x) ≤ (2:ℝ)^D := by
  rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  unfold scale
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h : (s:ℝ)*x ≤ (v:ℝ)*D := by exact_mod_cast hs
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hv' : 0 < (v:ℝ) := by positivity
  field_simp
  exact h


def root (v N : ℕ) := exp ((N:ℝ)*(Real.log 2 / v))

theorem root_pow {v : ℕ} (hv : 0 < v) (N : ℕ) : root v N ^ v = (2:ℝ)^N := by
  unfold root
  rw [← Real.exp_nat_mul,show (v:ℝ)*(N*(Real.log 2/v)) = N*Real.log 2 by
    have : 0 < (v:ℝ) := by positivity
    field_simp,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem exp_split {v : ℕ} (hv : 0 < v) (N s i j : ℕ) :
    exp (scale v s * ((i*v+j*N:ℕ):ℝ)) = (2:ℝ)^(i*s)*root v N^(j*s) := by
  unfold scale root
  push_cast
  rw [← Real.exp_nat_mul]
  have e : (s:ℝ) * (Real.log 2/v) * (i*v+j*(N:ℝ)) =
      (↑(i*s) : ℝ)*Real.log 2 + (↑(j*s):ℝ)*(N*(Real.log 2/v)) := by
    push_cast
    have : 0 < (v:ℝ) := by positivity
    field_simp
  rw [e,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]

theorem exp_close {v N p s i j D : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hj : j*s ≤ v) :
    let u := scale v s * ((i*v+j*N:ℕ):ℝ)
    let y := ((2^i*p^j:ℕ):ℝ)
    y^s ≤ exp u ∧ ((2:ℝ)^D)^8*(exp u-y^s) ≤ exp u := by
  have hpr : (p:ℝ) ≤ root v N := by
    by_contra! hh
    have hu := pow_lt_pow_left₀ hh (Real.exp_pos _).le hv.ne'
    rw [root_pow hv] at hu
    exact (show (p:ℝ)^v ≤ 2^N by exact_mod_cast hp).not_gt hu
  have hs : (p:ℝ)^v*root v N^(j*s) ≤ (2:ℝ)^N * (p:ℝ)^(j*s) := by
    rw [← root_pow hv,← Nat.sub_add_cancel hj,pow_add,pow_add,Nat.sub_add_cancel hj]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg p) hpr (v-j*s)
    have ht := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ (p:ℝ)^(j*s)*root v N^(j*s) by unfold root; positivity)
    nlinarith only [ht]
  dsimp
  rw [exp_split hv]
  push_cast
  rw [mul_pow,← pow_mul,← pow_mul]
  constructor
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpr _) (by positivity)
  have hb' : ((2:ℝ)^D)^8*(2^N-(p:ℝ)^v) ≤ 2^N := by
    rw [← pow_mul,mul_comm D]
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hb
    rw [Nat.cast_mul,Nat.cast_sub hp] at hcast
    push_cast at hcast
    exact hcast
  have hp' : 0 < (2:ℝ)^N := by positivity
  have hr' : 0 ≤ root v N^(j*s) := by unfold root; positivity
  rw [← mul_sub,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_of_mul_le_mul_left _ hp'
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ((2:ℝ)^D)^8 by positivity),
    mul_le_mul_of_nonneg_right hb' hr']



theorem close_trunc {v N p s i j D : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hj : j*s ≤ v) (hs : s*(i*v+j*N) ≤ v*D) :
    let u := scale v s * ((i*v+j*N:ℕ):ℝ)
    let y := ((2^i*p^j:ℕ):ℝ)
    ((2:ℝ)^D)^8 * |y^s-trunc u (8*D)| ≤ ((2:ℝ)^D)^2 := by
  let u := scale v s * ((i*v+j*N:ℕ):ℝ)
  let y := ((2^i*p^j:ℕ):ℝ)
  let B := (2:ℝ)^D
  have he : exp u ≤ B := exp_bound hv hs
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hu : 0 ≤ u := mul_nonneg (scale_pos _ _) (by positivity)
  have ht := tail_bound hu (8*D)
  rw [mul_comm 8 D,pow_mul,mul_comm D 8] at ht
  obtain ⟨h1,h2⟩ := exp_close (i := i) hv hp hb hj
  change y^s ≤ exp u at h1
  change B^8*(exp u-y^s) ≤ exp u at h2
  change B^8*|y^s-trunc u (8*D)| ≤ B^2
  rw [← abs_of_nonneg (show 0 ≤ B^8 by positivity),← abs_mul,abs_le]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ B^8 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (trunc_le hu (8*D)) (show 0 ≤ B^8 by positivity)
  have h5 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
  change B^8*(exp u-trunc u (8*D)) ≤ exp u^2 at ht
  constructor
  · nlinarith only [h2,h4,he,hB]
  · nlinarith only [h3,ht,h5]



theorem value_inj {v N p D S : ℕ} (hv : 0 < v) (hp : p^v ≤ 2^N)
    (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N) (hd : 0 < D) (hs : 0 < S)
    {i j i' j' : ℕ} (hj : j*S ≤ v) (hj' : j'*S ≤ v)
    (hx : S*(i*v+j*N) ≤ v*D) (he : i*v+j*N = i'*v+j'*N) :
    2^i*p^j = 2^i'*p^j' := by
  have hnear (a b : ℕ) (hb' : b*S ≤ v) (he' : i*v+j*N = a*v+b*N) :
      ((2^a*p^b:ℕ):ℝ) ≤ exp (scale v 1*(↑(i*v+j*N):ℝ)) ∧
      exp (scale v 1*(↑(i*v+j*N):ℝ)) < ((2^a*p^b:ℕ):ℝ)+1 := by
    have h1 : b*1 ≤ v := (Nat.mul_le_mul_left b hs).trans hb'
    have hg : 1*(a*v+b*N) ≤ v*D := by
      rw [← he']; exact (Nat.mul_le_mul_right _ hs).trans hx
    rw [he']
    obtain ⟨hu,hu'⟩ := exp_close (i := a) hv hp hb h1
    rw [pow_one] at hu hu'
    refine ⟨hu,?_⟩
    have hpow : (2:ℝ)^D < (2^D:ℝ)^8 :=
      by simpa using pow_lt_pow_right₀ (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hd.ne') (by decide : 1 < (8:ℕ))
    have ht := hu'.trans_lt ((exp_bound hv hg).trans_lt hpow)
    exact sub_lt_iff_lt_add'.mp ((mul_lt_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^D)^8)).mp
      (by rw [mul_one]; exact ht))
  obtain ⟨h1,h2⟩ := hnear i j hj rfl
  obtain ⟨h3,h4⟩ := hnear i' j' hj' he
  have hle : 2^i*p^j < 2^i'*p^j'+1 := by exact_mod_cast h1.trans_lt h4
  have hle' : 2^i'*p^j' < 2^i*p^j+1 := by exact_mod_cast h3.trans_lt h2
  omega



end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section

abbrev Arr (T S D : ℕ) := Fin T × Fin S → Fin (2^D)
variable {T S D X v x : ℕ}

def coef (a : Arr T S D) : ZeroGrid.Coef T S := fun i => (a i).val

def approx (a : Arr T S D) (v x : ℕ) : ℝ :=
  ∑ i, ((a i).val:ℝ) * ((x:ℝ)^i.1.val * trunc (scale v i.2.val*x) (8*D))

def layer (a : Arr T S D) (v X r : ℕ) : ℝ :=
  ∑ i, ((a i).val:ℝ)*((X:ℝ)^i.1.val *
    ∑ t ∈ range (8*D), if i.1.val + t = r then term (scale v i.2.val*X) t else 0)

theorem layer_pos (a : Arr T S D) (v X r : ℕ) : 0 ≤ layer a v X r := by
  apply sum_nonneg
  intro i _
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun t _ => ?_))
  split
  · exact term_pos (mul_nonneg (scale_pos _ _) (by positivity)) _
  · exact le_rfl

theorem layer_bound (a : Arr T S D) (r : ℕ) (hv : 0 < v) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D) :
    layer a v X r ≤ ((2:ℝ)^D)^4 := by
  let B := (2:ℝ)^D
  have hu (i : Fin T × Fin S) :
      ∑ t ∈ range (8*D), (if i.1.val + t = r then term (scale v i.2.val*X) t else 0) ≤ B := by
    have hp := mul_nonneg (scale_pos v i.2.val) (show 0 ≤ (X:ℝ) by positivity)
    apply le_trans _ ((trunc_le hp (8*D)).trans
      (exp_bound hv ((Nat.mul_le_mul_right _ i.2.isLt.le).trans hs)))
    apply sum_le_sum
    intro t _
    split
    · exact le_rfl
    · exact term_pos hp _
  refine (sum_le_card_nsmul _ _ (B*(B*B)) ?_).trans ?_
  · intro i _
    have h1 : ((a i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a i).isLt.le
    have h2 : (X:ℝ)^i.1.val ≤ B := by
      unfold B
      exact_mod_cast (Nat.pow_le_pow_right hX i.1.isLt.le).trans hx
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu i) (by positivity)) (by positivity)
      |>.trans (mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        (by positivity) (by positivity))
  · simp only [card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    have h : ((T*S:ℕ):ℝ) ≤ B := by unfold B; exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by unfold B; ring)

theorem layer_eq (a : Arr T S D) (v x : ℕ) (hX : 0 < X) :
    (∑ r ∈ range (T+8*D), layer a v X r * ((x:ℝ)/X)^r) = approx a v x := by
  unfold layer approx
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [trunc,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hlt : i.1.val + t ∈ range (T+8*D) := mem_range.mpr
    (Nat.add_lt_add i.1.isLt (mem_range.mp ht))
  rw [sum_eq_single_of_mem (i.1.val+t) hlt]
  · simp only [if_true,term,pow_add,div_pow,mul_pow]
    have hx : (X:ℝ) ≠ 0 := by positivity
    field_simp
  intro b _ hb
  simp [Ne.symm hb]


def code (a : Arr T S D) (v X r : ℕ) := ⌊((2:ℝ)^D)^3*layer a v X r⌋₊

theorem code_bound (a : Arr T S D) (r : ℕ) (hv : 0 < v) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D) (hd : 0 < D) :
    code a v X r < 2^(8*D) := by
  apply (Nat.floor_lt (mul_nonneg (by positivity) (layer_pos a v X r))).mpr
  push_cast
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (layer_bound a r hv hX hx hs hc) (by positivity))
  rw [← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

theorem collide (hv : 0 < v) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S) :
    ∃ a b : Arr T S D, a ≠ b ∧ ∀ r < T+8*D, code a v X r = code b v X r := by
  let F (a : Arr T S D) (r : Fin (T+8*D)) : Fin (2^(8*D)) :=
    ⟨code a v X r.val,code_bound a _ hv hX hx hs hc hd⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Arr,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide)
      (by nlinarith only [Nat.mul_le_mul_left D ht,Nat.mul_le_mul_left D hlo,
        show 0 < D^2 by positivity]))
  exact ⟨a,b,hab,fun r hr => congrArg Fin.val (congrFun he ⟨r,hr⟩)⟩

theorem close_layer (a b : Arr T S D) (r : ℕ) (he : code a v X r = code b v X r) :
    ((2:ℝ)^D)^3 * |layer a v X r - layer b v X r| ≤ 1 := by
  have h1 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^3) (layer_pos a v X r))
  have h2 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^3) (layer_pos b v X r))
  have h3 := Nat.lt_floor_add_one (((2:ℝ)^D)^3*layer a v X r)
  have h4 := Nat.lt_floor_add_one (((2:ℝ)^D)^3*layer b v X r)
  unfold code at he
  rw [he] at h1 h3
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^3),← abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]


theorem close_approx (a b : Arr T S D) (hX : 0 < X) (hx : x ≤ X)
    (hl : T+8*D ≤ 2^D) (he : ∀ r < T+8*D, code a v X r = code b v X r) :
    ((2:ℝ)^D)^3 * |approx a v x - approx b v x| ≤ (2:ℝ)^D := by
  let B := (2:ℝ)^D
  rw [← layer_eq a v x hX,← layer_eq b v x hX,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro r hr
    rw [← sub_mul,abs_mul,← mul_assoc]
    have hx' : (x:ℝ)/X ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hx)
    exact mul_le_one₀ (close_layer a b r (he r (mem_range.mp hr))) (abs_nonneg _)
      (by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by positivity) hx')
  · rw [card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast hl

theorem close_integer {p N i j : ℕ} (a : Arr T S D)
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hj : j*S ≤ v) (hi : i*v+j*N ≤ X) (hX : 0 < X)
    (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D) :
    ((2:ℝ)^D)^8 * |(ZeroGrid.polyVal (coef a) (i*v+j*N) (2^i*p^j) : ℝ)
      - approx a v (i*v+j*N)| ≤ ((2:ℝ)^D)^5 := by
  let B := (2:ℝ)^D
  let x := i*v+j*N
  let y := 2^i*p^j
  have he : (ZeroGrid.polyVal (coef a) x y : ℝ) =
      ∑ r, ((a r).val:ℝ)*((x:ℝ)^r.1.val * (y:ℝ)^r.2.val) := by
    simp [ZeroGrid.polyVal,coef]
  change B^8 * |(ZeroGrid.polyVal (coef a) x y : ℝ) - approx a v x| ≤ B^5
  rw [he,approx,← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (B^4) ?_).trans ?_
  · intro r _
    have hg := close_trunc (i := i) hv hp hb
      ((Nat.mul_le_mul_left j r.2.isLt.le).trans hj) ((Nat.mul_le_mul r.2.isLt.le hi).trans hs)
    have h1 : ((a r).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a r).isLt.le
    have h2 : (x:ℝ)^r.1.val ≤ B := by
      unfold B x
      exact_mod_cast (Nat.pow_le_pow_left hi _).trans ((Nat.pow_le_pow_right hX r.1.isLt.le).trans hx)
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (show 0 ≤ (x:ℝ)^r.1.val by positivity),mul_left_comm,
      mul_left_comm (B^8)]
    exact (mul_le_mul h1 (mul_le_mul h2 hg (by positivity) (by positivity))
      (by positivity) (by positivity)).trans_eq (by unfold B; ring)
  · simp only [card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
    have h : ((T*S:ℕ):ℝ) ≤ B := by unfold B; exact_mod_cast hc
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)



theorem same_integer {B x y : ℝ} {a b : ℤ} (hb : 2 ≤ B)
    (h1 : B^8*|(a:ℝ)-x| ≤ B^5) (h2 : B^8*|(b:ℝ)-y| ≤ B^5)
    (h3 : B^3*|x-y| ≤ B) : a = b := by
  have hp : 0 < B := by linarith
  have h4 : B^3*|(a:ℝ)-x| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < B^5 by positivity)
    rw [mul_one,← mul_assoc,← pow_add]
    exact h1
  have h5 : B^3*|(b:ℝ)-y| ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < B^5 by positivity)
    rw [mul_one,← mul_assoc,← pow_add]
    exact h2
  have h6 : B^3*|(a:ℝ)-b| ≤ 1+B+1 := by
    have ht : |(a:ℝ)-b| ≤ |(a:ℝ)-x|+|x-y|+|(b:ℝ)-y| := by
      rw [abs_sub_comm (b:ℝ) y]
      exact (abs_sub_le _ x _).trans (by linarith only [abs_sub_le x y (b:ℝ)])
    apply (mul_le_mul_of_nonneg_left ht (show 0 ≤ B^3 by positivity)).trans
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add h4 h3) h5
  have ht : 1+B+1 < B^3 := by nlinarith only [hb,mul_le_mul_of_nonneg_right hb (sq_nonneg B)]
  have ha : |(a:ℝ)-b| < 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ B^3 by positivity)
    rw [mul_one]; exact h6.trans_lt ht
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast ha))

theorem near_vanish {p N : ℕ}
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S) :
    ∃ c : ZeroGrid.Coef T S, c ≠ 0 ∧ ∀ i j : ℕ, j*S ≤ v → i*v+j*N ≤ X →
      ZeroGrid.polyVal c (i*v+j*N) (2^i*p^j) = 0 := by
  obtain ⟨a,b,hab,he⟩ := collide hv hX hx hs hc hd ht hlo
  refine ⟨coef a - coef b,?_,?_⟩
  · intro e
    apply hab
    funext i
    exact Fin.ext (Int.ofNat_injective (congrFun (sub_eq_zero.mp e) i))
  intro i j hj hi
  rw [ZeroGrid.poly_sub,sub_eq_zero]
  exact same_integer (by exact_mod_cast (Nat.le_self_pow hd.ne' 2) : (2:ℝ) ≤ 2^D)
    (close_integer a hv hp hb hj hi hX hx hs hc)
    (close_integer b hv hp hb hj hi hX hx hs hc)
    (close_approx a b hX hi (by omega) he)

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Polynomial ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {n m q I J : ℕ} {Z : ℕ × ℕ →+ ℕ} {f : ℚ[X][Y]}

def rect (I J : ℕ) := range I ×ˢ range J
def shift (I J : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (u.2.1+I-u.1.1,u.2.2+J-u.1.2)

def rectZeros (n I J : ℕ) (Z : ℕ × ℕ →+ ℕ) (f : ℚ[X][Y]) :=
  (rect I J).filter fun i => f.evalEval (Z i : ℚ) (yy n i : ℚ) = 0

theorem mem_rect {i : ℕ × ℕ} : i ∈ rect I J ↔ i.1 < I ∧ i.2 < J := by simp [rect]

theorem shift_eq {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u.1 ∈ rect I J) (hv : v.1 ∈ rect I J)
    (he : shift I J u = shift I J v) : u.2 + v.1 = v.2 + u.1 := by
  rw [mem_rect] at hu hv
  simp only [shift,Prod.mk.injEq] at he
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega

theorem shift_coords {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hn : 0 < n)
    (hu : u.1 ∈ rect I J) (hv : v.1 ∈ rect I J) (he : shift I J u = shift I J v) :
    (Z v.1 : ℚ) + ((Z u.2 : ℚ) - Z u.1) = Z v.2 ∧
    (yy n u.2 : ℚ) / yy n u.1 * yy n v.1 = yy n v.2 := by
  have hx := congrArg (Z) (shift_eq hu hv he)
  have hy := congrArg (yy n) (shift_eq hu hv he)
  rw [map_add,map_add] at hx
  rw [yy_add,yy_add] at hy
  constructor
  · have : (Z u.2 : ℚ) + Z v.1 = Z v.2 + (Z u.1 : ℚ) := by exact_mod_cast hx
    linarith only [this]
  · rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (yy_pos hn u.1).ne')]
    exact_mod_cast hy

theorem rect_fiber_bound (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
    ((rectZeros n I J Z f).offDiag.filter fun u => shift I J u = c).card ≤ 2 * degX f * f.natDegree := by
  let F := (rectZeros n I J Z f).offDiag.filter fun u => shift I J u = c
  have hF (u) (hu : u ∈ F) : u.1 ∈ rect I J ∧ u.2 ∈ rect I J ∧ u.1 ≠ u.2 ∧ shift I J u = c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃,hc⟩
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with h|⟨u,hu⟩
  · simp [h]
  let a := (Z u.2 : ℚ) - Z u.1
  let b := (yy n u.2 : ℚ) / yy n u.1
  have hb : 0 < b := div_pos (by exact_mod_cast yy_pos hn _) (by exact_mod_cast yy_pos hn _)
  have hb1 : b ≠ 1 := by
    intro he
    have he1 := (div_eq_one_iff_eq (by exact_mod_cast (yy_pos hn u.1).ne')).mp he
    exact (hF u hu).2.2.1 (yy_inj hn hq hd hq2 (by exact_mod_cast he1.symm))
  let R := resultant f (translate a b f)
  have hR : R ≠ 0 := resultant_nonzero a hb hb1 hf hdeg hr hs hrs
  refine le_trans ?_ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans (sylvester_bound a b f)))
  apply card_le_card_of_injOn (fun v => (Z v.1 : ℚ))
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    obtain ⟨he₁,he₂⟩ := shift_coords (Z := Z) hn (hF u hu).1 (hF v hv).1
      ((hF u hu).2.2.2.trans (hF v hv).2.2.2.symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hR).mpr
    apply resultant_root hdeg (mem_filter.mp h₁).2
    unfold a b
    rw [he₁,he₂]
    exact (mem_filter.mp h₂).2
  intro v hv w hw he
  have he' : v.1 = w.1 := hm (hF v hv).1 (hF w hw).1 (Nat.cast_injective (R := ℚ) he)
  have hsum := shift_eq (hF v hv).1 (hF w hw).1 ((hF v hv).2.2.2.trans (hF w hw).2.2.2.symm)
  rw [he'] at hsum
  exact Prod.ext he' (add_right_cancel hsum)


theorem rect_pair_bound (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (rectZeros n I J Z f).card * (rectZeros n I J Z f).card - (rectZeros n I J Z f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (rectZeros n I J Z f).offDiag, shift I J u ∈ rect (2*I) (2*J) := by
    intro u hu
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hu
    have := mem_rect.mp (mem_filter.mp h₂).1
    apply mem_rect.mpr
    unfold shift
    constructor <;> dsimp <;> omega
  have h := card_le_mul_card_image_of_maps_to hm' _ (fun c _ => rect_fiber_bound hn hm hq hd hq2
    hf hdeg hr hs hrs c)
  rw [offDiag_card,rect,card_product,card_range,card_range] at h
  exact h.trans_eq (by rw [mul_assoc 8 m m,← hIJ]; ring)

theorem rect_single_bound (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree) :
    (rectZeros n I J Z f).card ≤ degX f := by
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have he : f = C (f.coeff f.natDegree)*Y^f.natDegree := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · exact by_contra fun hj => ‹j ≠ f.natDegree› (h j hj)
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff f.natDegree).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn (fun i => (Z i : ℚ))
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [he,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X] at hi'
    exact Multiset.mem_toFinset.mpr ((mem_roots hlead).mpr
      ((mul_eq_zero.mp hi').resolve_right (pow_ne_zero _ (by exact_mod_cast (yy_pos hn i).ne'))))
  intro i hi j hj heq
  exact hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.cast_injective (R := ℚ) heq)

theorem rect_irreducible_zeros (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(rectZeros n I J Z f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) ((rect_single_bound hn hm hf.ne_zero h).trans (by omega))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hj)
    omega
  exact pair_arithmetic hdeg (rect_pair_bound hIJ hn hm hq hd hq2 hf hdeg.ne' hj
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem rect_zero_bound (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(rectZeros n I J Z f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : rectZeros n I J Z x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (Z i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : rectZeros n I J Z (p*a) ⊆ rectZeros n I J Z p ∪ rectZeros n I J Z a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    have h₁ := rect_irreducible_zeros hIJ hn hm hq hd hq2 hp.irreducible hr
    have h₂ := ih ha
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem rect_grid_nonzero (hIJ : I*J = m*m) (hn : 0 < n) (hm : Set.InjOn Z (rect I J)) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ rect I J, f.evalEval (Z i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : rectZeros n I J Z f = rect I J := filter_true_of_mem h
  have hu := rect_zero_bound hIJ hn hm hq hd hq2 hr f hf
  rw [he,rect,card_product,card_range,card_range,hIJ] at hu
  exact hbig.not_ge hu





def abscissa (v N : ℕ) : ℕ × ℕ →+ ℕ where
  toFun i := i.1*v+i.2*N
  map_zero' := by simp
  map_add' i j := by simp only [Prod.fst_add,Prod.snd_add]; ring

theorem real_grid_contradiction {p v N D X S T R : ℕ}
    (hv : 0 < v) (hp : p^v ≤ 2^N) (hb : 2^(8*D)*(2^N-p^v) ≤ 2^N)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (hs : S*X ≤ v*D) (hc : T*S ≤ 2^D)
    (hd : 0 < D) (ht : T ≤ D) (hlo : 100*D ≤ T*S)
    (hS : 0 < S) (hr : 0 < R) (hIJ : I*J = m*m) (hJ : J*S ≤ v)
    (hmax : I*v+J*N ≤ X) (hbig : (2*m+R)*(T+R^2*S) < R*(m*m))
    (hp' : 0 < p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) : False := by
  let Z := abscissa v N
  have hlim (i : ℕ × ℕ) (hi : i ∈ rect I J) : i.2*S ≤ v ∧ i.1*v+i.2*N ≤ X := by
    obtain ⟨h1,h2⟩ := mem_rect.mp hi
    exact ⟨(Nat.mul_le_mul_right _ h2.le).trans hJ,
      (Nat.add_le_add (Nat.mul_le_mul_right _ h1.le) (Nat.mul_le_mul_right _ h2.le)).trans hmax⟩
  have hinj : Set.InjOn Z (rect I J) := by
    intro i hi j hj he
    obtain ⟨hi',hi''⟩ := hlim i hi
    exact yy_inj hp' hq hqp hq2 (value_inj hv hp hb hd hS hi' (hlim j hj).1
      ((Nat.mul_le_mul_left _ hi'').trans hs) he)
  obtain ⟨c,hc',hval⟩ := near_vanish hv hp hb hX hx hs hc hd ht hlo
  obtain ⟨i,hi,hi'⟩ := rect_grid_nonzero hIJ hp' hinj hq hqp hq2 hr (bpoly_nonzero hc')
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X c)
      (Nat.mul_le_mul_left _ (bpoly_Y c)))).trans_lt hbig)
  apply hi'
  rw [bpoly_eval]
  have hzero : ZeroGrid.polyVal c (Z i) (yy p i) = 0 := hval i.1 i.2 (hlim i hi).1 (hlim i hi).2
  rw [hzero,Int.cast_zero]

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid

theorem ratio_ceil {v N : ℕ} (hv : 0 < v) (hn : v ≤ N) :
    ∃ b : ℕ, 0 < b ∧ N ≤ v*b^2 ∧ v*b^2 ≤ 4*N := by
  let a := Nat.sqrt (N/v)
  refine ⟨a+1,by omega,?_,?_⟩
  · apply le_of_lt
    rw [mul_comm v,← Nat.div_lt_iff_lt_mul hv,sq]
    exact Nat.lt_succ_sqrt _
  have he : a*a ≤ N/v := Nat.sqrt_le _
  have hd := (Nat.mul_le_mul_right v he).trans (Nat.div_mul_le_self _ _)
  have ha : 0 < a := Nat.sqrt_pos.mpr (Nat.div_pos hn hv)
  have hu : (a+1)^2 ≤ 4*(a*a) := by nlinarith
  nlinarith only [Nat.mul_le_mul_left v hu,hd]

theorem upper_exp {D : ℕ} (hd : 16 ≤ D) : 128*D ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ d h ih => rw [pow_succ]; omega

theorem large_grid {m R S T : ℕ} (hs : 0 < S) (hr : 0 < R)
    (hm : m = 6*S*R) (ht : T = R^2*S) :
    (2*m+R)*(T+R^2*S) < R*(m*m) := by
  rw [hm,ht]
  have h : 0 < S*R^3 := by positivity
  have hu := Nat.mul_le_mul_left (S*R^3) (show 1 ≤ S from hs)
  nlinarith only [h,hu]

theorem fit_close {v N b L D : ℕ} (hv : 2^40*L^2 ≤ v) (_hl : 2 ≤ L)
    (hb : v*b^2 ≤ 4*N) (hb' : 0 < b) (hd : D = 2^33*b^2*L^2) : 8*D+L ≤ N := by
  rw [hd]
  have h1 := (Nat.mul_le_mul_right (b^2) hv).trans hb
  have h2 : L ≤ L^2*b^2 := (Nat.le_self_pow (by decide) L).trans
    (Nat.le_mul_of_pos_right _ (by positivity))
  nlinarith only [h1,h2]

theorem fit_abscissa {v N b L I J : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hb : v*b^2 ≤ 4*N) (hj : J ≤ N) (hi : I = b^2*J) :
    2*I*v ≤ 2^(4*L) := by
  have hu : 2*I*v ≤ 8*N^2 := by
    rw [hi]
    nlinarith only [Nat.mul_le_mul_right J hb,Nat.mul_le_mul_right N hj]
  refine hu.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL 2)).trans ?_)
  rw [← pow_mul,show (8:ℕ) = 2^3 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


set_option maxHeartbeats 800000 in
theorem near_power {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hb : 2^N-p^v ≤ 2^L) :
    v < 2^40*L^2 := by
  by_contra! hv
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hvn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left hp v).trans h)
  obtain ⟨b,hb',hlo,hhi⟩ := ratio_ceil hv' hvn
  let S := 512*L
  let R := 2048*b
  let T := R^2*S
  let J := 12288*S
  let I := b^2*J
  let m := b*J
  let D := 32768*b^2*S^2
  let X := 2*I*v
  have hS : 0 < S := by unfold S; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hI : 0 < I := by unfold I; positivity
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  have hX : 0 < X := by unfold X; positivity
  have hJS : J*S ≤ v := by
    unfold J S
    nlinarith only [hv,sq_nonneg L]
  have hJN := ((Nat.le_mul_of_pos_right J hS).trans hJS).trans hvn
  have hD' : D = 4*L*T := by unfold D T R S; ring
  have hfit := fit_close hv hl hhi hb' (show D = 2^33*b^2*L^2 by unfold D S; ring)
  have hcost : 2^(8*D)*(2^N-p^v) ≤ 2^N :=
    (Nat.mul_le_mul_left _ hb).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hfit)
  have hxt : X^T ≤ 2^D := by
    rw [hD',pow_mul 2 (4*L)]
    exact Nat.pow_le_pow_left (fit_abscissa hl hnL hhi hJN rfl) _
  have hsx : S*X ≤ v*D := by
    unfold X I J D
    nlinarith only [show 0 ≤ b^2*S^2*v by positivity]
  have hts : T*S = 128*D := by unfold T R D; ring
  have hD16 : 16 ≤ D := by
    unfold D
    have := Nat.one_le_pow 2 b hb'
    have := Nat.one_le_pow 2 S hS
    nlinarith only [Nat.mul_le_mul (Nat.one_le_pow 2 b hb') (Nat.one_le_pow 2 S hS)]
  have htl : T ≤ D := by rw [hD']; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hmax : I*v+J*N ≤ X := by unfold X I; nlinarith only [Nat.mul_le_mul_left J hlo]
  have hbig := large_grid hS hR (show m = 6*S*R by unfold m J R; ring) (show T = R^2*S by rfl)
  exact real_grid_contradiction hv' h hcost hX hxt hsx (hts.trans_le (upper_exp hD16))
    hD htl (by omega) hS hR (show I*J=m*m by unfold I m; ring) hJS hmax hbig
    (by omega) hq hqp hq2

end PrimeCollision.RealGrid

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

theorem separated_power {a n y v L q : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L)
    (hy : 2 ≤ y) (hq : q.Prime) (hqp : q ∣ y) (hq2 : ¬ q ∣ 2)
    (h : 2^n-n = 2^a*y^v) :
    v < 2^40*L^2 := by
  have ha : a ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right (2^a) (by positivity : 0 < y^v)).trans
      (h.symm.trans_le (Nat.sub_le _ _)))
  have he : 2^a*2^(n-a) = 2^n := by rw [← pow_add,Nat.add_sub_of_le ha]
  have hu : y^v ≤ 2^(n-a) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^a)
    rw [he,← h]
    exact Nat.sub_le _ _
  have hb : 2^(n-a) - y^v ≤ n := by
    apply (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^a)).trans
    rw [Nat.mul_sub,he,← h,Nat.sub_sub_self Nat.lt_two_pow_self.le]
  exact RealGrid.near_power hl ((Nat.sub_le n a).trans hnL) hy hq hqp hq2 hu (hb.trans hnL)

theorem two_odd_decomposition {z p : ℕ} (hz : z ≠ 0) (he : z.primeFactors.erase 2 = {p}) :
    z = 2^(z.factorization 2)*p^(oddCount z) := by
  unfold oddCount
  rw [he,sum_singleton]
  have h := Nat.prod_primeFactors_pow_factorization hz
  by_cases h2 : 2 ∈ z.primeFactors
  · rw [← mul_prod_erase _ _ h2,he,prod_singleton] at h
    exact h
  · have h0 : z.factorization 2 = 0 := by
      by_contra hn
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
        (Nat.prime_two.dvd_iff_one_le_factorization hz).mpr (by omega),hz⟩)
    rw [erase_eq_of_notMem h2] at he
    rw [he,prod_singleton] at h
    rwa [h0,pow_zero,one_mul]

theorem one_odd_count {n L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L)
    (hc : ((2^n-n).primeFactors.erase 2).card ≤ 1) :
    oddCount (2^n-n) ≤ 2^40*L^2 := by
  rcases Nat.eq_zero_or_pos ((2^n-n).primeFactors.erase 2).card with he|he
  · simp [oddCount,card_eq_zero.mp he]
  obtain ⟨p,hp⟩ := card_eq_one.mp (show ((2^n-n).primeFactors.erase 2).card = 1 by omega)
  have hmem : p ∈ (2^n-n).primeFactors.erase 2 := hp.symm ▸ mem_singleton_self _
  obtain ⟨hp2,hp'⟩ := mem_erase.mp hmem
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hh : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_two.dvd_iff_eq hpr.ne_one).mp hd).symm
  exact (separated_power hl hnL hpr.two_le hpr (dvd_refl p) hh
    (two_odd_decomposition (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne' hp)).le



theorem fifth_log {l : ℕ} (hl : 128 ≤ l) : 2^85 * (l+1)^5 < 2^l := by
  induction l,hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 128*(l+1+1) ≤ 129*(l+1)) 5
    rw [mul_pow 128,mul_pow 129] at h
    have h2 := (h.trans (Nat.mul_le_mul_right _ (by decide : 129^5 ≤ 128^5*2)))
    apply Nat.lt_of_mul_lt_mul_left (a := 128^5)
    rw [pow_succ 2 l]
    nlinarith only [Nat.mul_le_mul_left (2^85) h2,ih]

theorem count_large {L : ℕ} (hl : 2 ≤ L) :
    (16*(2^40*L^2)^2+4)*L + 4*(2^40*L^2)+4 ≤ 2^85*L^5 := by
  have hh := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 5)
  have h1 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  nlinarith only [h1,hh,hl]

theorem primitive_of_one_odd (hc : okRelations = true) {n : ℕ}
    (hn : 2^128 ≤ n) (h : ((2^n-n).primeFactors.erase 2).card ≤ 1) :
    ∃ p : ℕ, Prim n p := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide) hn
  let L := Nat.log 2 n+1
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hl : 2 ≤ L := by unfold L; omega
  have hnL : n ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) _).le
  by_contra hbad
  have hu := growing_bound hc hn' hnL (by positivity) (one_odd_count hl hnL h) hbad
  exact ((hu.trans (count_large hl)).trans_lt (fifth_log hlog)).not_ge (Nat.pow_log_le_self _ hn'.ne')

end PrimeCollision

namespace PrimeCollision.TranslateDet
open Polynomial Finset Matrix
noncomputable section

variable {R : Type} [CommRing R] [IsDomain R] [DecidableEq R] {S T : ℕ}

def nz (f : R[X]) := if f = 0 then (1:R[X]) else f

theorem nz_ne (f : R[X]) : nz f ≠ 0 := by
  unfold nz
  split <;> simp [*]

omit [IsDomain R] in
theorem nz_degree (f : R[X]) : (nz f).natDegree = f.natDegree := by
  unfold nz
  split <;> simp [*]

def column (F : Fin S → R[X]) (a b : Fin S → R) : Matrix (Fin S) (Fin S) R[X] :=
  Matrix.of fun i j => C (b i^j.val) * taylor (a i) (nz (F j))

theorem entry_degree (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (i j : Fin S) :
    (column F a b i j).natDegree = (F j).natDegree := by
  rw [column,Matrix.of_apply,natDegree_C_mul (pow_ne_zero _ (hb i)),natDegree_taylor,nz_degree]

theorem entry_lead (F : Fin S → R[X]) (a b : Fin S → R) (i j : Fin S) :
    (column F a b i j).leadingCoeff = (nz (F j)).leadingCoeff * vandermonde b i j := by
  rw [column,Matrix.of_apply,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_taylor,vandermonde_apply,mul_comm]

theorem entry_ne (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (i j : Fin S) : column F a b i j ≠ 0 := by
  rw [← leadingCoeff_ne_zero,entry_lead,vandermonde_apply]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr (nz_ne _)) (pow_ne_zero _ (hb i))

theorem column_top (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0) :
    (column F a b).det.coeff (∑ j, (F j).natDegree) =
      (∏ j, (nz (F j)).leadingCoeff) * (vandermonde b).det := by
  rw [← det_mul_row,det_apply,det_apply,finsetSum_coeff]
  apply sum_congr rfl
  intro σ _
  rw [coeff_smul]
  have he : (∏ j, column F a b (σ j) j).natDegree = ∑ j, (F j).natDegree := by
    rw [natDegree_prod _ _ (fun j _ => entry_ne _ _ _ hb _ _)]
    simp only [entry_degree F a b hb]
  rw [← he,← leadingCoeff,leadingCoeff_prod]
  simp only [entry_lead,Matrix.of_apply]

theorem column_nonzero (F : Fin S → R[X]) (a b : Fin S → R) (hb : ∀ i, b i ≠ 0)
    (hinj : Function.Injective b) : (column F a b).det ≠ 0 := by
  intro he
  have h := column_top F a b hb
  rw [he,coeff_zero] at h
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => leadingCoeff_ne_zero.mpr (nz_ne _)))
    (det_vandermonde_ne_zero_iff.mpr hinj) h.symm

omit [IsDomain R] [DecidableEq R] in
theorem det_degree (M : Matrix (Fin S) (Fin S) R[X])
    (hb : ∀ i j, (M i j).natDegree ≤ T) : M.det.natDegree ≤ S*T := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_card_nsmul _ _ T (fun i _ => hb (σ i) i)).trans_eq (by simp)



omit [IsDomain R] [DecidableEq R] in
theorem eval_shift (φ : R →+* ℚ) (a : R) (u : ℚ) (f : R[X]) :
    eval₂ φ u (taylor a f) = eval₂ φ (u+φ a) f := by
  rw [taylor_apply,eval₂_eq_eval_map,eval₂_eq_eval_map,map_comp,eval_comp]
  simp

omit [IsDomain R] in
theorem column_root (φ : R →+* ℚ) (F : Fin S → R[X]) (a b : Fin S → R)
    (x y : ℚ) (hy : y ≠ 0) (hne : ∃ j, F j ≠ 0)
    (he : ∀ i, ∑ j : Fin S, eval₂ φ (x+φ (a i)) (F j) * (φ (b i)*y)^j.val = 0) :
    eval₂ φ x (column F a b).det = 0 := by
  let v (j : Fin S) := if F j = 0 then (0:ℚ) else y^j.val
  have hv : v ≠ 0 := by
    obtain ⟨j,hj⟩ := hne
    intro h
    have h0 := congrFun h j
    exact (pow_ne_zero _ hy) (by simpa [v,hj] using h0 : y^j.val = 0)
  let ψ := eval₂RingHom φ x
  change ψ _ = _
  rw [RingHom.map_det]
  by_contra h
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  funext i
  change ∑ j, ψ (column F a b i j) * v j = 0
  rw [← he i]
  apply sum_congr rfl
  intro j _
  rw [column,Matrix.of_apply,map_mul]
  by_cases hj : F j = 0
  · simp [hj,v]
  simp only [v,nz,if_neg hj,ψ,coe_eval₂RingHom,eval₂_C,eval_shift,map_pow,mul_pow]
  ring



end
end PrimeCollision.TranslateDet

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {f g : ℚ[X][Y]}

theorem degX_iff {A : ℕ} : degX f ≤ A ↔ ∀ i, (f.coeff i).natDegree ≤ A := by
  refine ⟨fun h i => (degX_coeff _ _).trans h,fun h => ?_⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_swap,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hj)

theorem swap_eval (x y : ℚ) (f : ℚ[X][Y]) :
    (Bivariate.swap f).evalEval x y = f.evalEval y x := by
  rw [← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap,coe_aevalAeval_eq_evalEval]

theorem taylor_eval₂ (u : ℚ[X]) (x y : ℚ) (f : ℚ[X][Y]) :
    (taylor u f).evalEval x y = f.evalEval x (y+u.eval x) := by
  rw [← eval₂_evalRingHom]
  exact TranslateDet.eval_shift (evalRingHom x) _ _ _

theorem degX_taylor (f : ℚ[X][Y]) (u : ℚ[X]) :
    degX (taylor u f) ≤ degX f + f.natDegree * u.natDegree := by
  unfold degX
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum,map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [taylor_mul,taylor_C,taylor_X_pow,map_mul,Bivariate.swap_C,map_pow,map_add,
    Bivariate.swap_Y,Bivariate.swap_C]
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  · exact natDegree_map_le.trans (degX_coeff f i)
  rw [natDegree_pow]
  apply Nat.mul_le_mul hi'
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) natDegree_map_le

def tx (a : ℚ[X]) (f : ℚ[X][Y]) := Bivariate.swap (taylor a (Bivariate.swap f))

theorem tx_eval (x y : ℚ) (a : ℚ[X]) (f : ℚ[X][Y]) :
    (tx a f).evalEval x y = f.evalEval (x+a.eval y) y := by
  rw [tx,swap_eval,taylor_eval₂,swap_eval]

theorem tx_X (a : ℚ[X]) (f : ℚ[X][Y]) : degX (tx a f) = degX f := by
  rw [tx,degX,Bivariate.swap_swap_apply,natDegree_taylor]; rfl

theorem tx_Y (a : ℚ[X]) (f : ℚ[X][Y]) :
    (tx a f).natDegree ≤ f.natDegree + degX f * a.natDegree := by
  have h := degX_taylor (Bivariate.swap f) a
  unfold degX at h
  rw [Bivariate.swap_swap_apply] at h
  exact h

def move (a b : ℚ) (f : ℚ[X][Y]) := taylor (C b) (tx (C a) f)

theorem move_eval (x y a b : ℚ) (f : ℚ[X][Y]) :
    (move a b f).evalEval x y = f.evalEval (x+a) (y+b) := by
  rw [move,taylor_eval₂,tx_eval,eval_C,eval_C]

theorem move_X (a b : ℚ) (f : ℚ[X][Y]) : degX (move a b f) ≤ degX f := by
  apply (degX_taylor _ _).trans
  rw [natDegree_C,tx_X,mul_zero,add_zero]

theorem move_Y (a b : ℚ) (f : ℚ[X][Y]) : (move a b f).natDegree ≤ f.natDegree := by
  rw [move,natDegree_taylor]
  simpa using tx_Y (C a) f



theorem line_eval (u w : ℚ[X]) (f : ℚ[X][Y]) (t : ℚ) :
    (f.aevalAeval u w).eval t = f.evalEval (u.eval t) (w.eval t) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,eval_add,hf,hg,evalEval_add]
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aevalAeval_C,aevalAeval_Y,
      eval_mul,eval_pow,evalEval_mul,evalEval_pow,evalEval_C,evalEval_X]
    rw [aeval_def,algebraMap_eq,← comp,eval_comp]

theorem line_zero {a b x y : ℚ} (hd : f ∣ move a b f) (he : f.evalEval x y = 0) (t : ℚ) :
    f.evalEval (x+t*a) (y+t*b) = 0 := by
  have hu (i : ℕ) : f.evalEval (x+i*a) (y+i*b) = 0 := by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      have h := evalEval_dvd (x+i*a) (y+i*b) hd
      rw [ih,zero_dvd_iff,move_eval] at h
      push_cast
      rw [add_mul,add_mul,one_mul,one_mul,← add_assoc,← add_assoc]
      exact h
  let g := f.aevalAeval (C x + X*C a) (C y + X*C b)
  have hg (r : ℚ) : g.eval r = f.evalEval (x+r*a) (y+r*b) := by
    simp only [g,line_eval,eval_add,eval_mul,eval_C,eval_X]
  have hz : g = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨i,rfl⟩
    exact (hg i).trans (hu i)
  rw [← hg,hz,eval_zero]

theorem section_ne (hf : f ≠ 0) :
    ∃ x : ℚ, f.map (evalRingHom x) ≠ 0 := by
  by_contra! h
  apply hf
  apply Polynomial.ext
  intro i
  apply Polynomial.funext
  intro x
  have he := congrArg (fun g : ℚ[X] => g.coeff i) (h x)
  simp only [coeff_map,coe_evalRingHom,coeff_zero] at he
  rw [coeff_zero,eval_zero]
  exact he


theorem move_degree (a b : ℚ) (f : ℚ[X][Y]) :
    (resultant f (move a b f)).natDegree ≤ 2 * degX f * f.natDegree := by
  let g := move a b f
  have hentry : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ degX f := by
    intro i j
    induction j using Fin.addCases
    · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact (degX_coeff g _).trans (move_X a b f)
      · simp
    · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact degX_coeff _ _
      · simp
  rw [resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun i _ => hentry (σ i) i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (degX f) (move_Y a b f)]


theorem move_nonzero (a b : ℚ) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ¬ f ∣ move a b f) : resultant f (move a b f) ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ := algebraMap ℚ[X] K
  have hφ := IsFractionRing.injective ℚ[X] K
  have hp := hf.isPrimitive hdeg
  have hir : Irreducible (f.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hc : IsCoprime (f.map φ) ((move a b f).map φ) :=
    hir.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hnd)
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])


theorem move_root {x y a b : ℚ} {f : ℚ[X][Y]} (hdeg : f.natDegree ≠ 0)
    (hf : f.evalEval x y = 0) (hg : f.evalEval (x+a) (y+b) = 0) :
    (resultant f (move a b f)).IsRoot x := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f (move a b f)
    le_rfl le_rfl (Or.inl hdeg)
  have h := congrArg (evalEval x y) he
  rw [evalEval_add,evalEval_mul,evalEval_mul,move_eval,hf,hg,evalEval_C,zero_mul,
    zero_mul,zero_add] at h
  exact h.symm



end
end PrimeCollision.Plane

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section

abbrev Point := ℚ × ℚ
def delta (u : Point × Point) := u.2 - u.1
def sol (P : Finset Point) (f : ℚ[X][Y]) :=
  P.filter fun t => f.evalEval t.1 t.2 = 0

structure Thin (P : Finset Point) (H : ℕ) : Prop where
  inj : Set.InjOn (fun t : Point => t.1) ↑P
  lines : ∀ a b : ℚ, (P.filter fun t => t.2 = a*t.1+b).card ≤ H
  few : (P.offDiag.image delta).card ≤ 8*P.card
  big : 128*H^2 ≤ P.card

variable {P : Finset Point} {H : ℕ} {f : ℚ[X][Y]}

theorem invariant_count (ht : Thin P H) (hf : f ≠ 0)
    {a b : ℚ} (ha : a ≠ 0) (hd : f ∣ move a b f) :
    (sol P f).card ≤ H*f.natDegree := by
  obtain ⟨x,hx⟩ := section_ne hf
  let φ (t : Point) := t.2+(x-t.1)/a*b
  let g := f.map (evalRingHom x)
  have him : ∀ t ∈ sol P f, φ t ∈ g.roots.toFinset := by
    intro t ht
    have h := line_zero hd (mem_filter.mp ht).2 ((x-t.1)/a)
    rw [div_mul_cancel₀ _ ha,add_sub_cancel] at h
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hx).mpr
    unfold IsRoot
    rw [← eval₂_eq_eval_map,eval₂_evalRingHom]
    exact h
  apply le_trans _ (Nat.mul_le_mul_left H ((Multiset.toFinset_card_le g.roots).trans
    ((card_roots' _).trans natDegree_map_le)))
  apply card_le_mul_card_image_of_maps_to him
  intro y _
  apply le_trans _ (ht.lines (b/a) (y-x/a*b))
  apply card_le_card
  intro t ht
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp h1).1,?_⟩
  rw [← h2]
  unfold φ
  ring

theorem const_count (ht : Thin P H) (hf : f ≠ 0) (hd : f.natDegree = 0) :
    (sol P f).card ≤ degX f := by
  have h0 := eq_C_of_natDegree_eq_zero hd
  have hn : f.coeff 0 ≠ 0 := fun e => hf (h0.trans (by rw [e,map_zero]))
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff 0).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn Prod.fst
  · intro t h
    have he := (mem_filter.mp h).2
    rw [h0,evalEval_C] at he
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr he)
  intro t ht' u hu he
  exact ht.inj (mem_filter.mp ht').1 (mem_filter.mp hu).1 he

theorem moved_fiber (ht : Thin P H) (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    (hnd : ∀ a b : ℚ, a ≠ 0 → ¬ f ∣ move a b f) (c : Point) :
    ((sol P f).offDiag.filter fun u => delta u = c).card ≤ 2*degX f*f.natDegree := by
  let S := (sol P f).offDiag.filter fun u => delta u = c
  have info (u) (hu : u ∈ S) : u.1 ∈ P ∧ u.2 ∈ P ∧ u.1 ≠ u.2 ∧ u.2 = u.1+c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h1).1,(mem_filter.mp h2).1,h3,by rw [← hc,delta,add_sub_cancel]⟩
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with he|⟨u,hu⟩
  · simp [he]
  have ha : c.1 ≠ 0 := by
    obtain ⟨h1,h2,h3,h4⟩ := info u hu
    intro he
    exact h3 (ht.inj h1 h2 (by simp only [h4,Prod.fst_add,he,add_zero]))
  let g := resultant f (move c.1 c.2 f)
  have hne : g ≠ 0 := move_nonzero _ _ hf hdeg (hnd _ _ ha)
  refine le_trans ?_ ((Multiset.toFinset_card_le g.roots).trans
    ((card_roots' _).trans (move_degree c.1 c.2 f)))
  apply card_le_card_of_injOn (fun u => u.1.1)
  · intro v hv
    obtain ⟨h1,h2,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hne).mpr
    apply move_root hdeg (mem_filter.mp h1).2
    have he := (mem_filter.mp h2).2
    rw [(info v hv).2.2.2] at he
    exact he
  intro v hv w hw he
  have he' := ht.inj (info v hv).1 (info w hw).1 he
  exact Prod.ext he' (by rw [(info v hv).2.2.2,(info w hw).2.2.2,he'])


theorem count_arith {A B p m H : ℕ} (ha : 0 < B) (hp : 128*H^2 ≤ p)
    (hm : m ≤ p) (hh : m*m-m ≤ 16*A*B*p) :
    H*m ≤ (A+B)*p := by
  have h1 : m^2 ≤ 17*(A+B)^2*p := by
    have h0 : 1 ≤ (A+B)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith only [Nat.sub_le_iff_le_add.mp hh,hm,Nat.mul_le_mul_right p h0,Nat.mul_le_mul_right p
      (show A*B ≤ (A+B)^2 by nlinarith)]
  apply le_of_not_gt
  intro he
  have hs := Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)
  nlinarith only [hs,Nat.mul_le_mul_left (H^2) h1,Nat.mul_le_mul_right ((A+B)^2*p) hp,
    Nat.zero_le (H^2*(A+B)^2*p)]

theorem irred_count (ht : Thin P H) (hf : Irreducible f) :
    H*(sol P f).card ≤ (degX f+f.natDegree)*P.card := by
  have hp : H ≤ P.card := by have := ht.big; nlinarith [Nat.le_self_pow (by decide : 2 ≠ (0:ℕ)) H]
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg|hdeg
  · rw [hdeg,add_zero,mul_comm]
    exact Nat.mul_le_mul (const_count ht hf.ne_zero hdeg) hp
  by_cases hnd : ∀ a b : ℚ, a ≠ 0 → ¬ f ∣ move a b f
  · apply count_arith hdeg ht.big (card_le_card (filter_subset _ _))
    have him : ∀ u ∈ (sol P f).offDiag, delta u ∈ P.offDiag.image delta := by
      intro u hu
      obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
      exact mem_image.mpr ⟨u,mem_offDiag.mpr
        ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃⟩,rfl⟩
    have he := card_le_mul_card_image_of_maps_to him _
      (fun c _ => moved_fiber ht hf hdeg.ne' hnd c)
    rw [offDiag_card] at he
    exact (he.trans (Nat.mul_le_mul_left _ ht.few)).trans_eq (by ring)
  push Not at hnd
  obtain ⟨a,b,ha,hd⟩ := hnd
  apply (Nat.mul_le_mul_left H (invariant_count ht hf.ne_zero ha hd)).trans
  have hu : H^2 ≤ P.card := by have := ht.big; omega
  nlinarith only [Nat.mul_le_mul_right f.natDegree hu,Nat.zero_le (degX f*P.card)]



theorem all_count (ht : Thin P H) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    H*(sol P f).card ≤ (degX f+f.natDegree)*P.card := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : sol P x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom i.1 i.2)).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : sol P (p*a) ⊆ sol P p ∪ sol P a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    exact (Nat.mul_le_mul_left H hu).trans (by
      rw [mul_add]
      exact (Nat.add_le_add (irred_count ht hp.irreducible) (ih ha)).trans_eq (by ring))

theorem find_line {P : Finset Point} (hinj : Set.InjOn (fun t : Point => t.1) ↑P)
    (hfew : (P.offDiag.image delta).card ≤ 8*P.card) (hbig : 128*H^2 ≤ P.card)
    (hf : f ≠ 0) (hdeg : degX f + f.natDegree < H)
    (hz : ∀ t ∈ P, f.evalEval t.1 t.2 = 0) :
    ∃ a b : ℚ, H < (P.filter fun t => t.2 = a*t.1+b).card := by
  by_contra! h
  have ht : Thin P H := ⟨hinj,h,hfew,hbig⟩
  have hh := all_count ht f hf
  have he : sol P f = P := filter_true_of_mem hz
  rw [he] at hh
  have hH : 0 < H := by omega
  exact (Nat.mul_lt_mul_of_pos_right hdeg (lt_of_lt_of_le (by positivity) hbig)).not_ge hh

end
end PrimeCollision.Plane

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid
open scoped Polynomial.Bivariate
noncomputable section

def shear (c : ℚ) (t : Point) : Point := (t.1+c*t.2,t.2)

theorem shear_exists (P : Finset Point) :
    ∃ c : ℚ, Set.InjOn (fun t : Point => t.1) ↑(P.image (shear c)) := by
  let S := (P ×ˢ P).image (fun t => (t.2.1-t.1.1)/(t.1.2-t.2.2))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset S
  refine ⟨c,?_⟩
  intro s hs t ht he
  obtain ⟨s,hs1,rfl⟩ := mem_image.mp hs
  obtain ⟨t,ht1,rfl⟩ := mem_image.mp ht
  simp only [shear] at he
  apply Prod.ext he
  change s.2 = t.2
  by_contra h
  apply hc
  exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨hs1,ht1⟩,
    (div_eq_iff (sub_ne_zero.mpr h)).mpr (by linarith only [he])⟩

theorem shear_inj (c : ℚ) : Function.Injective (shear c) := by
  intro s t h
  simp only [shear,Prod.mk.injEq] at h
  exact Prod.ext (by linarith only [h.1,congrArg (c*·) h.2]) h.2

theorem shear_delta (P : Finset Point) (c : ℚ) :
    ((P.image (shear c)).offDiag.image delta).card ≤ (P.offDiag.image delta).card := by
  apply le_trans _ (card_image_le (s := P.offDiag.image delta) (f := shear c))
  apply card_le_card
  intro x hx
  obtain ⟨⟨s,t⟩,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,ht,hne⟩ := mem_offDiag.mp hu
  obtain ⟨s',hs',es⟩ := mem_image.mp hs
  obtain ⟨t',ht',et⟩ := mem_image.mp ht
  change shear c s' = s at es
  change shear c t' = t at et
  subst s t
  have hne' : s' ≠ t' := fun he => hne (congrArg (shear c) he)
  refine mem_image.mpr ⟨delta (s',t'),mem_image.mpr ⟨(s',t'),
    mem_offDiag.mpr ⟨hs',ht',hne'⟩,rfl⟩,?_⟩
  ext <;> simp only [delta,shear,Prod.fst_sub,Prod.snd_sub]; ring

theorem shear_poly_ne (c : ℚ) {f : ℚ[X][Y]} (hf : f ≠ 0) :
    tx (C (-c)*X) f ≠ 0 := by
  intro h
  unfold tx at h
  have hh := (map_eq_zero_iff _ Bivariate.swap.injective).mp h
  rw [taylor_eq_zero] at hh
  exact hf ((map_eq_zero_iff _ Bivariate.swap.injective).mp hh)

def Aligned (s : Finset Point) : Prop :=
  (∃ a b : ℚ, ∀ t ∈ s, t.1 = a*t.2+b) ∨ (∃ b : ℚ, ∀ t ∈ s, t.2 = b)

theorem aligned_points {P : Finset Point} {H : ℕ} {f : ℚ[X][Y]}
    (hfew : (P.offDiag.image delta).card ≤ 8*P.card) (hbig : 128*H^2 ≤ P.card)
    (hf : f ≠ 0) (hdeg : 2*degX f + f.natDegree < H)
    (hz : ∀ t ∈ P, f.evalEval t.1 t.2 = 0) :
    ∃ s ⊆ P, H < s.card ∧ Aligned s := by
  obtain ⟨c,hc⟩ := shear_exists P
  have hcard := card_image_of_injective P (shear_inj c)
  have hdeg' : degX (tx (C (-c)*X) f) + (tx (C (-c)*X) f).natDegree < H := by
    have hu := tx_Y (C (-c)*X) f
    have hd := (natDegree_C_mul_le (-c) X).trans (natDegree_X_le)
    have he := Nat.mul_le_mul_left (degX f) hd
    rw [tx_X]
    omega
  have hz' : ∀ t ∈ P.image (shear c), (tx (C (-c)*X) f).evalEval t.1 t.2 = 0 := by
    intro t ht
    obtain ⟨t,ht1,rfl⟩ := mem_image.mp ht
    simp only [shear,tx_eval,eval_mul,eval_C,eval_X]
    rw [show t.1+c*t.2 + -c*t.2 = t.1 by ring]
    exact hz t ht1
  obtain ⟨a,b,hline⟩ := find_line hc (by rw [hcard]; exact (shear_delta P c).trans hfew)
    (by rwa [hcard]) (shear_poly_ne c hf) hdeg' hz'
  let Q := P.filter fun t => t.2 = a*(t.1+c*t.2)+b
  refine ⟨Q,filter_subset _ _,?_,?_⟩
  · rw [filter_image] at hline
    exact hline.trans_le card_image_le
  by_cases ha : a = 0
  · right
    refine ⟨b,fun t ht => ?_⟩
    simpa [ha] using (mem_filter.mp ht).2
  left
  refine ⟨1/a-c,-b/a,fun t ht => ?_⟩
  field_simp
  nlinarith only [(mem_filter.mp ht).2]



end
end PrimeCollision.Plane

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V] {D : ℕ}

def combo (W : U → V → ℝ) (a : U → Fin (2^D)) (j : V) : ℝ :=
  ∑ i, ((a i).val:ℝ)*W i j

omit [Fintype V] in
theorem combo_nonneg {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j) (a : U → Fin (2^D)) (j : V) :
    0 ≤ combo W a j :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (hw _ _)

omit [Fintype V] in
theorem combo_lt {W : U → V → ℝ} (hw : ∀ i j, W i j ≤ ((2:ℝ)^D)^6)
    (hc : Fintype.card U ≤ 2^D) (hd : 0 < D) (a : U → Fin (2^D)) (j : V) :
    ((2:ℝ)^D)^3 * combo W a j < ((2:ℝ)^D)^12 := by
  let B := (2:ℝ)^D
  have hh : 1 < B := one_lt_pow₀ (by norm_num) hd.ne'
  have hu : (Fintype.card U:ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have he : combo W a j ≤ B^8 := by
    refine (sum_le_card_nsmul _ _ (B*B^6) ?_).trans ?_
    · intro i _
      have ha : ((a i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (a i).isLt.le
      exact (mul_le_mul_of_nonneg_left (hw i j) (by positivity)).trans
        (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (by ring)
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B^3)).trans_lt
  rw [← pow_add]
  exact pow_lt_pow_right₀ hh (by decide)

theorem combo_collision {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hw' : ∀ i j, W i j ≤ ((2:ℝ)^D)^6) (hc : Fintype.card U ≤ 2^D) (hd : 0 < D)
    (hdim : 12*Fintype.card V < Fintype.card U) :
    ∃ a b : U → Fin (2^D), a ≠ b ∧ ∀ j, ((2:ℝ)^D)^3 * |combo W a j-combo W b j| ≤ 1 := by
  classical
  let B := (2:ℝ)^D
  let F (a : U → Fin (2^D)) (j : V) : Fin ((2^D)^12) := ⟨⌊B^3*combo W a j⌋₊,by
    apply (Nat.floor_lt (mul_nonneg (by positivity) (combo_nonneg hw _ _))).mpr
    unfold B
    push_cast
    exact combo_lt hw' hc hd a j⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by
      rw [mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hdim hd))
  refine ⟨a,b,hab,fun j => ?_⟩
  have h : ⌊B^3*combo W a j⌋₊ = ⌊B^3*combo W b j⌋₊ := congrArg Fin.val (congrFun he j)
  have h1 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ B^3) (combo_nonneg hw a j))
  have h2 := Nat.floor_le (mul_nonneg (by positivity : 0 ≤ B^3) (combo_nonneg hw b j))
  have h3 := Nat.lt_floor_add_one (B^3*combo W a j)
  have h4 := Nat.lt_floor_add_one (B^3*combo W b j)
  rw [h] at h1 h3
  change B^3 * _ ≤ _
  rw [← abs_of_nonneg (by positivity : 0 ≤ B^3),← abs_mul,mul_sub,abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]


theorem rank_drop {W : U → V → ℝ} (hw : ∀ i j, 0 ≤ W i j)
    (hw' : ∀ i j, W i j ≤ ((2:ℝ)^D)^6) (hc : Fintype.card U ≤ 2^D) (hd : 0 < D)
    (hdim : 12*Fintype.card V < Fintype.card U) :
    ∃ c : U → ℤ, c ≠ 0 ∧ ∀ (z : U → ℕ) (u : V → ℝ),
    (∀ j, 0 ≤ u j) → (∀ j, u j ≤ 1) →
    (∀ i, ((2:ℝ)^D)^5 * |(z i:ℝ) - ∑ j, W i j * u j| ≤ 1) →
    ∑ i, c i * (z i:ℤ) = 0 := by
  obtain ⟨a,b,hab,he⟩ := combo_collision hw hw' hc hd hdim
  refine ⟨fun i => ((a i).val:ℤ) - (b i).val,?_,?_⟩
  · intro h
    apply hab
    funext i
    exact Fin.ext (Int.ofNat_injective (sub_eq_zero.mp (congrFun h i)))
  intro z u hu hu' hz
  let B := (2:ℝ)^D
  have hU : (Fintype.card U:ℝ) ≤ B := by unfold B; exact_mod_cast hc
  have hV : (Fintype.card V:ℝ) ≤ B := by
    unfold B; exact_mod_cast (show Fintype.card V ≤ 2^D by omega)
  have hnear (d : U → Fin (2^D)) :
      B^8 * |((∑ i, ((d i).val:ℤ) * z i:ℤ):ℝ) - ∑ j, combo W d j * u j| ≤ B^5 := by
    push_cast
    unfold combo
    simp only [sum_mul]
    rw [sum_comm (s := univ (α := V)), ← sum_sub_distrib,
      show B^8 = B^3 * B^5 by ring, mul_assoc]
    suffices h : B^5 * |∑ i, (((d i).val:ℝ) * z i -
        ∑ j, ((d i).val:ℝ)*W i j*u j)| ≤ B^2 from
      (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ B ?_).trans ?_
    · intro i _
      simp only [mul_assoc, ← mul_sum, ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (d i).val)]
      rw [mul_left_comm]
      have h1 : ((d i).val:ℝ) ≤ B := by unfold B; exact_mod_cast (d i).isLt.le
      exact (mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _)).trans (by simpa using h1)
    rw [card_univ,nsmul_eq_mul,sq]; exact mul_le_mul_of_nonneg_right hU (by positivity)
  simp only [sub_mul,sum_sub_distrib,sub_eq_zero]
  apply same_integer (by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2) : 2 ≤ B)
    (hnear a) (hnear b)
  rw [← sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)) ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro j _
    rw [← sub_mul,abs_mul,abs_of_nonneg (hu j),← mul_assoc]
    exact mul_le_one₀ (he j) (hu _) (hu' _)
  rw [card_univ,nsmul_eq_mul,mul_one]; exact hV

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {T S D X x : ℕ}

def axis (D X : ℕ) (θ : ℝ) (a r : ℕ) : ℝ := (X:ℝ)^a *
    ∑ t ∈ range (16*D), if a + t = r then term (θ*X) t else 0

theorem axis_nonneg {θ : ℝ} (ht : 0 ≤ θ) (a r : ℕ) : 0 ≤ axis D X θ a r := by
  refine mul_nonneg (by positivity) (sum_nonneg fun t _ => ?_)
  split
  · exact term_pos (by positivity) _
  · exact le_rfl

theorem axis_bound {θ : ℝ} (ht : 0 ≤ θ) (hB : exp (θ*X) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hx : X^T ≤ 2^D) (a : Fin T) (r : ℕ) :
    axis D X θ a.val r ≤ ((2:ℝ)^D)^2 := by
  have h1 : (X:ℝ)^a.val ≤ 2^D := by
    exact_mod_cast (Nat.pow_le_pow_right hX a.isLt.le).trans hx
  unfold axis
  rw [sq]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply le_trans _ ((trunc_le (by positivity) (16*D)).trans hB)
  apply sum_le_sum
  intro t _
  split
  · exact le_rfl
  · exact term_pos (by positivity) _

theorem axis_eval (D : ℕ) (θ : ℝ) (a : Fin T) (x : ℕ) (hX : 0 < X) :
    (∑ r : Fin (T+16*D), axis D X θ a.val r.val * ((x:ℝ)/X)^r.val) =
      (x:ℝ)^a.val * trunc (θ*x) (16*D) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => axis D X θ a.val r * ((x:ℝ)/X)^r)]
  simp only [axis,trunc,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  have hlt : a.val + t ∈ range (T+16*D) := mem_range.mpr
    (Nat.add_lt_add a.isLt (mem_range.mp ht))
  rw [sum_eq_single_of_mem (a.val+t) hlt]
  · simp only [if_true,term,pow_add,div_pow,mul_pow]
    have hx : (X:ℝ) ≠ 0 := by positivity
    field_simp
  intro b _ hb
  simp [Ne.symm hb]

def Good (D y s : ℕ) (r : ℝ) : Prop :=
  ((2:ℝ)^D)^16 * |exp r - (y:ℝ)^s| ≤ exp r

theorem approx_tail {u : ℝ} (hu : 0 ≤ u) (h : exp u ≤ (2:ℝ)^D) :
    ((2:ℝ)^D)^16 * (exp u - trunc u (16*D)) ≤ ((2:ℝ)^D)^2 := by
  have ht := tail_bound hu (16*D)
  rw [mul_comm 16 D,pow_mul,mul_comm D 16] at ht
  exact ht.trans (pow_le_pow_left₀ (exp_pos _).le h 2)

theorem approx_two {u v t m : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hg : Good D y s (u+v)) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(trunc u (16*D)*t)| ≤ 1 := by
  let B := (2:ℝ)^D
  have hb : 2 ≤ B := by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2)
  have h1 : 1 ≤ B := by linarith only [hb]
  have h2 := trunc_le hu (16*D)
  have h3 := approx_tail hu hU
  unfold Good at hg
  rw [Real.exp_add] at hg
  have ht0 : 0 ≤ trunc u (16*D) := sum_nonneg fun j _ => term_pos hu _
  have h4 := mul_le_mul h2 ht' ht (exp_pos _).le
  have h5 : B^16 * (exp u * exp v - trunc u (16*D)*t) ≤ B^4 := by
    have ha := mul_le_mul h3 hV (exp_pos _).le (by positivity)
    have hb' := mul_le_mul hT (h2.trans hU) ht0 (by positivity)
    apply le_trans _ (show 2*B^3 ≤ B^4 by
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)).trans_eq (by ring))
    unfold B
    linarith only [ha,hb']
  have h6 : B^16 * |(y:ℝ)^s-trunc u (16*D)*t| ≤ B^5 := by
    have ha := hg.trans (mul_le_mul hU hV (exp_pos _).le (by positivity))
    rw [abs_sub_comm] at ha
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp u*exp v) _) (by positivity)).trans ?_
    rw [mul_add,abs_of_nonneg (sub_nonneg.mpr h4)]
    apply (add_le_add ha h5).trans
    have he : B*B ≤ B^4 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide)
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^4 by positivity)]
  rw [← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^11)
  rw [mul_left_comm,← mul_assoc (B^11),mul_one]
  change m * (B^11*B^5*_) ≤ B^11
  rw [← pow_add]
  apply (mul_le_mul hm' h6 (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem unit_pow (r : ℕ) (hX : 0 < X) (hx : x ≤ X) : ((x:ℝ)/X)^r ≤ 1 :=
  pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by exact_mod_cast hx))

theorem power_cap {a : ℕ} (ha : a ≤ T) (hX : 0 < X) (hx : x ≤ X) (ht : X^T ≤ 2^D) :
    (x:ℝ)^a ≤ 2^D := by
  exact_mod_cast (Nat.pow_le_pow_left hx _).trans ((Nat.pow_le_pow_right hX ha).trans ht)

theorem line_vanish (θ γ : Fin S → ℝ) (ht : ∀ s, 0 ≤ θ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (γ s) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hd : 0 < D)
    (hc : S*T ≤ 2^D) (hm : 12*(T+16*D) < S*T) :
    ∃ c : Fin S × Fin T → ℤ, c ≠ 0 ∧ ∀ x y : ℕ, x ≤ X →
      (∀ s, Good D y s.val (θ s*x+γ s)) →
      ∑ s : Fin S, (∑ a : Fin T, (c (s,a):ℚ)*(x:ℚ)^a.val) * (y:ℚ)^s.val = 0 := by
  let W (i : Fin S × Fin T) (r : Fin (T+16*D)) :=
    axis D X (θ i.1) i.2.val r.val * exp (γ i.1)
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2 r.val)
      (hV i.1) (exp_pos _).le (by positivity)).trans
    rw [← pow_succ]
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (axis_nonneg (ht _) _ _) (exp_pos _).le) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨c,hn,?_⟩
  intro x y hx hg
  have e := he (fun i => x^i.2.val*y^i.1.val) (fun r => ((x:ℝ)/X)^r.val)
    (by intros; positivity) (fun r => unit_pow _ hX hx) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have h := approx_two hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' (hV i.1)
        (exp_pos _).le le_rfl (by simp) (pow_nonneg (Nat.cast_nonneg x) i.2.val)
        ((power_cap i.2.isLt.le hX hx hT).trans (le_self_pow₀ hb (by decide))) (hg i.1)
      push_cast
      simp only [mul_right_comm _ (exp (γ i.1)) _, ← sum_mul, axis_eval D _ _ _ hX]
      rw [mul_assoc ((x:ℝ)^i.2.val)]
      exact h)
  simp only [Fintype.sum_prod_type,Int.natCast_mul,Int.natCast_pow,← mul_assoc,← sum_mul] at e
  exact_mod_cast e

theorem plane_vanish {Z : ℕ} (θ μ : Fin S → ℝ) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (θ s*x+μ s*z)) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0 := by
  let W (i : Fin S × Fin T × Fin T) (r : Fin (T+16*D) × Fin (T+16*D)) :=
    axis D X (θ i.1) i.2.1.val r.1.val * axis D Z (μ i.1) i.2.2.val r.2.val
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2.1 r.1.val)
      (axis_bound (hu _) (hV _) hZ hT' i.2.2 r.2.val)
      (axis_nonneg (hu _) _ _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _)) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨fun s j => c (s,j),fun h => hn (funext fun i => congrFun (congrFun h i.1) i.2),?_⟩
  intro x z y hx hz hg
  have e := he (fun i => x^i.2.1.val*z^i.2.2.val*y^i.1.val)
    (fun r => ((x:ℝ)/X)^r.1.val * ((z:ℝ)/Z)^r.2.val)
    (by intros; positivity) (fun r => mul_le_one₀ (unit_pow _ hX hx) (by positivity) (unit_pow _ hZ hz)) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have hV' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (z:ℝ) ≤ Z by exact_mod_cast hz) (hu i.1))).trans (hV i.1)
      have hv' := mul_nonneg (hu i.1) (Nat.cast_nonneg z)
      have h := approx_two hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' hV'
        (sum_nonneg fun j _ => term_pos hv' j) (trunc_le hv' _) (approx_tail hv' hV')
        (by positivity) (show (x:ℝ)^i.2.1.val * (z:ℝ)^i.2.2.val ≤ ((2:ℝ)^D)^2 from by
          rw [sq]
          exact mul_le_mul (power_cap i.2.1.isLt.le hX hx hT)
            (power_cap i.2.2.isLt.le hZ hz hT') (by positivity) (by positivity)) (hg i.1)
      push_cast
      rw [Fintype.sum_prod_type]
      simp only [mul_mul_mul_comm (axis D X _ _ _) (axis D Z _ _ _) _ _, ← mul_sum,
        ← sum_mul, axis_eval D _ _ _ hX, axis_eval D _ _ _ hZ]
      rw [mul_mul_mul_comm ((x:ℝ)^i.2.1.val) (trunc _ _) _ _]
      exact h)
  rw [Fintype.sum_prod_type] at e
  simp only [ZeroGrid.polyVal,Int.natCast_mul,Int.natCast_pow,mul_assoc,sum_mul] at e ⊢
  exact e

end
end PrimeCollision.RealGrid

namespace PrimeCollision.RealGrid
open Finset Polynomial TranslateDet
noncomputable section
variable {U : Type} [Fintype U] {S T D X₀ : ℕ}

def linePoly (c : Fin S × Fin T → ℤ) (s : Fin S) : ℚ[X] :=
  ∑ a : Fin T, monomial a.val (c (s,a):ℚ)

theorem line_degree (c : Fin S × Fin T → ℤ) (s : Fin S) :
    (linePoly c s).natDegree ≤ T :=
  natDegree_sum_le_of_forall_le _ _ (fun a _ => (natDegree_monomial_le _).trans a.isLt.le)

theorem line_ne {c : Fin S × Fin T → ℤ} (hc : c ≠ 0) : ∃ s, linePoly c s ≠ 0 := by
  by_contra! h
  apply hc
  funext i
  have he : (linePoly c i.1).coeff i.2.val = (c i:ℚ) := by
    unfold linePoly
    rw [finsetSum_coeff,sum_eq_single i.2]
    · simp
    · intro j _ hj
      rw [coeff_monomial,if_neg (fun he => hj (Fin.ext he))]
    · simp
  rw [h,coeff_zero] at he
  exact_mod_cast he.symm

theorem sum_impossible (x y : U → ℕ) (hx : Function.Injective x)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hbig : S*T < Fintype.card U) (ht : 0 < T)
    {c : Fin S × Fin T → ℤ} (hc : c ≠ 0)
    (he : ∀ i j, ∑ s : Fin S, (∑ a : Fin T, (c (s,a):ℚ)*((↑(x i+x j):ℚ))^a.val) *
      (↑(y i*y j):ℚ)^s.val = 0) : False := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin S) ≤ Fintype.card U by
      rw [Fintype.card_fin]; exact (Nat.le_mul_of_pos_right _ ht).trans hbig.le)
  let a (i : Fin S) : ℚ := x (f i)
  let b (i : Fin S) : ℚ := y (f i)
  have hb (i : Fin S) : b i ≠ 0 := by unfold b; exact_mod_cast (hp _).ne'
  have hbi : Function.Injective b := fun i j h =>
    f.injective (hy (by unfold b at h; exact_mod_cast h))
  let g := (column (linePoly c) a b).det
  have hg : g ≠ 0 := column_nonzero _ _ _ hb hbi
  have hdeg : g.natDegree ≤ S*T := det_degree _ fun i j => by
    rw [entry_degree _ _ _ hb]; exact line_degree _ _
  have hm : ∀ i ∈ (univ : Finset U), (x i:ℚ) ∈ g.roots.toFinset := by
    intro i _
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hg).mpr
    change eval (x i:ℚ) g = 0
    change eval₂ (RingHom.id ℚ) _ g = 0
    apply column_root (RingHom.id ℚ) _ _ _ _ (y i:ℚ) (by exact_mod_cast (hp i).ne') (line_ne hc)
    intro j
    simpa [linePoly,a,b,eval₂_eq_eval_map,eval_finsetSum,mul_comm (y i:ℚ)] using he i (f j)
  apply hbig.not_ge
  rw [← card_univ]
  apply le_trans _ ((Multiset.toFinset_card_le g.roots).trans ((card_roots' _).trans hdeg))
  apply card_le_card_of_injOn (fun i => (x i:ℚ)) hm
  intro i _ j _ h
  exact hx (by dsimp at h; exact_mod_cast h)


theorem orient_line [Nonempty U] (t : U → ℕ) (ht : Function.Injective t)
    (hX : ∀ i, t i ≤ X₀) (α β : ℝ) :
    ∃ (u : U → ℕ) (m c : ℝ) (lo hi : U), Function.Injective u ∧ 0 ≤ m ∧
      u lo = 0 ∧ u hi ≤ X₀ ∧ ∀ i, u i ≤ u hi ∧ α * t i + β = m * u i + c := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ t univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ t univ_nonempty
  have hmin (k : U) := hi k (mem_univ _)
  have hmax (k : U) := hj k (mem_univ _)
  rcases le_total 0 α with h | h
  · refine ⟨fun k => t k - t i, α, α * t i+β, i, j,?_,h,Nat.sub_self _,
      (Nat.sub_le _ _).trans (hX j), fun k => ⟨Nat.sub_le_sub_right (hmax k) _,?_⟩⟩
    · intro k l e
      have := hmin k
      have := hmin l
      apply ht; dsimp at e; omega
    · rw [Nat.cast_sub (hmin k)]; ring
  · refine ⟨fun k => t j - t k, -α, α * t j+β, j, i,?_,neg_nonneg.mpr h,Nat.sub_self _,
      (Nat.sub_le _ _).trans (hX j), fun k => ⟨Nat.sub_le_sub_left (hmin k) _,?_⟩⟩
    · intro k l e
      have := hmax k
      have := hmax l
      apply ht; dsimp at e; omega
    · rw [Nat.cast_sub (hmax k)]; ring

open Real

theorem line_forbidden (t y : U → ℕ) (r : U → ℝ) (α β : ℝ)
    (hin : Function.Injective t) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hx : ∀ i, t i ≤ X₀) (hr : ∀ i, 0 ≤ r i) (he : ∀ i, r i = α*t i + β)
    (hb : ∀ i (s : Fin S), exp (s.val*(r i+r i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(r i+r j)))
    (hT : (2*X₀)^T ≤ 2^D) (hd : 0 < D) (hc : S*T ≤ 2^D)
    (hm : 12*(T+16*D) < S*T) (hbig : S*T < Fintype.card U) : False := by
  have ht : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hst : 0 < S*T := by omega
  let : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u,m,c,l,k,hu,hp',hl,hk,h⟩ := orient_line t hin hx α β
  have he' (i : U) : r i = m*u i+c := (he i).trans (h i).2
  have hpos : 0 < u k := by
    by_contra! hn
    have hs : ∀ i ∈ (univ : Finset U), ∀ j ∈ (univ : Finset U), i = j := by
      intro i _ j _
      apply hu
      have h1 := (h i).1
      have h2 := (h j).1
      omega
    have := Finset.card_le_one.mpr hs
    rw [card_univ] at this; omega
  have hc' : 0 ≤ c := by simpa [he' l,hl] using hr l
  let θ (s : Fin S) : ℝ := s.val * m
  let γ (s : Fin S) : ℝ := s.val * (c+c)
  have h1 (s : Fin S) : exp (θ s*↑(2*u k)) ≤ (2:ℝ)^D := by
    apply le_trans _ (hb k s)
    apply exp_le_exp.mpr
    rw [he' k]
    unfold θ
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.val) hc']
  have h2 (s : Fin S) : exp (γ s) ≤ (2:ℝ)^D := by
    simpa [he' l,hl,γ] using hb l s
  obtain ⟨a,ha,heq⟩ := line_vanish θ γ (fun s => mul_nonneg (by positivity) hp') h1 h2
    (by positivity) ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hk) _).trans hT) hd hc hm
  apply sum_impossible u y hu hy hp hbig ht ha
  intro i j
  apply heq _ _ (by have := (h i).1; have := (h j).1; omega)
  intro s
  rw [show θ s * ↑(u i+u j)+γ s = (s.val:ℝ)*(r i+r j) by
    rw [he',he' j]; unfold θ γ; push_cast; ring]
  exact hg _ _ _

end
end PrimeCollision.RealGrid

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid TranslateDet RealGrid
open scoped Polynomial.Bivariate
noncomputable section
variable {U : Type} {T S D M N : ℕ}

theorem column_degX (F : Fin S → ℚ[X][Y]) (a b : Fin S → ℚ)
    (h : ∀ i, degX (F i) ≤ T) :
    degX (column F (fun i => C (a i)) (fun i => C (b i))).det ≤ S*T := by
  unfold degX
  rw [← AlgEquiv.coe_toAlgHom, AlgHom.map_det]
  apply det_degree
  intro i j
  change degX (column F _ _ i j) ≤ T
  rw [column,Matrix.of_apply,← map_pow]
  have hd : degX (nz (F j)) ≤ T := by
    unfold nz
    split
    · simp [degX]
    · exact h j
  have ht := degX_taylor (nz (F j)) (C (a i))
  rw [natDegree_C,mul_zero,add_zero] at ht
  unfold degX
  rw [map_mul,Bivariate.swap_C,map_C]
  exact (natDegree_C_mul_le _ _).trans (ht.trans hd)

theorem plane_eliminate {c : Fin S → Coef T T} (hc : c ≠ 0)
    (a b : Fin S → ℕ) (hb : ∀ i, 0 < b i) (hbi : Function.Injective b) :
    ∃ g : ℚ[X][Y], g ≠ 0 ∧ degX g ≤ S*T ∧ g.natDegree ≤ S*T ∧
      ∀ x z y : ℕ, 0 < y →
      (∀ i, ∑ s : Fin S, polyVal (c s) x (z+a i) * (↑(b i*y):ℤ)^s.val = 0) →
      g.evalEval (x:ℚ) (z:ℚ) = 0 := by
  let F (s : Fin S) := bpoly (c s)
  let A (i : Fin S) := C (a i:ℚ)
  let B (i : Fin S) := C (b i:ℚ)
  have hb' (i : Fin S) : B i ≠ 0 := by
    unfold B; exact C_ne_zero.mpr (by exact_mod_cast (hb i).ne')
  have hbi' : Function.Injective B := by
    intro i j e
    have h := C_injective e
    exact hbi (by exact_mod_cast h)
  have hne : ∃ s, F s ≠ 0 := by
    by_contra! hh
    apply hc
    funext i
    exact by_contra fun hn => bpoly_nonzero hn (hh i)
  refine ⟨_,column_nonzero F A B hb' hbi',column_degX F _ _ (fun i => bpoly_X _),
    det_degree _ (fun i j => (entry_degree F A B hb' i j).le.trans (bpoly_Y _)),?_⟩
  intro x z y hy he
  rw [← eval₂_evalRingHom]
  apply column_root _ F A B _ (y:ℚ) (by exact_mod_cast hy.ne') hne
  intro i
  simp only [A,B,F,coe_evalRingHom,eval_C,eval₂_evalRingHom,← Nat.cast_add,bpoly_eval]
  exact_mod_cast he i

def point (x z : U → ℕ) (i : U) : Point := (x i,z i)

def rate (θ μ : ℝ) (x z : U → ℕ) (i : U) := θ*x i + μ*z i

theorem line_param {s : Finset Point} (x z : s → ℕ) (θ μ : ℝ)
    (hs : Aligned s) (h : ∀ i, point x z i = i.val)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) :
    ∃ (t : s → ℕ) (α β : ℝ), Function.Injective t ∧
    (∀ i, t i ≤ max M N) ∧ ∀ i, rate θ μ x z i = α*t i + β := by
  have hi {i j : s} (h1 : (x i:ℚ) = x j) (h2 : (z i:ℚ) = z j) : i = j := by
    apply Subtype.ext
    rw [← h i,← h j]; exact Prod.ext h1 h2
  rcases hs with ⟨a,b,ha⟩ | ⟨b,hb⟩
  · have he (i : s) : (x i:ℚ) = a * z i + b := by
      have hh := ha i i.property
      rw [← h i] at hh; exact hh
    refine ⟨z,θ*a+μ,θ*b,?_,fun i => (hz i).trans (le_max_right _ _),?_⟩
    · intro i j e
      exact hi (by rw [he,he,e]) (by rw [e])
    intro i
    have hh : (x i:ℝ) = a * (z i:ℝ) + (b:ℝ) := by exact_mod_cast he i
    unfold rate
    rw [hh]; ring
  · have he (i : s) : (z i:ℚ) = b := by
      have hh := hb i i.property
      rw [← h i] at hh; exact hh
    refine ⟨x,θ,μ*b,?_,fun i => (hx i).trans (le_max_left _ _),?_⟩
    · intro i j e
      exact hi (by rw [e]) (by rw [he,he])
    intro i
    have hh : (z i:ℝ) = b := by exact_mod_cast he i
    unfold rate
    rw [hh]

open Real

structure Sizes (S T D M N : ℕ) : Prop where
  pos : 0 < D
  mpos : 0 < M
  npos : 0 < N
  mx : (2*M)^T ≤ 2^D
  nz : (2*N)^T ≤ 2^D
  count : S*(T*T) ≤ 2^D
  rank1 : 12*(T+16*D) < S*T
  rank2 : 12*((T+16*D)*(T+16*D)) < S*(T*T)

theorem no_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ rate θ μ x z i)
    (hb : ∀ i (s : Fin S), exp (s.val*(rate θ μ x z i+rate θ μ x z i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(rate θ μ x z i+rate θ μ x z j)))
    {s : Finset Point} (hs : s ⊆ univ.image (point x z)) (ha : Aligned s)
    (hbig : S*T < s.card) : False := by
  have hh (i : s) : ∃ j : U, point x z j = i.val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hs i.property)
    exact ⟨j,hj⟩
  choose f hf using hh
  have hfi : Function.Injective f := by
    intro i j h
    apply Subtype.ext; rw [← hf,← hf,h]
  obtain ⟨t,α,β,hin,ht,he⟩ := line_param (x ∘ f) (z ∘ f) θ μ ha hf
    (fun i => hx _) (fun i => hz _)
  have hT : (2*max M N)^T ≤ 2^D := by
    rcases le_total M N with h|h
    · rw [max_eq_right h]; exact hsz.nz
    rw [max_eq_left h]; exact hsz.mx
  have h1 := hsz.rank1
  have ht' : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at h1
  exact line_forbidden t (y ∘ f) (rate θ μ x z ∘ f) α β hin (hy.comp hfi)
    (fun i => hp _) ht (fun i => hr _) he (fun i => hb _) (fun i j => hg _ _) hT hsz.pos
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T ht')).trans hsz.count) h1 (by simpa)

theorem grid_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ : ℝ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*(rate θ μ x z i+rate θ μ x z i)) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*(rate θ μ x z i+rate θ μ x z j)))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*θ*x i + s.val*μ*↑(z i+a j)))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False := by
  obtain ⟨c,hc,he⟩ := plane_vanish (fun s : Fin S => s.val*θ) (fun s => s.val*μ)
    (by intros; positivity) (by intros; positivity) hU hV hsz.mpos
    ((Nat.pow_le_pow_left (show M ≤ 2*M by omega) _).trans hsz.mx) hsz.npos
    ((Nat.pow_le_pow_left (show N ≤ 2*N by omega) _).trans hsz.nz) hsz.pos hsz.count hsz.rank2
  obtain ⟨g,hne,h1,h2,he'⟩ := plane_eliminate hc a b hb hbi
  have hst := hsz.rank1
  obtain ⟨s,hs,hbig',hal⟩ := aligned_points hfew hbig hne (by omega) (by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact he' _ _ _ (hp i) fun j => he _ _ _ (hx i) (ha i j) (hg' i j))
  exact no_line hsz x z y θ μ hx hz hy hp (by intro i; unfold rate; positivity)
    hB hg hs hal (by omega)

end
end PrimeCollision.Plane

namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
noncomputable section
variable {p q v w i j k N D s : ℕ}

def Gap (D P R : ℕ) := 2^(16*D)*(P-R) ≤ R ∧ 2^(16*D)*(R-P) ≤ R

theorem gap_real {P R : ℕ} (hg : Gap D P R) :
    ((2:ℝ)^D)^16 * |(P:ℝ)-R| ≤ R := by
  have aux {a b : ℕ} (h : 2^(16*D)*(a-b) ≤ R) :
      ((2:ℝ)^D)^16*((a:ℝ)-b) ≤ R := by
    rw [← pow_mul,mul_comm D]
    rcases le_total a b with ha|ha
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by exact_mod_cast ha))).trans (by positivity)
    have hh := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul,Nat.cast_sub ha] at hh
    push_cast at hh; exact hh
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^D)^16),← abs_mul,abs_le]
  constructor <;> linarith only [aux hg.1,aux hg.2]

theorem ratio_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hv : 0 < v) (hj : j ≤ v) (he : a^v = b^j) :
    |a-1| ≤ |b-1| := by
  rcases le_total 1 b with h|h
  · have hl : 1 ≤ a := by
      by_contra! hh
      exact (one_le_pow₀ h (n := j)).not_gt (he ▸ pow_lt_one₀ ha hh hv.ne')
    have hu : a ≤ b := by
      by_contra! hh
      exact (pow_le_pow_right₀ h hj).not_gt (he ▸ pow_lt_pow_left₀ hh hb.le hv.ne')
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    linarith
  · have hu : a ≤ 1 := by
      by_contra! hh
      exact (pow_le_one₀ hb.le h (n := j)).not_gt (he ▸ one_lt_pow₀ hh hv.ne')
    have hl : b ≤ a := by
      by_contra! hh
      exact (pow_le_pow_of_le_one hb.le h hj).not_gt (he ▸ pow_lt_pow_left₀ hh ha hv.ne')
    rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith

theorem gap_ratio {P R : ℕ} {Y E : ℝ} (hP : 0 < P) (hR : 0 < R) (hY : 0 ≤ Y) (hE : 0 < E)
    (hv : 0 < v) (hj : j ≤ v) (he : Y^v*(R:ℝ)^j = E^v*(P:ℝ)^j)
    (hg : Gap D P R) :
    ((2:ℝ)^D)^16 * |E-Y| ≤ E := by
  have hr : 0 < (R:ℝ) := by positivity
  have ht := ratio_bound (show 0 ≤ Y/E by positivity) (show 0 < (P:ℝ)/R by positivity)
    hv hj (by
      rw [div_pow,div_pow,div_eq_div_iff (by positivity) (by positivity),he,mul_comm])
  rw [div_sub_one hE.ne',div_sub_one hr.ne',abs_div,abs_div,
    abs_of_pos hE,abs_of_pos hr] at ht
  rw [abs_sub_comm]
  have h := (div_le_div_iff₀ hE hr).mp ht
  apply le_of_mul_le_mul_right _ hr
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2:ℝ)^D)^16),
    mul_le_mul_of_nonneg_right (gap_real hg) hE.le]

def slope (v q : ℕ) : ℝ := Real.log q / v

def val (p q i j k : ℕ) := 2^i*p^j*q^k

theorem exp_id (hv : 0 < v) (hq : 0 < q) (x z s : ℕ) :
    exp ((s:ℝ)*(slope v 2*x+slope v q*z))^v = ((2:ℝ)^x * (q:ℝ)^z)^s := by
  have hq' : 0 < (q:ℝ) := by positivity
  rw [← Real.exp_nat_mul]
  unfold slope
  rw [show (v:ℝ)*(s*((Real.log (↑(2:ℕ))/v)*x+(Real.log q/v)*z)) =
        (s:ℝ)*(x*Real.log 2+z*Real.log q) by
      push_cast; have : (v:ℝ) ≠ 0 := by positivity
      field_simp,
    Real.exp_nat_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log hq',
    Real.exp_log (by norm_num)]

theorem val_eq (hp : 0 < p) (hq : 0 < q) (hv : 0 < v) (hj : j*s ≤ v) (hk : j*w ≤ k*v)
    (hg : Gap D (p^v*q^w) (2^N)) (i : ℕ) :
    Good D (val p q i j k) s ((s:ℝ)*(slope v 2*↑(i*v+j*N)+slope v q*↑(k*v-j*w))) := by
  refine gap_ratio (by positivity : 0 < p^v*q^w) (by positivity : 0 < 2^N)
    (by positivity) (exp_pos _) hv hj ?_ hg
  rw [exp_id hv hq]
  unfold val
  push_cast
  simp only [mul_pow,← pow_mul]
  have hq1 : (k*v-j*w)*s+w*(j*s) = k*s*v := by
    rw [show w*(j*s)=j*w*s by ring,← add_mul,Nat.sub_add_cancel hk]; ring
  rw [show (i*v+j*N)*s=i*s*v+N*(j*s) by ring, pow_add,
    show v*(j*s) = j*s*v by ring]
  rw [← hq1,pow_add]; ring

theorem slope_pos (hq : 0 < q) : 0 ≤ slope v q :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast hq : 1 ≤ (q:ℝ))) (by positivity)

theorem slope_le {B : ℕ} (hq : 0 < q) (hB : q ≤ 2^B) :
    slope v q ≤ B*slope v 2 := by
  unfold slope
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast hB)

theorem height_bound {B x z : ℕ} (hv : 0 < v) (hq : 0 < q) (hB : q ≤ 2^B)
    (h : s*(x+B*z) ≤ v*D) :
    exp (s*(slope v 2*x+slope v q*z)) ≤ (2:ℝ)^D := by
  apply le_trans _ (exp_bound hv h)
  apply exp_le_exp.mpr
  have h2 := mul_le_mul_of_nonneg_right (slope_le (v := v) hq hB) (Nat.cast_nonneg (α := ℝ) z)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (Nat.cast_nonneg (α := ℝ) s))
  unfold scale slope
  push_cast; exact le_of_eq (by ring)

theorem good_unique {a b : ℕ} {r : ℝ} (hd : 0 < D) (h : exp r ≤ (2:ℝ)^D)
    (ha : Good D a 1 r) (hb : Good D b 1 r) : a = b := by
  unfold Good at ha hb
  rw [pow_one,abs_sub_comm] at ha
  rw [pow_one] at hb
  have ht := mul_le_mul_of_nonneg_left (abs_sub_le (a:ℝ) (exp r) b)
    (by positivity : 0 ≤ ((2:ℝ)^D)^16)
  rw [mul_add] at ht
  have h1 := ht.trans (add_le_add (ha.trans h) (hb.trans h))
  have h2 : 2 ≤ (2:ℝ)^D := by exact_mod_cast Nat.le_self_pow hd.ne' 2
  have h3 : (2:ℝ)^D+(2:ℝ)^D < ((2:ℝ)^D)^16 := by
    apply lt_of_le_of_lt _ (pow_lt_pow_right₀ (by linarith : 1 < (2:ℝ)^D) (by decide : 2 < 16))
    nlinarith only [h2]
  have h4 := (mul_lt_mul_iff_right₀ (by positivity : 0 < ((2:ℝ)^D)^16)).mp
    (show ((2:ℝ)^D)^16 * |(a:ℝ)-b| < ((2:ℝ)^D)^16 * 1 by rw [mul_one]; exact h1.trans_lt h3)
  have e : (a:ℤ) = b := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast h4))
  exact_mod_cast e

theorem val_mul (p q i j k i' j' k' : ℕ) :
    val p q i j k * val p q i' j' k' = val p q (i+i') (j+j') (k+k') := by
  simp only [val,pow_add]; ring

theorem val_inj {i' j' k' : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) (he : val p q i j k = val p q i' j' k') :
    i = i' ∧ j = j' ∧ k = k' := by
  have := hp.pos
  have := hq.pos
  unfold val at he
  have hf := congrArg Nat.factorization he
  simp only [Nat.factorization_mul (by positivity : 2^i*p^j ≠ 0) (by positivity : q^k ≠ 0),
    Nat.factorization_mul (by positivity : 2^i'*p^j' ≠ 0) (by positivity : q^k' ≠ 0),
    Nat.factorization_mul (by positivity : 2^i ≠ 0) (by positivity : p^j ≠ 0),
    Nat.factorization_mul (by positivity : 2^i' ≠ 0) (by positivity : p^j' ≠ 0),
    Nat.factorization_pow,Nat.prime_two.factorization,
    hp.factorization,hq.factorization] at hf
  exact ⟨by simpa [hp2,hq2,Ne.symm hp2,Ne.symm hq2] using DFunLike.congr_fun hf 2,
    by simpa [hp2,hpq,Ne.symm hp2,Ne.symm hpq] using DFunLike.congr_fun hf p,
    by simpa [hq2,hpq,Ne.symm hq2,Ne.symm hpq] using DFunLike.congr_fun hf q⟩

end
end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
noncomputable section
variable {p q v w N D S T M Z b I J K O : ℕ}

abbrev Box (I J K : ℕ) := Fin I × Fin J × Fin K

def first (v N : ℕ) (i : Box I J K) := i.1.val*v+i.2.1.val*N
def second (v w O : ℕ) (i : Box I J K) := (O+i.2.2.val)*v-i.2.1.val*w
def yCoord (p q O : ℕ) (i : Box I J K) := val p q i.1.val i.2.1.val (O+i.2.2.val)

theorem y_inj (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2)
    (hq2 : q ≠ 2) (hpq : p ≠ q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O) := by
  intro i j he
  obtain ⟨h1,h2,h3⟩ := val_inj hp hq hp2 hq2 hpq he
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h3)))

theorem zpos (ho : J*w ≤ O*v) (i : Box I J K) : i.2.1.val*w ≤ (O+i.2.2.val)*v :=
  (Nat.mul_le_mul_right _ i.2.1.isLt.le).trans (ho.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

def points (v N w O I J K : ℕ) := (univ : Finset (Box I J K)).image
  (point (first v N) (second v w O))

def diff (I J K v N w : ℕ) (u : ℕ × ℕ × ℕ) : Point :=
  (((u.1:ℚ)-I)*v+(u.2.1-J:ℚ)*N, ((u.2.2:ℚ)-K)*v-(u.2.1-J:ℚ)*w)

theorem few (ho : J*w ≤ O*v) :
    ((points v N w O I J K).offDiag.image delta).card ≤ 8*(I*(J*K)) := by
  let F := range (2*I) ×ˢ range (2*J) ×ˢ range (2*K)
  have hs : ((points v N w O I J K).offDiag.image delta) ⊆ F.image (diff I J K v N w) := by
    intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(j.1.val+I-i.1.val,j.2.1.val+J-i.2.1.val,j.2.2.val+K-i.2.2.val),?_,?_⟩
    · simp only [F,mem_product,mem_range]
      omega
    simp only [delta,diff,point,first,second,Nat.cast_sub (zpos ho i),Nat.cast_sub (zpos ho j),
      Nat.cast_sub (by omega : i.1.val ≤ j.1.val+I),
      Nat.cast_sub (by omega : i.2.1.val ≤ j.2.1.val+J),
      Nat.cast_sub (by omega : i.2.2.val ≤ j.2.2.val+K)]
    push_cast
    ext <;> simp <;> ring
  apply ((card_le_card hs).trans card_image_le).trans
  simp only [F,card_product,card_range]
  exact le_of_eq (by ring)

theorem sum_good (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hg : Gap D (p^v*q^w) (2^N)) (i j : Box I J K) (s : Fin S) :
    Good D (yCoord p q O i*yCoord p q O j) s.val
      (s.val*(rate (slope v 2) (slope v q) (first v N) (second v w O) i+
        rate (slope v 2) (slope v q) (first v N) (second v w O) j)) := by
  have h1 := zpos ho i
  have h2 := zpos ho j
  have hj := (Nat.mul_le_mul (show i.2.1.val+j.2.1.val ≤ 2*J by omega) s.isLt.le).trans hJ
  have hk : (i.2.1.val+j.2.1.val)*w ≤ (O+i.2.2.val+(O+j.2.2.val))*v := by
    rw [add_mul,add_mul]; exact Nat.add_le_add h1 h2
  unfold yCoord
  rw [val_mul]
  apply (show _ = _ from ?_).mp (val_eq hp hq hv hj hk hg (i.1.val+j.1.val))
  congr 1
  unfold rate first second
  rw [Nat.cast_sub hk,Nat.cast_sub h1,Nat.cast_sub h2]
  push_cast; ring

theorem shift_good (hp : 0 < p) (hq : 0 < q) (hv : 0 < v)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hg : Gap D (p^v*q^w) (2^N)) (i : Box I J K) (j s : Fin S) :
    Good D (q^j.val*yCoord p q O i) s.val
      (s.val*slope v 2*first v N i + s.val*slope v q*↑(second v w O i+j.val*v)) := by
  have hj := (Nat.mul_le_mul (show i.2.1.val ≤ 2*J by omega) s.isLt.le).trans hJ
  have hk : i.2.1.val*w ≤ (O+i.2.2.val+j.val)*v :=
    (zpos ho i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have he : q^j.val*yCoord p q O i =
      val p q i.1.val i.2.1.val (O+i.2.2.val+j.val) := by
    unfold yCoord val
    rw [pow_add]; ring
  rw [he]
  apply (show _ = _ from ?_).mp (val_eq hp hq hv hj hk hg i.1.val)
  congr 1
  unfold first second
  rw [Nat.cast_sub hk,Nat.cast_add _ (j.val*v),Nat.cast_sub (zpos ho i)]
  push_cast; ring

theorem xcap (hm : I*v+J*N ≤ M) (i : Box I J K) : first v N i ≤ M :=
  (Nat.add_le_add (Nat.mul_le_mul_right _ i.1.isLt.le)
    (Nat.mul_le_mul_right _ i.2.1.isLt.le)).trans hm

theorem zcap (hz : (O+K+S)*v ≤ Z) (i : Box I J K) {j : ℕ} (hj : j ≤ S) :
    second v w O i + j*v ≤ Z := by
  apply (Nat.add_le_add_right (Nat.sub_le _ _) _).trans
  rw [← add_mul]
  exact (Nat.mul_le_mul_right _ (by omega)).trans hz

theorem height_two (hv : 0 < v) (hq : 0 < q) (hb : q ≤ 2^b)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z)
    (hd : 2*S*(M+b*Z) ≤ v*D) (i : Box I J K) {s : ℕ} (hs : s ≤ S) :
    exp ((s:ℝ)*(rate (slope v 2) (slope v q) (first v N) (second v w O) i+
      rate (slope v 2) (slope v q) (first v N) (second v w O) i)) ≤ (2:ℝ)^D := by
  rw [← two_mul,← mul_assoc, mul_comm (s:ℝ),show 2*(s:ℝ) = ↑(2*s) by push_cast; rfl]
  have h := zcap (w := w) hz i (Nat.zero_le _)
  rw [zero_mul,add_zero] at h
  exact height_bound hv hq hb ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hs)
    (Nat.add_le_add (xcap hm i) (Nat.mul_le_mul_left b h))).trans hd)

theorem box_card (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K) := by
  have h (i : Box I J K) :
      Good D (yCoord p q O i) 1 (rate (slope v 2) (slope v q) (first v N) (second v w O) i) := by
    have hj : i.2.1.val*1 ≤ v := (Nat.mul_le_mul (by omega : i.2.1.val ≤ 2*J) hs).trans hJ
    simpa [rate,yCoord,first,second] using val_eq hp.pos hq.pos hv hj (zpos ho i) hg i.1.val
  have hi : Function.Injective (point (first v N) (second v w O) (U := Box I J K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : second v w O i = second v w O j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hj := h j
    unfold rate at hj
    rw [← h1,← h2] at hj
    apply y_inj (O := O) hp hq hp2 hq2 hpq
    apply good_unique hd' _ (h i) hj
    have hu := height_two (w := w) hv hq.pos hb hm hz hd i hs
    rw [Nat.cast_one,one_mul] at hu
    apply le_trans _ hu
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by
      unfold rate
      exact add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
        (mul_nonneg (slope_pos hq.pos) (by positivity))))
  simp [points,card_image_of_injective _ hi,Box]

theorem box_contra (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False := by
  have hc := box_card hp hq hp2 hq2 hpq hv hb hs hsz.pos ho hJ hm hz hd hg
  have hp' := hp.pos
  have hq' := hq.pos
  refine grid_contra (U := Box I J K) hsz (first v N) (second v w O) (yCoord p q O)
    (fun i => i.val*v) (fun i => q^i.val) (slope v 2) (slope v q)
    (slope_pos (by decide)) (slope_pos hq') (xcap hm) ?_
    (fun i j => zcap hz i j.isLt.le) (y_inj hp hq hp2 hq2 hpq)
    (by intro i; unfold yCoord val; positivity) (by intros; positivity)
    (fun i j h => Fin.ext ((pow_right_strictMono₀ hq.one_lt).injective h)) ?_ ?_
    (fun i s => height_two hv hq' hb hm hz hd i s.isLt.le)
    (sum_good hp' hq' hv ho hJ hg) (shift_good hp' hq' hv ho hJ hg) ?_ ?_
  · intro i
    simpa using zcap (w := w) hz i (Nat.zero_le _)
  · intro s
    have he : s.val*M ≤ v*D := (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (Nat.le_add_right M (b*Z))).trans hd
    simpa [slope,scale] using exp_bound hv he
  · intro s
    have he : s.val*(0+b*Z) ≤ v*D :=
      (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (by omega : 0+b*Z ≤ M+b*Z)).trans hd
    simpa [mul_assoc] using height_bound hv hq' hb he
  · change ((points v N w O I J K).offDiag.image delta).card ≤ 8*(points v N w O I J K).card
    rw [hc]; exact few ho
  · exact hbig.trans_eq hc.symm

end
end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open Plane
variable {p q a b v w N L D S T M Z I J K H : ℕ}

theorem cube_exp (hd : 16 ≤ D) : D^3 ≤ 2^D := by
  induction D,hd using Nat.le_induction with
  | base => decide
  | succ d h ih =>
    have ht := Nat.pow_le_pow_left (by omega : 16*(d+1) ≤ 17*d) 3
    rw [mul_pow,mul_pow] at ht
    rw [pow_succ 2 d]
    omega

theorem ranks (hl : 2 ≤ L) (ht : 0 < T) (hs : S = 2^20*L^2) (hd : D = 8*L*T) :
    12*(T+16*D) < S*T ∧ 12*((T+16*D)*(T+16*D)) < S*(T*T) := by
  have h1 : T+16*D ≤ 129*L*T := by
    rw [hd]
    nlinarith only [Nat.le_mul_of_pos_left T (by omega : 0 < L)]
  rw [hs]
  have hl' : 0 < L*T := by positivity
  have hu := Nat.mul_le_mul_right (L*T) (show 1 ≤ L by omega)
  constructor
  · nlinarith only [hu,h1,hl']
  nlinarith only [Nat.mul_le_mul h1 h1,show 0 < L^2*T^2 by positivity]

theorem size_bound (hl : 2 ≤ L) (ht : 0 < T) (hs : S = 2^20*L^2) (hd : D = 8*L*T)
    (hD : S ≤ D) (hm : 0 < M) (hz : 0 < Z)
    (hm' : 2*M ≤ 2^(8*L)) (hz' : 2*Z ≤ 2^(8*L)) : Sizes S T D M Z := by
  have hh : 16 ≤ D := by rw [hd]; nlinarith
  have ht' : T ≤ D := by rw [hd]; exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨h1,h2⟩ := ranks hl ht hs hd
  refine ⟨by omega,hm,hz,?_,?_,?_,h1,h2⟩
  · rw [hd,pow_mul]; exact Nat.pow_le_pow_left hm' _
  · rw [hd,pow_mul]; exact Nat.pow_le_pow_left hz' _
  · exact (Nat.mul_le_mul hD (Nat.mul_le_mul ht' ht')).trans
      ((show D*(D*D) = D^3 by ring).trans_le (cube_exp hh))

theorem axis_cap (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv : v ≤ 2^L)
    (hi : I ≤ N) : 2*(16*I*v) ≤ 2^(8*L) := by
  calc
    _ ≤ 2*(16*2^L*2^L) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hi.trans hn)) hv)
    _ = 2^(5+L+L) := by rw [pow_add,pow_add]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem point_count (hH : H = 2^104*L^6)
    (hI : I = a*b*H) (hJ : J = b*H) (hK : K = a*H)
    (hs : S = 2^20*L^2) (ht : T = 16*I*(2^20*L)) :
    128*(4*(S*T))^2 ≤ I*(J*K) := by
  rw [hs,ht]
  have he : I*(J*K) = H*I^2 := by rw [hI,hJ,hK]; ring
  rw [he,hH]
  nlinarith only [show 0 ≤ L^6*I^2 by positivity]

def cost (a b L : ℕ) := 2^131*a*b*L^8

set_option maxHeartbeats 900000 in
theorem pair_gap (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (ha : 0 < a) (hb : 0 < b) (hq' : q ≤ 2^b) (hv : 0 < v)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv' : v ≤ 2^L)
    (hn' : N ≤ 4*a*v) (hw : b*w ≤ 8*a*v) (hc : cost a b L ≤ N) :
    ¬ Gap (cost a b L) (p^v*q^w) (2^N) := by
  let H := 2^104*L^6
  let I := a*b*H
  let J := b*H
  let K := a*H
  let S := 2^20*L^2
  let T := 16*I*(2^20*L)
  let D := cost a b L
  have hH : 0 < H := by unfold H; positivity
  have hI : 0 < I := by unfold I; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hK : 0 < K := by unfold K; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hki : K ≤ I := Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right _ hb)
  have hsk : S ≤ K := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ ha)
    unfold H S
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D = 128*I*S := by unfold D cost I S H; ring
  have hd' : D = 8*L*T := by rw [hd]; unfold T S; ring
  have hi : I ≤ D := by rw [hd]; nlinarith
  have hsd : S ≤ D := hsk.trans (hki.trans hi)
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd' hsd
    (show 0 < 8*I*v by positivity) (show 0 < 16*K*v by positivity)
    ((show 2*(8*I*v) ≤ 2*(16*I*v) by nlinarith).trans (axis_cap hl hn hv' (hi.trans hc)))
    (axis_cap hl hn hv' (hki.trans (hi.trans hc)))
  have hbig := point_count (show H = 2^104*L^6 from rfl) (show I = a*b*H from rfl)
    (show J = b*H from rfl) (show K = a*H from rfl) (show S = 2^20*L^2 from rfl)
    (show T = 16*I*(2^20*L) from rfl)
  intro hg
  refine box_contra hp hq hp2 hq2 hpq hv hq' hs hsize (O := 8*K) ?_ ?_ ?_ ?_ ?_ hg hbig
  · unfold J K
    nlinarith only [Nat.mul_le_mul_right H hw]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
    have h := hd.symm.trans_le (hc.trans hn')
    unfold I at h
    unfold J
    nlinarith only [h,show 0 ≤ a*b*H*S by positivity]
  · have h := Nat.mul_le_mul_left J hn'
    have he : a*J = I := by unfold I J; ring
    nlinarith only [h,congrArg (· * v) he,show 0 ≤ I*v by positivity]
  · rw [mul_assoc 16]
    nlinarith only [Nat.mul_le_mul_right v hsk,show 0 ≤ K*v by positivity]
  · rw [hd]
    have he : b*K = I := by unfold K I; ring
    nlinarith only [congrArg (· * (v*S)) he,show 0 ≤ I*v*S by positivity]

end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L t l h d e g p q v w N M E F C : ℕ}

def shift (n : ℕ) := n - n.factorization 2
def rest (n : ℕ) := n / 2^n.factorization 2

theorem split_two (n : ℕ) : 2^n.factorization 2 * rest n = n :=
  Nat.ordProj_mul_ordCompl_eq_self n 2

theorem rest_le (n : ℕ) : rest n ≤ n := Nat.div_le_self _ _

theorem rest_pos (hn : 0 < n) : 0 < rest n :=
  Nat.pos_of_mul_pos_left ((split_two n).symm ▸ hn : 0 < 2^n.factorization 2 * rest n)

theorem two_lt (hn : 0 < n) : n.factorization 2 < n := by
  exact (show n.factorization 2 < 2^n.factorization 2 from Nat.lt_two_pow_self).trans_le
    (Nat.le_of_dvd hn (Nat.ordProj_dvd n 2))

theorem split_sub (hn : 0 < n) :
    2^n-n = 2^n.factorization 2 * (2^shift n - rest n) := by
  rw [Nat.mul_sub,split_two,← pow_add,shift,Nat.add_sub_of_le (two_lt hn).le]

theorem rest_lt (hn : 0 < n) : rest n < 2^shift n := by
  have h : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  rw [split_sub hn] at h
  exact Nat.lt_of_sub_pos (Nat.pos_of_mul_pos_left h)

theorem rest_coprime (hn : 0 < n) : Nat.Coprime 2 (2^shift n - rest n) := by
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  have hd : 2 ∣ 2^shift n := dvd_pow_self 2 (Nat.sub_pos_of_lt (two_lt hn)).ne'
  rw [Nat.dvd_sub_iff_right (rest_lt hn).le hd]
  exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')

theorem sub_factor_two (hn : 0 < n) : (2^n-n).factorization 2 = n.factorization 2 := by
  rw [split_sub hn,Nat.factorization_mul (by positivity) (Nat.sub_pos_of_lt (rest_lt hn)).ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (Nat.prime_two.coprime_iff_not_dvd.mp (rest_coprime hn)),add_zero,
    Nat.factorization_pow,Finsupp.smul_apply,Nat.prime_two.factorization_self,smul_eq_mul,mul_one]

theorem prime_odd (hp : p.Prime) (hp2 : p ≠ 2) : Nat.Coprime 2 p :=
  Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hp2 ((hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h))

theorem odd_split {z : ℕ} (hz : 0 < z) (hpq : p ≠ q)
    (he : z.primeFactors.erase 2 = {p,q}) :
    z = 2^z.factorization 2 * (p^z.factorization p * q^z.factorization q) := by
  have h := Nat.prod_primeFactors_pow_factorization hz.ne'
  by_cases h2 : 2 ∈ z.primeFactors
  · rw [← mul_prod_erase _ _ h2,he,prod_insert (by simpa using hpq),prod_singleton] at h
    exact h
  have h0 : z.factorization 2 = 0 := by
    by_contra hn
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hz.ne').mpr (by omega),hz.ne'⟩)
  rw [erase_eq_of_notMem h2] at he
  rw [he,prod_insert (by simpa using hpq),prod_singleton] at h
  rwa [h0,pow_zero,one_mul]

theorem reduced (hn : 0 < n) (he : l*k = t*n+h)
    (hpow : k^l = 2^h*n^t) :
    l*shift k = t*shift n ∧ rest k ^ l = rest n ^ t := by
  have h2 := congrArg (fun x : ℕ => x.factorization 2) hpow
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^h ≠ 0) (by positivity : n^t ≠ 0),
    Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
    Nat.prime_two.factorization_self,mul_one] at h2
  constructor
  · rw [shift,shift,Nat.mul_sub,Nat.mul_sub,he,h2]
    omega
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(l*k.factorization 2))
  calc
    _ = k^l := by rw [mul_comm l,pow_mul,← mul_pow,split_two]
    _ = 2^h*n^t := hpow
    _ = _ := by
      rw [h2,pow_add,mul_assoc,mul_comm t,pow_mul,← mul_pow,split_two]

theorem common_base (ht : 0 < t) (htl : t < l) (hL : l ≤ L)
    (h : l*M = t*N) (he : F^l = E^t) :
    ∃ g C d e : ℕ, 0 < e ∧ e < d ∧ d ≤ L ∧ d.Coprime e ∧
      N = g*d ∧ M = g*e ∧ E = C^d ∧ F = C^e := by
  let r := Nat.gcd l t
  let d := l/r
  let e := t/r
  have hl := ht.trans htl
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hl
  have hd : d*r = l := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he' : e*r = t := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : d.Coprime e := Nat.gcd_div_gcd_div_gcd_of_pos_left hl
  obtain ⟨C,hf,hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hl.ne') he
  have hdm : d*M = e*N := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [mul_right_comm,hd,mul_right_comm e,he',h]
  have hdv := hc.dvd_of_dvd_mul_left (show d ∣ e*N by rw [← hdm]; exact dvd_mul_right _ _)
  obtain ⟨g,hg⟩ := hdv
  have hm : M = g*e := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mul_pos_right (hd.trans_gt hl))
    rw [hdm,hg]; ring
  exact ⟨g,C,d,e,Nat.pos_of_mul_pos_right (he'.trans_gt ht),
    Nat.lt_of_mul_lt_mul_right (hd ▸ he'.trans_lt htl : e*r < d*r),
    (Nat.div_le_self l r).trans hL,hc,hg.trans (mul_comm _ _),hm,hc',hf⟩

theorem common_divisor {A B R : ℕ} (hA : A.Coprime R) (hle : B ≤ A)
    (hc : d.Coprime e) (hd : R ∣ A^d - B^d) (he : R ∣ A^e - B^e) :
    R ∣ A-B := by
  let u := ZMod.unitOfCoprime A hA
  let x := (B:ZMod R) * ↑u⁻¹
  have hu : (u : ZMod R) = A := ZMod.coe_unitOfCoprime _ _
  have heq {j : ℕ} (hj : R ∣ A^j - B^j) : x^j = 1 := by
    have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hle j)).mpr hj)
    rw [Nat.cast_pow,Nat.cast_pow] at hf
    unfold x
    rw [mul_pow,hf,← hu,← mul_pow,
      Units.mul_inv,one_pow]
  have hx := (pow_eq_one_iff_of_coprime hc).mp ⟨heq hd,heq he⟩
  apply (Nat.modEq_iff_dvd' hle).mp
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hf := congrArg (fun y : ZMod R => y*u) hx
  rw [← hu]
  simpa [x,mul_assoc] using hf

theorem quotient_power {A B R : ℕ} (hp : p.Prime) (hc : A.Coprime R)
    (hle : B < A) (hde : d.Coprime e) (he : R ∣ A^e-B^e)
    (h : A^d-B^d = p^v*R) (hr : 0 < R) :
    ∃ j ≤ v, (A-B)*p^j = A^d-B^d := by
  obtain ⟨x,hx⟩ := Nat.sub_dvd_pow_sub_pow A B d
  obtain ⟨y,hy⟩ := common_divisor hc hle.le hde (h.symm ▸ dvd_mul_left R (p^v)) he
  have hv : x ∣ p^v := by
    refine ⟨y,?_⟩
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [← h,hx,hy]; ring
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hv
  exact ⟨j,hj,hx.symm⟩

theorem normalized_relation (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (hn : n ≤ 2^L) :
    ∃ t l h : ℕ, 0 < t ∧ t < l ∧ l ≤ L ∧ 0 < h ∧
      l*k = t*n+h ∧ k^l = 2^h*n^t := by
  have hn' : 0 < n := by have := hr.1; have := hr.2.1; omega
  obtain ⟨q,hq,hq2,hd⟩ : ∃ q : ℕ, q.Prime ∧ ¬q ∣ 2 ∧ q ∣ n := by
    by_contra! h
    refine hpow ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn'.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (by by_contra hh; exact h q hq hh hd)).symm
  obtain ⟨ht,htl,h,hh,h1,h2⟩ := normalize_relation hr hq hq2 hd
  exact ⟨_,_,h,ht,htl,factor_bound hn' hq (hn.trans (Nat.pow_le_pow_left hq.two_le _)),hh,h1,h2⟩

theorem exception_power (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : n ≤ 2^L) (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (h : 2^shift n - rest n = p^v*q^w) (hd : q^w ∣ 2^k-k) :
    ∃ g C d j : ℕ, 2 ≤ d ∧ d ≤ L ∧ shift n = g*d ∧ rest n = C^d ∧
      C < 2^g ∧ j ≤ v ∧ (2^g-C)*p^j = 2^shift n - rest n := by
  obtain ⟨t,l,h',ht,htl,hl,_,he,hp'⟩ := normalized_relation hr hpow hn
  have hk : 0 < k := by have := hr.1; omega
  have hn' := hk.trans hr.2.1
  obtain ⟨h1,h2⟩ := reduced hn' he hp'
  obtain ⟨g,C,d,e,he',hed,hd',hc,hN,hM,hE,hF⟩ := common_base ht htl hl h1 h2
  have hqr := (prime_odd hq hq2).pow_right w
  rw [split_sub hk] at hd
  have hdv := (hqr.symm.pow_right _).dvd_of_dvd_mul_left hd
  rw [hM,hF,pow_mul] at hdv
  have hcn : C < 2^g := by
    have ht' := rest_lt hn'
    rw [hE,hN,pow_mul] at ht'
    exact Nat.lt_of_not_ge fun hge => ht'.not_ge (Nat.pow_le_pow_left hge _)
  rw [hN,hE,pow_mul] at h
  obtain ⟨j,hj,hj'⟩ := quotient_power hp (hqr.pow_left g) hcn hc hdv h (pow_pos hq.pos w)
  exact ⟨g,C,d,j,by omega,hd',hN,hE,hcn,hj,by rw [hN,hE,pow_mul,hj']⟩

end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L p q v w N M E C D g d a b : ℕ}

theorem quotient_gap {x : ℕ} (hc : C ≤ 2^L) (he : E ≤ 2^L)
    (hg : 16*D+L+1 ≤ g) (hx : (2^g-C)*x = 2^(g+M)-E) :
    Gap D x (2^M) ∧ 2^M ≤ 2*x := by
  have h1 : 2^L ≤ 2^(16*D+L) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  rw [pow_succ] at h2
  have h3 : 2^(16*D)*2^L ≤ 2^g-C := by rw [← pow_add]; omega
  have h4 : C ≤ 2^g := by omega
  have h5 : E ≤ 2^g*2^M := (show E ≤ 2^g by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [pow_add] at hx
  have h6 := Nat.sub_add_cancel h5
  have h7 : E ≤ 2^L*2^M := he.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h8 := Nat.mul_le_mul_right (2^M) hc
  have h9 : (2^g-C)*2^M = 2^g*2^M-C*2^M := Nat.sub_mul _ _ _
  have h10 := Nat.mul_le_mul_right (2^M) h4
  have aux {y : ℕ} (hy : (2^g-C)*y ≤ 2^L*2^M) : 2^(16*D)*y ≤ 2^M := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^L)
    rw [← mul_assoc,mul_comm (2^L)]
    exact (Nat.mul_le_mul_right y h3).trans hy
  refine ⟨⟨aux (by rw [Nat.mul_sub]; omega),aux (by rw [Nat.mul_sub]; omega)⟩,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^g)
  have hu := Nat.mul_le_mul_right x (Nat.sub_le (2^g) C)
  rw [mul_left_comm]
  have h11 := Nat.mul_le_mul_right (2^M) h2
  rw [mul_right_comm] at h11
  have := Nat.le_mul_of_pos_right (2^g) (by positivity : 0 < 2^M)
  omega

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem log_sixtyfour {l : ℕ} (hl : 1024 ≤ l) : (l+1)^64 ≤ 2^l := by
  induction l,hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h := Nat.pow_le_pow_left (by omega : 1024*(l+1+1) ≤ 1025*(l+1)) 64
    rw [mul_pow 1024,mul_pow 1025] at h
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1024^64)
    refine h.trans ((Nat.mul_le_mul (by decide : 1025^64 ≤ 1024^64*2) ih).trans_eq ?_)
    rw [pow_succ 2 l]; ring

structure Large (n L : ℕ) : Prop where
  lo : 1024 ≤ L
  high : L^64 ≤ n
  up : n ≤ 2^L

theorem Large.parts (h : Large n L) :
    0 < n ∧ n.factorization 2 ≤ L ∧ n ≤ shift n + L ∧ shift n ≤ n ∧ rest n ≤ 2^L := by
  have h1 := h.lo
  have hn : 0 < n := lt_of_lt_of_le (by positivity) h.high
  have h2 := factor_bound hn Nat.prime_two h.up
  exact ⟨hn,h2,by unfold shift; omega,Nat.sub_le _ _,(rest_le _).trans h.up⟩

theorem Large.lower (h : Large n L) {i : ℕ} (hi : i ≤ 63) : 1024*L^i ≤ n := by
  exact (Nat.mul_le_mul h.lo (Nat.pow_le_pow_right (by have := h.lo; omega) hi)).trans
    (by rw [← pow_succ']; exact h.high)

theorem Large.first (h : Large n L) : 1024*L ≤ n := by simpa using h.lower (by decide : 1 ≤ 63)

theorem cost_upper (hl : 1024 ≤ L) (b : ℕ) :
    16*cost (2560*L) b L ≤ L^24*b := by
  have h1 := Nat.pow_le_pow_left hl 15
  have h2 : 16*(2^131*2560) ≤ L^15 := (by decide : 16*(2^131*2560) ≤ 1024^15).trans h1
  unfold cost
  nlinarith only [Nat.mul_le_mul_right (L^9*b) h2]

theorem Large.g_bound (h : Large n L) (hd : d ≤ L) (hg : shift n = g*d) :
    16*cost (2560*L) 3 L+L+1 ≤ g := by
  have hl := h.lo
  have h1 := h.lower (by decide : 25 ≤ 63)
  have h2 := h.parts.2.2.1
  have h3 := Nat.mul_le_mul_left g hd
  have h4 := Nat.mul_le_mul_right L (cost_upper hl 3)
  have h5 : L^2 ≤ L^25 := Nat.pow_le_pow_right (by omega) (by decide)
  have h6 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
  nlinarith only [h1,h2,h3,h4,h5,h6,hg]

theorem pure_impossible (hp : p.Prime) (hp2 : p ≠ 2) (ha : p ≤ 2^(2560*L))
    (hl : 1024 ≤ L) (hv : v ≤ 2^L) (hm : M ≤ 2^L)
    (hd : 16*cost (2560*L) 3 L + L + 1 ≤ M)
    (hx : Gap (cost (2560*L) 3 L) (p^v) (2^M)) (hlo : 2^M ≤ 2*p^v) : False := by
  have hu : M ≤ 1+2560*L*v := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,pow_mul 2 (2560*L),pow_one]
    exact hlo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
  have hv' : 0 < v := by by_contra! hh; rw [show v = 0 by omega,mul_zero] at hu; omega
  obtain ⟨q,hq,hq2,hpq,hq'⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ q ≤ 2^3 := by
    by_cases h : p = 3
    · exact ⟨5,by decide,by decide,by omega,by decide⟩
    exact ⟨3,by decide,by decide,h,by decide⟩
  apply pair_gap (w := 0) hp hq hp2 hq2 hpq (by positivity : 0 < 2560*L) (by decide : 0 < 3)
    hq' hv' (by omega) hm hv (by nlinarith) (by simp) (by omega)
  simpa using hx

theorem exception_impossible (h : Large n L) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (ha : p ≤ 2^(2560*L)) (hv : v ≤ 2^L)
    (hr : Related n k) (hpow : ¬∃ j : ℕ, n = 2^j)
    (he : 2^shift n - rest n = p^v*q^w) (hd : q^w ∣ 2^k-k) : False := by
  obtain ⟨g,C,d,j,hd',hdL,hN,hE,_,hj,hj'⟩ :=
    exception_power hp hq hq2 h.up hr hpow he hd
  have hG := h.g_bound hdL hN
  have h2 : 2*g ≤ shift n := by rw [hN,mul_comm 2]; exact Nat.mul_le_mul_left g hd'
  have he' := h.parts.2.2.2.2
  have hc := (Nat.le_self_pow (by omega : d ≠ 0) C).trans (hE.symm.trans_le he')
  let M := shift n - g
  have hm : g+M = shift n := Nat.add_sub_of_le (by omega)
  have hm' : M ≤ 2^L := (Nat.sub_le _ _).trans (h.parts.2.2.2.1.trans h.up)
  obtain ⟨hgap,hq'⟩ := quotient_gap (M := M) hc he' hG (by rw [hm]; exact hj' :
    (2^g-C)*p^j = 2^(g+M)-rest n)
  exact pure_impossible hp hp2 ha h.lo (hj.trans hv) hm' (by omega) hgap hq'

end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k L p q v w X Y a : ℕ}

theorem no_large_relation (h : Large n L) (hr : Related n k)
    (hpow : ¬∃ j : ℕ, n = 2^j) (hk : n ≤ 3*k) : False := by
  obtain ⟨t,l,e,ht,htl,hl,he,heq,hpow'⟩ := normalized_relation hr hpow h.up
  have hl' := ht.trans htl
  have hsmall : e ≤ L^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ ≤ 2^e*n^t := Nat.le_mul_of_pos_right _ (pow_pos h.parts.1 _)
      _ = k^l := hpow'.symm
      _ ≤ (2^L)^L := (Nat.pow_le_pow_left (hr.2.1.le.trans h.up) l).trans
        (Nat.pow_le_pow_right (by positivity) hl)
      _ = _ := by rw [← pow_mul,sq]
  have hlt : l ≤ 4*t := by
    apply Nat.le_of_mul_le_mul_right _ h.parts.1
    have hu := h.lower (by decide : 2 ≤ 63)
    nlinarith only [heq,Nat.mul_le_mul_left l hk,hu,hsmall,Nat.le_mul_of_pos_left n ht]
  have hd : n^t ∣ e^l := by
    have hdv : n^t ∣ k^l := by rw [hpow']; exact dvd_mul_left _ _
    rw [Nat.dvd_pow_iff_ceilRoot_dvd hl'.ne'] at hdv ⊢
    have hdv' := (Nat.dvd_pow_iff_ceilRoot_dvd hl'.ne').mp (Nat.pow_dvd_pow n htl.le)
    rw [show e = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_of_dvd_right hdv' _)
  have h8 : L^8 < n := by
    have := h.lower (by decide : 8 ≤ 63)
    have := h.parts.1
    omega
  apply lt_irrefl (n^t)
  calc
    _ ≤ e^l := Nat.le_of_dvd (by positivity) hd
    _ ≤ (L^2)^l := Nat.pow_le_pow_left hsmall _
    _ ≤ (L^2)^(4*t) := Nat.pow_le_pow_right (he.trans_le hsmall) hlt
    _ = (L^8)^t := by rw [pow_mul,← pow_mul L 2 4]
    _ < n^t := Nat.pow_lt_pow_left h8 ht.ne'

theorem dominant_size (h : Large n L) (he : 2^shift n - rest n = X*Y)
    (hy : Y ≤ X) (ha : X ≤ 2^a) : n ≤ 3*a := by
  obtain ⟨_,_,hn,_,hr⟩ := h.parts
  have h1 := Nat.sub_add_cancel (rest_lt h.parts.1).le
  have hh : 2^shift n ≤ 2^(2*a+L+1) := by
    have h2 : X*Y ≤ 2^(2*a+L) := by
      apply (Nat.mul_le_mul ha (hy.trans ha)).trans
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h3 := hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 2*a+L))
    rw [pow_succ]; omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh
  have := h.first
  have := h.lo
  omega

theorem old_at (h : ¬∃ p, Prim n p) (hp : p.Prime) (hd : p ∣ 2^n-n) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ 2^k-k := by
  by_contra! hn
  exact h ⟨p,hp,hd,hn⟩

theorem dominant_bound (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (he : 2^shift n - rest n = p^v*Y) (hy : Y ≤ p^v) :
    p ≤ 2^(2560*L) := by
  have hd : p^v ∣ 2^n-n := by
    rw [split_sub h.parts.1,he]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd' := (dvd_pow_self p hv.ne').trans hd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd'
  by_contra! hh
  rcases lifted_power_bound h.up hk hkn hp hv (by decide : 0 < 32)
    (by omega : n ≤ 32*(n/32+1)) hh hpk hd with ⟨hr,hpk'⟩|hu
  · have h3 := dominant_size h he hy ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk').trans
      (Nat.sub_le _ _))
    apply no_large_relation h hr _ h3
    apply no_power_two_ratio (D := 0) (T := 3) hr _ h3 hpk hd'
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_left h.up 3).trans_lt (by rw [← pow_mul]; exact
      (Nat.pow_le_pow_right (by decide) (by omega : L*3 ≤ 2560*L)).trans_lt hh)
  · have := dominant_size h he hy hu
    have := h.first
    have := h.lo
    omega

def threshold (n L : ℕ) := 2^(n/L^30+1)*n^(L^30)

theorem height_fit (h : Large n L) (hq : q.Prime) (hsmall : q ≤ threshold n L) :
    16*cost (2560*L) (Nat.log 2 q+1) L + L ≤ shift n := by
  have hl := h.lo
  have hu : threshold n L ≤ 2^(n/L^30+1+L*L^30) := by
    rw [threshold,pow_add 2 (_+1),pow_mul 2 L]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.up _)
  have hq' : Nat.log 2 q ≤ n/L^30+1+L*L^30 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_log_le_self _ hq.ne_zero).trans (hsmall.trans hu))
  have h1 : 1024*L^24 ≤ L^30 := by
    exact (Nat.mul_le_mul hl le_rfl).trans (by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by decide))
  have h2 := Nat.div_mul_le_self n (L^30)
  have h3 := h.lower (by decide : 55 ≤ 63)
  have h4 := h.lower (by decide : 24 ≤ 63)
  have h5 := h.first
  have h6 := h.parts.2.2.1
  have h7 := cost_upper hl (Nat.log 2 q+1)
  nlinarith only [h2,h3,h4,h5,h6,h7,Nat.mul_le_mul_right (n/L^30) h1,
    Nat.mul_le_mul_left (L^24) hq']

theorem factor_bit {a : ℕ} (hp : p.Prime) (h : p^v ≤ 2^a) :
    v ≤ a ∧ (Nat.log 2 p+1)*v ≤ 2*a := by
  have h1 : v ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left hp.two_le v).trans h)
  have h2 : Nat.log 2 p*v ≤ a := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]; exact (Nat.pow_le_pow_left (Nat.pow_log_le_self _ hp.ne_zero) _).trans h
  rw [add_mul,one_mul]; exact ⟨h1,by omega⟩

theorem small_impossible (h : Large n L) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) (hv : 0 < v)
    (he : 2^shift n - rest n = p^v*q^w)
    (hn : n ≤ 3*(2560*L*v)) (hsmall : q ≤ threshold n L) : False := by
  have hl := h.lo
  have h1 := height_fit h hq hsmall
  have h2 := h.parts.2.2.2.1
  have h3 := h.parts.2.2.2.2
  have hu := he.symm.trans_le (Nat.sub_le _ _)
  have hv' := (factor_bit hp ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos w)).trans hu)).1
  have hw' := (factor_bit hq ((Nat.le_mul_of_pos_left _ (pow_pos hp.pos v)).trans hu)).2
  apply pair_gap (w := w) (b := Nat.log 2 q+1) hp hq hp2 hq2 hpq (by positivity : 0 < 2560*L)
    (by omega) (Nat.lt_pow_succ_log_self (by decide) _).le hv (by omega) (h2.trans h.up)
    (hv'.trans (h2.trans h.up)) (by nlinarith only [h2,hn,show 0 ≤ L*v by positivity])
    (by nlinarith only [hw',h2,hn,show 0 ≤ L*v by positivity]) (by omega)
  constructor
  · rw [Nat.sub_eq_zero_of_le hu,mul_zero]; omega
  · rw [← he,Nat.sub_sub_self (rest_lt h.parts.1).le]
    exact (Nat.mul_le_mul_left _ h3).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

theorem both_impossible (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hv : 0 < v) (hw : 0 < w) (he : 2^shift n - rest n = p^v*q^w) (hy : q^w ≤ p^v) : False := by
  have ha := dominant_bound h hbad hp hv he hy
  have hn := dominant_size h he hy (by rw [pow_mul]; exact Nat.pow_le_pow_left ha _ :
    p^v ≤ 2^(2560*L*v))
  by_cases hs : q ≤ threshold n L
  · exact small_impossible h hp hq hp2 hq2 hpq hv he hn hs
  have hd : q^w ∣ 2^n-n := by
    rw [split_sub h.parts.1,he]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hd' := (dvd_pow_self q hw.ne').trans hd
  obtain ⟨k,hk,hkn,hqk⟩ := old_at hbad hq hd'
  have hl := h.lo
  have ht : 0 < L^30 := by positivity
  have hT := h.lower (by decide : 30 ≤ 63)
  have h3 : 3 ≤ n/L^30+1 := Nat.succ_le_succ ((Nat.le_div_iff_mul_le ht).mpr (by omega))
  have hh : n ≤ L^30*(n/L^30+1) := (Nat.div_lt_iff_lt_mul ht).mp
    (Nat.lt_succ_self _) |>.le.trans_eq (mul_comm _ _)
  obtain ⟨hpow,hr,hu⟩ := large_prime_structure hk hkn hqk hd' hh h3 hq (by omega) (lt_of_not_ge hs)
  have hv' := (factor_bit hp ((Nat.le_mul_of_pos_right _ (pow_pos hq.pos w)).trans
    (he.symm.trans_le (Nat.sub_le _ _)))).1
  exact exception_impossible h hp hq hp2 hq2 ha (hv'.trans (h.parts.2.2.2.1.trans h.up)) hr hpow he (hu _ hd)

end PrimeCollision.PairGrid

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset PairGrid

theorem primitive_of_two_odd (hc : okRelations = true) {n : ℕ}
    (hn : 2^1024 ≤ n) (h : ((2^n-n).primeFactors.erase 2).card ≤ 2) :
    ∃ p : ℕ, Prim n p := by
  by_cases h1 : ((2^n-n).primeFactors.erase 2).card ≤ 1
  · exact primitive_of_one_odd hc ((Nat.pow_le_pow_right (by decide) (by decide)).trans hn) h1
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  let L := Nat.log 2 n+1
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hL : Large n L := ⟨by unfold L; omega,
    (log_sixtyfour hl).trans (Nat.pow_log_le_self 2 hn'.ne'),
    (Nat.lt_pow_succ_log_self (by decide) _).le⟩
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp
    (show ((2^n-n).primeFactors.erase 2).card = 2 by omega)
  have hx (r : ℕ) (hr : r ∈ ({p,q} : Finset ℕ)) :
      r ≠ 2 ∧ r.Prime ∧ 0 < (2^n-n).factorization r := by
    rw [← he] at hr
    obtain ⟨hr2,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrp,hrd,_⟩ := Nat.mem_primeFactors.mp hr'
    exact ⟨hr2,hrp,(hrp.dvd_iff_one_le_factorization hz.ne').mp hrd⟩
  obtain ⟨hp2,hp,hv⟩ := hx p (by simp)
  obtain ⟨hq2,hq,hw⟩ := hx q (by simp)
  have heq := odd_split hz hpq he
  rw [sub_factor_two hn'] at heq
  have e := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^n.factorization 2)
    ((split_sub hn').symm.trans heq)
  by_contra hbad
  rcases le_total (q^(2^n-n).factorization q) (p^(2^n-n).factorization p) with hle|hle
  · exact both_impossible hL hbad hp hq hp2 hq2 hpq hv hw e hle
  · rw [mul_comm] at e
    exact both_impossible hL hbad hq hp hq2 hp2 hpq.symm hw hv e hle

end PrimeCollision


namespace PrimeCollision.RealGrid
open Finset Real
noncomputable section
variable {T S D X : ℕ}
theorem approx_weight {u v t m r : ℝ} {y s : ℕ} (hd : 0 < D) (hu : 0 ≤ u)
    (hU : exp u ≤ (2:ℝ)^D) (hV : exp v ≤ (2:ℝ)^D) (ht : 0 ≤ t) (ht' : t ≤ exp v)
    (hT : ((2:ℝ)^D)^16 * (exp v - t) ≤ ((2:ℝ)^D)^2)
    (hm : 0 ≤ m) (hm' : m ≤ ((2:ℝ)^D)^2) (hr : exp r ≤ (2:ℝ)^D) (hg : Good D y s (r+(u+v))) :
    ((2:ℝ)^D)^5 * |m*(y:ℝ)^s - m*(exp r*(trunc u (16*D)*t))| ≤ 1 := by
  let B := (2:ℝ)^D
  have hb : 2 ≤ B := by unfold B; exact_mod_cast (Nat.le_self_pow hd.ne' 2)
  have h1 : 1 ≤ B := by linarith only [hb]
  have h2 := trunc_le hu (16*D)
  have h3 := approx_tail hu hU
  unfold Good at hg
  rw [Real.exp_add,Real.exp_add] at hg
  have ht0 : 0 ≤ trunc u (16*D) := sum_nonneg fun j _ => term_pos hu _
  have h4 := mul_le_mul h2 ht' ht (exp_pos _).le
  have h5 : B^16 * (exp u * exp v - trunc u (16*D)*t) ≤ B^4 := by
    have ha := mul_le_mul h3 hV (exp_pos _).le (by positivity)
    have hb' := mul_le_mul hT (h2.trans hU) ht0 (by positivity)
    apply le_trans _ (show 2*B^3 ≤ B^4 by
      exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ B^3)).trans_eq (by ring))
    unfold B
    linarith only [ha,hb']
  have h6 : B^16 * |(y:ℝ)^s-exp r*(trunc u (16*D)*t)| ≤ B^6 := by
    have ha := hg.trans (mul_le_mul hr (mul_le_mul hU hV (exp_pos _).le (by positivity))
      (by positivity) (by positivity))
    rw [abs_sub_comm] at ha
    refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (exp r*(exp u*exp v)) _) (by positivity)).trans ?_
    rw [mul_add,abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h4 (exp_pos r).le)),
      ← mul_sub,mul_left_comm (B^16) (exp r)]
    apply (add_le_add ha (mul_le_mul hr h5 (by positivity) (by positivity))).trans
    have he : B^3 ≤ B^5 := pow_le_pow_right₀ h1 (by decide)
    change B*(B*B)+B*B^4 ≤ B^6
    linarith only [he,mul_le_mul_of_nonneg_right hb (show 0 ≤ B^5 by positivity)]
  rw [← mul_sub,abs_mul,abs_of_nonneg hm,mul_left_comm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^11)
  rw [mul_left_comm,← mul_assoc (B^11),mul_one]
  change m * (B^11*B^5*_) ≤ B^11
  rw [← pow_add]
  apply (mul_le_mul hm' h6 (by positivity) (by positivity)).trans
  rw [← pow_add]
  exact pow_le_pow_right₀ h1 (by decide)

theorem weighted_vanish {Z : ℕ} (θ μ γ : Fin S → ℝ)
    (hG : ∀ s, exp (γ s) ≤ (2:ℝ)^D) (ht : ∀ s, 0 ≤ θ s) (hu : ∀ s, 0 ≤ μ s)
    (hU : ∀ s, exp (θ s*X) ≤ (2:ℝ)^D) (hV : ∀ s, exp (μ s*Z) ≤ (2:ℝ)^D)
    (hX : 0 < X) (hT : X^T ≤ 2^D) (hZ : 0 < Z) (hT' : Z^T ≤ 2^D) (hd : 0 < D)
    (hc : S*(T*T) ≤ 2^D) (hm : 12*((T+16*D)*(T+16*D)) < S*(T*T)) :
    ∃ c : Fin S → ZeroGrid.Coef T T, c ≠ 0 ∧ ∀ x z y : ℕ, x ≤ X → z ≤ Z →
      (∀ s, Good D y s.val (γ s+(θ s*x+μ s*z))) →
      ∑ s : Fin S, ZeroGrid.polyVal (c s) x z * (y:ℤ)^s.val = 0 := by
  let W (i : Fin S × Fin T × Fin T) (r : Fin (T+16*D) × Fin (T+16*D)) :=
    exp (γ i.1) * (axis D X (θ i.1) i.2.1.val r.1.val * axis D Z (μ i.1) i.2.2.val r.2.val)
  have hb : 1 ≤ (2:ℝ)^D := one_le_pow₀ (by norm_num)
  have hw (i r) : W i r ≤ ((2:ℝ)^D)^6 := by
    apply (mul_le_mul (hG i.1) (mul_le_mul (axis_bound (ht _) (hU _) hX hT i.2.1 r.1.val)
      (axis_bound (hu _) (hV _) hZ hT' i.2.2 r.2.val)
      (axis_nonneg (hu _) _ _) (by positivity))
      (mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _)) (by positivity)).trans
    rw [← pow_add,← pow_succ']
    exact pow_le_pow_right₀ hb (by decide)
  obtain ⟨c,hn,he⟩ := rank_drop
    (fun i r => mul_nonneg (exp_pos _).le (mul_nonneg (axis_nonneg (ht _) _ _) (axis_nonneg (hu _) _ _))) hw
    (by simpa using hc) hd (by simpa using hm)
  refine ⟨fun s j => c (s,j),fun h => hn (funext fun i => congrFun (congrFun h i.1) i.2),?_⟩
  intro x z y hx hz hg
  have e := he (fun i => x^i.2.1.val*z^i.2.2.val*y^i.1.val)
    (fun r => ((x:ℝ)/X)^r.1.val * ((z:ℝ)/Z)^r.2.val)
    (by intros; positivity) (fun r => mul_le_one₀ (unit_pow _ hX hx) (by positivity) (unit_pow _ hZ hz)) (by
      intro i
      have hU' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (x:ℝ) ≤ X by exact_mod_cast hx) (ht i.1))).trans (hU i.1)
      have hV' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (show (z:ℝ) ≤ Z by exact_mod_cast hz) (hu i.1))).trans (hV i.1)
      have hv' := mul_nonneg (hu i.1) (Nat.cast_nonneg z)
      have h := approx_weight hd (mul_nonneg (ht i.1) (Nat.cast_nonneg _)) hU' hV'
        (sum_nonneg fun j _ => term_pos hv' j) (trunc_le hv' _) (approx_tail hv' hV')
        (by positivity) (show (x:ℝ)^i.2.1.val * (z:ℝ)^i.2.2.val ≤ ((2:ℝ)^D)^2 from by
          rw [sq]
          exact mul_le_mul (power_cap i.2.1.isLt.le hX hx hT)
            (power_cap i.2.2.isLt.le hZ hz hT') (by positivity) (by positivity)) (hG i.1) (hg i.1)
      push_cast
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc (exp (γ i.1)),mul_mul_mul_comm (axis D X _ _ _) (axis D Z _ _ _) _ _, ← mul_sum,
        ← sum_mul, axis_eval D _ _ _ hX, axis_eval D _ _ _ hZ]
      rw [mul_mul_mul_comm ((x:ℝ)^i.2.1.val) (trunc _ _) _ _]
      rw [mul_left_comm (exp (γ i.1))]; exact h)
  rw [Fintype.sum_prod_type] at e
  simp only [ZeroGrid.polyVal,Int.natCast_mul,Int.natCast_pow,mul_assoc,sum_mul] at e ⊢
  exact e

end
end PrimeCollision.RealGrid

namespace PrimeCollision.Plane
open Polynomial Finset ZeroGrid TranslateDet RealGrid Real
noncomputable section
variable {U : Type} {T S D M N : ℕ}
theorem offset_line [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ) (θ μ γ : ℝ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (hy : Function.Injective y) (hp : ∀ i, 0 < y i)
    (hr : ∀ i, 0 ≤ (γ + rate θ μ x z i))
    (hb : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
    {s : Finset Point} (hs : s ⊆ univ.image (point x z)) (ha : Aligned s)
    (hbig : S*T < s.card) : False := by
  have hh (i : s) : ∃ j : U, point x z j = i.val := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hs i.property)
    exact ⟨j,hj⟩
  choose f hf using hh
  have hfi : Function.Injective f := by
    intro i j h
    apply Subtype.ext; rw [← hf,← hf,h]
  obtain ⟨t,α,β,hin,ht,he⟩ := line_param (x ∘ f) (z ∘ f) θ μ ha hf
    (fun i => hx _) (fun i => hz _)
  have hT : (2*max M N)^T ≤ 2^D := by
    rcases le_total M N with h|h
    · rw [max_eq_right h]; exact hsz.nz
    rw [max_eq_left h]; exact hsz.mx
  have h1 := hsz.rank1
  have ht' : 0 < T := Nat.pos_of_ne_zero fun h => by simp [h] at h1
  exact line_forbidden t (y ∘ f) (fun i => γ + rate θ μ x z (f i)) α (γ+β) hin (hy.comp hfi)
    (fun i => hp _) ht (fun i => hr _) (by
      intro i; change γ+rate θ μ (x ∘ f) (z ∘ f) i = _; rw [he]; ring) (fun i => hb _) (fun i j => hg _ _) hT hsz.pos
    ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right T ht')).trans hsz.count) h1 (by simpa)

theorem offset_contra [Fintype U] (hsz : Sizes S T D M N) (x z y : U → ℕ)
    (a b : Fin S → ℕ) (θ μ γ : ℝ) (hγ : 0 ≤ γ) (ht : 0 ≤ θ) (hu : 0 ≤ μ)
    (hx : ∀ i, x i ≤ M) (hz : ∀ i, z i ≤ N) (ha : ∀ i j, z i + a j ≤ N)
    (hy : Function.Injective y) (hp : ∀ i, 0 < y i) (hb : ∀ i, 0 < b i)
    (hbi : Function.Injective b)
    (hG : ∀ s : Fin S, exp (s.val*(γ+γ)) ≤ (2:ℝ)^D)
    (hU : ∀ s : Fin S, exp (s.val*θ*M) ≤ (2:ℝ)^D)
    (hV : ∀ s : Fin S, exp (s.val*μ*N) ≤ (2:ℝ)^D)
    (hB : ∀ i (s : Fin S), exp (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z i))) ≤ (2:ℝ)^D)
    (hg : ∀ i j (s : Fin S), Good D (y i*y j) s.val (s.val*((γ + rate θ μ x z i)+(γ + rate θ μ x z j))))
    (hg' : ∀ i j (s : Fin S), Good D (b j*y i) s.val
      (s.val*(γ+γ)+(s.val*θ*x i + s.val*μ*↑(z i+a j))))
    (hfew : ((univ.image (point x z)).offDiag.image delta).card ≤ 8*(univ.image (point x z)).card)
    (hbig : 128*(4*(S*T))^2 ≤ (univ.image (point x z)).card) : False := by
  obtain ⟨c,hc,he⟩ := weighted_vanish (fun s : Fin S => s.val*θ) (fun s => s.val*μ)
    (fun s => s.val*(γ+γ)) hG
    (by intros; positivity) (by intros; positivity) hU hV hsz.mpos
    ((Nat.pow_le_pow_left (show M ≤ 2*M by omega) _).trans hsz.mx) hsz.npos
    ((Nat.pow_le_pow_left (show N ≤ 2*N by omega) _).trans hsz.nz) hsz.pos hsz.count hsz.rank2
  obtain ⟨g,hne,h1,h2,he'⟩ := plane_eliminate hc a b hb hbi
  have hst := hsz.rank1
  obtain ⟨s,hs,hbig',hal⟩ := aligned_points hfew hbig hne (by omega) (by
    intro t ht'
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht'
    exact he' _ _ _ (hp i) fun j => he _ _ _ (hx i) (ha i j) (hg' i j))
  exact offset_line hsz x z y θ μ γ hx hz hy hp (by intro i; unfold rate; positivity)
    hB hg hs hal (by omega)

end
end PrimeCollision.Plane

namespace PrimeCollision.RealGrid
set_option maxHeartbeats 800000 in
theorem near_power_relative {v N p q L : ℕ} (hl : 2 ≤ L) (hnL : N ≤ 2^L)
    (hp : 2 ≤ p) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (h : p^v ≤ 2^N) (hm : N ≤ L*v) (hb : 2^(2^44*L^3)*(2^N-p^v) ≤ 2^N) :
    v < 2^40*L^2 := by
  by_contra! hv
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  have hvn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_le_pow_left hp v).trans h)
  obtain ⟨b,hb',hlo,hhi⟩ := ratio_ceil hv' hvn
  let S := 512*L
  let R := 2048*b
  let T := R^2*S
  let J := 12288*S
  let I := b^2*J
  let m := b*J
  let D := 32768*b^2*S^2
  let X := 2*I*v
  have hS : 0 < S := by unfold S; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hI : 0 < I := by unfold I; positivity
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < T := by unfold T; positivity
  have hD : 0 < D := by unfold D; positivity
  have hX : 0 < X := by unfold X; positivity
  have hJS : J*S ≤ v := by
    unfold J S
    nlinarith only [hv,sq_nonneg L]
  have hJN := ((Nat.le_mul_of_pos_right J hS).trans hJS).trans hvn
  have hD' : D = 4*L*T := by unfold D T R S; ring
  have hfit : b^2 ≤ 4*L := by
    apply Nat.le_of_mul_le_mul_left _ hv'
    nlinarith only [hhi,hm]
  have hcost : 2^(8*D)*(2^N-p^v) ≤ 2^N := by
    apply le_trans _ hb
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    unfold D S
    nlinarith only [Nat.mul_le_mul_right (L^2) hfit,show 0 ≤ L^3 by positivity]
  have hxt : X^T ≤ 2^D := by
    rw [hD',pow_mul 2 (4*L)]
    exact Nat.pow_le_pow_left (fit_abscissa hl hnL hhi hJN rfl) _
  have hsx : S*X ≤ v*D := by
    unfold X I J D
    nlinarith only [show 0 ≤ b^2*S^2*v by positivity]
  have hts : T*S = 128*D := by unfold T R D; ring
  have hD16 : 16 ≤ D := by
    unfold D
    have := Nat.one_le_pow 2 b hb'
    have := Nat.one_le_pow 2 S hS
    nlinarith only [Nat.mul_le_mul (Nat.one_le_pow 2 b hb') (Nat.one_le_pow 2 S hS)]
  have htl : T ≤ D := by rw [hD']; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hmax : I*v+J*N ≤ X := by unfold X I; nlinarith only [Nat.mul_le_mul_left J hlo]
  have hbig := large_grid hS hR (show m = 6*S*R by unfold m J R; ring) (show T = R^2*S by rfl)
  exact real_grid_contradiction hv' h hcost hX hxt hsx (hts.trans_le (upper_exp hD16))
    hD htl (by omega) hS hR (show I*J=m*m by unfold I m; ring) hJS hmax hbig
    (by omega) hq hqp hq2

end PrimeCollision.RealGrid

namespace PrimeCollision.RationalGrid
open PairGrid RealGrid
variable {A B P R r D U p q d e N v L K i j i' j' : ℕ}

theorem pow_relative (h : A ≤ B) (hg : U*(B-A) ≤ B) (r : ℕ) :
    U*(B^r-A^r) ≤ r*B^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : B^(r+1)-A^(r+1) = (B^r-A^r)*B + A^r*(B-A) := by
      rw [pow_succ,pow_succ,Nat.sub_mul,Nat.mul_sub]
      have := Nat.mul_le_mul_right B (Nat.pow_le_pow_left h r)
      have := Nat.mul_le_mul_left (A^r) h
      omega
    rw [he,pow_succ]
    nlinarith only [Nat.mul_le_mul_right B ih, Nat.mul_le_mul
      (Nat.pow_le_pow_left h r) hg]

theorem lift_ratio (hB : 0 < B) (h : A ≤ B) (hg : 2^(32*D)*(B-A) ≤ B)
    (hr : r ≤ 2^(16*D)) (he : P*B^r = R*A^r) :
    P ≤ R ∧ 2^(16*D)*(R-P) ≤ R := by
  have hb := pow_pos hB r
  have h1 : P ≤ R := Nat.le_of_mul_le_mul_right (he.trans_le
    (Nat.mul_le_mul_left R (Nat.pow_le_pow_left h r))) hb
  refine ⟨h1,?_⟩
  have hu := pow_relative h hg r
  rw [show 32*D=16*D+16*D by omega,pow_add] at hu
  have hh : 2^(16*D)*(B^r-A^r) ≤ B^r := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(16*D))
    rw [← mul_assoc]; exact hu.trans (Nat.mul_le_mul_right _ hr)
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [mul_assoc,Nat.sub_mul,he,← Nat.mul_sub,mul_left_comm]
  exact Nat.mul_le_mul_left R hh

theorem collide_id (hp : 0 < p) (hi : i ≤ N*r+i') (hj : j' ≤ v*r+j)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) :
    p^(v*r+j-j')*(2^N*d)^r = 2^(N*r+i'-i)*(p^v*e)^r := by
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^i*p^j')
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  calc
    _ = p^(v*r+j-j')*p^j'*2^(N*r)*(2^i*d^r) := by ring
    _ = 2^(N*r)*p^(v*r)*(2^i*p^j*d^r) := by
      rw [← pow_add,Nat.sub_add_cancel hj,pow_add]; ring
    _ = 2^(N*r+i'-i)*2^i*(p^(v*r)*e^r)*p^j' := by
      rw [← pow_add,Nat.sub_add_cancel hi,pow_add,he]; ring
    _ = _ := by ring

def side (L : ℕ) := 2^128*L^12
def prec (L : ℕ) := 2^155*L^15

structure Near (p d e v N L : ℕ) : Prop where
  lo : 2 ≤ L
  ppos : 2 ≤ p
  ord : e < d
  epos : 0 < e
  cap : d ≤ 2^L
  vcap : v ≤ 2^L
  ncap : N ≤ 2^L
  coeff : N ≤ L*v
  vbig : 2^180*L^18 ≤ v
  nbig : side L ≤ N
  low : p^v*e ≤ 2^N*d
  high : 2^(32*prec L)*(2^N*d-p^v*e) ≤ 2^N*d

theorem Near.lower (h : Near p d e v N L) : 2*side L ≤ v ∧ 2*(2^40*(4*L)^2) ≤ v := by
  have hl := h.lo
  constructor
  · unfold side
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (by decide : 2*2^128 ≤ 2^180)
      (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 12 ≤ 18))).trans h.vbig
  · apply le_trans _ h.vbig
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 18),sq_nonneg L]

theorem Near.precise (h : Near p d e v N L) :
    L ≤ 16*prec L ∧ 2^44*(4*L)^3 ≤ 16*prec L := by
  have hl := h.lo
  unfold prec
  constructor
  · nlinarith only [Nat.le_self_pow (by decide : 15 ≠ 0) L,show 0 ≤ L^15 by positivity]
  · nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 3 ≤ 15),
      show 0 ≤ L^15 by positivity]

theorem collide_absurd (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    (hr : 0 < r) (hr' : r ≤ side L)
    (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (he : 2^i*p^j*d^r = 2^i'*p^j'*e^r) : False := by
  let M := N*r+i'-i
  let V := v*r+j-j'
  have h1 := h.lower.1
  have h2 := h.lower.2
  have h3 := h.nbig
  have h4 := Nat.le_mul_of_pos_right N hr
  have h5 := Nat.le_mul_of_pos_right v hr
  have hp := h.ppos
  have he' := collide_id (by omega : 0 < p)
    (by omega : i ≤ N*r+i') (by omega : j' ≤ v*r+j) he
  have hd : 0 < d := h.epos.trans h.ord
  have hl := h.lo
  have hr2 := hr'.trans (h.nbig.trans h.ncap)
  obtain ⟨hlo,hhi⟩ := lift_ratio (by positivity) h.low h.high
    (hr2.trans (Nat.pow_le_pow_right (by decide) h.precise.1)) he'
  have hM : M ≤ 2^(4*L) := by
    have hu := Nat.mul_le_mul h.ncap hr2
    rw [← pow_add] at hu
    have hu' := hi'.trans (h.nbig.trans (h.ncap.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ L+L))))
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : L+L+1 ≤ 4*L))
    rw [pow_succ]; unfold M; omega
  have hV : 2^40*(4*L)^2 ≤ V := by unfold V; omega
  have hv : v*r ≤ 2*V := by unfold V; omega
  have hm : M ≤ 4*L*V := by
    have hu := Nat.mul_le_mul_right r h.coeff
    have hb : M ≤ 2*(N*r) := by unfold M; omega
    nlinarith only [hb,hu,Nat.mul_le_mul_left L hv]
  exact (near_power_relative (by omega) hM hp hq hqp hq2 hlo hm
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.precise.2)).trans hhi)).not_ge hV

def mult (d e K k : ℕ) := d^k*e^(K-k)
def ordinate (p d e K i j k : ℕ) := 2^i*p^j*mult d e K k

theorem mult_pos (hd : 0 < d) (he : 0 < e) (K k : ℕ) : 0 < mult d e K k := by
  unfold mult; positivity

theorem mult_strict (he : 0 < e) (hd : e < d) {i j K : ℕ} (hij : i < j) (hj : j ≤ K) :
    mult d e K i < mult d e K j := by
  unfold mult
  rw [show K-i=(j-i)+(K-j) by omega,pow_add,← mul_assoc,
    show d^j=d^i*d^(j-i) by rw [← pow_add,Nat.add_sub_of_le hij.le]]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hd (by omega : j-i ≠ 0))
      (pow_pos (he.trans hd) _)) (by positivity)

theorem unequal_last (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2)
    {k k' : ℕ} (hi : i ≤ side L) (hi' : i' ≤ side L) (hj' : j' ≤ side L)
    (hk : k ≤ side L) (hk' : k' < k)
    (he : ordinate p d e (side L) i j k = ordinate p d e (side L) i' j' k') : False := by
  have he' := h.epos
  have hd := he'.trans h.ord
  apply collide_absurd h hq hqp hq2 (by omega : 0 < k-k') (by omega) hi hi' hj' (j := j)
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < d^k'*e^(side L-k))
  unfold ordinate mult at he
  rw [show d^k = d^(k-k')*d^k' by rw [← pow_add,Nat.sub_add_cancel hk'.le],
    show e^(side L-k') = e^(k-k')*e^(side L-k) by rw [← pow_add]; congr 1; omega] at he
  nlinarith only [he]

abbrev Cube (K : ℕ) := Box K K K
def y (p d e : ℕ) (i : Cube K) := ordinate p d e K i.1.val i.2.1.val i.2.2.val

theorem y_injective (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬ q ∣ 2) :
    Function.Injective (y (K := side L) p d e) := by
  intro a b he
  have he' := h.epos
  have hd := he'.trans h.ord
  have h3 : a.2.2 = b.2.2 := by
    apply Fin.ext
    rcases lt_trichotomy a.2.2.val b.2.2.val with hl|hl|hl
    · exact (unequal_last h hq hqp hq2 b.1.isLt.le a.1.isLt.le a.2.1.isLt.le b.2.2.isLt.le hl he.symm).elim
    · exact hl
    · exact (unequal_last h hq hqp hq2 a.1.isLt.le b.1.isLt.le b.2.1.isLt.le a.2.2.isLt.le hl he).elim
  unfold y ordinate at he
  rw [h3] at he
  have heq := Nat.eq_of_mul_eq_mul_right (mult_pos hd he' _ _) he
  have hp := h.ppos
  have hc := ZeroGrid.yy_inj (by omega : 0 < p) hq hqp hq2
    (i := (a.1.val,a.2.1.val)) (j := (b.1.val,b.2.1.val)) heq
  exact Prod.ext (Fin.ext (congrArg Prod.fst hc))
    (Prod.ext (Fin.ext (congrArg Prod.snd hc)) h3)

end PrimeCollision.RationalGrid

namespace PrimeCollision.RationalGrid
open PairGrid RealGrid Real Plane
noncomputable section
variable {p d e v N L K i j k S D s : ℕ}

def mu (v d e : ℕ) := slope v d - slope v e
def off (K e : ℕ) := K * Real.log e

theorem mu_pos (he : 0 < e) (hd : e < d) : 0 ≤ mu v d e := by
  apply sub_nonneg.mpr
  exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
    (by exact_mod_cast hd.le)) (by positivity)

theorem off_pos (he : 0 < e) : 0 ≤ off K e :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast he : 1 ≤ (e:ℝ)))

theorem exp_denom (he : 0 < e) (hd : 0 < d) (hv : 0 < v) (K x z s : ℕ) :
    exp ((s:ℝ)*(off K e+(slope v 2*x+mu v d e*z)))^v * (e:ℝ)^(z*s) =
      ((e:ℝ)^(K*v)*((2:ℝ)^x * (d:ℝ)^z))^s := by
  have he' : 0 < (e:ℝ) := by positivity
  rw [mul_pow,← exp_id hv hd,← pow_mul (e:ℝ)]
  have hp (a : ℕ) : (e:ℝ)^a = exp (a*Real.log e) := by rw [Real.exp_nat_mul,Real.exp_log he']
  rw [hp (z*s),hp (K*v*s),← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,← exp_add]
  congr 1
  unfold off mu PairGrid.slope
  push_cast
  have hh : (v:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem rational_good (hp : 0 < p) (hd : 0 < d) (he : 0 < e) (hv : 0 < v)
    (hlo : p^v*e ≤ 2^N*d) (hhi : 2^(16*D)*(2^N*d-p^v*e) ≤ 2^N*d)
    (hj : j*s ≤ v) (hk : k ≤ K) (i : ℕ) :
    Good D (ordinate p d e K i j k) s
      ((s:ℝ)*(off K e+(slope v 2*↑(i*v+j*N)+mu v d e*↑(k*v+j)))) := by
  have hg : Gap D (p^v*e) (2^N*d) := ⟨by rw [Nat.sub_eq_zero_of_le hlo,mul_zero]; omega,hhi⟩
  refine gap_ratio (by positivity) (by positivity) (by positivity) (exp_pos _) hv hj ?_ hg
  apply mul_right_cancel₀ (by positivity : (e:ℝ)^((k*v+j)*s) ≠ 0)
  rw [mul_right_comm _ ((↑(p^v*e):ℝ)^(j*s)),exp_denom he hd hv]
  unfold ordinate mult
  push_cast
  simp only [mul_pow,← pow_mul]
  rw [show (i*v+j*N)*s=i*s*v+N*(j*s) by ring,pow_add,
    show v*(j*s) = j*s*v by ring,
    show (k*v+j)*s = k*s*v + j*s by ring,
    show K*v*s=(K-k)*s*v+k*s*v by
      rw [show (K-k)*s*v+k*s*v=(K-k+k)*s*v by ring,Nat.sub_add_cancel hk]; ring,
    pow_add,pow_add,pow_add]
  ring

def height (v d e K x z : ℕ) := off K e+(slope v 2*x+mu v d e*z)

theorem height_nonneg (he : 0 < e) (hd : e < d) (K x z : ℕ) :
    0 ≤ height v d e K x z :=
  add_nonneg (off_pos he) (add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
    (mul_nonneg (mu_pos he hd) (by positivity)))

theorem height_mono {x z X Z : ℕ} (he : 0 < e) (hd : e < d)
    (hx : x ≤ X) (hz : z ≤ Z) :
    height v d e K x z ≤ height v d e K X Z :=
  add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hx)
    (slope_pos (by decide))) (mul_le_mul_of_nonneg_left (by exact_mod_cast hz) (mu_pos he hd)))

theorem height_limit {x z : ℕ} (he : 0 < e) (hd : e < d) (hv : 0 < v) (hc : d ≤ 2^L)
    (h : s*(K*L*v+x+L*z) ≤ v*D) :
    exp (s*height v d e K x z) ≤ (2:ℝ)^D := by
  apply le_trans _ (exp_bound hv h)
  apply exp_le_exp.mpr
  have hm : mu v d e ≤ L*slope v 2 :=
    (sub_le_self _ (slope_pos he)).trans (slope_le (he.trans hd) hc)
  have h1 : off K e ≤ (K:ℝ)*L*v*slope v 2 := by
    have h2 := mul_le_mul_of_nonneg_left (slope_le (v := v) he (hd.le.trans hc))
      (show 0 ≤ (K:ℝ)*v by positivity)
    have e1 : off K e = (K:ℝ)*v*slope v e := by
      unfold off PairGrid.slope
      have : (v:ℝ) ≠ 0 := by positivity
      field_simp
    rw [e1]; exact h2.trans_eq (by ring)
  have h2 := add_le_add h1 (add_le_add (le_refl (slope v 2 * (x:ℝ)))
    (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg z)))
  apply (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg s)).trans
  unfold scale PairGrid.slope
  push_cast; exact le_of_eq (by ring)

theorem ordinate_mul {k' K' i' j' : ℕ} (hk : k ≤ K) (hk' : k' ≤ K') :
    ordinate p d e K i j k * ordinate p d e K' i' j' k' =
      ordinate p d e (K+K') (i+i') (j+j') (k+k') := by
  unfold ordinate mult
  rw [show K+K'-(k+k') = K-k+(K'-k') by omega]
  simp only [pow_add]; ring

def z (v : ℕ) (i : Cube K) := i.2.2.val*v+i.2.1.val

theorem Near.pos (h : Near p d e v N L) : 0 < v ∧ 0 < p ∧ 0 < d := by
  have hl := h.lo
  exact ⟨lt_of_lt_of_le (by positivity) h.vbig,lt_of_lt_of_le (by decide) h.ppos,h.epos.trans h.ord⟩

theorem Near.approx (h : Near p d e v N L) (hj : j*s ≤ v) (hk : k ≤ K) (i : ℕ) :
    Good (prec L) (ordinate p d e K i j k) s
      ((s:ℝ)*height v d e K (i*v+j*N) (k*v+j)) :=
  rational_good h.pos.2.1 h.pos.2.2 h.epos h.pos.1 h.low
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : 16*prec L ≤ 32*prec L))).trans
      h.high) hj hk i

theorem good_pair (h : Near p d e v N L) (hJ : 2*K*S ≤ v)
    (a b : Cube K) (s : Fin S) :
    Good (prec L) (y p d e a * y p d e b) s.val ((s.val:ℝ)*
      ((off K e + rate (slope v 2) (mu v d e) (first v N) (z v) a) +
        (off K e + rate (slope v 2) (mu v d e) (first v N) (z v) b))) := by
  have hj := (Nat.mul_le_mul (show a.2.1.val+b.2.1.val ≤ 2*K by omega) s.isLt.le).trans hJ
  have hk := Nat.add_le_add a.2.2.isLt.le b.2.2.isLt.le
  unfold y
  rw [ordinate_mul a.2.2.isLt.le b.2.2.isLt.le]
  apply (show _ = _ from ?_).mp (h.approx hj hk (a.1.val+b.1.val))
  congr 1
  unfold height off rate first z
  push_cast; ring

theorem good_shift (h : Near p d e v N L) (hJ : 2*K*S ≤ v) (hs : S ≤ K)
    (a : Cube K) (b s : Fin S) :
    Good (prec L) (mult d e K b.val * y p d e a) s.val
      ((s.val:ℝ)*(off K e+off K e) +
        (s.val*slope v 2*first v N a+s.val*mu v d e*↑(z v a+b.val*v))) := by
  have hj := (Nat.mul_le_mul (show a.2.1.val ≤ 2*K by omega) s.isLt.le).trans hJ
  have hk := Nat.add_le_add (b.isLt.le.trans hs) a.2.2.isLt.le
  have he : mult d e K b.val = ordinate p d e K 0 0 b.val := by simp [ordinate]
  unfold y
  rw [he,ordinate_mul (b.isLt.le.trans hs) a.2.2.isLt.le,zero_add,zero_add]
  apply (show _ = _ from ?_).mp (h.approx hj hk a.1.val)
  congr 1
  unfold height off first z
  push_cast; ring

end
end PrimeCollision.RationalGrid

namespace PrimeCollision.RationalGrid
open Finset Plane Real RealGrid PairGrid
noncomputable section
variable {p q d e v N L K S T D M Z : ℕ}
def cubePoints (v N K : ℕ) := (univ : Finset (Cube K)).image
  (point (first v N) (z v))

def diff (K v N : ℕ) (u : ℕ × ℕ × ℕ) : Point :=
  (((u.1:ℚ)-K)*v+(u.2.1-K:ℚ)*N, ((u.2.2:ℚ)-K)*v+(u.2.1-K:ℚ))

theorem cube_few :
    ((cubePoints v N K).offDiag.image delta).card ≤ 8*(K*(K*K)) := by
  let F := range (2*K) ×ˢ range (2*K) ×ˢ range (2*K)
  have hs : ((cubePoints v N K).offDiag.image delta) ⊆ F.image (diff K v N) := by
    intro t ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨(j.1.val+K-i.1.val,j.2.1.val+K-i.2.1.val,j.2.2.val+K-i.2.2.val),?_,?_⟩
    · simp only [F,mem_product,mem_range]
      omega
    simp only [delta,diff,point,first,z,
      Nat.cast_sub (by omega : i.1.val ≤ j.1.val+K),
      Nat.cast_sub (by omega : i.2.1.val ≤ j.2.1.val+K),
      Nat.cast_sub (by omega : i.2.2.val ≤ j.2.2.val+K)]
    push_cast
    ext <;> simp <;> ring
  apply ((card_le_card hs).trans card_image_le).trans
  simp only [F,card_product,card_range]
  exact le_of_eq (by ring)


theorem cube_card (h : K ≤ v) : (cubePoints v N K).card = K*(K*K) := by
  have hi : Function.Injective (point (first v N) (z v) (U := Cube K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : z v i = z v j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hv := i.2.1.isLt.trans_le h
    have hv' := j.2.1.isLt.trans_le h
    have h3 := congrArg (· % v) h2
    simp [z,Nat.add_mod,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hv'] at h3
    unfold first at h1
    unfold z at h2
    rw [h3] at h1 h2
    exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) (Nat.add_right_cancel h1)))
      (Prod.ext (Fin.ext h3) (Fin.ext
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < v) (Nat.add_right_cancel h2))))
  simp [cubePoints,card_image_of_injective _ hi,Cube,Box]

theorem cube_bounds (h : Near p d e v N L) (hs : S ≤ K) (a : Cube K) {j : ℕ} (hj : j ≤ S) :
    first v N a ≤ 2*K*L*v ∧ z v a + j*v ≤ 4*K*v := by
  have hv := h.pos.1
  have hl := h.lo
  constructor
  · apply (xcap (M := K*v+K*N) le_rfl a).trans
    nlinarith only [Nat.mul_le_mul_left K h.coeff,
      Nat.mul_le_mul_right (K*v) (by omega : 1 ≤ L)]
  unfold z
  have h1 := Nat.mul_le_mul_right v a.2.2.isLt.le
  have h2 := Nat.mul_le_mul_right v (hj.trans hs)
  have h3 := a.2.1.isLt.le.trans (Nat.le_mul_of_pos_right K hv)
  nlinarith only [h1,h2,h3,show 0 ≤ K*v by positivity]

theorem height_limits (h : Near p d e v N L)
    (hh : 2*S*(K*L*v+M+L*Z) ≤ v*D) (s : Fin S) :
    exp (s.val*(off K e+off K e)) ≤ (2:ℝ)^D ∧
    exp (s.val*slope v 2*M) ≤ (2:ℝ)^D ∧
    exp (s.val*mu v d e*Z) ≤ (2:ℝ)^D ∧
    ∀ x z : ℕ, x ≤ M → z ≤ Z →
      exp (s.val*(height v d e K x z+height v d e K x z)) ≤ (2:ℝ)^D := by
  have hm := height_limit h.epos h.ord h.pos.1 h.cap
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 s.isLt.le)).trans hh)
  have hh' : exp ((s.val:ℝ)*(height v d e K M Z+height v d e K M Z)) ≤ (2:ℝ)^D := by
    rw [← two_mul,← mul_assoc,mul_comm (s.val:ℝ)]
    push_cast at hm
    exact hm
  have h1 := off_pos (K := K) h.epos
  have h2 := mul_nonneg (slope_pos (v := v) (by decide : 0 < 2)) (Nat.cast_nonneg M)
  have h3 := mul_nonneg (mu_pos (v := v) h.epos h.ord) (Nat.cast_nonneg Z)
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans _ hh'
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  · apply le_trans _ hh'
    rw [mul_assoc]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  · apply le_trans _ hh'
    rw [mul_assoc]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold height; linarith only [h1,h2,h3]
  intro x z hx hz
  apply le_trans _ hh'
  have hu := height_mono (v := v) (K := K) h.epos h.ord hx hz
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hu hu) (by positivity))

theorem cube_contra (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p) (hq2 : ¬q ∣ 2)
    (hs : S ≤ side L) (hJ : 2*side L*S ≤ v)
    (hsz : Sizes S T (prec L) (2*side L*L*v) (4*side L*v))
    (hh : 2*S*(side L*L*v+2*side L*L*v+L*(4*side L*v)) ≤ v*prec L)
    (hbig : 128*(4*(S*T))^2 ≤ side L*(side L*side L)) : False := by
  have hc := cube_card (N := N) (show side L ≤ v by have := h.lower.1; omega)
  have hu (s : Fin S) := height_limits h hh s
  have hx (i : Cube (side L)) := (cube_bounds h hs i (Nat.zero_le _)).1
  have hz (i : Cube (side L)) : z v i ≤ 4*side L*v := by
    simpa using (cube_bounds h hs i (Nat.zero_le _)).2
  have hp := h.pos.2.1
  have hd := h.pos.2.2
  have he := h.epos
  refine offset_contra (U := Cube (side L)) hsz (first v N) (z v) (y p d e)
    (fun i => i.val*v) (fun i => mult d e (side L) i.val) (slope v 2) (mu v d e)
    (off (side L) e) (off_pos he) (slope_pos (by decide)) (mu_pos he h.ord) hx hz
    (fun i j => (cube_bounds h hs i j.isLt.le).2) (y_injective h hq hqp hq2)
    (by intro i; unfold y ordinate mult; positivity) (fun i => mult_pos hd he _ _) ?_
    (fun s => (hu s).1) (fun s => (hu s).2.1) (fun s => (hu s).2.2.1)
    (fun i s => (hu s).2.2.2 _ _ (hx i) (hz i))
    (good_pair h hJ) (good_shift h hJ hs) ?_ (hbig.trans_eq hc.symm)
  · intro i j h'
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hh|hh|hh
    · exact ((mult_strict he h.ord hh (j.isLt.le.trans hs)).ne h').elim
    · exact hh
    exact ((mult_strict he h.ord hh (i.isLt.le.trans hs)).ne h'.symm).elim
  exact cube_few.trans_eq (congrArg (8*·) hc.symm)

theorem rational_impossible (h : Near p d e v N L) (hq : q.Prime) (hqp : q ∣ p)
    (hq2 : ¬q ∣ 2) : False := by
  let S := 2^20*L^2
  let K := side L
  let T := 16*K*S
  have hl := h.lo
  have hv := h.pos.1
  have hK : 0 < K := by unfold K side; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hsk : S ≤ K := Nat.mul_le_mul (by decide : 2^20 ≤ 2^128)
    (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 12))
  have hJ : 2*K*S ≤ v := by
    apply le_trans _ h.vbig
    unfold K side S
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 14 ≤ 18),
      show 0 ≤ L^18 by positivity]
  have hd : prec L = 8*L*T := by unfold prec T K side S; ring
  have hsd : S ≤ prec L := by
    rw [hd]
    exact (Nat.le_mul_of_pos_left S (show 0 < 16*K by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have hk := h.nbig.trans h.ncap
  have hM : 2*(2*K*L*v) ≤ 2^(8*L) := by
    have hu := Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.lt_two_pow_self.le : L ≤ 2^L)) h.vcap
    rw [← pow_add,← pow_add] at hu
    exact le_trans (show 2*(2*K*L*v) ≤ 2^(2+(L+L+L)) by
      rw [pow_add 2 2]
      change K*L*v ≤ _ at hu
      nlinarith only [hu]) (Nat.pow_le_pow_right (by decide) (by omega))
  have hZ : 2*(4*K*v) ≤ 2^(8*L) := by
    apply le_trans _ hM
    nlinarith only [Nat.mul_le_mul_right (K*v) hl]
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd hsd
    (by positivity) (by positivity) hM hZ
  apply cube_contra h hq hqp hq2 hsk hJ hsize
  · rw [hd]
    unfold T K
    nlinarith only [show 0 ≤ S*side L*L*v by positivity]
  · unfold T K S side
    nlinarith only [Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 32 ≤ 36),
      show 0 ≤ L^36 by positivity]

end
end PrimeCollision.RationalGrid

namespace PrimeCollision.RationalGrid
open PairGrid
variable {m b l t C v N n k u r d e : ℕ}

theorem height_log (hb : 1024 ≤ b) (hm : b^64 ≤ m) : 2^180*(4*b)^20 ≤ m := by
  apply le_trans _ hm
  rw [mul_pow,← mul_assoc]
  have h1 : 2^180*4^20 ≤ b^44 :=
    (by decide : 2^180*4^20 ≤ 1024^44).trans (Nat.pow_le_pow_left hb _)
  exact (Nat.mul_le_mul_right (b^20) h1).trans_eq (by rw [← pow_add])

theorem shift_size (hb : 1024 ≤ b) (hbm : 2^180*(4*b)^20 ≤ m)
    (hn : m ≤ N+5*b+1) (hnv : N ≤ 4*b*v) :
    2^180*(4*b)^18 ≤ v ∧ side (4*b) ≤ N ∧ 32*prec (4*b)+2*b ≤ N := by
  have h1 : 4*b ≤ (4*b)^20 := Nat.le_self_pow (by decide) _
  have h2 : 1024*(4*b)^19 ≤ (4*b)^20 := by
    rw [pow_succ' _ 19]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 : 2^180*(4*b)^19 ≤ N := by
    have h4 := Nat.mul_le_mul_left (2^180) h2
    omega
  refine ⟨?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*b)
    exact (show 4*b*(2^180*(4*b)^18) = 2^180*(4*b)^19 by ring).trans_le (h3.trans hnv)
  · exact (Nat.mul_le_mul (by decide : 2^128 ≤ 2^180)
      (Nat.pow_le_pow_right (by omega : 0 < 4*b) (by decide : 12 ≤ 19))).trans h3
  · have h4 := Nat.pow_le_pow_right (by omega : 0 < 4*b) (by decide : 15 ≤ 19)
    have h5 : 4*b ≤ (4*b)^19 := Nat.le_self_pow (by decide) _
    unfold prec; omega

theorem quotient_coeff (hb : 0 < b) (hm : m ≤ 2^b) (ht : t ≤ m)
    (hl : 0 < l) (hc : C ≤ m^2) (hv : 0 < v)
    (hu : 2^N*l ≤ C^v*t+m^2) : N ≤ 4*b*v := by
  have h1 : C^v ≤ 2^(b*2*v) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hm _)) _
  have h2 : C^v*t ≤ 2^(b*2*v+b) := by
    rw [pow_add]; exact Nat.mul_le_mul h1 (ht.trans hm)
  have h3 : m^2 ≤ 2^(b*2*v+b) := by
    apply (Nat.pow_le_pow_left hm 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_mul_of_pos_right _ hv).trans (by omega))
  have h4 := (Nat.le_mul_of_pos_right _ hl).trans hu
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b*2*v+b+1 ≤ 4*b*v by nlinarith))
  rw [pow_succ]; omega

theorem near_relation (hb : 1024 ≤ b) (hm : m ≤ 2^b) (hbm : b^64 ≤ m)
    (hN : N ≤ m) (hn : m ≤ N+5*b+1)
    (hc : C ≤ m^2) (hp : 2 ≤ C) (ht : 0 < t) (htl : t < l) (hl : l ≤ m)
    (hv : 0 < v) (hvm : v ≤ m)
    (hlo : C^v*t ≤ 2^N*l) (hhi : 2^N*l ≤ C^v*t+m^2) :
    Near C l t v N (4*b) := by
  have hu := quotient_coeff (by omega) hm (htl.le.trans hl) (ht.trans htl) hc hv hhi
  obtain ⟨h1,h2,h3⟩ := shift_size hb (height_log hb hbm) hn hu
  have h4 := hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 4*b))
  refine ⟨by omega,hp,htl,ht,hl.trans h4,hvm.trans h4,hN.trans h4,hu,h1,h2,hlo,?_⟩
  apply (Nat.mul_le_mul_left _ ((show 2^N*l-C^v*t ≤ m^2 by omega).trans
    (Nat.pow_le_pow_left hm 2))).trans
  rw [← pow_mul,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : 32*prec (4*b)+b*2 ≤ N)).trans
    (Nat.le_mul_of_pos_right _ (ht.trans htl))

theorem relation_bounds {a : ℕ}
    (he : e < d) (hr : r < u) (hh : a ≤ m^2)
    (hx : l*(2^u*C^e) = t*(2^r*C^d)+a) (hc : 0 < C) :
    C^(d-e)*t ≤ 2^(u-r)*l ∧ 2^(u-r)*l ≤ C^(d-e)*t+m^2 := by
  have hp : 0 < 2^r*C^e := by positivity
  have h1 : 2^r*C^e*(2^(u-r)*l) = l*(2^u*C^e) := by
    rw [show u = r+(u-r) from (Nat.add_sub_of_le hr.le).symm] at *
    simp only [Nat.add_sub_cancel_left,pow_add]; ring
  have h2 : 2^r*C^e*(C^(d-e)*t) = t*(2^r*C^d) := by
    calc
      _ = t*(2^r*(C^e*C^(d-e))) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le he.le]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [h1,h2,hx]; omega
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [h1,mul_add,h2,hx]
  exact Nat.add_le_add_left (hh.trans (Nat.le_mul_of_pos_left _ hp)) _

theorem relation_indices {a : ℕ} (hn : 2^(m-1) ≤ n) (hm : m ≤ 2^b)
    (hk : k = 2^u*C^e) (hc : C^e ≤ m^2)
    (ht : 0 < t) (hl : l ≤ m) (hx : l*k = t*n+a)
    (hru : r < u) (hr : 2^r ≤ m^2) : m ≤ u-r+5*b+1 := by
  have h1 := (Nat.le_mul_of_pos_left n ht).trans (by omega : t*n ≤ l*k)
  have h2 : 2^(m-1) ≤ 2^(b+(u+b*2)) := by
    apply (hn.trans h1).trans
    rw [hk,pow_add,pow_add,pow_mul]
    exact Nat.mul_le_mul (hl.trans hm) (Nat.mul_le_mul_left _ (hc.trans (Nat.pow_le_pow_left hm 2)))
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := hr.trans (Nat.pow_le_pow_left hm 2)
  rw [← pow_mul] at h4
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h4
  omega

theorem twos_bounds {a : ℕ} (hn : 2^r ∣ n) (hk : 2^u ∣ k) (hx : l*k = t*n+a)
    (ha : 0 < a) (hh : a ≤ m^2) (hu : m^2 < 2^u) :
    r < u ∧ 2^r ≤ m^2 := by
  have hv : 2^min r u ∣ a := by
    rw [show a = l*k-t*n by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right
      ((Nat.pow_dvd_pow 2 (min_le_right r u)).trans hk) _)
      (dvd_mul_of_dvd_right ((Nat.pow_dvd_pow 2 (min_le_left r u)).trans hn) _)
  have h := (Nat.le_of_dvd ha hv).trans hh
  have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h.trans_lt hu)
  have hr : r < u := by omega
  rw [min_eq_left hr.le] at h; exact ⟨hr,h⟩

theorem relation_absurd (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j)
    (hn' : 2^(m-1) ≤ n) (hn : n ≤ 2^m) (hm : 2^1024 ≤ m)
    (hb : 1024 ≤ b) (hm' : m ≤ 2^b) (hbm : b^64 ≤ m) : False := by
  have hpos := hr.1
  have hkn := hr.2.1
  have h0 : 0 < n := by omega
  have hm24 : 24 ≤ m-1 := by omega
  have h5 : m^5 < n := by
    have h := log_fifth_estimate hm24
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
    exact h.trans_le hn'
  obtain ⟨q,hq,hq2,hqn⟩ := odd_witness h0 hnp
  obtain ⟨ht,htl,hl,hk,hnr,a,ha,he,hpow⟩ := odd_bounds hr hq hq2 hqn hn (by omega) h5
  have hu := (related_data hr hq hq2 hqn hn (by omega) h5).2.1
  obtain ⟨_,_,a',ha',he',_⟩ := normalize_relation hr hq hq2 hqn
  have ha0 : 0 < a := by omega
  obtain ⟨hru,hr'⟩ := twos_bounds (Nat.ordProj_dvd n 2) (Nat.ordProj_dvd k 2) he ha0 ha hu
  obtain ⟨hmn,hf⟩ := reduced h0 he hpow
  obtain ⟨g,C,d,e,he0,hed,hdm,_,_,_,hE,hF⟩ := common_base ht htl hl hmn hf
  have hnE : n = 2^n.factorization 2 * C^d := by rw [← hE,split_two]
  have hkF : k = 2^k.factorization 2 * C^e := by rw [← hF,split_two]
  have hc : C^e ≤ m^2 := hF.symm.trans_le hk
  have hc' : C ≤ m^2 := (Nat.le_self_pow he0.ne' _).trans hc
  have hqC : q ∣ C := by
    rw [hnE] at hqn
    rcases hq.dvd_mul.mp hqn with h|h
    · exact (hq2 (hq.dvd_of_dvd_pow h)).elim
    exact hq.dvd_of_dvd_pow h
  have hC0 : 0 < C := by
    have h : 0 < C^e := hF ▸ rest_pos (by omega : 0 < k)
    by_contra! h0; rw [show C = 0 by omega,zero_pow he0.ne'] at h; omega
  have hC := hq.two_le.trans (Nat.le_of_dvd hC0 hqC)
  have hkb := factor_bound (by omega : 0 < k) Nat.prime_two (hkn.le.trans hn)
  have hlen := relation_indices hn' hm' hkF hc ht hl he hru hr'
  obtain ⟨hlo,hhi⟩ := relation_bounds hed hru ha
    (by rw [← hkF,← hnE]; exact he :
      n.factorization q*(2^k.factorization 2*C^e) =
        k.factorization q*(2^n.factorization 2*C^d)+a) hC0
  exact rational_impossible (near_relation hb hm' hbm ((Nat.sub_le _ _).trans hkb) hlen
    hc' hC ht htl hl (Nat.sub_pos_of_lt hed) ((Nat.sub_le d e).trans hdm) hlo hhi) hq hqC hq2

theorem no_exception {n k : ℕ} (hn : 2^1024 ≤ Nat.log 2 n+1)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) : False := by
  let m := Nat.log 2 n+1
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h0 : 0 < n := by have := hr.1; have := hr.2.1; omega
  exact relation_absurd hr hnp (by simpa [m] using Nat.pow_log_le_self 2 h0.ne' : 2^(m-1) ≤ n)
    (Nat.lt_pow_succ_log_self (by decide) _).le hn
    (by unfold m; omega : 1024 ≤ Nat.log 2 m + 1)
    (Nat.lt_pow_succ_log_self (by decide) _).le
    ((log_sixtyfour h).trans (Nat.pow_log_le_self 2 (by omega)))

end PrimeCollision.RationalGrid

namespace PrimeCollision
open OMA.S_oeis_a242292 PairGrid
variable {n k L D T p : ℕ}

theorem overlap_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n)
    (hD : 3 ≤ D) (hT : n ≤ T*D) : overlap n k ≤ 2^D*n^T := by
  by_contra! hh
  obtain ⟨hpow,hr⟩ := modulus_structure hk hkn (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) hT hD hh
  exact RationalGrid.no_exception hn hr hpow

theorem primitive_large (hn : 2^1024 ≤ Nat.log 2 n+1) (hp : p.Prime)
    (hd : p ∣ 2^n-n) (hD : 3 ≤ D) (hT : n ≤ T*D) (hl : 2^D*n^T < p) : Prim n p := by
  refine ⟨hp,hd,fun k hk hkn hpk => hl.not_ge ?_⟩
  have hg : 0 < overlap n k := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  exact (Nat.le_of_dvd hg (Nat.dvd_gcd hd hpk)).trans (overlap_limit hn hk hkn hD hT)

def rootWidth (n L : ℕ) := Nat.sqrt (n/L)+1

theorem root_params (h : Large n L) :
    3 ≤ L*rootWidth n L ∧ n ≤ rootWidth n L*(L*rootWidth n L) ∧
      rootWidth n L ≤ n ∧ L*(rootWidth n L)^2 ≤ 4*n := by
  have hl := h.lo
  have h1 := h.first
  have hl' : 0 < L := by omega
  let x := Nat.sqrt (n/L)
  have hx : 0 < x := Nat.sqrt_pos.mpr (Nat.div_pos (by omega) hl')
  have h2 : x*x*L ≤ n := (Nat.mul_le_mul_right L (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _ _)
  have h3 : n < (x+1)*(x+1)*L := (Nat.div_lt_iff_lt_mul hl').mp (Nat.lt_succ_sqrt _)
  change 3 ≤ L*(x+1) ∧ n ≤ (x+1)*(L*(x+1)) ∧ x+1 ≤ n ∧ L*(x+1)^2 ≤ 4*n
  have h4 : (x+1)^2 ≤ 4*(x*x) := by nlinarith
  have h5 := Nat.le_mul_of_pos_right x hx
  have h6 := Nat.mul_le_mul_right (x*x) hl
  rw [mul_comm L] at h6
  constructor
  · nlinarith
  refine ⟨h3.le.trans_eq (by ring),by omega,?_⟩
  nlinarith only [Nat.mul_le_mul_left L h4,h2]

set_option exponentiation.threshold 2048 in
theorem old_limit (hn : 2^1024 ≤ Nat.log 2 n+1) (hk : 0 < k) (hkn : k < n) :
    let L := Nat.log 2 n+1
    overlap n k ≤ 2^(2*L*rootWidth n L) := by
  let L := Nat.log 2 n+1
  have hm : 1024 ≤ Nat.log 2 n := by omega
  have hL : Large n L := ⟨by unfold L; omega,(log_sixtyfour hm).trans
    (Nat.pow_log_le_self _ (hk.trans hkn).ne'),(Nat.lt_pow_succ_log_self (by decide) _).le⟩
  obtain ⟨hD,hT,_,_⟩ := root_params hL
  apply (overlap_limit hn hk hkn hD hT).trans
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL.up _)).trans
  rw [← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

end PrimeCollision

namespace PrimeCollision.PairGrid
open Finset Plane Real RealGrid
variable {p q v w N D S T M Z b I J K O L a : ℕ}

theorem y_inj_coprime (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2)
    (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q) :
    Function.Injective (yCoord (I := I) (J := J) (K := K) p q O) := by
  have hq' : 0 < q := by omega
  have hp' := hp.pos
  have hval (r : ℕ) (i : Box I J K) : (yCoord p q O i).factorization r =
      i.1.val*Nat.factorization 2 r + i.2.1.val*p.factorization r +
      (O+i.2.2.val)*q.factorization r := by
    unfold yCoord val
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  intro i j he
  have hf (r : ℕ) := (hval r i).symm.trans ((congrArg (fun x : ℕ => x.factorization r) he).trans (hval r j))
  have h1 : i.1.val = j.1.val := by
    simpa [Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hq2),
      Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp (prime_odd hp hp2))]
      using hf 2
  have h2 : i.2.1.val = j.2.1.val := by
    simpa [h1,hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd
      (hp.coprime_iff_not_dvd.mp hpq)] using hf p
  unfold yCoord val at he
  rw [h1,h2] at he
  have h3 := (pow_right_strictMono₀ hq).injective
    (Nat.eq_of_mul_eq_mul_left (by positivity) he)
  exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (Nat.add_left_cancel h3)))

theorem box_count_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hd' : 0 < D)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) :
    (points v N w O I J K).card = I*(J*K) := by
  have h (i : Box I J K) :
      Good D (yCoord p q O i) 1 (rate (slope v 2) (slope v q) (first v N) (second v w O) i) := by
    have hj : i.2.1.val*1 ≤ v := (Nat.mul_le_mul (by omega : i.2.1.val ≤ 2*J) hs).trans hJ
    simpa [rate,yCoord,first,second] using val_eq hp.pos (by omega : 0 < q) hv hj (zpos ho i) hg i.1.val
  have hi : Function.Injective (point (first v N) (second v w O) (U := Box I J K)) := by
    intro i j e
    have h1 : first v N i = first v N j := Nat.cast_injective (R := ℚ) (congrArg Prod.fst e)
    have h2 : second v w O i = second v w O j := Nat.cast_injective (R := ℚ) (congrArg Prod.snd e)
    have hj := h j
    unfold rate at hj
    rw [← h1,← h2] at hj
    apply y_inj_coprime (O := O) hp hq hp2 hq2 hpq
    apply good_unique hd' _ (h i) hj
    have hu := height_two (w := w) hv (by omega : 0 < q) hb hm hz hd i hs
    rw [Nat.cast_one,one_mul] at hu
    apply le_trans _ hu
    exact exp_le_exp.mpr (le_add_of_nonneg_right (by
      unfold rate
      exact add_nonneg (mul_nonneg (slope_pos (by decide)) (by positivity))
        (mul_nonneg (slope_pos (by omega : 0 < q)) (by positivity))))
  simp [points,card_image_of_injective _ hi,Box]

theorem box_absurd_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (hv : 0 < v) (hb : q ≤ 2^b) (hs : 0 < S) (hsz : Sizes S T D M Z)
    (ho : J*w ≤ O*v) (hJ : 2*J*S ≤ v)
    (hm : I*v+J*N ≤ M) (hz : (O+K+S)*v ≤ Z) (hd : 2*S*(M+b*Z) ≤ v*D)
    (hg : Gap D (p^v*q^w) (2^N)) (hbig : 128*(4*(S*T))^2 ≤ I*(J*K)) : False := by
  have hc := box_count_general hp hq hp2 hq2 hpq hv hb hs hsz.pos ho hJ hm hz hd hg
  have hp' := hp.pos
  have hq' := (by omega : 0 < q)
  refine grid_contra (U := Box I J K) hsz (first v N) (second v w O) (yCoord p q O)
    (fun i => i.val*v) (fun i => q^i.val) (slope v 2) (slope v q)
    (slope_pos (by decide)) (slope_pos hq') (xcap hm) ?_
    (fun i j => zcap hz i j.isLt.le) (y_inj_coprime hp hq hp2 hq2 hpq)
    (by intro i; unfold yCoord val; positivity) (by intros; positivity)
    (fun i j h => Fin.ext ((pow_right_strictMono₀ hq).injective h)) ?_ ?_
    (fun i s => height_two hv hq' hb hm hz hd i s.isLt.le)
    (sum_good hp' hq' hv ho hJ hg) (shift_good hp' hq' hv ho hJ hg) ?_ ?_
  · intro i
    simpa using zcap (w := w) hz i (Nat.zero_le _)
  · intro s
    have he : s.val*M ≤ v*D := (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (Nat.le_add_right M (b*Z))).trans hd
    simpa [slope,scale] using exp_bound hv he
  · intro s
    have he : s.val*(0+b*Z) ≤ v*D :=
      (Nat.mul_le_mul (by omega : s.val ≤ 2*S) (by omega : 0+b*Z ≤ M+b*Z)).trans hd
    simpa [mul_assoc] using height_bound hv hq' hb he
  · change ((points v N w O I J K).offDiag.image delta).card ≤ 8*(points v N w O I J K).card
    rw [hc]; exact few ho
  · exact hbig.trans_eq hc.symm

set_option maxHeartbeats 900000 in
theorem pair_gap_general (hp : p.Prime) (hq : 1 < q) (hp2 : p ≠ 2) (hq2 : Nat.Coprime 2 q) (hpq : Nat.Coprime p q)
    (ha : 0 < a) (hb : 0 < b) (hq' : q ≤ 2^b) (hv : 0 < v)
    (hl : 2 ≤ L) (hn : N ≤ 2^L) (hv' : v ≤ 2^L)
    (hn' : N ≤ 4*a*v) (hw : b*w ≤ 8*a*v) (hc : cost a b L ≤ N) :
    ¬ Gap (cost a b L) (p^v*q^w) (2^N) := by
  let H := 2^104*L^6
  let I := a*b*H
  let J := b*H
  let K := a*H
  let S := 2^20*L^2
  let T := 16*I*(2^20*L)
  let D := cost a b L
  have hH : 0 < H := by unfold H; positivity
  have hI : 0 < I := by unfold I; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hK : 0 < K := by unfold K; positivity
  have hs : 0 < S := by unfold S; positivity
  have ht : 0 < T := by unfold T; positivity
  have hki : K ≤ I := Nat.mul_le_mul_right H (Nat.le_mul_of_pos_right _ hb)
  have hsk : S ≤ K := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ ha)
    unfold H S
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have hd : D = 128*I*S := by unfold D cost I S H; ring
  have hd' : D = 8*L*T := by rw [hd]; unfold T S; ring
  have hi : I ≤ D := by rw [hd]; nlinarith
  have hsd : S ≤ D := hsk.trans (hki.trans hi)
  have hsize := size_bound hl ht (show S = 2^20*L^2 from rfl) hd' hsd
    (show 0 < 8*I*v by positivity) (show 0 < 16*K*v by positivity)
    ((show 2*(8*I*v) ≤ 2*(16*I*v) by nlinarith).trans (axis_cap hl hn hv' (hi.trans hc)))
    (axis_cap hl hn hv' (hki.trans (hi.trans hc)))
  have hbig := point_count (show H = 2^104*L^6 from rfl) (show I = a*b*H from rfl)
    (show J = b*H from rfl) (show K = a*H from rfl) (show S = 2^20*L^2 from rfl)
    (show T = 16*I*(2^20*L) from rfl)
  intro hg
  refine box_absurd_general hp hq hp2 hq2 hpq hv hq' hs hsize (O := 8*K) ?_ ?_ ?_ ?_ ?_ hg hbig
  · unfold J K
    nlinarith only [Nat.mul_le_mul_right H hw]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*a by positivity)
    have h := hd.symm.trans_le (hc.trans hn')
    unfold I at h
    unfold J
    nlinarith only [h,show 0 ≤ a*b*H*S by positivity]
  · have h := Nat.mul_le_mul_left J hn'
    have he : a*J = I := by unfold I J; ring
    nlinarith only [h,congrArg (· * v) he,show 0 ≤ I*v by positivity]
  · rw [mul_assoc 16]
    nlinarith only [Nat.mul_le_mul_right v hsk,show 0 ≤ K*v by positivity]
  · rw [hd]
    have he : b*K = I := by unfold K I; ring
    nlinarith only [congrArg (· * (v*S)) he,show 0 ≤ I*v*S by positivity]


end PrimeCollision.PairGrid

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292 Finset
variable {n k m g d e C X M L D p q : ℕ}

def Cleared (n X : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ X → (¬ ∃ j : ℕ, n = 2^j) →
    ∀ k, Related n k → ¬ p^(2^n-n).factorization p ∣ 2^k-k

structure Portion (n L M X : ℕ) : Prop where
  mid : shift n ≤ 2*M
  up : M ≤ n
  size : 2^M ≤ 2*X
  dvd : X ∣ 2^n-n
  odd : Nat.Coprime 2 X
  clean : Cleared n X
  near : ∀ D, 4*L*(16*D+L+1) ≤ n → Gap D X (2^M)

theorem Large.fifth (h : Large n L) : L^5 < n := by
  have := h.lower (by decide : 5 ≤ 63)
  have := h.parts.1
  omega

theorem Large.precision (h : Large n L) (hd : 4*L*(16*D+L+1) ≤ n) :
    2*L*(16*D+L+1) ≤ shift n := by
  have := h.first
  have := h.parts.2.2.1
  nlinarith only [h.first,h.parts.2.2.1,hd]

theorem Large.simple (h : Large n L) (he : ¬∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j) :
    Portion n L (shift n) (2^shift n-rest n) := by
  have hn := h.parts.1
  have hu := h.parts.2.2.1
  have hr := h.parts.2.2.2.2
  have hl := h.lo
  have hh := h.first
  refine ⟨by omega,h.parts.2.2.2.1,?_,?_,rest_coprime hn,?_,?_⟩
  · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L+1 ≤ shift n)
    rw [pow_succ] at ha; omega
  · rw [split_sub hn]; exact dvd_mul_left _ _
  · intro p hp hpx hnp k hk _
    exact he ⟨k,hk,hnp⟩
  intro D hd
  have hc := h.precision hd
  have h1 : 16*D+L ≤ shift n := (Nat.le_succ _).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)).trans hc)
  constructor
  · rw [Nat.sub_eq_zero_of_le (Nat.sub_le _ _),mul_zero]; exact Nat.zero_le _
  · rw [Nat.sub_sub_self (rest_lt hn).le]
    exact (Nat.mul_le_mul_left _ hr).trans (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h1)

theorem clear_factor (h : Large n L) (hr : Related n k)
    (hc : d.Coprime e) (h1 : shift n = g*d) (h2 : shift k = g*e)
    (h3 : rest n = C^d) (h4 : rest k = C^e) (h5 : C < 2^g)
    (hX : 2^shift n-rest n = (2^g-C)*X) (ho : Nat.Coprime 2 X) : Cleared n X := by
  intro p hp hpx hpow j hj hd
  have hn := h.parts.1
  obtain ⟨q,hq,hq2,hqn⟩ := odd_witness hn hpow
  have hl := h.lo
  have hjk := related_eq hj hr hq hq2 hqn h.up (by omega) h.fifth
  subst j
  have hk : 0 < k := by have := hr.1; omega
  let v := (2^n-n).factorization p
  have hp' := (ho.of_dvd_right hpx).symm.pow_left v
  have hn' : p^v ∣ 2^n-n := Nat.ordProj_dvd (2^n-n) p
  rw [split_sub hn] at hn'
  rw [split_sub hk] at hd
  have hn'' := (hp'.pow_right _).dvd_of_dvd_mul_left hn'
  have hk'' := (hp'.pow_right _).dvd_of_dvd_mul_left hd
  rw [h1,h3,pow_mul] at hn''
  rw [h2,h4,pow_mul] at hk''
  have hdv := common_divisor (hp'.symm.pow_left g) h5.le hc hn'' hk''
  have hdv' : p^(v+1) ∣ 2^n-n := by
    rw [pow_succ,split_sub hn,hX]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hdv hpx) _
  have ha := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hdv'
  exact (Nat.not_succ_le_self v) ha

theorem Large.portion (h : Large n L) : ∃ M X : ℕ, Portion n L M X := by
  by_cases hh : ∃ k, Related n k ∧ ¬∃ j : ℕ, n = 2^j
  case neg => exact ⟨_,_,h.simple hh⟩
  obtain ⟨k,hr,hpow⟩ := hh
  obtain ⟨t,l,a,ht,htl,hl,_,he,hp⟩ := normalized_relation hr hpow h.up
  have hn := h.parts.1
  obtain ⟨hu,hv⟩ := reduced hn he hp
  obtain ⟨g,C,d,e,he',hed,hd,hc,h1,h2,h3,h4⟩ := common_base ht htl hl hu hv
  have h5 : C < 2^g := by
    have ha := rest_lt hn
    rw [h1,h3,pow_mul] at ha
    exact lt_of_not_ge fun hh => ha.not_ge (Nat.pow_le_pow_left hh _)
  have hdv : 2^g-C ∣ 2^shift n-rest n := by rw [h1,h3,pow_mul]; exact Nat.sub_dvd_pow_sub_pow _ _ _
  obtain ⟨X,hX⟩ := hdv
  let M := shift n-g
  have h6 : 2*g ≤ shift n := by rw [h1,mul_comm 2]; exact Nat.mul_le_mul_left g (by omega)
  have h7 : g+M = shift n := Nat.add_sub_of_le (by omega)
  have ho := (rest_coprime hn).of_dvd_right (show X ∣ 2^shift n-rest n by rw [hX]; exact dvd_mul_left _ _)
  have hgap (D : ℕ) (hb : 16*D+L+1 ≤ g) :
      Gap D X (2^M) ∧ 2^M ≤ 2*X := by
    have hE := h.parts.2.2.2.2
    have hC := (Nat.le_self_pow (by omega : d ≠ 0) C).trans (h3.symm.trans_le hE)
    exact quotient_gap hC hE hb (by rw [h7,hX])
  refine ⟨M,X,by omega,(Nat.sub_le _ _).trans h.parts.2.2.2.1,
    (hgap _ (h.g_bound hd h1)).2,?_,ho,clear_factor h hr hc h1 h2 h3 h4 h5 hX ho,?_⟩
  · rw [split_sub hn,hX]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  intro D hD
  apply (hgap D _).1
  apply Nat.le_of_mul_le_mul_left _ (by have := h.lo; omega : 0 < 2*L)
  exact (h.precision hD).trans (by rw [h1,mul_comm g]; exact Nat.mul_le_mul_right _ (by omega))

theorem Portion.pos (h : Portion n L M X) : 0 < X :=
  Nat.pos_of_dvd_of_pos h.dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

theorem Portion.limit (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hd : p ∣ X) : p ≤ 2^(2*L*rootWidth n L) := by
  have hd' := hd.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd'
  obtain ⟨hD,hT,ht,_⟩ := root_params h
  by_contra! hl
  have hhi : 2^(L*rootWidth n L)*n^(rootWidth n L) < p := by
    apply lt_of_le_of_lt _ hl
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.up _)).trans
    rw [← pow_mul,← pow_add]; exact le_of_eq (by congr 1; ring)
  obtain ⟨hnp,hr,hu⟩ := large_prime_structure hk hkn hpk hd' hT hD hp ht hhi
  exact hh.clean p hp hd hnp k hr (hu _ (Nat.ordProj_dvd _ _))

theorem Portion.dominant (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hx : p ∣ X)
    (he : ∀ a : ℕ, p^X.factorization p ≤ 2^a → n ≤ 8*a) :
    p ≤ 2^(5120*L) := by
  have hd := hx.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd
  let v := (2^n-n).factorization p
  have hv : 0 < v := (hp.dvd_iff_one_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hd
  have hle : X.factorization p ≤ v := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp ((Nat.ordProj_dvd _ _).trans hh.dvd)
  have hu (a : ℕ) (ha : p^v ≤ 2^a) := he a ((Nat.pow_le_pow_right hp.pos hle).trans ha)
  by_contra! hl
  rcases lifted_power_bound h.up hk hkn hp hv (by decide : 0 < 64)
    (by omega : n ≤ 64*(n/64+1)) hl hpk (Nat.ordProj_dvd _ _) with ⟨hr,htr⟩|hlo
  · have hnk := hu k ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) htr).trans
      (Nat.sub_le _ _))
    apply hh.clean p hp hx _ k hr htr
    apply no_power_two_ratio (D := 0) hr _ hnk hpk hd
    rw [pow_zero,one_mul]
    exact (Nat.pow_le_pow_left h.up 8).trans_lt (by
      rw [← pow_mul]; exact (Nat.pow_le_pow_right (by decide) (by omega : L*8 ≤ 5120*L)).trans_lt hl)
  have := hu _ hlo
  have := h.first
  have := h.lo
  omega

def cofactor (X p : ℕ) := X / p^X.factorization p

theorem small_cost (h : Large n L) {b : ℕ} (hb : L^26*b ≤ n) :
    4*L*(16*cost (5120*L) b L+L+1) ≤ n := by
  have hl := h.lo
  have h1 := cost_upper hl b
  have h2 := Nat.mul_le_mul_right (L^25*b) (by omega : 16 ≤ L)
  have h3 := h.lower (by decide : 2 ≤ 63)
  have h4 : L ≤ L^2 := Nat.le_self_pow (by decide) _
  unfold cost at *
  nlinarith only [Nat.mul_le_mul_left L h1,h2,h3,h4,hb]

theorem Portion.excess (h : Large n L) (hh : Portion n L M X)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    n < L^26*(Nat.log 2 (cofactor X p)+1) := by
  let v := X.factorization p
  let Q := cofactor X p
  let b := max 3 (Nat.log 2 Q+1)
  have hX : p^v*Q = X := Nat.ordProj_mul_ordCompl_eq_self X p
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left (hX.trans_gt hh.pos)
  have hb : 3 ≤ b := le_max_left _ _
  have hQ' : Q ≤ 2^b := (Nat.lt_pow_succ_log_self (by decide) _).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  by_contra! hsmall
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  have hb' : L^26*b ≤ n := by
    unfold b
    rcases le_total 3 (Nat.log 2 Q+1) with hhq|hhq
    · rw [max_eq_right hhq]; exact hsmall
    rw [max_eq_left hhq]; omega
  have hn := h.parts.2.2.1
  have hmid := hh.mid
  have hs := hh.size
  have h2 := h.first
  have h3 : 1024*b ≤ n := (Nat.mul_le_mul_right b
    (hl.trans (Nat.le_self_pow (by decide : 26 ≠ 0) L))).trans hb'
  have he (a : ℕ) (ha : p^v ≤ 2^a) : M ≤ 1+a+b := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    apply hs.trans
    rw [← hX,pow_add,pow_add,pow_one,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hQ')
  have hu (a : ℕ) (ha : p^v ≤ 2^a) : n ≤ 8*a := by have := he a ha; omega
  have hv : 0 < v := by
    by_contra! hv0
    have := hu 0 (by rw [show v = 0 by omega]; simp)
    omega
  have hx := (hp.dvd_iff_one_le_factorization hh.pos.ne').mpr hv
  have hp2 : p ≠ 2 := fun he => Nat.prime_two.coprime_iff_not_dvd.mp hh.odd (he ▸ hx)
  have hP := hh.dominant h hbad hp hx hu
  have h4 : p^v ≤ 2^(5120*L*v) := by rw [pow_mul]; exact Nat.pow_le_pow_left hP _
  have h5 := he _ h4
  have h6 := hu _ h4
  have h7 := small_cost h hb'
  have h8 : cost (5120*L) b L ≤ M := by
    have ha := h.precision h7
    have hz := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*L)).trans ha
    omega
  have hu' : M ≤ 4*(5120*L)*v := by nlinarith only [h5,h6,h3,hb]
  have hv' := (factor_bit hp ((Nat.ordProj_dvd X p |>.trans hh.dvd
    |> Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self)).trans (Nat.sub_le _ _))).1
  obtain ⟨q,w,hq,hq2,hpq,hq',hw,heq⟩ : ∃ q w : ℕ, 1 < q ∧ Nat.Coprime 2 q ∧
      Nat.Coprime p q ∧ q ≤ 2^b ∧ w ≤ 1 ∧ q^w = Q := by
    by_cases hq : Q = 1
    · obtain ⟨q,hq',hne,hpq,hq3⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ≠ q ∧ q ≤ 2^3 := by
        by_cases h : p = 3
        · exact ⟨5,by decide,by decide,by omega,by decide⟩
        exact ⟨3,by decide,by decide,h,by decide⟩
      exact ⟨q,0,hq'.one_lt,prime_odd hq' hne,(Nat.coprime_primes hp hq').mpr hpq,
        hq3.trans (Nat.pow_le_pow_right (by decide) hb),by decide,by simp [hq]⟩
    exact ⟨Q,1,by omega,hh.odd.of_dvd_right (hX ▸ dvd_mul_left Q (p^v)),
      Nat.coprime_ordCompl hp hh.pos.ne',hQ',le_rfl,pow_one _⟩
  apply pair_gap_general (w := w) hp hq hp2 hq2 hpq (by positivity : 0 < 5120*L) (by omega)
    hq' hv (by omega) (hh.up.trans h.up) (hv'.trans h.up) hu'
    (by nlinarith only [h3,h6,Nat.mul_le_mul_left b hw]) h8
  rw [heq,hX]
  exact hh.near _ h7

end PrimeCollision.PairGrid

namespace PrimeCollision
open OMA.S_oeis_a242292 Finset PairGrid
variable {n L X M p : ℕ}

def countExcept (m p : ℕ) := ∑ q ∈ (m.primeFactors.erase 2).erase p, m.factorization q

theorem cofactor_product (hx : 0 < X) (hp : p.Prime) :
    cofactor X p = ∏ q ∈ X.primeFactors.erase p, q^X.factorization q := by
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _ : 0 < p^X.factorization p)
  rw [show p^X.factorization p*cofactor X p = X from Nat.ordProj_mul_ordCompl_eq_self X p]
  have h := Nat.prod_primeFactors_pow_factorization hx.ne'
  by_cases h1 : p ∈ X.primeFactors
  · rw [← mul_prod_erase _ _ h1] at h
    exact h
  have h2 : ¬p ∣ X := fun hd => h1 (Nat.mem_primeFactors.mpr ⟨hp,hd,hx.ne'⟩)
  rwa [erase_eq_of_notMem h1,Nat.factorization_eq_zero_of_not_dvd h2,pow_zero,one_mul]

theorem cofactor_log (h : Large n L) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2*L*rootWidth n L*countExcept (2^n-n) p := by
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hs : X.primeFactors.erase p ⊆ ((2^n-n).primeFactors.erase 2).erase p := by
    apply erase_subset_erase
    intro q hq
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
    exact mem_erase.mpr ⟨fun hq2 => Nat.prime_two.coprime_iff_not_dvd.mp hh.odd (hq2 ▸ hd),
      Nat.mem_primeFactors.mpr ⟨hq,hd.trans hh.dvd,hz.ne'⟩⟩
  let B := 2*L*rootWidth n L
  have hu : cofactor X p ≤ 2^(B*countExcept (2^n-n) p) := by
    rw [cofactor_product hh.pos hp,pow_mul]
    calc
      _ ≤ ∏ q ∈ X.primeFactors.erase p, (2^B)^(2^n-n).factorization q := by
        apply prod_le_prod'
        intro q hq
        obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
        have hv := (hq.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd X q).trans hh.dvd)
        exact (Nat.pow_le_pow_left (hh.limit h hbad hq hd) _).trans
          (Nat.pow_le_pow_right (by positivity) hv)
      _ = (2^B)^(∑ q ∈ X.primeFactors.erase p, (2^n-n).factorization q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (sum_le_sum_of_subset hs)
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hu)

theorem residual_count (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < L^26*(2*L*rootWidth n L*countExcept (2^n-n) p+1) := by
  obtain ⟨M,X,hh⟩ := h.portion
  exact (hh.excess h hbad hp).trans_le
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (cofactor_log h hh hp hbad)))

theorem residual_square (h : Large n L) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 64*L^53*(countExcept (2^n-n) p)^2 := by
  have hu := residual_count h hp hbad
  have h1 := h.lower (by decide : 26 ≤ 63)
  have h2 := (root_params h).2.2.2
  let c := countExcept (2^n-n) p
  let r := rootWidth n L
  have h3 : n < 4*L^27*r*c := by
    change n < L^26*(2*L*r*c+1) at hu
    nlinarith only [hu,h1]
  have h4 := Nat.pow_lt_pow_left h3 (by decide : (2:ℕ) ≠ 0)
  have h5 := Nat.mul_le_mul_left (16*L^53*c^2) h2
  change 16*L^53*c^2*(L*r^2) ≤ _ at h5
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  change n*n < n*(64*L^53*c^2)
  nlinarith only [h4,h5]

set_option exponentiation.threshold 2048 in
theorem primitive_after_deletion (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 64*(Nat.log 2 n+1)^53*(countExcept (2^n-n) p)^2 ≤ n) :
    ∃ q, Prim n q := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h : Large n (Nat.log 2 n+1) := ⟨by omega,(log_sixtyfour hl).trans
    (Nat.pow_log_le_self _ hn'.ne'),(Nat.lt_pow_succ_log_self (by decide) _).le⟩
  exact by_contra fun hb => (residual_square h hp hb).not_ge hc

end PrimeCollision

namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n L p A X M : ℕ}

def cut (n L : ℕ) := Nat.sqrt (n/L^32)

theorem cut_iff (hl : 0 < L) (a : ℕ) : a ≤ cut n L ↔ a^2*L^32 ≤ n := by
  rw [cut,Nat.le_sqrt,sq,Nat.le_div_iff_mul_le (by positivity)]

theorem cut_bounds (h : Large n L) :
    L ≤ cut n L ∧ (cut n L)^2*L^32 ≤ n ∧ cut n L ≤ n := by
  have hl : 0 < L := by have := h.lo; omega
  have ha := (cut_iff (n := n) hl (cut n L)).mp le_rfl
  refine ⟨(cut_iff hl L).mpr ?_,ha,?_⟩
  · rw [← pow_add]; exact (Nat.pow_le_pow_right hl (by decide : 2+32 ≤ 64)).trans h.high
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans ha)

theorem small_cube (h : Large n L) (hn : 2^L ≤ n^2) (hp : p^32 < 2^L) :
    p^3*L^4 ≤ cut n L := by
  have hl := h.lo
  have h1 : p^16 ≤ n := by
    by_contra! hx
    have hu := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
    rw [← pow_mul] at hu
    exact (hp.trans_le hn).not_ge hu.le
  apply (cut_iff (by omega) _).mpr
  apply le_of_not_gt
  intro hh
  apply (Nat.pow_lt_pow_left hh (by decide : 8 ≠ 0)).not_ge
  calc
    _ = (p^16)^3*(L^64)^5 := by ring
    _ ≤ n^3*n^5 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h.high _)
    _ = _ := by rw [← pow_add]

theorem cut_power (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hpa : p ≤ cut n L) :
    p^(2^n-n).factorization p ≤ 2^(2^49*cut n L) := by
  obtain ⟨hl,_,ha⟩ := cut_bounds h
  have hn0 := h.parts.1
  have hl0 : 0 < L := by have := h.lo; omega
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn0).trans (h.up.trans
      (Nat.pow_le_pow_right (by decide) (hl.trans (Nat.le_mul_of_pos_left _ (by positivity)))))
  by_cases hs : p^32 < 2^L
  · apply (ZeroGrid.odd_prime_bound hn0 hl0 h.up hp hp2 (hpa.trans ha)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (small_cube h hn hs))
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp (prime_odd hp hp2)).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn0 hl0 h.up hp hp2 (hpa.trans ha) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 32) (le_of_not_gt hs) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega

def aboveExcept (m A p : ℕ) := (m.primeFactors.erase p).filter (fun q => A < q)
def aboveCount (m A p : ℕ) := ∑ q ∈ aboveExcept m A p, m.factorization q

theorem cofactor_cut (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    Nat.log 2 (cofactor X p) ≤ 2^49*(cut n L)^2 +
      2*L*rootWidth n L*aboveCount (2^n-n) (cut n L) p := by
  let A := cut n L
  let B := 2*L*rootWidth n L
  let S := X.primeFactors.erase p
  let U := S.filter fun q => ¬ A < q
  let V := S.filter fun q => A < q
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hq {q : ℕ} (hq : q ∈ S) : q.Prime ∧ q ∣ X ∧ X.factorization q ≤ (2^n-n).factorization q := by
    obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp hq).2
    exact ⟨hq,hd,(hq.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd _ _).trans hh.dvd)⟩
  have hU : U.card ≤ A := by
    have hu : U ⊆ Icc 1 A := by
      intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      exact mem_Icc.mpr ⟨(hq hs).1.pos,le_of_not_gt hqa⟩
    simpa using card_le_card hu
  have hV : V ⊆ aboveExcept (2^n-n) A p := by
    intro q hq'
    obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
    obtain ⟨hqp,hd,_⟩ := hq hs
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hs).1,
      Nat.mem_primeFactors.mpr ⟨hqp,hd.trans hh.dvd,hz.ne'⟩⟩,hqa⟩
  have hs : ∏ q ∈ U, q^X.factorization q ≤ 2^(2^49*A^2) := by
    apply le_trans (b := ∏ _q ∈ U, 2^(2^49*A)) (prod_le_prod' ?_) ?_
    · intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      obtain ⟨hqp,_,hle⟩ := hq hs
      exact (Nat.pow_le_pow_right hqp.pos hle).trans (cut_power h hn hqp (le_of_not_gt hqa))
    rw [prod_const,← pow_mul,sq A,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hU)
  have hl : ∏ q ∈ V, q^X.factorization q ≤ 2^(B*aboveCount (2^n-n) A p) := by
    rw [pow_mul]
    calc
      _ ≤ ∏ q ∈ V, (2^B)^(2^n-n).factorization q := by
        apply prod_le_prod'
        intro q hq'
        obtain ⟨hqp,hd,hv⟩ := hq (mem_filter.mp hq').1
        exact (Nat.pow_le_pow_left (hh.limit h hbad hqp hd) _).trans
          (Nat.pow_le_pow_right (by positivity) hv)
      _ = (2^B)^(∑ q ∈ V, (2^n-n).factorization q) := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (sum_le_sum_of_subset hV)
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Nat.pow_log_le_self _ hx.ne').trans
  rw [cofactor_product hh.pos hp,pow_add,← prod_filter_mul_prod_filter_not S (fun q => A < q),
    mul_comm (∏ q ∈ V, q^X.factorization q)]
  exact Nat.mul_le_mul hs hl

theorem above_square (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    n < 256*L^53*(aboveCount (2^n-n) (cut n L) p)^2 := by
  obtain ⟨M,X,hh⟩ := h.portion
  have hu := (hh.excess h hbad hp).trans_le (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (cofactor_cut h hn hh hp hbad)))
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  have h2 := (root_params h).2.2.2
  let c := aboveCount (2^n-n) (cut n L) p
  let r := rootWidth n L
  let A := cut n L
  have h3 : 2*(L^26*(2^49*A^2)) ≤ n := by
    have hb : 2^50 ≤ L^6 := (by decide : 2^50 ≤ 1024^6).trans (Nat.pow_le_pow_left hl _)
    apply le_trans _ (cut_bounds h).2.1
    nlinarith only [Nat.mul_le_mul_right (A^2*L^26) hb]
  have h4 : n < 8*L^27*r*c := by
    change n < L^26*(2^49*A^2+2*L*r*c+1) at hu
    nlinarith only [hu,h1,h3]
  have h5 := Nat.pow_lt_pow_left h4 (by decide : (2:ℕ) ≠ 0)
  have h6 := Nat.mul_le_mul_left (64*L^53*c^2) h2
  change 64*L^53*c^2*(L*r^2) ≤ _ at h6
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  change n*n < n*(256*L^53*c^2)
  nlinarith only [h5,h6]

set_option exponentiation.threshold 2048 in
theorem log_large (hn : 2^1024 ≤ n) :
    Large n (Nat.log 2 n+1) ∧ 2^(Nat.log 2 n+1) ≤ n^2 := by
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have h1 := Nat.pow_log_le_self 2 hn'.ne'
  refine ⟨⟨by omega,(log_sixtyfour hl).trans h1,(Nat.lt_pow_succ_log_self (by decide) _).le⟩,?_⟩
  rw [pow_succ,sq]
  exact Nat.mul_le_mul h1 ((Nat.le_self_pow (by decide : 1024 ≠ 0) 2).trans hn)

theorem primitive_of_above (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hc : 256*(Nat.log 2 n+1)^53*(aboveCount (2^n-n) (cut n (Nat.log 2 n+1)) p)^2 ≤ n) :
    ∃ q, Prim n q := by
  obtain ⟨h,hl⟩ := log_large hn
  exact by_contra fun hb => (above_square h hl hp hb).not_ge hc

theorem second_factor (hn : 2^1024 ≤ n) (hp : p.Prime) (hbad : ¬∃ p, Prim n p) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^n-n ∧ q ≠ p ∧ n < q^2*(Nat.log 2 n+1)^32 := by
  let L := Nat.log 2 n+1
  have hs : (aboveExcept (2^n-n) (cut n L) p).Nonempty := by
    by_contra! hh
    apply hbad
    apply primitive_of_above hn hp
    unfold L at hh
    simp [aboveCount,hh]
  obtain ⟨q,hq⟩ := hs
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  obtain ⟨hqp,hq⟩ := mem_erase.mp hq
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact ⟨q,hp',hd,hqp,lt_of_not_ge fun h => hq'.not_ge ((cut_iff (Nat.succ_pos _) q).mpr h)⟩

theorem two_large_necessary (hn : 2^1024 ≤ n) (hbad : ¬∃ p, Prim n p) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ 2^n-n ∧ q ∣ 2^n-n ∧ p ≠ q ∧
      n < p^2*(Nat.log 2 n+1)^32 ∧ n < q^2*(Nat.log 2 n+1)^32 := by
  obtain ⟨p,hp,hd,_,hh⟩ := second_factor hn Nat.prime_two hbad
  obtain ⟨q,hq,hq',hne,hh'⟩ := second_factor hn hp hbad
  exact ⟨p,q,hp,hq,hd,hq',hne.symm,hh,hh'⟩

end PrimeCollision

namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n k L p q X M A Y T D v : ℕ}

def tailPart (X A p : ℕ) := ∏ q ∈ aboveExcept X A p, q^X.factorization q

theorem tail_dvd (hx : 0 < X) (A p : ℕ) : tailPart X A p ∣ X := by
  have hs : aboveExcept X A p ⊆ X.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
  exact (prod_dvd_prod_of_subset _ _ (fun q => q^X.factorization q) hs).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hx.ne').symm)

theorem tail_primes (hq : q.Prime) (hd : q ∣ tailPart X A p) :
    A < q ∧ q ≠ p := by
  obtain ⟨r,hr,hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hr,hra⟩ := mem_filter.mp hr
  obtain ⟨hrp,hr⟩ := mem_erase.mp hr
  have h := ((Nat.prime_of_mem_primeFactors hr).dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqr)
  rw [← h]; exact ⟨hra,hrp⟩

theorem tail_size (h : Large n L) (hn : 2^L ≤ n^2) (hh : Portion n L M X) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) :
    n < 2*L^26*Nat.log 2 (tailPart X (cut n L) p) := by
  let A := cut n L
  let U := (X.primeFactors.erase p).filter fun q => ¬ A < q
  have hz : 0 < 2^n-n := Nat.sub_pos_of_lt Nat.lt_two_pow_self
  have hU : U.card ≤ A := by
    have hu : U ⊆ Icc 1 A := by
      intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (mem_erase.mp hs).2).pos,le_of_not_gt hqa⟩
    simpa using card_le_card hu
  have hs : ∏ q ∈ U, q^X.factorization q ≤ 2^(2^49*A^2) := by
    apply le_trans (b := ∏ _q ∈ U, 2^(2^49*A)) (prod_le_prod' ?_) ?_
    · intro q hq'
      obtain ⟨hs,hqa⟩ := mem_filter.mp hq'
      have hqp := Nat.prime_of_mem_primeFactors (mem_erase.mp hs).2
      have hle := (hqp.pow_dvd_iff_le_factorization hz.ne').mp ((Nat.ordProj_dvd X q).trans hh.dvd)
      exact (Nat.pow_le_pow_right hqp.pos hle).trans (cut_power h hn hqp (le_of_not_gt hqa))
    rw [prod_const,← pow_mul,sq A,← mul_assoc]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hU)
  let b := Nat.log 2 (tailPart X A p)
  have hu : cofactor X p ≤ 2^(b+1+2^49*A^2) := by
    rw [cofactor_product hh.pos hp,← prod_filter_mul_prod_filter_not _ (fun q => A < q),
      pow_add 2 (b+1)]
    exact Nat.mul_le_mul (Nat.lt_pow_succ_log_self (by decide) (tailPart X A p)).le hs
  have hx : 0 < cofactor X p := Nat.pos_of_mul_pos_left
    ((Nat.ordProj_mul_ordCompl_eq_self X p).trans_gt hh.pos)
  have h1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((Nat.pow_log_le_self _ hx.ne').trans hu)
  have h2 := hh.excess h hbad hp
  have h3 := h.lower (by decide : 26 ≤ 63)
  have h4 : 4*(L^26*(2^49*A^2)) ≤ n := by
    have hb : 2^51 ≤ L^6 := (by decide : 2^51 ≤ 1024^6).trans (Nat.pow_le_pow_left h.lo _)
    apply le_trans _ (cut_bounds h).2.1
    nlinarith only [Nat.mul_le_mul_right (A^2*L^26) hb]
  change n < 2*L^26*b
  nlinarith only [Nat.mul_le_mul_left (L^26) h1,h2,h3,h4]

theorem blocked_transfer (h : Large n L) (hh : Portion n L M X)
    (hp : p.Prime) (hpX : p ∣ X) (hpL : L < p)
    (hr : Related n k) (hnp : ¬∃ j : ℕ, n = 2^j) (hpk : p ∣ 2^k-k) : False := by
  obtain ⟨t,l,a,ht,htl,hl,_,h1,h2⟩ := normalized_relation hr hnp h.up
  let v := (2^n-n).factorization p
  have hpp : Above l (p^v) := by
    intro r hr hd
    rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hd)]
    exact hl.trans_lt hpL
  apply hh.clean p hp hpX hnp k hr
  exact composite_lift ((hh.odd.of_dvd_right hpX).symm.pow_left v)
    (ht.trans htl) hpp (pow_dvd_pow_of_dvd hpk v) (Nat.ordProj_dvd _ _) h1 h2

def earlierGroup (Y k v : ℕ) := Nat.gcd Y ((2^k-k)^v)

theorem free_group {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k) ∨ M ≤ 2^(max (80*q*L*v) (4*h)) := by
  by_cases hu : M ≤ 2^(max (80*q*L*v) (4*h))
  · exact Or.inr hu
  have hlo : 2^(80*(v*q)*L) < M := by
    rw [show 80*(v*q)*L = 80*q*L*v by ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)).trans_lt (lt_of_not_ge hu)
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hm
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hm
    exact hu (hle.trans (Nat.one_le_pow _ _ (by decide)))
  let g := (2^k-k).gcd M
  have hm' : M ∣ g^v := into_gcd_power hm
  have hgm : g ∣ M := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  have hlarge : 2^(80*q*L) < g := by
    have hgv := hlo.trans_le (Nat.le_of_dvd (pow_pos hg v) hm')
    rw [show 80*(v*q)*L = 80*q*L*v by ring,pow_mul] at hgv
    exact lt_of_not_ge (fun h => hgv.not_ge (Nat.pow_le_pow_left h _))
  have hgk : g ∣ 2^k-k := Nat.gcd_dvd_left _ _
  have ha : Above q 1 := fun r hr hd => (hr.not_dvd_one hd).elim
  rcases composite_grid hnL hk hkn (Nat.coprime_one_left _) ha (one_dvd _) hv hq hnq hlarge hgk
    (one_dvd _) (hgm.trans hn) with
    he|⟨D,f,t,hgrid⟩
  · exact Or.inl ⟨he.1,he.2.1⟩
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hb : 6*(v*q) ≤ n := by nlinarith only [hbn,hel]
  have hnz := hgrid.ne_zero hb hk hkn hnL (by nlinarith only [hel])
  have hlim : M ≤ 2^(40*(v*q)*L+2*h) :=
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (hgrid.dvd_any hc hgk hn hm')).trans
      (hgrid.size hb hkn hnL)).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hlim)
  exact Or.inr (hlim.trans (Nat.pow_le_pow_right (by decide) (le_max_of_le_right
    (by nlinarith only [hh]))))





theorem group_max (h : Large n L) (hh : Portion n L M X) (hk : 0 < k) (hkn : k < n)
    (hy : Y ∣ X) (ha : Above (cut n L) Y) (ht : 0 < T)
    (hd : n ≤ T*D) (v : ℕ) :
    earlierGroup Y k v ≤ 2^(80*T*L*v+4*D) := by
  let G := earlierGroup Y k v
  have hg : G ∣ Y := Nat.gcd_dvd_left _ _
  have hg' : G ∣ (2^k-k)^v := Nat.gcd_dvd_right _ _
  have hgd := hg.trans hy
  have hc := (hh.odd.of_dvd_right hgd).symm
  
  have hl := h.lo
  rcases free_group h.up (by omega) hk hkn hc ht hd hg' (hgd.trans hh.dvd) with
    ⟨hnp,hr⟩|hu
  · by_cases h1 : G = 1
    · change G ≤ _
      rw [h1]; exact Nat.one_le_pow _ _ (by decide)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    exact (blocked_transfer h hh hp (hd.trans hgd)
      ((cut_bounds h).1.trans_lt (ha _ hp (hd.trans hg))) hr hnp (hp.dvd_of_dvd_pow (hd.trans hg'))).elim
  exact hu.trans (Nat.pow_le_pow_right (by decide) (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

def Supplied (n A p : ℕ) (s : Finset ℕ) (R : ℕ → ℕ) : Prop :=
  (∀ k ∈ s, 0 < k ∧ k < n ∧ 0 < R k) ∧
  ∀ q, q.Prime → q ∣ 2^n-n → A < q → q ≠ p →
    ∃ k ∈ s, q^(2^n-n).factorization q ∣ (2^k-k)^R k

variable {s : Finset ℕ} {R : ℕ → ℕ}

theorem tail_groups (h : Supplied n A p s R) (hy : Y ∣ 2^n-n)
    (ha : ∀ q, q.Prime → q ∣ Y → A < q ∧ q ≠ p) :
    Y ≤ ∏ k ∈ s, earlierGroup Y k (R k) := by
  have hu : 0 < ∏ k ∈ s, earlierGroup Y k (R k) := prod_pos fun k _ =>
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hy (Nat.sub_pos_of_lt Nat.lt_two_pow_self))
  apply Nat.le_of_dvd hu
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro q v hq hd
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp
  have hq' := (dvd_pow_self q hv.ne').trans hd
  obtain ⟨h1,h2⟩ := ha q hq hq'
  obtain ⟨k,hk,hkq⟩ := h.2 q hq (hq'.trans hy) h1 h2
  have hv' := (hq.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
    (hd.trans hy)
  exact (Nat.dvd_gcd hd ((Nat.pow_dvd_pow q hv').trans hkq)).trans
    (dvd_prod_of_mem (fun k => earlierGroup Y k (R k)) hk)

theorem supplied_estimate (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hs : Supplied n (cut n L) p s R)
    (ht : 0 < T) (hd : n ≤ T*D) :
    n < 2*L^26*(80*T*L*(∑ k ∈ s, R k)+s.card*(4*D)) := by
  obtain ⟨M,X,hh⟩ := h.portion
  let Y := tailPart X (cut n L) p
  have hx := tail_dvd hh.pos (cut n L) p
  have he := tail_groups hs (hx.trans hh.dvd) (fun _ hq hd => tail_primes hq hd)
  have ha : Above (cut n L) Y := fun q hq hd => (tail_primes (p := p) hq hd).1
  have hY : Y ≤ 2^(80*T*L*(∑ k ∈ s, R k)+s.card*(4*D)) := by
    apply he.trans
    apply le_trans (b := ∏ k ∈ s, 2^(80*T*L*R k+4*D)) (prod_le_prod' ?_) ?_
    · intro k hk
      obtain ⟨hk0,hkn,_⟩ := hs.1 k hk
      exact group_max h hh hk0 hkn hx ha ht hd _
    rw [prod_pow_eq_pow_sum,sum_add_distrib,← mul_sum,sum_const,smul_eq_mul]
  have hlog := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self _ (Nat.pos_of_dvd_of_pos hx hh.pos).ne').trans hY)
  exact (tail_size h hn hh hp hbad).trans_le (Nat.mul_le_mul_left _ hlog)

theorem supplied_count (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hs : Supplied n (cut n L) p s R) :
    n < 10240*L^53*s.card*(∑ k ∈ s, R k) := by
  have hl := h.lo
  have hpos : 0 < s.card := by
    by_contra! h0
    have hh := supplied_estimate h hn hp hbad hs (by decide : 0 < 1) (by simp : n ≤ 1*n)
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h0)] at hh
    simp at hh
  let H := 32*L^26*s.card
  have hH : 0 < H := by unfold H; positivity
  have hc : s.card ≤ ∑ k ∈ s, R k := by
    simpa using sum_le_sum (s := s) (f := fun _ => (1:ℕ)) (g := R)
      (fun k hk => (hs.1 k hk).2.2)
  by_cases hu : n < H
  · apply hu.trans_le
    have hx := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 26 ≤ 53)
    exact (Nat.mul_le_mul_right s.card (Nat.mul_le_mul (by decide : 32 ≤ 10240) hx)).trans
      (Nat.le_mul_of_pos_right _ (hpos.trans_le hc))
  let D := n/H+1
  have hD : n ≤ H*D := (Nat.lt_mul_div_succ n hH).le
  have hD' : H*D ≤ 2*n := by unfold D; rw [mul_add,mul_one]; have := Nat.mul_div_le n H; omega
  have he := supplied_estimate h hn hp hbad hs hH hD
  unfold H at hD' he
  nlinarith only [hD',he]

theorem primitive_from_supply (hn : 2^1024 ≤ n) (hp : p.Prime)
    (hs : Supplied n (cut n (Nat.log 2 n+1)) p s R)
    (hsize : 10240*(Nat.log 2 n+1)^53*s.card*(∑ k ∈ s, R k) ≤ n) :
    ∃ q, Prim n q := by
  obtain ⟨h,hl⟩ := log_large hn
  exact by_contra fun hb => (supplied_count h hl hp hb hs).not_ge hsize


end PrimeCollision

namespace PrimeCollision
open PairGrid OMA.S_oeis_a242292 Finset
open scoped Classical
variable {n m X p q R k L T D : ℕ}

noncomputable def special (n : ℕ) :=
  (Ico 1 n).filter (fun k => Related n k ∧ ¬∃ j : ℕ, n = 2^j)

theorem special_single (h : Large n L) : (special n).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨h1,hpow⟩ := (mem_filter.mp hi).2
  obtain ⟨r,hr,hr2,hd⟩ := odd_witness h.parts.1 hpow
  exact related_eq h1 (mem_filter.mp hj).2.1 hr hr2 hd h.up (by have := h.lo; omega) h.fifth

theorem from_special (h : Large n L) (hp : p.Prime) (hpL : L < p) (hk : k ∈ special n)
    (hd : p ∣ 2^k-k) : p^(2^n-n).factorization p ∣ 2^k-k := by
  obtain ⟨hr,hnp⟩ := (mem_filter.mp hk).2
  obtain ⟨t,l,a,ht,htl,hl,_,h1,h2⟩ := normalized_relation hr hnp h.up
  let v := (2^n-n).factorization p
  have ha : Above l (p^v) := by
    intro r hr hdr
    rw [← (hp.dvd_iff_eq hr.ne_one).mp (hr.dvd_of_dvd_pow hdr)]
    exact hl.trans_lt hpL
  have hp2 : p ≠ 2 := by have := h.lo; omega
  exact composite_lift ((prime_odd hp hp2).symm.pow_left v)
    (ht.trans htl) ha (pow_dvd_pow_of_dvd hd v) (Nat.ordProj_dvd _ _) h1 h2

def FirstPower (n R p : ℕ) : Prop := p.Prime ∧ p^R ∣ 2^n-n ∧
  ∀ k : ℕ, 0 < k → k < n → ¬p^R ∣ 2^k-k

theorem power_supply (h : Large n L) (hbad : ¬∃ p, Prim n p)
    (hR : 0 < R) (hD : 3 ≤ D) (ht : n ≤ T*D) (hl : 2^D*n^T < 2^R)
    (hn : ¬∃ q, q ≠ p ∧ FirstPower n R q) :
    Supplied n (cut n L) p (good n ∪ special n) (fun _ => R) := by
  constructor
  · intro k hk
    rcases mem_union.mp hk with hh|hh
    · exact ⟨(mem_good.mp hh).2.1,(mem_good.mp hh).1,hR⟩
    · obtain ⟨hk,hkn⟩ := mem_Ico.mp (mem_filter.mp hh).1
      exact ⟨hk,hkn,hR⟩
  intro q hq hqn hh hqp
  let v := (2^n-n).factorization q
  rcases le_or_gt v R with hv|hv
  · have hex : ∃ k : ℕ, 0 < k ∧ q ∣ 2^k-k := ⟨n,h.parts.1,hqn⟩
    let k := Nat.find hex
    obtain ⟨hk,hkq⟩ := Nat.find_spec hex
    have hprim : Prim k q := ⟨hq,hkq,fun i hi hik hqi => Nat.find_min hex hik ⟨hi,hqi⟩⟩
    have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨h.parts.1,hqn⟩)
      fun he => hbad ⟨q,he ▸ hprim⟩
    exact ⟨k,mem_union_left _ (mem_good.mpr ⟨hkn,hk,q,hprim⟩),
      (Nat.pow_dvd_pow q hv).trans (pow_dvd_pow_of_dvd hkq R)⟩
  have hqR : q^R ∣ 2^n-n := (Nat.pow_dvd_pow q hv.le).trans (Nat.ordProj_dvd _ _)
  obtain ⟨k,hk,hkn,hd⟩ : ∃ k : ℕ, 0 < k ∧ k < n ∧ q^R ∣ 2^k-k := by
    by_contra! hnone
    exact hn ⟨q,hqp,hq,hqR,hnone⟩
  obtain ⟨hnp,hr⟩ := modulus_structure hk hkn hd hqR ht hD
    (hl.trans_le (Nat.pow_le_pow_left hq.two_le _))
  have hs : k ∈ special n := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,hr,hnp⟩
  have htr := from_special h hq ((cut_bounds h).1.trans_lt hh) hs
    ((dvd_pow_self q hR.ne').trans hd)
  exact ⟨k,mem_union_right _ hs,htr.trans (dvd_pow_self _ hR.ne')⟩

theorem peak_room (hm : 1024 ≤ m) (hu : n < 2^(16*m)) :
    2^(2^(8*m))*n^(2^(8*m)) < 2^(2^(11*m)) := by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu.le _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rw [show 11*m=3*m+8*m by ring,pow_add]
  rw [← one_add_mul]
  apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
  have h1 : 1+16*m < m^2 := by nlinarith
  have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 2 ≤ 64)).trans
    ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans (log_sixtyfour hm))
  exact h1.trans_le (h2.trans (Nat.pow_le_pow_right (by decide) (by omega)))

theorem peak_enough (hm : 1024 ≤ m) (hu : L ≤ 16*m) {c : ℕ} (hc : c ≤ 2^m) :
    10240*L^53*c*(c*2^(11*m)) ≤ 2^(15*m) := by
  have hh : 10240*L^53 ≤ 2^(2*m) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 53)).trans
    rw [mul_pow,← mul_assoc,two_mul,pow_add]
    have h1 : 10240*16^53 ≤ 2^m :=
      (by decide : 10240*16^53 ≤ 2^230).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 := (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 53 ≤ 64)).trans
      ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans (log_sixtyfour hm))
    exact Nat.mul_le_mul h1 h2
  apply (Nat.mul_le_mul (Nat.mul_le_mul hh hc) (Nat.mul_le_mul_right _ hc)).trans_eq
  rw [← pow_add,← pow_add,← pow_add]; congr 1; ring

set_option exponentiation.threshold 2048 in
theorem another_power (hm : 1024 ≤ m) (hX : X ≤ 2^(16*m)) (hn : n < X)
    (hlo : 2^(15*m) ≤ n) (hg : (good X).card < 2^m)
    (hbad : ¬∃ p, Prim n p) (hp : p.Prime) :
    ∃ q, q ≠ p ∧ FirstPower n (2^(11*m)) q := by
  have hu := hn.trans_le hX
  have ht := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1024 ≤ 15*m)).trans hlo
  obtain ⟨h,hl⟩ := log_large ht
  have hsub : good n ⊆ good X := by
    intro k hk
    exact mem_good.mpr ⟨(mem_good.mp hk).1.trans hn,(mem_good.mp hk).2⟩
  have hc : (good n ∪ special n).card ≤ 2^m := by
    apply (card_union_le _ _).trans
    have := card_le_card hsub
    have := special_single h
    omega
  by_contra hnone
  have hT : n ≤ 2^(8*m)*2^(8*m) := by rw [← pow_add,show 8*m+8*m=16*m by omega]; exact hu.le
  have hD : 3 ≤ 2^(8*m) := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := power_supply h hbad (by positivity) hD hT (peak_room hm hu) hnone
  have he := supplied_count h hl hp hbad hs
  rw [sum_const,smul_eq_mul] at he
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 h.parts.1.ne').trans_lt hu)
  exact he.not_ge ((peak_enough hm (show Nat.log 2 n+1 ≤ 16*m from hlog) hc).trans hlo)


noncomputable def freshPowers (X R n : ℕ) :=
  (supportBefore X).filter (FirstPower n R)

theorem mem_fresh (hn : 0 < n) (hu : n < X) (hr : 0 < R)
    (hp : FirstPower n R p) : p ∈ freshPowers X R n := by
  have hd := (dvd_pow_self p hr.ne').trans hp.2.1
  have hd' : p ∣ termsProd (Ico 1 X) := hd.trans
    (dvd_prod_of_mem (fun k => 2^k-k) (mem_Ico.mpr ⟨hn,hu⟩))
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hd',(termsProd_pos _).ne'⟩,hp⟩

theorem fresh_disjoint (R X : ℕ) {S : Finset ℕ} (hs : ∀ n ∈ S, 0 < n) :
    Set.PairwiseDisjoint (↑S : Set ℕ) (freshPowers X R) := by
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_,h1,h2⟩ := (mem_filter.mp hpi).2
  obtain ⟨_,h3,h4⟩ := (mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact h4 _ (hs i hi) hl h1
  · exact h2 _ (hs j hj) hl h3

theorem double_support (hm : 1024 ≤ m) (hX : X ≤ 2^(16*m)) (hg : (good X).card < 2^m) :
    2*X ≤ (supportBefore X).card + 2*(good X).card + 2*2^(15*m) := by
  let S := Ico (2^(15*m)) X \ good X
  let R := 2^(11*m)
  have hS (i : ℕ) (hi : i ∈ S) : 2^(15*m) ≤ i ∧ i < X ∧ ¬∃ p, Prim i p := by
    obtain ⟨hi,hh⟩ := mem_sdiff.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact ⟨h1,h2,fun he => hh (mem_good.mpr ⟨h2,lt_of_lt_of_le (by positivity) h1,he⟩)⟩
  have hpos (i : ℕ) (hi : i ∈ S) := lt_of_lt_of_le (by positivity : 0 < 2^(15*m)) (hS i hi).1
  have htwo (i : ℕ) (hi : i ∈ S) : 2 ≤ (freshPowers X R i).card := by
    obtain ⟨h1,h2,h3⟩ := hS i hi
    obtain ⟨p,_,hp⟩ := another_power hm hX h2 h1 hg h3 Nat.prime_two
    obtain ⟨q,hqp,hq⟩ := another_power hm hX h2 h1 hg h3 hp.1
    have hsub : ({q,p} : Finset ℕ) ⊆ freshPowers X R i :=
      insert_subset (mem_fresh (hpos i hi) h2 (by unfold R; positivity) hq)
        (singleton_subset_iff.mpr (mem_fresh (hpos i hi) h2 (by unfold R; positivity) hp))
    simpa [hqp] using card_le_card hsub
  have hsum : 2*S.card ≤ (supportBefore X).card := by
    have hsub : S.biUnion (freshPowers X R) ⊆ supportBefore X := by
      intro p hp
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hi).1
    apply le_trans _ (card_le_card hsub)
    rw [card_biUnion (fresh_disjoint R X hpos)]
    simpa [mul_comm] using sum_le_sum (s := S) (f := fun _ => (2:ℕ))
      (g := fun i => (freshPowers X R i).card) htwo
  have hle : (Ico (2^(15*m)) X).card ≤ S.card + (good X).card := by
    apply le_trans _ (card_union_le S (good X))
    apply card_le_card
    intro i hi
    by_cases hg : i ∈ good X
    · exact mem_union_right _ hg
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hg⟩)
  rw [Nat.card_Ico] at hle
  omega

end PrimeCollision

namespace PrimeCollision
open PairGrid Finset OMA.S_oeis_a242292
variable {n L p q k K R : ℕ}

def Jump (n L K R q : ℕ) : Prop :=
  q.Prime ∧ cut n L < q ∧ q ≤ 2^(20480*L^28*K) ∧
  q^(R+1) ∣ 2^n-n ∧
  ∃ k : ℕ, 0 < k ∧ k < n ∧ Prim k q ∧ ¬ q^(2^n-n).factorization q ∣ (2^k-k)^R

theorem find_jump (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card)
    (hR : 0 < R) (hsmall : 10240*L^53*K^2*R ≤ n) :
    ∃ q : ℕ, q ≠ p ∧ q.Prime ∧ cut n L < q ∧ q ∣ 2^n-n ∧
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Prim k q ∧ ¬ q^(2^n-n).factorization q ∣ (2^k-k)^R := by
  classical
  by_contra! hnone
  let s := sourceSet n (cut n L)
  have hs : Supplied n (cut n L) p s (fun _ => R) := by
    refine ⟨fun k hk => ?_,?_⟩
    · obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp hk).1
      exact ⟨h1,h2,hR⟩
    intro q hq hd hqA hqp
    have hex : ∃ k : ℕ, 0 < k ∧ q ∣ 2^k-k := ⟨n,h.parts.1,hd⟩
    let k := Nat.find hex
    obtain ⟨hk,hkq⟩ := Nat.find_spec hex
    have hprim : Prim k q := ⟨hq,hkq,fun i hi hik hqi => Nat.find_min hex hik ⟨hi,hqi⟩⟩
    have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨h.parts.1,hd⟩)
      fun he => hbad ⟨q,he ▸ hprim⟩
    have hk' : k ∈ s := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,q,
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hd,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,
        hqA,hprim⟩⟩
    exact ⟨k,hk',hnone q hqp hq hqA hd k hk hkn hprim⟩
  have hu := supplied_count h hn hp hbad hs
  rw [sum_const,smul_eq_mul] at hu
  change K = s.card at hK
  rw [← hK] at hu
  exact hu.not_ge ((show 10240*L^53*K*(K*R) = 10240*L^53*K^2*R by ring).trans_le hsmall)

theorem jump_cap (h : Large n L) (hp : p.Prime)
    (hK : 0 < K) (hR : 0 < R) (hbig : n < 10240*L^53*K^2*(R+1))
    (hk : 0 < k) (hkn : k < n) (hpk : p ∣ 2^k-k)
    (htr : ¬p^(2^n-n).factorization p ∣ (2^k-k)^R) :
    R < (2^n-n).factorization p ∧ p ≤ 2^(20480*L^28*K) := by
  let v := (2^n-n).factorization p
  have hv : R < v := lt_of_not_ge fun hle =>
    htr ((Nat.pow_dvd_pow p hle).trans (pow_dvd_pow_of_dvd hpk R))
  refine ⟨hv,?_⟩
  let T := 256*L^27*K
  have hl := h.lo
  have ht : 0 < T := by unfold T; positivity
  by_contra! hh
  have hlo : 2^(80*T*L) < p := by
    rw [show 80*T*L=20480*L^28*K by unfold T; ring]; exact hh
  have hv' := hR.trans hv
  rcases lifted_power_bound h.up hk hkn hp hv' ht (Nat.lt_mul_div_succ n ht).le hlo hpk
    (Nat.ordProj_dvd _ _) with he|he
  · exact htr (he.2.trans (dvd_pow_self _ hR.ne'))
  have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((show 2^(80*T*L*v) < p^v by rw [pow_mul]; exact Nat.pow_lt_pow_left hlo hv'.ne').trans_le he)
  have h2 := Nat.mul_div_le n T
  have h3 : T ≤ n := by
    have : 80*T*L*v < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((show 2^(80*T*L*v) < p^v by rw [pow_mul]; exact Nat.pow_lt_pow_left hlo hv'.ne').trans_le
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (Nat.ordProj_dvd (2^n-n) p)).trans
      (Nat.sub_le _ _)))
    exact (Nat.le_mul_of_pos_left T (by decide : 0 < 80)).trans
      ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans ((Nat.le_mul_of_pos_right _ hv').trans this.le))
  have h4 : T*(80*T*L*v) < 8*n := by
    apply (Nat.mul_lt_mul_of_pos_left h1 ht).trans_le
    nlinarith only [h2,h3]
  have h5 : n < 10240*L^53*K^2*v := hbig.trans_le (Nat.mul_le_mul_left _ hv)
  have h6 := Nat.mul_le_mul_right (K^2*v) (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 53 ≤ 55))
  unfold T at h4
  nlinarith only [h4,h5,h6,show 0 ≤ L^55*(K^2*v) by positivity]

theorem jump_witness (h : Large n L) (hn : 2^L ≤ n^2) (hp : p.Prime)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card)
    (hR : 0 < R) (hsmall : 10240*L^53*K^2*R ≤ n)
    (hbig : n < 10240*L^53*K^2*(R+1)) :
    ∃ q, q ≠ p ∧ Jump n L K R q := by
  obtain ⟨q,hqp,hq,hqA,_,k,hk,hkn,hprim,htr⟩ := find_jump h hn hp hbad hK hR hsmall
  have hK' : 0 < K := by by_contra! hh; simp [show K = 0 by omega] at hbig
  obtain ⟨hv,hq'⟩ := jump_cap h hq hK' hR hbig hk hkn hprim.2.1 htr
  exact ⟨q,hqp,hq,hqA,hq',(Nat.pow_dvd_pow q hv).trans (Nat.ordProj_dvd _ _),k,hk,hkn,hprim,htr⟩

theorem jump_pair (h : Large n L) (hn : 2^L ≤ n^2)
    (hbad : ¬∃ p, Prim n p) (hK : K = (sourceSet n (cut n L)).card) :
    n < 10240*L^53*K^2 ∨
    let R := n / (10240*L^53*K^2)
    0 < R ∧ ∃ p q, p ≠ q ∧ Jump n L K R p ∧ Jump n L K R q := by
  classical
  by_cases hs : n < 10240*L^53*K^2
  · exact Or.inl hs
  right
  have hk : 0 < K := by
    by_contra! hh
    obtain ⟨p,_,_,hpa,hd,k,hk,hkn,hprim,_⟩ := find_jump h hn Nat.prime_two hbad hK
      (by decide : 0 < 1) (by simp [show K = 0 by omega])
    have hx : k ∈ sourceSet n (cut n L) := by
      apply mem_filter.mpr
      refine ⟨mem_Ico.mpr ⟨hk,hkn⟩,p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hprim.1,hd,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,?_,hprim⟩⟩
      exact hpa
    exact (card_pos.mpr ⟨k,hx⟩).not_ge (hK ▸ hh)
  have hl := h.lo
  have hpos : 0 < 10240*L^53*K^2 := by positivity
  have hR := Nat.div_pos (not_lt.mp hs) hpos
  have h1 := Nat.mul_div_le n (10240*L^53*K^2)
  have h2 := Nat.lt_mul_div_succ n hpos
  obtain ⟨p,_,hp⟩ := jump_witness h hn Nat.prime_two hbad hK hR h1 h2
  obtain ⟨q,hqp,hq⟩ := jump_witness h hn hp.1 hbad hK hR h1 h2
  exact ⟨hR,p,q,hqp.symm,hp,hq⟩

end PrimeCollision

namespace PrimeCollision.PairGrid
open OMA.S_oeis_a242292
variable {n L p M X v B : ℕ}

theorem Portion.fraction_cap (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (hx : p^v ∣ X) (hb : 0 < B) (hn : 8*B < n)
    (he : ∀ a : ℕ, p^v ≤ 2^a → n ≤ B*a) :
    p ≤ 2^(640*B*L) := by
  have hpX := (dvd_pow_self p hv.ne').trans hx
  have hd := hpX.trans hh.dvd
  obtain ⟨k,hk,hkn,hpk⟩ := old_at hbad hp hd
  let w := (2^n-n).factorization p
  have hle : v ≤ w := (hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp (hx.trans hh.dvd)
  have hu (a : ℕ) (ha : p^w ≤ 2^a) := he a ((Nat.pow_le_pow_right hp.pos hle).trans ha)
  by_contra! hl
  have ht : 0 < 8*B := by positivity
  have hlo : 2^(80*(8*B)*L) < p := by rw [show 80*(8*B)=640*B by ring]; exact hl
  rcases lifted_power_bound h.up hk hkn hp (hv.trans_le hle) ht
    (Nat.lt_mul_div_succ n ht).le hlo hpk (Nat.ordProj_dvd _ _) with ⟨hr,htr⟩|hs
  · have hnk := hu k ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) htr).trans
      (Nat.sub_le _ _))
    apply hh.clean p hp hpX _ k hr htr
    apply no_power_two_ratio (D := 0) hr _ hnk hpk hd
    rw [pow_zero,one_mul]
    apply (Nat.pow_le_pow_left h.up B).trans_lt
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by nlinarith only [show 0 ≤ L*B by positivity] : L*B ≤ 640*B*L)).trans_lt hl
  nlinarith only [hu _ hs,hn,Nat.mul_div_le n (8*B)]

theorem Portion.secondary_cap (h : Large n L) (hh : Portion n L M X) (hbad : ¬∃ p, Prim n p)
    (hp : p.Prime) (hv : 0 < v) (hx : p^v ∣ X)
    (he : n < 4*L^26*(Nat.log 2 (p^v)+1)) :
    p ≤ 2^(5120*L^27) := by
  have hl := h.lo
  have h1 := h.lower (by decide : 26 ≤ 63)
  rw [show 5120*L^27 = 640*(8*L^26)*L by ring]
  apply hh.fraction_cap h hbad hp hv hx (by positivity)
  · have := h.parts.1
    omega
  intro a ha
  have hu := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 (pow_pos hp.pos v).ne').trans ha)
  nlinarith only [h1,he,Nat.mul_le_mul_left (L^26) hu]

end PrimeCollision.PairGrid

