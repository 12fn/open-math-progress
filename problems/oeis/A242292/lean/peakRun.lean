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
#print axioms near_linear_any
#print axioms bad_count

