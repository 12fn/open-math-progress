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
#print axioms square_or_mass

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
#print axioms Rows.double
