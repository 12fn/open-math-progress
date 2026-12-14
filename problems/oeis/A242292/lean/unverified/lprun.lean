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


theorem shift_mod {p x y a b e : ℕ} (hx : x ≡ 2^x [MOD p]) (hy : y ≡ 2^y [MOD p])
    (hr : a*x = b*y + e) : x^a ≡ 2^e * y^b [MOD p] := by
  calc
    _ ≡ (2^x)^a [MOD p] := hx.pow _
    _ = 2^e * (2^y)^b := by
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm x, mul_comm y, hr, add_comm]
    _ ≡ _ [MOD p] := (hy.symm.pow _).mul_left _

theorem pow_congr {x p : ℕ} (h : p ∣ 2^x - x) : x ≡ 2^x [MOD p] :=
  (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h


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

#print axioms lifted_power_bound

