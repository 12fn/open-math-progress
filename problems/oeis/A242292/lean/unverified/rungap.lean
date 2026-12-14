import Mathlib
namespace OMA.S_oeis_a242292

/-- p is a primitive prime divisor of 2^n - n: a prime dividing 2^n - n and no 2^k - k with
0 < k < n. -/
def Prim (n p : ℕ) : Prop := p.Prime ∧ p ∣ 2 ^ n - n ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ 2 ^ k - k
end OMA.S_oeis_a242292

namespace PrimeCollision

open OMA.S_oeis_a242292 Finset
theorem pow_congr {x p : ℕ} (h : p ∣ 2^x - x) : x ≡ 2^x [MOD p] :=
  (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h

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

#print axioms good_count

