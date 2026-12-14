import General
open Finset OMA.S_oeis_a268298
namespace A268298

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
#print axioms lucas_obstruction
