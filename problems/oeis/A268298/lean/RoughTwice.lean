import ClosePair
open Finset OMA.S_oeis_a268298
namespace A268298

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
#print axioms twice_rough_large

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
#print axioms twice_rough_small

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
#print axioms twice_rough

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
#print axioms central_double_prime
