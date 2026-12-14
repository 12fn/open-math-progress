import FinishNine
open Finset OMA.S_oeis_a268298
namespace A268298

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
#print axioms odd_top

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
#print axioms odd_sigma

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
#print axioms mixed_after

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
#print axioms sigma_restriction
