import FinishDyad
open Finset OMA.S_oeis_a268298
namespace A268298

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
#print axioms pure_even_obstruction
#print axioms cofactor_prime_square
#print axioms square_three_power
