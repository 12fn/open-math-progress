import R3c
open OMA.S_oeis_a262954
namespace A262954

namespace Fourth
open DivSum

theorem neg_three {p : ℕ} (hp : p.Prime) (hm : p%3=1) : IsSquare (-3:ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨w,hw⟩ := exists_prime_orderOf_dvd_card 3 hd
  have hn : (w:ZMod p) ≠ 1 := fun he => by
    have ht : w = 1 := Units.ext he
    simp [ht] at hw
  have he : (w:ZMod p)^3=1 := by
    rw [← hw,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one]; rfl
  have hh : (w:ZMod p)^2+w+1 = 0 := by
    apply (mul_eq_zero.mp (show ((w:ZMod p)^2+w+1)*(w-1) = 0 by
      linear_combination he)).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨2*w+1,by linear_combination -4*hh⟩


theorem lattice {p c A B : ℕ} (hc : 0 < c) (hp : p.Prime) (hr : IsSquare (-(c:ZMod p)))
    (hab : p < (A+1)*(B+1)) :
    ∃ u ≤ A, ∃ v ≤ B, 0 < u^2 + c*v^2 ∧ p ∣ u^2 + c*v^2 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := hr
  let f : Fin (A+1) × Fin (B+1) → ZMod p :=
    fun t => t.1.val + r * t.2.val
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card] using hab)
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x.natAbs ≤ A := by unfold x; omega
  have hy : y.natAbs ≤ B := by unfold y; omega
  refine ⟨x.natAbs,hx,y.natAbs,hy,?_,?_⟩
  · by_cases h : x.natAbs = 0
    · have k : y.natAbs ≠ 0 := by
        intro k
        apply hn
        unfold x at h
        unfold y at k
        have hac : a = c := Fin.ext (by omega)
        have hbd : b = d := Fin.ext (by omega)
        rw [hac,hbd]
      positivity
    · positivity
  · have hxy : (x : ZMod p) = -r * (y : ZMod p) := by
      dsimp [x,y]
      push_cast
      dsimp [f] at he
      linear_combination he
    apply Int.natCast_dvd_natCast.mp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs,
      sq_abs, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, hxy]
    linear_combination -(y : ZMod p)^2 * hr


theorem pigeon_form {p c : ℕ} (hc : 0 < c) (hp : p.Prime) (hr : IsSquare (-(c:ZMod p))) :
    ∃ u v : ℕ, 0 < u^2 + c*v^2 ∧ u^2 + c*v^2 < (c+1)*p ∧ p ∣ u^2 + c*v^2 := by
  obtain ⟨u,hu,v,hv,h,hd⟩ := lattice hc hp hr (Nat.lt_succ_sqrt p)
  refine ⟨u,v,h,?_,hd⟩
  have ha := (Nat.pow_le_pow_left hu 2).trans_lt (prime_sqrt_lt hp)
  have hb := (Nat.pow_le_pow_left hv 2).trans_lt (prime_sqrt_lt hp)
  nlinarith [Nat.mul_le_mul_left c hb.le]

theorem three_form {p : ℕ} (hp : p.Prime) (hm : p%3=1) :
    ∃ a b : ℕ, p = a^2+3*b^2 := by
  obtain ⟨u,v,hpos,hlt,k,hk⟩ := pigeon_form (c:=3) (by decide) hp (by
    simpa using neg_three hp hm)
  have hk' : k < 4 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
    rw [← hk,mul_comm p 4]
    exact hlt
  interval_cases k
  · omega
  · exact ⟨u,v,by omega⟩
  · have ho := hp.eq_two_or_odd
    have := square_cases u
    have := square_cases v
    omega
  · have hu : 3 ∣ u := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨w,rfl⟩ := hu
    exact ⟨v,w,by nlinarith⟩

theorem both_pos {p a b : ℕ} (hp : p.Prime) (hm : p%3=1) (he : p=a^2+3*b^2) :
    0 < a ∧ 0 < b := by
  by_cases h : a=0
  · simp [h] at he; omega
  by_cases hb : b=0
  · simp [hb] at he
    have hd : p ∣ a := hp.dvd_of_dvd_pow (show p ∣ a^2 by rw [← he])
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd
    nlinarith [hp.two_le]
  omega


theorem square_norm {p a b : ℕ} (he : p=a^2+3*b^2) :
    p^2 = ((a:ℤ)^2-3*b^2).natAbs^2 + 3*(2*a*b)^2 := by
  rw [he]
  zify
  simp only [sq_abs]
  ring

theorem square_gap {a b : ℕ} (h : a^2 = b^2+1) : a=1 ∧ b=0 := by
  have hl : b < a := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  have := Nat.pow_le_pow_left hl 2
  have : b=0 := by nlinarith
  exact ⟨by nlinarith,this⟩

theorem second_square {n u a b : ℕ} (hu : 3 < u) (hb : 0 < b)
    (he : 8*n+1=u^2) (hr : u=a^2+3*b^2) : 1 < OMA.S_oeis_a262954.a n := by
  let v := ((a:ℤ)^2-b^2).natAbs
  have ht : 8*n+1=8*b^4+v^2+8*(a*b)^2 := by
    rw [he,hr]
    unfold v
    zify
    simp only [sq_abs]
    ring
  have ho : Odd u := Nat.odd_iff.mpr (by have := square_cases u; omega)
  have ho' : Odd v := Nat.odd_iff.mpr (by have := square_cases v; omega)
  have hl : 3 ≤ v := by
    have hm : 3 ≤ ((a^2:ℕ):ℤ) - (b^2:ℕ) ∨ 3 ≤ ((b^2:ℕ):ℤ) - (a^2:ℕ) := by
      rw [Nat.odd_iff] at ho'
      unfold v at ho'
      push_cast
      have ha : a^2 ≠ b^2+1 := fun h => by obtain ⟨_,h'⟩ := square_gap h; omega
      have hd : b^2 ≠ a^2+1 := fun h => by obtain ⟨h₁,h₂⟩ := square_gap h; subst a b; norm_num at hr; omega
      zify at ha hd
      omega
    push_cast at hm
    unfold v
    omega
  exact (two_iff n).mp ⟨_,_,_,_,p_of_odd (x:=0) (z:=0) ho hu.le (by simpa using he),
    p_of_odd ho' hl ht,.inl (by omega)⟩


theorem prime_fourth {n p : ℕ} (hp : p.Prime) (hm : p%3=1) (he : 8*n+1=p^4) :
    1 < a n := by
  obtain ⟨a,b,hab⟩ := three_form hp hm
  obtain ⟨ha,hb⟩ := both_pos hp hm hab
  exact second_square (by nlinarith [hp.two_le] : 3 < p^2) (by positivity)
    (by rwa [← pow_mul]) (square_norm hab)

theorem least_restrict {n : ℕ} (hn : ¬GoalAt n) (ih : ∀ m < n, 0 < m → GoalAt m) :
    FourthFree (8*n+1) ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ inertBase p d ∧
      (d=0 → p%24=23) ∧ 8*n+1 = p^4*(8*d+1) := by
  rcases least_sharp hn ih with h|⟨p,d,hp,hd,hm,he⟩
  · exact .inl h
  right
  refine ⟨p,d,hp,hd,hm,?_,he⟩
  rintro rfl
  simp [inertBase] at hm
  simp only [mul_zero,zero_add,mul_one] at he
  have h₁ : p%3 ≠ 0 := by
    intro h
    have hv := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h₂ : p%3 ≠ 1 := by
    intro h
    have hv := prime_fourth hp h he
    exact hn ⟨fun _ => by omega,fun _ => by omega⟩
  omega


theorem rectangle_area {p m : ℕ} (hm : 0 < m) :
    p < ((m*p).sqrt+1)*((p/m).sqrt+1) := by
  have ha := Nat.sqrt_lt'.mp (Nat.lt_succ_self (m*p).sqrt)
  have hb := (Nat.div_lt_iff_lt_mul hm).mp
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self (p/m).sqrt))
  have h := Nat.mul_lt_mul_of_lt_of_lt ha hb
  rw [mul_assoc,← mul_assoc _ _ m,← mul_pow,mul_comm _ m] at h
  exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rw [sq]; exact Nat.lt_of_mul_lt_mul_left h)

theorem small_33 {p : ℕ} (hp : p.Prime) (hs : IsSquare (-33:ZMod p)) :
    ∃ u v k : ℕ, 0 < k ∧ k < 12 ∧ u^2+33*v^2 = k*p := by
  obtain ⟨u,hu,v,hv,ht,k,hk⟩ := lattice (c:=33) (by decide) hp
    (by simpa using hs) (rectangle_area (p:=p) (m:=6) (by decide))
  refine ⟨u,v,k,?_,?_,hk.trans (mul_comm ..)⟩
  · rw [hk] at ht
    exact Nat.pos_of_mul_pos_left ht
  · have h₁ := (Nat.pow_le_pow_left hu 2).trans (Nat.sqrt_le' _)
    have h₂ := (Nat.pow_le_pow_left hv 2).trans (Nat.sqrt_le' _)
    have h₃ := hp.pos
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    omega


theorem three_sq (u : ℕ) : u^2 % 3 = 0 ∨ u^2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt u (by decide : 0 < 3)
  interval_cases (u%3) <;> norm_num

theorem k_choices {p u v k : ℕ} (hm : p%24=23) (hk : 0 < k) (hk' : k < 12)
    (he : u^2+33*v^2=k*p) : k=2 ∨ k=3 ∨ k=6 ∨ k=8 ∨ k=11 := by
  have := three_sq u
  have := square_cases u
  have := square_cases v
  interval_cases k <;> omega

theorem k_divides {p u v k : ℕ} (hm : p%24=23) (hk : 0 < k) (hk' : k < 12)
    (he : u^2+33*v^2=k*p) : k ∣ 2*u*v ∧ k ∣ 66*v^2 := by
  rcases k_choices hm hk hk' he with rfl|rfl|rfl|rfl|rfl
  · rw [mul_assoc]; omega
  · have hu := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨a,rfl⟩ := hu
    constructor <;> ring_nf <;> omega
  · have hu := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ u^2 by omega)
    obtain ⟨a,rfl⟩ := hu
    constructor <;> ring_nf <;> omega
  · have := square_cases u
    have := square_cases v
    obtain ⟨a,rfl⟩ : 2 ∣ u := by omega
    obtain ⟨b,rfl⟩ : 2 ∣ v := by omega
    constructor <;> ring_nf <;> omega
  · have hu := (show Nat.Prime 11 by decide).dvd_of_dvd_pow (show 11 ∣ u^2 by omega)
    obtain ⟨a,rfl⟩ := hu
    constructor <;> ring_nf <;> omega


theorem both_33 {p u v k : ℕ} (hp : p.Prime) (hm : p%24=23) (hk : 0 < k)
    (hk' : k < 12) (he : u^2+33*v^2=k*p) : 0 < u ∧ 0 < v := by
  have hs : ¬p ∣ 33 := by
    intro hd
    rcases hp.dvd_mul.mp (show p ∣ 3*11 from hd) with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega
  have ha : ¬p^2 ∣ k*p := by
    intro hd
    rw [sq] at hd
    have hh := Nat.dvd_of_mul_dvd_mul_right hp.pos hd
    have h := Nat.le_of_dvd hk hh
    omega
  constructor
  · by_contra! h
    rw [show u=0 by omega] at he
    norm_num at he
    have hd := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (show p ∣ 33*v^2 by rw [he]; simp)).resolve_left hs)
    exact ha (he ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 2) 33)
  · by_contra! h
    rw [show v=0 by omega] at he
    norm_num at he
    have hd := hp.dvd_of_dvd_pow (show p ∣ u^2 by rw [he]; simp)
    exact ha (he ▸ pow_dvd_pow_of_dvd hd 2)


theorem lift_norm {p c u v k : ℕ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (he : u^2+c*v^2=k*p) (h₁ : k ∣ 2*u*v) (h₂ : k ∣ 2*c*v^2) :
    ∃ r q : ℕ, 0 < q ∧ p^2 = r^2+c*q^2 := by
  have hr : k ∣ ((u:ℤ)^2-c*v^2).natAbs := by
    have hd : (k:ℤ) ∣ (u:ℤ)^2-c*v^2 := by
      rw [show (u:ℤ)^2-c*v^2 = (u^2+c*v^2)-2*c*v^2 by ring]
      exact dvd_sub (by exact_mod_cast (show k ∣ u^2+c*v^2 by rw [he]; simp)) (by exact_mod_cast h₂)
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  obtain ⟨r,hr⟩ := hr
  obtain ⟨q,hq⟩ := h₁
  refine ⟨r,q,?_,?_⟩
  · have h : 0 < k*q := by rw [← hq]; positivity
    exact Nat.pos_of_mul_pos_left h
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hk 2)
  rw [← mul_pow,← he,mul_add,← mul_pow,← hr,
    mul_left_comm (k^2) c,← mul_pow,← hq]
  zify
  simp only [sq_abs]
  ring


theorem square_parameter {n p r s t q : ℕ} (hp : 1 < p) (hh : 0 < s*t*q)
    (he : 8*n+1=p^4) (hr : p^2=r^2+(2*s^4+t^4)*q^2) : 1 < a n := by
  let w := 2*s^2*q
  let v := ((p:ℤ)^2-w^2).natAbs
  have ht : 8*n+1 = 8*(s*t*q)^4 + v^2 + 8*(s^2*q*r)^2 := by
    rw [he]
    unfold v w
    zify at hr ⊢
    simp only [sq_abs]
    linear_combination 8*(s:ℤ)^4*q^2 * hr
  have ho : Odd (p^2) := by
    rw [Nat.odd_iff]
    have := square_cases (p^2)
    rw [show p^4=(p^2)^2 by ring] at he
    omega
  have ho' : Odd v := Nat.odd_iff.mpr (by have := square_cases v; omega)
  have hl : 3 ≤ v := by
    have hw : 0 < w := by
      have hs := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hh)
      have hq := Nat.pos_of_mul_pos_left hh
      unfold w
      positivity
    have ha : p^2 ≠ w^2+1 := fun h => by obtain ⟨_,h'⟩ := square_gap h; omega
    have hb : w^2 ≠ p^2+1 := fun h => by obtain ⟨_,h'⟩ := square_gap h; omega
    zify at ha hb
    rw [Nat.odd_iff] at ho'
    unfold v at *
    omega
  exact (two_iff n).mp ⟨_,_,_,_,p_of_odd (x:=0) (z:=0) ho (by nlinarith)
    (by simpa [← pow_mul] using he),p_of_odd ho' hl ht,.inl (by omega)⟩


theorem square_33 {n p : ℕ} (hp : p.Prime) (hm : p%24=23)
    (hs : IsSquare (-33:ZMod p)) (he : 8*n+1=p^4) : 1 < a n := by
  obtain ⟨u,v,k,hk,hk',h⟩ := small_33 hp hs
  obtain ⟨hu,hv⟩ := both_33 hp hm hk hk' h
  obtain ⟨ha,hb⟩ := k_divides hm hk hk' h
  obtain ⟨r,q,hq,hr⟩ := lift_norm hk hu hv h ha hb
  exact square_parameter (s:=2) (t:=1) (q:=q) (r:=r) hp.one_lt (by positivity) he hr

theorem least_33 {n : ℕ} (hn : ¬GoalAt n) (ih : ∀ m < n, 0 < m → GoalAt m) :
    FourthFree (8*n+1) ∨ ∃ p d : ℕ, p.Prime ∧ d ∈ special ∧ inertBase p d ∧
      (d=0 → p%24=23 ∧ ¬IsSquare (-33:ZMod p)) ∧ 8*n+1 = p^4*(8*d+1) := by
  rcases least_restrict hn ih with h|⟨p,d,hp,hd,hm,h₀,he⟩
  · exact .inl h
  refine .inr ⟨p,d,hp,hd,hm,fun h => ⟨h₀ h,fun hs => ?_⟩,he⟩
  have hv := square_33 hp (h₀ h) hs (n:=n) (by simpa [h] using he)
  exact hn ⟨fun _ => by omega,fun _ => by omega⟩

end Fourth

end A262954
