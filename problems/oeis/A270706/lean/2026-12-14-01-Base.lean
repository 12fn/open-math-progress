import Mathlib
namespace OMA.S_oeis_a270706

def triangular (k : ℤ) : ℤ := k * (k + 1) / 2

def Represents (n : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  t.1 ≠ 0 ∧ 0 < t.2.1 ∧ 0 ≤ t.2.2 ∧
    t.1 ^ 2 * triangular t.1 + t.2.1 ^ 2 + triangular t.2.2 = (n : ℤ)

end OMA.S_oeis_a270706

namespace A270706

def Split (m : ℕ) : Prop := m % 8 = 1 ∨ m % 8 = 3

def PositiveNorm (m : ℕ) : Prop :=
  ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ (m : ℤ) = a^2 + 2*b^2

lemma grid_bound {p : ℕ} (hp : p.Prime) (i j : Fin (p.sqrt+1)) :
    ((i.val : ℤ) - j.val)^2 < p := by
  have hlt : p.sqrt * p.sqrt < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le p) ?_
    intro e
    rcases (Nat.dvd_prime hp).mp (show p.sqrt ∣ p by exact ⟨p.sqrt, e.symm⟩) with h | h
    · rw [h] at e
      have := hp.two_le
      omega
    · rw [h] at e
      nlinarith [hp.two_le]
  have hi : (i.val : ℤ) ≤ p.sqrt := by omega
  have hj : (j.val : ℤ) ≤ p.sqrt := by omega
  have h : (p.sqrt : ℤ) * p.sqrt < p := by exact_mod_cast hlt
  nlinarith [mul_nonneg (show 0 ≤ (p.sqrt : ℤ) - i.val + j.val by omega)
    (show 0 ≤ (p.sqrt : ℤ) + i.val - j.val by omega)]


lemma small_multiple {p : ℕ} (hp : p.Prime) (hs : Split p) :
    ∃ a b : ℤ, a^2 < p ∧ b^2 < p ∧ 0 < a^2 + 2*b^2 ∧
      (p : ℤ) ∣ a^2 + 2*b^2 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by unfold Split at hs; omega
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_neg_two_iff h2).mpr hs
  let I := Fin (p.sqrt+1)
  let f : I × I → ZMod p := fun u => u.1.val + t * u.2.val
  obtain ⟨⟨i,j⟩,⟨k,l⟩, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p)
  let a : ℤ := i.val - (k.val : ℤ)
  let b : ℤ := j.val - (l.val : ℤ)
  refine ⟨a, b, grid_bound hp i k, grid_bound hp j l, ?_, ?_⟩
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        simp only [a,b] at ha hb
        exact ne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
      nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hab : (a : ZMod p) = -t * b := by
      dsimp [a,b]
      push_cast
      dsimp [f] at eq
      linear_combination eq
    push_cast
    rw [hab]
    linear_combination -(b : ZMod p)^2 * ht


lemma norm_of_imag {m : ℕ} (ho : m % 2 = 1) {a b : ℤ} (hb : b ≠ 0)
    (h : (m : ℤ) = a^2 + 2*b^2) : PositiveNorm m := by
  have ha : a ≠ 0 := by
    intro H
    rw [H, zero_pow (by decide : 2 ≠ 0)] at h
    omega
  exact ⟨|a|, |b|, abs_pos.mpr ha, abs_pos.mpr hb, by simpa only [sq_abs]⟩

lemma prime_norm {p : ℕ} (hp : p.Prime) (hs : Split p) : PositiveNorm p := by
  obtain ⟨a,b,ha,hb,hpos,k,hk⟩ := small_multiple hp hs
  have po : p % 2 = 1 := by unfold Split at hs; omega
  have pp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have klo : k > 0 := pos_of_mul_pos_right (hk ▸ hpos) pp.le
  have khi : k < 3 := by
    apply lt_of_mul_lt_mul_left _ pp.le
    linarith
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · exact norm_of_imag po (a := a) (b := b)
      (fun h => by rw [h] at hk; nlinarith) (by linarith)
  · have he : a % 2 = 0 := by
      by_contra H
      have h : a = 2*(a/2)+1 := by omega
      have hx : a^2 = 4*((a/2)^2+a/2)+1 := by linear_combination (a+2*(a/2)+1)*h
      omega
    have h : a = 2*(a/2) := by omega
    refine norm_of_imag po (a := b) (b := a/2) ?_ ?_
    · intro eq
      have : a = 0 := by omega
      rw [this] at hk
      nlinarith
    · rw [h] at hk
      linarith


lemma mul_norm {r s : ℕ} (ho : (r*s)%2 = 1) (hr : PositiveNorm r)
    (hs : PositiveNorm s) : PositiveNorm (r*s) := by
  obtain ⟨a,b,ha,hb,er⟩ := hr
  obtain ⟨c,d,hc,hd,es⟩ := hs
  apply norm_of_imag ho (a := a*c-2*b*d) (b := a*d+b*c) (by positivity)
  rw [Nat.cast_mul, er, es]
  ring

lemma split_cancel {r s : ℕ} (h : Split (r*s)) (hr : Split r) : Split s := by
  unfold Split at *
  rw [Nat.mul_mod] at h
  rcases hr with h1 | h3
  · rw [h1] at h; omega
  · rw [h3] at h; omega


def Pass (m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m → p^2 ≤ m → Split p

lemma sifted_norm {m : ℕ} (hm : 1 < m) (hs : Split m) (ht : Pass m) :
    PositiveNorm m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hp : m.Prime
    · exact prime_norm hp hs
    have hp' := Nat.minFac_prime hm.ne'
    have hle := Nat.minFac_sq_le_self (by omega : 0 < m) hp
    have hsp := ht m.minFac hp' (Nat.minFac_dvd m) hle
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    have hk1 : 1 < k := by
      have := hp'.two_le
      by_contra hh
      interval_cases k <;> nlinarith
    have hkm : k < m := by nlinarith [hp'.two_le]
    have hsk : Split k := split_cancel (hk ▸ hs : Split (m.minFac*k)) hsp
    have htk : Pass k := fun q hq hd hq2 =>
      ht q hq (hd.trans ⟨m.minFac, hk.trans (mul_comm ..)⟩) (hq2.trans hkm.le)
    have odd : m % 2 = 1 := by unfold Split at hs; omega
    exact hk.symm ▸ mul_norm (r := m.minFac) (s := k) (by rw [←hk]; exact odd)
      (prime_norm hp' hsp) (ih k hkm hk1 hsk htk)


open OMA.S_oeis_a270706

lemma double_T (x : ℤ) : 2 * triangular x = x * (x+1) := by
  unfold triangular
  have h : 2 ∣ x * (x+1) := by
    rcases (show x%2 = 0 ∨ (x+1)%2 = 0 by omega) with h|h
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h) _
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h) _
  exact Int.mul_ediv_cancel' h

def shift (n : ℕ) (x : ℤ) : ℤ := 8 * (n : ℤ) + 1 - 4*x^3*(x+1)

lemma shift_mod (n : ℕ) (x : ℤ) : shift n x % 8 = 1 := by
  have heq : shift n x = 8*(n-x^2*triangular x)+1 := by
    unfold shift
    linear_combination 4*x^2 * double_T x
  rw [heq]
  omega

lemma pair_parity {a b : ℤ} (h : (a^2+2*b^2)%8 = 1) :
    a%2 = 1 ∧ b%2 = 0 := by
  have ha : a%2 = 1 := by
    have : a^2 % 2 = 1 := by omega
    rw [sq, Int.mul_emod] at this
    by_contra hc
    rw [show a%2 = 0 by omega] at this
    norm_num at this
  have hsq : a^2 = 4*((a/2)^2+a/2)+1 := by
    have ah : a = 2*(a/2)+1 := by omega
    linear_combination (a + 2*(a/2)+1) * ah
  refine ⟨ha, ?_⟩
  have hb : b^2 % 2 = 0 := by omega
  rw [sq, Int.mul_emod] at hb
  by_contra hc
  rw [show b%2 = 1 by omega] at hb
  norm_num at hb

lemma of_pair {n : ℕ} {x a b : ℤ} (hx : x ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (eq : shift n x = a^2+2*b^2) :
    ∃ t, Represents n t ∧ t.1 = x ∧ 2*t.2.2+1 = a := by
  obtain ⟨pa,pb⟩ := pair_parity (eq ▸ shift_mod n x : (a^2+2*b^2)%8=1)
  let y := b / 2
  let z := a / 2
  have ey : b = 2*y := by dsimp [y]; omega
  have ez : a = 2*z+1 := by dsimp [z]; omega
  refine ⟨(x,y,z), ⟨hx, (show 0 < y by omega), (show 0 ≤ z by omega), ?_⟩, rfl, ez.symm⟩
  change x^2 * triangular x + y^2 + triangular z = n
  rw [ey,ez] at eq
  unfold shift at eq
  apply mul_left_cancel₀ (show (8 : ℤ) ≠ 0 by decide)
  linear_combination -eq + 4*x^2 * double_T x + 4 * double_T z


lemma from_norm {n m : ℕ} {x : ℤ} (hx : x ≠ 0)
    (he : shift n x = m) (hn : PositiveNorm m) :
    ∃ t, Represents n t ∧ t.1 = x := by
  obtain ⟨a,b,ha,hb,hh⟩ := hn
  obtain ⟨t,ht,et,_⟩ := of_pair hx ha hb (he.trans hh)
  exact ⟨t,ht,et⟩

def Survives (n : ℕ) (x : ℤ) : Prop :=
  x ≠ 0 ∧ 1 < shift n x ∧ Pass (shift n x).toNat

lemma represents_of_survives {n : ℕ} {x : ℤ} (h : Survives n x) :
    ∃ t, Represents n t ∧ t.1 = x := by
  obtain ⟨hx,hm,hp⟩ := h
  have h8 := shift_mod n x
  apply from_norm hx (m := (shift n x).toNat) (by omega)
  exact sifted_norm (by omega) (Or.inl (by omega)) hp

lemma two_of_sieve {n : ℕ} {x u : ℤ} (hx : Survives n x) (hu : Survives n u)
    (hne : x ≠ u) : ∃ t v, Represents n t ∧ Represents n v ∧ t ≠ v := by
  obtain ⟨t,ht,et⟩ := represents_of_survives hx
  obtain ⟨v,hv,ev⟩ := represents_of_survives hu
  exact ⟨t,v,ht,hv,fun e => hne (et.symm.trans ((congrArg Prod.fst e).trans ev))⟩



lemma inert_divides_both {m p : ℕ} {a b : ℤ} (hp : p.Prime) (h2 : p ≠ 2)
    (hs : ¬Split p) (hd : p ∣ m) (he : (m : ℤ) = a^2+2*b^2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : (a : ZMod p)^2+2*(b : ZMod p)^2 = 0 := by
    have h : (p : ℤ) ∣ a^2+2*b^2 := he ▸ Int.natCast_dvd_natCast.mpr hd
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  by_cases hb : (b : ZMod p) = 0
  · exact ⟨by simpa [hb] using h0, hb⟩
  · exfalso
    apply hs
    apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
    refine ⟨a / (b : ZMod p), ?_⟩
    field_simp
    linear_combination -h0


def HasCore (m : ℕ) : Prop :=
  ∃ d r : ℕ, 0 < d ∧ 1 < r ∧ m = d^2*r ∧ Pass r

lemma odd_sq_mod {d : ℕ} (hd : d % 2 = 1) : d^2 % 8 = 1 := by
  rw [sq, Nat.mul_mod]
  have hh : d%8 = 1 ∨ d%8 = 3 ∨ d%8 = 5 ∨ d%8 = 7 := by omega
  rcases hh with h|h|h|h <;> rw [h]

lemma core_mod {m d r : ℕ} (h : m % 8 = 1) (he : m = d^2*r) : r % 8 = 1 := by
  have ho : d % 2 = 1 := by
    have hm : m % 2 = 1 := by omega
    rw [he, Nat.mul_mod, sq, Nat.mul_mod d d] at hm
    by_contra hn
    rw [show d%2=0 by omega] at hm
    simp at hm
  rw [he, Nat.mul_mod, odd_sq_mod ho] at h
  simpa using h

lemma scale_norm {d r : ℕ} (hd : 0 < d) (hr : PositiveNorm r) :
    PositiveNorm (d^2*r) := by
  obtain ⟨a,b,ha,hb,h⟩ := hr
  refine ⟨d*a,d*b, by positivity, by positivity, ?_⟩
  push_cast
  rw [h]
  ring

lemma norm_of_core {m : ℕ} (hm : m%8 = 1) (hc : HasCore m) : PositiveNorm m := by
  obtain ⟨d,r,hd,hr,he,hp⟩ := hc
  exact he.symm ▸ scale_norm hd (sifted_norm hr (Or.inl (core_mod hm he)) hp)


lemma positiveNorm_gt {m : ℕ} (h : PositiveNorm m) : 1 < m := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have ha' := sq_pos_of_pos ha
  have hb' := sq_pos_of_pos hb
  omega

lemma core_of_norm {m : ℕ} (hm : m%8 = 1) (hn : PositiveNorm m) : HasCore m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases ht : Pass m
    · exact ⟨1,m,by decide, positiveNorm_gt hn, by simp, ht⟩
    unfold Pass at ht
    push Not at ht
    obtain ⟨p,hp,hd,_,hs⟩ := ht
    have h2 : p ≠ 2 := by
      intro e
      subst p
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    obtain ⟨a,b,ha,hb,he⟩ := hn
    obtain ⟨⟨u,eu⟩,⟨v,ev⟩⟩ := inert_divides_both hp h2 hs hd he
    have hpp : (0:ℤ) < p := by exact_mod_cast hp.pos
    have hu := pos_of_mul_pos_right (eu ▸ ha : 0 < (p:ℤ)*u) hpp.le
    have hv := pos_of_mul_pos_right (ev ▸ hb : 0 < (p:ℤ)*v) hpp.le
    let k := (u^2+2*v^2).toNat
    have ek : (k : ℤ) = u^2+2*v^2 := Int.toNat_of_nonneg (by positivity)
    have nk : PositiveNorm k := ⟨u,v,hu,hv,ek⟩
    have em : m = p^2*k := by
      zify
      rw [he, eu, ev, ek]
      ring
    have kl : k < m := by
      rw [em]
      exact lt_mul_of_one_lt_left (by have := positiveNorm_gt nk; omega)
        (one_lt_pow₀ hp.one_lt (by decide))
    obtain ⟨d,r,hd,hr,e,t⟩ := ih k kl (core_mod hm em) nk
    exact ⟨p*d,r,Nat.mul_pos hp.pos hd,hr,by rw [em,e]; ring,t⟩


def Usable (n : ℕ) (x : ℤ) : Prop :=
  x ≠ 0 ∧ 1 < shift n x ∧ HasCore (shift n x).toNat

lemma shift_iff {n : ℕ} {x : ℤ} :
    (∃ t, Represents n t ∧ t.1 = x) ↔ Usable n x := by
  constructor
  · rintro ⟨⟨u,y,z⟩, ⟨hu,hy,hz,he⟩, rfl⟩
    change 0 < y at hy
    change 0 ≤ z at hz
    change u^2 * triangular u + y^2 + triangular z = n at he
    have e : shift n u = (2*z+1)^2 + 2*(2*y)^2 := by
      unfold shift
      linear_combination -8 * he + 4*u^2 * double_T u + 4 * double_T z
    have sp : 0 ≤ shift n u := by rw [e]; positivity
    have hn : PositiveNorm (shift n u).toNat :=
      ⟨2*z+1,2*y,by omega,by omega,by rw [Int.toNat_of_nonneg sp,e]⟩
    have h8 := shift_mod n u
    exact ⟨hu,show 1 < shift n u by have := positiveNorm_gt hn; omega,
      core_of_norm (by change (shift n u).toNat % 8 = 1; omega) hn⟩
  · rintro ⟨hx,hm,hc⟩
    have h8 := shift_mod n x
    exact from_norm hx (m := (shift n x).toNat) (by omega) (norm_of_core (by omega) hc)



def Many (m : ℕ) : Prop :=
  ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    (m : ℤ) = a^2+2*b^2 ∧ (m : ℤ) = c^2+2*d^2 ∧ a ≠ c

lemma many_of_product {r s : ℕ} (ho : r*s%2 = 1)
    (hr : PositiveNorm r) (hs : PositiveNorm s)
    (hn : ¬ ∃ u : ℤ, ((r*s : ℕ) : ℤ) = u^2) : Many (r*s) := by
  obtain ⟨a,b,ha,hb,er⟩ := hr
  obtain ⟨c,d,hc,hd,es⟩ := hs
  have h1 : ((r*s : ℕ) : ℤ) = (a*c-2*b*d)^2+2*(a*d+b*c)^2 := by
    rw [Nat.cast_mul,er,es]
    ring
  have h2 : ((r*s : ℕ) : ℤ) = (a*c+2*b*d)^2+2*(a*d-b*c)^2 := by
    rw [Nat.cast_mul,er,es]
    ring
  have hu : a*c-2*b*d ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at h1
    omega
  have hv : a*d-b*c ≠ 0 := by
    intro e
    exact hn ⟨a*c+2*b*d,by simpa only [e, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using h2⟩
  refine ⟨|a*c-2*b*d|,a*d+b*c,a*c+2*b*d,|a*d-b*c|,
    abs_pos.mpr hu, by positivity, by positivity, abs_pos.mpr hv,
    by rw [sq_abs]; exact h1, by rw [sq_abs]; exact h2, ?_⟩
  apply ne_of_lt
  rw [abs_lt]
  constructor <;> linarith [mul_pos ha hc,mul_pos hb hd]


lemma composite_many {m : ℕ} (hm : 1 < m) (hs : Split m) (ht : Pass m)
    (hc : ¬m.Prime) (hn : ¬ ∃ u : ℤ, (m : ℤ) = u^2) : Many m := by
  have hp := Nat.minFac_prime hm.ne'
  have hle := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  have hsp := ht m.minFac hp (Nat.minFac_dvd m) hle
  obtain ⟨k,hk⟩ := Nat.minFac_dvd m
  have hk1 : 1 < k := by
    have := hp.two_le
    by_contra hh
    interval_cases k <;> nlinarith
  have hkm : k < m := by nlinarith [hp.two_le]
  have hsk : Split k := split_cancel (hk ▸ hs : Split (m.minFac*k)) hsp
  have htk : Pass k := fun q hq hd hq2 =>
    ht q hq (hd.trans ⟨m.minFac, hk.trans (mul_comm ..)⟩) (hq2.trans hkm.le)
  have odd : m % 2 = 1 := by unfold Split at hs; omega
  rw [hk]
  exact many_of_product (by rw [← hk]; exact odd)
    (prime_norm hp hsp) (sifted_norm hk1 hsk htk) (by rw [← hk]; exact hn)


lemma scale_many {d r : ℕ} (hd : 0 < d) (hr : Many r) : Many (d^2*r) := by
  obtain ⟨a,b,c,e,ha,hb,hc,he,h1,h2,hne⟩ := hr
  refine ⟨d*a,d*b,d*c,d*e, by positivity, by positivity, by positivity,
    by positivity, ?_, ?_, ?_⟩
  · push_cast; rw [h1]; ring
  · push_cast; rw [h2]; ring
  · exact fun h => hne (mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) h)

lemma square_pair {p m : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ m)
    {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (he : (m : ℤ) = a^2+2*b^2)
    (hne : ¬ (p:ℤ) ∣ a) :
    ∃ c d : ℤ, 0 < c ∧ 0 < d ∧ ((m^2:ℕ) : ℤ) = c^2+2*d^2 ∧ ¬ (p:ℤ) ∣ c := by
  have hnp : ¬ (p : ℤ) ∣ a^2-2*b^2 := by
    intro h
    have hsum : (p : ℤ) ∣ 2*a^2 := by
      rw [show 2*a^2 = (m:ℤ)+(a^2-2*b^2) by rw [he]; ring]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hd) h
    have hp' := Nat.prime_iff_prime_int.mp hp
    rcases hp'.dvd_or_dvd hsum with htwo | hs
    · have : p ∣ 2 := by exact_mod_cast htwo
      have := Nat.le_of_dvd (by decide : 0 < 2) this
      have := hp.two_le
      omega
    · exact hne (hp'.dvd_of_dvd_pow hs)
  refine ⟨|a^2-2*b^2|,2*a*b,abs_pos.mpr (fun h => hnp (by rw [h]; simp)),
    by positivity, ?_, ?_⟩
  · rw [sq_abs,Nat.cast_pow,he]
    ring
  · rw [← Int.natCast_natAbs, Int.dvd_natAbs]; exact hnp


lemma prime_square_pair {p : ℕ} (hp : p.Prime) (hs : Split p) :
    ∃ c d : ℤ, 0 < c ∧ 0 < d ∧ ((p^2:ℕ) : ℤ) = c^2+2*d^2 ∧ ¬ (p:ℤ) ∣ c := by
  obtain ⟨a,b,ha,hb,he⟩ := prime_norm hp hs
  have h2 : p ≠ 2 := by unfold Split at hs; omega
  apply square_pair hp h2 dvd_rfl ha hb he
  intro h
  have := Int.le_of_dvd ha h
  nlinarith [sq_pos_of_pos hb]

lemma product_square_many {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : Split p) (ht : Split q) : Many ((p*q)^2) := by
  obtain ⟨a,b,ha,hb,he,hn⟩ := prime_square_pair hp hs
  have pp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have qp : (0 : ℤ) < q := by exact_mod_cast hq.pos
  by_cases h : p = q
  · subst q
    have h2 : p ≠ 2 := by unfold Split at hs; omega
    obtain ⟨c,d,hc,hd,hf,hne⟩ :=
      square_pair hp h2 (dvd_pow_self p (by decide : 2 ≠ 0)) ha hb he hn
    rw [← sq]
    refine ⟨c,d,p*a,p*b,hc,hd,by positivity,by positivity,hf,?_,?_⟩
    · rw [Nat.cast_pow,he]
      have aux : (p:ℤ)^2 = a^2 + 2*b^2 := by simpa using he
      linear_combination -(a^2+2*b^2) * aux
    · exact fun e => hne ⟨a,e⟩
  · obtain ⟨c,d,hc,hd,hf,_⟩ := prime_square_pair hq ht
    refine ⟨q*a,q*b,p*c,p*d,by positivity,by positivity,by positivity,by positivity,
      ?_,?_,?_⟩
    · rw [mul_pow,Nat.cast_mul,he,Nat.cast_pow]; ring
    · rw [mul_pow,Nat.cast_mul,hf,Nat.cast_pow]; ring
    · intro e
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd
        (show (p:ℤ) ∣ (q:ℤ)*a from ⟨c,e⟩) with h1|h2
      · exact h ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp h1))
      · exact hn h2


lemma many_if_not_prime_or_prime_sq {m : ℕ} (hm : 1 < m) (hs : Split m) (ht : Pass m)
    (hc : ¬m.Prime) (hn : ¬ ∃ p : ℕ, p.Prime ∧ m = p^2) : Many m := by
  by_cases hsq : ∃ u : ℤ, (m : ℤ) = u^2
  · obtain ⟨u,hu⟩ := hsq
    let t := u.natAbs
    have et : m = t^2 := by
      zify
      rw [hu,Int.natCast_natAbs,sq_abs]
    have t1 : 1 < t := by
      by_contra h
      interval_cases t <;> omega
    obtain ⟨p,hp,k,ek⟩ := Nat.exists_prime_and_dvd t1.ne'
    have hk : k ≠ 1 := by
      intro e
      apply hn
      exact ⟨p,hp,by rw [et,ek,e,mul_one]⟩
    obtain ⟨q,hq,d,ed⟩ := Nat.exists_prime_and_dvd hk
    have ef : t = d*(p*q) := by rw [ek,ed]; ring
    have dd : 0 < d := Nat.pos_of_ne_zero (by intro e; rw [e,zero_mul] at ef; omega)
    have st (r : ℕ) (hr : r.Prime) (hd : r ∣ t) : Split r := by
      rw [et] at ht
      exact ht r hr (hd.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
        (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hd) 2)
    have sp := st p hp ⟨k,ek⟩
    have sq' := st q hq ⟨p*d,by rw [ef]; ring⟩
    rw [et,ef,mul_pow]
    exact scale_many dd (product_square_many hp hq sp sq')
  · exact composite_many hm hs ht hc hsq

lemma two_at_shift {n : ℕ} {x : ℤ} {m : ℕ} (hx : x ≠ 0) (he : shift n x = m)
    (hh : Many m) : ∃ t v, Represents n t ∧ Represents n v ∧ t ≠ v := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h1,h2,hne⟩ := hh
  obtain ⟨t,ht,_,et⟩ := of_pair hx ha hb (he.trans h1)
  obtain ⟨v,hv,_,ev⟩ := of_pair hx hc hd (he.trans h2)
  exact ⟨t,v,ht,hv,fun h => hne (by rw [← et,← ev,h])⟩



theorem unique_shift_core {n : ℕ} (hu : ∃! t, Represents n t) :
    (∃! x, Usable n x) ∧
    ∀ x : ℤ, x ≠ 0 → ∀ d r : ℕ, 0 < d → 1 < r →
      shift n x = ((d^2*r : ℕ):ℤ) → Pass r → r.Prime ∨ ∃ p : ℕ, p.Prime ∧ r = p^2 := by
  obtain ⟨t,ht,uniq⟩ := hu
  constructor
  · refine ⟨t.1,shift_iff.mp ⟨t,ht,rfl⟩,?_⟩
    intro x hx
    obtain ⟨v,hv,ev⟩ := shift_iff.mpr hx
    rw [← ev,uniq v hv]
  · intro x hx d r hd hr he hp
    by_contra! h
    have hs : Split r := by
      have h8 := shift_mod n x
      rw [he] at h8
      exact Or.inl (core_mod (m := d^2*r) (by omega) rfl)
    have hmany := many_if_not_prime_or_prime_sq hr hs hp h.1 (by simpa using h.2)
    obtain ⟨u,v,hu,hv,ne⟩ := two_at_shift hx he (scale_many hd hmany)
    exact ne ((uniq u hu).trans (uniq v hv).symm)

end A270706

namespace A270706
open Finset

lemma progression_card (X M a : ℕ) (hM : 0 < M) :
    ((range X).filter fun i => i ≡ a [MOD M]).card =
      X/M + if a%M < X%M then 1 else 0 := by
  have ha := Nat.mod_lt a hM
  have hx := Nat.mod_lt X hM
  have hd := Nat.div_add_mod X M
  have ax := Nat.zero_le (a%M)
  have xx := Nat.zero_le (X%M)
  symm
  refine (card_range _).symm.trans ?_
  apply card_bij (fun j _ => M*j+a%M)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_filter,mem_range]
    refine ⟨?_,Nat.ModEq.modulus_mul_add.trans (Nat.mod_modEq a M)⟩
    split at hj
    · nlinarith [Nat.mul_le_mul_left M (show j ≤ X/M by omega)]
    · nlinarith [Nat.mul_le_mul_left M (show j+1 ≤ X/M by omega)]
  · intro j _ k _ e
    exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_right_cancel e)
  · intro i hi
    rw [mem_filter,mem_range] at hi
    have hi' : i%M = a%M := hi.2
    have ei : M*(i/M)+a%M = i := by rw [← hi', Nat.div_add_mod]
    refine ⟨i/M,mem_range.mpr ?_,ei⟩
    have lt := hi.1
    split
    · by_contra! h
      nlinarith [Nat.mul_le_mul_left M h]
    · by_contra! h
      nlinarith [Nat.mul_le_mul_left M (show X/M ≤ i/M by omega)]


def admissible (s : Finset ℕ) : Prop := ∀ p ∈ s, p.Prime ∧ 5 ≤ p

def Avoids (n : ℕ) (s : Finset ℕ) (i : ℕ) : Prop :=
  ∀ p ∈ s, ¬ (p : ℤ) ∣ shift n (i+1)

open scoped Classical in
noncomputable def survivors (n X : ℕ) (s : Finset ℕ) (M a : ℕ) : Finset ℕ :=
  (range X).filter fun i => i ≡ a [MOD M] ∧ Avoids n s i

lemma mem_survivors {n X M a i : ℕ} {s : Finset ℕ} :
    i ∈ survivors n X s M a ↔ i < X ∧ i ≡ a [MOD M] ∧ Avoids n s i := by
  classical
  simp [survivors]

lemma empty_estimate (n X M a : ℕ) (hM : 0 < M) :
    |((survivors n X ∅ M a).card : ℝ) - (X:ℝ)/M| ≤ 1 := by
  have e : survivors n X ∅ M a = (range X).filter fun i => i ≡ a [MOD M] := by
    ext i
    simp [mem_survivors,Avoids]
  rw [e, progression_card X M a hM]
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  have hm : (M:ℝ)*(X/M:ℕ)+(X%M:ℕ)=X := by exact_mod_cast Nat.div_add_mod X M
  have hx : ((X%M:ℕ):ℝ) < M := by exact_mod_cast Nat.mod_lt X hM
  have h0 : (0:ℝ) ≤ (X%M:ℕ) := by positivity
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> field_simp <;> linarith


def rootsAt (n p : ℕ) : Finset ℕ :=
  (range p).filter fun i => (p:ℤ) ∣ shift n (i+1)

lemma same_residue {n p i j : ℕ} (e : i ≡ j [MOD p]) :
    (p:ℤ) ∣ shift n (i+1) ↔ (p:ℤ) ∣ shift n (j+1) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold shift
  push_cast
  rw [(ZMod.natCast_eq_natCast_iff i j p).mpr e]

lemma roots_bound {n p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : (rootsAt n p).card ≤ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) := Polynomial.C (8*(n : ZMod p)+1) -
    Polynomial.C 4 * (Polynomial.X^3 * (Polynomial.X + Polynomial.C 1))
  have evalf (t : ZMod p) : f.eval t = 8*(n : ZMod p)+1-4*t^3*(t+1) := by
    simp [f,mul_assoc]
  have hf : f ≠ 0 := by
    intro e
    have h0 := evalf 0
    have h1 := evalf 1
    rw [e,Polynomial.eval_zero] at h0 h1
    have h8 : ((8:ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination h1 - h0
    have hd := (ZMod.natCast_eq_zero_iff 8 p).mp h8
    have h2 := hp.dvd_of_dvd_pow (show p ∣ 2^3 from hd)
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have deg : f.natDegree ≤ 4 := by
    unfold f
    refine (Polynomial.natDegree_sub_le ..).trans (max_le (by rw [Polynomial.natDegree_C]; decide) ?_)
    refine (Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_X_add_C]
  refine le_trans ?_ (f.roots.toFinset_card_le.trans (f.card_roots'.trans deg))
  apply card_le_card_of_injOn (fun i : ℕ => (i : ZMod p)+1)
  · intro i hi
    obtain ⟨_,h⟩ := mem_filter.mp hi
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    unfold shift at h
    push_cast at h
    change _ ∈ f.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf, Polynomial.IsRoot, evalf]
    exact h
  · intro i hi j hj eq
    have h := (ZMod.natCast_eq_natCast_iff i j p).mp (add_right_cancel eq)
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h


lemma crt_iff {M p i a j : ℕ} (hc : M.Coprime p) :
    i ≡ (Nat.chineseRemainder hc a j).val [MOD M*p] ↔
      i ≡ a [MOD M] ∧ i ≡ j [MOD p] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  obtain ⟨e,f⟩ := (Nat.chineseRemainder hc a j).property
  exact ⟨fun h => ⟨h.1.trans e,h.2.trans f⟩,fun h => ⟨h.1.trans e.symm,h.2.trans f.symm⟩⟩

lemma survivor_partition {M p : ℕ} (hc : M.Coprime p) (hp : 0 < p)
    (n X a : ℕ) (s : Finset ℕ) :
    (survivors n X (insert p s) M a).card +
    ∑ j ∈ rootsAt n p, (survivors n X s (M*p) (Nat.chineseRemainder hc a j).val).card =
      (survivors n X s M a).card := by
  let W := survivors n X s M a
  let V := fun j => survivors n X s (M*p) (Nat.chineseRemainder hc a j).val
  have memV (i j : ℕ) : i ∈ V j ↔ i ∈ W ∧ i ≡ j [MOD p] := by
    simp only [V,W,mem_survivors,crt_iff]
    tauto
  have memR (j : ℕ) (hj : j ∈ rootsAt n p) : j < p :=
    mem_range.mp (mem_filter.mp hj).1
  have hdis : (↑(rootsAt n p) : Set ℕ).PairwiseDisjoint V := by
    intro j hj k hk ne
    refine Finset.disjoint_left.mpr fun i hij hik => ne ?_
    have h := ((memV i j).mp hij).2.symm.trans ((memV i k).mp hik).2
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt (memR j hj),Nat.mod_eq_of_lt (memR k hk)] at h
  have hv : (rootsAt n p).biUnion V =
      W.filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    ext i
    rw [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨j,hj,hv⟩
      obtain ⟨h1,h2⟩ := (memV i j).mp hv
      exact ⟨h1,(same_residue h2).mpr (mem_filter.mp hj).2⟩
    · rintro ⟨hi,hd⟩
      exact ⟨i%p,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hp),
        (same_residue (Nat.mod_modEq i p)).mpr hd⟩,(memV i (i%p)).mpr
        ⟨hi,(Nat.mod_modEq i p).symm⟩⟩
  have hw : survivors n X (insert p s) M a =
      W.filter (fun i : ℕ => ¬ (p:ℤ) ∣ shift n (i+1)) := by
    ext i
    simp only [W,mem_filter,mem_survivors,Avoids,Finset.forall_mem_insert]
    tauto
  rw [hw, ← card_biUnion hdis,hv,add_comm]
  exact card_filter_add_card_filter_not _ 


noncomputable def density (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s, (1 - ((rootsAt n p).card : ℝ)/p)

lemma sieve_estimate (n X : ℕ) (s : Finset ℕ) (hs : admissible s)
    (M a : ℕ) (hM : 0 < M) (hc : ∀ p ∈ s, M.Coprime p) :
    |((survivors n X s M a).card : ℝ) - (X:ℝ)/M * density n s| ≤ 5^s.card := by
  induction s using Finset.induction_on generalizing M a with
  | empty => simpa [density] using empty_estimate n X M a hM
  | @insert p s hps ih =>
    obtain ⟨hp,hp5⟩ := hs p (mem_insert_self ..)
    have hco := hc p (mem_insert_self ..)
    have hss : admissible s := fun q hq => hs q (mem_insert_of_mem hq)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (hss q hq).1).mpr (by rintro rfl; contradiction)⟩
    let V := fun j => survivors n X s (M*p) (Nat.chineseRemainder hco a j).val
    let e := fun j => ((V j).card : ℝ) - (X:ℝ)/(M*p:ℕ) * density n s
    have he : |∑ j ∈ rootsAt n p, e j| ≤ 4*5^s.card := by
      refine (abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _j ∈ rootsAt n p, (5 : ℝ)^s.card :=
          sum_le_sum fun j _ => ih hss _ _ (Nat.mul_pos hM hp.pos) hcp
        _ = ((rootsAt n p).card : ℝ)*5^s.card := by rw [sum_const,nsmul_eq_mul]
        _ ≤ 4*5^s.card := mul_le_mul_of_nonneg_right
          (by exact_mod_cast roots_bound hp hp5) (by positivity)
    have eq : ((survivors n X (insert p s) M a).card : ℝ) +
        ∑ j ∈ rootsAt n p, ((V j).card : ℝ) = (survivors n X s M a).card := by
      exact_mod_cast survivor_partition hco hp.pos n X a s
    have hd : density n (insert p s) =
        (1-((rootsAt n p).card:ℝ)/p)*density n s := prod_insert hps
    have e1 := ih hss M a hM hcc
    rw [card_insert_of_notMem hps,pow_succ,hd]
    rw [show ((survivors n X (insert p s) M a).card : ℝ) -
        (X:ℝ)/M*((1-((rootsAt n p).card:ℝ)/p)*density n s) =
        (((survivors n X s M a).card : ℝ) - (X:ℝ)/M*density n s)
          - ∑ j ∈ rootsAt n p, e j by
      unfold e
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←eq,Nat.cast_mul,←div_div]
      ring]
    exact (abs_sub ..).trans (by linarith)

end A270706

namespace A270706

open OMA.S_oeis_a270706 Finset

lemma split_mul {r s : ℕ} (hr : Split r) (hs : Split s) : Split (r*s) := by
  unfold Split at *
  rw [Nat.mul_mod]
  rcases hr with h1|h1 <;> rcases hs with h2|h2 <;> rw [h1,h2] <;> decide

lemma split_of_primes {m : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → Split p) : Split m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · exact Or.inl (by rw [he])
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd he
    have sp := h p hp hd
    obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := by by_contra! hle; rw [show k = 0 by omega, mul_zero] at hk; omega
    have hlt : k < m := by rw [hk]; exact lt_mul_of_one_lt_left hk0 hp.one_lt
    rw [hk]
    exact split_mul sp (ih k hlt hk0 (fun q hq hd =>
      h q hq (hd.trans ⟨p,hk.trans (mul_comm ..)⟩)))

def Inert (p : ℕ) : Prop := p.Prime ∧ (p%8 = 5 ∨ p%8 = 7)

lemma inert_of_dvd {p m : ℕ} (hm : m%8 = 1) (hp : p.Prime) (hd : p ∣ m)
    (hs : ¬Split p) : Inert p := by
  have ho : p%2 ≠ 0 := by
    intro e
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero e).trans hd)
    omega
  unfold Split at hs
  exact ⟨hp,by omega⟩


lemma inert_pair {m : ℕ} (hm : m%8 = 1) (hn : ¬ ∃ u : ℕ, m = u^2)
    (hf : ¬PositiveNorm m) :
    ∃ p q, Inert p ∧ Inert q ∧ p ≠ q ∧ p*q ∣ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm1 : 1 < m := by
      have : m ≠ 1 := fun h => hn ⟨1,h⟩
      omega
    have ht : ¬ Pass m := fun ht => hf (sifted_norm hm1 (Or.inl hm) ht)
    unfold Pass at ht
    push Not at ht
    obtain ⟨p,hp,hd,_,hs⟩ := ht
    have ip := inert_of_dvd hm hp hd hs
    obtain ⟨k,hk⟩ := hd
    by_cases hpk : p ∣ k
    · obtain ⟨r,hr⟩ := hpk
      have em : m = p^2*r := by rw [hk,hr]; ring
      have hr0 : 0 < r := by
        by_contra! he
        rw [show r = 0 by omega, mul_zero] at em
        omega
      have hlt : r < m := by
        rw [em]; exact lt_mul_of_one_lt_left hr0 (one_lt_pow₀ hp.one_lt (by decide))
      have ns : ¬ ∃ u : ℕ, r = u^2 := by
        rintro ⟨u,hu⟩
        exact hn ⟨p*u,by rw [em,hu,mul_pow]⟩
      have nf : ¬ PositiveNorm r := fun h => hf (em.symm ▸ scale_norm hp.pos h)
      obtain ⟨a,b,ha,hb,ne,hd⟩ := ih r hlt (core_mod hm em) ns nf
      exact ⟨a,b,ha,hb,ne,hd.trans ⟨p^2,em.trans (mul_comm ..)⟩⟩
    · have hk0 : 0 < k := by
        by_contra! he
        rw [show k = 0 by omega,mul_zero] at hk
        omega
      have ht : ¬ ∀ q : ℕ, q.Prime → q ∣ k → Split q := by
        intro h
        apply hs
        exact split_cancel (r := k) (by rw [mul_comm,←hk]; exact Or.inl hm)
          (split_of_primes hk0 h)
      push Not at ht
      obtain ⟨q,hq,hd,hsq⟩ := ht
      exact ⟨p,q,ip,inert_of_dvd hm hq (hd.trans ⟨p,hk.trans (mul_comm ..)⟩) hsq,
        fun h => hpk (h.symm ▸ hd),by rw [hk]; exact mul_dvd_mul_left p hd⟩

lemma choose_progression (n : ℕ) : ∃ a : ℕ, ∀ i : ℕ, i ≡ a [MOD 5] →
    let z := (shift n (i+1) : ZMod 5)
    z ≠ 0 ∧ ∀ u : ZMod 5, z ≠ u^2 := by
  have tab : ∀ v : ZMod 5, ∃ a : ZMod 5,
      let z := 8*v+1-4*(a+1)^3*(a+1+1)
      z ≠ 0 ∧ ∀ u : ZMod 5, z ≠ u^2 := by decide
  obtain ⟨a,ha⟩ := tab n
  refine ⟨a.val,fun i hi => ?_⟩
  have e := (ZMod.natCast_eq_natCast_iff i a.val 5).mpr hi
  rw [ZMod.natCast_zmod_val] at e
  dsimp only [shift]
  push_cast
  rw [e]
  exact ha


lemma positive_window {n X i : ℕ} (hX : X^4 < n) (hi : i < X) :
    1 < shift n (i+1) := by
  have h : ((i:ℤ)+1)^4 < n := by
    exact_mod_cast (Nat.pow_le_pow_left hi 4).trans_lt hX
  have h' : ((i:ℤ)+1)^3 * i ≥ 0 := by positivity
  unfold shift
  nlinarith

def DoubleRep (n : ℕ) : Prop := ∃ t v, Represents n t ∧ Represents n v ∧ t ≠ v

def PairAt (n B i : ℕ) : Prop :=
  ∃ p q, Inert p ∧ Inert q ∧ B < p ∧ B < q ∧ p ≠ q ∧
    ((p:ℤ)*q) ∣ shift n (i+1)

def small (B : ℕ) : Finset ℕ :=
  (range (B+1)).filter fun p => p.Prime ∧ (p%8=5 ∨ p%8=7) ∧ 5 < p

lemma small_spec {p B : ℕ} : p ∈ small B ↔ p ≤ B ∧ Inert p ∧ 5 < p := by
  simp [small,Inert,and_assoc]

lemma outside {B n i : ℕ} (ha : Avoids n (small B) i)
    (hz : (shift n (i+1) : ZMod 5) ≠ 0)
    {p : ℕ} (hi : Inert p) (hd : (p:ℤ) ∣ shift n (i+1)) : B < p := by
  have hp : 5 ≤ p := by obtain ⟨_,h⟩ := hi; omega
  have ne : p ≠ 5 := by
    intro h
    subst p
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  exact lt_of_not_ge (fun h => ha p (small_spec.mpr ⟨h,hi,by omega⟩) hd)

lemma pair_or_rep {n B i : ℕ} (hm : 1 < shift n (i+1)) (ha : Avoids n (small B) i)
    (hz : (shift n (i+1) : ZMod 5) ≠ 0)
    (hns : ∀ u : ZMod 5, (shift n (i+1) : ZMod 5) ≠ u^2) :
    PairAt n B i ∨ ∃ t, Represents n t ∧ t.1 = i+1 := by
  let m := (shift n (i+1)).toNat
  have em : shift n (i+1) = m := by dsimp [m]; omega
  by_cases hf : PositiveNorm m
  · exact Or.inr (from_norm (by omega) em hf)
  have hn : ¬ ∃ u : ℕ, m = u^2 := by
    rintro ⟨u,hu⟩
    apply hns u
    rw [em,hu]; push_cast; rfl
  have h8 := shift_mod n (i+1)
  obtain ⟨p,q,hp,hq,ne,hd⟩ := inert_pair (m := m) (by omega) hn hf
  have hd' : ((p:ℤ)*q) ∣ shift n (i+1) := by rw [em]; exact_mod_cast hd
  exact Or.inl ⟨p,q,hp,hq,outside ha hz hp (dvd_of_mul_right_dvd hd'),
    outside ha hz hq (dvd_of_mul_left_dvd hd'),ne,hd'⟩


open scoped Classical in
noncomputable def pairIndices (n B X : ℕ) := (range X).filter (PairAt n B)

lemma small_admissible (B : ℕ) : admissible (small B) := by
  intro p hp
  obtain ⟨_,h,hp⟩ := small_spec.mp hp
  exact ⟨h.1,hp.le⟩

theorem failure_lower_bound {n X : ℕ} (B : ℕ) (hX : X^4 < n) (hf : ¬DoubleRep n) :
    (X : ℝ)/5 * density n (small B) - 5^(small B).card - 1 ≤
      (pairIndices n B X).card := by
  classical
  obtain ⟨a,ha⟩ := choose_progression n
  have hcop : ∀ p ∈ small B, Nat.Coprime 5 p := by
    intro p hp
    obtain ⟨_,h,h5⟩ := small_spec.mp hp
    exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne
  have he := sieve_estimate n X _ (small_admissible B) 5 a (by decide) hcop
  let S := survivors n X (small B) 5 a
  let T := S.filter (fun i => ¬PairAt n B i)
  have good (i : ℕ) (hi : i ∈ T) : ∃ t, Represents n t ∧ t.1 = i+1 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3⟩ := mem_survivors.mp hs
    obtain ⟨hz,hu⟩ := ha i h2
    exact (pair_or_rep (positive_window hX h1) h3 hz hu).resolve_left hn
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  have hc : S.card ≤ (pairIndices n B X).card + 1 := by
    rw [← card_filter_add_card_filter_not (s := S) (PairAt n B)]
    refine Nat.add_le_add (card_le_card ?_) ht
    intro i hi
    obtain ⟨hs,hp⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (mem_survivors.mp hs).1,hp⟩
  have hc' : (S.card : ℝ) ≤ (pairIndices n B X).card + (1:ℝ) := by exact_mod_cast hc
  norm_num only [Nat.cast_ofNat] at he
  dsimp [S] at hc'
  linarith [(abs_le.mp he).1]

end A270706

namespace A270706

open Real Finset

lemma prod_dvd_factorial {s : Finset ℕ} (B : ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p^(B/p)) ∣ B.factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self ..)
    have hq : ∀ q ∈ s, q.Prime := fun q h => hs q (mem_insert_of_mem h)
    rw [prod_insert hps]
    have hc : (p^(B/p)).Coprime (∏ q ∈ s, q^(B/q)) := by
      apply Nat.Coprime.prod_right
      intro q h
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hq q h)).mpr (by
        intro e; exact hps (e.symm ▸ h)))
    refine hc.mul_dvd_of_dvd_of_dvd ?_ (ih hq)
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le B p))
    rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
      Nat.factorization_factorial_mul hp]
    omega

lemma sum_prime_logs {s : Finset ℕ} {B : ℕ} (hB : 1 ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ B) :
    (∑ p ∈ s, log p / p) ≤ 2*log B := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hle := (Nat.le_of_dvd (Nat.factorial_pos B)
    (prod_dvd_factorial B (s := s) (fun p h => (hs p h).1))).trans (Nat.factorial_le_pow B)
  have he : (∏ p ∈ s, (p:ℝ)^(B/p)) ≤ (B:ℝ)^B := by exact_mod_cast hle
  have hpos (p : ℕ) (h : p ∈ s) : 0 < (p:ℝ)^(B/p) := by
    have := (hs p h).1.pos
    positivity
  have hh := Real.log_le_log (prod_pos hpos) he
  rw [Real.log_prod (fun p h => (hpos p h).ne'),Real.log_pow] at hh
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, 2*log ((p:ℝ)^(B/p)) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hpB⟩ := hs p h
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hp0 : (0:ℝ) < p := by linarith
      have hl : B ≤ 2*(B/p)*p := by
        have h1 := Nat.mod_lt B hp.pos
        have h2 := Nat.div_add_mod B p
        have h3 : 1 ≤ B/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)
        nlinarith
      have hl' : (B:ℝ) / p ≤ 2*(B/p:ℕ) := by
        rw [div_le_iff₀ hp0]
        exact_mod_cast hl
      rw [Real.log_pow]
      convert mul_le_mul_of_nonneg_right hl' (Real.log_nonneg hp') using 1 <;> ring
    _ ≤ _ := by rw [← mul_sum]; linarith


noncomputable def weight (B : ℕ) (s : Finset ℕ) : ℝ :=
  1 + log B + ∑ p ∈ s, log p/p

def Window (B : ℕ) (s : Finset ℕ) : Prop :=
  7 ≤ B ∧ ∀ p ∈ s, p.Prime ∧ 7 ≤ p ∧ p ≤ B

lemma log_large {p : ℕ} (hp : 7 ≤ p) : 1 ≤ log p := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.le_log_iff_exp_le (by linarith : (0:ℝ) < p)]
  linarith [Real.exp_one_lt_three]

lemma weight_bounds {B : ℕ} {s : Finset ℕ} (hw : Window B s) :
    1 + log B ≤ weight B s ∧ weight B s ≤ 4*log B := by
  unfold weight
  have hb := hw.1
  constructor
  · refine le_add_of_nonneg_right (sum_nonneg fun p h => ?_)
    apply div_nonneg _ (by positivity)
    exact (by linarith [log_large (hw.2 p h).2.1])
  · have h := sum_prime_logs (B := B) (s := s) (by omega)
      (fun p h => ⟨(hw.2 p h).1,(hw.2 p h).2.2⟩)
    linarith [log_large hb]

lemma weight_step {B p : ℕ} {s : Finset ℕ} (hw : Window B (insert p s))
    (hs : Window p s) (hne : p ∉ s) :
    weight p s * (1+1/(4*(p:ℝ))) ≤ weight B (insert p s) := by
  have hp := hs.1
  have hp' : (0:ℝ) < p := by positivity
  have h := Real.log_le_log hp' (show (p:ℝ) ≤ B by
    exact_mod_cast (hw.2 p (mem_insert_self ..)).2.2)
  have he : weight p s * (1/(4*(p:ℝ))) ≤ log p/p := by
    field_simp
    linarith [(weight_bounds hs).2]
  rw [mul_add,mul_one]
  unfold weight at *
  rw [sum_insert hne]
  linarith


noncomputable def err (W L : ℝ) : ℝ := 4*(256*W/L)^128

lemma err_nonneg (W L : ℝ) : 0 ≤ err W L := by
  unfold err
  positivity

lemma err_base {W N : ℝ} (hw : 1 ≤ W) (hn : 1 ≤ N) :
    1 ≤ N * err W (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(128:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (128:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/128)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have h : 1 ≤ t * (256*W/(1+log N)) := by
    rw [← mul_div_assoc,le_div_iff₀ hl']
    nlinarith
  have h1 := one_le_pow₀ h (n := 128)
  rw [mul_pow,show t^128=N from ht] at h1
  unfold err
  linarith

lemma err_step {w W p L : ℝ} (hw : 0 ≤ w) (hp : 7 ≤ p) (hL : 0 < L)
    (h : w*(1+1/(4*p)) ≤ W) :
    (1+32/p)*err w L ≤ err W L := by
  have hp0 : 0 < p := by linarith
  have hb : 1 + 32/p ≤ (1+1/(4*p))^128 := by
    have h1 := one_add_mul_le_pow (a := 1/(4*p)) (by
      have : (0:ℝ) < 1/(4*p) := by positivity
      linarith) 128
    rw [show (↑(128:ℕ):ℝ) * (1/(4*p)) = 32/p by push_cast; ring] at h1
    exact h1
  calc
    _ ≤ (1+1/(4*p))^128*err w L := mul_le_mul_of_nonneg_right hb (err_nonneg ..)
    _ = 4*((1+1/(4*p))*(256*w/L))^128 := by unfold err; rw [mul_pow,mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hL.le


lemma err_shift {w L d : ℝ} (hd : 0 ≤ d) (hL : 256*d < L) :
    err w (L-d) ≤ 2*err w L := by
  have hL0 : 0 < L := by linarith
  have hld : 0 < L-d := by linarith
  have hh : 1 ≤ 2*((L-d)/L)^128 := by
    have h0 : d/L < 1/256 := by rw [div_lt_iff₀ hL0]; linarith
    have h1 := one_add_mul_le_pow (a := -(d/L)) (by linarith) 128
    rw [show (L-d)/L = 1 + -(d/L) by field_simp; ring]
    norm_num only [Nat.cast_ofNat] at h1
    linarith
  refine le_trans (le_mul_of_one_le_left (err_nonneg ..) hh) ?_
  rw [mul_assoc]
  apply le_of_eq
  unfold err
  rw [mul_left_comm (((L-d)/L)^128),← mul_pow,
    show (L-d)/L * (256*w/(L-d)) = 256*w/L by field_simp]

lemma error_factor {p t f F : ℝ} (hp : 7 ≤ p) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hf : 0 ≤ f) (hF : (1+32/p)*f ≤ F) :
    (1+2*t)*f ≤ (1-t)*F ∧ (4 ≤ F → 1+f ≤ (1-t)*(1+F)) := by
  have ht7 : 7*t ≤ 4 := by nlinarith
  have ht1 : 0 < 1-t := by linarith
  have hp0 : 0 < p := by linarith
  have h : 1+2*t ≤ (1-t)*(1+32/p) := by
    field_simp
    linarith
  have h1 := (mul_le_mul_of_nonneg_right h hf).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF ht1.le :
      (1-t)*(1+32/p)*f ≤ (1-t)*F)
  refine ⟨h1,fun h4 => ?_⟩
  by_cases hh : 1 ≤ 2*f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h4 ht1.le]


lemma density_pos {s : Finset ℕ} (hs : admissible s) (n : ℕ) :
    0 < density n s := by
  apply prod_pos
  intro p h
  obtain ⟨hp,h5⟩ := hs p h
  rw [sub_pos, div_lt_one (by positivity : (0:ℝ)<p)]
  exact_mod_cast lt_of_le_of_lt (roots_bound hp h5) h5

lemma step_short {a b T t f F : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : 0 ≤ T) (ht : 0 ≤ 1-t) (hF : 4 ≤ F)
    (hb : |b-T| ≤ T*f) (he : 1+f ≤ (1-t)*(1+F)) :
    |a - T*(1-t)| ≤ T*(1-t)*F := by
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hF (mul_nonneg hT ht)
    linarith [mul_nonneg hT ht]
  · linarith [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left he hT]

lemma step_long {a b T p f F : ℝ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hT : 0 ≤ T) (hb : |b-T| ≤ T*f)
    (hg : ∀ i ∈ s, |g i - T/p| ≤ T/p*(2*f))
    (ha : a + ∑ j ∈ s, g j = b)
    (he : (1+2*((s.card:ℝ)/p))*f ≤ (1-(s.card:ℝ)/p)*F) :
    |a - T*(1-(s.card:ℝ)/p)| ≤ T*(1-(s.card:ℝ)/p)*F := by
  have h : |∑ i ∈ s, (g i-T/p)| ≤ (s.card:ℝ)*(T/p*(2*f)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum hg
  have h1 : a - T*(1-(s.card:ℝ)/p) = b-T-∑ i ∈ s, (g i-T/p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← ha]
    ring
  rw [h1]
  refine (abs_sub ..).trans ((add_le_add hb h).trans ?_)
  convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring
end A270706


namespace A270706
open Finset Real

theorem relative_sieve (n X : ℕ) (s : Finset ℕ) (B : ℕ) (hw : Window B s)
    (M a : ℕ) (hM : 0 < M) (hX : M ≤ X) (hc : ∀ p ∈ s, M.Coprime p) :
    |((survivors n X s M a).card : ℝ) - (X:ℝ)/M * density n s| ≤
      (X:ℝ)/M * density n s * err (weight B s) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  induction s using Finset.induction_on_max generalizing B M a with
  | empty =>
    have hh : 1 ≤ weight B ∅ := by linarith [(weight_bounds hw).1,log_large hw.1]
    rw [show density n ∅ = 1 by simp [density],mul_one]
    exact (empty_estimate n X M a hM).trans (err_base hh hn)
  | insert p s hmax ih =>
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hp7,hpb⟩ := hw.2 p (mem_insert_self ..)
    have hs : Window p s := ⟨hp7,fun q h => by
      obtain ⟨hp,hq,_⟩ := hw.2 q (mem_insert_of_mem h)
      exact ⟨hp,hq,(hmax q h).le⟩⟩
    have hco := hc p (mem_insert_self ..)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (hs.2 q hq).1).mpr (hmax q hq).ne'⟩
    let N := (X:ℝ)/M
    let L := 1+log N
    let W := weight B (insert p s)
    let w := weight p s
    let T := N*density n s
    let t := ((rootsAt n p).card:ℝ)/p
    have h7 : (7:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    have htp : t*p ≤ 4 := by
      unfold t
      rw [div_mul_cancel₀ _ hp0.ne']
      exact_mod_cast roots_bound hp (by omega)
    have ht1 : 0 ≤ 1-t := by nlinarith
    have hn0 : 0 < N := by unfold N; linarith
    have hT : 0 ≤ T := by
      refine mul_nonneg hn0.le (density_pos (s := s) ?_ n).le
      intro q hq
      exact ⟨(hs.2 q hq).1,le_trans (by decide) (hs.2 q hq).2.1⟩
    have hl : 0 < L := by unfold L; linarith [Real.log_nonneg (show 1 ≤ N from hn)]
    have hw0 : 0 ≤ w := by unfold w; linarith [(weight_bounds hs).1,log_large hp7]
    have hrel := err_step hw0 h7 hl (weight_step hw hs hne)
    have hfac := error_factor h7 ht htp (err_nonneg ..) hrel
    have hmain : (X:ℝ)/M * density n (insert p s) = T*(1-t) := by
      unfold T t N density
      rw [prod_insert hne]
      ring
    rw [hmain]
    have hprev := ih p hs M a hM hX hcc hn
    by_cases hshort : L ≤ 256*W
    · have hF : 4 ≤ err W L := by
        have h1 : 1 ≤ 256*W/L := (le_div_iff₀ hl).mpr (by linarith)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
      apply step_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco hp.pos n X a s
      omega
    · have hlarge : 256*log p < L := by
        have hb := Real.log_le_log hp0 (show (p:ℝ) ≤ B by exact_mod_cast hpb)
        dsimp [W] at hshort
        linarith [(weight_bounds hw).1]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X s (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine step_long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
      · intro j _
        have hn1 : 1 ≤ (X:ℝ)/(M*p:ℕ) := by
          rw [le_div_iff₀ (by positivity : (0:ℝ)<(M*p:ℕ)),one_mul]
          exact_mod_cast hxl
        have hj := ih p hs (M*p) (Nat.chineseRemainder hco a j).val
          (Nat.mul_pos hM hp.pos) hxl hcp hn1
        have e : (X:ℝ)/(M*p:ℕ)*density n s = T/p := by
          unfold T N; rw [Nat.cast_mul]; ring
        have el : 1+log ((X:ℝ)/(M*p:ℕ)) = L - log p := by
          rw [Nat.cast_mul,← div_div, Real.log_div hn0.ne' hp0.ne']
          exact (add_sub_assoc ..).symm
        rw [e,el] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left
          (err_shift (by linarith [log_large hp7]) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a s



lemma weight_gain {w W p r : ℝ} (hw : 0 ≤ w) (hp : 7 ≤ p) (hr : r ≤ 4)
    (h : w*(1+1/(4*p)) ≤ W) : w^40 ≤ (1-r/p)*W^40 := by
  have hp0 : 0 < p := by linarith
  have hh : 1+10/p ≤ (1+1/(4*p))^40 := by
    have h1 := one_add_mul_le_pow (a := 1/(4*p)) (by
      have : (0:ℝ) < 1/(4*p) := by positivity
      linarith) 40
    rw [show (↑(40:ℕ):ℝ) * (1/(4*p)) = 10/p by push_cast; ring] at h1
    exact h1
  have hh2 : 1 ≤ (1-r/p)*(1+10/p) := by
    field_simp
    nlinarith
  have hpos : 0 ≤ 1-r/p := sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by linarith))
  calc
    _ ≤ (1-r/p)*(1+10/p)*w^40 := le_mul_of_one_le_left (by positivity) hh2
    _ ≤ (1-r/p)*(1+1/(4*p))^40*w^40 := by gcongr
    _ ≤ _ := by
      rw [mul_assoc,←mul_pow,mul_comm _ w]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 40) hpos

lemma weighted_density (n : ℕ) {B : ℕ} {s : Finset ℕ} (hw : Window B s) :
    1 ≤ density n s * (weight B s)^40 := by
  induction s using Finset.induction_on_max generalizing B with
  | empty =>
    rw [show density n ∅ = 1 by simp [density],one_mul]
    exact one_le_pow₀ (by linarith [(weight_bounds hw).1,log_large hw.1])
  | insert p s hmax ih =>
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp,hp7,_⟩ := hw.2 p (mem_insert_self ..)
    have hs : Window p s := ⟨hp7,fun q h => by
      obtain ⟨hq,h7,_⟩ := hw.2 q (mem_insert_of_mem h)
      exact ⟨hq,h7,(hmax q h).le⟩⟩
    have hd := density_pos (s := s) (fun q hq => ⟨(hs.2 q hq).1,
      le_trans (by decide) (hs.2 q hq).2.1⟩) n
    have hh := weight_gain (by linarith [(weight_bounds hs).1,log_large hp7] : 0 ≤ weight p s)
      (by exact_mod_cast hp7 : (7:ℝ) ≤ p)
      (by exact_mod_cast roots_bound hp (by omega) : ((rootsAt n p).card:ℝ) ≤ 4)
      (weight_step hw hs hne)
    apply (ih hs).trans
    unfold density
    rw [prod_insert hne,mul_comm (1-_),mul_assoc]
    exact mul_le_mul_of_nonneg_left hh hd.le


lemma relative_small {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^2048 ≤ N) : err (weight B s) (1+log N) ≤ 1/2 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^2048) h
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have he : 256*weight B s/(1+log N) ≤ 1/2 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(weight_bounds hw).2])
  have hw0 : 0 ≤ weight B s := by linarith [(weight_bounds hw).1]
  have hn : 0 ≤ 1+log N := by linarith
  unfold err
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 128)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma window_small {B : ℕ} (hb : 7 ≤ B) : Window B (small B) := by
  refine ⟨hb,fun q hq => ?_⟩
  obtain ⟨hle,⟨hp,h⟩,h5⟩ := small_spec.mp hq
  exact ⟨hp,by omega,hle⟩

lemma survivors_lower (n a : ℕ) {B X : ℕ} (hb : 7 ≤ B) (hX : 5*B^2048 ≤ X) :
    (X:ℝ) / (10*(4*log B)^40) ≤ (survivors n X (small B) 5 a).card := by
  have hw := window_small hb
  have hc : ∀ p ∈ small B, Nat.Coprime 5 p := by
    intro p hp
    obtain ⟨_,h,h5⟩ := small_spec.mp hp
    exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne
  have hX5 : 5 ≤ X := le_trans (by
    exact le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))) hX
  have h := relative_sieve n X (small B) B hw 5 a (by decide) hX5 hc
  norm_num only [Nat.cast_ofNat] at h
  have hd := density_pos (small_admissible B) n
  have he := relative_small hw (N := (X:ℝ)/5) (by
    rw [le_div_iff₀ (by norm_num),mul_comm]
    exact_mod_cast hX)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (X:ℝ)/5*density n (small B) by positivity)
  have h1 : (X:ℝ)/10 * density n (small B) ≤ (survivors n X (small B) 5 a).card := by
    linarith only [(abs_le.mp (h.trans hm)).1]
  apply le_trans _ h1
  have hl := log_large hb
  have hl0 : 0 < log B := by linarith
  have hw0 : 0 ≤ weight B (small B) := by linarith [(weight_bounds hw).1]
  have h2 := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [← div_div,div_le_iff₀ (by positivity : 0 < (4*log B)^40),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h2


theorem failure_large_pairs {B X n : ℕ} (hb : 7 ≤ B) (hlen : 5*B^2048 ≤ X)
    (hX : X^4 < n) (hf : ¬DoubleRep n) :
    ∃ S : Finset ℕ, (X:ℝ)/(10*(4*log B)^40) ≤ S.card + (1:ℝ) ∧
      ∀ i ∈ S, i < X ∧ Avoids n (small B) i ∧ PairAt n B i ∧
        ¬ (5:ℤ) ∣ shift n (i+1) ∧ ¬ ∃ u : ℤ, shift n (i+1) = u^2 := by
  classical
  obtain ⟨a,ha⟩ := choose_progression n
  let W := survivors n X (small B) 5 a
  let S := W.filter (PairAt n B)
  let T := W.filter (fun i => ¬PairAt n B i)
  have good (i : ℕ) (hi : i ∈ T) :
      ∃ t, OMA.S_oeis_a270706.Represents n t ∧ t.1 = i+1 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2,h3⟩ := mem_survivors.mp hs
    obtain ⟨hz,hu⟩ := ha i h2
    exact (pair_or_rep (positive_window hX h1) h3 hz hu).resolve_left hn
  have ht : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  have hc : W.card ≤ S.card + 1 := by
    have he : S.card + T.card = W.card := card_filter_add_card_filter_not _
    omega
  refine ⟨S,(survivors_lower n a hb hlen).trans (by exact_mod_cast hc),?_⟩
  intro i hi
  obtain ⟨hs,hp⟩ := mem_filter.mp hi
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp hs
  obtain ⟨hz,hu⟩ := ha i h2
  refine ⟨h1,h3,hp,fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd),?_⟩
  rintro ⟨u,he⟩
  exact hu u (by rw [he]; push_cast; rfl)


end A270706

namespace A270706
open OMA.S_oeis_a270706

def AtMostOne (m : ℕ) : Prop :=
  ∀ a b c d : ℤ, 0 < a → 0 < b → 0 < c → 0 < d →
    (m:ℤ) = a^2+2*b^2 → (m:ℤ) = c^2+2*d^2 → a = c ∧ b = d

lemma determinant_zero {a b c d m : ℤ} (hm : 0 < m) (h1 : m = a^2+2*b^2)
    (h2 : m = c^2+2*d^2) (hd : m ∣ a*d-b*c) : a*d-b*c = 0 := by
  have he : (a*c+2*b*d)^2+2*(a*d-b*c)^2 = m^2 := by
    linear_combination -m * h1 - (a^2+2*b^2) * h2
  have h : (a*d-b*c)^2 < m^2 := by
    nlinarith only [he,sq_nonneg (a*c+2*b*d),sq_pos_of_pos hm]
  obtain ⟨k,hk⟩ := hd
  by_cases ek : k = 0
  · simp [hk,ek]
  · have h1 : 1 ≤ k^2 := by have := sq_pos_of_ne_zero ek; omega
    rw [hk,mul_pow] at h
    exact False.elim (h.not_ge (le_mul_of_one_le_right (sq_nonneg m) h1))

lemma prime_power_unique {p k m : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (em : m = p^k) (hm : m ≤ p^2) : AtMostOne m := by
  intro a b c d ha hb hc hd h1 h2'
  have mp : (0:ℤ) < m := by rw [h1]; positivity
  have hmp : (m:ℤ) ≤ (p:ℤ)^2 := by exact_mod_cast hm
  have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
  have ip := Nat.prime_iff_prime_int.mp hp
  have hna : ¬ (p:ℤ) ∣ a := by
    intro h
    nlinarith [Int.le_of_dvd ha h, sq_pos_of_pos hb]
  have hnd : ¬ (p:ℤ) ∣ d := by
    intro h
    nlinarith [Int.le_of_dvd hd h, sq_pos_of_pos hc]
  have hn2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have : p ∣ 2 := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp this)
  have hprod : (p:ℤ)^k ∣ (a*d-b*c)*(a*d+b*c) := by
    refine ⟨d^2-b^2,?_⟩
    rw [←Nat.cast_pow,←em]
    linear_combination -d^2 * h1 + b^2 * h2'
  have he : a*d-b*c = 0 := by
    by_cases hh : (p:ℤ) ∣ a*d+b*c
    · have hn : ¬ (p:ℤ) ∣ a*d-b*c := by
        intro h
        have h' : (p:ℤ) ∣ 2*(a*d) := by
          rw [show 2*(a*d) = (a*d-b*c)+(a*d+b*c) by ring]
          exact dvd_add h hh
        rcases ip.dvd_or_dvd h' with h3|h3
        · exact hn2 h3
        · exact (ip.dvd_or_dvd h3).elim hna hnd
      have hv := ip.pow_dvd_of_dvd_mul_left k hn hprod
      rw [← Nat.cast_pow,←em] at hv
      have hzero := determinant_zero (a := a) (b := b) (c := -c) (d := d)
        mp h1 (by rwa [neg_sq]) (by simpa using hv)
      nlinarith [mul_pos ha hd,mul_pos hb hc]
    · have hv := ip.pow_dvd_of_dvd_mul_right k hh hprod
      rw [←Nat.cast_pow,←em] at hv
      exact determinant_zero mp h1 h2' hv
  have e : (m:ℤ)*(d^2-b^2) = 0 := by
    linear_combination d^2*h1 - b^2*h2' + (a*d+b*c)*he
  have hbd := (mul_eq_zero.mp e).resolve_left mp.ne'
  have ed : b = d := by nlinarith
  subst d
  exact ⟨mul_right_cancel₀ hb.ne' (by nlinarith : a*b=c*b), rfl⟩


def Thin (m : ℕ) : Prop :=
  ∀ d r : ℕ, 0 < d → 1 < r → m = d^2*r → Pass r →
    r.Prime ∨ ∃ p : ℕ, p.Prime ∧ r = p^2

lemma thin_at_most_one {m : ℕ} (h8 : m%8 = 1) (ht : Thin m) : AtMostOne m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a b c d ha hb hc hd h1 h2
    have hm := positiveNorm_gt (m := m) ⟨a,b,ha,hb,h1⟩
    by_cases h : Pass m
    · rcases ht 1 m (by decide) hm (by simp) h with hp|⟨p,hp,he⟩
      · exact prime_power_unique hp (by omega) (pow_one m).symm
          (by nlinarith) a b c d ha hb hc hd h1 h2
      · have hne : p ≠ 2 := by
          intro e
          rw [e] at he
          omega
        exact prime_power_unique hp hne he he.le a b c d ha hb hc hd h1 h2
    unfold Pass at h
    push Not at h
    obtain ⟨p,hp,hpdiv,_,hs⟩ := h
    have hne : p ≠ 2 := by
      intro e
      rw [e] at hpdiv
      have := Nat.mod_eq_zero_of_dvd hpdiv
      omega
    obtain ⟨⟨u,eu⟩,⟨v,ev⟩⟩ := inert_divides_both hp hne hs hpdiv h1
    obtain ⟨⟨w,ew⟩,⟨z,ez⟩⟩ := inert_divides_both hp hne hs hpdiv h2
    have pp : (0:ℤ) < p := by exact_mod_cast hp.pos
    rw [eu] at ha h1
    rw [ev] at hb h1
    rw [ew] at hc h2
    rw [ez] at hd h2
    have hu := pos_of_mul_pos_right ha pp.le
    have hv := pos_of_mul_pos_right hb pp.le
    have hw := pos_of_mul_pos_right hc pp.le
    have hz := pos_of_mul_pos_right hd pp.le
    let r := (u^2+2*v^2).toNat
    have er : (r:ℤ) = u^2+2*v^2 := Int.toNat_of_nonneg (by positivity)
    have em : m = p^2*r := by
      zify
      rw [er,h1]; ring
    have er' : (r:ℤ) = w^2+2*z^2 := by
      apply mul_left_cancel₀ (sq_pos_of_pos pp).ne'
      rw [em] at h2
      push_cast at h2
      linear_combination h2
    have hr := positiveNorm_gt (m := r) ⟨u,v,hu,hv,er⟩
    have hlt : r < m := by
      rw [em]
      exact lt_mul_of_one_lt_left (by omega) (one_lt_pow₀ hp.one_lt (by decide))
    have tr : Thin r := by
      intro s k hsk hk he hpass
      exact ht (p*s) k (Nat.mul_pos hp.pos hsk) hk (by rw [em,he,mul_pow]; ring) hpass
    obtain ⟨e,f⟩ := ih r hlt (core_mod h8 em) tr u v w z hu hv hw hz er er'
    rw [eu,ev,ew,ez,e,f]
    exact ⟨rfl,rfl⟩


lemma formula_of_rep {n : ℕ} {t : ℤ × ℤ × ℤ} (h : Represents n t) :
    shift n t.1 = (2*t.2.2+1)^2 + 2*(2*t.2.1)^2 := by
  obtain ⟨_,_,_,he⟩ := h
  unfold shift
  linear_combination -8*he + 4*t.1^2 * double_T t.1 + 4 * double_T t.2.2

theorem unique_iff {n : ℕ} :
    (∃! t, Represents n t) ↔
      (∃! x, Usable n x) ∧ ∀ x, Usable n x → Thin (shift n x).toNat := by
  constructor
  · intro h
    obtain ⟨e,h1⟩ := unique_shift_core h
    refine ⟨e,?_⟩
    intro x hx d r hd hr he ht
    have := hx.2.1
    exact h1 x hx.1 d r hd hr (by rw [←he];omega) ht
  · rintro ⟨⟨x,hx,huniq⟩,hs⟩
    obtain ⟨t,ht,et⟩ := shift_iff.mpr hx
    refine ⟨t,ht,?_⟩
    intro u hu
    have eu := huniq u.1 (shift_iff.mp ⟨u,hu,rfl⟩)
    have hpos := hx.2.1
    have h8 := shift_mod n x
    have ht' := formula_of_rep ht
    have hu' := formula_of_rep hu
    rw [et] at ht'
    rw [eu] at hu'
    have ht1 := ht.2.1
    have ht2 := ht.2.2.1
    have hu1 := hu.2.1
    have hu2 := hu.2.2.1
    obtain ⟨h1,h2⟩ := thin_at_most_one (by omega) (hs x hx)
      (2*u.2.2+1) (2*u.2.1) (2*t.2.2+1) (2*t.2.1)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [←hu'];omega) (by rw [←ht'];omega)
    exact Prod.ext (eu.trans et.symm) (Prod.ext (by omega) (by omega))

end A270706

namespace A270706
open OMA.S_oeis_a270706

def T (z : ℕ) : ℕ := z*(z+1)/2
def F (x : ℕ) : ℕ := x^2*T x

lemma cast_T (z : ℕ) : (T z : ℤ) = triangular z := by
  unfold T triangular
  push_cast; rfl

lemma twice_T (z : ℕ) : 2*T z = z*(z+1) := by
  zify
  rw [cast_T,double_T]

lemma T_step (z : ℕ) : T (z+1) = T z + z + 1 := by
  nlinarith [twice_T z,twice_T (z+1)]

lemma two_explicit (z y j : ℕ) (hy : 0 < y) :
    DoubleRep (1+9*(T z+y^2)+F j) := by
  let x : ℤ := if j = 0 then -1 else j
  have hx : x ≠ 0 := by unfold x; split <;> omega
  have ex : (F j : ℤ) = x^2*triangular x := by
    unfold x
    split
    · subst j
      decide
    · unfold F; push_cast; rw [cast_T]
  let v := (z:ℤ) - 4*y
  let u := if 0 ≤ v then v else -1-v
  have hu : 0 ≤ u := by unfold u; split <;> omega
  have eu : 2*triangular u = ((z:ℤ)-4*y)*(z-4*y+1) := by
    rw [double_T]
    unfold u v
    split <;> ring
  refine ⟨(x,3*y,3*z+1),(x,2*z+1+y,u),⟨hx,?_,?_,?_⟩,⟨hx,?_,hu,?_⟩,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp; rw [ex,cast_T]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination double_T (3*z+1) - 9*double_T z
  · dsimp; omega
  · dsimp; rw [ex,cast_T]
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination eu - 9*double_T z
  · intro h
    have e : (3:ℤ)*y=2*z+1+y := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
    omega


lemma pick_level (f : ℕ → ℕ) (n : ℕ) (h0 : f 0 ≤ n) (he : ∃ k, n < f k) :
    ∃ k, f k ≤ n ∧ n < f (k+1) := by
  classical
  have hk := Nat.find_spec he
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by
    intro e; rw [e] at hk; omega)
  exact ⟨k, le_of_not_gt (Nat.find_min he (by omega : k < Nat.find he)),by rw [h] at hk; exact hk⟩

lemma pick_pair {n : ℕ} (hn : 10 ≤ n) :
    ∃ z y, 0 < y ∧ 1+9*(T z+y^2) ≤ n ∧
      n < 1+9*(T z+y^2) + 27*y ∧ y^4 ≤ n := by
  obtain ⟨z,hz,hz'⟩ := pick_level (fun z => 10+9*T z) n (by simpa [T]) (by
    exact ⟨n,by nlinarith [twice_T n]⟩)
  obtain ⟨j,hj,hj'⟩ := pick_level (fun j => 1+9*(T z+(j+1)^2)) n
    (by dsimp; linarith) ⟨n, by nlinarith [Nat.zero_le (T z)]⟩
  refine ⟨z,j+1,by omega,hj,by linarith,?_⟩
  rw [T_step] at hz'
  have hle : (j+1)^2 ≤ z+1 := by omega
  rw [show (j+1)^4 = ((j+1)^2)^2 by ring]
  exact (Nat.pow_le_pow_left hle 2).trans (by nlinarith [twice_T z])


lemma quartic_lb (j : ℕ) : j^4 ≤ 2*F j := by
  unfold F
  nlinarith [congrArg (fun t : ℕ => j^2*t) (twice_T j), Nat.zero_le (j^3)]

lemma quartic_gap (j : ℕ) (hj : 0 < j) : F (j+1) ≤ F j + 16*j^3 := by
  unfold F
  have h1 := congrArg (fun t : ℕ => j^2*t) (twice_T j)
  have h2 := congrArg (fun t : ℕ => (j+1)^2*t) (twice_T (j+1))
  have h3 : j ≤ j^2 := by nlinarith
  have h4 : j^2 ≤ j^3 := by nlinarith
  nlinarith

theorem approach_from_below {n : ℕ} (hn : 10 ≤ n) :
    ∃ m : ℕ, DoubleRep m ∧ m ≤ n ∧ (n-m)^16 ≤ 16^16 * 54^12 * n^3 := by
  obtain ⟨z,y,hy,hy1,hy2,hy4⟩ := pick_pair hn
  let b := 1+9*(T z+y^2)
  let R := n-b
  have hr : R < 27*y := by dsimp [R,b]; omega
  obtain ⟨j,hj,hj'⟩ := pick_level F R (by simp [F])
    ⟨2*R+1,by
      have hv : 2*R+1 ≤ (2*R+1)^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
      have := quartic_lb (2*R+1)
      omega⟩
  refine ⟨b+F j,two_explicit z y j hy,?_,?_⟩
  · dsimp [R,b] at *; omega
  have gap : n-(b+F j) ≤ 16*j^3 := by
    by_cases h : j = 0
    · subst j
      have : F (0+1) = 1 := by decide
      dsimp [R,b] at *; omega
    · have := quartic_gap j (by omega)
      dsimp [R,b] at *; omega
  have j4 : j^4 ≤ 54*y := by have := quartic_lb j; omega
  calc
    _ ≤ (16*j^3)^16 := Nat.pow_le_pow_left gap 16
    _ = 16^16*(j^4)^12 := by ring
    _ ≤ 16^16*(54*y)^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left j4 12)
    _ = 16^16*54^12*(y^4)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy4 3)

end A270706

namespace A270706
open OMA.S_oeis_a270706

def selector (n M : ℕ) : ℤ := 1 - (8*(n:ℤ)+1)^M.factorial

lemma selector_unit {n M p : ℕ} (hm : 0 < M) (hp : p.Prime) (hd : p ∣ M) :
    ¬ (p:ℤ) ∣ shift n (selector n M) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold shift selector
  push_cast
  by_cases h : (8*(n:ZMod p)+1) = 0
  · have h8 : (8:ZMod p) ≠ 0 := fun e => by simp [e] at h
    rw [h, zero_pow (Nat.factorial_ne_zero _)]
    rw [show (0:ZMod p) - 4*(1-0)^3*(1-0+1) = -8 by ring]
    exact neg_ne_zero.mpr h8
  · have he : (8*(n:ZMod p)+1)^M.factorial = 1 := by
      have hle := Nat.le_of_dvd hm hd
      have hpl := hp.two_le
      obtain ⟨k,ek⟩ := Nat.dvd_factorial (show 0 < p-1 by omega) (show p-1 ≤ M by omega)
      rw [ek,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow]
    simpa [he] using h

lemma positive_lift (x : ℤ) {M : ℕ} (hm : 0 < M) :
    ∃ a : ℕ, 0 < a ∧ a ≤ M ∧ (a:ℤ) ≡ x [ZMOD (M:ℤ)] := by
  have hm' : 0 < (M:ℤ) := by omega
  let t := (x-1) % M + 1
  have hlo := Int.emod_nonneg (x-1) hm'.ne'
  have hhi := Int.emod_lt_of_pos (x-1) hm'
  have h1 : 0 < t := by unfold t; omega
  have h2 : t ≤ M := by unfold t; omega
  refine ⟨t.toNat,by omega,by omega,?_⟩
  rw [Int.toNat_of_nonneg h1.le]
  exact (show (x-1) % M ≡ x-1 [ZMOD (M:ℤ)] from
    Int.emod_emod ..).add (Int.ModEq.refl 1) |>.trans (by simp)


lemma shift_congr {n : ℕ} {x y M : ℤ} (he : x ≡ y [ZMOD M]) :
    shift n x ≡ shift n y [ZMOD M] :=
  (Int.ModEq.refl _).sub (((Int.ModEq.refl 4).mul (he.pow 3)).mul (he.add (Int.ModEq.refl 1)))

lemma norm_residue (n H : ℕ) (hh : 0 < H) :
    ∃ a b x : ℕ, 0 < a ∧ a ≤ 8*H ∧ 0 < b ∧ b < 8*H ∧ 0 < x ∧ x ≤ 8*H ∧
      (a:ℤ)^2+2*(b:ℤ)^2 ≡ shift n x [ZMOD ((8*H:ℕ):ℤ)] := by
  let M := 8*H
  have hm : 0 < M := by dsimp [M]; omega
  obtain ⟨x,hx,hxm,ex⟩ := positive_lift (selector n M) hm
  obtain ⟨r,_,_,er⟩ := positive_lift (shift n (selector n M)) hm
  have hc : r.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hd hpM
    apply selector_unit hm hp hpM (n := n)
    apply (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpM) er).dvd_iff.mp
    exact Int.natCast_dvd_natCast.mpr hd
  obtain ⟨p,_,hp,ep⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hm.ne' hc
  have ep' : (p:ℤ) ≡ shift n x [ZMOD (M:ℤ)] :=
    (Int.natCast_modEq_iff.mpr ep).trans (er.trans (shift_congr ex.symm))
  have h8 : p % 8 = 1 := by
    have e := Int.ModEq.of_dvd (show (8:ℤ) ∣ M by dsimp [M]; simp) ep'
    unfold Int.ModEq at e
    rw [shift_mod] at e
    omega
  obtain ⟨u,v,_,_,euv⟩ := prime_norm hp (Or.inl h8)
  obtain ⟨a,ha,ham,ea⟩ := positive_lift u hm
  obtain ⟨b,hb,hbm,eb⟩ := positive_lift v hm
  have el : (a:ℤ)^2+2*(b:ℤ)^2 ≡ shift n x [ZMOD (M:ℤ)] :=
    ((ea.pow 2).add ((Int.ModEq.refl 2).mul (eb.pow 2))).trans (by rwa [←euv])
  rcases hbm.eq_or_lt with h|h
  · subst b
    refine ⟨a,4*H,x,ha,ham,by omega,by omega,hx,hxm,?_⟩
    refine Int.ModEq.trans ?_ el
    apply Int.modEq_of_dvd
    refine ⟨12*H,?_⟩
    unfold M; push_cast; ring
  · exact ⟨a,b,x,ha,ham,hb,h,hx,hxm,el⟩


lemma rotate_twice {a b s : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hdiv : ¬ s ∣ b) (ho : a%2 = 1) :
    Many ((1+2*s^2)^2*(a^2+2*b^2)) := by
  let Q : ℤ := 1+2*(s:ℤ)^2
  let C : ℤ := 2*(s:ℤ)^2-1
  let D : ℤ := 2*s
  have ap : (0:ℤ) < a := by omega
  have bp : (0:ℤ) < b := by omega
  have sp : (0:ℤ) < s := by omega
  have cp : 0 < C := by dsimp [C]; nlinarith
  have dp : 0 < D := by dsimp [D]; positivity
  have qp : 0 < Q := by dsimp [Q]; positivity
  have ne : C*a-2*D*b ≠ 0 := by
    unfold C D
    intro e
    have : (a:ℤ) = 2*((s:ℤ)^2*a-2*s*b) := by linarith
    omega
  refine ⟨Q*a,Q*b,|C*a-2*D*b|,C*b+D*a, by positivity, by positivity,
    abs_pos.mpr ne,by positivity,?_,?_,?_⟩
  · unfold Q; push_cast; ring
  · rw [sq_abs]; unfold C D; push_cast; ring
  · intro e
    rcases le_total 0 (C*a-2*D*b) with h|h
    · rw [abs_of_nonneg h] at e
      unfold Q C D at e
      nlinarith [mul_pos sp bp]
    · rw [abs_of_nonpos h] at e
      unfold Q C D at e
      have eq : (s:ℤ)*a = b := by
        apply mul_left_cancel₀ sp.ne'
        linarith
      exact hdiv ⟨a,by exact_mod_cast eq.symm⟩

end A270706

namespace A270706
open OMA.S_oeis_a270706

def G (x : ℕ) := 4*x^3*(x+1)
def Q (s : ℕ) := 1+2*s^2
def V (s a b x : ℕ) := (Q s)^2*(a^2+2*b^2)+G x

lemma gap_G {s x : ℕ} (hs : 0 < s) :
    G (x+s) ≤ G x + 28*s*(x+s)^3 := by
  unfold G
  have h1 : s^3 ≤ s^4 := by exact Nat.pow_le_pow_right hs (by decide)
  have h2 : x*s^2 ≤ x*s^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (by decide))
  have h3 : x^2*s ≤ x^2*s^2 := Nat.mul_le_mul_left _ (by nlinarith)
  linarith [Nat.zero_le (x^3*s),Nat.zero_le (x^2*s^2),Nat.zero_le (x*s^3),Nat.zero_le (s^4)]

lemma G_mono {x y : ℕ} (h : x ≤ y) : G x ≤ G y := by unfold G; gcongr

lemma Q_upper {s : ℕ} (hs : 0 < s) : Q s ≤ 3*s^2 := by
  unfold Q; nlinarith

lemma base_V {s a b x : ℕ} (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s) (hx : x ≤ s) :
    V s a b x ≤ 35*s^6 := by
  calc
    _ ≤ (3*s^2)^2*(s^2+2*s^2)+4*s^3*(2*s) := by
      have hx1 : x+1 ≤ 2*s := by omega
      have hq := Q_upper hs
      unfold V G
      gcongr
    _ = 27*s^6+8*s^4 := by ring
    _ ≤ _ := by linarith [Nat.pow_le_pow_right hs (show 4 ≤ 6 by decide)]

lemma max_step (f : ℕ → ℕ) (D y s : ℕ) (hs : 0 < s) (h0 : f y ≤ D)
    (hf : ∀ j, j ≤ f j) :
    ∃ a : ℕ, y ≤ a ∧ a ≡ y [MOD s] ∧ f a ≤ D ∧ D < f (a+s) := by
  obtain ⟨k,hk,hk'⟩ := pick_level (fun k => f (s*k+y)) D (by simpa using h0)
    ⟨D+1,by exact lt_of_lt_of_le (by nlinarith) (hf (s*(D+1)+y))⟩
  exact ⟨s*k+y,by omega,Nat.ModEq.modulus_mul_add,hk,by
    rw [show s*k+y+s = s*(k+1)+y by ring]
    exact hk'⟩


lemma V_bounds (s a b x : ℕ) :
    (a^2 ≤ V s a b x) ∧ (b^2 ≤ V s a b x) ∧ x^4 ≤ V s a b x := by
  have hg : x^4 ≤ G x := by unfold G; nlinarith [Nat.zero_le (x^3),Nat.zero_le (x^4)]
  have hq : 1 ≤ Q s := by unfold Q; omega
  have h := le_mul_of_one_le_left (Nat.zero_le (a^2+2*b^2)) (one_le_pow₀ hq (n := 2))
  unfold V
  omega

lemma b_bound {s a b b₀ x t : ℕ} (hs : 0 < s) (ht : 0 < t) (hb : b₀ ≤ s)
    (hv : V s a b x < V s (a+s) b₀ x) (ha : a ≤ t^8) : b ≤ 2*s*t^4 := by
  unfold V at hv
  have hi := lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hv) (Nat.zero_le _)
  have h1 : s^2 ≤ s^2*t^8 := le_mul_of_one_le_right (by omega) (one_le_pow₀ ht)
  have h2 : a*s ≤ s^2*t^8 := by
    rw [mul_comm (s^2)]
    exact Nat.mul_le_mul ha (by nlinarith)
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by omega)
  nlinarith [Nat.pow_le_pow_left hb 2]

lemma x_bound {s a b x x₀ t : ℕ} (hs : 0 < s) (ht : 0 < t) (hx : x₀ ≤ s)
    (hv : V s a b x < V s a (b+s) x₀) (hb : b ≤ 2*s*t^4) : x ≤ 4*s^2*t := by
  have hxg : x^4 ≤ G x := by unfold G; nlinarith [Nat.zero_le (x^3),Nat.zero_le (x^4)]
  have hsg : G x₀ ≤ 8*s^4 := by
    apply (G_mono hx).trans
    unfold G
    nlinarith [Nat.pow_le_pow_right hs (show 3 ≤ 4 by decide)]
  have hp : s^2 ≤ s^2*t^4 := le_mul_of_one_le_right (by omega) (one_le_pow₀ ht)
  have hp' : 4*s*b+2*s^2 ≤ 10*s^2*t^4 := by nlinarith [Nat.mul_le_mul_left s hb]
  have h : Q s ^ 2 * (4*s*b+2*s^2) ≤ (3*s^2)^2*(10*s^2*t^4) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (Q_upper hs) 2) hp'
  have h4 : s^4 ≤ s^8*t^4 := le_trans (Nat.pow_le_pow_right hs (by decide : 4 ≤ 8))
    (le_mul_of_one_le_right (Nat.zero_le _) (one_le_pow₀ ht))
  have h6 := Nat.mul_le_mul_right (t^4) (Nat.pow_le_pow_right hs (by decide : 6 ≤ 8))
  unfold V at hv
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by omega)
  linarith [Nat.zero_le (s^8*t^4)]


lemma greedy_V {s a₀ b₀ x₀ t D : ℕ} (hs : 0 < s) (ht : 0 < t)
    (ha : a₀ ≤ s) (hb : b₀ ≤ s) (hx : x₀ ≤ s)
    (hd : 35*s^6 ≤ D) (hl : D ≤ t^16) :
    ∃ a b x, a₀ ≤ a ∧ b₀ ≤ b ∧ x₀ ≤ x ∧ a ≡ a₀ [MOD s] ∧
      b ≡ b₀ [MOD s] ∧ x ≡ x₀ [MOD s] ∧
      V s a b x ≤ D ∧ D ≤ V s a b x + 3500*s^7*t^3 := by
  obtain ⟨a,ha1,ea,ha2,ha3⟩ := max_step (fun a => V s a b₀ x₀) D a₀ s hs
    ((base_V hs ha hb hx).trans hd) (fun j =>
      (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans (V_bounds ..).1)
  obtain ⟨b,hb1,eb,hb2,hb3⟩ := max_step (fun b => V s a b x₀) D b₀ s hs ha2
    (fun j => (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans (V_bounds ..).2.1)
  obtain ⟨x,hx1,ex,hx2,hx3⟩ := max_step (fun x => V s a b x) D x₀ s hs hb2
    (fun j => (Nat.le_self_pow (by decide : 4 ≠ 0) j).trans (V_bounds ..).2.2)
  have au : a ≤ t^8 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
    rw [← pow_mul]
    exact (V_bounds ..).1.trans (ha2.trans hl)
  have bu := b_bound hs ht hb (hb2.trans_lt ha3) au
  have xu := x_bound hs ht hx (hx2.trans_lt hb3) bu
  have hxs : x+s ≤ 5*s^2*t := by
    have hs' : s ≤ s^2*t := (show s ≤ s^2 by nlinarith).trans
      (le_mul_of_one_le_right (Nat.zero_le _) ht)
    linarith
  have hg : 28*s*(x+s)^3 ≤ 3500*s^7*t^3 := by
    exact (Nat.mul_le_mul_left (28*s) (Nat.pow_le_pow_left hxs 3)).trans (by ring_nf; omega)
  refine ⟨a,b,x,ha1,hb1,hx1,ea,eb,ex,hx2,?_⟩
  have hg' := gap_G (x := x) hs
  unfold V at hx3 ⊢
  omega


lemma V_mod {n s a b x a₀ b₀ x₀ : ℕ} (ea : a ≡ a₀ [MOD s])
    (eb : b ≡ b₀ [MOD s]) (ex : x ≡ x₀ [MOD s])
    (he : (a₀:ℤ)^2+2*(b₀:ℤ)^2 ≡ shift n x₀ [ZMOD (s:ℤ)]) :
    V s a b x ≡ 8*n+1 [MOD s] := by
  have eq : Q s ≡ 1 [MOD s] := by
    unfold Q
    rw [add_comm,show 2*s^2=s*(2*s) by ring]
    exact Nat.ModEq.modulus_mul_add
  have h : V s a b x ≡ 1^2*(a₀^2+2*b₀^2)+G x₀ [MOD s] :=
    ((eq.pow 2).mul ((ea.pow 2).add ((eb.pow 2).mul_left 2))).add
      (((ex.pow 3).mul_left 4).mul (ex.add (Nat.ModEq.refl 1)))
  apply h.trans
  rw [Nat.modEq_iff_dvd]
  unfold G
  push_cast
  rw [Int.modEq_iff_dvd] at he
  unfold shift at he
  convert he using 1
  ring

lemma V_rep {a b s x m : ℕ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hx : 0 < x) (hdiv : ¬s ∣ b) (ho : a%2 = 1) (he : V s a b x = 8*m+1) :
    DoubleRep m := by
  apply two_at_shift (x := x) (by omega) _ (rotate_twice ha hb hs hdiv ho)
  unfold shift
  unfold V G Q at he
  zify at he
  push_cast
  linear_combination -he


theorem two_near_in_class {n H t : ℕ} (hh : 0 < H) (ht : 0 < t)
    (hd : 35*(8*H)^6 ≤ 8*n+1) (hl : 8*n+1 ≤ t^16) :
    ∃ m, DoubleRep m ∧ m ≤ n ∧ m ≡ n [MOD H] ∧
      8*(n-m) ≤ 3500*(8*H)^7*t^3 := by
  obtain ⟨a₀,b₀,x₀,ha₀,ha,hb₀,hb,hx₀,hx,he⟩ := norm_residue n H hh
  have hs : 0 < 8*H := by omega
  obtain ⟨a,b,x,ha1,hb1,hx1,ea,eb,ex,hv,hg⟩ :=
    greedy_V hs ht ha hb.le hx hd hl
  have hvmod := V_mod ea eb ex he
  have hnd : ¬8*H ∣ b := by
    intro hd'
    have := Nat.le_of_dvd hb₀ ((eb.dvd_iff dvd_rfl).mp hd')
    omega
  have ho : a%2 = 1 := by
    have h := Int.ModEq.of_dvd (show (8:ℤ) ∣ ((8*H:ℕ):ℤ) by simp) he
    unfold Int.ModEq at h
    rw [shift_mod] at h
    have hp := (pair_parity h).1
    have ha' := Nat.ModEq.of_dvd (show 2 ∣ 8*H by omega) ea
    unfold Nat.ModEq at ha'
    omega
  have h8 := Nat.ModEq.of_dvd (show 8 ∣ 8*H by simp) hvmod
  unfold Nat.ModEq at h8
  let m := V (8*H) a b x / 8
  have em : V (8*H) a b x = 8*m+1 := by unfold m; omega
  refine ⟨m, V_rep (by omega : 0 < a) (by omega : 0 < b) hs
    (by omega : 0 < x) hnd ho em, by omega, ?_,by omega⟩
  rw [em,Nat.modEq_iff_dvd] at hvmod
  rw [Nat.modEq_iff_dvd]
  push_cast at hvmod
  apply Int.dvd_of_mul_dvd_mul_left (by decide : (8:ℤ) ≠ 0)
  convert hvmod using 1
  ring

end A270706

namespace A270706
open Finset

def chi (m : ℕ) : ℤ :=
  if m%8 = 1 ∨ m%8 = 3 then 1 else if m%8 = 5 ∨ m%8 = 7 then -1 else 0

lemma chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  have tab : ∀ a b : Fin 8, chi (a.val*b.val) = chi a.val * chi b.val := by decide
  have h := tab ⟨m%8,by omega⟩ ⟨n%8,by omega⟩
  unfold chi at h ⊢
  rw [Nat.mul_mod]
  simpa only [Nat.mod_mod] using h

def total (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chi d

lemma total_mul_inert {p k : ℕ} (hp : Inert p) :
    total (p*k) + total k = ∑ d ∈ k.divisors with ¬p ∣ d, chi d := by
  have hp0 := hp.1.pos
  have he : chi p = -1 := by unfold chi; have := hp.2; split_ifs <;> omega
  have hj : (∑ d ∈ (p*k).divisors with p ∣ d, chi d) = -total k := by
    unfold total
    rw [← sum_neg_distrib]
    symm
    apply sum_bij (fun d _ => p*d)
    · intro d hd
      obtain ⟨hd,hk⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨mul_dvd_mul_left p hd,mul_ne_zero hp0.ne' hk⟩,dvd_mul_right ..⟩
    · intro d _ e _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    · intro d hd
      obtain ⟨hd,⟨e,rfl⟩⟩ := mem_filter.mp hd
      obtain ⟨he,hn⟩ := Nat.mem_divisors.mp hd
      exact ⟨e,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp0 he,
        right_ne_zero_of_mul hn⟩,rfl⟩
    · intro d _
      rw [chi_mul,he,neg_one_mul]
  have hd : ((p*k).divisors.filter fun d => ¬ p ∣ d) =
      (k.divisors.filter fun d => ¬p ∣ d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨(hp.1.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left h,
        right_ne_zero_of_mul hk⟩,hn⟩
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨dvd_mul_of_dvd_right h _,mul_ne_zero hp0.ne' hk⟩,hn⟩
  have h := sum_filter_add_sum_filter_not (p*k).divisors (fun d => p ∣ d) chi
  rw [hj,hd] at h
  exact (by unfold total at *; linarith)


lemma no_pair_total_zero {m : ℕ} (hm : m%8 = 1)
    (hn : ¬∃ u : ℕ, m = u^2) (hf : ¬ PositiveNorm m) : total m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,q,hp,_,_,hd⟩ := inert_pair hm hn hf
    obtain ⟨k,ek⟩ := dvd_of_mul_right_dvd hd
    have h := total_mul_inert (k := k) hp
    rw [ek]
    by_cases hpk : p ∣ k
    · obtain ⟨r,rfl⟩ := hpk
      have em : m = p^2*r := by rw [ek,sq,mul_assoc]
      have r0 : 0 < r := by
        by_contra! he
        rw [show r = 0 by omega,mul_zero] at em
        omega
      have hlt : r < m := by
        rw [em]; exact lt_mul_of_one_lt_left r0 (one_lt_pow₀ hp.1.one_lt (by decide))
      have ns : ¬ ∃ u : ℕ, r = u^2 := by
        rintro ⟨u,hu⟩
        exact hn ⟨p*u,by rw [em,hu,mul_pow]⟩
      have nf : ¬ PositiveNorm r := fun h => hf (em.symm ▸ scale_norm hp.1.pos h)
      have hr := ih r hlt (core_mod hm em) ns nf
      have hh := total_mul_inert (k := r) hp
      have e : ((p*r).divisors.filter fun d => ¬p ∣ d) =
          (r.divisors.filter fun d => ¬p ∣ d) := by
        ext d
        simp only [mem_filter,Nat.mem_divisors]
        constructor
        · rintro ⟨⟨h,hk⟩,hu⟩
          exact ⟨⟨(hp.1.coprime_iff_not_dvd.mpr hu).symm.dvd_of_dvd_mul_left h,
            right_ne_zero_of_mul hk⟩,hu⟩
        · rintro ⟨⟨h,hk⟩,hu⟩
          exact ⟨⟨dvd_mul_of_dvd_right h _,mul_ne_zero hp.1.ne_zero hk⟩,hu⟩
      rw [e] at h
      linarith
    · have he : (k.divisors.filter fun d => ¬ p ∣ d) = k.divisors := by
        apply filter_true_of_mem
        exact fun d h e => hpk (e.trans (Nat.mem_divisors.mp h).1)
      rw [he] at h
      unfold total at *
      linarith

lemma chi_complement {m d : ℕ} (hm : m%8=1) (hd : d ∣ m) :
    chi (m/d) = chi d := by
  have h : chi (m/d)*chi d = 1 := by
    rw [← chi_mul, Nat.div_mul_cancel hd]
    simp [chi,hm]
  unfold chi at *
  split_ifs at * <;> norm_num at *

lemma total_halves {m D : ℕ} (hm : m%8=1) (hlo : D^2 < m)
    (hhi : m < (D+1)^2) :
    total m = 2 * ∑ d ∈ m.divisors with d ≤ D, chi d := by
  have h (d : ℕ) (hd : d ∈ m.divisors) :
      m/d ∈ m.divisors ∧ m/(m/d) = d ∧ (d ≤ D ↔ ¬m/d ≤ D) := by
    obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp hd
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,h₀⟩,
      Nat.div_div_self hd h₀, ?_⟩
    have e := Nat.div_mul_cancel hd
    constructor
    · intro hd' hl
      have := Nat.mul_le_mul hl hd'
      nlinarith
    · intro hl
      by_contra! hh
      have := Nat.mul_le_mul (show D+1 ≤ m/d by omega) hh
      nlinarith
  have e : (∑ d ∈ m.divisors with d ≤ D, chi d) =
      ∑ d ∈ m.divisors with ¬d ≤ D, chi d := by
    apply sum_bij (fun d _ => m/d)
    · intro d hd
      obtain ⟨hd,h₀⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(h d hd).1,(h d hd).2.2.mp h₀⟩
    · intro i hi j hj e
      rw [← (h i (mem_filter.mp hi).1).2.1,e,(h j (mem_filter.mp hj).1).2.1]
    · intro d hd
      obtain ⟨hd,h₀⟩ := mem_filter.mp hd
      obtain ⟨h1,h2,h3⟩ := h d hd
      exact ⟨m/d,mem_filter.mpr ⟨h1,by tauto⟩,h2⟩
    · intro d hd
      exact (chi_complement hm (Nat.mem_divisors.mp (mem_filter.mp hd).1).1).symm
  unfold total
  rw [←sum_filter_add_sum_filter_not _ (fun d => d ≤ D),←e,two_mul]


def truncSum (D m : ℕ) := ∑ d ∈ Icc 1 D, if d ∣ m then chi d else 0

lemma trunc_eq {D m : ℕ} (hm : 0 < m) :
    truncSum D m = ∑ d ∈ m.divisors with d ≤ D, chi d := by
  unfold truncSum
  rw [←sum_filter]
  congr 1
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2,hm.ne'⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩

lemma fixed_cutoff {m D : ℕ} (h8 : m%8=1) (h1 : D^2 < m+D) (h2 : m < (D+1)^2)
    (he : m ≠ D^2) (hf : ¬ PositiveNorm m) : truncSum D m = 0 := by
  have hp : 0 < m := by omega
  have hn : ¬∃ u : ℕ, m = u^2 := by
    rintro ⟨u,h⟩
    rcases lt_trichotomy u D with hlt|heq|hgt
    · nlinarith
    · exact he (by rw [h,heq])
    · nlinarith
  have h := no_pair_total_zero h8 hn hf
  rw [trunc_eq hp]
  rcases lt_or_gt_of_ne he with lt|gt
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by intro e; rw [e] at lt; omega)
    have nd : ¬k+1 ∣ m := by
      rintro ⟨j,hj⟩
      rcases le_or_gt j k with hj'|hj' <;> nlinarith
    have e : (m.divisors.filter (fun d => d ≤ k+1)) = m.divisors.filter (fun d => d ≤ k) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors]
      by_cases hh : d=k+1
      · subst d; simp [nd]
      · exact and_congr_right fun _ => by omega
    rw [e]
    rw [total_halves h8 (by nlinarith : k^2 < m) lt] at h
    omega
  · rw [total_halves h8 gt h2] at h
    omega


def cutoff (n : ℕ) := Nat.sqrt (8*n+1)

def visible (n : ℕ) (x : ℕ) : Prop :=
  0 < x ∧ 4*x^3*(x+1) < cutoff n ∧
    truncSum (cutoff n) (shift n x).toNat ≠ 0

lemma visible_rep_or_sq {n x : ℕ} (h : visible n x) :
    (∃ t, OMA.S_oeis_a270706.Represents n t ∧ t.1 = x) ∨
      shift n x = ((cutoff n:ℕ):ℤ)^2 := by
  obtain ⟨hx,hg,ht⟩ := h
  have h1 : (cutoff n)^2 ≤ 8*n+1 := by rw [sq]; exact Nat.sqrt_le _
  have h2 : 8*n+1 < (cutoff n + 1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h3 : cutoff n ≤ 8*n+1 := by nlinarith
  have h4 : shift n x + (4*x^3*(x+1):ℕ) = 8*(n:ℤ)+1 := by
    unfold shift; push_cast; ring
  have h8 := shift_mod n x
  have e : shift n x = ((shift n x).toNat : ℤ) := by omega
  by_cases he : (shift n x).toNat = (cutoff n)^2
  · right; rw [e,he,Nat.cast_pow]
  · left
    refine from_norm (by omega : (x:ℤ) ≠ 0) e ?_
    by_contra hf
    apply ht
    apply fixed_cutoff (by omega) (by omega) _ he hf
    have := Nat.zero_le (4*x^3*(x+1))
    omega

lemma shift_strict {n x y : ℕ} (h : x < y) : shift n y < shift n x := by
  unfold shift
  apply sub_lt_sub_left
  have hy : (0:ℤ) < y := by omega
  gcongr

theorem visible_bound {n : ℕ} (hf : ¬ DoubleRep n)
    (s : Finset ℕ) (hs : ∀ i ∈ s, visible n i) : s.card ≤ 2 := by
  classical
  let P := fun i : ℕ => shift n i = ((cutoff n:ℕ):ℤ)^2
  have h1 : (s.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have e := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((shift_strict (n := n) h).ne e.symm)
    · exact h
    · exact False.elim ((shift_strict (n := n) h).ne e)
  have h2 : (s.filter fun i => ¬P i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hni⟩ := mem_filter.mp hi
    obtain ⟨hj,hnj⟩ := mem_filter.mp hj
    obtain ⟨u,hu,eu⟩ := (visible_rep_or_sq (hs i hi)).resolve_right hni
    obtain ⟨v,hv,ev⟩ := (visible_rep_or_sq (hs j hj)).resolve_right hnj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  rw [←card_filter_add_card_filter_not P]
  exact Nat.add_le_add h1 h2

end A270706

namespace A270706

section
variable {R : Type*} [CommRing R]

def cubic (a x : R) := x^3 + (a+1)*x^2 + (a^2+a)*x + a^3+a^2
def quad (a b x : R) := x^2 + (b+a+1)*x + b^2+(a+1)*b+a^2+a

lemma diff₁ {x a : R} (h : x^3*(x+1) = a^3*(a+1)) : (x-a)*cubic a x = 0 := by
  unfold cubic
  linear_combination h

lemma diff₂ {x a b : R} (h : (x-a)*cubic a x = 0) (j : (b-a)*cubic a b = 0) :
    (b-a)*((x-a)*(x-b))*quad a b x = 0 := by
  have e : cubic a x - cubic a b = (x-b)*quad a b x := by unfold cubic quad; ring
  rw [show (b-a)*((x-a)*(x-b))*quad a b x =
      (b-a)*(x-a)*((x-b)*quad a b x) by ring,←e]
  linear_combination (b-a)*h - (x-a)*j

lemma diff₃ {r x a b c : R} (h : r*((x-a)*(x-b))*quad a b x = 0)
    (j : r*((c-a)*(c-b))*quad a b c = 0) :
    (r*((c-a)*(c-b)))*((x-a)*(x-b)*(x-c))*(x+c+b+a+1) = 0 := by
  have e : quad a b x - quad a b c = (x-c)*(x+c+b+a+1) := by unfold quad; ring
  generalize hx : (x-a)*(x-b) = u at *
  generalize hc : (c-a)*(c-b) = v at *
  rw [show r*v*(u*(x-c))*(x+c+b+a+1) =
      r*v*u*((x-c)*(x+c+b+a+1)) by ring,←e]
  linear_combination v*h - u*j

lemma diff₄ {r u v x y z : R} (h : r*v*(y+z) = 0) (j : r*u*(x+z) = 0) :
    r*u*v*(y-x) = 0 := by linear_combination u*h - v*j

lemma five_collision {a b c d e : R}
    (hb : b^3*(b+1) = a^3*(a+1)) (hc : c^3*(c+1) = a^3*(a+1))
    (hd : d^3*(d+1) = a^3*(a+1)) (he : e^3*(e+1) = a^3*(a+1)) :
    (b-a)*((c-a)*(c-b))*((d-a)*(d-b)*(d-c))*((e-a)*(e-b)*(e-c))*(e-d) = 0 := by
  have hc' := diff₂ (diff₁ hc) (diff₁ hb)
  have hd' := diff₃ (diff₂ (diff₁ hd) (diff₁ hb)) hc'
  have he' := diff₃ (diff₂ (diff₁ he) (diff₁ hb)) hc'
  simp only [add_assoc] at hd' he'
  exact diff₄ he' hd'
end


def diffProd (a b c d e : ℕ) :=
  (b-a)*((c-a)*(c-b))*((d-a)*(d-b)*(d-c))*((e-a)*(e-b)*(e-c))*(e-d)

lemma five_nat {a b c d e q P A : ℕ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) (hc : (4*P).Coprime q)
    (h : ∀ x ∈ ({b,c,d,e} : Finset ℕ), G (A+P*x) ≡ G (A+P*a) [MOD q]) :
    q ∣ diffProd a b c d e := by
  let f := fun x : ℕ => (A : ZMod q)+P*x
  have he (x : ℕ) (hx : x ∈ ({b,c,d,e} : Finset ℕ)) :
      (f x)^3*(f x+1) = (f a)^3*(f a+1) := by
    have h4 : IsUnit (4:ZMod q) := by
      have h' := (Nat.coprime_mul_iff_left.mp hc).1
      simpa using (ZMod.isUnit_iff_coprime 4 q).mpr h'
    apply h4.mul_left_cancel
    have := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (h x hx)
    simpa only [G,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      f,mul_assoc] using this
  have hm := five_collision (he b (by simp)) (he c (by simp))
    (he d (by simp)) (he e (by simp))
  have sub (x y : ℕ) (xy : y ≤ x) : f x - f y = (P:ZMod q)*((x-y:ℕ):ZMod q) := by
    unfold f
    rw [Nat.cast_sub xy]; ring
  rw [sub _ _ h1.le,sub c a (by omega),sub _ _ h2.le,sub d a (by omega),
    sub d b (by omega),sub _ _ h3.le,sub e a (by omega),sub e b (by omega),
    sub e c (by omega),sub _ _ h4.le] at hm
  rw [← ZMod.natCast_eq_zero_iff]
  have hp := (ZMod.isUnit_iff_coprime P q).mpr (Nat.coprime_mul_iff_left.mp hc).2
  apply (hp.pow 10).mul_left_cancel
  rw [mul_zero]
  unfold diffProd
  simp only [Nat.cast_mul]
  convert hm using 1
  ring

lemma diffProd_bounds {a b c d e : ℕ} (h1 : a < b) (h2 : b < c)
    (h3 : c < d) (h4 : d < e) :
    0 < diffProd a b c d e ∧ diffProd a b c d e ≤ (e-a)^10 := by
  unfold diffProd
  constructor
  · repeat' first | apply Nat.mul_pos | omega
  · have hh (x : ℕ) : x*(x*x)*(x*x*x)*(x*x*x)*x=x^10 := by ring
    rw [←hh]
    gcongr <;> omega


open Finset

lemma tiny_fibre {s : Finset ℕ} {q P A L r : ℕ} (hc : (4*P).Coprime q)
    (hl : L^10 ≤ q) (hs : ∀ x ∈ s, G (A+P*x) ≡ r [MOD q])
    (hclose : ∀ x ∈ s, ∀ y ∈ s, y-x < L) : s.card ≤ 4 := by
  by_contra! h
  let g := s.orderEmbOfFin (rfl : s.card=s.card)
  let f (i : Fin 5) := g ⟨i.val,by omega⟩
  have mem (i : Fin 5) : f i ∈ s := s.orderEmbOfFin_mem rfl _
  have lt (i j : Fin 5) (h : i<j) : f i < f j := g.strictMono h
  have h1 := lt 0 1 (by decide)
  have h2 := lt 1 2 (by decide)
  have h3 := lt 2 3 (by decide)
  have h4 := lt 3 4 (by decide)
  have he : ∀ x ∈ ({f 1,f 2,f 3,f 4} : Finset ℕ),
      G (A+P*x) ≡ G (A+P*f 0) [MOD q] := by
    intro x hx
    apply Nat.ModEq.trans _ (hs _ (mem 0)).symm
    apply hs
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> apply mem
  have hd := five_nat h1 h2 h3 h4 hc he
  obtain ⟨lo,up⟩ := diffProd_bounds h1 h2 h3 h4
  have hlt := Nat.pow_lt_pow_left (hclose _ (mem 0) _ (mem 4)) (by decide : 10 ≠ 0)
  exact (Nat.le_of_dvd lo hd).not_gt (up.trans_lt (hlt.trans_le hl))

lemma fibre_bound {X q P A L : ℕ} (hc : (4*P).Coprime q)
    (hL : 0 < L) (hl : L^10 ≤ q) (r : ℕ) :
    ((range X).filter fun x => G (A+P*x) ≡ r [MOD q]).card ≤ 4*(X/L+1) := by
  rw [←card_range (X/L+1)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => i/L)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  · intro k _
    apply tiny_fibre (r := r) (A := A) hc hl
    · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).2
    intro i hi j hj
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    have hi' := Nat.div_add_mod i L
    have hj' := Nat.div_add_mod j L
    rw [ei] at hi'
    rw [ej] at hj'
    have := Nat.mod_lt j hL
    omega

end A270706

namespace A270706

open Finset
open scoped ComplexConjugate
noncomputable section

def wave (x : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*x)

@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

lemma wave_nat_mul (n : ℕ) (x : ℝ) : wave (n*x) = wave x ^ n := by
  unfold wave
  push_cast
  rw [←Complex.exp_nat_mul]
  congr 1
  ring

lemma conj_wave (x : ℝ) : conj (wave x) = wave (-x) := by
  unfold wave
  rw [←Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

lemma wave_one_iff (x : ℝ) : wave x = 1 ↔ ∃ m : ℤ, x = m := by
  rw [wave,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    apply Complex.ofReal_injective
    rw [Complex.ofReal_intCast]
    apply mul_left_cancel₀ (by exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero :
        (2:ℂ)*Real.pi*Complex.I ≠ 0)
    rw [hk]
    ring
  · rintro ⟨k,rfl⟩
    exact ⟨k,by push_cast; ring⟩

lemma wave_frac_iff {q : ℕ} (hq : 0 < q) (x : ℤ) :
    wave ((x:ℝ)/q) = 1 ↔ (q:ℤ) ∣ x := by
  rw [wave_one_iff]
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  constructor
  · rintro ⟨k,hk⟩
    rw [div_eq_iff hp.ne',mul_comm] at hk
    exact ⟨k,by exact_mod_cast hk⟩
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    field_simp

lemma wave_sum {q : ℕ} (hq : 0 < q) (x : ℤ) :
    (∑ i ∈ range q, wave (i * ((x:ℝ)/q))) =
    if (q:ℤ) ∣ x then (q:ℂ) else 0 := by
  simp_rw [wave_nat_mul]
  split
  · rename_i hd
    rw [(wave_frac_iff hq x).mpr hd]
    simp
  · rename_i hd
    have h := (wave_frac_iff hq x).not.mpr hd
    have hp : (0:ℝ) < q := by exact_mod_cast hq
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul,←wave_nat_mul,mul_div_cancel₀ _ hp.ne',zero_mul,sub_eq_zero]
    exact (wave_one_iff _).mpr ⟨_,rfl⟩

lemma wave_sq (s : Finset ℕ) (f : ℕ → ℝ) :
    ((‖∑ x ∈ s, wave (f x)‖^2:ℝ):ℂ) =
      ∑ x ∈ s, ∑ y ∈ s, wave (f x - f y) := by
  rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,map_sum,sum_mul]
  simp only [mul_sum,conj_wave,←wave_add,sub_eq_add_neg]


def quarticSum (X A P q i : ℕ) : ℂ :=
  ∑ x ∈ range X, wave ((i:ℝ) * (-(G (A+P*x):ℝ)/q))

lemma quartic_energy {q : ℕ} (hq : 0 < q) (X A P : ℕ) :
    (∑ i ∈ range q, ‖quarticSum X A P q i‖^2) =
      (q:ℝ)*∑ x ∈ range X, (((range X).filter fun y =>
        G (A+P*y) ≡ G (A+P*x) [MOD q]).card:ℝ) := by
  apply Complex.ofReal_injective
  simp only [quarticSum,Complex.ofReal_sum,wave_sq,Complex.ofReal_mul,Complex.ofReal_natCast]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [sum_comm,card_filter,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro y _
  simp only [Nat.modEq_iff_dvd]
  let z : ℤ := (G (A+P*y) : ℤ) - G (A+P*x)
  have he (i : ℕ) : (i:ℝ)*(-(G (A+P*x):ℝ)/q) - i*(-(G (A+P*y):ℝ)/q) =
      i*((z:ℝ)/q) := by unfold z; push_cast; ring
  simp_rw [he]
  simp only [wave_sum hq,show z = -((G (A+P*x):ℤ)-G (A+P*y)) by unfold z; ring, dvd_neg]
  split <;> simp

lemma quartic_energy_bound {q P L : ℕ} (hc : (4*P).Coprime q)
    (hL : 0 < L) (hl : L^10 ≤ q) (X A : ℕ) :
    (∑ i ∈ range q, ‖quarticSum X A P q i‖^2) ≤
      (q:ℝ)*X*(4*((X/L:ℕ)+1:ℝ)) := by
  have hp := lt_of_lt_of_le (pow_pos hL _) hl
  rw [quartic_energy hp,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := sum_le_sum (s := range X) (fun x _ =>
    fibre_bound (X := X) (A := A) hc hL hl (G (A+P*x)))
  rw [sum_const,smul_eq_mul,card_range] at hh
  exact_mod_cast hh

end
end A270706

namespace A270706
namespace Auxiliary
open Finset Real
open scoped ComplexConjugate
noncomputable abbrev e := A270706.wave

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L15-L16 (via LTS Wiki)
lemma e_zero : e 0 = 1 := by
  simp [e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L18-L23 (via LTS Wiki)
lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L25-L31 (via LTS Wiki)
lemma norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  unfold e wave
  have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L33-L37 (via LTS Wiki)
lemma e_neg (x : ℝ) : e (-x) = conj (e x) := by
  have h1 : e (-x) * e x = 1 := by
    rw [← e_add, neg_add_cancel, e_zero]
  have h2 : conj (e x) * e x = 1 := by simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L39-L40 (via LTS Wiki)
lemma e_sub (x y : ℝ) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L42-L47 (via LTS Wiki)
lemma e_nat_mul (θ : ℝ) (n : ℕ) : e (θ * n) = (e θ) ^ n := by
  unfold e wave
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L49-L52 (via LTS Wiki)
lemma e_int_add_one (θ : ℝ) : e (θ + 1) = e θ := by
  rw [e_add]
  have h1 : e 1 = 1 := by simp [e, wave]
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L54-L56 (via LTS Wiki)
lemma e_int_sub_one (θ : ℝ) : e (θ - 1) = e θ := by
  have h := e_int_add_one (θ - 1)
  grind

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L58-L103 (via LTS Wiki)
lemma two_abs_le_norm_e_sub_one {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    2 * |θ| ≤ ‖e θ - 1‖ := by
  rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
  · have hz : θ = 0 := abs_eq_zero.mp h0.symm
    simp [hz]
  by_cases hq : |θ| ≤ 1 / 4
  · have hy_pos : 0 < 2 * Real.pi * |θ| := by positivity
    have hy_lt2 : 2 * Real.pi * |θ| < 2 := by nlinarith [Real.pi_lt_four]
    have hsin_pos : 2 * |θ| ≤ Real.sin (2 * Real.pi * |θ|) := by
      have hcube := Real.sin_gt_sub_cube hy_pos
      have hsq : (2 * Real.pi * |θ|) ^ 2 ≤ 4 := by nlinarith
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have him : |(e θ - 1).im| = Real.sin (2 * Real.pi * |θ|) := by
      unfold e wave
      have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      rcases le_or_gt 0 θ with hnn | hneg
      · grind
      · have hneg' : |θ| = -θ := abs_of_neg hneg
        have harg : 2 * Real.pi * θ = -(2 * Real.pi * |θ|) := by rw [hneg']; ring
        rw [harg, Real.sin_neg, abs_neg, abs_of_nonneg (by linarith [hsin_pos, abs_nonneg θ])]
    calc 2 * |θ| ≤ Real.sin (2 * Real.pi * |θ|) := hsin_pos
      _ = |(e θ - 1).im| := him.symm
      _ ≤ ‖e θ - 1‖ := Complex.abs_im_le_norm _
  · push Not at hq
    have hlo : Real.pi / 2 ≤ 2 * Real.pi * |θ| := by nlinarith [Real.pi_pos]
    have hhi : 2 * Real.pi * |θ| ≤ Real.pi := by nlinarith
    have hcos_abs : Real.cos (2 * Real.pi * |θ|) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hlo (by linarith [Real.pi_pos])
    have hcos_eq : Real.cos (2 * Real.pi * θ) = Real.cos (2 * Real.pi * |θ|) := by
      rcases le_or_gt 0 θ with hnn | hneg
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg hneg, mul_neg, Real.cos_neg]
    have hre : (e θ - 1).re = Real.cos (2 * Real.pi * θ) - 1 := by
      unfold e wave
      have h : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [h, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have habs_re : 1 ≤ |(e θ - 1).re| := by grind
    calc 2 * |θ| ≤ 1 := by linarith
      _ ≤ |(e θ - 1).re| := habs_re
      _ ≤ ‖e θ - 1‖ := Complex.abs_re_le_norm _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L105-L125 (via LTS Wiki)
lemma fejer_bound (H : ℕ) {θ : ℝ} (hpos : 0 < |θ|) (hhi : |θ| ≤ 1 / 2) :
    ‖∑ h ∈ range H, (e θ) ^ h‖ ^ 2 ≤ 1 / θ ^ 2 := by
  have hmul : (∑ h ∈ range H, (e θ) ^ h) * (e θ - 1) = (e θ) ^ H - 1 := geom_sum_mul (e θ) H
  have htop : ‖(e θ) ^ H - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ H - 1‖ ≤ ‖(e θ) ^ H‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖e θ‖ ^ H + 1 := by simp
      _ = 2 := by rw [norm_e, one_pow]; norm_num
  have hbot : 2 * |θ| ≤ ‖e θ - 1‖ := two_abs_le_norm_e_sub_one hhi
  have hprod : ‖∑ h ∈ range H, (e θ) ^ h‖ * (2 * |θ|) ≤ 2 := by
    calc ‖∑ h ∈ range H, (e θ) ^ h‖ * (2 * |θ|)
        ≤ ‖∑ h ∈ range H, (e θ) ^ h‖ * ‖e θ - 1‖ :=
          mul_le_mul_of_nonneg_left hbot (norm_nonneg _)
      _ = ‖(∑ h ∈ range H, (e θ) ^ h) * (e θ - 1)‖ := (norm_mul _ _).symm
      _ = ‖(e θ) ^ H - 1‖ := by rw [hmul]
      _ ≤ 2 := htop
  have hle : ‖∑ h ∈ range H, (e θ) ^ h‖ ≤ 1 / |θ| := by
    rw [le_div_iff₀ hpos]
    grind
  have hsq : ‖∑ h ∈ range H, (e θ) ^ h‖ ^ 2 ≤ (1 / |θ|) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  simpa [div_pow, sq_abs] using hsq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L127-L150 (via LTS Wiki)
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ m ∈ Icc 1 N, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have aux : ∀ k : ℕ, ∑ m ∈ Icc 1 (k + 1), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 - 1 / ((k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hsplit : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by grind
      rw [hsplit, sum_insert (by simp)]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : (1 : ℝ) / (((k + 2 : ℕ) : ℝ) ^ 2) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        push_cast
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        grind
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast]
      linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hk := aux k
  have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L152-L185 (via LTS Wiki)
lemma ray_sum_le {ι : Type*} [DecidableEq ι] (U : Finset ι) (N : ℕ) (y : ι → ℝ)
    (hlo : ∀ x ∈ U, 1 ≤ y x) (hhi : ∀ x ∈ U, y x ≤ N)
    (hsep : ∀ x ∈ U, ∀ z ∈ U, x ≠ z → 1 ≤ |y x - y z|) :
    ∑ x ∈ U, (1 : ℝ) / (y x) ^ 2 ≤ 2 := by
  let m : ι → ℕ := fun x => ⌊y x⌋₊
  have hm_mem : ∀ x ∈ U, m x ∈ Icc 1 N := by
    intro x hx
    rw [mem_Icc]
    refine ⟨(Nat.le_floor_iff (by linarith [hlo x hx])).mpr (by simpa using hlo x hx), ?_⟩
    exact Nat.floor_le_of_le (hhi x hx)
  have hm_inj : Set.InjOn m (U : Set ι) := by
    intro x hx z hz heq
    by_contra hne
    have hxU : x ∈ U := mem_coe.mp hx
    have hzU : z ∈ U := mem_coe.mp hz
    have hx_lo : (m x : ℝ) ≤ y x := Nat.floor_le (by linarith [hlo x hxU])
    have hx_hi : y x < (m x : ℝ) + 1 := Nat.lt_floor_add_one (y x)
    have hz_lo : (m z : ℝ) ≤ y z := Nat.floor_le (by linarith [hlo z hzU])
    have hz_hi : y z < (m z : ℝ) + 1 := Nat.lt_floor_add_one (y z)
    grind
  have hterm : ∀ x ∈ U, (1 : ℝ) / (y x) ^ 2 ≤ (1 : ℝ) / ((m x : ℝ) ^ 2) := by
    intro x hx
    have hm1 : 1 ≤ m x := (mem_Icc.mp (hm_mem x hx)).1
    have hm_pos : (0 : ℝ) < (m x : ℝ) := by exact_mod_cast hm1
    have hm_le : (m x : ℝ) ≤ y x := Nat.floor_le (by linarith [hlo x hx])
    exact one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) (pow_le_pow_left₀ hm_pos.le hm_le 2)
  calc ∑ x ∈ U, (1 : ℝ) / (y x) ^ 2
      ≤ ∑ x ∈ U, (1 : ℝ) / ((m x : ℝ) ^ 2) := sum_le_sum hterm
    _ = ∑ n ∈ U.image m, (1 : ℝ) / ((n : ℝ) ^ 2) :=
          (sum_image (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) hm_inj).symm
    _ ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        grind
    _ ≤ 2 := sum_inv_sq_le_two N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L187-L293 (via LTS Wiki)
lemma row_kernel_sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (N : ℕ) (hN : 0 < N)
    (α : ι → ℝ)
    (h01 : ∀ x ∈ J, 0 < α x ∧ α x < 1)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 / (N : ℝ) ≤ |α x - α y| ∧ 1 / (N : ℝ) ≤ 1 - |α x - α y|)
    {j : ι} (hj : j ∈ J) :
    ∑ k ∈ J, ‖∑ h ∈ range (2 * N), (e (α k - α j)) ^ h‖ ^ 2 ≤ 8 * (N : ℝ) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let β : ι → ℝ := fun k =>
    if α k - α j > 1 / 2 then α k - 1
    else if α j - α k > 1 / 2 then α k + 1
    else α k
  have hβj : β j = α j := by grind
  have hβ_eq_e : ∀ k, e (β k - α j) = e (α k - α j) := by
    intro k
    dsimp only [β]
    split_ifs with h1 h2
    · rw [show α k - 1 - α j = (α k - α j) - 1 by ring, e_int_sub_one]
    · rw [show α k + 1 - α j = (α k - α j) + 1 by ring, e_int_add_one]
    · rfl
  have hβ_half : ∀ k ∈ J, |β k - α j| ≤ 1 / 2 := by grind
  have hβ_cases : ∀ w, (β w = α w - 1 ∧ 1 / 2 < α w - α j) ∨
      (β w = α w + 1 ∧ 1 / 2 < α j - α w) ∨
      (β w = α w ∧ α w - α j ≤ 1 / 2 ∧ α j - α w ≤ 1 / 2) := by
    intro w
    dsimp only [β]
    split_ifs with h1 h2
    · exact Or.inl ⟨rfl, h1⟩
    · grind
    · grind
  have hβ_sep : ∀ x ∈ J, ∀ z ∈ J, x ≠ z → 1 / (N : ℝ) ≤ |β x - β z| := by grind
  let K : ι → ℝ := fun k => ‖∑ h ∈ range (2 * N), (e (α k - α j)) ^ h‖ ^ 2
  rw [← add_sum_erase J K hj]
  have hdiag : K j = 4 * (N : ℝ) ^ 2 := by
    have hsum : ∑ _h ∈ range (2 * N), (e (α j - α j)) ^ _h = ((2 * N : ℕ) : ℂ) := by
      simp
    dsimp only [K]
    rw [hsum, Complex.norm_natCast]
    grind
  let U := (J.erase j).filter (fun k => α j < β k)
  let L := (J.erase j).filter (fun k => β k ≤ α j)
  have hpart : ∑ k ∈ J.erase j, K k = (∑ k ∈ U, K k) + (∑ k ∈ L, K k) := by
    have h := sum_filter_add_sum_filter_not (J.erase j) (fun k => α j < β k) K
    simpa [U, L, not_lt] using h.symm
  have hK_le : ∀ k ∈ J.erase j, K k ≤ (N : ℝ) ^ 2 * ((1 : ℝ) / ((N : ℝ) * |β k - α j|) ^ 2) := by
    intro k hk
    obtain ⟨hk_ne, hkJ⟩ := mem_erase.mp hk
    have hsep_kj : 1 / (N : ℝ) ≤ |β k - α j| := by grind
    have hpos : 0 < |β k - α j| := lt_of_lt_of_le (by positivity) hsep_kj
    have hfb := fejer_bound (2 * N) hpos (hβ_half k hkJ)
    dsimp only [K]
    simp_rw [← hβ_eq_e k]
    refine hfb.trans_eq ?_
    grind
  have hU_sum : ∑ k ∈ U, K k ≤ 2 * (N : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ U, K k ≤ (N : ℝ) ^ 2 * ∑ k ∈ U, (1 : ℝ) / ((N : ℝ) * (β k - α j)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      grind
    have hray : ∑ k ∈ U, (1 : ℝ) / ((N : ℝ) * (β k - α j)) ^ 2 ≤ 2 := by
      refine ray_sum_le U N (fun k => (N : ℝ) * (β k - α j)) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkE, hk_gt⟩ := mem_filter.mp hk
        obtain ⟨hk_ne, hkJ⟩ := mem_erase.mp hkE
        have h := hβ_sep k hkJ j hj hk_ne
        rw [hβj, abs_of_pos (sub_pos.mpr hk_gt)] at h
        linarith [(div_le_iff₀ hN_pos).mp h]
      · intro k hk
        obtain ⟨hkE, _⟩ := mem_filter.mp hk
        have hh := (abs_le.mp (hβ_half k (mem_erase.mp hkE).2)).2
        nlinarith
      · intro x hx z hz hne
        have hxJ := (mem_erase.mp (mem_filter.mp hx).1).2
        have hzJ := (mem_erase.mp (mem_filter.mp hz).1).2
        have h := hβ_sep x hxJ z hzJ hne
        have hmul : (N : ℝ) * (β x - α j) - (N : ℝ) * (β z - α j) = (N : ℝ) * (β x - β z) := by ring
        rw [hmul, abs_mul, abs_of_pos hN_pos]
        linarith [(div_le_iff₀ hN_pos).mp h]
    nlinarith
  have hL_sum : ∑ k ∈ L, K k ≤ 2 * (N : ℝ) ^ 2 := by
    have h1 : ∑ k ∈ L, K k ≤ (N : ℝ) ^ 2 * ∑ k ∈ L, (1 : ℝ) / ((N : ℝ) * (α j - β k)) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      grind
    have hray : ∑ k ∈ L, (1 : ℝ) / ((N : ℝ) * (α j - β k)) ^ 2 ≤ 2 := by
      refine ray_sum_le L N (fun k => (N : ℝ) * (α j - β k)) ?_ ?_ ?_
      · intro k hk
        obtain ⟨hkE, hk_le⟩ := mem_filter.mp hk
        obtain ⟨hk_ne, hkJ⟩ := mem_erase.mp hkE
        have h := hβ_sep k hkJ j hj hk_ne
        rw [hβj] at h
        have habs : |β k - α j| = α j - β k := by grind
        rw [habs] at h
        linarith [(div_le_iff₀ hN_pos).mp h]
      · intro k hk
        obtain ⟨hkE, _⟩ := mem_filter.mp hk
        have hh := (abs_le.mp (hβ_half k (mem_erase.mp hkE).2)).1
        nlinarith
      · intro x hx z hz hne
        have hxJ := (mem_erase.mp (mem_filter.mp hx).1).2
        have hzJ := (mem_erase.mp (mem_filter.mp hz).1).2
        have h := hβ_sep x hxJ z hzJ hne
        have hmul : (N : ℝ) * (α j - β x) - (N : ℝ) * (α j - β z) = -((N : ℝ) * (β x - β z)) := by ring
        rw [hmul, abs_neg, abs_mul, abs_of_pos hN_pos]
        linarith [(div_le_iff₀ hN_pos).mp h]
    nlinarith
  rw [hdiag, hpart]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1109.erdos_1109.variants.konyagin_upper.R1.H1.R1.H2.R1.H2.lean#L295-L464 (via LTS Wiki)
lemma general_large_sieve {ι : Type*} [DecidableEq ι] (J : Finset ι)
    (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (α : ι → ℝ)
    (h01 : ∀ x ∈ J, 0 < α x ∧ α x < 1)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → 1 / (N : ℝ) ≤ |α x - α y| ∧ 1 / (N : ℝ) ≤ 1 - |α x - α y|) :
    ∑ j ∈ J, ‖∑ a ∈ A, e (α j * a)‖ ^ 2 ≤ 8 * (N : ℝ) * A.card := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  let v : ι → ℂ := fun j => ∑ a ∈ A, e (α j * a)
  let S : ℝ := ∑ j ∈ J, ‖v j‖ ^ 2
  change S ≤ 8 * (N : ℝ) * A.card
  by_cases hS0 : S ≤ 0
  · nlinarith
  push Not at hS0
  let g : ℕ → ℂ := fun a => ∑ j ∈ J, conj (v j) * e (α j * a)
  have hS_complex : ((S : ℝ) : ℂ) = ∑ a ∈ A, g a := by
    dsimp only [S, g]
    push_cast
    have hv : ∀ j ∈ J, (‖v j‖ : ℂ) ^ 2 = conj (v j) * v j := by simp [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [sum_congr rfl hv]
    simp only [v, mul_sum]
    exact sum_comm
  have hS_le_sum : S ≤ ∑ a ∈ A, ‖g a‖ := by
    have h1 : S = ‖((S : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hS0.le]
    rw [h1, hS_complex]
    exact norm_sum_le A g
  have hcs : (∑ a ∈ A, ‖g a‖) ^ 2 ≤ (A.card : ℝ) * ∑ a ∈ A, ‖g a‖ ^ 2 := by
    have h0 : 0 ≤ ∑ a ∈ A, ∑ b ∈ A, (‖g a‖ - ‖g b‖) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ A, ∑ b ∈ A, (‖g a‖ - ‖g b‖) ^ 2 =
        2 * (A.card : ℝ) * (∑ a ∈ A, ‖g a‖ ^ 2) - 2 * (∑ a ∈ A, ‖g a‖) ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← mul_sum, ← sum_mul]
      ring
    grind
  have hA_le_Icc : ∑ a ∈ A, ‖g a‖ ^ 2 ≤ ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  let G : ℕ × ℕ → ℝ := fun p =>
    ‖∑ j ∈ J, conj (v j) * e (α j * p.1) * conj (e (α j * p.2))‖ ^ 2
  have hfiber : (N : ℝ) * ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2 ≤
      ∑ p ∈ range (2 * N) ×ˢ range (2 * N), G p := by
    let Q : Finset (ℕ × ℕ) := Icc 1 N ×ˢ range N
    let φ : ℕ × ℕ → ℕ × ℕ := fun q => (q.2 + q.1, q.2)
    have hφ_inj : Set.InjOn φ (Q : Set (ℕ × ℕ)) := by aesop
    have hφ_sub : Q.image φ ⊆ range (2 * N) ×ˢ range (2 * N) := by grind
    have hG_φ : ∀ q ∈ Q, G (φ q) = ‖g q.1‖ ^ 2 := by
      rintro ⟨a, b⟩ _
      dsimp only [G, φ, g]
      congr 2
      refine sum_congr rfl fun j _ => ?_
      have hadd : e (α j * ((b + a : ℕ) : ℝ)) * conj (e (α j * b)) = e (α j * a) := by
        have h1 : α j * ((b + a : ℕ) : ℝ) = α j * a + α j * b := by push_cast; ring
        rw [h1, ← e_sub, add_sub_cancel_right]
      grind
    calc (N : ℝ) * ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2
        = ∑ a ∈ Icc 1 N, ∑ _b ∈ range N, ‖g a‖ ^ 2 := by
            simp [sum_const, nsmul_eq_mul, mul_sum]
      _ = ∑ q ∈ Q, ‖g q.1‖ ^ 2 := by simp [Q, sum_product]
      _ = ∑ q ∈ Q, G (φ q) := sum_congr rfl fun q hq => (hG_φ q hq).symm
      _ = ∑ p ∈ Q.image φ, G p := (sum_image hφ_inj).symm
      _ ≤ ∑ p ∈ range (2 * N) ×ˢ range (2 * N), G p :=
          sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ => sq_nonneg _
  let K : ι → ι → ℝ := fun j k => ‖∑ h ∈ range (2 * N), (e (α k - α j)) ^ h‖ ^ 2
  have hK_symm : ∀ j k, K j k = K k j := by
    intro j k
    dsimp only [K]
    have hconj : ∑ h ∈ range (2 * N), (e (α j - α k)) ^ h =
        conj (∑ h ∈ range (2 * N), (e (α k - α j)) ^ h) := by
      rw [map_sum]
      refine sum_congr rfl fun h _ => ?_
      rw [map_pow, ← e_neg, neg_sub]
    rw [hconj, RCLike.norm_conj]
  have hdouble_expand : ∑ p ∈ range (2 * N) ×ˢ range (2 * N), G p ≤
      ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ * ‖v k‖ * K j k := by
    have hG_re : ∀ p : ℕ × ℕ, G p =
        (∑ j ∈ J, ∑ k ∈ J, v j * conj (v k) *
          (e (α k - α j)) ^ p.1 * conj ((e (α k - α j)) ^ p.2)).re := by
      intro p
      dsimp only [G]
      have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (conj z * z).re := by grind [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hnorm]
      congr 1
      rw [map_sum, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have h1 : ∀ m : ℕ, conj (e (α j * m)) * e (α k * m) = (e (α k - α j)) ^ m := by
        intro m
        rw [← e_nat_mul, mul_comm (conj _), ← e_sub]
        ring
      have h2 : e (α j * p.2) * conj (e (α k * p.2)) = conj ((e (α k - α j)) ^ p.2) := by grind [RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc v j * conj (e (α j * p.1)) * e (α j * p.2) *
            (conj (v k) * e (α k * p.1) * conj (e (α k * p.2)))
          = v j * conj (v k) * (conj (e (α j * p.1)) * e (α k * p.1)) *
              (e (α j * p.2) * conj (e (α k * p.2))) := by ring
        _ = v j * conj (v k) * (e (α k - α j)) ^ p.1 * conj ((e (α k - α j)) ^ p.2) := by grind
    simp_rw [hG_re]
    rw [sum_product]
    simp_rw [← Complex.re_sum]
    have hswap : (∑ h₁ ∈ range (2 * N), ∑ h₂ ∈ range (2 * N),
        ∑ j ∈ J, ∑ k ∈ J, v j * conj (v k) *
          (e (α k - α j)) ^ h₁ * conj ((e (α k - α j)) ^ h₂)) =
        ∑ j ∈ J, ∑ k ∈ J, v j * conj (v k) * ((K j k : ℝ) : ℂ) := by
      rw [sum_comm]
      conv_lhs =>
        arg 2
        ext h₂
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      conv_lhs =>
        arg 2
        ext h₂
        rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      have hprod : ∀ (c z : ℂ),
          (∑ h₁ ∈ range (2 * N), ∑ h₂ ∈ range (2 * N), c * z ^ h₁ * conj (z ^ h₂)) =
          c * ((∑ h₁ ∈ range (2 * N), z ^ h₁) * conj (∑ h₂ ∈ range (2 * N), z ^ h₂)) := by
        intro c z
        rw [map_sum, sum_mul, mul_sum]
        refine sum_congr rfl fun h₁ _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun h₂ _ => by ring
      rw [hprod (v j * conj (v k)) (e (α k - α j))]
      congr 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hswap, Complex.re_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Complex.re_sum]
    refine sum_le_sum fun k _ => ?_
    calc (v j * conj (v k) * (K j k : ℂ)).re
        ≤ ‖v j * conj (v k) * (K j k : ℂ)‖ := Complex.re_le_norm _
      _ = ‖v j‖ * ‖v k‖ * K j k := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (sq_nonneg _)]
  have hschur : ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ * ‖v k‖ * K j k ≤ 8 * (N : ℝ) ^ 2 * S := by
    have h2 : 2 * ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ * ‖v k‖ * K j k ≤
        ∑ j ∈ J, ∑ k ∈ J, (‖v j‖ ^ 2 + ‖v k‖ ^ 2) * K j k := by
      rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      have hnn : 0 ≤ K j k := sq_nonneg _
      have hab : 2 * (‖v j‖ * ‖v k‖) ≤ ‖v j‖ ^ 2 + ‖v k‖ ^ 2 := by
        nlinarith [sq_nonneg (‖v j‖ - ‖v k‖)]
      nlinarith
    have hsymm_sum : ∑ j ∈ J, ∑ k ∈ J, ‖v k‖ ^ 2 * K j k =
        ∑ j ∈ J, ∑ k ∈ J, ‖v j‖ ^ 2 * K j k := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      rw [hK_symm]
    have hsplit_sum : ∑ j ∈ J, ∑ k ∈ J, (‖v j‖ ^ 2 + ‖v k‖ ^ 2) * K j k =
        2 * ∑ j ∈ J, ‖v j‖ ^ 2 * (∑ k ∈ J, K j k) := by
      simp only [add_mul, sum_add_distrib]
      rw [hsymm_sum]
      simp only [← mul_sum]
      ring
    have hrow : ∑ j ∈ J, ‖v j‖ ^ 2 * (∑ k ∈ J, K j k) ≤ 8 * (N : ℝ) ^ 2 * S := by
      dsimp only [S]
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hr := row_kernel_sum J N hN α h01 hsep hj
      nlinarith
    grind
  have hchain2 : ∑ a ∈ Icc 1 N, ‖g a‖ ^ 2 ≤ 8 * (N : ℝ) * S := by
    nlinarith
  nlinarith
end Auxiliary
end A270706

namespace A270706
open Finset
noncomputable section

def denoms (P D : ℕ) := (Icc 1 D).filter fun q => q.Coprime P
def nums (q : ℕ) := (Ico 1 q).filter fun a => a.Coprime q
def freqs (P D : ℕ) := (denoms P D).sigma nums
def multipleFreqs (P D : ℕ) :=
  (freqs P D).sigma (fun w => denoms P (D/w.1))
def raw (P D : ℕ) := (denoms P D).sigma (fun d => Ico 1 d)

abbrev Fr := (_q : ℕ) × ℕ
abbrev MF := (_w : Fr) × ℕ
def expandFrac (z : MF) : Fr := ⟨z.2*z.1.1,z.2*z.1.2⟩

lemma mem_den {q P D : ℕ} :
    q ∈ denoms P D ↔ (0 < q ∧ q ≤ D) ∧ q.Coprime P := by
  simp [denoms,Nat.succ_le_iff]
lemma mem_num {q a : ℕ} : a ∈ nums q ↔ (0 < a ∧ a < q) ∧ a.Coprime q := by
  simp [nums,Nat.succ_le_iff]

lemma reduced_mem {q a u P D : ℕ} :
    (⟨⟨q,a⟩,u⟩ : MF) ∈ multipleFreqs P D ↔
      ((0 < q ∧ q ≤ D) ∧ q.Coprime P) ∧
      ((0 < a ∧ a < q) ∧ a.Coprime q) ∧
      ((0 < u ∧ u ≤ D/q) ∧ u.Coprime P) := by
  simp [multipleFreqs,freqs,mem_den,mem_num,and_assoc]

lemma raw_mem {d a P D : ℕ} : (⟨d,a⟩ : Fr) ∈ raw P D ↔
    ((0 < d ∧ d ≤ D) ∧ d.Coprime P) ∧ (0 < a ∧ a < d) := by
  simp [raw,mem_den,Nat.succ_le_iff]

lemma expand_mem {P D : ℕ} {z : MF} (hz : z ∈ multipleFreqs P D) :
    expandFrac z ∈ raw P D := by
  obtain ⟨⟨q,a⟩,u⟩ := z
  obtain ⟨⟨⟨hq,_⟩,hqP⟩,⟨⟨ha,haq⟩,_⟩,⟨hu,huq⟩,huP⟩ := reduced_mem.mp hz
  exact raw_mem.mpr ⟨⟨⟨Nat.mul_pos hu hq,(Nat.le_div_iff_mul_le hq).mp huq⟩,
    Nat.coprime_mul_iff_left.mpr ⟨huP,hqP⟩⟩, Nat.mul_pos hu ha,
      Nat.mul_lt_mul_of_pos_left haq hu⟩

lemma expand_injective {P D : ℕ} :
    Set.InjOn expandFrac (↑(multipleFreqs P D) : Set MF) := by
  rintro ⟨⟨q,a⟩,u⟩ h ⟨⟨r,b⟩,v⟩ g e
  obtain ⟨_,⟨_,ha⟩,⟨hu,_⟩,_⟩ := reduced_mem.mp h
  obtain ⟨_,⟨_,hb⟩,⟨hv,_⟩,_⟩ := reduced_mem.mp g
  have e1 : u*q = v*r := congrArg Sigma.fst e
  have e2 : u*a = v*b := congrArg (fun w : Fr => w.2) e
  have h1 := congrArg₂ Nat.gcd e2 e1
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,ha.gcd_eq_one,hb.gcd_eq_one,mul_one,mul_one] at h1
  subst v
  rw [Nat.eq_of_mul_eq_mul_left hu e1,Nat.eq_of_mul_eq_mul_left hu e2]


lemma expand_surjective {P D : ℕ} :
    ∀ w ∈ raw P D, ∃ z ∈ multipleFreqs P D, expandFrac z = w := by
  rintro ⟨d,a⟩ hw
  obtain ⟨⟨⟨hd,hD⟩,hc⟩,ha,had⟩ := raw_mem.mp hw
  let u := Nat.gcd a d
  have hu : 0 < u := Nat.gcd_pos_of_pos_left _ ha
  have h1 : u ∣ a := Nat.gcd_dvd_left a d
  have h2 : u ∣ d := Nat.gcd_dvd_right a d
  have hp := Nat.div_pos (Nat.le_of_dvd hd h2) hu
  have hh : u.Coprime P ∧ (d/u).Coprime P := by
    rw [←Nat.coprime_mul_iff_left,Nat.mul_div_cancel' h2]
    exact hc
  refine ⟨⟨⟨d/u,a/u⟩,u⟩,reduced_mem.mpr ⟨⟨⟨hp,(Nat.div_le_self ..).trans hD⟩,hh.2⟩,
    ⟨⟨Nat.div_pos (Nat.le_of_dvd ha h1) hu,Nat.div_lt_div_of_lt_of_dvd h2 had⟩,
      Nat.coprime_div_gcd_div_gcd hu⟩,⟨hu,?_⟩,hh.1⟩,?_⟩
  · rw [Nat.le_div_iff_mul_le hp,Nat.mul_div_cancel' h2]; exact hD
  · simp only [expandFrac,Nat.mul_div_cancel' h2,Nat.mul_div_cancel' h1]

def mainWeight (P D : ℕ) : ℝ := ∑ u ∈ denoms P D, (chi u : ℝ)/u

def amp (P D q : ℕ) : ℝ := ((chi q : ℝ)/q) * mainWeight P (D/q)

def divisorWave (P D : ℕ) (m : ℤ) : ℤ :=
  ∑ d ∈ denoms P D, if (d:ℤ) ∣ m then chi d else 0

lemma transform_raw (P D : ℕ) (m : ℤ) :
    (divisorWave P D m : ℂ) = (mainWeight P D:ℂ) +
      ∑ w ∈ raw P D, (chi w.1:ℂ)/w.1*wave (w.2*((m:ℝ)/w.1)) := by
  unfold divisorWave mainWeight raw
  rw [Int.cast_sum,Complex.ofReal_sum,sum_sigma,←sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hp := (mem_den.mp hd).1.1
  have hw := wave_sum hp m
  rw [show range d = insert 0 (Ico 1 d) by ext i; simp; omega, sum_insert (by simp)] at hw
  simp only [Nat.cast_zero,zero_mul,wave_zero] at hw
  dsimp only
  rw [←mul_sum,Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_natCast,
    show ∀ w : ℂ, (chi d:ℂ)/d + (chi d:ℂ)/d*w = (chi d:ℂ)/d*(1+w) by intro; ring,hw]
  split <;> simp [*, hp.ne']


lemma transform (P D : ℕ) (m : ℤ) :
    (divisorWave P D m : ℂ) = (mainWeight P D:ℂ) +
      ∑ w ∈ freqs P D, (amp P D w.1:ℂ)*wave (w.2*((m:ℝ)/w.1)) := by
  rw [transform_raw]
  congr 1
  let f := fun w : Fr => (chi w.1:ℂ)/w.1 * wave (w.2*((m:ℝ)/w.1))
  have e : ∑ z ∈ multipleFreqs P D, f (expandFrac z) = ∑ w ∈ raw P D, f w := by
    apply sum_bij (fun z _ => expandFrac z) (fun z h => expand_mem h)
    · exact fun _ hx _ hy e => expand_injective hx hy e
    · intro b hb; obtain ⟨z,hz,he⟩ := expand_surjective b hb; exact ⟨z,hz,he⟩
    · exact fun _ _ => rfl
  rw [←e,multipleFreqs,sum_sigma]
  refine sum_congr rfl fun w hw => ?_
  unfold amp mainWeight
  rw [Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun u hu => ?_
  dsimp only [f,expandFrac]
  rw [chi_mul]
  push_cast
  have hu0 := (mem_den.mp hu).1.1
  have hu' : (0:ℝ) < u := by exact_mod_cast hu0
  rw [show (u:ℝ)*w.2*((m:ℝ)/(u*w.1)) = w.2*((m:ℝ)/w.1) by
    rw [mul_comm (u:ℝ) (w.1:ℝ),←div_div,mul_comm (u:ℝ) (w.2:ℝ),mul_assoc,mul_div_cancel₀ _ hu'.ne']]
  ring


def phase (P : ℕ) (w : Fr) : ℝ :=
  (((P*w.2) % w.1 : ℕ):ℝ)/w.1

def term (P A Y j x : ℕ) : ℤ := Y + (P:ℤ)*j - G (A+P*x)

lemma split_wave {P A Y j x : ℕ} {w : Fr} (hq : 0 < w.1) :
    wave (w.2*((term P A Y j x:ℝ)/w.1)) =
      wave (w.2*((Y:ℝ)/w.1)) * wave (phase P w*j) *
        wave (w.2*(-(G (A+P*x):ℝ)/w.1)) := by
  have e : wave ((((P*w.2/w.1)*j:ℕ):ℝ)) = 1 :=
    (wave_one_iff _).mpr ⟨((P*w.2/w.1)*j:ℕ),by push_cast; rfl⟩
  have hq' : (0:ℝ) < w.1 := by positivity
  have he : (w.1:ℝ)*(P*w.2/w.1:ℕ)+((P*w.2)%w.1:ℕ) = (P:ℝ)*w.2 := by
    exact_mod_cast Nat.div_add_mod (P*w.2) w.1
  rw [←wave_add,←wave_add,←mul_one (wave (_+_ : ℝ)),←e,←wave_add]
  congr 1
  unfold phase term
  push_cast
  field_simp
  linear_combination -(j:ℝ) * he

def coeff (P D X A Y : ℕ) (w : Fr) : ℂ :=
  (amp P D w.1:ℂ)*wave (w.2*((Y:ℝ)/w.1))*quarticSum X A P w.1 w.2

lemma block_transform (P D X A Y j : ℕ) :
    (∑ x ∈ range X, (divisorWave P D (term P A Y j x) : ℂ)) =
      (X:ℂ)*mainWeight P D +
      ∑ w ∈ freqs P D, coeff P D X A Y w * wave (phase P w * j) := by
  simp_rw [transform]
  rw [sum_add_distrib, sum_const,card_range,nsmul_eq_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have hq := (mem_den.mp (mem_sigma.mp hw).1).1.1
  unfold coeff quarticSum
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [split_wave hq]
  ring

end
end A270706

namespace A270706
open Finset
noncomputable section

lemma freq_mem {w : Fr} {P D : ℕ} (h : w ∈ freqs P D) :
    ((0 < w.1 ∧ w.1 ≤ D) ∧ w.1.Coprime P) ∧
    ((0 < w.2 ∧ w.2 < w.1) ∧ w.2.Coprime w.1) :=
  ⟨mem_den.mp (mem_sigma.mp h).1,mem_num.mp (mem_sigma.mp h).2⟩

lemma num_prop {w : Fr} {P D : ℕ} (h : w ∈ freqs P D) :
    0 < P*w.2%w.1 ∧ P*w.2%w.1 < w.1 ∧ (P*w.2%w.1).Coprime w.1 := by
  obtain ⟨⟨⟨hq,_⟩,hc⟩,⟨ha,hb⟩,hc'⟩ := freq_mem h
  have he : (P*w.2%w.1).Coprime w.1 := by
    rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec]
    exact (hc.mul_right hc'.symm).gcd_eq_one
  refine ⟨?_,Nat.mod_lt _ hq,he⟩
  by_contra! hle
  rw [Nat.eq_zero_of_le_zero hle,Nat.coprime_zero_left] at he
  omega

lemma phase_bounds {w : Fr} {P D : ℕ} (h : w ∈ freqs P D) :
    0 < phase P w ∧ phase P w < 1 := by
  obtain ⟨ha,hb,_⟩ := num_prop h
  have hq : (0:ℝ)<w.1 := by exact_mod_cast (freq_mem h).1.1.1
  unfold phase
  exact ⟨by positivity, (div_lt_one hq).mpr (by exact_mod_cast hb)⟩

lemma det_ne {u v : Fr} {P D : ℕ} (hu : u ∈ freqs P D) (hv : v ∈ freqs P D)
    (hne : u ≠ v) :
    (P*u.2%u.1)*v.1 ≠ (P*v.2%v.1)*u.1 := by
  intro e
  have h1 := (num_prop hu).2.2.symm
  have h2 := (num_prop hv).2.2.symm
  have ed : u.1 = v.1 := by
    apply Nat.dvd_antisymm
    · exact h1.dvd_of_dvd_mul_left ⟨_,e.trans (mul_comm ..)⟩
    · exact h2.dvd_of_dvd_mul_left ⟨_,e.symm.trans (mul_comm ..)⟩
  obtain ⟨q,a⟩ := u
  obtain ⟨r,b⟩ := v
  change q = r at ed
  subst r
  apply hne
  have he : P*a ≡ P*b [MOD q] :=
    Nat.eq_of_mul_eq_mul_right (freq_mem hu).1.1.1 e
  have hh := Nat.ModEq.cancel_left_of_coprime (freq_mem hu).1.2.gcd_eq_one he
  have hab : a = b := hh.eq_of_lt_of_lt (freq_mem hu).2.1.2 (freq_mem hv).2.1.2
  rw [hab]


lemma sep_pos {a b q r N : ℕ} (ha : 0 < a) (hb : b < r)
    (hq : 0 < q) (hr : 0 < r) (hne : a*r < b*q) (hN : q*r ≤ N) :
    1/(N:ℝ) ≤ (b:ℝ)/r - (a:ℝ)/q ∧ 1/(N:ℝ) ≤ 1-((b:ℝ)/r - (a:ℝ)/q) := by
  have hq' : (0:ℝ)<q := by positivity
  have hr' : (0:ℝ)<r := by positivity
  have e : 1/(N:ℝ) ≤ 1/((q:ℝ)*r) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hN
  have hle : (a:ℝ)*r+1 ≤ (b:ℝ)*q := by exact_mod_cast hne
  have hle' : (b:ℝ)*q+1 ≤ (q:ℝ)*r := by
    exact_mod_cast (by rw [mul_comm q r]; exact Nat.mul_lt_mul_of_pos_right hb hq :
      b*q+1 ≤ q*r)
  constructor
  · apply e.trans; field_simp; linarith
  · apply e.trans; field_simp; linarith [show 0 ≤ (a:ℝ)*r by positivity]

lemma phase_separated {u v : Fr} {P D N : ℕ} (h : D^2 ≤ N) (hu : u ∈ freqs P D)
    (hv : v ∈ freqs P D) (hne : u ≠ v) :
    1/(N:ℝ) ≤ |phase P u-phase P v| ∧ 1/(N:ℝ) ≤ 1-|phase P u-phase P v| := by
  have hN : u.1*v.1 ≤ N := by
    rw [sq] at h
    exact (Nat.mul_le_mul (freq_mem hu).1.1.2 (freq_mem hv).1.1.2).trans h
  have hu0 := (freq_mem hu).1.1.1
  have hv0 := (freq_mem hv).1.1.1
  rcases lt_or_gt_of_ne (det_ne hu hv hne) with h1|h2
  · have he := sep_pos (num_prop hu).1 (num_prop hv).2.1 hu0 hv0 h1 hN
    rw [abs_sub_comm,abs_of_nonneg (show 0 ≤ phase P v - phase P u from
      (by positivity : (0:ℝ) ≤ 1/N).trans he.1)]
    exact he
  · have he := sep_pos (num_prop hv).1 (num_prop hu).2.1 hv0 hu0 h2
      (by rwa [mul_comm] : v.1*u.1 ≤ N)
    rw [abs_of_nonneg (show 0 ≤ phase P u - phase P v from
      (by positivity : (0:ℝ) ≤ 1/N).trans he.1)]
    exact he

lemma spectral_bound {P D N : ℕ} (hN : 0 < N) (hD : D^2 ≤ N)
    {E : Finset ℕ} (hE : E ⊆ Icc 1 N)
    {J : Finset Fr} (hJ : J ⊆ freqs P D) (b : Fr → ℂ) :
    ‖∑ w ∈ J, b w * ∑ j ∈ E, wave (phase P w * j)‖^2 ≤
      (∑ w ∈ J, ‖b w‖^2) * (8*(N:ℝ)*E.card) := by
  let f := fun w => ∑ j ∈ E, wave (phase P w * j)
  have h := Auxiliary.general_large_sieve J N hN E hE (phase P)
    (fun _ hw => phase_bounds (hJ hw))
    (fun _ hu _ hv hn => phase_separated hD (hJ hu) (hJ hv) hn)
  have h0 : ‖∑ w ∈ J, b w * f w‖ ≤ ∑ w ∈ J, ‖b w‖*‖f w‖ := by
    simpa only [norm_mul] using norm_sum_le J (fun w => b w * f w)
  exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq J (fun w => ‖b w‖) (fun w => ‖f w‖)).trans
      (mul_le_mul_of_nonneg_left h (by positivity)))

end
end A270706

namespace A270706
open Finset Real
noncomputable section

lemma chi_abs (q : ℕ) : |(chi q:ℝ)| ≤ 1 := by
  unfold chi
  split_ifs <;> norm_num

lemma coeff_le {P D X A Y q : ℕ} {C : ℝ} (hC : |mainWeight P (D/q)| ≤ C) (i : ℕ) :
    ‖coeff P D X A Y ⟨q,i⟩‖ ≤ (C/q)*‖quarticSum X A P q i‖ := by
  simp only [coeff,amp,norm_mul,Auxiliary.norm_e,Complex.norm_real,Real.norm_eq_abs,
    mul_one,abs_div, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ 1/(q:ℝ)*C := mul_le_mul
      (div_le_div_of_nonneg_right (chi_abs q) (by positivity)) hC (abs_nonneg _) (by positivity)
    _ = _ := by ring

def fall (q : ℕ) : ℝ := 1/(q:ℝ)^(11/10:ℝ)

lemma tenth {q : ℕ} (hq : 0 < q) :
    ∃ L : ℕ, 0 < L ∧ L^10 ≤ q ∧ 1/((q:ℝ)*L) ≤ 2*fall q := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  let r := (q:ℝ)^(1/10:ℝ)
  have hr : 1 ≤ r := one_le_rpow hq' (by norm_num)
  have hl := (Nat.one_le_floor_iff r).mpr hr
  refine ⟨⌊r⌋₊,hl,?_,?_⟩
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith : 0 ≤ r)) 10
    unfold r at hh
    rw [← Real.rpow_mul_natCast (by positivity), show (1/10:ℝ)*↑(10:ℕ) = 1 by norm_num,
      Real.rpow_one] at hh
    exact_mod_cast hh
  · have hl' : (1:ℝ) ≤ ⌊r⌋₊ := by exact_mod_cast hl
    have hr' : r ≤ 2*⌊r⌋₊ := by linarith [Nat.lt_floor_add_one r]
    unfold fall
    rw [show (11/10:ℝ) = 1 + 1/10 by norm_num,Real.rpow_add (by positivity), Real.rpow_one]
    change 1/((q:ℝ)*⌊r⌋₊) ≤ 2*(1/((q:ℝ)*r))
    have hr0 : 0 < r := by linarith
    field_simp
    linarith

lemma coeff_row {P D X A Y q : ℕ} {C : ℝ} (hq : 0 < q) (hc : (4*P).Coprime q)
    (hC : |mainWeight P (D/q)| ≤ C) :
    ∑ i ∈ nums q, ‖coeff P D X A Y ⟨q,i⟩‖^2 ≤
      4*C^2*X*(1/(q:ℝ) + 2*X*fall q) := by
  obtain ⟨L,hL,hl,he⟩ := tenth hq
  have hq' : (0:ℝ) < q := by positivity
  have hL' : (0:ℝ) < L := by positivity
  have hh : ((X/L:ℕ):ℝ)/q ≤ 2*X*fall q := by
    calc
      _ ≤ ((X:ℝ)/L)/q := div_le_div_of_nonneg_right Nat.cast_div_le hq'.le
      _ = (X:ℝ)*(1/(q*L:ℝ)) := by ring
      _ ≤ (X:ℝ)*(2*fall q) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ i ∈ nums q, (C/q)^2*‖quarticSum X A P q i‖^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le hC i) 2
    _ ≤ (C/q)^2*((q:ℝ)*X*(4*((X/L:ℕ)+1:ℝ))) := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine le_trans ?_ (quartic_energy_bound hc hL hl X A)
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun i hi => mem_range.mpr (mem_num.mp hi).1.2
    _ = 4*C^2*X*(1/(q:ℝ) + ((X/L:ℕ):ℝ)/q) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hh _) (by positivity)


def TailSmall (B : ℕ) (ε : ℝ) := ∀ s : Finset ℕ, (∀ q ∈ s, B < q) → ∑ q ∈ s, fall q ≤ ε

lemma small_tail {ε : ℝ} (he : 0 < ε) : ∃ B : ℕ, TailSmall B ε := by
  have hc : Summable fall := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hc ε he
  refine ⟨s.sup id, fun t ht => ?_⟩
  have hd : Disjoint t s :=
    disjoint_left.mpr fun q hqt hqs => not_lt_of_ge (le_sup (f := id) hqs) (ht q hqt)
  have hh := hs t hd
  rw [Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh.le

lemma sum_recip {D : ℕ} {s : Finset ℕ} (hs : s ⊆ Icc 1 D) :
    ∑ q ∈ s, 1/(q:ℝ) ≤ 1+log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simp only [one_div]
  exact le_trans (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) h

def band (P B D : ℕ) := ((denoms P D).filter (B < ·)).sigma nums

lemma mem_band {P B D : ℕ} {w : Fr} :
    w ∈ band P B D ↔ w ∈ freqs P D ∧ B < w.1 := by
  simp [band,freqs,and_assoc,and_comm]

lemma band_energy {P B D K X A Y : ℕ} {C ε : ℝ} (hp : 4 ∣ P) (ht : TailSmall B ε)
    (hc : ∀ q ∈ denoms P K, B < q → |mainWeight P (D/q)| ≤ C) :
    ∑ w ∈ band P B K, ‖coeff P D X A Y w‖^2 ≤
      4*C^2*X*(1+log K + 2*X*ε) := by
  let s := (denoms P K).filter (B < ·)
  have h1 : s ⊆ Icc 1 K := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have h2 := ht s (fun q hq => (mem_filter.mp hq).2)
  rw [band,sum_sigma]
  calc
    _ ≤ ∑ q ∈ s, 4*C^2*X*(1/(q:ℝ)+2*X*fall q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqd,hqb⟩ := mem_filter.mp hq
      obtain ⟨⟨h,_⟩,hcop⟩ := mem_den.mp hqd
      exact coeff_row h ((hcop.symm.of_dvd_left hp).mul_left hcop.symm) (hc q hqd hqb)
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum]
      gcongr
      exact sum_recip h1


lemma freq_band {P B D : ℕ} (hp : ∀ q, 1 ≤ q → q ≤ B → q ∣ P) :
    freqs P D = band P B D := by
  ext w
  rw [mem_band,iff_comm,and_iff_left_iff_imp]
  intro h
  have ⟨⟨⟨hq,_⟩,hc⟩,⟨ha,haq⟩,_⟩ := freq_mem h
  by_contra! hb
  have h1 := hc.eq_one_of_dvd (hp _ hq hb)
  omega

def oscillation (P D X A Y : ℕ) (J : Finset Fr) (E : Finset ℕ) : ℂ :=
  ∑ w ∈ J, coeff P D X A Y w * ∑ j ∈ E, wave (phase P w * j)

lemma osc_energy {P D X A Y B K N : ℕ} {C ε : ℝ} {J : Finset Fr} {E : Finset ℕ}
    (hN : 0 < N) (hK : K^2 ≤ N) (hE : E ⊆ Icc 1 N)
    (hJ : J ⊆ band P B K) (hp : 4 ∣ P) (ht : TailSmall B ε)
    (hc : ∀ q ∈ denoms P K, B < q → |mainWeight P (D/q)| ≤ C) :
    ‖oscillation P D X A Y J E‖^2 ≤
      4*C^2*X*(1+log K + 2*X*ε) * (8*(N:ℝ)*E.card) := by
  have hs : J ⊆ freqs P K := fun w hw => (mem_band.mp (hJ hw)).1
  apply (spectral_bound hN hK hE hs (coeff P D X A Y)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans
  exact band_energy (D := D) (K := K) (X := X) (A := A) (Y := Y) hp ht hc

end
end A270706

namespace A270706
open Finset Filter
open scoped Topology
noncomputable section

def charSum (d : ℕ) : ℤ :=
  if d%8 = 0 ∨ d%8 = 7 then 0 else if 3 ≤ d%8 ∧ d%8 ≤ 4 then 2 else 1

lemma charSum_step (d : ℕ) : charSum (d+1) = charSum d + chi (d+1) := by
  have h : ∀ x : Fin 8, charSum (x.val+1) = charSum x.val + chi (x.val+1) := by decide
  have he := h ⟨d%8,by omega⟩
  unfold charSum chi at he ⊢
  simpa only [Nat.mod_add_mod,Nat.mod_mod] using he

lemma charSum_bds (d : ℕ) : 0 ≤ (charSum d:ℝ) ∧ (charSum d:ℝ) ≤ 2 := by
  unfold charSum
  split_ifs <;> norm_num

def remainder (d : ℕ) : ℝ := charSum d / ((d:ℝ)+1)
def balance (d : ℕ) : ℝ := mainWeight 1 d - remainder d

lemma weight_succ (d : ℕ) :
    mainWeight 1 (d+1) = mainWeight 1 d + (chi (d+1):ℝ)/(d+1) := by
  have hh (n : ℕ) : denoms 1 n = Icc 1 n := by ext; simp [denoms]
  simp only [mainWeight,hh]
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

lemma balance_step (d : ℕ) : balance (d+1) = balance d +
    (charSum (d+1):ℝ) * (1/((d:ℝ)+1)-1/(d+1+1)) := by
  unfold balance remainder
  rw [weight_succ,charSum_step]
  push_cast
  ring

lemma recip_drop (d : ℕ) : 0 ≤ 1/((d:ℝ)+1)-1/(d+1+1) := by
  apply sub_nonneg.mpr
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma balance_mono : Monotone balance := by
  refine monotone_nat_of_le_succ fun d => ?_
  rw [balance_step]
  exact le_add_of_nonneg_right (mul_nonneg (charSum_bds _).1 (recip_drop _))

lemma balance_upper (d : ℕ) : balance d ≤ 2-2/((d:ℝ)+1) := by
  induction d with
  | zero => simp [balance,remainder,charSum,mainWeight,denoms]
  | succ d ih =>
    rw [balance_step]
    push_cast
    have he := mul_le_mul_of_nonneg_right (charSum_bds (d+1)).2 (recip_drop d)
    simp only [div_eq_mul_inv] at he ih ⊢
    linarith


lemma weight_one_limit : ∃ c : ℝ, 0 < c ∧ Tendsto (mainWeight 1) atTop (𝓝 c) := by
  have hb : BddAbove (Set.range balance) := by
    refine ⟨2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (balance_upper n).trans (sub_le_self _ (by positivity))
  have hr : Tendsto remainder atTop (𝓝 0) := by
    have he : Tendsto (fun n : ℕ => 2 * (1/((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => div_nonneg (charSum_bds n).1 (by positivity)) ?_
    intro n
    simp only [remainder,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (charSum_bds n).2 (by positivity)
  refine ⟨⨆ i, balance i, ?_,?_⟩
  · apply lt_of_lt_of_le _ (le_ciSup hb 1)
    rw [show (1:ℕ) = 0+1 from rfl,balance_step]
    norm_num [balance,mainWeight,denoms,remainder,charSum]
  · simpa [balance] using (tendsto_atTop_ciSup balance_mono hb).add hr


lemma den_prime {p : ℕ} (hp : p.Prime) (P D q : ℕ) :
    q ∈ denoms (p*P) D ↔ q ∈ denoms P D ∧ ¬ p ∣ q := by
  simp only [mem_den, Nat.coprime_mul_iff_right,←hp.coprime_iff_not_dvd]
  rw [Nat.coprime_comm (m := p) (n := q)]
  tauto

lemma weight_remove {p P : ℕ} (hp : p.Prime) (hpP : ¬ p ∣ P) (D : ℕ) :
    mainWeight (p*P) D = mainWeight P D - ((chi p:ℝ)/p)*mainWeight P (D/p) := by
  have hs : denoms (p*P) D ⊆ denoms P D := fun q hq => ((den_prime hp P D q).mp hq).1
  have hd (q : ℕ) : q ∈ denoms P D \ denoms (p*P) D ↔ q ∈ denoms P D ∧ p ∣ q := by
    rw [Finset.mem_sdiff,den_prime hp]
    tauto
  have hc := hp.coprime_iff_not_dvd.mpr hpP
  have he (q : ℕ) : q ∈ denoms P (D/p) ↔ p*q ∈ denoms P D \ denoms (p*P) D := by
    rw [hd,mem_den,mem_den,Nat.coprime_mul_iff_left,Nat.le_div_iff_mul_le hp.pos,mul_comm q p]
    simp [Nat.mul_pos_iff_of_pos_left hp.pos]
    exact fun _ _ _ => hc
  unfold mainWeight
  rw [eq_sub_iff_add_eq,add_comm,←eq_sub_iff_add_eq,← sum_sdiff_eq_sub hs,mul_sum]
  apply sum_bij (fun q _ => p*q) (fun q hq => (he q).mp hq)
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro q hq
    obtain ⟨k,rfl⟩ := ((hd q).mp hq).2
    exact ⟨k,(he k).mpr hq,rfl⟩
  · intro q _
    rw [chi_mul]
    push_cast
    ring


lemma div_grows {p : ℕ} (hp : 0 < p) :
    Tendsto (fun d : ℕ => d/p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*p)] with d hd
  exact (Nat.le_div_iff_mul_le hp).mpr hd

theorem weight_limit (P : ℕ) (hP : 0 < P) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (mainWeight P) atTop (𝓝 c) := by
  induction P using Nat.recOnPrimePow with
  | zero => omega
  | one => exact weight_one_limit
  | prime_pow_mul a p n hp hpa hn ih =>
    have e : mainWeight (p^n*a) = mainWeight (p*a) := by
      funext D
      have e' : denoms (p^n*a) D = denoms (p*a) D := by
        ext u
        simp only [mem_den,Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff hn]
      unfold mainWeight
      rw [e']
    rw [e]
    obtain ⟨c,hc,hl⟩ := ih (Nat.pos_of_mul_pos_left hP)
    have hh : ((chi p:ℝ)/p) < 1 := by
      have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      rw [div_lt_one (by linarith : 0 < (p:ℝ))]
      exact ((le_abs_self _).trans (chi_abs p)).trans_lt hp'
    refine ⟨c - ((chi p:ℝ)/p)*c,sub_pos.mpr (mul_lt_of_lt_one_left hc hh),?_⟩
    rw [show mainWeight (p*a) = fun D => _ from funext (weight_remove hp hpa)]
    exact hl.sub ((hl.comp (div_grows hp.pos)).const_mul _)


theorem harmonic_weight_bounds {P : ℕ} (hP : 0 < P) :
    ∃ (w C : ℝ) (T : ℕ), 0 < w ∧ 0 < C ∧
    (∀ d, |mainWeight P d| ≤ C) ∧
    ∀ d ≥ T, w ≤ mainWeight P d ∧ |mainWeight P d| ≤ 4*w := by
  obtain ⟨c,hc,hl⟩ := weight_limit P hP
  obtain ⟨C,hC⟩ := hl.abs.bddAbove_range
  have hi := hl.abs.eventually_lt_const (show |c| < 2*c by rw [abs_of_pos hc]; linarith)
  have lo := hl.eventually_const_lt (show c/2 < c by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (lo.and hi)
  have ht := (hT T le_rfl).1
  have hcc (d) : |mainWeight P d| ≤ C := hC (Set.mem_range_self d)
  refine ⟨c/2,C,T,by positivity,?_,hcc,fun d hd => ⟨(hT d hd).1.le,?_⟩⟩
  · linarith [hcc T,le_abs_self (mainWeight P T)]
  · linarith [(hT d hd).2]

end
end A270706

namespace A270706
open Finset Real
noncomputable section

def block (P D X A Y : ℕ) (E : Finset ℕ) : ℂ :=
  ∑ j ∈ E, ∑ x ∈ range X, (divisorWave P D (term P A Y j x) : ℂ)

lemma block_split {P D K : ℕ} (hk : K ≤ D) (X A Y : ℕ) (E : Finset ℕ) :
    block P D X A Y E = E.card*(X:ℂ)*mainWeight P D +
      oscillation P D X A Y (freqs P K) E + oscillation P D X A Y (band P K D) E := by
  have hs : freqs P K ⊆ freqs P D := by
    intro w hw
    obtain ⟨⟨⟨hq,hkq⟩,hc⟩,ha⟩ := freq_mem hw
    exact mem_sigma.mpr ⟨mem_den.mpr ⟨⟨hq,hkq.trans hk⟩,hc⟩,mem_num.mpr ha⟩
  have he : freqs P D \ freqs P K = band P K D := by
    ext w
    rw [mem_sdiff,mem_band]
    simp only [freqs,mem_sigma,mem_den]
    exact and_congr_right fun ⟨⟨⟨hp,_⟩,hc⟩,ha⟩ => by simp [hp,hc,ha]
  unfold block oscillation
  simp_rw [block_transform]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_assoc,sum_comm,add_assoc]
  congr 1
  simp_rw [←mul_sum]
  rw [←he,add_comm,sum_sdiff hs]

lemma lower_osc {a b c d : ℂ} {w : ℝ} (he : a = b+c+d)
    (hb : w ≤ ‖b‖) (ha : ‖a‖ ≤ w/2) : w^2 ≤ 8*(‖c‖^2+‖d‖^2) := by
  have ht : w ≤ ‖a‖ + (‖c‖+‖d‖) := by
    apply hb.trans
    rw [show b = a-(c+d) by rw [he]; ring]
    exact (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have h1 : w ≤ 2*(‖c‖+‖d‖) := by linarith
  have h2 : 0 ≤ w := by linarith [norm_nonneg a]
  nlinarith [pow_le_pow_left₀ h2 h1 2,sq_nonneg (‖c‖-‖d‖)]


theorem block_bound {P D X A Y B K N R : ℕ} {E : Finset ℕ} {w C ε η : ℝ}
    (hN : 0 < N) (hx : 0 < X) (hk : K ≤ D) (hK : K^2 ≤ N) (hD : D^2 ≤ R*N)
    (hr : 0 < R) (hE : E ⊆ Icc 1 N) (he : 0 < E.card)
    (hp : 4 ∣ P) (hp' : ∀ q, 1 ≤ q → q ≤ B → q ∣ P)
    (ht : TailSmall B ε) (ht' : TailSmall K η)
    (hw : w ≤ mainWeight P D)
    (hl : ∀ q ∈ denoms P K, B < q → |mainWeight P (D/q)| ≤ 4*w)
    (hc : ∀ d, |mainWeight P d| ≤ C)
    (hs : ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2) :
    w^2*X*E.card ≤ 256*N*(16*w^2*(1+log K+2*X*ε) +
                            R*C^2*(1+log D+2*X*η)) := by
  have hb : E.card*(X:ℝ)*w ≤ ‖(E.card:ℂ)*X*mainWeight P D‖ := by
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw.trans (le_abs_self _)) (by positivity)
  have hi := lower_osc (block_split hk X A Y E (P := P)) hb hs
  have hlo := osc_energy (Y := Y) (X := X) (A := A) hN hK hE
    (freq_band (D := K) hp').subset hp ht hl
  have hs' : E ⊆ Icc 1 (R*N) := hE.trans (Icc_subset_Icc le_rfl (Nat.le_mul_of_pos_left _ hr))
  have hhi := osc_energy (Y := Y) (X := X) (A := A) (D := D)
    (Nat.mul_pos hr hN) hD hs' (Subset.refl (band P K D)) hp ht' (fun q _ _ => hc _)
  have h := hi.trans (mul_le_mul_of_nonneg_left (add_le_add hlo hhi) (by norm_num))
  push_cast at h
  apply le_of_mul_le_mul_right _ (show 0 < (X:ℝ)*E.card by positivity)
  linear_combination h


lemma budget {D K R X N : ℕ} {w C δ : ℝ}
    (hw : 0 < w) (hc : 0 < C) (hd : 0 < δ) (hr : 0 < R)
    (hk : 0 < K) (hkd : K ≤ D)
    (hX : 1024*(16*w^2+R*C^2)*(1+log D) ≤ w^2*δ*X) :
    256*N*(16*w^2*(1+log K+2*X*(δ/32768)) +
      R*C^2*(1+log D+2*X*(w^2*δ/(32768*R*C^2)))) ≤
      w^2*X*(δ*N) := by
  have hk' : log K ≤ log D := log_le_log (by positivity) (by exact_mod_cast hkd)
  have hr' : (0:ℝ)<R := by positivity
  have he : (R:ℝ)*C^2*(2*X*(w^2*δ/(32768*R*C^2))) = 2*X*(w^2*δ/32768) := by
    field_simp
  rw [show (R:ℝ)*C^2*(1+log D+2*X*(w^2*δ/(32768*R*C^2))) =
      R*C^2*(1+log D)+2*X*(w^2*δ/32768) by rw [mul_add,he]]
  have h : 0 ≤ (N:ℝ)*X*δ*w^2 := by positivity
  linear_combination (N:ℝ)/4 * hX + 4096*N*w^2 * hk' + 31/64 * h


def Rare (P R : ℕ) (w δ : ℝ) : Prop :=
  ∃ (T : ℕ) (U : ℝ), 0 < U ∧ ∀ {D X A Y N : ℕ} {E : Finset ℕ},
    T ≤ D → T ≤ N → 0 < N → 0 < X → D^2 ≤ R*N →
    U*(1+log D) ≤ X → E ⊆ Icc 1 N →
    ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2 → (E.card:ℝ) ≤ δ*N

theorem rare_modulus {δ : ℝ} (hd : 0 < δ) :
    ∃ B : ℕ, ∀ P : ℕ, 0 < P → 4 ∣ P → (∀ q, 1 ≤ q → q ≤ B → q ∣ P) →
    ∃ w : ℝ, 0 < w ∧ ∀ R : ℕ, 0 < R → Rare P R w δ := by
  obtain ⟨B,hB⟩ := small_tail (show 0 < δ/32768 by positivity)
  refine ⟨B,fun P hp hp4 hp' => ?_⟩
  obtain ⟨w,C,T,hw,hc,hC,hT⟩ := harmonic_weight_bounds hp
  refine ⟨w,hw,fun R hr => ?_⟩
  let η := w^2*δ/(32768*(R:ℝ)*C^2)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨L,hL⟩ := small_tail he
  let K := L+1
  have hk : 0 < K := Nat.succ_pos _
  have hK : TailSmall K η := fun s hs => hL s (fun q hq => Nat.lt_of_succ_lt (hs q hq))
  refine ⟨T*K+K^2+K,1024*(16*w^2+R*C^2)/(w^2*δ),by positivity,?_⟩
  intro D X A Y N E hD hN hn hx hdN hu hE hs
  by_cases h0 : E.card = 0
  · rw [h0,Nat.cast_zero]; positivity
  have htd : T ≤ D := le_trans (Nat.le_mul_of_pos_right T hk) (by omega)
  have hl (q) (hq : q ∈ denoms P K) (_ : B < q) : |mainWeight P (D/q)| ≤ 4*w := by
    obtain ⟨⟨hq0,hqk⟩,_⟩ := mem_den.mp hq
    have htq := (Nat.mul_le_mul_left T hqk).trans (show T*K ≤ D by omega)
    exact (hT _ ((Nat.le_div_iff_mul_le hq0).mpr htq)).2
  have hX : 1024*(16*w^2+R*C^2)*(1+log D) ≤ w^2*δ*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hu
    rwa [mul_comm (w^2*δ)]
  have hkd : K ≤ D := by omega
  have h := block_bound hn hx hkd (by omega) hdN hr hE (Nat.pos_of_ne_zero h0)
    hp4 hp' hB hK (hT _ htd).1 hl hC hs
  exact le_of_mul_le_mul_left (h.trans (budget hw hc hd hr hk hkd hX)) (by positivity)

end
end A270706

namespace A270706
open Finset
noncomputable section

def hit (P A Y j x d : ℕ) : ℝ := if (d:ℤ) ∣ term P A Y j x then 1 else 0

lemma hits {P A Y x d N D : ℕ} {E : Finset ℕ}
    (hE : E ⊆ Icc 1 N) (hD : 0 < D) (hN : D ≤ N) (hd : D < d) (hc : d.Coprime P) :
    (∑ j ∈ E, hit P A Y j x d) ≤ 3*(N:ℝ)/D := by
  unfold hit
  rw [sum_boole]
  set s := E.filter (fun j => (d:ℤ) ∣ term P A Y j x)
  rcases s.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  have hs : s ⊆ (range (N+1)).filter (fun j => j ≡ a [MOD d]) := by
    intro j hj
    have hh := (mem_Icc.mp (hE (mem_filter.mp hj).1)).2
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
    rw [Nat.modEq_iff_dvd]
    have h := Int.dvd_sub (mem_filter.mp ha).2 (mem_filter.mp hj).2
    convert h using 1
    unfold term
    push_cast
    ring
  have hh := card_le_card hs
  rw [progression_card _ _ _ (by omega)] at hh
  have ht : s.card ≤ (N+1)/d+1 := by split at hh <;> omega
  have hb : s.card*D ≤ 3*N := by
    have hk := Nat.div_mul_le_self (N+1) d
    nlinarith [Nat.mul_le_mul_right D ht, Nat.mul_le_mul_left ((N+1)/d) hd.le]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hb

lemma den_mono {D T P : ℕ} (ht : D ≤ T) : denoms P D ⊆ denoms P T := by
  intro q hq
  obtain ⟨⟨hq0,hqD⟩,hc⟩ := mem_den.mp hq
  exact mem_den.mpr ⟨⟨hq0,hqD.trans ht⟩,hc⟩


lemma wave_change {P A Y j x D H T : ℕ} (ht : D ≤ T) (ht' : T ≤ D+H)
    (hz : divisorWave P T (term P A Y j x) = 0) :
    ‖(divisorWave P D (term P A Y j x) : ℂ)‖ ≤
      ∑ d ∈ denoms P (D+H) \ denoms P D, hit P A Y j x d := by
  let m := term P A Y j x
  have he : ∑ d ∈ denoms P T \ denoms P D, (if (d:ℤ) ∣ m then chi d else 0) =
      -divisorWave P D m := by
    rw [sum_sdiff_eq_sub (den_mono ht)]
    change divisorWave P T m - divisorWave P D m = _
    rw [show divisorWave P T m = 0 from hz,zero_sub]
  rw [←norm_neg,←Int.cast_neg,←he,Int.cast_sum]
  apply (norm_sum_le _ _).trans
  have hs : denoms P T \ denoms P D ⊆ denoms P (D+H) \ denoms P D :=
    fun _ h => mem_sdiff.mpr ⟨den_mono ht' (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (by intros; unfold hit; split <;> norm_num))
  apply sum_le_sum
  intro d _
  unfold hit
  by_cases h : (d:ℤ) ∣ m
  · simp only [if_pos h,show term P A Y j x = m from rfl]
    simpa only [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs] using
      (show ‖(chi d:ℂ)‖ ≤ 1 by rw [←Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]; exact chi_abs d)
  · simp [show term P A Y j x = m from rfl,h]


theorem block_change {P A Y D H X N : ℕ} {E : Finset ℕ} {T : ℕ → ℕ}
    (hE : E ⊆ Icc 1 N) (hD : 0 < D) (hN : D ≤ N)
    (ht : ∀ j ∈ E, D ≤ T j ∧ T j ≤ D+H)
    (hz : ∀ j ∈ E, ∀ x ∈ range X, divisorWave P (T j) (term P A Y j x) = 0) :
    ‖block P D X A Y E‖ ≤ (X:ℝ)*H*(3*(N:ℝ)/D) := by
  let s := denoms P (D+H) \ denoms P D
  have hs (d) (hd : d ∈ s) : D < d ∧ d ≤ D+H ∧ d.Coprime P := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hd
    rw [mem_den] at h1 h2
    exact ⟨lt_of_not_ge fun h => h2 ⟨⟨h1.1.1,h⟩,h1.2⟩,h1.1.2,h1.2⟩
  have hk : s.card ≤ H := by
    have hi : s ⊆ Ioc D (D+H) := fun d hd => mem_Ioc.mpr ⟨(hs d hd).1,(hs d hd).2.1⟩
    simpa using card_le_card hi
  calc
    _ ≤ ∑ j ∈ E, ∑ x ∈ range X, ∑ d ∈ s, hit P A Y j x d := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj =>
        (norm_sum_le _ _).trans (sum_le_sum fun x hx => ?_))
      exact wave_change (ht j hj).1 (ht j hj).2 (hz j hj x hx)
    _ ≤ ∑ _x ∈ range X, ∑ _d ∈ s, 3*(N:ℝ)/D := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun d hd => hits hE hD hN (hs d hd).1 (hs d hd).2.2
    _ ≤ _ := by
      rw [sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,←mul_assoc]
      gcongr


lemma deduce_rare {P D N H X A Y : ℕ} {w δ : ℝ} {E : Finset ℕ} {T : ℕ → ℕ}
    (hw : 0 < w)
    (hE : E ⊆ Icc 1 N) (hD : 0 < D) (hN : D ≤ N)
    (hx : 0 < X)
    (ht : ∀ j ∈ E, D ≤ T j ∧ T j ≤ D+H)
    (hz : ∀ j ∈ E, ∀ x ∈ range X, divisorWave P (T j) (term P A Y j x) = 0)
    (hh : 6*(H:ℝ) ≤ δ*w*D)
    (hr : ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2 → (E.card:ℝ) ≤ δ*N) :
    (E.card:ℝ) ≤ δ*N := by
  by_contra! he
  refine he.not_ge (hr ((block_change hE hD hN ht hz).trans ?_))
  have h : (0:ℝ)<D := by positivity
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right he.le (show 0 ≤ w*D by positivity)]


end
end A270706

namespace A270706
open Finset
noncomputable section

lemma wave_trunc {P D n : ℕ} {m : ℤ} (hp : 0 < P) (hm : 0 ≤ m)
    (hc : m ≡ shift n (selector n P) [ZMOD (P:ℤ)]) :
    divisorWave P D m = truncSum D m.toNat := by
  have h (u : ℕ) (hu : (u:ℤ) ∣ m) : u.Coprime P := by
    apply Nat.coprime_of_dvd
    intro p hpr hpu hpp
    apply selector_unit hp hpr hpp (n := n)
    exact (hc.of_dvd (Int.natCast_dvd_natCast.mpr hpp)).dvd_iff.mp
      (dvd_trans (Int.natCast_dvd_natCast.mpr hpu) hu)
  unfold divisorWave denoms truncSum
  rw [sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [show d ∣ m.toNat ↔ (d:ℤ) ∣ m by rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg hm]]
  by_cases hd : (d:ℤ) ∣ m
  · simp [h d hd,hd]
  · simp [hd]

lemma term_shift {M P : ℕ} (h : P = 8*M) (n j A x : ℕ) :
    term P A (8*n+1) j x = shift (n+M*j) (A+P*x:ℕ) := by
  unfold term G shift
  rw [h]
  push_cast
  ring

lemma term_visible {M n P j A x : ℕ} (h : P = 8*M) (hp : 0 < P)
    (ha : 0 < A) (he : (A:ℤ) ≡ selector n P [ZMOD (P:ℤ)])
    (hg : G (A+P*x) < cutoff (n+M*j))
    (hv : divisorWave P (cutoff (n+M*j)) (term P A (8*n+1) j x) ≠ 0) :
    visible (n+M*j) (A+P*x) := by
  have hm : 0 ≤ shift (n+M*j) (A+P*x:ℕ) := by
    have h1 := Nat.sqrt_le_self (8*(n+M*j)+1)
    unfold cutoff at hg
    have h2 : G (A+P*x) < 8*(n+M*j)+1 := hg.trans_le h1
    unfold G at h2
    unfold shift
    apply sub_nonneg.mpr
    exact_mod_cast h2.le
  have hc : shift (n+M*j) (A+P*x:ℕ) ≡ shift n (selector n P) [ZMOD (P:ℤ)] := by
    have h1 : ((A+P*x:ℕ):ℤ) ≡ selector n P [ZMOD (P:ℤ)] := by
      apply Int.ModEq.trans _ he
      apply Int.modEq_of_dvd
      exact ⟨-(x:ℤ),by push_cast; ring⟩
    apply Int.ModEq.trans _ (shift_congr h1)
    apply Int.modEq_of_dvd
    exact ⟨-(j:ℤ),by unfold shift; rw [h]; push_cast; ring⟩
  rw [term_shift h,wave_trunc hp hm hc] at hv
  exact ⟨by omega,hg,hv⟩


def startX (P X A b : ℕ) := A+P*(b*X)

lemma startX_congr {P X A b : ℕ} : (startX P X A b:ℤ) ≡ (A:ℤ) [ZMOD (P:ℤ)] := by
  apply Int.modEq_of_dvd
  exact ⟨-((b:ℤ)*X),by unfold startX; push_cast; ring⟩

lemma startX_lt {P X A b c i j : ℕ} (hp : 0 < P) (h : b < c) (hi : i < X) :
    startX P X A b + P*i < startX P X A c + P*j := by
  have he := Nat.mul_le_mul_right X h
  rw [Nat.succ_mul] at he
  have : b*X+i < c*X+j := by omega
  unfold startX
  simpa only [Nat.mul_add,add_assoc] using
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left this hp) A

lemma blank_block {M n P j A X : ℕ} (h : P = 8*M) (hp : 0 < P)
    (ha : 0 < A) (ham : A ≤ P)
    (he : (A:ℤ) ≡ selector n P [ZMOD (P:ℤ)])
    (hg : G (P*(3*X+1)) < cutoff n) (hf : ¬ DoubleRep (n+M*j)) :
    ∃ b ∈ range 3, ∀ x ∈ range X,
      divisorWave P (cutoff (n+M*j)) (term P (startX P X A b) (8*n+1) j x) = 0 := by
  by_contra! hx
  classical
  choose! f hfx hfv using hx
  let g := fun b => startX P X A b + P*f b
  have hs (b) (hb : b ∈ range 3) : visible (n+M*j) (g b) := by
    apply term_visible h hp (by unfold startX; positivity)
      (startX_congr.trans he) _ (hfv b hb)
    have h1 : b*X+f b ≤ 3*X := by
      have h2 := Nat.mul_le_mul_right X (mem_range.mp hb)
      rw [Nat.succ_mul] at h2
      have h3 := mem_range.mp (hfx b hb)
      omega
    have h2 : startX P X A b + P*f b ≤ P*(3*X+1) := by
      unfold startX
      rw [add_assoc,←Nat.mul_add,Nat.mul_add P (3*X),Nat.mul_one,add_comm (P*(3*X))]
      exact Nat.add_le_add ham (Nat.mul_le_mul_left P h1)
    exact (G_mono h2).trans_lt (hg.trans_le (Nat.sqrt_le_sqrt (by nlinarith)))
  have hi : Set.InjOn g (range 3) := by
    intro b hb c hc heq
    rcases lt_trichotomy b c with hlt|heq'|hgt
    · exact False.elim ((startX_lt hp hlt (mem_range.mp (hfx b hb))).ne heq)
    · exact heq'
    · exact False.elim ((startX_lt hp hgt (mem_range.mp (hfx c hc))).ne heq.symm)
  have h3 := visible_bound hf ((range 3).image g) (by
    intro i hi; obtain ⟨b,hb,rfl⟩ := mem_image.mp hi; exact hs b hb)
  rw [card_image_of_injOn hi,card_range] at h3
  omega


lemma cutoff_progression {n M D H N j : ℕ} (hD : cutoff n = D) (hh : 1 ≤ H)
    (hm : 8*M*N ≤ H*D) (hj : j ≤ N) :
    D ≤ cutoff (n+M*j) ∧ cutoff (n+M*j) ≤ D+H := by
  constructor
  · rw [←hD]
    exact Nat.sqrt_le_sqrt (by nlinarith)
  · have hs : 8*n+1 < (D+1)*(D+1) := by rw [←hD]; exact Nat.lt_succ_sqrt _
    apply Nat.le_of_lt_succ
    rw [cutoff,Nat.sqrt_lt]
    nlinarith [Nat.mul_le_mul_left (8*M) hj]

theorem few_failures {n M D H N R X T P : ℕ} {U w δ : ℝ} {E : Finset ℕ}
    (hP : P = 8*M) (hp : 0 < P) (hw : 0 < w)
    (hr : ∀ {D X A Y N : ℕ} {E : Finset ℕ}, T ≤ D → T ≤ N → 0 < N → 0 < X →
      D^2 ≤ R*N → U*(1+Real.log D) ≤ X → E ⊆ Icc 1 N →
      ‖block P D X A Y E‖ ≤ E.card*(X:ℝ)*w/2 → (E.card:ℝ) ≤ δ*N)
    (hD : cutoff n = D) (hd : 0 < D) (hT : T ≤ D)
    (hN : D ≤ N) (hR : D^2 ≤ R*N) (hh : 1 ≤ H) (hm : P*N ≤ H*D)
    (hb : 6*(H:ℝ) ≤ δ*w*D) (hx : 0 < X) (hu : U*(1+Real.log D) ≤ X)
    (hg : G (P*(3*X+1)) < D)
    (hE : E ⊆ Icc 1 N) (hf : ∀ j ∈ E, ¬ DoubleRep (n+M*j)) :
    (E.card:ℝ) ≤ 3*(δ*N) := by
  classical
  obtain ⟨A,ha,ham,he⟩ := positive_lift (selector n P) hp
  let F := fun b => E.filter fun j => ∀ x ∈ range X,
    divisorWave P (cutoff (n+M*j)) (term P (startX P X A b) (8*n+1) j x) = 0
  have hs : E ⊆ (range 3).biUnion F := by
    intro j hj
    obtain ⟨b,hb',hz⟩ := blank_block hP hp ha ham he (hg.trans_eq hD.symm) (hf j hj)
    exact mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨hj,hz⟩⟩
  have h1 (b : ℕ) : ((F b).card:ℝ) ≤ δ*N := by
    have hsub : F b ⊆ Icc 1 N := (filter_subset _ _).trans hE
    apply deduce_rare (T := fun j => cutoff (n+M*j)) (P := P)
      (A := startX P X A b) (Y := 8*n+1) hw hsub hd hN hx _
      (fun j hj => (mem_filter.mp hj).2) hb
    · exact hr hT (hT.trans hN) (hd.trans_le hN) hx hR hu hsub
    · intro j hj
      exact cutoff_progression hD hh (by rwa [←hP]) (mem_Icc.mp (hsub hj)).2
  calc
    _ ≤ ∑ b ∈ range 3, ((F b).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _b ∈ range 3, δ*N := sum_le_sum (fun b _ => h1 b)
    _ = _ := by simp

end
end A270706

namespace A270706
open Finset Real
noncomputable section

lemma G_small {P X : ℕ} (hp : 0 < P) (hx : 0 < X) :
    G (P*(3*X+1)) ≤ 8*(4*P*X)^4 := by
  have hi : P*(3*X+1) ≤ 4*P*X := by nlinarith
  have hj : P*(3*X+1)+1 ≤ 2*(4*P*X) := by nlinarith
  calc
    _ ≤ 4*(4*P*X)^3*(2*(4*P*X)) := by unfold G; gcongr
    _ = _ := by ring

lemma length_choice {P : ℕ} (hp : 0 < P) {U : ℝ} (hu : 0 < U) :
    ∃ V : ℕ, ∀ D : ℕ, V ≤ D →
      ∃ X : ℕ, 0 < X ∧ U*(1+log D) ≤ X ∧ G (P*(3*X+1)) < D := by
  let C := 8*(4*(P:ℝ)*(9*U+1))^4
  obtain ⟨V,hV⟩ := exists_nat_gt (C^2)
  refine ⟨V,fun D hd => ?_⟩
  have hd' : C^2 < (D:ℝ) := hV.trans_le (by exact_mod_cast hd)
  have hd0 : 0 < D := by exact_mod_cast lt_of_le_of_lt (sq_nonneg _) hd'
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd0
  let r := (D:ℝ)^(1/8:ℝ)
  have hr : 1 ≤ r := one_le_rpow hd1 (by norm_num)
  have he : (r^4)^2 = D := by
    rw [←pow_mul]
    unfold r
    rw [←rpow_mul_natCast (by positivity),show (1/8:ℝ)*↑(4*2:ℕ) = 1 by norm_num,rpow_one]
  have hc : C < r^4 := by nlinarith [show 0 ≤ r^4 by positivity]
  let X := ⌊U*(1+log D)⌋₊+1
  have hx : U*(1+log D) < X := by simpa [X] using Nat.lt_floor_add_one (U*(1+log D))
  have hl : log D ≤ r/(1/8:ℝ) := log_le_rpow_div (by positivity) (by norm_num)
  have hx' : (X:ℝ) ≤ (9*U+1)*r := by
    have hdlog := log_nonneg hd1
    have hf := Nat.floor_le (show 0 ≤ U*(1+log D) by positivity)
    unfold X
    push_cast
    nlinarith
  have hx0 : 0 < X := Nat.succ_pos _
  refine ⟨X,hx0,hx.le,?_⟩
  apply lt_of_le_of_lt (G_small hp hx0)
  suffices 8*(4*(P:ℝ)*X)^4 < D by exact_mod_cast this
  calc
    _ ≤ 8*(4*(P:ℝ)*((9*U+1)*r))^4 := by gcongr
    _ = C*r^4 := by unfold C; ring
    _ < r^4*r^4 := mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by rw [←sq,he]


lemma cutoff_sq (n : ℕ) : n ≤ (cutoff n)^2 ∧ (cutoff n)^2 ≤ 8*n+1 := by
  unfold cutoff
  have h1 := Nat.lt_succ_sqrt (8*n+1)
  have h2 := Nat.sqrt_le (8*n+1)
  have h3 : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  constructor <;> nlinarith

lemma prog_threshold {P M S F J : ℕ} {δ w : ℝ}
    (hp : 0 < P) (hP : P = 8*M) (hs : 0 < S) (hf : F = 2*P*S)
    (hd : 0 < δ) (hw : 0 < w) (hS : 6 ≤ δ*w*S)
    (hrare : ∀ R : ℕ, 0 < R → Rare P R w δ) :
    ∃ t : ℕ, ∀ N ≥ t, ∀ n : ℕ, F*N ≤ n → n ≤ J*N →
    ∀ E : Finset ℕ, E ⊆ Icc 1 N → (∀ j ∈ E, ¬ DoubleRep (n+M*j)) →
      (E.card:ℝ) ≤ 3*(δ*N) := by
  let R := 8*J+1
  obtain ⟨T,U,hu,hr⟩ := hrare R (Nat.succ_pos _)
  obtain ⟨V,hv⟩ := length_choice hp hu
  let Z := 2*S+T+V
  refine ⟨R+Z^2,fun N hN n hn hn' E hE he => ?_⟩
  let D := cutoff n
  have hd1 : F*N ≤ D^2 := hn.trans (cutoff_sq n).1
  have hf' : 0 < F := by rw [hf]; positivity
  have hdn : N ≤ D^2 := (Nat.le_mul_of_pos_left _ hf').trans hd1
  have hz : Z ≤ D := by nlinarith
  have hd0 : 0 < D := by unfold Z at hz; omega
  have hds : 2*S ≤ D := by unfold Z at hz; omega
  have hd2 : D^2 ≤ R*N := by
    apply (cutoff_sq n).2.trans
    unfold R at *
    nlinarith
  have hdn' : D ≤ N := by nlinarith
  obtain ⟨X,hx,hux,hg⟩ := hv D (by unfold Z at hz; omega)
  let H := D/S
  have hhs : H*S ≤ D := Nat.div_mul_le_self _ _
  have hhh : D ≤ 2*H*S := by
    have hhi : D < (H+1)*S := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self H)
    nlinarith
  have hh0 : 1 ≤ H := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hm : P*N ≤ H*D := by
    rw [hf] at hd1
    apply le_of_mul_le_mul_right _ hs
    nlinarith [Nat.mul_le_mul_right D hhh]
  have hb : 6*(H:ℝ) ≤ δ*w*D := by
    have ht : (H:ℝ)*S ≤ D := by exact_mod_cast hhs
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ δ*w by positivity),
      mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg (α := ℝ) H)]
  exact few_failures hP hp hw hr rfl hd0 (by unfold Z at hz; omega)
    hdn' hd2 hh0 hm hb hx hux hg hE he

end
end A270706

namespace A270706
open Finset Filter
open scoped Topology
noncomputable section
open Classical in
def exceptions (N : ℕ) := (Icc 1 N).filter fun m => ¬ DoubleRep m

lemma exception_mem {N m : ℕ} : m ∈ exceptions N ↔ 1 ≤ m ∧ m ≤ N ∧ ¬ DoubleRep m := by
  simp [exceptions,and_assoc]

def origin (F N M k a : ℕ) := F*N+M*N*k+a

lemma grouping {F N M L t : ℕ} (hn : 0 < N) (hm : 0 < M)
    (ht : F*N+M < t) (ht' : t ≤ (F+M*L)*N) :
    ∃ k ∈ range L, ∃ a ∈ range M, ∃ j ∈ Icc 1 N, origin F N M k a + M*j = t := by
  let v := t-F*N-M
  have he : t = F*N+M+v := by unfold v; omega
  have h1 : v < M*(L*N) := by nlinarith
  have h2 : v/M < L*N := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [mul_comm])
  refine ⟨(v/M)/N,mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr h2),
    v%M,mem_range.mpr (Nat.mod_lt _ hm),v/M%N+1,mem_Icc.mpr
      ⟨Nat.succ_pos _,Nat.mod_lt _ hn⟩,?_⟩
  unfold origin
  have h3 := Nat.div_add_mod v M
  have h4 := congrArg (M*·) (Nat.div_add_mod (v/M) N)
  nlinarith

lemma origin_bounds {F N M L k a : ℕ} (hn : 0 < N) (hk : k ∈ range L) (ha : a ∈ range M) :
    F*N ≤ origin F N M k a ∧ origin F N M k a ≤ (F+M*L)*N := by
  have hi := Nat.mul_le_mul_left (M*N) (mem_range.mp hk)
  have hj := mem_range.mp ha
  unfold origin
  constructor
  · omega
  · nlinarith [Nat.le_mul_of_pos_right M hn]


lemma cover_bound {F N M L : ℕ} {δ : ℝ} (hn : 0 < N) (hm : 0 < M)
    (h : ∀ n : ℕ, F*N ≤ n → n ≤ (F+M*L)*N →
      ∀ E : Finset ℕ, E ⊆ Icc 1 N → (∀ j ∈ E, ¬ DoubleRep (n+M*j)) →
        (E.card:ℝ) ≤ 3*(δ*N)) :
    ((exceptions ((F+M*L)*N)).card:ℝ) ≤ (F*N+M:ℕ) + (L:ℝ)*M*(3*(δ*N)) := by
  classical
  let E := fun n => (Icc 1 N).filter fun j => ¬ DoubleRep (n+M*j)
  let B := fun n => (E n).image fun j => n+M*j
  let C := fun k => (range M).biUnion fun a => B (origin F N M k a)
  have hs : exceptions ((F+M*L)*N) ⊆ Icc 1 (F*N+M) ∪ (range L).biUnion C := by
    intro t ht
    obtain ⟨ht0,ht1,hf⟩ := exception_mem.mp ht
    by_cases h2 : t ≤ F*N+M
    · exact mem_union_left _ (mem_Icc.mpr ⟨ht0,h2⟩)
    obtain ⟨k,hk,a,ha,j,hj,e⟩ := grouping hn hm (by omega : F*N+M < t) ht1
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,mem_biUnion.mpr ⟨a,ha,
      mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,by rwa [e]⟩,e⟩⟩⟩)
  have hc (k) (hk : k ∈ range L) : ((C k).card:ℝ) ≤ (M:ℝ)*(3*(δ*N)) := by
    calc
      _ ≤ ∑ a ∈ range M, ((B (origin F N M k a)).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range M) (t := fun a => B (origin F N M k a)))
      _ ≤ ∑ _a ∈ range M, 3*(δ*N) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hlo,hhi⟩ := origin_bounds (F := F) hn hk ha
        apply le_trans _ (h _ hlo hhi (E _) (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2))
        exact_mod_cast card_image_le
      _ = _ := by simp
  have hc' : (((range L).biUnion C).card:ℝ) ≤ (L:ℝ)*M*(3*(δ*N)) := by
    calc
      _ ≤ ∑ k ∈ range L, ((C k).card:ℝ) := by
        exact_mod_cast (card_biUnion_le (s := range L) (t := C))
      _ ≤ ∑ _k ∈ range L, (M:ℝ)*(3*(δ*N)) := sum_le_sum hc
      _ = _ := by simp [mul_assoc]
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h1
  exact le_trans (by exact_mod_cast h1) (add_le_add_right hc' _)


lemma scaled_density {δ : ℝ} (hd : 0 < δ) :
    ∃ J t : ℕ, 0 < J ∧ ∀ N ≥ t,
      ((exceptions (J*N)).card:ℝ) ≤ 4*δ*(J*N:ℕ) := by
  obtain ⟨B,hB⟩ := rare_modulus hd
  let M := B.factorial
  let P := 8*M
  have hm : 0 < M := Nat.factorial_pos _
  have hp : 0 < P := by unfold P; positivity
  have hp4 : 4 ∣ P := dvd_mul_of_dvd_left (by decide : 4 ∣ 8) M
  obtain ⟨w,hw,hr⟩ := hB P hp hp4 (fun q hq hb =>
    dvd_mul_of_dvd_right (Nat.dvd_factorial hq hb) _)
  obtain ⟨S,hS⟩ := exists_nat_gt (6/(δ*w))
  have hs : 0 < S := by exact_mod_cast lt_trans (show 0 < 6/(δ*w) by positivity) hS
  have hs' : 6 ≤ δ*w*S := by rw [mul_comm]; exact ((div_lt_iff₀ (by positivity)).mp hS).le
  let F := 2*P*S
  obtain ⟨L,hL⟩ := exists_nat_gt (((F:ℝ)+M)/(δ*M))
  have hl : (F:ℝ)+M ≤ δ*M*L := by
    rw [mul_comm (δ*M)]
    exact ((div_lt_iff₀ (by positivity)).mp hL).le
  obtain ⟨t,ht⟩ := prog_threshold (M := M) (J := F+M*L) hp rfl hs rfl hd hw hs' hr
  refine ⟨F+M*L,t+1,by unfold F; positivity,fun N hn => ?_⟩
  apply (cover_bound (F := F) (by omega : 0 < N) hm (ht N (by omega))).trans
  push_cast
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h0 : 0 ≤ δ*F*N := by positivity
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) M)]


lemma exceptions_mono {N K : ℕ} (h : N ≤ K) :
    (exceptions N).card ≤ (exceptions K).card := by
  apply card_le_card
  intro m hm
  obtain ⟨ha,hb,hc⟩ := exception_mem.mp hm
  exact exception_mem.mpr ⟨ha,hb.trans h,hc⟩

theorem density_zero :
    Tendsto (fun n : ℕ => ((exceptions n).card:ℝ)/n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨J,t,hj,ht⟩ := scaled_density (show 0 < ε/16 by positivity)
  filter_upwards [eventually_ge_atTop (t*J+J)] with n hn
  have hn0 : 0 < n := by omega
  let N := n/J+1
  have hN : t ≤ N := le_trans ((Nat.le_div_iff_mul_le hj).mpr (by omega : t*J ≤ n))
    (Nat.le_succ _)
  have hhi : J*N ≤ 2*n := by
    unfold N
    rw [Nat.mul_add,Nat.mul_one]
    have hi := Nat.mul_div_le n J
    omega
  have hlo : n ≤ J*N := by
    rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul hj).mp (Nat.lt_succ_self _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  have hi : ((J*N:ℕ):ℝ) ≤ 2*n := by exact_mod_cast hhi
  calc
    _ ≤ ((exceptions (J*N)).card:ℝ) := by exact_mod_cast exceptions_mono hlo
    _ ≤ _ := ht N hN
    _ < ε*n := by nlinarith [mul_le_mul_of_nonneg_left hi he.le, show 0 < ε*n by positivity]

end
end A270706


namespace A270706
def triMask : ℕ → ℕ
  | 0 => 0
  | n+1 => triMask n ||| (1 <<< (n*(n+1)/2))
abbrev Masks := ℕ × ℕ
def joinM (a b : Masks) : Masks :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))
def moveM (a : Masks) (d : ℕ) : Masks := (a.1 <<< d, a.2 <<< d)
def squareM (a : ℕ) : ℕ → Masks
  | 0 => (0,0)
  | n+1 => joinM (squareM a n) (a <<< ((n+1)^2),0)
def quarticM (a : Masks) : ℕ → Masks
  | 0 => (0,0)
  | n+1 => joinM (quarticM a n)
      (joinM (moveM a ((n+1)^3*n/2)) (moveM a ((n+1)^3*(n+2)/2)))
def singles : ℕ := (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 90) ||| (1 <<< 438) ||| (1 <<< 480) ||| (1 <<< 7108)
def testMask (a : Masks) (N : ℕ) := ((1 ||| a.2 ||| (a.1 &&& singles)) &&& ((1 <<< N)-1)) == ((1 <<< N)-1)

open OMA.S_oeis_a270706

def Cert {α : Type} (a : Masks) (P : ℕ → α → Prop) : Prop :=
  ∀ n, (a.1.testBit n → ∃ t, P n t) ∧ (a.2.testBit n → ∃ t u, P n t ∧ P n u ∧ t ≠ u)

lemma cert_empty {α : Type} (P : ℕ → α → Prop) : Cert (0,0) P := by simp [Cert]

lemma cert_join {α : Type} {a b : Masks} {P Q R : ℕ → α → Prop}
    (h : Cert a P) (g : Cert b Q)
    (h1 : ∀ n t, P n t → R n t) (h2 : ∀ n t, Q n t → R n t)
    (hd : ∀ n t, P n t → Q n t → False) : Cert (joinM a b) R := by
  intro n
  simp only [joinM,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (hp|hq)
    · obtain ⟨t,ht⟩ := (h n).1 hp
      exact ⟨t,h1 n t ht⟩
    · obtain ⟨t,ht⟩ := (g n).1 hq
      exact ⟨t,h2 n t ht⟩
  · rintro ((hp|hq)|⟨hp,hq⟩)
    · obtain ⟨t,u,ht,hu,he⟩ := (h n).2 hp
      exact ⟨t,u,h1 n t ht,h1 n u hu,he⟩
    · obtain ⟨t,u,ht,hu,he⟩ := (g n).2 hq
      exact ⟨t,u,h2 n t ht,h2 n u hu,he⟩
    · obtain ⟨t,ht⟩ := (h n).1 hp
      obtain ⟨u,hu⟩ := (g n).1 hq
      exact ⟨t,u,h1 n t ht,h2 n u hu,fun e => hd n u (e ▸ ht) hu⟩

lemma cert_move {α β : Type} {a : Masks} {P : ℕ → α → Prop} {Q : ℕ → β → Prop}
    {d : ℕ} (h : Cert a P) (f : α → β) (hf : Function.Injective f)
    (hh : ∀ n t, P n t → Q (n+d) (f t)) : Cert (moveM a d) Q := by
  intro n
  simp only [moveM,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hb⟩
    obtain ⟨t,ht⟩ := (h _).1 hb
    exact ⟨_,by simpa [Nat.sub_add_cancel hn] using hh _ t ht⟩
  · rintro ⟨hn,hb⟩
    obtain ⟨t,u,ht,hu,he⟩ := (h _).2 hb
    exact ⟨f t,f u,by simpa [Nat.sub_add_cancel hn] using hh _ t ht,
      by simpa [Nat.sub_add_cancel hn] using hh _ u hu,hf.ne he⟩


lemma unit_bit {n d : ℕ} : (1 <<< d : ℕ).testBit n = true ↔ d = n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

lemma cert_tri (Z : ℕ) : Cert (triMask Z,0)
    (fun (n z : ℕ) => triangular z = (n:ℤ)) := by
  induction Z with
  | zero => exact cert_empty _
  | succ Z ih =>
    intro n
    simp only [triMask,Nat.testBit_lor,Bool.or_eq_true,unit_bit,Nat.zero_testBit,
      Bool.false_eq_true,false_implies,and_true]
    rintro (ht|ht)
    · exact (ih n).1 ht
    · exact ⟨Z,by rw [←ht,triangular,Int.natCast_ediv]; push_cast; ring⟩

def baseSol (Y n : ℕ) (t : ℕ × ℕ) :=
  0 < t.1 ∧ t.1 ≤ Y ∧ (t.1:ℤ)^2+triangular t.2 = (n:ℤ)

lemma cert_square (Z Y : ℕ) : Cert (squareM (triMask Z) Y) (baseSol Y) := by
  induction Y with
  | zero => exact cert_empty _
  | succ Y ih =>
    let Q := fun (n : ℕ) (t : ℕ × ℕ) =>
      t.1 = Y+1 ∧ (t.1:ℤ)^2+triangular t.2 = (n:ℤ)
    have hq : Cert (moveM (triMask Z,0) ((Y+1)^2)) Q := by
      refine cert_move (cert_tri Z) (Prod.mk (Y+1)) (by intro a b e; simpa using e) ?_
      intro n z hz
      refine ⟨rfl,?_⟩
      dsimp
      rw [hz]
      ring
    simp only [moveM,Nat.zero_shiftLeft] at hq
    rw [squareM]
    refine cert_join ih hq ?_ ?_ ?_
    · rintro n t ⟨h1,h2,h3⟩
      exact ⟨h1,by omega,h3⟩
    · rintro n t ⟨h1,h2⟩
      exact ⟨by omega,by omega,h2⟩
    · rintro n t ⟨_,h1,_⟩ ⟨h2,_⟩; omega


abbrev Triple := ℤ × ℤ × ℤ

def withX (x : ℤ) (n : ℕ) (t : Triple) := t.1 = x ∧ Represents n t

lemma cert_withX {x : ℤ} {d : ℕ} (hx : x ≠ 0) (hd : x^2*triangular x = d) (Z Y : ℕ) :
    Cert (moveM (squareM (triMask Z) Y) d) (withX x) := by
  refine cert_move (cert_square Z Y) (fun t => (x,(t.1:ℤ),(t.2:ℤ))) ?_ ?_
  · rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h
  · rintro n t ⟨h,_,e⟩
    refine ⟨rfl,hx,by dsimp; omega,Int.natCast_nonneg _,?_⟩
    dsimp
    rw [hd]
    linarith

lemma quartic_pos (k : ℕ) :
    ((k:ℤ)+1)^2*triangular (k+1) = (((k+1)^3*(k+2)/2:ℕ):ℤ) := by
  rw [Int.natCast_ediv]
  push_cast
  symm
  apply Int.ediv_eq_of_eq_mul_left (by decide : (2:ℤ) ≠ 0)
  linear_combination -((k:ℤ)+1)^2 * double_T (k+1)

lemma quartic_neg (k : ℕ) :
    (-((k:ℤ)+1))^2*triangular (-(k+1)) = (((k+1)^3*k/2:ℕ):ℤ) := by
  rw [Int.natCast_ediv]
  push_cast
  symm
  apply Int.ediv_eq_of_eq_mul_left (by decide : (2:ℤ) ≠ 0)
  linear_combination -((k:ℤ)+1)^2 * double_T (-(k+1))

def boundedSol (X n : ℕ) (t : Triple) := |t.1| ≤ X ∧ Represents n t

lemma cert_quartic (X Y Z : ℕ) :
    Cert (quarticM (squareM (triMask Z) Y) X) (boundedSol X) := by
  induction X with
  | zero => exact cert_empty _
  | succ X ih =>
    have hx : (X:ℤ)+1 ≠ 0 := by omega
    have h : Cert (joinM (moveM (squareM (triMask Z) Y) ((X+1)^3*X/2))
        (moveM (squareM (triMask Z) Y) ((X+1)^3*(X+2)/2)))
        (fun n (t : Triple) => |t.1| = (X:ℤ)+1 ∧ Represents n t) := by
      refine cert_join (cert_withX (neg_ne_zero.mpr hx) (quartic_neg X) Z Y)
        (cert_withX hx (quartic_pos X) Z Y) ?_ ?_ ?_
      · rintro _ _ ⟨h1,h2⟩; exact ⟨by rw [h1,abs_neg,abs_of_pos (by omega)],h2⟩
      · rintro _ _ ⟨h1,h2⟩; exact ⟨by rw [h1,abs_of_pos (by omega)],h2⟩
      · rintro _ _ ⟨h1,_⟩ ⟨h2,_⟩; omega
    rw [quarticM]
    refine cert_join ih h ?_ ?_ ?_
    · rintro _ _ ⟨h1,h2⟩; exact ⟨by omega,h2⟩
    · rintro _ _ ⟨h1,h2⟩; exact ⟨by omega,h2⟩
    · rintro _ _ ⟨h1,_⟩ ⟨h2,_⟩; omega


def Allowed (n : ℕ) : Prop :=
  n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108

def Good (n : ℕ) : Prop :=
  (∃ t, Represents n t) ∧ ((∃! t, Represents n t) → Allowed n)

lemma mask_good {a : Masks} {X N : ℕ}
    (h : Cert a (boundedSol X)) (he : testMask a N = true) {n : ℕ} (hn : 0 < n) (hl : n < N) :
    Good n := by
  unfold testMask at he
  have hh := congrArg (fun m : ℕ => m.testBit n) (eq_of_beq he)
  have h1 : (1:ℕ).testBit n = false := by
    simpa [Nat.testBit_two_pow] using
      (show (2^0:ℕ).testBit n = false by rw [Nat.testBit_two_pow]; simp [hn.ne])
  rw [Nat.shiftLeft_eq,one_mul] at hh
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_two_pow_sub_one,
    decide_eq_true hl,h1,Bool.false_or,Bool.and_true,Bool.or_eq_true,Bool.and_eq_true] at hh
  rcases hh with hb|⟨ha,hs⟩
  · obtain ⟨t,u,ht,hu,hne⟩ := (h n).2 hb
    exact ⟨⟨t,ht.2⟩,fun he => False.elim (hne (he.unique ht.2 hu.2))⟩
  · obtain ⟨t,ht⟩ := (h n).1 ha
    refine ⟨⟨t,ht.2⟩,fun _ => ?_⟩
    simp only [singles,Nat.testBit_lor,Bool.or_eq_true,unit_bit] at hs
    unfold Allowed
    omega


set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma bit_verification :
    testMask (quarticM (squareM (triMask 2049) 1449) 35) 2097152 = true := by
  decide +kernel

theorem finite_result {n : ℕ} (hn : 0 < n) (hl : n < 2097152) : Good n :=
  mask_good (cert_quartic 35 1449 2049) bit_verification hn hl

end A270706


namespace A270706
open Finset
noncomputable section

abbrev Point := ℤ × ℤ
def qform (t : Point) := t.1^2+2*t.2^2
def points (m : ℕ) : Finset Point :=
  ((Icc (-(m:ℤ)) m) ×ˢ (Icc (-(m:ℤ)) m)).filter fun t => qform t = m

lemma mem_points {m : ℕ} {t : Point} : t ∈ points m ↔ qform t = m := by
  simp only [points,mem_filter,mem_product,mem_Icc]
  refine and_iff_right_of_imp fun h => ?_
  unfold qform at h
  have ha : t.1^2 ≤ m := by nlinarith [sq_nonneg t.2]
  have hb : t.2^2 ≤ m := by nlinarith [sq_nonneg t.1,sq_nonneg t.2]
  constructor <;> constructor <;> nlinarith [sq_nonneg (m:ℤ)]

def act (c d : ℤ) (t : Point) : Point := (c*t.1-2*d*t.2,c*t.2+d*t.1)

lemma q_act (c d : ℤ) (t : Point) :
    qform (act c d t) = (c^2+2*d^2)*qform t := by
  simp only [qform,act]
  ring

lemma act_inj {p : ℕ} {c d : ℤ} (hp : 0 < p) (he : (p:ℤ) = c^2+2*d^2) :
    Function.Injective (act c d) := by
  have hp' : (p:ℤ) ≠ 0 := by omega
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  simp only [act,Prod.mk.injEq] at h
  apply Prod.ext <;> dsimp <;> apply mul_left_cancel₀ hp' <;> rw [he]
  · linear_combination c * h.1 + 2*d * h.2
  · linear_combination c * h.2 - d * h.1

lemma prime_cast {p : ℕ} (hp : p.Prime) : Prime (p:ℤ) := by
  simpa only [Int.prime_iff_natAbs_prime,Int.natAbs_natCast]

lemma act_mem {p k : ℕ} {c d : ℤ} {t : Point} (hp : p.Prime)
    (he : (p:ℤ) = c^2+2*d^2) (hc : ¬ (p:ℤ) ∣ c) :
    t ∈ (points k).image (act c d) ↔
      t ∈ points (p*k) ∧ (p:ℤ) ∣ c*t.1+2*d*t.2 := by
  constructor
  · rintro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    rw [mem_points,q_act,←he,mem_points.mp hu,Int.natCast_mul]
    refine ⟨rfl,u.1,?_⟩
    simp only [act,he]; ring
  · rintro ⟨ht,hdiv⟩
    let a := (c*t.1+2*d*t.2)/p
    let b := (c*t.2-d*t.1)/p
    have ha : (p:ℤ)*a = c*t.1+2*d*t.2 := Int.mul_ediv_cancel' hdiv
    have hd : (p:ℤ) ∣ c*(c*t.2-d*t.1) := by
      rw [show c*(c*t.2-d*t.1) = p*t.2-d*(c*t.1+2*d*t.2) by rw [he]; ring]
      exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right hdiv _)
    have hb : (p:ℤ)*b = c*t.2-d*t.1 :=
      Int.mul_ediv_cancel' (((prime_cast hp).dvd_or_dvd hd).resolve_left hc)
    have hp0 : (p:ℤ) ≠ 0 := (prime_cast hp).ne_zero
    have e : act c d (a,b) = t := by
      apply Prod.ext <;> simp only [act] <;> apply mul_left_cancel₀ hp0
      · linear_combination c * ha - 2*d * hb - t.1 * he
      · linear_combination c * hb + d * ha - t.2 * he
    refine mem_image.mpr ⟨(a,b),mem_points.mpr ?_,e⟩
    rw [mem_points,←e,q_act,←he,Int.natCast_mul] at ht
    exact mul_left_cancel₀ hp0 ht


def joint (p k : ℕ) := (points (p*k)).filter fun t => (p:ℤ) ∣ t.1 ∧ (p:ℤ) ∣ t.2

lemma split_count {p k : ℕ} (hp : p.Prime) (hs : Split p) :
    (points (p*k)).card + (joint p k).card = 2*(points k).card := by
  obtain ⟨c,d,hc,hd,he⟩ := prime_norm hp hs
  have pc : ¬ (p:ℤ) ∣ c := by
    intro h
    have hl := Int.le_of_dvd hc h
    nlinarith
  have pd : ¬ (p:ℤ) ∣ d := by
    intro h
    have hl := Int.le_of_dvd hd h
    nlinarith
  have p2 : ¬ (p:ℤ) ∣ 2 := by
    intro h
    have hh : p ∣ 2 := by exact_mod_cast h
    have h' := Nat.le_of_dvd (by decide : 0 < 2) hh
    unfold Split at hs
    have := hp.two_le
    omega
  have hneg : (p:ℤ) = c^2+2*(-d)^2 := by simpa using he
  let A := (points k).image (act c d)
  let B := (points k).image (act c (-d))
  have hu : A ∪ B = points (p*k) := by
    ext t
    simp only [A,B,mem_union,act_mem hp he pc,act_mem hp hneg pc,←and_or_left]
    apply and_iff_left_of_imp
    intro ht
    have et := mem_points.mp ht
    rw [Int.natCast_mul] at et
    apply (prime_cast hp).dvd_or_dvd
    refine ⟨c^2*k-2*t.2^2,?_⟩
    unfold qform at et
    linear_combination c^2 * et + 2*t.2^2 * he
  have hi : A ∩ B = joint p k := by
    ext t
    simp only [A,B,mem_inter,act_mem hp he pc,act_mem hp hneg pc,joint,mem_filter]
    constructor
    · rintro ⟨⟨ht,h1⟩,_,h2⟩
      have hc' := dvd_add h1 h2
      have hd' := dvd_sub h1 h2
      rw [show c*t.1+2*d*t.2+(c*t.1+2*(-d)*t.2) = 2*(c*t.1) by ring] at hc'
      rw [show c*t.1+2*d*t.2-(c*t.1+2*(-d)*t.2) = 2*(2*(d*t.2)) by ring] at hd'
      have h2' {a : ℤ} (h : (p:ℤ) ∣ 2*a) := ((prime_cast hp).dvd_or_dvd h).resolve_left p2
      exact ⟨ht,((prime_cast hp).dvd_or_dvd (h2' hc')).resolve_left pc,
        ((prime_cast hp).dvd_or_dvd (h2' (h2' hd'))).resolve_left pd⟩
    · rintro ⟨ht,ha,hb⟩
      exact ⟨⟨ht,dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)⟩,
        ht,dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)⟩
  have hh := card_union_add_card_inter A B
  rw [hu,hi,card_image_of_injective _ (act_inj hp.pos he),
    card_image_of_injective _ (act_inj hp.pos hneg),←two_mul] at hh
  exact hh


lemma joint_zero {p k : ℕ} (hp : 0 < p) (hn : ¬p ∣ k) : (joint p k).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ h
  obtain ⟨ht,ha,hb⟩ := mem_filter.mp h
  obtain ⟨u,rfl⟩ := (show (p:ℤ) ∣ a from ha)
  obtain ⟨v,rfl⟩ := (show (p:ℤ) ∣ b from hb)
  apply hn
  rw [←Int.natCast_dvd_natCast]
  refine ⟨u^2+2*v^2,?_⟩
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
  have ht' := mem_points.mp ht
  simp only [qform,Int.natCast_mul] at ht'
  linear_combination -ht'

lemma joint_sq {p k : ℕ} (hp : 0 < p) :
    (joint p (p*k)).card = (points k).card := by
  symm
  have hp' : (p:ℤ) ≠ 0 := by omega
  apply card_bij (fun t _ => ((p:ℤ)*t.1,(p:ℤ)*t.2))
  · intro t ht
    refine mem_filter.mpr ⟨mem_points.mpr ?_,dvd_mul_right ..,dvd_mul_right ..⟩
    simp only [qform,Int.natCast_mul]
    have hh := mem_points.mp ht
    unfold qform at hh
    linear_combination (p:ℤ)^2 * hh
  · intro t _ u _ e
    exact Prod.ext (mul_left_cancel₀ hp' (Prod.mk.inj e).1)
      (mul_left_cancel₀ hp' (Prod.mk.inj e).2)
  · rintro ⟨a,b⟩ h
    obtain ⟨ht,ha,hb⟩ := mem_filter.mp h
    obtain ⟨u,rfl⟩ := (show (p:ℤ) ∣ a from ha)
    obtain ⟨v,rfl⟩ := (show (p:ℤ) ∣ b from hb)
    refine ⟨(u,v),mem_points.mpr ?_,rfl⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hp')
    have ht' := mem_points.mp ht
    simp only [qform,Int.natCast_mul] at ht' ⊢
    linear_combination ht'

lemma inert_count {p k : ℕ} (hp : Inert p) :
    (points (p*k)).card = (joint p k).card := by
  unfold joint
  rw [filter_true_of_mem]
  intro t ht
  obtain ⟨h1,h2⟩ := hp
  exact inert_divides_both h1 (by omega) (by unfold Split;omega) (dvd_mul_right ..)
    (mem_points.mp ht).symm


def without (p k : ℕ) := ∑ d ∈ k.divisors with ¬p ∣ d, chi d

lemma without_mul {p : ℕ} (hp : p.Prime) (k : ℕ) : without p (p*k) = without p k := by
  unfold without
  have h : ((p*k).divisors.filter fun d => ¬p ∣ d) =
      (k.divisors.filter fun d => ¬p ∣ d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨(hp.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left h,
        right_ne_zero_of_mul hk⟩,hn⟩
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨dvd_mul_of_dvd_right h _,mul_ne_zero hp.ne_zero hk⟩,hn⟩
  rw [h]

lemma total_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    total (p*k) = chi p*total k + without p k := by
  rw [←without_mul hp k]
  let s := (p*k).divisors
  have he : ∑ d ∈ s with p ∣ d, chi d = chi p*total k := by
    unfold total
    rw [mul_sum]
    symm
    apply sum_bij (fun d _ => p*d)
    · intro d hd
      obtain ⟨hd,hk⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨mul_dvd_mul_left p hd,mul_ne_zero hp.ne_zero hk⟩,dvd_mul_right ..⟩
    · intro d _ e _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro d hd
      obtain ⟨hd,⟨e,rfl⟩⟩ := mem_filter.mp hd
      obtain ⟨he,hn⟩ := Nat.mem_divisors.mp hd
      exact ⟨e,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos he,
        right_ne_zero_of_mul hn⟩,rfl⟩
    · intro d _
      rw [chi_mul]
  rw [←he]
  exact (sum_filter_add_sum_filter_not s (fun d => p ∣ d) chi).symm

lemma total_rec {p k : ℕ} (hp : p.Prime) :
    total (p*k) = (chi p+1)*total k - chi p*(if p ∣ k then total (k/p) else 0) := by
  rw [total_step hp]
  split
  · rename_i h
    obtain ⟨k,rfl⟩ := h
    rw [without_mul hp,Nat.mul_div_cancel_left _ hp.pos,total_step hp]
    ring
  · rename_i h
    have hw : without p k = total k := by
      unfold without total
      rw [filter_true_of_mem]
      exact fun d hd he => h (he.trans (Nat.mem_divisors.mp hd).1)
    rw [hw]
    ring


lemma count_one : (points 1).card = 2 ∧ total 1 = 1 := by
  have he : points 1 = {((1:ℤ),(0:ℤ)),(-1,0)} := by
    ext ⟨a,b⟩
    simp only [mem_points,qform,mem_insert,mem_singleton,Prod.mk.injEq,Nat.cast_one]
    constructor
    · intro h
      have hb : b = 0 := by
        by_contra h1
        rcases lt_or_gt_of_ne h1 with h2|h2 <;> nlinarith [sq_nonneg a]
      subst b
      have ha : (a-1)*(a+1) = 0 := by linarith
      rcases mul_eq_zero.mp ha with h1|h1 <;> omega
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  simp [he,total,chi]

theorem count_points {m : ℕ} (hm : m%2 = 1) :
    ((points m).card:ℤ) = 2*total m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases he : m = 1
    · rw [he,count_one.1,count_one.2]; norm_num
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime he
    obtain ⟨k,hk⟩ := Nat.minFac_dvd m
    change m = p*k at hk
    have hk0 : 0 < k := by by_contra! h; rw [show k = 0 by omega,mul_zero] at hk; omega
    have hklt : k < m := hk ▸ lt_mul_of_one_lt_left hk0 hp.one_lt
    have ho := hm
    rw [hk,Nat.mul_mod] at ho
    have hk1 : k%2 = 1 := by
      by_contra h
      rw [show k%2 = 0 by omega,mul_zero] at ho
      contradiction
    rw [hk1,mul_one,Nat.mod_mod] at ho
    have hic := ih k hklt hk1
    have hj : ((joint p k).card:ℤ) = 2*(if p ∣ k then total (k/p) else 0) := by
      split
      · rename_i h
        obtain ⟨l,hl⟩ := h
        have h1 : l%2 = 1 := by rw [hl,Nat.mul_mod,ho,one_mul,Nat.mod_mod] at hk1;exact hk1
        have hlt := (Nat.le_of_dvd hk0 (show l ∣ k by rw [hl]; exact dvd_mul_left ..)).trans_lt hklt
        rw [hl,joint_sq hp.pos,Nat.mul_div_cancel_left _ hp.pos]
        exact ih l hlt h1
      · rename_i h
        rw [joint_zero hp.pos h]; simp
    rw [hk,total_rec hp]
    by_cases hs : Split p
    · have he' : chi p = 1 := by unfold chi; exact if_pos hs
      rw [he']
      have h := congrArg (Nat.cast : ℕ → ℤ) (split_count (k := k) hp hs)
      push_cast at h
      linarith
    · have hi : Inert p := ⟨hp,by unfold Split at hs;omega⟩
      have he' : chi p = -1 := by simp [chi,show ¬(p%8=1 ∨ p%8=3) from hs,hi.2]
      rw [he',inert_count hi]
      linarith

end
end A270706


namespace A270706
open Finset
open OMA.S_oeis_a270706
noncomputable section

def rightHalf (m : ℕ) := (points m).filter fun t => 0 < t.1
def positivePoints (m : ℕ) := (rightHalf m).filter fun t => 0 < t.2
def axisCount (m : ℕ) : ℤ := if m.sqrt^2 = m then 1 else 0

lemma half_card {m : ℕ} (hm : m%8=1) : ((rightHalf m).card:ℤ) = total m := by
  have he : ((points m).filter fun t => ¬0 < t.1).card = (rightHalf m).card := by
    refine card_bij' (fun t _ => (-t.1,t.2)) (fun t _ => (-t.1,t.2)) ?_ ?_ ?_ ?_
    · intro t ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      have hh := mem_points.mp ha
      have he := (pair_parity (a := t.1) (b := t.2)
        (by change qform t % 8 = 1;rw [hh]; omega)).1
      exact mem_filter.mpr ⟨mem_points.mpr (by simpa [qform] using hh),by dsimp;omega⟩
    · intro t ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_points.mpr (by simpa [qform] using mem_points.mp ha),by dsimp;omega⟩
    · intros; simp
    · intros; simp
  have hf := card_filter_add_card_filter_not (s := points m) (fun t : Point => 0 < t.1)
  rw [he] at hf
  change (rightHalf m).card + _ = _ at hf
  have := count_points (m := m) (by omega)
  omega

lemma axis_card {m : ℕ} (hm : 0 < m) :
    (((rightHalf m).filter fun t => t.2 = 0).card:ℤ) = axisCount m := by
  let s := (rightHalf m).filter fun t => t.2 = 0
  have he (t : Point) : t ∈ s ↔ 0 < t.1 ∧ t.1^2 = m ∧ t.2 = 0 := by
    simp only [s,rightHalf,mem_filter,mem_points,qform]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩; exact ⟨h2,by simpa [h3] using h1,h3⟩
    · rintro ⟨h1,h2,h3⟩; exact ⟨⟨by simp [h3,h2],h1⟩,h3⟩
  change (s.card:ℤ) = _
  unfold axisCount
  split
  · rename_i h
    have hp : 0 < (m.sqrt:ℤ) := by exact_mod_cast Nat.sqrt_pos.mpr hm
    have h' : (m.sqrt:ℤ)^2 = m := by exact_mod_cast h
    have hs : s = {((m.sqrt:ℤ), (0:ℤ))} := by
      ext ⟨a,b⟩
      simp only [he,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨ha,hb,hc⟩
        exact ⟨by nlinarith,hc⟩
      · rintro ⟨rfl,rfl⟩; exact ⟨hp,h',rfl⟩
    simp [hs]
  · rename_i h
    have hs : s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨h1,h2,_⟩ := (he t).mp ht
      have hh : t.1.toNat^2 = m := by
        exact_mod_cast (show (t.1.toNat:ℤ)^2 = m by rwa [Int.toNat_of_nonneg h1.le])
      have hs := congrArg Nat.sqrt hh
      rw [sq,Nat.sqrt_eq] at hs
      exact h (by rwa [←hs])
    simp [hs]


theorem positive_card {m : ℕ} (hm : m%8 = 1) :
    2*((positivePoints m).card:ℤ) = total m - axisCount m := by
  have he : (((rightHalf m).filter fun t => t.2 ≠ 0).filter fun t => ¬0 < t.2).card =
      (positivePoints m).card := by
    refine card_bij' (fun t _ => (t.1,-t.2)) (fun t _ => (t.1,-t.2)) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, rightHalf,mem_points,qform] at ht
      simp only [positivePoints,mem_filter,rightHalf,mem_points,qform,neg_sq]
      exact ⟨ht.1.1,by omega⟩
    · intro t ht
      simp only [positivePoints,mem_filter,rightHalf,mem_points,qform] at ht
      simp only [rightHalf,mem_filter,mem_points,qform,neg_sq]
      exact ⟨⟨ht.1,by omega⟩,by omega⟩
    · intros; simp
    · intros; simp
  have hf := card_filter_add_card_filter_not (s := rightHalf m) (fun t => t.2 = 0)
  have hg := card_filter_add_card_filter_not (s := (rightHalf m).filter fun t => t.2 ≠ 0)
    (fun t => 0 < t.2)
  have hp : (((rightHalf m).filter fun t => t.2 ≠ 0).filter fun t => 0 < t.2) =
      positivePoints m := by
    ext t
    simp only [mem_filter,positivePoints]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,ne_of_gt h.2⟩,h.2⟩⟩
  rw [hp,he] at hg
  have ha := half_card hm
  have hb := axis_card (m := m) (by omega)
  change _ + ((rightHalf m).filter fun t => t.2 ≠ 0).card = _ at hf
  omega


def active (n : ℕ) : Finset ℤ :=
  (Icc (-(n:ℤ)-1) (n+1)).filter fun x => x ≠ 0 ∧ 0 < shift n x

def fibres (n : ℕ) := (active n).sigma fun x => positivePoints (shift n x).toNat

def score (n : ℕ) : ℤ :=
  ∑ x ∈ active n, (total (shift n x).toNat - axisCount (shift n x).toNat)

theorem score_eq (n : ℕ) : score n = 2*((fibres n).card:ℤ) := by
  rw [score,fibres,card_sigma,Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨_,_,hh⟩ := mem_filter.mp hx
  have := shift_mod n x
  exact (positive_card (by omega)).symm

lemma triangle_nonneg (z : ℤ) : 0 ≤ triangular z := by
  have hh : 0 ≤ z*(z+1) := by
    rcases le_or_gt 0 z with h|h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  linarith [double_T z]

lemma rep_active {n : ℕ} {t : ℤ × ℤ × ℤ} (h : Represents n t) : t.1 ∈ active n := by
  have ⟨hx,hy,hz,he⟩ := h
  have hp : 0 < shift n t.1 := by
    rw [formula_of_rep h]
    nlinarith [sq_nonneg (2*t.2.2+1)]
  refine mem_filter.mpr ⟨mem_Icc.mpr ?_,hx,hp⟩
  by_cases h1 : t.1 = -1
  · omega
  have ht : 1 ≤ triangular t.1 := by
    have ht := double_T t.1
    have hh : t.1 ≤ -2 ∨ 1 ≤ t.1 := by omega
    rcases hh with h2|h2 <;> nlinarith
  have hl : t.1^2 ≤ (n:ℤ) := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t.1),triangle_nonneg t.2.2,
      sq_nonneg t.2.1]
  constructor <;> nlinarith [sq_nonneg (n:ℤ)]


abbrev Witness := (_ : ℤ) × Point
def encode (t : ℤ × ℤ × ℤ) : Witness := ⟨t.1,2*t.2.2+1,2*t.2.1⟩

lemma encode_injective : Function.Injective encode := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ ht
  simp [encode] at ht
  simp
  omega

lemma encode_mem {n : ℕ} {t : ℤ × ℤ × ℤ} (h : Represents n t) :
    encode t ∈ fibres n := by
  have he := formula_of_rep h
  have ha := rep_active h
  have hh := (mem_filter.mp ha).2.2
  have hb := h.2.1
  have hc := h.2.2.1
  simp only [encode,fibres,mem_sigma,positivePoints,rightHalf,mem_filter,
    mem_points,qform,Int.toNat_of_nonneg hh.le]
  exact ⟨ha,⟨he.symm,by omega⟩,by omega⟩

lemma encode_onto {n : ℕ} {u : Witness} (hu : u ∈ fibres n) :
    ∃ t, Represents n t ∧ encode t = u := by
  obtain ⟨x,a,b⟩ := u
  simp only [fibres,mem_sigma,positivePoints,rightHalf,mem_filter,mem_points,qform] at hu
  obtain ⟨hx,⟨he,ha⟩,hb⟩ := hu
  obtain ⟨_,hx0,hx1⟩ := mem_filter.mp hx
  rw [Int.toNat_of_nonneg hx1.le] at he
  obtain ⟨t,ht,htx,hta⟩ := of_pair hx0 ha hb he.symm
  have hh := formula_of_rep ht
  rw [htx,hta,←he] at hh
  have htb : 2*t.2.1 = b := by nlinarith [ht.2.1]
  exact ⟨t,ht,by simp [encode,htx,hta,htb]⟩


theorem score_positive (n : ℕ) : 0 < score n ↔ ∃ t, Represents n t := by
  rw [score_eq,show 0 < 2*((fibres n).card:ℤ) ↔ 0 < (fibres n).card by omega,card_pos]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨t,ht,_⟩ := encode_onto hu
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    exact ⟨_,encode_mem ht⟩

theorem score_four (n : ℕ) : 4 ≤ score n ↔ DoubleRep n := by
  rw [score_eq,show 4 ≤ 2*((fibres n).card:ℤ) ↔ 1 < (fibres n).card by omega,one_lt_card_iff]
  constructor
  · rintro ⟨u,v,hu,hv,hn⟩
    obtain ⟨t,ht,rfl⟩ := encode_onto hu
    obtain ⟨w,hw,rfl⟩ := encode_onto hv
    exact ⟨t,w,ht,hw,fun h => hn (congrArg encode h)⟩
  · rintro ⟨t,w,ht,hw,hn⟩
    exact ⟨_,_,encode_mem ht,encode_mem hw,encode_injective.ne hn⟩

end
end A270706

namespace A270706
open OMA.S_oeis_a270706

lemma double_good {n : ℕ} (h : DoubleRep n) : Good n := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  exact ⟨⟨a,ha⟩,fun hu => False.elim (he (hu.unique ha hb))⟩

theorem target_iff :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) ↔
    ∀ n : ℕ, 2097152 ≤ n → 4 ≤ score n := by
  constructor
  · rintro ⟨hex,hu⟩ n hn
    obtain ⟨t,ht⟩ := hex n (by omega)
    apply (score_four n).mpr
    by_contra hf
    have h1 : ∃! t, Represents n t := by
      exact ⟨t,ht,fun w hw => by_contra fun he => hf ⟨w,t,hw,ht,he⟩⟩
    have := hu n h1
    omega
  · intro h
    have hc (n : ℕ) (hn : 0 < n) : Good n := by
      rcases lt_or_ge n 2097152 with hl|hl
      · exact finite_result hn hl
      · exact double_good ((score_four n).mp (h n hl))
    refine ⟨fun n hn => (hc n hn).1,fun n hu => ?_⟩
    have hn : 0 < n := by
      obtain ⟨t,ht,_⟩ := hu
      have ⟨_,hy,_,he⟩ := ht
      have h1 := mul_nonneg (sq_nonneg t.1) (triangle_nonneg t.1)
      have h2 := triangle_nonneg t.2.2
      have : 0 < (n:ℤ) := by nlinarith
      omega
    exact (hc n hn).2 hu

end A270706


namespace A270706
open Finset Real
noncomputable section

def PP (q : ℕ) := ∃ p k : ℕ, p.Prime ∧ q = p^(k+1)

open Classical in
def heights (m : ℕ) := m.divisors.filter PP

lemma mem_heights {m q : ℕ} : q ∈ heights m ↔ (q ∣ m ∧ m ≠ 0) ∧ PP q := by
  classical
  simp [heights]

lemma top_power {m : ℕ} (hm : 1 < m) :
    ∃ p k r : ℕ, p.Prime ∧ p.Coprime r ∧ m = p^(k+1)*r ∧
      ∀ a ∈ heights m, a ≤ p^(k+1) := by
  have h0 : m ≠ 0 := by omega
  have h : m.minFac ∈ heights m :=
    mem_heights.mpr ⟨⟨Nat.minFac_dvd m,h0⟩,m.minFac,0,Nat.minFac_prime (by omega),by simp⟩
  obtain ⟨q,hq,ht⟩ := exists_max_image (heights m) id ⟨_,h⟩
  obtain ⟨⟨hd,_⟩,p,k,hp,rfl⟩ := mem_heights.mp hq
  obtain ⟨r,hr⟩ := hd
  refine ⟨p,k,r,hp,hp.coprime_iff_not_dvd.mpr ?_,hr,ht⟩
  rintro ⟨s,hs⟩
  have hd : p^(k+1+1) ∣ m := ⟨s,by rw [hr,hs,pow_succ _ (k+1),mul_assoc]⟩
  exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self (k+1))).not_ge
    (ht _ (mem_heights.mpr ⟨⟨hd,h0⟩,p,k+1,hp,rfl⟩))

lemma div_top {p k r d : ℕ} (hp : p.Prime)
    (hd : d ∣ p^(k+1)*r) : d ∣ p^k*r ∨ ∃ u, u ∣ r ∧ p^(k+1)*u = d := by
  obtain ⟨v,hv⟩ := hd
  by_cases h : p ∣ v
  · obtain ⟨t,rfl⟩ := h
    left
    refine ⟨t,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    convert hv using 1 <;> ring
  · have he : p^(k+1) ∣ d := by
      apply ((hp.coprime_iff_not_dvd.mpr h).pow_left _).dvd_of_dvd_mul_right
      rw [←hv]
      exact dvd_mul_right ..
    obtain ⟨u,rfl⟩ := he
    right
    exact ⟨u,⟨v,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by rwa [←mul_assoc])⟩,rfl⟩


lemma reduce_dvd (p k r : ℕ) : p^k*r ∣ p^(k+1)*r :=
  mul_dvd_mul_right (pow_dvd_pow _ (by omega)) _

lemma top_missing {p k r : ℕ} (hp : p.Prime) (hc : p.Coprime r) :
    ¬p^(k+1) ∣ p^k*r := by
  rw [pow_succ]
  exact fun h => hp.coprime_iff_not_dvd.mp hc
    (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h)

lemma top_disjoint {p k r : ℕ} (hp : p.Prime) (hc : p.Coprime r)
    {s t : Finset ℕ} (hs : s ⊆ (p^k*r).divisors) :
    Disjoint s (t.image (p^(k+1)*·)) := by
  apply disjoint_left.mpr
  intro d hd hd'
  obtain ⟨u,_,rfl⟩ := mem_image.mp hd'
  exact top_missing hp hc ((dvd_mul_right ..).trans (Nat.mem_divisors.mp (hs hd)).1)

lemma top_decomp {p k r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    (p^(k+1)*r).divisors = (p^k*r).divisors ∪ (r.divisors.image (p^(k+1)*·)) := by
  ext d
  have hh := hp.pos
  simp only [Nat.mem_divisors,mem_union,mem_image]
  have h0 : p^(k+1)*r ≠ 0 := by positivity
  have h1 : p^k*r ≠ 0 := by positivity
  simp only [ne_eq,h0,h1,hr.ne',not_false_eq_true,and_true]
  exact ⟨div_top hp, by
    rintro (hd|⟨u,hu,rfl⟩)
    · exact hd.trans (reduce_dvd ..)
    · exact mul_dvd_mul_left _ hu⟩

def multi (f : ℕ → ℝ) := f 1 = 1 ∧ ∀ a b : ℕ, a.Coprime b → f (a*b) = f a*f b

def mass (f : ℕ → ℝ) (n : ℕ) := ∑ d ∈ n.divisors, f d

lemma sum_branch {f : ℕ → ℝ} (hf : multi f) {p k r : ℕ}
    (hp : p.Prime) (hc : p.Coprime r) {s t : Finset ℕ}
    (hs : s ⊆ (p^k*r).divisors) (ht : t ⊆ r.divisors) :
    ∑ d ∈ s ∪ t.image (p^(k+1)*·), f d =
      (∑ d ∈ s, f d) + f (p^(k+1)) * ∑ d ∈ t, f d := by
  rw [sum_union (top_disjoint hp hc hs),sum_image (by
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) h),mul_sum]
  congr 1
  exact sum_congr rfl fun d hd => hf.2 _ _ ((hc.of_dvd_right
    (Nat.mem_divisors.mp (ht hd)).1).pow_left _)

lemma mass_step {f : ℕ → ℝ} (hf : multi f) {p k r : ℕ}
    (hp : p.Prime) (hc : p.Coprime r) (hr : 0 < r) :
    mass f (p^(k+1)*r) = mass f (p^k*r) + f (p^(k+1))*mass f r := by
  unfold mass
  rw [top_decomp hp hr]
  exact sum_branch hf hp hc (Subset.refl _) (Subset.refl _)

lemma mass_pow {f : ℕ → ℝ} (hf : multi f) {p r : ℕ}
    (hp : p.Prime) (hc : p.Coprime r) (hr : 0 < r) (k : ℕ) :
    mass f (p^k*r) = mass f (p^k)*mass f r := by
  induction k with
  | zero => simp [mass,hf.1]
  | succ k ih =>
    rw [mass_step hf hp hc hr,ih]
    have hh : mass f (p^(k+1)) = mass f (p^k) + f (p^(k+1)) := by
      simp only [mass,Nat.sum_divisors_prime_pow hp,sum_range_succ]
    rw [hh,add_mul]

end
end A270706

namespace A270706
open Real Finset
noncomputable section

def loss (s : ℕ) (w L : ℝ) := (2*s*w/L)^s

lemma loss_step {s : ℕ} {w W L b : ℝ} (hs : 0 < s) (hw : 0 ≤ w)
    (hl : 0 < L) (hb : 0 ≤ b) (h : w*(1+24*b/s) ≤ W) :
    (1+24*b)*loss s w L ≤ loss s W L := by
  have hh := one_add_mul_le_pow (a := 24*b/(s:ℝ)) (by
    exact le_trans (show (-2:ℝ) ≤ 0 by norm_num) (by positivity)) s
  rw [mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)] at hh
  refine (mul_le_mul_of_nonneg_right hh (show 0 ≤ loss s w L by unfold loss; positivity)).trans ?_
  unfold loss
  rw [←mul_pow,show (1+24*b/s)*(2*s*w/L) = 2*s*(w*(1+24*b/s))/L by ring]
  gcongr

lemma loss_shift {s : ℕ} {w L d : ℝ} (hs : 0 < s) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (hl : 2*s*d < L) :
    loss s w (L-d) ≤ 2*loss s w L := by
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hL : 0 < L := by nlinarith
  have hld : 0 < L-d := by nlinarith
  have hh : 1 ≤ 2*((L-d)/L)^s := by
    have h0 : (s:ℝ)*(d/L) < 1/2 := by rw [←mul_div_assoc,div_lt_iff₀ hL]; linarith
    have h1 := one_add_mul_le_pow (a := -(d/L))
      (by rw [neg_le_neg_iff];exact (div_le_iff₀ hL).mpr (by linarith)) s
    rw [show (L-d)/L = 1 + -(d/L) by field_simp; ring]
    linarith
  refine le_trans (le_mul_of_one_le_left
    (show 0 ≤ loss s w (L-d) by unfold loss;positivity) hh) ?_
  rw [mul_assoc]
  apply le_of_eq
  unfold loss
  rw [←mul_pow]
  field_simp

lemma propagate {a b u v U V e E : ℝ} (hb : |a| ≤ b)
    (hv : 0 ≤ V) (hm : V ≤ 8*(U+a*V)) (he : 0 ≤ e)
    (hE : (1+24*b)*e ≤ E) (hu : |u-U| ≤ U*e) (hw : |v-V| ≤ V*(2*e)) :
    |(u+a*v)-(U+a*V)| ≤ (U+a*V)*E := by
  rw [show (u+a*v)-(U+a*V) = (u-U)+a*(v-V) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul]
  apply (add_le_add hu (mul_le_mul_of_nonneg_left hw (abs_nonneg a))).trans
  have h0 : 0 ≤ U+a*V := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hE h0)
  have h1 := mul_le_mul hb hm hv ((abs_nonneg a).trans hb)
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs a) hv
  have h3 : U+|a| *(V*2) ≤ (U+a*V)*(1+24*b) := by linarith
  convert mul_le_mul_of_nonneg_right h3 he using 1 <;> ring


structure Law (N : ℕ) (β f : ℕ → ℝ) : Prop where
  mult : multi f
  size : ∀ q ∈ heights N, |f q| ≤ β q
  local_pos : ∀ q ∈ heights N, 1/8 ≤ mass f q

lemma Law.restrict {n m : ℕ} {β f : ℕ → ℝ} (h : Law n β f) (hn : n ≠ 0)
    (hd : m ∣ n) : Law m β f := by
  have he : heights m ⊆ heights n := by
    intro q hq
    obtain ⟨⟨h1,_⟩,h2⟩ := mem_heights.mp hq
    exact mem_heights.mpr ⟨⟨h1.trans hd,hn⟩,h2⟩
  exact ⟨h.mult,fun q hq => h.size q (he hq),fun q hq => h.local_pos q (he hq)⟩

lemma Law.mass_pos {n : ℕ} {β f : ℕ → ℝ} (h : Law n β f) (hn : 0 < n) :
    0 < mass f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = 1
    · simp [he,mass,h.mult.1]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < n by omega)
    have hr := Nat.pos_of_mul_pos_left hn
    have hlt := lt_mul_of_one_lt_left hr (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k))
    have hi := ih r hlt (h.restrict hn.ne' (dvd_mul_left ..)) hr
    have hq := h.local_pos _ (mem_heights.mpr ⟨⟨dvd_mul_right ..,hn.ne'⟩,p,k,hp,rfl⟩)
    rw [mass_pow h.mult hp hc hr]
    exact mul_pos (by linarith) hi


structure Control (N s : ℕ) (β W : ℕ → ℝ) : Prop where
  degree : 0 < s
  mono : ∀ {a b}, a ∣ b → b ∣ N → W a ≤ W b
  nonneg : ∀ m, m ∣ N → 0 ≤ W m
  pay : ∀ {m q}, m ∣ N → q ∈ heights m → log q ≤ W m
  step : ∀ {p k r : ℕ}, p.Prime → p.Coprime r → p^(k+1)*r ∣ N →
    (∀ a ∈ heights (p^(k+1)*r), a ≤ p^(k+1)) →
    W (p^k*r)*(1+24*β (p^(k+1))/s) ≤ W (p^(k+1)*r)
  sign : ∀ q ∈ heights N, 0 ≤ β q

def shortSupport (m s : ℕ) (W : ℕ → ℝ) (L : ℝ) (u : Finset ℕ) : Prop :=
  u ⊆ m.divisors ∧ (∀ d ∈ u, log d ≤ L) ∧
    ∀ d ∈ m.divisors, log d + 2*s*W m < L → d ∈ u

lemma short_branch {N p k r s : ℕ} {β W : ℕ → ℝ} {L : ℝ} {u v : Finset ℕ}
    (h : Control N s β W) (hp : p.Prime) (hr : 0 < r) (hd : p^(k+1)*r ∣ N)
    (hu : shortSupport (p^k*r) s W L u) (hv : shortSupport r s W (L-log (p^(k+1):ℕ)) v) :
    shortSupport (p^(k+1)*r) s W L (u ∪ v.image (p^(k+1)*·)) := by
  let q := p^(k+1)
  have hq : (q:ℝ) ≠ 0 := by have := hp.pos; unfold q; positivity
  have he (d : ℕ) (h : d ∈ r.divisors) : log ((q*d:ℕ):ℝ) = log q + log d := by
    rw [Nat.cast_mul,log_mul hq (by exact_mod_cast (Nat.pos_of_mem_divisors h).ne')]
  unfold shortSupport
  rw [top_decomp hp hr]
  refine ⟨union_subset_union hu.1 (image_mono _ hv.1),?_,?_⟩
  · intro d hd'
    rcases mem_union.mp hd' with hh|hh
    · exact hu.2.1 _ hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    rw [he z (hv.1 hz)]
    exact (le_sub_iff_add_le'.mp (hv.2.1 z hz))
  · intro d hd' hl
    rcases mem_union.mp hd' with hh|hh
    · apply mem_union_left
      apply hu.2.2 _ hh
      exact lt_of_le_of_lt (by gcongr; exact h.mono (reduce_dvd ..) hd) hl
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    rw [he z hz] at hl
    apply mem_union_right
    apply mem_image_of_mem
    refine hv.2.2 _ hz ?_
    have hw := mul_le_mul_of_nonneg_left (h.mono (dvd_mul_left r _) hd)
      (show 0 ≤ 2*(s:ℝ) by positivity)
    dsimp [q] at *
    linarith


def approximates (m s : ℕ) (β W : ℕ → ℝ) (L : ℝ) (u : Finset ℕ) :=
  ∀ f : ℕ → ℝ, Law m β f → |(∑ d ∈ u, f d)-mass f m| ≤ mass f m * loss s (W m) L

lemma approx_branch {N p k r s : ℕ} {β W : ℕ → ℝ} {L : ℝ} {u v : Finset ℕ}
    (hn : 0 < N) (h : Control N s β W) (hp : p.Prime) (hc : p.Coprime r)
    (hr : 0 < r) (hd : p^(k+1)*r ∣ N)
    (ht : ∀ a ∈ heights (p^(k+1)*r), a ≤ p^(k+1))
    (hl : 2*s*W (p^(k+1)*r) < L)
    (hs : u ⊆ (p^k*r).divisors) (ht' : v ⊆ r.divisors)
    (hu : approximates (p^k*r) s β W L u)
    (hv : approximates r s β W (L-log (p^(k+1):ℕ)) v) :
    approximates (p^(k+1)*r) s β W L (u ∪ v.image (p^(k+1)*·)) := by
  intro f hf
  let q := p^(k+1)
  have hq : 0 < q := pow_pos hp.pos _
  have hm := Nat.mul_pos hq hr
  have ha : q ∈ heights (p^(k+1)*r) :=
    mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
  have hb := h.sign q (mem_heights.mpr ⟨⟨dvd_trans (dvd_mul_right ..) hd,hn.ne'⟩,p,k,hp,rfl⟩)
  have h1 := hf.restrict hm.ne' (reduce_dvd p k r)
  have h2 := hf.restrict hm.ne' (dvd_mul_left ..)
  have hr' := h2.mass_pos hr
  have hw : 0 ≤ W (p^k*r) := h.nonneg _ ((reduce_dvd ..).trans hd)
  have hl0 : 0 < L := lt_of_le_of_lt (mul_nonneg (by positivity) (h.nonneg _ hd)) hl
  have hpay := mul_le_mul_of_nonneg_left (h.pay hd ha) (show 0 ≤ 2*(s:ℝ) by positivity)
  have hlog : 0 ≤ log q := log_nonneg (by exact_mod_cast hq)
  have h3 : mass f r ≤ 8*mass f (p^(k+1)*r) := by
    rw [mass_pow hf.mult hp hc hr]
    linarith [mul_le_mul_of_nonneg_right (hf.local_pos q ha) hr'.le]
  rw [sum_branch hf.mult hp hc hs ht',mass_step hf.mult hp hc hr]
  rw [mass_step hf.mult hp hc hr] at h3
  apply propagate (hf.size _ ha) hr'.le h3
    (by unfold loss; positivity) (loss_step h.degree hw hl0 hb (h.step hp hc hd ht)) (hu f h1)
  refine (hv f h2).trans (mul_le_mul_of_nonneg_left ?_ hr'.le)
  apply le_trans _ (loss_shift h.degree hw hlog (hpay.trans_lt hl))
  have hld : 0 < L-log q := by
    have h1s : (1:ℝ) ≤ s := by exact_mod_cast h.degree
    nlinarith [hpay.trans_lt hl]
  have hw0 := h.nonneg _ (show r ∣ N from dvd_trans (dvd_mul_left ..) hd)
  unfold loss
  gcongr
  exact h.mono (dvd_mul_left ..) ((reduce_dvd ..).trans hd)


theorem cut_induction {N s m : ℕ} {β W : ℕ → ℝ} {L : ℝ}
    (hn : 0 < N) (h : Control N s β W) (hd : m ∣ N) (hl : 0 < L) :
    ∃ u : Finset ℕ, shortSupport m s W L u ∧ approximates m s β W L u := by
  induction m using Nat.strong_induction_on generalizing L with
  | h m ih =>
    have hm := Nat.pos_of_dvd_of_pos hd hn
    by_cases h1 : m = 1
    · subst m
      refine ⟨{1},⟨by simp,by simp [hl.le],by simp⟩,?_⟩
      intro f hf
      have h0 := h.nonneg _ hd
      simp only [mass,Nat.divisors_one,sum_singleton,sub_self,abs_zero,hf.mult.1,one_mul]
      unfold loss
      positivity
    by_cases hb : L ≤ 2*s*W m
    · refine ⟨∅,⟨empty_subset _,by simp,?_⟩,?_⟩
      · intro d hmem he
        have hpos := Nat.pos_of_mem_divisors hmem
        linarith [log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hpos)]
      · intro f hf
        have hh := hf.mass_pos hm
        rw [sum_empty,zero_sub,abs_neg,abs_of_pos hh]
        exact le_mul_of_one_le_right hh.le
          (one_le_pow₀ ((one_le_div hl).mpr hb))
    obtain ⟨p,k,r,hp,hc,rfl,ht⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt
      (Nat.lt_succ_self k)) hr
    have hltr := lt_mul_of_one_lt_left hr (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k))
    have hq : p^(k+1) ∈ heights (p^(k+1)*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
    have hpay := h.pay hd hq
    have hld : 0 < L-log (p^(k+1):ℕ) := by
      have hs : (1:ℝ) ≤ s := by exact_mod_cast h.degree
      nlinarith [h.nonneg _ hd]
    obtain ⟨u,hu,eu⟩ := ih _ hlt ((reduce_dvd ..).trans hd) hl
    obtain ⟨v,hv,ev⟩ := ih _ hltr (dvd_trans (dvd_mul_left ..) hd) hld
    exact ⟨_,short_branch h hp hr hd hu hv,
      approx_branch hn h hp hc hr hd ht (lt_of_not_ge hb) hu.1 hv.1 eu ev⟩

theorem cut_positive {N s : ℕ} {β W : ℕ → ℝ} {L : ℝ}
    (hn : 0 < N) (h : Control N s β W) (hl : 4*s*W N < L) :
    ∃ u : Finset ℕ, shortSupport N s W L u ∧
      ∀ f : ℕ → ℝ, Law N β f → mass f N/2 ≤ ∑ d ∈ u, f d := by
  have hw := h.nonneg N dvd_rfl
  have h0 : 0 < L := lt_of_le_of_lt (by positivity) hl
  obtain ⟨u,hu,he⟩ := cut_induction hn h dvd_rfl h0
  refine ⟨u,hu,fun f hf => ?_⟩
  have hh : loss s (W N) L ≤ 1/2 := by
    have ht : 2*s*W N/L ≤ 1/2 := (div_le_iff₀ h0).mpr (by linarith)
    exact (pow_le_pow_of_le_one (by positivity) (ht.trans (by norm_num))
      (show 1 ≤ s from h.degree)).trans (by rwa [pow_one])
  linarith [(abs_le.mp (he f hf)).1,mul_le_mul_of_nonneg_left hh (hf.mass_pos hn).le]

end
end A270706


namespace A270706
open Finset Real
noncomputable section

def topSize (m : ℕ) := (insert 1 (heights m)).sup id
def rate (β : ℕ → ℝ) (m : ℕ) :=
  1+log (topSize m) + ∑ q ∈ heights m, log q * β q

lemma topSize_one (m : ℕ) : 1 ≤ topSize m :=
  le_sup (f := id) (mem_insert_self ..)

lemma topSize_max {q m : ℕ} (hq : q ∈ heights m) : q ≤ topSize m :=
  le_sup (f := id) (mem_insert_of_mem hq)

lemma topSize_le {q m : ℕ} (hq : 1 ≤ q) (ht : ∀ a ∈ heights m, a ≤ q) :
    topSize m ≤ q := by
  apply Finset.sup_le_iff.mpr
  intro a ha
  rcases mem_insert.mp ha with rfl|h
  · exact hq
  · exact ht a h

lemma heights_sub {m n : ℕ} (hn : 0 < n) (h : m ∣ n) : heights m ⊆ heights n := by
  intro q hq
  obtain ⟨⟨hd,_⟩,hh⟩ := mem_heights.mp hq
  exact mem_heights.mpr ⟨⟨hd.trans h,hn.ne'⟩,hh⟩

lemma log_height {q m : ℕ} (hq : q ∈ heights m) : 0 ≤ log q :=
  log_nonneg (by exact_mod_cast Nat.pos_of_dvd_of_pos (mem_heights.mp hq).1.1 (Nat.pos_of_ne_zero (mem_heights.mp hq).1.2))

lemma log_topSize {m : ℕ} : 0 ≤ log (topSize m) :=
  log_nonneg (by exact_mod_cast topSize_one m)

lemma rate_base {m : ℕ} {β : ℕ → ℝ} (hb : ∀ q ∈ heights m, 0 ≤ β q) :
    1+log (topSize m) ≤ rate β m :=
  le_add_of_nonneg_right (sum_nonneg fun q hq => mul_nonneg (log_height hq) (hb q hq))

lemma rate_mono {n m : ℕ} {β : ℕ → ℝ} (hn : 0 < n) (hd : m ∣ n)
    (hb : ∀ q ∈ heights n, 0 ≤ β q) : rate β m ≤ rate β n := by
  have hs := heights_sub hn hd
  have hh : topSize m ≤ topSize n :=
    topSize_le (topSize_one _) (fun _ h => topSize_max (hs h))
  have hm := topSize_one m
  unfold rate
  apply add_le_add (add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast hh)) _)
  exact sum_le_sum_of_subset_of_nonneg hs fun q hq _ => mul_nonneg (log_height hq) (hb q hq)

lemma rate_add {m n q : ℕ} {β : ℕ → ℝ} (hn : 0 < n) (hd : m ∣ n)
    (hb : ∀ q ∈ heights n, 0 ≤ β q) (hq : q ∈ heights n) (hm : q ∉ heights m) :
    rate β m + log q * β q ≤ rate β n := by
  have hs := heights_sub hn hd
  have hh : topSize m ≤ topSize n :=
    topSize_le (topSize_one _) (fun _ h => topSize_max (hs h))
  have h0 := topSize_one m
  have hi : insert q (heights m) ⊆ heights n := insert_subset hq hs
  unfold rate
  rw [add_assoc,add_comm (∑ a ∈ heights m, log a * β a),←sum_insert (f := fun a : ℕ => log a * β a) hm]
  apply add_le_add (add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast hh)) _)
  exact sum_le_sum_of_subset_of_nonneg hi fun a ha _ => mul_nonneg (log_height ha) (hb a ha)


theorem rate_control {N s : ℕ} {β : ℕ → ℝ} (hN : 0 < N) (hs : 0 < s)
    (hb : ∀ q ∈ heights N, 0 ≤ β q)
    (hc : ∀ m, m ∣ N → 1 < m → 24*rate β m ≤ s*log (topSize m)) :
    Control N s β (rate β) := by
  have hn {m} (hm : m ∣ N) := Nat.pos_of_dvd_of_pos hm hN
  have hb' {m} (hm : m ∣ N) : ∀ q ∈ heights m, 0 ≤ β q :=
    fun q hq => hb q (heights_sub hN hm hq)
  refine ⟨hs,fun hd hm => rate_mono (hn hm) hd (hb' hm),?_,?_,?_,hb⟩
  · intro m hm
    exact le_trans (by linarith [log_topSize (m := m)]) (rate_base (hb' hm))
  · intro m q hm hq
    have h1 := Nat.pos_of_dvd_of_pos (mem_heights.mp hq).1.1 (hn hm)
    have hh := log_le_log (by positivity : (0:ℝ) < q) (by exact_mod_cast topSize_max hq :
      (q:ℝ) ≤ topSize m)
    linarith [rate_base (hb' hm)]
  · intro p k r hp hpr hd ht
    let q := p^(k+1)
    have hq : 1 < q := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hr := Nat.pos_of_mul_pos_left (hn hd)
    have hm : 1 < q*r := lt_of_lt_of_le hq (Nat.le_mul_of_pos_right _ hr)
    have he : q ∈ heights (q*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,(hn hd).ne'⟩,p,k,hp,rfl⟩
    have h1 := rate_add (hn hd) (reduce_dvd ..) (hb' hd) he
      (fun h => top_missing hp hpr (mem_heights.mp h).1.1)
    have h2 := hc _ hd hm
    rw [le_antisymm (topSize_le hq.le ht) (topSize_max he)] at h2
    have h3 := rate_mono (hn hd) (reduce_dvd ..) (hb' hd)
    have h4 : 24*rate β (p^k*r) ≤ s*log q := by linarith
    rw [mul_add,mul_one]
    apply le_trans _ h1
    apply add_le_add_right
    rw [←mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ)<s)]
    linarith [mul_le_mul_of_nonneg_right h4 (hb' hd q he)]


theorem mass_lower {N m s : ℕ} {β W f : ℕ → ℝ} (hn : 0 < N)
    (h : Control N s β W) (hw : 1 ≤ W 1)
    (hd : m ∣ N) (hf : Law m β f) : 1 ≤ mass f m*(W m)^s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm := Nat.pos_of_dvd_of_pos hd hn
    by_cases he : m = 1
    · subst m
      simpa [mass,hf.mult.1] using one_le_pow₀ (n := s) hw
    obtain ⟨p,k,r,hp,hc,rfl,ht⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt
      (Nat.lt_succ_self k)) hr
    have hd' := (reduce_dvd p k r).trans hd
    have hi := ih _ hlt hd' (hf.restrict hm.ne' (reduce_dvd p k r))
    let q := p^(k+1)
    have hq : q ∈ heights (q*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
    have hb := hf.size q hq
    have hv := (hf.restrict hm.ne' (dvd_mul_left ..)).mass_pos hr
    have hu := hf.mass_pos hm
    have hv' : mass f r ≤ 8*mass f (q*r) := by
      rw [mass_pow hf.mult hp hc hr]
      linarith [mul_le_mul_of_nonneg_right (hf.local_pos q hq) hv.le]
    have hb0 := (abs_nonneg _).trans hb
    have hu' : mass f (p^k*r) ≤ mass f (q*r)*(1+24*β q) := by
      have hx := mul_le_mul_of_nonneg_right ((abs_le.mp hb).1) hv.le
      have hy := mul_le_mul_of_nonneg_left hv' hb0
      have ht' := mass_step (k := k) hf.mult hp hc hr
      change mass f (q*r) = mass f (p^k*r) + f q*mass f r at ht'
      linarith [mul_nonneg hu.le hb0]
    have hW := h.nonneg _ hd'
    have hs := h.degree
    have hh := one_add_mul_le_pow (a := 24*β q/(s:ℝ))
      (le_trans (show (-2:ℝ) ≤ 0 by norm_num) (by positivity)) s
    rw [mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)] at hh
    apply hi.trans
    apply (mul_le_mul_of_nonneg_right hu' (pow_nonneg hW s)).trans
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu.le
    apply (mul_le_mul_of_nonneg_right hh (pow_nonneg hW s)).trans
    rw [←mul_pow,mul_comm _ (W _)]
    exact pow_le_pow_left₀ (by positivity) (h.step hp hc hd ht) s

end
end A270706

namespace A270706
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

lemma roots_one (n : ℕ) : (rootsAt n 1).card = 1 := by simp [rootsAt]

lemma roots_crt {a b : ℕ} (hc : a.Coprime b) (n : ℕ) :
    (rootsAt n (a*b)).card = (rootsAt n a).card*(rootsAt n b).card := by
  by_cases ha : a = 0
  · simp [ha,rootsAt]
  by_cases hb : b = 0
  · simp [hb,rootsAt]
  rw [←card_product]
  refine card_bij (fun x _ => (x%a,x%b)) ?_ ?_ ?_
  · intro x hx
    have hh := (mem_filter.mp hx).2
    rw [Nat.cast_mul] at hh
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      (same_residue (Nat.mod_modEq x a)).mpr ((dvd_mul_right ..).trans hh)⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      (same_residue (Nat.mod_modEq x b)).mpr ((dvd_mul_left ..).trans hh)⟩⟩
  · intro x hx y hy hxy
    have hh : x ≡ y [MOD a*b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj hxy)
    exact hh.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    obtain ⟨hi',hi''⟩ := mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := mem_filter.mp hj
    let z := Nat.chineseRemainder hc i j
    obtain ⟨h1,h2⟩ := z.property
    have hd : ((a*b:ℕ):ℤ) ∣ shift n ((z.val:ℤ)+1) := by
      rw [Int.natCast_mul]
      have hci : IsCoprime (a:ℤ) b := hc.isCoprime
      exact hci.mul_dvd ((same_residue h1).mpr hi'') ((same_residue h2).mpr hj'')
    refine ⟨z.val,mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul hc i j ha hb),hd⟩,?_⟩
    exact Prod.ext ((@Eq.trans ℕ _ _ _ h1) (Nat.mod_eq_of_lt (mem_range.mp hi')))
      ((@Eq.trans ℕ _ _ _ h2) (Nat.mod_eq_of_lt (mem_range.mp hj')))

def rootAF (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun q => (rootsAt n q).card,by simp [rootsAt]⟩

def primitiveAF (n : ℕ) : ArithmeticFunction ℝ := rootAF n * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

lemma rootAF_mult (n : ℕ) : (rootAF n).IsMultiplicative := by
  refine ⟨?_,?_⟩
  · change ((rootsAt n 1).card:ℝ) = 1
    rw [roots_one,Nat.cast_one]
  · intro a b hc
    change ((rootsAt n (a*b)).card:ℝ) = _ * _
    rw [roots_crt hc,Nat.cast_mul]
    rfl

lemma prim_mult (n : ℕ) : (primitiveAF n).IsMultiplicative :=
  (rootAF_mult n).mul isMultiplicative_moebius.intCast

lemma prim_sum (n q : ℕ) : ∑ d ∈ q.divisors, primitiveAF n d = (rootsAt n q).card := by
  rw [←coe_mul_zeta_apply,primitiveAF,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]
  rfl

def coeffMean (n q : ℕ) : ℝ := (chi q:ℝ)*primitiveAF n q/q

lemma coeffMean_mult (n : ℕ) : multi (coeffMean n) := by
  constructor
  · simp [coeffMean,(prim_mult n).1,chi]
  · intro a b hc
    unfold coeffMean
    rw [(prim_mult n).2 hc,chi_mul]
    push_cast
    ring


lemma prim_step {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    primitiveAF n (p^(k+1)) = (rootsAt n (p^(k+1))).card - ((rootsAt n (p^k)).card:ℝ) := by
  have h := prim_sum n (p^(k+1))
  have e := prim_sum n (p^k)
  rw [Nat.sum_divisors_prime_pow hp,sum_range_succ] at h
  rw [Nat.sum_divisors_prime_pow hp] at e
  linarith

def prob (n p k : ℕ) : ℝ := ((rootsAt n (p^k)).card:ℝ)/(p:ℝ)^k

lemma prob_zero (n p : ℕ) : prob n p 0 = 1 := by simp [prob,roots_one]

lemma prob_nonneg (n p k : ℕ) : 0 ≤ prob n p k := by unfold prob;positivity

lemma roots_lift {q p : ℕ} (hq : 0 < q) (n : ℕ) :
    (rootsAt n (q*p)).card ≤ (rootsAt n q).card*p := by
  refine le_trans (card_le_card_of_injOn (s := rootsAt n (q*p))
    (t := rootsAt n q ×ˢ range p) (fun x => (x%q,x/q)) ?_ ?_) ?_
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    rw [Nat.cast_mul] at h2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hq),
      (same_residue (Nat.mod_modEq x q)).mpr ((dvd_mul_right ..).trans h2)⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm];exact mem_range.mp h1))⟩
  · intro a _ b _ e
    have hh := Prod.mk.inj e
    have h := Nat.div_add_mod a q
    rw [hh.1,hh.2,Nat.div_add_mod] at h
    exact h.symm
  · rw [card_product,card_range]

lemma prob_mono {p : ℕ} (hp : 0 < p) (n : ℕ) : Antitone (prob n p) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold prob
  rw [pow_succ,pow_succ',←div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
  exact_mod_cast roots_lift (p := p) (pow_pos hp k) n


lemma chi_pow (p k : ℕ) : (chi (p^k):ℝ) = (chi p:ℝ)^k := by
  induction k with
  | zero => simp [chi]
  | succ k ih => rw [pow_succ,chi_mul,Int.cast_mul,ih,pow_succ]

lemma mean_step {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    coeffMean n (p^(k+1)) =
      (chi p:ℝ)^(k+1)*(prob n p (k+1) - prob n p k / p) := by
  unfold coeffMean prob
  rw [chi_pow,prim_step hp,Nat.cast_pow,div_div,pow_succ (p:ℝ)]
  ring

def localTerm (n p k : ℕ) : ℝ := (chi p:ℝ)^k*prob n p k
def localSum (n p k : ℕ) := ∑ i ∈ range k, localTerm n p i

lemma local_formula {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    mass (coeffMean n) (p^k) = localSum n p (k+1) - (chi p:ℝ)/p*localSum n p k := by
  unfold mass
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero => simp [localSum,localTerm,prob_zero,(coeffMean_mult n).1]
  | succ k ih =>
    rw [sum_range_succ,ih,mean_step hp]
    unfold localSum
    rw [sum_range_succ _ (k+1),sum_range_succ _ k]
    unfold localTerm
    rw [pow_succ (chi p:ℝ)]
    ring


lemma alt_bound {t : ℕ → ℝ} (ht : Antitone t) (hn : ∀ i, 0 ≤ t i) (l : ℕ) :
    0 ≤ ∑ i ∈ range l, (-1:ℝ)^i*t i := by
  induction l using Nat.strong_induction_on generalizing t with
  | h l ih =>
    match l with
    | 0 => simp
    | 1 => simpa using hn 0
    | k+2 =>
      rw [sum_range_succ',sum_range_succ']
      simp only [pow_succ,mul_neg_one,neg_neg,pow_zero,one_mul,neg_mul]
      have h := ih k (by omega) (t := fun i => t (i+1+1))
        (fun i j h => ht (by omega)) (fun i => hn _)
      linarith [ht (Nat.zero_le 1)]


lemma local_split {p : ℕ} (hp : p.Prime) (hs : Split p) (n k : ℕ) :
    1/8 ≤ mass (coeffMean n) (p^(k+1)) := by
  have he : (chi p:ℝ) = 1 := by rw [show chi p = 1 from if_pos hs]; norm_num
  have h0 (i : ℕ) : 0 ≤ localTerm n p i := by
    simpa [localTerm,he] using prob_nonneg n p i
  have hh : 1 ≤ localSum n p (k+1) := by
    unfold localSum
    rw [sum_range_succ']
    have e : localTerm n p 0 = 1 := by simp [localTerm,prob_zero]
    rw [e]
    exact le_add_of_nonneg_left (sum_nonneg fun i _ => h0 _)
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  rw [local_formula hp,he]
  have hx : localSum n p (k+1+1) = localSum n p (k+1) + localTerm n p (k+1) :=
    sum_range_succ .. 
  rw [hx]
  nlinarith [h0 (k+1)]

lemma local_inert {p : ℕ} (hp : Inert p) (n k : ℕ) :
    1/8 ≤ mass (coeffMean n) (p^(k+1)) := by
  have h5 : 5 ≤ p := by have := hp.2;omega
  have h1 : (5:ℝ) ≤ p := by exact_mod_cast h5
  have he : (chi p:ℝ) = -1 := by
    have h : chi p = -1 := by unfold chi; have := hp.2; split_ifs <;> omega
    rw [h];norm_num
  have h0 (j : ℕ) : 0 ≤ localSum n p j := by
    simpa only [localSum,localTerm,he] using alt_bound (prob_mono hp.1.pos n) (prob_nonneg n p) j
  have h2 : prob n p 1 ≤ 4/5 := by
    have h3 : ((rootsAt n p).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound (n := n) hp.1 h5
    simp only [prob,pow_one]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
    linarith
  have hh : 1/8 ≤ localSum n p (k+1+1) := by
    unfold localSum
    rw [sum_range_succ',sum_range_succ']
    simp only [localTerm,he,pow_succ,mul_neg_one,neg_neg,pow_zero,one_mul,neg_mul,prob_zero]
    have h := alt_bound (t := fun i => prob n p (i+1+1))
      (fun i j h => prob_mono hp.1.pos n (by omega)) (fun i => prob_nonneg _ _ _) k
    linarith
  rw [local_formula hp.1,he]
  have hn : (-1:ℝ)/p*localSum n p (k+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) (h0 (k+1))
  linarith

lemma mean_local {q : ℕ} (hq : PP q) (n : ℕ) : 1/8 ≤ mass (coeffMean n) q := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  by_cases h2 : p = 2
  · subst p
    rw [local_formula hp]
    have he : (chi 2:ℝ) = 0 := by norm_num [chi]
    simp [he,localSum,sum_range_succ',localTerm,prob_zero]
    norm_num
  by_cases hs : Split p
  · exact local_split hp hs n k
  · have hodd := hp.eq_two_or_odd.resolve_left h2
    exact local_inert ⟨hp,by unfold Split at hs;omega⟩ n k


end
end A270706

namespace A270706
open Finset Real
noncomputable section

def dy (k : ℕ) : ℝ := 2^(k/10)
def envelope (q : ℕ) : ℝ := 48 / (q.minFac * dy (q.factorization q.minFac))

lemma minfac_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p^(k+1)).minFac = p := by
  have he := Nat.minFac_prime (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).ne'
  exact (Nat.dvd_prime hp).mp (he.dvd_of_dvd_pow (Nat.minFac_dvd _)) |>.resolve_left he.ne_one

lemma envelope_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    envelope (p^(k+1)) = 48 / (p * dy (k+1)) := by
  rw [envelope,minfac_pp hp,Nat.factorization_pow_self hp]

lemma prob_decay {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) (n : ℕ) :
    prob n p k ≤ 16/((p:ℝ)*dy k) := by
  have hp0 := hp.pos
  have hp' : (0:ℝ)<p := by positivity
  by_cases he : k/10 = 0
  · apply (prob_mono hp.pos n hk).trans
    simp only [prob,pow_one,dy,he,pow_zero,mul_one]
    apply div_le_div_of_nonneg_right _ hp'.le
    have hb : (rootsAt n p).card ≤ 16 := by
      by_cases hl : 5 ≤ p
      · exact (roots_bound hp hl).trans (by decide)
      exact (card_filter_le ..).trans (by rw [card_range];omega)
    exact_mod_cast hb
  let q := p^k
  let L := p^(k/10)
  have hc : (4*1).Coprime q := by
    have hh : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr ho
    simpa [q] using ((hh.symm.pow_left 2).pow_right k)
  have hL : 0 < L := pow_pos hp0 _
  have hl : L^10 ≤ q := by
    unfold q L
    rw [←pow_mul]
    exact Nat.pow_le_pow_right hp0 (Nat.div_mul_le_self k 10)
  have hh := fibre_bound (X := q) (A := 1) hc hL hl (8*n+1)
  have hs : rootsAt n q ⊆ (range q).filter
      (fun x => G (1+1*x) ≡ 8*n+1 [MOD q]) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨h1,?_⟩
    rw [Nat.modEq_iff_dvd]
    simpa [shift,G,add_comm 1] using h2
  have hq := pow_pos hp0 k
  have hle : L ≤ q := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) L).trans hl
  have hbound : (rootsAt n q).card*L ≤ 8*q := by
    have hi := Nat.mul_le_mul_right L ((card_le_card hs).trans hh)
    nlinarith [Nat.div_mul_le_self q L]
  have hlo : p*2^(k/10) ≤ 2*L := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero he
    unfold L
    rw [hi,pow_succ,pow_succ]
    have ht := Nat.pow_le_pow_left hp.two_le i
    nlinarith
  have htot : (rootsAt n q).card*(p*2^(k/10)) ≤ 16*q := by
    nlinarith [Nat.mul_le_mul_left (rootsAt n q).card hlo]
  unfold prob dy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold q at htot
  exact_mod_cast htot


lemma mean_decay {q : ℕ} (hq : PP q) (n : ℕ) : |coeffMean n q| ≤ envelope q := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  have hp0 := hp.pos
  rw [mean_step hp,envelope_pp hp,abs_mul,abs_pow]
  have hh : |(chi p:ℝ)| ≤ 1 := by unfold chi; split_ifs <;> norm_num
  by_cases ho : p = 2
  · subst p
    have h0 : (chi 2:ℝ) = 0 := by norm_num [chi]
    rw [h0,abs_zero,zero_pow (Nat.succ_ne_zero _),zero_mul]
    unfold dy; positivity
  have h := prob_decay hp ho (Nat.succ_pos k) n
  have h2 : prob n p k / p ≤ 32/((p:ℝ)*dy (k+1)) := by
    by_cases hk : k = 0
    · rw [hk,prob_zero,show dy (0+1) = 1 by norm_num [dy]]
      rw [mul_one]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h3 : dy (k+1) ≤ 2*dy k := by
      rw [dy,dy,mul_comm,←pow_succ]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (1:ℝ) ≤ p := by exact_mod_cast hp0
    have hd : 0 < dy k := by unfold dy;positivity
    have hd' : 0 < dy (k+1) := by unfold dy;positivity
    have h5 := prob_decay hp ho (Nat.pos_of_ne_zero hk) n
    apply le_trans (div_le_self (prob_nonneg n p k) h4)
    apply h5.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _)
    (pow_le_one₀ (abs_nonneg _) hh)) ?_
  apply (abs_sub ..).trans
  rw [abs_of_nonneg (prob_nonneg ..),abs_of_nonneg (div_nonneg (prob_nonneg ..) (by positivity))]
  convert add_le_add h h2 using 1
  ring

lemma mean_law (M n : ℕ) : Law M envelope (coeffMean n) :=
  ⟨coeffMean_mult n,fun _ hq => mean_decay (mem_heights.mp hq).2 n,
    fun _ hq => mean_local (mem_heights.mp hq).2 n⟩

def account (k : ℕ) : ℝ :=
  (((k/10:ℕ)+1:ℝ)*(200-10*(k%10:ℕ)) + 200)/dy k

lemma account_step (k : ℕ) : (k:ℝ)/dy k ≤ account k-account (k+1) := by
  have hk : (k:ℝ) = 10*(k/10:ℕ) + (k%10:ℕ) := by exact_mod_cast (Nat.div_add_mod k 10).symm
  have hr : ((k%10:ℕ):ℝ) < 10 := by exact_mod_cast Nat.mod_lt k (by decide : 0 < 10)
  unfold account dy
  by_cases he : k%10 = 9
  · rw [show (k+1)/10 = k/10+1 by omega,show (k+1)%10 = 0 by omega,pow_succ]
    push_cast
    field_simp
    rw [he] at hk ⊢
    push_cast at hk ⊢
    linarith
  · rw [show (k+1)/10 = k/10 by omega,show (k+1)%10 = k%10 + 1 by omega]
    push_cast
    field_simp
    linarith

lemma dy_sum (K : ℕ) : ∑ k ∈ range K, (k:ℝ)/dy k ≤ 400 := by
  apply (sum_le_sum fun k (_ : k ∈ range K) => account_step k).trans
  rw [sum_range_sub']
  have he : account 0 = 400 := by norm_num [account,dy]
  have ht : 0 ≤ account K := by
    have hr : ((K%10:ℕ):ℝ) < 10 := by exact_mod_cast Nat.mod_lt K (by decide : 0 < 10)
    unfold account dy
    have h0 : 0 ≤ 200-10*((K%10:ℕ):ℝ) := by linarith
    positivity
  linarith


end
end A270706

namespace A270706
open Finset Real
noncomputable section

def ppIndex (q : ℕ) : ℕ × ℕ := (q.minFac,q.factorization q.minFac)

lemma pp_index {p : ℕ} (hp : p.Prime) (k : ℕ) : ppIndex (p^(k+1)) = (p,k+1) := by
  rw [ppIndex,minfac_pp hp,Nat.factorization_pow_self hp]

lemma heights_index {m : ℕ} (hm : 0 < m) :
    (heights m).image ppIndex ⊆ m.primeFactors ×ˢ range (m+1) := by
  intro t ht
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨h1,h2⟩,p,k,hp,rfl⟩ := mem_heights.mp hq
  rw [pp_index hp]
  have h3 : k+1 ≤ p^(k+1) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)
  exact mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,
    (dvd_pow_self p (Nat.succ_ne_zero k)).trans h1,h2⟩,
    mem_range.mpr (Nat.lt_succ_of_le (h3.trans (Nat.le_of_dvd hm h1)))⟩

lemma prime_top {m p : ℕ} (hp : p ∈ m.primeFactors) : p.Prime ∧ p ≤ topSize m := by
  obtain ⟨h,h1,h2⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨h,topSize_max (mem_heights.mpr ⟨⟨h1,h2⟩,p,0,h,by simp⟩)⟩

lemma envelope_weight (m : ℕ) (hm : 0 < m) :
    (∑ q ∈ heights m, log q * envelope q) ≤ 38400*log (topSize m) := by
  let g := fun t : ℕ × ℕ => 48*(log t.1/t.1)*(t.2/dy t.2)
  have hi : Set.InjOn ppIndex (heights m) := by
    intro q hq r hr e
    obtain ⟨p,k,hp,rfl⟩ := (mem_heights.mp hq).2
    obtain ⟨t,j,ht,rfl⟩ := (mem_heights.mp hr).2
    rw [pp_index hp,pp_index ht] at e
    obtain ⟨rfl,h⟩ := Prod.mk.inj e
    rw [h]
  calc
    _ = ∑ t ∈ (heights m).image ppIndex, g t := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro q hq
      obtain ⟨p,k,hp,rfl⟩ := (mem_heights.mp hq).2
      rw [pp_index hp,envelope_pp hp,Nat.cast_pow,Real.log_pow]
      dsimp only [g]
      ring
    _ ≤ ∑ t ∈ m.primeFactors ×ˢ range (m+1), g t := by
      apply sum_le_sum_of_subset_of_nonneg (heights_index hm)
      intro t ht _
      have hp := (prime_top (mem_product.mp ht).1).1
      have hh := log_nonneg (show (1:ℝ) ≤ t.1 by exact_mod_cast hp.one_lt.le)
      unfold g dy
      positivity
    _ ≤ ∑ p ∈ m.primeFactors, 19200*(log p/p) := by
      rw [sum_product]
      refine sum_le_sum fun p hp => ?_
      have h1 := (prime_top hp).1
      have hh := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast h1.one_lt.le)
      dsimp only [g]
      rw [←mul_sum]
      convert (mul_le_mul_of_nonneg_left (dy_sum (m+1))
        (show 0 ≤ 48*(log p/p) by positivity)) using 1
      ring
    _ ≤ _ := by
      rw [←mul_sum]
      linarith [sum_prime_logs (s := m.primeFactors) (topSize_one m) (fun _ hp => prime_top hp)]

lemma rate_upper {m : ℕ} (hm : 1 < m) :
    rate envelope m ≤ 38403*log (topSize m) := by
  have hh := Nat.minFac_prime (show m ≠ 1 by omega)
  have he := (prime_top (Nat.mem_primeFactors.mpr
    ⟨hh,Nat.minFac_dvd m,by omega⟩)).2
  have hb : (2:ℝ) ≤ topSize m := by exact_mod_cast hh.two_le.trans he
  have hlog : 1/2 ≤ log (topSize m) := by
    apply le_trans _ (log_le_log (by norm_num) hb)
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  unfold rate
  linarith [envelope_weight m (by omega)]

def degree : ℕ := 1000000

lemma mean_control {m : ℕ} (hm : 0 < m) :
    Control m degree envelope (rate envelope) := by
  refine rate_control hm (by decide) ?_ ?_
  · intro q _
    unfold envelope dy
    positivity
  · intro r _ hr
    have he : (degree:ℝ) = 1000000 := by norm_num [degree]
    rw [he]
    linarith [rate_upper hr,log_topSize (m := r)]


lemma pp_lcm {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : PP q)
    (hd : q ∣ a.lcm b) : q ∣ a ∨ q ∣ b := by
  obtain ⟨p,k,hp,rfl⟩ := hq
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne' hb.ne'),
    Nat.factorization_lcm ha.ne' hb.ne'] at hd
  rw [hp.pow_dvd_iff_le_factorization ha.ne',hp.pow_dvd_iff_le_factorization hb.ne']
  exact le_max_iff.mp hd

lemma cutoff_lcm (B : ℕ) : ∃ m : ℕ, 0 < m ∧ (∀ d ∈ Icc 1 B, d ∣ m) ∧
    ∀ q ∈ heights m, q ≤ B := by
  induction B with
  | zero =>
    refine ⟨1,by decide,by simp,?_⟩
    intro q hq
    obtain ⟨⟨hd,_⟩,p,k,hp,rfl⟩ := mem_heights.mp hq
    exact False.elim ((one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)).not_ge
      (Nat.le_of_dvd (by decide) hd))
  | succ B ih =>
    obtain ⟨m,hm,h1,h2⟩ := ih
    have hb := Nat.succ_pos B
    refine ⟨m.lcm (B+1),Nat.pos_of_ne_zero (Nat.lcm_ne_zero hm.ne' hb.ne'),?_,?_⟩
    · intro d hd
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
      rcases hhi.eq_or_lt with rfl|ht
      · exact Nat.dvd_lcm_right .. 
      exact (h1 d (mem_Icc.mpr ⟨hlo,Nat.le_of_lt_succ ht⟩)).trans (Nat.dvd_lcm_left ..)
    · intro q hq
      obtain ⟨⟨hd,_⟩,hp⟩ := mem_heights.mp hq
      rcases pp_lcm hm hb hp hd with h|h
      · exact Nat.le_succ_of_le (h2 q (mem_heights.mpr ⟨⟨h,hm.ne'⟩,hp⟩))
      · exact Nat.le_of_dvd hb h

def rangePower : ℕ := 160000000000

theorem uniform_major {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
      ∀ n : ℕ, 1 ≤ 2*(∑ q ∈ u, coeffMean n q)*(38403*log B)^degree := by
  obtain ⟨m,hm,hd,ht⟩ := cutoff_lcm B
  have hm1 : 1 < m := Nat.le_of_dvd hm (hd 2 (mem_Icc.mpr ⟨by decide,hb⟩))
  have hs := mean_control hm
  have htm := topSize_one m
  have hh := log_le_log (by positivity : (0:ℝ)<topSize m)
    (show (topSize m:ℝ) ≤ B by exact_mod_cast topSize_le (by omega) ht)
  have hr : rate envelope m ≤ 38403*log B := by linarith [rate_upper hm1]
  have hlg : 0 < log B := log_pos (by exact_mod_cast (show 1 < B by omega))
  let L := rangePower * log B
  have he : (degree:ℝ) = 1000000 := by norm_num [degree]
  have he' : (rangePower:ℝ) = 160000000000 := by norm_num [rangePower]
  have hl : log B+4*degree*rate envelope m < L := by
    unfold L
    rw [he,he']
    linarith
  have hw := hs.nonneg m dvd_rfl
  obtain ⟨u,hu,hh'⟩ := cut_positive hm hs (show 4*degree*rate envelope m < L by linarith)
  refine ⟨u,?_,?_,?_⟩
  · intro d h
    apply hu.2.2 _ (Nat.mem_divisors.mpr ⟨hd d h,hm.ne'⟩)
    obtain ⟨h1,h2⟩ := mem_Icc.mp h
    have hlog := log_le_log (by positivity : (0:ℝ)<d)
      (by exact_mod_cast h2 : (d:ℝ) ≤ B)
    linarith [show 0 ≤ (degree:ℝ)*rate envelope m by positivity]
  · intro d h
    have hd' := Nat.pos_of_mem_divisors (hu.1 h)
    refine mem_Icc.mpr ⟨hd',?_⟩
    have hb' : 0 < B := by omega
    have ht' : (d:ℝ) ≤ (B:ℝ)^rangePower := by
      apply (log_le_log_iff (by positivity) (by positivity)).mp
      rw [log_pow]
      exact hu.2.1 _ h
    exact_mod_cast ht'
  · intro n
    have hw1 : 1 ≤ rate envelope 1 := by
      have h := rate_base (m := 1) (β := envelope)
        (fun q _ => by unfold envelope dy; positivity)
      linarith [log_topSize (m := 1)]
    have hf := mean_law m n
    have ha := hh' _ hf
    have hc := mass_lower hm hs hw1 dvd_rfl hf
    apply hc.trans
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ hw hr _) (by positivity)
      (by linarith [hf.mass_pos hm])


end
end A270706

namespace A270706
open Finset
noncomputable section

def ram (q : ℕ) (m : ℤ) : ℝ :=
  (if q=1 then 1 else 0) + ∑ i ∈ nums q, (wave (i*((m:ℝ)/q))).re

lemma to_raw (d : ℕ) {w : Fr} (hw : w ∈ d.divisors.sigma nums) :
    (⟨w,d/w.1⟩ : MF) ∈ multipleFreqs 1 d := by
  obtain ⟨q,a⟩ := w
  obtain ⟨h,h1⟩ := mem_sigma.mp hw
  have hq := Nat.pos_of_mem_divisors h
  have h0 := Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2
  have hl := Nat.le_of_dvd h0 (Nat.mem_divisors.mp h).1
  exact reduced_mem.mpr ⟨⟨⟨hq,hl⟩,Nat.coprime_one_right _⟩,mem_num.mp h1,
    ⟨Nat.div_pos hl hq,le_rfl⟩,Nat.coprime_one_right _⟩

lemma clear_den (d : ℕ) {w : Fr} (hw : w ∈ d.divisors.sigma nums) :
    d/w.1*w.1 = d := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp hw).1).1

lemma ram_div {d : ℕ} (hd : 0 < d) (m : ℤ) :
    ∑ q ∈ d.divisors, ram q m = if (d:ℤ) ∣ m then (d:ℝ) else 0 := by
  have hw := congrArg Complex.re (wave_sum hd m)
  rw [show range d = insert 0 (Ico 1 d) by ext; simp; omega,sum_insert (by simp)] at hw
  simp only [Nat.cast_zero,zero_mul,wave_zero,Complex.add_re,Complex.one_re,Complex.re_sum,
    apply_ite Complex.re,Complex.natCast_re,Complex.zero_re] at hw
  unfold ram
  rw [sum_add_distrib,sum_ite_eq',if_pos (Nat.mem_divisors.mpr ⟨one_dvd _,hd.ne'⟩),
    sum_sigma',←hw]
  congr 1
  apply sum_bij (fun w _ => d/w.1*w.2)
  · intro w h
    have he := (raw_mem.mp (expand_mem (to_raw d h))).2
    change 0 < d/w.1*w.2 ∧ d/w.1*w.2 < d/w.1*w.1 at he
    rw [clear_den d h] at he
    exact mem_Ico.mpr he
  · intro w h v g e
    have he : expandFrac ⟨w,d/w.1⟩ = expandFrac ⟨v,d/v.1⟩ := by
      simp only [expandFrac,clear_den d h,clear_den d g,e]
    exact congrArg Sigma.fst (expand_injective (to_raw d h) (to_raw d g) he)
  · intro i hi
    have h : (⟨d,i⟩ : Fr) ∈ raw 1 d :=
      raw_mem.mpr ⟨⟨⟨hd,le_rfl⟩,Nat.coprime_one_right _⟩,mem_Ico.mp hi⟩
    obtain ⟨⟨⟨q,a⟩,u⟩,hz,e⟩ := expand_surjective _ h
    have h1 : u*q = d := congrArg Sigma.fst e
    have h2 : u*a = i := congrArg (fun w : Fr => w.2) e
    have hq := (reduced_mem.mp hz).1.1.1
    refine ⟨⟨q,a⟩,mem_sigma.mpr ⟨Nat.mem_divisors.mpr
      ⟨⟨u,by rw [mul_comm,h1]⟩,hd.ne'⟩,mem_num.mpr (reduced_mem.mp hz).2.1⟩,?_⟩
    dsimp
    rw [←h1,Nat.mul_div_cancel _ hq,h2]
  · intro w h
    let u := d/w.1
    have hu : 0 < (u:ℝ) := by exact_mod_cast (mem_den.mp (mem_sigma.mp (to_raw d h)).2).1.1
    have he : (u:ℝ)*w.1 = d := by exact_mod_cast clear_den d h
    have hq : (0:ℝ) < w.1 := by exact_mod_cast Nat.pos_of_mem_divisors (mem_sigma.mp h).1
    change (wave _).re = (wave (((u*w.2:ℕ):ℝ)*((m:ℝ)/d))).re
    rw [Nat.cast_mul,←he]
    congr 2
    field_simp


def rwave (n q x : ℕ) := ram q (shift n (x+1))

lemma wave_congr {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : a ≡ b [ZMOD (q:ℤ)]) :
    wave ((a:ℝ)/q) = wave ((b:ℝ)/q) := by
  have he := (wave_frac_iff hq (b-a)).mpr (Int.modEq_iff_dvd.mp h)
  calc
    _ = wave ((a:ℝ)/q)*wave (((b-a:ℤ):ℝ)/q) := by rw [he,mul_one]
    _ = _ := by rw [←wave_add]; congr 1; push_cast; ring

lemma rwave_period {q : ℕ} (hq : 0 < q) (n x : ℕ) : rwave n q (q+x) = rwave n q x := by
  have h : ((↑(q+x:ℕ):ℤ)+1) ≡ (x:ℤ)+1 [ZMOD (q:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-1,by push_cast;ring⟩
  unfold rwave ram
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [wave_nat_mul,wave_nat_mul,wave_congr hq (shift_congr h)]

lemma periods {q : ℕ} (hq : 0 < q) (n k : ℕ) :
    ∑ x ∈ range (q*k), rwave n q x = (k:ℝ)*∑ x ∈ range q, rwave n q x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,sum_range_add]
    simp_rw [rwave_period hq,ih]
    push_cast
    ring

lemma full_period {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ x ∈ range q, rwave n q x = (q:ℝ)*primitiveAF n q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have hs : ∑ d ∈ q.divisors, ∑ x ∈ range q, rwave n d x =
        ∑ d ∈ q.divisors, (q:ℝ)*primitiveAF n d := by
      rw [sum_comm,←mul_sum,prim_sum]
      simp_rw [rwave,ram_div hq]
      rw [rootsAt,card_filter,Nat.cast_sum,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split <;> simp
    have hmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl,hq.ne'⟩
    have he : ∑ d ∈ q.divisors.erase q, ∑ x ∈ range q, rwave n d x =
        ∑ d ∈ q.divisors.erase q, (q:ℝ)*primitiveAF n d := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨hne,hd⟩ := mem_erase.mp hd
      have hd0 := Nat.pos_of_mem_divisors hd
      have hlt := lt_of_le_of_ne (Nat.le_of_dvd hq (Nat.mem_divisors.mp hd).1) hne
      have hl := ih d hlt hd0
      obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp hd).1
      rw [hk,periods hd0,hl,Nat.cast_mul]
      ring
    rw [←add_sum_erase _ _ hmem,←add_sum_erase q.divisors (fun d => (q:ℝ)*primitiveAF n d) hmem,
      he] at hs
    exact add_right_cancel hs


lemma ram_abs {q : ℕ} (hq : 0 < q) (m : ℤ) : |ram q m| ≤ (q:ℝ) := by
  have hb : (nums q).card ≤ q-1 := by
    simpa [nums] using (card_filter_le (Ico 1 q) (fun i => i.Coprime q))
  unfold ram
  apply (abs_add_le ..).trans
  have h1 : |(if q=1 then 1 else (0:ℝ))| ≤ 1 := by split <;> norm_num
  apply le_trans (add_le_add h1 (abs_sum_le_sum_abs ..))
  calc
    _ ≤ 1 + ∑ _i ∈ nums q, (1:ℝ) := by
      gcongr with i
      exact (Complex.abs_re_le_norm _).trans_eq (Auxiliary.norm_e _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (by omega : 1+(nums q).card ≤ q)

lemma part_abs {q : ℕ} (hq : 0 < q) (n X : ℕ) :
    |∑ x ∈ range X, rwave n q x| ≤ (X:ℝ)*q := by
  apply (abs_sum_le_sum_abs ..).trans
  simpa [nsmul_eq_mul,rwave] using (sum_le_sum (s := range X) (fun x _ =>
    ram_abs hq (shift n (x+1))))

lemma prim_abs {q : ℕ} (hq : 0 < q) (n : ℕ) : |primitiveAF n q| ≤ (q:ℝ) := by
  have h := part_abs hq n q
  rw [full_period hq,abs_mul,Nat.abs_cast] at h
  exact le_of_mul_le_mul_left h (by positivity)

lemma offset_period {q : ℕ} (hq : 0 < q) (n k x : ℕ) :
    rwave n q (q*k+x) = rwave n q x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,add_comm (q*k),add_assoc,rwave_period hq,ih]

lemma period_error {q : ℕ} (hq : 0 < q) (n X : ℕ) :
    |(∑ x ∈ range X, rwave n q x) - X*primitiveAF n q| ≤ 2*(q:ℝ)^2 := by
  have hX := Nat.div_add_mod X q
  conv_lhs =>
    arg 1
    lhs
    rw [←hX,sum_range_add,periods hq,full_period hq]
  simp_rw [offset_period hq]
  have he : (q:ℝ)*(X/q:ℕ)+(X%q:ℕ) = X := by exact_mod_cast hX
  rw [show (X/q:ℕ)*(q*primitiveAF n q)+(∑ x ∈ range (X%q), rwave n q x) -
      (X:ℝ)*primitiveAF n q = (∑ x ∈ range (X%q), rwave n q x) -
      (X%q:ℕ)*primitiveAF n q by linear_combination primitiveAF n q * he]
  apply (abs_sub ..).trans
  rw [abs_mul,Nat.abs_cast]
  have hlt : ((X%q:ℕ):ℝ) < q := by exact_mod_cast Nat.mod_lt X hq
  nlinarith [part_abs hq n (X%q),mul_le_mul_of_nonneg_left (prim_abs hq n)
    (Nat.cast_nonneg (α := ℝ) (X%q))]

def segment (n q X b : ℕ) : ℝ :=
  ∑ x ∈ range X, rwave n q (b*X+x)

lemma segment_error {q : ℕ} (hq : 0 < q) (n X b : ℕ) :
    |segment n q X b - X*primitiveAF n q| ≤ 4*(q:ℝ)^2 := by
  have h1 := period_error hq n (b*X+X)
  have h2 := period_error hq n (b*X)
  rw [sum_range_add,Nat.cast_add] at h1
  unfold segment
  rw [abs_le] at *
  constructor <;> linarith

end
end A270706


namespace A270706
open Finset
noncomputable section

lemma rem_range (d : ℕ) : 0 ≤ remainder d ∧ remainder d ≤ 2/((d:ℝ)+1) := by
  exact ⟨div_nonneg (charSum_bds d).1 (by positivity),
    div_le_div_of_nonneg_right (charSum_bds d).2 (by positivity)⟩

lemma balance_tail {d D : ℕ} (h : d ≤ D) :
    balance D + 2/((D:ℝ)+1) ≤ balance d + 2/((d:ℝ)+1) := by
  induction D, h using Nat.le_induction with
  | base => exact le_rfl
  | succ D _ ih =>
    rw [balance_step]
    push_cast
    have he := mul_le_mul_of_nonneg_right (charSum_bds (D+1)).2 (recip_drop D)
    simp only [div_eq_mul_inv] at he ih ⊢
    linarith

lemma weight_interval {d : ℕ} (hd : 0 < d) :
    1/2 ≤ mainWeight 1 d ∧ mainWeight 1 d ≤ 2 := by
  have h1 : balance 1 = 1/2 := by norm_num [balance,mainWeight,denoms,remainder,charSum,chi]
  have hl := balance_mono (show 1 ≤ d from hd)
  have hu := balance_upper d
  rw [h1] at hl
  unfold balance at hl hu
  obtain ⟨h2,h3⟩ := rem_range d
  constructor <;> linarith

lemma weight_short {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) :
    |mainWeight 1 (D/q)-mainWeight 1 D| ≤ 2*q/(D:ℝ) := by
  have hh := Nat.div_le_self D q
  have ht := balance_tail hh
  have hl := balance_mono hh
  have he : 2/(((D/q:ℕ):ℝ)+1) ≤ 2*(q:ℝ)/D := by
    have h0 : 0 < D := by omega
    have h1 : (D:ℝ) < ((D/q:ℕ)+1:ℝ)*q := by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (D/q)))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  apply le_trans _ he
  rw [abs_le]
  unfold balance at ht hl
  obtain ⟨h1,h2⟩ := rem_range D
  obtain ⟨h3,h4⟩ := rem_range (D/q)
  constructor <;> linarith

def row (n D X b q : ℕ) : ℝ := amp 1 D q * segment n q X b

lemma row_error {q D X : ℕ} (hq : 0 < q) (hd : q ≤ D) (hx : X ≤ D) (n b : ℕ) :
    |row n D X b q - (X:ℝ)*mainWeight 1 D*coeffMean n q| ≤ 10*q := by
  have hh := Nat.div_pos hd hq
  have hq' : (0:ℝ) < q := by positivity
  have hd' : (0:ℝ) < D := by exact_mod_cast hq.trans_le hd
  have h1 : |mainWeight 1 (D/q)| ≤ 2 := by
    obtain ⟨hl,hu⟩ := weight_interval hh
    rwa [abs_of_nonneg (by linarith)]
  have h2 := weight_short hq hd
  let a := mainWeight 1 (D/q)
  let c := mainWeight 1 D
  let t := primitiveAF n q
  have e : row n D X b q - (X:ℝ)*c*coeffMean n q =
      ((chi q:ℝ)/q)*(a*(segment n q X b-X*t)+(a-c)*X*t) := by
    unfold row amp a c t coeffMean; ring
  rw [e,abs_mul,abs_div,Nat.abs_cast]
  have h3 : |a*(segment n q X b-X*t)+(a-c)*X*t| ≤ 2*(4*(q:ℝ)^2)+(2*q/(D:ℝ))*X*q := (abs_add_le (a*(segment n q X b-X*t)) ((a-c)*X*t)).trans (by
    rw [abs_mul,abs_mul,abs_mul (a-c),Nat.abs_cast]
    exact add_le_add (mul_le_mul h1 (segment_error hq n X b) (abs_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg X))
        (prim_abs hq n) (abs_nonneg _) (by positivity)))
  apply (mul_le_mul (div_le_div_of_nonneg_right (chi_abs q) hq'.le) h3
    (abs_nonneg _) (by positivity)).trans
  have hx' : (X:ℝ) ≤ D := by exact_mod_cast hx
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg (q:ℝ))]

lemma retained_sum {K D X : ℕ} {u : Finset ℕ} (hk : K ≤ D)
    (hx : X ≤ D) (hu : u ⊆ Icc 1 K) (n b : ℕ) :
    X*mainWeight 1 D*(∑ q ∈ u, coeffMean n q) ≤
      (∑ q ∈ u, row n D X b q) + 10*(K:ℝ)^2 := by
  rw [mul_sum]
  have hu' : (u.card:ℝ) ≤ K := by
    exact_mod_cast (show u.card ≤ K by simpa using card_le_card hu)
  calc
    _ ≤ ∑ q ∈ u, (row n D X b q+10*K) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h1,h2⟩ := mem_Icc.mp (hu hq)
      have hh := (abs_le.mp (row_error h1 (h2.trans hk) hx n b)).1
      linarith [show (q:ℝ) ≤ K by exact_mod_cast h2]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) K)]

def penalty (B : ℕ) : ℝ := (38403*Real.log B)^degree

lemma penalty_pos {B : ℕ} (hb : 2 ≤ B) : 0 < penalty B := by
  have hh : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  unfold penalty
  positivity

theorem major_lower {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
    ∀ {D X : ℕ}, B^rangePower ≤ D → X ≤ D →
      80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X → ∀ n b : ℕ,
      (X:ℝ) ≤ 8*penalty B*(∑ q ∈ u, row n D X b q) := by
  obtain ⟨u,h1,h2,h3⟩ := uniform_major hb
  refine ⟨u,h1,h2,?_⟩
  intro D X hd hx ht n b
  have hp := penalty_pos hb
  have hd0 : 0 < D := (pow_pos (show 0 < B by omega) rangePower).trans_le hd
  have hw := (weight_interval hd0).1
  have hm : 1 ≤ 2*(∑ q ∈ u, coeffMean n q)*penalty B := h3 n
  have hj := mul_le_mul_of_nonneg_left hm (show 0 ≤ (X:ℝ)*mainWeight 1 D from
    mul_nonneg (by positivity) (by linarith))
  have hh := mul_le_mul_of_nonneg_left (retained_sum hd hx h2 n b) hp.le
  linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) X)]


end
end A270706

namespace A270706
open Finset
noncomputable section

lemma den_one (D : ℕ) : denoms 1 D = Icc 1 D := by ext; simp [denoms]

lemma full_transform {D : ℕ} (hd : 0 < D) (m : ℤ) :
    (divisorWave 1 D m : ℝ) =
      ∑ q ∈ Icc 1 D, amp 1 D q*ram q m := by
  have he := congrArg Complex.re (transform 1 D m)
  simp only [Complex.intCast_re,Complex.add_re,Complex.ofReal_re,
    Complex.re_sum,Complex.re_ofReal_mul,freqs,den_one,sum_sigma] at he
  rw [he]
  simp only [ram,mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,
    sum_ite_eq',if_pos (mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ D from ⟨le_rfl,hd⟩)),mul_sum]
  congr 1
  simp [amp,chi]

lemma wave_trunc_one {m : ℤ} (hm : 0 ≤ m) (D : ℕ) :
    divisorWave 1 D m = truncSum D m.toNat := by
  unfold divisorWave truncSum
  rw [den_one]
  refine sum_congr rfl fun d _ => ?_
  simp only [show d ∣ m.toNat ↔ (d:ℤ) ∣ m by rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg hm]]

lemma rows_zero {D X b n : ℕ} (hd : 0 < D)
    (hz : ∀ x ∈ range X, divisorWave 1 D (shift n ((b*X+x:ℕ)+1:ℤ)) = 0) :
    ∑ q ∈ Icc 1 D, row n D X b q = 0 := by
  simp only [row,segment,mul_sum,rwave]
  rw [sum_comm]
  refine sum_eq_zero fun x hx => ?_
  rw [←full_transform hd,hz x hx,Int.cast_zero]

lemma vanished_waves {n X : ℕ} (hg : G (3*X) < cutoff n) (hf : ¬DoubleRep n) :
    ∃ b ∈ range 3, ∀ x ∈ range X,
      divisorWave 1 (cutoff n) (shift n ((b*X+x:ℕ)+1:ℤ)) = 0 := by
  classical
  have ex : ∃ b ∈ range 3, ∀ x ∈ range X, ¬visible n (b*X+x+1) := by
    by_contra! h
    choose! f hfx hfv using h
    let g := fun b => b*X+f b+1
    have hi : Set.InjOn g (range 3) := by
      intro i hi j hj he
      have hfi := mem_range.mp (hfx i hi)
      have hfj := mem_range.mp (hfx j hj)
      unfold g at he
      rcases lt_trichotomy i j with h1|h1|h1
      · have e := Nat.mul_le_mul_right X h1; rw [Nat.succ_mul] at e; omega
      · exact h1
      · have e := Nat.mul_le_mul_right X h1; rw [Nat.succ_mul] at e; omega
    have hh := visible_bound hf ((range 3).image g) (by
      intro i hi; obtain ⟨b,hb,rfl⟩ := mem_image.mp hi; exact hfv b hb)
    rw [card_image_of_injOn hi,card_range] at hh
    omega
  obtain ⟨b,hb,hv⟩ := ex
  refine ⟨b,hb,?_⟩
  intro x hx
  have hi := Nat.mul_le_mul_right X (mem_range.mp hb)
  rw [Nat.succ_mul] at hi
  have h1 := mem_range.mp hx
  let i := b*X+x+1
  have h2 : G i < cutoff n := (G_mono (by unfold i; omega)).trans_lt hg
  have h3 := h2.trans_le (Nat.sqrt_le_self _)
  have hm : 0 ≤ shift n i := by
    unfold G at h3
    unfold shift
    apply sub_nonneg.mpr
    exact_mod_cast h3.le
  rw [←Nat.cast_add_one,wave_trunc_one hm]
  exact by_contra fun h => hv x hx ⟨by omega,h2,h⟩

lemma vanished {n X : ℕ} (hg : G (3*X) < cutoff n) (hf : ¬DoubleRep n) :
    ∃ b ∈ range 3, ∑ q ∈ Icc 1 (cutoff n), row n (cutoff n) X b q = 0 := by
  obtain ⟨b,hb,h⟩ := vanished_waves hg hf
  exact ⟨b,hb,rows_zero (lt_of_le_of_lt (Nat.zero_le _) hg) h⟩

def tailRows (n X b : ℕ) (u : Finset ℕ) :=
  ∑ q ∈ Icc 1 (cutoff n) \ u, row n (cutoff n) X b q

theorem large_tail {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
    ∀ {n X : ℕ}, B^rangePower ≤ cutoff n → X ≤ cutoff n →
      80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X → G (3*X) < cutoff n →
      ¬ DoubleRep n → ∃ b ∈ range 3, (X:ℝ) ≤ -(8*penalty B*tailRows n X b u) := by
  obtain ⟨u,h1,h2,h3⟩ := major_lower hb
  refine ⟨u,h1,h2,?_⟩
  intro n X hd hx ht hg hf
  obtain ⟨b,hb',he⟩ := vanished hg hf
  refine ⟨b,hb',?_⟩
  have hh := h3 hd hx ht n b
  have hu : u ⊆ Icc 1 (cutoff n) := h2.trans (Icc_subset_Icc le_rfl hd)
  unfold tailRows
  rw [sum_sdiff_eq_sub hu,he,zero_sub,mul_neg,neg_neg]
  exact hh

end
end A270706


namespace A270706
open Finset Real
noncomputable section

lemma unit_energy {B D X A Y : ℕ} {ε : ℝ} (ht : TailSmall B ε) :
    ∑ w ∈ band 1 B D, ‖coeff 1 D X A Y w‖^2 ≤
      16*X*(1+log D + 2*X*ε) := by
  let s := (denoms 1 D).filter (B < ·)
  have h1 : s ⊆ Icc 1 D := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have h2 := ht s (fun q hq => (mem_filter.mp hq).2)
  rw [band,sum_sigma]
  calc
    _ ≤ ∑ q ∈ s, 16*X*(1/(q:ℝ)+2*X*fall q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq0,hqd⟩ := mem_Icc.mp (h1 hq)
      obtain ⟨hlo,hhi⟩ := weight_interval (Nat.div_pos hqd hq0)
      have hc : |mainWeight 1 (D/q)| ≤ 2 := by rwa [abs_of_nonneg (by linarith)]
      by_cases he : 2 ∣ q
      · have hz : chi q = 0 := by unfold chi; split_ifs <;> omega
        have hr (i : ℕ) : coeff 1 D X A Y ⟨q,i⟩ = 0 := by simp [coeff,amp,hz]
        simp only [hr,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
        unfold fall; positivity
      have hco : (4*1).Coprime q := by
        simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr he).pow_left 2
      rw [show (16:ℝ) = 4*2^2 by norm_num]
      exact coeff_row hq0 hco hc
    _ ≤ _ := by
      rw [←mul_sum,sum_add_distrib,←mul_sum]
      gcongr
      exact sum_recip h1

def offset (Y n : ℕ) := 8*n+1-Y
def originX (b X : ℕ) := b*X+1

lemma term_offset {Y n : ℕ} (hy : Y ≤ 8*n+1) (b X x : ℕ) :
    term 1 (originX b X) Y (offset Y n) x = shift n ((b*X+x:ℕ)+1:ℤ) := by
  unfold term originX G shift offset
  rw [Int.natCast_sub hy]
  push_cast
  ring

lemma one_row {Y n q : ℕ} (hy : Y ≤ 8*n+1) (hq : 1 < q) (D X b : ℕ) :
    row n D X b q = ∑ i ∈ nums q,
      (coeff 1 D X (originX b X) Y ⟨q,i⟩ * wave (phase 1 ⟨q,i⟩ * offset Y n)).re := by
  unfold row segment rwave ram
  simp only [if_neg hq.ne',zero_add]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold coeff quarticSum
  rw [mul_sum,mul_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [←term_offset hy b X x]
  have hh := split_wave (w := ⟨q,i⟩) (P := 1) (A := originX b X)
    (Y := Y) (j := offset Y n) (x := x) (show 0 < q by omega)
  dsimp only at hh ⊢
  rw [hh,←Complex.re_ofReal_mul]
  congr 1
  ring


def Within (E : Finset ℕ) (Y N : ℕ) :=
  ∀ n ∈ E, Y < 8*n+1 ∧ 8*n+1 ≤ Y+N

lemma Within.sub {E : Finset ℕ} {Y N : ℕ} (h : Within E Y N) :
    E.image (offset Y) ⊆ Icc 1 N := by
  intro j hj
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  have := h n hn
  rw [mem_Icc,offset]
  omega

lemma Within.inj {E : Finset ℕ} {Y N : ℕ} (h : Within E Y N) :
    Set.InjOn (offset Y) (E : Set ℕ) := by
  intro n hn m hm he
  have h1 := h n hn
  have h2 := h m hm
  unfold offset at he
  omega

lemma one_spectral {E : Finset ℕ} {Y N D B : ℕ} {ε : ℝ}
    (h : Within E Y N) (hd : 0 < D) (hN : N ≤ D^2)
    (hb : 1 ≤ B) (ht : TailSmall B ε)
    {v : Finset ℕ} (hv : v ⊆ Icc (B+1) D) (X b : ℕ) :
    (∑ n ∈ E, ∑ q ∈ v, row n D X b q)^2 ≤
      16*X*(1+log D + 2*X*ε)*(8*(D:ℝ)^2*E.card) := by
  let J := v.sigma nums
  have hJ : J ⊆ band 1 B D := by
    intro w hw
    obtain ⟨hq,hi⟩ := mem_sigma.mp hw
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hv hq)
    exact mem_band.mpr ⟨mem_sigma.mpr ⟨mem_den.mpr
      ⟨⟨by omega,hhi⟩,Nat.coprime_one_right _⟩,hi⟩,by omega⟩
  let F := E.image (offset Y)
  have hs : F ⊆ Icc 1 (D^2) := h.sub.trans (Icc_subset_Icc le_rfl hN)
  have he : (∑ n ∈ E, ∑ q ∈ v, row n D X b q) =
      (oscillation 1 D X (originX b X) Y J F).re := by
    unfold oscillation F
    simp_rw [sum_image h.inj,mul_sum]
    rw [sum_comm (s := J),Complex.re_sum]
    apply sum_congr rfl
    intro n hn
    rw [show J = v.sigma nums from rfl,sum_sigma,Complex.re_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [Complex.re_sum]
    exact one_row (h n hn).1.le (lt_of_le_of_lt hb (mem_Icc.mp (hv hq)).1) D X b
  have hh := spectral_bound (pow_pos hd 2) le_rfl hs
    (show J ⊆ freqs 1 D from fun w hw => (mem_band.mp (hJ hw)).1)
    (coeff 1 D X (originX b X) Y)
  rw [show F.card = E.card from card_image_of_injOn h.inj,Nat.cast_pow] at hh
  rw [he,←sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans (unit_energy ht)


def dark (n X b : ℕ) : Prop :=
  ∀ x ∈ range X, divisorWave 1 (cutoff n) (shift n ((b*X+x:ℕ)+1:ℤ)) = 0

lemma edge_sum {E : Finset ℕ} {Y N D H X b : ℕ}
    (h : Within E Y N) (hd : 0 < D) (hN : D ≤ N)
    (ht : ∀ n ∈ E, D ≤ cutoff n ∧ cutoff n ≤ D+H)
    (hz : ∀ n ∈ E, dark n X b) :
    ∑ n ∈ E, ∑ q ∈ Icc 1 D, row n D X b q ≤ (X:ℝ)*H*(3*(N:ℝ)/D) := by
  let T := fun j => cutoff ((Y+j)/8)
  have he (n) (hn : n ∈ E) : T (offset Y n) = cutoff n := by
    have := h n hn
    unfold T offset
    rw [show (Y+(8*n+1-Y))/8 = n by omega]
  have h1 := block_change (P := 1) (A := originX b X) (X := X) (Y := Y)
    (T := T) (H := H) h.sub hd hN
    (by
      intro j hj
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      rw [he n hn]
      exact ht n hn)
    (by
      intro j hj x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
      rw [he n hn,term_offset (h n hn).1.le]
      exact hz n hn x hx)
  apply le_trans _ ((Complex.re_le_norm _).trans h1)
  unfold block
  rw [sum_image h.inj,Complex.re_sum]
  apply le_of_eq
  refine sum_congr rfl fun n hn => ?_
  simp only [row,segment,mul_sum,rwave]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [term_offset (h n hn).1.le,Complex.intCast_re,full_transform hd]

lemma balance_loss {e X W D N H u v F : ℝ}
    (hf : 0 ≤ F) (he : 0 ≤ e) (hx : 0 < X) (hw : 0 < W) (hd : 0 < D)
    (hm : e*X ≤ 8*W*u)
    (ht : v^2 ≤ 16*X*F*(8*D^2*e))
    (hs : u+v ≤ X*H*(3*N/D)) :
    e*X ≤ 48*W*H*N*X/D ∨ e*X ≤ 32768*W^2*D^2*F := by
  by_cases h0 : e = 0
  · right
    subst e
    rw [zero_mul]
    positivity
  have hp := lt_of_le_of_ne he (Ne.symm h0)
  by_cases h : e*X ≤ 48*W*H*N*X/D
  · exact Or.inl h
  right
  have h1 : e*X ≤ -(16*W*v) := by
    have hh := mul_le_mul_of_nonneg_left hs hw.le
    push Not at h
    simp only [div_eq_mul_inv] at h hh
    linarith
  have h2 := pow_le_pow_left₀ (mul_nonneg he hx.le) h1 2
  apply le_of_mul_le_mul_right _ (mul_pos hp hx)
  linear_combination h2 + 256*W^2*ht


def errorSize (D H N X B : ℕ) (ε : ℝ) :=
  48*penalty B*H*N*X/D + 32768*(penalty B)^2*(D:ℝ)^2*(1+log D + 2*X*ε)

lemma dark_bound {E : Finset ℕ} {Y N D H X b B : ℕ} {ε : ℝ}
    (h : Within E Y N) (hd : 0 < D) (hN : D ≤ N) (hN' : N ≤ D^2)
    (ht : ∀ n ∈ E, D ≤ cutoff n ∧ cutoff n ≤ D+H)
    (hz : ∀ n ∈ E, dark n X b)
    (hb : 2 ≤ B) (hB : B^rangePower ≤ D) (hx : X ≤ D)
    (hX : 80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X)
    (he : 0 ≤ ε) (he' : TailSmall B ε) :
    (E.card:ℝ)*X ≤ errorSize D H N X B ε := by
  obtain ⟨u,hu1,hu2,hu⟩ := major_lower hb
  have hu' : u ⊆ Icc 1 D := hu2.trans (Icc_subset_Icc le_rfl hB)
  let v := Icc 1 D \ u
  have hv : v ⊆ Icc (B+1) D := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp h1
    exact mem_Icc.mpr ⟨lt_of_not_ge fun e => h2 (hu1 (mem_Icc.mpr ⟨hlo,e⟩)),hhi⟩
  have hm := sum_le_sum (s := E) (fun n _ => hu hB hx hX n b)
  rw [sum_const,nsmul_eq_mul,←mul_sum] at hm
  have hs : (∑ n ∈ E, ∑ q ∈ u, row n D X b q)+(∑ n ∈ E, ∑ q ∈ v, row n D X b q)
      ≤ (X:ℝ)*H*(3*(N:ℝ)/D) := by
    rw [add_comm,←sum_add_distrib]
    simp only [v,sum_sdiff hu']
    exact edge_sum h hd hN ht hz
  have hp := penalty_pos hb
  have hx' : 0 < (X:ℝ) :=
    lt_of_lt_of_le (by have : 0 < B := (by omega); positivity) hX
  have hf : 0 ≤ 1+log D + 2*X*ε := by
    have hl := log_nonneg (show (1:ℝ) ≤ D by exact_mod_cast hd)
    positivity
  have hh := one_spectral h hd hN' (show 1 ≤ B by omega) he' hv X b
  unfold errorSize
  rcases balance_loss hf (Nat.cast_nonneg _) hx' hp (by positivity) hm hh hs with ha|ha
  · exact ha.trans (le_add_of_nonneg_right (by positivity))
  · exact ha.trans (le_add_of_nonneg_left (by positivity))


theorem interval_bound {E : Finset ℕ} {Y N D H X B : ℕ} {ε : ℝ}
    (h : Within E Y N) (hd : 0 < D) (hN : D ≤ N) (hN' : N ≤ D^2)
    (ht : ∀ n ∈ E, D ≤ cutoff n ∧ cutoff n ≤ D+H)
    (hf : ∀ n ∈ E, ¬DoubleRep n) (hg : G (3*X) < D)
    (hb : 2 ≤ B) (hB : B^rangePower ≤ D) (hx : X ≤ D)
    (hX : 80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X)
    (he : 0 ≤ ε) (he' : TailSmall B ε) :
    (E.card:ℝ)*X ≤ 3*errorSize D H N X B ε := by
  classical
  let F := fun b => E.filter fun n => dark n X b
  have hs : E ⊆ (range 3).biUnion F := by
    intro n hn
    obtain ⟨b,hb',hz⟩ := vanished_waves (hg.trans_le (ht n hn).1) (hf n hn)
    exact mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨hn,hz⟩⟩
  have h1 (b : ℕ) : ((F b).card:ℝ)*X ≤ errorSize D H N X B ε := by
    have hsub : F b ⊆ E := filter_subset _ _
    exact dark_bound (fun n hn => h n (hsub hn)) hd hN hN'
      (fun n hn => ht n (hsub hn)) (b := b) (fun n hn => (mem_filter.mp hn).2)
      hb hB hx hX he he'
  have h2 : (E.card:ℝ) ≤ ∑ b ∈ range 3, ((F b).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans
  rw [sum_mul]
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] using
    sum_le_sum (s := range 3) (fun b _ => h1 b)

end
end A270706

namespace A270706
open Finset Real Filter
open scoped Topology
noncomputable section

lemma small_power_tail :
    ∀ᶠ t : ℕ in atTop, TailSmall (t^400) (1/(t:ℝ)^19) := by
  let f := fun q : ℕ => 1/(q:ℝ)^(21/20:ℝ)
  have hs : Summable f := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑' q, f q)),
    eventually_gt_atTop 0] with t ht ht0
  intro s hq
  calc
    _ ≤ ∑ q ∈ s, (1/(t:ℝ)^20)*f q := by
      apply sum_le_sum
      intro q h
      have h1 : 0 < q := by have := hq q h; omega
      have h2 : ((t:ℝ)^400) ≤ q := by exact_mod_cast (hq q h).le
      have he : (t:ℝ)^20 ≤ (q:ℝ)^(1/20:ℝ) := by
        have hh := Real.rpow_le_rpow (by positivity) h2 (show 0 ≤ (1/20:ℝ) by norm_num)
        rw [←Real.rpow_natCast_mul (by positivity),show ((400:ℕ):ℝ)*(1/20:ℝ) = ↑(20:ℕ)
            by norm_num,Real.rpow_natCast] at hh
        exact hh
      unfold fall f
      rw [show (11/10:ℝ) = 1/20+21/20 by norm_num,Real.rpow_add (by positivity),
        div_mul_div_comm,one_mul]
      gcongr
    _ ≤ (1/(t:ℝ)^20)*t := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((hs.sum_le_tsum s (by intro q _;unfold f;positivity)).trans ht) (by positivity)
    _ = _ := by field_simp

lemma scaled_log (C : ℝ) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, (C * log t)^k ≤ t := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).const_mul (C^k)
  simp only [one_mul,add_zero,mul_zero,←mul_div_assoc,←mul_pow] at h
  have h' := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h'.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)] with t ha ht
  exact (div_lt_one (by positivity : (0:ℝ) < t)).mp ha |>.le

lemma small_penalty :
    ∀ᶠ t : ℕ in atTop, penalty (t^400) ≤ t := by
  filter_upwards [scaled_log (38403*400) degree] with t h
  unfold penalty
  rw [Nat.cast_pow,Real.log_pow,←mul_assoc]
  exact h


lemma error_eval {t H D W X F : ℝ}
    (ht : 1 ≤ t) (hh : 0 < H) (hD : t^4*H ≤ D) (hD' : D ≤ t*(t^4*H))
    (hw : 0 ≤ W) (hw' : W ≤ t) (hx : 0 < X) (hf : 0 ≤ F) (hf' : F ≤ 3*X/t^19) :
    3*(48*W*H*(t^4*H*H)*X/D + 32768*W^2*D^2*F)*t^3 ≤ 300000*(t^4*H*H)*X := by
  have ht' : 0 < t := by linarith
  have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  calc
    _ ≤ 3*(48*t*H*(t^4*H*H)*X/(t^4*H) +
        32768*t^2*(t*(t^4*H))^2*(3*X/t^19))*t^3 := by gcongr
    _ = (144+294912/t^8)*(t^4*H*H)*X := by field_simp; ring
    _ ≤ _ := by
      gcongr
      have hh1 := one_le_pow₀ (n := 8) ht
      linarith [div_le_self (by norm_num : (0:ℝ) ≤ 294912) hh1]

set_option exponentiation.threshold 512 in
lemma scale_window {a : ℕ} (ha : 2*(400*rangePower)+2 ≤ a) :
    ∀ᶠ t : ℕ in atTop, ∀ {D : ℕ}, t^4*(t^a)^5 ≤ D → D ≤ t*(t^4*(t^a)^5) →
      80*(((t^400)^rangePower:ℕ):ℝ)^2*penalty (t^400) ≤ (t^a:ℕ) ∧
      1+log D ≤ ((t^a:ℕ):ℝ)/(t:ℝ)^19 := by
  have ha' : 21 ≤ a := by
    have : 21 ≤ 2*(400*rangePower)+2 := by decide
    omega
  filter_upwards [small_penalty,scaled_log (5+5*(a:ℝ)) 1,
    eventually_ge_atTop 80] with t hw hlog ht
  intro D hD hD'
  have ht1 : 1 ≤ t := by omega
  have ht2 : (1:ℝ) ≤ t := by exact_mod_cast ht1
  have ht' : 0 < t := ht1
  constructor
  · push_cast
    rw [←pow_mul (t:ℝ) 400 rangePower,←pow_mul (t:ℝ) (400*rangePower) 2]
    calc
      _ ≤ (t:ℝ)*(t:ℝ)^(400*rangePower*2)*t := by
        have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) _))
        gcongr
        exact_mod_cast ht
      _ = (t:ℝ)^(400*rangePower*2+2) := by rw [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ ht2 (by omega)
  · have hd0 : 0 < D := lt_of_lt_of_le (by positivity) hD
    have hlogD := log_le_log (by positivity : (0:ℝ) < D)
      (show (D:ℝ) ≤ t*((t:ℝ)^4*(t^a)^5) by exact_mod_cast hD')
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow] at hlogD
    push_cast at hlogD
    rw [pow_one] at hlog
    have h1 : 1+log D ≤ (t:ℝ)^2 := by
      have ht80 : (80:ℝ) ≤ t := by exact_mod_cast ht
      nlinarith
    apply h1.trans
    rw [le_div_iff₀ (by positivity),←pow_add,Nat.cast_pow]
    exact pow_le_pow_right₀ ht2 ha'


def width (t X : ℕ) := t^4*X^5
def slab (t X : ℕ) := width t X * X^5

lemma slab_cut {Y N D H : ℕ} (hd : D = Nat.sqrt Y) (hh : N ≤ H*D)
    {n : ℕ} (h : Y < 8*n+1 ∧ 8*n+1 ≤ Y+N) :
    D ≤ cutoff n ∧ cutoff n ≤ D+H := by
  constructor
  · rw [hd]; exact Nat.sqrt_le_sqrt h.1.le
  · have h2 : Y < (D+1)*(D+1) := by rw [hd];exact Nat.lt_succ_sqrt _
    apply Nat.le_of_lt_succ
    rw [cutoff,Nat.sqrt_lt]
    nlinarith [h.2]

lemma slab_lemmas {t X : ℕ} (ht : 10 ≤ t) (hx : t ≤ X) :
    G (3*X) < width t X ∧ X ≤ width t X ∧
    t*width t X ≤ slab t X ∧ slab t X ≤ (width t X)^2 := by
  have hx0 : 0 < X := by omega
  have h1 : X ≤ X^5 := Nat.le_self_pow (by decide) _
  have h2 : X^5 ≤ width t X := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have h3 : 10^4 ≤ t^4 := Nat.pow_le_pow_left ht _
  have h4 : X^4 ≤ X^5 := Nat.pow_le_pow_right hx0 (by decide)
  have h5 := Nat.mul_le_mul h3 h4
  refine ⟨?_,h1.trans h2,?_,?_⟩
  · have hh : G (3*X) ≤ 4*(3*X)^3*(4*X) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold width
    nlinarith [show 0 < X^4 by positivity]
  · unfold slab
    rw [mul_comm t]
    exact Nat.mul_le_mul_left _ (hx.trans h1)
  · rw [slab,sq]
    exact Nat.mul_le_mul_left _ h2


def OnScale (t X : ℕ) : Prop :=
  ∀ {E : Finset ℕ} {Y : ℕ}, (width t X)^2 ≤ Y → Y ≤ t*(width t X)^2 →
    Within E Y (slab t X) → (∀ n ∈ E, ¬DoubleRep n) →
    E.card*t^3 ≤ 300000*slab t X

set_option exponentiation.threshold 512 in
theorem slab_bound {a : ℕ} (ha : 2*(400*rangePower)+2 ≤ a) :
    ∀ᶠ t : ℕ in atTop, OnScale t (t^a) := by
  filter_upwards [small_power_tail,small_penalty,scale_window ha,eventually_ge_atTop 10]
    with t he hp hw ht
  let X := t^a
  have hx : t ≤ X := Nat.le_self_pow (by omega : a ≠ 0) _
  have hx0 : 0 < X := by omega
  have ht0 : 0 < t := by omega
  have ht1 : 1 ≤ t := ht0
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hq : (t^400)^rangePower ≤ X := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right ht0 (by omega)
  have hw0 : 0 < width t X := by unfold width;positivity
  obtain ⟨hg,hxw,hdn,hnd⟩ := slab_lemmas ht hx
  intro E Y hlo hhi h hf
  let D := Nat.sqrt Y
  have hd : width t X ≤ D := Nat.le_sqrt'.mpr hlo
  have hd0 := hw0.trans_le hd
  have hd' : D ≤ t*width t X := by
    have hs : D^2 ≤ Y := by rw [sq];exact Nat.sqrt_le _
    have hh : Y ≤ (t*width t X)^2 := by
      rw [mul_pow]
      exact hhi.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) (hs.trans hh)
  have hNh : slab t X ≤ X^5*D := by
    rw [slab,mul_comm]
    exact Nat.mul_le_mul_left _ hd
  obtain ⟨hX,hlog⟩ := hw hd hd'
  have hi := interval_bound h hd0 (hd'.trans hdn)
    (hnd.trans (Nat.pow_le_pow_left hd _)) (fun n hn => slab_cut rfl hNh (h n hn))
    hf (hg.trans_le hd) hb (hq.trans (hxw.trans hd)) (hxw.trans hd)
    hX (by positivity : 0 ≤ 1/(t:ℝ)^19) he
  have hl : 0 ≤ log D := log_nonneg (by exact_mod_cast hd0)
  have hF : 1+log D + 2*X*(1/(t:ℝ)^19) ≤ 3*X/(t:ℝ)^19 := by
    change 1+log D ≤ (X:ℝ)/(t:ℝ)^19 at hlog
    simp only [div_eq_mul_inv] at hlog ⊢
    linarith
  have hr : 3*errorSize D (X^5) (slab t X) X (t^400) (1/(t:ℝ)^19)*(t:ℝ)^3 ≤
      300000*(slab t X:ℝ)*X := by
    unfold errorSize slab width
    push_cast
    exact error_eval (by exact_mod_cast ht1) (by positivity)
      (by exact_mod_cast hd) (by exact_mod_cast hd') (penalty_pos hb).le hp
      (by positivity) (by positivity) hF
  have hi' := (mul_le_mul_of_nonneg_right hi (show 0 ≤ (t:ℝ)^3 by positivity)).trans hr
  rw [mul_right_comm] at hi'
  have hx' : (0:ℝ) < X := by positivity
  exact_mod_cast le_of_mul_le_mul_right hi' hx'


theorem scale_count {t X : ℕ} (ht : 1 ≤ t) (hx : 0 < X) (h : OnScale t X)
    {E : Finset ℕ} (he : ∀ n ∈ E, 8*n+1 ≤ t*(width t X)^2)
    (hf : ∀ n ∈ E, ¬DoubleRep n) :
    E.card ≤ 300001*(width t X)^2 := by
  let M := (width t X)^2
  let N := slab t X
  have ht0 : 0 < t := ht
  have hn : 0 < N := by unfold N slab width; positivity
  have hm : M = t^4*N := by unfold M N slab width; ring
  have ht' : t*M = t^5*N := by rw [hm]; ring
  let Y := fun k => M+k*N
  let F := fun k => E.filter fun n => Y k < 8*n+1 ∧ 8*n+1 ≤ Y k+N
  have hs : E ⊆ range M ∪ (range (t^5)).biUnion F := by
    intro n h1
    have h2 : 8*n+1 ≤ t*M := he n h1
    by_cases hl : 8*n+1 ≤ M
    · exact mem_union_left _ (mem_range.mpr (by omega))
    let k := (8*n-M)/N
    have hk : k < t^5 := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have hb : k*N ≤ 8*n-M := Nat.div_mul_le_self _ _
    have hc : 8*n-M < (k+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self k)
    rw [add_mul,one_mul] at hc
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_range.mpr hk,
      mem_filter.mpr ⟨h1,by unfold Y;constructor <;>omega⟩⟩)
  have hu (k : ℕ) : (F k).card*t^3 ≤ 300000*N := by
    rcases (F k).eq_empty_or_nonempty with h0|⟨n,h1⟩
    · simp [h0]
    obtain ⟨hn,h2,_⟩ := mem_filter.mp h1
    exact h (Nat.le_add_right M (k*N)) (le_trans h2.le (he n hn))
      (fun _ hh => (mem_filter.mp hh).2) (fun n hh => hf n (mem_filter.mp hh).1)
  have hc : (∑ k ∈ range (t^5), (F k).card) ≤ 300000*M := by
    apply le_of_mul_le_mul_right _ (pow_pos ht0 3)
    rw [sum_mul]
    apply (sum_le_sum fun k _ => hu k).trans
    rw [sum_const,smul_eq_mul,card_range]
    have h1 : t^5 ≤ t^7 := Nat.pow_le_pow_right ht0 (by decide)
    rw [hm]
    rw [show 300000*(t^4*N)*t^3 = t^7*(300000*N) by ring]
    exact Nat.mul_le_mul_right _ h1
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at h1
  have h2 := (show ((range (t^5)).biUnion F).card ≤ _ from card_biUnion_le).trans hc
  change E.card ≤ 300001*M
  omega


lemma upper_root {k t0 N : ℕ} (ht0 : 1 ≤ t0) (hn : 0 < N) :
    ∃ t : ℕ, t0 ≤ t ∧ 8*N+1 ≤ t^(k+1) ∧ t^(k+1) ≤ (t0^(k+1)+2^(k+1)*8)*N := by
  have hex : ∃ t : ℕ, t0 ≤ t ∧ 8*N+1 ≤ t^(k+1) :=
    ⟨t0+(8*N+1),by omega,le_trans (by omega : 8*N+1 ≤ t0+(8*N+1))
      (Nat.le_self_pow (Nat.succ_ne_zero _) _)⟩
  let t := Nat.find hex
  obtain ⟨h1,h2⟩ := (show t0 ≤ t ∧ 8*N+1 ≤ t^(k+1) from Nat.find_spec hex)
  refine ⟨t,h1,h2,?_⟩
  rcases h1.eq_or_lt with h|h
  · rw [←h]
    exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_right _ hn)
  · have h3 : (t-1)^(k+1) ≤ 8*N := by
      have hh := Nat.find_min hex (show t-1 < t by omega)
      exact le_of_not_gt fun e => hh ⟨by omega,e⟩
    calc
      _ ≤ (2*(t-1))^(k+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^(k+1)*(8*N) := by rw [mul_pow]; gcongr
      _ ≤ _ := by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

lemma width_sq (t a : ℕ) : (width t (t^a))^2 = t^(8+10*a) := by
  unfold width
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_add]
  congr 1
  ring

def PowerSaving (k : ℕ) : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
    (∀ n ∈ E, ¬DoubleRep n) → E.card^(k+1) ≤ C*N^k

theorem saving_at {a : ℕ} (ha : 2*(400*rangePower)+2 ≤ a) : PowerSaving (8+10*a) := by
  let k := 8+10*a
  obtain ⟨t0,ht⟩ := eventually_atTop.mp ((slab_bound ha).and (eventually_ge_atTop 1))
  let c := t0^(k+1)+2^(k+1)*8
  refine ⟨300001^(k+1)*c^k,?_⟩
  intro N hN E h1 h2
  obtain ⟨t,ht1,ht2,ht3⟩ := upper_root (k := k) (ht t0 le_rfl).2 hN
  obtain ⟨h,h0⟩ := ht t ht1
  have he : E.card ≤ 300001*t^k := by
    rw [show t^k = (width t (t^a))^2 from (width_sq ..).symm]
    apply scale_count h0 (pow_pos (show 0 < t from h0) a) h _ h2
    intro n hn
    rw [width_sq,mul_comm t,←pow_succ]
    exact le_trans (by gcongr;exact h1 n hn : 8*n+1 ≤ 8*N+1) ht2
  change E.card^(k+1) ≤ 300001^(k+1)*c^k*N^k
  apply (Nat.pow_le_pow_left he (k+1)).trans
  rw [mul_pow,←pow_mul,mul_comm k, pow_mul, mul_assoc,←mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht3 k)

theorem power_saving : ∃ k : ℕ, 0 < k ∧ PowerSaving k :=
  ⟨_,by omega,saving_at (a := 200000000000000) (by decide)⟩

end
end A270706

namespace A270706
namespace Pack

def R : ℕ := 4294967296
def enc (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => enc f i k + (enc f (i+2^k) k <<< (32*(f (i+2^k)-f i)))
def Qm (i : ℕ) := (i+1)^3*i/2
def Qp (i : ℕ) := (i+1)^3*(i+2)/2
def Ys (i : ℕ) := (i+1)^2
def Zs (i : ℕ) := i*(i+1)/2
def packedAt (l k : ℕ) := (enc Qm 0 l + (enc Qp 0 l <<< 32)) *
  ((enc Ys 0 k <<< 32)*enc Zs 0 k)
abbrev packed := packedAt 5 12
def ones (n : ℕ) := ((1 <<< (32*n))-1)/(R-1)
def checkBits (n : ℕ) :=
  let mask := ones n * (R/2)
  (((packed + ones n * (R/2-2)) ||| ((1 <<< (32*2097152))-1)) &&& mask) == mask


open Finset OMA.S_oeis_a270706

lemma rp (d : ℕ) : 2^(32*d) = R^d := by rw [pow_mul]; rfl

lemma enc_eq {f : ℕ → ℕ} (hf : Monotone f) (k i : ℕ) :
    R^(f i) * enc f i k = ∑ j ∈ range (2^k), R^(f (i+j)) := by
  induction k generalizing i with
  | zero => simp [enc]
  | succ k ih =>
    rw [enc,Nat.shiftLeft_eq,rp,mul_add,ih,mul_comm (enc ..),←mul_assoc,←pow_add,
      Nat.add_sub_of_le (hf (Nat.le_add_right ..)),ih,pow_succ,mul_two,sum_range_add]
    simp only [add_assoc]

lemma enc_base {f : ℕ → ℕ} (hf : Monotone f) (k : ℕ) :
    (enc f 0 k <<< (32*f 0)) = ∑ j ∈ range (2^k), R^(f j) := by
  rw [Nat.shiftLeft_eq,rp,mul_comm,enc_eq hf]
  simp

abbrev Idx := Bool × ℕ × ℕ × ℕ
def gridAt (l k : ℕ) : Finset Idx := univ ×ˢ (range (2^l)) ×ˢ (range (2^k)) ×ˢ range (2^k)
def val (t : Idx) :=
  (if t.1 then Qp t.2.1 else Qm t.2.1)+(Ys t.2.2.1 + Zs t.2.2.2)
def triple (t : Idx) : Triple :=
  (if t.1 then (t.2.1:ℤ)+1 else -((t.2.1:ℤ)+1), (t.2.2.1:ℤ)+1,t.2.2.2)

lemma packed_eq (l k : ℕ) : packedAt l k = ∑ t ∈ gridAt l k, R^val t := by
  have h1 : Monotone Qm := by intro i j h; unfold Qm; gcongr
  have h2 : Monotone Qp := by intro i j h; unfold Qp; gcongr
  have h3 : Monotone Ys := by intro i j h; unfold Ys; gcongr
  have h4 : Monotone Zs := by intro i j h; unfold Zs; gcongr
  have hq := enc_base h1 l
  have hu := enc_base h2 l
  have hv := enc_base h3 k
  have hz := enc_base h4 k
  rw [show 32*Qm 0 = 0 by decide,Nat.shiftLeft_zero] at hq
  rw [show 32*Zs 0 = 0 by decide,Nat.shiftLeft_zero] at hz
  rw [show 32*Qp 0 = 32 by decide] at hu
  rw [show 32*Ys 0 = 32 by decide] at hv
  rw [packedAt,hq,hu,hv,hz]
  unfold gridAt
  rw [sum_product,Fintype.sum_bool,add_mul,add_comm (_ * _)]
  simp only [sum_product,val,if_true,Bool.false_eq_true,if_false,pow_add]
  simp_rw [←mul_sum]
  simp_rw [←sum_mul]

lemma triple_inj : Function.Injective triple := by
  rintro ⟨b,i,j,k⟩ ⟨c,u,v,w⟩ h
  cases b <;> cases c <;> simp [triple] at h ⊢ <;> omega

lemma triple_rep (t : Idx) : Represents (val t) (triple t) := by
  obtain ⟨b,i,j,k⟩ := t
  have he : (Zs k:ℤ) = triangular k := by
    rw [Zs,Int.natCast_ediv,triangular];push_cast;rfl
  have hf : (Ys j:ℤ) = ((j:ℤ)+1)^2 := by simp [Ys]
  cases b <;> simp only [val,triple,Represents,if_true,Bool.false_eq_true,if_false,
    Int.natCast_add,he,hf,quartic_neg,quartic_pos]
  · unfold Qm; exact ⟨by omega,by omega,by omega,by ring⟩
  · unfold Qp; exact ⟨by omega,by omega,by omega,by ring⟩


lemma ones_eq (n : ℕ) : ones n * (R-1) + 1 = R^n := by
  have h : ∃ u : ℕ, u*(R-1)+1 = R^n := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u*R+1,?_⟩
      rw [pow_succ,←hu]
      unfold R; ring
  obtain ⟨u,hu⟩ := h
  rw [ones,Nat.shiftLeft_eq,one_mul,rp,←hu,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide : 0 < R-1)]

lemma ones_parts {n N : ℕ} (hn : n < N) :
    ∃ c : ℕ, ones N = ones n + R^n + R^(n+1)*c := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1 ≤ N from hn)
  refine ⟨ones k,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < R-1)
  apply Nat.add_right_cancel (m := 1)
  rw [ones_eq,hk,pow_add,←ones_eq k]
  have := ones_eq n
  rw [pow_succ]
  unfold R at *
  ring_nf at this ⊢
  omega


lemma bit_mod (u n : ℕ) : u.testBit (32*n+31) = true ↔
    R^n*(R/2) ≤ u % R^(n+1) := by
  have h : R^n*(R/2) = 2^(32*n+31) := by rw [pow_add,rp];rfl
  rw [h,←rp,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have hh : 2^(32*(n+1)) = 2^(32*n+31)*2 := by
    rw [show 32*(n+1) = 32*n+31+1 by omega,pow_succ]
  rw [hh,←Nat.mod_mul_right_div_self]
  have he := Nat.mod_lt u (show 0 < 2^(32*n+31)*2 by positivity)
  have h2 : u % (2^(32*n+31)*2) / 2^(32*n+31) < 2 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm 2 (2^_)])
  have hh' : 1 ≤ u % (2^(32*n+31)*2) / 2^(32*n+31) ↔ 1*2^(32*n+31) ≤ u % (2^(32*n+31)*2) := Nat.le_div_iff_mul_le (by positivity)
  omega


lemma ones_small (n : ℕ) : ones n * (R/2) < R^n := by
  have h := ones_eq n
  unfold R at *
  omega

lemma mask_on {n N : ℕ} (hn : n < N) : (ones N*(R/2)).testBit (32*n+31) = true := by
  rw [bit_mod]
  obtain ⟨c,hc⟩ := ones_parts hn
  rw [hc,add_mul,mul_assoc (R^(n+1)),Nat.add_mul_mod_self_left,add_mul]
  have h := ones_small n
  rw [Nat.mod_eq_of_lt]
  · omega
  · rw [pow_succ]
    apply lt_of_lt_of_le (Nat.add_lt_add_right h (R^n*(R/2)))
    rw [add_comm,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by decide)

lemma count_at {S : Finset Idx} {n N : ℕ} (hn : n < N) (hp : 1 ≤ n)
    (hs : S.card ≤ R/4) (hw : ((∑ t ∈ S, R^val t) + ones N*(R/2-2)).testBit (32*n+31) = true) :
    1 < (S.filter fun t => val t = n).card := by
  by_contra! h
  obtain ⟨c,hc⟩ := ones_parts hn
  have he : (∑ t ∈ S, R^val t) % R^(n+1) ≤ R^n + S.card*R^(n-1) := by
    calc
      _ ≤ ∑ t ∈ S, R^val t % R^(n+1) := by
        rw [Finset.sum_nat_mod]
        exact Nat.mod_le _ _
      _ ≤ ∑ t ∈ S, ((if val t = n then R^n else 0)+R^(n-1)) := by
        apply sum_le_sum
        intro t _
        split
        · rename_i he;rw [he];exact (Nat.mod_le ..).trans (Nat.le_add_right ..)
        · rename_i he
          rw [zero_add]
          rcases lt_or_gt_of_ne he with hl|hl
          · exact (Nat.mod_le ..).trans (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow R hl)]
            omega
      _ ≤ _ := by
        rw [sum_add_distrib,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
        simpa using Nat.add_le_add_right (Nat.mul_le_mul_right (R^n) h) (S.card*R^(n-1))
  rw [bit_mod,hc,add_mul,mul_assoc (R^(n+1)),←add_assoc,Nat.add_mul_mod_self_left,
    ←Nat.mod_add_mod] at hw
  have he' := hw.trans (Nat.mod_le ..)
  rw [add_mul] at he'
  have hl := Nat.mul_le_mul_right (R^(n-1)) hs
  have h1 : R^(n-1)*R = R^n := by rw [←pow_succ,Nat.sub_add_cancel hp]
  have h2 := ones_eq n
  unfold R at *
  omega


lemma bits_sound {S : Finset Idx} {P N n lo : ℕ} (hl : 0 < lo)
    (hs : S.card ≤ R/4) (he : P = ∑ t ∈ S, R^val t)
    (hc : ((((P + ones N * (R/2-2)) ||| ((1 <<< (32*lo))-1)) &&& (ones N*(R/2)))
      == ones N*(R/2)) = true)
    (hlo : lo ≤ n) (hhi : n < N) : DoubleRep n := by
  have h := congrArg (fun x : ℕ => x.testBit (32*n+31)) (eq_of_beq hc)
  have hh : ¬(32*n+31 < 32*lo) := by omega
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_false hh,mask_on hhi,
    Bool.and_true,Bool.or_false] at h
  rw [he] at h
  obtain ⟨a,b,ha,hb,hn⟩ := one_lt_card_iff.mp (count_at hhi (by omega) hs h)
  exact ⟨triple a,triple b,(mem_filter.mp ha).2 ▸ triple_rep a,
    (mem_filter.mp hb).2 ▸ triple_rep b,triple_inj.ne hn⟩

lemma grid_size (l k : ℕ) : (gridAt l k).card = 2*(2^l*(2^k*2^k)) := by
  simp only [gridAt,card_product,card_range,card_univ,Fintype.card_bool]

lemma grid_bound : (gridAt 5 12).card ≤ R/4 := by
  rw [grid_size]
  decide

lemma extend {N : ℕ} (he : checkBits N = true) {n : ℕ} (hn : 2097152 ≤ n)
    (hh : n < N) : DoubleRep n := bits_sound (by decide : 0 < 2097152) grid_bound (packed_eq 5 12) he hn hh

end Pack
end A270706

namespace A270706
open OMA.S_oeis_a270706

set_option maxHeartbeats 5000000 in
lemma packed_verify : Pack.checkBits 8388608 = true := by decide +kernel

theorem finite_eight {n : ℕ} (hn : 0 < n) (hl : n < 8388608) : Good n := by
  rcases lt_or_ge n 2097152 with h|h
  · exact finite_result hn h
  · exact double_good (Pack.extend packed_verify h hl)

theorem exact_tail :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) ↔
    ∀ n : ℕ, 8388608 ≤ n → 4 ≤ score n := by
  rw [target_iff]
  constructor
  · exact fun h n hn => h n (by omega)
  intro h n hn
  rcases lt_or_ge n 8388608 with hlt|hlt
  · exact (score_four n).mpr (Pack.extend packed_verify hn hlt)
  · exact h n hlt

end A270706

namespace A270706
open Finset
noncomputable section

def partRows (n X b k : ℕ) (u : Finset ℕ) :=
  ∑ q ∈ Icc 1 (cutoff n) \ u, if Nat.log 2 q = k then row n (cutoff n) X b q else 0

lemma sum_partRows (n X b : ℕ) (u : Finset ℕ) :
    ∑ k ∈ range (Nat.log 2 (cutoff n)+1), partRows n X b k u = tailRows n X b u := by
  unfold partRows tailRows
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have h := (mem_Icc.mp (mem_sdiff.mp hq).1).2
  rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h)))]

theorem obstruction_band {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
    ∀ {n X : ℕ}, B^rangePower ≤ cutoff n → X ≤ cutoff n →
      80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X → G (3*X) < cutoff n →
      ¬ DoubleRep n → ∃ b ∈ range 3, ∃ k ≤ Nat.log 2 (cutoff n),
        (X:ℝ) ≤ (Nat.log 2 (cutoff n)+1:ℕ)*(-(8*penalty B*partRows n X b k u)) := by
  obtain ⟨u,h1,h2,h3⟩ := large_tail hb
  refine ⟨u,h1,h2,?_⟩
  intro n X hd hx ht hg hf
  obtain ⟨b,hb',he⟩ := h3 hd hx ht hg hf
  refine ⟨b,hb',?_⟩
  let L := Nat.log 2 (cutoff n)+1
  let f := fun k => -(8*penalty B*partRows n X b k u)
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range L) f ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),?_⟩
  have hh := sum_le_sum (s := range L) (fun i hi => hmax i hi)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  have e : ∑ i ∈ range L, f i = -(8*penalty B*tailRows n X b u) := by
    unfold f L
    rw [sum_neg_distrib,←mul_sum,sum_partRows]
  rw [e] at hh
  exact he.trans hh

end
end A270706

namespace A270706
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

def ramAF (m : ℤ) : ArithmeticFunction ℝ :=
  ⟨fun d => ram d m, by simp [ram,nums]⟩

lemma ram_moebius (q : ℕ) (m : ℤ) :
    ram q m = ∑ z ∈ q.divisorsAntidiagonal,
      (if (z.1:ℤ) ∣ m then (z.1:ℝ) else 0)*(moebius z.2:ℝ) := by
  have he : ((ramAF m * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
      (moebius : ArithmeticFunction ℝ)) = ramAF m := by
    rw [mul_assoc,coe_zeta_mul_coe_moebius,mul_one]
  change ramAF m q = _
  rw [←he,ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro z hz
  have hz0 := (Nat.mem_divisorsAntidiagonal.mp hz)
  have h : 0 < z.1 := by
    by_contra! hh
    have h0 : z.1 = 0 := by omega
    exact hz0.2 (by rw [←hz0.1,h0,zero_mul])
  rw [coe_mul_zeta_apply]
  change (∑ d ∈ z.1.divisors, ram d m)*_ = _
  rw [ram_div h]
  rfl

end
end A270706

namespace A270706
open Finset Real
noncomputable section

lemma absolute_mult {f : ℕ → ℝ} (h : multi f) : multi (fun i => |f i|) :=
  ⟨by simp [h.1],fun i j hc => by dsimp; rw [h.2 _ _ hc,abs_mul]⟩

theorem mass_upper {N m s : ℕ} {β W f : ℕ → ℝ} (hn : 0 < N)
    (h : Control N s β W) (hw : 1 ≤ W 1)
    (hd : m ∣ N) (hf : Law m β f) : mass (fun i => |f i|) m ≤ (W m)^s := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm := Nat.pos_of_dvd_of_pos hd hn
    by_cases he : m = 1
    · subst m
      simpa [mass,hf.mult.1] using one_le_pow₀ (n := s) hw
    obtain ⟨p,k,r,hp,hc,rfl,ht⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt
      (Nat.lt_succ_self k)) hr
    have hd' := (reduce_dvd p k r).trans hd
    have hi := ih _ hlt hd' (hf.restrict hm.ne' (reduce_dvd p k r))
    let q := p^(k+1)
    have hq : q ∈ heights (q*r) :=
      mem_heights.mpr ⟨⟨dvd_mul_right ..,hm.ne'⟩,p,k,hp,rfl⟩
    have hb := hf.size q hq
    have hv : mass (fun i => |f i|) r ≤ mass (fun i => |f i|) (p^k*r) := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; exact abs_nonneg _)
      intro d h
      exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans (dvd_mul_left ..),
        (Nat.pos_of_dvd_of_pos hd' hn).ne'⟩
    have hb0 := (abs_nonneg _).trans hb
    have hW := h.nonneg _ hd'
    have hs := h.degree
    have hh := one_add_mul_le_pow (a := 24*β q/(s:ℝ))
      (le_trans (show (-2:ℝ) ≤ 0 by norm_num) (by positivity)) s
    rw [mul_div_cancel₀ _ (show (s:ℝ) ≠ 0 by positivity)] at hh
    rw [mass_step (k := k) (absolute_mult hf.mult) hp hc hr]
    calc
      _ ≤ W (p^k*r)^s + β q * W (p^k*r)^s := add_le_add hi
        (mul_le_mul hb (hv.trans hi) (sum_nonneg fun _ _ => abs_nonneg _) hb0)
      _ = W (p^k*r)^s * (1+β q) := by ring
      _ ≤ W (p^k*r)^s * (1+24*β q/s)^s :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        rw [←mul_pow]
        exact pow_le_pow_left₀ (by positivity) (h.step hp hc hd ht) s

theorem coeff_l1 {K : ℕ} (hk : 2 ≤ K) (n : ℕ) :
    ∑ q ∈ Icc 1 K, |coeffMean n q| ≤ penalty K := by
  obtain ⟨m,hm,hd,ht⟩ := cutoff_lcm K
  have hm1 : 1 < m := Nat.le_of_dvd hm (hd 2 (mem_Icc.mpr ⟨by decide,hk⟩))
  have hs := mean_control hm
  have htm := topSize_one m
  have hh := log_le_log (by positivity : (0:ℝ)<topSize m)
    (show (topSize m:ℝ) ≤ K by exact_mod_cast topSize_le (by omega) ht)
  have hr : rate envelope m ≤ 38403*log K := by linarith [rate_upper hm1]
  have hw1 : 1 ≤ rate envelope 1 := by
    have h := rate_base (m := 1) (β := envelope)
      (fun q _ => by unfold envelope dy; positivity)
    linarith [log_topSize (m := 1)]
  have hu := mass_upper hm hs hw1 dvd_rfl (mean_law m n)
  apply le_trans _ (hu.trans (pow_le_pow_left₀ (hs.nonneg m dvd_rfl) hr degree))
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; exact abs_nonneg _)
  exact fun d h => Nat.mem_divisors.mpr ⟨hd d h,hm.ne'⟩

end
end A270706
namespace A270706
open Finset
noncomputable section

lemma hyperbola_sum (K : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ q ∈ Icc 1 K, ∑ i ∈ q.divisorsAntidiagonal, F i.1 i.2 =
    ∑ d ∈ Icc 1 K, ∑ e ∈ Icc 1 (K/d), F d e := by
  rw [sum_sigma',sum_sigma']
  apply sum_bij (fun x _ => ⟨x.2.1,x.2.2⟩)
  · rintro ⟨q,d,e⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    obtain ⟨hd,hh⟩ := Nat.mem_divisorsAntidiagonal.mp h2
    change d*e=q at hd
    subst q
    have hp : 0 < d*e := (mem_Icc.mp h1).1
    have hd := Nat.pos_of_mul_pos_right hp
    have he := Nat.pos_of_mul_pos_left hp
    have hh := (mem_Icc.mp h1).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_mul_of_pos_right _ he).trans hh⟩,
      mem_Icc.mpr ⟨he,(Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hh)⟩⟩
  · rintro ⟨q,d,e⟩ h ⟨q',d',e'⟩ h' he
    have h1 : d*e=q := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1
    have h2 : d'*e'=q' := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h').2).1
    simp at he
    obtain ⟨rfl,rfl⟩ := he
    rw [←h1,←h2]
  · rintro ⟨d,e⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    have hd : 0 < d := (mem_Icc.mp h1).1
    have he : 0 < e := (mem_Icc.mp h2).1
    have hh : e ≤ K/d := (mem_Icc.mp h2).2
    have hp := Nat.mul_pos hd he
    refine ⟨⟨d*e,d,e⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hp.ne'⟩⟩,rfl⟩
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hd).mp hh
  · intros; rfl

lemma expanded_roots (q n : ℕ) :
    ((rootsAt n q).card:ℝ) ≤
      ∑ i ∈ q.divisorsAntidiagonal, i.1 * |coeffMean n i.1| := by
  by_cases he : 2 ∣ q
  · have hz : rootsAt n q = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have hd := (mem_filter.mp hi).2
      have h2 : (2:ℤ) ∣ shift n (i+1) := dvd_trans (by exact_mod_cast he) hd
      have := shift_mod n (i+1)
      omega
    rw [hz,card_empty,Nat.cast_zero]
    exact sum_nonneg fun _ _ => by positivity
  rw [Nat.sum_divisorsAntidiagonal (fun d _ => d*|coeffMean n d|),←prim_sum]
  refine sum_le_sum fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have ho : ¬ 2 ∣ d := fun h => he (h.trans (Nat.mem_divisors.mp hd).1)
  have hχ : |(chi d:ℝ)| = 1 := by unfold chi; split_ifs <;> norm_num <;> omega
  rw [coeffMean,abs_div,Nat.abs_cast,abs_mul,hχ,one_mul,mul_div_cancel₀ _
    (by positivity : (d:ℝ) ≠ 0)]
  exact le_abs_self _

lemma root_sum {K H : ℕ} (hk : 2 ≤ K) (hh : H ≤ K) (n : ℕ) :
    ∑ q ∈ Icc 1 H, ((rootsAt n q).card:ℝ) ≤ H * penalty K := by
  apply le_trans (sum_le_sum fun q _ => expanded_roots q n)
  rw [hyperbola_sum H (fun d _ => d*|coeffMean n d|)]
  have h := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (le_refl 1) hh)
    (f := fun d => |coeffMean n d|) (by intros; exact abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (coeff_l1 hk n)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self H d) (abs_nonneg _)

end
end A270706
namespace A270706
open Finset
noncomputable section

def representative (q : ℕ) (x : ℤ) := (x % q).toNat

lemma repr_spec {q : ℕ} (hq : 0 < q) (x : ℤ) :
    representative q x < q ∧ (representative q x:ℤ) ≡ x [ZMOD (q:ℤ)] := by
  have hh : (0:ℤ) < q := by omega
  have hlo := Int.emod_nonneg x hh.ne'
  have hhi := Int.emod_lt_of_pos x hh
  unfold representative
  refine ⟨by omega,?_⟩
  rw [Int.toNat_of_nonneg hlo]
  exact Int.emod_emod ..

lemma repr_equiv {q j : ℕ} (hq : 0 < q) (hj : j < q) (A : ℤ) (i : ℕ) :
    j = representative q (A+i) ↔ i ≡ representative q (j-A) [MOD q] := by
  have h := repr_spec hq (A+i)
  have h' := repr_spec hq (j-A)
  have hj' : (j:ℤ) % (q:ℤ) = j := Int.emod_eq_of_lt (by omega) (by omega)
  rw [←Int.natCast_modEq_iff]
  constructor
  · intro he
    have ht : (j:ℤ) ≡ A+i [ZMOD (q:ℤ)] := he.symm ▸ h.2
    apply Int.ModEq.trans _ h'.2.symm
    simpa using ht.symm.sub_right A
  · intro he
    have ht : A+(i:ℤ) ≡ j [ZMOD (q:ℤ)] := by
      simpa using (he.trans h'.2).add_left A
    have hh : (A+(i:ℤ)) % q = j := Eq.trans ht hj'
    simp [representative,hh]

def hitShift (n q : ℕ) (x : ℤ) : ℝ := if (q:ℤ) ∣ shift n x then 1 else 0
def incidences (n q X : ℕ) (A : ℤ) : ℝ := ∑ i ∈ range X, hitShift n q (A+i+1)

lemma hit_repr {q : ℕ} (hq : 0 < q) (n : ℕ) (x : ℤ) :
    hitShift n q (x+1) = ∑ j ∈ rootsAt n q, if j = representative q x then (1:ℝ) else 0 := by
  have h := repr_spec hq x
  have he := (shift_congr (n := n) (h.2.add_right 1)).dvd_iff
  rw [sum_ite_eq',hitShift]
  simp only [rootsAt,mem_filter,mem_range,h.1,true_and,he]

lemma incidences_eq {q : ℕ} (hq : 0 < q) (n X : ℕ) (A : ℤ) :
    incidences n q X A =
      ∑ j ∈ rootsAt n q, ((survivors n X ∅ q (representative q (j-A))).card:ℝ) := by
  classical
  unfold incidences
  simp_rw [hit_repr hq]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hjl := mem_range.mp (mem_filter.mp hj).1
  simp only [repr_equiv hq hjl,survivors,Avoids,notMem_empty,false_implies,
    implies_true,and_true,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

lemma incidences_error {q : ℕ} (hq : 0 < q) (n X : ℕ) (A : ℤ) :
    |incidences n q X A - ((rootsAt n q).card:ℝ)*(X/q:ℝ)| ≤ (rootsAt n q).card := by
  rw [incidences_eq hq,←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s := rootsAt n q) fun j _ =>
    empty_estimate n X q (representative q (j-A)) hq)

end
end A270706
namespace A270706
open Finset ArithmeticFunction
open scoped ArithmeticFunction
noncomputable section

def ramCost (n q : ℕ) : ℝ :=
  ∑ i ∈ q.divisorsAntidiagonal, ((rootsAt n i.1).card:ℝ) / i.2

lemma ramCost_pos (n q : ℕ) : 0 ≤ ramCost n q := sum_nonneg fun _ _ => by positivity

lemma prim_inv (n q : ℕ) : primitiveAF n q =
    ∑ i ∈ q.divisorsAntidiagonal, ((rootsAt n i.1).card:ℝ)*(moebius i.2:ℝ) := by
  rw [primitiveAF,ArithmeticFunction.mul_apply]
  rfl

def signedSegment (n q X : ℕ) (A : ℤ) : ℝ :=
  ∑ i ∈ range X, ram q (shift n (A+i+1))

lemma segment_inv (n q X : ℕ) (A : ℤ) :
    signedSegment n q X A = ∑ z ∈ q.divisorsAntidiagonal,
      z.1 * incidences n z.1 X A * (moebius z.2:ℝ) := by
  unfold signedSegment
  simp_rw [ram_moebius]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  simp only [incidences,hitShift,mul_sum,sum_mul,mul_ite,mul_one,mul_zero]

lemma factor_pos {q : ℕ} {z : ℕ × ℕ} (hz : z ∈ q.divisorsAntidiagonal) :
    0 < z.1 ∧ 0 < z.2 ∧ (q:ℝ) = z.1*(z.2:ℝ) := by
  obtain ⟨he,hq⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have hp : 0 < z.1*z.2 := he.symm ▸ Nat.pos_of_ne_zero hq
  exact ⟨Nat.pos_of_mul_pos_right hp,Nat.pos_of_mul_pos_left hp,by exact_mod_cast he.symm⟩

lemma signed_segment_bound (n q X : ℕ) (A : ℤ) :
    |signedSegment n q X A - X*primitiveAF n q| ≤ q*ramCost n q := by
  rw [segment_inv,prim_inv,ramCost,mul_sum,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro z hz
  obtain ⟨h1,h2,he⟩ := factor_pos hz
  have h1' : 0 < (z.1:ℝ) := by positivity
  have h2' : 0 < (z.2:ℝ) := by positivity
  have hμ : |(moebius z.2:ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  let r : ℝ := (rootsAt n z.1).card
  let w := incidences n z.1 X A
  change |z.1*w*(moebius z.2:ℝ)-X*(r*(moebius z.2:ℝ))| ≤ q*(r/z.2)
  rw [show (z.1:ℝ)*w*(moebius z.2:ℝ)-X*(r*(moebius z.2:ℝ)) =
      z.1*(w-r*(X/z.1:ℝ))*(moebius z.2:ℝ) by field_simp,
    abs_mul,abs_mul,Nat.abs_cast,he]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (incidences_error h1 n X A)
    h1'.le) hμ (abs_nonneg _) (by positivity))
  unfold r
  exact le_of_eq (by field_simp)

end
end A270706
namespace A270706
open Finset
noncomputable section

lemma inverse_squares (K : ℕ) :
    ∑ d ∈ Icc 1 K, 1/((d:ℝ)^2) ≤ 2-2/((K:ℝ)+1) := by
  induction K with
  | zero => norm_num
  | succ k ih =>
    rw [show Icc 1 (k+1) = insert (k+1) (Icc 1 k) by ext; simp; omega,
      sum_insert (by simp)]
    push_cast
    have h : 1/((k:ℝ)+1)^2 ≤ 2/(k+1:ℝ)-2/(k+1+1:ℝ) := by
      field_simp; linarith
    linarith

theorem ramCost_sum {K : ℕ} (hk : 2 ≤ K) (n : ℕ) :
    ∑ q ∈ Icc 1 K, ramCost n q ≤ 2*K*penalty K := by
  unfold ramCost
  simp_rw [Nat.sum_divisorsAntidiagonal' (fun a b => ((rootsAt n a).card:ℝ) / b)]
  simp_rw [←Nat.sum_divisorsAntidiagonal (fun a b => ((rootsAt n b).card:ℝ) / a)]
  rw [hyperbola_sum K (fun d e => ((rootsAt n e).card:ℝ)/d)]
  have hp := penalty_pos hk
  calc
    _ ≤ ∑ d ∈ Icc 1 K, 1/((d:ℝ)^2)*(K*penalty K) := by
      apply sum_le_sum
      intro d hd
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [←sum_div]
      have h := root_sum hk (Nat.div_le_self K d) n
      apply le_trans (div_le_div_of_nonneg_right h (by positivity))
      have hh : ((K/d:ℕ):ℝ)*d ≤ K := by exact_mod_cast Nat.div_mul_le_self K d
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hh hp.le]
    _ ≤ _ := by
      rw [←sum_mul,mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (inverse_squares K).trans
      exact sub_le_self _ (by positivity)

end
end A270706
namespace A270706
open Finset
noncomputable section

def shiftedRow (n D X : ℕ) (A : ℤ) (q : ℕ) :=
  amp 1 D q * signedSegment n q X A

lemma shifted_block (n D X b q : ℕ) :
    shiftedRow n D X (b*X:ℕ) q = row n D X b q := by
  simp only [shiftedRow,row,signedSegment,segment,rwave,Nat.cast_add]

lemma shifted_error {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) (n X : ℕ) (A : ℤ) :
    |shiftedRow n D X A q - (X:ℝ)*mainWeight 1 (D/q)*coeffMean n q| ≤
      2*ramCost n q := by
  have hq' : 0 < (q:ℝ) := by positivity
  obtain ⟨hl,hu⟩ := weight_interval (Nat.div_pos hd hq)
  have h1 : |mainWeight 1 (D/q)| ≤ 2 := by rwa [abs_of_nonneg (by linarith)]
  rw [shiftedRow,show (X:ℝ)*mainWeight 1 (D/q)*coeffMean n q =
    amp 1 D q*(X*primitiveAF n q) by unfold amp coeffMean; ring,←mul_sub,abs_mul,
    amp,abs_mul,abs_div,Nat.abs_cast]
  have h := mul_le_mul
    (mul_le_mul (div_le_div_of_nonneg_right (chi_abs q) hq'.le) h1
      (abs_nonneg _) (by positivity)) (signed_segment_bound n q X A) (abs_nonneg _)
      (by positivity)
  apply h.trans
  exact le_of_eq (by field_simp)

lemma completed_error {K D : ℕ} {v : Finset ℕ} (hk : K ≤ D) (hv : v ⊆ Icc 1 K)
    (n X : ℕ) (A : ℤ) :
    |(∑ q ∈ v, shiftedRow n D X A q) -
      X * ∑ q ∈ v, mainWeight 1 (D/q)*coeffMean n q| ≤
      2 * ∑ q ∈ v, ramCost n q := by
  rw [mul_sum,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hv hq)
  rw [←mul_assoc]
  exact shifted_error h1 (h2.trans hk) n X A

theorem uniform_completion {K D : ℕ} {v : Finset ℕ} (hk : 2 ≤ K)
    (hd : K ≤ D) (hv : v ⊆ Icc 1 K) (n X : ℕ) (A : ℤ) :
    |(∑ q ∈ v, shiftedRow n D X A q) -
      X * ∑ q ∈ v, mainWeight 1 (D/q)*coeffMean n q| ≤
      4*K*penalty K := by
  have h := sum_le_sum_of_subset_of_nonneg (f := ramCost n) hv
    (fun q _ _ => ramCost_pos n q)
  linarith [completed_error hd hv n X A,h.trans (ramCost_sum hk n)]

theorem replace_weight {K D : ℕ} {v : Finset ℕ} (hk : 2 ≤ K)
    (hd : K ≤ D) (hv : v ⊆ Icc 1 K) (n : ℕ) :
    |(∑ q ∈ v, mainWeight 1 (D/q)*coeffMean n q) -
      mainWeight 1 D * ∑ q ∈ v, coeffMean n q| ≤ 2*K/D * penalty K := by
  rw [mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have h := sum_le_sum_of_subset_of_nonneg (f := fun q => |coeffMean n q|) hv
    (fun q _ _ => abs_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.trans (coeff_l1 hk n)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hv hq)
  rw [←sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (weight_short h1 (h2.trans hd)).trans
  gcongr

theorem completed_main {K D X : ℕ} {v : Finset ℕ} (hk : 2 ≤ K)
    (hd : K ≤ D) (hx : X ≤ D) (hv : v ⊆ Icc 1 K) (n : ℕ) (A : ℤ) :
    |(∑ q ∈ v, shiftedRow n D X A q) -
      X * mainWeight 1 D * ∑ q ∈ v, coeffMean n q| ≤ 6*K*penalty K := by
  have h := mul_le_mul_of_nonneg_left (replace_weight hk hd hv n) (Nat.cast_nonneg X)
  rw [←Nat.abs_cast X,←abs_mul,Nat.abs_cast X,mul_sub,←mul_assoc _ (mainWeight 1 D)] at h
  have h1 : (X:ℝ)*(2*K/D * penalty K) ≤ 2*K*penalty K := by
    have hp := penalty_pos hk
    have hd0 : 0 < D := by omega
    field_simp
    have hx' : (X:ℝ) ≤ D := by exact_mod_cast hx
    nlinarith [mul_le_mul_of_nonneg_right hx' (show 0 ≤ (K:ℝ)*penalty K by positivity)]
  have he := abs_le.mp (h.trans h1)
  have hh := abs_le.mp (uniform_completion hk hd hv n X A)
  rw [abs_le]
  constructor <;> linarith

end
end A270706
namespace A270706
open Finset

theorem two_cuts {L R m : ℕ} (hm : m % 8 = 1) (h : L*R < m)
    (h' : m < (L+1)*(R+1)) : total m = truncSum L m + truncSum R m := by
  have hm0 : 0 < m := by omega
  have hh (d : ℕ) (hd : d ∈ m.divisors) :
      m/d ∈ m.divisors ∧ m/(m/d) = d ∧ (¬ d ≤ L ↔ m/d ≤ R) := by
    obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp hd
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,h₀⟩,
      Nat.div_div_self hd h₀, ?_⟩
    have e := Nat.mul_div_cancel' hd
    constructor
    · intro h1
      by_contra! h2
      have := Nat.mul_le_mul (show L+1 ≤ d by omega) (show R+1 ≤ m/d by omega)
      omega
    · intro h1 h2
      have := Nat.mul_le_mul h2 h1
      omega
  rw [trunc_eq hm0,trunc_eq hm0,total,←sum_filter_add_sum_filter_not _ (fun d => d ≤ L)]
  congr 1
  apply sum_bij (fun d _ => m/d)
  · intro d hd
    obtain ⟨hd,h₀⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨(hh d hd).1,(hh d hd).2.2.mp h₀⟩
  · intro i hi j hj e
    rw [← (hh i (mem_filter.mp hi).1).2.1,e,(hh j (mem_filter.mp hj).1).2.1]
  · intro d hd
    obtain ⟨hd,h₀⟩ := mem_filter.mp hd
    obtain ⟨h1,h2,_⟩ := hh d hd
    exact ⟨m/d,mem_filter.mpr ⟨h1,(hh _ h1).2.2.mpr (by rwa [h2])⟩,h2⟩
  · intro d hd
    exact (chi_complement hm (Nat.mem_divisors.mp (mem_filter.mp hd).1).1).symm

def bend (x : ℤ) := (2*x^2+x).toNat
def loCut (n : ℕ) (x : ℤ) := Nat.sqrt (8*n+x.natAbs^2) - bend x
def hiCut (n : ℕ) (x : ℤ) := Nat.sqrt (8*n+1+x.natAbs^2) + bend x

lemma bend_ge (x : ℤ) : x.natAbs^2 ≤ bend x := by
  have hh : 0 ≤ x*(x+1) := by
    rcases le_or_gt 0 x with h|h
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  have h2 : x^2 ≤ 2*x^2+x := by nlinarith
  unfold bend
  zify
  rw [sq_abs]
  omega

lemma bend_identity {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    (shift n x).toNat + (bend x)^2 = 8*n+1+x.natAbs^2 := by
  have hh : 0 ≤ 2*x^2+x := by
    have h : 0 ≤ x*(x+1) := by
      rcases le_or_gt 0 x with h|h
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
    nlinarith
  zify
  rw [sq_abs,Int.toNat_of_nonneg hp.le,bend,Int.toNat_of_nonneg hh]
  unfold shift
  ring

lemma rectangular {S V U m : ℕ} (hv : V^2 < m+S^2) (hv' : m+S^2 ≤ (V+1)^2)
    (hu : U^2 ≤ m+S^2) (hu' : m+S^2 < (U+1)^2) (hm : 0 < m) :
    (V-S)*(U+S) < m ∧ m < (V-S+1)*(U+S+1) := by
  have hs : S ≤ V := by by_contra! h; nlinarith
  have hsu : V ≤ U := by by_contra! h; nlinarith
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_sub_cancel_left]
  rcases eq_or_lt_of_le hsu with h|h
  · subst U; constructor <;> nlinarith
  · constructor
    · nlinarith [Nat.mul_lt_mul_of_pos_right h (show 0 < U+S by omega)]
    · nlinarith [Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos L)]

lemma bend_cuts {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    loCut n x * hiCut n x < (shift n x).toNat ∧
    (shift n x).toNat < (loCut n x + 1) * (hiCut n x + 1) := by
  have he := bend_identity hp
  apply rectangular
  · rw [sq]
    have := Nat.sqrt_le (8*n+x.natAbs^2)
    omega
  · rw [sq (_+1)]
    have := Nat.lt_succ_sqrt (8*n+x.natAbs^2)
    rw [Nat.succ_eq_add_one] at this; omega
  · rw [he,sq]
    exact Nat.sqrt_le _
  · rw [he,sq (_+1)]
    exact Nat.lt_succ_sqrt _
  · omega

theorem full_switch {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    total (shift n x).toNat =
    truncSum (loCut n x) (shift n x).toNat + truncSum (hiCut n x) (shift n x).toNat :=
  two_cuts (by have := shift_mod n x; omega) (bend_cuts hp).1 (bend_cuts hp).2

lemma bend_bound {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    bend x ≤ cutoff n + 1 := by
  have hb := bend_ge x
  have he := bend_identity hp
  have hu : 8*n+1 < (cutoff n+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have : 0 < (shift n x).toNat := by omega
  by_contra! h
  nlinarith

lemma cut_bounds {n : ℕ} {x : ℤ} (hp : 0 < shift n x) :
    cutoff n ≤ loCut n x + bend x + 1 ∧ loCut n x ≤ hiCut n x ∧
    hiCut n x ≤ cutoff n + 1 + bend x := by
  have hb := bend_ge x
  have hx := bend_bound hp
  have hu : 8*n+1 < (cutoff n+1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hl : (cutoff n)^2 ≤ 8*n+1 := by rw [sq]; exact Nat.sqrt_le _
  let U := Nat.sqrt (8*n+1+x.natAbs^2)
  let V := Nat.sqrt (8*n+x.natAbs^2)
  have hU : U^2 ≤ 8*n+1+x.natAbs^2 := by rw [sq]; exact Nat.sqrt_le _
  have hV : 8*n+x.natAbs^2 < (V+1)^2 := by rw [sq (_+1)]; exact Nat.lt_succ_sqrt _
  have hUV : V ≤ U := Nat.sqrt_le_sqrt (by omega)
  have hlo : cutoff n ≤ V+1 := by by_contra! h; nlinarith
  have hhi : U ≤ cutoff n+1 := by by_contra! h; nlinarith
  change cutoff n ≤ V-bend x+bend x+1 ∧ V-bend x ≤ U+bend x ∧
    U+bend x ≤ cutoff n+1+bend x
  omega

def slice (A B m : ℕ) : ℤ := ∑ d ∈ Ioc A B, if d ∣ m then chi d else 0

lemma trunc_split {A B : ℕ} (h : A ≤ B) (m : ℕ) :
    truncSum B m = truncSum A m + slice A B m := by
  have e : Icc 1 B = Icc 1 A ∪ Ioc A B := by ext; simp; omega
  have hd : Disjoint (Icc 1 A) (Ioc A B) := by
    rw [disjoint_left]; simp; omega
  rw [truncSum,e,sum_union hd]
  rfl

def wings (n T : ℕ) (x : ℤ) :=
    slice T (loCut n x) (shift n x).toNat + slice T (hiCut n x) (shift n x).toNat

theorem wings_eq {n T : ℕ} {x : ℤ} (hp : 0 < shift n x) (ht : T+bend x < cutoff n) :
    total (shift n x).toNat = 2*truncSum T (shift n x).toNat + wings n T x := by
  obtain ⟨h1,h2,_⟩ := cut_bounds hp
  rw [full_switch hp,trunc_split (show T ≤ loCut n x by omega),
    trunc_split (show T ≤ hiCut n x by omega),wings]
  ring

end A270706
namespace A270706
open Finset
noncomputable section

def shortAvg (n T : ℕ) : ℝ := ∑ d ∈ Icc 1 T, (chi d:ℝ) * ((rootsAt n d).card:ℝ) / d
def shortSum (n T X : ℕ) (A : ℤ) : ℝ := ∑ d ∈ Icc 1 T, chi d * incidences n d X A

lemma short_error {T : ℕ} (ht : 2 ≤ T) (n X : ℕ) (A : ℤ) :
    |shortSum n T X A - X*shortAvg n T| ≤ T * penalty T := by
  rw [shortAvg,shortSum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (root_sum ht le_rfl n)
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [show (chi d:ℝ) * incidences n d X A - X*(chi d * ((rootsAt n d).card:ℝ)/d) =
      (chi d:ℝ)*(incidences n d X A - ((rootsAt n d).card:ℝ)*(X/d:ℝ)) by ring,abs_mul]
  exact (mul_le_mul (chi_abs d) (incidences_error hd0 n X A) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

def pointsIn (A : ℤ) (X : ℕ) : Finset ℤ := (range X).image fun i : ℕ => A+i+1

lemma pointsIn_sum {G : Type*} [AddCommMonoid G] (A : ℤ) (X : ℕ) (f : ℤ → G) :
    ∑ x ∈ pointsIn A X, f x = ∑ i ∈ range X, f (A+i+1) :=
  sum_image (by intro i _ j _ h; dsimp at h; omega)

lemma short_eq {n X : ℕ} {A : ℤ} (hp : ∀ x ∈ pointsIn A X, 0 < shift n x) (T : ℕ) :
    shortSum n T X A = ∑ x ∈ pointsIn A X, (truncSum T (shift n x).toNat:ℝ) := by
  rw [pointsIn_sum]
  unfold shortSum incidences
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hx := hp _ (mem_image.mpr ⟨i,hi,rfl⟩)
  rw [truncSum,Int.cast_sum]
  refine sum_congr rfl fun d _ => ?_
  have he : d ∣ (shift n (A+i+1)).toNat ↔ (d:ℤ) ∣ shift n (A+i+1) := by
    rw [←Int.natCast_dvd_natCast,Int.toNat_of_nonneg hx.le]
  simp [he,hitShift]

lemma score_subset {n : ℕ} {s : Finset ℤ} (h : s ⊆ active n) :
    ∑ x ∈ s, (total (shift n x).toNat - axisCount (shift n x).toNat) ≤ score n := by
  refine sum_le_sum_of_subset_of_nonneg h ?_
  intro x hx _
  have h1 := (mem_filter.mp hx).2.2
  have h2 := shift_mod n x
  rw [← positive_card (show (shift n x).toNat % 8 = 1 by omega)]
  positivity

def longSum (n T X : ℕ) (A : ℤ) : ℝ :=
  ∑ x ∈ pointsIn A X, ((wings n T x:ℝ) - axisCount (shift n x).toNat)

lemma bounded_score {n T X : ℕ} {A : ℤ} (ha : pointsIn A X ⊆ active n)
    (ht : ∀ x ∈ pointsIn A X, T + bend x < cutoff n) :
    2*shortSum n T X A + longSum n T X A ≤ score n := by
  have hp (x : ℤ) (hx : x ∈ pointsIn A X) := (mem_filter.mp (ha hx)).2.2
  rw [short_eq hp,longSum,mul_sum,←sum_add_distrib]
  apply le_trans _ (Int.cast_le.mpr (score_subset ha))
  rw [Int.cast_sum]
  apply le_of_eq
  refine sum_congr rfl fun x hx => ?_
  rw [Int.cast_sub,wings_eq (hp x hx) (ht x hx)]
  push_cast
  ring

theorem pointwise_obstruction {n T X : ℕ} {A : ℤ} (ha : pointsIn A X ⊆ active n)
    (ht : ∀ x ∈ pointsIn A X, T + bend x < cutoff n) (h : 2 ≤ T)
    (hf : ¬DoubleRep n) :
    2*X*shortAvg n T + longSum n T X A ≤ 2+2*T*penalty T := by
  have hd := (score_four n).not.mpr hf
  have hh : score n ≤ 2 := by rw [score_eq] at hd ⊢; omega
  have hh' : (score n:ℝ) ≤ 2 := by exact_mod_cast hh
  linarith [bounded_score ha ht,(abs_le.mp (short_error h n X A)).1]

end
end A270706
namespace A270706
namespace Curve
noncomputable section

def g₁ (σ a b : ℝ) := 4*((a+σ)*(a^2+a*b+b^2)+b^3)
def g₂ (σ a b c : ℝ) := 4*((a+σ)*(a+b+c)+b^2+b*c+c^2)
def g₃ (σ a b c d : ℝ) := 4*(a+b+c+d+σ)

lemma g₁_bound {σ X a b : ℝ} (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ X) (hb : 1 ≤ b ∧ b ≤ X) :
    0 ≤ g₁ σ a b ∧ g₁ σ a b ≤ 28*X^3 := by
  have h1 : 0 ≤ a+σ := by linarith
  have h2 : a+σ ≤ 2*X := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hx : 0 ≤ X := by linarith
  unfold g₁
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*((2*X)*(X^2+X*X+X^2)+X^3) := by gcongr <;> linarith
    _ = _ := by ring

lemma g₂_bound {σ X a b c : ℝ} (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ X) (hb : 1 ≤ b ∧ b ≤ X) (hc : 1 ≤ c ∧ c ≤ X) :
    0 ≤ g₂ σ a b c ∧ g₂ σ a b c ≤ 36*X^2 := by
  have h1 : 0 ≤ a+σ := by linarith
  have h2 : a+σ ≤ 2*X := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have hc0 : 0 ≤ c := by linarith
  have hx : 0 ≤ X := by linarith
  unfold g₂
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ 4*((2*X)*(X+X+X)+X^2+X*X+X^2) := by gcongr <;> linarith
    _ = _ := by ring

lemma g₃_bound {σ X a b c d : ℝ} (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : 1 ≤ a ∧ a ≤ X) (hb : 1 ≤ b ∧ b ≤ X) (hc : 1 ≤ c ∧ c ≤ X)
    (hd : 1 ≤ d ∧ d ≤ X) :
    0 < g₃ σ a b c d ∧ g₃ σ a b c d ≤ 20*X := by
  unfold g₃; constructor <;> linarith

structure Pt (N X σ : ℝ) where
  x : ℝ
  y : ℝ
  bounds : 1 ≤ x ∧ x ≤ X
  minY : 4*X^2 ≤ y
  eqn : y^2 + 4*x^3*(x+σ) = N

variable {N X σ : ℝ} (a b c d : Pt N X σ)

def slope₁ := g₁ σ a.x b.x / (a.y+b.y)
def slope₂ := (g₂ σ a.x b.x c.x + slope₁ a b * slope₁ b c) / (a.y+c.y)
def slope₃ := (g₃ σ a.x b.x c.x d.x + slope₁ a b * slope₂ b c d +
  slope₂ a b c * slope₁ c d) / (a.y+d.y)

lemma Pt.pos : 0 < a.y := by
  have hx := a.bounds
  nlinarith [a.minY]

lemma slope₁_eq : (b.x-a.x)*slope₁ a b = a.y-b.y := by
  have h := a.pos
  have h' := b.pos
  unfold slope₁ g₁
  field_simp
  linear_combination b.eqn - a.eqn

lemma slope₂_eq : (c.x-a.x)*slope₂ a b c = slope₁ b c - slope₁ a b := by
  have hj (i j : Pt N X σ) : (i.y+j.y)*slope₁ i j = g₁ σ i.x j.x := by
    have h := i.pos
    have h' := j.pos
    rw [slope₁,mul_div_cancel₀ _ (by positivity)]
  have h := a.pos
  have h' := c.pos
  rw [slope₂,←mul_div_assoc,div_eq_iff (by positivity)]
  unfold g₂
  have h1 := hj a b
  have h2 := hj b c
  unfold g₁ at h1 h2
  linear_combination h1 - h2 + slope₁ b c * slope₁_eq a b + slope₁ a b * slope₁_eq b c

lemma slope₃_eq : (d.x-a.x)*slope₃ a b c d = slope₂ b c d - slope₂ a b c := by
  have hj (i j k : Pt N X σ) : (i.y+k.y)*slope₂ i j k =
      g₂ σ i.x j.x k.x + slope₁ i j * slope₁ j k := by
    have h := i.pos
    have h' := k.pos
    rw [slope₂,mul_div_cancel₀ _ (by positivity)]
  have h := a.pos
  have h' := d.pos
  rw [slope₃,←mul_div_assoc,div_eq_iff (by positivity)]
  have h1 := hj a b c
  have h2 := hj b c d
  unfold g₂ at h1 h2
  unfold g₃
  linear_combination h1 - h2 + slope₂ b c d * slope₁_eq a b +
    slope₂ a b c * slope₁_eq c d + slope₁ a b * slope₂_eq b c d + slope₁ c d * slope₂_eq a b c

end
end Curve
end A270706
namespace A270706
namespace Curve
noncomputable section
variable {N X σ : ℝ} (a b c d : Pt N X σ)

lemma slope₁_bounds (hs : -1 ≤ σ ∧ σ ≤ 1) :
    0 ≤ slope₁ a b ∧ slope₁ a b ≤ 4*X := by
  obtain ⟨h1,h2⟩ := g₁_bound hs a.bounds b.bounds
  have h := a.pos
  have h' := b.pos
  have hx : 0 ≤ X := by linarith [a.bounds]
  rw [slope₁]
  refine ⟨div_nonneg h1 (by positivity),(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (add_le_add a.minY b.minY) hx,
    show 0 ≤ X^3 by positivity]

lemma slope₂_bounds (hs : -1 ≤ σ ∧ σ ≤ 1) :
    0 ≤ slope₂ a b c ∧ slope₂ a b c ≤ 7 := by
  obtain ⟨h1,h2⟩ := g₂_bound hs a.bounds b.bounds c.bounds
  obtain ⟨ha,ha'⟩ := slope₁_bounds a b hs
  obtain ⟨hb,hb'⟩ := slope₁_bounds b c hs
  have h := a.pos
  have h' := c.pos
  have hx : 0 ≤ X := by linarith [a.bounds]
  rw [slope₂]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [mul_le_mul ha' hb' hb (by positivity),a.minY,c.minY]

lemma slope₃_bounds (hs : -1 ≤ σ ∧ σ ≤ 1) :
    0 < slope₃ a b c d ∧ slope₃ a b c d ≤ 10/X := by
  obtain ⟨h1,h2⟩ := g₃_bound hs a.bounds b.bounds c.bounds d.bounds
  obtain ⟨ha,ha'⟩ := slope₁_bounds a b hs
  obtain ⟨hb,hb'⟩ := slope₁_bounds c d hs
  obtain ⟨hc,hc'⟩ := slope₂_bounds a b c hs
  obtain ⟨hd,hd'⟩ := slope₂_bounds b c d hs
  have h := a.pos
  have h' := d.pos
  have hx : 0 < X := by linarith [a.bounds]
  rw [slope₃]
  refine ⟨by positivity,(div_le_div_iff₀ (by positivity) hx).mpr ?_⟩
  have he := add_le_add (add_le_add h2 (mul_le_mul ha' hd' hd (by positivity)))
    (mul_le_mul hc' hb' hb (by norm_num))
  nlinarith [mul_le_mul_of_nonneg_right he hx.le,a.minY,d.minY]

def whole (x : ℝ) := ∃ z : ℤ, (z:ℝ) = x

lemma whole.sub {x y : ℝ} (h : whole x) (g : whole y) : whole (x-y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i-j,by push_cast; rfl⟩

lemma whole.mul {x y : ℝ} (h : whole x) (g : whole y) : whole (x*y) := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := g
  exact ⟨i*j,by push_cast; rfl⟩

def lattice := whole a.x ∧ whole a.y

def det₂ := (b.x-a.x)*(c.x-a.x)*(c.x-b.x)
def det₃ := (b.x-a.x)*(c.x-a.x)*(c.x-b.x)*(d.x-a.x)*(d.x-b.x)*(d.x-c.x)

lemma clear₂ (ha : lattice a) (hb : lattice b) (hc : lattice c) :
    whole (det₂ a b c * slope₂ a b c) := by
  rw [show det₂ a b c * slope₂ a b c =
    (b.x-a.x)*(b.y-c.y)-(c.x-b.x)*(a.y-b.y) by
      rw [←slope₁_eq b c,←slope₁_eq a b]
      unfold det₂
      linear_combination (b.x-a.x)*(c.x-b.x) * slope₂_eq a b c]
  exact ((hb.1.sub ha.1).mul (hb.2.sub hc.2)).sub ((hc.1.sub hb.1).mul (ha.2.sub hb.2))

lemma clear₃ (ha : lattice a) (hb : lattice b) (hc : lattice c) (hd : lattice d) :
    whole (det₃ a b c d * slope₃ a b c d) := by
  have e : det₃ a b c d * slope₃ a b c d =
      (b.x-a.x)*(c.x-a.x)*(det₂ b c d*slope₂ b c d) -
      (d.x-b.x)*(d.x-c.x)*(det₂ a b c*slope₂ a b c) := by
    unfold det₂ det₃
    linear_combination (b.x-a.x)*(c.x-a.x)*(c.x-b.x)*(d.x-b.x)*(d.x-c.x) * slope₃_eq a b c d
  rw [e]
  exact (((hb.1.sub ha.1).mul (hc.1.sub ha.1)).mul (clear₂ b c d hb hc hd)).sub
    (((hd.1.sub hb.1).mul (hd.1.sub hc.1)).mul (clear₂ a b c ha hb hc))

end
end Curve
end A270706
namespace A270706
namespace Curve
open Finset
noncomputable section

theorem spacing {N X σ L : ℝ} (a b c d : Pt N X σ) (hs : -1 ≤ σ ∧ σ ≤ 1)
    (ha : lattice a) (hb : lattice b) (hc : lattice c) (hd : lattice d)
    (h1 : a.x < b.x) (h2 : b.x < c.x) (h3 : c.x < d.x)
    (h4 : d.x-a.x < L) (hl : 10*L^6 ≤ X) : False := by
  have hx : 0 < X := by linarith [a.bounds]
  have hL : 0 < L := by linarith
  have hba : 0 < b.x-a.x := by linarith
  have hca : 0 < c.x-a.x := by linarith
  have hcb : 0 < c.x-b.x := by linarith
  have hda : 0 < d.x-a.x := by linarith
  have hdb : 0 < d.x-b.x := by linarith
  have hdc : 0 < d.x-c.x := by linarith
  have hh : 0 < det₃ a b c d := by unfold det₃; positivity
  have hm : det₃ a b c d < L^6 := by
    calc
      _ ≤ (d.x-a.x)*(d.x-a.x)*(d.x-a.x)*(d.x-a.x)*(d.x-a.x)*(d.x-a.x) := by
        unfold det₃
        gcongr <;> linarith
      _ = (d.x-a.x)^6 := by ring
      _ < L^6 := by gcongr
  obtain ⟨hp,hu⟩ := slope₃_bounds a b c d hs
  obtain ⟨z,hz⟩ := clear₃ a b c d ha hb hc hd
  have hz0 : (0:ℝ) < z := hz.symm ▸ mul_pos hh hp
  have hz1 : (1:ℝ) ≤ z := by
    have : 0 < z := by exact_mod_cast hz0
    exact_mod_cast (show 1 ≤ z by omega)
  rw [hz] at hz1
  have ht := hz1.trans (mul_le_mul_of_nonneg_left hu hh.le)
  rw [←mul_div_assoc,le_div_iff₀ hx] at ht
  linarith

def loc (σ : ℤ) (i : ℕ) := σ*((i:ℤ)+1)
def rawY (n : ℕ) (σ : ℤ) (i : ℕ) := (shift n (loc σ i)).toNat

lemma loc_shift {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (n i : ℕ) :
    shift n (loc σ i) = 8*(n:ℤ)+1-4*((i:ℤ)+1)^3*(i+1+σ) := by
  rcases hs with rfl|rfl <;> unfold loc shift <;> ring

lemma window {σ : ℤ} {n X i : ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hi : i < X) :
    (4*(X:ℤ)^2)^2 < shift n (loc σ i) := by
  have ht : (i:ℤ)+1 ≤ X := by omega
  have hs' : (i:ℤ)+1+σ ≤ 2*X := by omega
  have hy : 0 ≤ (i:ℤ)+1+σ := by omega
  have h : 4*((i:ℤ)+1)^3*(i+1+σ) ≤ 4*(X:ℤ)^3*(2*X) := by gcongr
  have hn' : 3*(X:ℤ)^4 ≤ n := by exact_mod_cast hn
  rw [loc_shift hs]
  linarith

def axial (n X : ℕ) (σ : ℤ) :=
  (range X).filter fun i => (rawY n σ i).sqrt^2 = rawY n σ i

lemma lift_point {σ : ℤ} {n X i : ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hi : i ∈ axial n X σ) :
    ∃ a : Pt (8*(n:ℝ)+1) X σ, a.x = (i:ℝ)+1 ∧ lattice a := by
  obtain ⟨hr,he⟩ := mem_filter.mp hi
  have hl := mem_range.mp hr
  have hw := window hs hn hl
  let v := (rawY n σ i).sqrt
  have eq : (v:ℤ)^2 = shift n (loc σ i) := by
    rw [←Nat.cast_pow,show v^2 = _ from he,rawY,Int.toNat_of_nonneg
      (le_trans (sq_nonneg _) hw.le)]
  have hmin : 4*(X:ℤ)^2 ≤ v := by nlinarith
  rw [loc_shift hs] at eq
  have er : (v:ℝ)^2 = 8*(n:ℝ)+1-4*((i:ℝ)+1)^3*(i+1+(σ:ℝ)) := by exact_mod_cast eq
  refine ⟨⟨(i:ℝ)+1,v,⟨by simp,by exact_mod_cast hl⟩,by exact_mod_cast hmin,
    by linarith⟩,rfl,⟨⟨(i:ℤ)+1,?_⟩,⟨v,?_⟩⟩⟩ <;> dsimp <;> push_cast <;> rfl

end
end Curve
end A270706
namespace A270706
namespace Curve
open Finset
noncomputable section

lemma sparse {σ : ℤ} {n X L : ℕ} {s : Finset ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (ha : s ⊆ axial n X σ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, j-i < L) : s.card ≤ 3 := by
  by_contra! h
  let g := s.orderEmbOfFin (rfl : s.card=s.card)
  let f (i : Fin 4) := g ⟨i.val,by omega⟩
  have mem (i : Fin 4) : f i ∈ s := s.orderEmbOfFin_mem rfl _
  have lt (i j : Fin 4) (h : i<j) : f i < f j := g.strictMono h
  choose p he hp using fun i => lift_point hs hn (ha (mem i))
  have h1 := lt 0 1 (by decide)
  have h2 := lt 1 2 (by decide)
  have h3 := lt 2 3 (by decide)
  have h4 : f 3 < L+f 0 := by have := hc _ (mem 0) _ (mem 3); omega
  apply spacing (L := (L:ℝ)) (p 0) (p 1) (p 2) (p 3) (by rcases hs with rfl|rfl <;> norm_num) (hp 0) (hp 1) (hp 2) (hp 3)
  · rw [he,he]; gcongr
  · rw [he,he]; gcongr
  · rw [he,he]; gcongr
  · rw [he,he]; linarith [show (f 3:ℝ) < L+(f 0:ℝ) by exact_mod_cast h4]
  · exact_mod_cast hl

theorem axial_bound {σ : ℤ} {n X L : ℕ} (hs : σ = 1 ∨ σ = -1)
    (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L) :
    (axial n X σ).card ≤ 3*(X/L+1) := by
  rw [←card_range (X/L+1)]
  apply card_le_mul_card_image_of_maps_to (f := fun i => i/L)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
  · intro k _
    apply sparse hs hn hl (filter_subset ..)
    intro i hi j hj
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    have hi' := Nat.div_add_mod i L
    have hj' := Nat.div_add_mod j L
    rw [ei] at hi'
    rw [ej] at hj'
    have := Nat.mod_lt j hL
    omega

def start (σ : ℤ) (X : ℕ) : ℤ := if σ = 1 then 0 else -(X:ℤ)-1

lemma loc_mem {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (X : ℕ) (x : ℤ) :
    x ∈ pointsIn (start σ X) X ↔ ∃ i ∈ range X, loc σ i = x := by
  simp only [pointsIn,mem_image,mem_range,loc,start]
  rcases hs with rfl|rfl
  · simp
  · simp only [show (-1:ℤ) ≠ 1 by decide,if_false,neg_one_mul]
    constructor <;> rintro ⟨i,hi,rfl⟩ <;> exact ⟨X-1-i,by omega,by omega⟩

lemma loc_image {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (X : ℕ) :
    pointsIn (start σ X) X = (range X).image (loc σ) := by
  ext; rw [loc_mem hs,mem_image]

lemma axis_sum {σ : ℤ} (hs : σ = 1 ∨ σ = -1) (n X : ℕ) :
    ∑ x ∈ pointsIn (start σ X) X, axisCount (shift n x).toNat =
      ((axial n X σ).card:ℤ) := by
  rw [loc_image hs,sum_image,axial,card_filter,Nat.cast_sum]
  · refine sum_congr rfl fun i hi => ?_
    change axisCount (rawY n σ i) = _
    simp [axisCount]
  · intro i _ j _ h
    rcases hs with rfl|rfl <;> simp [loc] at h <;> omega

end
end Curve
end A270706
namespace A270706
namespace Curve
open Finset
noncomputable section

abbrev side (σ : ℤ) (X : ℕ) := pointsIn (start σ X) X

def center (X : ℕ) := side 1 X ∪ side (-1) X

lemma sides_disjoint (X : ℕ) : Disjoint (side 1 X) (side (-1) X) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := (loc_mem (Or.inl rfl) _ _).mp hx
  obtain ⟨j,_,hj⟩ := (loc_mem (Or.inr rfl) _ _).mp hy
  simp [loc] at hj
  omega

lemma center_bound {X : ℕ} {x : ℤ} (hx : x ∈ center X) :
    x ≠ 0 ∧ -(X:ℤ) ≤ x ∧ x ≤ X := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inl rfl) _ _).mp h
    have := mem_range.mp hi
    simp only [loc,one_mul]; omega
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inr rfl) _ _).mp h
    have := mem_range.mp hi
    simp only [loc,neg_one_mul]; omega

lemma center_window {n X : ℕ} (hn : 3*X^4 ≤ n) {x : ℤ} (hx : x ∈ center X) :
    (4*(X:ℤ)^2)^2 < shift n x := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inl rfl) _ _).mp h
    exact window (Or.inl rfl) hn (mem_range.mp hi)
  · obtain ⟨i,hi,rfl⟩ := (loc_mem (Or.inr rfl) _ _).mp h
    exact window (Or.inr rfl) hn (mem_range.mp hi)

lemma center_active {n X : ℕ} (hn : 3*X^4 ≤ n) : center X ⊆ active n := by
  intro x hx
  obtain ⟨hne,h1,h2⟩ := center_bound hx
  have ht := Nat.le_self_pow (by decide : 4 ≠ 0) X
  exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),hne,
    (sq_nonneg _).trans_lt (center_window hn hx)⟩

lemma center_cut {n X T : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2) {x : ℤ}
    (hx : x ∈ center X) : T + bend x < cutoff n := by
  obtain ⟨_,hl,hu⟩ := center_bound hx
  have hh : x^2 ≤ (X:ℤ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (X:ℤ)+x by omega)]
  have ht' : X ≤ X^2 := Nat.le_self_pow (by decide) _
  have ht'' : (X:ℤ) ≤ (X:ℤ)^2 := by exact_mod_cast ht'
  have he : bend x ≤ 3*X^2 := by
    unfold bend
    have hv : 2*x^2+x ≤ 3*(X:ℤ)^2 := by linarith
    have : 2*x^2+x ≤ ((3*X^2:ℕ):ℤ) := by exact_mod_cast hv
    omega
  have he' : 4*X^2 ≤ cutoff n := by
    rw [cutoff,Nat.le_sqrt]; nlinarith
  omega

lemma center_axis {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L) :
    (∑ x ∈ center X, axisCount (shift n x).toNat) ≤ 6*((X/L:ℕ)+1:ℤ) := by
  rw [center,sum_union (sides_disjoint X),side,side,axis_sum (Or.inl rfl),axis_sum (Or.inr rfl)]
  have h1 := axial_bound (Or.inl rfl) hn hl hL
  have h2 := axial_bound (Or.inr rfl) hn hl hL
  omega

def plainSum (n X : ℕ) := ∑ x ∈ center X, total (shift n x).toNat

theorem plain_bound {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
    (hf : ¬DoubleRep n) : 0 ≤ plainSum n X ∧ plainSum n X ≤ 2+6*((X/L:ℕ)+1:ℤ) := by
  constructor
  · refine sum_nonneg fun x hx => ?_
    have h := (mem_filter.mp (center_active hn hx)).2.2
    have := shift_mod n x
    rw [←half_card (show (shift n x).toNat % 8 = 1 by omega)]
    positivity
  have hh := score_subset (center_active hn)
  have h := (score_four n).not.mpr hf
  rw [score_eq] at h hh
  rw [sum_sub_distrib] at hh
  have := center_axis hn hl hL
  unfold plainSum
  omega

end
end Curve
end A270706
namespace A270706
namespace Curve
open Finset
noncomputable section

def tailSum (n X T : ℕ) : ℝ := ∑ x ∈ center X, (wings n T x:ℝ)

theorem plain_decomposition {n X T : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2) :
    (plainSum n X:ℝ) =
      2 * (shortSum n T X (start 1 X) + shortSum n T X (start (-1) X)) + tailSum n X T := by
  have hp (x : ℤ) (hx : x ∈ center X) := (mem_filter.mp (center_active hn hx)).2.2
  rw [short_eq (fun x hx => hp x (mem_union_left _ hx)),
    short_eq (fun x hx => hp x (mem_union_right _ hx)),←sum_union (sides_disjoint X),
    plainSum,tailSum,center,mul_sum,←sum_add_distrib,Int.cast_sum]
  apply sum_congr rfl
  intro x hx
  rw [wings_eq (hp x hx) (center_cut hn ht hx)]
  push_cast
  rfl

def sumRoots (n T : ℕ) : ℝ := ∑ q ∈ Icc 1 T, ((rootsAt n q).card:ℝ)

lemma direct_error (n T X : ℕ) (A : ℤ) :
    |shortSum n T X A - X*shortAvg n T| ≤ sumRoots n T := by
  rw [shortAvg,shortSum,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro d hd
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [show (chi d:ℝ) * incidences n d X A - X*(chi d * ((rootsAt n d).card:ℝ)/d) =
      (chi d:ℝ)*(incidences n d X A - ((rootsAt n d).card:ℝ)*(X/d:ℝ)) by ring,abs_mul]
  exact (mul_le_mul (chi_abs d) (incidences_error hd0 n X A) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

lemma signed_error {n X T : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2) :
    |4*X*shortAvg n T + tailSum n X T - plainSum n X| ≤ 4*sumRoots n T := by
  rw [plain_decomposition hn ht,abs_le]
  have h1 := abs_le.mp (direct_error n T X (start 1 X))
  have h2 := abs_le.mp (direct_error n T X (start (-1) X))
  constructor <;> linarith

theorem signed_failure {n X T L : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2)
    (hl : 10*L^6 ≤ X) (hL : 0 < L) (hf : ¬DoubleRep n) :
    |4*X*shortAvg n T + tailSum n X T| ≤
      2+6*((X/L:ℕ)+1:ℝ)+4*sumRoots n T := by
  obtain ⟨h1,h2⟩ := plain_bound hn hl hL hf
  have h1' : 0 ≤ (plainSum n X:ℝ) := by exact_mod_cast h1
  have h2' : (plainSum n X:ℝ) ≤ 2+6*((X/L:ℕ)+1:ℝ) := by
    have hh := (Int.cast_le (R := ℝ)).mpr h2
    push_cast at hh
    exact hh
  have he := abs_le.mp (signed_error hn ht)
  rw [abs_le]
  constructor <;> linarith

theorem uniform_failure {n X T L : ℕ} (hn : 3*X^4 ≤ n) (ht : T < X^2)
    (hT : 2 ≤ T) (hl : 10*L^6 ≤ X) (hL : 0 < L) (hf : ¬DoubleRep n) :
    |4*X*shortAvg n T + tailSum n X T| ≤
      2+6*((X/L:ℕ)+1:ℝ)+4*T*penalty T := by
  have hh : sumRoots n T ≤ T*penalty T := root_sum hT le_rfl n
  linarith [signed_failure hn ht hl hL hf]

end
end Curve
end A270706
namespace A270706
namespace Moment
open Finset
noncomputable section

def cycles (q : ℕ) (f : ℕ → ℝ) := ∀ {a b : ℕ}, a ≡ b [MOD q] → f a = f b
def avg (q : ℕ) (f : ℕ → ℝ) := (∑ i ∈ range q, f i) / q

lemma cycles.mul_period {q m : ℕ} {f : ℕ → ℝ} (h : cycles q f) (hd : q ∣ m) :
    cycles m f := fun he => h (he.of_dvd hd)

lemma sum_periods {q : ℕ} {f : ℕ → ℝ} (h : cycles q f) (k : ℕ) :
    ∑ i ∈ range (q*k), f i = (k:ℝ) * ∑ i ∈ range q, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : ℕ) : f (q*k+i) = f i := h Nat.ModEq.modulus_mul_add
    rw [Nat.mul_succ,sum_range_add,ih]
    simp_rw [he]
    push_cast
    ring

lemma avg_dvd {q m : ℕ} {f : ℕ → ℝ} (h : cycles q f) (hm : 0 < m)
    (hd : q ∣ m) : avg m f = avg q f := by
  obtain ⟨k,rfl⟩ := hd
  have hq := Nat.pos_of_mul_pos_right hm
  have hk := Nat.pos_of_mul_pos_left hm
  rw [avg,avg,sum_periods h,Nat.cast_mul]
  field_simp

lemma avg_abs {q : ℕ} {f : ℕ → ℝ} {C : ℝ} (hq : 0 < q)
    (h : ∀ n, |f n| ≤ C) : |avg q f| ≤ C := by
  rw [avg,abs_div,Nat.abs_cast,div_le_iff₀ (by positivity),mul_comm]
  apply (abs_sum_le_sum_abs ..).trans
  simpa using (sum_le_sum (s := range q) fun i _ => h i)

lemma avg_const {q : ℕ} (hq : 0 < q) (c : ℝ) : avg q (fun _ => c) = c := by
  rw [avg,sum_const,card_range,nsmul_eq_mul]
  field_simp

lemma avg_crt {a b : ℕ} {f g : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (hf : cycles a f) (hg : cycles b g) :
    avg (a*b) (fun n => f n * g n) = avg a f * avg b g := by
  unfold avg
  rw [div_mul_div_comm,Nat.cast_mul,sum_mul_sum]
  congr 1
  rw [←sum_product']
  apply sum_bij (fun x _ => (x%a,x%b))
  · exact fun x _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x ha),
      mem_range.mpr (Nat.mod_lt x hb)⟩
  · intro x hx y hy hxy
    have hh : x ≡ y [MOD a*b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj hxy)
    exact hh.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    let z := Nat.chineseRemainder hc i j
    obtain ⟨h1,h2⟩ := z.property
    refine ⟨z.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j ha.ne' hb.ne'),?_⟩
    exact Prod.ext ((@Eq.trans ℕ _ _ _ h1) (Nat.mod_eq_of_lt (mem_range.mp hi)))
      ((@Eq.trans ℕ _ _ _ h2) (Nat.mod_eq_of_lt (mem_range.mp hj)))
  · intro i _
    exact congrArg₂ (· * ·) (hf (Nat.mod_modEq i a).symm) (hg (Nat.mod_modEq i b).symm)

lemma roots_cycle (q : ℕ) : cycles q (fun n => ((rootsAt n q).card:ℝ)) := by
  intro a b h
  have he : rootsAt a q = rootsAt b q := by
    ext i
    simp only [rootsAt,mem_filter]
    have hh : (shift a (i+1)) ≡ (shift b (i+1)) [ZMOD (q:ℤ)] :=
      (((Int.natCast_modEq_iff.mpr h).mul_left 8).add_right 1).sub_right _
    rw [hh.dvd_iff]
  dsimp only
  rw [he]

lemma coeff_cycle (q : ℕ) : cycles q (fun n => coeffMean n q) := by
  intro a b h
  have he : primitiveAF a q = primitiveAF b q := by
    rw [primitiveAF,primitiveAF,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    refine sum_congr rfl fun z hz => ?_
    have hd : z.1 ∣ q := ⟨z.2,(Nat.mem_divisorsAntidiagonal.mp hz).1.symm⟩
    exact congrArg (· * _) (roots_cycle _ (h.of_dvd hd))
  simp only [coeffMean,he]

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset
noncomputable section

lemma one_solution {q : ℕ} (hq : 0 < q) (hc : q.Coprime 8) (i : ℕ) :
    ∑ n ∈ range q, (if (q:ℤ) ∣ shift n (i+1) then (1:ℝ) else 0) = 1 := by
  let f (n : ℕ) := (8*n+1)%q
  have hi : Set.InjOn f (range q : Set ℕ) := by
    intro a ha b hb he
    have hh : 8*a+1 ≡ 8*b+1 [MOD q] := he
    exact (Nat.ModEq.cancel_left_of_coprime hc (hh.add_right_cancel' 1)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  have he : (range q).image f = range q := by
    apply eq_of_subset_of_card_le
    · intro a h
      obtain ⟨n,_,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · rw [card_image_of_injOn hi]
  have hh (n : ℕ) : (q:ℤ) ∣ shift n (i+1) ↔ G (i+1)%q = f n := by
    change _ ↔ G (i+1) ≡ 8*n+1 [MOD q]
    rw [Nat.modEq_iff_dvd]
    simp [shift,G]
  simp_rw [hh]
  have hv := sum_image (f := fun a => if G (i+1)%q = a then (1:ℝ) else 0) hi
  rw [he,sum_ite_eq,if_pos (mem_range.mpr (Nat.mod_lt _ hq))] at hv
  exact hv.symm

lemma roots_centered {q : ℕ} (hq : 0 < q) (hc : q.Coprime 8) :
    avg q (fun n => ((rootsAt n q).card:ℝ)) = 1 := by
  rw [avg]
  have ht (n : ℕ) : ((rootsAt n q).card:ℝ) =
      ∑ i ∈ range q, if (q:ℤ) ∣ shift n (i+1) then (1:ℝ) else 0 := by
    simp [rootsAt]
  simp_rw [ht]
  rw [sum_comm]
  simp_rw [one_solution hq hc]
  simp [hq.ne']

lemma avg_sub (f g : ℕ → ℝ) (q : ℕ) :
    avg q (fun n => f n-g n) = avg q f - avg q g := by
  simp only [avg,sum_sub_distrib,sub_div]

lemma avg_mul (c : ℝ) (f : ℕ → ℝ) (q : ℕ) :
    avg q (fun n => c*f n) = c*avg q f := by
  rw [avg,avg,←mul_sum,mul_div_assoc]

lemma zero_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avg (p^(k+1)) (fun n => coeffMean n (p^(k+1))) = 0 := by
  have hp0 := hp.pos
  by_cases he : p = 2
  · subst p
    have h2 : 2 ∣ 2^(k+1) := dvd_pow_self _ (Nat.succ_ne_zero k)
    have hh : chi (2^(k+1)) = 0 := by unfold chi; split_ifs <;> omega
    simp [coeffMean,hh,avg]
  have hc : p.Coprime 8 := ((Nat.coprime_primes hp Nat.prime_two).mpr he).pow_right 3
  let f (a n : ℕ) := ((rootsAt n (p^a)).card:ℝ)
  have hf (a : ℕ) : avg (p^a) (f a) = 1 := roots_centered (by positivity) (hc.pow_left _)
  have hk : avg (p^(k+1)) (f k) = 1 := (avg_dvd (roots_cycle _)
    (by positivity) (pow_dvd_pow p (by omega : k ≤ k+1))).trans (hf k)
  have ee (n : ℕ) : coeffMean n (p^(k+1)) =
      ((chi (p^(k+1)):ℝ)/(p^(k+1):ℕ)) * (f (k+1) n-f k n) := by
    rw [coeffMean,prim_step hp]
    unfold f; ring
  simp_rw [ee]
  rw [avg_mul,avg_sub,hk,hf]; ring

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

lemma prob_raw {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (n k : ℕ) :
    prob n p k ≤ 16/((p:ℝ)^k)^(1/10:ℝ) := by
  let q := p^k
  have hp0 := hp.pos
  have hq : 0 < q := by unfold q; positivity
  have hc : (4*1).Coprime q := by
    have hh : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr ho
    simpa [q] using ((hh.symm.pow_left 2).pow_right k)
  obtain ⟨L,hL,hl,he⟩ := tenth hq
  have hh := fibre_bound (X := q) (A := 1) hc hL hl (8*n+1)
  have hs : rootsAt n q ⊆ (range q).filter
      (fun x => G (1+1*x) ≡ 8*n+1 [MOD q]) := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨h1,?_⟩
    rw [Nat.modEq_iff_dvd]
    simpa [shift,G,add_comm 1] using h2
  have hle : L ≤ q := (Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) L).trans hl
  have hbound : ((rootsAt n q).card:ℝ)*L ≤ 8*q := by
    have hi := Nat.mul_le_mul_right L ((card_le_card hs).trans hh)
    exact_mod_cast (show (rootsAt n q).card*L ≤ 8*q by nlinarith [Nat.div_mul_le_self q L])
  rw [fall,show (11/10:ℝ) = 1 + 1/10 by norm_num,Real.rpow_add (by positivity),
    Real.rpow_one] at he
  have hr : (q:ℝ)^(1/10:ℝ) ≤ 2*L := by field_simp at he; linarith
  unfold prob
  rw [←Nat.cast_pow]
  change ((rootsAt n q).card:ℝ)/q ≤ 16/(q:ℝ)^(1/10:ℝ)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (rootsAt n q).card)]

lemma prob_simple {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    prob n p (k+1) ≤ 16/(p:ℝ) := by
  apply (prob_mono hp.pos n (show 1 ≤ k+1 by omega)).trans
  simp only [prob,pow_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hb : (rootsAt n p).card ≤ 16 := by
    by_cases hl : 5 ≤ p
    · exact (roots_bound hp hl).trans (by decide)
    exact (card_filter_le ..).trans (by rw [card_range];omega)
  exact_mod_cast hb

lemma interpolate {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (h1 : a ≤ 16/p) (h2 : a ≤ 16/q^(1/10:ℝ)) :
    a * p^(3/5:ℝ) * q^(1/25:ℝ) ≤ 16 := by
  have h := mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg ha hp.le) ((le_div_iff₀ hp).mp h1) (by norm_num : (0:ℝ) ≤ 3/5))
    (Real.rpow_le_rpow (mul_nonneg ha (by positivity))
      ((le_div_iff₀ (by positivity)).mp h2) (by norm_num : (0:ℝ) ≤ 2/5))
    (by positivity) (by positivity)
  have h3 (b : ℝ) (hb : 0 ≤ b) : b^(3/5:ℝ)*b^(2/5:ℝ) = b := by
    rw [←Real.rpow_add' hb (by norm_num),show (3/5:ℝ)+2/5=1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow ha hp.le,Real.mul_rpow ha (by positivity),
      ←Real.rpow_mul hq.le,show (1/10:ℝ)*(2/5)=1/25 by norm_num,h3 _ (by norm_num)] at h
  apply le_trans _ h
  apply le_of_eq
  conv_lhs => lhs; lhs; rw [←h3 a ha]
  ring

lemma prob_inter {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (n k : ℕ) :
    prob n p (k+1) * (p:ℝ)^(3/5:ℝ) * ((p:ℝ)^(k+1))^(1/25:ℝ) ≤ 16 := by
  have h0 := hp.pos
  exact interpolate (by positivity) (by positivity) (prob_nonneg ..) (prob_simple hp n k)
    (prob_raw hp ho n (k+1))

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

lemma prob_one (n p k : ℕ) : prob n p k ≤ 1 := by
  by_cases he : p = 0
  · subst p
    cases k
    · exact (prob_zero n 0).le
    · simp [prob]
  exact (prob_mono (Nat.pos_of_ne_zero he) n (Nat.zero_le k)).trans_eq (prob_zero n p)

lemma prob_shift {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (n k : ℕ) :
    (prob n p k/p) * (p:ℝ)^(3/5:ℝ) * ((p:ℝ)^(k+1))^(1/25:ℝ) ≤ 16 := by
  have hp0 := hp.pos
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  apply interpolate (by positivity) (by positivity) (div_nonneg (prob_nonneg ..) (by positivity))
  · apply div_le_div_of_nonneg_right (by linarith [prob_one n p k]) (by positivity)
  rw [pow_succ,Real.mul_rpow (by positivity) (by positivity),←div_div]
  apply le_trans (div_le_div_of_nonneg_right (prob_raw hp ho n k) (by positivity : 0 ≤ (p:ℝ)))
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact Real.rpow_le_self_of_one_le hp' (by norm_num)

lemma coeff_inter {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |coeffMean n (p^(k+1))| * (p:ℝ)^(3/5:ℝ) * ((p:ℝ)^(k+1))^(1/25:ℝ) ≤ 16 := by
  rw [mean_step hp,abs_mul,abs_pow]
  by_cases he : p = 2
  · subst p; norm_num [chi]
  have hp0 := hp.pos
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (chi_abs p)) (abs_nonneg _))
    (by positivity)) (by positivity))
  rw [one_mul]
  have h1 := prob_nonneg n p (k+1)
  have h2 : 0 ≤ prob n p k/p := div_nonneg (prob_nonneg ..) (by positivity)
  rcases le_total (prob n p (k+1)) (prob n p k/p) with h|h
  · rw [abs_of_nonpos (by linarith)]
    apply le_trans _ (prob_shift hp he n k)
    gcongr
    linarith
  · rw [abs_of_nonneg (by linarith)]
    apply le_trans _ (prob_inter hp he n k)
    gcongr
    linarith

def boost (q : ℕ) := (q:ℝ)^(1/40:ℝ)
def gain (q : ℕ) := 16/(q:ℝ)^(3/200:ℝ)
def raised (n q : ℕ) := boost q * coeffMean n q

lemma gain_nonneg (q : ℕ) : 0 ≤ gain q := by unfold gain; positivity
lemma boost_nonneg (q : ℕ) : 0 ≤ boost q := by unfold boost; positivity

lemma raised_pp {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |raised n (p^(k+1))| ≤ gain (p^(k+1)) / (p:ℝ)^(3/5:ℝ) := by
  have hp0 := hp.pos
  have hx : 0 < (p:ℝ)^(k+1) := by positivity
  rw [raised,abs_mul,abs_of_nonneg (boost_nonneg _),boost,gain,Nat.cast_pow,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  apply le_trans _ (coeff_inter hp n k)
  apply le_of_eq
  have he : ((p:ℝ)^(k+1))^(1/25:ℝ) =
      ((p:ℝ)^(k+1))^(1/40:ℝ)*((p:ℝ)^(k+1))^(3/200:ℝ) := by
    rw [←Real.rpow_add hx]; norm_num
  rw [he]
  ring

lemma raised_one (n : ℕ) : raised n 1 = 1 := by
  simp [raised,boost,(coeffMean_mult n).1]

lemma raised_multi (n : ℕ) : multi (raised n) := by
  refine ⟨raised_one n,?_⟩
  intro a b hc
  unfold raised boost
  rw [(coeffMean_mult n).2 a b hc,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma raised_cycle (q : ℕ) : cycles q (fun n => raised n q) := by
  intro a b h
  exact congrArg (boost q * ·) (coeff_cycle q h)

lemma raised_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avg (p^(k+1)) (fun n => raised n (p^(k+1))) = 0 := by
  simp only [raised,avg_mul,zero_pp hp,mul_zero]

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset
open scoped Pointwise
noncomputable section

def box (s m : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ => m.divisors
def tensor {s : ℕ} (u : Fin s → ℕ) (n : ℕ) := ∏ i, raised n (u i)
def moment (s m : ℕ) : ℝ := ∑ u ∈ box s m, |avg m (tensor u)|

lemma mem_box {s m : ℕ} {u : Fin s → ℕ} :
    u ∈ box s m ↔ ∀ i, u i ∈ m.divisors := Fintype.mem_piFinset

lemma tensor_cycle {s m : ℕ} {u : Fin s → ℕ} (h : u ∈ box s m) :
    cycles m (tensor u) := by
  intro a b he
  apply prod_congr rfl
  intro i _
  exact raised_cycle _ (he.of_dvd (Nat.mem_divisors.mp (mem_box.mp h i)).1)

lemma tensor_one {s : ℕ} (n : ℕ) : tensor (fun _ : Fin s => 1) n = 1 := by
  simp [tensor,raised_one]

lemma moment_one (s : ℕ) : moment s 1 = 1 := by
  have h : box s 1 = {fun _ => 1} := by
    ext; simp [mem_box,funext_iff]
  simp [moment,h,avg,tensor_one]

lemma moment_nonneg (s m : ℕ) : 0 ≤ moment s m := sum_nonneg fun _ _ => abs_nonneg _

lemma coprime_unique {a b x y u v : ℕ} (hc : a.Coprime b)
    (hx : x ∣ a) (hy : y ∣ b) (hu : u ∣ a) (hv : v ∣ b) (he : x*y = u*v) : x = u := by
  apply Nat.dvd_antisymm
  · apply ((hc.of_dvd_left hx).of_dvd_right hv).dvd_of_dvd_mul_right
    rw [←he]; exact dvd_mul_right ..
  · apply ((hc.of_dvd_left hu).of_dvd_right hy).dvd_of_dvd_mul_right
    rw [he]; exact dvd_mul_right ..

lemma moment_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (s : ℕ) :
    moment s (a*b) = moment s a * moment s b := by
  unfold moment
  rw [sum_mul_sum,←sum_product']
  symm
  apply sum_bij (fun w _ i => w.1 i * w.2 i)
  · rintro ⟨u,v⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    apply mem_box.mpr
    intro i
    rw [Nat.divisors_mul]
    exact mem_mul.mpr ⟨_,mem_box.mp h1 i,_,mem_box.mp h2 i,rfl⟩
  · rintro ⟨u,v⟩ hw ⟨x,y⟩ hz he
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    obtain ⟨h3,h4⟩ := mem_product.mp hz
    have hu (i) := (Nat.mem_divisors.mp (mem_box.mp h1 i)).1
    have hv (i) := (Nat.mem_divisors.mp (mem_box.mp h2 i)).1
    have hx (i) := (Nat.mem_divisors.mp (mem_box.mp h3 i)).1
    have hy (i) := (Nat.mem_divisors.mp (mem_box.mp h4 i)).1
    have hh (i : Fin s) : u i * v i = x i * y i := congrFun he i
    have ht : u = x := funext fun i => coprime_unique hc (hu i) (hv i) (hx i) (hy i) (hh i)
    subst x
    exact Prod.ext rfl (funext fun i => Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_dvd_of_pos (hu i) ha) (hh i))
  · intro w hw
    have he (i : Fin s) : ∃ x ∈ a.divisors, ∃ y ∈ b.divisors, x*y = w i := by
      apply mem_mul.mp
      rw [←Nat.divisors_mul]
      exact mem_box.mp hw i
    choose x hx y hy h using he
    exact ⟨(x,y),mem_product.mpr ⟨mem_box.mpr hx,mem_box.mpr hy⟩,funext h⟩
  · rintro ⟨u,v⟩ hw
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    have he : tensor (fun i => u i*v i) = fun n => tensor u n * tensor v n := by
      funext n
      rw [tensor,tensor,tensor,←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      exact (raised_multi n).2 _ _
        ((hc.of_dvd_left (Nat.mem_divisors.mp (mem_box.mp h1 i)).1).of_dvd_right
          (Nat.mem_divisors.mp (mem_box.mp h2 i)).1)
    dsimp only
    rw [he,avg_crt ha hb hc (tensor_cycle h1) (tensor_cycle h2),abs_mul]

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

def damp (p : ℕ) := 1/(p:ℝ)^(3/5:ℝ)
def rateP (p : ℕ) := 1/(p:ℝ)^(6/5:ℝ)
lemma damp_sq {p : ℕ} (hp : 0 < p) : damp p * damp p = rateP p := by
  unfold damp rateP
  rw [div_mul_div_comm,one_mul,←Real.rpow_add (by positivity),show (3/5:ℝ)+3/5=6/5 by norm_num]

lemma raised_bound {p q m : ℕ} (hp : p.Prime) (hd : q ∣ p^m) (n : ℕ) (h : q ≠ 1) :
    |raised n q| ≤ gain q * damp p := by
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases k with
  | zero => simp at h
  | succ k =>
    simpa [damp,div_eq_mul_inv] using raised_pp hp n k

lemma raised_le {p q m : ℕ} (hp : p.Prime) (hd : q ∣ p^m) (n : ℕ) :
    |raised n q| ≤ gain q := by
  by_cases h : q=1
  · rw [h,raised_one]
    norm_num [gain]
  apply (raised_bound hp hd n h).trans
  apply mul_le_of_le_one_right (gain_nonneg _)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  exact div_le_self zero_le_one (Real.one_le_rpow hp' (by norm_num))

lemma tensor_double {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    {i j : Fin s} (hi : u i ≠ 1) (hj : u j ≠ 1) (he : i ≠ j) (n : ℕ) :
    |tensor u n| ≤ (∏ a, gain (u a))*rateP p := by
  have hd (a) := (Nat.mem_divisors.mp (mem_box.mp hu a)).1
  let t (i a : Fin s) := if i=a then damp p else 1
  have ht (i : Fin s) : ∏ a, t i a = damp p := by simp [t]
  have e : rateP p = (∏ a, t i a)*(∏ a, t j a) := by rw [ht,ht,damp_sq hp.pos]
  rw [e]
  rw [tensor,Finset.abs_prod,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro a ha
  by_cases h1 : i=a
  · subst a
    simpa [t,he.symm] using raised_bound hp (hd i) n hi
  by_cases h2 : j=a
  · subst a
    simpa [t,he] using raised_bound hp (hd j) n hj
  simpa [t,h1,h2] using raised_le hp (hd a) n

lemma tensor_single {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    (i : Fin s) (hi : u i ≠ 1) (h : ∀ j : Fin s, i ≠ j → u j = 1) :
    avg (p^m) (tensor u) = 0 := by
  have he : tensor u = fun n => raised n (u i) := by
    funext n
    rw [tensor,prod_eq_single i]
    · intro j _ hji; rw [h j hji.symm,raised_one]
    · simp
  have hd := (Nat.mem_divisors.mp (mem_box.mp hu i)).1
  have hp0 := hp.pos
  rw [he,avg_dvd (raised_cycle _) (by positivity) hd]
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  cases k with
  | zero => simp [hk] at hi
  | succ k => rw [hk]; exact raised_zero hp k

lemma local_estimate {s p m : ℕ} (hp : p.Prime) {u : Fin s → ℕ} (hu : u ∈ box s (p^m))
    (hne : u ≠ fun _ => 1) :
    |avg (p^m) (tensor u)| ≤ (∏ a, gain (u a))*rateP p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h0 := hp.pos
  by_cases h : ∀ j : Fin s, i ≠ j → u j = 1
  · rw [tensor_single hp hu i hi h,abs_zero]
    exact mul_nonneg (prod_nonneg fun _ _ => gain_nonneg _) (by unfold rateP; positivity)
  push Not at h
  obtain ⟨j,he,hj⟩ := h
  exact avg_abs (by positivity) (tensor_double hp hu hi hj he)

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

def ratio := 1/(2:ℝ)^(3/200:ℝ)
def primeCost := 16*∑' k : ℕ, ratio^k

lemma ratio_ok : 0 ≤ ratio ∧ ratio < 1 := by
  unfold ratio
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by norm_num))⟩

lemma primeCost_pos : 0 ≤ primeCost :=
  mul_nonneg (by norm_num) (tsum_nonneg fun i => pow_nonneg ratio_ok.1 i)

lemma gain_sum {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ q ∈ (p^m).divisors, gain q ≤ primeCost := by
  rw [Nat.sum_divisors_prime_pow hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one ratio_ok.1 ratio_ok.2).sum_le_tsum (range (m+1))
      (fun i _ => pow_nonneg ratio_ok.1 i)) (by norm_num : (0:ℝ) ≤ 16))
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [ratio,div_pow,one_pow,mul_one_div,gain,Nat.cast_pow]
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm (3/200:ℝ),Real.rpow_natCast_mul (by norm_num)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  gcongr
  exact_mod_cast hp.two_le

lemma prime_bound {p : ℕ} (hp : p.Prime) (s m : ℕ) :
    moment s (p^m) ≤ 1+primeCost^s*rateP p := by
  have hp0 := hp.pos
  let t : Fin s → ℕ := fun _ => 1
  have ht : t ∈ box s (p^m) := mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨one_dvd _,(pow_pos hp0 _).ne'⟩
  have he : avg (p^m) (tensor t) = 1 := by
    rw [show tensor t = fun _ => 1 by funext n; exact tensor_one n]
    exact avg_const (by positivity) _
  have hs : ∑ u ∈ box s (p^m), (∏ a, gain (u a)) = (∑ q ∈ (p^m).divisors, gain q)^s :=
    (sum_pow' _ gain s).symm
  rw [moment,←add_sum_erase _ _ ht,he,abs_one]
  apply add_le_add_right
  apply (sum_le_sum fun u hu => local_estimate hp (mem_erase.mp hu).2 (mem_erase.mp hu).1).trans
  rw [←sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold rateP; positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by
    intros; exact prod_nonneg fun i _ => gain_nonneg _))
  rw [hs]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => gain_nonneg _) (gain_sum hp m) _

lemma moment_factor {m : ℕ} (hm : 0 < m) (s : ℕ) :
    moment s m ≤ ∏ p ∈ m.primeFactors, (1+primeCost^s*rateP p) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [h1,moment_one]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hp' : 1 < p^(k+1) := one_lt_pow₀ hp.one_lt (by omega)
    have hp0 : 0 < p^(k+1) := by omega
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp h).2.1
    rw [moment_mul hp0 hr (hc.pow_left _),Nat.primeFactors_mul hp0.ne' hr.ne',
      Nat.primeFactors_prime_pow (by omega) hp,singleton_union,prod_insert hpr]
    exact mul_le_mul (prime_bound hp _ _) (ih r (lt_mul_of_one_lt_left hr hp') hr)
      (moment_nonneg ..) ((moment_nonneg ..).trans (prime_bound hp s (k+1)))

def constant (s : ℕ) := Real.exp (primeCost^s * ∑' i : ℕ, rateP i)

theorem moment_bound {m : ℕ} (hm : 0 < m) (s : ℕ) : moment s m ≤ constant s := by
  have ht : Summable rateP := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  have hn (p) : 0 ≤ rateP p := by unfold rateP; positivity
  have hc := primeCost_pos
  apply (moment_factor hm s).trans
  calc
    _ ≤ ∏ p ∈ m.primeFactors, Real.exp (primeCost^s*rateP p) := by
      apply prod_le_prod
      · intro p _; have := hn p; positivity
      intro p _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ ≤ _ := by
      rw [←Real.exp_sum,←mul_sum,constant,Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (ht.sum_le_tsum _ (fun i _ => hn i)) (by positivity)

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

lemma coeff_unit {q : ℕ} (hq : 0 < q) (n : ℕ) : |coeffMean n q| ≤ 1 := by
  rw [coeffMean,abs_div,Nat.abs_cast,abs_mul,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_mul (chi_abs q) (prim_abs hq n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma partial_period {q : ℕ} {f : ℕ → ℝ} (hq : 0 < q) (hc : cycles q f)
    (hb : ∀ n, |f n| ≤ 1) (N : ℕ) :
    |∑ n ∈ range N, f n| ≤ N*|avg q f| + q := by
  conv_lhs => arg 1; lhs; arg 1; rw [←Nat.div_add_mod N q]
  rw [sum_range_add,sum_periods hc]
  apply (abs_add_le ..).trans
  apply add_le_add
  · have he : (∑ n ∈ range q, f n) = q*avg q f := by
      rw [avg,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    rw [he,←mul_assoc,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N q) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs ..).trans
    apply le_trans (sum_le_sum (s := range (N%q)) fun i _ => hb (q*(N/q)+i))
    rw [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mod_lt N hq).le

def simple {s : ℕ} (u : Fin s → ℕ) (n : ℕ) := ∏ i, coeffMean n (u i)

lemma simple_cycle {s m : ℕ} {u : Fin s → ℕ} (h : u ∈ box s m) : cycles m (simple u) := by
  intro a b he
  apply prod_congr rfl
  intro i _
  exact coeff_cycle _ (he.of_dvd (Nat.mem_divisors.mp (mem_box.mp h i)).1)

lemma simple_ave {s B m : ℕ} {u : Fin s → ℕ} (hu : ∀ i, B ≤ u i) :
    boost B ^ s * |avg m (simple u)| ≤ |avg m (tensor u)| := by
  have he : tensor u = fun n => (∏ i, boost (u i)) * simple u n := by
    funext n
    simp [tensor,simple,raised,prod_mul_distrib]
  have hn : 0 ≤ ∏ i, boost (u i) := prod_nonneg fun _ _ => boost_nonneg _
  rw [he,avg_mul,abs_mul,abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : ∏ _i : Fin s, boost B ≤ ∏ i, boost (u i) := by
    apply prod_le_prod (fun _ _ => boost_nonneg _)
    intro i _
    apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu i) (by norm_num)
  simpa using h

lemma simple_sum {s H m : ℕ} {u : Fin s → ℕ} (hm : 0 < m)
    (hu : u ∈ box s m) (hH : ∀ i, u i ≤ H) (N : ℕ) :
    |∑ n ∈ range N, simple u n| ≤ N*|avg m (simple u)| + (H:ℝ)^s := by
  let q := ∏ i, u i
  have hi (i) := Nat.pos_of_mem_divisors (mem_box.mp hu i)
  have hq : 0 < q := prod_pos (fun i _ => hi i)
  have hp : u ∈ box s q := mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ (mem_univ i),hq.ne'⟩
  have hc : cycles q (simple u) := simple_cycle hp
  have hd : avg m (simple u) = avg q (simple u) :=
    (avg_dvd (simple_cycle hu) (Nat.mul_pos hm hq) (dvd_mul_right ..)).symm.trans
      (avg_dvd hc (Nat.mul_pos hm hq) (dvd_mul_left ..))
  rw [hd]
  have hb (n : ℕ) : |simple u n| ≤ 1 := by
    rw [simple,Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => coeff_unit (hi i) n)
  apply (partial_period hq hc hb N).trans
  apply add_le_add_right
  have hj : q ≤ H^s := by
    simpa using (prod_le_prod (s := univ) (f := u) (g := fun _ => H) (fun _ _ => Nat.zero_le _) (fun i _ => hH i))
  exact_mod_cast hj

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

theorem high_moment {B H : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (s N : ℕ) :
    ∑ n ∈ range N, (∑ q ∈ v, coeffMean n q)^s ≤
      N * constant s / boost B^s + (H:ℝ)^(2*s) := by
  let U : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => v)
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm H
  have hx (u : Fin s → ℕ) (hu : u ∈ U) (i : Fin s) : B ≤ u i ∧ u i ≤ H :=
    mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hu : U ⊆ box s m := by
    intro u hu
    exact mem_box.mpr fun i => Nat.mem_divisors.mpr
      ⟨hd _ (mem_Icc.mpr ⟨hB.trans_le (hx u hu i).1,(hx u hu i).2⟩),hm.ne'⟩
  have hb : 0 < boost B := by unfold boost; positivity
  have he : ∑ u ∈ U, |avg m (simple u)| ≤ constant s / boost B^s := by
    rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
    apply le_trans _ (moment_bound hm s)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (f := fun u => |avg m (tensor u)|)
      (fun _ _ _ => abs_nonneg _))
    exact sum_le_sum fun u h => simple_ave (fun i => (hx _ h i).1)
  have hc : U.card ≤ H^s := by
    have hv' : v.card ≤ H := by
      have hj := card_le_card (hv.trans (Icc_subset_Icc hB le_rfl))
      simpa using hj
    simpa [U] using Nat.pow_le_pow_left hv' s
  simp_rw [sum_pow']
  rw [sum_comm]
  change ∑ u ∈ U, ∑ n ∈ range N, simple u n ≤ _
  apply le_trans (sum_le_sum fun u h => (le_abs_self _).trans
    (simple_sum (s := s) (H := H) hm (hu h) (fun i => (hx _ h i).2) N))
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_div_assoc,mul_comm 2 s,pow_mul,sq]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))

theorem rare {B H s N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (hs : Even s) {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ N * constant s / boost B^s + (H:ℝ)^(2*s) := by
  apply le_trans _ (high_moment hB hv s N)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he
    (f := fun n => (∑ q ∈ v, coeffMean n q)^s) (fun n _ _ => hs.pow_nonneg _))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun n hn => (pow_le_pow_left₀ hr (h n hn) s).trans_eq (hs.pow_abs _)

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real
noncomputable section

def depth := 40
def magnify (t : ℕ) := t^(2^depth)
def level (t j : ℕ) := t^(400*2^j)
def order (j : ℕ) := 4*2^(39-j)
def piece (t j : ℕ) (v : Finset ℕ) := v ∩ Ioc (level t j) (level t (j+1))
def through (t j : ℕ) (v : Finset ℕ) := v ∩ Icc 1 (level t j)

lemma magnify_ge (t : ℕ) : t ≤ magnify t :=
  Nat.le_self_pow (by positivity) t

lemma level_top (t : ℕ) : level t depth = magnify t ^ 400 := by
  unfold level magnify; rw [←pow_mul,mul_comm]

lemma level_base (t : ℕ) : level t 0 = t^400 := by simp [level]
lemma level_mono {t : ℕ} (ht : 0 < t) (i : ℕ) :
    level t i ≤ level t (i+1) := by
  unfold level
  gcongr
  all_goals omega

lemma piece_sum {t : ℕ} (ht : 0 < t) (j : ℕ) (v : Finset ℕ) (f : ℕ → ℝ) :
    ∑ q ∈ through t (j+1) v, f q =
    ∑ q ∈ through t j v, f q + ∑ q ∈ piece t j v, f q := by
  have h := level_mono ht j
  have h0 : 0 < level t j := by unfold level; positivity
  have he : through t (j+1) v = through t j v ∪ piece t j v := by
    ext x; by_cases hw : x ∈ v <;> simp [through,piece,hw] <;> omega
  rw [he,sum_union]
  apply disjoint_left.mpr
  intro q
  simp [through,piece]; omega

lemma partition_abs {t : ℕ} (ht : 0 < t) {v : Finset ℕ}
    (hv : v ⊆ Ioc (t^400) (magnify t ^400)) {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ j ∈ range depth, |∑ q ∈ piece t j v, f q| ≤ a) :
    |∑ q ∈ v, f q| ≤ 40*a := by
  have hh (k : ℕ) (hk : k ≤ depth) : |∑ q ∈ through t k v, f q| ≤ k*a := by
    induction k with
    | zero =>
      have he : through t 0 v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro x hx
        obtain ⟨h1,h2⟩ := mem_inter.mp hx
        rw [level_base] at h2
        exact (mem_Ioc.mp (hv h1)).1.not_ge (mem_Icc.mp h2).2
      simp [he]
    | succ k ih =>
      rw [piece_sum ht,Nat.cast_succ,add_mul,one_mul]
      exact (abs_add_le ..).trans (add_le_add (ih (by omega)) (h k (mem_range.mpr hk)))
  have he : through t depth v = v := by
    rw [through,level_top,inter_eq_left]
    exact fun x hx => mem_Icc.mpr ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _)
      (mem_Ioc.mp (hv hx)).1),(mem_Ioc.mp (hv hx)).2⟩
  have := hh depth le_rfl
  rw [he,depth] at this
  norm_num at this
  exact this

lemma order_id {j : ℕ} (hj : j < depth) : 2^j*order j = 2*2^depth := by
  unfold order
  rw [mul_left_comm,←pow_add,show j+(39-j) = 39 by unfold depth at hj; omega]
  decide

lemma order_even (j : ℕ) : Even (order j) := by
  unfold order
  exact Even.mul_right (by decide : Even (4:ℕ)) _

lemma main_scale {j : ℕ} (hj : j < depth) (t : ℕ) :
    boost (level t j) ^ order j = (magnify t:ℝ)^20 := by
  unfold boost level magnify
  rw [Nat.cast_pow,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←pow_mul]
  rw [show ((400*2^j:ℕ):ℝ) * ((1/40:ℝ) * order j) = ((2^depth * 20:ℕ):ℝ) by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (order_id hj)
    push_cast at hh ⊢
    linarith,Real.rpow_natCast]

lemma edge_scale {j : ℕ} (hj : j < depth) (t : ℕ) :
    (level t (j+1):ℝ) ^ (2*order j) = (magnify t:ℝ)^3200 := by
  unfold level magnify
  rw [Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul]
  congr 1
  rw [pow_succ]
  nlinarith [order_id hj]

end
end Moment
end A270706
namespace A270706
namespace Moment
open Finset Real Filter
noncomputable section

lemma cost_power {j t : ℕ} (ht : 160 ≤ t) (hw : penalty (t^400) ≤ t) :
    (160*penalty (t^400))^order j ≤ (magnify t:ℝ)^4 := by
  have ht' : 160 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : (1:ℝ) ≤ t := by linarith
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul ht' hw hp.le (by positivity)) (order j)).trans
  rw [←sq,←pow_mul,magnify,Nat.cast_pow,←pow_mul]
  apply pow_le_pow_right₀ ht0
  have h : (2:ℕ)^(39-j) ≤ 2^39 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold order depth
  omega

lemma constants_small :
    ∀ᶠ t : ℕ in atTop, ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ i ∈ range depth, constant (order i)))]
    with t h
  intro j hj
  have hc : constant (order j) ≤ ∑ i ∈ range depth, constant (order i) :=
    single_le_sum (f := fun i => constant (order i)) (fun i _ => (Real.exp_pos _).le) hj
  exact (hc.trans h).trans (by exact_mod_cast magnify_ge t)

set_option exponentiation.threshold 5000 in
lemma rare_arith {r c : ℝ} (hr : 1 ≤ r) (hc : c ≤ r) :
    r^4110*c/r^20 + r^3200 ≤ 2*r^4091 := by
  have hr0 : 0 < r := by linarith
  rw [two_mul]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),←pow_add]
    change r^4110*c ≤ r^4111
    rw [show r^4111 = r^4110*r by rw [←pow_succ]]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · exact pow_le_pow_right₀ hr (by decide)

def badPiece (t j : ℕ) (v : Finset ℕ) :=
  (range (magnify t ^ 4110)).filter fun n =>
    1/(160*penalty (t^400)) ≤ |∑ q ∈ piece t j v, coeffMean n q|

set_option exponentiation.threshold 5000 in
theorem rare_piece {t j : ℕ} (ht : 160 ≤ t) (hw : penalty (t^400) ≤ t)
    (hj : j ∈ range depth) (hc : constant (order j) ≤ (magnify t:ℝ)) (v : Finset ℕ) :
    (badPiece t j v).card ≤ 2*magnify t^4095 := by
  have ht0 : 0 < t := by omega
  have hb : 0 < level t j := by unfold level; positivity
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  have hv : piece t j v ⊆ Icc (level t j) (level t (j+1)) :=
    fun q h => Ioc_subset_Icc_self (mem_inter.mp h).2
  have hh := rare hb hv (order_even j) (show badPiece t j v ⊆ range (magnify t^4110)
    from filter_subset ..) (by positivity : 0 ≤ 1/(160*penalty (t^400)))
    (fun n h => (mem_filter.mp h).2)
  have hr : (1:ℝ) ≤ magnify t := by exact_mod_cast ht0.trans_le (magnify_ge t)
  rw [main_scale (mem_range.mp hj),edge_scale (mem_range.mp hj),Nat.cast_pow,
    div_pow,one_pow,mul_one_div] at hh
  have ha := (div_le_iff₀ (by positivity)).mp (hh.trans (rare_arith hr hc))
  have hh' := ha.trans (mul_le_mul_of_nonneg_left (cost_power (j := j) ht hw) (by positivity))
  rw [mul_assoc,←pow_add] at hh'
  exact_mod_cast hh'

def noisy (t : ℕ) (v : Finset ℕ) := (range depth).biUnion (fun j => badPiece t j v)

theorem rare_all {t : ℕ} (ht : 160 ≤ t) (hw : penalty (t^400) ≤ t)
    (hc : ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ)) (v : Finset ℕ) :
    (noisy t v).card ≤ 80*magnify t^4095 := by
  have hh := sum_le_sum (s := range depth) fun j hj => rare_piece ht hw hj (hc j hj) v
  rw [sum_const,smul_eq_mul,card_range,←mul_assoc,show depth*2=80 by decide] at hh
  exact card_biUnion_le.trans hh

end
end Moment
end A270706
