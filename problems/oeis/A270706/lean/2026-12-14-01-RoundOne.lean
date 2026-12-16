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

namespace A270706.Smooth
noncomputable section

def sqp (u : ℝ) := max 0 u ^ 2
def inc (u s : ℝ) := sqp (u+s) - sqp u

lemma inc_range {u s M : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ M) (hu : u+s ≤ M) :
    0 ≤ inc u s ∧ inc u s ≤ 2*M*s := by
  unfold inc sqp
  rcases le_total (u+s) 0 with h|h
  · rw [max_eq_left h,max_eq_left (show u ≤ 0 by linarith)]
    exact ⟨by ring_nf; norm_num,by nlinarith⟩
  rw [max_eq_right h]
  rcases le_total u 0 with g|g
  · rw [max_eq_left g]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul hu (show u+s ≤ s by linarith) h hm]
  rw [max_eq_right g]
  constructor <;> nlinarith

lemma inc_mono {u v s : ℝ} (hs : 0 ≤ s) (hu : u ≤ v) :
    inc u s ≤ inc v s ∧ inc v s - inc u s ≤ 2*(v-u)*s := by
  unfold inc sqp
  rcases le_total (v+s) 0 with h|h
  · rw [max_eq_left h, max_eq_left (show v ≤ 0 by linarith),
        max_eq_left (show u ≤ 0 by linarith),max_eq_left (show u+s ≤ 0 by linarith)]
    constructor <;> nlinarith
  rw [max_eq_right h]
  rcases le_total 0 u with g|g
  · rw [max_eq_right g, max_eq_right (show 0 ≤ v by linarith),
      max_eq_right (show 0 ≤ u+s by linarith)]
    constructor <;> nlinarith
  rw [max_eq_left g]
  rcases le_total v 0 with e|e <;> rcases le_total (u+s) 0 with f|f
  · rw [max_eq_left e,max_eq_left f]
    constructor <;> nlinarith [
      mul_le_mul (show v+s ≤ v-u by linarith) (show v+s ≤ s by linarith) h (by linarith : 0 ≤ v-u)]
  · rw [max_eq_left e,max_eq_right f]
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg (add_nonpos g e) (sub_nonneg.mpr hu)]
  · rw [max_eq_right e,max_eq_left f]
    constructor <;> nlinarith
  · rw [max_eq_right e,max_eq_right f]
    constructor <;> nlinarith [sq_le_sq' (by linarith : -s ≤ u) (by linarith : u ≤ s)]

lemma inc_lip {u v s : ℝ} (hs : 0 ≤ s) :
    |inc u s - inc v s| ≤ 2*|u-v| *s := by
  rcases le_total u v with h|h
  · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (inc_mono hs h).1)]
    exact (inc_mono hs h).2
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (inc_mono hs h).1)]
  exact (inc_mono hs h).2

def F (t : ℝ) := (sqp (3-t) - 2*sqp (2-t) + sqp (1-t))/4

lemma F_left {t : ℝ} (ht : t ≤ 1) : F t = 1/2 := by
  unfold F sqp
  rw [max_eq_right (by linarith : 0 ≤ 3-t),max_eq_right (by linarith : 0 ≤ 2-t),
    max_eq_right (by linarith : 0 ≤ 1-t)]
  ring

lemma F_right {t : ℝ} (ht : 3 ≤ t) : F t = 0 := by
  unfold F sqp
  rw [max_eq_left (by linarith : 3-t ≤ 0),max_eq_left (by linarith : 2-t ≤ 0),
    max_eq_left (by linarith : 1-t ≤ 0)]
  norm_num

lemma F_lip {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    |F u - F v| ≤ 6*(v-u) := by
  have H (c : ℝ) (hc : c ≤ 3) : 0 ≤ sqp (c-u) - sqp (c-v) ∧
      sqp (c-u) - sqp (c-v) ≤ 2*3*(v-u) := by
    have h := inc_range (u := c-v) (sub_nonneg.mpr hv) (by norm_num : (0:ℝ) ≤ 3) (by linarith)
    rwa [inc,show c-v+(v-u)=c-u by ring] at h
  rw [abs_le]
  unfold F
  constructor <;> linarith [H 1 (by norm_num),H 2 (by norm_num),H 3 le_rfl]

lemma mixed_sqp {a b u v c : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hu : 0 ≤ u) (hv : u ≤ v) (hc : c ≤ 3) :
    |(sqp (c-a*u) - sqp (c-b*u)) - (sqp (c-a*v) - sqp (c-b*v))| ≤
      (6+2*v*b)*(a-b)*(v-u) := by
  have h := inc_lip (u := c-a*v) (v := c-b*v) (mul_nonneg hb (sub_nonneg.mpr hv))
  have h' := inc_range (u := c-a*v+b*(v-u)) (mul_nonneg (sub_nonneg.mpr ha)
    (sub_nonneg.mpr hv)) (by norm_num : (0:ℝ) ≤ 3) (by nlinarith)
  rw [inc, show c-a*v+b*(v-u)+(a-b)*(v-u)=c-a*u by ring] at h'
  rw [inc,inc,show c-b*v+b*(v-u)=c-b*u by ring,
    show c-a*v-(c-b*v) = -((a-b)*v) by ring, abs_neg,
    abs_of_nonneg (mul_nonneg (sub_nonneg.mpr ha) (hu.trans hv)),abs_le] at h
  rw [abs_le]
  constructor <;> linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv)]

lemma mixed {a b u v : ℝ} (hb : 0 ≤ b) (ha : b ≤ a)
    (hu : 0 ≤ u) (hv : u ≤ v) (h : v*b ≤ 6) :
    |(F (a*u) - F (b*u)) - (F (a*v) - F (b*v))| ≤ 18*(a-b)*(v-u) := by
  have H := fun c (hc : c ≤ 3) => abs_le.mp (mixed_sqp hb ha hu hv hc)
  have he : (6+2*v*b)*(a-b)*(v-u) ≤ 18*(a-b)*(v-u) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr ha)) (sub_nonneg.mpr hv)
  rw [abs_le]
  unfold F
  constructor <;> linarith only [he,H 1 (by norm_num),H 2 (by norm_num),H 3 le_rfl]

def W (D d m : ℝ) := 1/2 + F (d/D) - F (1/(d*D)*m)
def wt (D d m : ℝ) := W D d m - W D (d+1) m

lemma W_left {D d m : ℝ} (hD : 0 < D) (hd : 0 < d) (hl : d ≤ D) (hm : 3*D^2 ≤ m) :
    W D d m = 1 := by
  have h : 3 ≤ 1/(d*D)*m := by field_simp; nlinarith
  rw [W,F_left ((div_le_one hD).mpr hl),F_right h]
  norm_num

lemma W_right {D d m : ℝ} (hD : 0 < D) (hl : 6*D ≤ d) (hm : m ≤ 6*D^2) :
    W D d m = 0 := by
  have hd : 0 < d := by linarith
  have h : 1/(d*D)*m ≤ 1 := by field_simp; nlinarith
  rw [W,F_left h,F_right ((le_div_iff₀ hD).mpr (by linarith))]
  ring

lemma W_flip {D d e : ℝ} (hD : 0 < D) (hd : 0 < d) (he : 0 < e) :
    W D d (d*e) + W D e (d*e) = 1 := by
  rw [W,W,show 1/(d*D)*(d*e)=e/D by field_simp,show 1/(e*D)*(d*e)=d/D by field_simp]
  ring

lemma slopes {D d : ℝ} (hD : 0 < D) (hd : D ≤ d) :
    0 ≤ 1/((d+1)*D) ∧ 1/((d+1)*D) ≤ 1/(d*D) ∧
    1/(d*D) ≤ 1/D^2 ∧ 1/(d*D) - 1/((d+1)*D) ≤ 1/D^3 := by
  have hd' := hD.trans_le hd
  refine ⟨by positivity,by gcongr; linarith,?_,?_⟩
  · rw [sq]; gcongr
  · rw [show 1/(d*D) - 1/((d+1)*D) = 1/(d*(d+1)*D) by field_simp; ring,
      pow_succ,sq]
    gcongr
    linarith

lemma wt_diff {D d u v : ℝ} (hD : 0 < D) (hd : D ≤ d)
    (hu : 0 ≤ u) (hv : u ≤ v) (h : v ≤ 6*D^2) :
    |wt D d v - wt D d u| ≤ 18*(1/D^3)*(v-u) := by
  obtain ⟨hb,ha,hc,he⟩ := slopes hD hd
  have hj : v*(1/((d+1)*D)) ≤ 6 := by
    apply (mul_le_mul h (ha.trans hc) hb (by positivity)).trans
    field_simp; exact le_rfl
  have hi := mixed hb ha hu hv hj
  simp only [wt,W]
  convert hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 18)) (sub_nonneg.mpr hv)) using 1
  all_goals first | rfl | (congr 1 <;> ring)

lemma wt_abs {D d m : ℝ} (hD : 0 < D) (hd : D ≤ d)
    (hm : 0 ≤ m) (h : m ≤ 6*D^2) : |wt D d m| ≤ 42/D := by
  obtain ⟨hb,ha,_,he⟩ := slopes hD hd
  have hd' := hD.trans_le hd
  have h₁ := abs_le.mp (F_lip (by positivity : 0 ≤ d/D)
    (by gcongr;linarith : d/D ≤ (d+1)/D))
  have h₂ := abs_le.mp (F_lip (mul_nonneg hb hm) (mul_le_mul_of_nonneg_right ha hm))
  have h₃ := mul_le_mul he h hm (by positivity)
  rw [show 1/D^3*(6*D^2)=6/D by field_simp] at h₃
  rw [wt,W,W,abs_le]
  simp only [div_eq_mul_inv] at *
  constructor <;> linarith
end
end A270706.Smooth

namespace A270706.Smooth
open Finset
noncomputable section

def mid (D : ℕ) := Ico D (6*D)
def scaleOK (D m : ℕ) := 3*D^2 ≤ m ∧ m ≤ 6*D^2

lemma wt_sum {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) {a : ℕ}
    (_ha : D ≤ a) (ha' : a ≤ 6*D) :
    ∑ d ∈ Ico a (6*D), wt D d m = W D a m := by
  have hd : 0 < (D:ℝ) := by positivity
  have he := sum_Ico_sub (fun d => - W D d m) ha'
  have h6 : W D (↑(6*D:ℕ)) m = 0 :=
    W_right hd (by push_cast; linarith) (by exact_mod_cast hm.2)
  simpa only [wt, h6,neg_zero,zero_sub,neg_neg,neg_sub_neg,Nat.cast_add,Nat.cast_one]
    using he

lemma wt_all {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) :
    ∑ d ∈ mid D, wt D d m = 1 := by
  rw [mid,wt_sum hD hm le_rfl (by omega)]
  exact W_left (by positivity) (by positivity) le_rfl (by exact_mod_cast hm.1)

lemma wt_tail {D m k : ℕ} (hD : 0 < D) (hm : scaleOK D m) (hk : 0 < k) :
    ∑ d ∈ mid D with k ≤ d, wt D d m = W D k m := by
  rcases le_or_gt k D with h|h
  · rw [filter_true_of_mem (fun d (hd : d ∈ mid D) => h.trans (mem_Ico.mp hd).1),wt_all hD hm]
    exact (W_left (by positivity) (by positivity) (by exact_mod_cast h)
      (by exact_mod_cast hm.1)).symm
  have he : (mid D).filter (k ≤ ·) = Ico k (6*D) := by ext; simp [mid]; omega
  rw [he]
  rcases le_or_gt k (6*D) with hu|hu
  · exact wt_sum hD hm h.le hu
  rw [Ico_eq_empty_of_le hu.le,sum_empty]
  exact (W_right (by positivity) (by exact_mod_cast hu.le) (by exact_mod_cast hm.2)).symm

lemma flip_sum {D m : ℕ} (hD : 0 < D) (hm : m%8=1) :
    2 * ∑ k ∈ m.divisors, W D k m * chi k = (total m:ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have h (k : ℕ) (hk : k ∈ m.divisors) := (Nat.mem_divisors.mp hk).1
  have h' (k : ℕ) (hk : k ∈ m.divisors) : m/k ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (h k hk),hm0⟩
  have eq : ∑ k ∈ m.divisors, W D k m * chi k =
      ∑ k ∈ m.divisors, W D (m/k:ℕ) m * chi k := by
    symm
    apply sum_bij' (fun k _ => m/k) (fun k _ => m/k) h' h'
      (fun k hk => Nat.div_div_self (h k hk) hm0)
      (fun k hk => Nat.div_div_self (h k hk) hm0)
    intro k hk
    rw [chi_complement hm (h k hk)]
  rw [two_mul,eq,←eq, total,Int.cast_sum]
  conv_lhs => rhs; rw [eq]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk0 := Nat.pos_of_mem_divisors hk
  have he0 := Nat.pos_of_mem_divisors (h' k hk)
  have hf := W_flip (D := D) (d := k) (e := (m/k:ℕ)) (by positivity)
    (by positivity) (by positivity)
  rw [←Nat.cast_mul,Nat.mul_div_cancel' (h k hk)] at hf
  rw [←add_mul,hf,one_mul]

theorem smooth_exact {D m : ℕ} (hD : 0 < D) (hm : scaleOK D m) (h8 : m%8=1) :
    2 * ∑ d ∈ mid D, wt D d m * truncSum d m = (total m:ℝ) := by
  rw [←flip_sum hD h8]
  have hm0 : 0 < m := by omega
  simp only [trunc_eq hm0,Int.cast_sum,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [←wt_tail hD hm (Nat.pos_of_mem_divisors hk),sum_filter,sum_mul]
  simp only [Int.cast_ite,Int.cast_zero,mul_sum,mul_ite,mul_zero,ite_mul,zero_mul]
end
end A270706.Smooth

namespace A270706.Smooth
open Finset
noncomputable section

def window (n X D : ℕ) := 0 < D ∧ 3*D^2 + G (X+1) ≤ 8*n+1 ∧ 8*n+1 ≤ 6*D^2
def remN (n i : ℕ) := (shift n ((i:ℤ)+1)).toNat
def stepG (i : ℕ) : ℝ := (G (i+2):ℝ) - G (i+1)

lemma rem_cast (n i : ℕ) : shift n ((i:ℤ)+1) = (8*(n:ℤ)+1) - G (i+1) := by
  simp only [shift,G]; push_cast; ring

lemma window.spec {n X D : ℕ} (h : window n X D) {i : ℕ} (hi : i ≤ X) :
    scaleOK D (remN n i) ∧ remN n i % 8 = 1 ∧ 0 < shift n ((i:ℤ)+1) ∧
    remN n i + G (i+1) = 8*n+1 := by
  have h' : G (i+1) ≤ G (X+1) := G_mono (by omega)
  obtain ⟨hd,hl,hu⟩ := h
  have hf := shift_mod n ((i:ℤ)+1)
  rw [rem_cast] at hf
  unfold scaleOK remN
  rw [rem_cast]
  have : 0 < D^2 := by positivity
  omega

lemma step_pos (i : ℕ) : 0 ≤ stepG i :=
  sub_nonneg.mpr (by exact_mod_cast G_mono (show i+1 ≤ i+2 by omega))

lemma step_mass {n X D : ℕ} (h : window n X D) :
    ∑ i ∈ range X, stepG i ≤ 3*(D:ℝ)^2 := by
  have he := sum_range_sub (fun i => (G (i+1):ℝ)) X
  change ∑ i ∈ range X, stepG i = _ at he
  rw [he]
  have hh : G (X+1) ≤ 3*D^2 := by have := h.2; omega
  exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast hh)

lemma window.delta {n X D d i : ℕ} (h : window n X D) (hd : d ∈ mid D)
    (hi : i < X) :
    |wt D d (remN n i) - wt D d (remN n (i+1))| ≤ 18*(1/(D:ℝ)^3)*stepG i := by
  obtain ⟨hs,_,_,he⟩ := h.spec hi.le
  have he' : remN n (i+1) + G (i+2) = 8*n+1 := (h.spec hi).2.2.2
  have hm := G_mono (show i+1 ≤ i+2 by omega)
  have ht : (remN n i:ℝ) - remN n (i+1) = stepG i := by
    rw [stepG,sub_eq_sub_iff_add_eq_add]; exact_mod_cast (show
      remN n i + G (i+1) = G (i+2) + remN n (i+1) by omega)
  rw [←ht]
  exact wt_diff (by exact_mod_cast h.1) (by exact_mod_cast (mem_Ico.mp hd).1)
    (by positivity) (by exact_mod_cast (show remN n (i+1) ≤ remN n i by omega))
    (by exact_mod_cast hs.2)

lemma abel (f g : ℕ → ℝ) (X : ℕ) :
    ∑ i ∈ range X, g i * f i =
    g X * (∑ i ∈ range X, f i) +
      ∑ i ∈ range X, (g i - g (i+1)) * ∑ j ∈ range (i+1), f j := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_range_succ,ih, sum_range_succ (fun i => (g i - g (i+1)) * ∑ j ∈ range (i+1), f j),
      sum_range_succ f]
    ring

def rect (n d j : ℕ) := ∑ q ∈ Icc 1 d, row n d j 0 q

lemma rect_sum {n X D d j : ℕ} (h : window n X D) (hd : d ∈ mid D) (hj : j ≤ X) :
    rect n d j = ∑ i ∈ range j, (truncSum d (remN n i):ℝ) := by
  have hd0 := h.1.trans_le (mem_Ico.mp hd).1
  simp only [rect,row,segment,rwave,zero_mul,zero_add,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [←full_transform hd0, wave_trunc_one (h.spec ((mem_range.mp hi).le.trans hj)).2.2.1.le]
  rfl

def half (n X : ℕ) : ℝ := (∑ i ∈ range X, (total (remN n i):ℝ))/2

lemma smooth_rect {n X D : ℕ} (h : window n X D) (M : ℝ) :
    half n X - X*M =
      ∑ d ∈ mid D, (wt D d (remN n X)*(rect n d X - X*M) +
        ∑ i ∈ range X, (wt D d (remN n i)-wt D d (remN n (i+1))) *
          (rect n d (i+1) - ((i+1:ℕ):ℝ)*M)) := by
  let f (d i : ℕ) := (truncSum d (remN n i):ℝ)-M
  let g (d i : ℕ) := wt D d (remN n i)
  have he (i : ℕ) (hi : i ∈ range X) :
      (total (remN n i):ℝ)/2-M = ∑ d ∈ mid D, g d i * f d i := by
    obtain ⟨hs,h8,_⟩ := h.spec (mem_range.mp hi).le
    simp only [f,g,mul_sub,sum_sub_distrib,←sum_mul,wt_all h.1 hs,one_mul]
    linarith [smooth_exact h.1 hs h8]
  have hj (d : ℕ) (hd : d ∈ mid D) (j : ℕ) (hj : j ≤ X) :
      ∑ i ∈ range j, f d i = rect n d j - j*M := by
    rw [rect_sum h hd hj]
    simp only [f,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range]
  conv_lhs => rw [half,sum_div,show (X:ℝ)*M = ∑ _i ∈ range X, M by simp,←sum_sub_distrib,
    sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [abel (f d) (g d),hj d hd X le_rfl]
  congr 1
  exact sum_congr rfl fun i hi => congrArg (_ * ·) (hj d hd (i+1) (mem_range.mp hi))

end
end A270706.Smooth

namespace A270706.Smooth
open Finset
noncomputable section

def delta (n D X : ℕ) (M : ℝ) (d : ℕ) :=
  (42/(D:ℝ)) * |rect n d X - X*M| +
    ∑ i ∈ range X, 18*(1/(D:ℝ)^3)*stepG i * |rect n d (i+1) - ((i+1:ℕ):ℝ)*M|

lemma single_aggregate {n X D : ℕ} (h : window n X D) (M : ℝ) :
    |half n X - X*M| ≤ ∑ d ∈ mid D, delta n D X M d := by
  rw [smooth_rect h M]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
  apply (abs_add_le ..).trans
  unfold delta
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (wt_abs (by exact_mod_cast h.1)
      (by exact_mod_cast (mem_Ico.mp hd).1) (by positivity)
      (by exact_mod_cast (h.spec le_rfl).1.2)) (abs_nonneg _)
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h.delta hd (mem_range.mp hi)) (abs_nonneg _)

lemma aggregate {E : Finset ℕ} {X D : ℕ} (M : ℕ → ℝ)
    (h : ∀ n ∈ E, window n X D) {Z : ℝ} (hz : 0 ≤ Z)
    (hr : ∀ d ∈ mid D, ∀ j ≤ X, ∑ n ∈ E, |rect n d j - j*M n| ≤ Z) :
    ∑ n ∈ E, |half n X - X*M n| ≤ 480 * Z := by
  rcases E.eq_empty_or_nonempty with hE|⟨a,ha⟩
  · rw [hE,sum_empty]; positivity
  have hd0 := (h a ha).1
  have hD : (0:ℝ) < D := by positivity
  apply le_trans (sum_le_sum fun n hn => single_aggregate (h n hn) (M n))
  rw [sum_comm]
  have hb (d : ℕ) (hd : d ∈ mid D) : ∑ n ∈ E, delta n D X (M n) d ≤ 96/(D:ℝ) * Z := by
    unfold delta
    rw [sum_add_distrib,←mul_sum,sum_comm (s := E) (t := range X)]
    calc
      _ ≤ (42/(D:ℝ))*Z + ∑ i ∈ range X, 18*(1/(D:ℝ)^3)*stepG i * Z := by
        apply add_le_add (mul_le_mul_of_nonneg_left (hr d hd X le_rfl) (by positivity))
        apply sum_le_sum
        intro i hi
        have hpos := step_pos i
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (hr d hd (i+1) (mem_range.mp hi)) (by positivity)
      _ ≤ (42/(D:ℝ))*Z + 18*(1/(D:ℝ)^3)*(3*(D:ℝ)^2)*Z := by
        rw [←sum_mul,←mul_sum]
        gcongr
        exact step_mass (h a ha)
      _ = _ := by field_simp; ring
  apply (sum_le_sum hb).trans
  have hc : (mid D).card = 5*D := by rw [mid,Nat.card_Ico]; omega
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith

theorem forced_box {n X D : ℕ} (h : window n X D) (M : ℝ) :
    ∃ d ∈ mid D, ∃ j ≤ X, |half n X - X*M| ≤ 480 * |rect n d j - j*M| := by
  have he : (mid D ×ˢ range (X+1)).Nonempty :=
    ⟨(D,0),mem_product.mpr ⟨mem_Ico.mpr ⟨le_rfl,by have := h.1;omega⟩,
      mem_range.mpr (Nat.succ_pos X)⟩⟩
  obtain ⟨⟨d,j⟩,hdj,hm⟩ := exists_max_image _ (fun p : ℕ × ℕ =>
    |rect n p.1 p.2 - p.2*M|) he
  obtain ⟨hd,hj⟩ := mem_product.mp hdj
  refine ⟨d,hd,j,Nat.le_of_lt_succ (mem_range.mp hj),?_⟩
  have hg := aggregate (X := X) (D := D) (E := {n}) (fun _ => M)
    (by simpa using h) (abs_nonneg (rect n d j - j*M)) (by
      intro e he i hi
      rw [sum_singleton]
      exact hm (e,i) (mem_product.mpr ⟨he,mem_range.mpr (Nat.lt_succ_of_le hi)⟩))
  rwa [sum_singleton] at hg

end
end A270706.Smooth

namespace A270706.Smooth
open Finset Real
noncomputable section

def tauMax (X : ℕ) := (range (G X + 1)).sup fun n => n.divisors.card
def collision (q x y : ℕ) : ℝ := if G (1+y) ≡ G (1+x) [MOD q] then 1/(q:ℝ) else 0

lemma offdiag {X B : ℕ} (hb : 0 < B) {s : Finset ℕ} (hs : ∀ q ∈ s, B < q)
    {x y : ℕ} (_hx : x < X) (hy : y < X) (h : x < y) :
    ∑ q ∈ s, collision q x y ≤ (tauMax X:ℝ)/B := by
  have hg : G (1+x) < G (1+y) := by
    have hh := shift_strict (n := 0) (Nat.add_lt_add_left h 1)
    rw [shift,shift] at hh
    unfold G
    zify
    push_cast at hh
    linarith
  let t := G (1+y) - G (1+x)
  let u := s.filter fun q => G (1+y) ≡ G (1+x) [MOD q]
  have hu : u ⊆ t.divisors := by
    intro q hq
    have hd := (mem_filter.mp hq).2
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' hg.le).mp hd.symm,by unfold t;omega⟩
  have ht : t ∈ range (G X+1) := mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.sub_le ..).trans (G_mono (show 1+y ≤ X by omega))))
  have hc : u.card ≤ tauMax X := (card_le_card hu).trans
    (le_sup (f := fun n => n.divisors.card) ht)
  rw [show ∑ q ∈ s, collision q x y = ∑ q ∈ u, 1/(q:ℝ) by simp [u,collision,sum_filter]]
  calc
    _ ≤ ∑ _q ∈ u, 1/(B:ℝ) := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hs q (mem_filter.mp hq).1).le)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      gcongr

lemma collide_sum {X j B d : ℕ} (hb : 0 < B) (hd : 0 < d) (hj : j ≤ X)
    {s : Finset ℕ} (hs : s ⊆ Icc (B+1) d) :
    ∑ x ∈ range j, ∑ y ∈ range j, ∑ q ∈ s, collision q x y ≤
       X*(1+log d + X*((tauMax X:ℝ)/B)) := by
  have hs' : ∀ q ∈ s, B < q := fun _ hq => (mem_Icc.mp (hs hq)).1
  have hlog := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have hpair (x y : ℕ) (hx : x ∈ range j) (hy : y ∈ range j) :
      ∑ q ∈ s, collision q x y ≤
        (if x = y then 1+log d else 0) + (tauMax X:ℝ)/B := by
    have hx' := (mem_range.mp hx).trans_le hj
    have hy' := (mem_range.mp hy).trans_le hj
    split
    · rename_i h; subst y
      simp only [collision,Nat.ModEq.refl,if_true]
      exact (sum_recip (hs.trans (Icc_subset_Icc (by omega) le_rfl))).trans
        (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (tauMax X:ℝ)/B))
    rename_i h
    rw [zero_add]
    rcases lt_or_gt_of_ne h with h|h
    · exact offdiag hb hs' hx' hy' h
    have he (q) : collision q x y = collision q y x := by
      simp only [collision,Nat.ModEq.comm (a := G (1+y)) (b := G (1+x))]
    simp_rw [he]
    exact offdiag hb hs' hy' hx' h
  calc
    _ ≤ ∑ x ∈ range j, ∑ y ∈ range j, ((if x=y then 1+log d else 0) + (tauMax X:ℝ)/B) :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hpair x y hx hy
    _ = j*(1+log d+j*((tauMax X:ℝ)/B)) := by
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq]
      rw [sum_congr rfl (fun x hx => if_pos hx : ∀ x ∈ range j, (if x ∈ range j then 1+log d else 0) = 1+log d),sum_const,card_range,nsmul_eq_mul,mul_add (j:ℝ)]
      ring
    _ ≤ _ := by gcongr


lemma energy_q {q d : ℕ} (hq : 0 < q) (hd : q ≤ d) (j Y : ℕ) :
    ∑ i ∈ nums q, ‖coeff 1 d j 1 Y ⟨q,i⟩‖^2 ≤
      4 * ∑ x ∈ range j, ∑ y ∈ range j, collision q x y := by
  have hq' : (0:ℝ) < q := by positivity
  have hc : |mainWeight 1 (d/q)| ≤ 2 := by
    obtain ⟨h1,h2⟩ := weight_interval (Nat.div_pos hd hq)
    rwa [abs_of_nonneg (by linarith)]
  calc
    _ ≤ ∑ i ∈ nums q, (2/(q:ℝ))^2 * ‖quarticSum j 1 1 q i‖^2 := by
      apply sum_le_sum
      intro i hi
      rw [←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le hc i) 2
    _ ≤ ∑ i ∈ range q, (2/(q:ℝ))^2 * ‖quarticSum j 1 1 q i‖^2 := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
      exact fun i hi => mem_range.mpr (mem_num.mp hi).1.2
    _ = _ := by
      rw [←mul_sum,quartic_energy hq,mul_sum,mul_sum,mul_sum]
      apply sum_congr rfl
      intro x hx
      simp only [one_mul,card_filter,Nat.cast_sum,mul_sum,collision]
      apply sum_congr rfl
      intro y hy
      split <;> push_cast <;> field_simp <;> ring

def budget (D X B : ℕ) : ℝ :=
  4 * (X*(1+log (6*D:ℝ) + X*((tauMax X:ℝ)/B)))

lemma budget_pos {D : ℕ} (hd : 0 < D) (X B : ℕ) : 0 ≤ budget D X B := by
  have h := log_nonneg (show (1:ℝ) ≤ 6*D by exact_mod_cast (show 1 ≤ 6*D by omega))
  unfold budget
  positivity

theorem energy {D d X B j : ℕ} (hd : d ∈ mid D) (hb : 0 < B) (hj : j ≤ X) (Y : ℕ) :
    ∑ w ∈ band 1 B d, ‖coeff 1 d j 1 Y w‖^2 ≤ budget D X B := by
  have hd' : d < 6*D := (mem_Ico.mp hd).2
  have hd0 : 0 < d := by have := (mem_Ico.mp hd).1;omega
  let s := (denoms 1 d).filter (B < ·)
  have hs : s ⊆ Icc (B+1) d := fun _ hq => mem_Icc.mpr
    ⟨(mem_filter.mp hq).2,(mem_den.mp (mem_filter.mp hq).1).1.2⟩
  rw [band,sum_sigma]
  apply (sum_le_sum (s := s) (fun q hq => energy_q (hb.trans (mem_filter.mp hq).2)
    (mem_Icc.mp (hs hq)).2 j Y)).trans
  rw [←mul_sum,sum_comm]
  simp_rw [sum_comm (s := s)]
  unfold budget
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (collide_sum hb hd0 hj hs).trans
  have hl : log d ≤ log (6*D:ℝ) := log_le_log (by positivity) (by exact_mod_cast hd'.le)
  gcongr

end
end A270706.Smooth

namespace A270706.Smooth
open Finset Real
noncomputable section

def longRows (n d j : ℕ) (u : Finset ℕ) :=
  ∑ q ∈ Icc 1 d \ u, row n d j 0 q

def cost (D X B : ℕ) : ℝ := budget D X B * (8*(6*D:ℝ)^2)

lemma cost_pos {D : ℕ} (hd : 0 < D) (X B : ℕ) : 0 ≤ cost D X B := by
  exact mul_nonneg (budget_pos hd X B) (by positivity)

theorem sharp {D d X B j : ℕ} {u E : Finset ℕ} (h : ∀ n ∈ E, window n X D)
    (hd : d ∈ mid D) (hb : 0 < B) (hj : j ≤ X) (hu : Icc 1 B ⊆ u) :
    (∑ n ∈ E, longRows n d j u)^2 ≤ cost D X B * E.card := by
  obtain ⟨hd1,hd2⟩ := mem_Ico.mp hd
  have hd0 : 0 < D := by omega
  have hw : Within E 0 ((6*D)^2) := by
    intro n hn
    have hh := (h n hn).2.2
    constructor <;> nlinarith
  let v := Icc 1 d \ u
  let J := v.sigma nums
  have hv {q : ℕ} (hq : q ∈ v) : q ∈ Icc 1 d ∧ B < q :=
    ⟨(mem_sdiff.mp hq).1,lt_of_not_ge fun he => (mem_sdiff.mp hq).2
      (hu (mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hq).1).1,he⟩))⟩
  have hJ : J ⊆ band 1 B d := by
    intro w hw'
    obtain ⟨hq,hi⟩ := mem_sigma.mp hw'
    exact mem_band.mpr ⟨mem_sigma.mpr ⟨mem_den.mpr
      ⟨(mem_Icc.mp (hv hq).1),Nat.coprime_one_right _⟩,hi⟩,(hv hq).2⟩
  let A := E.image (offset 0)
  have he : (∑ n ∈ E, longRows n d j u) =
      (oscillation 1 d j (originX 0 j) 0 J A).re := by
    unfold oscillation A
    simp_rw [sum_image hw.inj,mul_sum]
    rw [sum_comm (s := J),Complex.re_sum]
    apply sum_congr rfl
    intro n hn
    rw [show J = v.sigma nums from rfl,sum_sigma,Complex.re_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [Complex.re_sum]
    exact one_row (hw n hn).1.le (lt_of_le_of_lt hb (hv hq).2) d j 0
  have hh := spectral_bound (by positivity : 0 < (6*D)^2)
    (show d^2 ≤ (6*D)^2 by gcongr) hw.sub
    (show J ⊆ freqs 1 d from fun w hw' => (mem_band.mp (hJ hw')).1)
    (coeff 1 d j (originX 0 j) 0)
  rw [show A.card = E.card from card_image_of_injOn hw.inj,Nat.cast_pow,Nat.cast_mul,
      Nat.cast_ofNat] at hh
  rw [he,←sq_abs,cost,mul_assoc (budget ..)]
  apply (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simp only [originX,zero_mul,zero_add]
  exact (sum_le_sum_of_subset_of_nonneg hJ (by intros; positivity)).trans (energy hd hb hj 0)

lemma to_abs {E : Finset ℕ} {f : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s ⊆ E, (∑ n ∈ s, f n)^2 ≤ C*s.card) :
    ∑ n ∈ E, |f n| ≤ 2 * Real.sqrt (C*E.card) := by
  have ha (s : Finset ℕ) (hs : s ⊆ E) : |∑ n ∈ s, f n| ≤ Real.sqrt (C*E.card) := by
    rw [←Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    exact (h s hs).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card hs) hc)
  rw [←sum_filter_add_sum_filter_not E (fun n => 0 ≤ f n),two_mul]
  apply add_le_add
  · rw [sum_congr rfl (fun n hn => abs_of_nonneg (mem_filter.mp hn).2 :
      ∀ n ∈ E.filter (fun n => 0 ≤ f n), |f n| = f n)]
    exact (le_abs_self _).trans (ha _ (filter_subset ..))
  · rw [sum_congr rfl (fun n hn => abs_of_neg (lt_of_not_ge (mem_filter.mp hn).2) :
      ∀ n ∈ E.filter (fun n => ¬ 0 ≤ f n), |f n| = -f n),sum_neg_distrib]
    exact (neg_le_abs _).trans (ha _ (filter_subset ..))

end
end A270706.Smooth

namespace A270706.Smooth
open Finset Real
noncomputable section

def lead (D : ℕ) (u : Finset ℕ) (n : ℕ) := mainWeight 1 D * ∑ q ∈ u, coeffMean n q

lemma weight_near {D d : ℕ} (hD : 0 < D) (h : D ≤ d) :
    |mainWeight 1 d-mainWeight 1 D| ≤ 2/(D:ℝ) := by
  apply le_trans _ (div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num)
    (by positivity : 0 < (D:ℝ)) (show (D:ℝ) ≤ D+1 by linarith))
  have ht := balance_tail h
  have hl := balance_mono h
  rw [abs_le]
  unfold balance at ht hl
  obtain ⟨h1,h2⟩ := rem_range D
  obtain ⟨h3,h4⟩ := rem_range d
  constructor <;> linarith

lemma rect_low {D d X j K : ℕ} {u : Finset ℕ} (hd : d ∈ mid D) (hj : j ≤ X)
    (hx : X ≤ D) (hu : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D) (n : ℕ) :
    |(∑ q ∈ u, row n d j 0 q) - j*lead D u n| ≤ 8*K*penalty K := by
  have hd0 : 0 < D := by omega
  have hd' := (mem_Ico.mp hd).1
  have hp := penalty_pos hk
  have he := completed_main hk (hK.trans hd') ((hj.trans hx).trans hd') hu n ((0*j:ℕ):ℤ)
  simp_rw [shifted_block] at he
  have hs : |∑ q ∈ u, coeffMean n q| ≤ penalty K :=
    (abs_sum_le_sum_abs ..).trans
      ((sum_le_sum_of_subset_of_nonneg hu (fun q _ _ => abs_nonneg _)).trans (coeff_l1 hk n))
  have h₂ : |j * mainWeight 1 d * (∑ q ∈ u, coeffMean n q) - j*lead D u n| ≤
      2*penalty K := by
    rw [lead, ←mul_assoc, ←sub_mul,←mul_sub,abs_mul,abs_mul,Nat.abs_cast]
    calc
      _ ≤ (D:ℝ) * (2/D) * penalty K := by
        have h := weight_near hd0 hd'
        gcongr
        exact hj.trans hx
      _ = _ := by field_simp
  apply (abs_sub_le ..).trans
  apply (add_le_add he h₂).trans
  have hkr : (2:ℝ) ≤ K := by exact_mod_cast hk
  nlinarith

theorem discrepancy {E : Finset ℕ} {D X K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hx : X ≤ D) (hb : 0 < B)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D) :
    ∑ n ∈ E, |half n X - X*lead D u n| ≤
      480 * (2*Real.sqrt (cost D X B * E.card) + E.card*(8*K*penalty K)) := by
  have hd0 : 0 < D := by omega
  have hp := penalty_pos hk
  apply aggregate _ h (by positivity)
  intro d hd j hj
  have hsub := hv.trans (Icc_subset_Icc le_rfl (hK.trans (mem_Ico.mp hd).1))
  have hl (n : ℕ) : |rect n d j - j*lead D u n| ≤ |longRows n d j u| + 8*K*penalty K := by
    rw [rect,←sum_sdiff hsub,add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add le_rfl (rect_low hd hj hx hv hk hK n))
  apply (sum_le_sum (s := E) fun n _ => hl n).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add (to_abs (cost_pos hd0 X B) (fun s hs =>
    sharp (fun n hn => h n (hs hn)) hd hb hj hu)) le_rfl

end
end A270706.Smooth

namespace A270706.Smooth
open Finset Real Curve
noncomputable section

def loss (X L : ℕ) : ℝ := 1+3*((X/L:ℕ)+1:ℝ)

lemma half_small {n X L : ℕ} (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
    (hf : ¬DoubleRep n) : half n X ≤ loss X L := by
  have hs : side 1 X ⊆ center X := subset_union_left
  have hh : ∑ x ∈ side 1 X, total (shift n x).toNat ≤ plainSum n X := by
    apply sum_le_sum_of_subset_of_nonneg hs
    intro x hx _
    have h := (mem_filter.mp (center_active hn hx)).2.2
    have := shift_mod n x
    rw [←half_card (show (shift n x).toNat % 8 = 1 by omega)]
    positivity
  have hb := hh.trans (plain_bound hn hl hL hf).2
  have hb' := Int.cast_le (R := ℝ) |>.mpr hb
  rw [side,pointsIn_sum] at hb'
  simp only [start,if_true,zero_add,Int.cast_sum] at hb'
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at hb'
  unfold half loss remN
  linarith

def debit (X L K : ℕ) : ℝ := loss X L + 3840*K*penalty K

lemma force {n D X L K : ℕ} {u : Finset ℕ}
    (h : window n X D) (hn : 3*X^4 ≤ n) (hl : 10*L^6 ≤ X) (hL : 0 < L)
    (hx : X ≤ D) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D)
    (hf : ¬DoubleRep n) :
    ∃ d ∈ mid D, ∃ j ≤ X, X*lead D u n ≤ debit X L K + 480 * |longRows n d j u| := by
  obtain ⟨d,hd,j,hj,he⟩ := forced_box h (lead D u n)
  refine ⟨d,hd,j,hj,?_⟩
  have hsub := hv.trans (Icc_subset_Icc le_rfl (hK.trans (mem_Ico.mp hd).1))
  have hh : |rect n d j - j*lead D u n| ≤ |longRows n d j u| + 8*K*penalty K := by
    rw [rect,←sum_sdiff hsub,add_sub_assoc]
    exact (abs_add_le ..).trans (add_le_add le_rfl (rect_low hd hj hx hv hk hK n))
  unfold debit
  linarith [half_small hn hl hL hf,neg_le_abs (half n X - X*lead D u n)]

theorem exceptional {E : Finset ℕ} {D X L K B : ℕ} {u : Finset ℕ}
    (h : ∀ n ∈ E, window n X D) (hn : ∀ n ∈ E, 3*X^4 ≤ n)
    (hl : 10*L^6 ≤ X) (hL : 0 < L) (hx : X ≤ D) (hb : 0 < B)
    (hu : Icc 1 B ⊆ u) (hv : u ⊆ Icc 1 K) (hk : 2 ≤ K) (hK : K ≤ D)
    (hf : ∀ n ∈ E, ¬DoubleRep n)
    {g : ℝ} (hg : 0 < g) (hm : ∀ n ∈ E, g + debit X L K ≤ X*lead D u n) :
    E.card*g^2 ≤ 960^2 * cost D X B := by
  have hc := cost_pos (show 0 < D by omega) X B
  rcases E.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  have he' : 0 < (E.card:ℝ) := by exact_mod_cast card_pos.mpr he
  have hh := discrepancy h hx hb hu hv hk hK
  have hp := sum_le_sum (s := E) (f := fun _ => g + 3840*K*penalty K)
    (g := fun n => |half n X - X*lead D u n|) (by
      intro n hn'
      have h₁ := hm n hn'
      unfold debit at h₁
      linarith [half_small (hn n hn') hl hL (hf n hn'),neg_le_abs (half n X - X*lead D u n)])
  rw [sum_const,nsmul_eq_mul] at hp
  have hv' : E.card*g ≤ 960*Real.sqrt (cost D X B*E.card) := by linarith
  have hs := pow_le_pow_left₀ (by positivity) hv' 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)] at hs
  apply le_of_mul_le_mul_right _ he'
  linarith

end
end A270706.Smooth

namespace A270706.Fine
open Finset
noncomputable section

def discr (n : ℕ) := 2*(8*n+1)*(64*(8*n+1)+27)
def secant (x y : ℤ) := 4*(y^3 + y^2*x + y*x^2 + x^3 + y^2+y*x+x^2)

lemma simple_root {n p : ℕ} {x y : ℤ} (hp : p.Prime) (hg : ¬p ∣ discr n)
    (hx : (p:ℤ) ∣ shift n x) (he : (p:ℤ) ∣ y-x) : IsCoprime (p:ℤ) (secant x y) := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  apply hp'.coprime_iff_not_dvd.mpr
  intro h
  have hd : (p:ℤ) ∣ 4*x^2*(4*x+3) := by
    have h' := dvd_sub h (dvd_mul_of_dvd_left he (4*(y^2+2*x*y+3*x^2+y+2*x)))
    convert h' using 1
    all_goals first | rfl | (unfold secant; ring)
  apply hg
  rw [← Int.natCast_dvd_natCast,discr]
  push_cast
  unfold shift at hx
  rcases hp'.dvd_or_dvd hd with h1|h1
  · rcases hp'.dvd_or_dvd h1 with h2|h2
    · have h3 : (p:ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (by norm_num;exact h2 : (p:ℤ) ∣ 2^2)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((dvd_sub_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_pow (hp'.dvd_of_dvd_pow h2) (by decide : 3 ≠ 0)) _) _)).mp hx) _) _
  apply dvd_mul_of_dvd_right
  have hz := dvd_add (dvd_mul_of_dvd_right hx (64:ℤ))
    (dvd_mul_of_dvd_left h1 (64*x^3+16*x^2-12*x+9))
  convert hz using 1
  ring

lemma lift_inj {n p k : ℕ} (hp : p.Prime) (hg : ¬p ∣ discr n) (hk : 0 < k) :
    (rootsAt n (p^k)).card ≤ (rootsAt n p).card := by
  have hp0 := hp.pos
  have hb : (p:ℤ) ∣ ↑(p^k:ℕ) := by exact_mod_cast dvd_pow_self p hk.ne'
  refine card_le_card_of_injOn (fun x => x%p) ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x hp0),
      (same_residue (Nat.mod_modEq x p)).mpr (hb.trans (mem_filter.mp hx).2)⟩
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  have hh := Nat.modEq_iff_dvd.mp (show x ≡ y [MOD p] from he)
  have hi := simple_root (y := (y:ℤ)+1) hp hg (hb.trans hx') (by simpa using hh)
  apply Nat.ModEq.eq_of_lt_of_lt _ (mem_range.mp hx) (mem_range.mp hy)
  rw [Nat.modEq_iff_dvd,Nat.cast_pow]
  apply (hi.pow_left).dvd_of_dvd_mul_right
  have h := dvd_sub hx' hy'
  rw [Nat.cast_pow,shift,shift] at h
  convert h using 1
  unfold secant;ring


lemma good_roots {n p : ℕ} (hp : p.Prime) (hg : ¬p ∣ discr n) (k : ℕ) :
    (rootsAt n (p^k)).card ≤ 4 := by
  cases k with
  | zero => simp [roots_one]
  | succ k =>
    apply (lift_inj hp hg (Nat.succ_pos k)).trans
    by_cases h : 5 ≤ p
    · exact roots_bound hp h
    exact (card_filter_le ..).trans (by rw [card_range];omega)

lemma simple_bound {n p : ℕ} (hp : p.Prime) (hg : ¬p ∣ discr n) (k : ℕ) :
    |coeffMean n (p^(k+1))| ≤ 4/(p:ℝ)^(k+1) := by
  rw [coeffMean,abs_div,Nat.abs_cast,abs_mul,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh (k : ℕ) : ((rootsAt n (p^k)).card:ℝ) ≤ 4 := by exact_mod_cast good_roots hp hg k
  refine (mul_le_of_le_one_left (abs_nonneg _) (chi_abs _)).trans ?_
  rw [prim_step hp,abs_le]
  constructor <;> linarith [hh k,hh (k+1),Nat.cast_nonneg (α := ℝ) (rootsAt n (p^k)).card,
    Nat.cast_nonneg (α := ℝ) (rootsAt n (p^(k+1))).card]

open Real Moment

lemma coarse_bound {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |coeffMean n (p^(k+1))| ≤ 16/(p:ℝ) ∧
    |coeffMean n (p^(k+1))| ≤ 16/((p:ℝ)^(k+1))^(1/10:ℝ) := by
  rw [mean_step hp,abs_mul,abs_pow]
  by_cases he : p = 2
  · subst p; norm_num [chi]; positivity
  have hp0 := hp.pos
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp0
  have h1 := prob_nonneg n p (k+1)
  have h2 : 0 ≤ prob n p k/p := div_nonneg (prob_nonneg ..) (by positivity)
  have h3 : prob n p k/p ≤ 16/(p:ℝ) := div_le_div_of_nonneg_right
    (by linarith [prob_one n p k]) (by positivity)
  have h4 : prob n p k/p ≤ 16/((p:ℝ)^(k+1))^(1/10:ℝ) := by
    rw [pow_succ,Real.mul_rpow (by positivity) (by positivity),←div_div]
    apply le_trans (div_le_div_of_nonneg_right (prob_raw hp he n k) (by positivity : 0 ≤ (p:ℝ)))
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact Real.rpow_le_self_of_one_le hp' (by norm_num)
  constructor
  · apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (chi_abs p))).trans
    rw [abs_le]; constructor <;> linarith [prob_simple hp n k]
  · apply (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (chi_abs p))).trans
    rw [abs_le]; constructor <;> linarith [prob_raw hp he n (k+1)]

end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter
noncomputable section

def rad (q : ℕ) := ∏ p ∈ q.primeFactors, p

lemma rad_pos (q : ℕ) : 0 < rad q :=
  prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos

lemma rad_mult {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    rad (a*b) = rad a * rad b := by
  rw [rad,Nat.primeFactors_mul ha.ne' hb.ne',prod_union hc.disjoint_primeFactors]
  rfl

lemma rad_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : rad (p^(k+1)) = p := by
  simp [rad,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]

lemma abundance {C ε : ℝ} (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ n : ℕ, 0 < n → C^n.primeFactors.card ≤ A*(n:ℝ)^ε := by
  have h := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h.eventually (eventually_ge_atTop C))
  refine ⟨C^T,one_le_pow₀ hc,fun n hn => ?_⟩
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
      C^s.card ≤ C^(s ∩ range T).card * ((∏ p ∈ s, p : ℕ):ℝ)^ε := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp := hs p (mem_insert_self ..)
      specialize ih (fun r hr => hs r (mem_insert_of_mem hr))
      have hc0 : 0 ≤ C := by linarith
      rw [card_insert_of_notMem hps,pow_succ',prod_insert hps,Nat.cast_mul,
        Real.mul_rpow (by positivity) (by positivity)]
      by_cases ht : p < T
      · rw [insert_inter_of_mem (mem_range.mpr ht),
          card_insert_of_notMem (fun e => hps (mem_inter.mp e).1),pow_succ']
        have h1 : 1 ≤ (p:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast hp) he.le
        apply (mul_le_mul_of_nonneg_left ih hc0).trans
        rw [←mul_assoc]
        gcongr
        exact le_mul_of_one_le_left (by positivity) h1
      rw [insert_inter_of_notMem (mt mem_range.mp ht),mul_left_comm]
      exact mul_le_mul (show C ≤ (p:ℝ)^ε from hT p (le_of_not_gt ht)) ih
        (by positivity) (by positivity)
  apply (aux n.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)).trans
  have hsub : (n.primeFactors ∩ range T).card ≤ T := by
    simpa using card_le_card (inter_subset_right (s₁ := n.primeFactors) (s₂ := range T))
  have hc0 : 0 ≤ C := by linarith
  have hle := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  gcongr

lemma poly_exp {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ k : ℕ, (k:ℝ)+1 ≤ A*(2^k:ℝ)^ε := by
  have hh := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 1
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) he)).bound (by norm_num : (0:ℝ)<1)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hh
  refine ⟨T+2,by linarith [Nat.cast_nonneg (α := ℝ) T],fun k => ?_⟩
  have hk : 1 ≤ (2^k:ℝ)^ε := Real.one_le_rpow (one_le_pow₀ (by norm_num)) he.le
  rcases le_or_gt T k with h|h
  · have ht := hT k h
    rw [pow_one,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,Nat.abs_cast,
      abs_of_nonneg (by positivity),←Real.rpow_mul_natCast (by norm_num),mul_comm ε,
      Real.rpow_natCast_mul (by norm_num)] at ht
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  · have hh : (k:ℝ) < T := by exact_mod_cast h
    nlinarith

lemma factor_size {n : ℕ} (hn : 0 < n) {A ε : ℝ} (ha : 1 ≤ A) (he : 0 < ε)
    (hc : ∀ k : ℕ, (k:ℝ)+1 ≤ A*(2^k:ℝ)^ε) :
    (n.divisors.card:ℝ) ≤ A^n.primeFactors.card * (n:ℝ)^ε := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · simp [h1]
    obtain ⟨p,k,r,hp,hd,rfl,_⟩ := top_power (show 1 < n by omega)
    have hr := Nat.pos_of_mul_pos_left hn
    have hp0 := hp.pos
    have hl := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hd (Nat.mem_primeFactors.mp h).2.1
    specialize ih r (lt_mul_of_one_lt_left hr hl) hr
    rw [Nat.primeFactors_mul (by positivity) hr.ne',Nat.primeFactors_prime_pow (by omega) hp,
      singleton_union,card_insert_of_notMem hpr,pow_succ' A,
      (hd.pow_left (k+1)).card_divisors_mul, Nat.divisors_prime_pow hp,card_map,card_range,
      Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_mul_mul_comm A,
      Nat.cast_add _ 1,Nat.cast_one,Nat.cast_pow]
    apply mul_le_mul _ ih (by positivity) (by have : 0 < A := (by linarith);positivity)
    apply (hc (k+1)).trans
    have ht : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ha' : 0 < A := by linarith
    gcongr

theorem divisor_growth {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^ε := by
  obtain ⟨A,hA,hc⟩ := poly_exp (half_pos he)
  obtain ⟨C,hC,hb⟩ := abundance hA (half_pos he)
  refine ⟨C,hC,fun n hn => ?_⟩
  apply (factor_size hn hA (half_pos he) hc).trans
  apply (mul_le_mul_of_nonneg_right (hb n hn) (by positivity : (0:ℝ) ≤ (n:ℝ)^(ε/2))).trans
  rw [mul_assoc,←Real.rpow_add (by positivity),add_halves]

lemma rad_weight (n : ℕ) {q : ℕ} (hq : 0 < q) :
    |coeffMean n q| * rad q ≤ (16:ℝ)^q.primeFactors.card := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q = 1
    · simp [h1,rad,(coeffMean_mult n).1]
    obtain ⟨p,k,r,hp,hd,rfl,_⟩ := top_power (show 1 < q by omega)
    have hr := Nat.pos_of_mul_pos_left hq
    have hp0 := hp.pos
    have hl := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hd (Nat.mem_primeFactors.mp h).2.1
    specialize ih r (lt_mul_of_one_lt_left hr hl) hr
    rw [Nat.primeFactors_mul (by positivity) hr.ne',Nat.primeFactors_prime_pow (by omega) hp,
      singleton_union,card_insert_of_notMem hpr,pow_succ' (16:ℝ),rad_mult (by positivity) hr
      (hd.pow_left _),rad_pp hp,Nat.cast_mul,(coeffMean_mult n).2 _ _ (hd.pow_left _),
      abs_mul,mul_mul_mul_comm]
    exact mul_le_mul ((le_div_iff₀ (by positivity)).mp (coarse_bound hp n k).1)
      ih (by positivity) (by norm_num)

end
end A270706.Fine

namespace A270706.Fine
open Finset Real
noncomputable section

def tax (ε : ℝ) (n q : ℕ) :=
  |coeffMean n q| * ((q:ℝ)/rad q)^(1/40:ℝ) / (q:ℝ)^ε

lemma tax_nonneg (ε : ℝ) (n q : ℕ) : 0 ≤ tax ε n q := by
  unfold tax; positivity

lemma tax_zero (ε : ℝ) (n : ℕ) : tax ε n 0 = 0 := by simp [tax,coeffMean]

lemma tax_mult (ε : ℝ) (n : ℕ) : multi (tax ε n) := by
  constructor
  · simp [tax,rad,(coeffMean_mult n).1]
  intro a b hc
  by_cases ha : a = 0
  · simp [ha,tax_zero]
  by_cases hb : b = 0
  · simp [hb,tax_zero]
  rw [tax,tax,tax,rad_mult (by omega) (by omega) hc,(coeffMean_mult n).2 a b hc,
    abs_mul,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,Real.mul_rpow (by positivity)
    (by positivity),Real.mul_rpow (by positivity) (by positivity)]
  ring

def decayR : ℝ := 1/(2:ℝ)^(1/20:ℝ)
def lump : ℝ := 16 * ∑' i : ℕ, decayR^i

lemma decay_ok : 0 ≤ decayR ∧ decayR < 1 := by
  unfold decayR
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (Real.one_lt_rpow (by norm_num) (by norm_num))⟩

lemma lump_pos : 0 ≤ lump := mul_nonneg (by norm_num)
  (tsum_nonneg fun i => pow_nonneg decay_ok.1 _)

lemma decay_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p:ℝ)^k)^(1/40:ℝ) ≤ decayR^k * ((p:ℝ)^k)^(1/10:ℝ) := by
  have h1 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2 : 1 ≤ (p:ℝ)^k := one_le_pow₀ (by linarith)
  rw [decayR,div_pow,one_pow,←Real.rpow_mul_natCast (by norm_num),
      mul_comm (1/20:ℝ),Real.rpow_natCast_mul (by norm_num),div_mul_eq_mul_div,one_mul,
      le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (pow_le_pow_left₀ (by norm_num) h1 k) (by norm_num : (0:ℝ) ≤ 1/20)) (by positivity))
  rw [←Real.rpow_add (by linarith : 0 < (p:ℝ)^k)]
  exact Real.rpow_le_rpow_of_exponent_le h2 (by norm_num)

lemma tax_pp {ε : ℝ} (he : 0 < ε) {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    tax ε n (p^(k+1)) ≤ 16*decayR^k ∧
    (¬ p ∣ discr n → tax ε n (p^(k+1)) ≤ 16*decayR^k/(p:ℝ)^(1+ε)) := by
  have hp0 := hp.pos
  have h1 : (1:ℝ) ≤ p := by exact_mod_cast hp0
  have h2 : 1 ≤ (p:ℝ)^k := one_le_pow₀ h1
  have hd := pow_nonneg decay_ok.1 k
  rw [tax,rad_pp hp,Nat.cast_pow,pow_succ (p:ℝ),mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · apply (div_le_self (by positivity) (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le h2 h1) he.le)).trans
    apply le_trans (mul_le_mul (coarse_bound hp n k).2 (decay_le hp k) (by positivity) (by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),←mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    gcongr
    omega
  intro hg
  rw [Real.rpow_add (by positivity),Real.rpow_one,←div_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (Real.rpow_le_rpow (by positivity)
    (le_mul_of_one_le_left (by positivity) h2) he.le)
  · apply le_trans (mul_le_mul (simple_bound hp hg k) (decay_le hp k) (by positivity) (by positivity))
    rw [pow_succ,div_mul_eq_mul_div,←div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ (by positivity),←mul_assoc]
    exact mul_le_mul (by linarith) (Real.rpow_le_self_of_one_le h2 (by norm_num)) (by positivity)
      (by positivity)

def fudge (n p : ℕ) := if p ∣ discr n then 1+lump else 1
def barrier (ε : ℝ) (p : ℕ) := 1/(p:ℝ)^(1+ε)

lemma exponent_cost (k : ℕ) : ∑ i ∈ range k, 16*decayR^i ≤ lump := by
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one decay_ok.1 decay_ok.2).sum_le_tsum
    _ (fun i _ => pow_nonneg decay_ok.1 _)) (by norm_num)

lemma pp_mass {ε : ℝ} (he : 0 < ε) {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    mass (tax ε n) (p^k) ≤ fudge n p * Real.exp (lump * barrier ε p) := by
  rw [mass,Nat.sum_divisors_prime_pow hp,sum_range_succ',pow_zero,(tax_mult ε n).1]
  have hl := lump_pos
  have h₀ : 0 ≤ barrier ε p := by unfold barrier; positivity
  unfold fudge
  split
  · apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
    rw [add_comm]
    exact add_le_add le_rfl ((sum_le_sum fun i _ => (tax_pp he hp n i).1).trans (exponent_cost k))
  rename_i hg
  rw [one_mul]
  apply le_trans _ (Real.add_one_le_exp _)
  apply add_le_add_left
  apply le_trans (sum_le_sum fun i _ => (tax_pp he hp n i).2 hg)
  rw [←sum_div,barrier,mul_one_div]
  exact div_le_div_of_nonneg_right (exponent_cost k) (by positivity)

lemma tax_product {ε : ℝ} (he : 0 < ε) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    mass (tax ε n) m ≤ ∏ p ∈ m.primeFactors, (fudge n p * Real.exp (lump * barrier ε p)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · simp [mass,h1,(tax_mult ε n).1]
    obtain ⟨p,k,r,hp,hc,rfl,_⟩ := top_power (show 1 < m by omega)
    have hr := Nat.pos_of_mul_pos_left hm
    have hp0 := hp.pos
    have hl := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
    have hpr : p ∉ r.primeFactors :=
      fun h => hp.coprime_iff_not_dvd.mp hc (Nat.mem_primeFactors.mp h).2.1
    rw [Nat.primeFactors_mul (by positivity) hr.ne',Nat.primeFactors_prime_pow (by omega) hp,
      singleton_union,prod_insert hpr,mass_pow (tax_mult ε n) hp hc hr]
    have ha (m : ℕ) : 0 ≤ mass (tax ε n) m := sum_nonneg fun i _ => tax_nonneg _ _ _
    exact mul_le_mul (pp_mass he hp n (k+1)) (ih r (lt_mul_of_one_lt_left hr hl) hr)
      (ha r) ((ha _).trans (pp_mass he hp n (k+1)))


lemma fudge_bound (n m : ℕ) :
    ∏ p ∈ m.primeFactors, fudge n p ≤ (1+lump)^(discr n).primeFactors.card := by
  have ht : (m.primeFactors.filter (· ∣ discr n)) ⊆ (discr n).primeFactors := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,hd,by unfold discr;positivity⟩
  have hl := lump_pos
  have he : ∏ p ∈ m.primeFactors, fudge n p =
      ∏ _p ∈ m.primeFactors.filter (· ∣ discr n), (1+lump) := by rw [prod_filter];rfl
  rw [he,prod_const]
  exact pow_le_pow_right₀ (by linarith) (card_le_card ht)

theorem tax_bound {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n K : ℕ), 0 < K →
    ∑ q ∈ Icc 1 K, tax ε n q ≤ A*(discr n:ℝ)^ε := by
  have hl := lump_pos
  obtain ⟨C,hC,hb⟩ := abundance (by linarith : 1 ≤ 1+lump) he
  have hc : 0 < C := by linarith
  have hs : Summable (barrier ε) := Real.summable_one_div_nat_rpow.mpr (by linarith)
  refine ⟨C*Real.exp (lump*∑' p, barrier ε p),by positivity,fun n K hk => ?_⟩
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm K
  have hsub : Icc 1 K ⊆ m.divisors :=
    fun q hq => Nat.mem_divisors.mpr ⟨hd _ hq,hm.ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => tax_nonneg ε n q)).trans
  apply (tax_product he n hm).trans
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum,mul_right_comm C]
  have h0 : 0 < discr n := by unfold discr; positivity
  exact mul_le_mul ((fudge_bound n m).trans (hb _ h0))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _
      (by intros; unfold barrier; positivity)) hl)) (by positivity) (by positivity)

def thin (q : ℕ) : Prop := (rad q:ℝ) < (q:ℝ)^(99/100:ℝ)

lemma thin_large {q B : ℕ} (h : thin q) (hb : 0 < B) (hq : B ≤ q) :
    (B:ℝ)^(1/4000:ℝ) ≤ ((q:ℝ)/rad q)^(1/40:ℝ) := by
  have hp := hb.trans_le hq
  have hr := rad_pos q
  have hc : (q:ℝ)^(1/100:ℝ) * (q:ℝ)^(99/100:ℝ) = q := by
    rw [←Real.rpow_add (by positivity),show (1/100:ℝ)+99/100=1 by norm_num, Real.rpow_one]
  rw [show (1/4000:ℝ) = 1/100*(1/40) by norm_num,Real.rpow_mul (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
  rw [le_div_iff₀ (by positivity),←hc] -- only the right side contains q outside rad
  exact mul_le_mul (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq)
    (by norm_num)) (le_of_lt h) (by positivity) (by positivity)


theorem thin_bound {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n B K : ℕ), 0 < B → 0 < K →
      ∀ v ⊆ Icc B K, (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| * (B:ℝ)^(1/4000:ℝ) ≤
        A*(discr n:ℝ)^ε*(K:ℝ)^ε := by
  obtain ⟨A,ha,ht⟩ := tax_bound he
  refine ⟨A,ha,fun n B K hb hk v hv h => ?_⟩
  have hs := hv.trans (Icc_subset_Icc hb le_rfl)
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (ht n K hk) (by positivity))
  rw [sum_mul,sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ =>
    mul_nonneg (tax_nonneg ε n q) (by positivity : 0 ≤ (K:ℝ)^ε)))
  apply sum_le_sum
  intro q hq
  obtain ⟨h1,h2⟩ := mem_Icc.mp (hv hq)
  have hp := hb.trans_le h1
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (show (q:ℝ) ≤ K by exact_mod_cast h2) he.le) (tax_nonneg ε n q))
  rw [tax,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (thin_large (h _ hq) hb h1) (abs_nonneg _)

end
end A270706.Fine

namespace A270706.Fine
open Finset Real
open A270706.Moment (avg cycles avg_crt avg_abs avg_mul avg_const avg_dvd zero_pp coeff_cycle box mem_box coprime_unique)
open scoped Pointwise
noncomputable section

lemma interpolate {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a)
    (h1 : a ≤ 16/p) (h2 : a ≤ 16/q^(1/10:ℝ)) :
    a * p^(199/200:ℝ) * q^(1/2000:ℝ) ≤ 16 := by
  have h := mul_le_mul
    (Real.rpow_le_rpow (mul_nonneg ha hp.le) ((le_div_iff₀ hp).mp h1) (by norm_num : (0:ℝ) ≤ 199/200))
    (Real.rpow_le_rpow (mul_nonneg ha (by positivity))
      ((le_div_iff₀ (by positivity)).mp h2) (by norm_num : (0:ℝ) ≤ 1/200))
    (by positivity) (by positivity)
  have h3 (b : ℝ) (hb : 0 ≤ b) : b^(199/200:ℝ)*b^(1/200:ℝ) = b := by
    rw [←Real.rpow_add' hb (by norm_num),show (199/200:ℝ)+1/200=1 by norm_num,Real.rpow_one]
  rw [Real.mul_rpow ha hp.le,Real.mul_rpow ha (by positivity),
      ←Real.rpow_mul hq.le,show (1/10:ℝ)*(1/200)=1/2000 by norm_num,h3 _ (by norm_num)] at h
  apply le_trans _ h
  apply le_of_eq
  conv_lhs => lhs; lhs; rw [←h3 a ha]
  ring

def boost (q : ℕ) := (rad q:ℝ)^(49/100:ℝ)
def gain (q : ℕ) := 16/(q:ℝ)^(1/2000:ℝ)
def raised (n q : ℕ) := boost q * coeffMean n q

lemma gain_nonneg (q : ℕ) : 0 ≤ gain q := by unfold gain; positivity
lemma boost_nonneg (q : ℕ) : 0 ≤ boost q := by unfold boost; positivity

lemma raised_pp {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    |raised n (p^(k+1))| ≤ gain (p^(k+1)) / (p:ℝ)^(101/200:ℝ) := by
  have hp0 := hp.pos
  have hx : 0 < (p:ℝ)^(k+1) := by positivity
  rw [raised,abs_mul,abs_of_nonneg (boost_nonneg _),boost,rad_pp hp,gain,Nat.cast_pow,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  obtain ⟨h1,h2⟩ := coarse_bound hp n k
  apply le_trans _ (interpolate (by positivity) hx (abs_nonneg _) h1 h2)
  rw [show (p:ℝ)^(199/200:ℝ) = (p:ℝ)^(49/100:ℝ)*(p:ℝ)^(101/200:ℝ) by
    rw [←Real.rpow_add (by positivity)]; norm_num]
  exact le_of_eq (by ring)

lemma raised_one (n : ℕ) : raised n 1 = 1 := by
  simp [raised,boost,rad,(coeffMean_mult n).1]

lemma raised_multi (n : ℕ) : multi (raised n) := by
  refine ⟨raised_one n,?_⟩
  intro a b hc
  unfold raised boost
  by_cases ha : a = 0
  · simp [ha,coeffMean]
  by_cases hb : b = 0
  · simp [hb,coeffMean]
  rw [(coeffMean_mult n).2 a b hc,rad_mult (by omega) (by omega) hc,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  ring
lemma raised_cycle (q : ℕ) : cycles q (fun n => raised n q) := by
  intro a b h
  exact congrArg (boost q * ·) (coeff_cycle q h)

lemma raised_zero {p : ℕ} (hp : p.Prime) (k : ℕ) :
    avg (p^(k+1)) (fun n => raised n (p^(k+1))) = 0 := by
  simp only [raised,avg_mul,zero_pp hp,mul_zero]

def tensor {s : ℕ} (u : Fin s → ℕ) (n : ℕ) := ∏ i, raised n (u i)
def moment (s m : ℕ) : ℝ := ∑ u ∈ box s m, |avg m (tensor u)|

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

def damp (p : ℕ) := 1/(p:ℝ)^(101/200:ℝ)
def rateP (p : ℕ) := 1/(p:ℝ)^(101/100:ℝ)
lemma damp_sq {p : ℕ} (hp : 0 < p) : damp p * damp p = rateP p := by
  unfold damp rateP
  rw [div_mul_div_comm,one_mul,←Real.rpow_add (by positivity),show (101/200:ℝ)+101/200=101/100 by norm_num]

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

def ratio := 1/(2:ℝ)^(1/2000:ℝ)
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
  rw [←Real.rpow_mul_natCast (by norm_num),mul_comm (1/2000:ℝ),Real.rpow_natCast_mul (by norm_num)]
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
end A270706.Fine

namespace A270706.Fine
open Finset Real
open A270706.Moment (avg cycles avg_crt avg_abs avg_mul avg_const avg_dvd zero_pp coeff_cycle
  box mem_box coprime_unique simple simple_cycle sum_periods)
noncomputable section

def push (B : ℕ) := (B:ℝ)^(12/25:ℝ)
def edge (H : ℕ) := (H:ℝ)^(1/50:ℝ)

lemma push_lower {q B : ℕ} (hq : B ≤ q) (hb : 0 < B) (h : ¬thin q) :
    push B ≤ boost q := by
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast hb.trans_le hq
  unfold push boost
  apply le_trans _ (Real.rpow_le_rpow (by positivity) (le_of_not_gt h)
    (by norm_num : (0:ℝ) ≤ 49/100))
  rw [←Real.rpow_mul (by positivity)]
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) (by norm_num :
    (0:ℝ) ≤ 12/25)).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))

def edgeBound (C : ℝ) := ∀ n q : ℕ, 0 < q → ¬thin q →
    |coeffMean n q| * q ≤ C*edge q

lemma edge_exists : ∃ C : ℝ, 0 < C ∧ edgeBound C := by
  obtain ⟨C,hC,hc⟩ := abundance (by norm_num : (1:ℝ) ≤ 16)
    (by norm_num : (0:ℝ)<1/100)
  refine ⟨C,by linarith,fun n q hq ht => ?_⟩
  have hh := (mul_le_mul_of_nonneg_left (le_of_not_gt ht) (abs_nonneg (coeffMean n q))).trans
    ((rad_weight n hq).trans (hc _ hq))
  have h1 := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ (q:ℝ)^(1/100:ℝ))
  rw [mul_assoc,mul_assoc C,←Real.rpow_add (by positivity),←Real.rpow_add (by positivity),
      show (99/100:ℝ)+1/100=1 by norm_num,show (1/100:ℝ)+1/100=1/50 by norm_num,
      Real.rpow_one] at h1
  exact h1

lemma simple_ave {s B m : ℕ} {u : Fin s → ℕ} (hb : 0 < B)
    (hu : ∀ i, B ≤ u i) (ht : ∀ i, ¬thin (u i)) :
    push B ^ s * |avg m (simple u)| ≤ |avg m (tensor u)| := by
  have he : tensor u = fun n => (∏ i, boost (u i)) * simple u n := by
    funext n
    simp [tensor,simple,raised,prod_mul_distrib]
  have hn : 0 ≤ ∏ i, boost (u i) := prod_nonneg fun _ _ => boost_nonneg _
  rw [he,avg_mul,abs_mul,abs_of_nonneg hn]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h : ∏ _i : Fin s, push B ≤ ∏ i, boost (u i) := by
    apply prod_le_prod (fun _ _ => by unfold push; positivity)
    intro i _
    exact push_lower (hu i) hb (ht i)
  simpa using h

lemma partial_period {q : ℕ} {f : ℕ → ℝ} {L : ℝ} (hq : 0 < q) (hc : cycles q f)
    (hb : ∀ n, |f n| * q ≤ L) (N : ℕ) :
    |∑ n ∈ range N, f n| ≤ N*|avg q f| + L := by
  conv_lhs => arg 1; lhs; arg 1; rw [←Nat.div_add_mod N q]
  rw [sum_range_add,sum_periods hc]
  apply (abs_add_le ..).trans
  apply add_le_add
  · have he : (∑ n ∈ range q, f n) = q*avg q f := by
      rw [avg,mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    rw [he,←mul_assoc,abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self N q) (abs_nonneg _)
  · apply (abs_sum_le_sum_abs ..).trans
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<q)
    rw [sum_mul]
    apply le_trans (sum_le_sum (s := range (N%q)) fun i _ => hb (q*(N/q)+i))
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm L]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt N hq).le)
      ((by positivity : 0 ≤ |f 0| * (q:ℝ)).trans (hb 0))

lemma simple_sum {s H m : ℕ} {u : Fin s → ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C)
    (hm : 0 < m) (hu : u ∈ box s m) (hH : ∀ i, u i ≤ H) (ht : ∀ i, ¬thin (u i)) (N : ℕ) :
    |∑ n ∈ range N, simple u n| ≤ N*|avg m (simple u)| + (C*edge H)^s := by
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
  refine partial_period hq hc ?_ N
  intro n
  rw [simple,Finset.abs_prod,show q = _ from rfl,Nat.cast_prod,←prod_mul_distrib]
  have h (i) : |coeffMean n (u i)| * u i ≤ C*edge H := by
    apply (hE _ _ (hi i) (ht i)).trans
    unfold edge
    gcongr
    exact hH i
  simpa using (prod_le_prod (s := univ) (fun i _ => by positivity)
    (fun i _ => h i))

end
end A270706.Fine

namespace A270706.Fine
open Finset Real
open A270706.Moment (avg box mem_box simple)
noncomputable section
theorem high_moment {B H : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q) (s N : ℕ) :
    ∑ n ∈ range N, (∑ q ∈ v, coeffMean n q)^s ≤
      N * constant s / push B^s + (H:ℝ)^s * (C*edge H)^s := by
  let U : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => v)
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm H
  have hx (u : Fin s → ℕ) (hu : u ∈ U) (i : Fin s) : B ≤ u i ∧ u i ≤ H :=
    mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hu : U ⊆ box s m := by
    intro u hu
    exact mem_box.mpr fun i => Nat.mem_divisors.mpr
      ⟨hd _ (mem_Icc.mpr ⟨hB.trans_le (hx u hu i).1,(hx u hu i).2⟩),hm.ne'⟩
  have hb : 0 < push B := by unfold push; positivity
  have he : ∑ u ∈ U, |avg m (simple u)| ≤ constant s / push B^s := by
    rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
    apply le_trans _ (moment_bound hm s)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (f := fun u => |avg m (tensor u)|)
      (fun _ _ _ => abs_nonneg _))
    exact sum_le_sum fun u h => simple_ave hB (fun i => (hx _ h i).1) (fun i => ht _ (Fintype.mem_piFinset.mp h i))
  have hc : U.card ≤ H^s := by
    have hv' : v.card ≤ H := by
      have hj := card_le_card (hv.trans (Icc_subset_Icc hB le_rfl))
      simpa using hj
    simpa [U] using Nat.pow_le_pow_left hv' s
  simp_rw [sum_pow']
  rw [sum_comm]
  change ∑ u ∈ U, ∑ n ∈ range N, simple u n ≤ _
  apply le_trans (sum_le_sum fun u h => (le_abs_self _).trans
    (simple_sum (s := s) (H := H) hC hE hm (hu h) (fun i => (hx _ h i).2) (fun i => ht _ (Fintype.mem_piFinset.mp h i)) N))
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold edge; positivity))

theorem rare {B H s N : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q) (hs : Even s) {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ N * constant s / push B^s + (H:ℝ)^s * (C*edge H)^s := by
  apply le_trans _ (high_moment hC hE hB hv ht s N)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he
    (f := fun n => (∑ q ∈ v, coeffMean n q)^s) (fun n _ _ => hs.pow_nonneg _))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun n hn => (pow_le_pow_left₀ hr (h n hn) s).trans_eq (hs.pow_abs _)

end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter
open A270706.Moment (depth magnify magnify_ge level level_top level_base order order_id order_even
  piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

lemma main_scale {j : ℕ} (hj : j < depth) (t : ℕ) :
    push (level t j) ^ order j = (magnify t:ℝ)^384 := by
  unfold push level magnify
  rw [Nat.cast_pow,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←pow_mul]
  rw [show ((400*2^j:ℕ):ℝ) * ((12/25:ℝ) * order j) = ((2^depth * 384:ℕ):ℝ) by
    have hh := congrArg (Nat.cast : ℕ → ℝ) (order_id hj)
    push_cast at hh ⊢
    linarith,Real.rpow_natCast]

lemma edge_scale {j : ℕ} (hj : j < depth) (t : ℕ) (C : ℝ) :
    (level t (j+1):ℝ) ^ order j * (C*edge (level t (j+1)))^order j =
    C^order j * (magnify t:ℝ)^1632 := by
  have hh : (level t (j+1):ℝ) ^ order j = (magnify t:ℝ)^1600 := by
    rw [level,magnify,Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul]
    congr 1
    rw [pow_succ]
    nlinarith [order_id hj]
  have h₁ : edge (level t (j+1)) ^ order j = (magnify t:ℝ)^32 := by
    rw [edge,←Real.rpow_mul_natCast (by positivity),mul_comm,Real.rpow_natCast_mul (by positivity),
      hh,←Real.rpow_natCast_mul (by positivity),show ((1600:ℕ):ℝ)*(1/50)=↑(32:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [mul_pow,hh,h₁,mul_left_comm,←pow_add]

lemma cost_power {j t : ℕ} (ht : 320 ≤ t) (hw : penalty (t^400) ≤ t) :
    (320*penalty (t^400))^order j ≤ (magnify t:ℝ)^4 := by
  have ht' : 320 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : (1:ℝ) ≤ t := by linarith
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul ht' hw hp.le (by positivity)) (order j)).trans
  rw [←sq,←pow_mul,magnify,Nat.cast_pow,←pow_mul]
  apply pow_le_pow_right₀ ht0
  have h : (2:ℕ)^(39-j) ≤ 2^39 := Nat.pow_le_pow_right (by decide) (by omega)
  unfold order depth
  omega

lemma constants_small (C : ℝ) (hc : 0 < C) :
    ∀ᶠ t : ℕ in atTop, ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧
      C^order j ≤ (magnify t:ℝ) := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ i ∈ range depth,
      (constant (order i)+C^order i)))] with t h
  intro j hj
  have ha (k) : 0 < constant (order k) := Real.exp_pos _
  have hh : constant (order j) + C^order j ≤ (magnify t:ℝ) :=
    le_trans (single_le_sum (f := fun i => constant (order i)+C^order i)
      (fun i _ => add_nonneg (ha i).le (by positivity)) hj)
      (h.trans (by exact_mod_cast magnify_ge t))
  constructor <;> linarith [ha j,pow_pos hc (order j)]

lemma rare_arith {r c d : ℝ} (hr : 1 ≤ r) (hc : c ≤ r) (hd : d ≤ r) :
    r^2020*c/r^384 + d*r^1632 ≤ 2*r^1637 := by
  have hr0 : 0 < r := by linarith
  rw [two_mul]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),←pow_add]
    change r^2020*c ≤ r^2021
    rw [show r^2021 = r^2020*r by rw [←pow_succ]]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  · apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ r^1632)).trans
    rw [←pow_succ']
    exact pow_le_pow_right₀ hr (by decide)

def badPiece (t j : ℕ) (v : Finset ℕ) :=
  (range (magnify t ^ 2020)).filter fun n =>
    1/(320*penalty (t^400)) ≤ |∑ q ∈ piece t j v, coeffMean n q|

set_option exponentiation.threshold 5000 in
theorem rare_piece {t j : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (ht : 320 ≤ t) (hw : penalty (t^400) ≤ t)
    (hj : j ∈ range depth) (hc : constant (order j) ≤ (magnify t:ℝ) ∧ C^order j ≤ (magnify t:ℝ)) (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) :
    (badPiece t j v).card ≤ 2*magnify t^1641 := by
  have ht0 : 0 < t := by omega
  have hb : 0 < level t j := by unfold level; positivity
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  have hv : piece t j v ⊆ Icc (level t j) (level t (j+1)) :=
    fun q h => Ioc_subset_Icc_self (mem_inter.mp h).2
  have hh := rare hC hE hb hv (fun q h => hn q (mem_inter.mp h).1) (order_even j) (show badPiece t j v ⊆ range (magnify t^2020)
    from filter_subset ..) (by positivity : 0 ≤ 1/(320*penalty (t^400)))
    (fun n h => (mem_filter.mp h).2)
  have hr : (1:ℝ) ≤ magnify t := by exact_mod_cast ht0.trans_le (magnify_ge t)
  rw [main_scale (mem_range.mp hj),edge_scale (mem_range.mp hj),Nat.cast_pow,
    div_pow,one_pow,mul_one_div] at hh
  have ha := (div_le_iff₀ (by positivity)).mp (hh.trans (rare_arith hr hc.1 hc.2))
  have hh' := ha.trans (mul_le_mul_of_nonneg_left (cost_power (j := j) ht hw) (by positivity))
  rw [mul_assoc,←pow_add] at hh'
  exact_mod_cast hh'

def noisy (t : ℕ) (v : Finset ℕ) := (range depth).biUnion (fun j => badPiece t j v)

theorem rare_all {t : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (ht : 320 ≤ t) (hw : penalty (t^400) ≤ t)
    (hc : ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧ C^order j ≤ (magnify t:ℝ)) (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) :
    (noisy t v).card ≤ 80*magnify t^1641 := by
  have hh := sum_le_sum (s := range depth) fun j hj => rare_piece hC hE ht hw hj (hc j hj) v hn
  rw [sum_const,smul_eq_mul,card_range,←mul_assoc,show depth*2=80 by decide] at hh
  exact card_biUnion_le.trans hh

end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter
open A270706.Moment (depth magnify magnify_ge level level_top level_base order order_id order_even
  piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

def tiny : ℝ := 1/((2:ℝ)^depth*500000)

lemma tiny_pos : 0 < tiny := by unfold tiny;positivity

lemma discr_size {n r : ℕ} (hr : 12000 ≤ r) (hn : n < r^2020) :
    discr n ≤ r^4041 := by
  have hm := Nat.le_self_pow (by decide : 2020 ≠ 0) r
  have ha : 8*n+1 ≤ 9*r^2020 := by omega
  have hb : 64*(8*n+1)+27 ≤ 603*r^2020 := by omega
  unfold discr
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 ha) hb).trans
  rw [show 2*(9*r^2020)*(603*r^2020) = 10854*(r^2020*r^2020) by ring,
    ←pow_add,show 2020+2020=4040 by decide,pow_succ' r 4040]
  exact Nat.mul_le_mul_right _ (by omega)

lemma tiny_est (T : ℕ) :
    ((magnify (T^100):ℝ)^5000)^tiny = T := by
  rw [magnify,Nat.cast_pow,Nat.cast_pow,←pow_mul,←pow_mul,←Real.rpow_natCast_mul (by positivity),
    show ((100*(2^depth*5000):ℕ):ℝ)*tiny = 1 by unfold tiny;push_cast;field_simp;ring,
    Real.rpow_one]

lemma thin_est {T n : ℕ} (ht : 12000 ≤ T) (hn : n < magnify (T^100)^2020) :
    ((discr n:ℝ)^tiny)*((magnify (T^100)^400:ℕ):ℝ)^tiny ≤ T := by
  have hr : 12000 ≤ magnify (T^100) :=
    ht.trans ((Nat.le_self_pow (by decide) _).trans (magnify_ge _))
  have hr' : (1:ℝ) ≤ magnify (T^100) := by
    exact_mod_cast (show 1 ≤ magnify (T^100) by omega)
  rw [←Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),Nat.cast_pow]
  apply le_trans _ (tiny_est T).le
  apply Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _ tiny_pos.le
  apply (mul_le_mul_of_nonneg_right (show (discr n:ℝ) ≤ (magnify (T^100):ℝ)^4041 by
    exact_mod_cast discr_size hr hn) (pow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ (magnify (T^100):ℝ)^400)).trans
  rw [←pow_add]
  exact pow_le_pow_right₀ hr' (by decide)

lemma tiny_B (T : ℕ) : (((T^100)^400:ℕ):ℝ)^(1/4000:ℝ) = (T:ℝ)^10 := by
  rw [Nat.cast_pow,Nat.cast_pow,←pow_mul,←Real.rpow_natCast_mul (by positivity),
    show ((100*400:ℕ):ℝ)*(1/4000:ℝ) = ↑(10:ℕ) by norm_num, Real.rpow_natCast]

lemma lower_penalty :
    ∀ᶠ T : ℕ in atTop, penalty ((T^100)^400) ≤ T := by
  filter_upwards [scaled_log (38403*400*100) degree] with T h
  rw [penalty,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,←mul_assoc,←mul_assoc]
  exact h

lemma thin_uniform :
    ∀ᶠ T : ℕ in atTop, ∀ n < magnify (T^100)^2020,
      ∀ v ⊆ Icc ((T^100)^400) (magnify (T^100)^400), (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty ((T^100)^400)) := by
  obtain ⟨A,hA,ha⟩ := thin_bound tiny_pos
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lower_penalty,ht.eventually (eventually_ge_atTop (8*A)),
    eventually_ge_atTop 12000] with T hp hT ht'
  have ht0 : 0 < T := by omega
  have ht1 : (1:ℝ) ≤ T := by exact_mod_cast ht0
  have hb : 2 ≤ (T^100)^400 :=
    le_trans (by omega : 2 ≤ T) ((Nat.le_self_pow (by decide) _).trans
      (Nat.le_self_pow (by decide) _))
  have hpos := penalty_pos hb
  intro n hn v hv hh
  have hr : 0 < magnify (T^100) := (pow_pos ht0 _).trans_le (magnify_ge _)
  have h := ha n ((T^100)^400) _ (by omega) (pow_pos hr 400) v hv hh
  rw [tiny_B,mul_assoc A] at h
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (T:ℝ)^10)
  rw [mul_right_comm,one_mul]
  apply (mul_le_mul (h.trans (mul_le_mul_of_nonneg_left (thin_est ht' hn) hA.le))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 8)) (by positivity)
    (by positivity)).trans
  rw [show A*T*(8*T) = 8*A*(T:ℝ)^2 by ring]
  apply (mul_le_mul_of_nonneg_right hT (sq_nonneg _)).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ ht1 (by decide)
end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter
open A270706.Moment (depth magnify magnify_ge level level_top level_base order order_id order_even
  piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

lemma support_lt {t : ℕ} (ht : 0 < t) :
    (t^400)^rangePower ≤ magnify t^400 := by
  rw [magnify,←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right ht (by decide)

lemma quiet_sum {t n : ℕ} (ht : 320 ≤ t) (hn : n < magnify t^2020)
    {v : Finset ℕ} (hv : v ⊆ Ioc (t^400) (magnify t^400)) (hs : n ∉ noisy t v) :
    |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400)) := by
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hp := penalty_pos hb
  have h (j : ℕ) (hj : j ∈ range depth) :
      |∑ q ∈ piece t j v, coeffMean n q| ≤ 1/(320*penalty (t^400)) :=
    le_of_not_gt fun he => hs (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_range.mpr hn,he.le⟩⟩)
  exact (partition_abs (by omega) hv h).trans_eq (by field_simp; ring)

def steady (r : ℕ) := ∃ s : Finset ℕ, s.card ≤ 80*r^1641 ∧
  ∀ n < r^2020, n ∉ s → 1/(4*(r:ℝ)) ≤ ∑ q ∈ Icc 1 (r^400), coeffMean n q

lemma combine {P r a b c : ℝ} (hp : 0 < P) (hr : P ≤ r)
    (ha : 1 ≤ 2*a*P) (hb : |b| ≤ 1/(8*P)) (hc : |c| ≤ 1/(8*P)) :
    1/(4*r) ≤ a + (b+c) := by
  have hi : 1/(4*r) ≤ 1/(4*P) := one_div_le_one_div_of_le (by positivity) (by linarith)
  apply hi.trans
  have h1 : 1/(2*P) ≤ a := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith [(abs_le.mp hb).1,(abs_le.mp hc).1,
    show 1/(2*P)=2*(1/(4*P)) by ring,show 1/(4*P)=2*(1/(8*P)) by ring]

theorem regular {t : ℕ} {C : ℝ} (hC : 0 < C) (hE : edgeBound C) (ht : 320 ≤ t)
    (hw : penalty (t^400) ≤ t)
    (hc : ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧ C^order j ≤ (magnify t:ℝ))
    (ha : ∀ n < magnify t^2020, ∀ v ⊆ Icc (t^400) (magnify t^400), (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400))) :
    steady (magnify t) := by
  classical
  have ht0 : 0 < t := by omega
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hp := penalty_pos hb
  obtain ⟨u,hu,hu',hu''⟩ := uniform_major hb
  let S := Icc 1 (magnify t^400)
  have hs : u ⊆ S := hu'.trans (Icc_subset_Icc le_rfl (support_lt ht0))
  let v := (S \ u).filter fun q => ¬thin q
  let w := (S \ u).filter thin
  have hsu : S \ u ⊆ Ioc (t^400) (magnify t^400) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun he => h2 (hu (mem_Icc.mpr ⟨(mem_Icc.mp h1).1,he⟩)),
      (mem_Icc.mp h1).2⟩
  refine ⟨noisy t v,rare_all hC hE ht hw hc v (fun _ h => (mem_filter.mp h).2),?_⟩
  intro n hn hs'
  have hv := quiet_sum ht hn (v := v) ((filter_subset ..).trans hsu) hs'
  have hw' := ha n hn w ((filter_subset ..).trans (hsu.trans Ioc_subset_Icc_self))
    (fun _ h => (mem_filter.mp h).2)
  have he : ∑ q ∈ S, coeffMean n q = (∑ q ∈ u, coeffMean n q) +
      ((∑ q ∈ w, coeffMean n q) + ∑ q ∈ v, coeffMean n q) := by
    rw [add_comm]
    exact ((congrArg (· + ∑ q ∈ u, coeffMean n q)
      (sum_filter_add_sum_filter_not (S \ u) thin (coeffMean n))).trans (sum_sdiff hs)).symm
  rw [he]
  exact combine hp (hw.trans (by exact_mod_cast magnify_ge t)) (hu'' n) hw' hv

theorem steady_large :
    ∀ᶠ T : ℕ in atTop, steady (magnify (T^100)) := by
  obtain ⟨C,hC,hE⟩ := edge_exists
  have ht : Tendsto (fun T : ℕ => T^100) atTop atTop :=
    tendsto_pow_atTop (by decide)
  filter_upwards [thin_uniform, ht.eventually (constants_small C hC),
      ht.eventually small_penalty,ht.eventually (eventually_ge_atTop 320)] with T ha hc hw ht'
  exact regular hC hE ht' hw hc ha
end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter Smooth
noncomputable section
set_option exponentiation.threshold 5000

lemma G_le {X : ℕ} (h : 1 ≤ X) : G (X+1) ≤ 128*X^4 := by
  unfold G
  calc
    _ ≤ 4*(2*X)^3*(4*X) := by gcongr <;> omega
    _ = _ := by ring

lemma below {r : ℕ} (hr : 12000 ≤ r) : 128*(r^405)^4 ≤ r^1630 := by
  have hr' : 0 < r := by omega
  rw [←pow_mul,show 1630 = 10 + 405*4 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (le_trans (by omega : 128 ≤ r) (Nat.le_self_pow (by decide) _))

def boundD (m : ℕ) := Nat.sqrt (3*m/2)

lemma boundD_sq {m : ℕ} (hm : 12000 ≤ m) :
    4*m ≤ 3*(boundD m)^2 ∧ 2*(boundD m)^2 ≤ 3*m := by
  have h1 : (boundD m)^2 ≤ 3*m/2 := by rw [sq];exact Nat.sqrt_le _
  have h2 : 3*m/2 < (boundD m+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have h3 : 40 ≤ boundD m := by by_contra! h; nlinarith [Nat.mod_add_div (3*m) 2, Nat.mod_lt (3*m) (by decide : 0<2)]
  constructor
  · have h : 3*m < 2*(boundD m+1)^2 := by omega
    nlinarith [sq_nonneg (boundD m-20:ℤ),Nat.mul_le_mul_left (boundD m) h3]
  · omega

lemma setup {m r : ℕ} (hr : 12000 ≤ r) (hm : r^1630 ≤ m) :
    r^405 ≤ boundD m ∧ (boundD m)^2 ≤ 2*m ∧
    ∀ n, 3*m ≤ 4*n → n < m → window n (r^405) (boundD m) ∧ 3*(r^405)^4 ≤ n := by
  have hm0 := hr.trans ((Nat.le_self_pow (by decide : 1630 ≠ 0) r).trans hm)
  obtain ⟨hl,hu⟩ := boundD_sq hm0
  have hD : 0 < boundD m := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hl;omega
  have hx := (below hr).trans hm
  have h1 : 1 ≤ r^405 := pow_pos (show 0 < r by omega) 405
  have h2 := (G_le h1).trans hx
  have h3 : (r^405)^2 ≤ (r^405)^4 := Nat.pow_le_pow_right h1 (by decide)
  refine ⟨?_,by omega,?_⟩
  · nlinarith
  intro n hn hn'
  exact ⟨⟨hD,by omega,by omega⟩,by omega⟩

lemma tau_small :
    ∀ᶠ r : ℕ in atTop, (tauMax (r^405):ℝ) ≤ r := by
  obtain ⟨C,hC,hc⟩ := divisor_growth (by norm_num : (0:ℝ)<1/3260)
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (C^2)),eventually_ge_atTop 12000]
    with r hr hr'
  have hpos : 0 < r := by omega
  have hs : C ≤ (r:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hr
  suffices tauMax (r^405) ≤ r by exact_mod_cast this
  rw [tauMax,Finset.sup_le_iff]
  intro i hi
  by_cases h0 : i = 0
  · simp [h0]
  have hh : i ≤ r^1630 :=
    (Nat.le_of_lt_succ (mem_range.mp hi)).trans ((G_mono (Nat.le_succ _)).trans
      ((G_le (pow_pos hpos 405)).trans (below hr')))
  rw [← Nat.cast_le (α := ℝ)]
  apply (hc i (by omega)).trans
  have ha : (i:ℝ) ≤ (r:ℝ)^1630 := by exact_mod_cast hh
  apply (mul_le_mul hs (Real.rpow_le_rpow (by positivity) ha (by norm_num :
    (0:ℝ) ≤ 1/3260)) (by positivity) (by positivity)).trans
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_add (by positivity),
    show (1/2:ℝ)+↑(1630:ℕ)*(1/3260)=1 by norm_num,Real.rpow_one]

end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter Smooth
noncomputable section
set_option exponentiation.threshold 5000

lemma gain_eval {r d : ℝ} (hr : 12000 ≤ r) (hd : 0 < d)
    (hl : 1+log (6*d) ≤ r^6) {A : ℝ} (ha : A ≤ r) :
    960^2 * (4*(r^405*(1+log (6*d)+r^405*(A/r^400))) * (8*(6*d)^2)) * r^395 ≤
      2200000000*d^2*(r^403)^2 := by
  have h : 0 < r := by linarith
  have h1 : r^405*(A/r^400) ≤ r^6 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ r^400)) (by positivity))
    rw [←mul_div_assoc,div_le_iff₀ (by positivity),←pow_succ,←pow_add]
  calc
    _ ≤ 960^2 * (4*(r^405*(r^6+r^6)) * (8*(6*d)^2)) * r^395 := by gcongr
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

lemma lead_eval {r A P U V : ℝ} (hr : 12000 ≤ r)
    (ha : 1/2 ≤ A) (hp : P ≤ r) (hu : 1/(4*r) ≤ U) (hv : V ≤ r^402) :
    r^403 + (1+3*(V+1) + 3840*r^400*P) ≤ r^405*(A*U) := by
  have h : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hj : r^405*(1/2*(1/(4*r))) = r^404/8 := by
    field_simp
    ring
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hu (by positivity) (by linarith)) (by positivity))
  rw [hj, pow_succ r 403]
  have h1 := one_le_pow₀ (n := 403) h
  have h2 := pow_le_pow_right₀ h (by decide : 402 ≤ 403)
  have h3 : r^400*P ≤ r^403 :=
    (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ r^400)).trans
      (by rw [←pow_succ]; exact pow_le_pow_right₀ h (by decide))
  have h4 : r^402*12000 ≤ r^402*r := mul_le_mul_of_nonneg_left hr (by positivity)
  have h5 : r^400*P*12000 ≤ r^403 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ r^400)) (by norm_num : (0:ℝ) ≤ 12000)).trans
    rw [←pow_succ]
    apply (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ r^401)).trans
    rw [←pow_succ]
    exact h2
  linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ r^403)]

lemma log_eval {r D : ℕ} (hr : 12000 ≤ r) (hd : 0 < D) (h : D^2 ≤ 2*r^2020) :
    1+log (6*D:ℝ) ≤ (r:ℝ)^6 := by
  have hr' : 12000 ≤ (r:ℝ) := by exact_mod_cast hr
  have ht : 6*D ≤ r^2021 := by
    rw [pow_succ]
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) D
    nlinarith [Nat.mul_le_mul_left (r^2020) hr]
  have hu := log_le_log (by positivity : (0:ℝ) < 6*D)
    (show (6:ℝ)*D ≤ (r:ℝ)^2021 by exact_mod_cast ht)
  rw [Real.log_pow] at hu
  have hr1 : (1:ℝ) ≤ r := by linarith
  have hv := pow_le_pow_right₀ hr1 (by decide : 2 ≤ 6)
  push_cast at hu
  nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < r by linarith)]


def mainstream (r n : ℕ) : Prop := 1/(4*(r:ℝ)) ≤ ∑ q ∈ Icc 1 (r^400), coeffMean n q

theorem zone {E : Finset ℕ} {r m : ℕ} (hr : 12000 ≤ r)
    (ht : (tauMax (r^405):ℝ) ≤ r) (hw : penalty (r^400) ≤ r)
    (hm : r^1630 ≤ m) (hm' : m ≤ r^2020)
    (hw' : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) (hf : ∀ n ∈ E, ¬DoubleRep n)
    (he : ∀ n ∈ E, mainstream r n) :
    E.card*r^395 ≤ 4400000000*m := by
  let D := boundD m
  have hr0 : 0 < r := by omega
  have hr1 : 12000 ≤ (r:ℝ) := by exact_mod_cast hr
  obtain ⟨hx,hD,ha⟩ := setup hr hm
  have hd : 0 < D := (pow_pos hr0 _).trans_le hx
  have hD' : D^2 ≤ 2*r^2020 := hD.trans (by omega)
  have hh (n) (hn : n ∈ E) := ha n (hw' n hn).1 (hw' n hn).2
  have h1 : 10*(r^3)^6 ≤ r^405 := by
    rw [←pow_mul]
    apply (Nat.mul_le_mul_right _ (show 10 ≤ r by omega)).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hr0 (by decide)
  have hk : 2 ≤ r^400 := (show 2 ≤ r by omega).trans (Nat.le_self_pow (by decide) _)
  have hb := weight_interval hd
  have hl (n) (hn : n ∈ E) :
      (r:ℝ)^403 + debit (r^405) (r^3) (r^400) ≤
        (r^405:ℕ)*lead D (Icc 1 (r^400)) n := by
    have hv : ((r^405/r^3:ℕ):ℝ) ≤ (r:ℝ)^402 := by
      have e : r^405/r^3 = r^402 := by
        rw [show 405 = 402+3 by decide,pow_add,Nat.mul_div_cancel _ (by positivity)]
      rw [e,Nat.cast_pow]
    rw [debit,Smooth.loss,lead,Nat.cast_pow,Nat.cast_pow]
    exact lead_eval hr1 hb.1 hw (he n hn) hv
  have hi := exceptional (D := D) (E := E) (fun n hn => (hh n hn).1)
    (fun n hn => (hh n hn).2) h1 (by positivity) hx (pow_pos hr0 _)
    (Subset.refl (Icc 1 (r^400))) (Subset.refl _) hk
    ((Nat.pow_le_pow_right hr0 (by decide : 400 ≤ 405)).trans hx)
    hf (by positivity : 0 < (r:ℝ)^403) hl
  have hj := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (r:ℝ)^395)
  rw [cost,Smooth.budget,Nat.cast_pow,Nat.cast_pow] at hj
  have hk' := hj.trans (gain_eval hr1 (by positivity) (log_eval hr hd hD') ht)
  rw [mul_right_comm (E.card:ℝ)] at hk'
  have hr' : (E.card:ℝ) * r^395 ≤ 2200000000*(D:ℝ)^2 :=
    le_of_mul_le_mul_right hk' (by positivity)
  have hb' : E.card*r^395 ≤ 2200000000*D^2 := by exact_mod_cast hr'
  change D^2 ≤ 2*m at hD
  omega

end
end A270706.Fine

namespace A270706.Fine
open Finset Real Filter Smooth
noncomputable section
set_option exponentiation.threshold 5000

theorem cover {r m : ℕ} (hr : 12000 ≤ r)
    (ht : (tauMax (r^405):ℝ) ≤ r) (hw : penalty (r^400) ≤ r)
    (hm : m ≤ r^2020) (E : Finset ℕ) (he' : E ⊆ range m)
    (hf : ∀ n ∈ E, ¬DoubleRep n) (he : ∀ n ∈ E, mainstream r n) :
    E.card*r^395 ≤ r^1630*r^395 + 22000000000*m := by
  induction m using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases h : m < r^1630
    · apply le_trans _ (Nat.le_add_right ..)
      have hs := card_le_card he'
      rw [card_range] at hs
      exact Nat.mul_le_mul_right _ (hs.trans h.le)
    have hm0 : 12000 ≤ m := hr.trans ((Nat.le_self_pow (by decide : 1630 ≠ 0) _).trans
      (le_of_not_gt h))
    let u := (3*m+3)/4
    have hu : u < m := by unfold u;omega
    let S := E.filter fun n => n < u
    have hh : S ⊆ E := filter_subset ..
    have hs : S ⊆ range u := fun n hn => mem_range.mpr (mem_filter.mp hn).2
    have h1 := ih u hu (hu.le.trans hm) S hs (fun n hn => hf n (hh hn)) (fun n hn => he n (hh hn))
    have hz : ∀ n ∈ E \ S, 3*m ≤ 4*n ∧ n < m := by
      intro n hn
      obtain ⟨hn,hs⟩ := mem_sdiff.mp hn
      obtain hj := mem_range.mp (he' hn)
      have : ¬ n < u := fun hlt => hs (mem_filter.mpr ⟨hn,hlt⟩)
      unfold u at this
      omega
    have h2 := zone hr ht hw (le_of_not_gt h) hm hz
      (fun n hn => hf n (mem_sdiff.mp hn).1) (fun n hn => he n (mem_sdiff.mp hn).1)
    rw [←card_sdiff_add_card_eq_card hh,add_mul]
    have : 5*u ≤ 4*m := by unfold u;omega
    omega

theorem coarse_count {r : ℕ} (hr : 12000 ≤ r) (ht : (tauMax (r^405):ℝ) ≤ r)
    (hw : penalty (r^400) ≤ r) (hc : steady r)
    (E : Finset ℕ) (he : E ⊆ range (r^2020)) (hf : ∀ n ∈ E, ¬DoubleRep n) :
    E.card ≤ 22000000081*r^1641 := by
  obtain ⟨s,hs,ha⟩ := hc
  have h := cover hr ht hw le_rfl (E \ s) (sdiff_subset.trans he)
    (fun n hn => hf n (mem_sdiff.mp hn).1) (fun n hn =>
      ha n (mem_range.mp (he (mem_sdiff.mp hn).1)) (mem_sdiff.mp hn).2)
  have hr0 : 0 < r := by omega
  have hs' : (E \ s).card ≤ 22000000001*r^1641 := by
    apply le_of_mul_le_mul_right _ (pow_pos hr0 395)
    rw [mul_assoc,←pow_add]
    apply h.trans
    rw [←pow_add]
    have h1 := Nat.pow_le_pow_right hr0 (by decide : 1630+395 ≤ 1641+395)
    have h2 := Nat.pow_le_pow_right hr0 (by decide : 2020 ≤ 1641+395)
    omega
  have ht' := card_le_card (inter_subset_right (s₁ := E) (s₂ := s))
  have hc' := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := E) (s₂ := s))
  rw [show E \ (E ∩ s) = E \ s by ext; simp] at hc'
  omega

open A270706.Moment (magnify magnify_ge depth)

lemma scale_atTop : Tendsto (fun T : ℕ => magnify (T^100)) atTop atTop :=
  tendsto_atTop_mono (fun T => (Nat.le_self_pow (by decide : 100 ≠ 0) T).trans (magnify_ge _))
    tendsto_id

lemma scaled_count :
    ∀ᶠ T : ℕ in atTop, ∀ E : Finset ℕ, E ⊆ range (magnify (T^100)^2020) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card ≤ 22000000081*magnify (T^100)^1641 := by
  filter_upwards [steady_large,scale_atTop.eventually tau_small,scale_atTop.eventually small_penalty,
    scale_atTop.eventually (eventually_ge_atTop 12000)] with T h1 h2 h3 h4
  exact coarse_count h4 h2 h3 h1


lemma round_count {N r c e : ℕ} (hr : 1 ≤ r) (hN : r^2020 ≤ c*N)
    (he : e ≤ 22000000081*r^1641) :
    e^16 ≤ (22000000081^16*c^13)*N^13 := by
  apply (Nat.pow_le_pow_left he 16).trans
  rw [mul_pow,mul_assoc,←mul_pow c N,←pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left hN 13)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hr (by decide)

lemma scale_id (T : ℕ) :
    magnify (T^100)^2020 = T^((100*2^depth*2020-1)+1) := by
  rw [Nat.sub_add_cancel (by decide : 1 ≤ 100*2^depth*2020),pow_mul,pow_mul,magnify]

theorem thirteen_sixteenths :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^16 ≤ C*N^13 := by
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (scaled_count.and (eventually_ge_atTop 1))
  let k := 100*2^depth*2020-1
  let c := t₀^(k+1)+2^(k+1)*8
  refine ⟨22000000081^16*c^13,fun N hN E he hf => ?_⟩
  obtain ⟨t,ht₀,hlo,hhi⟩ := upper_root (k := k) (ht t₀ le_rfl).2 hN
  have hr : 1 ≤ magnify (t^100) := (ht t ht₀).2.trans
    ((Nat.le_self_pow (by decide) _).trans (magnify_ge _))
  have hh : magnify (t^100)^2020 ≤ c*N := (scale_id t).le.trans hhi
  apply round_count hr hh
  exact (ht t ht₀).1 E (fun n hn => mem_range.mpr
    ((show n < 8*N+1 by have := he n hn;omega).trans_le (hlo.trans (scale_id t).ge))) hf

end
end A270706.Fine

namespace A270706.Compact
open Pack (Qm Qp Ys Zs Idx val triple triple_rep triple_inj)
def R : ℕ := 512
def enc (f : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => enc f i k + (enc f (i+2^k) k <<< (9*(f (i+2^k)-f i)))
def ones (n : ℕ) := ((1 <<< (9*n))-1)/(R-1)
def spread (P : ℕ) :=
  let a := P >>> 1
  let b := a ||| a >>> 1
  let c := b ||| b >>> 2
  c ||| c >>> 4
def mask (H : ℕ) := ((1 <<< (36*H))-1)/68719476735*511
def col (P H : ℕ) := (P &&& mask H) % 68719476735
def audit (P H : ℕ) :=
  col P H + col (P >>> 9) H + col (P >>> 18) H + col (P >>> 27) H
def check (P N lo : ℕ) :=
  (((spread P ||| ((1 <<< (9*lo))-1)) &&& ones N) == ones N)

open Finset
noncomputable section
def dig (P n : ℕ) := P / R^n % R
def mass : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s+1, P => P%R + mass s (P/R)

lemma dig_zero (P : ℕ) : dig P 0 = P%R := by simp [dig]
lemma dig_step (P n : ℕ) : dig P (n+1) = dig (P/R) n := by
  rw [dig,dig,pow_succ',Nat.div_div_eq_div_mul]

lemma inc_bound (s P k : ℕ) : mass s (P + R^k) ≤ mass s P + 1 := by
  induction s generalizing k P with
  | zero => simp [mass]
  | succ s ih =>
    rw [mass,mass]
    cases k with
    | zero =>
      rw [pow_zero]
      have h := ih (P/R) 0
      rw [pow_zero] at h
      unfold R at *
      by_cases hc : (P+1)/512 = P/512
      · rw [hc]; omega
      · rw [show (P+1)/512 = P/512+1 by omega]; omega
    | succ k =>
      rw [pow_succ',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < R)]
      have := ih (P/R) k
      omega



lemma inc_exact (s P k : ℕ) (he : mass s P + 1 ≤ mass s (P+R^k)) (n : ℕ) :
    dig (P+R^k) n = dig P n + if k = n then 1 else 0 := by
  induction s generalizing k P n with
  | zero => simp [mass] at he
  | succ s ih =>
    rw [mass,mass] at he
    cases k with
    | zero =>
      rw [pow_zero] at he ⊢
      have h := inc_bound s (P/R) 0
      rw [pow_zero] at h
      have hc : (P+1)/R = P/R := by
        unfold R at *
        by_contra hn
        rw [show (P+1)/512 = P/512+1 by omega] at he
        omega
      cases n with
      | zero =>
        rw [dig_zero,dig_zero,if_pos rfl]
        unfold R at *
        omega
      | succ n => simp only [dig_step,hc,Nat.zero_ne_add_one,if_false,add_zero]
    | succ k =>
      rw [pow_succ',Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < R)] at he
      cases n with
      | zero => simp [dig_zero,pow_succ']
      | succ n =>
        rw [dig_step,dig_step,pow_succ',Nat.add_mul_div_left _ _ (by decide : 0 < R),
          ih _ _ (by omega)]
        simp

lemma mass_zero (s : ℕ) : mass s 0 = 0 := by
  induction s <;> simp_all [mass]

lemma mass_le (s : ℕ) (S : Finset Idx) : mass s (∑ t ∈ S, R^val t) ≤ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [mass_zero]
  | @insert a S ha ih =>
    rw [sum_insert ha,add_comm,card_insert_of_notMem ha]
    exact (inc_bound s _ _).trans (Nat.add_le_add_right ih _)

lemma mass_exact (s : ℕ) (S : Finset Idx)
    (h : S.card ≤ mass s (∑ t ∈ S, R^val t)) (n : ℕ) :
    dig (∑ t ∈ S, R^val t) n = (S.filter fun t => Pack.val t = n).card := by
  induction S using Finset.induction_on with
  | empty => simp [dig]
  | @insert a S ha ih =>
    rw [sum_insert ha,add_comm,card_insert_of_notMem ha] at h
    have := inc_bound s (∑ t ∈ S, R^val t) (val a)
    have := mass_le s S
    rw [sum_insert ha,add_comm,inc_exact s _ _ (by omega),ih (by omega),filter_insert]
    split
    · rw [card_insert_of_notMem (by simp [ha])]
    · simp


lemma mask_step (H : ℕ) : mask (H+1) = 2^36 * mask H + 511 := by
  have hg : ∀ n : ℕ, ∃ k : ℕ, 2^(36*n) = k*68719476735+1 := by
    intro n
    induction n with
    | zero => exact ⟨0,by decide⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨2^36*k+1,?_⟩
      rw [mul_add,mul_one,pow_add,hk]
      ring
  obtain ⟨k,hk⟩ := hg H
  have hl : 2^(36*(H+1)) = (2^36*k+1)*68719476735+1 := by
    rw [mul_add,mul_one,pow_add,hk]
    ring
  simp only [mask,Nat.shiftLeft_eq,one_mul,hl,hk,Nat.add_sub_cancel,Nat.mul_div_cancel _
    (by decide : 0 < 68719476735)]
  ring



lemma masked (H P : ℕ) :
    (P &&& mask (H+1)) = 2^36 * ((P / 2^36) &&& mask H) + P % R := by
  rw [mask_step]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, Nat.testBit_two_pow_mul_add _ (by decide : 511 < 2^36),
    Nat.testBit_two_pow_mul_add _ (show P % R < 2^36 from
      (Nat.mod_lt P (by decide : 0 < R)).trans (by decide))]
  by_cases hj : j < 36
  · rw [if_pos hj,if_pos hj,show 511 = 2^9-1 by decide,Nat.testBit_two_pow_sub_one,
      show R = 2^9 by decide,Nat.testBit_mod_two_pow,Bool.and_comm]
  · rw [if_neg hj,if_neg hj,Nat.testBit_land,←Nat.testBit_add,Nat.sub_add_cancel (by omega)]

lemma col_step (P H : ℕ) :
    col P (H+1) ≤ P % R + col (P / 2^36) H := by
  rw [col,masked,col]
  generalize ((P / 2^36) &&& mask H) = z
  rw [show 2^36*z + P%R = 68719476735*z + (z + P%R) by ring,
    add_comm (68719476735*z),Nat.add_mul_mod_self_left,add_comm z,
    ←Nat.add_mod_mod]
  exact Nat.mod_le _ _

lemma audit_mass (P H : ℕ) : audit P H ≤ mass (4*H) P := by
  induction H generalizing P with
  | zero => simp [audit,col,show mask 0 = 0 by decide,mass]
  | succ H ih =>
    rw [Nat.mul_succ]
    simp only [mass]
    unfold audit
    refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (col_step ..) (col_step ..))
      (col_step ..)) (col_step ..)).trans ?_
    specialize ih (P/2^36)
    simp only [audit,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,R] at ih ⊢
    norm_num at ih ⊢
    omega

lemma rp (d : ℕ) : 2^(9*d) = R^d := by rw [pow_mul]; rfl

lemma enc_eq {f : ℕ → ℕ} (hf : Monotone f) (k i : ℕ) :
    R^(f i) * enc f i k = ∑ j ∈ range (2^k), R^(f (i+j)) := by
  induction k generalizing i with
  | zero => simp [enc]
  | succ k ih =>
    rw [enc,Nat.shiftLeft_eq,rp,mul_add,ih,mul_comm (enc ..),←mul_assoc,←pow_add,
      Nat.add_sub_of_le (hf (Nat.le_add_right ..)),ih,pow_succ,mul_two,sum_range_add]
    simp only [add_assoc]

lemma enc_base {f : ℕ → ℕ} (hf : Monotone f) (k : ℕ) :
    (enc f 0 k <<< (9*f 0)) = ∑ j ∈ range (2^k), R^(f j) := by
  rw [Nat.shiftLeft_eq,rp,mul_comm,enc_eq hf]
  simp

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



lemma ones_bit {n N : ℕ} (hn : n < N) : (ones N).testBit (9*n) = true := by
  obtain ⟨c,hc⟩ := ones_parts hn
  have hs : ones n < R^n := by
    have := ones_eq n
    unfold R at *
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, rp,hc,pow_succ,add_assoc,mul_assoc,
    ←mul_one_add,Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < R) _),
    Nat.div_eq_of_lt hs]
  unfold R
  simp <;> omega
lemma detect (P n : ℕ) (h : (spread P).testBit (9*n) = true) : 1 < dig P n := by
  by_contra! hn
  have he (k : ℕ) (hk : 1 ≤ k) (hl : k < 9) : P.testBit (k+9*n) = false := by
    have ht : (dig P n).testBit k = false := Nat.testBit_lt_two_pow
      (lt_of_le_of_lt hn (Nat.one_lt_two_pow (by omega)))
    rw [Nat.testBit_add,rp]
    rw [dig,show R = 2^9 by decide,Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and] at ht
    exact ht
  simp only [spread,Nat.testBit_lor,Nat.testBit_shiftRight,←add_assoc] at h
  simp [he 1,he 2,he 3,he 4,he 5,he 6,he 7,he 8] at h


lemma sound {S : Finset Idx} {P N n lo H : ℕ}
    (he : P = ∑ t ∈ S, R^Pack.val t) (ha : S.card ≤ audit P H)
    (hc : check P N lo = true) (hlo : lo ≤ n) (hhi : n < N) : DoubleRep n := by
  unfold check at hc
  have h := congrArg (fun x : ℕ => x.testBit (9*n)) (eq_of_beq hc)
  have hh : ¬(9*n < 9*lo) := by omega
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow_sub_one,decide_eq_false hh,ones_bit hhi,
    Bool.and_true,Bool.or_false] at h
  have hh' := detect P n h
  have hm := ha.trans (audit_mass ..)
  rw [he] at hm hh'
  rw [mass_exact _ S hm] at hh'
  obtain ⟨a,b,ha,hb,hn⟩ := one_lt_card_iff.mp hh'
  exact ⟨triple a,triple b,(mem_filter.mp ha).2 ▸ triple_rep a,
    (mem_filter.mp hb).2 ▸ triple_rep b,triple_inj.ne hn⟩

def blocks (f : ℕ → ℕ) (i : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (enc f i k <<< (9*f i)) + blocks f (i+2^k) ks

def size : List ℕ → ℕ
  | [] => 0
  | k :: ks => 2^k + size ks

lemma blocks_eq {f : ℕ → ℕ} (hf : Monotone f) (ks : List ℕ) (i : ℕ) :
    blocks f i ks = ∑ j ∈ range (size ks), R^(f (i+j)) := by
  induction ks generalizing i with
  | nil => simp [size,blocks]
  | cons k ks ih =>
    rw [size,blocks,Nat.shiftLeft_eq,rp,mul_comm,enc_eq hf,ih,sum_range_add]
    simp only [add_assoc]

def product (a b : List ℕ) :=
  (blocks Qm 0 [5] + blocks Qp 0 [5]) * (blocks Ys 0 a * blocks Zs 0 b)
def grid (a b : List ℕ) : Finset Idx :=
  univ ×ˢ range (size [5]) ×ˢ range (size a) ×ˢ range (size b)
lemma product_eq (a b : List ℕ) : product a b = ∑ t ∈ grid a b, R^Pack.val t := by
  have h1 : Monotone Qm := by intro i j h; unfold Qm; gcongr
  have h2 : Monotone Qp := by intro i j h; unfold Qp; gcongr
  have h3 : Monotone Ys := by intro i j h; unfold Ys; gcongr
  have h4 : Monotone Zs := by intro i j h; unfold Zs; gcongr
  rw [product,blocks_eq h1,blocks_eq h2,blocks_eq h3,blocks_eq h4]
  unfold grid
  rw [sum_product,Fintype.sum_bool,add_mul,add_comm (_ * _)]
  simp only [sum_product,Pack.val,if_true,Bool.false_eq_true,if_false,pow_add,zero_add]
  simp_rw [←mul_sum]
  simp_rw [←sum_mul]

lemma grid_size (a b : List ℕ) : (grid a b).card = 2*(size [5]*(size a*size b)) := by
  simp only [grid,card_product,card_range,card_univ,Fintype.card_bool]

end
end A270706.Compact


namespace A270706
open OMA.S_oeis_a270706
namespace Compact

def ys : List ℕ := [12,11,9]
def zs : List ℕ := [13,11,10,9]

set_option maxHeartbeats 20000000

lemma verify : audit (product ys zs) 28600000 = 5016387584 := by decide +kernel
lemma cover : check (product ys zs) 67108864 8388608 = true := by decide +kernel
theorem extended {n : ℕ} (hn : 8388608 ≤ n) (hl : n < 67108864) : DoubleRep n := by
  apply sound (product_eq ys zs) _ cover hn hl (H := 28600000)
  rw [grid_size,verify]
  decide
end Compact

theorem finite26 {n : ℕ} (hn : 0 < n) (hl : n < 67108864) : Good n := by
  rcases lt_or_ge n 8388608 with h|h
  · exact finite_eight hn h
  · exact double_good (Compact.extended h hl)

theorem exact_tail26 :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) ↔
    ∀ n : ℕ, 67108864 ≤ n → 4 ≤ score n := by
  rw [exact_tail]
  constructor
  · exact fun h n hn => h n (by omega)
  intro h n hn
  rcases lt_or_ge n 67108864 with hlt|hlt
  · exact (score_four n).mpr (Compact.extended hn hlt)
  · exact h n hlt

end A270706

namespace A270706.Fourier
open Finset
open A270706.Moment (cycles avg)
noncomputable section

def base : Fr := ⟨1,0⟩
def pool (D : ℕ) := insert base (freqs 1 D)
@[simp] lemma zero_phase : phase 1 base = 0 := by simp [base,phase]
lemma outside (D : ℕ) : base ∉ freqs 1 D := by
  intro h
  exact (Nat.lt_irrefl 0) (freq_mem h).2.1.1

def band (D : ℕ) (f : ℕ → ℂ) := ∃ b : Fr → ℂ, ∀ n,
  f n = ∑ w ∈ pool D, b w * wave (phase 1 w * n)

lemma band_sum {α : Type*} {D : ℕ} (S : Finset α) (f : α → ℕ → ℂ)
    (h : ∀ i ∈ S, band D (f i)) :
    band D (fun n => ∑ i ∈ S, f i n) := by
  classical
  unfold band at h
  choose! b hb using h
  refine ⟨fun w => ∑ i ∈ S, b i w,fun n => ?_⟩
  simp only [sum_mul]
  rw [sum_comm (s := pool D)]
  exact sum_congr rfl fun i hi => hb i hi n

lemma mono_wave {D : ℕ} {w : Fr} (hw : w ∈ pool D) (c : ℂ) :
    band D (fun n => c * wave (phase 1 w * n)) := by
  refine ⟨fun v => if w = v then c else 0,fun n => ?_⟩
  simp [ite_mul,hw]

lemma reduce {D d a : ℕ} (hd : d ≤ D) (ha : a < d) :
    ∃ w ∈ pool D, phase 1 w = (a:ℝ)/d := by
  by_cases hz : a = 0
  · exact ⟨base,mem_insert_self ..,by simp [hz]⟩
  have hh : (⟨d,a⟩ : Fr) ∈ raw 1 D :=
    raw_mem.mpr ⟨⟨⟨by omega,hd⟩,Nat.coprime_one_right _⟩,by omega,ha⟩
  obtain ⟨⟨⟨q,b⟩,u⟩,hu,e⟩ := expand_surjective _ hh
  obtain ⟨_,⟨⟨_,hb⟩,_⟩,⟨hu0,_⟩,_⟩ := reduced_mem.mp hu
  have hd' : u*q = d := congrArg Sigma.fst e
  have ha' : u*b = a := congrArg (fun w : Fr => w.2) e
  refine ⟨⟨q,b⟩,mem_insert_of_mem (mem_sigma.mp hu).1,?_⟩
  simp only [phase,one_mul,Nat.mod_eq_of_lt hb,←ha',←hd',Nat.cast_mul]
  exact (mul_div_mul_left _ _ (by positivity : (u:ℝ) ≠ 0)).symm


lemma residue {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) (j : ℕ) (c : ℂ) :
    band D (fun n => if n ≡ j [MOD q] then c else 0) := by
  have he : (fun n => if n ≡ j [MOD q] then c else (0:ℂ)) =
      fun n : ℕ => ∑ i ∈ range q, c / (q:ℂ) * wave (i * (((n:ℤ)-j:ℤ):ℝ) / q) := by
    funext n
    simp_rw [mul_div_assoc (↑_ : ℝ)]
    rw [←mul_sum,wave_sum hq]
    have h : ((q:ℤ) ∣ ((n:ℤ)-j)) ↔ n ≡ j [MOD q] :=
      Int.modEq_iff_dvd.symm.trans (Int.natCast_modEq_iff.trans Nat.ModEq.comm)
    simp only [h]
    split <;> simp [hq.ne']
  rw [he]
  apply band_sum (range q) (fun (i n : ℕ) => c / (q:ℂ) * wave (i * (((n:ℤ)-j:ℤ):ℝ) / q))
  intro i hi
  obtain ⟨w,hw,he⟩ := reduce hd (mem_range.mp hi)
  convert mono_wave hw (c / (q:ℂ) * wave (-((i:ℝ)/q*j))) using 1
  funext n
  push_cast
  rw [he,mul_assoc,←wave_add]
  congr 2
  ring

lemma periodic {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) {f : ℕ → ℝ} (hf : cycles q f) :
    band D (fun n => (f n:ℂ)) := by
  have he : (fun n => (f n:ℂ)) =
      fun n => ∑ j ∈ range q, if n ≡ j [MOD q] then (f j:ℂ) else 0 := by
    funext n
    rw [sum_eq_single_of_mem (n%q) (mem_range.mpr (Nat.mod_lt _ hq))]
    · have h : n ≡ n%q [MOD q] := (Nat.mod_modEq _ _).symm
      rw [if_pos h,hf h]
    intro i hi hne
    rw [if_neg]
    intro he
    exact hne ((Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans he.symm)
  rw [he]
  exact band_sum _ (fun j n => if n ≡ j [MOD q] then (f j:ℂ) else 0)
    (fun j _ => residue hq hd j _)



lemma frequency_period {D m : ℕ} (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    {w : Fr} (hw : w ∈ pool D) : wave ((m:ℝ) * phase 1 w) = 1 := by
  rcases mem_insert.mp hw with rfl|h
  · simp
  obtain ⟨hq,hle⟩ := (freq_mem h).1.1
  obtain ⟨k,hk⟩ := hd w.1 (mem_Icc.mpr ⟨hq,hle⟩)
  rw [hk,phase,wave_one_iff]
  generalize 1*w.2%w.1 = r
  refine ⟨↑(k * r : ℕ),?_⟩
  push_cast
  field_simp

lemma separated {D : ℕ} {u v : Fr} (hu : u ∈ pool D) (hv : v ∈ pool D) (h : u ≠ v) :
    wave (phase 1 u - phase 1 v) ≠ 1 := by
  have hp {w} (hw : w ∈ pool D) : 0 ≤ phase 1 w ∧ phase 1 w < 1 := by
    rcases mem_insert.mp hw with rfl|hh
    · simp
    exact ⟨(phase_bounds hh).1.le,(phase_bounds hh).2⟩
  intro he
  obtain ⟨z,hz⟩ := (wave_one_iff _).mp he
  have hz1 : (-1:ℤ) < z := by exact_mod_cast (by linarith [hp hu,hp hv] : (-1:ℝ) < z)
  have hz2 : z < 1 := by exact_mod_cast (by linarith [hp hu,hp hv] : (z:ℝ) < 1)
  rw [show z = 0 by omega,Int.cast_zero] at hz
  rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
  · exact h rfl
  · linarith [zero_phase,phase_bounds hv]
  · linarith [zero_phase,phase_bounds hu]
  have h1 := (phase_separated (le_refl (D^2)) hu hv h).1
  rw [hz,abs_zero] at h1
  have : 0 < D := (freq_mem hu).1.1.1.trans_le (freq_mem hu).1.1.2
  exact (not_lt_of_ge h1) (by positivity)


lemma ortho {D m : ℕ} (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    {u v : Fr} (hu : u ∈ pool D) (hv : v ∈ pool D) :
    (∑ n ∈ range m, wave ((phase 1 u-phase 1 v)*n)) =
      if u = v then (m:ℂ) else 0 := by
  split
  · rename_i he
    simp [he]
  rename_i he
  have hh := separated hu hv he
  apply mul_right_cancel₀ (sub_ne_zero.mpr hh)
  simp_rw [mul_comm (phase 1 u - phase 1 v),wave_nat_mul]
  rw [geom_sum_mul,←wave_nat_mul,mul_sub,zero_mul,sub_eq_zero]
  have ha := frequency_period hd hu
  have hb := frequency_period hd hv
  rw [←mul_one (wave (_-_)),←hb,←wave_add,sub_add_cancel,ha,hb]


open scoped ComplexConjugate

lemma gram {D m : ℕ} (hd : ∀ d ∈ Icc 1 D, d ∣ m) (b : Fr → ℂ) {u v : Fr}
    (hu : u ∈ pool D) (hv : v ∈ pool D) :
    (∑ n ∈ range m, (b u*wave (phase 1 u*n)) * conj (b v*wave (phase 1 v*n))) =
      if u = v then ((‖b u‖^2 : ℝ):ℂ)*m else 0 := by
  have h (n : ℕ) : (b u*wave (phase 1 u*n)) * conj (b v*wave (phase 1 v*n)) =
      (b u * conj (b v)) * wave ((phase 1 u-phase 1 v)*n) := by
    rw [map_mul,conj_wave,sub_mul,sub_eq_add_neg,wave_add]
    ring
  simp_rw [h]
  rw [←mul_sum,ortho hd hu hv]
  split
  · rename_i h
    rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  · simp

lemma parseval {D m : ℕ} (hm : 0 < m) (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    (f : ℕ → ℝ) {b : Fr → ℂ} (he : ∀ n : ℕ,
      (f n:ℂ) = ∑ w ∈ pool D, b w * wave (phase 1 w*n)) :
    avg m (fun n => f n ^ 2) = ∑ w ∈ pool D, ‖b w‖^2 := by
  rw [avg,div_eq_iff (by positivity : (m:ℝ) ≠ 0)]
  apply Complex.ofReal_injective
  have ha (n : ℕ) : ((f n ^ 2:ℝ):ℂ) = f n * conj (f n:ℂ) := by simp [sq]
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [ha,he,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u hu => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_congr rfl (fun v hv => gram hd b hu hv)).trans ?_
  simp [hu]

end
end A270706.Fourier

namespace A270706.Fourier
open Finset
open A270706.Moment (avg box mem_box simple simple_cycle)
open A270706.Fine (constant thin tensor simple_ave moment_bound push)
noncomputable section

lemma translated (E : Finset ℕ) (a : ℝ) :
    ‖∑ n ∈ E.image Nat.succ, wave (a*n)‖^2 = ‖∑ n ∈ E, wave (a*n)‖^2 := by
  apply Complex.ofReal_injective
  rw [wave_sq,wave_sq]
  simp only [sum_image (Nat.succ_injective.injOn),Nat.cast_succ,mul_add,mul_one,
    add_sub_add_right_eq_sub]

lemma dual {D N : ℕ} (hN : 0 < N) (hD : D^2 ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N) :
    ∑ w ∈ pool D, ‖∑ n ∈ E, wave (phase 1 w * n)‖^2 ≤ 9*(N:ℝ)*E.card := by
  have hs : E.image Nat.succ ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp (he hj)⟩
  have h : ∑ w ∈ freqs 1 D, ‖∑ n ∈ E.image Nat.succ, wave (phase 1 w*n)‖^2 ≤
      8*(N:ℝ)*(E.image Nat.succ).card :=
    Auxiliary.general_large_sieve (freqs 1 D) N hN _ hs (phase 1)
      (fun _ hw => phase_bounds hw) (fun _ hu _ hv hn => phase_separated hD hu hv hn)
  simp only [translated,card_image_of_injective _ Nat.succ_injective] at h
  rw [pool,sum_insert (outside D)]
  simp only [zero_phase,zero_mul,wave_zero,sum_const,nsmul_eq_mul,mul_one,Complex.norm_natCast]
  have hh : (E.card:ℝ) ≤ N := by exact_mod_cast (card_le_card he).trans_eq (card_range _)
  nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (E.card:ℝ))]

lemma transfer {D N m : ℕ} (hN : 0 < N) (hD : D^2 ≤ N)
    (hm : 0 < m) (hd : ∀ d ∈ Icc 1 D, d ∣ m)
    {E : Finset ℕ} (he : E ⊆ range N)
    {f : ℕ → ℝ} (h : band D (fun n => (f n:ℂ))) :
    (∑ n ∈ E, f n)^2 ≤ avg m (fun n => f n ^ 2) * (9*(N:ℝ)*E.card) := by
  obtain ⟨b,hb⟩ := h
  rw [parseval hm hd f hb,←sq_abs,←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sum]
  simp_rw [hb]
  rw [sum_comm]
  simp_rw [←mul_sum]
  let g := fun w => ∑ n ∈ E, wave (phase 1 w*n)
  have h0 : ‖∑ w ∈ pool D, b w*g w‖ ≤ ∑ w ∈ pool D, ‖b w‖*‖g w‖ := by
    simpa only [norm_mul] using norm_sum_le (pool D) (fun w => b w * g w)
  exact (pow_le_pow_left₀ (norm_nonneg _) h0 2).trans
    ((sum_mul_sq_le_sq_mul_sq (pool D) (fun w => ‖b w‖) (fun w => ‖g w‖)).trans
      (mul_le_mul_of_nonneg_left (dual hN hD he) (by positivity)))


lemma band_pow {B H : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (k : ℕ) :
    band (H^k) (fun n => ((∑ q ∈ v, coeffMean n q)^k:ℝ)) := by
  let U : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => v)
  simp_rw [sum_pow', Complex.ofReal_sum]
  apply band_sum U (fun u n => (simple u n:ℂ))
  intro u hu
  have h (i : Fin k) := mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hp : 0 < ∏ i, u i := prod_pos fun i _ => hB.trans_le (h i).1
  have hl : ∏ i, u i ≤ H^k := by
    simpa using (prod_le_prod' (s := univ) (f := u) (g := fun _ => H) (fun i _ => (h i).2))
  apply periodic hp hl
  exact simple_cycle (mem_box.mpr fun i =>
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem _ (mem_univ i),hp.ne'⟩)

lemma moment_full {B H m : ℕ} (hB : 0 < B) {v : Finset ℕ} (hm : 0 < m)
    (hd : ∀ d ∈ Icc 1 H, d ∣ m)
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q) (s : ℕ) :
    avg m (fun n => (∑ q ∈ v, coeffMean n q)^s) ≤ constant s / push B^s := by
  let U : Finset (Fin s → ℕ) := Fintype.piFinset (fun _ => v)
  have hx (u : Fin s → ℕ) (hu : u ∈ U) (i : Fin s) : B ≤ u i ∧ u i ≤ H :=
    mem_Icc.mp (hv (Fintype.mem_piFinset.mp hu i))
  have hu : U ⊆ box s m := by
    intro u hu
    exact mem_box.mpr fun i => Nat.mem_divisors.mpr
      ⟨hd _ (mem_Icc.mpr ⟨hB.trans_le (hx u hu i).1,(hx u hu i).2⟩),hm.ne'⟩
  have hb : 0 < push B := by unfold push; positivity
  rw [avg]
  simp_rw [sum_pow']
  rw [sum_comm,sum_div]
  change ∑ u ∈ U, avg m (simple u) ≤ _
  apply le_trans (sum_le_sum (s := U) fun u _ => le_abs_self (avg m (simple u)))
  rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
  apply le_trans _ (moment_bound hm s)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (f := fun u => |avg m (tensor u)|)
    (fun _ _ _ => abs_nonneg _))
  exact sum_le_sum fun u h => simple_ave hB (fun i => (hx _ h i).1)
    (fun i => ht _ (Fintype.mem_piFinset.mp h i))


theorem rare {B H s N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q)
    (hs : 4 ∣ s) (hN : 0 < N) (hH : H^s ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ 9*N * constant s / push B^s := by
  obtain ⟨k, rfl⟩ := hs
  rw [show 4*k = (2*k)*2 by ring] at hH ⊢
  rw [pow_mul] at hH
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm (max H (H^(2*k)))
  have h1 := transfer hN hH hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_right ..) hi))
    he (f := fun n => (∑ q ∈ v, coeffMean n q)^(2*k)) (band_pow hB hv _)
  simp_rw [←pow_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (moment_full hB hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_left ..) hi))
      hv ht _) (by positivity))
  have h3 : (E.card:ℝ)*r^(2*k) ≤ ∑ n ∈ E, (∑ q ∈ v, coeffMean n q)^(2*k) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun n hn =>
      (pow_le_pow_left₀ hr (h n hn) (2*k)).trans_eq ((even_two_mul k).pow_abs _)
  by_cases hz : E.card = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    unfold constant push
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < (E.card:ℝ) by positivity)
  have hp := (pow_le_pow_left₀ (by positivity) h3 2).trans h2
  rw [mul_pow,←pow_mul] at hp
  convert hp using 1 <;> ring

end
end A270706.Fourier

namespace A270706.Fourier
open Finset
open A270706.Moment (avg box mem_box simple simple_cycle)
open A270706.Fine (constant thin tensor simple_ave moment_bound push)
noncomputable section
theorem one_side {B H N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q)
    (k : ℕ) (hN : 0 < N) (hH : H^(k*2) ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r^k ≤ |(∑ q ∈ v, coeffMean n q)^k|)
    (habs : (∑ n ∈ E, |(∑ q ∈ v, coeffMean n q)^k|) = |∑ n ∈ E, (∑ q ∈ v, coeffMean n q)^k|) :
    (E.card:ℝ)*r^(k*2) ≤ 9*N * constant (k*2) / push B^(k*2) := by
  rw [pow_mul] at hH
  obtain ⟨m,hm,hd,_⟩ := cutoff_lcm (max H (H^k))
  have h1 := transfer hN hH hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_right ..) hi))
    he (f := fun n => (∑ q ∈ v, coeffMean n q)^k) (band_pow hB hv _)
  simp_rw [←pow_mul] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (moment_full hB hm (fun i hi => hd i (Icc_subset_Icc le_rfl (le_max_left ..) hi))
      hv ht _) (by positivity))
  have h3 : (E.card:ℝ)*r^k ≤ |∑ n ∈ E, (∑ q ∈ v, coeffMean n q)^k| := by
    rw [←habs,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum h
  by_cases hz : E.card = 0
  · rw [hz,Nat.cast_zero,zero_mul]
    unfold constant push
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < (E.card:ℝ) by positivity)
  have hp := pow_le_pow_left₀ (by positivity) h3 2
  rw [sq_abs] at hp
  replace hp := hp.trans h2
  rw [mul_pow,←pow_mul] at hp
  convert hp using 1 <;> ring


theorem even_rare {B H s N : ℕ} (hB : 0 < B) {v : Finset ℕ}
    (hv : v ⊆ Icc B H) (ht : ∀ q ∈ v, ¬thin q)
    (hs : Even s) (hN : 0 < N) (hH : H^s ≤ N)
    {E : Finset ℕ} (he : E ⊆ range N) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ n ∈ E, r ≤ |∑ q ∈ v, coeffMean n q|) :
    (E.card:ℝ)*r^s ≤ 18*N * constant s / push B^s := by
  obtain ⟨k,hk⟩ := hs
  rw [←mul_two] at hk
  subst s
  let f (n : ℕ) := (∑ q ∈ v, coeffMean n q)^k
  let a := E.filter (fun n => 0 ≤ f n)
  let b := E.filter (fun n => ¬0 ≤ f n)
  have ha (n) (hn : n ∈ a) : 0 ≤ f n := (mem_filter.mp hn).2
  have hb (n) (hn : n ∈ b) : f n ≤ 0 := le_of_not_ge (mem_filter.mp hn).2
  have hh (n) (hn : n ∈ E) : r^k ≤ |f n| := by
    rw [show f n = _ from rfl,abs_pow]
    exact pow_le_pow_left₀ hr (h n hn) _
  have ha' : (∑ n ∈ a, |f n|) = |∑ n ∈ a, f n| := by
    rw [abs_of_nonneg (sum_nonneg ha)]
    exact sum_congr rfl fun n hn => abs_of_nonneg (ha n hn)
  have hb' : (∑ n ∈ b, |f n|) = |∑ n ∈ b, f n| := by
    rw [abs_of_nonpos (sum_nonpos hb),←sum_neg_distrib]
    exact sum_congr rfl fun n hn => abs_of_nonpos (hb n hn)
  have ha1 := one_side hB hv ht k hN hH (E := a) ((filter_subset ..).trans he)
    hr (fun n hn => hh n (mem_filter.mp hn).1) ha'
  have hb1 := one_side hB hv ht k hN hH (E := b) ((filter_subset ..).trans he)
    hr (fun n hn => hh n (mem_filter.mp hn).1) hb'
  have hc : a.card + b.card = E.card := card_filter_add_card_filter_not ..
  rw [←hc,Nat.cast_add,add_mul]
  exact (add_le_add ha1 hb1).trans_eq (by ring)

end
end A270706.Fourier

namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

def mid (t j : ℕ) := t^(500*2^j)
def big (j : ℕ) := 6*2^(39-j)

lemma ids {j : ℕ} (hj : j < depth) :
    2^j*big j = 3*2^depth ∧ order j ≤ big j ∧ big j ≤ 3*2^depth := by
  have hh := order_id hj
  have h : 2*big j = 3*order j := by unfold big order;ring
  have h1 : 2^j*big j = 3*2^depth := by nlinarith [congrArg (fun a => 2^j*a) h]
  have h2 := Nat.le_mul_of_pos_left (big j) (by positivity : 0 < (2:ℕ)^j)
  exact ⟨h1,by omega,by omega⟩

lemma boost_pow (t a s c : ℕ) (ha : a*s*12=2^depth*c*25) :
    push (t^a)^s = (magnify t:ℝ)^c := by
  unfold push magnify
  rw [Nat.cast_pow,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←pow_mul]
  have hh := congrArg (Nat.cast : ℕ → ℝ) ha
  push_cast at hh
  rw [show (a:ℝ) * (12/25*s) = ((2^depth*c:ℕ):ℝ) by push_cast;linarith,Real.rpow_natCast]

lemma cost_same (t a s c : ℕ) (ha : a*s=2^depth*c) : (t^a)^s = magnify t^c := by
  rw [magnify,←pow_mul,←pow_mul,ha]

lemma main_exponents {j : ℕ} (hj : j < depth) (t : ℕ) :
    push (level t j)^big j = (magnify t:ℝ)^576 ∧
    push (mid t j)^order j = (magnify t:ℝ)^480 ∧
    mid t j^big j = magnify t^1500 ∧ level t (j+1)^order j = magnify t^1600 := by
  have h1 := (ids hj).1
  have h2 := order_id hj
  unfold level mid
  rw [pow_succ 2 j]
  refine ⟨boost_pow _ _ _ _ ?_,boost_pow _ _ _ _ ?_,cost_same _ _ _ _ ?_,cost_same _ _ _ _ ?_⟩ <;> nlinarith

lemma cost_pow {s t : ℕ} (hs : s ≤ 3*2^depth) (ht : 640 ≤ t)
    (hw : penalty (t^400) ≤ t) :
    (640*penalty (t^400))^s ≤ (magnify t:ℝ)^6 := by
  have ht' : 640 ≤ (t:ℝ) := by exact_mod_cast ht
  have ht0 : (1:ℝ) ≤ t := by linarith
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul ht' hw hp.le (by positivity)) s).trans
  rw [←sq,←pow_mul,magnify,Nat.cast_pow,←pow_mul]
  exact pow_le_pow_right₀ ht0 (by omega)


lemma loss_arith {e β r c g n : ℝ} (hr : 1 ≤ r) (hc : c ≤ r)
    (hg : r^480 ≤ g) (hb : 0 < β) (hb' : β ≤ r^6) (hn : 0 ≤ n) (he : 0 ≤ e)
    (h : e/β ≤ 18*n*c/g) : e*r^400 ≤ 18*n := by
  have hr0 : 0 < r := by linarith
  have hg0 : 0 < g := (by positivity : 0 < r^480).trans_le hg
  have h1 : e*g ≤ 18*n*c*β := (div_le_div_iff₀ hb hg0).mp h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^80)
  rw [mul_assoc,←pow_add]
  apply (mul_le_mul_of_nonneg_left hg he).trans
  apply h1.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (mul_le_mul hc hb' hb.le hr0.le).trans
  rw [←pow_succ']
  exact pow_le_pow_right₀ hr (by decide)

def loud (t N : ℕ) (v : Finset ℕ) :=
  (range N).filter fun n => 1/(640*penalty (t^400)) ≤ |∑ q ∈ v, coeffMean n q|

lemma loud_bound {t N B H s : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t)
    (hN : 0 < N) (hB : 0 < B) (hs : Even s) (hs' : s ≤ 3*2^depth)
    (hc : constant s ≤ (magnify t:ℝ)) (hH : H^s ≤ N)
    (hg : (magnify t:ℝ)^480 ≤ push B^s) {v : Finset ℕ} (hv : v ⊆ Icc B H)
    (hn : ∀ q ∈ v, ¬thin q) :
    (loud t N v).card * magnify t^400 ≤ 18*N := by
  have hp := penalty_pos (show 2 ≤ t^400 from le_trans (by omega : 2 ≤ t)
    (Nat.le_self_pow (by decide) t))
  have h := even_rare hB hv hn hs hN hH (show loud t N v ⊆ range N from filter_subset ..)
    (by positivity : 0 ≤ 1/(640*penalty (t^400))) (fun n h => (mem_filter.mp h).2)
  rw [div_pow,one_pow,mul_one_div] at h
  have hr : (1:ℝ) ≤ magnify t := by exact_mod_cast (show 1 ≤ t by omega).trans (magnify_ge t)
  exact_mod_cast loss_arith hr hc hg (by positivity) (cost_pow hs' ht hw)
    (by positivity) (by positivity) h

end
end A270706.Fourier

namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

def limited (t : ℕ) := ∀ j ∈ range depth, constant (order j) ≤ (magnify t:ℝ) ∧
    constant (big j) ≤ (magnify t:ℝ)

lemma eventually_limited : ∀ᶠ t : ℕ in atTop, limited t := by
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (∑ i ∈ range depth,
      (constant (order i)+constant (big i))))] with t h
  intro j hj
  have ha (k) : 0 < constant k := Real.exp_pos _
  have hh : constant (order j) + constant (big j) ≤ (magnify t:ℝ) :=
    le_trans (single_le_sum (f := fun i => constant (order i)+constant (big i))
      (fun i _ => add_nonneg (ha _).le (ha _).le) hj)
      (h.trans (by exact_mod_cast magnify_ge t))
  constructor <;> linarith [ha (order j),ha (big j)]

lemma avoid_one {t N : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t)
    (hN : magnify t^1600 ≤ N) (hc : limited t)
    (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) (j : ℕ) (hj : j ∈ range depth) :
    ∃ s : Finset ℕ, s.card * magnify t^400 ≤ 36*N ∧ ∀ n < N, n ∉ s →
      |∑ q ∈ piece t j v, coeffMean n q| ≤ 1/(320*penalty (t^400)) := by
  let p := piece t j v
  let a := p.filter (fun q => q ≤ mid t j)
  let b := p.filter (fun q => ¬ q ≤ mid t j)
  have ht0 : 0 < t := by omega
  have hr : 0 < magnify t := ht0.trans_le (magnify_ge _)
  have hn0 : 0 < N := (pow_pos hr _).trans_le hN
  have ha : a ⊆ Icc (level t j) (mid t j) := by
    intro q h
    exact mem_Icc.mpr ⟨(mem_Ioc.mp (mem_inter.mp (mem_filter.mp h).1).2).1.le,(mem_filter.mp h).2⟩
  have hb : b ⊆ Icc (mid t j) (level t (j+1)) := by
    intro q h
    exact mem_Icc.mpr ⟨le_of_not_ge (mem_filter.mp h).2,
      (mem_Ioc.mp (mem_inter.mp (mem_filter.mp h).1).2).2⟩
  obtain ⟨h1,h2,h3,h4⟩ := main_exponents (mem_range.mp hj) t
  obtain ⟨_,ho,hb'⟩ := ids (mem_range.mp hj)
  have hr1 : (1:ℝ) ≤ magnify t := by exact_mod_cast hr
  have ha1 := loud_bound ht hw hn0 (by unfold level;positivity)
    (Even.mul_right (by decide : Even (6:ℕ)) (2^(39-j))) hb' (hc j hj).2
    (h3.le.trans ((Nat.pow_le_pow_right hr (by decide)).trans hN))
    ((pow_le_pow_right₀ hr1 (by decide)).trans h1.ge) ha
    (fun q h => hn q (mem_inter.mp (mem_filter.mp h).1).1)
  have hb1 := loud_bound ht hw hn0 (by unfold mid;positivity) (order_even j) (ho.trans hb')
    (hc j hj).1 (h4.le.trans hN) h2.ge hb
    (fun q h => hn q (mem_inter.mp (mem_filter.mp h).1).1)
  refine ⟨loud t N a ∪ loud t N b,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ (card_union_le ..)).trans
    rw [add_mul]
    omega
  intro n hn' h
  have hh (w) (hw : n ∉ loud t N w) :
      |∑ q ∈ w, coeffMean n q| ≤ 1/(640*penalty (t^400)) :=
    le_of_not_gt fun h => hw (mem_filter.mpr ⟨mem_range.mpr hn',h.le⟩)
  have he : (∑ q ∈ a, coeffMean n q) + ∑ q ∈ b, coeffMean n q =
      ∑ q ∈ piece t j v, coeffMean n q := sum_filter_add_sum_filter_not .. 
  rw [←he]
  apply (abs_add_le ..).trans
  apply (add_le_add (hh a fun hw => h (mem_union_left _ hw))
    (hh b fun hw => h (mem_union_right _ hw))).trans
  exact le_of_eq (by ring)


lemma avoid_all {t N : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t)
    (hN : magnify t^1600 ≤ N) (hc : limited t)
    (v : Finset ℕ) (hn : ∀ q ∈ v, ¬thin q) (hv : v ⊆ Ioc (t^400) (magnify t^400)) :
    ∃ s : Finset ℕ, s.card * magnify t^400 ≤ 1440*N ∧ ∀ n < N, n ∉ s →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400)) := by
  choose! s hs hh using avoid_one ht hw hN hc v hn
  refine ⟨(range depth).biUnion s,?_,?_⟩
  · apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    apply (sum_le_sum hs).trans
    rw [sum_const,card_range,smul_eq_mul,←mul_assoc,show depth*36=1440 by decide]
  intro n hn' h
  have hx (j : ℕ) (hj : j ∈ range depth) :
      |∑ q ∈ piece t j v, coeffMean n q| ≤ 1/(320*penalty (t^400)) :=
    hh j hj n hn' fun h' => h (mem_biUnion.mpr ⟨j,hj,h'⟩)
  exact (partition_abs (by omega) hv hx).trans_eq (by ring)

def stable (t : ℕ) := ∀ N : ℕ, magnify t^1600 ≤ N → N ≤ magnify t^2020 →
    ∃ s : Finset ℕ, s.card * magnify t^400 ≤ 1440*N ∧
      ∀ n < N, n ∉ s → 1/(4*penalty (t^400)) ≤ ∑ q ∈ Icc 1 (magnify t^400), coeffMean n q

theorem stable_of {t : ℕ} (ht : 640 ≤ t) (hw : penalty (t^400) ≤ t) (hc : limited t)
    (ha : ∀ n < magnify t^2020, ∀ v ⊆ Icc (t^400) (magnify t^400), (∀ q ∈ v, thin q) →
      |∑ q ∈ v, coeffMean n q| ≤ 1/(8*penalty (t^400))) :
    stable t := by
  classical
  intro N hN hN'
  have ht0 : 0 < t := by omega
  have hb : 2 ≤ t^400 := le_trans (by omega : 2 ≤ t) (Nat.le_self_pow (by decide) t)
  have hp := penalty_pos hb
  obtain ⟨u,hu,hu',hu''⟩ := uniform_major hb
  let S := Icc 1 (magnify t^400)
  have hs : u ⊆ S := hu'.trans (Icc_subset_Icc le_rfl (support_lt ht0))
  let v := (S \ u).filter fun q => ¬thin q
  let w := (S \ u).filter thin
  have hsu : S \ u ⊆ Ioc (t^400) (magnify t^400) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
    exact mem_Ioc.mpr ⟨lt_of_not_ge fun he => h2 (hu (mem_Icc.mpr ⟨(mem_Icc.mp h1).1,he⟩)),
      (mem_Icc.mp h1).2⟩
  obtain ⟨s,hsc,hsv⟩ := avoid_all ht hw hN hc v (fun _ h => (mem_filter.mp h).2)
    ((filter_subset ..).trans hsu)
  refine ⟨s,hsc,?_⟩
  intro n hn hs'
  have hw' := ha n (hn.trans_le hN') w ((filter_subset ..).trans (hsu.trans Ioc_subset_Icc_self))
    (fun _ h => (mem_filter.mp h).2)
  have he : ∑ q ∈ S, coeffMean n q = (∑ q ∈ u, coeffMean n q) +
      ((∑ q ∈ w, coeffMean n q) + ∑ q ∈ v, coeffMean n q) := by
    rw [add_comm]
    exact ((congrArg (· + ∑ q ∈ u, coeffMean n q)
      (sum_filter_add_sum_filter_not (S \ u) thin (coeffMean n))).trans (sum_sdiff hs)).symm
  rw [he]
  exact combine hp le_rfl (hu'' n) hw' (hsv n hn hs')

theorem stable_large : ∀ᶠ T : ℕ in atTop, stable (T^100) := by
  have ht : Tendsto (fun T : ℕ => T^100) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [thin_uniform, ht.eventually eventually_limited,
      ht.eventually small_penalty,ht.eventually (eventually_ge_atTop 640)] with T ha hc hw ht'
  exact stable_of ht' hw hc ha

end
end A270706.Fourier

namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

open Smooth
lemma save {u d K : ℝ} (hu : 12000 ≤ u) (hd : 0 < d) (hK : 0 < K)
    (hl : 1+log (6*d) ≤ u^6) {A : ℝ} (ha : A ≤ u) :
    960^2 * (4*(K*u^5*(1+log (6*d)+K*u^5*(A/K))) * (8*(6*d)^2)) * K ≤
      (2200000000*d^2*u^5)*(K*u^3)^2 := by
  have h : 0 < u := by linarith
  have h1 : K*u^5*(A/K) ≤ u^6 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ha hK.le) (by positivity))
    field_simp
    exact le_of_eq (by ring)
  calc
    _ ≤ 960^2 * (4*(K*u^5*(u^6+u^6)) * (8*(6*d)^2)) * K := by gcongr
    _ ≤ _ := by
      ring_nf
      gcongr
      norm_num

lemma principal {u K A P U V : ℝ} (hu : 12000 ≤ u) (hK : 1 ≤ K)
    (ha : 1/2 ≤ A) (hp : P ≤ u) (hh : 1/(4*u) ≤ U) (hv : V ≤ K*u^2) :
    K*u^3 + (1+3*(V+1) + 3840*K*P) ≤ K*u^5*(A*U) := by
  have h : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hj : K*u^5*(1/2*(1/(4*u))) = K*u^4/8 := by field_simp;ring
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul ha hh (by positivity) (by linarith)) (by positivity))
  rw [hj]
  have h1 := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (n := 3) h)
  have h2 : K*u^2 ≤ K*u^3 := by gcongr; norm_num
  have h3 : K*P ≤ K*u^3 := (mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ K)).trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ h (by decide)) (by linarith))
  have h4 := mul_le_mul_of_nonneg_left hu (show 0 ≤ K*u^3 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hu (show 0 ≤ K*u^2 by positivity)
  have h6 : K*P*12000 ≤ K*u^3 := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
      (by linarith : 0 ≤ K)) (by norm_num : (0:ℝ) ≤ 12000)).trans
    apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ K*u)).trans
    exact le_trans (le_of_eq (by ring : K*u*u = K*u^2)) h2
  linarith

lemma log_cost {u D a : ℕ} (hu : 12000 ≤ u) (ha : a+1 ≤ u)
    (hd : 0 < D) (h : D^2 ≤ 2*u^a) :
    1+log (6*D:ℝ) ≤ (u:ℝ)^6 := by
  have hu' : 12000 ≤ (u:ℝ) := by exact_mod_cast hu
  have ht : 6*D ≤ u^(a+1) := by
    rw [pow_succ]
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) D
    nlinarith [Nat.mul_le_mul_left (u^a) hu]
  have hv := log_le_log (by positivity : (0:ℝ) < 6*D)
    (show (6:ℝ)*D ≤ (u:ℝ)^(a+1) by exact_mod_cast ht)
  rw [Real.log_pow] at hv
  have ha' : ((a+1:ℕ):ℝ) ≤ u := by exact_mod_cast ha
  have hu1 : (1:ℝ) ≤ u := by linarith
  have hl := mul_le_mul ha' (Real.log_le_sub_one_of_pos (show (0:ℝ) < u by linarith))
    (Real.log_nonneg hu1) (by positivity)
  nlinarith [pow_le_pow_right₀ hu1 (by decide : 2 ≤ 6)]


lemma setup_window {m X : ℕ} (hm : 12000 ≤ m) (h : 128*X^4 ≤ m) (hX : 0 < X) :
    X ≤ boundD m ∧ (boundD m)^2 ≤ 2*m ∧
    ∀ n, 3*m ≤ 4*n → n < m → window n X (boundD m) ∧ 3*X^4 ≤ n := by
  obtain ⟨hl,hu⟩ := boundD_sq hm
  have hD : 0 < boundD m := by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh] at hl;omega
  have h2 := (G_le hX).trans h
  have h3 : X^2 ≤ X^4 := Nat.pow_le_pow_right hX (by decide)
  refine ⟨?_,by omega,?_⟩
  · nlinarith
  intro n hn hn'
  exact ⟨⟨hD,by omega,by omega⟩,by omega⟩

theorem count_window {E : Finset ℕ} {u K m b : ℕ} (hu : 12000 ≤ u) (hb : b+1 ≤ u)
    (hk : 2 ≤ K) (ht : (tauMax (K*u^5):ℝ) ≤ u) (hw : penalty K ≤ u)
    (hm : 128*(K*u^5)^4 ≤ m) (hm' : m ≤ u^b) (hL : 10*(u^3)^6 ≤ K*u^5)
    (hw' : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) (hf : ∀ n ∈ E, ¬DoubleRep n)
    (he : ∀ n ∈ E, 1/(4*(u:ℝ)) ≤ ∑ q ∈ Icc 1 K, coeffMean n q) :
    E.card*K ≤ 4400000000*m*u^5 := by
  let D := boundD m
  have hu0 : 0 < u := by omega
  have hu1 : 12000 ≤ (u:ℝ) := by exact_mod_cast hu
  have hk0 : 1 ≤ K := by omega
  have hX : K ≤ K*u^5 := Nat.le_mul_of_pos_right _ (pow_pos hu0 _)
  have hXu : u ≤ K*u^5 := (Nat.le_self_pow (by decide) u).trans (Nat.le_mul_of_pos_left _ hk0)
  have hm0 : 12000 ≤ m := (hu.trans hXu).trans ((Nat.le_self_pow (by decide) _).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans hm))
  obtain ⟨hx,hD,ha⟩ := setup_window hm0 hm (by omega)
  have hd : 0 < D := by unfold D;omega
  have hD' : D^2 ≤ 2*u^b := hD.trans (by omega)
  have hh (n) (hn : n ∈ E) := ha n (hw' n hn).1 (hw' n hn).2
  have hwt := weight_interval hd
  have hl (n) (hn : n ∈ E) :
      (K:ℝ)*u^3 + debit (K*u^5) (u^3) K ≤
        (K*u^5:ℕ)*lead D (Icc 1 K) n := by
    have hv : ((K*u^5/u^3:ℕ):ℝ) ≤ K*(u:ℝ)^2 := by
      rw [show K*u^5 = K*u^2*u^3 by ring, Nat.mul_div_cancel _ (by positivity),Nat.cast_mul,Nat.cast_pow]
    rw [debit,Smooth.loss,lead,Nat.cast_mul,Nat.cast_pow]
    exact principal hu1 (by exact_mod_cast hk0) hwt.1 hw (he n hn) hv
  have hi := exceptional (D := D) (E := E) (fun n hn => (hh n hn).1)
    (fun n hn => (hh n hn).2) hL (by positivity) hx (by omega : 0 < K)
    (Subset.refl (Icc 1 K)) (Subset.refl _) hk (hX.trans hx)
    hf (by positivity : 0 < (K:ℝ)*u^3) hl
  have hj := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (K:ℝ))
  rw [cost,Smooth.budget,Nat.cast_mul,Nat.cast_pow] at hj
  have hk' := hj.trans (save hu1 (by positivity) (by positivity) (log_cost hu hb hd hD') ht)
  rw [mul_right_comm (E.card:ℝ)] at hk'
  have hr' : (E.card:ℝ) * K ≤ 2200000000*(D:ℝ)^2*u^5 :=
    le_of_mul_le_mul_right hk' (by positivity)
  have hb' : E.card*K ≤ 2200000000*D^2*u^5 := by exact_mod_cast hr'
  exact hb'.trans (Nat.mul_le_mul_right _ (by change D^2 ≤ 2*m at hD; omega))

end
end A270706.Fourier

namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

open Smooth

def radius (T : ℕ) := magnify (T^100)
lemma radius_id (T : ℕ) : radius T = T^(100*2^depth) := by rw [radius,magnify,pow_mul]
lemma radius_comm (T a : ℕ) : radius (T^a) = radius T^a := by
  rw [radius_id,radius_id,←pow_mul,←pow_mul,mul_comm a]

lemma scaled_penalty (a : ℕ) : ∀ᶠ u : ℕ in atTop, penalty (u^a) ≤ u := by
  filter_upwards [scaled_log (38403*a) degree] with u h
  rw [penalty,Nat.cast_pow,Real.log_pow,←mul_assoc]
  exact h

lemma scaled_tau (a : ℕ) : ∀ᶠ u : ℕ in atTop, (tauMax (u^a):ℝ) ≤ u := by
  let b := a*4+1
  have hb : 0 < b := Nat.succ_pos _
  obtain ⟨C,hC,hc⟩ := divisor_growth (by positivity : (0:ℝ)<1/((b:ℝ)*2))
  have ht : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (C^2)),eventually_ge_atTop 128]
    with u hu hu'
  have hpos : 0 < u := by omega
  have hs : C ≤ (u:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hu
  suffices tauMax (u^a) ≤ u by exact_mod_cast this
  rw [tauMax,Finset.sup_le_iff]
  intro i hi
  by_cases h0 : i = 0
  · simp [h0]
  have hh : i ≤ u^b := by
    refine (Nat.le_of_lt_succ (mem_range.mp hi)).trans ((G_mono (Nat.le_succ _)).trans
      ((G_le (pow_pos hpos a)).trans ?_))
    rw [←pow_mul,show b = a*4+1 by rfl,pow_succ']
    exact Nat.mul_le_mul_right _ hu'
  rw [← Nat.cast_le (α := ℝ)]
  apply (hc i (by omega)).trans
  have ha : (i:ℝ) ≤ (u:ℝ)^b := by exact_mod_cast hh
  apply (mul_le_mul hs (Real.rpow_le_rpow (by positivity) ha (by positivity :
    (0:ℝ) ≤ 1/((b:ℝ)*2))) (by positivity) (by positivity)).trans
  rw [←Real.rpow_natCast_mul (by positivity),←Real.rpow_add (by positivity),
    show (1/2:ℝ)+↑b*(1/((b:ℝ)*2))=1 by field_simp;ring,Real.rpow_one]

def tuned (a u : ℕ) := 12000 ≤ u ∧ 1600*a+31+1 ≤ u ∧ penalty (u^(400*a)) ≤ u ∧
  (tauMax (u^(400*a)*u^5):ℝ) ≤ u ∧
  ∀ m : ℕ, u^(1600*a+30) ≤ m → m ≤ u^(1600*a+31) →
    ∃ s : Finset ℕ, s.card*u^(400*a) ≤ 1440*m ∧
      ∀ n < m, n ∉ s → 1/(4*(u:ℝ)) ≤ ∑ q ∈ Icc 1 (u^(400*a)), coeffMean n q

lemma tuned_large {a : ℕ} (ha : 1 ≤ a) : ∀ᶠ T : ℕ in atTop, tuned a (radius T) := by
  have ht : Tendsto (fun T : ℕ => T^a) atTop atTop := tendsto_pow_atTop (by omega)
  have hr : Tendsto radius atTop atTop := scale_atTop
  filter_upwards [hr.eventually (eventually_ge_atTop 12000),
    hr.eventually (eventually_ge_atTop (1600*a+31+1)), hr.eventually (scaled_penalty (400*a)),
    hr.eventually (scaled_tau (400*a+5)), scaled_penalty (a*100*400),ht.eventually stable_large,
    eventually_ge_atTop 2] with T hu ha' hp hd hh hs hT
  refine ⟨hu,ha',hp,by rw [pow_add] at hd; exact hd,?_⟩
  intro m hm hm'
  have h0 : 0 < radius T := by omega
  have h1 : radius (T^a)^1600 ≤ m := by
    rw [radius_comm,←pow_mul]
    exact (Nat.pow_le_pow_right h0 (by omega)).trans hm
  have h2 : m ≤ radius (T^a)^2020 := by
    rw [radius_comm,←pow_mul]
    exact hm'.trans (Nat.pow_le_pow_right h0 (by omega))
  obtain ⟨s,hsc,hss⟩ := hs m h1 h2
  have hK : magnify ((T^a)^100)^400 = radius T^(400*a) := by
    change radius (T^a)^400 = _
    rw [radius_comm,←pow_mul,mul_comm]
  rw [hK] at hsc
  refine ⟨s,hsc,fun n hn he => ?_⟩
  have hl := hss n hn he
  rw [hK] at hl
  have hpp := penalty_pos (show 2 ≤ ((T^a)^100)^400 from hT.trans
    ((Nat.le_self_pow (by omega) _).trans ((Nat.le_self_pow (by decide) _).trans
      (Nat.le_self_pow (by decide) _))))
  apply le_trans _ hl
  apply one_div_le_one_div_of_le (by positivity)
  have he' : (T:ℝ) ≤ radius T := by
    rw [radius_id]
    exact_mod_cast Nat.le_self_pow (by decide : 100*2^depth ≠ 0) T
  rw [pow_mul,pow_mul] at hh
  linarith


lemma tuned_count {a u : ℕ} (ha : 1 ≤ a) (hu : tuned a u)
    {m : ℕ} (hm : u^(1600*a+30) ≤ m) (hm' : m ≤ u^(1600*a+31))
    {E : Finset ℕ} (he : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m)
    (hf : ∀ n ∈ E, ¬DoubleRep n) :
    E.card*u^(400*a) ≤ 4400001440*m*u^5 := by
  obtain ⟨hu0,hb,hp,ht,hh⟩ := hu
  obtain ⟨s,hsc,hss⟩ := hh m hm hm'
  have hu1 : 0 < u := by omega
  have hk : 2 ≤ u^(400*a) := (show 2 ≤ u by omega).trans (Nat.le_self_pow (by omega) u)
  have hm0 : 128*(u^(400*a)*u^5)^4 ≤ m := by
    rw [←pow_add,←pow_mul]
    apply (Nat.mul_le_mul_right _ (show 128 ≤ u by omega)).trans
    rw [←pow_succ']
    exact (Nat.pow_le_pow_right hu1 (by omega)).trans hm
  have hL : 10*(u^3)^6 ≤ u^(400*a)*u^5 := by
    rw [←pow_mul,←pow_add]
    apply (Nat.mul_le_mul_right _ (show 10 ≤ u by omega)).trans
    rw [←pow_succ']
    exact Nat.pow_le_pow_right hu1 (by omega)
  have hl := count_window hu0 hb hk ht hp hm0 hm' hL (E := E \ s)
    (fun n hn => he n (mem_sdiff.mp hn).1)
    (fun n hn => hf n (mem_sdiff.mp hn).1)
    (fun n hn => hss n (he n (mem_sdiff.mp hn).1).2 (mem_sdiff.mp hn).2)
  have hi := card_le_card (inter_subset_right (s₁ := E) (s₂ := s))
  have hd := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := E) (s₂ := s))
  rw [show E \ (E ∩ s) = E \ s by ext; simp] at hd
  have h4 := (Nat.mul_le_mul_right (u^(400*a)) hi).trans
    (hsc.trans (Nat.le_mul_of_pos_right _ (pow_pos hu1 5)))
  rw [←hd,add_mul]
  exact (Nat.add_le_add hl h4).trans_eq (by ring)

end
end A270706.Fourier

namespace A270706.Fourier
open Finset Real Filter Fine
open A270706.Moment (depth magnify magnify_ge level order order_id order_even piece partition_abs)
noncomputable section
set_option exponentiation.threshold 5000

lemma between {t₀ b : ℕ} (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, ∃ T : ℕ, t₀ ≤ T ∧ radius T^b ≤ m ∧ m ≤ radius T^(b+1) := by
  let g := 100*2^depth*b
  have hg : 0 < g := by unfold g; positivity
  let k := t₀ + 2^g
  filter_upwards [eventually_ge_atTop (k^g)] with m hm
  have hex : ∃ t : ℕ, m < t^g := ⟨m+1, (Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow hg.ne' _)⟩
  let t := Nat.find hex
  have hs : m < t^g := Nat.find_spec hex
  have hk : k < t := lt_of_not_ge fun h => hs.not_ge ((Nat.pow_le_pow_left h g).trans hm)
  have ht : 0 < 2^g := by positivity
  have h₀ : t₀ ≤ t-1 := by unfold k at hk;omega
  have ht₁ : 2^g ≤ t-1 := by unfold k at hk;omega
  refine ⟨t-1,h₀,?_,?_⟩
  · rw [radius_id,←pow_mul]
    exact le_of_not_gt (Nat.find_min hex (by omega : t-1 < t))
  rw [pow_succ,radius_id,←pow_mul]
  apply hs.le.trans
  apply (Nat.pow_le_pow_left (show t ≤ (t-1)*2 by omega) g).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (ht₁.trans (Nat.le_self_pow (by decide : 100*2^depth ≠ 0) _))

lemma window_power {a e m u : ℕ} (ha : 1 ≤ a) (hu : 0 < u)
    (hm : m ≤ u^(1600*a+31)) (he : e*u^(400*a) ≤ 4400001440*m*u^5) :
    e^(4*a) ≤ 4400001440^(4*a)*m^(3*a+1) := by
  have h : (1600*a+31)*(a-1) + 5*(4*a) ≤ 400*a*(4*a) := by
    have h1 : a-1+1 = a := by omega
    nlinarith [congrArg (fun x => (1600*a+31)*x) h1]
  apply le_of_mul_le_mul_right _ (show 0 < (u^(400*a))^(4*a) by positivity)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left he (4*a)).trans
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show m^(4*a) = m^(3*a+1)*m^(a-1) by rw [←pow_add,show 3*a+1+(a-1)=4*a by omega],
    mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)).trans
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right hu h

theorem local_bound {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ m : ℕ in atTop, ∀ E : Finset ℕ, (∀ n ∈ E, 3*m ≤ 4*n ∧ n < m) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^(4*a) ≤ 4400001440^(4*a)*m^(3*a+1) := by
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp (tuned_large ha)
  filter_upwards [between (t₀ := t₀) (by omega : 0 < 1600*a+30)] with m h
  obtain ⟨T,hT,hm,hm'⟩ := h
  intro E he hf
  have hu := ht T hT
  exact window_power ha (lt_of_lt_of_le (by decide : 0 < 12000) hu.1) hm'
    (tuned_count ha hu hm hm' he hf)


lemma shrink {u m : ℕ} (hu : 5*u ≤ 4*m) (a : ℕ) :
    10^(4*a)*u^(3*a+1) ≤ 9^(4*a)*m^(3*a+1) := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left (show 10^2*u ≤ 9^2*m by omega) (2*a))
    (Nat.pow_le_pow_left (show u ≤ m by omega) (a+1))
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc,mul_assoc (9^_),←pow_add,←pow_add,
    show 2*(2*a)=4*a by ring,show 2*a+(a+1)=3*a+1 by omega] at h
  exact h

lemma recur {a l h e u m C : ℕ} (hu : 5*u ≤ 4*m) (he : e = l+h)
    (hl : l^(4*a) ≤ C*u^(3*a+1))
    (hh : h^(4*a) ≤ 4400001440^(4*a)*m^(3*a+1))
    (hc : (10*4400001440)^(4*a) ≤ C) :
    e^(4*a) ≤ C*m^(3*a+1) := by
  rcases le_or_gt e (10*h) with h1|h1
  · apply (Nat.pow_le_pow_left h1 (4*a)).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [←mul_assoc,←mul_pow]
    exact Nat.mul_le_mul_right _ hc
  apply le_of_mul_le_mul_left _ (show 0 < 9^(4*a) by positivity)
  rw [←mul_pow]
  apply (Nat.pow_le_pow_left (show 9*e ≤ 10*l by omega) (4*a)).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hl).trans
  rw [mul_left_comm,mul_left_comm (9^_) C]
  exact Nat.mul_le_mul_left _ (shrink hu a)

theorem all_windows {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℕ, ∀ m : ℕ, 0 < m → ∀ E : Finset ℕ, E ⊆ range m →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^(4*a) ≤ C*m^(3*a+1) := by
  obtain ⟨m₀,h₀⟩ := eventually_atTop.mp ((local_bound ha).and (eventually_ge_atTop 20))
  let C := m₀^(4*a) + (10*4400001440)^(4*a)
  refine ⟨C,?_⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm E he hf
    by_cases hs : m < m₀
    · have h := (card_le_card he).trans_eq (card_range _)
      apply (Nat.pow_le_pow_left (h.trans hs.le) (4*a)).trans
      exact (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_right C (pow_pos hm _))
    have hn := (h₀ m (le_of_not_gt hs)).2
    let u := (3*m+3)/4
    let L := E.filter fun n => n < u
    let H := E.filter fun n => ¬n < u
    have hu : 5*u ≤ 4*m := by unfold u;omega
    have h1 := ih u (by omega) (by unfold u;omega) L (fun n h => mem_range.mpr (mem_filter.mp h).2)
      (fun n h => hf n (mem_filter.mp h).1)
    have h2 := (h₀ m (le_of_not_gt hs)).1 H (fun n h =>
      ⟨by have hh : ¬n < u := (mem_filter.mp h).2;unfold u at hh;omega,
      mem_range.mp (he (mem_filter.mp h).1)⟩) (fun n h => hf n (mem_filter.mp h).1)
    exact recur hu (show E.card = L.card + H.card from (card_filter_add_card_filter_not ..).symm)
      h1 h2 (Nat.le_add_left ..)

theorem three_quarters {a : ℕ} (ha : 1 ≤ a) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ, (∀ n ∈ E, n ≤ N) →
      (∀ n ∈ E, ¬DoubleRep n) → E.card^(4*a) ≤ C*N^(3*a+1) := by
  obtain ⟨C,hc⟩ := all_windows ha
  refine ⟨C*2^(3*a+1),fun N hN E he hf => ?_⟩
  rw [mul_assoc,←mul_pow]
  exact hc _ (by omega) E (fun n h => mem_range.mpr (by have := he n h;omega)) hf

end
end A270706.Fourier

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section


def mang (x : ℕ) := ∑ d ∈ Icc 1 x, Λ d / d
def twist (x : ℕ) := ∑ d ∈ Icc 1 x, (chi d:ℝ) * Λ d / d
def V (x : ℕ) := ∑ d ∈ Icc 1 x, (1-(chi d:ℝ)) * Λ d / d

lemma convolution (x : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ j ∈ Icc 1 x, ∑ d ∈ j.divisors, f d (j/d) =
    ∑ d ∈ Icc 1 x, ∑ k ∈ Icc 1 (x/d), f d k := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2,z.1/z.2⟩) (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j,d⟩ h
    obtain ⟨hj,hd⟩ := mem_sigma.mp h
    obtain ⟨hj0,hx⟩ := mem_Icc.mp hj
    have h1 := Nat.pos_of_mem_divisors hd
    have h2 := Nat.le_of_dvd hj0 (Nat.dvd_of_mem_divisors hd)
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hx⟩,mem_Icc.mpr
      ⟨Nat.div_pos h2 h1,Nat.div_le_div_right hx⟩⟩
  · rintro ⟨d,k⟩ h
    obtain ⟨hd,hk⟩ := mem_sigma.mp h
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hk0 : 0 < k := (mem_Icc.mp hk).1
    have hx : d*k ≤ x := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp (mem_Icc.mp hk).2
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd0 hk0,hx⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right ..,(Nat.mul_pos hd0 hk0).ne'⟩⟩
  · rintro ⟨j,d⟩ h
    have hd : d ∣ j := Nat.dvd_of_mem_divisors (mem_sigma.mp h).2
    simp [Nat.mul_div_cancel' hd]
  · rintro ⟨d,k⟩ h
    have hd0 : 0 < d := (mem_Icc.mp (mem_sigma.mp h).1).1
    simp [Nat.mul_div_cancel_left _ hd0]
  · intro z h; rfl


lemma psi (x : ℕ) : ∑ d ∈ Icc 1 x, Λ d ≤ 7*(x:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (show (0:ℝ) ≤ x by positivity)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h
  refine (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide : 0 ≤ 1) le_rfl)
    (fun _ _ _ => by simp)).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]) (by positivity)

lemma log_sum (x : ℕ) :
    (∑ j ∈ Icc 1 x, log j) = ∑ d ∈ Icc 1 x, Λ d * (↑(x/d:ℕ):ℝ) := by
  have h := convolution x (fun d _ => Λ d)
  simpa [vonMangoldt_sum,mul_comm] using h

lemma log_inc {d : ℕ} (hd : 0 < d) :
    (d:ℝ)*(log (↑(d+1:ℕ))-log d) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < (↑(d+1:ℕ):ℝ)/d by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  apply (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ d)).trans
  push_cast
  field_simp
  linarith

lemma factorial_interval (x : ℕ) :
    (x:ℝ)*log x-x ≤ ∑ j ∈ Icc 1 x, log j ∧ ∑ j ∈ Icc 1 x, log j ≤ (x:ℝ)*log x := by
  constructor
  · induction x with
    | zero => simp
    | succ x ih =>
      rw [sum_Icc_succ_top (by omega)]
      by_cases hx : x = 0
      · subst x; norm_num
      have h := log_inc (show 0 < x by omega)
      push_cast at h ⊢
      linarith
  · calc
      _ ≤ ∑ _j ∈ Icc 1 x, log x := sum_le_sum fun j hj =>
        Real.log_le_log (by exact_mod_cast (mem_Icc.mp hj).1) (by exact_mod_cast (mem_Icc.mp hj).2)
      _ = _ := by simp


lemma floor_bounds {d x : ℕ} (hd : 0 < d) :
    (↑(x/d:ℕ):ℝ)*d ≤ x ∧ (x:ℝ) ≤ (↑(x/d:ℕ)+1:ℝ)*d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self x d
  · have : x ≤ (x/d+1)*d := by
      rw [add_mul,one_mul,mul_comm (x/d)]
      have := Nat.mod_add_div x d
      have := Nat.mod_lt x hd
      omega
    exact_mod_cast this

lemma mang_diff {x : ℕ} (hx : 0 < x) : |mang x - log x| ≤ 7 := by
  obtain ⟨h1,h2⟩ := factorial_interval x
  rw [log_sum] at h1 h2
  have h : (∑ d ∈ Icc 1 x, Λ d * (↑(x/d:ℕ):ℝ)) ≤ mang x*x ∧
      mang x*x ≤ (∑ d ∈ Icc 1 x, Λ d * (↑(x/d:ℕ):ℝ)) + ∑ d ∈ Icc 1 x, Λ d := by
    rw [mang,sum_mul,←sum_add_distrib]
    constructor <;> apply sum_le_sum <;> intro d hd
    · have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc]
      exact mul_le_mul_of_nonneg_left (floor_bounds hd0).1 (by simp)
    · have hd0 : 0 < d := (mem_Icc.mp hd).1
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),←mul_add_one,mul_assoc]
      exact mul_le_mul_of_nonneg_left (floor_bounds hd0).2 (by simp)
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ (by positivity : 0 < (x:ℝ)) <;> nlinarith [psi x]


def w (n : ℕ) := log n / (n:ℝ)
def U (x : ℕ) := ∑ j ∈ Icc 1 x, (chi j:ℝ)*w j
def partialSum (x : ℕ) := U x - charSum x * w x

lemma w_bds (n : ℕ) : 0 ≤ w n ∧ w n ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn,w]
  have h : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact ⟨div_nonneg (Real.log_nonneg h) (by positivity),
    (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
      (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (n:ℝ))])⟩

lemma w_drop {n : ℕ} (hn : 3 ≤ n) : w (n+1) ≤ w n := by
  have hn0 : 0 < n := by omega
  have h : 1 ≤ log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hl := log_inc hn0
  rw [w,w,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at hl ⊢
  linarith

lemma partial_step (n : ℕ) : partialSum (n+1) =
    partialSum n + charSum n * (w n - w (n+1)) := by
  rw [partialSum,partialSum,U,U,sum_Icc_succ_top (by omega),charSum_step,Int.cast_add]
  ring

lemma partial_bds (n : ℕ) : |partialSum n| + 2*w n ≤ 8 := by
  induction n with
  | zero => simp [partialSum,U,w]
  | succ n ih =>
    rw [partial_step]
    have h1 := (abs_add_le (partialSum n) ((charSum n:ℝ)*(w n - w (n+1))))
    rw [abs_mul,abs_of_nonneg (charSum_bds n).1] at h1
    by_cases h : 3 ≤ n
    · rw [abs_of_nonneg (sub_nonneg.mpr (w_drop h))] at h1
      linarith [mul_le_mul_of_nonneg_right (charSum_bds n).2 (sub_nonneg.mpr (w_drop h))]
    have h0 : |partialSum n| ≤ n + (2:ℝ) := by
      unfold partialSum
      apply (abs_sub ..).trans
      apply add_le_add
      · have hb : ∑ j ∈ Icc 1 n, |(chi j:ℝ)*w j| ≤ ∑ _j ∈ Icc 1 n, (1:ℝ) := by
          apply sum_le_sum
          intro j _
          rw [abs_mul,abs_of_nonneg (w_bds j).1]
          exact mul_le_one₀ (chi_abs _) (w_bds _).1 (w_bds _).2
        simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at hb
        exact (abs_sum_le_sum_abs ..).trans hb
      · rw [abs_mul,abs_of_nonneg (charSum_bds n).1,abs_of_nonneg (w_bds n).1]
        exact (mul_le_of_le_one_right (charSum_bds n).1 (w_bds n).2).trans (charSum_bds n).2
    have h2 : |w n-w (n+1)| ≤ 1 := abs_le.mpr (by constructor <;> linarith [w_bds n,w_bds (n+1)])
    have h3 : (n:ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
    linarith [w_bds (n+1),mul_le_mul (charSum_bds n).2 h2 (abs_nonneg _) (by norm_num)]

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

lemma U_bds (x : ℕ) : |U x| ≤ 10 := by
  have h := partial_bds x
  unfold partialSum at h
  have hg := mul_le_mul_of_nonneg_right (charSum_bds x).2 (w_bds x).1
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (show |U x-(charSum x:ℝ)*w x| ≤ 8-2*w x by linarith)),
    mul_nonneg (charSum_bds x).1 (w_bds x).1, w_bds x]

lemma twist_id (x : ℕ) :
    U x = ∑ d ∈ Icc 1 x, (chi d:ℝ)*Λ d/d * mainWeight 1 (x/d) := by
  let f (d k : ℕ) := ((chi d:ℝ)*Λ d/d) * ((chi k:ℝ)/k)
  have he : denoms 1 = fun n => Icc 1 n := by ext; simp [denoms]
  simp only [mainWeight,he,mul_sum]
  rw [←convolution x f]
  refine sum_congr rfl fun j hj => ?_
  have hj0 : 0 < j := (mem_Icc.mp hj).1
  dsimp only [w]
  rw [←vonMangoldt_sum,sum_div,mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd0 := Nat.pos_of_mem_divisors hd
  have hv : d*(j/d) = j := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hc : (chi j:ℝ) = (chi d:ℝ)*chi (j/d) := by
    rw [←Int.cast_mul,←chi_mul,hv]
  unfold f
  rw [hc,div_mul_div_comm,←Nat.cast_mul,hv]
  ring

lemma twist_cost {d x : ℕ} (hd : 0 < d) (hx : d ≤ x) :
    |(chi d:ℝ)*Λ d/d * (mainWeight 1 x-mainWeight 1 (x/d))| * x ≤ 4 * Λ d := by
  have hh := Nat.div_pos hx hd
  have h1 : (x:ℝ) ≤ 2*↑(x/d:ℕ)*d := by
    apply (floor_bounds hd).2.trans
    have : (1:ℝ) ≤ ↑(x/d:ℕ) := by exact_mod_cast hh
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hw := Smooth.weight_near hh (Nat.div_le_self x d)
  have hl : 0 ≤ Λ d := by simp
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg hl,Nat.abs_cast]
  apply (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_of_le_one_left hl (chi_abs d)) (by positivity)) hw (abs_nonneg _) (by positivity))
    h1 (by positivity) (by positivity)).trans
  field_simp
  exact le_of_eq (by ring)

lemma twist_small {x : ℕ} (hx : 0 < x) : |twist x| ≤ 76 := by
  have hh : |twist x*mainWeight 1 x-U x| ≤ 28 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (x:ℝ))
    rw [twist,twist_id,sum_mul,←sum_sub_distrib]
    simp_rw [←mul_sub]
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity : 0 ≤ (x:ℝ))).trans
    rw [sum_mul]
    apply (sum_le_sum fun d hd => twist_cost (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans
    rw [←mul_sum]
    linarith [psi x]
  have hi := U_bds x
  have hl : |twist x*mainWeight 1 x| ≤ 38 := by
    rw [abs_le] at *
    constructor <;> linarith
  rw [abs_mul,abs_of_nonneg (by linarith [(weight_interval hx).1] : 0 ≤ mainWeight 1 x)] at hl
  linarith [mul_le_mul_of_nonneg_left (weight_interval hx).1 (abs_nonneg (twist x))]

lemma estimate {x : ℕ} (hx : 0 < x) : |V x - log x| ≤ 83 := by
  have h : V x = mang x - twist x := by
    rw [V,mang,twist,←sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [h,abs_le]
  constructor <;> linarith [abs_le.mp (twist_small hx),abs_le.mp (mang_diff hx)]


def W (B : ℕ) := V B + 84

lemma W_bds {x : ℕ} (hx : 0 < x) : 1+log x ≤ W x ∧ W x ≤ log x + 167 := by
  unfold W
  constructor <;> linarith [abs_le.mp (estimate hx)]

lemma W_pos (x : ℕ) : 1 ≤ W x := by
  by_cases hx : x = 0
  · simp [hx,W,V]
  have h1 : (1:ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  exact (le_add_of_nonneg_right (Real.log_nonneg h1)).trans (W_bds (by omega : 0 < x)).1

lemma W_step (p : ℕ) : W (p+1) = W p + (1-(chi (p+1):ℝ)) * Λ (p+1) / (↑(p+1:ℕ):ℝ) := by
  rw [W,W,V,V,sum_Icc_succ_top (by omega)]
  ring

lemma W_mono : Monotone W := by
  apply monotone_nat_of_le_succ
  intro p
  rw [W_step]
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr
    ((le_abs_self _).trans (chi_abs _))) (by simp)) (by positivity))

lemma jump {p : ℕ} (hp : Inert (p+1)) :
    W (p+1) = W p + 2 * log (↑(p+1:ℕ):ℝ) / (↑(p+1:ℕ):ℝ) := by
  have hχ : chi (p+1) = -1 := by
    obtain ⟨_,h⟩ := hp
    unfold chi;split_ifs <;> omega
  rw [W_step,vonMangoldt_apply_prime hp.1,hχ]
  push_cast
  ring

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def F (A w L : ℝ) := 10^10*w^9*(w+A)/L^10

lemma F_pos {A w L : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hl : 0 < L) :
    0 ≤ F A w L := by unfold F; positivity

lemma F_mono {A w u L : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hl : 0 < L) (hu : w ≤ u) :
    F A w L ≤ F A u L := by
  have : 0 < u := by linarith
  unfold F
  gcongr

lemma F_initial {A w N : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hn : 1 ≤ N) :
    A ≤ N*F A w (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(10:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (10:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/10)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have hh : 1+log N ≤ t*10 := by linarith
  have h1 := pow_le_pow_left₀ hl'.le hh 10
  rw [mul_pow,show t^10=N from ht] at h1
  rw [F,←mul_div_assoc,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h1 ha).trans
  rw [mul_comm A,←mul_assoc N,←mul_assoc N,mul_assoc (N * 10^10)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_add_of_nonneg_left (by linarith : 0 ≤ w) : A ≤ w+A).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hw))

lemma F_short {A w L : ℝ} (ha : 0 ≤ A) (hl : 0 < L) (hw : 1 ≤ w)
    (h : L ≤ 10*w) : 1 ≤ F A w L := by
  rw [F,le_div_iff₀ (by positivity),one_mul]
  apply (pow_le_pow_left₀ hl.le h 10).trans
  rw [mul_pow,pow_succ w 9,←mul_assoc]
  gcongr
  linarith

lemma F_long {A w L d : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hd : 0 ≤ d)
    (h : 10*d < L) : F A w (L-d) ≤ 3*F A w L := by
  have h1 : 0 < L := by linarith
  have h2 : 0 < L-d := by linarith
  rw [F,F,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_assoc (3:ℝ),mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := pow_le_pow_left₀ h1.le (show L ≤ 10/9*(L-d) by linarith) 10
  rw [mul_pow] at he
  exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

lemma F_grow {A w u L p : ℝ} (ha : 0 ≤ A) (hw : 1 ≤ w) (hl : 0 < L)
    (hp : 100 ≤ p) (h : w*(1+19/(10*p)) ≤ u) :
    (1+17/p)*F A w L ≤ F A u L := by
  have hp0 : 0 < p := by linarith
  have hi : 1+17/p ≤ (1+19/(10*p))^9 := by
    have hj := one_add_mul_le_pow (a := 19/(10*p)) (by
      have : (0:ℝ) < 19/(10*p) := by positivity
      linarith) 9
    apply le_trans _ hj
    push_cast;field_simp;linarith
  have hu : w ≤ u := (le_mul_of_one_le_right (by linarith) (by
    have : (0:ℝ) < 19/(10*p) := by positivity
    linarith)).trans h
  have hu0 : 0 < u := by linarith
  rw [F,F,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←mul_assoc,←mul_assoc,mul_comm _ ((10:ℝ)^10),mul_assoc ((10:ℝ)^10)]
  apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ w^9)).trans
  rw [←mul_pow]
  gcongr


lemma factor {f g t p : ℝ} (hf : 0 ≤ f) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hp : 100 ≤ p) (h : (1+17/p)*f ≤ g) :
    (1+3*t)*f ≤ (1-t)*g ∧ (1 ≤ g → 1+f ≤ (1-t)*(1+g)) := by
  have hp0 : 0 < p := by linarith
  have ht4 : t ≤ 4/p := (le_div_iff₀ hp0).mpr htp
  have hh : t ≤ 1/25 := by nlinarith
  have hi : 4*t ≤ (1-t)*(17/p) := by
    rw [←mul_div_assoc,le_div_iff₀ hp0]
    linarith
  have h1 : (1+3*t)*f ≤ (1-t)*g := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by linarith))
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) hf
  refine ⟨h1,fun hg => ?_⟩
  by_cases hn : 1/2 ≤ f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-t by linarith)]

lemma density_min (n : ℕ) {s : Finset ℕ} (hs : admissible s) :
    1 ≤ 5^s.card*density n s := by
  rw [density,←prod_const,←prod_mul_distrib]
  refine one_le_prod ?_
  intro p hp
  have hb := roots_bound (n := n) (hs p hp).1 (hs p hp).2
  have h1 : ((rootsAt n p).card:ℝ) ≤ 4 := by exact_mod_cast hb
  have h2 : (5:ℝ) ≤ p := by exact_mod_cast (hs p hp).2
  have h3 : (0:ℝ) < p := by linarith
  field_simp;linarith


lemma initial_sieve {B n X M a : ℕ} (hM : 0 < M) (hX : M ≤ X)
    (hc : ∀ p ∈ small B, M.Coprime p)
    {A : ℝ} (ha : (25:ℝ)^(small B).card ≤ A) :
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * F A (W B) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  apply (sieve_estimate n X _ (small_admissible _) M a hM hc).trans
  have h1 := density_min n (small_admissible B)
  have h2 := ha.trans (F_initial ((by positivity : (0:ℝ) ≤ 25^(small B).card).trans ha)
    (W_pos B) hn)
  rw [mul_right_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_right h2 (density_pos (small_admissible B) n).le)
  rw [show (25:ℝ)=5*5 by norm_num,mul_pow,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h1

lemma growth {p : ℕ} (hp : Inert (p+1)) (hl : 4000 ≤ log (↑(p+1:ℕ))) :
    W p*(1+19/(10*(↑(p+1:ℕ):ℝ))) ≤ W (p+1) := by
  have hb := (W_mono (Nat.le_succ p)).trans (W_bds (Nat.succ_pos p)).2
  rw [jump hp,mul_add,mul_one]
  gcongr
  field_simp
  linarith

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

lemma shrink_short {a b T t f F : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hT : 0 ≤ T) (ht : 0 ≤ 1-t) (hF : 1 ≤ F)
    (hb : |b-T| ≤ T*f) (he : 1+f ≤ (1-t)*(1+F)) :
    |a - T*(1-t)| ≤ T*(1-t)*F := by
  rw [abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left hF (mul_nonneg hT ht)
    linarith [mul_nonneg hT ht]
  · linarith [(abs_le.mp hb).2,mul_le_mul_of_nonneg_left he hT]

lemma shrink_long {a b T p f F : ℝ} (s : Finset ℕ) (g : ℕ → ℝ)
    (hT : 0 ≤ T) (hb : |b-T| ≤ T*f)
    (hg : ∀ i ∈ s, |g i - T/p| ≤ T/p*(3*f))
    (ha : a + ∑ j ∈ s, g j = b)
    (he : (1+3*((s.card:ℝ)/p))*f ≤ (1-(s.card:ℝ)/p)*F) :
    |a - T*(1-(s.card:ℝ)/p)| ≤ T*(1-(s.card:ℝ)/p)*F := by
  have h : |∑ i ∈ s, (g i-T/p)| ≤ (s.card:ℝ)*(T/p*(3*f)) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa [nsmul_eq_mul] using sum_le_sum hg
  have h1 : a - T*(1-(s.card:ℝ)/p) = b-T-∑ i ∈ s, (g i-T/p) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← ha]
    ring
  rw [h1]
  refine (abs_sub ..).trans ((add_le_add hb h).trans ?_)
  convert mul_le_mul_of_nonneg_left he hT using 1 <;> ring
def sieved (n X B : ℕ) (A : ℝ) := ∀ M a : ℕ, 0 < M → M ≤ X →
    (∀ p ∈ small B, M.Coprime p) →
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * F A (W B) (1+log ((X:ℝ)/M))

lemma sieved_step {n X B : ℕ} {A : ℝ} (ha : 0 ≤ A) (ih : sieved n X B A)
    (hp7 : 100 ≤ B+1) (hlog : 4000 ≤ log (↑(B+1:ℕ))) :
    sieved n X (B+1) A := by
  intro M a hM hX hc
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  have hl : 0 < 1+log ((X:ℝ)/M) := by linarith [Real.log_nonneg hn]
  by_cases hi : Inert (B+1)
  · have he : small (B+1) = insert (B+1) (small B) := by
      ext q
      rw [small_spec,mem_insert,small_spec]
      by_cases h : q = B+1
      · subst q; exact iff_of_true ⟨le_rfl,hi,by omega⟩ (Or.inl rfl)
      · constructor
        · exact fun hq => Or.inr ⟨by have := hq.1;omega,hq.2⟩
        · exact fun hq => ⟨by have := (hq.resolve_left h).1;omega,(hq.resolve_left h).2⟩
    rw [he] at hc ⊢
    let p := B+1
    let s := small B
    have hp : p.Prime := hi.1
    have hmax (q : ℕ) (hq : q ∈ s) : q < p := Nat.lt_succ_iff.mpr (small_spec.mp hq).1
    have hne : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hco := hc p (mem_insert_self ..)
    have hcc : ∀ q ∈ s, M.Coprime q := fun q hq => hc q (mem_insert_of_mem hq)
    have hcp : ∀ q ∈ s, (M*p).Coprime q := by
      intro q hq
      exact Nat.coprime_mul_iff_left.mpr ⟨hcc q hq,
        (Nat.coprime_primes hp (small_spec.mp hq).2.1.1).mpr (hmax q hq).ne'⟩
    let N := (X:ℝ)/M
    let L := 1+log N
    let T := N*density n s
    let t := ((rootsAt n p).card:ℝ)/p
    have h7 : (100:ℝ) ≤ p := by exact_mod_cast hp7
    have hp0 : (0:ℝ) < p := by linarith
    have ht : 0 ≤ t := by unfold t; positivity
    have htp : t*p ≤ 4 := by
      unfold t
      rw [div_mul_cancel₀ _ hp0.ne']
      exact_mod_cast roots_bound hp (by unfold p;omega)
    have ht1 : 0 ≤ 1-t := by nlinarith
    have hn0 : 0 < N := by unfold N; linarith
    have hT : 0 ≤ T := mul_nonneg hn0.le (density_pos (small_admissible B) n).le
    have hrel := F_grow ha (W_pos B) hl h7 (growth hi hlog)
    have hfac := factor (F_pos ha (W_pos B) hl) ht htp h7 hrel
    have hmain : (X:ℝ)/M * density n (insert p s) = T*(1-t) := by
      unfold T t N density
      rw [prod_insert hne]
      ring
    rw [hmain]
    have hprev := ih M a hM hX hcc
    by_cases hshort : L ≤ 10*W p
    · have hF := F_short ha hl (W_pos p) hshort
      apply shrink_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco hp.pos n X a s
      change (survivors n X (insert p s) M a).card ≤ (survivors n X s M a).card
      omega
    · have hlarge : 10*log p < L := by linarith [(W_bds hp.pos).1]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          change 4000 ≤ log p at hlog
          linarith
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X s (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine shrink_long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
      · intro j _
        have hj := ih (M*p) (Nat.chineseRemainder hco a j).val (Nat.mul_pos hM hp.pos) hxl hcp
        have e : (X:ℝ)/(M*p:ℕ)*density n (small B) = T/p := by
          unfold T N s; rw [Nat.cast_mul]; ring
        have el : 1+log ((X:ℝ)/(M*p:ℕ)) = L - log p := by
          rw [Nat.cast_mul,← div_div, Real.log_div hn0.ne' hp0.ne']
          exact (add_sub_assoc ..).symm
        rw [e,el] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left
          (F_long ha (W_pos B) (Real.log_nonneg (by linarith)) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a s
  · have he : small (B+1) = small B := by
      ext q
      rw [small_spec,small_spec]
      by_cases h : q = B+1
      · simp [h,hi]
      · have : q ≤ B+1 ↔ q ≤ B := by omega
        rw [this]
    rw [he] at hc ⊢
    exact (ih M a hM hX hc).trans (mul_le_mul_of_nonneg_left
      (F_mono ha (W_pos B) hl (W_mono (Nat.le_succ B)))
      (mul_nonneg (by positivity) (density_pos (small_admissible _) n).le))

def accurate (B : ℕ) := ∀ n X M a : ℕ, 0 < M → M*B^14 ≤ X →
    (∀ p ∈ small B, M.Coprime p) →
    |((survivors n X (small B) M a).card : ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * (1/25)

lemma F_small {A : ℝ} (ha : 0 ≤ A) {B : ℕ} (hb : 0 < B)
    (hh : 16700 ≤ log B) (ha' : 100*A ≤ log B)
    {N : ℝ} (hn : (B:ℝ)^14 ≤ N) : F A (W B) (1+log N) ≤ 1/25 := by
  have h := Real.log_le_log (by positivity : 0 < (B:ℝ)^14) hn
  rw [Real.log_pow] at h
  push_cast at h
  have hl : 0 < 1+log N := by linarith
  have hw := (W_bds hb).2
  have h0 := W_pos B
  have hd : 0 < log B := by linarith
  have h1 : W B ≤ 101/100 * log B := by linarith
  have h2 : W B + A ≤ 102/100 * log B := by linarith
  rw [F,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 10^10*(101/100*log B)^9*(102/100 * log B) := by gcongr
    _ ≤ (1/25)*(14*log B)^10 := by ring_nf;gcongr _ * ?_;norm_num
    _ ≤ _ := by gcongr; linarith

lemma sieve_large : ∀ᶠ B : ℕ in atTop, accurate B := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop 100).and
    (hl.eventually (eventually_ge_atTop 4000)))
  let A := (25:ℝ)^(small b).card
  have ha : 0 ≤ A := by unfold A;positivity
  have h (n X B : ℕ) (hB : b ≤ B) : sieved n X B A := by
    induction B, hB using Nat.le_induction with
    | base => exact fun _ _ hM hX hc => initial_sieve hM hX hc le_rfl
    | succ B hB ih =>
      have hh := hb (B+1) (by omega)
      exact sieved_step ha ih hh.1 hh.2
  filter_upwards [eventually_ge_atTop b,hl.eventually (eventually_ge_atTop 16700),
    hl.eventually (eventually_ge_atTop (100*A))] with B hB h1 h2
  intro n X M a hM hX hc
  have hpos : 0 < B := lt_of_lt_of_le (by decide : 0 < 100) (hb B hB).1
  have hM' := (Nat.le_mul_of_pos_right M (pow_pos hpos 14)).trans hX
  apply (h n X B hB M a hM hM' hc).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (density_pos (small_admissible _) n).le)
  apply F_small ha hpos h1 h2
  rw [le_div_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm]
  exact_mod_cast hX

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def fee (t p : ℕ) := 1 - log p/(168*log t)
def excess (t j : ℕ) := small (t^j) \ small (t^4)

lemma excess_spec {t j p : ℕ} : p ∈ excess t j ↔
    p ≤ t^j ∧ Inert p ∧ 5 < p ∧ t^4 < p := by
  change p ∈ (small (t^j) \ small (t^4) : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,small_spec]
  constructor
  · rintro ⟨⟨h,i,j⟩,k⟩
    exact ⟨h,i,j,lt_of_not_ge fun e => k (small_spec.mpr ⟨e,i,j⟩)⟩
  · rintro ⟨h,i,j,k⟩
    exact ⟨⟨h,i,j⟩,fun e => k.not_ge (small_spec.mp e).1⟩

lemma log_scale {t j : ℕ} (ht : 1 < t) (hj : j ≤ 168) {p : ℕ} (hp : p ∈ excess t j) :
    0 ≤ fee t p := by
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  rw [fee,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  obtain ⟨hle,_,hp,_⟩ := excess_spec.mp hp
  have hh := Real.log_le_log (by positivity : 0 < (p:ℝ))
    (show (p:ℝ) ≤ (t:ℝ)^168 by exact_mod_cast hle.trans (Nat.pow_le_pow_right (by omega) hj))
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

def price (j : ℕ) := 1/(j:ℝ)-1/168

lemma fee_point {t j p : ℕ} (ht : 1 < t) (hj : 4 ≤ j) (_hj' : j < 168)
    (hp : p ∈ excess t (j+1) \ excess t j) :
    fee t p / p ≤ price j / (2*log t) * ((1-(chi p:ℝ))*Λ p/p) := by
  obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp hp1
  have h0 : 0 < (p:ℝ) := by positivity
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 : t^j < p := lt_of_not_ge fun h => hp2 (excess_spec.mpr ⟨h,hi,hp5,hlo⟩)
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h2.le)
  rw [Real.log_pow] at h3
  have hχ : chi p = -1 := by obtain ⟨_,h⟩ := hi;unfold chi;split_ifs <;> omega
  rw [fee,price,vonMangoldt_apply_prime hi.1,hχ,Int.cast_neg,Int.cast_one]
  have hj0 : (0:ℝ) < j := by positivity
  field_simp
  linarith

lemma price_pos {j : ℕ} (hj : 4 ≤ j) (hj' : j < 168) : 0 ≤ price j :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj'.le))

lemma V_nonneg (p : ℕ) : 0 ≤ (1-(chi p:ℝ))*Λ p/p :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans (chi_abs _))) (by simp))
    (by positivity)

lemma band_V {t j : ℕ} (ht : 1 < t) (_hj : 4 ≤ j) (hl : 16600 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, (1-(chi p:ℝ))*Λ p/p) ≤ 101/100*log t := by
  have h1 : Icc 1 (t^j) ⊆ Icc 1 (t^(j+1)) := Icc_subset_Icc le_rfl
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : excess t (j+1) \ excess t j ⊆ Icc 1 (t^(j+1)) \ Icc 1 (t^j) := by
    intro p h
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp h
    obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp hp1
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,fun h =>
      hp2 (excess_spec.mpr ⟨(mem_Icc.mp h).2,hi,hp5,hlo⟩)⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => V_nonneg p)).trans
  have ht0 : 0 < t := by omega
  have h2 := abs_le.mp (estimate (pow_pos ht0 (j+1)))
  have h3 := abs_le.mp (estimate (pow_pos ht0 j))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_succ] at h2
  rw [Nat.cast_pow,Real.log_pow] at h3
  have hh : (∑ p ∈ Icc 1 (t^(j+1)) \ Icc 1 (t^j), (1-(chi p:ℝ))*Λ p/p) +
      V (t^j) = V (t^(j+1)) := sum_sdiff h1
  linarith


lemma band_fee {t j : ℕ} (ht : 1 < t) (hj : 4 ≤ j) (hj' : j < 168) (hl : 16600 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, fee t p / p) ≤ price j * (101/200) := by
  have hh := sum_le_sum (s := excess t (j+1) \ excess t j) fun p hp => fee_point ht hj hj' hp
  rw [←mul_sum] at hh
  have ht0 : 0 < log t := by linarith
  have h1 := price_pos hj hj'
  apply (hh.trans (mul_le_mul_of_nonneg_left (band_V ht hj hl) (by positivity))).trans
  field_simp
  exact le_of_eq (by ring)

def steps (i : ℕ) := (10000+(i+4)-1)/(i+4)

lemma steps_eval : ∑ i ∈ range 164, steps i = 38728 := by decide +kernel

lemma step_upper (i : ℕ) : 1/(↑(i+4:ℕ):ℝ) ≤ (steps i:ℝ)/10000 := by
  have he : 10000 ≤ steps i * (i+4) := by
    have h := Nat.mod_add_div (10000+(i+4)-1) (i+4)
    have h1 := Nat.mod_lt (10000+(i+4)-1) (by omega : 0 < i+4)
    rw [mul_comm (i+4)] at h
    unfold steps
    omega
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast he

lemma price_bound : (∑ i ∈ range 164, price (i+4)) ≤ 29/10 := by
  have h := sum_le_sum (s := range 164) (fun i _ => step_upper i)
  rw [←sum_div,←Nat.cast_sum,steps_eval] at h
  unfold price
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  norm_num at h ⊢

lemma sum_fees {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) :
    ∑ p ∈ excess t 168, fee t p/p ≤ (29/10)*(101/200) := by
  have hh (i : ℕ) (hi : i ≤ 164) :
      ∑ p ∈ excess t (i+4), fee t p/p ≤ (∑ j ∈ range i, price (j+4)) * (101/200) := by
    induction i with
    | zero => simp [excess]
    | succ i ih =>
      have hs : excess t (i+4) ⊆ excess t (i+1+4) := by
        intro p hp
        obtain ⟨h1,h2⟩ := excess_spec.mp hp
        exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
      rw [←sum_sdiff hs,sum_range_succ,add_mul,add_comm (_ * _) (_ * _)]
      exact add_le_add (band_fee ht (by omega : 4 ≤ i+4) (by omega) hl) (ih (by omega))
  exact (hh 164 le_rfl).trans (mul_le_mul_of_nonneg_right price_bound (by norm_num))

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def extent (t : ℕ) := 5*t^224
def candidates (n t a : ℕ) := survivors n (extent t) (small (t^4)) 5 a
def expected (n t : ℕ) := (extent t:ℝ)/5*density n (small (t^4))
def charge (n t i : ℕ) := ∑ p ∈ excess t 168, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0
lemma expected_pos {t : ℕ} (ht : 1 < t) (n : ℕ) : 0 < expected n t := by
  rw [expected]
  exact mul_pos (by unfold extent;positivity) (density_pos (small_admissible _) _)

lemma share_coprime (B : ℕ) : ∀ q ∈ small B, Nat.Coprime 5 q := by
  intro q hq
  obtain ⟨_,h,h5⟩ := small_spec.mp hq
  exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne

lemma bulk {t : ℕ} (ht : 1 < t) (hs : accurate (t^4)) (n a : ℕ) :
    (24/25)*expected n t ≤ (candidates n t a).card := by
  have he : 5*(t^4)^14 ≤ extent t := by
    rw [extent,←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hh := hs n _ _ a (by decide) he (share_coprime _)
  rw [show (↑(5:ℕ):ℝ) = 5 by norm_num] at hh
  rw [candidates,expected]
  linarith [(abs_le.mp hh).1]

lemma incidence {t p : ℕ} (ht : 1 < t) (hs : accurate (t^4)) (hp : p ∈ excess t 168) (n a : ℕ) :
    (((candidates n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (26/25)*expected n t*4/p := by
  classical
  obtain ⟨hp1,hpi,hp5,hp4⟩ := excess_spec.mp hp
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (t^4), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 5*p*(t^4)^14 ≤ extent t := by
    rw [mul_assoc,←pow_mul,extent]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hp1).trans
    rw [←pow_add]
  let r (j : ℕ) := survivors n (extent t) (small (t^4)) (5*p) (Nat.chineseRemainder hco a j).val
  have hr (j) : ((r j).card:ℝ) ≤ (26/25)*expected n t/p := by
    have h := hs n (extent t) (5*p) (Nat.chineseRemainder hco a j).val (by positivity) hlen hc
    have h' : (extent t:ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (t^4)) = expected n t/p := by
      rw [expected,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [(abs_le.mp h).2]
  have he : ((candidates n t a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (extent t) (insert p (small (t^4))) 5 a := by
    ext i
    simp only [candidates,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := candidates n t a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (extent t) (insert p (small (t^4))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (candidates n t a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((candidates n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := expected_pos ht n
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le


lemma charge_pos {t : ℕ} (ht : 1 < t) (n i : ℕ) : 0 ≤ charge n t i := by
  refine sum_nonneg fun p hp => ?_
  split
  · exact log_scale ht le_rfl hp
  · exact le_rfl

lemma charge_bound {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : accurate (t^4))
    (n a : ℕ) : ∑ i ∈ candidates n t a, charge n t i ≤ (61/10)*expected n t := by
  have hpos := expected_pos ht n
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ excess t 168, (26/25)*expected n t*4*(fee t p/p) := by
      apply sum_le_sum
      intro p hp
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_div_left_comm]
      apply le_trans (mul_le_mul_of_nonneg_right (incidence ht hs hp n a) (log_scale ht le_rfl hp))
      exact le_of_eq (by ring)
    _ ≤ (26/25)*expected n t*4*((29/10)*(101/200)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_fees ht hl) (by positivity)
    _ ≤ _ := by linarith

open scoped Classical in
def light (n t a : ℕ) := (candidates n t a).filter fun i => charge n t i < 33/5

lemma many_light {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : accurate (t^4))
    (n a : ℕ) : (3/100)*expected n t ≤ (light n t a).card := by
  classical
  let S := candidates n t a
  have h : ∑ i ∈ S \ light n t a, (33/5:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show S \ light n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (charge_bound ht hl hs n a)
  have hs' : light n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [bulk ht hs n a,expected_pos ht n]

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section
set_option exponentiation.threshold 5000

open Fine
def multiples (n X q : ℕ) := (range X).filter (fun i : ℕ => (q:ℤ) ∣ shift n (i+1))
def repeats (n t : ℕ) := (excess t 168).biUnion (fun p => multiples n (extent t) (p^2))
def defects (n t : ℕ) := (excess t 168).filter fun p => p ∣ discr n

lemma multiple_bound {n X q : ℕ} (hq : 0 < q) (hc : (rootsAt n q).card ≤ 4) :
    ((multiples n X q).card:ℝ) ≤ 4*((X:ℝ)/q)+4 := by
  have hh := (abs_le.mp (incidences_error hq n X 0)).2
  have h1 : incidences n q X 0 = ((multiples n X q).card:ℝ) := by
    simp only [incidences,hitShift,multiples,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,zero_add]
  rw [h1] at hh
  have h2 : ((rootsAt n q).card:ℝ) ≤ 4 := by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (X:ℝ)/q by positivity)]

lemma repeat_one {n t p : ℕ} (hp : p ∈ excess t 168) (ht : 1 < t) :
    ((multiples n (extent t) (p^2)).card:ℝ) ≤
      (4*(extent t:ℝ)/(t:ℝ)^4*(1/(p:ℝ)) + 4) +
      (if p ∣ discr n then 4*(extent t:ℝ)/(t:ℝ)^4 else 0) := by
  obtain ⟨_,hi,h5,hle⟩ := excess_spec.mp hp
  have hle' : (t:ℝ)^4 ≤ p := by exact_mod_cast hle.le
  split
  · have hs : multiples n (extent t) (p^2) ⊆ multiples n (extent t) p := by
      intro i h
      obtain ⟨hi,h⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi, dvd_trans (by push_cast;exact dvd_pow_self _ (by decide)) h⟩
    have h := multiple_bound (X := extent t) hi.1.pos (roots_bound (n := n) hi.1 h5.le)
    have h' := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans h
    have h2 : 4*((extent t:ℝ)/p) ≤ 4*(extent t:ℝ)/(t:ℝ)^4 := by rw [←mul_div_assoc];gcongr
    linarith [show (0:ℝ) ≤ 4*(extent t:ℝ)/(t:ℝ)^4*(1/(p:ℝ)) by positivity]
  · rename_i h
    apply (multiple_bound (by positivity) (good_roots hi.1 h 2)).trans
    rw [add_zero,Nat.cast_pow,←mul_div_assoc,mul_one_div,←div_mul_eq_div_div,sq (p:ℝ)]
    gcongr

lemma defect_size {n t : ℕ} (ht : 12000 ≤ t) (hn : n < t^2020) :
    (defects n t).card ≤ 4041 := by
  have hd : 0 < discr n := by unfold discr;positivity
  have hs : defects n t ⊆ (discr n).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(excess_spec.mp (mem_filter.mp hp).1).2.1.1,
      (mem_filter.mp hp).2,hd.ne'⟩
  have hh : ∏ _p ∈ defects n t, t ≤ ∏ p ∈ defects n t, p := by
    apply prod_le_prod'
    intro p hp
    exact (Nat.le_self_pow (by decide : 4 ≠ 0) _).trans (excess_spec.mp (mem_filter.mp hp).1).2.2.2.le
  rw [prod_const] at hh
  have hd' := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd (discr n))
  exact (Nat.pow_le_pow_iff_right (show 1 < t by omega)).mp
    (hh.trans ((Nat.le_of_dvd hd hd').trans (discr_size ht hn)))



lemma repeat_bound {n t : ℕ} (ht : 100000 ≤ t) (hn : n < t^2020) :
    (repeats n t).card ≤ t^222 := by
  have h1 : 1 < t := by omega
  have h2 : (100000:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (1:ℝ) ≤ t := by linarith
  have hs : excess t 168 ⊆ Icc 1 (t^168) := by
    intro p hp
    exact mem_Icc.mpr ⟨(excess_spec.mp hp).2.1.1.pos,(excess_spec.mp hp).1⟩
  have hh : ((excess t 168).card:ℝ) ≤ (t:ℝ)^168 := by
    have := card_le_card hs
    simp at this
    exact_mod_cast this
  have hd : ((defects n t).card:ℝ) ≤ 4041 := by exact_mod_cast defect_size (by omega) hn
  have h := sum_le_sum (s := excess t 168) fun p hp => repeat_one (n := n) hp h1
  rw [←Nat.cast_sum,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,←sum_filter,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,←defects] at h
  have h0 := sum_recip hs
  rw [Nat.cast_pow,Real.log_pow] at h0
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < t by positivity)
  have hx : 4*(extent t:ℝ)/(t:ℝ)^4 = 20*(t:ℝ)^220 := by
    rw [extent,Nat.cast_mul,Nat.cast_pow]
    push_cast;field_simp;norm_num
  rw [hx] at h
  have h4 := (Nat.cast_le (α := ℝ) |>.mpr (show (repeats n t).card ≤
    ∑ p ∈ excess t 168, (multiples n (extent t) (p^2)).card from card_biUnion_le)).trans h
  rw [←Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply h4.trans
  have h5 : ∑ p ∈ excess t 168, 1/(p:ℝ) ≤ 169*t := by push_cast at h0;linarith
  have h6 := pow_le_pow_right₀ h3 (by decide : 168 ≤ 221)
  have h7 := pow_le_pow_right₀ h3 (by decide : 220 ≤ 221)
  have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (t:ℝ)^221)
  linarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 20*(t:ℝ)^220),
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 20*(t:ℝ)^220)]



end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def badOrder (m p : ℕ) := if chi p = -1 then m.factorization p else 0
def badCount (m : ℕ) := ∑ p ∈ m.primeFactors, badOrder m p
lemma bad_even {m : ℕ} (hm : m%8 = 1) : Even (badCount m) := by
  have hm0 : m ≠ 0 := by omega
  let h : ℕ →* ℤ := ⟨⟨chi,by decide⟩,chi_mul⟩
  have h1 : ∏ p ∈ m.primeFactors, p^(m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm0
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℤ) ≠ 1)).mp
  rw [badCount,←prod_pow_eq_pow_sum]
  calc
    _ = ∏ p ∈ m.primeFactors, h (p^(m.factorization p)) := by
      refine prod_congr rfl fun p hp => ?_
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
      have hp2 := hp.eq_two_or_odd
      have hp1 : p%2 = 1 := hp2.resolve_left (by intro he;rw [he] at hd;omega)
      have hh : chi p = 1 ∨ chi p = -1 := by unfold chi;split_ifs <;> omega
      rw [map_pow]
      change (-1:ℤ)^(badOrder m p) = chi p ^ _
      rcases hh with h1 | h1 <;> simp [badOrder,h1]
    _ = 1 := by
      rw [←map_prod,h1]
      change chi m = _
      simp [chi,hm]

lemma log_factorization {m : ℕ} (hm : 0 < m) :
    ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p = log m := by
  have h : ∏ p ∈ m.primeFactors, p^(m.factorization p) = m := Nat.prod_factorization_pow_eq_self hm.ne'
  have he := congrArg (fun x : ℕ => log x) h
  have hx (p) (hp : p ∈ m.primeFactors) : (p:ℝ)^m.factorization p ≠ 0 := by
    have := (Nat.mem_primeFactors.mp hp).1.pos; positivity
  simp only [Nat.cast_prod,Nat.cast_pow,Real.log_prod hx,Real.log_pow] at he
  exact he

lemma local_tax {m t : ℕ} (ht : 1 < t)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^4 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 168, ¬p^2 ∣ m)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    (badOrder m p:ℝ) ≤ (m.factorization p:ℝ)*log p/(168*log t) +
      if p ∈ excess t 168 then fee t p else 0 := by
  obtain ⟨hp0,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp0.pos)
  have h3 : 0 ≤ if p ∈ excess t 168 then fee t p else 0 := by
    split
    · rename_i he; exact log_scale ht le_rfl he
    · exact le_rfl
  unfold badOrder
  split
  · rename_i hc
    have hi : Inert p := ⟨hp0,by unfold chi at hc;split_ifs at hc; omega⟩
    obtain ⟨h4,h5⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp0,hd,hm⟩) hi
    by_cases hle : p ≤ t^168
    · have he := excess_spec.mpr ⟨hle,hi,h5,h4⟩
      have h6 : 1 ≤ m.factorization p := (hp0.pow_dvd_iff_le_factorization hm).mp (by simpa)
      have h7 := (hp0.pow_dvd_iff_le_factorization hm).not.mp (hr p he)
      rw [if_pos he,show m.factorization p = 1 by omega,Nat.cast_one,one_mul,fee]
      linarith
    · have h4 := Real.log_le_log (by positivity : (0:ℝ) < (t:ℝ)^168)
        (show (t:ℝ)^168 ≤ p by exact_mod_cast le_of_not_ge hle)
      rw [Real.log_pow] at h4
      norm_num at h4
      apply le_add_of_le_of_nonneg _ h3
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · push_cast; positivity


lemma order_bound {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^900)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^4 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 168, ¬p^2 ∣ m) (hh : charge n t i < 33/5) :
    badCount m ≤ 10 := by
  have hb := sum_le_sum (s := m.primeFactors) fun p hp => local_tax ht h hr hp
  rw [sum_add_distrib,←sum_div,log_factorization hm,←Nat.cast_sum,←badCount,←sum_filter] at hb
  have h1 : m.primeFactors.filter (fun p => p ∈ excess t 168) ⊆
      (excess t 168).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb,?_⟩
    rw [he]
    exact_mod_cast (Nat.mem_primeFactors.mp ha).2.1
  rw [charge,←sum_filter] at hh
  have hc := (sum_le_sum_of_subset_of_nonneg h1 (f := fee t)
    (fun p hp _ => log_scale ht le_rfl (mem_filter.mp hp).1)).trans_lt hh
  have h2 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^900 by exact_mod_cast hle)
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : log m/(168*log t) ≤ 900/168 := by rw [div_le_iff₀ (by positivity)];linarith
  have h5 : badCount m < 12 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 12)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_index {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^900)
    (hi : i ∈ light n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 10 := by
  let m := (shift n (i+1)).toNat
  obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hs,hh⟩ := mem_filter.mp hi
  obtain ⟨hX,_,ha⟩ := mem_survivors.mp hs
  have hm := positive_window hn hX
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ t^900 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  apply order_bound ht (by unfold m;omega : 0 < m) hl he _ _ hh
  · intro p hp hpi
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have hx := outside ha hz hpi hd
    have hp5 : 5 ≤ p := by obtain ⟨_,h⟩ := hpi;omega
    refine ⟨hx,lt_of_le_of_ne hp5 ?_⟩
    intro e
    rw [←e] at hd
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  · intro p hp hd
    apply hr
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hX,?_⟩⟩
    rw [he]
    exact_mod_cast hd

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

set_option exponentiation.threshold 5000
open OMA.S_oeis_a270706

lemma expect_uniform {t : ℕ} (ht : 100000 ≤ t) (hl : (16*log t)^40 ≤ t) (n : ℕ) :
    (t:ℝ)^223 ≤ expected n t := by
  have hb : 7 ≤ t^4 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^4)) n
  have hw0 : 0 ≤ weight (t^4) (small (t^4)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have h := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  rw [show (4:ℝ)*(4*log t) = 16*log t by ring] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_left hl hd.le)
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^223) h1).trans_eq
  rw [expected,extent,Nat.cast_mul,Nat.cast_pow]; push_cast;ring

lemma plentiful {t : ℕ} (ht : 100000 ≤ t) (hl : 16600 ≤ log t)
    (hs : accurate (t^4)) (hg : (16*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) :
    t^222 + 1 ≤ (light n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (expect_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 3/100)).trans (many_light (by omega) hl hs n a)
  have hh : 3*t^222 ≤ (light n t a).card := by
    have h : (100000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^222)
    have : (3:ℝ)*(t:ℝ)^222 ≤ (light n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := light n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := light n t a) (s₂ := repeats n t))
  rw [show light n t a \ (light n t a ∩ repeats n t) = light n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 222
  omega

def range_for (n t : ℕ) := extent t ^ 4 < n ∧ 8*n+1 ≤ t^900

lemma covering : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ t ≥ k, range_for n t := by
  intro k
  let b := k + 6000*2^896
  filter_upwards [eventually_gt_atTop (extent b ^ 4)] with n hn
  have hex : ∃ u, n ≤ extent u ^ 4 := by
    refine ⟨n,?_⟩
    have h : n ≤ extent n := (Nat.le_self_pow (by decide : 224 ≠ 0) n).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
    exact h.trans (Nat.le_self_pow (by decide) _)
  let t := Nat.find hex - 1
  have hh := Nat.find_spec hex
  have hb : b < Nat.find hex := by
    by_contra! he
    have : extent (Nat.find hex)^4 ≤ extent b^4 := by unfold extent;gcongr;exact he
    omega
  have ht : b ≤ t := by unfold t;omega
  have h1 : 6000*2^896 ≤ t := by unfold b at ht;omega
  have ht0 : 0 < t := by omega
  have hl : extent t^4 < n := lt_of_not_ge (Nat.find_min hex (by unfold t;omega : t < Nat.find hex))
  have hu : n ≤ extent (2*t)^4 := by
    apply hh.trans
    have : Nat.find hex ≤ 2*t := by unfold t;omega
    unfold extent;gcongr;exact this
  refine ⟨t,by unfold b at ht;omega,hl,?_⟩
  rw [extent,mul_pow,←pow_mul,mul_pow] at hu
  have h2 : 1 ≤ t^896 := pow_pos ht0 _
  have h3 : 8*n+1 ≤ 6000*2^896*t^896 := by
    have h4 := Nat.le_mul_of_pos_left (t^896) (by positivity : 0 < 2^896)
    norm_num at hu h4 ⊢
    omega
  apply h3.trans
  rw [show t^900 = t^4*t^896 by ring]
  exact Nat.mul_le_mul_right _ (h1.trans (Nat.le_self_pow (by decide) _))


def short_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^4)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 10 ∧
  (∀ p ∈ excess t 168, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^4) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

theorem ten_inert : ∀ᶠ n : ℕ in atTop, ∃ t ≥ 100000, range_for n t ∧
    ∃ S : Finset ℕ, t^222+1 ≤ S.card ∧ ∀ i ∈ S, short_list n t i := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun t : ℕ => t^4) atTop atTop := tendsto_pow_atTop (by decide)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((eventually_ge_atTop 100000).and
    (hl.eventually (eventually_ge_atTop 16600))).and
    ((hp.eventually sieve_large).and (scaled_log 16 40)))
  filter_upwards [covering k] with n hn
  obtain ⟨t,ht,hx,hu⟩ := hn
  obtain ⟨⟨ht0,hl⟩,hs,hg⟩ := hk t ht
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^900)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,plentiful ht0 hl hs hg hn' a,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_index (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

theorem ten_obstruction : ∀ᶠ n : ℕ in atTop, ¬ DoubleRep n →
    ∃ t ≥ 100000, range_for n t ∧ ∃ S : Finset ℕ, t^222 ≤ S.card ∧
      ∀ i ∈ S, short_list n t i ∧ PairAt n (t^4) i := by
  classical
  filter_upwards [ten_inert] with n hn
  intro hf
  obtain ⟨t,ht,hr,S,hS,hs⟩ := hn
  let U := S.filter fun i => ¬ PairAt n (t^4) i
  have good (i : ℕ) (hi : i ∈ U) : ∃ v, Represents n v ∧ v.1 = i+1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact (hs i h1).2.2.2.2.2.2.resolve_left h2
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  refine ⟨t,ht,hr,S.filter (PairAt n (t^4)),?_,fun i hi =>
    ⟨hs i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
  have h : (S.filter (PairAt n (t^4))).card + U.card = S.card := card_filter_add_card_filter_not ..
  omega

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def eps (s : ℕ) := (91/(s:ℝ))^10
def margin (t : ℕ) := ∀ n X M a s : ℕ, 0 < M → 0 < s → M*t^s ≤ X →
    (∀ p ∈ small (t^9), M.Coprime p) →
    |((survivors n X (small (t^9)) M a).card : ℝ) - (X:ℝ)/M * density n (small (t^9))| ≤
      (X:ℝ)/M * density n (small (t^9)) * eps s

lemma F_sliced {A : ℝ} (ha : 0 ≤ A) {t s : ℕ} (ht : 1 < t) (hs : 0 < s)
    (hl : 1670+10*A ≤ log t) {N : ℝ} (hn : (t:ℝ)^s ≤ N) :
    F A (W (t^9)) (1+log N) ≤ eps s := by
  have h0 := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have h := Real.log_le_log (by positivity : 0 < (t:ℝ)^s) hn
  rw [Real.log_pow] at h
  have hl' : 0 < 1+log N := by linarith [show (0:ℝ) < s*log t by positivity]
  have hw := (W_bds (by positivity : 0 < t^9)).2
  rw [Nat.cast_pow,Real.log_pow] at hw
  push_cast at hw
  have hw' := W_pos (t^9)
  have h1 : W (t^9) ≤ 91/10 * log t := by linarith
  have h2 : W (t^9) + A ≤ 91/10 * log t := by linarith
  rw [F,eps]
  calc
    _ ≤ 10^10*(91/10*log t)^9*(91/10*log t)/(s*log t)^10 := by gcongr;linarith
    _ = _ := by field_simp

lemma margin_large : ∀ᶠ t : ℕ in atTop, margin t := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop 100).and
    (hl.eventually (eventually_ge_atTop 4000)))
  let A := (25:ℝ)^(small b).card
  have ha : 0 ≤ A := by unfold A;positivity
  have h (n X B : ℕ) (hB : b ≤ B) : sieved n X B A := by
    induction B, hB using Nat.le_induction with
    | base => exact fun _ _ hM hX hc => initial_sieve hM hX hc le_rfl
    | succ B hB ih =>
      have hh := hb (B+1) (by omega)
      exact sieved_step ha ih hh.1 hh.2
  filter_upwards [eventually_ge_atTop b,hl.eventually (eventually_ge_atTop (1670+10*A))]
    with t ht hh
  intro n X M a s hM hs hX hc
  have ht0 : 1 < t := lt_of_lt_of_le (by decide : 1 < 100) (hb t ht).1
  have hm := (Nat.le_mul_of_pos_right M (by positivity : 0 < t^s)).trans hX
  apply (h n X (t^9) (ht.trans (Nat.le_self_pow (by decide) _)) M a hM hm hc).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (density_pos (small_admissible _) n).le)
  apply F_sliced ha ht0 hs hh
  rw [le_div_iff₀ (by positivity : 0 < (M:ℝ)),mul_comm]
  exact_mod_cast hX

def ticks (j : ℕ) :=
  1000000*(168-j)*((223-j)^10+91^10)/(168*j*(223-j)^10)+1

lemma ticks_total : ∑ i ∈ range 159, ticks (i+9) = 2288860 := by decide +kernel

lemma ticks_major {j : ℕ} (hj : 9 ≤ j) (hh : j < 168) :
    (1+eps (223-j))*price j ≤ (ticks j:ℝ)/1000000 := by
  have h1 : 0 < 223-j := by omega
  have h2 : 0 < 168*j*(223-j)^10 := by positivity
  have h3 : 1000000*(168-j)*((223-j)^10+91^10) ≤ ticks j*(168*j*(223-j)^10) := by
    unfold ticks
    let a := 1000000*(168-j)*((223-j)^10+91^10)
    let d := 168*j*(223-j)^10
    change a ≤ (a/d+1)*d
    rw [add_mul,one_mul,mul_comm (a/d)]
    have := Nat.mod_add_div a d
    have := Nat.mod_lt a (show 0 < d from h2)
    omega
  have h4 : 1000000*((168:ℝ)-j)*((↑(223-j:ℕ):ℝ)^10+91^10) ≤
      (ticks j:ℝ)*(168*j*(↑(223-j:ℕ):ℝ)^10) := by
    rw [←show (↑(168-j:ℕ):ℝ) = 168-j by rw [Nat.cast_sub hh.le];norm_num]
    exact_mod_cast h3
  unfold eps price
  field_simp
  linarith

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

def inner (n t a : ℕ) := survivors n (extent t) (small (t^9)) 5 a
def volume (n t : ℕ) := (extent t:ℝ)/5*density n (small (t^9))
lemma volume_pos {t : ℕ} (ht : 1 < t) (n : ℕ) : 0 < volume n t := by
  rw [volume]
  exact mul_pos (by unfold extent;positivity) (density_pos (small_admissible _) _)

lemma inner_bulk {t : ℕ} (ht : 1 < t) (hs : margin t) (n a : ℕ) :
    (999/1000)*volume n t ≤ (inner n t a).card := by
  have hh := hs n (extent t) 5 a 224 (by decide) (by decide) le_rfl (share_coprime _)
  rw [show (↑(5:ℕ):ℝ) = 5 by norm_num] at hh
  have h : eps 224 ≤ 1/1000 := by norm_num [eps]
  have h1 := hh.trans (mul_le_mul_of_nonneg_left h (volume_pos ht n).le)
  rw [inner,volume]
  linarith [(abs_le.mp h1).1]

lemma sliced_incidence {t p j : ℕ} (ht : 1 < t) (hs : margin t)
    (hj : 9 ≤ j) (hj' : j < 168) (hp : p ∈ excess t (j+1) \ excess t j) (n a : ℕ) :
    (((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+eps (223-j))*volume n t*4/p := by
  classical
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hp1,hpi,hp5,hl⟩ := excess_spec.mp ha
  have hp4 : t^9 < p := lt_of_not_ge fun h => hb (excess_spec.mpr
    ⟨h.trans (Nat.pow_le_pow_right (by omega) hj),hpi,hp5,hl⟩)
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (t^9), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 5*p*t^(223-j) ≤ extent t := by
    rw [mul_assoc,extent]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hp1).trans
    rw [←pow_add,show j+1+(223-j) = 224 by omega]
  let r (i : ℕ) := survivors n (extent t) (small (t^9)) (5*p) (Nat.chineseRemainder hco a i).val
  have hr (i) : ((r i).card:ℝ) ≤ (1+eps (223-j))*volume n t/p := by
    have h := hs n (extent t) (5*p) (Nat.chineseRemainder hco a i).val _ (by positivity) (by omega) hlen hc
    have h' : (extent t:ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (t^9)) = volume n t/p := by
      rw [volume,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [(abs_le.mp h).2]
  have he : ((inner n t a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (extent t) (insert p (small (t^9))) 5 a := by
    ext i
    simp only [inner,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := inner n t a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (extent t) (insert p (small (t^9))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (inner n t a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := volume_pos ht n
  have hpos : 0 ≤ eps (223-j) := by unfold eps;positivity
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le



def charged (n t a p : ℕ) := ∑ i ∈ inner n t a, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0

lemma piece_charge {t j : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : margin t)
    (hj : 9 ≤ j) (hj' : j < 168) (n a : ℕ) :
    ∑ p ∈ excess t (j+1) \ excess t j, charged n t a p ≤
      ticks j * (volume n t * (4*101/200/1000000)) := by
  let s := excess t (j+1) \ excess t j
  have hpos := volume_pos ht n
  have heps : 0 ≤ eps (223-j) := by unfold eps; positivity
  have hf := band_fee ht (by omega : 4 ≤ j) hj' hl
  calc
    _ ≤ ∑ p ∈ s, ((1+eps (223-j))*volume n t*4)*(fee t p/p) := by
      apply sum_le_sum
      intro p hp
      rw [charged,←sum_filter,sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (sliced_incidence ht hs hj hj' hp n a)
        (log_scale ht (by omega : j+1 ≤ 168) (mem_sdiff.mp hp).1)).trans
      exact le_of_eq (by ring)
    _ ≤ (1+eps (223-j))*volume n t*4*(price j * (101/200)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ((1+eps (223-j))*price j) * (volume n t*(4*101/200)) := by ring
    _ ≤ (ticks j:ℝ)/1000000 * (volume n t*(4*101/200)) :=
      mul_le_mul_of_nonneg_right (ticks_major hj hj') (by positivity)
    _ = _ := by ring


lemma sliced_total {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : margin t) (n a : ℕ) :
    ∑ i ∈ inner n t a, charge n t i ≤ (4624/1000)*volume n t := by
  have hh (i : ℕ) (hi : i ≤ 159) :
      ∑ p ∈ excess t (i+9), charged n t a p ≤
        (↑(∑ j ∈ range i, ticks (j+9)):ℝ)*(volume n t * (4*101/200/1000000)) := by
    induction i with
    | zero =>
      rw [sum_range_zero,Nat.cast_zero,zero_mul]
      apply le_of_eq
      refine sum_eq_zero fun p hp => sum_eq_zero fun i hi => ?_
      have h0 : p ∈ small (t^9) := (mem_sdiff.mp hp).1
      exact if_neg ((mem_survivors.mp hi).2.2 p h0)
    | succ i ih =>
      have hsub : excess t (i+9) ⊆ excess t (i+1+9) := by
        intro p hp
        obtain ⟨h1,h2⟩ := excess_spec.mp hp
        exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
      rw [←sum_sdiff hsub,sum_range_succ,Nat.cast_add,add_mul,add_comm (_ * _) (_ * _)]
      exact add_le_add (piece_charge ht hl hs (by omega : 9 ≤ i+9) (by omega) n a) (ih (by omega))
  have he := hh 159 le_rfl
  rw [ticks_total] at he
  unfold charge
  rw [sum_comm]
  apply he.trans
  push_cast
  linarith [volume_pos ht n]

open scoped Classical in
def screened (n t a : ℕ) := (inner n t a).filter fun i => charge n t i < 116/25

lemma retained {t : ℕ} (ht : 1 < t) (hl : 16600 ≤ log t) (hs : margin t)
    (n a : ℕ) : (2/1000)*volume n t ≤ (screened n t a).card := by
  classical
  let S := inner n t a
  have h : ∑ i ∈ S \ screened n t a, (116/25:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S \ screened n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (sliced_total ht hl hs n a)
  have hs' : screened n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [inner_bulk ht hs n a,volume_pos ht n]

end
end A270706.Sift

namespace A270706.Sift
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
noncomputable section

set_option exponentiation.threshold 5000
open OMA.S_oeis_a270706
lemma order_eight {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^900)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^4 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 168, ¬p^2 ∣ m) (hh : charge n t i < 116/25) :
    badCount m ≤ 8 := by
  have hb := sum_le_sum (s := m.primeFactors) fun p hp => local_tax ht h hr hp
  rw [sum_add_distrib,←sum_div,log_factorization hm,←Nat.cast_sum,←badCount,←sum_filter] at hb
  have h1 : m.primeFactors.filter (fun p => p ∈ excess t 168) ⊆
      (excess t 168).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb,?_⟩
    rw [he]
    exact_mod_cast (Nat.mem_primeFactors.mp ha).2.1
  rw [charge,←sum_filter] at hh
  have hc := (sum_le_sum_of_subset_of_nonneg h1 (f := fee t)
    (fun p hp _ => log_scale ht le_rfl (mem_filter.mp hp).1)).trans_lt hh
  have h2 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^900 by exact_mod_cast hle)
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : log m/(168*log t) ≤ 900/168 := by rw [div_le_iff₀ (by positivity)];linarith
  have h5 : badCount m < 10 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 10)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_eight {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^900)
    (hi : i ∈ screened n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 8 := by
  let m := (shift n (i+1)).toNat
  obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hs,hh⟩ := mem_filter.mp hi
  obtain ⟨hX,_,ha⟩ := mem_survivors.mp hs
  have hm := positive_window hn hX
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ t^900 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  apply order_eight ht (by unfold m;omega : 0 < m) hl he _ _ hh
  · intro p hp hpi
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have hx := outside ha hz hpi hd
    have hp5 : 5 ≤ p := by obtain ⟨_,h⟩ := hpi;omega
    refine ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 4 ≤ 9)) hx,lt_of_le_of_ne hp5 ?_⟩
    intro e
    rw [←e] at hd
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  · intro p hp hd
    apply hr
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hX,?_⟩⟩
    rw [he]
    exact_mod_cast hd

lemma volume_uniform {t : ℕ} (ht : 100000 ≤ t) (hl : (36*log t)^40 ≤ t) (n : ℕ) :
    (t:ℝ)^223 ≤ volume n t := by
  have hb : 7 ≤ t^9 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^9)) n
  have hw0 : 0 ≤ weight (t^9) (small (t^9)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have h := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  rw [show (4:ℝ)*(9*log t) = 36*log t by ring] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_left hl hd.le)
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^223) h1).trans_eq
  rw [volume,extent,Nat.cast_mul,Nat.cast_pow]; push_cast;ring

lemma abundant {t : ℕ} (ht : 100000 ≤ t) (hl : 16600 ≤ log t)
    (hs : margin t) (hg : (36*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) :
    t^222 + 1 ≤ (screened n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (volume_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 2/1000)).trans (retained (by omega) hl hs n a)
  have hh : 3*t^222 ≤ (screened n t a).card := by
    have h : (100000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^222)
    have : (3:ℝ)*(t:ℝ)^222 ≤ (screened n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := screened n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := screened n t a) (s₂ := repeats n t))
  rw [show screened n t a \ (screened n t a ∩ repeats n t) = screened n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 222
  omega

def brief_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^9)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 8 ∧
  (∀ p ∈ excess t 168, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^9) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

theorem eight_inert : ∀ᶠ n : ℕ in atTop, ∃ t ≥ 100000, range_for n t ∧
    ∃ S : Finset ℕ, t^222+1 ≤ S.card ∧ ∀ i ∈ S, brief_list n t i := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((eventually_ge_atTop 100000).and
    (hl.eventually (eventually_ge_atTop 16600))).and
    ((margin_large).and (scaled_log 36 40)))
  filter_upwards [covering k] with n hn
  obtain ⟨t,ht,hx,hu⟩ := hn
  obtain ⟨⟨ht0,hl⟩,hs,hg⟩ := hk t ht
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^900)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,abundant ht0 hl hs hg hn' a,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_eight (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

theorem eight_obstruction : ∀ᶠ n : ℕ in atTop, ¬ DoubleRep n →
    ∃ t ≥ 100000, range_for n t ∧ ∃ S : Finset ℕ, t^222 ≤ S.card ∧
      ∀ i ∈ S, brief_list n t i ∧ PairAt n (t^9) i := by
  classical
  filter_upwards [eight_inert] with n hn
  intro hf
  obtain ⟨t,ht,hr,S,hS,hs⟩ := hn
  let U := S.filter fun i => ¬ PairAt n (t^9) i
  have good (i : ℕ) (hi : i ∈ U) : ∃ v, Represents n v ∧ v.1 = i+1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact (hs i h1).2.2.2.2.2.2.resolve_left h2
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  refine ⟨t,ht,hr,S.filter (PairAt n (t^9)),?_,fun i hi =>
    ⟨hs i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
  have h : (S.filter (PairAt n (t^9))).card + U.card = S.card := card_filter_add_card_filter_not ..
  omega

end
end A270706.Sift

namespace A270706.Sift
set_option maxRecDepth 8000
set_option maxHeartbeats 20000000

def unit : ℕ := 10000000000000000
def hiData : ℕ := 0x000000000ae38a90000000000ae85e97000000000aed354c000000000af20eb0000000000af6eac5000000000afbc98c000000000b00ab08000000000b058f3a000000000b0a7624000000000b0f5fc8000000000b144c28000000000b193b45000000000b1e2d21000000000b2321bf000000000b281920000000000b2d1345000000000b321031000000000b370fe6000000000b3c1265000000000b4117b1000000000b461fcb000000000b4b2ab5000000000b503871000000000b554901000000000b5a5c66000000000b5f72a3000000000b648bba000000000b69a7ac000000000b6ec67c000000000b73e82b000000000b790cbb000000000b7e342e000000000b835e87000000000b888bc7000000000b8dbbf0000000000b92ef04000000000b982505000000000b9d5df5000000000ba299d6000000000ba7d8aa000000000bad1a73000000000bb25f33000000000bb7a6ec000000000bbcf1a0000000000bc23f51000000000bc79001000000000bcce3b2000000000bd23a66000000000bd7941f000000000bdcf0df000000000be250a9000000000be7b37e000000000bed1960000000000bf28252000000000bf7ee55000000000bfd5d6c000000000c02cf99000000000c0844de000000000c0dbd3d000000000c1338b8000000000c18b751000000000c1e390a000000000c23bde6000000000c2945e6000000000c2ed10d000000000c345f5d000000000c39f0d8000000000c3f8580000000000c451d58000000000c4ab861000000000c50569e000000000c55f811000000000c5b9cbc000000000c6144a2000000000c66efc4000000000c6c9e25000000000c724fc7000000000c7804ad000000000c7dbcd8000000000c83784b000000000c893708000000000c8ef912000000000c94be6a000000000c9a8713000000000ca0530f000000000ca62261000000000cabf50b000000000cb1cb0f000000000cb7a46f000000000cbd812e000000000cc3614e000000000cc944d1000000000ccf2bba000000000cd5160b000000000cdb03c7000000000ce0f4ef000000000ce6e987000000000cece190000000000cf2dd0d000000000cf8dc01000000000cfede6e000000000d04e456000000000d0aedbb000000000d10faa0000000000d170b08000000000d1d1ef5000000000d233669000000000d295167000000000d2f6ff2000000000d35920b000000000d3bb7b6000000000d41e0f4000000000d480dc9000000000d4e3e37000000000d547240000000000d5aa9e7000000000d60e52e000000000d672418000000000d6d66a7000000000d73acde000000000d79f6c0000000000d80444f000000000d86958e000000000d8cea7f000000000d934325000000000d999f83000000000d9fff9b000000000da66370000000000daccb04000000000db3365a000000000db9a575000000000dc01857000000000dc68f03000000000dcd097c000000000dd387c4000000000dda09de000000000de08fcd000000000de71993000000000deda734000000000df438b1000000000dface0e000000000e01674d000000000e080472000000000e0ea57e000000000e154a75000000000e1bf35a000000000e22a02f000000000e2950f7000000000e3005b5000000000e36be6b000000000e3d7b1d000000000e443bcd000000000e4b007e000000000e51c933000000000e5895ef000000000e5f66b5000000000e663b88000000000e6d146a000000000e73f15e000000000e7ad268000000000e81b78a000000000e88a0c7000000000e8f8e22000000000e967f9e000000000e9d753e000000000ea46f05000000000eab6cf6000000000eb26f14000000000eb97562000000000ec07fe3000000000ec78e9a000000000ecea18a000000000ed5b8b6000000000edcd421000000000ee3f3ce000000000eeb17c0000000000ef23ffa000000000ef96c80000000000f009d54000000000f07d27a000000000f0f0bf4000000000f1649c6000000000f1d8bf3000000000f24d27e000000000f2c1d6a000000000f336cba000000000f3ac072000000000f421895000000000f497526000000000f50d628000000000f583b9e000000000f5fa58c000000000f6713f5000000000f6e86dc000000000f75fe44000000000f7d7a31000000000f84faa5000000000f8c7fa5000000000f940933000000000f9b9753000000000fa32a08000000000faac155000000000fb25d3e000000000fb9fdc6000000000fc1a2f1000000000fc94cc2000000000fd0fb3c000000000fd8ae63000000000fe0663a000000000fe822c5000000000fefe407000000000ff7aa03000000000fff74bd000000001007443900000000100f1879000000001016f18200000000101ecf57000000001026b1fb00000000102e997200000000103685c000000000103e76e80000000010466ced00000000104e67d3000000001056679e00000000105e6c5200000000106675f200000000106e8481000000001076980400000000107eb07d000000001086cdf100000000108ef06300000000109717d700000000109f44510000000010a775d40000000010afac640000000010b7e8050000000010c028bb0000000010c86e890000000010d0b9730000000010d9097d0000000010e15eab0000000010e9b9010000000010f218820000000010fa7d32000000001102e71500000000110b562f000000001113ca8400000000111c4418000000001124c2ef00000000112d470c000000001135d07400000000113e5f2a000000001146f33300000000114f8c920000000011582b4b000000001160cf6300000000116978dd00000000117227bd00000000117adc0800000000118395c100000000118c54ed000000001195199000000000119de3ad0000000011a6b3490000000011af88680000000011b8630f0000000011c143410000000011ca29020000000011d314570000000011dc05440000000011e4fbcd0000000011edf7f60000000011f6f9c4000000001200013b0000000012090e5f000000001212213400000000121b39bf000000001224580400000000122d7c07000000001236a5cd00000000123fd55a0000000012490ab200000000125245da00000000125b86d6000000001264cdab00000000126e1a5d0000000012776cf0000000001280c56900000000128a23cd000000001293881f00000000129cf2650000000012a662a30000000012afd8dd0000000012b955180000000012c2d7590000000012cc5fa40000000012d5edfe0000000012df826c0000000012e91cf20000000012f2bd950000000012fc6459000000001306114300000000130fc4580000000013197d9d0000000013233d1600000000132d02c8000000001336ceb8000000001340a0ea00000000134a7964000000001354582a00000000135e3d4100000000136828ae0000000013721a7600000000137c129e000000001386112a000000001390162000000000139a21840000000013a4335c0000000013ae4bac0000000013b86a7a0000000013c28fca0000000013ccbba10000000013d6ee050000000013e126fa0000000013eb66860000000013f5acae0000000013fff97700000000140a4ce6000000001414a70000000000141f07ca0000000014296f4a000000001433dd8400000000143e527e000000001448ce3e00000000145350c800000000145dda220000000014686a51000000001473015a00000000147d9f430000000014884411000000001492efc900000000149da2710000000014a85c0f0000000014b31ca70000000014bde43f0000000014c8b2dd0000000014d388860000000014de65400000000014e949100000000014f433fc0000000014ff260900000000150a1f3d0000000015151f9d000000001520272f00000000152b35f90000000015364c01000000001541694c00000000154c8de0000000001557b9c2000000001562ecf900000000156e278a000000001579697b000000001584b2d1000000001590039300000000159b5bc70000000015a6bb720000000015b2229a0000000015bd91450000000015c907790000000015d4853c0000000015e00a940000000015eb97870000000015f72c1c000000001602c85800000000160e6c4100000000161a17dd000000001625cb33000000001631864800000000163d492300000000164913ca000000001654e643000000001660c09400000000166ca2c40000000016788cd90000000016847ed900000000169078cb00000000169c7ab50000000016a8849d0000000016b496890000000016c0b0800000000016ccd2890000000016d8fcaa0000000016e52ee90000000016f1694d0000000016fdabdd000000001709f69f0000000017164999000000001722a4d200000000172f085100000000173b741d000000001747e83c00000000175464b5000000001760e98e00000000176d76cf00000000177a0c7e000000001786aaa200000000179351410000000017a000630000000017acb80e0000000017b9784a0000000017c6411d0000000017d3128e0000000017dfeca50000000017eccf680000000017f9bade000000001806af0e000000001813ac00000000001820b1ba00000000182dc04400000000183ad7a5000000001847f7e40000000018552108000000001862531800000000186f8e1c00000000187cd21b00000000188a1f1d00000000189775280000000018a4d4440000000018b23c790000000018bfadce0000000018cd284a0000000018daabf50000000018e838d60000000018f5cef50000000019036e5a000000001911170c00000000191ec91200000000192c847500000000193a493c000000001948176e000000001955ef14000000001963d035000000001971bad900000000197faf0800000000198dacca00000000199bb4270000000019a9c5260000000019b7dfd00000000019c6042c0000000019d432430000000019e26a1c0000000019f0abc00000000019fef737000000001a0d4c89000000001a1babbe000000001a2a14de000000001a3887f1000000001a470500000000001a558c13000000001a641d32000000001a72b866000000001a815db7000000001a900d2d000000001a9ec6d1000000001aad8aab000000001abc58c4000000001acb3125000000001ada13d6000000001ae900df000000001af7f849000000001b06fa1d000000001b160664000000001b251d26000000001b343e6c000000001b436a3f000000001b52a0a8000000001b61e1af000000001b712d5e000000001b8083bd000000001b8fe4d6000000001b9f50b1000000001baec758000000001bbe48d3000000001bcdd52c000000001bdd6c6c000000001bed0e9c000000001bfcbbc5000000001c0c73f0000000001c1c3727000000001c2c0573000000001c3bdede000000001c4bc370000000001c5bb334000000001c6bae32000000001c7bb475000000001c8bc605000000001c9be2ed000000001cac0b36000000001cbc3ee9000000001ccc7e11000000001cdcc8b7000000001ced1ee4000000001cfd80a3000000001d0dedfd000000001d1e66fd000000001d2eebac000000001d3f7c14000000001d50183f000000001d60c038000000001d717408000000001d8233b9000000001d92ff56000000001da3d6e9000000001db4ba7c000000001dc5aa19000000001dd6a5ca000000001de7ad9a000000001df8c194000000001e09e1c1000000001e1b0e2d000000001e2c46e1000000001e3d8be9000000001e4edd4f000000001e603b1d000000001e71a55e000000001e831c1d000000001e949f65000000001ea62f40000000001eb7cbba000000001ec974dd000000001edb2ab4000000001eeced4a000000001efebcab000000001f1098e1000000001f2281f7000000001f3477f9000000001f467af1000000001f588aeb000000001f6aa7f2000000001f7cd212000000001f8f0956000000001fa14dc9000000001fb39f77000000001fc5fe6b000000001fd86ab1000000001feae455000000001ffd6b6200000000200fffe4000000002022a1e600000000203551750000000020480e9c00000000205ad96700000000206db1e200000000208098190000000020938c180000000020a68deb0000000020b99d9e0000000020ccbb3d0000000020dfe6d50000000020f320720000000021066820000000002119bdec00000000212d21e1000000002140940d000000002154147c000000002167a33a00000000217b405400000000218eebd70000000021a2a5d00000000021b66e4b0000000021ca45550000000021de2afb0000000021f21f4a000000002206224f00000000221a341600000000222e54ad0000000022428421000000002256c28000000000226b0fd600000000227f6c31000000002293d79e0000000022a8522b0000000022bcdbe50000000022d174d90000000022e61d150000000022fad4a700000000230f9b9c000000002324720300000000233957e800000000234e4d5a0000000023635267000000002378671c00000000238d8b880000000023a2bfb90000000023b803bd0000000023cd57a20000000023e2bb760000000023f82f4700000000240db324000000002423471c000000002438eb3c00000000244e9f94000000002464643200000000247a39240000000024901e7a0000000024a614420000000024bc1a8b0000000024d231640000000024e858db0000000024fe9100000000002514d9e200000000252b33900000000025419e19000000002558198d00000000256ea5fb000000002585437200000000259bf2020000000025b2b1ba0000000025c982aa0000000025e064e20000000025f7587100000000260e5d6700000000262573d400000000263c9bc8000000002653d55200000000266b20830000000026827d6b000000002699ec1a0000000026b16ca10000000026c8ff0f0000000026e0a3760000000026f859e5000000002710226d000000002727fd1f00000000273fea0b000000002757e94200000000276ffad50000000027881ed50000000027a055530000000027b89e600000000027d0fa0c0000000027e96869000000002801e98900000000281a7d7c000000002833245400000000284bde22000000002864aaf800000000287d8ae80000000028967e030000000028af845b0000000028c89e010000000028e1cb080000000028fb0b820000000029145f8000000000292dc7150000000029474253000000002960d14c00000000297a74130000000029942aba0000000029adf5530000000029c7d3f20000000029e1c6a80000000029fbcd89000000002a15e8a7000000002a301816000000002a4a5be8000000002a64b430000000002a7f2102000000002a99a271000000002ab43890000000002acee372000000002ae9a32b000000002b0477cf000000002b1f6171000000002b3a6025000000002b5573fe000000002b709d11000000002b8bdb72000000002ba72f34000000002bc2986c000000002bde172e000000002bf9ab8f000000002c1555a3000000002c31157e000000002c4ceb35000000002c68d6dd000000002c84d88a000000002ca0f052000000002cbd1e49000000002cd96284000000002cf5bd19000000002d122e1c000000002d2eb5a3000000002d4b53c4000000002d680894000000002d84d428000000002da1b697000000002dbeaff6000000002ddbc05b000000002df8e7dc000000002e16268f000000002e337c8a000000002e50e9e3000000002e6e6eb1000000002e8c0b0a000000002ea9bf05000000002ec78ab9000000002ee56e3c000000002f0369a5000000002f217d0b000000002f3fa885000000002f5dec2a000000002f7c4812000000002f9abc54000000002fb94907000000002fd7ee43000000002ff6ac2000000000301582b5000000003034721b0000000030537a690000000030729bb8000000003091d61f0000000030b129b70000000030d096980000000030f01cdb00000000310fbc9900000000312f75ea00000000314f48e700000000316f35a900000000318f3c490000000031af5ce10000000031cf97890000000031efec5b0000000032105b71000000003230e4e400000000325188ce0000000032724749000000003293206e0000000032b414580000000032d523210000000032f64ce400000000331791bb000000003338f1c000000000335a6d0e00000000337c03c000000000339db5f10000000033bf83bc0000000033e16d3c000000003403728c00000000342593c8000000003447d10b00000000346a2a7100000000348ca0160000000034af32160000000034d1e08c0000000034f4ab95000000003517934d00000000353a97d100000000355db93d000000003580f7ae0000000035a453400000000035c7cc110000000035eb623d00000000360f15e2000000003632e71d000000003656d60c00000000367ae2cc00000000369f0d7b0000000036c356370000000036e7bd1d00000000370c424c000000003730e5e2000000003755a7fe00000000377a88be00000000379f88410000000037c4a6a60000000037e9e40b00000000380f4090000000003834bc5400000000385a577600000000388012160000000038a5ec540000000038cbe64f0000000038f2002800000000391839ff00000000393e93f30000000039650e2600000000398ba8b80000000039b263c90000000039d93f7b000000003a003bee000000003a275944000000003a4e979e000000003a75f71d000000003a9d77e4000000003ac51a13000000003aecddcd000000003b14c334000000003b3cca6b000000003b64f393000000003b8d3ed0000000003bb5ac44000000003bde3c12000000003c06ee5d000000003c2fc348000000003c58baf7000000003c81d58d000000003cab132e000000003cd473fe000000003cfdf821000000003d279fbb000000003d516af1000000003d7b59e7000000003da56cc2000000003dcfa3a7000000003df9febb000000003e247e23000000003e4f2205000000003e79ea86000000003ea4d7cc000000003ecfe9fd000000003efb2140000000003f267dba000000003f51ff92000000003f7da6ef000000003fa973f8000000003fd566d40000000040017faa00000000402dbea100000000405a23e1000000004086af920000000040b361dc0000000040e03ae700000000410d3adc00000000413a61e3000000004167b02400000000419525c90000000041c2c2fb0000000041f087e300000000421e74ab00000000424c897d00000000427ac6820000000042a92be50000000042d7b9d0000000004306706e0000000043354fe9000000004364586c0000000043938a230000000043c2e5390000000043f269d9000000004422182f000000004451f067000000004481f2ae0000000044b21f300000000044e27619000000004512f797000000004543a3d60000000045747b040000000045a57d4e0000000045d6aae200000000460803ee00000000463988a000000000466b392700000000469d15b10000000046cf1e6d000000004701538a000000004733b53700000000476643a4000000004798ff010000000047cbe77d0000000047fefd490000000048324096000000004865b19400000000489950740000000048cd1d67000000004901189f000000004935424d0000000049699aa400000000499e21d50000000049d2d813000000004a07bd90000000004a3cd280000000004a721715000000004aa78b83000000004add2ffe000000004b1304b9000000004b4909e9000000004b7f3fc2000000004bb5a679000000004bec3e42000000004c230753000000004c5a01e2000000004c912e24000000004cc88c4f000000004d001c99000000004d37df39000000004d6fd466000000004da7fc57000000004de05743000000004e18e562000000004e51a6eb000000004e8a9c17000000004ec3c51f000000004efd223b000000004f36b3a4000000004f707993000000004faa7442000000004fe4a3eb00000000501f08c8000000005059a31400000000509473090000000050cf78e300000000510ab4dc0000000051462731000000005181d01d0000000051bdafdd0000000051f9c6ad00000000523614ca0000000052729a710000000052af57e00000000052ec4d540000000053297b0c000000005366e1460000000053a480410000000053e2583c000000005420697600000000545eb42f00000000549d38a70000000054dbf71e00000000551aefd500000000555a230d00000000559991070000000055d93a050000000056191e490000000056593e1500000000569999ac0000000056da315100000000571b054700000000575c15d200000000579d63360000000057deedb8000000005820b59c000000005862bb270000000058a4fe9f0000000058e7804a00000000592a406d00000000596d3f500000000059b07d390000000059f3fa6f000000005a37b73b000000005a7bb3e4000000005abff0b2000000005b046dee000000005b492be2000000005b8e2ad7000000005bd36b16000000005c18eceb000000005c5eb09f000000005ca4b67e000000005ceafed3000000005d3189ea000000005d78580f000000005dbf698f000000005e06beb7000000005e4e57d4000000005e963535000000005ede5727000000005f26bdf9000000005f6f69fa000000005fb85b7a00000000600192c800000000604b1035000000006094d4110000000060dedeae000000006129305d000000006173c9700000000061beaa3a000000006209d30d000000006255443d0000000062a0fe1e0000000062ed01040000000063394d43000000006385e3300000000063d2c32200000000641fed6e00000000646d626a0000000064bb226d0000000065092dcf00000000655784e80000000065a628100000000065f5179f00000000664453ef000000006693dd5a0000000066e3b43a000000006733d8e90000000067844bc30000000067d50d230000000068261d660000000068777ce80000000068c92c0600000000691b2b1e00000000696d7a8e0000000069c01ab5000000006a130bf1000000006a664ea3000000006ab9e32a000000006b0dc9e8000000006b62033d000000006bb68f8c000000006c0b6f36000000006c60a29f000000006cb62a29000000006d0c0639000000006d623733000000006db8bd7c000000006e0f9979000000006e66cb91000000006ebe542a000000006f1633ab000000006f6e6a7c000000006fc6f90600000000701fdfb10000000070791ee70000000070d2b71100000000712ca89b000000007186f3ef0000000071e1997a00000000723c99a7000000007297f4e40000000072f3ab9e00000000734fbe430000000073ac2d42000000007408f90b000000007466220d0000000074c3a8b90000000075218d8000000000757fd0d40000000075de732800000000763d74ef00000000769cd69c0000000076fc98a400000000775cbb7c0000000077bd3f9900000000781e257200000000787f6d7e0000000078e11834000000007943260d0000000079a59782000000007a086d0c000000007a6ba726000000007acf464b000000007b334af6000000007b97b5a4000000007bfc86d2000000007c61befe000000007cc75ea6000000007d2d664a000000007d93d669000000007dfaaf84000000007e61f21d000000007ec99eb5000000007f31b5d0000000007f9a37f1000000008003259c00000000806c7f560000000080d645a600000000814079110000000081ab1a1f0000000082162958000000008281a7450000000082ed9470000000008359f1630000000083c6bea9000000008433fccf0000000084a1ac6100000000850fcdec00000000857e61ff0000000085ed692a00000000865ce3fc0000000086ccd30600000000873d36da0000000087ae100b00000000881f5f2b00000000889124cf000000008903618c00000000897615f80000000089e942aa000000008a5ce839000000008ad1073e000000008b45a053000000008bbab411000000008c304314000000008ca64df8000000008d1cd55a000000008d93d9d7000000008e0b5c0f000000008e835ca1000000008efbdc2e000000008f74db57000000008fee5abf0000000090685b090000000090e2dcda00000000915de0d70000000091d967a700000000925571f00000000092d2005b00000000934f13920000000093ccac3e00000000944acb0b0000000094c970a50000000095489dba0000000095c852f7000000009648910c0000000096c958a900000000974aaa800000000097cc874300000000984eefa60000000098d1e45d000000009955661d0000000099d9759e000000009a5e1397000000009ae340c1000000009b68fdd5000000009bef4b8f000000009c762aab000000009cfd9be7000000009d85a000000000009e0e37b6000000009e9763ca000000009f2124fe000000009fab7c1500000000a03669d200000000a0c1eefb00000000a14e0c5700000000a1dac2ad00000000a26812c600000000a2f5fd6c00000000a384836b00000000a413a58f00000000a4a364a600000000a533c17e00000000a5c4bce800000000a65657b600000000a6e892ba00000000a77b6ec800000000a80eecb500000000a8a30d5800000000a937d18900000000a9cd3a2100000000aa6347fb00000000aaf9fbf300000000ab9156e500000000ac2959b000000000acc2053400000000ad5b5a5300000000adf559ef00000000ae9004eb00000000af2b5c2e00000000afc7609e00000000b064132300000000b10174a700000000b19f861500000000b23e485900000000b2ddbc6200000000b37de31f00000000b41ebd8100000000b4c04c7a00000000b56290fe00000000b6058c0200000000b6a93e7d00000000b74da96800000000b7f2cdbc00000000b898ac7500000000b93f469100000000b9e69d0d00000000ba8eb0ea00000000bb37832a00000000bbe114d000000000bc8b66e100000000bd367a6400000000bde2506100000000be8ee9e200000000bf3c47f300000000bfea6ba100000000c09955fb00000000c149081100000000c1f982f600000000c2aac7be00000000c35cd77f00000000c40fb35000000000c4c35c4a00000000c577d38900000000c62d1a2a00000000c6e3314b00000000c79a1a0c00000000c851d59000000000c90a64fc00000000c9c3c97500000000ca7e042300000000cb39162f00000000cbf500c600000000ccb1c51400000000cd6f644a00000000ce2ddf9800000000ceed383200000000cfad6f4e00000000d06e862200000000d1307de800000000d1f357db00000000d2b7153800000000d37bb73f00000000d4413f3100000000d507ae5100000000d5cf05e500000000d697473400000000d760738900000000d82a8c2e00000000d8f5927200000000d9c187a500000000da8e6d1a00000000db5c442500000000dc2b0e1c00000000dcfacc5800000000ddcb803500000000de9d2b1000000000df6fce4800000000e0436b4000000000e118035c00000000e1ed980200000000e2c42a9c00000000e39bbc9400000000e4744f5800000000e54de45900000000e6287d0900000000e7041adc00000000e7e0bf4a00000000e8be6bcd00000000e99d21e100000000ea7ce30500000000eb5db0ba00000000ec3f8c8400000000ed2277e900000000ee06747300000000eeeb83ad00000000efd1a72500000000f0b8e06c00000000f1a1311500000000f28a9ab700000000f3751eeb00000000f460bf4c00000000f54d7d7800000000f63b5b1100000000f72a59ba00000000f81a7b1a00000000f90bc0db00000000f9fe2ca900000000faf1c03300000000fbe67d2b00000000fcdc654600000000fdd37a3d00000000fecbbdca00000000ffc531ab0000000100bfd7a10000000101bbb1700000000102b8c0de0000000103b707b60000000104b687c50000000105b742dc0000000106b93acd0000000107bc716f0000000108c0e89c0000000109c6a231000000010acda00f000000010bd5e418000000010cdf7034000000010dea464c000000010ef6684e000000011003d82b00000001111297d7000000011222a94a0000000113340e7f000000011446c97500000001155adc2d00000001167048ad00000001178710ff00000001189f372f0000000119b8bd4d000000011ad3a56e000000011beff1a9000000011d0da41a000000011e2cbee0000000011f4d441e00000001206f35fb00000001219296a10000000122b7683f0000000123ddad06000000012505672e00000001262e98f0000000012759448a0000000128856c3f0000000129b31254000000012ae23914000000012c12e2ce000000012d4511d4000000012e78c87c000000012fae09220000000130e4d62400000001321d31e70000000133571ed10000000134929f4f0000000135cfb5d200000001370e64ce00000001384eaebd000000013990961c000000013ad41d6e000000013c194739000000013d60160a000000013ea88c70000000013ff2ad0000000001413e7a5400000001428bf70a0000000143db25c500000001452c092d00000001467ea3ee0000000147d2f8bb0000000149290a4a000000014a80db57000000014bda6ea2000000014d35c6f1000000014e92e70f000000014ff1d1cc00000001515289fd0000000152b5127d0000000154196e2b00000001557f9fec0000000156e7aaab00000001585191580000000159bd56e8000000015b2afe56000000015c9a8aa2000000015e0bfed2000000015f7f5df20000000160f4ab1300000001626be94d0000000163e51bbc00000001656045830000000166dd69ca00000001685c8bc00000000169ddae9a000000016b60d592000000016ce603e8000000016e6d3ce4000000016ff683d3000000017181dc0700000001730f48db00000001749ecdae0000000176306de70000000177c42cf200000001795a0e42000000017af21552000000017c8c45a2000000017e28a2b9000000017fc73025000000018167f17b00000001830aea560000000184b01e59000000018657912d00000001880146830000000189ad4213000000018b5b879b000000018d0c1ae1000000018ebeffb200000001907439e300000001922bcd510000000193e5bdde0000000195a20f76000000019760c60b000000019921e597000000019ae5721d000000019cab6fa6000000019e73e24400000001a03ece1100000001a20c372f00000001a3dc21c700000001a5ae920b00000001a7838c3500000001a95b148800000001ab352f4e00000001ad11e0db00000001aef12d8a00000001b0d319c000000001b2b7a9e900000001b49ee27c00000001b688c7f700000001b8755ee100000001ba64abcb00000001bc56b34f00000001be4b7a0f00000001c04304b700000001c23d57fc00000001c43a789c00000001c63a6b6000000001c83d351900000001ca42daa200000001cc4b60e100000001ce56ccc400000001d065234300000001d276696200000001d48aa42d00000001d6a1d8bb00000001d8bc0c2d00000001dad943ae00000001dcf9847500000001df1cd3c200000001e14336e000000001e36cb32500000001e5994df200000001e7c90cb200000001e9fbf4dc00000001ec320bf200000001ee6b578100000001f0a7dd2200000001f2e7a27800000001f52aad3200000001f771030c00000001f9baa9cc00000001fc07a74500000001fe5801550000000200abbde7000000020302e2f200000002055d767a0000000207bb7e8e000000020a1d014a000000020c8204d7000000020eea8f6a000000021156a7460000000213c652bb00000002163998250000000218b07dee000000021b2b0a8d000000021da9448800000002202b32700000000222b0dae600000002253a44980000000227c77641000000022a5876ac000000022ced4cb2000000022f85ff3a00000002322295390000000234c315b300000002376787bb000000023a0ff273000000023cbc5d0c000000023f6ccec70000000242214ef30000000244d9e4f0000000024796982d000000024a577028000000024d1c7471000000024fe5aca60000000252b32077000000025584d7a400000002585ad9fd000000025b352f63000000025e13dfc80000000260f6f32f0000000263de71ad0000000266ca63680000000269bad098000000026cafc186000000026fa93e8d0000000272a7501a0000000275a9feae0000000278b152da000000027bbd5543000000027ece0ea10000000281e387bf0000000284fdc97b00000002881cdcc5000000028b40caa3000000028e699c2e0000000291975a920000000294ca0f10000000029801c2fe000000029b3e7fc5000000029e804ee400000002a1c739ee00000002a5134a8c00000002a8648a7d00000002abbb039400000002af16bfba00000002b277c8f000000002b5de294b00000002b949eaf800000002bcbb183a00000002c031bb6b00000002c3addefc00000002c72f8d7600000002cab6d17900000002ce43b5be00000002d1d6451500000002d56e8a6600000002d90c90b300000002dcb0631600000002e05a0cc200000002e409990400000002e7bf134200000002eb7a86fc00000002ef3bffcd00000002f303896900000002f6d12f9f00000002faa4fe5a00000002fe7f01a000000003025f4592000000030645d66c000000030a32c088000000030e26105a00000003121fd2750000000316201388000000031a26e05f000000031e3445e4000000032248511f0000000326630f35000000032a848d6b000000032eacd9230000000332dbffe10000000337120f45000000033b4f1512000000033f931f290000000343de3b8c000000034830785e000000034c89e3e30000000350ea8c8000000003555280bd0000000359c1cf44000000035e3886e00000000362b6b68100000003673c6d38000000036bc9ba3c00000003705eace70000000374fb54b700000003799fc150000000037e4c027a00000003830028230000000387bc4260000000038c80616b00000003914c95a5000000039620ef97000000039afd7ff1000000039fe2578b00000003a4cf876700000003a9c520ae00000003aec334b400000003b3c9d4f600000003b8d9131b00000003bdf100f600000003c311b08400000003c83b33ee00000003cd6d9d8900000003d2a8ffd800000003d7ed6d8a00000003dd3af97c00000003e291b6b900000003e7f1b87a00000003ed5b122800000003f2cdd75c00000003f84a1bdf00000003fdcff3aa00000004035f72e80000000408f8adf6000000040e9bb962000000041448a9ef0000000419ff9492000000041fc08e7500000004258bacf6000000042b6105a9000000043140ae5700000004372abd00000000043d1f47db00000004431e65570000000449282c1a000000044f3cb30500000004555c1131000000045b865df20000000461bbb0d70000000467fc21aa000000046e47c87100000004749ebd70000000047b01192900000004816ef45a0000000487e86803000000048e6d8d610000000494fe7df4000000049b9b537b00000004a24427f900000004a8f915b200000004afba372f00000004b687a73d00000004bd6180ed00000004c447df9700000004cb3adeda00000004d23a9a9b00000004d9472f0900000004e060b89b00000004e787541300000004eebb1e7d00000004f5fc353200000004fd4ab5d70000000504a6be5e000000050c106d09000000051387e068000000051b0d375c0000000522a09118000000052a420d200000000531f1cb4c0000000539afebc800000005417c8f15000000054957d60b000000055141e1d900000005593ad406000000056142ce73000000056959f35b00000005718065550000000579b647540000000581fbbcaa000000058a50e9060000000592b5f079000000059b2af77400000005a3b022cb00000005ac4597b500000005b4eb7bce00000005bda1f51800000005c66929fd00000005cf41414f00000005d82a624a00000005e124b49500000005ea30604300000005f34d8dd500000005fc7c663c0000000605bd12d8000000060f0fbd7c000000061874906e0000000621ebb668000000062b755a9b000000063511a8b0000000063ec0ccc9000000064882f38100000006525849f1000000065c40fdaf00000006663d3cd100000006704d35ed000000067a71181c0000000684a912fb000000068ef556ad00000006995613dc00000006a3cb7bbd00000006ae55c00e00000006b8f5131a00000006c3a9a7bc00000006ce73b15e00000006d95363fc00000006e448f42800000006ef54970800000006fa76825b0000000705aeec790000000710fe0c57000000071c6419880000000727e14c3d000000073375dd4b000000073f22062a000000074ae600f90000000756c2087f0000000762b6582d000000076ec32c22000000077ae8c12b00000007872754c700000007937f2528000000079ff0713700000007ac7b789500000007b9207b9e00000007c5dfbb6c00000007d2b979d800000007dfadf97d00000007ecbd7dbc00000007f9e84abe00000008072ea576000000081490d3a300000008220f1bd4000000082fa9c56c000000083d6118a3000000084b355e88000000085926e106000000086735eae6000000087562c7d20000000883adc4590000000892172df100000008a09f52fa00000008af4682c200000008be0d0d8800000008ccf3447f00000008dbf979d100000008eb2000a400000008fa672d1d0000000909cf5461000000091958cc9c000000092903ed020000000938d10dd50000000948c088670000000958d2b71e000000096907f579000000097960a0130000000989dd14a6000000099a7db21100000009ab42d85b00000009bc2ce8b800000009cd3c458c00000009de71527000000009efcc74370000000a014e10f10000000a12f68ff10000000a24c659d00000000a36bdd8740000000a48dd77120000000a5b25a2340000000a6d96c7c00000000a803156f90000000a92f5c0870000000aa5e4767b0000000ab8fdec540000000acc4297060000000adfb2ecfe0000000af34f66270000000b07187bf00000000b1b0ea9530000000b2f326ada0000000b43843ea30000000b5804a4690000000b6cb41d880000000b81932d040000000b96a2578f0000000babe223900000000bc15319290000000bd6f5c23d0000000beccaaa770000000c02d25f520000000c190d70200000000c2f7c6e0e0000000c461fec2f0000000c5cf87f810000000c7406bef50000000c8b4b43770000000ca2c6a7f60000000cba79896b0000000cd26486e00000000cea88417b0000000d02e55c830000000d1b7c7d6c0000000d344e4bdc0000000d4d5b71b60000000d66a49b220000000d802a76960000000d99edb4e00000000db3ef092f0000000dce2f291b0000000de8aeccb00000000e036eae790000000e1e6f8b880000000e39b223820000000e553738a80000000e70ff8fe20000000e8d0bf0ca0000000ea95d25b70000000ec5f3fbc90000000ee2d142f30000000efff5ce070000000f1d6272c40000000f3b1809de0000000f59176f0e0000000f7761811c0000000f95f721ef0000000fb4d936970000000fd408a75b0000000ff3865fc80000001013534ebd000000103370667a0000001053de9cb000000010749eea8c0000001095b24cc800000010b719c3bc00000010d8d6536b00000010fae90395000000111d52dfc4000000114014f7610000001163305dc10000001186a62a3900000011aa77782e00000011cea5672800000011f3311ae500000012181bbb6a000000123d66751800000012631278bf000000128920fbb100000012af9337d900000012d66a6bce00000012fda7daea00000013254ccd5e000000134d5a904b0000001375d275d8000000139eb5d54900000013c8060b1800000013f1c4790e000000141bf2865c0000001446919fb40000001471a33767000000149d28c57b00000014c923c7cd00000014f595c22b0000001522803e6f000000154fe4cca3000000157dc5031d00000015ac227e9d00000015dafee273000000160a5bd89d000000163a3b11ec000000166a9e4626000000169b87342c00000016ccf7a22100000016fef15d8f0000001731763b9100000017648818fe000000179828da8f00000017cc5a6d1200000018011ec592000000183677e18a000000186c67c71500000018a2f0851f00000018da14339b0000001911d4f3ba000000194a34f0210000001983365d2300000019bcdb790000000019f7268c200000001a3219e9570000001a6db7ee270000001aaa0303050000001ae6fd9ba40000001b24aa373e0000001b630b60e50000001ba223afd30000001be1f5c7c20000001c228459420000001c63d222190000001ca5e1eda10000001ce8b6952f0000001d2c53007c0000001d70ba26140000001db5ef0bc90000001dfbf4c72c0000001e42ce7e0d0000001e8a7f66fd0000001ed30ac9dc0000001f1c7400690000001f66be76da0000001fb1edac7f0000001ffe05346b000000204b08b6210000002098fbee5400000020e7e2afa60000002137c0e37b00000021889a8acd00000021da73bf14000000222d50b336000000228135b48600000022d6272bce000000232c299e6a000000238341af7200000023db7420f60000002434c5d548000000248f3bd05e00000024eadb39420000002547a95b9c00000025a5aba9510000002604e7bc3700000026656357e700000026c7246baa000000272a31147c000000278e8f9f3700000027f4468ad8000000285b5c8ae900000028c3d88a0d000000292dc1acba00000029991f54140000002a05f920fa0000002a7456f73f0000002ae44101180000002b55bfb2bd0000002bc8dbce400000002c3d9e67a70000002cb410e9400000002d2c3d183c0000002da62d198e0000002e21eb771e0000002e9f8325490000002f1eff88b70000002fa06c7c910000003023d6591600000030a949fa9b0000003130d4c8fa00000031ba84bf74000000324668751400000032d48f2596000000336508bade00000033f7e5d701000000348d37def600000035251105e900000035bf84594c000000365ca5cda100000036fc8a4c18000000379f47c1010000003844f52b2900000038edaaac2d00000039998199d20000003a489490720000003afaff86950000003bb0dfe1bf0000003c6a548c900000003d277e0e420000003de87ea3a40000003ead7a59a40000003f7697297d0000004043fd16ad0000004115d64ec300000041ec4f4b2c00000042c796f51600000043a7decb8f000000448d5b0c00000000457842dd250000004668d07caf000000475f416fb3000000485bd6b615000000495ed501160000004a6884ed3a0000004b79333fba0000004c913127b00000004db0d4833b0000004ed87828d400000050087c35150000005141465d2e000000528342465b00000053cee1e29100000055249dd2c50000005684f5cf0e00000057f071150400000059679edcb30000005aeb16d4800000005c7b79a46e0000005e197179260000005fc5b2973b0000006180fbf71c000000634c17ea340000006527dcc9c300000067152daff20000006914fb3bc50000006b284460790000006d501740ff0000006f8d92183d00000071e1e42ecf000000744e4edf0800000076d426a8060000007974d450ac0000007c31d61b660000007f0cc10baf0000008207423e4f000000852320556000000088623cf93b0000008bc6966f6c0000008f524948f2000000930792291600000096e8cfa6300000009af88445d80000009f39589600000000a3ae1d6499000000a859ce1771000000ad3f932619000000b262c4b7b5000000b7c6ed66b9000000bd6fcd2ca4000000c3615c77fe000000c99fcf6eee000000d02f9960dd000000d7157069c5000000de565149f8000000e5f7837537000000edfe9d5c3c000000f67188f3e9000000ff56887d9300000108b43b94040000011291a480fc0000011cf62ddf4900000127e9b08dad000001337479f7100000013f9f52b4c70000014c73858fe500000159fae6df08000001683fdc3f91000001774d64ae76000001872f21050000000197f15cddf5000001a9a117e7ef000001bc4c0fa9d0000001d000c9be77000001e4ce9e8d1e000001fac5c4840500000211f75bdb4e0000022a757ae62e00000244533af8e70000025fa4c5ea440000027c7f6437a00000029af98bd2cc000002bb2aefa18f000002dd2c8fb6bc0000030118ca4d4d000003270b6d8e480000034f21ca2aa3000003797ac6d2b7000003a636f4955b000003d578a4311e0000040763fc62a30000043c1f113b9e00000473d1fc8e71000004aea6f77b0a000004ecca752a210000052e6b3ec49e00000573ba90b593000005bcec3945da0000060a36b8a1220000065bd36254ef000006b1fe805ad70000070cf777c0120000076d00eefd53000007d260f612bd0000083d61307cbd000008ae4f011782000009257bb807e1000009a33cc2c17800000a27ebde431200000ab3e74ba37200000b47920709f800000be354012fd000000c879a5b87cd00000d34d7a72c7300000deb8426b54400000eac1e1315f300000f7729e3abcd0000104d32999f6c0000112eca0ec2a10000121c894814680000131710cc16d70000141f08fd2500000015352277f9200000165a167695b40000178ea737c6a0000018d3a06b722300001a29d7a3f42400001b922cccc13500001d0d8aa691c800001e9ce749593e0000204144ac4fd4000021fbb1345a0f000023cd48491bef000025b732f10a3a000027baa874d040000029d8ef0a64e800002c135c882e6700002e6b572098da000030e25626892800003379e2db1ad90000363399451d5b000039112912cb1100003c1456863aea00003f3efb6d13dc00004293082410ad0000461284a6e9d3000049bf8d731a4f00004d9c515b6424000051ab1220b45f000055ee2510392c00005a67f3a6da6400005f1afc3a46e400006409d2a7cb05000069372109268900006ea5a86f9a950000745841a56a7900007a51ddf60c710000809587fd49f000008726647d91a300008e07b33dbff70000953ccfeea5be00009cc93318977a0000a4b0731152d10000acf644fa8aee0000b59e7dc96fc90000bead135787db0000c8261d7d37500000d20dd736539f0000dc689fd1264c0000e73afc2845ca0000f28997e7afbe0000fe5946dd945c00010aaf065747540001178ffe8acfb100012501840d9535000133091958af16000141ac705b5db4000150f16c1c3eb8000160de2269d13a00017178dd9ae614000182c81e5f9f33000194d29da3a7e00001a79f4e8257640001bb35604d77270001cf9c40a76d9f0001e4db9db197e10001fafb684fa4a000021203d680ccbf000229fd65cfcf85000242f0dddaa2af00025ce752f2d199000277ea28d791e800029403158aa0230002b13c2441031e0002cf9fb870e2340002ef3890fda81c00031011cb83ba9800033236e7c51e67000355b3cb386ee200037a94c4bba16a0003a0e6906c1e6c0003c8b65ba5cc490003f211c92abbe600041d06f5753b23000449a47b362701000477f978016dec0004a815912aca710004da08f8d4d7c700050de47334bbf7000543b95c0cbf4500057b99ac6045ce0005b5980063bf230005f1c79dab40370006303c799a9e3f0006710b401a05430006b4495a922b410006fa0cf73368e80007426d108b2b7000078d81756b5fb80007db62d127a62200082c2ab42c508100087ff39cf360090008d6d9015bf0e2000930f75868bbbd00098e6c246a93ea0009ef55fd9c0a1c000a526f60550375000ab6ce1eca2ec2000b1c77cf3f4bdd000b837226ccd4df000bebc2fa2d089c000c55703e8f32e9000cc0800a716a72000d2cf89680fe39000d9ae03e81cf03000e0a3d823cd377000e7b170676082a000eed7395ea0f76000f615a2253c7b9000fd6d1c57a216700104de1c24681770010c69185e3ffb0001140e8a8e7d3be0011bceef083474900123aac4fbf86f70012ba28e8c3afe700133b6d0e257b340013be814444ed170014436e42b371930014ca3cf5a6d51f001552f67f788c5d0015dda43a31c2f900166a4fb924aee80016f902ca93aaa5001789c779669ecb00181ca80eef494d0018b1af14bcf6d4001948e7568049600019e25be3ffae19001a7e18131d2b84001b1c2781ee38dd001bbc9618e65743001c5f700d152dd7001d04c1e278f292001dac986e65f2f3001e5700da04193b001f0408a4e3552d001fb3bda7a7d9ff0020662e16cf2e6300211b68858f177a0021d37be8cf73ec00228e779a40299600234c6b5b8c560500240d6759ac00860024d17c30559bfa002598baed90b6b600266335156b47d0002730fca5d31b28002802241a94f07a0028d6be7182f5bf0029aedf2ec45a3a002a8a9a614fcddb002b6a04a792d81e002c4d3334480a66002d343bd37e2c18002e1f34efd29a60002f0e3597e132fd0030015583ec404c0030f8ad1bbefdb50031f4557ccd6e360032f4688094639a0033f900c33cbbbc00350239aa8502700036102f6cf4d253003722ff195d7cf900383ac69eabb40a003957a4d40e20dc003a79b981750f48003ba125686f8b0b003cce0a4d6a8d3f003e008b01571973003f38cb6bbc702c004076f0953bc7260041bb20b28b4703004305832fee627000445640bd31f49d0045ad835a32f46700470b7663f6ef6b00487046a25dec9b0049dc225675c990004b4f394977a0f8004cc9bcdc784c08004e4be018d59d0e004fd5d7c16a86f5005167da6495059c005302206f1945960054a4e43fee40bd005650623d00c843005804d8e8fac6010059c288fa1d5e75005b89b5723d8c84005d5aa3b7f3d0d7005f359bb110a1c700611ae7de68700700630ad5790b50e0006505b490fdb2d500670bd82d88ee9d00691d966f3c0eee006b3b48b3b6cf56006d654bbb5a986e006f9bffd0ff28220071dfc8f3caa2f10074310f034f02010076903dee1135060078fdc5e2a0e266007b7a1b836a77a7007e05b81d703cd90080a119e21a5c4e00834cc4245152110086093f991a02610088d71a9beed286008bb6e977159321008ea946b036deb00091aed35980cb4a0094c83767a47d6c0097f6220d045613009b394a1a6f2bff009e926e65cc4c7c00a202563723f1d900a589d1bc78850700a929ba84ee6efb00ace2f403ca88ea00b0b66c1bda76cd00b4a51bb3e67e4e00b8b00754d9d89300bcd83fd25d2e1400c11ee2feaf026900c5851c6a9778e800ca0c263268344500ceb549d90e524700d381e13253de4200d873575d87c45100dd8b29d1df96f200e2cae97e05a30c00e8343bfc682f6e00edc8dcde04bac400f38a9f0d93ffee00f97b6e4d29f45e00ff9d50d0905de90105f268f6db9dd2010c7cf725f8933101133f5bcb38c2c1011a3c198430246c012175d7738f0c3b0128ef63c603bc570130abb66b9b906d0138adf40a94d5fd0140f9713119f4ac014991b5cbf66ece01527a80e900ae19015bb7ccccb306e501654dd36345c277016f4113168eab720179965412fc5fd4018452ae07390349018f7b8e6b5df94e019b16bf5e2f08f201a72a6f2895a48801b3bd3879951ae101c0d62b6f37a30c01ce7cd7838d844201dcb95677cffab601eb94585b200f1401fb1730ce40364a020b4be5aa233faf021c3d3f3454b1bd022df6da1233a8660240853b32dc88070253f5e5ef99018c02685774abf2a2ce027db9b4494df17d02942dc2ce8a2b4402abc631b2da116702c4972c4c4c39ca02deb6a2f6c2a46c02fa3c7ba00213f4031742c881c3663b0335e605f42ea5b9035645606af6dd6803788303dec52364039cc4761d67a3df03c332fdbf5b023503ebfc17d34de009041751feb35faa47002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000
def hi (i : ℕ) := (hiData >>> (64*i)) % (2^64)
def loData : ℕ := 0x000000000ae38a90000000000ae85e97000000000aed354c000000000af20eb0000000000af6eac5000000000afbc98c000000000b00ab08000000000b058f3a000000000b0a7624000000000b0f5fc8000000000b144c28000000000b193b45000000000b1e2d21000000000b2321bf000000000b281920000000000b2d1345000000000b321031000000000b370fe6000000000b3c1265000000000b4117b1000000000b461fcb000000000b4b2ab5000000000b503871000000000b554901000000000b5a5c66000000000b5f72a3000000000b648bba000000000b69a7ac000000000b6ec67c000000000b73e82b000000000b790cbb000000000b7e342e000000000b835e87000000000b888bc7000000000b8dbbf0000000000b92ef04000000000b982505000000000b9d5df5000000000ba299d6000000000ba7d8aa000000000bad1a73000000000bb25f33000000000bb7a6ec000000000bbcf1a0000000000bc23f51000000000bc79001000000000bcce3b2000000000bd23a66000000000bd7941f000000000bdcf0df000000000be250a9000000000be7b37e000000000bed1960000000000bf28252000000000bf7ee55000000000bfd5d6c000000000c02cf99000000000c0844de000000000c0dbd3d000000000c1338b8000000000c18b751000000000c1e390a000000000c23bde6000000000c2945e6000000000c2ed10d000000000c345f5d000000000c39f0d8000000000c3f8580000000000c451d58000000000c4ab861000000000c50569e000000000c55f811000000000c5b9cbc000000000c6144a2000000000c66efc4000000000c6c9e25000000000c724fc7000000000c7804ad000000000c7dbcd8000000000c83784b000000000c893708000000000c8ef912000000000c94be6a000000000c9a8713000000000ca0530f000000000ca62261000000000cabf50b000000000cb1cb0f000000000cb7a46f000000000cbd812e000000000cc3614e000000000cc944d1000000000ccf2bba000000000cd5160b000000000cdb03c7000000000ce0f4ef000000000ce6e987000000000cece190000000000cf2dd0d000000000cf8dc01000000000cfede6e000000000d04e456000000000d0aedbb000000000d10faa0000000000d170b08000000000d1d1ef5000000000d233669000000000d295167000000000d2f6ff2000000000d35920b000000000d3bb7b6000000000d41e0f4000000000d480dc9000000000d4e3e37000000000d547240000000000d5aa9e7000000000d60e52e000000000d672418000000000d6d66a7000000000d73acde000000000d79f6c0000000000d80444f000000000d86958e000000000d8cea7f000000000d934325000000000d999f83000000000d9fff9b000000000da66370000000000daccb04000000000db3365a000000000db9a575000000000dc01857000000000dc68f03000000000dcd097c000000000dd387c4000000000dda09de000000000de08fcd000000000de71993000000000deda734000000000df438b1000000000dface0e000000000e01674d000000000e080472000000000e0ea57e000000000e154a75000000000e1bf35a000000000e22a02f000000000e2950f7000000000e3005b5000000000e36be6b000000000e3d7b1d000000000e443bcd000000000e4b007e000000000e51c933000000000e5895ef000000000e5f66b5000000000e663b88000000000e6d146a000000000e73f15e000000000e7ad268000000000e81b78a000000000e88a0c7000000000e8f8e22000000000e967f9e000000000e9d753e000000000ea46f05000000000eab6cf6000000000eb26f14000000000eb97562000000000ec07fe3000000000ec78e9a000000000ecea18a000000000ed5b8b6000000000edcd421000000000ee3f3ce000000000eeb17c0000000000ef23ffa000000000ef96c80000000000f009d54000000000f07d27a000000000f0f0bf4000000000f1649c6000000000f1d8bf3000000000f24d27e000000000f2c1d6a000000000f336cba000000000f3ac072000000000f421895000000000f497526000000000f50d628000000000f583b9e000000000f5fa58c000000000f6713f5000000000f6e86dc000000000f75fe44000000000f7d7a31000000000f84faa5000000000f8c7fa5000000000f940933000000000f9b9753000000000fa32a08000000000faac155000000000fb25d3e000000000fb9fdc6000000000fc1a2f1000000000fc94cc2000000000fd0fb3c000000000fd8ae63000000000fe0663a000000000fe822c5000000000fefe407000000000ff7aa03000000000fff74bd000000001007443900000000100f1879000000001016f18200000000101ecf57000000001026b1fb00000000102e997200000000103685c000000000103e76e80000000010466ced00000000104e67d3000000001056679e00000000105e6c5200000000106675f200000000106e8481000000001076980400000000107eb07d000000001086cdf100000000108ef06300000000109717d700000000109f44510000000010a775d40000000010afac640000000010b7e8050000000010c028bb0000000010c86e890000000010d0b9730000000010d9097d0000000010e15eab0000000010e9b9010000000010f218820000000010fa7d32000000001102e71500000000110b562f000000001113ca8400000000111c4418000000001124c2ef00000000112d470c000000001135d07400000000113e5f2a000000001146f33300000000114f8c920000000011582b4b000000001160cf6300000000116978dd00000000117227bd00000000117adc0800000000118395c100000000118c54ed000000001195199000000000119de3ad0000000011a6b3490000000011af88680000000011b8630f0000000011c143410000000011ca29020000000011d314570000000011dc05440000000011e4fbcd0000000011edf7f60000000011f6f9c4000000001200013b0000000012090e5f000000001212213400000000121b39bf000000001224580400000000122d7c07000000001236a5cd00000000123fd55a0000000012490ab200000000125245da00000000125b86d6000000001264cdab00000000126e1a5d0000000012776cf0000000001280c56900000000128a23cd000000001293881f00000000129cf2650000000012a662a30000000012afd8dd0000000012b955180000000012c2d7590000000012cc5fa40000000012d5edfe0000000012df826c0000000012e91cf20000000012f2bd950000000012fc6459000000001306114300000000130fc4580000000013197d9d0000000013233d1600000000132d02c8000000001336ceb8000000001340a0ea00000000134a7964000000001354582a00000000135e3d4100000000136828ae0000000013721a7600000000137c129e000000001386112a000000001390162000000000139a21840000000013a4335c0000000013ae4bac0000000013b86a7a0000000013c28fca0000000013ccbba10000000013d6ee050000000013e126fa0000000013eb66860000000013f5acae0000000013fff97700000000140a4ce6000000001414a70000000000141f07ca0000000014296f4a000000001433dd8400000000143e527e000000001448ce3e00000000145350c800000000145dda220000000014686a51000000001473015a00000000147d9f430000000014884411000000001492efc900000000149da2710000000014a85c0f0000000014b31ca70000000014bde43f0000000014c8b2dd0000000014d388860000000014de65400000000014e949100000000014f433fc0000000014ff260900000000150a1f3d0000000015151f9d000000001520272f00000000152b35f90000000015364c01000000001541694c00000000154c8de0000000001557b9c2000000001562ecf900000000156e278a000000001579697b000000001584b2d1000000001590039300000000159b5bc70000000015a6bb720000000015b2229a0000000015bd91450000000015c907790000000015d4853c0000000015e00a940000000015eb97870000000015f72c1c000000001602c85800000000160e6c4100000000161a17dd000000001625cb33000000001631864800000000163d492300000000164913ca000000001654e643000000001660c09400000000166ca2c40000000016788cd90000000016847ed900000000169078cb00000000169c7ab50000000016a8849d0000000016b496890000000016c0b0800000000016ccd2890000000016d8fcaa0000000016e52ee90000000016f1694d0000000016fdabdd000000001709f69f0000000017164999000000001722a4d200000000172f085100000000173b741d000000001747e83c00000000175464b5000000001760e98e00000000176d76cf00000000177a0c7e000000001786aaa200000000179351410000000017a000630000000017acb80e0000000017b9784a0000000017c6411d0000000017d3128e0000000017dfeca50000000017eccf680000000017f9bade000000001806af0e000000001813ac00000000001820b1ba00000000182dc04400000000183ad7a5000000001847f7e40000000018552108000000001862531800000000186f8e1c00000000187cd21b00000000188a1f1d00000000189775280000000018a4d4440000000018b23c790000000018bfadce0000000018cd284a0000000018daabf50000000018e838d60000000018f5cef50000000019036e5a000000001911170c00000000191ec91200000000192c847500000000193a493c000000001948176e000000001955ef14000000001963d035000000001971bad900000000197faf0800000000198dacca00000000199bb4270000000019a9c5260000000019b7dfd00000000019c6042c0000000019d432430000000019e26a1c0000000019f0abc00000000019fef737000000001a0d4c89000000001a1babbe000000001a2a14de000000001a3887f1000000001a470500000000001a558c13000000001a641d32000000001a72b866000000001a815db7000000001a900d2d000000001a9ec6d1000000001aad8aab000000001abc58c4000000001acb3125000000001ada13d6000000001ae900df000000001af7f849000000001b06fa1d000000001b160664000000001b251d26000000001b343e6c000000001b436a3f000000001b52a0a8000000001b61e1af000000001b712d5e000000001b8083bd000000001b8fe4d6000000001b9f50b1000000001baec758000000001bbe48d3000000001bcdd52c000000001bdd6c6c000000001bed0e9c000000001bfcbbc5000000001c0c73f0000000001c1c3727000000001c2c0573000000001c3bdede000000001c4bc370000000001c5bb334000000001c6bae32000000001c7bb475000000001c8bc605000000001c9be2ed000000001cac0b36000000001cbc3ee9000000001ccc7e11000000001cdcc8b7000000001ced1ee4000000001cfd80a3000000001d0dedfd000000001d1e66fd000000001d2eebac000000001d3f7c14000000001d50183f000000001d60c038000000001d717408000000001d8233b9000000001d92ff56000000001da3d6e9000000001db4ba7c000000001dc5aa19000000001dd6a5ca000000001de7ad9a000000001df8c194000000001e09e1c1000000001e1b0e2d000000001e2c46e1000000001e3d8be9000000001e4edd4f000000001e603b1d000000001e71a55e000000001e831c1d000000001e949f65000000001ea62f40000000001eb7cbba000000001ec974dd000000001edb2ab4000000001eeced4a000000001efebcab000000001f1098e1000000001f2281f7000000001f3477f9000000001f467af1000000001f588aeb000000001f6aa7f2000000001f7cd212000000001f8f0956000000001fa14dc9000000001fb39f77000000001fc5fe6b000000001fd86ab1000000001feae455000000001ffd6b6200000000200fffe4000000002022a1e600000000203551750000000020480e9c00000000205ad96700000000206db1e200000000208098190000000020938c180000000020a68deb0000000020b99d9e0000000020ccbb3d0000000020dfe6d50000000020f320720000000021066820000000002119bdec00000000212d21e1000000002140940d000000002154147c000000002167a33a00000000217b405400000000218eebd70000000021a2a5d00000000021b66e4b0000000021ca45550000000021de2afb0000000021f21f4a000000002206224f00000000221a341600000000222e54ad0000000022428421000000002256c28000000000226b0fd600000000227f6c31000000002293d79e0000000022a8522b0000000022bcdbe50000000022d174d90000000022e61d150000000022fad4a700000000230f9b9c000000002324720300000000233957e800000000234e4d5a0000000023635267000000002378671c00000000238d8b880000000023a2bfb90000000023b803bd0000000023cd57a20000000023e2bb760000000023f82f4700000000240db324000000002423471c000000002438eb3c00000000244e9f94000000002464643200000000247a39240000000024901e7a0000000024a614420000000024bc1a8b0000000024d231640000000024e858db0000000024fe9100000000002514d9e200000000252b33900000000025419e19000000002558198d00000000256ea5fb000000002585437200000000259bf2020000000025b2b1ba0000000025c982aa0000000025e064e20000000025f7587100000000260e5d6700000000262573d400000000263c9bc8000000002653d55200000000266b20830000000026827d6b000000002699ec1a0000000026b16ca10000000026c8ff0f0000000026e0a3760000000026f859e5000000002710226d000000002727fd1f00000000273fea0b000000002757e94200000000276ffad50000000027881ed50000000027a055530000000027b89e600000000027d0fa0c0000000027e96869000000002801e98900000000281a7d7c000000002833245400000000284bde22000000002864aaf800000000287d8ae80000000028967e030000000028af845b0000000028c89e010000000028e1cb080000000028fb0b820000000029145f8000000000292dc7150000000029474253000000002960d14c00000000297a74130000000029942aba0000000029adf5530000000029c7d3f20000000029e1c6a80000000029fbcd89000000002a15e8a7000000002a301816000000002a4a5be8000000002a64b430000000002a7f2102000000002a99a271000000002ab43890000000002acee372000000002ae9a32b000000002b0477cf000000002b1f6171000000002b3a6025000000002b5573fe000000002b709d11000000002b8bdb72000000002ba72f34000000002bc2986c000000002bde172e000000002bf9ab8f000000002c1555a3000000002c31157e000000002c4ceb35000000002c68d6dd000000002c84d88a000000002ca0f052000000002cbd1e49000000002cd96284000000002cf5bd19000000002d122e1c000000002d2eb5a3000000002d4b53c4000000002d680894000000002d84d428000000002da1b697000000002dbeaff6000000002ddbc05b000000002df8e7dc000000002e16268f000000002e337c8a000000002e50e9e3000000002e6e6eb1000000002e8c0b0a000000002ea9bf05000000002ec78ab9000000002ee56e3c000000002f0369a5000000002f217d0b000000002f3fa885000000002f5dec2a000000002f7c4812000000002f9abc54000000002fb94907000000002fd7ee43000000002ff6ac2000000000301582b5000000003034721b0000000030537a690000000030729bb8000000003091d61f0000000030b129b70000000030d096980000000030f01cdb00000000310fbc9900000000312f75ea00000000314f48e700000000316f35a900000000318f3c490000000031af5ce10000000031cf97890000000031efec5b0000000032105b71000000003230e4e400000000325188ce0000000032724749000000003293206e0000000032b414580000000032d523210000000032f64ce400000000331791bb000000003338f1c000000000335a6d0e00000000337c03c000000000339db5f10000000033bf83bc0000000033e16d3c000000003403728c00000000342593c8000000003447d10b00000000346a2a7100000000348ca0160000000034af32160000000034d1e08c0000000034f4ab95000000003517934d00000000353a97d100000000355db93d000000003580f7ae0000000035a453400000000035c7cc110000000035eb623d00000000360f15e2000000003632e71d000000003656d60c00000000367ae2cc00000000369f0d7b0000000036c356370000000036e7bd1d00000000370c424c000000003730e5e2000000003755a7fe00000000377a88be00000000379f88410000000037c4a6a60000000037e9e40b00000000380f4090000000003834bc5400000000385a577600000000388012160000000038a5ec540000000038cbe64f0000000038f2002800000000391839ff00000000393e93f30000000039650e2600000000398ba8b80000000039b263c90000000039d93f7b000000003a003bee000000003a275944000000003a4e979e000000003a75f71d000000003a9d77e4000000003ac51a13000000003aecddcd000000003b14c334000000003b3cca6b000000003b64f393000000003b8d3ed0000000003bb5ac44000000003bde3c12000000003c06ee5d000000003c2fc348000000003c58baf7000000003c81d58d000000003cab132e000000003cd473fe000000003cfdf821000000003d279fbb000000003d516af1000000003d7b59e7000000003da56cc2000000003dcfa3a7000000003df9febb000000003e247e23000000003e4f2205000000003e79ea86000000003ea4d7cc000000003ecfe9fd000000003efb2140000000003f267dba000000003f51ff92000000003f7da6ef000000003fa973f8000000003fd566d40000000040017faa00000000402dbea100000000405a23e1000000004086af920000000040b361dc0000000040e03ae700000000410d3adc00000000413a61e3000000004167b02400000000419525c90000000041c2c2fb0000000041f087e300000000421e74ab00000000424c897d00000000427ac6820000000042a92be50000000042d7b9d0000000004306706e0000000043354fe9000000004364586c0000000043938a230000000043c2e5390000000043f269d9000000004422182f000000004451f067000000004481f2ae0000000044b21f300000000044e27619000000004512f797000000004543a3d60000000045747b040000000045a57d4e0000000045d6aae200000000460803ee00000000463988a000000000466b392700000000469d15b10000000046cf1e6d000000004701538a000000004733b53700000000476643a4000000004798ff010000000047cbe77d0000000047fefd490000000048324096000000004865b19400000000489950740000000048cd1d67000000004901189f000000004935424d0000000049699aa400000000499e21d50000000049d2d813000000004a07bd90000000004a3cd280000000004a721715000000004aa78b83000000004add2ffe000000004b1304b9000000004b4909e9000000004b7f3fc2000000004bb5a679000000004bec3e42000000004c230753000000004c5a01e2000000004c912e24000000004cc88c4f000000004d001c99000000004d37df39000000004d6fd466000000004da7fc57000000004de05743000000004e18e562000000004e51a6eb000000004e8a9c17000000004ec3c51f000000004efd223b000000004f36b3a4000000004f707993000000004faa7442000000004fe4a3eb00000000501f08c8000000005059a31400000000509473090000000050cf78e300000000510ab4dc0000000051462731000000005181d01d0000000051bdafdd0000000051f9c6ad00000000523614ca0000000052729a710000000052af57e00000000052ec4d540000000053297b0c000000005366e1460000000053a480410000000053e2583c000000005420697600000000545eb42f00000000549d38a70000000054dbf71e00000000551aefd500000000555a230d00000000559991070000000055d93a050000000056191e490000000056593e1500000000569999ac0000000056da315100000000571b054700000000575c15d200000000579d63360000000057deedb8000000005820b59c000000005862bb270000000058a4fe9f0000000058e7804a00000000592a406d00000000596d3f500000000059b07d390000000059f3fa6f000000005a37b73b000000005a7bb3e4000000005abff0b2000000005b046dee000000005b492be2000000005b8e2ad7000000005bd36b16000000005c18eceb000000005c5eb09f000000005ca4b67e000000005ceafed3000000005d3189ea000000005d78580f000000005dbf698f000000005e06beb7000000005e4e57d4000000005e963535000000005ede5727000000005f26bdf9000000005f6f69fa000000005fb85b7a00000000600192c800000000604b1035000000006094d4110000000060dedeae000000006129305d000000006173c9700000000061beaa3a000000006209d30d000000006255443d0000000062a0fe1e0000000062ed01040000000063394d43000000006385e3300000000063d2c32200000000641fed6e00000000646d626a0000000064bb226d0000000065092dcf00000000655784e80000000065a628100000000065f5179f00000000664453ef000000006693dd5a0000000066e3b43a000000006733d8e90000000067844bc30000000067d50d230000000068261d660000000068777ce80000000068c92c0600000000691b2b1e00000000696d7a8e0000000069c01ab5000000006a130bf1000000006a664ea3000000006ab9e32a000000006b0dc9e8000000006b62033d000000006bb68f8c000000006c0b6f36000000006c60a29f000000006cb62a29000000006d0c0639000000006d623733000000006db8bd7c000000006e0f9979000000006e66cb91000000006ebe542a000000006f1633ab000000006f6e6a7c000000006fc6f90600000000701fdfb10000000070791ee70000000070d2b71100000000712ca89b000000007186f3ef0000000071e1997a00000000723c99a7000000007297f4e40000000072f3ab9e00000000734fbe430000000073ac2d42000000007408f90b000000007466220d0000000074c3a8b90000000075218d8000000000757fd0d40000000075de732800000000763d74ef00000000769cd69c0000000076fc98a400000000775cbb7c0000000077bd3f9900000000781e257200000000787f6d7e0000000078e11834000000007943260d0000000079a59782000000007a086d0c000000007a6ba726000000007acf464b000000007b334af6000000007b97b5a4000000007bfc86d2000000007c61befe000000007cc75ea6000000007d2d664a000000007d93d669000000007dfaaf84000000007e61f21d000000007ec99eb5000000007f31b5d0000000007f9a37f1000000008003259c00000000806c7f560000000080d645a600000000814079110000000081ab1a1f0000000082162958000000008281a7450000000082ed9470000000008359f1630000000083c6bea9000000008433fccf0000000084a1ac6100000000850fcdec00000000857e61ff0000000085ed692a00000000865ce3fc0000000086ccd30600000000873d36da0000000087ae100b00000000881f5f2b00000000889124cf000000008903618c00000000897615f80000000089e942aa000000008a5ce839000000008ad1073e000000008b45a053000000008bbab411000000008c304314000000008ca64df8000000008d1cd55a000000008d93d9d7000000008e0b5c0f000000008e835ca1000000008efbdc2e000000008f74db57000000008fee5abf0000000090685b090000000090e2dcda00000000915de0d70000000091d967a700000000925571f00000000092d2005b00000000934f13920000000093ccac3e00000000944acb0b0000000094c970a50000000095489dba0000000095c852f7000000009648910c0000000096c958a900000000974aaa800000000097cc874300000000984eefa60000000098d1e45d000000009955661d0000000099d9759e000000009a5e1397000000009ae340c1000000009b68fdd5000000009bef4b8f000000009c762aab000000009cfd9be7000000009d85a000000000009e0e37b6000000009e9763ca000000009f2124fe000000009fab7c1500000000a03669d200000000a0c1eefb00000000a14e0c5700000000a1dac2ad00000000a26812c600000000a2f5fd6c00000000a384836b00000000a413a58f00000000a4a364a600000000a533c17e00000000a5c4bce800000000a65657b600000000a6e892ba00000000a77b6ec800000000a80eecb500000000a8a30d5800000000a937d18900000000a9cd3a2100000000aa6347fb00000000aaf9fbf300000000ab9156e500000000ac2959b000000000acc2053400000000ad5b5a5300000000adf559ef00000000ae9004eb00000000af2b5c2e00000000afc7609e00000000b064132300000000b10174a700000000b19f861500000000b23e485900000000b2ddbc6200000000b37de31f00000000b41ebd8100000000b4c04c7a00000000b56290fe00000000b6058c0200000000b6a93e7d00000000b74da96800000000b7f2cdbc00000000b898ac7500000000b93f469100000000b9e69d0d00000000ba8eb0ea00000000bb37832a00000000bbe114d000000000bc8b66e100000000bd367a6400000000bde2506100000000be8ee9e200000000bf3c47f300000000bfea6ba100000000c09955fb00000000c149081100000000c1f982f600000000c2aac7be00000000c35cd77f00000000c40fb35000000000c4c35c4a00000000c577d38900000000c62d1a2a00000000c6e3314b00000000c79a1a0c00000000c851d59000000000c90a64fc00000000c9c3c97500000000ca7e042300000000cb39162f00000000cbf500c600000000ccb1c51400000000cd6f644a00000000ce2ddf9800000000ceed383200000000cfad6f4e00000000d06e862200000000d1307de800000000d1f357db00000000d2b7153800000000d37bb73f00000000d4413f3100000000d507ae5100000000d5cf05e500000000d697473400000000d760738900000000d82a8c2e00000000d8f5927200000000d9c187a500000000da8e6d1a00000000db5c442500000000dc2b0e1c00000000dcfacc5800000000ddcb803500000000de9d2b1000000000df6fce4800000000e0436b4000000000e118035c00000000e1ed980200000000e2c42a9c00000000e39bbc9400000000e4744f5800000000e54de45900000000e6287d0900000000e7041adc00000000e7e0bf4a00000000e8be6bcd00000000e99d21e100000000ea7ce30500000000eb5db0ba00000000ec3f8c8400000000ed2277e900000000ee06747300000000eeeb83ad00000000efd1a72500000000f0b8e06c00000000f1a1311500000000f28a9ab700000000f3751eeb00000000f460bf4c00000000f54d7d7800000000f63b5b1100000000f72a59ba00000000f81a7b1a00000000f90bc0db00000000f9fe2ca900000000faf1c03300000000fbe67d2b00000000fcdc654600000000fdd37a3d00000000fecbbdca00000000ffc531ab0000000100bfd7a10000000101bbb1700000000102b8c0de0000000103b707b60000000104b687c50000000105b742dc0000000106b93acd0000000107bc716f0000000108c0e89c0000000109c6a231000000010acda00f000000010bd5e418000000010cdf7034000000010dea464c000000010ef6684e000000011003d82b00000001111297d7000000011222a94a0000000113340e7f000000011446c97500000001155adc2d00000001167048ad00000001178710ff00000001189f372f0000000119b8bd4d000000011ad3a56e000000011beff1a9000000011d0da41a000000011e2cbee0000000011f4d441e00000001206f35fb00000001219296a10000000122b7683f0000000123ddad06000000012505672e00000001262e98f0000000012759448a0000000128856c3f0000000129b31254000000012ae23914000000012c12e2ce000000012d4511d4000000012e78c87c000000012fae09220000000130e4d62400000001321d31e70000000133571ed10000000134929f4f0000000135cfb5d200000001370e64ce00000001384eaebd000000013990961c000000013ad41d6e000000013c194739000000013d60160a000000013ea88c70000000013ff2ad0000000001413e7a5400000001428bf70a0000000143db25c500000001452c092d00000001467ea3ee0000000147d2f8bb0000000149290a4a000000014a80db57000000014bda6ea2000000014d35c6f1000000014e92e70f000000014ff1d1cc00000001515289fd0000000152b5127d0000000154196e2b00000001557f9fec0000000156e7aaab00000001585191580000000159bd56e8000000015b2afe56000000015c9a8aa2000000015e0bfed2000000015f7f5df20000000160f4ab1300000001626be94d0000000163e51bbc00000001656045830000000166dd69ca00000001685c8bc00000000169ddae9a000000016b60d592000000016ce603e8000000016e6d3ce4000000016ff683d3000000017181dc0700000001730f48db00000001749ecdae0000000176306de70000000177c42cf200000001795a0e42000000017af21552000000017c8c45a2000000017e28a2b9000000017fc73025000000018167f17b00000001830aea560000000184b01e59000000018657912d00000001880146830000000189ad4213000000018b5b879b000000018d0c1ae1000000018ebeffb200000001907439e300000001922bcd510000000193e5bdde0000000195a20f76000000019760c60b000000019921e597000000019ae5721d000000019cab6fa6000000019e73e24400000001a03ece1100000001a20c372f00000001a3dc21c700000001a5ae920b00000001a7838c3500000001a95b148800000001ab352f4e00000001ad11e0db00000001aef12d8a00000001b0d319c000000001b2b7a9e900000001b49ee27c00000001b688c7f700000001b8755ee100000001ba64abcb00000001bc56b34f00000001be4b7a0f00000001c04304b700000001c23d57fc00000001c43a789c00000001c63a6b6000000001c83d351900000001ca42daa200000001cc4b60e100000001ce56ccc400000001d065234300000001d276696200000001d48aa42d00000001d6a1d8bb00000001d8bc0c2d00000001dad943ae00000001dcf9847500000001df1cd3c200000001e14336e000000001e36cb32500000001e5994df200000001e7c90cb200000001e9fbf4dc00000001ec320bf200000001ee6b578100000001f0a7dd2200000001f2e7a27800000001f52aad3200000001f771030c00000001f9baa9cc00000001fc07a74500000001fe5801550000000200abbde7000000020302e2f200000002055d767a0000000207bb7e8e000000020a1d014a000000020c8204d7000000020eea8f6a000000021156a7460000000213c652bb00000002163998250000000218b07dee000000021b2b0a8d000000021da9448800000002202b32700000000222b0dae600000002253a44980000000227c77641000000022a5876ac000000022ced4cb2000000022f85ff3a00000002322295390000000234c315b300000002376787bb000000023a0ff273000000023cbc5d0c000000023f6ccec70000000242214ef30000000244d9e4f0000000024796982d000000024a577028000000024d1c7471000000024fe5aca60000000252b32077000000025584d7a400000002585ad9fd000000025b352f63000000025e13dfc80000000260f6f32f0000000263de71ad0000000266ca63680000000269bad098000000026cafc186000000026fa93e8d0000000272a7501a0000000275a9feae0000000278b152da000000027bbd5543000000027ece0ea10000000281e387bf0000000284fdc97b00000002881cdcc5000000028b40caa3000000028e699c2e0000000291975a920000000294ca0f10000000029801c2fe000000029b3e7fc5000000029e804ee400000002a1c739ee00000002a5134a8c00000002a8648a7d00000002abbb039400000002af16bfba00000002b277c8f000000002b5de294b00000002b949eaf800000002bcbb183a00000002c031bb6b00000002c3addefc00000002c72f8d7600000002cab6d17900000002ce43b5be00000002d1d6451500000002d56e8a6600000002d90c90b300000002dcb0631600000002e05a0cc200000002e409990400000002e7bf134200000002eb7a86fc00000002ef3bffcd00000002f303896900000002f6d12f9f00000002faa4fe5a00000002fe7f01a000000003025f4592000000030645d66c000000030a32c088000000030e26105a00000003121fd2750000000316201388000000031a26e05f000000031e3445e4000000032248511f0000000326630f35000000032a848d6b000000032eacd9230000000332dbffe10000000337120f45000000033b4f1512000000033f931f290000000343de3b8c000000034830785e000000034c89e3e30000000350ea8c8000000003555280bd0000000359c1cf44000000035e3886e00000000362b6b68100000003673c6d38000000036bc9ba3c00000003705eace70000000374fb54b700000003799fc150000000037e4c027a00000003830028230000000387bc4260000000038c80616b00000003914c95a5000000039620ef97000000039afd7ff1000000039fe2578b00000003a4cf876700000003a9c520ae00000003aec334b400000003b3c9d4f600000003b8d9131b00000003bdf100f600000003c311b08400000003c83b33ee00000003cd6d9d8900000003d2a8ffd800000003d7ed6d8a00000003dd3af97c00000003e291b6b900000003e7f1b87a00000003ed5b122800000003f2cdd75c00000003f84a1bdf00000003fdcff3aa00000004035f72e80000000408f8adf6000000040e9bb962000000041448a9ef0000000419ff9492000000041fc08e7500000004258bacf6000000042b6105a9000000043140ae5700000004372abd00000000043d1f47db00000004431e65570000000449282c1a000000044f3cb30500000004555c1131000000045b865df20000000461bbb0d70000000467fc21aa000000046e47c87100000004749ebd70000000047b01192900000004816ef45a0000000487e86803000000048e6d8d610000000494fe7df4000000049b9b537b00000004a24427f900000004a8f915b200000004afba372f00000004b687a73d00000004bd6180ed00000004c447df9700000004cb3adeda00000004d23a9a9b00000004d9472f0900000004e060b89b00000004e787541300000004eebb1e7d00000004f5fc353200000004fd4ab5d70000000504a6be5e000000050c106d09000000051387e068000000051b0d375c0000000522a09118000000052a420d200000000531f1cb4c0000000539afebc800000005417c8f15000000054957d60b000000055141e1d900000005593ad406000000056142ce73000000056959f35b00000005718065550000000579b647540000000581fbbcaa000000058a50e9060000000592b5f079000000059b2af77400000005a3b022cb00000005ac4597b500000005b4eb7bce00000005bda1f51800000005c66929fd00000005cf41414f00000005d82a624a00000005e124b49500000005ea30604300000005f34d8dd500000005fc7c663c0000000605bd12d8000000060f0fbd7c000000061874906e0000000621ebb668000000062b755a9b000000063511a8b0000000063ec0ccc9000000064882f38100000006525849f1000000065c40fdaf00000006663d3cd100000006704d35ed000000067a71181c0000000684a912fb000000068ef556ad00000006995613dc00000006a3cb7bbd00000006ae55c00e00000006b8f5131a00000006c3a9a7bc00000006ce73b15e00000006d95363fc00000006e448f42800000006ef54970800000006fa76825b0000000705aeec790000000710fe0c57000000071c6419880000000727e14c3d000000073375dd4b000000073f22062a000000074ae600f90000000756c2087f0000000762b6582d000000076ec32c22000000077ae8c12b00000007872754c700000007937f2528000000079ff0713700000007ac7b789500000007b9207b9e00000007c5dfbb6c00000007d2b979d800000007dfadf97d00000007ecbd7dbc00000007f9e84abe00000008072ea576000000081490d3a300000008220f1bd4000000082fa9c56c000000083d6118a3000000084b355e88000000085926e106000000086735eae6000000087562c7d20000000883adc4590000000892172df100000008a09f52fa00000008af4682c200000008be0d0d8800000008ccf3447f00000008dbf979d100000008eb2000a400000008fa672d1d0000000909cf5461000000091958cc9c000000092903ed020000000938d10dd50000000948c088670000000958d2b71e000000096907f579000000097960a0130000000989dd14a6000000099a7db21100000009ab42d85b00000009bc2ce8b800000009cd3c458c00000009de71527000000009efcc74370000000a014e10f10000000a12f68ff10000000a24c659d00000000a36bdd8740000000a48dd77120000000a5b25a2340000000a6d96c7c00000000a803156f90000000a92f5c0870000000aa5e4767b0000000ab8fdec540000000acc4297060000000adfb2ecfe0000000af34f66270000000b07187bf00000000b1b0ea9530000000b2f326ada0000000b43843ea30000000b5804a4690000000b6cb41d880000000b81932d040000000b96a2578f0000000babe223900000000bc15319290000000bd6f5c23d0000000beccaaa770000000c02d25f520000000c190d70200000000c2f7c6e0e0000000c461fec2f0000000c5cf87f810000000c7406bef50000000c8b4b43770000000ca2c6a7f60000000cba79896b0000000cd26486e00000000cea88417b0000000d02e55c830000000d1b7c7d6c0000000d344e4bdc0000000d4d5b71b60000000d66a49b220000000d802a76960000000d99edb4e00000000db3ef092f0000000dce2f291b0000000de8aeccb00000000e036eae790000000e1e6f8b880000000e39b223820000000e553738a80000000e70ff8fe20000000e8d0bf0ca0000000ea95d25b70000000ec5f3fbc90000000ee2d142f30000000efff5ce070000000f1d6272c30000000f3b1809dd0000000f59176f0c0000000f7761811a0000000f95f721ed0000000fb4d936950000000fd408a7590000000ff3865fc60000001013534ebb00000010337066780000001053de9cad00000010749eea880000001095b24cc400000010b719c3b800000010d8d6536700000010fae90390000000111d52dfbf000000114014f75b0000001163305dba0000001186a62a3100000011aa77782600000011cea5672000000011f3311add00000012181bbb63000000123d66751200000012631278b9000000128920fbac00000012af9337d500000012d66a6bcb00000012fda7dae800000013254ccd5e000000134d5a904e0000001375d275de000000139eb5d55200000013c8060b2500000013f1c47920000000141bf286730000001446919fd10000001471a33789000000149d28c5a400000014c923c7fd00000014f595c2620000001522803eae000000154fe4cceb000000157dc5036d00000015ac227ef600000015dafee2d5000000160a5bd908000000163a3b125f000000166a9e46a0000000169b8734ad00000016ccf7a2a700000016fef15e190000001731763c1e000000176488198b000000179828db1a00000017cc5a6d9700000018011ec60e000000183677e1f8000000186c67c77000000018a2f0856200000018da1433c00000001911d4f3ba000000194a34eff50000001983365cc300000019bcdb786400000019f7268b400000001a3219e82a0000001a6db7eca30000001aaa0301210000001ae6fd99560000001b24aa347d0000001b630b5da80000001ba223ac120000001be1f5c3760000001c228454650000001c63d21ca70000001ca5e1e7980000001ce8b68e8f0000001d2c52f9490000001d70ba1e550000001db5ef03890000001dfbf4be7b0000001e42ce75000000001e8a7f5daf0000001ed30ac06e0000001f1c73f7030000001f66be6dad0000001fb1eda3c40000001ffe052c62000000204b08af150000002098fbe89900000020e7e2ab9a0000002137c0e18400000021889a8b5d00000021da73c2a5000000222d50ba4c000000228135bfac00000022d6273b95000000232c29b36a000000238341ca4600000023db74423a0000002434c5fd97000000248f3c004d00000024eadb715e0000002547a99c6500000025a5abf3340000002604e80f8a000000266563b4e300000026c724d261000000272a3184d6000000278e9018e800000027f4470d57000000285b5d156600000028c3d91b6c000000292dc2438500000029991fee740000002a05f9bcac0000002a7457918c0000002ae44196cc0000002b55c0401d0000002bc8dc4f060000002c3d9ed6fb0000002cb41141b40000002d2c3d53c90000002da62d31990000002e21eb64780000002e9f82e0370000002f1eff08ff0000002fa06bb9870000003023d549b400000030a94895990000003130d304ef00000031ba8292fd000000324665d70400000032d48c0d2a0000003365051ffb00000033f7e1b27d000000348d332ae500000035250bbdf700000035bf7e7b1c000000365c9f593900000036fc834453000000379f402c090000003844ed12fa00000038eda21f1b000000399978ab160000003a488b58b70000003afaf624870000003bb0d67a960000003c6a4b4c920000003d277529400000003de87655650000003ead72e6390000003f7690dd820000004043f847670000004115d35a1d00000041ec4e978500000042c798f0e200000043a7e3ecbc000000448d63cf1b00000045784fc43e0000004668e20de9000000475f583385000000485bf3352a000000495ef7c1d10000004a68ae70d10000004b7963fee50000004c91698ee70000004db114ee810000004ed8c0df0f0000005008cd62ef0000005141a00f870000005283a4644700000053cf4c26f600000055250fc59600000056856ebe3a00000057f0f00d27000000596822a19f0000005aeb9dd9bd0000005c7c0205cd0000005e19f8f3970000005fc636820b0000006181793ddd000000634c8b078e000000652841c3730000006715801458000000691536215f0000006b286267b40000006d501298c80000006f8d6485b300000071e187187b000000744dbb5bf500000076d35593130000007973be60660000007c3073feb50000007f0b0b8b9300000082053264e40000008520af9a4e000000885f6573a80000008bc3530d7e0000008f4e960cd000000093036c6b4800000096e4365d260000009af37852400000009f33dd137b000000a3a837fe37000000a853875f3a000000ad38f6eec0000000b25be26f60000000b7bfd87195000000bd689d3dd1000000c35a2de70d000000c998c387f8000000d028d6ace7000000d70f22ecdb000000de50aab404000000e5f2bb424a000000edfaf0e083000000f66f3b4f22000000ff55e2715300000108b58b379600000112953ccd110000011cfc660b0d00000127f2e3362300000133810408e40000013faf920fe90000014c87d75b750000015a13a58af9000001685d5d371c000001776ff5bf090000018757057e15000001981eca6f0e000001a9d43342c2000001bc84e8ef9c000001d03f58c084000001e512bee972000001fb0f31a88c0000021245acfaf10000022ac81eecb600000244a9748bf90000025ffda787650000027cd9cc80d00000029b54221d38000002bb8420dbb5000002dd828bbd95000003016981ca460000032754907a570000034f60c7154e00000379accb0ed5000003a658ed7040000003d587415c38000004075bb3bafc0000043bfc241e7a00000473907eee3c000004ae42d8ec0e000004ec3f8c23190000052db556541c00000572d578f278000005bbd3dac6b700000608e72b4c5c0000065a4907e1f5000006b03622e3920000070aee6cc9170000076ab53f6338000007cfd18b53570000083a8e07dc0b000008ab396529a200000922267b1a180000099fac75cca900000a242703f17e00000aaff686eb3500000b438044d4c400000bdf2e9c7ee800000c83713b793b00000d30bd563bbc00000de78de2869900000ea863d40eca00000f73c65b8f270000104a4328567e0000112c6eac6c460000121ae46366a300001316471c0d850000141f4144e7d900001536853bd1070000165ccda0b63900001792ddab9c38000018d98186102900001a318ea826c600001b9be4392f6100001d196b74417800001eab1810cd5800002051e8af5a150000220ee74a9ce7000023e329ad17e6000025cfd1eb7026000027d60ee3ad4d000029f71cc196e300002c34458865f400002e8ee1a203ff00003108587412ab000033a220fafa680000365dc26b40d90000393cd4d96acf00003c4101e8b09d00003f6c0580cec4000042bfae8b40300000463ddfb832de000049e8904b8b4200004dc1ccf24eb2000051cbb8a0d112000056088d7a063200005a7a9dc05bb700005f2454d08509000064083826a79700006928e86e5ade00006e89229df4ec0000742bc11da1c100007a13bcfac9c2000080442f2851af000086c051cc44ff00008d8b819b8250000094a93f4408d500009c1d30e68d160000a3eb23a003510000ac170d23d6090000b4a50d6788190000bd9970608abc0000c6f8afd519ad0000d0c77540f9a30000db0a9bcf001c0000e5c7326856990000f1027dda77530000fcc1fb14edc50001090b617ff29c000115e4a56d084c00012353faa2cc200001315fd7053ede0001400ef55bd82d00014f685836c8fa00015f734cf4e2e2000170376eebad9c000181bcaab3472a0001940b4197c0b00001a72bcd31bfc80001bb27432843ae0001d006f91d861a0001e5d4a8c909be0001fc97dacea53c00021456853654a800022d16c4784e4c000246dedc902cd6000261b53a18b8f000027da073709f7400029aa749e864870002b8d0aaf9e6ff0002d823b189caae0002f8a7a73323aa00031a64059dc02600033d6077df722c000361a4dbe8be670003873943fd592c0003ae25f838df370003d67378203be90004002a7c40337b00042b53f7d98c54000457f91a9b57cb00048623526bdfc40004b5dc4d40c4260004e72dfb06d8d500051a228f9a5ad600054ec484d0198f0005851e9c90379d0005bd3be3032d840005f727b0d1bfc5000632edad78a14600067099d1b082e20006b03869eb592c0006f1d618e7aa010007357fda5abc8d00077b4305b28fdb0007c32d50f085d800080d4cd39dbb1e000859b009da0ead0008a865d786e81c0008f97d8b8ed6b600094d06e34b307b0009a3120e08e5210009fbafb0adc6ea000a56f0e97f99a8000ab4e7540e475b000b15a50d42a9d9000b793cb7936994000bdfc17f61832b000c49471f7e17e8000cb5e1e5db409e000d25a6b869aed7000d98ab1a24fd87000e0f053050a927000e88cbc7e7bea8000f06165b4169ad000f86fd17eca4ad00100b98e4c56940001094036845dbd5001120570f160cc00011b0af12dd08b800124527815614e20012dddd43ad163700137aee262549ef00141c78e00d9c400014c29d1c0614c800156d7b8099fc3d00161d35b9328da00016d1ee7f66369400178bc9a4a89e7600184aec1c5fe2dc00190f7c0663b2230019d9a0b9eb2a2d001aa982d0eea236001b7f4c3402cb59001c5b2826b2dbd9001d3d43545fc619001e25cbddaacd55001f14f16672204c00200ae524667d07002107d9ee41417000220c044ba2b2ae0023179a85a0b18b002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000002386f26fc10000
def lo (i : ℕ) := (loData >>> (64*i)) % (2^64)
def valid (i : ℕ) : Prop :=
    (1000*i-2001)*hi i > 1000*i*hi (i+1) + 2001*lo (i-40) ∧
    (lo i = unit ∨ (90 ≤ i ∧ (1000*i-2001)*lo i > 1000*i*lo (i+1)+2001*hi (i-40))) ∧
    (i < 90 → lo (i-40) = unit)

instance (i : ℕ) : Decidable (valid i) := by unfold valid; infer_instance

lemma table : ∀ i : Fin 2350, valid (i.val+50) := by decide +kernel
lemma last : hi 2400 = 182684304 ∧ lo 2400 = 182684304 ∧ lo 456 = 333683420801 := by decide +kernel

def tax (i : ℕ) :=
  (100000000*(unit+hi (455-i))*(384-i))/(unit*i*384)+1

lemma tax_sum : ∑ i ∈ Finset.range 344, tax (i+40) = 159350036 := by decide +kernel

end A270706.Sift

namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

def bot := 1/(Sift.unit:ℝ)
def delta := 1/(10:ℝ)^50
def tol (i : ℕ) := 2001/(1000*(i:ℝ))
lemma bot_pos : 0 < bot := by unfold bot Sift.unit;positivity
lemma delta_pos : 0 < delta := by unfold delta;positivity

lemma tolerances {i : ℕ} (hi : 50 ≤ i) : 0 ≤ tol i ∧ tol i < 1 := by
  have h : (50:ℝ) ≤ i := by exact_mod_cast hi
  rw [tol]
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

lemma step_error {i a b d : ℕ} (h : 50 ≤ i) (hh : i < 2400) (ha : a < 2^64)
    (hs : (1000*i-2001)*a > 1000*i*b+2001*d) {c : ℝ} (hc : bot ≤ c) :
    (c+delta)*b + tol i*((c+delta)*d) ≤ (1-tol i)*(c*a) := by
  have hc0 := bot_pos.trans_le hc
  have h1 : (50:ℝ) ≤ i := by exact_mod_cast h
  have h2 : (i:ℝ) ≤ 2400 := by exact_mod_cast hh.le
  have h3 : (a:ℝ) ≤ 2^64 := by exact_mod_cast ha.le
  have h4 : 1000*(i:ℝ)*b + 2001*d+1 ≤ (1000*(i:ℝ)-2001)*a := by
    have hp := Nat.succ_le_iff.mpr hs
    have hf := Nat.cast_le (α := ℝ) |>.mpr hp
    rw [Nat.cast_mul,Nat.cast_sub (by omega)] at hf
    push_cast at hf
    exact hf
  have hb : 1000*(i:ℝ)*b + 2001*d ≤ (1000*2400:ℝ)*2^64 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show 1000*(i:ℝ)-2001 ≤ 1000*2400 by linarith) (by positivity : (0:ℝ) ≤ 2^64))
    apply le_trans _ (mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 1000*(i:ℝ)-2001))
    linarith
  have hd : delta*(1000*(i:ℝ)*b+2001*d) ≤ c := by
    apply (mul_le_mul_of_nonneg_left hb delta_pos.le).trans
    exact le_trans (by norm_num [delta,bot,Sift.unit]) hc
  unfold tol
  field_simp
  linarith only [hd,mul_le_mul_of_nonneg_left h4 hc0.le]

lemma steps {i : ℕ} (h : 50 ≤ i) (hh : i < 2400) {c : ℝ} (hc : bot ≤ c) :
    (c+delta)*hi (i+1) + tol i*((c+delta)*lo (i-40)) ≤ (1-tol i)*(c*hi i) ∧
    (lo i = Sift.unit ∨ (90 ≤ i ∧ (c+delta)*lo (i+1) + tol i*((c+delta)*hi (i-40))
      ≤ (1-tol i)*(c*lo i))) ∧ (i < 90 → lo (i-40) = Sift.unit) := by
  have ht := table (⟨i-50,by omega⟩ : Fin 2350)
  rw [show (⟨i-50,by omega⟩ : Fin 2350).val + 50 = i by dsimp;omega] at ht
  refine ⟨step_error h hh (by unfold hi;exact Nat.mod_lt _ (by positivity)) ht.1 hc,?_,ht.2.2⟩
  rcases ht.2.1 with e|⟨h1,h2⟩
  · exact Or.inl e
  · exact Or.inr ⟨h1,step_error h hh (by unfold lo;exact Nat.mod_lt _ (by positivity)) h2 hc⟩


lemma cut {i : ℕ} (hi : 50 ≤ i) (hh : i < 2400) (m : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∃ b : ℕ, m ≤ b ∧ 1 < b ∧ b ≤ B ∧
      ((i:ℝ)+1)*log b ≤ (i:ℝ)*log B ∧
      2*(Sift.V B-Sift.V b) ≤ tol i * log b := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hl.eventually (eventually_ge_atTop 1000000000))
  let k := max a (m+2)
  filter_upwards [eventually_ge_atTop (k^(i+1))] with B hB
  have hk : 2 ≤ k := by unfold k;omega
  have hB0 : 1 < B := lt_of_lt_of_le (by omega : 1 < k)
    ((Nat.le_self_pow (by omega) _).trans hB)
  have hex : ∃ z : ℕ, B^i < z^(i+1) := ⟨B^i+1, (Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow (by omega) _)⟩
  let b := Nat.find hex - 1
  have h1 : k ≤ b := by
    have h : k < Nat.find hex := lt_of_not_ge fun he => (Nat.find_spec hex).not_ge
      ((Nat.pow_le_pow_left he _).trans (hB.trans (Nat.le_self_pow (by omega) _)))
    unfold b;omega
  have hb : 1 < b := by omega
  have h2 : b^(i+1) ≤ B^i := le_of_not_gt (Nat.find_min hex (by unfold b at *;omega : b < Nat.find hex))
  have h3 : B^i ≤ (2*b)^(i+1) := (Nat.find_spec hex).le.trans
    (Nat.pow_le_pow_left (by unfold b at *;omega) _)
  have h4 : b ≤ B := by
    apply (Nat.pow_le_pow_iff_left (by omega : i+1 ≠ 0)).mp
    exact h2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 := Real.log_le_log (by positivity : (0:ℝ)<↑(b^(i+1):ℕ)) (Nat.cast_le (α := ℝ) |>.mpr h2)
  have h6 := Real.log_le_log (by positivity : (0:ℝ)<↑(B^i:ℕ)) (Nat.cast_le (α := ℝ) |>.mpr h3)
  simp only [Nat.cast_pow,Nat.cast_succ,Nat.cast_mul,Real.log_pow] at h5 h6
  rw [Real.log_mul (by norm_num) (by positivity)] at h6
  norm_num at h6
  refine ⟨b,by unfold k at h1;omega,hb,h4,h5,?_⟩
  have h7 : 1000000000 ≤ log b := ha b (by unfold k at h1;omega)
  have h8 : (50:ℝ) ≤ i := by exact_mod_cast hi
  have h9 : (i:ℝ) ≤ 2400 := by exact_mod_cast hh.le
  have h10 := abs_le.mp (estimate (show 0 < b by omega))
  have h11 := abs_le.mp (estimate (show 0 < B by omega))
  have h12 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  unfold tol
  field_simp
  nlinarith

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

def mass (n X M B : ℕ) := (X:ℝ)/M*density n (small B)
def drift (up : Bool) (n X M a B : ℕ) :=
  let s := ((survivors n X (small B) M a).card:ℝ)
  if up then s-mass n X M B else mass n X M B-s
lemma mass_nn (n X M B : ℕ) : 0 ≤ mass n X M B :=
  mul_nonneg (by positivity) (density_pos (small_admissible B) n).le

lemma small_mono : Monotone small := by
  intro a b h p hp
  obtain ⟨h1,h2⟩ := small_spec.mp hp
  exact small_spec.mpr ⟨h1.trans h,h2⟩

lemma extend_small {p : ℕ} (h : p+1 ∈ small (p+1)) :
    small (p+1) = insert (p+1) (small p) := by
  ext q
  rw [mem_insert]
  constructor
  · intro hq
    by_cases he : q = p+1
    · exact Or.inl he
    obtain ⟨h1,h2⟩ := small_spec.mp hq
    exact Or.inr (small_spec.mpr ⟨by omega,h2⟩)
  · rintro (rfl|he)
    · exact h
    exact small_mono (Nat.le_succ p) he

lemma mass_step {p : ℕ} (h : p+1 ∈ small (p+1)) (n X M : ℕ) :
    mass n X M p - mass n X M (p+1) =
      ((rootsAt n (p+1)).card:ℝ)*mass n X (M*(p+1)) p := by
  have hn : p+1 ∉ small p := fun e => (Nat.lt_irrefl p) (small_spec.mp e).1
  simp only [mass,extend_small h,density,prod_insert hn,Nat.cast_mul]
  ring

lemma drift_step {p M : ℕ} (h : p+1 ∈ small (p+1)) (hc : M.Coprime (p+1))
    {n X : ℕ} (a : ℕ) {up : Bool} {e : ℝ}
    (he : ∀ r, drift (!up) n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p*e) :
    drift up n X M a (p+1) ≤ drift up n X M a p +
      (mass n X M p - mass n X M (p+1))*e := by
  let f (r : ℕ) := (Nat.chineseRemainder hc a r).val
  have h1 := sum_le_sum (s := rootsAt n (p+1)) fun r _ => he (f r)
  rw [sum_const,nsmul_eq_mul,←mul_assoc,←mass_step h] at h1
  have hh := survivor_partition hc (Nat.succ_pos p) n X a (small p)
  rw [←extend_small h] at hh
  have h2 : ((survivors n X (small (p+1)) M a).card:ℝ) +
      ∑ r ∈ rootsAt n (p+1), ((survivors n X (small p) (M*(p+1)) (f r)).card:ℝ) =
      (survivors n X (small p) M a).card := by exact_mod_cast hh
  cases up <;>
    simp only [drift,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,
      sum_sub_distrib,sum_const,nsmul_eq_mul,←mass_step h] at h1 ⊢ <;> linarith


lemma step_limit {p b : ℕ} (hp : p+1 ∈ small (p+1)) (hb : 1 < b) (hbp : b ≤ p)
    (n X M : ℕ) :
    (mass n X M p - mass n X M (p+1))*log b ≤
      mass n X M p*(2*(Sift.V (p+1)-Sift.V p)) := by
  obtain ⟨_,hi,h5⟩ := small_spec.mp hp
  have h1 := jump hi
  unfold W at h1
  have h2 : Sift.V (p+1)-Sift.V p = 2*log (↑(p+1:ℕ):ℝ)/(↑(p+1:ℕ):ℝ) := by linarith
  have h3 : ((rootsAt n (p+1)).card:ℝ) ≤ 4 := by exact_mod_cast roots_bound hi.1 h5.le
  have h4 : log b ≤ log (↑(p+1:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ_of_le hbp)
  have h5' := Real.log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb.le)
  have h6 : mass n X (M*(p+1)) p = mass n X M p/(↑(p+1:ℕ):ℝ) := by
    rw [mass,mass,Nat.cast_mul];ring
  rw [mass_step hp,h2,h6]
  calc
    _ ≤ 4*(mass n X M p/(↑(p+1:ℕ):ℝ))*log (↑(p+1:ℕ):ℝ) := by
      have := mass_nn n X M p;gcongr
    _ = _ := by ring

lemma walk {n X M b B : ℕ} (hb : 1 < b) (hle : b ≤ B)
    (hc : ∀ p ∈ small B, M.Coprime p)
    {e : ℝ} {up : Bool} (a : ℕ)
    (he : ∀ p, b ≤ p → p+1 ∈ small B → ∀ r,
      drift (!up) n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p*e) :
    mass n X M B ≤ mass n X M b ∧
    (mass n X M b - mass n X M B)*log b ≤ mass n X M b*(2*(Sift.V B-Sift.V b)) ∧
    drift up n X M a B ≤ drift up n X M a b + (mass n X M b - mass n X M B)*e := by
  induction B,hle using Nat.le_induction with
  | base => simp
  | succ p hbp ih =>
    have hm := small_mono (Nat.le_succ p)
    obtain ⟨h1,h2,h3⟩ := ih (fun q hq => hc q (hm hq)) (fun i hi h => he i hi (hm h))
    have hv : Sift.V p ≤ Sift.V (p+1) := by
      have := W_mono (Nat.le_succ p)
      unfold W at this
      linarith
    by_cases hp : p+1 ∈ small (p+1)
    · have h4 := step_limit hp hb hbp n X M
      have h5 := drift_step hp (hc _ hp) a (he p hbp hp)
      have h6 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*(Sift.V (p+1)-Sift.V p) by linarith)
      refine ⟨le_trans ?_ h1,by linarith,by linarith⟩
      rw [←sub_nonneg,mass_step hp]
      exact mul_nonneg (by positivity) (mass_nn ..)
    · have hh : small (p+1) = small p := by
        apply Subset.antisymm _ hm
        intro q hq
        have hne : q ≠ p+1 := by rintro rfl; contradiction
        obtain ⟨hl,h⟩ := small_spec.mp hq
        exact small_spec.mpr ⟨by omega,h⟩
      have hd : mass n X M (p+1) = mass n X M p := by rw [mass,hh,mass]
      have hf : drift up n X M a (p+1) = drift up n X M a p := by rw [drift,hh,hd,drift]
      rw [hf,hd]
      exact ⟨h1,h2.trans (mul_le_mul_of_nonneg_left (by linarith) (mass_nn ..)),h3⟩

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

def seq (up : Bool) (i : ℕ) := if up then hi i else lo i
def level (c : ℝ) (i B : ℕ) := ∀ n X M a : ℕ, 0 < M → M ≤ X →
    (∀ p ∈ small B, M.Coprime p) → (i:ℝ)*log B ≤ 40*log ((X:ℝ)/M) →
    ∀ up : Bool, drift up n X M a B ≤ mass n X M B * (c * seq up i)

def holds (c : ℝ) : Prop := ∀ᶠ B : ℕ in atTop, ∀ i ∈ Icc 50 2400, level c i B

lemma simple_lower {c : ℝ} (hc : bot ≤ c) {i : ℕ} (h : lo i = Sift.unit)
    (n X M a B : ℕ) : drift false n X M a B ≤ mass n X M B * (c*seq false i) := by
  have he : 1 ≤ c*Sift.unit := (div_le_iff₀ (by unfold Sift.unit; positivity)).mp hc
  simp only [seq,Bool.false_eq_true,if_false,h,drift]
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_mul_of_one_le_right (mass_nn ..) he)

lemma lifted {n X M b p B i : ℕ} {c : ℝ} (_hc : bot ≤ c)
    (_hb : 1 < b) (_hb' : b ≤ p) (hp : p+1 ∈ small B)
    (hM : 0 < M) (hX : M ≤ X) (hco : ∀ q ∈ small B, M.Coprime q)
    (hi : 90 ≤ i) (hh : (i:ℝ)*log B ≤ 40*log ((X:ℝ)/M))
    (hold : level c (i-40) p) (r : ℕ) (up : Bool) :
    drift up n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p * (c*seq up (i-40)) := by
  obtain ⟨hle,hpi,_⟩ := small_spec.mp hp
  have hp1 : 0 < p := by omega
  have hx : 0 < X := by omega
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp1)
  have h2 : log p ≤ log (↑(p+1:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ p)
  have h3 : log (↑(p+1:ℕ):ℝ) ≤ log B := Real.log_le_log (by positivity) (by exact_mod_cast hle)
  have h4 : (90:ℝ) ≤ i := by exact_mod_cast hi
  have h5 : log (↑(p+1:ℕ):ℝ) ≤ log ((X:ℝ)/M) := by nlinarith
  have h6 := (Real.log_le_log_iff (by positivity) (by positivity)).mp h5
  rw [le_div_iff₀ (by positivity),mul_comm] at h6
  have hx' : M*(p+1) ≤ X := by exact_mod_cast h6
  apply hold _ _ _ _ (by positivity) hx' _ _ up
  · intro q hq
    have hq' := small_spec.mp hq
    refine Nat.coprime_mul_iff_left.mpr ⟨hco q (small_mono (by omega) hq),?_⟩
    exact (Nat.coprime_primes hpi.1 hq'.2.1.1).mpr (by omega)
  · rw [Nat.cast_mul,←div_div,Real.log_div (by positivity) (by positivity),
      Nat.cast_sub (by omega : 40 ≤ i)]
    push_cast only [Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left (h2.trans h3)
      (by linarith : (0:ℝ) ≤ (i:ℝ)-40)]

lemma propagate {m m' θ d d' f g e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (hg : 0 ≤ g) (h1 : m-m' ≤ θ*m)
    (h2 : d' ≤ d + (m-m')*e) (h3 : d ≤ m*f)
    (h4 : f + θ*e ≤ (1-θ)*g) : d' ≤ m'*g := by
  linarith [mul_le_mul_of_nonneg_right h1 he,mul_le_mul_of_nonneg_right h1 hg,
    mul_le_mul_of_nonneg_left h4 hm]


lemma next_level {c : ℝ} (hc : bot ≤ c) (hold : holds (c+delta))
    {i : ℕ} (hi : 50 ≤ i) (hh : i < 2400) : ∀ᶠ B : ℕ in atTop, level c i B := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hold
  filter_upwards [cut hi hh m] with B h
  obtain ⟨b,hb,hb1,hb',hx,hd⟩ := h
  intro n X M a hM hX hco hsize up
  have hc' := hc.trans (le_add_of_nonneg_right delta_pos.le (a := c))
  have hc0 := bot_pos.trans_le hc
  obtain ⟨h1,h2,h3⟩ := steps hi hh hc
  by_cases h0 : up = false ∧ lo i = Sift.unit
  · rw [h0.1]
    exact simple_lower hc h0.2 ..
  have hl : (c+delta)*seq up (i+1) + tol i*((c+delta)*seq (!up) (i-40)) ≤
      (1-tol i)*(c*seq up i) := by
    cases up
    · exact (h2.resolve_left fun he => h0 ⟨rfl,he⟩).2
    · exact h1
  have hp (p : ℕ) (hbp : b ≤ p) (hpr : p+1 ∈ small B) (r : ℕ) :
      drift (!up) n X (M*(p+1)) r p ≤ mass n X (M*(p+1)) p*((c+delta)*seq (!up) (i-40)) := by
    by_cases he : 90 ≤ i
    · exact lifted hc' hb1 hbp hpr hM hX hco he hsize
        (hm p (hb.trans hbp) (i-40) (mem_Icc.mpr (by constructor <;> omega))) r _
    · have ht : up = true := by
        cases up
        · exact False.elim (h0 ⟨rfl,h2.resolve_right fun h => he h.1⟩)
        · rfl
      rw [ht]
      exact simple_lower hc' (h3 (by omega)) ..
  obtain ⟨_,h4,h5⟩ := walk hb1 hb' hco a hp
  have h6 := hm b hb (i+1) (mem_Icc.mpr (by constructor <;> omega)) n X M a hM hX
    (fun p h => hco p (small_mono hb' h)) (by rw [Nat.cast_succ];exact hx.trans hsize) up
  have hp0 := delta_pos
  refine propagate (mass_nn ..) (by positivity) (by positivity) ?_ h5 h6 hl
  apply le_of_mul_le_mul_right _ (Real.log_pos (by exact_mod_cast hb1 : (1:ℝ) < b))
  exact h4.trans ((mul_le_mul_of_nonneg_left hd (mass_nn ..)).trans_eq (by ring))


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter Sift
noncomputable section
set_option exponentiation.threshold 5000

lemma seq_pos {i : ℕ} (hi₀ : 50 ≤ i) (hh : i ≤ 2400) (up : Bool) :
    1 ≤ seq up i := by
  rcases hh.eq_or_lt with he|he
  · subst i
    cases up <;> simp [seq,last.1,last.2.1]
  have ht := table (⟨i-50,by omega⟩ : Fin 2350)
  rw [show (⟨i-50,by omega⟩ : Fin 2350).val+50 = i by dsimp;omega] at ht
  cases up
  · change 1 ≤ lo i
    rcases ht.2.1 with h|h
    · rw [h];decide
    by_contra! hh
    have h1 := h.2
    rw [show lo i = 0 by omega,mul_zero] at h1
    omega
  · change 1 ≤ hi i
    by_contra! hh
    have h1 := ht.1
    rw [show hi i = 0 by omega,mul_zero] at h1
    omega

lemma absolute_start :
    ∀ᶠ B : ℕ in atTop, ∀ n X M a : ℕ, 0 < M → M ≤ X → (∀ p ∈ small B, M.Coprime p) →
      ∀ s : ℝ, 0 < s → s*log B ≤ log ((X:ℝ)/M) →
      ∀ up : Bool, drift up n X M a B ≤ mass n X M B * ((101/10)/s)^10 := by
  have hl : Tendsto (fun B : ℕ => log B) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((eventually_ge_atTop 100).and
    (hl.eventually (eventually_ge_atTop 4000)))
  let A := (25:ℝ)^(small b).card
  have ha : 0 ≤ A := by unfold A;positivity
  have h (n X B : ℕ) (hB : b ≤ B) : sieved n X B A := by
    induction B, hB using Nat.le_induction with
    | base => exact fun _ _ hM hX hc => initial_sieve hM hX hc le_rfl
    | succ B hB ih =>
      have hh := hb (B+1) (by omega)
      exact sieved_step ha ih hh.1 hh.2
  filter_upwards [eventually_ge_atTop b,hl.eventually (eventually_ge_atTop (16700+100*A))]
    with B hB hh
  intro n X M a hM hX hc s hs hsize up
  have hb0 : 0 < B := lt_of_lt_of_le (by decide : 0 < 100) (hb B hB).1
  have hd := (W_bds hb0).2
  have hw := W_pos B
  have hl : 0 < log B := by linarith
  have h1 : W B ≤ 101/100 * log B := by linarith
  have h2 : W B+A ≤ 101/100 * log B := by linarith
  have err : Sift.F A (W B) (1+log ((X:ℝ)/M)) ≤ ((101/10)/s)^10 := by
    unfold Sift.F
    calc
      _ ≤ 10^10*(101/100*log B)^9*(101/100*log B)/(s*log B)^10 := by gcongr;linarith
      _ = _ := by field_simp; norm_num
  have hh' := (h n X B hB M a hM hX hc).trans (mul_le_mul_of_nonneg_left err (mass_nn ..))
  change |_-mass n X M B| ≤ _ at hh'
  cases up
  · exact (le_abs_self _).trans ((abs_sub_comm ..).le.trans hh')
  · exact (le_abs_self _).trans hh'

lemma top {c : ℝ} (hc : bot ≤ c) : ∀ᶠ B : ℕ in atTop, level c 2400 B := by
  filter_upwards [absolute_start] with B h
  intro n X M a hM hX hco hs up
  push_cast at hs
  apply (h n X M a hM hX hco 60 (by norm_num) (by linarith) up).trans
  apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  cases up <;> norm_num [seq,last.1,last.2.1,bot,Sift.unit]


lemma start_large {c : ℝ} (hc : (101/10)^10 ≤ c) : holds c := by
  filter_upwards [absolute_start, eventually_ge_atTop 1] with B h hb
  intro i hi n X M a hM hX hco hs up
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have h3 : (50:ℝ) ≤ i := by exact_mod_cast h1
  have h4 := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  apply (h n X M a hM hX hco 1 (by norm_num) (by nlinarith) up).trans
  apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
  rw [div_one]
  exact hc.trans (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ (101/10)^10).trans hc)
    (by exact_mod_cast seq_pos h1 h2 up))

lemma upgrade {c : ℝ} (hc : bot ≤ c) (h : holds (c+delta)) : holds c := by
  apply (Filter.eventually_all_finset _).mpr
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  rcases h2.eq_or_lt with e|e
  · subst i;exact top hc
  · exact next_level hc h h1 e

theorem bootstrapped : holds bot := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((101/10:ℝ)^10-bot)/delta)
  have hh (m : ℕ) : holds (bot+(m:ℝ)*delta) → holds bot := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact fun h => ih (upgrade (le_add_of_nonneg_right (mul_nonneg (by positivity) delta_pos.le)) h)
  apply hh k
  apply start_large
  linarith [(div_lt_iff₀ delta_pos).mp hk]


def eps (s : ℕ) := bot * hi s
def margin (t : ℕ) := ∀ n X M a s : ℕ, 0 < M → 50 ≤ s → s ≤ 2400 → M*t^s ≤ X →
    (∀ p ∈ small (t^40), M.Coprime p) →
    (((survivors n X (small (t^40)) M a).card : ℝ) - (X:ℝ)/M * density n (small (t^40)) ≤
      (X:ℝ)/M * density n (small (t^40)) * eps s) ∧
    ((X:ℝ)/M * density n (small (t^40)) - ((survivors n X (small (t^40)) M a).card : ℝ) ≤
      (X:ℝ)/M * density n (small (t^40)) * (bot * lo s))

theorem margin_large : ∀ᶠ t : ℕ in atTop, margin t := by
  have hp : Tendsto (fun t : ℕ => t^40) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hp.eventually bootstrapped,eventually_ge_atTop 2] with t h ht
  intro n X M a s hm h1 h2 hx hc
  have h3 : M ≤ X := (Nat.le_mul_of_pos_right M (by positivity : 0 < t^s)).trans hx
  have h4 : (t:ℝ)^s ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity),mul_comm];exact_mod_cast hx
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow] at h5
  have h6 : (s:ℝ)*log (↑(t^40:ℕ):ℝ) ≤ 40*log ((X:ℝ)/M) := by
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    linarith
  have hd := h s (mem_Icc.mpr ⟨h1,h2⟩) n X M a hm h3 hc h6
  exact ⟨hd true,hd false⟩

end
end A270706.Grid

namespace A270706.Grid
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

def extent (t : ℕ) := 5*t^456
def fee (t p : ℕ) := 1 - log p/(384*log t)
def excess (t j : ℕ) := small (t^j) \ small (t^40)

lemma excess_spec {t j p : ℕ} : p ∈ excess t j ↔
    p ≤ t^j ∧ Inert p ∧ 5 < p ∧ t^40 < p := by
  change p ∈ (small (t^j) \ small (t^40) : Finset ℕ) ↔ _
  rw [Finset.mem_sdiff,small_spec]
  constructor
  · rintro ⟨⟨h,i,j⟩,k⟩
    exact ⟨h,i,j,lt_of_not_ge fun e => k (small_spec.mpr ⟨e,i,j⟩)⟩
  · rintro ⟨h,i,j,k⟩
    exact ⟨⟨h,i,j⟩,fun e => k.not_ge (small_spec.mp e).1⟩

lemma log_scale {t j : ℕ} (ht : 1 < t) (hj : j ≤ 384) {p : ℕ} (hp : p ∈ excess t j) :
    0 ≤ fee t p := by
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  rw [fee,sub_nonneg,div_le_iff₀ (by positivity),one_mul]
  obtain ⟨hle,_,hp,_⟩ := excess_spec.mp hp
  have hh := Real.log_le_log (by positivity : 0 < (p:ℝ))
    (show (p:ℝ) ≤ (t:ℝ)^384 by exact_mod_cast hle.trans (Nat.pow_le_pow_right (by omega) hj))
  rw [Real.log_pow] at hh
  norm_num at hh
  exact hh

def price (j : ℕ) := 1/(j:ℝ)-1/384

lemma fee_point {t j p : ℕ} (ht : 1 < t) (hj : 40 ≤ j) (_hj' : j < 384)
    (hp : p ∈ excess t (j+1) \ excess t j) :
    fee t p / p ≤ price j / (2*log t) * ((1-(chi p:ℝ))*Λ p/p) := by
  obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp hp1
  have h0 : 0 < (p:ℝ) := by positivity
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 : t^j < p := lt_of_not_ge fun h => hp2 (excess_spec.mpr ⟨h,hi,hp5,hlo⟩)
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h2.le)
  rw [Real.log_pow] at h3
  have hχ : chi p = -1 := by obtain ⟨_,h⟩ := hi;unfold chi;split_ifs <;> omega
  rw [fee,price,vonMangoldt_apply_prime hi.1,hχ,Int.cast_neg,Int.cast_one]
  have hj0 : (0:ℝ) < j := by positivity
  field_simp
  linarith

lemma price_pos {j : ℕ} (hj : 40 ≤ j) (hj' : j < 384) : 0 ≤ price j :=
  sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj'.le))

lemma band_V {t j : ℕ} (ht : 1 < t) (_hj : 40 ≤ j) (hl : 166000 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, (1-(chi p:ℝ))*Λ p/p) ≤ 1001/1000*log t := by
  have h1 : Icc 1 (t^j) ⊆ Icc 1 (t^(j+1)) := Icc_subset_Icc le_rfl
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : excess t (j+1) \ excess t j ⊆ Icc 1 (t^(j+1)) \ Icc 1 (t^j) := by
    intro p h
    obtain ⟨hp1,hp2⟩ := mem_sdiff.mp h
    obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp hp1
    exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,fun h =>
      hp2 (excess_spec.mpr ⟨(mem_Icc.mp h).2,hi,hp5,hlo⟩)⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => V_nonneg p)).trans
  have ht0 : 0 < t := by omega
  have h2 := abs_le.mp (estimate (pow_pos ht0 (j+1)))
  have h3 := abs_le.mp (estimate (pow_pos ht0 j))
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_succ] at h2
  rw [Nat.cast_pow,Real.log_pow] at h3
  have hh : (∑ p ∈ Icc 1 (t^(j+1)) \ Icc 1 (t^j), (1-(chi p:ℝ))*Λ p/p) +
      Sift.V (t^j) = Sift.V (t^(j+1)) := sum_sdiff h1
  linarith


lemma band_fee {t j : ℕ} (ht : 1 < t) (hj : 40 ≤ j) (hj' : j < 384) (hl : 166000 ≤ log t) :
    (∑ p ∈ excess t (j+1) \ excess t j, fee t p / p) ≤ price j * (1001/2000) := by
  have hh := sum_le_sum (s := excess t (j+1) \ excess t j) fun p hp => fee_point ht hj hj' hp
  rw [←mul_sum] at hh
  have ht0 : 0 < log t := by linarith
  have h1 := price_pos hj hj'
  apply (hh.trans (mul_le_mul_of_nonneg_left (band_V ht hj hl) (by positivity))).trans
  field_simp
  exact le_of_eq (by ring)

lemma tax_major {j : ℕ} (hj : 40 ≤ j) (hh : j < 384) :
    (1+eps (455-j))*price j ≤ (tax j:ℝ)/100000000 := by
  have hd : 0 < Sift.unit*j*384 := by unfold Sift.unit;positivity
  have h3 : 100000000*(Sift.unit+hi (455-j))*(384-j) ≤ tax j*(Sift.unit*j*384) := by
    unfold tax
    let a := 100000000*(Sift.unit+hi (455-j))*(384-j)
    let d := Sift.unit*j*384
    change a ≤ (a/d+1)*d
    rw [add_mul,one_mul,mul_comm (a/d)]
    have := Nat.mod_add_div a d
    have := Nat.mod_lt a (show 0 < d from hd)
    omega
  have h4 : 100000000*((Sift.unit:ℝ)+hi (455-j))*(384-j) ≤
      (tax j:ℝ)*(Sift.unit*(j:ℝ)*384) := by
    rw [←show (↑(384-j:ℕ):ℝ) = 384-j by rw [Nat.cast_sub hh.le];norm_num]
    exact_mod_cast h3
  have h1 : 0 < (Sift.unit:ℝ) := by unfold Sift.unit;positivity
  unfold eps bot price
  field_simp
  linarith

def charge (n t i : ℕ) := ∑ p ∈ excess t 384, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0
lemma charge_pos {t : ℕ} (ht : 1 < t) (n i : ℕ) : 0 ≤ charge n t i := by
  refine sum_nonneg fun p hp => ?_
  split
  · exact log_scale ht le_rfl hp
  · exact le_rfl
end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

def inner (n t a : ℕ) := survivors n (extent t) (small (t^40)) 5 a
def volume (n t : ℕ) := (extent t:ℝ)/5*density n (small (t^40))
lemma volume_pos {t : ℕ} (ht : 1 < t) (n : ℕ) : 0 < volume n t := by
  rw [volume]
  exact mul_pos (by unfold extent;positivity) (density_pos (small_admissible _) _)

lemma inner_bulk {t : ℕ} (ht : 1 < t) (hs : margin t) (n a : ℕ) :
    (999/1000)*volume n t ≤ (inner n t a).card := by
  have hh := hs n (extent t) 5 a 456 (by decide) (by decide) (by decide) le_rfl (share_coprime _)
  rw [show (↑(5:ℕ):ℝ) = 5 by norm_num] at hh
  have h : bot*lo 456 ≤ 1/1000 := by norm_num [bot,Sift.unit,last.2.2]
  have h1 := hh.2.trans (mul_le_mul_of_nonneg_left h (volume_pos ht n).le)
  rw [inner,volume]
  linarith

lemma sliced_incidence {t p j : ℕ} (ht : 1 < t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (hp : p ∈ excess t (j+1) \ excess t j) (n a : ℕ) :
    (((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+eps (455-j))*volume n t*4/p := by
  classical
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hp1,hpi,hp5,hl⟩ := excess_spec.mp ha
  have hp4 : t^40 < p := lt_of_not_ge fun h => hb (excess_spec.mpr
    ⟨h.trans (Nat.pow_le_pow_right (by omega) hj),hpi,hp5,hl⟩)
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (t^40), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 5*p*t^(455-j) ≤ extent t := by
    rw [mul_assoc,extent]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hp1).trans
    rw [←pow_add,show j+1+(455-j) = 456 by omega]
  let r (i : ℕ) := survivors n (extent t) (small (t^40)) (5*p) (Nat.chineseRemainder hco a i).val
  have hr (i) : ((r i).card:ℝ) ≤ (1+eps (455-j))*volume n t/p := by
    have h := hs n (extent t) (5*p) (Nat.chineseRemainder hco a i).val _ (by positivity) (by omega) (by omega) hlen hc
    have h' : (extent t:ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (t^40)) = volume n t/p := by
      rw [volume,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [h.1]
  have he : ((inner n t a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (extent t) (insert p (small (t^40))) 5 a := by
    ext i
    simp only [inner,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := inner n t a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (extent t) (insert p (small (t^40))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (inner n t a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := volume_pos ht n
  have hpos : 0 ≤ eps (455-j) := by have := bot_pos; unfold eps;positivity
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le



def charged (n t a p : ℕ) := ∑ i ∈ inner n t a, if (p:ℤ) ∣ shift n (i+1) then fee t p else 0

lemma piece_charge {t j : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (n a : ℕ) :
    ∑ p ∈ excess t (j+1) \ excess t j, charged n t a p ≤
      tax j * (volume n t * (4*1001/2000/100000000)) := by
  let s := excess t (j+1) \ excess t j
  have hpos := volume_pos ht n
  have heps : 0 ≤ eps (455-j) := by have := bot_pos; unfold eps; positivity
  have hf := band_fee ht (by omega : 40 ≤ j) hj' hl
  calc
    _ ≤ ∑ p ∈ s, ((1+eps (455-j))*volume n t*4)*(fee t p/p) := by
      apply sum_le_sum
      intro p hp
      rw [charged,←sum_filter,sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (sliced_incidence ht hs hj hj' hp n a)
        (log_scale ht (by omega : j+1 ≤ 384) (mem_sdiff.mp hp).1)).trans
      exact le_of_eq (by ring)
    _ ≤ (1+eps (455-j))*volume n t*4*(price j * (1001/2000)) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hf (by positivity)
    _ = ((1+eps (455-j))*price j) * (volume n t*(4*1001/2000)) := by ring
    _ ≤ (tax j:ℝ)/100000000 * (volume n t*(4*1001/2000)) :=
      mul_le_mul_of_nonneg_right (tax_major hj hj') (by positivity)
    _ = _ := by ring


lemma sliced_total {t : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t) (n a : ℕ) :
    ∑ i ∈ inner n t a, charge n t i ≤ (3200/1000)*volume n t := by
  have hh (i : ℕ) (hi : i ≤ 344) :
      ∑ p ∈ excess t (i+40), charged n t a p ≤
        (↑(∑ j ∈ range i, tax (j+40)):ℝ)*(volume n t * (4*1001/2000/100000000)) := by
    induction i with
    | zero =>
      rw [sum_range_zero,Nat.cast_zero,zero_mul]
      apply le_of_eq
      refine sum_eq_zero fun p hp => sum_eq_zero fun i hi => ?_
      have h0 : p ∈ small (t^40) := (mem_sdiff.mp hp).1
      exact if_neg ((mem_survivors.mp hi).2.2 p h0)
    | succ i ih =>
      have hsub : excess t (i+40) ⊆ excess t (i+1+40) := by
        intro p hp
        obtain ⟨h1,h2⟩ := excess_spec.mp hp
        exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
      rw [←sum_sdiff hsub,sum_range_succ,Nat.cast_add,add_mul,add_comm (_ * _) (_ * _)]
      exact add_le_add (piece_charge ht hl hs (by omega : 40 ≤ i+40) (by omega) n a) (ih (by omega))
  have he := hh 344 le_rfl
  rw [tax_sum] at he
  unfold charge
  rw [sum_comm]
  apply he.trans
  push_cast
  linarith [volume_pos ht n]

open scoped Classical in
def screened (n t a : ℕ) := (inner n t a).filter fun i => charge n t i < 81/25

lemma retained {t : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (n a : ℕ) : (2/1000)*volume n t ≤ (screened n t a).card := by
  classical
  let S := inner n t a
  have h : ∑ i ∈ S \ screened n t a, (81/25:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S \ screened n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (sliced_total ht hl hs n a)
  have hs' : screened n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [inner_bulk ht hs n a,volume_pos ht n]

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

open Fine
def repeats (n t : ℕ) := (excess t 384).biUnion (fun p => multiples n (extent t) (p^2))
def defects (n t : ℕ) := (excess t 384).filter fun p => p ∣ discr n
lemma repeat_one {n t p : ℕ} (hp : p ∈ excess t 384) (ht : 1 < t) :
    ((multiples n (extent t) (p^2)).card:ℝ) ≤
      (4*(extent t:ℝ)/(t:ℝ)^4*(1/(p:ℝ)) + 4) +
      (if p ∣ discr n then 4*(extent t:ℝ)/(t:ℝ)^4 else 0) := by
  obtain ⟨_,hi,h5,hl⟩ := excess_spec.mp hp
  have hle := (Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 4 ≤ 40)).trans_lt hl
  have hle' : (t:ℝ)^4 ≤ p := by exact_mod_cast hle.le
  split
  · have hs : multiples n (extent t) (p^2) ⊆ multiples n (extent t) p := by
      intro i h
      obtain ⟨hi,h⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hi, dvd_trans (by push_cast;exact dvd_pow_self _ (by decide)) h⟩
    have h := multiple_bound (X := extent t) hi.1.pos (roots_bound (n := n) hi.1 h5.le)
    have h' := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans h
    have h2 : 4*((extent t:ℝ)/p) ≤ 4*(extent t:ℝ)/(t:ℝ)^4 := by rw [←mul_div_assoc];gcongr
    linarith [show (0:ℝ) ≤ 4*(extent t:ℝ)/(t:ℝ)^4*(1/(p:ℝ)) by positivity]
  · rename_i h
    apply (multiple_bound (by positivity) (good_roots hi.1 h 2)).trans
    rw [add_zero,Nat.cast_pow,←mul_div_assoc,mul_one_div,←div_mul_eq_div_div,sq (p:ℝ)]
    gcongr

lemma defect_size {n t : ℕ} (ht : 12000 ≤ t) (hn : n < t^2020) :
    (defects n t).card ≤ 4041 := by
  have hd : 0 < discr n := by unfold discr;positivity
  have hs : defects n t ⊆ (discr n).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(excess_spec.mp (mem_filter.mp hp).1).2.1.1,
      (mem_filter.mp hp).2,hd.ne'⟩
  have hh : ∏ _p ∈ defects n t, t ≤ ∏ p ∈ defects n t, p := by
    apply prod_le_prod'
    intro p hp
    exact (Nat.le_self_pow (by decide : 40 ≠ 0) _).trans (excess_spec.mp (mem_filter.mp hp).1).2.2.2.le
  rw [prod_const] at hh
  have hd' := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs) (Nat.prod_primeFactors_dvd (discr n))
  exact (Nat.pow_le_pow_iff_right (show 1 < t by omega)).mp
    (hh.trans ((Nat.le_of_dvd hd hd').trans (discr_size ht hn)))



lemma repeat_bound {n t : ℕ} (ht : 200000 ≤ t) (hn : n < t^2020) :
    (repeats n t).card ≤ t^454 := by
  have h1 : 1 < t := by omega
  have h2 : (200000:ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (1:ℝ) ≤ t := by linarith
  have hs : excess t 384 ⊆ Icc 1 (t^384) := by
    intro p hp
    exact mem_Icc.mpr ⟨(excess_spec.mp hp).2.1.1.pos,(excess_spec.mp hp).1⟩
  have hh : ((excess t 384).card:ℝ) ≤ (t:ℝ)^384 := by
    have := card_le_card hs
    simp at this
    exact_mod_cast this
  have hd : ((defects n t).card:ℝ) ≤ 4041 := by exact_mod_cast defect_size (by omega) hn
  have h := sum_le_sum (s := excess t 384) fun p hp => repeat_one (n := n) hp h1
  rw [←Nat.cast_sum,sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,←sum_filter,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,←defects] at h
  have h0 := sum_recip hs
  rw [Nat.cast_pow,Real.log_pow] at h0
  have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < t by positivity)
  have hx : 4*(extent t:ℝ)/(t:ℝ)^4 = 20*(t:ℝ)^452 := by
    rw [extent,Nat.cast_mul,Nat.cast_pow]
    push_cast;field_simp;norm_num
  rw [hx] at h
  have h4 := (Nat.cast_le (α := ℝ) |>.mpr (show (repeats n t).card ≤
    ∑ p ∈ excess t 384, (multiples n (extent t) (p^2)).card from card_biUnion_le)).trans h
  rw [←Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply h4.trans
  have h5 : ∑ p ∈ excess t 384, 1/(p:ℝ) ≤ 385*t := by push_cast at h0;linarith
  have h6 := pow_le_pow_right₀ h3 (by decide : 384 ≤ 453)
  have h7 := pow_le_pow_right₀ h3 (by decide : 452 ≤ 453)
  have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (t:ℝ)^453)
  linarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 20*(t:ℝ)^452),
    mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 20*(t:ℝ)^452)]



end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo last tax tax_sum share_coprime V_nonneg estimate badCount badOrder bad_even log_factorization multiples multiple_bound)
noncomputable section
set_option exponentiation.threshold 5000

open OMA.S_oeis_a270706
def range_for (n t : ℕ) := extent t ^ 4 < n ∧ 8*n+1 ≤ t^1825

lemma covering : ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ t ≥ k, range_for n t := by
  intro k
  let b := k + 6000*2^1824
  filter_upwards [eventually_gt_atTop (extent b ^ 4)] with n hn
  have hex : ∃ u, n ≤ extent u ^ 4 := by
    refine ⟨n,?_⟩
    have h : n ≤ extent n := (Nat.le_self_pow (by decide : 456 ≠ 0) n).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 5))
    exact h.trans (Nat.le_self_pow (by decide) _)
  let t := Nat.find hex - 1
  have hh := Nat.find_spec hex
  have hb : b < Nat.find hex := by
    by_contra! he
    have : extent (Nat.find hex)^4 ≤ extent b^4 := by unfold extent;gcongr;exact he
    omega
  have ht : b ≤ t := by unfold t;omega
  have h1 : 6000*2^1824 ≤ t := by unfold b at ht;omega
  have ht0 : 0 < t := by omega
  have hl : extent t^4 < n := lt_of_not_ge (Nat.find_min hex (by unfold t;omega : t < Nat.find hex))
  have hu : n ≤ extent (2*t)^4 := by
    apply hh.trans
    have : Nat.find hex ≤ 2*t := by unfold t;omega
    unfold extent;gcongr;exact this
  refine ⟨t,by unfold b at ht;omega,hl,?_⟩
  rw [extent,mul_pow,←pow_mul,mul_pow] at hu
  have h2 : 1 ≤ t^1824 := pow_pos ht0 _
  have h3 : 8*n+1 ≤ 6000*2^1824*t^1824 := by
    have h4 := Nat.le_mul_of_pos_left (t^1824) (by positivity : 0 < 2^1824)
    norm_num at hu h4 ⊢
    omega
  apply h3.trans
  rw [show t^1825 = t^1*t^1824 by ring]
  exact Nat.mul_le_mul_right _ (h1.trans (Nat.le_self_pow (by decide) _))


lemma local_tax {m t : ℕ} (ht : 1 < t)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^40 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 384, ¬p^2 ∣ m)
    {p : ℕ} (hp : p ∈ m.primeFactors) :
    (badOrder m p:ℝ) ≤ (m.factorization p:ℝ)*log p/(384*log t) +
      if p ∈ excess t 384 then fee t p else 0 := by
  obtain ⟨hp0,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  have h1 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h2 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp0.pos)
  have h3 : 0 ≤ if p ∈ excess t 384 then fee t p else 0 := by
    split
    · rename_i he; exact log_scale ht le_rfl he
    · exact le_rfl
  unfold badOrder
  split
  · rename_i hc
    have hi : Inert p := ⟨hp0,by unfold chi at hc;split_ifs at hc; omega⟩
    obtain ⟨h4,h5⟩ := h p (Nat.mem_primeFactors.mpr ⟨hp0,hd,hm⟩) hi
    by_cases hle : p ≤ t^384
    · have he := excess_spec.mpr ⟨hle,hi,h5,h4⟩
      have h6 : 1 ≤ m.factorization p := (hp0.pow_dvd_iff_le_factorization hm).mp (by simpa)
      have h7 := (hp0.pow_dvd_iff_le_factorization hm).not.mp (hr p he)
      rw [if_pos he,show m.factorization p = 1 by omega,Nat.cast_one,one_mul,fee]
      linarith
    · have h4 := Real.log_le_log (by positivity : (0:ℝ) < (t:ℝ)^384)
        (show (t:ℝ)^384 ≤ p by exact_mod_cast le_of_not_ge hle)
      rw [Real.log_pow] at h4
      norm_num at h4
      apply le_add_of_le_of_nonneg _ h3
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · push_cast; positivity


lemma order_six {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^1825)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^40 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 384, ¬p^2 ∣ m) (hh : charge n t i < 81/25) :
    badCount m ≤ 6 := by
  have hb := sum_le_sum (s := m.primeFactors) fun p hp => local_tax ht h hr hp
  rw [sum_add_distrib,←sum_div,log_factorization hm,←Nat.cast_sum,←badCount,←sum_filter] at hb
  have h1 : m.primeFactors.filter (fun p => p ∈ excess t 384) ⊆
      (excess t 384).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb,?_⟩
    rw [he]
    exact_mod_cast (Nat.mem_primeFactors.mp ha).2.1
  rw [charge,←sum_filter] at hh
  have hc := (sum_le_sum_of_subset_of_nonneg h1 (f := fee t)
    (fun p hp _ => log_scale ht le_rfl (mem_filter.mp hp).1)).trans_lt hh
  have h2 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^1825 by exact_mod_cast hle)
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : log m/(384*log t) ≤ 1825/384 := by rw [div_le_iff₀ (by positivity)];linarith
  have h5 : badCount m < 8 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 8)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_six {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^1825)
    (hi : i ∈ screened n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 6 := by
  let m := (shift n (i+1)).toNat
  obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hs,hh⟩ := mem_filter.mp hi
  obtain ⟨hX,_,ha⟩ := mem_survivors.mp hs
  have hm := positive_window hn hX
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ t^1825 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  apply order_six ht (by unfold m;omega : 0 < m) hl he _ _ hh
  · intro p hp hpi
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have hx := outside ha hz hpi hd
    have hp5 : 5 ≤ p := by obtain ⟨_,h⟩ := hpi;omega
    refine ⟨hx,lt_of_le_of_ne hp5 ?_⟩
    intro e
    rw [←e] at hd
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  · intro p hp hd
    apply hr
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hX,?_⟩⟩
    rw [he]
    exact_mod_cast hd

lemma volume_uniform {t : ℕ} (ht : 200000 ≤ t) (hl : (160*log t)^40 ≤ t) (n : ℕ) :
    (t:ℝ)^455 ≤ volume n t := by
  have hb : 7 ≤ t^40 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^40)) n
  have hw0 : 0 ≤ weight (t^40) (small (t^40)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have h := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at h
  push_cast at h
  rw [show (4:ℝ)*(40*log t) = 160*log t by ring] at h
  have h1 := h.trans (mul_le_mul_of_nonneg_left hl hd.le)
  apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^455) h1).trans_eq
  rw [volume,extent,Nat.cast_mul,Nat.cast_pow]; push_cast;ring

lemma abundant {t : ℕ} (ht : 200000 ≤ t) (hl : 166000 ≤ log t)
    (hs : margin t) (hg : (160*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) :
    t^454 + 1 ≤ (screened n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (volume_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 2/1000)).trans (retained (by omega) hl hs n a)
  have hh : 3*t^454 ≤ (screened n t a).card := by
    have h : (200000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^454)
    have : (3:ℝ)*(t:ℝ)^454 ≤ (screened n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := screened n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := screened n t a) (s₂ := repeats n t))
  rw [show screened n t a \ (screened n t a ∩ repeats n t) = screened n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 454
  omega

def brief_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^40)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 6 ∧
  (∀ p ∈ excess t 384, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^40) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

theorem six_inert : ∀ᶠ n : ℕ in atTop, ∃ t ≥ 200000, range_for n t ∧
    ∃ S : Finset ℕ, t^454+1 ≤ S.card ∧ ∀ i ∈ S, brief_list n t i := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨k,hk⟩ := eventually_atTop.mp (((eventually_ge_atTop 200000).and
    (hl.eventually (eventually_ge_atTop 166000))).and
    ((margin_large).and (scaled_log 160 40)))
  filter_upwards [covering k] with n hn
  obtain ⟨t,ht,hx,hu⟩ := hn
  obtain ⟨⟨ht0,hl⟩,hs,hg⟩ := hk t ht
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^1825)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,abundant ht0 hl hs hg hn' a,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_six (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

theorem six_obstruction : ∀ᶠ n : ℕ in atTop, ¬ DoubleRep n →
    ∃ t ≥ 200000, range_for n t ∧ ∃ S : Finset ℕ, t^454 ≤ S.card ∧
      ∀ i ∈ S, brief_list n t i ∧ PairAt n (t^40) i := by
  classical
  filter_upwards [six_inert] with n hn
  intro hf
  obtain ⟨t,ht,hr,S,hS,hs⟩ := hn
  let U := S.filter fun i => ¬ PairAt n (t^40) i
  have good (i : ℕ) (hi : i ∈ U) : ∃ v, Represents n v ∧ v.1 = i+1 := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact (hs i h1).2.2.2.2.2.2.resolve_left h2
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨u,hu,eu⟩ := good i hi
    obtain ⟨v,hv,ev⟩ := good j hj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  refine ⟨t,ht,hr,S.filter (PairAt n (t^40)),?_,fun i hi =>
    ⟨hs i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩⟩
  have h : (S.filter (PairAt n (t^40))).card + U.card = S.card := card_filter_add_card_filter_not ..
  omega

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def order (j : ℕ) := 2*(912/(j+1))
def active (j : ℕ) : Prop := 1550 ≤ j*order j
instance (j : ℕ) : Decidable (active j) := by unfold active;infer_instance

def panel (t j : ℕ) := excess t (j+1) \ excess t j
def allowance (j : ℕ) := tax j * (if active j then 1 else 4)
def quiet (t n : ℕ) := ∀ j ∈ Ico 40 384, active j →
  -(1/100000000:ℝ) ≤ ∑ p ∈ panel t j, coeffMean n p

set_option maxHeartbeats 10000000 in
lemma allowed : ∑ i ∈ range 344, allowance (i+40) = 235066235 := by decide +kernel

lemma panel_spec {p t j : ℕ} (hp : p ∈ panel t j) :
    t^j < p ∧ p ≤ t^(j+1) ∧ Inert p := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hi,hp5,hlo⟩ := excess_spec.mp h1
  exact ⟨lt_of_not_ge fun h => h2 (excess_spec.mpr ⟨h,hi,hp5,hlo⟩),hle,hi⟩

lemma coeff_inert (n : ℕ) {p : ℕ} (hp : Inert p) :
    coeffMean n p = 1/(p:ℝ)-((rootsAt n p).card:ℝ)/p := by
  have hh := mean_step hp.1 n 0
  have hc : chi p = -1 := by obtain ⟨_,h⟩ := hp;unfold chi;split_ifs <;>omega
  rw [hc,prob_zero,prob] at hh
  norm_num at hh
  simpa only [one_div] using hh

lemma inverse {t j : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t)
    (hj : 40 ≤ j) : (∑ p ∈ panel t j, 1/(p:ℝ))*(j:ℝ) ≤ 1001/2000 := by
  have hpos : 0 < log t := by linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2*log t by positivity)
  rw [sum_mul,sum_mul]
  refine le_trans ?_ ((band_V ht hj hl).trans_eq (by ring))
  apply sum_le_sum
  intro p hp
  obtain ⟨h1,_,hi⟩ := panel_spec (t := t) (j := j) hp
  have hp0 := hi.1.pos
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h1.le)
  rw [Real.log_pow] at h3
  have hχ : chi p = -1 := by obtain ⟨_,h⟩ := hi;unfold chi;split_ifs <;>omega
  rw [ArithmeticFunction.vonMangoldt_apply_prime hi.1,hχ,Int.cast_neg,Int.cast_one]
  field_simp
  linarith

lemma counted {t j n : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t)
    (hj : 40 ≤ j) (hj' : j < 384) (hq : quiet t n) (ha : active j) :
    (∑ p ∈ panel t j, ((rootsAt n p).card:ℝ)/p)*j ≤ 1001/2000+(j:ℝ)/100000000 := by
  have he : ∑ p ∈ panel t j, coeffMean n p =
      ∑ p ∈ panel t j, (1/(p:ℝ)-((rootsAt n p).card:ℝ)/p) :=
    sum_congr rfl fun p hp => coeff_inert n (panel_spec hp).2.2
  have h := hq j (mem_Ico.mpr ⟨hj,hj'⟩) ha
  rw [he,sum_sub_distrib] at h
  linarith [inverse ht hl hj,mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ j)]


lemma fee_bound {t j p : ℕ} (ht : 1 < t) (hj : 40 ≤ j) (hp : p ∈ panel t j) :
    fee t p ≤ price j * j := by
  have h1 := (panel_spec hp).1
  have hl := Real.log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (t:ℝ)^j)
    (show (t:ℝ)^j ≤ p by exact_mod_cast h1.le)
  rw [Real.log_pow] at h3
  rw [fee,price,sub_mul,one_div_mul_cancel (by positivity)]
  apply sub_le_sub_left
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma avg_lemma {j : ℕ} (hj : 40 ≤ j) (hj' : j < 384) :
    (1+eps (455-j)) * price j * (1001/2000+(j:ℝ)/100000000) ≤
    tax j * (1001/2000/100000000) + 2000/100000000 := by
  have h1 := tax_major hj hj'
  have h2 : (1+eps (455-j))*price j*j ≤ 2000 := by
    have hp := price_pos hj hj'
    have h3 : eps (455-j) ≤ 1999 := by
      have hh : (hi (455-j):ℝ) ≤ 2^64 := by
        exact_mod_cast (show hi (455-j) ≤ 2^64 by unfold hi; exact (Nat.mod_lt _ (by positivity)).le)
      exact (mul_le_mul_of_nonneg_left hh bot_pos.le).trans (by norm_num [bot,Sift.unit])
    rw [mul_assoc]
    have h4 : price j * j ≤ 1 := by
      rw [price,sub_mul,one_div_mul_cancel (by positivity)]
      simp
    have h5 : 0 ≤ eps (455-j) := mul_nonneg bot_pos.le (by positivity)
    exact (mul_le_of_le_one_right (by positivity) h4).trans (by linarith)
  linarith

lemma avg_fee {t n j : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t)
    (hj : 40 ≤ j) (hj' : j < 384) (hq : quiet t n) (ha : active j) :
    (1+eps (455-j))*(∑ p ∈ panel t j, ((rootsAt n p).card:ℝ)/p * fee t p) ≤
      tax j * (1001/2000/100000000) + 2000/100000000 := by
  have hp := price_pos hj hj'
  have h5 : 0 ≤ eps (455-j) := mul_nonneg bot_pos.le (by positivity)
  have he := sum_le_sum (s := panel t j) fun p h => mul_le_mul_of_nonneg_left
    (fee_bound ht hj h) (by positivity : (0:ℝ) ≤ ((rootsAt n p).card:ℝ)/p)
  rw [←sum_mul,mul_left_comm _ (price j)] at he
  apply le_trans _ (avg_lemma hj hj')
  rw [mul_assoc (1+eps _)]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left
    (counted ht hl hj hj' hq ha) hp)) (by positivity)

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma exact_incidence {t p j : ℕ} (ht : 1 < t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (hp : p ∈ excess t (j+1) \ excess t j) (n a : ℕ) :
    (((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (1+eps (455-j))*volume n t*((rootsAt n p).card:ℝ)/p := by
  classical
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨hp1,hpi,hp5,hl⟩ := excess_spec.mp ha
  have hp4 : t^40 < p := lt_of_not_ge fun h => hb (excess_spec.mpr
    ⟨h.trans (Nat.pow_le_pow_right (by omega) hj),hpi,hp5,hl⟩)
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (t^40), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨Sift.share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 5*p*t^(455-j) ≤ extent t := by
    rw [mul_assoc,extent]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ hp1).trans
    rw [←pow_add,show j+1+(455-j) = 456 by omega]
  let r (i : ℕ) := survivors n (extent t) (small (t^40)) (5*p) (Nat.chineseRemainder hco a i).val
  have hr (i) : ((r i).card:ℝ) ≤ (1+eps (455-j))*volume n t/p := by
    have h := hs n (extent t) (5*p) (Nat.chineseRemainder hco a i).val _ (by positivity) (by omega) (by omega) hlen hc
    have h' : (extent t:ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (t^40)) = volume n t/p := by
      rw [volume,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [h.1]
  have he : ((inner n t a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (extent t) (insert p (small (t^40))) 5 a := by
    ext i
    simp only [inner,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := inner n t a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (extent t) (insert p (small (t^40))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (inner n t a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((inner n t a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
lemma selected {t j n : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (hj : 40 ≤ j) (hj' : j < 384) (hq : quiet t n) (a : ℕ) :
    ∑ p ∈ panel t j, charged n t a p ≤
      (allowance j * (1001/2000/100000000) + 2000/100000000) * volume n t := by
  have hpos := volume_pos ht n
  by_cases ha : active j
  · rw [allowance,if_pos ha,mul_one]
    apply le_trans _ (mul_le_mul_of_nonneg_right (avg_fee ht hl hj hj' hq ha) hpos.le)
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro p hp
    rw [charged,←sum_filter,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (exact_incidence ht hs hj hj' hp n a)
      (log_scale ht (by omega : j+1 ≤ 384) (mem_sdiff.mp hp).1)).trans
    exact le_of_eq (by ring)
  · apply (piece_charge ht hl hs hj hj' n a).trans
    rw [allowance,if_neg ha,Nat.cast_mul,Nat.cast_ofNat,add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

lemma total_quiet {t n : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (hq : quiet t n) (a : ℕ) :
    ∑ i ∈ inner n t a, charge n t i ≤ (119/100)*volume n t := by
  let f := fun i : ℕ => ∑ p ∈ excess t (i+40), charged n t a p
  have he (i : ℕ) : f (i+1)-f i = ∑ p ∈ panel t (i+40), charged n t a p := by
    have hsub : excess t (i+40) ⊆ excess t (i+1+40) := by
      intro p hp
      obtain ⟨h1,h2⟩ := excess_spec.mp hp
      exact excess_spec.mpr ⟨h1.trans (Nat.pow_le_pow_right (by omega) (by omega)),h2⟩
    exact sub_eq_of_eq_add (sum_sdiff hsub).symm
  have hh := sum_le_sum (s := range 344) fun i hi => (he i).le.trans
    (selected ht hl hs (by omega : 40 ≤ i+40) (by have := mem_range.mp hi;omega) hq a)
  have h0 : f 0 = 0 := by simp [f,excess]
  rw [sum_range_sub,h0,sub_zero,←sum_mul,sum_add_distrib,←sum_mul,←Nat.cast_sum,allowed,
    sum_const,card_range,nsmul_eq_mul] at hh
  unfold charge
  rw [sum_comm]
  apply hh.trans
  push_cast
  linarith [volume_pos ht n]

open scoped Classical in
def filtered (n t a : ℕ) := (inner n t a).filter fun i => charge n t i < 31/25

lemma retained_four {t : ℕ} (ht : 1 < t) (hl : 166000 ≤ log t) (hs : margin t)
    (a : ℕ) {n : ℕ} (hq : quiet t n) : (2/1000)*volume n t ≤ (filtered n t a).card := by
  classical
  let S := inner n t a
  have h : ∑ i ∈ S \ filtered n t a, (31/25:ℝ) ≤ ∑ i ∈ S, charge n t i := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show S \ filtered n t a ⊆ S from sdiff_subset) (fun i _ _ => charge_pos ht n i))
    apply sum_le_sum
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  rw [sum_const,nsmul_eq_mul] at h
  have hh := h.trans (total_quiet ht hl hs hq a)
  have hs' : filtered n t a ⊆ S := filter_subset ..
  have hc := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hs')
  rw [Nat.cast_add] at hc
  unfold S at *
  linarith [inner_bulk ht hs n a,volume_pos ht n]

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (badCount badOrder bad_even log_factorization)
open OMA.S_oeis_a270706
lemma order_four {n i t m : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^1825)
    (he : shift n (i+1) = m)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^40 < p ∧ 5 < p)
    (hr : ∀ p ∈ excess t 384, ¬p^2 ∣ m) (hh : charge n t i < 31/25) :
    badCount m ≤ 4 := by
  have hb := sum_le_sum (s := m.primeFactors) fun p hp => local_tax ht h hr hp
  rw [sum_add_distrib,←sum_div,log_factorization hm,←Nat.cast_sum,←badCount,←sum_filter] at hb
  have h1 : m.primeFactors.filter (fun p => p ∈ excess t 384) ⊆
      (excess t 384).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1)) := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨hb,?_⟩
    rw [he]
    exact_mod_cast (Nat.mem_primeFactors.mp ha).2.1
  rw [charge,←sum_filter] at hh
  have hc := (sum_le_sum_of_subset_of_nonneg h1 (f := fee t)
    (fun p hp _ => log_scale ht le_rfl (mem_filter.mp hp).1)).trans_lt hh
  have h2 : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have h3 := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^1825 by exact_mod_cast hle)
  rw [Real.log_pow] at h3
  push_cast at h3
  have h4 : log m/(384*log t) ≤ 1825/384 := by rw [div_le_iff₀ (by positivity)];linarith
  have h5 : badCount m < 6 := by exact_mod_cast (by linarith : (badCount m:ℝ) < 6)
  have h6 := shift_mod n (i+1)
  obtain ⟨v,hv⟩ := bad_even (show m%8 = 1 by omega)
  omega

lemma good_four {n t i a : ℕ} (ht : 1 < t)
    (hn : extent t ^ 4 < n) (hu : 8*n+1 ≤ t^1825)
    (hi : i ∈ filtered n t a \ repeats n t) (hz : (shift n (i+1) : ZMod 5) ≠ 0) :
    badCount (shift n (i+1)).toNat ≤ 4 := by
  let m := (shift n (i+1)).toNat
  obtain ⟨hi,hr⟩ := mem_sdiff.mp hi
  obtain ⟨hs,hh⟩ := mem_filter.mp hi
  obtain ⟨hX,_,ha⟩ := mem_survivors.mp hs
  have hm := positive_window hn hX
  have he : shift n (i+1) = m := by unfold m;omega
  have hl : m ≤ t^1825 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  apply order_four ht (by unfold m;omega : 0 < m) hl he _ _ hh
  · intro p hp hpi
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have hx := outside ha hz hpi hd
    have hp5 : 5 ≤ p := by obtain ⟨_,h⟩ := hpi;omega
    refine ⟨hx,lt_of_le_of_ne hp5 ?_⟩
    intro e
    rw [←e] at hd
    exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
  · intro p hp hd
    apply hr
    refine mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr hX,?_⟩⟩
    rw [he]
    exact_mod_cast hd

lemma abundant_four {t : ℕ} (ht : 200000 ≤ t) (hl : 166000 ≤ log t)
    (hs : margin t) (hg : (160*log t)^40 ≤ t)
    {n : ℕ} (hn : n < t^2020) (a : ℕ) (hq : quiet t n) :
    t^454 + 1 ≤ (filtered n t a \ repeats n t).card := by
  have hu := (mul_le_mul_of_nonneg_left (volume_uniform ht hg n)
    (by norm_num : (0:ℝ) ≤ 2/1000)).trans (retained_four (by omega) hl hs a hq)
  have hh : 3*t^454 ≤ (filtered n t a).card := by
    have h : (200000:ℝ) ≤ t := by exact_mod_cast ht
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (t:ℝ)^454)
    have : (3:ℝ)*(t:ℝ)^454 ≤ (filtered n t a).card := by linarith
    exact_mod_cast this
  have h1 := repeat_bound ht hn
  have h2 := card_le_card (inter_subset_right (s₁ := filtered n t a) (s₂ := repeats n t))
  have h3 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := filtered n t a) (s₂ := repeats n t))
  rw [show filtered n t a \ (filtered n t a ∩ repeats n t) = filtered n t a \ repeats n t by ext; simp] at h3
  have := pow_pos (by omega : 0 < t) 454
  omega

def four_list (n t i : ℕ) :=
  i < extent t ∧ Avoids n (small (t^40)) i ∧ ¬ (5:ℤ) ∣ shift n (i+1) ∧
  (¬ ∃ u : ℤ, shift n (i+1) = u^2) ∧
  badCount (shift n (i+1)).toNat ≤ 4 ∧
  (∀ p ∈ excess t 384, ¬ (p:ℤ)^2 ∣ shift n (i+1)) ∧
  (PairAt n (t^40) i ∨ ∃ v, Represents n v ∧ v.1 = i+1)

def Four (n : ℕ) := ∃ t ≥ 200000, range_for n t ∧
    ∃ S : Finset ℕ, t^454+1 ≤ S.card ∧ ∀ i ∈ S, four_list n t i

theorem four_criterion : ∀ᶠ t : ℕ in atTop, ∀ n, range_for n t → quiet t n → Four n := by
  have hl : Tendsto (fun t : ℕ => log t) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 200000,hl.eventually (eventually_ge_atTop 166000),
    margin_large,scaled_log 160 40] with t ht0 hl hs hg
  rintro n ⟨hx,hu⟩ hq
  have hn' : n < t^2020 := lt_of_lt_of_le (by omega : n < t^1825)
    (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨a,ha⟩ := choose_progression n
  refine ⟨t,ht0,⟨hx,hu⟩,_,abundant_four ht0 hl hs hg hn' a hq,fun i hi => ?_⟩
  obtain ⟨h1,h2,h3⟩ := mem_survivors.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
  obtain ⟨hz,hu'⟩ := ha i h2
  refine ⟨h1,h3,fun h => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),?_,
    good_four (by omega) hx hu hi hz,?_,pair_or_rep (positive_window hx h1) h3 hz hu'⟩
  · rintro ⟨u,he⟩
    exact hu' u (by rw [he];push_cast;rfl)
  · intro p hp hd
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_range.mpr h1,by
      push_cast;exact hd⟩⟩)

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 6000
set_option maxRecDepth 6000

open Fine (thin rad rad_pp push constant)
lemma prime_thick {p : ℕ} (hp : p.Prime) : ¬thin p := by
  have h := rad_pp hp 0
  rw [pow_one] at h
  rw [thin,h,not_lt]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ p by exact_mod_cast hp.pos) (show (99/100:ℝ) ≤ 1 by norm_num)

lemma order_bound {j : ℕ} (_hj : 40 ≤ j) (_hj' : j < 384) :
    (j+1)*order j ≤ 1824 ∧ Even (order j) := by
  rw [order]
  constructor
  · rw [mul_left_comm]
    have := Nat.mul_div_le 912 (j+1)
    omega
  · exact even_two_mul _

lemma saving {j t : ℕ} (ht : 0 < t) (ha : active j) :
    (t:ℝ)^744 ≤ push (t^j)^order j := by
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  rw [push,Nat.cast_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_natCast_mul (by positivity),←Real.rpow_natCast (t:ℝ) 744]
  apply Real.rpow_le_rpow_of_exponent_le h1
  have h : (1550:ℝ) ≤ j*(order j:ℝ) := by exact_mod_cast (show 1550 ≤ j*order j from ha)
  push_cast;linarith

open scoped Classical in
def critical (t j : ℕ) := (range (t^1825)).filter fun n =>
    active j ∧ (∑ p ∈ panel t j, coeffMean n p) < -(1/100000000:ℝ)

lemma critical_bound {j : ℕ} (hj : j ∈ Ico 40 384) :
    ∀ᶠ t : ℕ in atTop, (critical t j).card ≤ t^1082 := by
  classical
  let r : ℝ := 1/100000000
  have hr : 0 < r := by unfold r;norm_num
  have h1 : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,h1.eventually (eventually_ge_atTop
      (18*constant (order j)/r^order j))] with t ht hC
  by_cases ha : active j
  swap
  · simp [critical,ha]
  have hv : panel t j ⊆ Icc (t^j) (t^(j+1)) :=
    fun p h => mem_Icc.mpr ⟨(panel_spec h).1.le,(panel_spec h).2.1⟩
  have h2 := order_bound (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  have h3 : (t^(j+1))^order j ≤ t^1825 := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right ht (h2.1.trans (by decide))
  have h4 := Fourier.even_rare (pow_pos ht _) hv
    (fun p h => prime_thick (panel_spec h).2.2.1) h2.2 (pow_pos ht _) h3
    (show critical t j ⊆ range (t^1825) from filter_subset ..) hr.le
    (fun n h => by
      have hh := (mem_filter.mp h).2.2
      unfold r
      linarith [neg_le_abs (∑ p ∈ panel t j, coeffMean n p)])
  rw [Nat.cast_pow,le_div_iff₀ (by unfold push;positivity)] at h4
  have h5 := (mul_le_mul_of_nonneg_left (saving ht ha) (by positivity :
    0 ≤ ((critical t j).card:ℝ)*r^order j)).trans h4
  rw [div_le_iff₀ (by positivity)] at hC
  rw [←Nat.cast_le (α := ℝ),Nat.cast_pow]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < r^order j*(t:ℝ)^744)
  rw [←mul_assoc]
  apply h5.trans
  convert mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (t:ℝ)^1825) using 1 <;> ring


def storm (t : ℕ) := (Ico 40 384).biUnion (critical t)

lemma local_cover : ∀ᶠ t : ℕ in atTop, (storm t).card ≤ 344*t^1082 ∧
    ∀ n, range_for n t → ¬Four n → n ∈ storm t := by
  have h : ∀ᶠ t : ℕ in atTop, ∀ j ∈ Ico 40 384, (critical t j).card ≤ t^1082 :=
    (Filter.eventually_all_finset _).mpr (fun _ hj => critical_bound hj)
  filter_upwards [h,four_criterion] with t ht hf
  constructor
  · apply card_biUnion_le.trans
    exact (sum_le_card_nsmul _ _ _ ht).trans (by rw [smul_eq_mul];simp only [Nat.card_Ico]; norm_num)
  · intro n hn he
    have hq : ¬quiet t n := fun hq => he (hf n hn hq)
    unfold quiet at hq
    push Not at hq
    obtain ⟨j,hj,ha,hj'⟩ := hq
    unfold storm
    rw [mem_biUnion]
    refine ⟨j,hj,?_⟩
    unfold critical
    rw [mem_filter,mem_range]
    exact ⟨by have := hn.2;omega,ha,hj'⟩


lemma choose_cap (N : ℕ) (hN : 0 < N) :
    ∃ u : ℕ, 0 < u ∧ u^1824 ≤ N ∧ ∀ t : ℕ, t^1824 ≤ N → t ≤ u := by
  let s := (range (N+1)).filter (fun t => t^1824 ≤ N)
  have hm : ∀ t : ℕ, t^1824 ≤ N → t ∈ s := by
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow
      (by decide) t).trans ht)),ht⟩
  have h := hm 1 (by simpa)
  have hn : s.Nonempty := ⟨_,h⟩
  exact ⟨s.max' hn,le_max' _ _ h,(mem_filter.mp (s.max'_mem hn)).2,
    fun t ht => le_max' _ _ (hm t ht)⟩


theorem four_rare : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ E : Finset ℕ,
    (∀ n ∈ E, n ≤ N) → (∀ n ∈ E, ¬Four n) → E.card^5 ≤ C*N^3 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp local_cover
  obtain ⟨b,hb⟩ := eventually_atTop.mp (covering k)
  refine ⟨(b+688)^5,?_⟩
  intro N hN E hE he
  obtain ⟨u,hu,hu',hum⟩ := choose_cap N hN
  have hs : E ⊆ range b ∪ (Icc k u).biUnion storm := by
    intro n hn
    rw [mem_union,mem_range,mem_biUnion]
    by_cases hl : n < b
    · exact .inl hl
    obtain ⟨t,ht,ht'⟩ := hb n (le_of_not_gt hl)
    have h : t^1824 ≤ extent t ^4 := by
      rw [extent,mul_pow,←pow_mul]
      exact Nat.le_mul_of_pos_left _ (by decide : 0 < 5^4)
    exact .inr ⟨t,mem_Icc.mpr ⟨ht,hum t (h.trans (ht'.1.le.trans (hE n hn)))⟩,
      (hk t ht).2 n ht' (he n hn)⟩
  have hg : ((Icc k u).biUnion storm).card ≤ (2*u)*(344*u^1082) := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (344*u^1082) ?_).trans
    · rw [smul_eq_mul,Nat.card_Icc]
      exact Nat.mul_le_mul_right _ (by omega)
    · intro t ht
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht
      exact (hk t h1).1.trans (by gcongr)
  have hc : E.card ≤ (b+688)*u^1083 := by
    apply (card_le_card hs).trans
    apply (card_union_le ..).trans
    rw [card_range]
    apply (Nat.add_le_add (Nat.le_mul_of_pos_right b (pow_pos hu 1083)) hg).trans
    exact le_of_eq (by ring)
  apply (Nat.pow_le_pow_left hc 5).trans
  rw [mul_pow,←pow_mul]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left hu' 3)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hu (by decide)


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (share_coprime badCount badOrder bad_even log_factorization)

def rough (n t a : ℕ) := survivors n (extent t) (small (t^92)) 5 a

lemma loss198 : lo 198 = 9877576619176331 := by decide +kernel

lemma rough_bound : ∀ᶠ t : ℕ in atTop, ∀ n a : ℕ,
    (t:ℝ)^455 / 100 ≤ (rough n t a).card := by
  have hp : Tendsto (fun t : ℕ => t^92) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [hp.eventually bootstrapped,scaled_log 368 40,
    eventually_ge_atTop 200000] with t h hl ht
  intro n a
  have hb : 7 ≤ t^92 := (show 7 ≤ t by omega).trans (Nat.le_self_pow (by decide) _)
  have hw := window_small hb
  have hd := density_pos (small_admissible (t^92)) n
  have hw0 : 0 ≤ weight (t^92) (small (t^92)) := by
    linarith [(weight_bounds hw).1,log_large hb]
  have hh := (weighted_density n hw).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 (weight_bounds hw).2 40) hd.le)
  rw [Nat.cast_pow,Real.log_pow] at hh
  push_cast at hh
  rw [show (4:ℝ)*(92*log t) = 368*log t by ring] at hh
  have h1 := hh.trans (mul_le_mul_of_nonneg_left hl hd.le)
  have he : (extent t:ℝ)/↑(5:ℕ) = (t:ℝ)^456 := by
    rw [extent,Nat.cast_mul,Nat.cast_pow];push_cast;ring
  have hl' : (t:ℝ)^455 ≤ mass n (extent t) 5 (t^92) := by
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ (t:ℝ)^455) h1).trans_eq
    rw [mass,he];ring
  have hx : 5 ≤ extent t := Nat.le_mul_of_pos_right _ (by positivity)
  have hle : (↑(198:ℕ):ℝ)*log (↑(t^92:ℕ):ℝ) ≤ 40*log ((extent t:ℝ)/↑(5:ℕ)) := by
    rw [he,Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    linarith [Real.log_nonneg (show (1:ℝ) ≤ t by exact_mod_cast (by omega : 1 ≤ t))]
  have hr := h 198 (mem_Icc.mpr ⟨by decide,by decide⟩)
    n (extent t) 5 a (by decide) hx (share_coprime _) hle false
  have h2 : bot*seq false 198 ≤ 99/100 := by norm_num [bot,Sift.unit,seq,loss198]
  have h3 := hr.trans (mul_le_mul_of_nonneg_left h2 (mass_nn ..))
  simp only [drift,Bool.false_eq_true,if_false] at h3
  unfold rough
  linarith


def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(20:ℕ))
lemma zeta_root : IsPrimitiveRoot zeta 20 := Complex.isPrimitiveRoot_exp _ (by decide)

def wave (m j : ℕ) := ((zeta^m)^j).re

lemma fold_wave {m : ℕ} (hm : Even m) (hl : m < 20) :
    1 + 2*wave m 1 + 2*wave m 2 + 2*wave m 3 + 2*wave m 4 + wave m 5 =
    if m = 0 then 10 else 0 := by
  let w := zeta^m
  have hw : w^10 = 1 := by
    rw [show w = zeta^m from rfl, ←pow_mul,zeta_root.pow_eq_one_iff_dvd]
    obtain ⟨k,hk⟩ := hm
    omega
  have hpair {a b : ℕ} (h : a+b=10) : (w^b).re = (w^a).re := by
    have h1 : w^a * w^b = 1 := by rw [←pow_add,h,hw]
    have hn : ‖w^a‖ = 1 := by simp [w,norm_pow,zeta_root.norm'_eq_one (by decide)]
    rw [←inv_eq_of_mul_eq_one_right h1,Complex.inv_re,Complex.normSq_eq_norm_sq,hn,one_pow,div_one]
  have hsum : (∑ j ∈ range 10,w^j).re = if m = 0 then 10 else 0 := by
    split
    · rename_i h
      simp [w,h]
    · rename_i h
      have h1 : w ≠ 1 := by
        unfold w
        rw [Ne,zeta_root.pow_eq_one_iff_dvd]
        omega
      have h2 := geom_sum_mul w 10
      rw [hw,sub_self] at h2
      rw [(mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr h1),Complex.zero_re]
  rw [←hsum,Complex.re_sum]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,Complex.one_re,
    hpair (a:=1) (b:=9) rfl,hpair (a:=2) (b:=8) rfl,hpair (a:=3) (b:=7) rfl,
    hpair (a:=4) (b:=6) rfl]
  unfold wave w
  ring


lemma rough_order {m t : ℕ} (ht : 1 < t) (hm : 0 < m) (hle : m ≤ t^1825)
    (h : ∀ p ∈ m.primeFactors, Inert p → t^92 < p) :
    badCount m < 20 := by
  have hpos : 0 < log t := Real.log_pos (by exact_mod_cast ht)
  have hu : (badCount m:ℝ)*(92*log t) ≤ log m := by
    rw [badCount,Nat.cast_sum,sum_mul,←log_factorization hm]
    refine sum_le_sum fun p hp => ?_
    have hp0 := (Nat.mem_primeFactors.mp hp).1
    have hp1 := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp0.pos)
    unfold badOrder
    split
    · rename_i hc
      have hi : Inert p := ⟨hp0,by unfold chi at hc;split_ifs at hc;omega⟩
      have hh := Real.log_le_log (by positivity : 0 < (t:ℝ)^92)
        (show (t:ℝ)^92 ≤ p by exact_mod_cast (h p hp hi).le)
      rw [Real.log_pow] at hh
      push_cast at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    · simp only [Nat.cast_zero,zero_mul]
      positivity
  have hv := Real.log_le_log (by positivity : 0 < (m:ℝ))
    (show (m:ℝ) ≤ (t:ℝ)^1825 by exact_mod_cast hle)
  rw [Real.log_pow] at hv
  push_cast at hv
  have : (badCount m:ℝ) < 20 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 92*log t)
    linarith
  exact_mod_cast this

lemma bad_pos {m p : ℕ} (hm : 0 < m) (hi : Inert p) (hd : p ∣ m) :
    0 < badCount m := by
  obtain ⟨hp,hp'⟩ := hi
  have hc : chi p = -1 := by unfold chi;split_ifs <;> omega
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=badOrder m) (fun _ _ => Nat.zero_le _)
    (Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩))
  rw [badOrder,if_pos hc]
  exact hp.factorization_pos_of_dvd hm.ne' hd

open OMA.S_oeis_a270706
def nonsquare (n a : ℕ) := ∀ i : ℕ, i ≡ a [MOD 5] →
    (shift n (i+1) : ZMod 5) ≠ 0 ∧ ∀ u : ZMod 5, (shift n (i+1) : ZMod 5) ≠ u^2

def countAt (n i : ℕ) := badCount (shift n (i+1)).toNat

lemma at_rough {n t a i : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a)
    (hi : i ∈ rough n t a) : Even (countAt n i) ∧ countAt n i < 20 ∧
      (countAt n i = 0 → ∃ v, Represents n v ∧ v.1 = i+1) := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  obtain ⟨hz,hs⟩ := ha i hr
  let m := (shift n (i+1)).toNat
  have hm := positive_window hn.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have hu : m ≤ t^1825 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    have := hn.2
    unfold shift at he
    omega
  refine ⟨bad_even (by have := shift_mod n (i+1);change m % 8 = 1;omega),
    rough_order ht hm' hu ?_,?_⟩
  · intro p hp hp'
    apply outside hb hz hp'
    rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
  · intro h
    apply (pair_or_rep hm hb hz hs).resolve_left
    rintro ⟨p,q,hp,_,_,_,_,hd⟩
    have hd' : (p:ℤ) ∣ (m:ℤ) := he ▸ dvd_trans (dvd_mul_right _ _) hd
    exact (bad_pos hm' hp (by exact_mod_cast hd')).ne' h

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (badOrder badCount)
lemma bad_add {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    badCount (a*b) = badCount a + badCount b := by
  have he : (a*b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  have he' (x : ℕ) (s : Finset ℕ) (hs : x.primeFactors ⊆ s) :
      badCount x = ∑ p ∈ s,badOrder x p := by
    apply sum_subset hs
    intro p _ hp
    have hz : x.factorization p = 0 := by
      by_contra h
      exact hp (by rw [←Nat.support_factorization];exact Finsupp.mem_support_iff.mpr h)
    simp [badOrder,hz]
  rw [he' a _ (show a.primeFactors ⊆ (a*b).primeFactors by rw [he];exact subset_union_left),
    he' b _ (show b.primeFactors ⊆ (a*b).primeFactors by rw [he];exact subset_union_right),
    ←sum_add_distrib,badCount]
  refine sum_congr rfl fun p hp => ?_
  simp only [badOrder,Nat.factorization_mul ha hb,Finsupp.add_apply]
  split <;> simp

open scoped Classical in
def twist (B j m : ℕ) : ℂ := if ∀ p ∈ small B, ¬p ∣ m then (zeta^badCount m)^j else 0

lemma twist_mul (B j : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    twist B j (a*b) = twist B j a * twist B j b := by
  classical
  have he : (∀ p ∈ small B, ¬p ∣ a*b) ↔ (∀ p ∈ small B, ¬p ∣ a) ∧
      (∀ p ∈ small B, ¬p ∣ b) := by
    constructor
    · intro h
      exact ⟨fun p hp hd => h _ hp (dvd_mul_of_dvd_left hd _),
        fun p hp hd => h _ hp (dvd_mul_of_dvd_right hd _)⟩
    · rintro ⟨h₁,h₂⟩ p hp hd
      exact ((small_spec.mp hp).2.1.1.dvd_mul.mp hd).elim (h₁ p hp) (h₂ p hp)
  simp only [twist,he,bad_add ha hb,pow_add,mul_pow]
  split_ifs <;> simp_all

lemma twist_unit (B j : ℕ) : twist B j 1 = 1 := by
  have h : ∀ p ∈ small B, ¬ p ∣ 1 :=
    fun p hp => (small_spec.mp hp).2.1.1.not_dvd_one
  rw [twist,if_pos h];simp [badCount]

lemma twist_bound (B j m : ℕ) : ‖twist B j m‖ ≤ 1 := by
  unfold twist
  split <;> simp [norm_pow,zeta_root.norm'_eq_one (by decide)]

def oscillation (n t a j : ℕ) : ℝ :=
  ∑ i ∈ (range (extent t)).filter (fun i => i ≡ a [MOD 5]),
    (twist (t^92) j (shift n (i+1)).toNat).re

lemma oscillation_eq {n t : ℕ} (hn : range_for n t) (a j : ℕ) :
    oscillation n t a j = ∑ i ∈ rough n t a,wave (countAt n i) j := by
  classical
  have h : rough n t a =
      ((range (extent t)).filter (fun i => i ≡ a [MOD 5])).filter (Avoids n (small (t^92))) := by
    ext i
    simp only [rough,mem_survivors,mem_filter,mem_range,and_assoc]
  rw [oscillation,h];conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  have hm := positive_window hn.1 (mem_range.mp (mem_filter.mp hi).1)
  have he : (∀ p ∈ small (t^92), ¬ p ∣ (shift n (i+1)).toNat) ↔
      Avoids n (small (t^92)) i := by
    simp only [Avoids,←Int.natCast_dvd_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ shift n (i+1))]
  simp only [twist,he]
  split <;> simp [wave,countAt]


def clearOn (n t a : ℕ) := (rough n t a).filter (fun i => countAt n i = 0)

lemma projection {n t a : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a) :
    ((rough n t a).card:ℝ) + 2*oscillation n t a 1 + 2*oscillation n t a 2 +
      2*oscillation n t a 3 + 2*oscillation n t a 4 + oscillation n t a 5 =
      ↑(clearOn n t a).card * 10 := by
  have h := sum_congr (s₁ := rough n t a) rfl fun i hi =>
    fold_wave (at_rough ht hn ha hi).1 (at_rough ht hn ha hi).2.1
  simp only [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  simp only [oscillation_eq hn,clearOn]
  exact h

lemma two_clear {n t a : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a)
    (hc : 1 < (clearOn n t a).card) : DoubleRep n := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hc
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨u,hu,eu⟩ := (at_rough ht hn ha hi).2.2 hi'
  obtain ⟨v,hv,ev⟩ := (at_rough ht hn ha hj).2.2 hj'
  exact ⟨u,v,hu,hv,by intro he;rw [he,ev] at eu;omega⟩


theorem strong_bias {n t a : ℕ} (ht : 1 < t) (hn : range_for n t) (ha : nonsquare n a)
    (hf : ¬DoubleRep n) :
    ∃ j ∈ Icc 1 5, 9*oscillation n t a j ≤ 10 - ((rough n t a).card:ℝ) := by
  have hc : (clearOn n t a).card ≤ 1 := le_of_not_gt (fun h => hf (two_clear ht hn ha h))
  have hc' : ((clearOn n t a).card:ℝ) ≤ 1 := by exact_mod_cast hc
  by_contra! h
  linarith only [projection ht hn ha,hc',h 1 (by decide),h 2 (by decide),
    h 3 (by decide),h 4 (by decide),h 5 (by decide)]

theorem five_frequencies : ∀ᶠ n : ℕ in atTop, ¬DoubleRep n →
    ∃ t ≥ 200000, range_for n t ∧ ∃ a : ℕ, nonsquare n a ∧
    ∃ j ∈ Icc 1 5, oscillation n t a j ≤ -((rough n t a).card:ℝ)/10 ∧
      (t:ℝ)^455 / 100 ≤ (rough n t a).card := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (rough_bound.and (eventually_ge_atTop 200000))
  filter_upwards [covering k] with n hn
  intro hf
  obtain ⟨t,ht,hr⟩ := hn
  obtain ⟨a,ha⟩ := choose_progression n
  obtain ⟨hs,ht'⟩ := hk t ht
  obtain ⟨j,hj,hb⟩ := strong_bias (by omega) hr (show nonsquare n a from ha) hf
  have hl : (200000:ℝ) ≤ (t:ℝ)^455 := by
    exact_mod_cast ht'.trans (Nat.le_self_pow (by decide) t)
  exact ⟨t,ht',hr,a,ha,j,hj,by linarith [hs n a],hs n a⟩


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma half_factorial {s : Finset ℕ} {B : ℕ} (hB : 7 ≤ B)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ B) :
    (∑ p ∈ s, log p / p) ≤ (3/2)*log (↑(2*B:ℕ):ℝ) := by
  have hb : (0:ℝ) < ↑(2*B:ℕ) := by positivity
  have hle := (Nat.le_of_dvd (Nat.factorial_pos (2*B))
    (prod_dvd_factorial (2*B) (s := s) (fun p h => (hs p h).1))).trans
      (Nat.factorial_le_pow (2*B))
  have he : (∏ p ∈ s, (p:ℝ)^(2*B/p)) ≤ (↑(2*B:ℕ):ℝ)^(2*B) := by exact_mod_cast hle
  have hpos (p : ℕ) (h : p ∈ s) : 0 < (p:ℝ)^(2*B/p) := by
    have := (hs p h).1.pos
    positivity
  have hh := Real.log_le_log (prod_pos hpos) he
  rw [Real.log_prod (fun p h => (hpos p h).ne'),Real.log_pow] at hh
  apply le_of_mul_le_mul_left _ hb
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ s, (3/2)*log ((p:ℝ)^(2*B/p)) := by
      refine sum_le_sum fun p h => ?_
      obtain ⟨hp,hpB⟩ := hs p h
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hp0 : (0:ℝ) < p := by linarith
      have hl : 2*(2*B) ≤ 3*(2*B/p)*p := by
        have h1 := Nat.mod_lt (2*B) hp.pos
        have h2 := Nat.div_add_mod (2*B) p
        have h3 : 2 ≤ 2*B/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
        nlinarith
      have hl' : (↑(2*B:ℕ):ℝ) / p ≤ 3/2*(↑(2*B/p:ℕ):ℝ) := by
        rw [div_le_iff₀ hp0]
        have hh : (2:ℝ)*↑(2*B:ℕ) ≤ 3*↑(2*B/p:ℕ)*p := by exact_mod_cast hl
        linarith
      rw [Real.log_pow]
      convert mul_le_mul_of_nonneg_right hl' (Real.log_nonneg hp') using 1 <;> ring
    _ ≤ _ := by rw [←mul_sum];linarith

def sizeW (B : ℕ) (s : Finset ℕ) := log B + ∑ p ∈ s, log p/p

lemma size_bound {B : ℕ} {s : Finset ℕ} (hw : Window B s) :
    log B ≤ sizeW B s ∧ sizeW B s ≤ (13/5)*log B := by
  have hb := hw.1
  have hn (p : ℕ) (hp : p ≤ 5) : p ∉ s := fun h => by have := (hw.2 p h).2.1;omega
  have hx := half_factorial (s:=insert 2 (insert 3 (insert 5 s))) hb (by
    intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|hp
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · exact ⟨by decide,by omega⟩
    · exact ⟨(hw.2 p hp).1,(hw.2 p hp).2.2⟩)
  rw [sum_insert (by simp [hn 2 (by decide)]),sum_insert (by simp [hn 3 (by decide)]),
    sum_insert (hn 5 le_rfl),Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hx
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)
  have hl' := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (by norm_num : (2:ℝ)^2 ≤ 5)
  have hl'' := Real.log_le_log (by norm_num : (0:ℝ) < 2^8)
    (show (2:ℝ)^8 ≤ (B:ℝ)^3 by
      exact_mod_cast (show 2^8 ≤ B^3 from le_trans (by decide) (Nat.pow_le_pow_left hb 3)))
  rw [Real.log_pow] at hl'
  rw [Real.log_pow,Real.log_pow] at hl''
  push_cast at hx hl' hl''
  unfold sizeW
  exact ⟨by have h := (weight_bounds hw).1;unfold weight at h;linarith,by linarith⟩


lemma size_step {B p : ℕ} {s : Finset ℕ} (hw : Window B (insert p s))
    (hs : Window p s) (hne : p ∉ s) :
    sizeW p s * (1+5/(13*(p:ℝ))) ≤ sizeW B (insert p s) := by
  have hp := hs.1
  have hp' : (0:ℝ) < p := by positivity
  have h := Real.log_le_log hp' (show (p:ℝ) ≤ B by
    exact_mod_cast (hw.2 p (mem_insert_self ..)).2.2)
  have he : sizeW p s * (5/(13*(p:ℝ))) ≤ log p/p := by
    field_simp
    linarith [(size_bound hs).2]
  rw [mul_add,mul_one]
  unfold sizeW at *
  rw [sum_insert hne]
  linarith

def rel (W L : ℝ) : ℝ := 4*(44*W/L)^44
lemma rel_nn (W L : ℝ) : 0 ≤ rel W L := by unfold rel;positivity
lemma rel_base {W N : ℝ} (hw : 1 ≤ W) (hn : 1 ≤ N) :
    1 ≤ N * rel W (1+log N) := by
  have hn0 : 0 < N := by linarith
  have hl := log_nonneg hn
  have hl' : 0 < 1 + log N := by linarith
  let t := N^((↑(44:ℕ):ℝ)⁻¹)
  have ht := Real.rpow_inv_natCast_pow hn0.le (by decide : (44:ℕ) ≠ 0)
  have ht' : 0 < t := Real.rpow_pos_of_pos hn0 _
  have hle := Real.log_le_sub_one_of_pos ht'
  have htlog : log t = (1/44)*log N := by unfold t; rw [Real.log_rpow hn0]; norm_num
  rw [htlog] at hle
  have h : 1 ≤ t * (44*W/(1+log N)) := by
    rw [←mul_div_assoc,le_div_iff₀ hl']
    nlinarith
  have h1 := one_le_pow₀ h (n := 44)
  rw [mul_pow,show t^44=N from ht] at h1
  unfold rel
  linarith

lemma rel_shift {w L d : ℝ} (hd : 0 ≤ d) (hL : 44*d < L) :
    rel w (L-d) ≤ 3*rel w L := by
  have hL0 : 0 < L := by linarith
  have hld : 0 < L-d := by linarith
  have h1 := pow_le_pow_left₀ hL0.le (show L ≤ 44/43*(L-d) by linarith) 44
  rw [mul_pow] at h1
  have hh : L^44 ≤ 3*(L-d)^44 := h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [rel,rel,div_pow,div_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(44*w)^44) using 1 <;> ring

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma rel_grow {w W p L : ℝ} (hw : 0 ≤ w) (hp : 7 ≤ p) (hL : 0 < L)
    (h : w*(1+5/(13*p)) ≤ W) :
    (1+21/(5*p))^4 * rel w L ≤ rel W L := by
  have hp0 : 0 < p := by linarith
  have hb : (1+21/(5*p))^4 ≤ (1+5/(13*p))^44 := by
    have h1 := one_add_mul_le_pow (a := 5/(13*p)) (by
      have : (0:ℝ) < 5/(13*p) := by positivity
      linarith) 11
    rw [show 44 = 11*4 by decide,pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ h1
    push_cast;field_simp;linarith
  calc
    _ ≤ (1+5/(13*p))^44*rel w L := mul_le_mul_of_nonneg_right hb (rel_nn ..)
    _ = 4*((1+5/(13*p))*(44*w/L))^44 := by unfold rel;rw [mul_pow,mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply pow_le_pow_left₀ (by positivity)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hL.le

lemma rel_rational {p : ℝ} (hp : 7 ≤ p) :
    1+12/p ≤ (1-4/p)*(1+21/(5*p))^4 := by
  have hp0 : 0 < p := by linarith
  field_simp
  apply sub_nonneg.mp
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hp
  ring_nf
  positivity

lemma rel_factor {p t f F : ℝ} (hp : 7 ≤ p) (ht : 0 ≤ t) (htp : t*p ≤ 4)
    (hf : 0 ≤ f) (hF : (1+21/(5*p))^4*f ≤ F) :
    (1+3*t)*f ≤ (1-t)*F ∧ (4 ≤ F → 1+f ≤ (1-t)*(1+F)) := by
  have ht7 : 7*t ≤ 4 := by nlinarith
  have ht1 : 0 < 1-t := by linarith
  have hp0 : 0 < p := by linarith
  have ht' : t ≤ 4/p := (le_div_iff₀ hp0).mpr htp
  have h : 1+3*t ≤ (1-t)*(1+21/(5*p))^4 := by
    apply le_trans _ ((rel_rational hp).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left ht' _) (by positivity)))
    field_simp;linarith
  have h1 := (mul_le_mul_of_nonneg_right h hf).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hF ht1.le :
      (1-t)*(1+21/(5*p))^4*f ≤ (1-t)*F)
  refine ⟨h1,fun h4 => ?_⟩
  by_cases hh : 1 ≤ 3*f
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h4 ht1.le]

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

theorem direct_sieve (n X : ℕ) (s : Finset ℕ) (B : ℕ) (hw : Window B s)
    (M a : ℕ) (hM : 0 < M) (hX : M ≤ X) (hc : ∀ p ∈ s, M.Coprime p) :
    |((survivors n X s M a).card : ℝ) - (X:ℝ)/M * density n s| ≤
      (X:ℝ)/M * density n s * rel (sizeW B s) (1+log ((X:ℝ)/M)) := by
  have hn : 1 ≤ (X:ℝ)/M := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<M),one_mul]
    exact_mod_cast hX
  induction s using Finset.induction_on_max generalizing B M a with
  | empty =>
    have hh : 1 ≤ sizeW B ∅ := by linarith [(size_bound hw).1,log_large hw.1]
    rw [show density n ∅ = 1 by simp [density],mul_one]
    exact (empty_estimate n X M a hM).trans (rel_base hh hn)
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
    let W := sizeW B (insert p s)
    let w := sizeW p s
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
    have hw0 : 0 ≤ w := by unfold w; linarith [(size_bound hs).1,log_large hp7]
    have hrel := rel_grow hw0 h7 hl (size_step hw hs hne)
    have hfac := rel_factor h7 ht htp (rel_nn ..) hrel
    have hmain : (X:ℝ)/M * density n (insert p s) = T*(1-t) := by
      unfold T t N density
      rw [prod_insert hne]
      ring
    rw [hmain]
    have hprev := ih p hs M a hM hX hcc hn
    by_cases hshort : L ≤ 44*W
    · have hF : 4 ≤ rel W L := by
        have h1 : 1 ≤ 44*W/L := (le_div_iff₀ hl).mpr (by linarith)
        exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1)
      apply step_short (by positivity) _ hT ht1 hF hprev (hfac.2 hF)
      apply Nat.cast_le.mpr
      have := survivor_partition hco hp.pos n X a s
      omega
    · have hlarge : 44*log p < L := by
        have hb := Real.log_le_log hp0 (show (p:ℝ) ≤ B by exact_mod_cast hpb)
        dsimp [W] at hshort
        linarith [(size_bound hw).1]
      have hxl : M*p ≤ X := by
        have hpN : (p:ℝ) ≤ N := by
          apply (Real.log_le_log_iff hp0 hn0).mp
          dsimp [L] at hlarge
          linarith [log_large hp7]
        unfold N at hpN
        rw [le_div_iff₀ (by positivity : (0:ℝ)<M),mul_comm] at hpN
        exact_mod_cast hpN
      let g := fun j => ((survivors n X s (M*p) (Nat.chineseRemainder hco a j).val).card : ℝ)
      refine Sift.shrink_long (rootsAt n p) g hT hprev ?_ ?_ hfac.1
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
          (rel_shift (by linarith [log_large hp7]) hlarge) (div_nonneg hT hp0.le))
      · unfold g; exact_mod_cast survivor_partition hco hp.pos n X a s




lemma direct_small {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^125 ≤ N) : rel (sizeW B s) (1+log N) ≤ 1/2 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^125) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have he : 44*sizeW B s/(1+log N) ≤ 23/25 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(size_bound hw).2])
  have hw0 : 0 ≤ sizeW B s := by linarith [(size_bound hw).1]
  have hn : 0 < 1+log N := by linarith
  unfold rel
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 44)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

lemma direct_lower (n a : ℕ) {B X : ℕ} (hb : 7 ≤ B) (hX : 5*B^125 ≤ X) :
    (X:ℝ) / (10*(4*log B)^40) ≤ (survivors n X (small B) 5 a).card := by
  have hw := window_small hb
  have hc : ∀ p ∈ small B, Nat.Coprime 5 p := by
    intro p hp
    obtain ⟨_,h,h5⟩ := small_spec.mp hp
    exact (Nat.coprime_primes (by decide) h.1).mpr h5.ne
  have hX5 : 5 ≤ X := le_trans (by
    exact le_mul_of_one_le_right (by decide) (one_le_pow₀ (by omega))) hX
  have h := direct_sieve n X (small B) B hw 5 a (by decide) hX5 hc
  norm_num only [Nat.cast_ofNat] at h
  have hd := density_pos (small_admissible B) n
  have he := direct_small hw (N := (X:ℝ)/5) (by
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



end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def track (n H B a : ℕ) := survivors n (5*H) (small B) 5 a

lemma track_empty {B : ℕ} (hb : B < 7) (n H a : ℕ) :
    (track n H B a).card = H := by
  have he : small B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp,⟨_,hi⟩,h5⟩ := small_spec.mp hp
    omega
  have h : track n H B a = (range (5*H)).filter (fun i => i ≡ a [MOD 5]) := by
    ext i;simp [track,he,mem_survivors,Avoids]
  rw [h,progression_card _ _ _ (by decide)]
  simp

lemma track_full {B H : ℕ} (hb : 7 ≤ B) (hH : B^125 ≤ H) (n a : ℕ) :
    512 ≤ (track n H B a).card := by
  have ht := direct_lower n a hb (Nat.mul_le_mul_left 5 hH)
  have hw : 0 < log B := by linarith [log_large hb]
  have he : 4*log B ≤ (B:ℝ)^2 := by
    have h : (7:ℝ) ≤ B := by exact_mod_cast hb
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (B:ℝ))]
  have h2 : (1024:ℝ)*(4*log B)^40 ≤ H := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 40)
      (by norm_num : (0:ℝ) ≤ 1024)).trans
    have hx : 1024 ≤ B^45 := le_trans (by decide) (Nat.pow_le_pow_left hb 45)

    rw [←pow_mul]
    have hh : 1024*B^80 ≤ H := by
      apply (Nat.mul_le_mul_right _ hx).trans
      rw [←pow_add]
      exact hH
    exact_mod_cast hh
  have h3 : (512:ℝ) ≤ (track n H B a).card := by
    apply le_trans _ ht
    rw [le_div_iff₀ (by positivity)]
    push_cast
    linarith
  exact_mod_cast h3

def fits (n H B : ℕ) : Prop :=
  18 ≤ H ∧ (5*H)^4 < n ∧ n ≤ (5*(H+1))^4 ∧ B^125 ≤ H ∧ H < (B+1)^125

lemma set_size {n : ℕ} (hn : 67108864 ≤ n) : ∃ H B, fits n H B := by
  obtain ⟨H,hH,hH'⟩ := pick_level (fun u => (5*u)^4) (n-1) (by simp)
    ⟨n,lt_of_lt_of_le (by omega : n-1 < 5*n) (Nat.le_self_pow (by decide) _)⟩
  change (5*H)^4 ≤ n-1 at hH
  change n-1 < (5*(H+1))^4 at hH'
  have hl : 18 ≤ H := by
    by_contra! hh
    have : (5*(H+1))^4 ≤ (5*18)^4 := by gcongr;omega
    norm_num at this;omega
  obtain ⟨B,hB,hB'⟩ := pick_level (fun u => u^125) H (by simp)
    ⟨H+1,lt_of_lt_of_le (by omega : H < H+1) (Nat.le_self_pow (by decide) _)⟩
  exact ⟨H,B,hl,by omega,by omega,hB,hB'⟩


lemma fits_cap {n H B : ℕ} (h : fits n H B) :
    8*n+1 < (max 7 (B+1))^512 := by
  let z := max 7 (B+1)
  have hz : 7 ≤ z := le_max_left ..
  have hu : 8*n+1 ≤ 5001*(H+1)^4 := by
    have h := h.2.2.1
    rw [mul_pow] at h
    have h1 : 0 < (H+1)^4 := by positivity
    norm_num at h
    omega
  have h2 : H+1 ≤ z^125 := h.2.2.2.2.trans_le (Nat.pow_le_pow_left (le_max_right ..) _)
  apply lt_of_le_of_lt (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4)))
  rw [←pow_mul,show 512 = 12+125*4 by decide,pow_add]
  exact Nat.mul_lt_mul_of_pos_right
    (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hz 12)) (by positivity)

lemma fits_short {n H B : ℕ} (h : fits n H B) (hl : H < 512) :
    8*n+1 < (max 7 (B+1))^32 := by
  have hu := h.2.2.1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 hl) 4)
  have hm := Nat.pow_le_pow_left (le_max_left 7 (B+1)) 32
  apply lt_of_lt_of_le _ hm
  norm_num at hu ⊢
  omega

open Sift (badCount badOrder bad_even)
lemma inert_mass {m b : ℕ} (hm : 0 < m)
    (h : ∀ p ∈ m.primeFactors, Inert p → b ≤ p) : b^badCount m ≤ m := by
  calc
    _ = ∏ p ∈ m.primeFactors, b^badOrder m p := by rw [badCount,prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ m.primeFactors, p^m.factorization p := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp' := (Nat.mem_primeFactors.mp hp).1
      unfold badOrder
      split
      · rename_i he
        exact Nat.pow_le_pow_left (h p hp ⟨hp',by unfold chi at he;split_ifs at he;omega⟩) _
      · rw [pow_zero]
        exact pow_pos hp'.pos _
    _ = m := Nat.prod_factorization_pow_eq_self hm.ne'

open OMA.S_oeis_a270706
lemma track_value {n H B a i k : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hu : 8*n+1 < (max 7 (B+1))^k) (hi : i ∈ track n H B a) :
    Even (countAt n i) ∧ countAt n i < k ∧
      (countAt n i = 0 → ∃ v, Represents n v ∧ v.1 = i+1) := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  obtain ⟨hz,hs⟩ := ha i hr
  let m := (shift n (i+1)).toNat
  have hm := positive_window hn.2.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have hx' : m ≤ 8*n+1 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  refine ⟨bad_even (by have := shift_mod n (i+1);change m % 8 = 1;omega),?_,?_⟩
  · have hp : (max 7 (B+1))^badCount m ≤ m := by
      apply inert_mass hm'
      intro p hp hp'
      have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
      have h5 : p ≠ 5 := by
        intro e;rw [e] at hd;exact hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
      exact max_le (by have := hp'.2;omega) (outside hb hz hp' hd)
    exact lt_of_not_ge (fun h => (hx'.trans_lt hu).not_ge
      ((Nat.pow_le_pow_right (by omega : 0 < max 7 (B+1)) h).trans hp))
  · intro h
    apply (pair_or_rep hm hb hz hs).resolve_left
    rintro ⟨p,q,hp,_,_,_,_,hd⟩
    have hd' : (p:ℤ) ∣ (m:ℤ) := he ▸ dvd_trans (dvd_mul_right _ _) hd
    exact (bad_pos hm' hp (by exact_mod_cast hd')).ne' h

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def root512 : ℂ := Complex.exp (2 * Real.pi * Complex.I / ↑(512:ℕ))
lemma root512_primitive : IsPrimitiveRoot root512 512 := Complex.isPrimitiveRoot_exp _ (by decide)
def tone (m j : ℕ) : ℝ := ((root512^m)^j).re

lemma tone_filter {m k d : ℕ} (hm : Even m) (hl : m < 2*k) (hd : 2*k*d = 512) :
    ∑ j ∈ range k, tone m (d*j) = if m = 0 then (k:ℝ) else 0 := by
  by_cases h : m = 0
  · simp [h,tone]
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e] at hd;omega
  have hm0 : 0 < m*d := Nat.mul_pos (by omega) hd0
  have hml : m*d < 512 := hd ▸ Nat.mul_lt_mul_of_pos_right hl hd0
  let w := root512^(m*d)
  have hw : w^k = 1 := by
    rw [show w = root512^(m*d) from rfl,←pow_mul,root512_primitive.pow_eq_one_iff_dvd]
    obtain ⟨t,ht⟩ := hm
    exact ⟨t,by rw [ht,←hd];ring⟩
  have hne : w ≠ 1 := by
    unfold w
    rw [Ne,root512_primitive.pow_eq_one_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt hm0 hml
  have h2 := geom_sum_mul w k
  rw [hw,sub_self] at h2
  have h3 := congrArg Complex.re ((mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hne))
  rw [Complex.re_sum,Complex.zero_re] at h3
  rw [if_neg h,←h3]
  refine sum_congr rfl fun j _ => ?_
  simp only [tone,w,pow_mul]

def signal (n H B a j : ℕ) : ℝ :=
  ∑ i ∈ track n H B a,tone (countAt n i) j

def free (n H B a : ℕ) := (track n H B a).filter fun i => countAt n i = 0

lemma signal_total {n H B a k d : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hu : 8*n+1 < (max 7 (B+1))^(2*k)) (hd : 2*k*d = 512) :
    ∑ j ∈ range k, signal n H B a (d*j) = ((free n H B a).card:ℝ)*k := by
  unfold signal
  rw [sum_comm]
  have h := sum_congr (s₁ := track n H B a) rfl fun i hi =>
    tone_filter (track_value hn ha hu hi).1 (track_value hn ha hu hi).2.1 hd
  rw [h,←sum_filter,sum_const,nsmul_eq_mul]
  rfl

lemma free_few {n H B a : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hf : ¬DoubleRep n) : (free n H B a).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨u,hu,eu⟩ := (track_value hn ha (fits_cap hn) hi).2.2 hi'
  obtain ⟨v,hv,ev⟩ := (track_value hn ha (fits_cap hn) hj).2.2 hj'
  have e : u = v := by by_contra ne;exact hf ⟨u,v,hu,hv,ne⟩
  rw [e,ev] at eu
  omega


lemma signal_fold {n H B a j : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hj : j ≤ 256) : signal n H B a (256-j) = signal n H B a j := by
  refine sum_congr rfl fun i hi => ?_
  have hm := (track_value hn ha (fits_cap hn) hi).1
  let z := root512^(countAt n i)
  have hw : z^256 = 1 := by
    unfold z
    rw [←pow_mul,root512_primitive.pow_eq_one_iff_dvd]
    obtain ⟨u,hu⟩ := hm
    omega
  have h1 : z^j * z^(256-j) = 1 := by rw [←pow_add,Nat.add_sub_of_le hj,hw]
  have h2 : ‖z^j‖ = 1 := by simp [z,norm_pow,root512_primitive.norm'_eq_one (by decide)]
  change (z^(256-j)).re = (z^j).re
  rw [←inv_eq_of_mul_eq_one_right h1,Complex.inv_re,Complex.normSq_eq_norm_sq,h2,one_pow,div_one]

lemma signal_min {n H B a k d : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hu : 8*n+1 < (max 7 (B+1))^(2*k)) (hd : 2*k*d = 512) (hk : 1 < k)
    (hf : ¬DoubleRep n)
    (hl : ((k:ℝ)-1)*(track n H B a).card ≤ 512*(((track n H B a).card:ℝ)-k)) :
    ∃ j ∈ Icc 1 128, 512*signal n H B a j ≤ -((track n H B a).card:ℝ) := by
  by_contra! h
  have h0 : 0 < d := Nat.pos_of_ne_zero fun e => by rw [e] at hd;omega
  let s := (range k).erase 0
  have hc : s.card = k-1 := by unfold s;rw [card_erase_of_mem
    (mem_range.mpr (by omega : 0 < k)),card_range]
  have he : s.Nonempty := ⟨1,mem_erase.mpr ⟨by decide,mem_range.mpr hk⟩⟩
  have h' (j : ℕ) (hj : j ∈ s) :
      -((track n H B a).card:ℝ) < 512*signal n H B a (d*j) := by
    obtain ⟨hj,hj'⟩ := mem_erase.mp hj
    have h1 : 0 < d*j := Nat.mul_pos h0 (by omega)
    have h2 := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj') h0
    rw [mul_comm d k] at h2
    rw [mul_assoc] at hd
    by_cases hle : d*j ≤ 128
    · exact h _ (mem_Icc.mpr ⟨h1,hle⟩)
    · rw [←signal_fold hn ha (show d*j ≤ 256 by omega)]
      exact h _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have hs := sum_lt_sum_of_nonempty he h'
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,←mul_sum] at hs
  have hz : signal n H B a (d*0) = (track n H B a).card := by simp [signal,tone]
  have heq : (∑ j ∈ s, signal n H B a (d*j)) + 0 = (free n H B a).card*(k:ℝ) -
      (track n H B a).card := by
    rw [add_zero,eq_sub_iff_add_eq,←signal_total hn ha hu hd,←hz]
    exact sum_erase_add _ _ (mem_range.mpr (by omega : 0 < k))
  have hf' : ((free n H B a).card:ℝ) ≤ 1 := by exact_mod_cast free_few hn ha hf
  linarith only [hs,heq,hl,mul_le_mul_of_nonneg_right hf' (Nat.cast_nonneg (α:=ℝ) k)]


theorem explicit_bias {n H B a : ℕ} (hn : fits n H B) (ha : nonsquare n a)
    (hf : ¬DoubleRep n) :
    ∃ j ∈ Icc 1 128, 512*signal n H B a j ≤ -((track n H B a).card:ℝ) := by
  by_cases hh : H < 512
  · have hl : B < 7 := by
      have h := (Nat.le_self_pow (by decide : 125 ≠ 0) B).trans hn.2.2.2.1
      by_contra! h'
      have hu := (Nat.pow_le_pow_left h' 125).trans hn.2.2.2.1
      have : 512 ≤ 7^125 := by decide
      omega
    apply signal_min (k:=16) (d:=16) hn ha (fits_short hn hh) (by decide) (by decide) hf
    rw [track_empty hl]
    have he : (18:ℝ) ≤ H := by exact_mod_cast hn.1
    push_cast;linarith
  · have hc : 512 ≤ (track n H B a).card := by
      rcases lt_or_ge B 7 with h|h
      · rw [track_empty h];omega
      · exact track_full h hn.2.2.2.1 n a
    have hc' : (512:ℝ) ≤ (track n H B a).card := by exact_mod_cast hc
    apply signal_min (k:=256) (d:=1) hn ha (fits_cap hn) (by decide) (by decide) hf
    push_cast;linarith

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open Sift (badCount bad_even)
open OMA.S_oeis_a270706

def signed (n H B : ℕ) : Finset ℤ := by
  classical
  exact (Icc (-(5*H:ℤ)) (5*H:ℤ)).filter (fun x => x ≠ 0 ∧ ¬ (5:ℤ) ∣ shift n x ∧
    ∀ p ∈ small B, ¬(p:ℤ) ∣ shift n x)

lemma signed_info {n H B : ℕ} {x : ℤ} (h : fits n H B) (hx : x ∈ signed n H B) :
    x ≠ 0 ∧ 1 < shift n x ∧ Even (badCount (shift n x).toNat) := by
  classical
  obtain ⟨hx',hx,_,_⟩ := mem_filter.mp hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hx'
  have h1 : x^2 ≤ (5*(H:ℤ))^2 := by nlinarith
  have h2 : x^4 < n := by
    have h0 : (5*(H:ℤ))^4 < n := by exact_mod_cast h.2.1
    nlinarith [pow_le_pow_left₀ (sq_nonneg x) h1 2]
  have h3 : x^3 ≤ x^4 := by
    rcases lt_or_ge x 0 with he|he
    · have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) he.le
      nlinarith [sq_nonneg (x^2)]
    · nlinarith [mul_nonneg (show 0 ≤ x^3 by positivity) (by omega : 0 ≤ x-1)]
  have hm : 1 < shift n x := by unfold shift;nlinarith
  exact ⟨hx,hm,bad_even (by have := shift_mod n x;omega)⟩

lemma contains_track {n H B a : ℕ} (ha : nonsquare n a) :
    (track n H B a).card ≤ (signed n H B).card := by
  classical
  apply card_le_card_of_injOn (fun i : ℕ => (i:ℤ)+1)
  · intro i hi
    obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,by dsimp;omega,
      fun h => (ha i hr).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h),hb⟩
  · intro i _ j _ h;dsimp at h;omega

lemma signed_min {n H B : ℕ} (h : fits n H B) : 18 ≤ (signed n H B).card := by
  obtain ⟨a,ha⟩ := choose_progression n
  apply le_trans _ (contains_track (H:=H) (B:=B) (show nonsquare n a from ha))
  rcases lt_or_ge B 7 with h'|h'
  · rw [track_empty h'];exact h.1
  · exact le_trans (by decide) (track_full h' h.2.2.2.1 n a)

def splitsOnly (n H B : ℕ) : Finset ℤ :=
  (signed n H B).filter (fun x => badCount (shift n x).toNat = 0)

lemma clear_rep {n H B : ℕ} {x : ℤ} (hn : fits n H B) (hx : x ∈ splitsOnly n H B) :
    ∃ v, Represents n v ∧ v.1 = x := by
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx0,hm,_⟩ := signed_info hn hx
  apply represents_of_survives
  refine ⟨hx0,hm,fun p hp hd _ => ?_⟩
  by_contra he
  have hs : (shift n x).toNat % 8 = 1 := by have := shift_mod n x;omega
  exact (bad_pos (by omega) (inert_of_dvd hs hp hd he) hd).ne' hb

lemma signed_few {n H B : ℕ} (h : fits n H B) (hf : ¬DoubleRep n) :
    (splitsOnly n H B).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨u,hu,eu⟩ := clear_rep h hi
  obtain ⟨v,hv,ev⟩ := clear_rep h hj
  have e : u = v := by by_contra ne;exact hf ⟨u,v,hu,hv,ne⟩
  exact eu.symm.trans (e ▸ ev : u.1 = j)


def damp (n H B : ℕ) (r : ℝ) :=
    ∑ x ∈ signed n H B, (-r)^(badCount (shift n x).toNat/2)

lemma damp_term {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {k : ℕ} (hk : Even k) :
    (-r)^(k/2) ≤ r^2 + if k=0 then 1-r^2 else 0 := by
  split
  · rename_i he;subst k;simp
  · rename_i he
    rw [add_zero]
    obtain ⟨l,hl⟩ := hk
    rw [show k/2=l by omega]
    by_cases h : l=1
    · rw [h,pow_one]; nlinarith
    · exact (le_abs_self _).trans (by rw [abs_pow,abs_neg,abs_of_nonneg hr]
                                      exact pow_le_pow_of_le_one hr hr' (by omega))

theorem damp_upper {n H B : ℕ} (h : fits n H B) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    damp n H B r ≤ ((signed n H B).card:ℝ)*r^2 + ((splitsOnly n H B).card:ℝ)*(1-r^2) := by
  have he := sum_le_sum (s:=signed n H B) fun x hx => damp_term hr hr' (signed_info h hx).2.2
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at he
  exact he

theorem damp_failure {n H B : ℕ} (h : fits n H B) (hf : ¬DoubleRep n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    damp n H B r ≤ 1 + (((signed n H B).card:ℝ)-1)*r^2 := by
  apply (damp_upper h hr hr').trans
  have hc : ((splitsOnly n H B).card:ℝ) ≤ 1 := by exact_mod_cast signed_few h hf
  linarith [mul_le_mul_of_nonneg_right hc (by nlinarith : 0 ≤ 1-r^2)]

theorem damp_sufficient
    (h : ∀ n : ℕ, 67108864 ≤ n → ∀ H B, fits n H B → ∃ r ∈ Set.Icc (0:ℝ) 1,
      1 + (((signed n H B).card:ℝ)-1)*r^2 < damp n H B r) :
    ((∀ n : ℕ, 0 < n → ∃ t : ℤ × ℤ × ℤ, Represents n t) ∧
     (∀ n : ℕ, (∃! t : ℤ × ℤ × ℤ, Represents n t) →
       n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108)) := by
  apply exact_tail26.mpr
  intro n hn
  obtain ⟨H,B,hf⟩ := set_size hn
  obtain ⟨r,hr,hh⟩ := h n hn H B hf
  apply (score_four n).mpr
  by_contra he
  exact hh.not_ge (damp_failure hf he hr.1 hr.2)


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def basket (B J : ℕ) := small J \ small B

lemma reciprocal_aux {z : ℕ} (hz : 7 ≤ z) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ z ≤ p) (k : ℕ) (hu : ∀ p ∈ s, p ≤ z^(2^k)) :
    (∑ p ∈ s, (1:ℝ)/p) - (∑ p ∈ s, log p/p) / log (↑(z^(2^k):ℕ):ℝ) ≤
      (k:ℝ)*(8/5) := by
  have aux (k : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s,p.Prime ∧ z ≤ p)
      (hu : ∀ p ∈ s, p ≤ z^(2^k)) :
      (∑ p ∈ s, log p/p) / log (↑(z^(2^k):ℕ):ℝ) ≤ 8/5 := by
    have h1 : 7 ≤ z^(2^k) := hz.trans (Nat.le_self_pow (by positivity) _)
    have hw : Window (z^(2^k)) s :=
      ⟨h1,fun p hp => ⟨(hs p hp).1,hz.trans (hs p hp).2,hu p hp⟩⟩
    rw [div_le_iff₀ (by linarith [log_large h1])]
    have := (size_bound hw).2
    unfold sizeW at this
    linarith
  have inc (b : ℕ) (hb : 7 ≤ b) (s : Finset ℕ) (h : ∀ p ∈ s,b ≤ p) :
      (∑ p ∈ s,(1:ℝ)/p) ≤ (∑ p ∈ s,log p/p)/log b := by
    rw [le_div_iff₀ (by linarith [log_large hb]),sum_mul]
    refine sum_le_sum fun p hp => ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h p hp))
      (by positivity)
  induction k generalizing s with
  | zero =>
    have h := aux 0 s hs hu
    have h' := inc z hz s (fun p hp => (hs p hp).2)
    norm_num at h h' ⊢
    linarith
  | succ k ih =>
    let b := z^(2^k)
    let u := s.filter (· ≤ b)
    let v := s.filter (fun p => ¬ p ≤ b)
    have h := ih (s:=u) (fun p hp => hs p (mem_filter.mp hp).1) (fun _ hp => (mem_filter.mp hp).2)
    have h' := inc b (hz.trans (Nat.le_self_pow (by positivity) _)) v
      (fun p hp => (lt_of_not_ge (mem_filter.mp hp).2).le)
    have he (f : ℕ → ℝ) : (∑ p ∈ u,f p) + (∑ p ∈ v,f p) = ∑ p ∈ s,f p :=
      sum_filter_add_sum_filter_not ..
    have hb : log (↑(z^(2^(k+1)):ℕ):ℝ) = 2*log (b:ℝ) := by
      rw [pow_succ 2, pow_mul,Nat.cast_pow,Real.log_pow]
      simp [b]
    have h1 := aux (k+1) s hs hu
    change (∑ p ∈ u,(1:ℝ)/p) - (∑ p ∈ u,log p/p)/log (b:ℝ) ≤ _ at h
    rw [hb] at h1 ⊢
    rw [←he (fun p => (1:ℝ)/p),←he (fun p => log p/p),add_div,mul_comm (2:ℝ),←div_div,←div_div]
    rw [←he (fun p => log p/p),add_div,mul_comm (2:ℝ),←div_div,←div_div] at h1
    push_cast;linarith


def floorP (B : ℕ) := max 7 (B+1)
def edge (B H : ℕ) := min ((floorP B)^128) (H/100)

lemma basket_bound (B H : ℕ) :
    (∑ p ∈ basket B (edge B H),(1:ℝ)/p) ≤ 64/5 := by
  let s := basket B (edge B H)
  have hz : 7 ≤ floorP B := le_max_left ..
  have hs : ∀ p ∈ s,p.Prime ∧ floorP B ≤ p := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨_,hi,h5⟩ := small_spec.mp h1
    have hh : B < p := lt_of_not_ge (fun h => h2 (small_spec.mpr ⟨h,hi,h5⟩))
    exact ⟨hi.1,max_le (by have := hi.2;omega) hh⟩
  have hu : ∀ p ∈ s,p ≤ (floorP B)^(2^7) :=
    fun _ h => (small_spec.mp (mem_sdiff.mp h).1).1.trans (min_le_left ..)
  have h := reciprocal_aux hz hs 7 hu
  have ht := hz.trans (Nat.le_self_pow (by positivity : (2:ℕ)^7 ≠ 0) _)
  have he := (size_bound (s:=s) ⟨ht,fun p hp => ⟨(hs p hp).1,hz.trans (hs p hp).2,hu p hp⟩⟩).2
  have hg : (∑ p ∈ s, log p/p) / log (↑((floorP B)^(2^7):ℕ):ℝ) ≤ 8/5 := by
    rw [div_le_iff₀ (by linarith [log_large ht])]
    unfold sizeW at he
    linarith
  change (∑ p ∈ s,(1:ℝ)/p) ≤ _
  push_cast at h hg;linarith

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

lemma direct_fine {N : ℝ} {B : ℕ} {s : Finset ℕ} (hw : Window B s)
    (h : (B:ℝ)^144 ≤ N) : rel (sizeW B s) (1+log N) ≤ 1/25 := by
  have hb := hw.1
  have hl := log_large hb
  have hlog := Real.log_le_log (by positivity : (0:ℝ)<(B:ℝ)^144) h
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have he : 44*sizeW B s/(1+log N) ≤ 4/5 :=
    (div_le_iff₀ (by linarith : (0:ℝ) < 1+log N)).mpr (by linarith [(size_bound hw).2])
  have hw0 : 0 ≤ sizeW B s := by linarith [(size_bound hw).1]
  have hn : 0 < 1+log N := by linarith
  unfold rel
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 44)
    (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)


lemma accurate_explicit {B X M : ℕ} (hm : 0 < M) (hx : 100*M ≤ X)
    (h : 7 ≤ B → M*B^144 ≤ X) (hc : ∀ p ∈ small B,M.Coprime p) (n a : ℕ) :
    |((survivors n X (small B) M a).card:ℝ) - (X:ℝ)/M * density n (small B)| ≤
      (X:ℝ)/M * density n (small B) * (1/25) := by
  by_cases hb : 7 ≤ B
  · apply (direct_sieve n X _ B (window_small hb) M a hm (by omega) hc).trans
    apply mul_le_mul_of_nonneg_left _ (mass_nn ..)
    apply direct_fine (window_small hb)
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h hb
  · have he : small B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,⟨_,hi⟩,h5⟩ := small_spec.mp hp
      omega
    rw [he,show density n ∅ = 1 by simp [density],mul_one]
    apply (empty_estimate n X M a hm).trans
    have hh : (100:ℝ) ≤ (X:ℝ)/M := by rw [le_div_iff₀ (by positivity)];exact_mod_cast hx
    linarith

lemma edge_size {B H : ℕ} (hb : 7 ≤ B) : edge B H ≤ B^144 := by
  have h1 : (B+1)^8 ≤ B^9 := by
    have h := Nat.pow_le_pow_left (by omega : 7*(B+1) ≤ 8*B) 8
    rw [mul_pow,mul_pow] at h
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 7^8)
    apply h.trans
    have hh : 8^8 ≤ 7^8*B := le_trans (by decide) (Nat.mul_le_mul_left _ hb)
    exact (Nat.mul_le_mul_right _ hh).trans_eq (by ring)
  apply (min_le_left ..).trans
  rw [floorP,max_eq_right (by omega)]
  have h := Nat.pow_le_pow_left h1 16
  rw [←pow_mul,←pow_mul] at h;exact h

def measure (n H B : ℕ) := (↑(5*H:ℕ):ℝ)/5 * density n (small B)
lemma measure_pos {H : ℕ} (ht : 100000 ≤ H) (n B : ℕ) : 0 < measure n H B :=
  mul_pos (by positivity) (density_pos (small_admissible _) _)

open Sift (share_coprime)
lemma per_prime {B H p : ℕ} (ht : 100000 ≤ H) (hs : B^288 ≤ H) (hp : p ∈ basket B (edge B H)) (n a : ℕ) :
    (((track n H B a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card:ℝ)
      ≤ (26/25)*measure n H B*4/p := by
  classical
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  obtain ⟨hp1,hpi,hp5⟩ := small_spec.mp h1
  have hp4 : B < p := lt_of_not_ge fun h => h2 (small_spec.mpr ⟨h,hpi,hp5⟩)
  have hp0 : 0 < p := hpi.1.pos
  have hco := (Nat.coprime_primes (by decide : Nat.Prime 5) hpi.1).mpr hp5.ne
  have hc : ∀ q ∈ small (B), (5*p).Coprime q := by
    intro q hq
    obtain ⟨hq1,hqi,_⟩ := small_spec.mp hq
    exact Nat.coprime_mul_iff_left.mpr ⟨share_coprime _ q hq,
      (Nat.coprime_primes hpi.1 hqi.1).mpr (by omega)⟩
  have hlen : 7 ≤ B → 5*p*B^144 ≤ 5*H := by
    intro hb
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_right _ (hp1.trans (edge_size hb))).trans
    rw [←pow_add];exact hs
  have hshort : 100*(5*p) ≤ 5*H := by
    have := hp1.trans (min_le_right ..)
    omega
  let r (j : ℕ) := survivors n (5*H) (small (B)) (5*p) (Nat.chineseRemainder hco a j).val
  have hr (j) : ((r j).card:ℝ) ≤ (26/25)*measure n H B/p := by
    have h := accurate_explicit (by positivity) hshort hlen hc n (Nat.chineseRemainder hco a j).val
    have h' : (↑(5*H:ℕ):ℝ)/(↑(5*p:ℕ):ℝ)*density n (small (B)) = measure n H B/p := by
      rw [measure,Nat.cast_mul]; norm_num;ring
    rw [h'] at h
    unfold r
    rw [mul_div_assoc]
    linarith [(abs_le.mp h).2]
  have he : ((track n H B a).filter (fun i : ℕ => ¬(p:ℤ) ∣ shift n (i+1))) =
      survivors n (5*H) (insert p (small (B))) 5 a := by
    ext i
    simp only [track,mem_filter,mem_survivors,Avoids,forall_mem_insert]
    tauto
  have hc' := card_filter_add_card_filter_not (s := track n H B a)
    (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))
  rw [he] at hc'
  have hpart :
      (survivors n (5*H) (insert p (small (B))) 5 a).card +
        ∑ j ∈ rootsAt n p, (r j).card = (track n H B a).card :=
    survivor_partition hco hp0 .. 
  have eq : ((track n H B a).filter (fun i : ℕ => (p:ℤ) ∣ shift n (i+1))).card =
      ∑ j ∈ rootsAt n p, (r j).card := by omega
  rw [eq,Nat.cast_sum]
  apply (sum_le_sum fun j _ => hr j).trans
  rw [sum_const,nsmul_eq_mul,mul_comm (↑(rootsAt n p).card:ℝ),div_mul_eq_mul_div]
  have hh := measure_pos ht n B
  gcongr
  exact_mod_cast roots_bound hpi.1 hp5.le


lemma bulk_direct {H B : ℕ} (ht : 100000 ≤ H) (hs : B^288 ≤ H) (n a : ℕ) :
    24/25 * measure n H B ≤ (track n H B a).card ∧
      ((track n H B a).card:ℝ) ≤ 26/25 * measure n H B := by
  have hlen : 7 ≤ B → 5*B^144 ≤ 5*H := fun h => Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by omega : 0 < B) (by decide : 144 ≤ 288)).trans hs)
  have h := accurate_explicit (by decide) (by omega) hlen (share_coprime _) n a
  have h1 := abs_le.mp h
  norm_num only [Nat.cast_ofNat] at h1
  unfold measure track
  constructor <;> linarith

def cost (n B H i : ℕ) := ((basket B (edge B H)).filter (fun p : ℕ => (p:ℤ) ∣ shift n (i+1))).card

lemma cost_sum {H B : ℕ} (ht : 100000 ≤ H) (hs : B^288 ≤ H) (n a : ℕ) :
    (∑ i ∈ track n H B a, (cost n B H i:ℝ)) ≤ 6656/125 * measure n H B := by
  have he (s : Finset ℕ) (f : ℕ → Prop) [DecidablePred f] :
      ((s.filter f).card:ℝ) = ∑ i ∈ s, if f i then (1:ℝ) else 0 := by simp
  simp only [cost,he]
  rw [sum_comm]
  have hm := measure_pos ht n B
  calc
    _ ≤ ∑ p ∈ basket B (edge B H), 26/25 * measure n H B * 4 / p := by
      refine sum_le_sum fun p hp => ?_
      rw [←he]
      exact per_prime ht hs hp n a
    _ = (26/25 * measure n H B * 4) * (∑ p ∈ basket B (edge B H), (1:ℝ)/p) := by
      rw [mul_sum]
      simp only [mul_one_div]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_left (basket_bound B H)
        (by positivity : (0:ℝ) ≤ 26/25 * measure n H B * 4))
      exact le_of_eq (by ring)

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

def block (n H B : ℕ) := 18 ≤ H ∧ (5*H)^4 < n ∧ n ≤ (5*(H+1))^4 ∧
  B^288 ≤ H ∧ H < (B+1)^288

lemma block_exists {n : ℕ} (hn : 67108864 ≤ n) : ∃ H B,block n H B := by
  obtain ⟨H,_,h⟩ := set_size hn
  obtain ⟨B,hB,hB'⟩ := pick_level (fun u => u^288) H (by simp)
    ⟨H+1,lt_of_lt_of_le (by omega : H < H+1) (Nat.le_self_pow (by decide) _)⟩
  exact ⟨H,B,h.1,h.2.1,h.2.2.1,hB,hB'⟩

lemma block_top {n H B : ℕ} (h : block n H B) :
    8*n+1 ≤ 5001*(H+1)^4 := by
  have hu := h.2.2.1
  rw [mul_pow] at hu
  have ht : 0 < (H+1)^4 := by positivity
  norm_num at hu
  omega

lemma edge_high {n H B : ℕ} (h : block n H B) (hl : 100000 ≤ H) :
    8*n+1 < (edge B H + 1)^10 := by
  apply lt_of_le_of_lt (block_top h)
  unfold edge
  rcases le_total (floorP B ^ 128) (H/100) with h1|h1
  · rw [min_eq_left h1]
    have hz : 7 ≤ floorP B := le_max_left ..
    have h2 : H+1 ≤ (floorP B)^288 := h.2.2.2.2.trans_le (Nat.pow_le_pow_left (le_max_right ..) _)
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4))
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.le_succ _) 10)
    rw [←pow_mul,←pow_mul,show 128*10 = 128+288*4 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hz 128)) (by positivity)
  · rw [min_eq_right h1]
    have h2 : H+1 ≤ 100*(H/100+1) := by omega
    have h3 : 1000 ≤ H/100+1 := by omega
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 4))
    rw [mul_pow,←mul_assoc,show 10 = 6+4 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left h3 6)) (by positivity)

open scoped Classical
def distinct (m : ℕ) := m.primeFactors.filter Inert

lemma distinct_large {m J k : ℕ} (hm : 0 < m) (hu : m < (J+1)^k) :
    ((distinct m).filter fun p => J < p).card < k := by
  let s := (distinct m).filter fun p => J < p
  have hs : s ⊆ m.primeFactors :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  have hd : (∏ p ∈ s,p) ∣ m := by
    apply Nat.dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hs)
    exact Nat.prod_primeFactors_dvd m
  have he : (J+1)^s.card ≤ ∏ p ∈ s,p := by
    rw [←prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (mem_filter.mp hp).2)
  exact lt_of_not_ge (fun h => hu.not_ge ((Nat.pow_le_pow_right (by omega : 0 < J+1) h).trans
    (he.trans (Nat.le_of_dvd hm hd))))

end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
def shortlist (n H B a : ℕ) :=
  (track n H B a).filter (fun i => cost n B H i ≤ 55)

lemma plentiful {n H B : ℕ} (h : block n H B) (hl : 100000 ≤ H) (a : ℕ) :
    2 ≤ (shortlist n H B a).card := by
  have hs := h.2.2.2.1
  have hc : 512 ≤ (track n H B a).card := by
    rcases lt_or_ge B 7 with hb|hb
    · rw [track_empty hb];omega
    · exact track_full hb ((Nat.pow_le_pow_right (by omega : 0<B) (by decide : 125≤288)).trans hs) n a
  let T := track n H B a
  let U := T.filter fun i => ¬ cost n B H i ≤ 55
  have h1 : ((U.card:ℝ)*56) ≤ 6656/125 * measure n H B := by
    apply le_trans _ (cost_sum hl hs n a)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show U ⊆ T from filter_subset ..)
      (f:=fun i => (cost n B H i:ℝ)) (fun _ _ _ => by positivity))
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun i hi => by exact_mod_cast (show 56 ≤ cost n B H i from
      lt_of_not_ge (mem_filter.mp hi).2)
  have h2 : (shortlist n H B a).card + U.card = T.card := card_filter_add_card_filter_not ..
  have h3 : ((shortlist n H B a).card:ℝ)+U.card = T.card := by exact_mod_cast h2
  have h4 : (512:ℝ) ≤ T.card := by exact_mod_cast hc
  have h5 : 24/25 * measure n H B ≤ T.card := (bulk_direct hl hs n a).1
  exact_mod_cast (by linarith : (2:ℝ) ≤ (shortlist n H B a).card)

lemma trim {n H B i a : ℕ} (h : block n H B) (ha : nonsquare n a)
    (hi : i ∈ track n H B a) (hc : 100000 ≤ H → cost n B H i ≤ 55) :
    (distinct (shift n (i+1)).toNat).card ≤ 64 := by
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hi
  let m := (shift n (i+1)).toNat
  have hm := positive_window h.2.1 hx
  have he : shift n (i+1) = m := by unfold m;omega
  have hm' : 0 < m := by omega
  have hx' : m ≤ 8*n+1 := by
    have hh : 0 ≤ 4*((i:ℤ)+1)^3*(i+1+1) := by positivity
    unfold shift at he
    omega
  have key (p : ℕ) (hp : p ∈ distinct m) :
      p ∉ small B ∧ (p:ℤ) ∣ shift n (i+1) ∧ Inert p ∧ 5 < p := by
    obtain ⟨hp,hpi⟩ := mem_filter.mp hp
    have hd : (p:ℤ) ∣ shift n (i+1) := by rw [he];exact_mod_cast (Nat.mem_primeFactors.mp hp).2.1
    have h5 : p ≠ 5 := by
      intro e;rw [e] at hd;exact (ha i hr).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd)
    exact ⟨fun h => hb p h hd,hd,hpi,by have := hpi.2;omega⟩
  change (distinct m).card ≤ 64
  by_cases hl : 100000 ≤ H
  · have h1 := distinct_large hm' (hx'.trans_lt (edge_high h hl))
    have h2 : ((distinct m).filter fun p => ¬edge B H < p).card ≤ cost n B H i := by
      apply card_le_card
      intro p hp
      obtain ⟨hp,hl⟩ := mem_filter.mp hp
      obtain ⟨hp1,hd,hpi,h5⟩ := key p hp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨small_spec.mpr ⟨by omega,hpi,h5⟩,hp1⟩,hd⟩
    have h3 := card_filter_add_card_filter_not (s:=distinct m) (fun p => edge B H < p)
    have := hc hl
    omega
  · have hu := (block_top h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show H+1 ≤ 100000 by omega) 4))
    have h1 := distinct_large (J:=5) (k:=65) hm'
      (lt_of_le_of_lt (hx'.trans hu) (by decide))
    rw [filter_true_of_mem (fun p hp => (key p hp).2.2.2)] at h1
    exact Nat.le_of_lt_succ h1


open OMA.S_oeis_a270706
def limited (n B i : ℕ) :=
    1 < shift n (i+1) ∧ Avoids n (small B) i ∧ ¬(5:ℤ) ∣ shift n (i+1) ∧
    (¬ ∃ u : ℤ,shift n (i+1) = u^2) ∧
    (distinct (shift n (i+1)).toNat).card ≤ 64 ∧
    (PairAt n B i ∨ ∃ v,Represents n v ∧ v.1 = i+1)

theorem uniform_distinct {n : ℕ} (hn : 67108864 ≤ n) :
    ∃ H B, block n H B ∧ ∃ S : Finset ℕ, 2 ≤ S.card ∧
    ∀ i ∈ S, i < 5*H ∧ limited n B i := by
  obtain ⟨H,B,h⟩ := block_exists hn
  obtain ⟨a,ha⟩ := choose_progression n
  have aux : ∃ S : Finset ℕ, 2 ≤ S.card ∧ ∀ i ∈ S,
      i ∈ track n H B a ∧ (100000 ≤ H → cost n B H i ≤ 55) := by
    by_cases hl : 100000 ≤ H
    · exact ⟨_,plentiful h hl a,fun _ hi => ⟨(mem_filter.mp hi).1,fun _ => (mem_filter.mp hi).2⟩⟩
    · have hb : B < 7 := by
        by_contra! hb
        have hh := (Nat.pow_le_pow_left hb 288).trans h.2.2.2.1
        exact hl (le_trans (by decide) hh)
      exact ⟨track n H B a,by rw [track_empty hb];exact le_trans (by decide) h.1,
        fun _ hi => ⟨hi,fun he => (hl he).elim⟩⟩
  obtain ⟨S,hS,hs⟩ := aux
  refine ⟨H,B,h,S,hS,fun i hi => ?_⟩
  obtain ⟨hm,hc⟩ := hs i hi
  obtain ⟨hx,hr,hb⟩ := mem_survivors.mp hm
  obtain ⟨hz,hu⟩ := ha i hr
  have he := positive_window h.2.1 hx
  refine ⟨hx,he,hb,fun hd => hz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr hd),?_,
    trim h ha hm hc,pair_or_rep he hb hz hu⟩
  rintro ⟨u,he⟩
  exact hu u (by rw [he];push_cast;rfl)


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
open Sift (badCount badOrder bad_even)
def offending (m : ℕ) := (distinct m).filter fun p => m.factorization p % 2 = 1

lemma odd_norm {m : ℕ} (hm : m%8 = 1) (hs : ¬∃ u : ℕ,m=u^2)
    (ha : ∀ p, Inert p → Even (m.factorization p)) : PositiveNorm m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm1 : 1 < m := by
      have : m ≠ 1 := fun h => hs ⟨1,h⟩
      omega
    by_cases ht : Pass m
    · exact sifted_norm hm1 (Or.inl hm) ht
    unfold Pass at ht
    push Not at ht
    obtain ⟨p,hp,hd,_,hsp⟩ := ht
    have hi := inert_of_dvd hm hp hd hsp
    have hpos := hp.factorization_pos_of_dvd (by omega) hd
    have he : 2 ≤ m.factorization p := by obtain ⟨i,hi⟩ := ha p hi;omega
    obtain ⟨k,rfl⟩ := (hp.pow_dvd_iff_le_factorization (by omega : m ≠ 0)).mpr he
    have hk : 0 < k := Nat.pos_of_ne_zero fun e => by rw [e] at hm1;omega
    have hlt : k < p^2*k := lt_mul_of_one_lt_left hk (one_lt_pow₀ hp.one_lt (by decide))
    apply scale_norm hp.pos
    apply ih k hlt (core_mod hm rfl)
    · rintro ⟨u,rfl⟩;exact hs ⟨p*u,(mul_pow ..).symm⟩
    · intro q hq
      have h := ha q hq
      rw [Nat.factorization_mul (by have := hp.pos;positivity) hk.ne',Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at h
      obtain ⟨j,hj⟩ := h
      exact Nat.even_iff.mpr (by omega)

lemma odd_even {m : ℕ} (hm : m%8=1) : Even (offending m).card := by
  have he : (offending m).card = ∑ p ∈ m.primeFactors, badOrder m p % 2 := by
    have hs : offending m = m.primeFactors.filter (fun p => badOrder m p % 2 = 1) := by
      ext p
      rw [offending,distinct,mem_filter,mem_filter,mem_filter];unfold Inert badOrder chi
      by_cases h : p ∈ m.primeFactors
      · have := (Nat.mem_primeFactors.mp h).1
        split_ifs <;> simp_all <;> omega
      · simp [h]
    rw [hs,Finset.card_filter]
    refine sum_congr rfl fun p hp => ?_
    split <;> omega
  rw [Nat.even_iff,he,←Finset.sum_nat_mod]
  exact Nat.even_iff.mp (bad_even hm)


open OMA.S_oeis_a270706
lemma clean_rep {n B i : ℕ} (hi : limited n B i)
    (h0 : (offending (shift n (i+1)).toNat).card = 0) :
    ∃ v,Represents n v ∧ v.1 = i+1 := by
  let m := (shift n (i+1)).toNat
  have hm := hi.1
  have he : shift n (i+1) = m := by unfold m;omega
  apply from_norm (by omega) he
  apply odd_norm (by have := shift_mod n (i+1);omega)
  · rintro ⟨u,hu⟩
    apply hi.2.2.2.1
    exact ⟨u,by rw [he,hu];push_cast;rfl⟩
  · intro p hp
    by_contra hh
    rw [Nat.even_iff] at hh
    have h1 : p ∈ m.primeFactors := by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    have h2 : p ∈ offending m := mem_filter.mpr ⟨mem_filter.mpr ⟨h1,hp⟩,by omega⟩
    exact (card_pos.mpr ⟨p,h2⟩).ne' h0

theorem explicit_odd_obstruction {n : ℕ} (hn : 67108864 ≤ n) (hf : ¬ DoubleRep n) :
    ∃ H B, block n H B ∧ ∃ i < 5*H, limited n B i ∧
      Even (offending (shift n (i+1)).toNat).card ∧
      (offending (shift n (i+1)).toNat).card ∈ Icc 2 64 := by
  obtain ⟨H,B,h,S,hS,hs⟩ := uniform_distinct hn
  have hex : ∃ i ∈ S, (offending (shift n (i+1)).toNat).card ≠ 0 := by
    by_contra! he
    obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp hS
    obtain ⟨u,hu,eu⟩ := clean_rep (hs i hi).2 (he i hi)
    obtain ⟨v,hv,ev⟩ := clean_rep (hs j hj).2 (he j hj)
    exact hf ⟨u,v,hu,hv,by intro e;rw [e,ev] at eu;omega⟩
  obtain ⟨i,hi,hz⟩ := hex
  obtain ⟨hx,ht⟩ := hs i hi
  have he := odd_even (m:=(shift n (i+1)).toNat) (by have := shift_mod n (i+1);have := ht.1;omega)
  refine ⟨H,B,h,i,hx,ht,he,mem_Icc.mpr ⟨?_,(card_le_card (filter_subset ..)).trans ht.2.2.2.2.1⟩⟩
  obtain ⟨k,hk⟩ := he
  omega


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
open OMA.S_oeis_a270706
def nonsquares (n H B : ℕ) := (signed n H B).filter fun x =>
    ¬ ∃ u : ℕ,(shift n x).toNat = u^2

def numOdd (n : ℕ) (x : ℤ) := (offending (shift n x).toNat).card
def oddDamp (n H B : ℕ) (r : ℝ) := ∑ x ∈ nonsquares n H B, (-r)^(numOdd n x/2)

lemma odd_terms {n H B : ℕ} (hn : fits n H B) {x : ℤ} (hx : x ∈ nonsquares n H B) :
    Even (numOdd n x) ∧ (numOdd n x = 0 → ∃ v, Represents n v ∧ v.1 = x) := by
  obtain ⟨hx,hs⟩ := mem_filter.mp hx
  obtain ⟨hx0,hm,_⟩ := signed_info hn hx
  have h8 : (shift n x).toNat % 8 = 1 := by have := shift_mod n x;omega
  refine ⟨odd_even h8,fun h0 => from_norm hx0 (by omega : shift n x = ↑(shift n x).toNat)
    (odd_norm h8 hs ?_)⟩
  intro p hp
  by_contra he
  rw [Nat.even_iff] at he
  let m := (shift n x).toNat
  change m.factorization p % 2 ≠ 0 at he
  have h1 : p ∈ m.primeFactors := by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]
    omega
  have h2 : p ∈ offending m := mem_filter.mpr ⟨mem_filter.mpr ⟨h1,hp⟩,by omega⟩
  exact (card_pos.mpr ⟨p,h2⟩).ne' h0

theorem odd_failure {n H B : ℕ} (h : fits n H B) (hf : ¬DoubleRep n)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    oddDamp n H B r ≤ 1 + (((nonsquares n H B).card:ℝ)-1)*r^2 := by
  have hc : ((nonsquares n H B).filter fun x => numOdd n x = 0).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨u,hu,eu⟩ := (odd_terms h hi).2 hi'
    obtain ⟨v,hv,ev⟩ := (odd_terms h hj).2 hj'
    have e : u = v := by by_contra ne;exact hf ⟨u,v,hu,hv,ne⟩
    exact eu.symm.trans (e ▸ ev : u.1 = j)
  have he := sum_le_sum (s:=nonsquares n H B) fun x hx => damp_term hr hr' (odd_terms h hx).1
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_filter,sum_const,nsmul_eq_mul] at he
  apply he.trans
  have hc' : (((nonsquares n H B).filter fun x => numOdd n x = 0).card:ℝ) ≤ 1 :=
    by exact_mod_cast hc
  linarith [mul_le_mul_of_nonneg_right hc' (by nlinarith : 0 ≤ 1-r^2)]


end
end A270706.Grid

namespace A270706.Grid
open Finset Real Filter
open Sift (hi lo tax)
noncomputable section
set_option exponentiation.threshold 5000

open scoped Classical
def stepTerm (z : ℂ) (i : ℕ) := (z-1)*(-1)^i

lemma local_telescoping (z : ℂ) (e : ℕ) :
    1 + ∑ i ∈ range e, stepTerm z i = if e%2=1 then z else 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ,←add_assoc,ih,stepTerm]
    rcases Nat.even_or_odd e with h|h
    · rw [Even.neg_one_pow h]
      have := Nat.even_iff.mp h
      rw [if_neg (by omega),if_pos (by omega)];ring
    · rw [Odd.neg_one_pow h]
      have := Nat.odd_iff.mp h
      rw [if_pos (by omega),if_neg (by omega)];ring

lemma odd_product (z : ℂ) (m : ℕ) :
    (∏ p ∈ distinct m, (1 + ∑ i ∈ range (m.factorization p), stepTerm z i)) =
      z^(offending m).card := by
  simp only [local_telescoping,←prod_filter,prod_const,offending]


end
end A270706.Grid
