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
