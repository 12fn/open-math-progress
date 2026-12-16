import Mathlib
namespace OMA.S_oeis_a270566

/-- A270566: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℤ × ℤ |
    (x.1 : ℤ) ^ 4 + x.2.1 * (3 * x.2.1 + 1) / 2 + x.2.2 * (7 * x.2.2 + 1) / 2 = (n : ℤ)}
end OMA.S_oeis_a270566

namespace Sun270566
open OMA.S_oeis_a270566

def reps (n : ℕ) : Set (ℕ × ℤ × ℤ) :=
  {p | (p.1 : ℤ)^4 + p.2.1 * (3 * p.2.1 + 1) / 2 +
    p.2.2 * (7 * p.2.2 + 1) / 2 = n}

def target (n x : ℕ) : ℤ := 84 * ((n : ℤ) - (x : ℤ)^4) + 5

lemma half_exact (t : ℤ) : t * (3*t+1) / 2 * 2 = t * (3*t+1) ∧
    t * (7*t+1) / 2 * 2 = t * (7*t+1) := by
  have h : 2 ∣ t * (t+1) := by
    rcases Int.even_or_odd t with ⟨s, h⟩ | ⟨s, h⟩
    · exact ⟨s * (t+1), by rw [h]; ring⟩
    · exact ⟨t * (s+1), by rw [h]; ring⟩
  obtain ⟨s, hs⟩ := h
  exact ⟨Int.ediv_mul_cancel ⟨s+t^2, by linarith⟩, Int.ediv_mul_cancel ⟨s+3*t^2, by linarith⟩⟩

lemma complete {n x : ℕ} {y z : ℤ} :
    (x, y, z) ∈ reps n ↔ 7*(6*y+1)^2 + 3*(14*z+1)^2 = 2*target n x := by
  change (x : ℤ)^4 + y*(3*y+1)/2 + z*(7*z+1)/2 = (n : ℤ) ↔ _
  unfold target
  constructor <;> intro h <;> linarith [(half_exact y).1, (half_exact z).2]

lemma reps_finite (n : ℕ) : (reps n).Finite := by
  apply ((Set.finite_Icc 0 n).prod ((Set.finite_Icc (-(n : ℤ)) n).prod
    (Set.finite_Icc (-(n : ℤ)) n))).subset
  rintro ⟨x,y,z⟩ h
  change (x : ℤ)^4 + y*(3*y+1)/2 + z*(7*z+1)/2 = (n : ℤ) at h
  have hx : (x : ℤ) ≤ (x : ℤ)^4 := by exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) x
  have ht (t : ℤ) : t ≤ t^2 ∧ -t ≤ t^2 := by
    rcases le_or_gt 0 t with ht | ht
    · have h1 : 0 ≤ t*(t-1) := by
        by_cases hh : t = 0
        · simp [hh]
        exact mul_nonneg ht (by omega)
      constructor <;> nlinarith
    · have h1 : 0 ≤ (-t)*(-t-1) := mul_nonneg (by omega) (by omega)
      constructor <;> nlinarith
  have hy := (half_exact y).1
  have hz := (half_exact z).2
  have hy' := ht y
  have hz' := ht z
  have hx' : 0 ≤ (x : ℤ) := by positivity
  change (0 ≤ x ∧ x ≤ n) ∧ (-(n : ℤ) ≤ y ∧ y ≤ n) ∧ (-(n : ℤ) ≤ z ∧ z ≤ n)
  have : (x : ℤ) ≤ n := by linarith
  exact ⟨⟨Nat.zero_le _, by omega⟩, by constructor <;> linarith, by constructor <;> linarith⟩

lemma residues (a : ℤ) :
    (a^2 % 3 = 0 ∨ a^2 % 3 = 1) ∧
    (a^2 % 7 = 0 ∨ a^2 % 7 = 1 ∨ a^2 % 7 = 2 ∨ a^2 % 7 = 4) ∧
    (a % 2 = 0 ∧ (a^2 % 8 = 0 ∨ a^2 % 8 = 4) ∨ a % 2 = 1 ∧ a^2 % 8 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sq, Int.mul_emod]
    have : 0 ≤ a % 3 := by omega
    have : a % 3 < 3 := by omega
    interval_cases a % 3 <;> decide
  · rw [sq, Int.mul_emod]
    have : 0 ≤ a % 7 := by omega
    have : a % 7 < 7 := by omega
    interval_cases a % 7 <;> decide
  · rw [sq, Int.mul_emod, ← Int.emod_emod_of_dvd a (by decide : (2 : ℤ) ∣ 8)]
    have : 0 ≤ a % 8 := by omega
    have : a % 8 < 8 := by omega
    interval_cases a % 8 <;> decide

lemma multiplier {u v k t : ℤ} (h : 7*u^2 + 3*v^2 = k*(84*t+5))
    (hl : 1 ≤ k) (hu : k ≤ 10) : k = 2 ∨ k = 8 := by
  have ht : 7*u^2 + 3*v^2 = 84*(k*t) + 5*k := by linarith
  have h3 : k % 3 = 0 ∨ k % 3 = 2 := by have := (residues u).1; omega
  have h4 : k % 4 ≠ 1 := by
    have := (residues u).2.2
    have := (residues v).2.2
    omega
  have h7 : 5*k % 7 = 0 ∨ 5*k % 7 = 3 ∨ 5*k % 7 = 5 ∨ 5*k % 7 = 6 := by
    have := (residues v).2.1
    omega
  omega

lemma signs {u v : ℤ} {n x : ℕ} (h : 7*u^2 + 3*v^2 = 2*target n x) :
    ∃ y z : ℤ, (x,y,z) ∈ reps n ∧ (6*y+1 = u ∨ 6*y+1 = -u) ∧
      (14*z+1 = v ∨ 14*z+1 = -v) := by
  unfold target at h
  have hu := residues u
  have hv := residues v
  have hodd : u % 2 = 1 ∧ v % 2 = 1 := by
    have := hu.2.2
    have := hv.2.2
    omega
  have h3 : u^2 % 3 = 1 := by omega
  have h7 : v^2 % 7 = 1 := by omega
  have hy : ∃ y, 6*y+1 = u ∨ 6*y+1 = -u := by
    rw [sq, Int.mul_emod] at h3
    have : 0 ≤ u % 3 := by omega
    have : u % 3 < 3 := by omega
    generalize he : u % 3 = i at *
    interval_cases i <;> norm_num at h3
    · exact ⟨u / 6, by omega⟩
    · exact ⟨(-u) / 6, by omega⟩
  have hz : ∃ z, 14*z+1 = v ∨ 14*z+1 = -v := by
    rw [sq, Int.mul_emod] at h7
    have : 0 ≤ v % 7 := by omega
    have : v % 7 < 7 := by omega
    generalize he : v % 7 = i at *
    interval_cases i <;> norm_num at h7
    · exact ⟨v / 14, by omega⟩
    · exact ⟨(-v) / 14, by omega⟩
  obtain ⟨y,hy⟩ := hy
  obtain ⟨z,hz⟩ := hz
  refine ⟨y,z,complete.mpr ?_,hy,hz⟩
  rcases hy with hy|hy <;> rcases hz with hz|hz <;> rw [hy,hz] <;> simpa only [target, neg_sq] using h


lemma box {m : ℤ} (hm : 0 < m) (r : ℤ) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ u^2 ≤ m ∧ v^2 ≤ m ∧ m ∣ 7*u-r*v := by
  let N := m.toNat
  have hN : (N : ℤ) = m := Int.toNat_of_nonneg hm.le
  have : NeZero N := ⟨by omega⟩
  let f : Fin (N.sqrt + 1) × Fin (N.sqrt + 1) → ZMod N :=
    fun p => ((7 * (p.1.val : ℤ) - r * p.2.val : ℤ) : ZMod N)
  have hcard : Fintype.card (ZMod N) <
      Fintype.card (Fin (N.sqrt + 1) × Fin (N.sqrt + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt N
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hsq (i j : Fin (N.sqrt + 1)) : ((i.val : ℤ) - j.val)^2 ≤ m := by
    have ht : (N.sqrt : ℤ) * N.sqrt ≤ N := by exact_mod_cast Nat.sqrt_le N
    have h1 : 0 ≤ (N.sqrt : ℤ) - (i.val - (j.val : ℤ)) := by omega
    have h2 : 0 ≤ (N.sqrt : ℤ) + (i.val - (j.val : ℤ)) := by omega
    nlinarith [mul_nonneg h1 h2]
  refine ⟨(a.val : ℤ) - c.val, (b.val : ℤ) - d.val, ?_, hsq a c, hsq b d, ?_⟩
  · by_contra! h
    exact hne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · change ((7*(a.val : ℤ) - r*b.val : ℤ) : ZMod N) =
      ((7*(c.val : ℤ) - r*d.val : ℤ) : ZMod N) at he
    rw [← hN, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [show 7*((a.val : ℤ)-c.val)-r*(b.val-d.val : ℤ) =
      (7*a.val-r*b.val) - (7*c.val-r*d.val) by ring, Int.cast_sub, he, sub_self]


lemma coprime14 {n x : ℕ} {g m : ℤ} (h : target n x = g^2*m) :
    IsCoprime m 14 := by
  unfold target at h
  exact ⟨3*g^2, -(18*((n : ℤ) - (x : ℤ)^4)+1), by linarith⟩

lemma short_vector {n x : ℕ} {g m r : ℤ} (hm : 0 < m) (h : target n x = g^2*m)
    (hr : m ∣ r^2+21) :
    ∃ u v : ℤ, 7*u^2 + 3*v^2 = 2*m ∧ m ∣ 7*u-r*v := by
  obtain ⟨u,v,hn,hu,hv,hs⟩ := box hm r
  have hd : m ∣ 7*u^2+3*v^2 := by
    apply (coprime14 h).dvd_of_dvd_mul_left
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb⟩ := hr
    refine ⟨2*(a*(7*u+r*v)+b*v^2), ?_⟩
    linear_combination 2*(7*u+r*v)*ha + 2*v^2*hb
  obtain ⟨k,hk⟩ := hd
  have hl : 1 ≤ k := by
    have hp : 0 < m*k := by
      rcases hn with hn|hn
      · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg v]
      · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg u]
    have := pos_of_mul_pos_right hp hm.le
    omega
  have hupp : k ≤ 10 := by nlinarith
  have he : 7*(g*u)^2 + 3*(g*v)^2 = k*target n x := by
    rw [h]
    linear_combination g^2*hk
  rcases multiplier he hl hupp with hk'|hk' <;> subst k
  · exact ⟨u,v,by linarith,hs⟩
  · have ht := (residues u).2.2
    have ht' := (residues v).2.2
    obtain ⟨c,hc⟩ : (2 : ℤ) ∣ u := by omega
    obtain ⟨d,hd⟩ : (2 : ℤ) ∣ v := by omega
    rw [hc,hd] at hk hs
    refine ⟨c,d,by linarith, (coprime14 h).dvd_of_dvd_mul_left ?_⟩
    convert dvd_mul_of_dvd_right hs 7 using 1
    ring


structure Root (n : ℕ) where
  x : ℕ
  g : ℤ
  m : ℤ
  r : ℤ
  hg : 0 < g
  hm : 0 < m
  eqn : target n x = g^2*m
  root : m ∣ r^2+21

variable {n : ℕ}

def Root.Same (A B : Root n) : Prop :=
  A.x = B.x ∧ A.g = B.g ∧ A.m = B.m ∧ (A.m ∣ A.r - B.r ∨ A.m ∣ A.r + B.r)

def Root.Matches (A : Root n) (p : ℕ × ℤ × ℤ) : Prop :=
  p.1 = A.x ∧ ∃ u v : ℤ, 6*p.2.1+1 = A.g*u ∧ 14*p.2.2+1 = A.g*v ∧
    7*u^2+3*v^2 = 2*A.m ∧ (A.m ∣ 7*u-A.r*v ∨ A.m ∣ 7*u+A.r*v)

lemma Root.realize (A : Root n) : ∃ p ∈ reps n, A.Matches p := by
  obtain ⟨u,v,h,hs⟩ := short_vector A.hm A.eqn A.root
  have he : 7*(A.g*u)^2 + 3*(A.g*v)^2 = 2*target n A.x := by
    rw [A.eqn]
    linear_combination A.g^2*h
  obtain ⟨y,z,hp,hy,hz⟩ := signs he
  refine ⟨(A.x,y,z),hp,rfl,?_⟩
  dsimp
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact ⟨u,v,hy,hz,h,Or.inl hs⟩
  · exact ⟨u,-v,hy,by simpa using hz,by simpa using h,Or.inr (by simpa [sub_eq_add_neg] using hs)⟩
  · refine ⟨-u,v,by simpa using hy,hz,by simpa using h,Or.inr ?_⟩
    rwa [show 7*(-u)+A.r*v = -(7*u-A.r*v) by ring, dvd_neg]
  · refine ⟨-u,-v,by simpa using hy,by simpa using hz,by simpa using h,Or.inl ?_⟩
    rwa [show 7*(-u)-A.r*(-v) = -(7*u-A.r*v) by ring, dvd_neg]

lemma primitive {g u v z m r : ℤ} (hv : 14*z+1 = g*v) (hm : 0 < m)
    (h : 7*u^2+3*v^2 = 2*m) (hr : m ∣ r^2+21)
    (hs : m ∣ 7*u-r*v) : IsCoprime u v := by
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := hr
  have ht : a*(7*u+r*v)+b*v^2 = 14 := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination 7*h - (7*u+r*v)*ha - v^2*hb
  refine ⟨-z*a*7,g-z*(a*r+b*v), ?_⟩
  linear_combination -hv - z*ht

lemma inverse_v {u v m g z : ℤ} (hv : 14*z+1 = g*v)
    (h : 7*u^2+3*v^2 = 2*m) (hc : IsCoprime u v) : IsCoprime m v := by
  have h7 : IsCoprime (7 : ℤ) v := ⟨-2*z,g,by linarith⟩
  have hs : IsCoprime (7*u^2) v := h7.mul_left hc.pow_left
  rw [show 7*u^2 = 2*m + (-3*v)*v by linarith] at hs
  exact hs.of_add_mul_right_left.of_mul_left_right


lemma encode {p : ℕ × ℤ × ℤ} (hp : p ∈ reps n) : ∃ A : Root n, A.Matches p := by
  obtain ⟨x,y,z⟩ := p
  have H := complete.mp hp
  let g : ℤ := Int.gcd (6*y+1) (14*z+1)
  have hg' := Int.gcd_pos_of_ne_zero_left (14*z+1) (show 6*y+1 ≠ 0 by omega)
  have hg : 0 < g := by unfold g; exact_mod_cast hg'
  obtain ⟨u,v,hc,hu,hv⟩ := Int.exists_gcd_one hg'
  change 6*y+1 = u*g at hu
  change 14*z+1 = v*g at hv
  rw [mul_comm u] at hu
  rw [mul_comm v] at hv
  rw [hu,hv] at H
  have h2 : IsCoprime g 2 := ⟨v,-7*z,by linarith⟩
  have hd : g^2 ∣ target n x := by
    apply h2.pow_left.dvd_of_dvd_mul_left
    exact ⟨7*u^2+3*v^2,by linarith⟩
  obtain ⟨m,he⟩ := hd
  rw [he] at H
  have h : 7*u^2+3*v^2 = 2*m := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne')
    linarith
  have hm : 0 < m := by
    have hne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hv; omega
    nlinarith [sq_pos_of_ne_zero hne, sq_nonneg u]
  have hi := inverse_v hv h (Int.isCoprime_iff_gcd_eq_one.mpr hc)
  obtain ⟨a,b,hab⟩ := hi
  let r := 7*u*b
  have hs : m ∣ 7*u-r*v := by
    refine ⟨7*u*a, ?_⟩
    unfold r
    linear_combination -7*u*hab
  have hr : m ∣ r^2+21 := by
    have ih : IsCoprime m (v^2) := (inverse_v hv h (Int.isCoprime_iff_gcd_eq_one.mpr hc)).pow_right
    apply ih.dvd_of_dvd_mul_left
    obtain ⟨c,hc'⟩ := hs
    refine ⟨14-c*(7*u+r*v),?_⟩
    linear_combination 7*h - (7*u+r*v)*hc'
  exact ⟨⟨x,g,m,r,hg,hm,he,hr⟩,rfl,u,v,hu,hv,h,Or.inl hs⟩

theorem positive_iff (n : ℕ) : 0 < a n ↔ Nonempty (Root n) := by
  change 0 < (reps n).ncard ↔ _
  rw [Set.ncard_pos (reps_finite n)]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨A,_⟩ := encode hp
    exact ⟨A⟩
  · rintro ⟨A⟩
    obtain ⟨p,hp,_⟩ := A.realize
    exact ⟨p,hp⟩


lemma Root.Matches.gcd {p : ℕ × ℤ × ℤ} {A : Root n} (hp : A.Matches p) :
    (Int.gcd (6*p.2.1+1) (14*p.2.2+1) : ℤ) = A.g := by
  obtain ⟨_,u,v,hu,hv,h,hs⟩ := hp
  have hc : IsCoprime u v := by
    rcases hs with hs|hs
    · exact primitive hv A.hm h A.root hs
    · exact primitive (r := -A.r) hv A.hm h (by simpa using A.root)
        (by simpa [sub_eq_add_neg] using hs)
  rw [hu,hv,Int.gcd_mul_left,Int.isCoprime_iff_gcd_eq_one.mp hc,mul_one,
    Int.natAbs_of_nonneg A.hg.le]

lemma Root.same_of_matches {p : ℕ × ℤ × ℤ} {A B : Root n}
    (ha : A.Matches p) (hb : B.Matches p) : A.Same B := by
  have hg := ha.gcd.symm.trans hb.gcd
  have hx := ha.1.symm.trans hb.1
  have hm : A.m = B.m := by
    apply mul_left_cancel₀ (pow_ne_zero 2 A.hg.ne')
    rw [← A.eqn,hx,B.eqn,hg]
  refine ⟨hx,hg,hm,?_⟩
  obtain ⟨_,u,v,hu,hv,h,hs⟩ := ha
  obtain ⟨_,w,t,hw,ht,_,hs'⟩ := hb
  rw [← hg] at hw ht
  have huw := mul_left_cancel₀ A.hg.ne' (hu.symm.trans hw)
  have hvt := mul_left_cancel₀ A.hg.ne' (hv.symm.trans ht)
  subst w t
  rw [← hm] at hs'
  have hc : IsCoprime u v := by
    rcases hs with hs|hs
    · exact primitive hv A.hm h A.root hs
    · exact primitive (r := -A.r) hv A.hm h (by simpa using A.root)
        (by simpa [sub_eq_add_neg] using hs)
  have hi := inverse_v hv h hc
  rcases hs with hs|hs <;> rcases hs' with hs'|hs'
  · left; apply hi.dvd_of_dvd_mul_left
    convert dvd_sub hs' hs using 1; ring
  · right; apply hi.dvd_of_dvd_mul_left
    convert dvd_sub hs' hs using 1; ring
  · right; apply hi.dvd_of_dvd_mul_left
    convert dvd_sub hs hs' using 1; ring
  · left; apply hi.dvd_of_dvd_mul_left
    convert dvd_sub hs hs' using 1; ring


lemma determinant {m u v w t : ℤ} (hm : 0 < m) (h : 7*u^2+3*v^2 = 2*m)
    (h' : 7*w^2+3*t^2 = 2*m) (hd : m ∣ u*t-w*v) : u^2 = w^2 ∧ v^2 = t^2 := by
  have hid : 21*(u*t-w*v)^2 + (7*u*w+3*v*t)^2 = 4*m^2 := by
    linear_combination (7*w^2+3*t^2)*h + 2*m*h'
  have hz : u*t-w*v = 0 := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,mul_pow] at hid
    by_contra hne
    have ha' : a ≠ 0 := by intro h0; rw [h0,mul_zero] at ha; contradiction
    have ha1 : 1 ≤ a^2 := by have := sq_pos_of_ne_zero ha'; omega
    nlinarith [sq_pos_of_ne_zero hm.ne', sq_nonneg (7*u*w+3*v*t),
      mul_le_mul_of_nonneg_left ha1 (sq_nonneg m)]
  have hu : u^2 = w^2 := by
    apply mul_left_cancel₀ (show 2*m ≠ 0 by positivity)
    linear_combination w^2*h - u^2*h' + 3*(u*t+w*v)*hz
  exact ⟨hu,by linarith⟩

lemma slope_det {m r s u v w t : ℤ} (ha : m ∣ 7*u-r*v)
    (hb : m ∣ 7*w-s*t) (he : m ∣ r-s) (hc : IsCoprime m 14) :
    m ∣ u*t-w*v := by
  apply hc.dvd_of_dvd_mul_left
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,he⟩ := he
  refine ⟨2*(a*t-b*v+c*v*t),?_⟩
  linear_combination 2*t*ha - 2*v*hb + 2*v*t*he

lemma det_up_to_sign {m r s u v w t : ℤ} (ha : m ∣ 7*u-r*v ∨ m ∣ 7*u+r*v)
    (hb : m ∣ 7*w-s*t ∨ m ∣ 7*w+s*t) (he : m ∣ r-s ∨ m ∣ r+s)
    (hc : IsCoprime m 14) (hm : 0 < m) (h : 7*u^2+3*v^2 = 2*m)
    (h' : 7*w^2+3*t^2 = 2*m) : u^2 = w^2 ∧ v^2 = t^2 := by
  have adjust (a b q : ℤ) (hs : m ∣ 7*a-q*b ∨ m ∣ 7*a+q*b) :
      ∃ c : ℤ, c^2 = b^2 ∧ m ∣ 7*a-q*c := by
    rcases hs with hs|hs
    · exact ⟨b,rfl,hs⟩
    · exact ⟨-b,neg_sq _,by simpa using hs⟩
  obtain ⟨v',hv,ha'⟩ := adjust u v r ha
  obtain ⟨t',ht,hb'⟩ := adjust w t s hb
  rw [← hv] at h ⊢
  rw [← ht] at h' ⊢
  rcases he with he|he
  · exact determinant hm h h' (slope_det ha' hb' he hc)
  · have hd := slope_det ha' (s := -s) (w := w) (t := -t')
      (by simpa using hb') (by simpa using he) hc
    simpa using determinant hm h (by simpa using h') hd


lemma Root.eq_of_same {p q : ℕ × ℤ × ℤ} {A B : Root n}
    (ha : A.Matches p) (hb : B.Matches q) (he : A.Same B) : p = q := by
  obtain ⟨hx,hg,hm,hr⟩ := he
  obtain ⟨hp,u,v,hu,hv,h,hs⟩ := ha
  obtain ⟨hq,w,t,hw,ht,h',hs'⟩ := hb
  rw [← hm] at h' hs'
  rw [← hg] at hw ht
  obtain ⟨h1,h2⟩ := det_up_to_sign hs hs' hr (coprime14 A.eqn) A.hm h h'
  refine Prod.ext (hp.trans (hx.trans hq.symm)) (Prod.ext ?_ ?_)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with h1|h1 <;>
      rw [h1] at hu <;> (try simp only [mul_neg] at hu) <;> omega
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2|h2 <;>
      rw [h2] at hv <;> (try simp only [mul_neg] at hv) <;> omega

theorem one_iff (n : ℕ) :
    a n = 1 ↔ Nonempty (Root n) ∧ ∀ A B : Root n, A.Same B := by
  constructor
  · intro h
    refine ⟨(positive_iff n).mp (by omega), ?_⟩
    intro A B
    obtain ⟨p,hp,ha⟩ := A.realize
    obtain ⟨q,hq,hb⟩ := B.realize
    obtain ⟨t,ht⟩ := Set.ncard_eq_one.mp (show (reps n).ncard = 1 from h)
    rw [ht,Set.mem_singleton_iff] at hp hq
    subst p q
    exact Root.same_of_matches ha hb
  · rintro ⟨⟨A⟩,he⟩
    obtain ⟨p,hp,ha⟩ := A.realize
    change (reps n).ncard = 1
    apply Set.ncard_eq_one.mpr
    refine ⟨p,Set.ext fun q => ?_⟩
    rw [Set.mem_singleton_iff]
    constructor
    · intro hq
      obtain ⟨B,hb⟩ := encode hq
      exact Root.eq_of_same hb ha (he B A)
    · rintro rfl
      exact hp

def exceptional : Finset ℕ :=
  {0, 24, 47, 63, 78, 79, 143, 153, 325, 494, 949, 1079, 3328, 4335, 5609, 7949, 7967,
    8888, 9665}

theorem reduction (n : ℕ) :
    (0 < a n ∧ (a n = 1 → n ∈ exceptional)) ↔
    Nonempty (Root n) ∧ (n ∉ exceptional → ∃ A B : Root n, ¬ A.Same B) := by
  rw [positive_iff, one_iff]
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,fun hn => ?_⟩
    by_contra! he
    exact hn (h' ⟨h,he⟩)
  · rintro ⟨h,h'⟩
    refine ⟨h,fun ⟨_,he⟩ => ?_⟩
    by_contra hn
    obtain ⟨A,B,hne⟩ := h' hn
    exact hne (he A B)


def pool (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => pool f b k ||| (b <<< f k)

def twice (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => twice f b k ||| (pool f b k &&& (b <<< f k))

def quad (c b i : ℕ) : ℕ :=
  let t : ℤ := (i : ℤ)-b
  (t*(c*t+1)/2).toNat

def fourth (x : ℕ) : ℕ := x^4

def hitsZ := pool (quad 7 535) 1 1071
def hitsY := pool (quad 3 817) hitsZ 1635
def hitsX := pool fourth hitsY 32
def doubleHits := twice fourth hitsY 32 ||| pool fourth (twice (quad 3 817) hitsZ 1635) 32

def holes := [0, 24, 47, 63, 78, 79, 143, 153, 325, 494, 949, 1079, 3328, 4335, 5609, 7949, 7967,
    8888, 9665].foldr (fun (n b : ℕ) => b ||| (1 <<< n)) 0

def mask : ℕ := (1 <<< 1000001) - 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
lemma checked : hitsX &&& (doubleHits ||| holes) &&& mask = mask := by
  decide +kernel

lemma from_pool {f : ℕ → ℕ} {b k n : ℕ} (h : (pool f b k).testBit n) :
    ∃ i < k, ∃ m, b.testBit m ∧ n = f i + m := by
  induction k with
  | zero => simp [pool] at h
  | succ k ih =>
    simp only [pool,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h1,h2⟩
    · obtain ⟨i,hi,H⟩ := ih h
      exact ⟨i,by omega,H⟩
    · exact ⟨k,by omega,n-f k,h2,by omega⟩

lemma from_twice {f : ℕ → ℕ} {b k n : ℕ} (h : (twice f b k).testBit n) :
    ∃ i j m t, i ≠ j ∧ b.testBit m ∧ n = f i + m ∧ b.testBit t ∧ n = f j + t := by
  induction k with
  | zero => simp [twice] at h
  | succ k ih =>
    simp only [twice,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h1,h2,h3⟩
    · exact ih h
    · obtain ⟨i,hi,m,hb,he⟩ := from_pool h1
      exact ⟨i,k,m,n-f k,by omega,hb,he,h3,by omega⟩

lemma in_holes {n : ℕ} (h : holes.testBit n) : n ∈ exceptional := by
  simp only [holes,List.foldr,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero,
    Nat.zero_testBit,Bool.false_eq_true,false_or] at h
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton]
  omega

lemma coverage {n : ℕ} (hn : n ≤ 1000000) :
    hitsX.testBit n ∧ (doubleHits.testBit n ∨ n ∈ exceptional) := by
  have hc := congrArg (fun t : ℕ => t.testBit n) checked
  have hm : mask.testBit n := by
    unfold mask
    generalize he : 1000001 = k
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (by omega)
  simp only [Nat.testBit_and,Nat.testBit_or,hm,Bool.and_true,Bool.and_eq_true,
    Bool.or_eq_true] at hc
  exact ⟨hc.1,hc.2.imp_right in_holes⟩

lemma quad_eq {c : ℕ} (hc : 1 ≤ c) (b i : ℕ) :
    (quad c b i : ℤ) = ((i : ℤ)-b)*(c*((i : ℤ)-b)+1)/2 := by
  unfold quad
  apply Int.toNat_of_nonneg
  apply Int.ediv_nonneg _ (by decide)
  have hc' : 1 ≤ (c : ℤ) := by exact_mod_cast hc
  rcases le_or_gt (b : ℤ) i with h|h
  · exact mul_nonneg (by omega) (by nlinarith)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by nlinarith)

lemma zsum {m : ℕ} (h : hitsZ.testBit m) :
    ∃ z : ℤ, z*(7*z+1)/2 = m := by
  obtain ⟨i,_,t,ht,he⟩ := from_pool h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
  rw [he,ht,add_zero,quad_eq (by decide)]
  exact ⟨(i : ℤ)-535,rfl⟩

lemma yzsum {m : ℕ} (h : hitsY.testBit m) :
    ∃ y z : ℤ, y*(3*y+1)/2 + z*(7*z+1)/2 = m := by
  obtain ⟨i,_,t,ht,he⟩ := from_pool h
  obtain ⟨z,hz⟩ := zsum ht
  rw [he,Nat.cast_add,quad_eq (by decide)]
  exact ⟨(i : ℤ)-817,z,by rw [hz]; rfl⟩

lemma hits_rep {x m n : ℕ} (h : hitsY.testBit m) (he : n = fourth x + m) :
    ∃ y z : ℤ, (x,y,z) ∈ reps n := by
  obtain ⟨y,z,hyz⟩ := yzsum h
  refine ⟨y,z,?_⟩
  change (x : ℤ)^4 + y*(3*y+1)/2 + z*(7*z+1)/2 = (n : ℤ)
  rw [he,fourth,Nat.cast_add,Nat.cast_pow,add_assoc,hyz]

lemma hits_rep' {x i m k n : ℕ} (h : hitsZ.testBit m) (he : k = quad 3 817 i + m)
    (hk : n = fourth x + k) : ∃ z : ℤ, (x,(i : ℤ)-817,z) ∈ reps n := by
  obtain ⟨z,hz⟩ := zsum h
  refine ⟨z,?_⟩
  simp only [reps,Set.mem_ofPred_eq,hk,he,fourth,Nat.cast_add,Nat.cast_pow,add_assoc,
    quad_eq (by decide : 1 ≤ 3),hz]
  norm_num

lemma double_not_one (h : doubleHits.testBit n) : a n ≠ 1 := by
  intro hu
  obtain ⟨p,hp⟩ := Set.ncard_eq_one.mp (show (reps n).ncard = 1 from hu)
  simp only [doubleHits,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨i,j,m,t,hij,hm,hi,ht,hj⟩ := from_twice h
    obtain ⟨y,z,hy⟩ := hits_rep hm hi
    obtain ⟨w,v,hw⟩ := hits_rep ht hj
    rw [hp,Set.mem_singleton_iff] at hy hw
    exact hij (congrArg Prod.fst (hy.trans hw.symm))
  · obtain ⟨x,_,k,hk,he⟩ := from_pool h
    obtain ⟨i,j,m,t,hij,hm,hi,ht,hj⟩ := from_twice hk
    obtain ⟨z,hz⟩ := hits_rep' hm hi he
    obtain ⟨v,hv⟩ := hits_rep' ht hj he
    rw [hp,Set.mem_singleton_iff] at hz hv
    have := congrArg (fun q : ℕ × ℤ × ℤ => q.2.1) (hz.trans hv.symm)
    dsimp at this
    omega

theorem finite_range (hn : n ≤ 1000000) :
    0 < a n ∧ (a n = 1 → n ∈ exceptional) := by
  obtain ⟨h,h'⟩ := coverage hn
  obtain ⟨x,_,m,hm,he⟩ := from_pool h
  obtain ⟨y,z,hp⟩ := hits_rep hm he
  exact ⟨(Set.ncard_pos (reps_finite n)).mpr ⟨(x,y,z),hp⟩,
    fun hu => h'.resolve_left (fun hd => double_not_one hd hu)⟩


/-- Sun's Conjecture 1.2(iv), J. Number Theory 171 (2017), with denominators cleared. -/
def sunFourth : Prop := ∀ n : ℕ, ∃ x y z : ℤ,
    2*(n : ℤ) = 2*x^4 + y*(3*y+1) + z*(7*z+1)

theorem sunFourth_iff : sunFourth ↔ ∀ n : ℕ, 0 < a n := by
  constructor
  · intro h n
    obtain ⟨x,y,z,he⟩ := h n
    apply (Set.ncard_pos (reps_finite n)).mpr
    refine ⟨(x.natAbs,y,z),?_⟩
    change (x.natAbs : ℤ)^4 + y*(3*y+1)/2 + z*(7*z+1)/2 = (n : ℤ)
    rw [Int.natCast_natAbs,show |x|^4 = x^4 by rw [show 4 = 2*2 by rfl, pow_mul, sq_abs, ← pow_mul]]
    linarith [(half_exact y).1,(half_exact z).2]
  · intro h n
    obtain ⟨⟨x,y,z⟩,he⟩ := (Set.ncard_pos (reps_finite n)).mp (h n)
    change (x : ℤ)^4 + y*(3*y+1)/2 + z*(7*z+1)/2 = (n : ℤ) at he
    exact ⟨x,y,z,by linarith [(half_exact y).1,(half_exact z).2]⟩

theorem sunFourth_of_target
    (h : ∀ n : ℕ, 0 < a n ∧ (a n = 1 → n ∈ exceptional)) : sunFourth :=
  sunFourth_iff.mpr fun n => (h n).1
#print axioms reduction
#print axioms finite_range
#print axioms sunFourth_of_target
