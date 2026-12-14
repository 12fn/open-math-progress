import Mathlib
namespace OMA.A274721.PellAux
open Zsqrtd
variable {d : ℤ} {z : ℤ√d}

theorem norm_sq_pow (h : z.norm = -1) (n : ℕ) : (z^n).norm ^ 2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ z, norm_mul, mul_pow, ih, h]; decide

theorem im_dvd (z : ℤ√d) (n : ℕ) : z.im ∣ (z^n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, im_mul]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)

theorem growth (hd : 0 < d) (hx : 0 < z.re) (hy : 0 < z.im) (k : ℕ) :
    1 ≤ (z^k).re ∧ k * z.im ≤ (z^k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ z.re := hx
    have h2 := mul_nonneg (show (0:ℤ) ≤ k by positivity) hy.le
    rw [pow_succ, re_mul, im_mul, Nat.cast_succ]
    constructor
    · have := mul_le_mul ih.1 h1 (by decide) (by omega)
      nlinarith [mul_nonneg (mul_nonneg hd.le (h2.trans ih.2)) hy.le]
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 hy.le,
        mul_le_mul_of_nonneg_left h1 (h2.trans ih.2),ih.2]

theorem scalar_real (h : z.norm^2 = 1) (hy : 17 ∣ z.im) : ¬17 ∣ z.re := by
  intro hx
  have hr : 17 ∣ z.norm := by
    rw [norm_def]; exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)
  have hh := hr.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  rw [h] at hh
  exact (by decide : ¬ (17:ℤ) ∣ 1) hh


theorem diff_dvd (hz : z.norm = -1) {i j : ℕ} (le : i ≤ j)
    (eq : 17 ∣ (z^i).re * (z^j).im - (z^i).im * (z^j).re) :
    17 ∣ (z^(j-i)).im := by
  have hn := norm_sq_pow hz i
  have fact : (z^i).re * (z^j).im - (z^i).im * (z^j).re =
      (z^i).norm * (z^(j-i)).im := by
    have e : z^j = z^i * z^(j-i) := by rw [← pow_add, Nat.add_sub_of_le le]
    conv => lhs; rw [e, im_mul, re_mul]
    rw [norm_def]; ring
  rw [fact] at eq
  have h := dvd_mul_of_dvd_right eq (z^i).norm
  rwa [← mul_assoc, ← sq, hn, one_mul] at h

theorem scalar_index (hz : z.norm = -1) {k : ℕ} (hk : 0 < k) (h : 17 ∣ (z^k).im) :
    ∃ t : ℕ, 0 < t ∧ t ≤ 18 ∧ t ∣ k ∧ 17 ∣ (z^t).im := by
  classical
  have ex : ∃ j : ℕ, 0 < j ∧ 17 ∣ (z^j).im := ⟨_,hk,h⟩
  let t := Nat.find ex
  obtain ⟨ht,hi⟩ : 0 < t ∧ 17 ∣ (z^t).im := Nat.find_spec ex
  have small {l : ℕ} (hl : 0 < l) (hl' : l < t) : ¬17 ∣ (z^l).im :=
    fun hd => hl'.not_ge (Nat.find_min' ex ⟨hl,hd⟩)
  refine ⟨t,ht,?_,?_,hi⟩
  · by_contra! big
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    let r : ℕ → ZMod 17 := fun j => ((z^j).re : ZMod 17) / ((z^j).im : ZMod 17)
    obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin 18 => r (i.val+1)) (by simp)
    have aux {a b : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < t) (he : r a = r b) : False := by
      have hn {l : ℕ} (h1 : 0 < l) (h2 : l < t) : ((z^l).im : ZMod 17) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa using small h1 h2
      have hq := (div_eq_div_iff (hn (l:=a) ha (by omega)) (hn (l:=b) (by omega) hb)).mp he
      apply small (l:=b-a) (by omega) (by omega)
      apply diff_dvd hz hab.le
      rw [show (17:ℤ) = (↑(17:ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [sub_eq_zero, mul_comm _ ((z^b).re : ZMod 17)]
      exact hq
    rcases lt_or_gt_of_ne ne with h | h
    · exact aux (a:=i.val+1) (b:=j.val+1) (by omega) (by omega) (by omega) eq
    · exact aux (a:=j.val+1) (b:=i.val+1) (by omega) (by omega) (by omega) eq.symm
  · have hl := Nat.mul_div_le k t
    have hi' : 17 ∣ (z^(t*(k/t))).im := by
      rw [pow_mul]; exact hi.trans (im_dvd _ _)
    have h' := diff_dvd hz hl (dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_left hi' _))
    rw [← Nat.mod_eq_sub_mul_div] at h'
    apply Nat.dvd_of_mod_eq_zero
    by_contra ne
    exact small (by omega) (Nat.mod_lt k ht) h'


theorem first_terms (hy : 17 ∣ z.im) (n : ℕ) :
    289 ∣ (z^(n+1)).re - z.re^(n+1) ∧
    289*z.im ∣ (z^(n+1)).im - ((n:ℤ)+1)*z.re^n*z.im := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih
    obtain ⟨w,hw⟩ := im_dvd z (n+1)
    obtain ⟨u,hu⟩ := hy
    rw [pow_succ z (n+1), re_mul, im_mul, pow_succ z.re (n+1), Nat.cast_succ]
    constructor
    · refine ⟨a*z.re+d*w*u^2,?_⟩
      rw [hw, hu]
      linear_combination z.re * ha
    · refine ⟨a+b*z.re,?_⟩
      rw [pow_succ z.re n]
      rw [pow_succ z.re n] at ha
      linear_combination z.im * ha + z.re * hb


theorem prime_step (hd : 0 < d) (hz : z.norm^2 = 1) (hx : 0 < z.re) (hy : 0 < z.im)
    (div : 17 ∣ z.im) {p s : ℕ} (hp : p.Prime) (eq : (z^p).im = 17^s) : False := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have bound : 1 < z.re := by
    have hl := Int.le_of_dvd hy div
    have hg : 17*17 ≤ d*z.im*z.im := by
      have hm := mul_le_mul_of_nonneg_right (show 1 ≤ d from hd) hy.le
      nlinarith [mul_le_mul_of_nonneg_right hm hy.le]
    rw [norm_def] at hz
    by_contra! h
    have hq : z.re * z.re - d * z.im * z.im ≤ -2 := by nlinarith
    nlinarith only [hz,hq]
  have more : (p:ℤ)*z.im < (z^p).im := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hm' : 0 < m := by have := hp.two_le; omega
    obtain ⟨u,v⟩ := growth hd hx hy m
    rw [hm,pow_succ,im_mul,Nat.cast_succ]
    have hpos : 0 < (m:ℤ)*z.im := by positivity
    nlinarith [mul_le_mul_of_nonneg_right u hy.le,
      mul_lt_mul_of_pos_left bound (hpos.trans_le v)]
  obtain ⟨b,hb⟩ := im_dvd z p
  have hbig : (p:ℤ) < b := by
    rw [hb, mul_comm z.im] at more
    exact lt_of_mul_lt_mul_right more hy.le
  have hbpos : 0 < b := by omega
  obtain ⟨k,hk,ek⟩ := (Nat.dvd_prime_pow (p:=17) (m:=s) (i:=b.toNat) (by decide)).mp (by
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hbpos.le]
    push_cast
    exact ⟨z.im, by rw [← eq,hb,mul_comm]⟩)
  have eb : b = 17^k := by
    exact_mod_cast (Int.toNat_of_nonneg hbpos.le).symm.trans (congrArg Nat.cast ek)
  have hkpos : 0 < k := by
    have := hp.two_le
    by_contra! h
    rw [show k = 0 by omega,pow_zero] at eb
    omega
  have dd : 289 ∣ b - (p:ℤ)*z.re^(p-1) := by
    have e := (first_terms div (p-1)).2
    rw [Nat.sub_add_cancel hp.one_le, hb, Nat.cast_sub hp.one_le, Nat.cast_one,
      sub_add_cancel, mul_comm (289:ℤ), mul_comm _ z.im, ← mul_sub] at e
    exact (Int.mul_dvd_mul_iff_left hy.ne').mp e
  have db : 17 ∣ b := eb.symm ▸ dvd_pow_self _ hkpos.ne'
  have pd : 17 ∣ (p:ℤ)*z.re^(p-1) :=
    (dvd_sub_right db).mp ((by decide : (17:ℤ) ∣ 289).trans dd)
  have h17 := (pr.dvd_or_dvd pd).resolve_right
    (fun h => scalar_real hz div (pr.dvd_of_dvd_pow h))
  have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp
    (by exact_mod_cast h17)
  subst p
  have hk2 : 2 ≤ k := by
    by_contra! h
    rw [show k = 1 by omega,pow_one] at eb
    omega
  have db' : 289 ∣ b := by rw [eb]; exact pow_dvd_pow (17:ℤ) hk2
  have df := (dvd_sub_right db').mp dd
  norm_num at df
  exact scalar_real hz div (pr.dvd_of_dvd_pow ((Int.mul_dvd_mul_iff_left
    (by decide : (17:ℤ) ≠ 0)).mp (show 17*17 ∣ 17*z.re^16 from df)))


theorem index_bound (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k s : ℕ} (hk : 0 < k) (hs : 0 < s) (eq : (z^k).im = 17^s) : k ≤ 18 := by
  obtain ⟨t, ht, ht', ⟨m,hm⟩, div⟩ := scalar_index hz hk (by
    rw [eq]; exact dvd_pow_self _ hs.ne')
  by_contra! big
  have hm1 : m ≠ 1 := by rintro rfl; simp at hm; omega
  obtain ⟨p,hp,⟨l,hl⟩⟩ := Nat.exists_prime_and_dvd hm1
  have he : k = t*l*p := by rw [hm,hl]; ring
  have htl : 0 < t*l := Nat.pos_of_mul_pos_right (he ▸ hk)
  obtain ⟨a,b⟩ := growth hd hx hy (t*l)
  apply prime_step hd (norm_sq_pow hz (t*l)) (by omega)
    (lt_of_lt_of_le (by positivity) b) _ hp (s:=s)
  · rwa [← pow_mul, ← he]
  · rw [pow_mul]; exact div.trans (im_dvd _ _)


open Pell

theorem coe_power (g : Solution₁ d) (n : ℕ) :
    ((g^n : Solution₁ d) : ℤ√d) = (g : ℤ√d)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ← ih]; rfl

theorem generator (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im) :
    ∃ (g : Solution₁ d) (w : ℤ√d) (k : ℕ), IsFundamental g ∧
      w.norm = -1 ∧ 0 < w.re ∧ 0 < w.im ∧ 0 < k ∧ w^2 = g ∧ w^k = z := by
  let q : Solution₁ d := ⟨z^2,norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,hz]; decide)⟩
  have hqx : 1 < q.x := by
    change 1 < (z^2).re
    rw [sq,re_mul]
    have hm := mul_le_mul_of_nonneg_left (show 1 ≤ z.im from hy) (show 0 ≤ d by omega)
    nlinarith [mul_le_mul_of_nonneg_right hm hy.le]
  have hqy : 0 < q.y := by
    change 0 < (z^2).im
    rw [sq,im_mul]
    positivity
  obtain ⟨g,hg⟩ := IsFundamental.exists_of_not_isSquare (by omega : 0 < d)
    (Solution₁.d_nonsquare_of_one_lt_x hqx)
  obtain ⟨k,he⟩ := hg.eq_pow_of_nonneg (a:=q) (by omega) hqy.le
  let m := k/2
  let v := g^m
  let w := z * (↑(v⁻¹) : ℤ√d)
  have hw : w.norm = -1 := by
    unfold w
    rw [norm_mul,
      norm_eq_one_iff_mem_unitary.mpr (v⁻¹).property, hz, mul_one]
  have hv : w * (v : ℤ√d) = z := by
    unfold w
    rw [mul_assoc, show (↑(v⁻¹) : ℤ√d) * ↑v = 1 from
      congrArg (fun u : Solution₁ d => (u : ℤ√d)) (inv_mul_cancel v), mul_one]
  have hsq : w^2 = ((g^(k%2) : Solution₁ d) : ℤ√d) := by
    change (z * (↑(v⁻¹) : ℤ√d))^2 = _
    rw [mul_pow, show z^2 = (↑(g^k) : ℤ√d) from
      congrArg (fun u : Solution₁ d => (u : ℤ√d)) he, ← coe_power]
    have e : g^k * (v⁻¹)^2 = g^(k%2) := by
      rw [show g^k = g^(k%2) * v^2 by
        unfold v m; rw [← pow_mul, ← pow_add]; congr 1; omega, mul_assoc, ← mul_pow, mul_inv_cancel,
        one_pow, mul_one]
    exact congrArg (fun u : Solution₁ d => (u : ℤ√d)) e
  have odd : k%2 = 1 := by
    by_contra hn
    rw [show k%2 = 0 by omega,pow_zero] at hsq
    have he' : (w^2).re = 1 := by rw [hsq]; rfl
    rw [sq,re_mul] at he'
    rw [norm_def] at hw
    have hwi : d * w.im^2 = 1 := by nlinarith
    have hdiv : d ∣ 1 := ⟨_,hwi.symm⟩
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) hdiv
    omega
  rw [odd,pow_one] at hsq
  have pos : 0 < w.re * w.im := by
    have h : 0 < (w^2).im := hsq.symm ▸ (show 0 < (g:ℤ√d).im from hg.2.1)
    rw [sq,im_mul] at h
    nlinarith
  have hwpos : 0 < w.re ∧ 0 < w.im := by
    rcases mul_pos_iff.mp pos with h | ⟨a,b⟩
    · exact h
    have h : 0 < (w*(v:ℤ√d)).im := by rwa [hv]
    have vx : 0 < (v:ℤ√d).re := Solution₁.x_pow_pos hg.x_pos m
    have vy : 0 ≤ (v:ℤ√d).im := by
      change 0 ≤ ((g^m : Solution₁ d) : ℤ√d).im
      rw [coe_power]
      exact le_trans (by exact mul_nonneg (Int.natCast_nonneg _) hg.2.1.le)
        (growth hg.d_pos (z:=(g:ℤ√d)) hg.x_pos hg.2.1 m).2
    rw [im_mul] at h
    exact False.elim (h.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg a.le vy)
      (mul_nonpos_of_nonpos_of_nonneg b.le vx.le)))
  refine ⟨g,w,k,hg,hw,hwpos.1,hwpos.2,by omega,hsq,?_⟩
  rw [show k = 1 + 2*m by unfold m; omega, pow_add, pow_one, pow_mul, hsq, ← coe_power]
  exact hv


structure Reduced (d a : ℤ) where
  p : ℤ
  q : ℤ
  lo : 0 ≤ p
  hi : p ≤ a
  lower : a-p < q
  upper : q ≤ a+p
  factor : q ∣ d-p^2

namespace Reduced
variable {a : ℤ}

theorem pos (s : Reduced d a) : 0 < s.q := by
  have := s.hi
  have := s.lower
  omega

def start (ha : 0 < a) (d : ℤ) : Reduced d a :=
  ⟨a,1,ha.le,le_rfl,by omega,by omega,one_dvd _⟩

def digit (s : Reduced d a) := (a+s.p)/s.q
def nxt (s : Reduced d a) := a-(a+s.p)%s.q

theorem digit_bounds (s : Reduced d a) : 1 ≤ s.digit ∧ s.digit ≤ 2*a := by
  have h := s.pos
  have u := s.upper
  have v := s.hi
  have l : 1 ≤ s.digit := by
    unfold digit
    exact (Int.le_ediv_iff_mul_le h).mpr (by omega)
  have e := Int.emod_add_mul_ediv (a+s.p) s.q
  change (a+s.p)%s.q + s.q*s.digit = a+s.p at e
  have w := Int.emod_nonneg (a+s.p) h.ne'
  exact ⟨l,by nlinarith⟩

theorem nxt_eq (s : Reduced d a) : s.nxt = s.q*s.digit-s.p := by
  unfold nxt digit
  linarith [Int.emod_add_mul_ediv (a+s.p) s.q]

theorem nxt_bounds (s : Reduced d a) :
    0 ≤ s.nxt ∧ s.nxt ≤ a ∧ a-s.nxt < s.q ∧ s.q ≤ a+s.nxt := by
  have h := s.pos
  have v := s.hi
  have w := Int.emod_nonneg (a+s.p) h.ne'
  have r := Int.emod_lt_of_pos (a+s.p) h
  have g : s.q ≤ s.nxt+s.p := by
    rw [nxt_eq]; nlinarith [s.digit_bounds.1]
  unfold nxt at *
  omega

theorem nxt_dvd (s : Reduced d a) : s.q ∣ d-s.nxt^2 := by
  obtain ⟨x,hx⟩ := s.factor
  refine ⟨x+2*s.digit*s.p-s.q*s.digit^2,?_⟩
  rw [nxt_eq]
  linear_combination hx

def den (s : Reduced d a) := (d-s.nxt^2)/s.q

theorem den_eq (s : Reduced d a) : s.den*s.q = d-s.nxt^2 :=
  Int.ediv_mul_cancel s.nxt_dvd

theorem den_bounds (s : Reduced d a) (hl : a^2 < d) (hu : d < (a+1)^2) :
    a-s.nxt < s.den ∧ s.den ≤ a+s.nxt := by
  obtain ⟨p,h,l,u⟩ := s.nxt_bounds
  have e := s.den_eq
  constructor
  · apply lt_of_mul_lt_mul_right _ s.pos.le
    nlinarith [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h)]
  · suffices s.den < a+s.nxt+1 by omega
    apply lt_of_mul_lt_mul_right _ s.pos.le
    have b : a+1-s.nxt ≤ s.q := by omega
    nlinarith [mul_le_mul_of_nonneg_left b (by omega : 0 ≤ a+s.nxt+1)]

def step (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) : Reduced d a :=
  ⟨s.nxt,s.den,s.nxt_bounds.1,s.nxt_bounds.2.1,(s.den_bounds hl hu).1,
    (s.den_bounds hl hu).2,⟨_,s.den_eq.symm⟩⟩


theorem unique {s t : Reduced d a} (p : s.p = t.p) (q : s.q = t.q) : s=t := by
  cases s; cases t; simp_all

theorem digit_unique {s t : Reduced d a} (e : s.nxt = t.nxt) (f : s.q = t.q) :
    s.digit ≤ t.digit := by
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left (show t.digit+1 ≤ s.digit by omega) s.pos.le
  rw [nxt_eq,nxt_eq,f] at e
  rw [f,mul_add,mul_one] at hm
  have := t.lower
  have := s.hi
  omega

theorem step_inj (hl : a^2 < d) (hu : d < (a+1)^2) :
    Function.Injective (step hl hu) := by
  intro s t e
  have eq : s.nxt = t.nxt := congrArg p e
  have ed : s.den = t.den := congrArg q e
  have eq' : s.q = t.q := by
    have h : 0 < s.den := (step hl hu s).pos
    apply mul_left_cancel₀ h.ne'
    rw [s.den_eq, ed, t.den_eq, eq]
  have dd := le_antisymm (digit_unique eq eq') (digit_unique eq.symm eq'.symm)
  rw [nxt_eq,nxt_eq,eq',dd] at eq
  exact unique (by omega) eq'

def code (s : Reduced d a) : Fin (a.toNat+1) × Fin (2*a.toNat) :=
  (⟨s.p.toNat,by have := s.hi; have := s.lo; omega⟩,
   ⟨(s.q-1).toNat,by have := s.upper; have := s.hi; have := s.pos; omega⟩)

theorem code_inj : Function.Injective (code (d:=d) (a:=a)) := by
  intro s t e
  have e₁ : s.p.toNat = t.p.toNat := congrArg (fun v => v.1.val) e
  have e₂ : (s.q-1).toNat = (t.q-1).toNat := congrArg (fun v => v.2.val) e
  have := s.lo; have := t.lo; have := s.pos; have := t.pos
  exact unique (by omega) (by omega)

theorem returns (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) :
    ∃ n : ℕ, 0 < n ∧ n ≤ (a.toNat+1)*(2*a.toNat) ∧ (step hl hu)^[n] s = s := by
  let N := (a.toNat+1)*(2*a.toNat)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N+1) => code ((step hl hu)^[i.val] s)) (by simp [N])
  have aux {u v : ℕ} (hlt : u < v) (hle : v ≤ N)
      (he : code ((step hl hu)^[u] s) = code ((step hl hu)^[v] s)) :
      ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (step hl hu)^[n] s = s := by
    refine ⟨v-u,by omega,by omega,?_⟩
    apply (step_inj hl hu).iterate u
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
    exact code_inj he.symm
  rcases lt_or_gt_of_ne ne with h | h
  · exact aux (u:=i.val) (v:=j.val) h (by omega) eq
  · exact aux (u:=j.val) (v:=i.val) h (by omega) eq.symm


def size (a : ℤ) (w : ℤ√d) := w.re + (a+1)*w.im

structure Rep (s : Reduced d a) (w : ℤ√d) : Prop where
  re : 0 < w.re
  im : 0 ≤ w.im
  norm : w.norm^2 = s.q^2
  left : s.q ∣ w.re - s.p*w.im
  right : s.q ∣ d*w.im - s.p*w.re

theorem advance (hl : a^2 < d) (hu : d < (a+1)^2) {s : Reduced d a} {w : ℤ√d}
    (h : Rep s w) :
    ∃ v, Rep (step hl hu s) v ∧ 0 < v.im ∧ s.q * size a v ≤ (2*a+1)*size a w := by
  obtain ⟨x,ex⟩ := h.right
  obtain ⟨y,ey⟩ := h.left
  let v : ℤ√d := ⟨x+s.digit*w.re,y+s.digit*w.im⟩
  have r : s.q*v.re = s.nxt*w.re + d*w.im := by
    change s.q*(x+s.digit*w.re) = _
    rw [nxt_eq]; linear_combination -ex
  have i : s.q*v.im = w.re+s.nxt*w.im := by
    change s.q*(y+s.digit*w.im) = _
    rw [nxt_eq]; linear_combination -ey
  have hd : 0 < d := by nlinarith
  have np : 0 < s.nxt := by obtain ⟨l,u⟩ := s.den_bounds hl hu; omega
  have nr := h.re
  have ni := h.im
  have q := s.pos
  have vr : 0 < v.re := pos_of_mul_pos_right (by rw [r]; positivity : 0 < s.q*v.re) q.le
  have vi : 0 < v.im := pos_of_mul_pos_right (by rw [i]; positivity : 0 < s.q*v.im) q.le
  have vn : v.norm^2 = s.den^2 := by
    have e : s.q^2 * v.norm = (d-s.nxt^2)*(-w.norm) := by
      simp only [norm_def]
      linear_combination (s.q*v.re + s.nxt*w.re + d*w.im) * r
        - d * (s.q*v.im + w.re+s.nxt*w.im) * i
    have b := congrArg (fun t : ℤ => t^2) e
    simp only [mul_pow,neg_sq,h.norm,← s.den_eq] at b
    apply mul_left_cancel₀ (show (s.q^2)^2 ≠ 0 by positivity)
    linear_combination b
  refine ⟨v,⟨vr,vi.le,vn,⟨w.im,?_⟩,⟨w.re,?_⟩⟩,vi,?_⟩
  · change v.re - s.nxt*v.im = s.den*w.im
    apply mul_left_cancel₀ q.ne'
    linear_combination r - s.nxt * i - w.im * s.den_eq
  · change d*v.im - s.nxt*v.re = s.den*w.re
    apply mul_left_cancel₀ q.ne'
    linear_combination d*i - s.nxt*r - w.re*s.den_eq
  · have ha := s.nxt_bounds.2.1
    have ap : 0 < a := by omega
    unfold size
    calc
      _ = (s.nxt+a+1)*w.re + (d+s.nxt*(a+1))*w.im := by
        linear_combination r + (a+1)*i
      _ ≤ _ := by
        rw [mul_add (2*a+1)]
        apply add_le_add (mul_le_mul_of_nonneg_right (by omega) nr.le)
        rw [← mul_assoc (2*a+1)]
        apply mul_le_mul_of_nonneg_right _ ni
        nlinarith [mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ a+1)]


theorem orbit (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) (n : ℕ) :
    ∃ w, Rep ((step hl hu)^[n] (start ha d)) w ∧
      (0 < n → 0 < w.im) ∧ size a w ≤ (2*a+1)^n := by
  induction n with
  | zero =>
    refine ⟨1,?_,by simp,by simp [size]⟩
    rw [Function.iterate_zero_apply]
    constructor <;> simp [start]
  | succ n ih =>
    obtain ⟨w,h,_,b⟩ := ih
    obtain ⟨v,hv,pv,sv⟩ := advance hl hu h
    have vl : 0 ≤ size a v := by unfold size; have := hv.re; positivity
    have sv := (le_mul_of_one_le_left vl (show 1 ≤ _ from pos _)).trans sv
    rw [Function.iterate_succ_apply',pow_succ']
    exact ⟨v,hv,fun _ => pv,sv.trans (mul_le_mul_of_nonneg_left b (by omega))⟩

theorem fund_bound (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2)
    {g : Solution₁ d} (hg : IsFundamental g) :
    g.x ≤ ((2*a+1)^((a.toNat+1)*(2*a.toNat)))^2 := by
  obtain ⟨n,pn,sn,e⟩ := returns hl hu (start ha d)
  obtain ⟨w,hw,hi,sz⟩ := orbit ha hl hu n
  rw [e] at hw
  have hx := hw.re
  have hy := hi pn
  have hd := hg.d_pos
  have nw : w.norm^2 = 1 := by simpa [start] using hw.norm
  let u : Solution₁ d := ⟨w^2, norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,← sq,nw])⟩
  have ux : u.x = w.re*w.re + d*w.im*w.im := by
    change (w^2).re = _; rw [sq,re_mul]
  have hux : 1 < u.x := by
    rw [ux]
    have h : 0 < d*w.im*w.im := by positivity
    nlinarith
  apply (hg.x_le_x hux).trans
  calc
    u.x ≤ size a w ^ 2 := by
      rw [ux]; unfold size
      nlinarith [mul_le_mul_of_nonneg_right hu.le (sq_nonneg w.im),
        show 0 < (a+1)*w.re*w.im by positivity]
    _ ≤ _ := pow_le_pow_left₀ (by unfold size; positivity)
      (sz.trans (pow_le_pow_right₀ (by omega) sn)) _

end Reduced


def lucas (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let t := lucas a n; (t.2,(2*a*t.2+t.1)%289)

theorem lucas_eq (hz : z.norm = -1) (hy : z.im = 1) {a : ℕ}
    (ha : z.re ≡ a [ZMOD 289]) (n : ℕ) :
    (z^n).im ≡ (lucas a n).1 [ZMOD 289] ∧
    (z^(n+1)).im ≡ (lucas a n).2 [ZMOD 289] := by
  induction n with
  | zero => simp [hy,lucas]
  | succ n ih =>
    refine ⟨ih.2,?_⟩
    have recur : (z^(n+1+1)).im = 2*z.re*(z^(n+1)).im + (z^n).im := by
      rw [pow_succ z (n+1),pow_succ z n,im_mul,re_mul,im_mul]
      rw [norm_def] at hz
      linear_combination -(z^n).im * hz
    rw [recur,lucas]
    push_cast
    exact ((((ha.mul_left 2).mul ih.2).add ih.1)).trans (Int.mod_modEq _ _).symm

theorem tiny_rank : ∀ p : Fin 19, p.val.Prime → 2 < p.val → p.val ≠ 3 →
    ∀ a : Fin 289, (lucas a.val p.val).1 ≠ 0 := by decide +kernel

theorem lucas_small (a n : ℕ) : (lucas a n).1 < 289 ∧ (lucas a n).2 < 289 := by
  induction n with
  | zero => simp [lucas]
  | succ n ih => exact ⟨ih.2,Nat.mod_lt _ (by decide)⟩

theorem rank_three_dvd {p s : ℕ} (hp : p.Prime) (le : p ≤ 18)
    (hz : z.norm = -1) (hy : z.im = 1) (hs : 2 ≤ s) (h2 : 2 < p) (e : (17:ℤ)^s ∣ (z^p).im) : p=3 := by
  let a : Fin 289 := ⟨(z.re%289).toNat,by omega⟩
  have ha : z.re ≡ a.val [ZMOD 289] := by
    change z.re ≡ (↑(z.re%289).toNat:ℤ) [ZMOD 289]
    rw [Int.toNat_of_nonneg (by omega)]
    exact (Int.mod_modEq _ _).symm
  have r := (lucas_eq hz hy ha p).1
  rw [Int.modEq_iff_dvd] at r
  have d1 : 289 ∣ (17:ℤ)^s := pow_dvd_pow (17:ℤ) hs
  have d2 := (dvd_sub_left (d1.trans e)).mp r
  have b := (lucas_small a.val p).1
  by_contra ne
  exact tiny_rank ⟨p,by omega⟩ hp h2 ne a (show (lucas a.val p).1 = 0 by omega)


theorem rank_three {p s : ℕ} (hp : p.Prime) (le : p ≤ 18)
    (hz : z.norm = -1) (hy : z.im = 1) (hs : 2 ≤ s) (e : (z^p).im = 17^s) : p=3 := by
  have h2 : 2 < p := by
    by_contra! h
    rw [show p = 2 by have := hp.two_le; omega,sq,im_mul] at e
    have odd : Odd ((17:ℤ)^s) := (by decide : Odd (17:ℤ)).pow
    obtain ⟨k,hk⟩ := odd
    rw [hy] at e
    omega
  exact rank_three_dvd hp le hz hy hs h2 (dvd_of_eq e.symm)

theorem not17 (k : ℕ) (hk : 0 < k) (hu : k ≤ 18) (s : ℕ) (hs : 0 < s) :
    ((⟨4,1⟩ : ℤ√17)^k).im ≠ 17^s := by
  have h : ∀ n : Fin 19, 0 < n.val →
      ((⟨4,1⟩ : ℤ√17)^n.val).im ≠ 17 ∧ ¬289 ∣ ((⟨4,1⟩ : ℤ√17)^n.val).im := by
    decide +kernel
  obtain ⟨a,b⟩ := h ⟨k,by omega⟩ hk
  intro he
  rcases eq_or_lt_of_le (show 1 ≤ s from hs) with rfl | h2
  · exact a he
  · exact b (he.symm ▸ (show (289:ℤ) ∣ 17^s from pow_dvd_pow (17:ℤ) h2))

theorem no17pell (z : ℤ√17) (hz : z.norm = -1) (hx : 0 < z.re)
    {s : ℕ} (hs : 0 < s) (hi : z.im = 17^s) : False := by
  obtain ⟨g,w,k,hg,hw,u,v,hk,hsq,e⟩ := generator (by decide) hz hx
    (by rw [hi]; positivity)
  subst z
  have le := index_bound (by decide) hw u v hk hs hi
  have b : (w^2).re ≤ 33 := by
    rw [hsq]
    exact hg.x_le_x (a:=Solution₁.mk 33 8 (by decide)) (by decide)
  rw [sq,re_mul] at b
  rw [norm_def] at hw
  have w1 : w.im = 1 := by nlinarith
  have w4 : w.re = 4 := by rw [w1] at hw; nlinarith
  have we : w = ⟨4,1⟩ := Zsqrtd.ext w4 w1
  rw [we] at hi
  exact not17 k hk le s hs hi

theorem not17power {x : ℤ} {s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = 17^s) : False := by
  have odd : s%2 = 1 := by
    by_contra h
    let y := (17:ℤ)^(s/2)
    have hy : 0 < y := by unfold y; positivity
    have e : x^2+1 = y^2 := by
      rw [eq]; unfold y; rw [← pow_mul]; congr 1; omega
    have hlt : x < y := by nlinarith
    nlinarith
  apply no17pell (⟨x,17^(s/2)⟩ : ℤ√17) _ hx (show 0 < s/2 by omega) rfl
  simp only [norm_def, ← sq, mul_assoc, ← pow_mul]
  rw [← pow_succ', show s/2*2+1 = s by omega]
  linarith


theorem exact_index (hd : 0 < d) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (eq : (z^k).im = 17^s) : k = 1 := by
  by_contra ne
  have bd := index_bound hd hz hx hy hk (by omega) eq
  obtain ⟨p,hp,⟨m,hm⟩⟩ := Nat.exists_prime_and_dvd ne
  have pm : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hk)
  have pl : p ≤ 18 := le_trans (Nat.le_of_dvd hk ⟨m,hm⟩) bd
  let w := z^m
  have hwp : w^p = z^k := by unfold w; rw [← pow_mul, mul_comm, ← hm]
  have ep : (w^p).im = 17^s := by rwa [hwp]
  obtain ⟨r,i⟩ := growth hd hx hy m
  have wx : 0 < w.re := lt_of_lt_of_le (by decide) r
  have wy : 0 < w.im := lt_of_lt_of_le (by positivity) i
  have wn : w.norm^2 = 1 := norm_sq_pow hz m
  have wi : w.im = 1 := by
    have div : w.im.toNat ∣ 17^s := by
      rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg wy.le]
      push_cast
      rw [← ep]; exact im_dvd w p
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).mp div
    cases j with
    | zero => simp at hj; omega
    | succ j =>
      have div' : 17 ∣ w.im := by
        have : 17 ∣ w.im.toNat := hj.symm ▸ dvd_pow_self _ (by omega)
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg wy.le] at this
        exact this
      exact False.elim (prime_step hd wn wx wy div' hp ep)
  have me : m = 1 := by
    change (m:ℤ)*z.im ≤ w.im at i
    nlinarith
  have wh : w.norm = -1 := by simpa [w,me] using hz
  have pe := rank_three hp pl wh wi hs ep
  rw [pe, pow_succ w 2, sq, im_mul, re_mul, im_mul, wi] at ep
  rw [norm_def,wi] at wh
  apply not17power (x:=2*w.re) (by positivity) hs
  linear_combination ep + wh

theorem fundamental (hd : 1 < d) (hz : z.norm = -1) (hx : 0 < z.re)
    {s : ℕ} (hs : 2 ≤ s) (hy : z.im = 17^s) :
    ∃ g : Solution₁ d, IsFundamental g ∧ (g : ℤ√d) = z^2 := by
  obtain ⟨g,w,k,hg,hw,u,v,hk,hsq,e⟩ := generator hd hz hx
    (by rw [hy]; positivity)
  have ke := exact_index (by omega) hw u v hk hs (by rwa [e])
  rw [ke,pow_one] at e
  exact ⟨g,hg,hsq.symm.trans (congrArg (·^2) e)⟩


theorem pell_bound {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = D * (17^s)^2) :
    17^s ≤ (2*D.sqrt+1)^((D.sqrt+1)*(2*D.sqrt)) := by
  let z : ℤ√(D:ℤ) := ⟨x,17^s⟩
  have hx' : 0 < z.re := Int.natCast_pos.mpr hx
  have he : (x:ℤ)^2+1 = (D:ℤ)*((17:ℤ)^s)^2 := by exact_mod_cast eq
  have hz : z.norm = -1 := by
    simp only [z,norm_def]; nlinarith
  have hd : 1 < (D:ℤ) := by
    by_contra! h
    have hn : D ≤ 1 := by omega
    interval_cases D
    · simp at eq
    · rw [Nat.cast_one, one_mul, ← pow_mul] at he
      exact not17power (by positivity) (by omega) he
  obtain ⟨g,hg,eg⟩ := fundamental hd hz hx' hs rfl
  let a : ℤ := D.sqrt
  have h₁ : a^2 < (D:ℤ) := by
    have h : a*a ≤ (D:ℤ) := by unfold a; exact_mod_cast Nat.sqrt_le D
    rw [sq]
    exact lt_of_le_of_ne h (fun e => hg.d_nonsquare ⟨a,e.symm⟩)
  have h₂ : (D:ℤ) < (a+1)^2 := by
    unfold a; rw [sq]; exact_mod_cast Nat.lt_succ_sqrt D
  have ha : 0 < a := by
    have an : 0 ≤ a := by unfold a; positivity
    by_contra! h
    rw [show a=0 by omega] at h₂
    norm_num at h₂; omega
  have lo : ((17:ℤ)^s)^2 ≤ g.x := by
    change _ ≤ (g:ℤ√(D:ℤ)).re
    rw [eg,sq z,re_mul]
    simp only [z]
    nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg ((17:ℤ)^s))]
  have b := lo.trans (Reduced.fund_bound ha h₁ h₂ hg)
  have r := le_of_sq_le_sq b (by positivity)
  simp only [a, Int.toNat_natCast] at r
  exact_mod_cast r


theorem cofactor_bound {x n M : ℕ} (hx : 0 < x) (hn : 4 ≤ n)
    (eq : x^2+1 = 17^n * M) :
    let t := (17^(n%2)*M).sqrt
    n/2 < (Nat.log 17 (2*t+1)+1)*((t+1)*(2*t)) := by
  let D := 17^(n%2)*M
  let t := D.sqrt
  let e := (t+1)*(2*t)
  have h : 17^(n/2) ≤ (2*t+1)^e := by
    apply pell_bound hx (by omega)
    rw [eq]; unfold D
    rw [← pow_mul,mul_right_comm,← pow_add,show n%2+n/2*2=n by omega]
  have he : 0 < e := by
    by_contra! hn'
    rw [show e = 0 by omega,pow_zero] at h
    exact h.not_gt (one_lt_pow₀ (by decide) (by omega))
  have b := h.trans_lt (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self
    (by decide : 1 < 17) (2*t+1)) he.ne')
  rw [← pow_mul] at b
  exact lt_of_not_ge (fun hle => b.not_ge (Nat.pow_le_pow_right (by decide) hle))

theorem numeric_bound {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n)
    (eq : x^2+1 = 17^n * M) : 6500000 < 17^(n%2)*M := by
  have h := cofactor_bound hx (by omega) eq
  by_contra! hle
  let t := (17^(n%2)*M).sqrt
  have ht : t ≤ 2549 := (Nat.sqrt_le_sqrt hle).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  have l : Nat.log 17 (2*t+1) ≤ 3 :=
    (Nat.log_mono_right (show 2*t+1 ≤ 5100 by omega)).trans (by decide)
  have k : n/2 < (3+1)*((2549+1)*(2*2549)) :=
    h.trans_le (Nat.mul_le_mul (Nat.add_le_add_right l _)
      (Nat.mul_le_mul (Nat.add_le_add_right ht _) (Nat.mul_le_mul_left _ ht)))
  omega

end OMA.A274721.PellAux
