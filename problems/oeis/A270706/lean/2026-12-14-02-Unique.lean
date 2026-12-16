import Arithmetic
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
