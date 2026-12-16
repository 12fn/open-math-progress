import SRScale
open Finset OMA.S_oeis_a268298
namespace A268298

def srPair (p y : ℕ) : Prop := (p=311 ∧ y=3089231176) ∨ (p=347 ∧ y=3449247685)

lemma sr_pair_cert {p y : ℕ} (hs : srPair p y) :
    |entDiff 1 p 10000000 y| ≤ 100 := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa only [Nat.cast_ofNat] using entropy_abs_cert (by decide) (by decide) (by decide)
      (by decide) (by decide) sr_cert311
  · simpa only [Nat.cast_ofNat] using entropy_abs_cert (by decide) (by decide) (by decide)
      (by decide) (by decide) sr_cert347

lemma sr_delta {p q t k y : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : srPair p y)
    (ht : t=3^(k+1)) (hpt : p<t) (htq : t<q)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t) (he : a (3^k*(p*q))=1) :
    |10000000*(q:ℝ)-t*y| ≤ 10000000*Real.log (2*(t*p*q:ℕ):ℝ)+25*t := by
  have h0 : 256 ≤ p := by unfold srPair at hs;omega
  have ht0 : 0<t := by omega
  have h1 := sr_entropy hp hq h0 ht hpt htq hl he
  have h2 := sr_pair_cert hs
  have h3 : (p:ℝ)*t-3*t ≤ q := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show p*t ≤ q+3*t by rw [mul_comm p];omega)
  have h4 : (q:ℝ)<p*t := by exact_mod_cast (show q<p*t by rw [mul_comm];omega)
  have h5 := sr_scale (show 256 ≤ (p:ℝ) by exact_mod_cast h0)
    (by norm_num : (0:ℝ)<10000000)
    (show ((p:ℝ)-3)*10000000 ≤ y by rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num)
    (by rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num)
    (by positivity : 0<(t:ℝ)) (by rw [sub_mul];exact h3) h4
  linarith only [h1,h5,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) t)]

lemma sr_delta_nat {t q y r : ℕ} (h : |10000000*(q:ℝ)-t*y| ≤ r) :
    10000000*q ≤ t*y+r ∧ t*y ≤ 10000000*q+r := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  constructor
  · exact_mod_cast (show (10000000:ℝ)*q ≤ t*y+r by linarith)
  · exact_mod_cast (show (t:ℝ)*y ≤ 10000000*q+r by linarith)

lemma sr_quotient {p t q y : ℕ} (hs : srPair p y) (ht : 177147 ≤ t)
    (h : |10000000*(q:ℝ)-t*y| ≤ 2525*t) :
    (p*q+1)/t=96075 ∨ (p*q+1)/t=119688 := by
  have hd := sr_delta_nat (r:=2525*t) (by push_cast;exact h)
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left;apply Nat.div_eq_of_lt_le <;> omega
  · right;apply Nat.div_eq_of_lt_le <;> omega

lemma sr_delta_large {p q t k y : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : srPair p y)
    (ht : t=3^(k+1)) (hpt : p<t) (htq : t<q)
    (hl : 2*t<t*p+1-q) (hu : 2*(t*p+1-q)<5*t) (he : a (3^k*(p*q))=1) :
    t<177147 := by
  have h := sr_delta hp hq hs ht hpt htq hl hu he
  unfold srPair at hs
  by_contra! hf
  have hg := sr_log_large (p:=p) (by omega) (by omega) hq.pos (by rw [mul_comm];omega) hf
  have hc := sr_quotient hs hf (by linarith only [h,hg] : |10000000*(q:ℝ)-t*y| ≤ 2525*t)
  have hm := rel_middle hp hq (by omega) ht hpt htq hl hu he
  have h3 : ¬3 ∣ q := fun hd => (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd)
  have h9 : p%9=5 := by omega
  have := middle_no_six h9 h3 hm
  have := middle_no_nine h9 h3 hm
  omega
