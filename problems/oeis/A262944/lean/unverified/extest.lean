import Mathlib
namespace QuarticShift

namespace Sieve

open Finset
open scoped BigOperators
noncomputable section

lemma primorialDiv (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    (∏ p ∈ s, p^(n/p)) ∣ n.factorial := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hpp := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hco : (p^(n/p)).Coprime (∏ q ∈ s, q^(n/q)) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact ((Nat.coprime_primes hpp (hs' q hq)).mpr
        (show p ≠ q from fun h => hp (h.symm ▸ hq))).pow _ _
    apply hco.mul_dvd_of_dvd_of_dvd _ (ih hs')
    rw [hpp.pow_dvd_iff_le_factorization (Nat.factorial_pos n).ne',
      Nat.factorization_factorial hpp (show Nat.log p n < Nat.log p n + 2 by omega)]
    have ht := single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
    simpa using ht

lemma logSum (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (n : ℕ) :
    ∑ p ∈ s, (↑(n/p):ℝ) * Real.log p ≤ (n:ℝ) * Real.log n := by
  have hnat : (∏ p ∈ s, p^(n/p)) ≤ n^n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) (primorialDiv s hs n)).trans (Nat.factorial_le_pow n)
  have hp : 0 < (∏ p ∈ s, p^(n/p)) := prod_pos (fun p h => pow_pos (hs p h).pos _)
  have h := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hnat)
  rw [Nat.cast_prod, Real.log_prod, Nat.cast_pow, Real.log_pow] at h
  · simpa only [Nat.cast_pow,Real.log_pow] using h
  · intro p h
    exact_mod_cast (pow_pos (hs p h).pos (n/p)).ne'

lemma sumWeights {s : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) (w : ℕ → ℝ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ z < p ∧ p ≤ z^2 ∧ w p * p ≤ 32) :
    ∑ p ∈ s, w p ≤ 128 := by
  have hz' : (1:ℝ) < z := by exact_mod_cast (show 1 < z by omega)
  have hl := Real.log_pos hz'
  have hz2 : (0:ℝ) < (z:ℝ)^2 * Real.log z := by positivity
  apply le_of_mul_le_mul_right _ hz2
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ s, 64*((↑(z^2/p):ℝ) * Real.log p) := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hzp,hpz,hw⟩ := hs p h
      have hn : z^2 ≤ 2*(z^2/p)*p := by
        have hh := Nat.lt_mul_div_succ (z^2) hp.pos
        have ha := Nat.le_div_iff_mul_le hp.pos |>.mpr (show 1*p ≤ z^2 by simpa using hpz)
        nlinarith
      have ht : (z:ℝ)^2 ≤ 2*(↑(z^2/p):ℝ)*p := by exact_mod_cast hn
      have hlog := Real.log_le_log (show (0:ℝ) < z by linarith) (Nat.cast_le.mpr hzp.le)
      have hh : w p * (z:ℝ)^2 ≤ 64*(↑(z^2/p):ℝ) := by
        apply le_of_mul_le_mul_right _ (show (0:ℝ) < p by exact_mod_cast hp.pos)
        nlinarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (z:ℝ))]
      calc
        _ = w p * (z:ℝ)^2 * Real.log z := by ring
        _ ≤ 64*(↑(z^2/p):ℝ)*Real.log p :=
          mul_le_mul hh hlog hl.le (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      have h := logSum s (fun p h => (hs p h).1) (z^2)
      rw [Nat.cast_pow,Real.log_pow] at h
      norm_num at h
      linarith

def rate (p : ℕ) : ℝ := if p < 41 then 6 else 4

lemma rate_pos (p : ℕ) : 0 < rate p := by unfold rate;split <;> norm_num

def width (p : ℕ) : ℕ := if p < 41 then 4 else 8
lemma width_le (p : ℕ) : width p ≤ 8 := by unfold width; split <;> decide
lemma width_ge (p : ℕ) : 4 ≤ width p := by unfold width; split <;> decide

def T (w : ℕ → ℝ) (z : ℕ) (s : Finset ℕ) : ℝ :=
  ∏ p ∈ s with z < p, (1+rate p*w p)

def V (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1-w p)

def Correct (w : ℕ → ℝ) (z : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ z^2 ∧ 0 ≤ w p ∧ w p*p ≤ width p

lemma tBound {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hz : 2 ≤ z) (hs : Correct w z s) :
    T w z s ≤ 2^192 := by
  have hsum := sumWeights (s := s.filter (z < ·)) hz (fun p => rate p * w p) (fun p h => by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨hp,_,h3,_,h4⟩ := hs p h1
    refine ⟨hp,h2,h3,?_⟩
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left h4 (rate_pos p).le)
    unfold rate width; split <;> norm_num)
  calc
    _ ≤ ∏ p ∈ s with z < p, Real.exp (rate p*w p) := by
      apply prod_le_prod
      · intro p h
        have := (hs p (mem_filter.mp h).1).2.2.2.1
        have := rate_pos p
        positivity
      · intro p _
        linarith [Real.add_one_le_exp (rate p*w p)]
    _ ≤ Real.exp 128 := by
      rw [← Real.exp_sum,Real.exp_le_exp]; exact hsum
    _ ≤ 2^192 := by
      rw [show (128:ℝ) = ↑(64:ℕ)*2 by norm_num,Real.exp_nat_mul]
      have h := pow_le_pow_left₀ (Real.exp_pos 2).le
        (show Real.exp 2 ≤ 8 by
          rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
          nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]) 64
      exact h.trans_eq (by norm_num)

lemma admissible {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 ∧ 3 ≤ rate p * (1-w p) := by
  obtain ⟨_,h,_,hh,hw⟩ := hs p hp
  by_cases hl : p < 41
  · rw [width,if_pos hl] at hw
    rw [rate,if_pos hl]
    have h' : (11:ℝ) ≤ p := by exact_mod_cast h
    norm_num at hw
    constructor <;> nlinarith
  · rw [width,if_neg hl] at hw
    rw [rate,if_neg hl]
    have h' : (41:ℝ) ≤ p := by exact_mod_cast le_of_not_gt hl
    norm_num at hw
    constructor <;> nlinarith

lemma half {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s)
    {p} (hp : p ∈ s) : w p ≤ 1/2 := (admissible hs hp).1

lemma largeFactor (r w : ℝ) (hw : 0 ≤ w) (hr : 3 ≤ r*(1-w)) :
    1 + 2*w ≤ (1+r*w)*(1-w) := by linarith [mul_le_mul_of_nonneg_left hr hw]

lemma vPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < V w s :=
  prod_pos (fun _ hp => by linarith [half hs hp])

lemma tPos {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) : 0 < T w z s := by
  apply prod_pos
  intro p hp
  have := (hs p (mem_filter.mp hp).1).2.2.2.1
  have := rate_pos p
  positivity

lemma compareV {w : ℕ → ℝ} {z : ℕ} {s : Finset ℕ} (hs : Correct w z s) :
    V w (s.filter (· ≤ z)) ≤ T w z s * V w s := by
  let L := s.filter (z < ·)
  let S := s.filter (· ≤ z)
  have hmain : 1 ≤ T w z s * V w L := by
    unfold T V
    rw [← prod_mul_distrib]
    calc
      _ = ∏ _p ∈ L, (1:ℝ) := by simp
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => by norm_num)
        intro p hp
        have hp' := (mem_filter.mp hp).1
        have hw := (hs p hp').2.2.2.1
        linarith [largeFactor _ _ hw (admissible hs hp').2]
  have he : V w s = V w L * V w S := by
    simpa only [V,L,S,not_lt] using
      (prod_filter_mul_prod_filter_not s (z < ·) (fun p => 1-w p)).symm
  have hS : Correct w z S := fun p hp => hs p (mem_filter.mp hp).1
  rw [he,← mul_assoc]
  exact le_mul_of_one_le_left (vPos hS).le hmain

abbrev Event := ℕ → ℕ → Bool

def rejected (F : Event) (u P : Finset ℕ) : Finset ℕ :=
  u.filter (fun i => ∀ p ∈ P, F p i = true)

def sift (F : Event) (u P : Finset ℕ) : Finset ℕ :=
  u.filter (fun i => ∀ p ∈ P, F p i = false)

def Approx (F : Event) (w : ℕ → ℝ) (u P : Finset ℕ) (X D : ℝ) : Prop :=
  ∀ Q ⊆ P, |((rejected F u Q).card:ℝ) - X*(∏ p ∈ Q, w p)| ≤ D*(∏ p ∈ Q, (p:ℝ)*w p)

lemma restrictApprox {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {p : ℕ} {X D : ℝ}
    (ha : Approx F w u (insert p P) X D) (hp : p ∉ P) :
    Approx F w (u.filter (fun i => F p i)) P (X*w p) (D*(p*w p)) := by
  intro Q hQ
  have hpQ : p ∉ Q := fun h => hp (hQ h)
  have hh := ha (insert p Q) (insert_subset_insert p hQ)
  have he : rejected F u (insert p Q) = rejected F (u.filter (fun i => F p i)) Q := by
    ext i
    simp [rejected,and_assoc]
  rwa [he,prod_insert hpQ,prod_insert hpQ,← mul_assoc,← mul_assoc] at hh

lemma siftDiff (F : Event) (u P : Finset ℕ) (p : ℕ) :
    ((sift F u (insert p P)).card:ℝ) =
      (sift F u P).card - ((sift F (u.filter (fun i => F p i)) P).card : ℝ) := by
  have he : sift F u (insert p P) = (sift F u P).filter (fun i => ¬F p i = true) := by
    ext i
    simp [sift,and_comm,and_left_comm]
  have he' : sift F (u.filter (fun i => F p i)) P = (sift F u P).filter (fun i => F p i) := by
    ext i
    simp [sift,and_assoc,and_comm]
  rw [he,he',eq_sub_iff_add_eq,add_comm,← Nat.cast_add,card_filter_add_card_filter_not]

def Estimate (z : ℕ) : Prop :=
  ∀ (F : Event) (w : ℕ → ℝ) (P : Finset ℕ), Correct w z P →
    ∀ (k : ℕ) (u : Finset ℕ) (X D : ℝ), 0 ≤ D → D*((z:ℝ)^2)^(200+k) ≤ X →
      Approx F w u P X D →
      2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w z P*(X*V w P)

lemma estimateTwo : Estimate 2 := by
  intro F w P hP k u X D hD hX ha
  have he : P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,h1,h2,_⟩ := hP p hp
    norm_num at h2
    omega
  subst P
  have hd := ha ∅ (by simp)
  simp [rejected] at hd
  simp [sift,V,T]
  have hl : (2:ℝ)^k ≤ ((↑(2:ℕ) : ℝ)^2)^(200+k) := by
    calc
      _ ≤ (4:ℝ)^k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by norm_num; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hx : 0 ≤ X := le_trans (by positivity) hX
  nlinarith [mul_le_mul hl hd (abs_nonneg _) (by positivity)]

lemma estimateSmall {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w b P)
    {k : ℕ} {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X) (ha : Approx F w u P X D) :
    2^k * |((sift F u P).card:ℝ) - X*V w P| ≤ X*V w P := by
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hm := mul_nonneg hX (vPos hs).le
  have hh : D*((b:ℝ)^2)^(200+(200+2*k)) ≤ X := by
    rw [Nat.cast_pow,← pow_mul] at hx
    rw [← pow_mul]
    rw [show 2*(200+(200+2*k)) = 2*(2*(200+k)) by omega, pow_mul (b:ℝ) 2]
    exact hx
  have hf := ih F w P hs (200+2*k) u X D hd hh ha
  have hl : 2*T w b P ≤ (2:ℝ)^(200+k) := by
    calc
      _ ≤ (2:ℝ)^193 := by linarith [tBound hb hs]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(200+k) by positivity)
  rw [← mul_assoc,← pow_add,show 200+k+k = 200+2*k by omega]
  exact hf.trans (mul_le_mul_of_nonneg_right hl hm)

lemma estimateStart {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b)
    {F : Event} {w : ℕ → ℝ} {P : Finset ℕ} (hs : Correct w (b^2) P)
    {u : Finset ℕ} {X D : ℝ} (hd : 0 ≤ D)
    (hx : D*((↑(b^2:ℕ):ℝ)^2)^(200+0) ≤ X) (ha : Approx F w u P X D) :
    2^0 * |((sift F u P).card:ℝ) - X*V w P| ≤ 2*T w (b^2) P*(X*V w P) := by
  let S := P.filter (· ≤ b^2)
  have hS : Correct w b S := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4,_,h5⟩ := hs p h1
    exact ⟨h3,h4,h2,h5⟩
  have hsub : S ⊆ P := filter_subset _ _
  have ha' : Approx F w u S X D := fun Q hQ => ha Q (hQ.trans hsub)
  have h := estimateSmall hb ih hS hd hx ha'
  rw [pow_zero,one_mul] at h ⊢
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hv := mul_le_mul_of_nonneg_left (compareV hs) hX
  change X*V w S ≤ _ at hv
  have hle : ((sift F u P).card:ℝ) ≤ (sift F u S).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hiu,hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hiu,fun p hp => hi' p (hsub hp)⟩
  have ht : 1 ≤ T w (b^2) P := by
    unfold T
    calc
      _ = ∏ _p ∈ P.filter (b^2 < ·), (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ => by norm_num) (fun p hp => by
        exact le_add_of_nonneg_right (mul_nonneg (rate_pos p).le (hs p (mem_filter.mp hp).1).2.2.2.1))
  have hm := mul_nonneg hX (vPos hs).le
  rw [abs_le] at h ⊢
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht hm,
      Nat.cast_nonneg (α := ℝ) (sift F u P).card]
  · linarith

lemma combine {r x y X T w V : ℝ} {k : ℕ}
    (h1 : 2^(k+1)*|x-X*V| ≤ 2*T*(X*V))
    (h2 : 2^k*|y-X*w*V| ≤ 2*T*(X*w*V))
    (hw : 0 ≤ w) (hl : 3 ≤ r*(1-w)) :
    2^(k+1)*|x-y-X*((1-w)*V)| ≤ 2*((1+r*w)*T)*(X*((1-w)*V)) := by
  have hp : 0 ≤ 2*T*(X*V) := le_trans (by positivity) h1
  have hc : 1+2*w ≤ (1+r*w)*(1-w) := largeFactor _ _ hw hl
  rw [show x-y-X*((1-w)*V) = (x-X*V)-(y-X*w*V) by ring]
  calc
    _ ≤ 2^(k+1)*(|x-X*V|+|y-X*w*V|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ (1+2*w)*(2*T*(X*V)) := by rw [pow_succ] at h1 ⊢;linarith
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hc hp]

lemma estimateStep {b : ℕ} (hb : 2 ≤ b) (ih : Estimate b) : Estimate (b^2) := by
  intro F w P
  induction P using Finset.induction_on_max with
  | empty =>
    intro _ k u X D hd hx ha
    have h := estimateSmall hb ih (show Correct w b ∅ by simp [Correct]) hd hx ha
    have hX : 0 ≤ X := le_trans (by positivity) hx
    simp only [T,V,filter_empty,prod_empty,mul_one] at h ⊢
    linarith
  | insert p s hmax rec =>
    intro hs k u X D hd hx ha
    have hp : p ∉ s := fun h => lt_irrefl p (hmax p h)
    have hX : 0 ≤ X := le_trans (by positivity) hx
    by_cases hsmall : p ≤ b^2
    · have hh : Correct w b (insert p s) := by
        intro q hq
        obtain ⟨h1,h2,_,h3⟩ := hs q hq
        refine ⟨h1,h2,?_,h3⟩
        rcases mem_insert.mp hq with rfl|h
        · exact hsmall
        · exact (hmax q h).le.trans hsmall
      have h := estimateSmall hb ih hh hd hx ha
      have he : (insert p s).filter (b^2 < ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact (mem_filter.mp hq).2.not_ge (hh q (mem_filter.mp hq).1).2.2.1
      rw [T,he,prod_empty,mul_one]
      linarith [mul_nonneg hX (vPos hh).le]
    cases k with
    | zero => exact estimateStart hb ih hs hd hx ha
    | succ k =>
      have hc : Correct w (b^2) s := fun q h => hs q (mem_insert_of_mem h)
      have has : Approx F w u s X D := fun Q h => ha Q (h.trans (subset_insert _ _))
      obtain ⟨_,_,hpb,hw,_⟩ := hs p (mem_insert_self _ _)
      have h1 := rec hc (k+1) u X D hd hx has
      have hx' : D*(p*w p)*((↑(b^2:ℕ):ℝ)^2)^(200+k) ≤ X*w p := by
        have he : (p:ℝ) ≤ (↑(b^2:ℕ):ℝ)^2 := by exact_mod_cast hpb
        calc
          _ = D*((↑(b^2:ℕ):ℝ)^2)^(200+k)*p*w p := by ring
          _ ≤ D*((↑(b^2:ℕ):ℝ)^2)^(200+k)*((↑(b^2:ℕ):ℝ)^2)*w p := by gcongr
          _ ≤ _ := by rw [mul_assoc D,← pow_succ];exact mul_le_mul_of_nonneg_right hx hw
      have h2 := rec hc k _ _ _ (by positivity) hx' (restrictApprox ha hp)
      have ht : T w (b^2) (insert p s) = (1+rate p*w p)*T w (b^2) s := by
        rw [T,T,filter_insert,if_pos (lt_of_not_ge hsmall),prod_insert]
        simp [hp]
      have hv : V w (insert p s) = (1-w p)*V w s := prod_insert hp
      rw [ht,hv,siftDiff]
      exact combine h1 h2 hw (admissible hs (mem_insert_self _ _)).2

lemma ceiling (Z : ℕ) (hz : 2 ≤ Z) : ∃ b, 2 ≤ b ∧ b ≤ Z ∧ Z ≤ b^2 ∧ Estimate b := by
  let f (j : ℕ) := 2^(2^j)
  have hs (j) : f (j+1) = (f j)^2 := by dsimp [f]; rw [pow_succ, pow_mul]
  have hb (j) : 2 ≤ f j ∧ Estimate (f j) := by
    induction j with
    | zero => exact ⟨by decide,estimateTwo⟩
    | succ j ih =>
      rw [hs];exact ⟨ih.1.trans (Nat.le_self_pow (by decide) _),estimateStep ih.1 ih.2⟩
  have he : ∃ j, Z ≤ (f j)^2 := by
    refine ⟨Z,?_⟩
    exact (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2^Z)).le).trans
      (Nat.le_self_pow (by decide) _)
  refine ⟨f (Nat.find he),(hb _).1,?_,Nat.find_spec he,(hb _).2⟩
  cases ht : Nat.find he with
  | zero => exact hz
  | succ j =>
    rw [hs]
    exact le_of_not_ge (Nat.find_min he (show j < Nat.find he by omega))

set_option exponentiation.threshold 1024 in
lemma positive {F : Event} {w : ℕ → ℝ} {u P : Finset ℕ} {Z X : ℕ}
    (hz : 2 ≤ Z)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ 0 ≤ w p ∧ w p*p ≤ width p)
    (hx : Z^800 ≤ X) (ha : Approx F w u P X 1) : (sift F u P).Nonempty := by
  obtain ⟨b,hb,hbz,hzb,he⟩ := ceiling Z hz
  have hc : Correct w b P := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    exact ⟨h1,h2,h3.trans hzb,h4⟩
  have hsize : 1*((b:ℝ)^2)^(200+200) ≤ (X:ℝ) := by
    rw [one_mul,← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left hbz 800).trans hx
  have h := he F w P hc 200 u X 1 (by norm_num) hsize ha
  have hZ : 0 < Z := by omega
  have hX : 0 < (X:ℝ) := by exact_mod_cast (pow_pos hZ 800).trans_le hx
  have hv := mul_pos hX (vPos hc)
  by_contra hf
  rw [not_nonempty_iff_eq_empty.mp hf,card_empty,Nat.cast_zero,zero_sub,abs_neg,abs_of_pos hv] at h
  have ht := le_of_mul_le_mul_right h hv
  linarith [tBound hb hc]

lemma combineCongr {x a : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∀ p ∈ s, x ≡ a [MOD p]) : x ≡ a [MOD ∏ p ∈ s, p] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hp' := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hco : p.Coprime (∏ q ∈ s,q) := Nat.Coprime.prod_right
      (fun q hq => (Nat.coprime_primes hp' (hs' q hq)).mpr
        (fun h => hp (h.symm ▸ hq)))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
      ⟨h p (mem_insert_self _ _),ih hs' (fun q hq => h q (mem_insert_of_mem hq))⟩

lemma residueError (N m a : ℕ) (hm : 0 < m) :
    |(((range N).filter (fun x => x ≡ a [MOD m])).card:ℝ) - N/(m:ℝ)| ≤ 1 := by
  let s := (range N).filter (fun x => x ≡ a [MOD m])
  have he (x) (hx : x ∈ s) : m*(x/m)+a%m = x := by
    have h : x%m = a%m := (mem_filter.mp hx).2
    rw [← h,Nat.div_add_mod]
  have h1 : s.card ≤ N/m+1 := by
    rw [← card_range (N/m+1)]
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hx).1).le))
    · intro x hx y hy hh
      change x/m = y/m at hh
      have htt := he x hx
      rwa [hh,he y hy,eq_comm] at htt
  have h2 : N/m ≤ s.card := by
    rw [← card_range (N/m)]
    apply card_le_card_of_injOn (fun j => m*j+a%m)
    · intro j hj
      have hj' := mem_range.mp hj
      have hle := Nat.mul_le_mul_left m (show j+1 ≤ N/m from hj')
      rw [mul_add,mul_one] at hle
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · dsimp
        have := Nat.mod_lt a hm
        have := Nat.mul_div_le N m
        omega
      · simp [Nat.ModEq,Nat.add_mod]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hb1 : (↑(N/m):ℝ) ≤ N/(m:ℝ) := (le_div_iff₀ hm').mpr
    (by exact_mod_cast Nat.div_mul_le_self N m)
  have hb2 : (N:ℝ)/m < (↑(N/m):ℝ)+1 := (div_lt_iff₀ hm').mpr (by
    rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ N hm)
  change |(s.card:ℝ)-N/m| ≤ 1
  rw [abs_le]
  have ha : (s.card:ℝ) ≤ ↑(N/m) + (1:ℝ) := by exact_mod_cast h1
  have hb : (↑(N/m):ℝ) ≤ s.card := by exact_mod_cast h2
  constructor <;> linarith

abbrev Residues := (p : ℕ) → Finset (ZMod p)

def event (A : Residues) (p i : ℕ) : Bool := decide ((i:ZMod p) ∈ A p)
def weight (A : Residues) (p : ℕ) : ℝ := ((A p).card:ℝ) / p

def tuple (Q : Finset ℕ) (i : ℕ) : (p : ℕ) → p ∈ Q → ZMod p :=
  fun p _ => (i:ZMod p)

lemma tupleError (N : ℕ) (Q : Finset ℕ) (hs : ∀ p ∈ Q, Nat.Prime p)
    (t : (p : ℕ) → p ∈ Q → ZMod p) :
    |(((range N).filter (fun i => tuple Q i = t)).card:ℝ) - N/((∏ p ∈ Q, p : ℕ):ℝ)| ≤ 1 := by
  classical
  let r (p : ℕ) := if hp : p ∈ Q then (t p hp).val else 0
  have hn (p) (hp : p ∈ Q) : id p ≠ 0 := (hs p hp).ne_zero
  have hc : (↑Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
    fun p hp q hq h => (Nat.coprime_primes (hs p hp) (hs q hq)).mpr h
  obtain ⟨a,ha⟩ := Nat.chineseRemainderOfFinset r id Q hn hc
  have he (p) (hp : p ∈ Q) : (a:ZMod p) = t p hp := by
    let : NeZero p := ⟨hn p hp⟩
    have hv := (ZMod.natCast_eq_natCast_iff a (r p) p).mpr (ha p hp)
    rwa [show r p = (t p hp).val by simp [r,hp],ZMod.natCast_zmod_val] at hv
  have hm : 0 < ∏ p ∈ Q, p := prod_pos (fun p hp => (hs p hp).pos)
  have hfilter : (range N).filter (fun i => tuple Q i = t) =
      (range N).filter (fun i => i ≡ a [MOD ∏ p ∈ Q, p]) := by
    apply filter_congr
    intro i _
    constructor
    · intro h
      apply combineCongr hs
      intro p hp
      rw [← ZMod.natCast_eq_natCast_iff,he p hp]
      exact congrFun (congrFun h p) hp
    · intro h
      funext p hp
      have h' := h.of_dvd (dvd_prod_of_mem (fun q => q) hp)
      exact ((ZMod.natCast_eq_natCast_iff i a p).mpr h').trans (he p hp)
  rw [hfilter]
  exact residueError N _ a hm

lemma approximation (A : Residues) (N : ℕ) (P : Finset ℕ)
    (hs : ∀ p ∈ P, Nat.Prime p) : Approx (event A) (weight A) (range N) P N 1 := by
  classical
  intro Q hQ
  let f := tuple Q
  let T := Q.pi A
  let M : ℝ := ((∏ p ∈ Q, p : ℕ) : ℝ)
  have he : rejected (event A) (range N) Q = (range N).filter (fun i => f i ∈ T) := by
    apply filter_congr
    intro i _
    simp [f,T,tuple,event,mem_pi]
  have hw : (N:ℝ) * (∏ p ∈ Q, weight A p) = ∑ _ ∈ T, (N:ℝ)/M := by
    simp only [weight,prod_div_distrib,sum_const,nsmul_eq_mul,T,card_pi,Nat.cast_prod,M]
    ring
  have hb : (∏ p ∈ Q, (p:ℝ)*weight A p) = ∑ _ ∈ T, (1:ℝ) := by
    simp only [sum_const,nsmul_eq_mul,T,card_pi,Nat.cast_prod,mul_one]
    apply prod_congr rfl
    intro p hp
    have hne : (p:ℝ) ≠ 0 := by exact_mod_cast (hs p (hQ hp)).ne_zero
    exact mul_div_cancel₀ _ hne
  rw [he,← sum_card_fiberwise_eq_card_filter,Nat.cast_sum,hw,hb,one_mul,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum
    (fun t _ => tupleError N Q (fun p hp => hs p (hQ hp)) t))

lemma avoidSet {P : Finset ℕ} {Z N : ℕ} (A : Residues) (hz : 2 ≤ Z) (hN : Z^800 ≤ N)
    (hs : ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p) :
    ∃ i < N, ∀ p ∈ P, (i:ZMod p) ∉ A p := by
  have hh (p) (hp : p ∈ P) : Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧
      0 ≤ weight A p ∧ weight A p * p ≤ width p := by
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    refine ⟨h1,h2,h3,by unfold weight;positivity,?_⟩
    rw [weight,div_mul_cancel₀ _ (by exact_mod_cast h1.ne_zero)]
    exact_mod_cast h4
  obtain ⟨i,hi⟩ := positive hz hh hN (approximation A N P (fun p hp => (hs p hp).1))
  simpa only [sift,mem_filter,mem_range,event,decide_eq_false_iff_not] using
    (show ∃ i, i ∈ sift (event A) (range N) P from ⟨i,hi⟩)

open Polynomial

def quarticSet (n a : ℕ) : Residues := fun p =>
  if hp : Nat.Prime p then
    letI : Fact p.Prime := ⟨hp⟩
    (((X^4 - C ((8*n+1:ZMod p)/8)).roots).toFinset).image
      (fun x => (x-a)/(385:ZMod p))
  else ∅

lemma quarticCard (n a p : ℕ) (hp : Nat.Prime p) : (quarticSet n a p).card ≤ 4 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [quarticSet,dif_pos hp]
  exact card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C])))

lemma quarticMem {n a p i r : ℕ} (hp : Nat.Prime p) (hl : 11 < p)
    (he : n = (a+385*i)^4+r) (hd : p ∣ 8*r+1) : (i:ZMod p) ∈ quarticSet n a p := by
  let : Fact p.Prime := ⟨hp⟩
  have h8 : (8:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 8), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (Nat.le_of_dvd (by decide : 0 < 8) h).not_gt (by omega)
  have h385 : (385:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 385),Ne,ZMod.natCast_eq_zero_iff]
    change ¬ p ∣ 5*7*11
    rw [hp.dvd_mul,hp.dvd_mul]
    rintro ((h|h)|h) <;> have := Nat.le_of_dvd (by decide) h <;> omega
  rw [quarticSet,dif_pos hp]
  refine mem_image.mpr ⟨(a:ZMod p)+385*i,?_,?_⟩
  · rw [Multiset.mem_toFinset,Polynomial.mem_roots (X_pow_sub_C_ne_zero (by decide : 0 < 4) _)]
    rw [Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,eq_div_iff h8]
    have hr := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [he]
    push_cast at hr ⊢
    linear_combination -hr
  · rw [add_sub_cancel_left,mul_div_cancel_left₀ _ h385]

lemma roughProgression {Z : ℕ} (hz : 2 ≤ Z) (n a : ℕ) :
    ∃ i < Z^800, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → p ≤ Z → ¬p ∣ 8*r+1 := by
  let P := (range (Z+1)).filter (fun p => p.Prime ∧ 11 < p)
  have hs (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 11 ≤ p ∧ p ≤ Z ∧ (quarticSet n a p).card ≤ width p := by
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h2,h3.le,Nat.le_of_lt_succ (mem_range.mp h1),(quarticCard n a p h2).trans (width_ge p)⟩
  obtain ⟨i,hi,h⟩ := avoidSet (quarticSet n a) hz (le_refl _) hs
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ hd
  exact h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩) (quarticMem hp hl he hd)

def Allowed (A : Residues) (Z : ℕ) (P : Finset ℕ) :=
  ∀ p ∈ P, Nat.Prime p ∧ 11 ≤ p ∧ p ≤ Z ∧ (A p).card ≤ width p

set_option exponentiation.threshold 4096 in
lemma relative {A : Residues} {P u : Finset ℕ} {Z : ℕ} {X D : ℝ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hd : 0 ≤ D) (hx : D*(Z:ℝ)^800 ≤ X)
    (ha : Approx (event A) (weight A) u P X D) :
    let M := X*V (weight A) P
    M ≤ 2*((sift (event A) u P).card:ℝ) ∧ ((sift (event A) u P).card:ℝ) ≤ 2*M := by
  obtain ⟨b,hb,hbz,hzb,he⟩ := ceiling Z hz
  have hc : Correct (weight A) b P := by
    intro p hp
    obtain ⟨h1,h2,h3,h4⟩ := hs p hp
    refine ⟨h1,h2,h3.trans hzb,by unfold weight;positivity,?_⟩
    rw [weight,div_mul_cancel₀ _ (by exact_mod_cast h1.ne_zero)]
    exact_mod_cast h4
  have hsize : D*((b:ℝ)^2)^(200+200) ≤ X := by
    rw [← pow_mul]
    apply le_trans _ hx
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hbz) 800) hd
  have h := he _ _ _ hc 200 u _ _ hd hsize ha
  have hX : 0 ≤ X := le_trans (by positivity) hx
  have hv := mul_nonneg hX (vPos hc).le
  have ht := mul_le_mul_of_nonneg_right (tBound hb hc) hv
  have hh : |((sift (event A) u P).card:ℝ)-X*V (weight A) P| ≤ (X*V (weight A) P)/2 := by
    linarith
  rw [abs_le] at hh
  dsimp
  constructor <;> linarith

lemma extraCost {A : Residues} {P : Finset ℕ} {Z q R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hq : q.Prime) (hl : Z < q) (hb : (A q).card ≤ R) :
    (((sift (event A) (range (Z^801)) P).filter (fun i => event A q i)).card:ℝ)
      ≤ 2 * R * (Z:ℝ)^800 * V (weight A) P := by
  let u := range (q*Z^800)
  let w := weight A
  have hqP : q ∉ P := fun h => hl.not_ge (hs q h).2.2.1
  have hp (p : ℕ) (h : p ∈ insert q P) : p.Prime := by
    rcases mem_insert.mp h with rfl|h'
    · exact hq
    · exact (hs p h').1
  have ha := restrictApprox (approximation A (q*Z^800) _ hp) hqP
  have hw : 0 ≤ w q := by unfold w weight; positivity
  have he : 1*((q:ℝ)*w q)*(Z:ℝ)^800 = (↑(q*Z^800):ℝ)*w q := by push_cast;ring
  have hbound := (relative hz hs (by positivity : 0 ≤ 1*((q:ℝ)*w q)) he.le ha).2
  have hsub : (sift (event A) (range (Z^801)) P).filter (fun i => event A q i)
      ⊆ sift (event A) (u.filter (fun i => event A q i)) P := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_,h2⟩,h4⟩
    have hle : Z^801 ≤ q*Z^800 := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hl.le
    exact (mem_range.mp h3).trans_le hle
  apply le_trans (Nat.cast_le.mpr (card_le_card hsub))
  apply le_trans hbound
  have hw4 : (q:ℝ)*w q ≤ R := by
    unfold w weight
    rw [mul_div_cancel₀ _ (by exact_mod_cast hq.ne_zero)]
    exact_mod_cast hb
  have h0 : 0 ≤ V w P := by
    apply prod_nonneg
    intro p h
    obtain ⟨h1,h2,_,h4⟩ := hs p h
    have := width_le p
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by exact_mod_cast h1.pos : (0:ℝ)<p)).mpr
    rw [one_mul]
    exact_mod_cast (show (A p).card ≤ p by omega)
  rw [← he]
  change 2*(1*((q:ℝ)*w q)*Z^800*V w P) ≤ _
  calc
    _ ≤ 2*(1*R*(Z:ℝ)^800*V w P) := by gcongr
    _ = _ := by unfold w;ring

lemma avoidMore {A : Residues} {P E : Finset ℕ} {Z R : ℕ} (hz : 2 ≤ Z)
    (hs : Allowed A Z P) (hE : ∀ p ∈ E, p.Prime ∧ Z < p ∧ (A p).card ≤ R)
    (hsize : 4*R*E.card < Z) :
    ∃ i < Z^801, ∀ p ∈ P ∪ E, (i:ZMod p) ∉ A p := by
  let F := event A
  let s := sift F (range (Z^801)) P
  let b (q : ℕ) := s.filter (fun i => F q i)
  let L := (Z:ℝ)^800 * V (weight A) P
  have hZ : (1:ℝ) < Z := by exact_mod_cast (show 1 < Z by omega)
  have hv : 0 < V (weight A) P := by
    apply prod_pos
    intro p h
    obtain ⟨h1,h2,_,h4⟩ := hs p h
    have := width_le p
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by exact_mod_cast h1.pos : (0:ℝ)<p)).mpr
    rw [one_mul]
    exact_mod_cast (show (A p).card < p by omega)
  have hL : 0 < L := by unfold L;positivity
  have hx : 1*(Z:ℝ)^800 ≤ ((Z^801:ℕ):ℝ) := by
    rw [one_mul,Nat.cast_pow]; exact pow_le_pow_right₀ hZ.le (by decide)
  have hlow := (relative hz hs zero_le_one hx
    (approximation A _ _ (fun p h => (hs p h).1))).1
  have hc : (Z:ℝ)*L ≤ 2*(s.card:ℝ) := by
    rw [Nat.cast_pow,pow_succ',mul_assoc] at hlow
    exact hlow
  have hbad : ((E.biUnion b).card:ℝ) ≤ E.card * (2*R*L) := by
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum]
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s := E) (f := fun q => ((b q).card:ℝ)) (g := fun _ => 2*R*L)
        (fun q h => by
          obtain ⟨hp,hl,h4⟩ := hE q h
          unfold L
          rw [← mul_assoc]
          exact extraCost hz hs hp hl h4))
  have hlt : (E.biUnion b).card < s.card := by
    have hsc : (4:ℝ)*R*E.card < Z := by exact_mod_cast hsize
    exact Nat.cast_lt (α := ℝ) |>.mp (by linarith [mul_lt_mul_of_pos_right hsc hL])
  obtain ⟨i,hi,hnb⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hi1,hi2⟩ := mem_filter.mp hi
  refine ⟨i,mem_range.mp hi1,?_⟩
  intro p hp hpi
  have hF : F p i := by simpa only [F,event,decide_eq_true_eq] using hpi
  rcases mem_union.mp hp with h|h
  · rw [hi2 p h] at hF
    contradiction
  · exact hnb (mem_biUnion.mpr ⟨p,h,mem_filter.mpr ⟨hi,hF⟩⟩)

lemma roughExtra {Z : ℕ} (hz : 11 ≤ Z) (n a : ℕ) (E : Finset ℕ)
    (hE : 16 * E.card < Z) :
    ∃ i < Z^801, ∀ r, n = (a+385*i)^4 + r →
      ∀ p : ℕ, Nat.Prime p → 11 < p → (p ≤ Z ∨ p ∈ E) → ¬p ∣ 8*r+1 := by
  let P := (range (Z+1)).filter (fun p => p.Prime ∧ 11 < p)
  let L := E.filter (fun p => p.Prime ∧ Z < p)
  have hs : Allowed (quarticSet n a) Z P := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
    exact ⟨h2,h3.le,Nat.le_of_lt_succ (mem_range.mp h1),(quarticCard n a p h2).trans (width_ge p)⟩
  have ht (p) (hp : p ∈ L) : Nat.Prime p ∧ Z < p ∧ (quarticSet n a p).card ≤ 4 := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hp
    exact ⟨h1,h2,quarticCard n a p h1⟩
  have hsize := lt_of_le_of_lt (Nat.mul_le_mul_left 16 (card_filter_le E _ : L.card ≤ E.card)) hE
  obtain ⟨i,hi,h⟩ := avoidMore (R := 4) (by omega) hs ht hsize
  refine ⟨i,hi,?_⟩
  intro r he p hp hl hZ hd
  apply h p _ (quarticMem hp hl he hd)
  apply mem_union.mpr
  by_cases hsmall : p ≤ Z
  · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hl⟩)
  · exact .inr (mem_filter.mpr ⟨hZ.resolve_left hsmall,hp,by omega⟩)
