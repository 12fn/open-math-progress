import OMAStatements.S_oeis_a234429

open OMA.S_oeis_a234429

namespace A234429

def allowed (s : ℕ) : Prop := s=9 ∨ (4 ≤ s ∧ s%3=1)
instance (s : ℕ) : Decidable (allowed s) := by unfold allowed; infer_instance

lemma digitSum_pos (n : ℕ) (hn : 0<n) : 0<digitSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he : digitSum n = n%10+digitSum (n/10) := by
      simp [digitSum, Nat.digits_def' (by decide : 1<10) hn]
    by_cases hz : n/10=0
    · omega
    · have := ih (n/10) (Nat.div_lt_self hn (by decide)) (by omega)
      omega

lemma prime_square_allowed (s : ℕ) (h : IsTerm s) : allowed s := by
  obtain ⟨p,hp,rfl⟩ := h
  by_cases hsmall : p ≤ 5
  · interval_cases p <;> first | decide | norm_num at hp
  right
  have ht : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    rw [show 10=2*5 by decide] at hd
    rcases hp.dvd_mul.mp hd with h | h <;> have := Nat.le_of_dvd (by decide) h <;> omega)
  have hlast : p^2%10≠0 := by
    intro hz
    have hd := Nat.dvd_of_mod_eq_zero hz
    have he := (ht.pow_left 2).gcd_eq_one
    rw [Nat.gcd_eq_right hd] at he
    contradiction
  have hpp : 0<p^2 := pow_pos hp.pos _
  have hsep : digitSum (p^2) = p^2%10+digitSum (p^2/10) := by
    simp [digitSum, Nat.digits_def' (by decide : 1<10) hpp]
  have hbig : 10 ≤ p^2 := by nlinarith
  have htail := digitSum_pos (p^2/10) (by omega)
  have h3 : p%3≠0 := by
    intro hz
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hrest : p%3=1 ∨ p%3=2 := by omega
  have hm : digitSum (p^2)%3=1 := by
    have he := (Nat.modEq_three_digits_sum (p^2)).symm
    change digitSum (p^2)%3 = p^2%3 at he
    rw [he,Nat.pow_mod]
    rcases hrest with h | h <;> rw [h]
  exact ⟨by omega,hm⟩

lemma local_iff (M : ℕ) (hc : ∀ s : ℕ, 10 ≤ s → s ≤ M → s%3=1 → IsTerm s)
    {s : ℕ} (hs : s≤M) : IsTerm s ↔ allowed s := by
  refine ⟨prime_square_allowed s,?_⟩
  rintro (rfl | ⟨h4,hm⟩)
  · exact ⟨3,by decide,by decide⟩
  · by_cases hl : 10 ≤ s
    · exact hc s hl hs hm
    · have : s=4 ∨ s=7 := by omega
      rcases this with rfl | rfl
      · exact ⟨2,by decide,by decide⟩
      · exact ⟨5,by decide,by decide⟩

lemma allowed_count (k : ℕ) : Nat.count allowed (10+3*k)=k+3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h0 : allowed (10+3*k) := by unfold allowed; omega
    have h1 : ¬allowed (10+3*k+1) := by unfold allowed; omega
    have h2 : ¬allowed (10+3*k+2) := by unfold allowed; omega
    rw [show 10+3*(k+1)=(10+3*k)+1+1+1 by omega,
      Nat.count_succ,Nat.count_succ,Nat.count_succ,ih]
    simp [h0,h1,h2]

lemma local_rank (M s : ℕ) (hc : ∀ t : ℕ, 10 ≤ t → t ≤ M → t%3=1 → IsTerm t)
    (hs : s≤M) (ha : allowed s) : Nat.nth IsTerm (Nat.count allowed s) = s := by
  classical
  have eqp (t : ℕ) (ht : t<s) := local_iff M hc (s := t) (by omega)
  have he : Nat.count IsTerm s = Nat.count allowed s :=
    le_antisymm (Nat.count_mono_left (fun t h => (eqp t h).1))
      (Nat.count_mono_left (fun t h => (eqp t h).2))
  rw [← he]
  exact Nat.nth_count ((local_iff M hc hs).2 ha)

lemma prefix_values (M : ℕ) (hc : ∀ s : ℕ, 10 ≤ s → s ≤ M → s%3=1 → IsTerm s)
    (hM : 10 ≤ M) :
    a 1=4 ∧ a 2=7 ∧ a 3=9 ∧ ∀ k : ℕ, 10+3*k ≤ M → a (k+4)=10+3*k := by
  refine ⟨local_rank M 4 hc (by omega) (by decide),
    local_rank M 7 hc (by omega) (by decide),
    local_rank M 9 hc (by omega) (by decide),?_⟩
  intro k hk
  have h := local_rank M (10+3*k) hc hk (by unfold allowed; omega)
  rw [allowed_count] at h
  exact h

end A234429

open OMA.S_oeis_a234429 PowerSeries
namespace A234429

lemma series_criterion (f : ℕ → ℤ) :
    ((X-1)^2*PowerSeries.mk f=X*(2*X^4-X^3-X^2-X+4)) ↔
      ∀ n : ℕ, f n - (if 1≤n then f (n-1) else 0) -
        (if 1≤n then f (n-1) else 0) + (if 2≤n then f (n-2) else 0) =
        (if n=5 then 1 else 0)+(if n=5 then 1 else 0) -
        (if n=4 then 1 else 0)-(if n=3 then 1 else 0)-(if n=2 then 1 else 0) +
        ((if n=1 then 1 else 0)+(if n=1 then 1 else 0)+
          (if n=1 then 1 else 0)+(if n=1 then 1 else 0)) := by
  let x : PowerSeries ℤ := X
  let F := PowerSeries.mk f
  have el : (x-1)^2*F = F - x^1*F - x^1*F + x^2*F := by ring
  have er : x*(2*x^4-x^3-x^2-x+4) = x^5+x^5-x^4-x^3-x^2+(x^1+x^1+x^1+x^1) := by ring
  change ((x-1)^2*F=x*(2*x^4-x^3-x^2-x+4)) ↔ _
  rw [el,er]
  constructor
  · intro e n
    simpa only [x,F,map_add,map_sub,coeff_X_pow_mul',coeff_mk,coeff_X_pow] using
      congrArg (coeff (R := ℤ) n) e
  · intro h
    ext n
    simpa only [x,F,map_add,map_sub,coeff_X_pow_mul',coeff_mk,coeff_X_pow] using h n

lemma first_five : a 1=4 ∧ a 2=7 ∧ a 3=9 ∧ a 4=10 ∧ a 5=13 := by
  have hc : ∀ s : ℕ, 10 ≤ s → s ≤ 13 → s%3=1 → IsTerm s := by
    intro s h1 h2 hm
    have : s=10 ∨ s=13 := by omega
    rcases this with rfl | rfl
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨7,by decide,by decide⟩
  obtain ⟨h1,h2,h3,h⟩ := prefix_values 13 hc (by decide)
  exact ⟨h1,h2,h3,h 0 (by decide),h 1 (by decide)⟩

lemma of_recurrence (hr : ∀ n : ℕ, 5<n → (a n : ℤ)=2*(a (n-1) : ℤ)-(a (n-2) : ℤ)) :
    type_of% @OMA.S_oeis_a234429.main := by
  refine ⟨hr,(series_criterion _).2 ?_⟩
  obtain ⟨h1,h2,h3,h4,h5⟩ := first_five
  intro n
  by_cases hsmall : n≤5
  · interval_cases n <;> norm_num [h1,h2,h3,h4,h5]
  · have he := hr n (by omega)
    split_ifs <;> omega

lemma main_of_coverage (hc : ∀ s : ℕ, 10 ≤ s → s%3=1 → IsTerm s) :
    type_of% @OMA.S_oeis_a234429.main := by
  have tail (k : ℕ) : a (k+4)=10+3*k := by
    exact (prefix_values (10+3*k) (fun s h _ hm => hc s h hm) (by omega)).2.2.2 k le_rfl
  apply of_recurrence
  intro n hn
  let k := n-6
  have h0 := tail (k+2)
  have h1 := tail (k+1)
  have h2 := tail k
  rw [show n=k+2+4 by dsimp [k]; omega, show k+2+4-1=k+1+4 by omega,
    show k+2+4-2=k+4 by omega,h0,h1,h2]
  omega

end A234429

open OMA.S_oeis_a234429 PowerSeries

namespace A234429

noncomputable def coefficients (n : ℕ) : ℤ := if n = 0 then 0 else a n

lemma difference_eq (h : type_of% @OMA.S_oeis_a234429.main) (n : ℕ) :
    coefficients n - (if 1 ≤ n then coefficients (n-1) else 0) -
      (if 1 ≤ n then coefficients (n-1) else 0) +
      (if 2 ≤ n then coefficients (n-2) else 0) =
    (if n = 5 then 1 else 0) + (if n = 5 then 1 else 0) -
      (if n = 4 then 1 else 0) - (if n = 3 then 1 else 0) -
      (if n = 2 then 1 else 0) + 4*(if n = 1 then 1 else 0) := by
  let F : PowerSeries ℤ := PowerSeries.mk coefficients
  let x : PowerSeries ℤ := X
  have e : (x-1)^2 * F = x*(2*x^4-x^3-x^2-x+4) := h.2
  have left : (x-1)^2 * F = F-x^1*F-x^1*F+x^2*F := by ring
  have right : x*(2*x^4-x^3-x^2-x+4) =
      x^5+x^5-x^4-x^3-x^2 + (x^1+x^1+x^1+x^1) := by ring
  rw [left, right] at e
  have hc := congrArg (coeff (R := ℤ) n) e
  simp only [F, x, map_add, map_sub, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at hc
  first | exact hc | omega

lemma initial_pair (h : type_of% @OMA.S_oeis_a234429.main) :
    a 4 = 10 ∧ a 5 = 13 := by
  have e1 := difference_eq h 1
  have e2 := difference_eq h 2
  have e3 := difference_eq h 3
  have e4 := difference_eq h 4
  have e5 := difference_eq h 5
  norm_num [coefficients] at e1 e2 e3 e4 e5
  omega

lemma linear_tail (h : type_of% @OMA.S_oeis_a234429.main) (k : ℕ) :
    a (k+4) = 3*k+10 ∧ a (k+5) = 3*k+13 := by
  induction k with
  | zero => exact initial_pair h
  | succ k ih =>
    have e := h.1 (k+6) (by omega)
    rw [show k+6-1=k+5 by omega, show k+6-2=k+4 by omega] at e
    change a (k+5) = 3*(k+1)+10 ∧ a (k+6) = 3*(k+1)+13
    obtain ⟨h4, h5⟩ := ih
    constructor <;> omega

lemma every_admissible (h : type_of% @OMA.S_oeis_a234429.main)
    {s : ℕ} (hs : 10 ≤ s) (hr : s % 3 = 1) : IsTerm s := by
  let k := (s-10)/3
  have ha := (linear_tail h k).1
  have hs' : 3*k+10 = s := by dsimp [k]; omega
  rw [hs'] at ha
  have hw : a (k+4) ≠ 0 := by omega
  exact ha ▸ Nat.nth_mem_of_ne_zero hw

end A234429

open OMA.S_oeis_a234429

namespace A234429

def iterSquare (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x%m
  | e+1, x => iterSquare m e ((x*x)%m)

lemma iterSquare_eq (m e x : ℕ) : iterSquare m e x = x^(2^e)%m := by
  induction e generalizing x with
  | zero => simp [iterSquare]
  | succ e ih =>
    rw [iterSquare, ih, ← Nat.pow_mod, pow_succ', pow_mul, sq]

lemma proth_prime (k e a : ℕ) (hk : 0<k) (hb : k<2^(e+1))
    (h : iterSquare (k*2^(e+1)+1) e (a^k) = k*2^(e+1)) :
    (k*2^(e+1)+1).Prime := by
  let n := k*2^(e+1)+1
  have hp : 0 < k*2^(e+1) := by positivity
  have hn : 1<n := by dsimp [n]; omega
  have hodd : n%2=1 := by simp [n, pow_succ, ← Nat.mul_assoc]
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hr2 : r ≠ 2 := by
    intro he
    rw [he] at hrn
    omega
  have hd : n ∣ (a^k)^(2^e)+1 := by
    rw [iterSquare_eq] at h
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, show (a^k)^(2^e)%n = k*2^(e+1) from h, Nat.mod_eq_of_lt hn]
    exact Nat.mod_self n
  obtain ⟨t,ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hr hr2 (hrn.trans hd)
  have hpos : 0<t := by
    have := hr.two_le
    by_contra h0
    have : t=0 := by omega
    simp [this] at ht
    omega
  have hbig : 2^(e+1) < r := by
    have := Nat.le_mul_of_pos_left (2^(e+1)) hpos
    omega
  by_contra hnot
  have hs : r^2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  dsimp [n] at hs
  nlinarith [Nat.mul_le_mul_right (2^(e+1)) hb.le, Nat.mul_self_le_mul_self hbig]

abbrev Certificate := ℕ × ℕ × ℕ

def certificateRoot (c : Certificate) : ℕ :=
  if c.2.2=0 then c.1 else c.1*2^(c.2.1+1)+1

def validCertificate (s : ℕ) (c : Certificate) : Bool :=
  let k := c.1
  let e := c.2.1
  let a := c.2.2
  (if a=0 then decide k.Prime else
    (0<k && k<2^(e+1) && iterSquare (certificateRoot c) e (a^k) == k*2^(e+1))) &&
    digitSum ((certificateRoot c)^2) == s

lemma validCertificate_sound (s : ℕ) (c : Certificate) (h : validCertificate s c) :
    IsTerm s := by
  rcases c with ⟨k,e,a⟩
  by_cases ha : a=0
  · simp [validCertificate, certificateRoot, ha] at h
    exact ⟨k,h.1,h.2⟩
  · simp [validCertificate, certificateRoot, ha] at h
    exact ⟨_,proth_prime k e a h.1.1.1 h.1.1.2 h.1.2,h.2⟩

def checkBatch (s : ℕ) : List Certificate → Bool
  | [] => true
  | c::cs => validCertificate s c && checkBatch (s+3) cs

lemma checkBatch_sound (s : ℕ) (cs : List Certificate) (h : checkBatch s cs)
    (i : ℕ) (hi : i<cs.length) : IsTerm (s+3*i) := by
  induction cs generalizing s i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [checkBatch, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using validCertificate_sound s c h.1
    | succ i =>
      have ht := ih (s+3) h.2 i (by simpa using hi)
      convert ht using 1
      omega



private def batch_0 : List Certificate :=
    [(19,0,0), (7,0,0), (13,0,0), (17,0,0),
      (43,0,0), (67,0,0), (163,0,0), (83,0,0),
      (167,0,0), (43,5,3), (33,5,5), (49,5,3),
      (45,8,11), (95,6,3), (37,7,3), (31,7,3),
      (39,10,5), (51,8,5), (55,15,3), (21,16,5),
      (51,16,5), (81,15,5), (53,20,3), (57,17,11),
      (37,15,3), (25,19,3), (33,20,5), (67,19,3),
      (57,18,5), (37,25,3), (81,20,5), (73,29,3)]

set_option maxRecDepth 16000 in
private theorem certified_10_103 (i : ℕ) (hi : i<32) : IsTerm (10+3*i) :=
  checkBatch_sound _ batch_0 (by decide +kernel) i hi

private def batch_32 : List Certificate :=
    [(49,29,3), (59,34,3), (21,40,5), (93,29,5),
      (99,33,5), (3,40,5), (73,31,3), (81,35,5),
      (7,49,3), (39,41,5), (85,37,3), (75,50,7),
      (93,41,5), (63,37,5), (35,44,3), (85,35,3),
      (19,45,3), (65,46,3), (57,39,5), (99,41,5),
      (87,55,5), (69,54,5), (95,52,3), (75,62,7),
      (67,65,3), (45,59,11), (39,66,5), (49,53,3),
      (27,55,5), (71,56,3), (25,63,3), (9,62,5)]

set_option maxRecDepth 16000 in
private theorem certified_106_199 (i : ℕ) (hi : i<32) : IsTerm (106+3*i) :=
  checkBatch_sound _ batch_32 (by decide +kernel) i hi

private def batch_64 : List Certificate :=
    [(33,65,5), (75,59,7), (67,73,3), (29,76,3),
      (5,74,3), (9,80,7), (39,72,17), (399,65,5),
      (27,63,5), (39,70,5), (93,75,7), (25,77,3),
      (85,87,3), (65,84,3), (279,69,5), (53,92,3),
      (37,67,3), (95,88,3), (7,91,3), (221,80,3),
      (81,88,5), (85,93,3), (51,82,11), (77,94,3),
      (399,90,5), (43,93,3), (55,93,3), (87,85,7),
      (57,97,7), (27,91,5), (43,103,3), (75,101,7)]

set_option maxRecDepth 16000 in
private theorem certified_202_295 (i : ℕ) (hi : i<32) : IsTerm (202+3*i) :=
  checkBatch_sound _ batch_64 (by decide +kernel) i hi

private def batch_96 : List Certificate :=
    [(81,103,5), (15,111,7), (95,110,3), (391,91,3),
      (43,97,3), (29,102,3), (63,93,5), (159,105,5),
      (73,109,3), (161,102,3), (267,101,11), (51,118,11),
      (81,124,5), (11,124,3), (453,95,7), (197,114,3),
      (179,110,3), (21,127,5), (99,125,5), (49,117,3),
      (455,110,3), (81,120,5), (127,113,3), (71,118,3),
      (65,128,3), (249,113,5), (401,122,3), (53,132,3),
      (29,142,3), (21,123,5), (67,133,3), (399,130,5)]

set_option maxRecDepth 16000 in
private theorem certified_298_391 (i : ℕ) (hi : i<32) : IsTerm (298+3*i) :=
  checkBatch_sound _ batch_96 (by decide +kernel) i hi

private def batch_128 : List Certificate :=
    [(339,124,7), (31,139,3), (17,146,3), (417,131,5),
      (225,134,11), (427,141,3), (69,144,7), (81,151,5),
      (195,139,17), (65,150,3), (9,133,5), (43,157,3),
      (429,146,5), (221,130,3), (87,133,7), (273,159,11),
      (99,161,5), (309,142,5), (83,156,3), (323,144,3),
      (15,167,11), (141,136,5), (407,158,3), (177,139,5),
      (249,142,5), (61,167,3), (289,149,3), (93,163,13),
      (45,188,11), (91,167,3), (7,189,3), (99,169,5)]

set_option maxRecDepth 16000 in
private theorem certified_394_487 (i : ℕ) (hi : i<32) : IsTerm (394+3*i) :=
  checkBatch_sound _ batch_128 (by decide +kernel) i hi

private def batch_160 : List Certificate :=
    [(79,205,3), (83,180,3), (9,161,5), (29,184,3),
      (93,169,5), (27,174,5), (75,162,11), (51,174,7),
      (45,199,7), (101,172,3), (31,215,3), (37,165,3),
      (295,181,3), (57,189,7), (63,152,5), (3,188,5),
      (51,186,7), (99,185,5), (303,177,5), (211,191,3),
      (99,188,13), (419,186,3), (309,193,5), (261,207,5),
      (309,192,7), (87,206,5), (9,210,5), (111,192,5),
      (191,180,3), (27,214,5), (3,208,5), (285,200,7)]

set_option maxRecDepth 16000 in
private theorem certified_490_583 (i : ℕ) (hi : i<32) : IsTerm (490+3*i) :=
  checkBatch_sound _ batch_160 (by decide +kernel) i hi

private def batch_192 : List Certificate :=
    [(99,210,5), (483,191,11), (2695,185,3), (55,219,3),
      (267,191,5), (483,192,5), (261,192,5), (301,183,3),
      (75,221,7), (161,204,3), (11,208,3), (105,214,11),
      (41,214,3), (419,210,3), (275,206,3), (63,227,17),
      (331,199,3), (1419,206,5), (351,222,7), (83,232,3),
      (73,211,3), (55,243,3), (75,246,13), (95,236,3),
      (405,226,13), (491,240,3), (51,256,5), (367,227,3),
      (67,237,3), (93,225,5), (163,225,3), (97,265,3)]

set_option maxRecDepth 16000 in
private theorem certified_586_679 (i : ℕ) (hi : i<32) : IsTerm (586+3*i) :=
  checkBatch_sound _ batch_192 (by decide +kernel) i hi

private def batch_224 : List Certificate :=
    [(407,234,3), (207,230,5), (435,254,11), (15,228,7),
      (343,225,3), (359,272,3), (65,270,3), (43,251,3),
      (429,221,5), (91,259,3), (99,269,5), (65,256,3),
      (1275,242,19), (243,257,5), (347,258,3), (51,266,7),
      (317,242,3), (861,227,5), (121,263,3), (63,279,13),
      (17,266,3), (269,238,3), (423,271,7), (65,238,3),
      (51,262,11), (81,270,13), (123,267,11), (21,275,5),
      (27,274,5), (41,288,3), (37,289,3), (81,276,5)]

set_option maxRecDepth 16000 in
private theorem certified_682_775 (i : ℕ) (hi : i<32) : IsTerm (682+3*i) :=
  checkBatch_sound _ batch_224 (by decide +kernel) i hi

private def batch_256 : List Certificate :=
    [(175,267,3), (25,267,3), (37,285,3), (385,277,3),
      (59,290,3), (81,266,7), (319,273,3), (125,280,3),
      (77,286,3), (581,270,3), (71,298,3), (13,307,3),
      (7,289,3), (33,288,5), (495,275,7), (427,285,3),
      (231,306,13), (295,293,3), (325,281,3), (435,297,7),
      (63,313,5), (21,312,5), (285,306,17), (247,283,3),
      (2973,284,5), (75,311,7), (133,335,3), (267,299,5),
      (143,292,3), (241,287,3), (35,326,3), (141,290,11)]

set_option maxRecDepth 16000 in
private theorem certified_778_871 (i : ℕ) (hi : i<32) : IsTerm (778+3*i) :=
  checkBatch_sound _ batch_256 (by decide +kernel) i hi

private def batch_288 : List Certificate :=
    [(207,295,5), (337,321,3), (323,328,3), (63,339,13),
      (339,289,5), (65,306,3), (1949,286,3), (145,311,3),
      (15,338,19), (315,303,17), (445,315,3), (417,337,7),
      (81,323,5), (361,311,3), (51,332,5), (301,343,3),
      (371,310,3), (51,320,5), (63,325,5), (229,333,3),
      (1385,316,3), (99,318,5), (3,352,5), (67,341,3),
      (45,332,13), (1563,315,7), (39,369,5), (65,350,3),
      (7,319,3), (17,346,3), (35,354,3), (177,333,7)]

set_option maxRecDepth 16000 in
private theorem certified_874_967 (i : ℕ) (hi : i<32) : IsTerm (874+3*i) :=
  checkBatch_sound _ batch_288 (by decide +kernel) i hi

private def batch_320 : List Certificate :=
    [(55,355,3), (379,333,3), (161,350,3), (25,339,3),
      (99,368,13), (67,381,3), (55,343,3), (45,371,13),
      (1283,324,3), (2885,332,3), (1531,327,3), (39,374,5),
      (231,354,13), (9,365,5), (403,355,3), (23,380,3),
      (2763,339,19), (1653,333,5), (29,390,3), (7,389,3),
      (2973,348,5), (253,355,3), (2287,345,3), (19,365,3),
      (65,396,3), (297,379,5), (309,342,5), (1303,333,3),
      (81,395,5), (39,388,7), (197,370,3), (351,352,5)]

set_option maxRecDepth 16000 in
private theorem certified_970_1063 (i : ℕ) (hi : i<32) : IsTerm (970+3*i) :=
  checkBatch_sound _ batch_320 (by decide +kernel) i hi

private def batch_352 : List Certificate :=
    [(443,400,3), (219,385,5), (113,364,3), (357,371,5),
      (159,378,5), (315,341,11), (2855,364,3), (55,391,3),
      (235,381,3), (323,380,3), (169,405,3), (1631,368,3),
      (75,396,13), (83,372,3), (99,409,5), (403,409,3),
      (49,389,3), (1701,386,11), (41,378,3), (97,399,3),
      (333,400,5), (195,373,11), (393,420,5), (63,409,5),
      (143,392,3), (163,415,3), (171,392,5), (33,411,19),
      (2883,393,5), (115,395,3), (71,416,3), (75,429,11)]

set_option maxRecDepth 16000 in
private theorem certified_1066_1159 (i : ℕ) (hi : i<32) : IsTerm (1066+3*i) :=
  checkBatch_sound _ batch_352 (by decide +kernel) i hi

private def batch_384 : List Certificate :=
    [(45,442,7), (105,433,13), (105,412,13), (81,420,5),
      (147,474,5), (33,452,5), (23,388,3), (39,406,5),
      (3,407,11), (31,415,3), (2281,399,3), (1229,416,3),
      (2759,394,3), (2091,408,5), (2643,420,5), (207,411,5),
      (479,400,3), (245,438,3), (261,432,5), (357,415,5),
      (129,413,5), (1107,430,5), (357,453,19), (177,438,5),
      (81,435,5), (381,460,5), (861,404,5), (27,406,5),
      (67,453,3), (345,437,7), (45,463,7), (257,414,3)]

set_option maxRecDepth 16000 in
private theorem certified_1162_1255 (i : ℕ) (hi : i<32) : IsTerm (1162+3*i) :=
  checkBatch_sound _ batch_384 (by decide +kernel) i hi

private def batch_416 : List Certificate :=
    [(449,454,3), (243,452,5), (415,437,3), (2877,418,5),
      (333,447,11), (293,468,3), (313,459,3), (459,474,5),
      (223,445,3), (2273,440,3), (27,454,5), (447,453,7),
      (57,455,5), (81,446,7), (65,478,3), (53,484,3),
      (261,443,5), (137,466,3), (2707,459,3), (163,489,3),
      (447,475,5), (25,447,3), (413,468,3), (1191,442,7),
      (319,521,3), (479,488,3), (329,486,3), (77,482,3),
      (437,466,3), (141,487,5), (1995,486,11), (135,458,7)]

set_option maxRecDepth 16000 in
private theorem certified_1258_1351 (i : ℕ) (hi : i<32) : IsTerm (1258+3*i) :=
  checkBatch_sound _ batch_416 (by decide +kernel) i hi

private def batch_448 : List Certificate :=
    [(1065,434,13), (149,512,3), (341,498,3), (2983,465,3),
      (57,501,7), (181,483,3), (379,497,3), (453,479,7),
      (2549,476,3), (1027,467,3), (39,517,5), (101,512,3),
      (249,473,5), (1941,484,5), (81,538,7), (15,521,11),
      (435,527,11), (2079,490,5), (367,523,3), (107,478,3),
      (387,518,5), (17,470,3), (1995,498,13), (95,532,3),
      (87,517,7), (69,514,5), (295,515,3), (327,530,5),
      (79,537,3), (2713,499,3), (77,558,3), (283,485,3)]

set_option maxRecDepth 16000 in
private theorem certified_1354_1447 (i : ℕ) (hi : i<32) : IsTerm (1354+3*i) :=
  checkBatch_sound _ batch_448 (by decide +kernel) i hi

private def batch_480 : List Certificate :=
    [(371,518,3), (239,492,3), (267,514,5), (487,537,3),
      (231,527,5), (15,516,7), (295,527,3), (381,520,5),
      (2719,517,3), (189,525,5), (371,556,3), (1365,502,17),
      (2965,511,3), (435,536,11), (1457,514,3), (279,538,5),
      (1617,531,5), (385,537,3), (169,533,3), (393,549,5),
      (2543,536,3), (225,534,7), (435,532,7), (141,534,7),
      (495,590,7), (25,553,3), (959,530,3), (2615,550,3),
      (127,557,3), (195,516,7), (133,599,3), (1633,513,3)]

set_option maxRecDepth 16000 in
private theorem certified_1450_1543 (i : ℕ) (hi : i<32) : IsTerm (1450+3*i) :=
  checkBatch_sound _ batch_480 (by decide +kernel) i hi

private def batch_512 : List Certificate :=
    [(363,559,13), (145,561,3), (345,568,17), (151,543,3),
      (89,588,3), (609,541,5), (65,552,3), (113,508,3),
      (277,529,3), (233,520,3), (81,576,5), (15,653,11),
      (49,593,3), (361,567,3), (141,555,5), (245,594,3),
      (161,588,3), (435,546,7), (337,569,3)]

set_option maxRecDepth 16000 in
private theorem certified_1546_1600 (i : ℕ) (hi : i<19) : IsTerm (1546+3*i) :=
  checkBatch_sound _ batch_512 (by decide +kernel) i hi

theorem certified_through_1600 (s : ℕ) (hs : 10 ≤ s) (hb : s ≤ 1600) (hm : s%3=1) : IsTerm s := by
  by_cases h_32 : s < 106
  · have h := certified_10_103 ((s-10)/3) (by omega)
    convert h using 1; omega
  by_cases h_64 : s < 202
  · have h := certified_106_199 ((s-106)/3) (by omega)
    convert h using 1; omega
  by_cases h_96 : s < 298
  · have h := certified_202_295 ((s-202)/3) (by omega)
    convert h using 1; omega
  by_cases h_128 : s < 394
  · have h := certified_298_391 ((s-298)/3) (by omega)
    convert h using 1; omega
  by_cases h_160 : s < 490
  · have h := certified_394_487 ((s-394)/3) (by omega)
    convert h using 1; omega
  by_cases h_192 : s < 586
  · have h := certified_490_583 ((s-490)/3) (by omega)
    convert h using 1; omega
  by_cases h_224 : s < 682
  · have h := certified_586_679 ((s-586)/3) (by omega)
    convert h using 1; omega
  by_cases h_256 : s < 778
  · have h := certified_682_775 ((s-682)/3) (by omega)
    convert h using 1; omega
  by_cases h_288 : s < 874
  · have h := certified_778_871 ((s-778)/3) (by omega)
    convert h using 1; omega
  by_cases h_320 : s < 970
  · have h := certified_874_967 ((s-874)/3) (by omega)
    convert h using 1; omega
  by_cases h_352 : s < 1066
  · have h := certified_970_1063 ((s-970)/3) (by omega)
    convert h using 1; omega
  by_cases h_384 : s < 1162
  · have h := certified_1066_1159 ((s-1066)/3) (by omega)
    convert h using 1; omega
  by_cases h_416 : s < 1258
  · have h := certified_1162_1255 ((s-1162)/3) (by omega)
    convert h using 1; omega
  by_cases h_448 : s < 1354
  · have h := certified_1258_1351 ((s-1258)/3) (by omega)
    convert h using 1; omega
  by_cases h_480 : s < 1450
  · have h := certified_1354_1447 ((s-1354)/3) (by omega)
    convert h using 1; omega
  by_cases h_512 : s < 1546
  · have h := certified_1450_1543 ((s-1450)/3) (by omega)
    convert h using 1; omega
  have h := certified_1546_1600 ((s-1546)/3) (by omega)
  convert h using 1; omega

end A234429

open OMA.S_oeis_a234429

namespace A234429

lemma decimal_split (n : ℕ) : digitSum n = n % 10 + digitSum (n / 10) := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · decide
  · simp [digitSum, Nat.digits_def' (by decide : 1 < 10) hp]

lemma decimal_join (a b k : ℕ) (hb : b < 10^k) :
    digitSum (a*10^k+b) = digitSum a + digitSum b := by
  induction k generalizing b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst b
    simp [digitSum]
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc] at *
    have h : b / 10 < 10^k := by omega
    rw [decimal_split (a * 10^k * 10 + b), decimal_split b]
    simp only [Nat.mul_add_mod_self_right]
    rw [show (a * 10^k * 10 + b) / 10 = a * 10^k + b/10 by omega]
    rw [ih _ h]
    omega

lemma decimal_complement (k n t : ℕ) (h : n+t+1=10^k) :
    digitSum n + digitSum t = 9*k := by
  induction k generalizing n t with
  | zero =>
    have hn : n = 0 := by omega
    have ht : t = 0 := by omega
    subst n t
    decide
  | succ k ih =>
    rw [pow_succ] at h
    have hi := ih (n/10) (t/10) (by omega)
    rw [decimal_split n, decimal_split t]
    omega

lemma square_blocks (u v k : ℕ) (hu : 0<u) (hv : 0<v)
    (hcross : 2*u*v ≤ 10^k) (hlow : v^2 < 10^k) :
    (u*10^k-v)^2 =
      ((u^2-1)*10^k+(10^k-2*u*v))*10^k+v^2 := by
  have hu2 : 1 ≤ u^2 := Nat.one_le_pow 2 u hu
  have hvu : v ≤ u*10^k := by
    have h1 : v ≤ 10^k := by nlinarith [Nat.one_le_pow 2 v hv]
    exact h1.trans (Nat.le_mul_of_pos_left _ hu)
  zify [hvu, hu2, hcross]
  ring

lemma square_block_sum (u v k : ℕ) (hu : 0<u) (hv : 0<v)
    (hcross : 2*u*v ≤ 10^k) (hlow : v^2 < 10^k) :
    digitSum ((u*10^k-v)^2) + digitSum (2*u*v-1) =
      9*k + digitSum (u^2-1) + digitSum (v^2) := by
  rw [square_blocks u v k hu hv hcross hlow, decimal_join _ _ _ hlow]
  have hpos : 0 < 2*u*v := by positivity
  have hcomp := decimal_complement k (10^k-2*u*v) (2*u*v-1) (by omega)
  rw [decimal_join _ _ _ (by omega)]
  omega

lemma separated_square (z j : ℕ) (h1 : 2*z < 10^j) (h2 : z^2 < 10^j) :
    digitSum ((10^j+z)^2) = 1 + digitSum (2*z) + digitSum (z^2) := by
  have e : (10^j+z)^2 = (1*10^j+2*z)*10^j+z^2 := by ring
  rw [e, decimal_join _ _ _ h2, decimal_join _ _ _ h1]
  rfl

lemma two_blocks (u k : ℕ) (hu : 0 < u) (hk : 2 ≤ 10^k) :
    digitSum (2*(u*10^k-1)) + 1 = digitSum (2*u-1) + 9*k := by
  have hpos : 0 < u*10^k := by positivity
  have hpow : 0 < 10^k := by positivity
  have e : 2*(u*10^k-1) = (2*u-1)*10^k+(10^k-2) := by
    zify [show 1 ≤ u*10^k by omega, show 1 ≤ 2*u by omega, hk]
    ring
  have c := decimal_complement k (10^k-2) 1 (by omega)
  rw [e, decimal_join _ _ _ (by omega)]
  have h1 : digitSum 1 = 1 := by decide
  omega

lemma shifted_square (u k j : ℕ) (hu : 0 < u) (hk : 2*u ≤ 10^k)
    (h1 : 2*(u*10^k-1) < 10^j) (h2 : (u*10^k-1)^2 < 10^j) :
    digitSum ((10^j + (u*10^k-1))^2) = 18*k + digitSum (u^2-1)+1 := by
  rw [separated_square _ _ h1 h2]
  have hsep := square_block_sum u 1 k hu (by decide) (by simpa using hk) (by simp; omega)
  have htwo := two_blocks u k hu (by omega)
  simp only [mul_one, one_pow] at hsep
  have hunit : digitSum 1 = 1 := by decide
  omega

lemma prime_avoidance (u k j Q : ℕ) (hu : 0 < u) (hk : 0 < k) (hj : 0 < j)
    (hQ : 0 < Q) (hdiv : Q.factorial ∣ j)
    (hsmooth : ∀ r : ℕ, r.Prime → r ∣ u → r ∣ 10) :
    (10^j + (u*10^k-1)).Coprime Q := by
  by_contra h
  obtain ⟨r, hr, hroot, hrQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpos : 0 < u*10^k := by positivity
  have heq : (10^j + (u*10^k-1))+1 = 10^j + u*10^k := by omega
  by_cases ht : r ∣ 10
  · have h1 : r ∣ 10^j := ht.trans (dvd_pow_self _ (by omega : j ≠ 0))
    have h2 : r ∣ u*10^k :=
      (ht.trans (dvd_pow_self _ (by omega : k ≠ 0))).trans (dvd_mul_left _ _)
    have hc := dvd_add h1 h2
    rw [← heq] at hc
    exact hr.not_dvd_one ((Nat.dvd_add_iff_right hroot).2 hc)
  · have hrp := hr.two_le
    have hrle := Nat.le_of_dvd hQ hrQ
    have hf := Nat.dvd_factorial (m := r-1) (n := Q) (by omega) (by omega)
    obtain ⟨d, hd⟩ := hf.trans hdiv
    have hm : 10^j ≡ 1 [MOD r] := by
      rw [hd, pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one hr
        (hr.coprime_iff_not_dvd.mpr ht).symm).pow d
    have hroot' : 10^j + (u*10^k-1) ≡ u*10^k [MOD r] := by
      have he : 1+(u*10^k-1) = u*10^k := by omega
      simpa only [he] using hm.add_right (u*10^k-1)
    have hprod : r ∣ u*10^k := (hroot'.dvd_iff (dvd_refl _)).mp hroot
    rcases hr.dvd_mul.mp hprod with h | h
    · exact ht (hsmooth r hr h)
    · exact ht (hr.dvd_of_dvd_pow h)

lemma rough_shift (u k Q B : ℕ) (hu : 0 < u) (hk : 0 < k) (hQ : 0 < Q)
    (hs : u ∣ 10^7) (hcross : 2*u ≤ 10^k) :
    ∃ x : ℕ, B < x ∧ x.Coprime Q ∧ digitSum (x^2) = 18*k + digitSum (u^2-1)+1 := by
  let z := u*10^k-1
  let L := 2*z + z^2 + B + 1
  let j := L*Q.factorial
  have hL : L ≤ j := Nat.le_mul_of_pos_right _ (Nat.factorial_pos Q)
  have hlarge : j < 10^j := Nat.lt_pow_self (by decide)
  have hj : 0 < j := by dsimp [L] at hL; omega
  refine ⟨10^j + z, ?_, prime_avoidance u k j Q hu hk hj hQ (dvd_mul_left _ _)
    (fun r hr hru => hr.dvd_of_dvd_pow (hru.trans hs)), ?_⟩
  · dsimp [L] at hL
    omega
  · apply shifted_square u k j hu hcross
    all_goals dsimp [L, z] at hL; omega

lemma admissible_offsets {s : ℕ} (h : s%3=1) :
    ∃ u c : ℕ, 0<u ∧ u ≤ 78125 ∧ u ∣ 10^7 ∧ digitSum (u^2-1)+1=c ∧
      c ≤ 34 ∧ s%18=c%18 := by
  have hres : s%18=1 ∨ s%18=4 ∨ s%18=7 ∨ s%18=10 ∨ s%18=13 ∨ s%18=16 := by omega
  rcases hres with h | h | h | h | h | h
  · exact ⟨1,1,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨2,4,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨4,7,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨8,10,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨16,13,by decide,by decide,by decide,by decide,by decide,h⟩
  · exact ⟨78125,34,by decide,by decide,by decide,by decide,by decide,h⟩

theorem large_rough_square (s Q B : ℕ) (hs : 142 ≤ s) (hm : s%3=1) (hQ : 0<Q) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  obtain ⟨u,c,hu,hbound,hdiv,hval,hc,hres⟩ := admissible_offsets hm
  let k := (s-c)/18
  have h6 : 6 ≤ k := by dsimp [k]; omega
  have hbig : 10^6 ≤ (10:ℕ)^k := Nat.pow_le_pow_right (by decide) h6
  obtain ⟨x,hB',hQ',hx⟩ := rough_shift u k Q B hu (by omega) hQ hdiv (by omega)
  refine ⟨x,hB',hQ',?_⟩
  dsimp [k] at hx
  omega

lemma separated_square_of (A z j : ℕ) (h1 : 2*A*z < 10^j) (h2 : z^2 < 10^j) :
    digitSum ((A*10^j+z)^2) = digitSum (A^2) + digitSum (2*A*z) + digitSum (z^2) := by
  rw [show (A*10^j+z)^2 = ((A^2)*10^j+2*A*z)*10^j+z^2 by ring,
      decimal_join _ _ _ h2, decimal_join _ _ _ h1]

lemma shifted_square_general (A u k j : ℕ) (hA : 0<A) (hu : 0<u)
    (h1 : 2*A*u ≤ 10^k) (h2 : 2*A^2 ≤ 10^k)
    (h3 : 2*A*(u*10^k-A) < 10^j) (h4 : (u*10^k-A)^2 < 10^j) :
    digitSum ((A*10^j + (u*10^k-A))^2) + digitSum (2*A^2-1) =
      18*k + digitSum (u^2-1) + 2*digitSum (A^2) := by
  rw [separated_square_of _ _ _ h3 h4]
  have hA2 : 0<A^2 := by positivity
  have hAu : 0<2*A*u := by positivity
  have haB : A ≤ 10^k := by nlinarith [Nat.le_mul_of_pos_right A hA]
  have hau : A ≤ u*10^k := haB.trans (Nat.le_mul_of_pos_left _ hu)
  have hcross := square_block_sum u A k hu hA (by nlinarith) (by omega)
  have hcomp := decimal_complement k (10^k-2*A^2) (2*A^2-1) (by omega)
  have hl : 2*A*(u*10^k-A) = (2*A*u-1)*10^k+(10^k-2*A^2) := by
    zify [hau, show 1 ≤ 2*A*u by omega, h2]
    ring
  rw [hl, decimal_join _ _ _ (by omega)]
  rw [show 2*u*A=2*A*u by ring] at hcross
  omega

lemma separated_coprime (A z j Q : ℕ) (hj : 0<j) (hQ : 0<Q)
    (hjQ : Q.factorial ∣ j) (hz : z.Coprime 10)
    (hsm : ∀ r : ℕ, r.Prime → r ∣ A+z → r ∣ 10) :
    (A*10^j+z).Coprime Q := by
  by_contra h
  obtain ⟨r,hr,hx,hrQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  by_cases ht : r ∣ 10
  · have hpow : r ∣ A*10^j := (ht.trans (dvd_pow_self _ (by omega : j≠0))).trans
      (dvd_mul_left _ _)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r,hr,(Nat.dvd_add_iff_right hpow).2 hx,ht⟩) hz
  · have h2 := hr.two_le
    have hle := Nat.le_of_dvd hQ hrQ
    have hfac := Nat.dvd_factorial (m := r-1) (n := Q) (by omega) (by omega)
    obtain ⟨d,hd⟩ := hfac.trans hjQ
    have hm : 10^j ≡ 1 [MOD r] := by
      rw [hd,pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one hr
        (hr.coprime_iff_not_dvd.mpr ht).symm).pow d
    have he : A*10^j+z ≡ A+z [MOD r] := by simpa using (hm.mul_left A).add_right z
    exact ht (hsm r hr ((he.dvd_iff (dvd_refl _)).mp hx))

lemma rough_separated (A z Q B : ℕ) (hA : 0<A) (hQ : 0<Q) (hz : z.Coprime 10)
    (hsm : ∀ r : ℕ, r.Prime → r ∣ A+z → r ∣ 10) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧
      digitSum (x^2) = digitSum (A^2)+digitSum (2*A*z)+digitSum (z^2) := by
  let L := 2*A*z + z^2 + B + 1
  let j := L*Q.factorial
  have hL : L ≤ j := Nat.le_mul_of_pos_right _ (Nat.factorial_pos Q)
  have hlarge : j < 10^j := Nat.lt_pow_self (by decide)
  have hj : 0<j := by dsimp [L] at hL; omega
  have hmul : 10^j ≤ A*10^j := Nat.le_mul_of_pos_left _ hA
  refine ⟨A*10^j+z, ?_, separated_coprime _ _ _ _ hj hQ (dvd_mul_left _ _) hz hsm,
      separated_square_of _ _ _ ?_ ?_⟩ <;> dsimp [L] at hL <;> omega

lemma rough_general (A u k Q B : ℕ) (hA : 0<A) (hu : 0<u) (hk : 0<k) (hQ : 0<Q)
    (hAc : A.Coprime 10) (hus : u ∣ 10^7)
    (h1 : 2*A*u ≤ 10^k) (h2 : 2*A^2 ≤ 10^k) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧
      digitSum (x^2)+digitSum (2*A^2-1) = 18*k+digitSum (u^2-1)+2*digitSum (A^2) := by
  let z := u*10^k-A
  have haB : A ≤ 10^k := by nlinarith [Nat.le_mul_of_pos_right A hA]
  have hau : A ≤ u*10^k := haB.trans (Nat.le_mul_of_pos_left _ hu)
  have haz : A+z = u*10^k := by dsimp [z]; omega
  have h10 : 10 ∣ u*10^k := (dvd_pow_self _ (by omega : k≠0)).trans (dvd_mul_left _ _)
  have hz : z.Coprime 10 := by
    by_contra hbad
    obtain ⟨r,hr,hrz,hrt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hsum : r ∣ z+A := by rw [add_comm,haz]; exact hrt.trans h10
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r,hr,(Nat.dvd_add_iff_right hrz).2 hsum,hrt⟩) hAc
  have hsm : ∀ r : ℕ, r.Prime → r ∣ A+z → r ∣ 10 := by
    intro r hr h
    rw [haz] at h
    rcases hr.dvd_mul.mp h with h | h
    · exact hr.dvd_of_dvd_pow (h.trans hus)
    · exact hr.dvd_of_dvd_pow h
  obtain ⟨x,hx,hc,hs⟩ := rough_separated A z Q B hA hQ hz hsm
  refine ⟨x,hx,hc,?_⟩
  let j := 2*A*z+z^2+1
  have hj := j.lt_pow_self (by decide : 1<10)
  have hx1 : 2*A*z<10^j := lt_trans (by dsimp [j]; omega) hj
  have hx2 : z^2<10^j := lt_trans (by dsimp [j]; omega) hj
  have hf := shifted_square_general A u k j hA hu h1 h2 hx1 hx2
  rw [separated_square_of _ _ _ hx1 hx2] at hf
  rw [hs]
  exact hf

lemma rough_residue (A u d s Q B : ℕ)
    (hA : 0<A) (hu : 0<u) (hQ : 0<Q) (ha : A.Coprime 10) (hsmooth : u ∣ 10^7)
    (hd : d+digitSum (2*A^2-1) = digitSum (u^2-1)+2*digitSum (A^2))
    (hb1 : 2*A*u ≤ 100) (hb2 : 2*A^2 ≤ 100) (hs : 36+d ≤ s) (hres : s%18=d%18) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  let k := (s-d)/18
  have hk : 2≤k := by dsimp [k]; omega
  have h100 : 100 ≤ (10:ℕ)^k := Nat.pow_le_pow_right (n := 10) (by decide) hk
  obtain ⟨x,hx,hc,h⟩ := rough_general A u k Q B hA hu (by omega) hQ ha hsmooth
    (hb1.trans h100) (hb2.trans h100)
  refine ⟨x,hx,hc,?_⟩
  dsimp [k] at h
  omega

theorem rough_square_from_37 (s Q B : ℕ) (hs : 37 ≤ s) (hm : s%3=1) (hQ : 0<Q) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  have hr : s%18=1 ∨ s%18=4 ∨ s%18=7 ∨ s%18=10 ∨ s%18=13 ∨ s%18=16 := by omega
  rcases hr with h | h | h | h | h | h
  · apply rough_residue 1 1 1 s Q B <;> first | assumption | decide
  · apply rough_residue 1 2 4 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 1 4 7 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 3 1 10 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 3 2 13 s Q B <;> first | assumption | decide | omega
  · apply rough_residue 3 4 16 s Q B <;> first | assumption | decide | omega

lemma small_rough (u v s Q B : ℕ) (hu : 0<u) (hQ : 0<Q)
    (hv : v.Coprime 10) (hs : u+v ∣ 10^7)
    (hval : digitSum (u^2)+digitSum (2*u*v)+digitSum (v^2)=s) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  obtain ⟨x,hx,hc,ht⟩ := rough_separated u v Q B hu hQ hv
    (fun r hr hd => hr.dvd_of_dvd_pow (hd.trans hs))
  exact ⟨x,hx,hc,ht.trans hval⟩

theorem rough_square_from_13 (s Q B : ℕ) (hs : 13 ≤ s) (hm : s%3=1) (hQ : 0<Q) :
    ∃ x : ℕ, B<x ∧ x.Coprime Q ∧ digitSum (x^2)=s := by
  by_cases h : 37 ≤ s
  · exact rough_square_from_37 s Q B h hm hQ
  have hc : s=13 ∨ s=16 ∨ s=19 ∨ s=22 ∨ s=25 ∨ s=28 ∨ s=31 ∨ s=34 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact small_rough 15 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 3 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 7 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 19 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 31 1 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 7 3 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 9 7 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)
  · exact small_rough 29 3 _ _ _ (by decide) hQ (by decide) (by decide) (by decide)

end A234429

namespace A234429

lemma fixed_factor (u k : ℕ) (hu : 0<u) (hk : 0<k) (h : (10*u-1).totient ∣ k) :
    ¬(u*10^(k+1)-1).Prime := by
  let d := 10*u-1
  have hd : 1<d := by dsimp [d]; omega
  have ht : Nat.Coprime 10 d := by
    change Nat.gcd 10 d = 1
    rw [Nat.gcd_rec,show d%10=9 by dsimp [d]; omega]
    decide
  obtain ⟨l,hl⟩ := h
  have he : 10^k ≡ 1 [MOD d] := by
    rw [hl]
    change 10^(d.totient*l) ≡ 1 [MOD d]
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient ht).pow l
  have he' : d ∣ 10^k-1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide) : 1 ≤ 10^k)).mp he.symm
  have hpow := pow_pos (by decide : 0<10) k
  have hu' : 0<u*10^(k+1) := by positivity
  have hsum : u*10^(k+1)-1 = (10*u)*(10^k-1)+d := by
    dsimp [d]
    zify [show 1 ≤ 10^k by omega,show 1≤10*u by omega, show 1 ≤ u*10^(k+1) by omega]
    ring
  have hdvd : d ∣ u*10^(k+1)-1 := by rw [hsum]; exact dvd_add (dvd_mul_of_dvd_right he' _) dvd_rfl
  have hlarge : d < u*10^(k+1)-1 := by
    rw [hsum]
    have h10 : 1 < 10^k := lt_of_lt_of_le (by decide : 1<10) (Nat.pow_le_pow_right (n := 10) (by decide) (show 1 ≤ k by omega))
    have hpos : 0 < (10*u)*(10^k-1) := Nat.mul_pos (by omega) (by omega)
    omega
  intro hp
  rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega

theorem finite_templates_miss (U : Finset ℕ) (hu : ∀ u∈U, 0<u) :
    ∃ M : ℕ, 0<M ∧ ∀ t : ℕ, 0<t → ∀ u∈U, ¬(u*10^(M*t+1)-1).Prime := by
  let M := ∏ u∈U, (10*u-1).totient
  have hM : 0<M := Finset.prod_pos fun u h =>
    Nat.totient_pos.mpr (by have := hu u h; omega)
  refine ⟨M,hM,?_⟩
  intro t ht u hU
  have hd : (10*u-1).totient ∣ M := Finset.dvd_prod_of_mem _ hU
  exact fixed_factor u (M*t) (hu u hU) (Nat.mul_pos hM ht) (dvd_mul_of_dvd_left hd t)

end A234429

open OMA.S_oeis_a234429 Finset

namespace A234429

def centered (k n : ℕ) : ℤ := 2*(digitSum n : ℤ)-9*k

lemma centered_append (k n d : ℕ) (hd : d<10) :
    centered (k+1) (n*10+d) = centered k n + (2*(d:ℤ)-9) := by
  rw [centered,← pow_one 10,decimal_join _ _ 1 (by simpa using hd)]
  have h1 : digitSum d = d := by interval_cases d <;> decide
  rw [h1,centered]
  push_cast
  ring

lemma sum_decimal_blocks (f : ℕ → ℤ) (N : ℕ) :
    (∑ x ∈ range (N*10), f x) = ∑ n ∈ range N, ∑ d ∈ range 10, f (n*10+d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ (n := N)]

lemma digit_moment_two (x : ℤ) :
    (∑ d ∈ range 10, (x+(2*(d:ℤ)-9))^2) = 10*x^2+330 := by
  norm_num [Finset.sum_range_succ]
  ring

lemma digit_moment_four (x : ℤ) :
    (∑ d ∈ range 10, (x+(2*(d:ℤ)-9))^4) = 10*x^4+1980*x^2+19338 := by
  norm_num [Finset.sum_range_succ]
  ring

lemma block_second_moment (k : ℕ) :
    (∑ n ∈ range (10^k), (centered k n)^2) = (10:ℤ)^k * (33*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 10 k,sum_decimal_blocks]
    simp_rw [Finset.sum_congr rfl (fun d (hd : d ∈ range 10) =>
      congrArg (·^2) (centered_append k _ d (mem_range.mp hd)))]
    simp_rw [digit_moment_two, Finset.sum_add_distrib,← Finset.mul_sum,ih]
    simp
    ring

lemma block_fourth_moment (k : ℕ) :
    5*(∑ n ∈ range (10^k), (centered k n)^4) =
      (10:ℤ)^k * (16335*(k:ℤ)^2-6666*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 10 k,sum_decimal_blocks]
    simp_rw [Finset.sum_congr rfl (fun d (hd : d ∈ range 10) =>
      congrArg (·^4) (centered_append k _ d (mem_range.mp hd)))]
    simp_rw [digit_moment_four, Finset.sum_add_distrib,← Finset.mul_sum,block_second_moment k]
    simp
    linear_combination 10*ih

def badBlocks (k t : ℕ) : Finset ℕ :=
  (range (10^k)).filter (fun n => t ≤ (centered k n).natAbs)

lemma badBlocks_bound (k t : ℕ) :
    (badBlocks k t).card * t^4 ≤ 3267 * k^2 * 10^k := by
  have hsum : ((badBlocks k t).card : ℤ) * (t:ℤ)^4 ≤
      ∑ n ∈ range (10^k), (centered k n)^4 := calc
    _ = ∑ _n ∈ badBlocks k t, (t:ℤ)^4 := by simp
    _ ≤ ∑ n ∈ badBlocks k t, (centered k n)^4 := by
      apply Finset.sum_le_sum
      intro n hn
      have ht := (mem_filter.mp hn).2
      change t ≤ (centered k n).natAbs at ht
      have hle : (t:ℤ) ≤ |centered k n| := by rw [← Int.natCast_natAbs]; exact_mod_cast ht
      simpa only [Even.pow_abs (by decide : Even 4)] using
        pow_le_pow_left₀ (Int.natCast_nonneg t) hle 4
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)
  have hfour := block_fourth_moment k
  have hn : 0 ≤ (10:ℤ)^k*(k:ℤ) := by positivity
  zify
  nlinarith

end A234429

open Finset Real

namespace A234429

def primeWindow (t : ℕ) : Finset ℕ :=
  Nat.primesLE (10^(t+5)) \ Nat.primesLE (10^(t+2))

lemma size_for_window (t : ℕ) : (t+5)^2 ≤ 10^(t+2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=t+2+1 by omega,pow_succ 10 (t+2)]
    calc
      _ ≤ (2*(t+5))^2 := Nat.pow_le_pow_left (by omega) 2
      _ = (t+5)^2*4 := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by decide)

lemma prime_window_size (t : ℕ) : 10^(t+5) ≤ 100*(t+5)*(primeWindow t).card := by
  let l := t+2
  let k := t+5
  let L := 10^l
  let N := 10^k
  have hrel : N=1000*L := by dsimp [N,L,k,l]; rw [show t+5=t+2+3 by omega,pow_add]; ring
  have hl : 2≤l := by dsimp [l]; omega
  have hk : k=l+3 := by rfl
  have hs : k^2 ≤ L := size_for_window t
  have hL : 1<(L:ℝ) := by exact_mod_cast (show 1<L by nlinarith only [hs,hl,hk])
  have hN : 1<(N:ℝ) := by rw [hrel]; push_cast; linarith
  have hlogL : log L = l*log 10 := by simp [L,log_pow]
  have hlogN : log N = k*log 10 := by simp [N,log_pow]
  have h10lo : 1 < log 10 := by linarith [log_ten_eq,log_two_gt_d9,log_five_gt_d9]
  have h10hi : log 10 < 3 := by linarith [log_ten_eq,log_two_lt_d9,log_five_lt_d9]
  have h4 : log 4 < 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have he := (div_le_iff₀ (log_pos hN)).mp (Chebyshev.pi_ge N)
  have hcorr : log ((N:ℝ)+1) ≤ (k+1)*log 10 := calc
    _ ≤ log ((N:ℝ)*10) := log_le_log (by positivity) (by linarith)
    _ = _ := by rw [log_mul (by positivity) (by norm_num),hlogN]; ring
  rw [hlogN] at he
  have hsR : (k:ℝ)^2 ≤ L := by exact_mod_cast hs
  have hrelR : (N:ℝ)=1000*L := by exact_mod_cast hrel
  have hkR : (k:ℝ)=l+3 := by exact_mod_cast hk
  have hlR : 2≤(l:ℝ) := by exact_mod_cast hl
  have hkpos : 0 < (k:ℝ) := by linarith
  have hsmall : (k+1:ℝ)*3 ≤ (N:ℝ)/10 := by
    nlinarith [sq_nonneg ((k:ℝ)-1)]
  have hprimeLower : (N:ℝ) ≤ 10*(k:ℝ)*N.primeCounting := by
    have hA : log ((N:ℝ)+1) ≤ (N:ℝ)/10 :=
      hcorr.trans ((mul_le_mul_of_nonneg_left h10hi.le (by positivity)).trans hsmall)
    have hB := mul_le_mul_of_nonneg_left (le_of_lt log_two_gt_d9) (show 0≤(N:ℝ) by positivity)
    have hC := mul_le_mul_of_nonneg_left h10hi.le
      (show 0 ≤ (N.primeCounting:ℝ)*k by positivity)
    nlinarith
  have hupper := Chebyshev.pi_le_log4_mul_div hL
  rw [Nat.floor_natCast,log_sqrt (by positivity),hlogL] at hupper
  have hlpos : 0 < (l:ℝ)*log 10/2 := by positivity
  have haux := (le_div_iff₀ hlpos).mp
    (show (L.primeCounting:ℝ)-√(L:ℝ) ≤ log 4 * L / ((l:ℝ)*log 10/2) by linarith)
  have hsqrt : (k:ℝ) ≤ √(L:ℝ) := (Real.le_sqrt (by positivity) (by positivity)).2 hsR
  have hroot : √(L:ℝ)*l ≤ L := by
    calc
      _ ≤ √(L:ℝ)*√(L:ℝ) := by gcongr; linarith
      _ = _ := Real.mul_self_sqrt (by positivity)
  have hprimeUpper : (L.primeCounting:ℝ)*l ≤ 7*L := by
    have hA := mul_le_mul_of_nonneg_right h4.le (show 0≤(L:ℝ) by positivity)
    have hB := mul_le_mul_of_nonneg_left h10hi.le (show 0≤√(L:ℝ)*l by positivity)
    have hC := mul_le_mul_of_nonneg_left h10lo.le (show 0≤(L.primeCounting:ℝ)*l by positivity)
    nlinarith
  have hpk : (L.primeCounting:ℝ)*k ≤ 21*L := by
    have hscaled := mul_le_mul_of_nonneg_left
      (show (k:ℝ) ≤ 3*l by linarith) (show 0≤(L.primeCounting:ℝ) by positivity)
    linarith
  have hc : (primeWindow t).card + L.primeCounting = N.primeCounting := by
    have hsub : L.primesLE ⊆ N.primesLE := Nat.primesLE_mono (by omega)
    change (N.primesLE \ L.primesLE).card+_ = _
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.sub_add_cancel (by simpa only [← Nat.primesLE_card_eq_primeCounting] using Finset.card_le_card hsub)]
  have hcr : ((primeWindow t).card:ℝ)+L.primeCounting=N.primeCounting := by exact_mod_cast hc
  change N ≤ 100*k*(primeWindow t).card
  zify
  have hLow : N ≤ 10*k*N.primeCounting := by exact_mod_cast hprimeLower
  have hUp : L.primeCounting*k ≤ 21*L := by exact_mod_cast hpk
  have hm := congrArg (fun x : ℕ => k*x) hc
  exact_mod_cast (show N ≤ 100*k*(primeWindow t).card by
    nlinarith [hm,hrel])

end A234429

namespace A234429

lemma same_quotient (a b N : ℕ) (hN : 0<N) (h : a/N=b/N) : b-a<N := by
  have ha := Nat.mod_add_div a N
  have hb := Nat.mod_add_div b N
  have hmod := Nat.mod_lt b hN
  rw [h] at ha
  omega

lemma high_block_inj_le (p q N : ℕ) (hp : N≤1000*p) (hN : 0<N)
    (hpq : p≤q) (hr : p%1000=q%1000) (hb : p^2/N=q^2/N) : p=q := by
  have hd := same_quotient (p^2) (q^2) N hN hb
  by_contra hne
  have hgap : p+1000 ≤ q := by omega
  have hsq := Nat.mul_self_le_mul_self hgap
  have hpow := Nat.pow_le_pow_left hpq 2
  have : q^2 < p^2+N := by omega
  nlinarith

lemma low_block_inj_le (p q k : ℕ) (hpq : p≤q) (hp : p.Coprime 10)
    (hr : p%20=q%20) (hh : (2*p)/10^k=(2*q)/10^k) (hb : p^2%10^k=q^2%10^k) :
    p=q := by
  let v := (p+q)/2
  have hv : v ≡ p [MOD 10] := by change ((p+q)/2)%10=p%10; omega
  have hvc : v.Coprime 10 := hv.gcd_eq.trans hp
  have hsum : 2*v=p+q := by dsimp [v]; omega
  have hsq : (10^k) ∣ q^2-p^2 :=
    (show p^2 ≡ q^2 [MOD 10^k] from hb).dvd'
  have hfact : q^2-p^2 = (2*(q-p))*v := by
    have hpow : p^2≤q^2 := Nat.pow_le_pow_left hpq 2
    zify [hpow,hpq]
    have he : 2*(v:ℤ)=(p:ℤ)+q := by exact_mod_cast hsum
    linear_combination ((p:ℤ)-q)*he
  rw [hfact] at hsq
  have hd : 10^k ∣ 2*(q-p) := (hvc.symm.pow_left k).dvd_of_dvd_mul_right hsq
  have hlt := same_quotient (2*p) (2*q) (10^k) (by positivity) hh
  by_contra hne
  have hdle := Nat.le_of_dvd (show 0<2*(q-p) by omega) hd
  omega

end A234429

open Finset OMA.S_oeis_a234429
namespace A234429
set_option maxRecDepth 4000

lemma window_facts {t p : ℕ} (hp : p∈primeWindow t) :
    p.Prime ∧ p<10^(t+5) ∧ 10^(t+5)≤1000*p ∧ p.Coprime 10 := by
  obtain ⟨hhi,hlo⟩ := mem_sdiff.mp hp
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hhi
  have hlt : 10^(t+2)<p := by
    by_contra! h
    exact hlo (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
  have he : (10:ℕ)^(t+5)=1000*10^(t+2) := by
    rw [show t+5=t+2+3 by omega,pow_add]; ring
  have h10 : 10<p := by
    have : (10:ℕ)^2≤10^(t+2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcop : p.Coprime 10 := hpr.coprime_iff_not_dvd.mpr (fun hd =>
    (not_le_of_gt h10) (Nat.le_of_dvd (by decide) hd))
  refine ⟨hpr,lt_of_le_of_ne hle ?_,by omega,hcop⟩
  rintro rfl
  have hdiv : (10^(t+5)) ∣ 10 := hpr.dvd_of_dvd_pow (dvd_refl _)
  have := Nat.le_of_dvd (by decide) hdiv
  omega

lemma high_filter_size (t : ℕ) (S : Finset ℕ) :
    ((primeWindow t).filter (fun p => p^2/10^(t+5)∈S)).card ≤ 1000*S.card := by
  let N := 10^(t+5)
  have hN : 0<N := by dsimp [N]; positivity
  let H := (primeWindow t).filter (fun p => p^2/N∈S)
  have h := Finset.card_le_card_of_injOn (s := H) (t := range 1000 ×ˢ S)
    (fun p => (p%1000,p^2/N)) (by
      intro p hp
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),(mem_filter.mp hp).2⟩) (by
      intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      rcases le_total p q with hle | hle
      · exact high_block_inj_le p q N (window_facts (mem_filter.mp hp).1).2.2.1 hN hle h1 h2
      · exact (high_block_inj_le q p N (window_facts (mem_filter.mp hq).1).2.2.1 hN hle
          h1.symm h2.symm).symm)
  simpa only [Finset.card_product,Finset.card_range] using h

lemma low_filter_size (t : ℕ) (S : Finset ℕ) :
    ((primeWindow t).filter (fun p => p^2%10^(t+5)∈S)).card ≤ 40*S.card := by
  let N := 10^(t+5)
  have hN : 0<N := by dsimp [N]; positivity
  let H := (primeWindow t).filter (fun p => p^2%N∈S)
  have h := Finset.card_le_card_of_injOn (s := H) (t := range 20 ×ˢ (range 2 ×ˢ S))
    (fun p => (p%20,(2*p/N,p^2%N))) (by
      intro p hp
      have hlt : p<N := (window_facts (mem_filter.mp hp).1).2.1
      refine mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_product.mpr
        ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).2 (by omega)),(mem_filter.mp hp).2⟩⟩) (by
      intro p hp q hq he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg (fun z : ℕ × (ℕ×ℕ) => z.2.1) he
      have h3 := congrArg (fun z : ℕ × (ℕ×ℕ) => z.2.2) he
      rcases le_total p q with hle | hle
      · exact low_block_inj_le p q _ hle (window_facts (mem_filter.mp hp).1).2.2.2 h1 h2 h3
      · exact (low_block_inj_le q p _ hle (window_facts (mem_filter.mp hq).1).2.2.2
          h1.symm h2.symm h3.symm).symm)
  simpa only [Finset.card_product,Finset.card_range,← Nat.mul_assoc] using h

lemma good_blocks (t T : ℕ) (hT : 400000000*(t+5)^3<T^4) :
    ∃ p∈primeWindow t, p^2/10^(t+5) ∉ badBlocks (t+5) T ∧
      p^2%10^(t+5) ∉ badBlocks (t+5) T := by
  let W := primeWindow t
  let k := t+5
  let S := badBlocks k T
  let N := 10^k
  have hN : 0<N := by dsimp [N]; positivity
  have hPop : N ≤ 100*k*W.card := prime_window_size t
  have hW : 0<W.card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hPop
    omega
  by_contra h
  push Not at h
  have hsub : W ⊆ W.filter (fun p => p^2/N∈S) ∪ W.filter (fun p => p^2%N∈S) := by
    intro p hp
    by_cases hh : p^2/N∈S
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h p hp hh⟩)
  have hcount : W.card ≤ 1040*S.card := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ 1000*S.card+40*S.card := Nat.add_le_add (high_filter_size t S) (low_filter_size t S)
    _ = _ := by ring
  have hs : S.card*T^4 ≤ 3267*k^2*N := badBlocks_bound k T
  have hcontr : W.card*T^4 ≤ W.card*(400000000*k^3) := calc
    _ ≤ (1040*S.card)*T^4 := Nat.mul_le_mul_right _ hcount
    _ = 1040*(S.card*T^4) := by ring
    _ ≤ 1040*(3267*k^2*N) := Nat.mul_le_mul_left _ hs
    _ ≤ 1040*(3267*k^2*(100*k*W.card)) := by gcongr
    _ ≤ W.card*(400000000*k^3) := by ring_nf; gcongr; decide
  exact hT.not_ge (Nat.le_of_mul_le_mul_left hcontr hW)

theorem nearby_prime_square (t T : ℕ) (hT : 400000000*(t+5)^3<T^4) :
    ∃ p : ℕ, p.Prime ∧ |(digitSum (p^2):ℤ)-9*(t+5)| < T := by
  obtain ⟨p,hw,hh,hl⟩ := good_blocks t T hT
  let k := t+5
  let N := 10^k
  have hN : 0<N := by dsimp [N]; positivity
  obtain ⟨hp,hpN,_,_⟩ := window_facts hw
  have hlow : p^2%N<N := Nat.mod_lt _ hN
  have hhigh : p^2/N<N := (Nat.div_lt_iff_lt_mul hN).2 (by
    change p^2 < 10^(t+5)*10^(t+5)
    simpa only [sq] using Nat.pow_lt_pow_left hpN (by decide : 2≠0))
  have small {v : ℕ} (hv : v ∉ badBlocks k T) (hvN : v<N) : |centered k v| < (T:ℤ) := by
    have he : (centered k v).natAbs<T := by
      by_contra! h
      exact hv (mem_filter.mpr ⟨mem_range.mpr hvN,h⟩)
    rw [← Int.natCast_natAbs]; exact_mod_cast he
  have hi := abs_lt.mp (small hh hhigh)
  have lo := abs_lt.mp (small hl hlow)
  have hj := decimal_join (p^2/N) (p^2%N) k hlow
  have hrep : p^2/N*10^k+p^2%N=p^2 := (Nat.div_add_mod' _ _)
  rw [hrep] at hj
  have hj' : (digitSum (p^2):ℤ)=digitSum (p^2/N)+digitSum (p^2%N) := by exact_mod_cast hj
  refine ⟨p,hp,abs_lt.mpr ?_⟩
  change -(T:ℤ) < (digitSum (p^2):ℤ)-9*k ∧ (digitSum (p^2):ℤ)-9*k<T
  unfold centered at hi lo
  dsimp only [N,k] at hj' ⊢
  omega

end A234429

open OMA.S_oeis_a234429 Finset Real
namespace A234429

lemma block_sum_real (f : ℕ → ℝ) (N : ℕ) :
    (∑ x ∈ range (N*10), f x) = ∑ n ∈ range N, ∑ d ∈ range 10, f (n*10+d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ (n := N)]

lemma digit_exp_pair (u v : ℝ) (hv : v^2 ≤ 81) :
    exp (u*v) + exp (-(u*v)) ≤ 2*exp (81*u^2/2) := by
  have h := cosh_le_exp_half_sq (u*v)
  have h2 : (u*v)^2/2 ≤ 81*u^2/2 := by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv)]
  rw [cosh_eq] at h
  linarith [h.trans (Real.exp_le_exp.mpr h2)]

lemma digit_exp_bound (u : ℝ) :
    (∑ d ∈ range 10, exp (u*(2*(d:ℝ)-9))) ≤ 10*exp (81*u^2/2) := by
  have h1 := digit_exp_pair u 1 (by norm_num)
  have h3 := digit_exp_pair u 3 (by norm_num)
  have h5 := digit_exp_pair u 5 (by norm_num)
  have h7 := digit_exp_pair u 7 (by norm_num)
  have h9 := digit_exp_pair u 9 (by norm_num)
  norm_num [Finset.sum_range_succ] at *
  linarith

lemma block_exp_bound (k : ℕ) (u : ℝ) :
    (∑ n ∈ range (10^k), exp (u*(centered k n:ℝ))) ≤
      10^k*exp (k*(81*u^2/2)) := by
  induction k with
  | zero => simp [centered,digitSum]
  | succ k ih =>
    rw [pow_succ 10 k,block_sum_real]
    have hre (n : ℕ) (d : ℕ) (hd : d∈range 10) :
        exp (u*(centered (k+1) (n*10+d):ℝ)) =
        exp (u*(centered k n:ℝ))*exp (u*(2*(d:ℝ)-9)) := by
      rw [centered_append _ _ _ (mem_range.mp hd)]
      push_cast
      rw [mul_add,Real.exp_add]
    calc
      _ = ∑ n ∈ range (10^k), exp (u*(centered k n:ℝ)) *
          (∑ d ∈ range 10, exp (u*(2*(d:ℝ)-9))) := by
            apply sum_congr rfl
            intro n _
            rw [Finset.mul_sum]
            exact sum_congr rfl (hre n)
      _ = (∑ n ∈ range (10^k), exp (u*(centered k n:ℝ))) * (∑ d ∈ range 10, exp (u*(2*(d:ℝ)-9))) := by rw [Finset.sum_mul]
      _ ≤ (10^k*exp (k*(81*u^2/2)))*(10*exp (81*u^2/2)) := by
        exact mul_le_mul ih (digit_exp_bound u) (by positivity) (by positivity)
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add,pow_succ]; ring

lemma abs_exp_le_pair {u : ℝ} (hu : 0≤u) (t : ℕ) (z : ℤ) (hz : t≤z.natAbs) :
    exp (u*t) ≤ exp (u*(z:ℝ))+exp ((-u)*(z:ℝ)) := by
  have ht : (t:ℤ)≤|z| := by rw [← Int.natCast_natAbs]; exact_mod_cast hz
  by_cases h : 0≤z
  · rw [abs_of_nonneg h] at ht
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (t:ℝ)≤z) hu)
    linarith [exp_pos ((-u)*(z:ℝ))]
  · rw [abs_of_neg (by omega)] at ht
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (t:ℝ) ≤ -(z:ℝ)) hu)
    rw [mul_neg,← neg_mul] at hh
    linarith [exp_pos (u*(z:ℝ))]

lemma block_exp_tail (k T : ℕ) (hk : 0<k) :
    ((badBlocks k T).card:ℝ) ≤ 2*10^k*exp (-(T:ℝ)^2/(162*k)) := by
  let u : ℝ := T/(81*k)
  have hu : 0≤u := by dsimp [u]; positivity
  let S := badBlocks k T
  have haux : (S.card:ℝ)*exp (u*T) ≤ 2*10^k*exp (k*(81*u^2/2)) := calc
    _ = ∑ _n ∈ S, exp (u*T) := by simp
    _ ≤ ∑ n ∈ S, (exp (u*(centered k n:ℝ))+exp ((-u)*(centered k n:ℝ))) := by
      exact sum_le_sum (fun n hn => abs_exp_le_pair hu T _ (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ range (10^k), (exp (u*(centered k n:ℝ))+exp ((-u)*(centered k n:ℝ))) :=
      sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h := block_exp_bound k (-u)
      rw [neg_sq] at h
      linarith [block_exp_bound k u]
  have hdiv := (le_div_iff₀ (exp_pos (u*T))).2 haux
  refine hdiv.trans_eq ?_
  rw [mul_div_assoc,← Real.exp_sub]
  congr 2
  dsimp [u]
  field_simp
  ring
end A234429

open OMA.S_oeis_a234429 Finset Real
namespace A234429

lemma prime_outside_blocks (t : ℕ) (S : Finset ℕ)
    (hc : 1040*S.card < (primeWindow t).card) :
    ∃ p ∈ primeWindow t, p^2/10^(t+5) ∉ S ∧ p^2%10^(t+5) ∉ S := by
  let W := primeWindow t
  let N := 10^(t+5)
  by_contra h
  push Not at h
  have hsub : W ⊆ W.filter (fun p => p^2/N∈S) ∪ W.filter (fun p => p^2%N∈S) := by
    intro p hp
    by_cases hh : p^2/N∈S
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h p hp hh⟩)
  have hcount : W.card ≤ 1040*S.card := calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ 1000*S.card+40*S.card := Nat.add_le_add (high_filter_size t S) (low_filter_size t S)
    _ = _ := by ring
  exact hc.not_ge hcount

lemma gaussian_good_blocks (t T : ℕ)
    (hT : 162*(t+5:ℝ)*log (208000*(t+5:ℝ)) < (T:ℝ)^2) :
    ∃ p∈primeWindow t, p^2/10^(t+5) ∉ badBlocks (t+5) T ∧
      p^2%10^(t+5) ∉ badBlocks (t+5) T := by
  let k := t+5
  have hk : 0<k := by dsimp [k]; omega
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  change 162*((t:ℝ)+5)*_ < _ at hT
  have ht : 162*(k:ℝ)*log (208000*(k:ℝ)) < (T:ℝ)^2 := by simpa [k] using hT
  have hsmall : exp (-(T:ℝ)^2/(162*k)) < 1/(208000*(k:ℝ)) := by
    rw [neg_div,exp_neg,one_div,inv_lt_inv₀ (by positivity) (by positivity),← Real.log_lt_iff_lt_exp (by positivity)]
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have htail := block_exp_tail k T hk
  have hpop : (10:ℝ)^k ≤ 100*k*((primeWindow t).card:ℝ) := by exact_mod_cast prime_window_size t
  apply prime_outside_blocks
  have haux : (1040:ℝ)*(badBlocks k T).card <
      ((primeWindow t).card:ℝ) := calc
    _ ≤ 1040*(2*10^k*exp (-(T:ℝ)^2/(162*k))) := by gcongr
    _ < 1040*(2*10^k*(1/(208000*(k:ℝ)))) := by gcongr
    _ = 10^k/(100*(k:ℝ)) := by field_simp; ring
    _ ≤ _ := by apply (div_le_iff₀ (by positivity)).2; linarith
  exact_mod_cast haux

theorem gaussian_nearby_prime_square (t T : ℕ)
    (hT : 162*(t+5:ℝ)*log (208000*(t+5:ℝ)) < (T:ℝ)^2) :
    ∃ p : ℕ, p.Prime ∧ |(digitSum (p^2):ℤ)-9*(t+5)| < T := by
  obtain ⟨p,hw,hh,hl⟩ := gaussian_good_blocks t T hT
  let k := t+5
  let N := 10^k
  have hN : 0<N := by dsimp [N]; positivity
  obtain ⟨hp,hpN,_,_⟩ := window_facts hw
  have hlow : p^2%N<N := Nat.mod_lt _ hN
  have hhigh : p^2/N<N := (Nat.div_lt_iff_lt_mul hN).2 (by
    change p^2 < 10^(t+5)*10^(t+5)
    simpa only [sq] using Nat.pow_lt_pow_left hpN (by decide : 2≠0))
  have small {v : ℕ} (hv : v ∉ badBlocks k T) (hvN : v<N) : |centered k v| < (T:ℤ) := by
    have he : (centered k v).natAbs<T := by
      by_contra! h
      exact hv (mem_filter.mpr ⟨mem_range.mpr hvN,h⟩)
    rw [← Int.natCast_natAbs]; exact_mod_cast he
  have hi := abs_lt.mp (small hh hhigh)
  have lo := abs_lt.mp (small hl hlow)
  have hj := decimal_join (p^2/N) (p^2%N) k hlow
  have hrep : p^2/N*10^k+p^2%N=p^2 := (Nat.div_add_mod' _ _)
  rw [hrep] at hj
  have hj' : (digitSum (p^2):ℤ)=digitSum (p^2/N)+digitSum (p^2%N) := by exact_mod_cast hj
  refine ⟨p,hp,abs_lt.mpr ?_⟩
  change -(T:ℤ) < (digitSum (p^2):ℤ)-9*k ∧ (digitSum (p^2):ℤ)-9*k<T
  unfold centered at hi lo
  dsimp only [N,k] at hj' ⊢
  omega

end A234429

open OMA.S_oeis_a234429
namespace A234429

lemma moment_sample (i : ℕ) : ∃ s : ℕ, IsTerm s ∧
    9*(1000000000*(i+1)^4)<s+1000000000*(i+1)^3 ∧
    s<9*(1000000000*(i+1)^4)+1000000000*(i+1)^3 := by
  let C : ℕ := 1000000000
  let r := i+1
  let k := C*r^4
  let T := C*r^3
  have hr : 0<r := Nat.succ_pos _
  have hk : 5≤k := by dsimp [k,C]; have := pow_pos hr 4; omega
  have hshift : k-5+5=k := by omega
  have h : 400000000*(k-5+5)^3<T^4 := by
    rw [hshift]
    dsimp [k,T,C]
    ring_nf
    gcongr
    decide
  obtain ⟨p,hp,hp'⟩ := nearby_prime_square (k-5) T h
  have hk' : ((k-5:ℕ):ℤ)+5=(k:ℤ) := by omega
  rw [hk'] at hp'
  have ho := abs_lt.mp hp'
  refine ⟨_,⟨p,hp,rfl⟩,?_,?_⟩
  · change 9*k<_+T
    omega
  · change _<9*k+T
    omega

lemma samples_strict {f : ℕ → ℕ}
    (h : ∀ i, 9*(1000000000*(i+1)^4)<f i+1000000000*(i+1)^3 ∧
      f i<9*(1000000000*(i+1)^4)+1000000000*(i+1)^3) : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hu := (h i).2
  have hd := (h (i+1)).1
  have hsep : 9*(1000000000*(i+1)^4)+1000000000*(i+1)^3+
      1000000000*(i+1+1)^3 ≤ 9*(1000000000*(i+1+1)^4) := by
    ring_nf; omega
  omega

lemma term_set_infinite : (Set.ofPred IsTerm).Infinite := by
  choose f hmem hl hu using moment_sample
  exact (Set.infinite_range_of_injective
    (samples_strict (fun i => ⟨hl i,hu i⟩)).injective).mono (by
      rintro _ ⟨i,rfl⟩; exact hmem i)

theorem quartic_bound (i : ℕ) : a (i+1) ≤ 10000000000*(i+1)^4 := by
  choose f hmem hl hu using moment_sample
  have hm := samples_strict (fun i => ⟨hl i,hu i⟩)
  have hn : Nat.nth IsTerm i ≤ f i := Nat.nth_le_of_strictMonoOn_of_mapsTo (p := IsTerm) f
    (fun k _ => hmem k) (hm.strictMonoOn _)
  have hh := (hu i).le
  have ep : (i+1)^3 ≤ (i+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  change Nat.nth IsTerm i ≤ _
  omega

lemma tail_step (k : ℕ) : a (k+4)+3 ≤ a (k+1+4) := by
  have hmono := Nat.nth_strictMono term_set_infinite
  have hi : a (k+4)<a (k+1+4) := hmono (Nat.lt_succ_self (k+3))
  have hbase : 10 ≤ a (k+4) :=
    first_five.2.2.2.1 ▸ (hmono.monotone (show 3≤k+3 by omega))
  have h1 := prime_square_allowed _ (Nat.nth_mem_of_infinite term_set_infinite (k+3))
  have h2 := prime_square_allowed _ (Nat.nth_mem_of_infinite term_set_infinite (k+1+3))
  change allowed (a (k+4)) at h1
  change allowed (a (k+1+4)) at h2
  unfold allowed at h1 h2
  omega

theorem tail_lower_bound (k : ℕ) : 10+3*k ≤ a (k+4) := by
  induction k with
  | zero => exact first_five.2.2.2.1.ge
  | succ k ih => have := tail_step k; omega

theorem excess_monotone : Monotone (fun k : ℕ => a (k+4)-(10+3*k)) := by
  apply monotone_nat_of_le_succ
  intro k
  have := tail_step k
  omega
end A234429

open OMA.S_oeis_a234429
namespace A234429

theorem verified_prefix (k : ℕ) (hk : k≤530) : a (k+4) = 10+3*k :=
  (prefix_values 1600 certified_through_1600 (by decide)).2.2.2 k (by omega)

theorem verified_recurrence (n : ℕ) (hlo : 5<n) (hhi : n≤534) :
    (a n : ℤ)=2*(a (n-1):ℤ)-(a (n-2):ℤ) := by
  let k := n-6
  have h0 := verified_prefix k (by dsimp [k]; omega)
  have h1 := verified_prefix (k+1) (by dsimp [k]; omega)
  have h2 := verified_prefix (k+2) (by dsimp [k]; omega)
  rw [show n=k+2+4 by dsimp [k]; omega,show k+2+4-1=k+1+4 by omega,
    show k+2+4-2=k+4 by omega,h0,h1,h2]
  omega

theorem main_iff_arbitrarily_long_prefixes :
    (type_of% @OMA.S_oeis_a234429.main) ↔ ∀ b : ℕ, ∃ k≥b, a (k+4) = 10+3*k := by
  constructor
  · intro h b
    exact ⟨b,le_rfl,(prefix_values (10+3*b)
      (fun s hs _ hm => every_admissible h hs hm) (by omega)).2.2.2 b le_rfl⟩
  · intro h
    apply main_of_coverage
    intro s hs hm
    let b := (s-10)/3
    obtain ⟨k,hk,he⟩ := h b
    have hl := tail_lower_bound b
    have hle := excess_monotone hk
    change a (b+4)-(10+3*b) ≤ a (k+4)-(10+3*k) at hle
    rw [he,Nat.sub_self] at hle
    have hmem := Nat.nth_mem_of_infinite term_set_infinite (b+3)
    change IsTerm (a (b+4)) at hmem
    have hv : s=10+3*b := by dsimp [b]; omega
    rw [show a (b+4)=s by omega] at hmem
    exact hmem
end A234429

open OMA.S_oeis_a234429
namespace A234429

lemma prime_square_suffix (x j B : ℕ) (hc : x.Coprime 90) (hx : x^2<10^j) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p^2%10^j=x^2 ∧
      digitSum (x^2)<digitSum (p^2) ∧ digitSum (p^2) ≡ digitSum (x^2) [MOD 9] := by
  have h9 : x.Coprime 9 := hc.of_dvd_right (by decide)
  have h10 : x.Coprime 10 := hc.of_dvd_right (by decide)
  obtain ⟨p,hp,hpr,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (B+10^j)
    (q := 9*10^j) (by positivity) (Nat.coprime_mul_iff_right.mpr ⟨h9,h10.pow_right j⟩)
  have hm : p^2 ≡ x^2 [MOD 10^j] :=
    Nat.ModEq.of_dvd (dvd_mul_left _ _) (hmod.pow 2)
  rw [Nat.ModEq,Nat.mod_eq_of_lt hx] at hm
  have hsplit := decimal_join (p^2/10^j) (p^2%10^j) j (Nat.mod_lt _ (by positivity))
  rw [Nat.div_add_mod',hm] at hsplit
  have hpos : 0 < p^2/10^j := Nat.div_pos (by nlinarith [Nat.le_self_pow (by decide : 2≠0) p]) (by positivity)
  have hsum := digitSum_pos _ hpos
  have hh : p^2 ≡ x^2 [MOD 9] := Nat.ModEq.of_dvd (dvd_mul_right _ _) (hmod.pow 2)
  exact ⟨p,by omega,hpr,hm,by omega,(Nat.modEq_nine_digits_sum _).symm.trans
    (hh.trans (Nat.modEq_nine_digits_sum _))⟩

theorem attainable_suffix (s B : ℕ) (hs : 13 ≤ s) (hm : s%3=1) :
    ∃ p j : ℕ, B<p ∧ p.Prime ∧ digitSum (p^2%10^j)=s ∧
      s<digitSum (p^2) ∧ digitSum (p^2) ≡ s [MOD 9] := by
  obtain ⟨x,_,hc,he⟩ := rough_square_from_13 s 90 0 hs hm (by decide)
  obtain ⟨p,hB,hp,hsq,hgt,hmod⟩ := prime_square_suffix x (x^2) B hc
    (Nat.lt_pow_self (by decide))
  exact ⟨p,x^2,hB,hp,by rwa [hsq],he ▸ hgt,he ▸ hmod⟩

theorem main_of_suffix_descent
    (h : ∀ p j : ℕ, p.Prime → 13≤digitSum (p^2%10^j) → digitSum (p^2%10^j)%3=1 →
      digitSum (p^2%10^j)<digitSum (p^2) → digitSum (p^2) ≡ digitSum (p^2%10^j) [MOD 9] →
      IsTerm (digitSum (p^2%10^j))) : type_of% @OMA.S_oeis_a234429.main := by
  apply main_of_coverage
  intro s hs hm
  by_cases hl : s<13
  · have : s=10 := by omega
    exact this ▸ ⟨19,by decide,by decide⟩
  obtain ⟨p,j,_,hp,he,hgt,hmod⟩ := attainable_suffix s 0 (by omega) hm
  subst s
  exact h p j hp (by omega) hm hgt hmod
end A234429

open OMA.S_oeis_a234429
namespace A234429

def blockVal (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::l => blockVal B l * B + d

lemma blockVal_sum (k : ℕ) (l : List ℕ) (hb : ∀ d∈l, d<10^k) :
    digitSum (blockVal (10^k) l) = (l.map digitSum).sum := by
  induction l with
  | nil => simp [blockVal,digitSum]
  | cons d l ih =>
    rw [blockVal,decimal_join _ _ _ (hb d (by simp)),ih (fun i hi => hb i (by simp [hi]))]
    simp [Nat.add_comm]

lemma blockVal_lt (B : ℕ) (l : List ℕ) (_hB : 0<B) (hb : ∀ d∈l, d<B) :
    blockVal B l<B^l.length := by
  induction l with
  | nil => simp [blockVal]
  | cons d l ih =>
    have hd := hb d (by simp)
    have hh := ih (fun i hi => hb i (by simp [hi]))
    simp only [blockVal,List.length_cons,pow_succ]
    nlinarith [Nat.mul_le_mul_right B (show blockVal B l+1≤B^l.length by omega)]

def balancedPoly (B : ℕ) := B^4+B^2-(B+1)

lemma balanced_polynomial_add (B : ℕ) (hB : 2≤B) :
    balancedPoly B + (B+1) = B^4+B^2 := by
  exact Nat.sub_add_cancel (by nlinarith [sq_nonneg (B-1:ℤ),Nat.le_self_pow (by decide : 4≠0) B])

lemma balanced_linear_value (B w : ℕ) (hB : 2≤B) (hw : 0<w) (hwB : w<B) :
    w*balancedPoly B=blockVal B [B-w,B-w-1,w-1,0,w] := by
  have he := balanced_polynomial_add B hB
  simp [blockVal]
  zify [show w≤B by omega,show 1≤B-w by omega,show 1≤w by omega] at *
  linear_combination (w:ℤ)*he

lemma balanced_linear (k w : ℕ) (hw : 0<w) (hwB : w<10^k) :
    digitSum (w*balancedPoly (10^k))=18*k := by
  let B := 10^k
  change digitSum (w*balancedPoly B)=_
  rw [balanced_linear_value B w (by omega) hw hwB,blockVal_sum]
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have h0 : digitSum 0=0 := by decide
    have h1 := decimal_complement k (B-w) (w-1) (by change _=B; omega)
    have h2 := decimal_complement k (B-w-1) w (by change _=B; omega)
    omega
  · simpa only [List.mem_cons,List.not_mem_nil,or_false] using
      (show ∀ d : ℕ, d=B-w ∨ d=B-w-1 ∨ d=w-1 ∨ d=0 ∨ d=w → d<B by omega)

def squareBlockList (B v : ℕ) := [v,2*v,B-v,B-2*v-1,B-v-1,B-2*v-1,2*v-1,0,v]

lemma balanced_square_value (B v : ℕ) (hv : 0<v) (hvB : 2*v<B) :
    v*(balancedPoly B)^2 = blockVal B (squareBlockList B v) := by
  have he := balanced_polynomial_add B (by omega)
  simp [blockVal,squareBlockList]
  zify [show v≤B by omega,show 2*v≤B by omega,show 1≤B-v by omega,
    show 1≤B-2*v by omega,show 1≤2*v by omega] at *
  have h : (balancedPoly B:ℤ)=B^4+B^2-((B:ℤ)+1) := by linarith
  rw [h]
  ring

lemma decimal_pred (n : ℕ) (hn : n%10≠0) : digitSum n=digitSum (n-1)+1 := by
  rw [decimal_split n,decimal_split (n-1),show (n-1)/10=n/10 by omega]
  omega

lemma balanced_square (k v : ℕ) (hv : 0<v) (hvB : 2*v<10^k)
    (h1 : v%10≠0) (h2 : (2*v)%10≠0) :
    digitSum (v*(balancedPoly (10^k))^2)=36*k := by
  let B := 10^k
  rw [balanced_square_value _ _ hv hvB,blockVal_sum]
  · change (List.map digitSum (squareBlockList B v)).sum=36*k
    simp only [squareBlockList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    have h0 : digitSum 0=0 := by decide
    have he1 := decimal_complement k (B-v) (v-1) (by change _=B; omega)
    have he2 := decimal_complement k (B-2*v-1) (2*v) (by change _=B; omega)
    have he3 := decimal_complement k (B-v-1) v (by change _=B; omega)
    have hp1 := decimal_pred v h1
    have hp2 := decimal_pred (2*v) h2
    omega
  · simp only [squareBlockList,List.mem_cons,List.not_mem_nil,or_false]
    omega

lemma balanced_square_lt (k v : ℕ) (hv : 0<v) (hvB : 2*v<10^k) :
    v*(balancedPoly (10^k))^2 < (10^k)^9 := by
  rw [balanced_square_value _ _ hv hvB]
  exact blockVal_lt _ (squareBlockList _ _) (by positivity) (by
    simp only [squareBlockList,List.mem_cons,List.not_mem_nil,or_false]
    omega)

theorem progression_digit_sum (A t k : ℕ) (hA : 0<A) (ht : t%10=1)
    (hq : 2*t^2<10^k) (hw : 2*A*t<10^k) :
    digitSum ((A*(10^k)^9+t*balancedPoly (10^k))^2)=digitSum (A^2)+54*k := by
  let B := 10^k
  let P := balancedPoly B
  have htpos : 0<t := by omega
  have htwo : 0<2*A*t := by positivity
  have hcross : 2*A*t*P < B^9 := by
    rw [show P=balancedPoly B by rfl,balanced_linear_value _ _ (by omega) htwo hw]
    have hsmall := blockVal_lt B [B-2*A*t,B-2*A*t-1,2*A*t-1,0,2*A*t]
      (by dsimp [B]; positivity) (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)
    exact hsmall.trans_le (Nat.pow_le_pow_right (by dsimp [B]; positivity) (by simp))
  have hsquare : (t*P)^2<B^9 := by
    rw [mul_pow]
    exact balanced_square_lt _ _ (by positivity) hq
  have hv : t^2%10=1 := by rw [Nat.pow_mod,ht]
  have hv2 : (2*t^2)%10=2 := by omega
  have hsq := separated_square_of A (t*P) (k*9)
    (by rw [pow_mul,← mul_assoc]; exact hcross) (by rwa [pow_mul])
  rw [pow_mul] at hsq
  change digitSum ((A*B^9+t*P)^2)=_
  rw [hsq,← mul_assoc,mul_pow,balanced_linear _ _ htwo hw,
    balanced_square _ _ (by positivity) hq (by omega) (by omega)]
  omega

end A234429

open OMA.S_oeis_a234429
namespace A234429

lemma balanced_mod_ten (k : ℕ) (hk : 0<k) :
    balancedPoly (10^k) ≡ 9 [MOD 10] := by
  have hB : (10:ℕ)^k%10=0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
  have he := balanced_polynomial_add (10^k)
    (show 2≤(10:ℕ)^k from (by decide : 2≤10).trans
      (le_self_pow₀ (by decide) (by omega)))
  have h4 : ((10:ℕ)^k)^4%10=0 := by rw [Nat.pow_mod,hB]
  have h2 : ((10:ℕ)^k)^2%10=0 := by rw [Nat.pow_mod,hB]
  change balancedPoly (10^k)%10=9
  omega

lemma progression_reduced (A k : ℕ) (hk : 0<k) (hA : A ∣ 10^40) :
    (A*(10^k)^9+balancedPoly (10^k)).Coprime (10*balancedPoly (10^k)) := by
  let P := balancedPoly (10^k)
  let B := 10^k
  have hP : P.Coprime 10 := by
    change P.gcd 10=1
    exact (balanced_mod_ten k hk).gcd_eq.trans (by decide)
  have hA' : A.Coprime P := (hP.symm.pow_left 40).of_dvd_left hA
  have hB : (B^9).Coprime P := (hP.symm.pow_left k).pow_left 9
  have hd : 10 ∣ A*B^9 := dvd_mul_of_dvd_right
    ((dvd_pow_self 10 (by omega : k≠0)).trans (dvd_pow_self _ (by decide : 9≠0))) _
  have he : A*B^9+P ≡ P [MOD 10] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right P
  exact Nat.coprime_mul_iff_right.mpr ⟨he.gcd_eq.trans hP,
    Nat.coprime_add_self_left.mpr (Nat.coprime_mul_iff_left.mpr ⟨hA',hB⟩)⟩

lemma progression_offsets (s : ℕ) (hs : 1600<s) (hm : s%3=1) :
    ∃ A k : ℕ, 0<A ∧ A≤10^12 ∧ A ∣ 10^40 ∧ 27≤k ∧
      digitSum (A^2)≤106 ∧ digitSum (A^2)+54*k=s := by
  by_cases h1 : s%54=1
  · refine ⟨1,(s-1)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (1^2)=1 by decide]
    omega
  by_cases h4 : s%54=4
  · refine ⟨2,(s-4)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (2^2)=4 by decide]
    omega
  by_cases h7 : s%54=7
  · refine ⟨4,(s-7)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (4^2)=7 by decide]
    omega
  by_cases h10 : s%54=10
  · refine ⟨8,(s-10)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (8^2)=10 by decide]
    omega
  by_cases h13 : s%54=13
  · refine ⟨16,(s-13)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (16^2)=13 by decide]
    omega
  by_cases h16 : s%54=16
  · refine ⟨8388608,(s-70)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (8388608^2)=70 by decide]
    omega
  by_cases h19 : s%54=19
  · refine ⟨64,(s-19)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (64^2)=19 by decide]
    omega
  by_cases h22 : s%54=22
  · refine ⟨128,(s-22)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (128^2)=22 by decide]
    omega
  by_cases h25 : s%54=25
  · refine ⟨256,(s-25)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (256^2)=25 by decide]
    omega
  by_cases h28 : s%54=28
  · refine ⟨15625,(s-28)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (15625^2)=28 by decide]
    omega
  by_cases h31 : s%54=31
  · refine ⟨1024,(s-31)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (1024^2)=31 by decide]
    omega
  by_cases h34 : s%54=34
  · refine ⟨78125,(s-34)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (78125^2)=34 by decide]
    omega
  by_cases h37 : s%54=37
  · refine ⟨4096,(s-37)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (4096^2)=37 by decide]
    omega
  by_cases h40 : s%54=40
  · refine ⟨3125,(s-40)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (3125^2)=40 by decide]
    omega
  by_cases h43 : s%54=43
  · refine ⟨16384,(s-43)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (16384^2)=43 by decide]
    omega
  by_cases h46 : s%54=46
  · refine ⟨2097152,(s-46)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (2097152^2)=46 by decide]
    omega
  by_cases h49 : s%54=49
  · refine ⟨17179869184,(s-103)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (17179869184^2)=103 by decide]
    omega
  by_cases h52 : s%54=52
  · refine ⟨152587890625,(s-106)/54,by decide,by decide,by decide,by omega,by decide,?_⟩
    rw [show digitSum (152587890625^2)=106 by decide]
    omega
  omega

lemma room_for_progression (k : ℕ) (hk : 27≤k) :
    10^11≤(10:ℕ)^((k-4)/2) ∧ 1000*((10:ℕ)^((k-4)/2))^2 ≤ 10^k := by
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← pow_mul,show 1000=(10:ℕ)^3 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem same_sum_progression (s : ℕ) (hs : 1600<s) (hm : s%3=1) :
    ∃ a d k : ℕ, 27≤k ∧ 54*k ≤ s ∧ s≤54*k+106 ∧ a.Coprime d ∧ 0<d ∧
      ∀ i : ℕ, i<10^((k-4)/2) → a+d*i<(10^k)^10 ∧ digitSum ((a+d*i)^2)=s := by
  obtain ⟨A,k,hA,hAs,hD,hk,hMax,he⟩ := progression_offsets s hs hm
  let B := 10^k
  let P := balancedPoly B
  have hP : 0<P := by
    have hx := balanced_mod_ten k (by omega)
    change P%10=9 at hx
    omega
  refine ⟨A*B^9+P,10*P,k,hk,by omega,by omega,progression_reduced A k (by omega) hD,
    by positivity,?_⟩
  intro i hi
  let L := 10^((k-4)/2)
  obtain ⟨hL,hbig⟩ := room_for_progression k hk
  change 10^11≤L at hL
  change 1000*L^2≤B at hbig
  have ht : 10*i+1 < 10*L := by omega
  have ht2 : 2*(10*i+1)^2 < B := by nlinarith [Nat.pow_lt_pow_left ht (by decide : 2≠0)]
  have hA10 : A≤10*L := by omega
  have hmt : 2*A*(10*i+1) < B := by
    have hmul := Nat.mul_le_mul hA10 ht.le
    nlinarith [show 0<L by omega]
  rw [show A*B^9+P+10*P*i=A*B^9+(10*i+1)*P by ring]
  constructor
  · have hB : 10^13<B := lt_of_lt_of_le (by decide : (10:ℕ)^13<10^14)
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hPbound : P<B^5 := by
      have he := balanced_polynomial_add B (by omega)
      change P+(B+1)=_ at he
      have h24 : B^2≤B^4 := Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (B^4) (show 2+1≤B by omega),pow_pos (show 0<B by omega) 4]
    have htB : 10*i+1<B := by nlinarith [sq_nonneg (10*i:ℤ)]
    have hlow : (10*i+1)*P<B^9 := calc
      _ < B*B^5 := Nat.mul_lt_mul_of_lt_of_le htB hPbound.le (by omega)
      _ = B^6 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ < (A+1)*B^9 := by nlinarith
      _ ≤ B*B^9 := Nat.mul_le_mul_right _ (by omega)
      _ = B^10 := by ring
  · exact (progression_digit_sum A (10*i+1) k hA (by omega) ht2 hmt).trans he
end A234429

open OMA.S_oeis_a234429 Finset
namespace A234429

lemma residue_rough_index (a d z : ℕ) (hc : a.Coprime d) :
    ∃ i : ℕ, i ≤ primorial z ∧ ∀ p : ℕ, p.Prime → p≤z → ¬p∣a+d*i := by
  let S := (Nat.primesLE z).filter (fun p => ¬p∣a)
  let i := ∏ p∈S, p
  have hdiv : i∣primorial z := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset S (Nat.primesLE z) id (filter_subset ..)
  refine ⟨i,Nat.le_of_dvd (primorial_pos _) hdiv,?_⟩
  intro p hp hpz he
  have hmem := Nat.mem_primesLE.mpr ⟨hpz,hp⟩
  by_cases hpa : p ∣ a
  · have hpd : ¬p ∣ d := by
      intro h
      have h1 := Nat.dvd_gcd hpa h
      rw [hc.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hpi : ¬p ∣ i := by
      intro h
      obtain ⟨q,hq,hd⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      obtain ⟨hQ,hqa⟩ := mem_filter.mp hq
      have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primesLE.mp hQ).2).mp hd
      exact hqa (heq ▸ hpa)
    exact (hp.dvd_mul.mp ((Nat.dvd_add_right hpa).mp he)).elim hpd hpi
  · have hi : p∣i := Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨hmem,hpa⟩)
    exact hpa ((Nat.dvd_add_left (dvd_mul_of_dvd_right hi d)).mp he)

theorem bounded_rough_witness (s : ℕ) (hs : 1600<s) (hm : s%3=1) :
    ∃ x : ℕ, x<10^(s/5) ∧ digitSum (x^2)=s ∧ ∀ p : ℕ, p.Prime → p∣x → s≤108*p+376 := by
  obtain ⟨a,d,k,hk,hlo,hhi,hc,_,hterms⟩ := same_sum_progression s hs hm
  let z := (k-4)/2
  obtain ⟨i,hi,havoid⟩ := residue_rough_index a d z hc
  have h4 : 4^z<(10:ℕ)^z := Nat.pow_lt_pow_left (by decide) (by dsimp [z]; omega)
  have hl := (hi.trans (primorial_le_four_pow z)).trans_lt h4
  obtain ⟨hsize,hval⟩ := hterms i hl
  refine ⟨_,hsize.trans_le ?_,hval,?_⟩
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro p hp hd
    have hgt : z<p := by
      by_contra! h
      exact havoid p hp h hd
    dsimp [z] at hgt
    omega
end A234429

open Finset
namespace A234429

lemma affine_residue (a d m : ℕ) (hm : 0 < m) (hc : d.Coprime m) :
    ∃ v : ℕ, ∀ i : ℕ, m∣a+d*i ↔ i ≡ v [MOD m] := by
  have : NeZero m := ⟨by omega⟩
  let u := ZMod.unitOfCoprime d hc
  let v : ZMod m := ↑u⁻¹*(-(a:ZMod m))
  refine ⟨v.val,fun i => ?_⟩
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  push_cast
  have hu : (↑u:ZMod m)=(d:ZMod m) := rfl
  rw [← hu]
  constructor
  · intro h
    have he : (u:ZMod m)*i = -a := by linear_combination h
    change _= ↑u⁻¹*(-(a:ZMod m))
    rw [← he,← mul_assoc,Units.inv_mul,one_mul]
  · intro h
    rw [h]
    dsimp only [v]
    rw [← mul_assoc,Units.mul_inv,one_mul,add_neg_cancel]

def divisorCount (a d L m : ℕ) :=
  ((range L).filter fun i => m∣a+d*i).card

lemma divisorCount_approx (a d L m : ℕ) (hm : 0 < m) (hc : d.Coprime m) :
    |(divisorCount a d L m:ℝ) - (L:ℝ)/m| ≤ 1 := by
  obtain ⟨v,hv⟩ := affine_residue a d m hm hc
  have he : (range L).filter (fun i => m∣a+d*i)=
      (range L).filter (fun i => i ≡ v [MOD m]) :=
    filter_congr (fun i _ => hv i)
  have hh : divisorCount a d L m = L/m + if v%m<L%m then 1 else 0 := by
    rw [divisorCount,he,← Nat.count_eq_card_filter_range]
    exact Nat.count_modEq_card _ hm _
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hlow : (L/m*m:ℕ)≤L := Nat.div_mul_le_self .. 
  have hhigh : L<(L/m+1)*m := by simpa only [mul_comm m] using Nat.lt_mul_div_succ L hm
  have hlo : ((L/m:ℕ):ℝ)≤(L:ℝ)/m := (le_div_iff₀ hpos).2 (by exact_mod_cast hlow)
  have hhi : (L:ℝ)/m<((L/m:ℕ):ℝ)+1 := (div_lt_iff₀ hpos).2 (by exact_mod_cast hhigh)
  rw [hh,abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith

end A234429

open Finset
namespace A234429

def smallSets (S : Finset ℕ) (r : ℕ) := S.powerset.filter (fun T => T.card≤r)
lemma mem_smallSets {S T : Finset ℕ} {r : ℕ} :
    T∈smallSets S r ↔ T⊆S ∧ T.card≤r := by simp [smallSets]

lemma slice_sum (S : Finset ℕ) (r : ℕ) (f : ℕ → ℝ) :
    ∑ T ∈ smallSets S r, f T.card = ∑ j ∈ range (r+1), (S.card.choose j:ℝ)*f j := by
  have h := sum_fiberwise_of_maps_to (s := smallSets S r) (t := range (r+1))
    (g := fun T : Finset ℕ => T.card)
    (fun T hT => mem_range.mpr (by have := (mem_smallSets.mp hT).2; omega)) (fun T => f T.card)
  rw [← h]
  apply sum_congr rfl
  intro j hj
  have H : (smallSets S r).filter (fun T => T.card=j) = S.powersetCard j := by
    ext T
    simp only [mem_filter,mem_smallSets,mem_powersetCard]
    have := mem_range.mp hj
    grind
  rw [H]
  calc
    _ = ∑ _T ∈ S.powersetCard j, f j := sum_congr rfl (fun T hT => congrArg f (mem_powersetCard.mp hT).2)
    _ = _ := by simp [card_powersetCard]

lemma smallSets_card_bound (S : Finset ℕ) (r z : ℕ) (hs : S.card≤z) (hz : 1≤z) :
    (smallSets S r).card ≤ (r+1)*z^r := by
  have h := slice_sum S r (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have he : ((smallSets S r).card:ℝ) ≤ (r+1:ℕ)*((z^r:ℕ):ℝ) := calc
    _ = _ := h
    _ ≤ ∑ _j ∈ range (r+1), ((z^r:ℕ):ℝ) := by
      apply sum_le_sum
      intro j hj
      exact_mod_cast (Nat.choose_le_pow S.card j).trans
        ((Nat.pow_le_pow_left hs j).trans (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hj; omega)))
    _ = _ := by simp
  exact_mod_cast he

def rowProduct (T : Finset ℕ) := ∏ p∈T, p

lemma rowProduct_dvd (T : Finset ℕ) (m : ℕ) (hpr : ∀ p∈T, Nat.Prime p) :
    rowProduct T∣m ↔ ∀ p∈T, p∣m := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [rowProduct]
  | @insert p T hp ih =>
    have hP := hpr p (mem_insert_self ..)
    have hT (q : ℕ) (hq : q∈T) := hpr q (mem_insert_of_mem hq)
    have hc : p.Coprime (rowProduct T) := hP.coprime_iff_not_dvd.mpr (by
      intro hd
      obtain ⟨q,hq,he⟩ := (hP.prime.dvd_finsetProd_iff id).mp hd
      exact hp (((Nat.prime_dvd_prime_iff_eq hP (hT q hq)).mp he) ▸ hq))
    rw [show rowProduct (insert p T)=p*rowProduct T by simp [rowProduct,hp]]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl|hq
      · exact (dvd_mul_right _ _).trans h
      · exact (ih hT).1 ((dvd_mul_left _ _).trans h) q hq
    · intro hh
      exact hc.mul_dvd_of_dvd_of_dvd (hh p (mem_insert_self ..))
        ((ih hT).2 (fun q hq => hh q (mem_insert_of_mem hq)))

lemma bonferroni_row (S : Finset ℕ) (r m : ℕ) (hpr : ∀ p∈S, Nat.Prime p) (hr : Odd r) :
    (∑ T ∈ smallSets S r, if rowProduct T∣m then (-1:ℝ)^T.card else 0) ≤
      if ∀ p∈S, ¬p∣m then (1:ℝ) else 0 := by
  classical
  let H := S.filter (fun p => p∣m)
  have hset : (smallSets S r).filter (fun T => rowProduct T∣m)=smallSets H r := by
    ext T
    simp only [mem_filter,mem_smallSets]
    constructor
    · rintro ⟨⟨hS,hc⟩,hd⟩
      exact ⟨fun p hp => mem_filter.mpr ⟨hS hp,(rowProduct_dvd T m
        (fun p hp => hpr p (hS hp))).1 hd p hp⟩,hc⟩
    · rintro ⟨hH,hc⟩
      have hS : T⊆S := hH.trans (filter_subset ..)
      exact ⟨⟨hS,hc⟩,(rowProduct_dvd T m (fun p hp => hpr p (hS hp))).2
        (fun p hp => (mem_filter.mp (hH hp)).2)⟩
  rw [← sum_filter,hset]
  by_cases hem : ∀ p∈S, ¬p∣m
  · have he : H=∅ := filter_eq_empty_iff.mpr hem
    rw [if_pos hem,he]
    have hz : smallSets ∅ r={∅} := by ext T; simp [mem_smallSets]; aesop
    simp [hz]
  · rw [if_neg hem,slice_sum]
    have hnon : H.Nonempty := by
      push Not at hem
      obtain ⟨p,hp,hd⟩ := hem
      exact ⟨p,mem_filter.mpr ⟨hp,hd⟩⟩
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hnon)
    rw [hn]
    have h := Int.alternating_sum_range_choose_eq_choose (n := n) (m := r)
    rw [hr.neg_one_pow] at h
    have he : (∑ j ∈ range (r+1), ((n+1).choose j:ℝ)*(-1:ℝ)^j)= -((n.choose r:ℕ):ℝ) := by
      simp only [neg_one_mul] at h
      calc
        _ = ∑ j ∈ range (r+1), (-1:ℝ)^j*((n+1).choose j:ℝ) := sum_congr rfl (fun j _ => mul_comm ..)
        _ = _ := by exact_mod_cast h
    rw [he]
    exact neg_nonpos.mpr (Nat.cast_nonneg _)
end A234429

open Finset
namespace A234429

lemma euler_products (z : ℕ) (S : Finset ℕ) (hs : ∀ p∈S, 2≤p ∧ p≤z+1) :
    (1:ℝ)/(z+1) ≤ ∏ p∈S, (1-(p:ℝ)⁻¹) ∧
    (∏ p∈S, (1+2*(p:ℝ)⁻¹)) ≤ (z+2:ℝ)^2 := by
  induction z generalizing S with
  | zero =>
    have he : S=∅ := eq_empty_iff_forall_notMem.mpr (by intro p hp; have := hs p hp; omega)
    norm_num [he]
  | succ z ih =>
    by_cases h : z+2∈S
    · let T := S.erase (z+2)
      have hT : ∀ p∈T, 2≤p ∧ p≤z+1 := by
        intro p hp
        obtain ⟨hne,hmem⟩ := mem_erase.mp hp
        have := hs p hmem
        omega
      obtain ⟨hl,hu⟩ := ih T hT
      have hs' : S=insert (z+2) T := (insert_erase h).symm
      have hne : z+2∉T := by simp [T]
      rw [hs',prod_insert hne,prod_insert hne]
      push_cast
      have hpos : (0:ℝ)<z+1 := by positivity
      have hpos' : (0:ℝ)<z+2 := by positivity
      constructor
      · calc
          _ = (1-((z:ℝ)+2)⁻¹)*(1/(z+1)) := by field_simp; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (by
            have h1 := (inv_le_one₀ hpos').2 (show 1≤(z:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) z])
            linarith)
      · calc
          _ ≤ (1+2*((z:ℝ)+2)⁻¹)*(z+2)^2 := by gcongr
          _ ≤ _ := by field_simp; nlinarith
    · obtain ⟨hl,hu⟩ := ih S (by
        intro p hp
        have := hs p hp
        have hh : p≠z+2 := by rintro rfl; exact h hp
        omega)
      push_cast
      constructor
      · exact (by gcongr <;> linarith : (1:ℝ)/(z+1+1)≤1/(z+1)) |>.trans hl
      · exact hu.trans (by gcongr <;> linarith)

noncomputable def inverseWeight (T : Finset ℕ) : ℝ := ∏ p∈T, (p:ℝ)⁻¹
noncomputable def signedWeight (T : Finset ℕ) : ℝ := (-1:ℝ)^T.card * inverseWeight T

lemma full_weight (S : Finset ℕ) :
    (∑ T∈S.powerset, signedWeight T) = ∏ p∈S, (1-(p:ℝ)⁻¹) := by
  simp only [sub_eq_add_neg,prod_one_add]
  apply sum_congr rfl
  intro T _
  simp [signedWeight,inverseWeight,Finset.prod_neg]

lemma weighted_abs (T : Finset ℕ) :
    |signedWeight T| = inverseWeight T := by
  rw [signedWeight,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg]
  unfold inverseWeight
  positivity

lemma scale_weight (T : Finset ℕ) :
    2^T.card*inverseWeight T = ∏ p∈T, (2*(p:ℝ)⁻¹) := by
  simp [inverseWeight,Finset.prod_mul_distrib]

lemma sieve_tail (z r : ℕ) (S : Finset ℕ) (hS : ∀ p∈S, 2≤p ∧ p≤z+1) :
    (1:ℝ)/(z+1) - (z+2)^2/2^r ≤ ∑ T∈smallSets S r, signedWeight T := by
  let V := S.powerset.filter (fun T => ¬T.card≤r)
  have he : (∑ T∈V, signedWeight T)+(∑ T∈smallSets S r, signedWeight T) =
      ∑ T∈S.powerset, signedWeight T := sum_filter_not_add_sum_filter ..
  have htail : (∑ T∈V, signedWeight T) * 2^r ≤ (z+2:ℝ)^2 := calc
    _ = ∑ T∈V, signedWeight T * 2^r := by rw [sum_mul]
    _ ≤ ∑ T∈V, (∏ p∈T, (2*(p:ℝ)⁻¹)) := by
      apply sum_le_sum
      intro T hT
      have hh : r≤T.card := by have := (mem_filter.mp hT).2; omega
      rw [← scale_weight,mul_comm (2^T.card:ℝ)]
      apply mul_le_mul (le_abs_self _ |>.trans_eq (weighted_abs T)) (pow_le_pow_right₀ (by norm_num) hh) (by positivity)
      unfold inverseWeight
      positivity
    _ ≤ ∑ T∈S.powerset, (∏ p∈T, (2*(p:ℝ)⁻¹)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = ∏ p∈S, (1+2*(p:ℝ)⁻¹) := (prod_one_add _).symm
    _ ≤ _ := (euler_products z S hS).2
  have hlo := (euler_products z S hS).1
  have htail' := (le_div_iff₀ (by positivity)).2 htail
  rw [full_weight] at he
  linarith
end A234429

open Finset
namespace A234429

lemma sieve_count_lower (a d L r : ℕ) (S : Finset ℕ)
    (hpr : ∀ p∈S, Nat.Prime p) (hc : ∀ p∈S, d.Coprime p) (hr : Odd r)
    (hmiss : ∀ i<L, ∃ p∈S, p∣a+d*i) :
    (L:ℝ)*(∑ T∈smallSets S r, signedWeight T) ≤ (smallSets S r).card := by
  classical
  let U := smallSets S r
  have hrow (i : ℕ) (hi : i∈range L) :
      (∑ T∈U, if rowProduct T∣a+d*i then (-1:ℝ)^T.card else 0) ≤ 0 := by
    obtain ⟨p,hp,hd⟩ := hmiss i (mem_range.mp hi)
    exact (bonferroni_row S r (a+d*i) hpr hr).trans_eq (if_neg (fun h => h p hp hd))
  have htotal : (∑ T∈U, (-1:ℝ)^T.card*(divisorCount a d L (rowProduct T):ℝ)) ≤ 0 := calc
    _ = ∑ T∈U, ∑ i∈range L, if rowProduct T∣a+d*i then (-1:ℝ)^T.card else 0 := by
      apply sum_congr rfl
      intro T _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    _ = _ := sum_comm
    _ ≤ ∑ _i∈range L, (0:ℝ) := sum_le_sum (fun i hi => hrow i hi)
    _ = 0 := by simp
  have hterm (T : Finset ℕ) (hT : T∈U) :
      (L:ℝ)*signedWeight T ≤ (-1:ℝ)^T.card*divisorCount a d L (rowProduct T)+1 := by
    have hsub := (mem_smallSets.mp hT).1
    have hm : 0 < rowProduct T := prod_pos (fun p hp => (hpr p (hsub hp)).pos)
    have hcop : d.Coprime (rowProduct T) := Nat.Coprime.prod_right (fun p hp => hc p (hsub hp))
    have he := divisorCount_approx a d L (rowProduct T) hm hcop
    have hW : inverseWeight T = (rowProduct T:ℝ)⁻¹ := by simp [inverseWeight,rowProduct]
    have he' := (abs_le.mp he)
    have hsign := neg_one_pow_eq_or ℝ T.card
    rw [signedWeight,hW,← div_eq_mul_inv] <;>
      rcases hsign with hh|hh <;> rw [hh] <;> ring_nf at * <;> linarith
  calc
    _ = ∑ T∈U, (L:ℝ)*signedWeight T := by rw [mul_sum]
    _ ≤ ∑ T∈U, ((-1:ℝ)^T.card*divisorCount a d L (rowProduct T)+1) :=
      sum_le_sum hterm
    _ = _ := by rw [sum_add_distrib]; simp [U]
    _ ≤ _ := add_le_of_nonpos_left htotal

theorem sieve_survivor (a d L z r : ℕ) (hcop : a.Coprime d) (hr : Odd r)
    (h : (r+1:ℕ)*((z+1:ℝ)^r) < (L:ℝ)*(1/(z+1:ℝ)-(z+2:ℝ)^2/2^r)) :
    ∃ i<L, ∀ p : ℕ, Nat.Prime p → p≤z+1 → ¬p∣a+d*i := by
  let S := (Nat.primesLE (z+1)).filter (fun p => ¬p∣d)
  have hS {p : ℕ} (hp : p∈S) := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hpr (p : ℕ) (hp : p∈S) := (hS hp).2
  have hcoprime (p : ℕ) (hp : p∈S) : d.Coprime p :=
    ((hpr p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm
  have hcard : S.card≤z+1 := by
    calc
      _ ≤ (Finset.Icc 1 (z+1)).card := Finset.card_le_card (fun p hp => mem_Icc.mpr ⟨(hpr p hp).pos,(hS hp).1⟩)
      _ = _ := by simp
  by_contra! hn
  have hmiss (i : ℕ) (hi : i<L) : ∃ p∈S, p∣a+d*i := by
    obtain ⟨p,hp,hpz,hdv⟩ := hn i hi
    have hd : ¬p∣d := by
      intro hd
      have ha := (Nat.dvd_add_left (dvd_mul_of_dvd_left hd i)).mp hdv
      have h1 := Nat.dvd_gcd ha hd
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    exact ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz,hp⟩,hd⟩,hdv⟩
  have huh := sieve_count_lower a d L r S hpr hcoprime hr hmiss
  have hh := sieve_tail z r S (fun p hp => ⟨(hpr p hp).two_le,(hS hp).1⟩)
  have h2 := smallSets_card_bound S r (z+1) hcard (by omega)
  have h3 : ((smallSets S r).card:ℝ) ≤ (r+1:ℕ)*(z+1:ℝ)^r := by exact_mod_cast h2
  exact (not_lt_of_ge (le_trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg L)) (huh.trans h3))) h
end A234429

open Finset OMA.S_oeis_a234429
namespace A234429

lemma brun_power_parameter (v : ℕ) :
    (4*v+6) * (2^v)^(4*v+5) * (2*2^v) ≤ 2^(10*(v+1)^2) := by
  have h1 : 4*v+6 ≤ (2:ℕ)^(4*v+6) := (Nat.lt_pow_self (by decide)).le
  calc
    _ ≤ 2^(4*v+6) * (2^v)^(4*v+5) * (2*2^v) := by gcongr
    _ = 2^((4*v+6)+v*(4*v+5)+(1+v)) := by simp only [pow_add,pow_one,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem rough_progression_index (a d L v : ℕ) (hcop : a.Coprime d)
    (hL : 2^(10*(v+1)^2)<L) :
    ∃ i<L, ∀ p : ℕ, p.Prime → p≤2^v → ¬p∣a+d*i := by
  let q := (2:ℕ)^v
  have hq : 1≤q := by dsimp [q]; exact Nat.one_le_pow _ _ (by decide)
  have hq' : 1≤(q:ℝ) := by exact_mod_cast hq
  have hq0 : 0<(q:ℝ) := by linarith
  have hden : (2:ℝ)^(4*v+5)=32*(q:ℝ)^4 := by
    rw [pow_add,show 4*v=v*4 by omega,pow_mul]
    dsimp [q]
    push_cast
    ring
  have ht : (q+1:ℝ)^2/2^(4*v+5) ≤ 1/(2*(q:ℝ)) := by
    rw [hden,div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (q+1:ℝ)^2≤(2*(q:ℝ))^2 := by gcongr; linarith
    have hp : (q:ℝ)^3≤(q:ℝ)^4 := pow_le_pow_right₀ hq' (by decide)
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0≤2*(q:ℝ) by positivity)]
  have hsur : 1/(2*(q:ℝ)) ≤ 1/(q:ℝ)-(q+1:ℝ)^2/2^(4*v+5) := by
    have he : 1/(q:ℝ) = 1/(2*(q:ℝ))+1/(2*(q:ℝ)) := by field_simp; ring
    linarith
  have hc : ((4*v+6:ℕ):ℝ)*(q:ℝ)^(4*v+5)*(2*(q:ℝ)) < (L:ℝ) := by
    exact_mod_cast (brun_power_parameter v).trans_lt hL
  have hCard := (lt_div_iff₀ (by positivity : 0<2*(q:ℝ))).2 hc
  have h : ((4*v+5+1:ℕ):ℝ)*((q-1:ℕ)+1:ℝ)^(4*v+5) <
      (L:ℝ)*(1/((q-1:ℕ)+1:ℝ)-((q-1:ℕ)+2:ℝ)^2/2^(4*v+5)) := by
    have h1 : ((q-1:ℕ):ℝ)+1=(q:ℝ) := by exact_mod_cast (by omega : q-1+1=q)
    have h2 : ((q-1:ℕ):ℝ)+2=(q:ℝ)+1 := by linarith
    rw [h1,h2]
    refine hCard.trans_le ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hsur (Nat.cast_nonneg L)
  obtain ⟨i,hi,hp⟩ := sieve_survivor a d L (q-1) (4*v+5) hcop ⟨2*v+2,by omega⟩ h
  exact ⟨i,hi,fun p hpr hz => hp p hpr (by change p≤q at hz; omega)⟩

theorem exponential_rough_witness (s v : ℕ) (hs : 2000*(v+1)^2 ≤ s) (hm : s%3=1) :
    ∃ x : ℕ, x<10^(s/5) ∧ digitSum (x^2)=s ∧ ∀ p : ℕ, p.Prime → p∣x → 2^v<p := by
  have h0 : 1≤(v+1)^2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨a,d,k,hk,hlo,hhi,hc,_,hterms⟩ := same_sum_progression s (by omega) hm
  let g := (k-4)/2
  have hgl : 10*(v+1)^2≤g := by dsimp [g]; omega
  have hL : 2^(10*(v+1)^2) < (10:ℕ)^g := calc
    _ ≤ 2^g := Nat.pow_le_pow_right (by decide) hgl
    _ < _ := Nat.pow_lt_pow_left (by decide) (by dsimp [g]; omega)
  obtain ⟨i,hi,hp⟩ := rough_progression_index _ _ _ v hc hL
  obtain ⟨hx,he⟩ := hterms i hi
  refine ⟨_,hx.trans_le ?_,he,fun p hpr hd => lt_of_not_ge (fun h => hp p hpr h hd)⟩
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)
end A234429
