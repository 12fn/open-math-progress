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

theorem OMA.solution : type_of% @OMA.S_oeis_a234429.main := by
  apply A234429.main_of_coverage
  intro s hs hm
  by_cases hb : s ≤ 1600
  · exact A234429.certified_through_1600 s hs hb hm
  · change ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a234429.digitSum (p^2)=s
