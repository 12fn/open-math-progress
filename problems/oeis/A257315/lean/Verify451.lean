import Base
namespace Shift32.Prefix
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def checkDiv (x : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (x < d*d)
  | k+1, d => if x < d*d then true else
    if x%d == 0 then false else checkDiv x k (d+1)

def primeTest (x : ℕ) : Bool := decide (2 ≤ x) && checkDiv x x 2

lemma checkDiv_spec (x k d : ℕ) (hd : 2 ≤ d) (hk : x ≤ d+k) :
    checkDiv x k d = true ↔ ∀ e : ℕ, d ≤ e → e*e ≤ x → ¬ e ∣ x := by
  induction k generalizing d with
  | zero =>
    have ht : x < d*d := by nlinarith
    simp only [checkDiv,decide_eq_true_eq,ht,true_iff]
    intro e he hsq
    exact (ht.not_ge ((Nat.mul_self_le_mul_self he).trans hsq)).elim
  | succ k ih =>
    rw [checkDiv]
    split
    next ht =>
      simp only [true_iff]
      intro e he hsq
      exact (ht.not_ge ((Nat.mul_self_le_mul_self he).trans hsq)).elim
    next ht =>
      split
      next hm =>
        simp only [Bool.false_eq_true,false_iff]
        exact fun h => h d le_rfl (le_of_not_gt ht) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm))
      next hm =>
        rw [ih (d+1) (by omega) (by omega)]
        constructor
        · intro h e he hsq
          rcases he.eq_or_lt with rfl | hgt
          · exact fun he => hm (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd he))
          exact h e hgt hsq
        · exact fun h e he => h e (by omega)

lemma primeTest_spec (x : ℕ) : primeTest x = true ↔ x.Prime := by
  rw [primeTest,Bool.and_eq_true,decide_eq_true_eq,checkDiv_spec _ _ _ le_rfl (by omega)]
  constructor
  · rintro ⟨hx,h⟩
    by_contra hno
    have hp := Nat.minFac_prime (by omega : x ≠ 1)
    have hs := Nat.minFac_sq_le_self (by omega : x > 0) hno
    rw [pow_two] at hs
    exact h _ hp.two_le hs (Nat.minFac_dvd _)
  · intro hp
    refine ⟨hp.two_le,?_⟩
    intro e he hsq hd
    rcases hp.eq_one_or_self_of_dvd e hd with h | rfl
    · omega
    nlinarith

def multiples (l : List ℕ) (f : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (!primeTest (f*(k+1)-32) || l.contains (f*(k+1))) && multiples l f k

lemma multiples_spec {l : List ℕ} {f k : ℕ} (h : multiples l f k = true) :
    ∀ t, 1 ≤ t → t ≤ k → (f*t-32).Prime → f*t ∈ l := by
  induction k with
  | zero => intro t ht hl; omega
  | succ k ih =>
    rw [multiples,Bool.and_eq_true] at h
    intro t ht hl hp
    rcases hl.eq_or_lt with rfl | hlt
    · have hx := h.1
      simpa [(primeTest_spec _).mpr hp] using hx
    exact ih h.2 t ht (by omega) hp

def stepTest (l : List ℕ) (fs : List ℕ) (m : ℕ) : Bool :=
  (fs.prod == l.headI) && fs.all primeTest && primeTest (m-32) &&
  !(l.contains m) && decide (1 < Nat.gcd m l.headI) &&
  fs.all (fun f => multiples l f ((m-1)/f))

lemma factor_mem {q : ℕ} (hq : q.Prime) {fs : List ℕ}
    (hp : fs.all primeTest = true) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil =>
    have h := Nat.eq_one_of_dvd_one (by simpa using hd : q ∣ 1)
    exact (hq.ne_one h).elim
  | cons f fs ih =>
    rw [List.prod_cons] at hd
    rw [List.all_cons,Bool.and_eq_true] at hp
    rcases hq.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq
        ((primeTest_spec f).mp hp.1)).mp h))
    exact List.mem_cons.mpr (.inr (ih hp.2 h))

lemma stepTest_spec {n m : ℕ} {fs : List ℕ} (hn : 2 ≤ n)
    (h : stepTest (L (n-1)) fs m = true) : a (n+1) = m := by
  simp only [stepTest,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    decide_eq_true_eq,primeTest_spec] at h
  obtain ⟨⟨⟨⟨⟨he,hfs⟩,hp⟩,hnmem⟩,hg⟩,hcheck⟩ := h
  obtain ⟨hnew,hgcd,hmin⟩ := a_step_props hn
  have h2 := hp.two_le
  have hle := hmin m ⟨m-32,hp,by omega⟩ (by simpa using hnmem) hg
  apply hle.eq_or_lt.resolve_right
  intro hlt
  let g := Nat.gcd (a (n+1)) (a n)
  have hgp : 1 < g := hgcd
  let q := g.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ a n := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
  have hfsq : q ∈ fs := factor_mem hq hfs (by rw [he]; exact hd)
  have hc := List.all_eq_true.mp hcheck q hfsq
  have hd' : q ∣ a (n+1) := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
  obtain ⟨t,ht⟩ := hd'
  have hy := (a_odd_and_ge_35 (by omega : 2 ≤ n+1)).2
  have ht1 : 1 ≤ t := by by_contra! h0; rw [show t = 0 by omega,mul_zero] at ht; omega
  have htk : t ≤ (m-1)/q :=
    (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [Nat.mul_comm]; omega)
  apply hnew
  rw [ht]
  apply multiples_spec hc t ht1 htk
  rw [← ht]
  exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ n+1))

abbrev Trace := List (List ℕ × ℕ)

def checkTrace : List ℕ → Trace → Bool
  | _, [] => true
  | l, (fs,m)::xs => stepTest l fs m && checkTrace (m::l) xs

lemma follows {n : ℕ} (hn : 2 ≤ n) :
    L n = a (n+1) :: L (n-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  simp [L,a]

lemma trace_spec {n : ℕ} (hn : 2 ≤ n) {t : Trace}
    (h : checkTrace (L (n-1)) t = true) :
    ∀ m ∈ t.map Prod.snd, ∃ i, n < i ∧ i ≤ n+t.length ∧ a i = m := by
  induction t generalizing n with
  | nil => simp
  | cons entry t ih =>
    obtain ⟨fs,y⟩ := entry
    rw [checkTrace,Bool.and_eq_true] at h
    have he := stepTest_spec hn h.1
    have hl : L (n+1-1) = y :: L (n-1) := by rw [Nat.add_sub_cancel,follows hn,he]
    have ht := h.2
    rw [← hl] at ht
    intro m hm
    simp only [List.map_cons,List.mem_cons] at hm
    rw [List.length_cons]
    rcases hm with rfl | hm
    · exact ⟨n+1,by omega,by omega,he⟩
    obtain ⟨i,hi,hj,ha⟩ := ih (by omega : 2 ≤ n+1) ht m hm
    exact ⟨i,by omega,by omega,ha⟩

def checkCover (l : List ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (!primeTest n || l.contains (n+32)) && checkCover l n

lemma checkCover_spec {l : List ℕ} {b : ℕ} (h : checkCover l b = true)
    {p : ℕ} (hp : p.Prime) (hb : p < b) : p+32 ∈ l := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [checkCover,Bool.and_eq_true] at h
    rcases (show p ≤ b by omega).eq_or_lt with rfl | hl
    · simpa [(primeTest_spec p).mpr hp] using h.1
    exact ih h.2 hl

def certificate (t : Trace) (b : ℕ) : Bool :=
  checkTrace [35,34] t && checkCover (34::35::t.map Prod.snd) b

lemma certificate_sound {b : ℕ} {t : Trace} (h : certificate t b = true)
    (p : ℕ) (hp : p.Prime) (hb : p < b) :
    ∃ i, 1 ≤ i ∧ i ≤ 2+t.length ∧ a i - 32 = p := by
  rw [certificate,Bool.and_eq_true] at h
  have hm := checkCover_spec h.2 hp hb
  simp only [List.mem_cons] at hm
  rcases hm with h1 | h2 | hm
  · exact ⟨1,by omega,by omega,by change 34-32=p; omega⟩
  · exact ⟨2,by omega,by omega,by change 35-32=p; omega⟩
  obtain ⟨i,hi,hj,he⟩ := trace_spec (t := t) (by decide : 2 ≤ 2) h.1 (p+32) hm
  exact ⟨i,by omega,hj,by omega⟩

set_option maxRecDepth 8192 in
def sample : Trace := [
  ([5, 7], 45),
  ([3, 3, 5], 39),
  ([3, 13], 51),
  ([3, 17], 63),
  ([3, 3, 7], 49),
  ([7, 7], 91),
  ([7, 13], 105),
  ([3, 5, 7], 55),
  ([5, 11], 75),
  ([3, 5, 5], 69),
  ([3, 23], 93),
  ([3, 31], 99),
  ([3, 3, 11], 111),
  ([3, 37], 37),
  ([37], 259),
  ([7, 37], 133),
  ([7, 19], 171),
  ([3, 3, 19], 129),
  ([3, 43], 43),
  ([43], 301),
  ([7, 43], 189),
  ([3, 3, 3, 7], 135),
  ([3, 3, 3, 5], 85),
  ([5, 17], 115),
  ([5, 23], 145),
  ([5, 29], 195),
  ([3, 5, 13], 141),
  ([3, 47], 159),
  ([3, 53], 183),
  ([3, 61], 61),
  ([61], 793),
  ([13, 61], 169),
  ([13, 13], 273),
  ([3, 7, 13], 213),
  ([3, 71], 225),
  ([3, 3, 5, 5], 205),
  ([5, 41], 255),
  ([3, 5, 17], 231),
  ([3, 7, 11], 121),
  ([11, 11], 363),
  ([3, 11, 11], 243),
  ([3, 3, 3, 3, 3], 261),
  ([3, 3, 29], 303),
  ([3, 101], 309),
  ([3, 103], 103),
  ([103], 1339),
  ([13, 103], 325),
  ([5, 5, 13], 265),
  ([5, 53], 295),
  ([5, 59], 315),
  ([3, 3, 5, 7], 339),
  ([3, 113], 345),
  ([3, 5, 23], 369),
  ([3, 3, 41], 381),
  ([3, 127], 399),
  ([3, 7, 19], 343),
  ([7, 7, 7], 385),
  ([5, 7, 11], 405),
  ([3, 3, 3, 3, 5], 411),
  ([3, 137], 429),
  ([3, 11, 13], 441),
  ([3, 3, 7, 7], 453),
  ([3, 151], 465),
  ([3, 5, 31], 415),
  ([5, 83], 475),
  ([5, 5, 19], 495),
  ([3, 3, 5, 11], 451),
  ([11, 41], 649),
  ([11, 59], 531),
  ([3, 3, 59], 471),
  ([3, 157], 489),
  ([3, 163], 163),
  ([163], 1141),
  ([7, 163], 511),
  ([7, 73], 73),
  ([73], 1095),
  ([3, 5, 73], 519),
  ([3, 173], 555),
  ([3, 5, 37], 481),
  ([13, 37], 663),
  ([3, 13, 17], 289),
  ([17, 17], 391),
  ([17, 23], 493),
  ([17, 29], 595),
  ([5, 7, 17], 535),
  ([5, 107], 625),
  ([5, 5, 5, 5], 645),
  ([3, 5, 43], 573),
  ([3, 191], 579),
  ([3, 193], 603),
  ([3, 3, 67], 609),
  ([3, 7, 29], 553),
  ([7, 79], 79),
  ([79], 1185),
  ([3, 5, 79], 633),
  ([3, 211], 211),
  ([211], 1899),
  ([3, 3, 211], 639),
  ([3, 3, 71], 651),
  ([3, 7, 31], 589),
  ([19, 31], 741),
  ([3, 13, 19], 675),
  ([3, 3, 3, 5, 5], 685),
  ([5, 137], 705),
  ([3, 5, 47], 693),
  ([3, 3, 7, 11], 679),
  ([7, 97], 805),
  ([5, 7, 23], 715),
  ([5, 11, 13], 759),
  ([3, 11, 23], 723),
  ([3, 241], 765),
  ([3, 3, 5, 17], 771),
  ([3, 257], 783),
  ([3, 3, 3, 29], 789),
  ([3, 263], 801),
  ([3, 3, 89], 819),
  ([3, 3, 7, 13], 843),
  ([3, 281], 855),
  ([3, 3, 5, 19], 775),
  ([5, 5, 31], 885),
  ([3, 5, 59], 861),
  ([3, 7, 41], 889),
  ([7, 127], 973),
  ([7, 139], 139),
  ([139], 2085),
  ([3, 5, 139], 891),
  ([3, 3, 3, 3, 11], 909),
  ([3, 3, 101], 915),
  ([3, 5, 61], 895),
  ([5, 179], 985),
  ([5, 197], 1015),
  ([5, 7, 29], 841),
  ([29, 29], 1479),
  ([3, 17, 29], 939),
  ([3, 313], 313),
  ([313], 4695),
  ([3, 5, 313], 951),
  ([3, 317], 969),
  ([3, 17, 19], 999),
  ([3, 3, 3, 37], 1023),
  ([3, 11, 31], 913),
  ([11, 83], 979),
  ([11, 89], 1045),
  ([5, 11, 19], 1065),
  ([3, 5, 71], 1029),
  ([3, 7, 7, 7], 1041),
  ([3, 347], 1053),
  ([3, 3, 3, 3, 13], 871),
  ([13, 67], 1183),
  ([7, 13, 13], 1071),
  ([3, 3, 7, 17], 1003),
  ([17, 59], 1309),
  ([7, 11, 17], 1155),
  ([3, 5, 7, 11], 1083),
  ([3, 19, 19], 1101),
  ([3, 367], 1119),
  ([3, 373], 1125),
  ([3, 3, 5, 5, 5], 1135),
  ([5, 227], 1195),
  ([5, 239], 1225),
  ([5, 5, 7, 7], 1245),
  ([3, 5, 83], 1149),
  ([3, 383], 1161),
  ([3, 3, 3, 43], 1203),
  ([3, 401], 1233),
  ([3, 3, 137], 1263),
  ([3, 421], 421),
  ([421], 5473),
  ([13, 421], 1261),
  ([13, 97], 1455),
  ([3, 5, 97], 1255),
  ([5, 251], 1315),
  ([5, 263], 1335),
  ([3, 5, 89], 1269),
  ([3, 3, 3, 47], 1081),
  ([23, 47], 943),
  ([23, 41], 1219),
  ([23, 53], 1311),
  ([3, 19, 23], 1281),
  ([3, 7, 61], 1323),
  ([3, 3, 3, 7, 7], 1329),
  ([3, 443], 1353),
  ([3, 11, 41], 1359),
  ([3, 3, 151], 1413),
  ([3, 3, 157], 1431),
  ([3, 3, 3, 53], 1461),
  ([3, 487], 1485),
  ([3, 3, 3, 5, 11], 1405),
  ([5, 281], 1465),
  ([5, 293], 1515),
  ([3, 5, 101], 1491),
  ([3, 7, 71], 1351),
  ([7, 193], 1393),
  ([7, 199], 199),
  ([199], 1791),
  ([3, 3, 199], 1503),
  ([3, 3, 167], 1521),
  ([3, 3, 13, 13], 1563),
  ([3, 521], 1575),
  ([3, 3, 5, 5, 7], 1519),
  ([7, 7, 31], 961),
  ([31, 31], 1333),
  ([31, 43], 1581),
  ([3, 17, 31], 1513),
  ([17, 89], 1615),
  ([5, 17, 19], 1525),
  ([5, 5, 61], 1555),
  ([5, 311], 1585),
  ([5, 317], 1645),
  ([5, 7, 47], 1603),
  ([7, 229], 229),
  ([229], 2061),
  ([3, 3, 229], 1599),
  ([3, 13, 41], 1611),
  ([3, 3, 179], 1629),
  ([3, 3, 181], 181),
  ([181], 2715),
  ([3, 5, 181], 1641),
  ([3, 547], 1653),
  ([3, 19, 29], 1659),
  ([3, 7, 79], 1689),
  ([3, 563], 1695),
  ([3, 5, 113], 1701),
  ([3, 3, 3, 3, 3, 7], 1725),
  ([3, 5, 5, 23], 1633),
  ([23, 71], 1863),
  ([3, 3, 3, 3, 23], 1731),
  ([3, 577], 1755),
  ([3, 3, 3, 5, 13], 1651),
  ([13, 127], 1729),
  ([7, 13, 19], 1785),
  ([3, 5, 7, 17], 1765),
  ([5, 353], 1815),
  ([3, 5, 11, 11], 1441),
  ([11, 131], 1639),
  ([11, 149], 1903),
  ([11, 173], 2035),
  ([5, 11, 37], 1591),
  ([37, 43], 2193),
  ([3, 17, 43], 1773),
  ([3, 3, 197], 1779),
  ([3, 593], 1809),
  ([3, 3, 3, 67], 1821),
  ([3, 607], 1833),
  ([3, 13, 47], 1893),
  ([3, 631], 631),
  ([631], 5679),
  ([3, 3, 631], 1905),
  ([3, 5, 127], 1855),
  ([5, 7, 53], 1911),
  ([3, 7, 7, 13], 1939),
  ([7, 277], 1981),
  ([7, 283], 283),
  ([283], 7075),
  ([5, 5, 283], 1945),
  ([5, 389], 1965),
  ([3, 5, 131], 1983),
  ([3, 661], 2019),
  ([3, 673], 673),
  ([673], 4711),
  ([7, 673], 2121),
  ([3, 7, 101], 2025),
  ([3, 3, 3, 3, 5, 5], 2005),
  ([5, 401], 2095),
  ([5, 419], 2115),
  ([3, 3, 5, 47], 2031),
  ([3, 677], 2043),
  ([3, 3, 227], 2049),
  ([3, 683], 2145),
  ([3, 5, 11, 13], 1963),
  ([13, 151], 2119),
  ([13, 163], 2275),
  ([5, 5, 7, 13], 2163),
  ([3, 7, 103], 2169),
  ([3, 3, 241], 2175),
  ([3, 5, 5, 29], 2059),
  ([29, 71], 2343),
  ([3, 11, 71], 2101),
  ([11, 191], 2211),
  ([3, 11, 67], 2235),
  ([3, 5, 149], 2185),
  ([5, 19, 23], 1843),
  ([19, 97], 2071),
  ([19, 109], 2299),
  ([11, 11, 19], 2365),
  ([5, 11, 43], 2245),
  ([5, 449], 2305),
  ([5, 461], 2325),
  ([3, 5, 5, 31], 2253),
  ([3, 751], 751),
  ([751], 15771),
  ([3, 7, 751], 2271),
  ([3, 757], 2283),
  ([3, 761], 2301),
  ([3, 13, 59], 2313),
  ([3, 3, 257], 2319),
  ([3, 773], 2373),
  ([3, 7, 113], 1921),
  ([17, 113], 1819),
  ([17, 107], 2329),
  ([17, 137], 2431),
  ([11, 13, 17], 2379),
  ([3, 13, 61], 2403),
  ([3, 3, 3, 89], 2409),
  ([3, 11, 73], 2415),
  ([3, 5, 7, 23], 1909),
  ([23, 83], 2553),
  ([3, 23, 37], 2421),
  ([3, 3, 269], 2469),
  ([3, 823], 2499),
  ([3, 7, 7, 17], 2443),
  ([7, 349], 349),
  ([349], 3141),
  ([3, 3, 349], 2505),
  ([3, 5, 167], 2425),
  ([5, 5, 97], 2455),
  ([5, 491], 2535),
  ([3, 5, 13, 13], 2509),
  ([13, 193], 2665),
  ([5, 13, 41], 2173),
  ([41, 53], 2491),
  ([47, 53], 2679),
  ([3, 19, 47], 2413),
  ([19, 127], 2641),
  ([19, 139], 2869),
  ([19, 151], 3249),
  ([3, 3, 19, 19], 2571),
  ([3, 857], 2583),
  ([3, 3, 7, 41], 2589),
  ([3, 863], 2625),
  ([3, 5, 5, 5, 7], 2575),
  ([5, 5, 103], 2695),
  ([5, 7, 7, 11], 2563),
  ([11, 233], 2739),
  ([3, 11, 83], 2649),
  ([3, 883], 2691),
  ([3, 3, 13, 23], 2703),
  ([3, 17, 53], 2709),
  ([3, 3, 7, 43], 2611),
  ([7, 373], 2653),
  ([7, 379], 379),
  ([379], 5685),
  ([3, 5, 379], 2721),
  ([3, 907], 2745),
  ([3, 3, 5, 61], 2623),
  ([43, 61], 2989),
  ([7, 7, 61], 2751),
  ([3, 7, 131], 2763),
  ([3, 3, 307], 2781),
  ([3, 3, 3, 103], 2799),
  ([3, 3, 311], 2823),
  ([3, 941], 2829),
  ([3, 23, 41], 2835),
  ([3, 3, 3, 3, 5, 7], 2725),
  ([5, 5, 109], 2785),
  ([5, 557], 2865),
  ([3, 5, 191], 2875),
  ([5, 5, 5, 23], 2935),
  ([5, 587], 2985),
  ([3, 5, 199], 2883),
  ([3, 31, 31], 2449),
  ([31, 79], 2821),
  ([7, 13, 31], 2743),
  ([13, 211], 3003),
  ([3, 7, 11, 13], 2761),
  ([11, 251], 2893),
  ([11, 263], 2959),
  ([11, 269], 3069),
  ([3, 3, 11, 31], 2889),
  ([3, 3, 3, 107], 2919),
  ([3, 7, 139], 2949),
  ([3, 983], 3033),
  ([3, 3, 337], 3051),
  ([3, 3, 3, 113], 3081),
  ([3, 13, 79], 3055),
  ([5, 13, 47], 2773),
  ([47, 59], 3363),
  ([3, 19, 59], 3093),
  ([3, 1031], 3099),
  ([3, 1033], 3111),
  ([3, 17, 61], 2941),
  ([17, 173], 3043),
  ([17, 179], 3213),
  ([3, 3, 3, 7, 17], 3031),
  ([7, 433], 433),
  ([433], 18619),
  ([43, 433], 3655),
  ([5, 17, 43], 2995),
  ([5, 599], 3115),
  ([5, 7, 89], 2581),
  ([29, 89], 2929),
  ([29, 101], 3219),
  ([3, 29, 37], 2479),
  ([37, 67], 3283),
  ([7, 7, 67], 3073),
  ([7, 439], 3199),
  ([7, 457], 3241),
  ([7, 463], 463),
  ([463], 6019),
  ([13, 463], 3289),
  ([11, 13, 23], 3151),
  ([23, 137], 3565),
  ([5, 23, 31], 3195),
  ([3, 3, 5, 71], 2911),
  ([41, 71], 3403),
  ([41, 83], 3649),
  ([41, 89], 3895),
  ([5, 19, 41], 3235),
  ([5, 647], 3285),
  ([3, 3, 5, 73], 3153),
  ([3, 1051], 1051),
  ([1051], 15765),
  ([3, 5, 1051], 3201),
  ([3, 11, 97], 3223),
  ([11, 293], 3333),
  ([3, 11, 101], 3261),
  ([3, 1087], 3291),
  ([3, 1097], 3303),
  ([3, 3, 367], 3339),
  ([3, 3, 7, 53], 2809),
  ([53, 53], 3445),
  ([5, 13, 53], 3345),
  ([3, 5, 223], 223),
  ([223], 4683),
  ([3, 7, 223], 3351),
  ([3, 1117], 3375),
  ([3, 3, 3, 5, 5, 5], 3355),
  ([5, 11, 61], 3405),
  ([3, 5, 227], 3393),
  ([3, 3, 13, 29], 3423),
  ([3, 7, 163], 3465),
  ([3, 3, 5, 7, 11], 3421),
  ([11, 311], 3531),
  ([3, 11, 107], 3489),
  ([3, 1163], 3495),
  ([3, 5, 233], 3501),
  ([3, 3, 389], 3543),
  ([3, 1181], 3549),
  ([3, 7, 13, 13], 3493),
  ([7, 499], 499),
  ([499], 13473),
  ([3, 3, 3, 499], 3561),
  ([3, 1187], 3573),
  ([3, 3, 397], 3579),
  ([3, 1193], 3591),
  ([3, 3, 3, 7, 19], 3439),
  ([19, 181], 3705),
  ([3, 5, 13, 19], 3523),
  ([13, 271], 271)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem cover_sample : certificate sample 491 = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem finite_coverage (p : ℕ) (hp : p.Prime) (hb : p < 491) :
    ∃ i, 1 ≤ i ∧ i ≤ 451 ∧ a i - 32 = p :=
  certificate_sound cover_sample p hp hb

#print axioms finite_coverage
