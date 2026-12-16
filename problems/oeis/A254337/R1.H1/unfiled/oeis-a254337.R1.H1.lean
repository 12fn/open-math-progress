import OMAReductions.R_oeis_a254337_R1

namespace ShortBlocks

/- A residue bit is set if passing over the offset is compatible with primality.
The rows for a modulus p are packed into a single integer to share the finite calculation. -/
def mask (p i v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mask p i v k ||| (if (k*k+(2*i+1)*k+v)%p = 1 then 0 else 2^k)

def row (p i : ℕ) : ℕ → ℕ
  | 0 => 0
  | v+1 => (row p i v <<< p) ||| mask p i (p-1-v) p

def table (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (table p i <<< (p*p)) ||| row p (p-1-i) p

def lookup (p i v : ℕ) := ((table p p >>> (p*(p*(i%p)+v%p))) &&& (2^p-1))

def update (p m i v : ℕ) := m &&& lookup p i v

structure Wheel where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ

def Wheel.step (w : Wheel) (i v : ℕ) : Wheel :=
  ⟨update 3 w.a i v, update 5 w.b i v, update 7 w.c i v, update 11 w.d i v,
   update 13 w.e i v, update 17 w.f i v, update 19 w.g i v⟩

def Wheel.empty (w : Wheel) : Bool :=
  w.a == 0 || w.b == 0 || w.c == 0 || w.d == 0 || w.e == 0 || w.f == 0 || w.g == 0

def full : Wheel := ⟨7,31,127,2047,8191,131071,524287⟩


/- At step i the earlier choices are 2(n+j) for the offsets marked in used.
The sum of twice these offsets is g. Branch on choosing or passing over j.
A branch can restart once the first i+1 offsets have all been chosen. -/
def scan (next : ℕ → ℕ → Wheel → Bool) (i g used : ℕ) : ℕ → ℕ → Wheel → Bool
  | 0, _, _ => false
  | fuel+1, j, w =>
    if (used >>> j) % 2 = 1 then scan next i g used fuel (j+1) w
    else
      let v := g+2*j
      (decide (v ≤ i*(i+1)+84) && decide (i*(i+1) ≤ v) &&
        ((v == i*(i+1) && (used ||| 2^j) == 2^(i+1)-1) || next v (used ||| 2^j) w)) &&
      (let u := w.step i v
       u.empty || scan next i g used fuel (j+1) u)

def tree : ℕ → ℕ → ℕ → ℕ → Wheel → Bool
  | 0, _, _, _, _ => false
  | fuel+1, i, g, used, w => scan (tree fuel (i+1)) i g used 40 0 w
theorem mask_mem {p i v r k : ℕ} (hr : r < k)
    (hne : (r*r+(2*i+1)*r+v)%p ≠ 1) : (mask p i v k).testBit r = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [mask, Nat.testBit_or]
    by_cases h : r = k
    · subst k
      simp [hne]
    · simp [ih (by omega)]

theorem row_mem {p i v r k : ℕ} (hk : k ≤ p) (hv : v < k)
    (h : (mask p i (p-k+v) p).testBit r = true) :
    (row p i k).testBit (p*v+r) = true := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rw [row, Nat.testBit_or, Bool.or_eq_true]
    cases v with
    | zero =>
      right
      simpa only [Nat.mul_zero, zero_add, add_zero, Nat.sub_sub, Nat.add_comm 1 k] using h
    | succ v =>
      left
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_succ]
      refine ⟨by omega, ?_⟩
      rw [show p*v+p+r-p = p*v+r by omega]
      apply ih (by omega) (by omega)
      rwa [show p-k+v = p-(k+1)+(v+1) by omega]

theorem table_mem {p i j k : ℕ} (hk : k ≤ p) (hi : i < k)
    (h : (row p (p-k+i) p).testBit j = true) :
    (table p k).testBit (p*p*i+j) = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [table, Nat.testBit_or, Bool.or_eq_true]
    cases i with
    | zero =>
      right
      simpa only [Nat.mul_zero, zero_add, add_zero, Nat.sub_sub, Nat.add_comm 1 k] using h
    | succ i =>
      left
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.mul_succ]
      refine ⟨by omega, ?_⟩
      rw [show p*p*i+p*p+j-p*p = p*p*i+j by omega]
      apply ih (by omega) (by omega)
      rwa [show p-k+i = p-(k+1)+(i+1) by omega]

theorem lookup_mem {p i v n : ℕ} (hp : 1 < p)
    (hn : (n*n+(2*i+1)*n+v)%p ≠ 1) : (lookup p i v).testBit (n%p) = true := by
  have hp' : 0 < p := by omega
  rw [lookup, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, Nat.mod_lt _ hp'⟩
  rw [show p*(p*(i%p)+v%p) + n%p = p*p*(i%p)+(p*(v%p)+n%p) by ring]
  apply table_mem le_rfl (Nat.mod_lt _ hp')
  rw [Nat.sub_self, zero_add]
  apply row_mem le_rfl (Nat.mod_lt _ hp')
  rw [Nat.sub_self, zero_add]
  apply mask_mem (Nat.mod_lt n hp')
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hn

theorem update_mem {p m i v n : ℕ} (hp : 1 < p) (h : m.testBit (n%p) = true)
    (hn : (n*n+(2*i+1)*n+v)%p ≠ 1) : (update p m i v).testBit (n%p) = true := by
  rw [update, Nat.testBit_and, h, Bool.true_and]
  exact lookup_mem hp hn

def Wheel.Fits (w : Wheel) (n : ℕ) : Prop :=
  w.a.testBit (n%3) ∧ w.b.testBit (n%5) ∧ w.c.testBit (n%7) ∧
  w.d.testBit (n%11) ∧ w.e.testBit (n%13) ∧ w.f.testBit (n%17) ∧ w.g.testBit (n%19)

theorem full_fits (n : ℕ) : full.Fits n := by
  have aux (p : ℕ) (hp : 0 < p) : (2^p-1 : ℕ).testBit (n%p) = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using Nat.mod_lt n hp
  exact ⟨aux 3 (by decide), aux 5 (by decide), aux 7 (by decide), aux 11 (by decide),
    aux 13 (by decide), aux 17 (by decide), aux 19 (by decide)⟩

theorem Wheel.Fits.live {n : ℕ} {w : Wheel} (h : w.Fits n) : w.empty = false := by
  have nz {a b : ℕ} (ha : a.testBit b = true) : a ≠ 0 := by
    rintro rfl
    simp at ha
  rcases h with ⟨a,b,c,d,e,f,g⟩
  simp [Wheel.empty, nz a, nz b, nz c, nz d, nz e, nz f, nz g]

theorem Wheel.Fits.skip {n i v z : ℕ} {w : Wheel} (h : w.Fits n)
    (hz : z.Prime) (hl : 19 < z) (he : z+1 = n*n+(2*i+1)*n+v) :
    (w.step i v).Fits n := by
  have aux (p : ℕ) (hp : 1 < p) (hu : p ≤ 19) :
      (n*n+(2*i+1)*n+v)%p ≠ 1 := by
    rw [← he]
    intro hmod
    have hm : z + 1 ≡ 0 + 1 [MOD p] := by
      change (z+1)%p = (0+1)%p
      rw [hmod, zero_add, Nat.mod_eq_of_lt hp]
    have hd := Nat.modEq_zero_iff_dvd.mp (hm.add_right_cancel' 1)
    exact (Nat.dvd_prime hz).mp hd |>.elim (by omega) (by omega)
  rcases h with ⟨a,b,c,d,e,f,g⟩
  refine ⟨update_mem (by decide) a ?_, update_mem (by decide) b ?_,
    update_mem (by decide) c ?_, update_mem (by decide) d ?_,
    update_mem (by decide) e ?_, update_mem (by decide) f ?_,
    update_mem (by decide) g ?_⟩ <;> exact aux _ (by decide) (by decide)

theorem scan_ok {n i g u t j lo fuel : ℕ} {w : Wheel} {next : ℕ → ℕ → Wheel → Bool}
    (hw : w.Fits n) (hs : scan next i g u fuel lo w = true)
    (hle : lo ≤ j) (hu : u.testBit j = false)
    (hskip : ∀ k < j, u.testBit k = false →
      ∃ z : ℕ, z.Prime ∧ 19 < z ∧ z+1 = n*n+(2*i+1)*n+(g+2*k))
    (ht : t = g+2*j) :
    (t ≤ i*(i+1)+84 ∧ i*(i+1) ≤ t) ∧
      ((t = i*(i+1) ∧ (u ||| 2^j) = 2^(i+1)-1) ∨
        ∃ w' : Wheel, w'.Fits n ∧ next t (u ||| 2^j) w' = true) := by
  subst t
  induction fuel generalizing lo w with
  | zero => simp [scan] at hs
  | succ fuel ih =>
    rw [scan] at hs
    have bit : (u >>> lo) % 2 = 1 ↔ u.testBit lo = true := by
      have h := Nat.testBit_shiftRight (i := lo) (j := 0) u
      simpa only [Nat.testBit_zero, Nat.add_zero, decide_eq_true_eq] using congrArg (· = true) h |>.to_iff
    split at hs
    · rename_i hb
      have hx := bit.mp hb
      have ne : lo ≠ j := fun he => by subst lo; simp [hu] at hx
      exact ih hw hs (by omega)
    · rename_i hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
      rcases hle.eq_or_lt with rfl|hlt
      · exact ⟨hs.1.1, hs.1.2.imp_right (fun h => ⟨w,hw,h⟩)⟩
      · obtain ⟨z,hz,hl,he⟩ := hskip lo hlt (by simpa [bit] using hb)
        have hw' := hw.skip hz hl he
        exact ih hw' (hs.2.resolve_left (by simp [hw'.live])) hlt
open OMA.S_oeis_a254337
def S (a : ℕ → ℕ) (k : ℕ) := ∑ j ∈ Finset.range k, a j

theorem add_S (a : ℕ → ℕ) (k : ℕ) : S a (k+1) = S a k + a k :=
  Finset.sum_range_succ a k

theorem cut {a : ℕ → ℕ} {i k : ℕ} (hik : i ≤ k) :
    S a i + (∑ j ∈ Finset.Ico i k, a j) = S a k :=
  Finset.sum_range_add_sum_Ico a hik

theorem avoid {a : ℕ → ℕ} (ha : IsLexEarliest a) {i k : ℕ} (hik : i ≤ k) :
    ¬ Nat.Prime ((∑ j ∈ Finset.Ico i k, a j) + a k) := by
  rw [← Finset.sum_Ico_succ_top hik, show Finset.Ico i (k+1) = Finset.Icc i k by ext t; simp]
  exact ha.1.2 _ _ hik

def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 8
  | 3 => 6
  | 4 => 10
  | 5 => 14
  | 6 => 12
  | _ => 4

theorem init_facts : ∀ k < 8,
    ((∀ m < b k, (∃ j < k, b j = m) ∨ ∃ j ≤ k, Nat.Prime ((∑ t ∈ Finset.Ico j k, b t)+m)) ∧
    (∀ j < k, b j ≠ b k) ∧ ∀ j ≤ k, ¬ Nat.Prime ((∑ t ∈ Finset.Ico j k, b t)+b k)) := by
  decide +kernel

theorem initial {a : ℕ → ℕ} (ha : IsLexEarliest a) : ∀ k < 8, a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    have he (j : ℕ) (hj : j < k) : a j = b j := ih _ hj (by omega)
    have hs (j : ℕ) : (∑ t ∈ Finset.Ico j k, a t) = ∑ t ∈ Finset.Ico j k, b t :=
      Finset.sum_congr rfl fun t ht => he t (Finset.mem_Ico.mp ht).2
    obtain ⟨hm,hb,hp⟩ := init_facts k hk
    rcases lt_trichotomy (a k) (b k) with h|h|h
    · rcases hm _ h with ⟨j,hj,eq⟩|⟨j,hj,pr⟩
      · exact False.elim (hj.ne (ha.1.1 ((he _ hj).trans eq)))
      · exact False.elim (avoid ha hj (by rwa [hs]))
    · exact h
    · rcases ha.2 k _ h with ⟨j,hj,eq⟩|⟨j,hj,pr⟩
      · exact False.elim (hb _ hj ((he _ hj).symm.trans eq))
      · exact False.elim (hp _ hj (by rwa [← hs]))

def Prior (a : ℕ → ℕ) (k : ℕ) : Prop := ∀ j, 2 ≤ j → j < k → Even (a j)

theorem big_even {a : ℕ → ℕ} (ha : IsLexEarliest a) {k : ℕ} (hk : 2 ≤ k)
    (he : Even (a k)) : ∃ r ≥ 2, a k = 2*r := by
  obtain ⟨r,hr⟩ := he
  refine ⟨r,?_,by omega⟩
  have hzero : a 0 = 0 := initial ha 0 (by decide)
  have hn : a k ≠ 0 := by rw [← hzero]; exact ha.1.1.ne (by omega)
  have hp : a k ≠ 2 := by
    intro e
    apply avoid ha (le_refl k)
    simpa [e] using Nat.prime_two
  omega

theorem passed {a : ℕ → ℕ} (ha : IsLexEarliest a) {k r : ℕ} (_hk : 2 ≤ k)
    (he : Prior a k) (hr : 2 ≤ r) (hlt : 2*r < a k)
    (hn : ¬∃ j < k, a j = 2*r) : Nat.Prime (S a k + 2*r) := by
  obtain ⟨j,hj,hp⟩ := (ha.2 k _ hlt).resolve_left hn
  by_cases hj2 : 2 ≤ j
  · have hev : Even (∑ t ∈ Finset.Ico j k, a t) := by
      apply Finset.even_sum
      intro t ht
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp ht
      exact he t (hj2.trans h₁) h₂
    have := hp.even_iff.mp (hev.add (even_two_mul _))
    omega
  · have hz : a 0 = 0 := initial ha 0 (by decide)
    have hs : S a j = 0 := by
      rcases show j=0 ∨ j=1 by omega with h|h <;> simp [h,S,hz]
    rwa [← cut (a:=a) hj, hs, zero_add]


/- The offset bits record the exact status of every even value starting at 2n. -/
def Marked (a : ℕ → ℕ) (n i u : ℕ) : Prop :=
  (∀ m, 2 ≤ m → m < n → ∃ j < n+i, a j = 2*m) ∧
  ∀ r, u.testBit r = true ↔ ∃ j < n+i, a j = 2*(n+r)

theorem start_marked {a : ℕ → ℕ} (ha : IsLexEarliest a) : Marked a 8 0 0 := by
  constructor
  · have h : ∀ m < 8, 2 ≤ m → ∃ j < 8, b j = 2*m := by decide
    intro m hm hl
    obtain ⟨j,hj,he⟩ := h m hl hm
    exact ⟨j,hj,(initial ha _ hj).trans he⟩
  · intro r
    have h : ∀ j < 8, b j < 16 := by decide
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨j,hj,hj'⟩
    rw [initial ha j hj] at hj'
    have := h j hj
    omega

theorem Marked.add {a : ℕ → ℕ} {n i u j : ℕ} (h : Marked a n i u)
    (hj : a (n+i) = 2*(n+j)) : Marked a n (i+1) (u ||| 2^j) := by
  constructor
  · intro m hm hl
    obtain ⟨k,hk,e⟩ := h.1 m hm hl
    exact ⟨k,by omega,e⟩
  · intro r
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, h.2]
    constructor
    · rintro (⟨k,hk,e⟩|rfl)
      · exact ⟨k,by omega,e⟩
      · exact ⟨n+i,by omega,hj⟩
    · rintro ⟨k,hk,e⟩
      rcases lt_or_eq_of_le (show k ≤ n+i by omega) with hlt|rfl
      · exact Or.inl ⟨k,hlt,e⟩
      · exact Or.inr (by omega)

theorem Marked.reset {a : ℕ → ℕ} {n i : ℕ} (h : Marked a n i (2^i-1)) :
    Marked a (n+i) 0 0 := by
  constructor
  · intro m hm hl
    by_cases hmn : m < n
    · exact h.1 m hm hmn
    · obtain ⟨j,hj,he⟩ := (h.2 (m-n)).mp (by rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega)
      exact ⟨j,hj,by omega⟩
  · intro r
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro ⟨j,hj,e⟩
    have := (h.2 (i+r)).mpr ⟨j,hj,by omega⟩
    simp at this
def Anchor (a : ℕ → ℕ) (n : ℕ) : Prop := Marked a n 0 0 ∧ S a n+1+n = n*n

def Verified : Prop := tree 35 0 0 0 full = true


/- A live block starts at a fresh index n. The fuel f counts the remaining
steps in the certificate, and the exact prefix sum tracks the excess over the quadratic. -/
def Position (a : ℕ → ℕ) (k : ℕ) : Prop :=
  ∃ n i g u f : ℕ, ∃ w : Wheel,
    8 ≤ n ∧ Anchor a n ∧ k = n+i ∧ i+f = 35 ∧ Marked a n i u ∧
    S a k + 1 + n = n*n + 2*n*i + g ∧
    w.Fits n ∧ tree f i g u w = true

def Bounds (a : ℕ → ℕ) (k : ℕ) : Prop :=
  k*k ≤ S a k + 1 + k ∧ S a k + 1 + k ≤ k*k+84

theorem fresh {a : ℕ → ℕ} {n : ℕ} (cert : Verified) (hn : 8 ≤ n)
    (hm : Marked a n 0 0) (hs : S a n+1+n = n*n) : Position a n :=
  ⟨n,0,0,0,35,full,hn,⟨hm,hs⟩,rfl,rfl,hm,by simpa using hs,full_fits n,cert⟩

theorem advance {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a)
    {k : ℕ} (h : Position a k) (he : Prior a (k+1)) :
    Position a (k+1) ∧ Bounds a (k+1) := by
  obtain ⟨n,i,g,u,f,w,hn,anc,rfl,hf,hm,hs,hw,hc⟩ := h
  cases f with
  | zero => simp [tree] at hc
  | succ f =>
    rw [tree] at hc
    obtain ⟨r,hr,hr'⟩ := big_even ha (show 2 ≤ n+i by omega) (he _ (by omega) (by omega))
    have unused : ¬∃ t < n+i, a t = 2*r := by
      rintro ⟨t,ht,ht'⟩
      exact ht.ne (ha.1.1 (ht'.trans hr'.symm))
    have hnr : n ≤ r := le_of_not_gt fun hlt => unused (hm.1 r hr hlt)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnr
    have hu : u.testBit j = false := by simpa using mt (hm.2 j).mp unused
    have hskip (l : ℕ) (hl : l < j) (hl' : u.testBit l = false) :
        ∃ z : ℕ, z.Prime ∧ 19 < z ∧ z+1 = n*n+(2*i+1)*n+(g+2*l) := by
      have hp := passed ha (show 2 ≤ n+i by omega) (fun t ht ht' => he _ ht (by omega))
        (show 2 ≤ n+l by omega) (by omega) (by rw [← hm.2, hl']; simp)
      exact ⟨_,hp,by nlinarith,by nlinarith⟩
    obtain ⟨⟨hx,hy⟩,ht⟩ := scan_ok hw hc (Nat.zero_le j) hu hskip rfl
    have hnew : S a (n+i+1)+1+n = n*n+2*n*(i+1)+(g+2*j) := by
      rw [add_S, hr']
      nlinarith
    have hm' := hm.add hr'
    refine ⟨?_, by unfold Bounds; constructor <;> nlinarith⟩
    rcases ht with ⟨heq,heu⟩ | ⟨w',hw',hc'⟩
    · rw [heu] at hm'
      apply fresh cert (by omega)
      · exact hm'.reset
      · nlinarith
    · exact ⟨n,i+1,g+2*j,_,f,w',hn,anc,rfl,by omega,hm',hnew,hw',hc'⟩

theorem after_eight {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a)
    {k : ℕ} (hk : 8 ≤ k) (he : Prior a k) : Position a k ∧ Bounds a k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs : S a 8 = 55 := by
      calc
        _ = S b 8 := Finset.sum_congr rfl (fun j hj => initial ha j (Finset.mem_range.mp hj))
        _ = 55 := by decide
    exact ⟨fresh cert le_rfl (start_marked ha) (by omega), by unfold Bounds; omega⟩
  | succ k hk ih =>
    exact advance cert ha (ih (fun j hj hj' => he j hj (by omega))).1 he

theorem bounded {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a)
    {k : ℕ} (hk : 2 ≤ k) (he : Prior a k) : Bounds a k := by
  by_cases h8 : 8 ≤ k
  · exact (after_eight cert ha h8 he).2
  · have hs : S a k = S b k :=
      Finset.sum_congr rfl (fun j hj => initial ha j ((Finset.mem_range.mp hj).trans (by omega)))
    have hb : ∀ j < 8, 2 ≤ j → j*j ≤ S b j + 1 + j ∧ S b j + 1 + j ≤ j*j+84 := by
      decide +kernel
    unfold Bounds
    rw [hs]
    exact hb k (by omega) hk
theorem scan_last {n i g u lo fuel : ℕ} {w : Wheel} {next : ℕ → ℕ → Wheel → Bool}
    (hw : w.Fits n) (hs : scan next i g u fuel lo w = true)
    (hskip : ∀ k < lo+fuel, u.testBit k = false →
      ∃ z : ℕ, z.Prime ∧ 19 < z ∧ z+1 = n*n+(2*i+1)*n+(g+2*k)) : False := by
  induction fuel generalizing lo w with
  | zero => simp [scan] at hs
  | succ fuel ih =>
    rw [scan] at hs
    have bit : (u >>> lo) % 2 = 1 ↔ u.testBit lo = true := by
      have h := Nat.testBit_shiftRight (i := lo) (j := 0) u
      simpa only [Nat.testBit_zero, Nat.add_zero, decide_eq_true_eq] using
        congrArg (· = true) h |>.to_iff
    have hskip' : ∀ k < lo+1+fuel, u.testBit k = false →
        ∃ z : ℕ, z.Prime ∧ 19 < z ∧ z+1 = n*n+(2*i+1)*n+(g+2*k) :=
      fun k hk => hskip k (by omega)
    split at hs
    · exact ih hw hs hskip'
    · rename_i hb
      obtain ⟨z,hz,hl,he⟩ := hskip lo (by omega) (by simpa [bit] using hb)
      have hw' := hw.skip hz hl he
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hs
      exact ih hw' (hs.2.resolve_left (by simp [hw'.live])) hskip'

theorem cap {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {k : ℕ} (h : Position a k) (he : Prior a k) : a k ≤ 2*(k+40) := by
  obtain ⟨n,i,g,u,f,w,hn,_,rfl,hf,hm,hs,hw,hc⟩ := h
  cases f with
  | zero => simp [tree] at hc
  | succ f =>
    rw [tree] at hc
    by_contra! hlarge
    apply scan_last hw hc
    intro l hl hl'
    have hp := passed ha (by omega) he (show 2 ≤ n+l by omega)
      (by omega) (by rw [← hm.2, hl']; simp)
    exact ⟨_,hp,by nlinarith,by nlinarith⟩
def Eligible (n s u r : ℕ) : Prop :=
  u.testBit r = false ∧ ¬ Nat.Prime (s + 2*(n+r))

instance (n s u r : ℕ) : Decidable (Eligible n s u r) := by
  unfold Eligible
  infer_instance

theorem possible (n s u : ℕ) : ∃ r, Eligible n s u r := by
  let r := 2*n + s + 3*u + 3
  refine ⟨r,Nat.testBit_lt_two_pow ((show u < r by unfold r; omega).trans
    (Nat.lt_two_pow_self)), ?_⟩
  intro hp
  have hd : 3 ∣ s + 2*(n+r) := ⟨s+2*n+2*u+2,by unfold r; ring⟩
  rcases (Nat.dvd_prime hp).mp hd with e|e <;> unfold r at * <;> omega

def pick (n s u : ℕ) := Nat.find (possible n s u)

def run (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n*n-n-1,0)
  | i+1 =>
    let (s,u) := run n i
    let r := pick n s u
    (s+2*(n+r),u ||| 2^r)

theorem run_mono (n : ℕ) : Monotone fun i => (run n i).1 := by
  apply monotone_nat_of_le_succ
  intro i
  simp [run]

theorem pick_ge {a : ℕ → ℕ} (ha : IsLexEarliest a) {n i u : ℕ}
    (hn : 8 ≤ n) (hm : Marked a n i u) (he : Prior a (n+i)) :
    a (n+i) ≤ 2*(n+pick n (S a (n+i)) u) := by
  have hp : Eligible n (S a (n+i)) u (pick n (S a (n+i)) u) := Nat.find_spec _
  by_contra! h
  exact hp.2 (passed ha (by omega) he (by omega) h (by rw [← hm.2, hp.1]; simp))

theorem simulation {a : ℕ → ℕ} (ha : IsLexEarliest a) {n i : ℕ}
    (hn : 8 ≤ n) (h : Anchor a n) (he : Prior a (n+i)) :
    (run n i).1 = S a (n+i) ∧ Marked a n i (run n i).2 := by
  induction i with
  | zero =>
    simp only [run, Nat.add_zero]
    exact ⟨by have := h.2; omega,h.1⟩
  | succ i ih =>
    have he' : Prior a (n+i) := fun t ht ht' => he _ ht (by omega)
    obtain ⟨hs,hm⟩ := ih he'
    obtain ⟨r,hr,hr'⟩ := big_even ha (show 2 ≤ n+i by omega) (he _ (by omega) (by omega))
    have unused : ¬∃ t < n+i, a t = 2*r := by
      rintro ⟨t,ht,ht'⟩
      exact ht.ne (ha.1.1 (ht'.trans hr'.symm))
    have hnr : n ≤ r := le_of_not_gt fun hlt => unused (hm.1 r hr hlt)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hnr
    have hj : Eligible n (S a (n+i)) (run n i).2 j := by
      refine ⟨by simpa using mt (hm.2 j).mp unused,?_⟩
      rw [← hr']
      simpa [S] using avoid ha (Nat.zero_le (n+i))
    have hj' : pick n (S a (n+i)) (run n i).2 = j := by
      have h₁ := pick_ge ha hn hm he'
      have h₂ : pick n (S a (n+i)) (run n i).2 ≤ j := Nat.find_min' _ hj
      omega
    rw [run]
    simp only [hs, hj']
    exact ⟨by rw [← Nat.add_assoc, add_S, hr'],hm.add hr'⟩

theorem simulation_past {a : ℕ → ℕ} (ha : IsLexEarliest a) {n k j : ℕ}
    (hn : 8 ≤ n) (h : Anchor a n) (he : Prior a k) (hnk : n ≤ k) (hkj : k < j) :
    S a k + a k ≤ (run n (j-n)).1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hnk
  obtain ⟨hs,hm⟩ := simulation ha hn h he
  refine le_trans ?_ (run_mono n (show i+1 ≤ j-n by omega))
  change _ ≤ (run n (i+1)).1
  rw [run]
  simp only [hs, add_le_add_iff_left]
  exact pick_ge ha hn hm he

def Hit (N s : ℕ) : Prop := N = s+1 ∨ Nat.Prime (N-s)

def window (j : ℕ) := max 8 (j-35)


/- Test a representation at j using at most 35 possible fresh starts.
Each run takes at most 69 steps, independent of N. -/
def Represented (N : ℕ) : Prop :=
  ∃ j : ℕ, 2 ≤ j ∧ j*j ≤ N+j ∧
    ∀ n, 8 ≤ n → n ≤ window j → window j ≤ n+34 →
      Hit N (if j < 8 then S b j else (run n (j-n)).1)

theorem no_hit {a : ℕ → ℕ} (ha : IsLexEarliest a) {k j : ℕ}
    (hak : 1 < a k) (hj : j ≤ k) : ¬Hit (S a k+a k) (S a j) := by
  have hc := cut (a:=a) hj
  rintro (e|hp)
  · omega
  · apply avoid ha hj
    rwa [show (∑ t ∈ Finset.Ico j k, a t) + a k = S a k + a k - S a j by omega]

theorem no_rep {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a)
    {k : ℕ} (hk : 8 ≤ k) (he : Prior a k) (hak : 1 < a k) :
    ¬ Represented (S a k + a k) := by
  rintro ⟨j,hj,hj',hit⟩
  obtain ⟨hpos,_,hu⟩ := after_eight cert ha hk he
  have hcap := cap ha hpos he
  have htk : window j ≤ k := by
    unfold window
    rw [max_le_iff]
    refine ⟨hk,?_⟩
    by_contra! hl
    have h : k+36 ≤ j := by omega
    nlinarith
  have ht : 8 ≤ window j := le_max_left _ _
  obtain ⟨⟨n,i,g,u,f,w,hn,anc,hs,hf,_,_,_,hc⟩,_⟩ :=
    after_eight cert ha ht (fun t h1 h2 => he t h1 (h2.trans_le htk))
  have hf' : 0 < f := by cases f with
    | zero => simp [tree] at hc
    | succ => omega
  specialize hit n hn (by omega) (by omega)
  split at hit
  · rename_i h8
    have hS : S a j = S b j :=
      Finset.sum_congr rfl fun t ht' => initial ha t ((Finset.mem_range.mp ht').trans h8)
    exact no_hit ha hak (show j ≤ k by omega) (by rwa [hS])
  · rename_i h8
    have hnj : n ≤ j := by unfold window at hs; omega
    rcases le_or_gt j k with hjk|hjk
    · have eq := (simulation ha hn anc (i:=j-n) (fun t h1 h2 => he t h1 (by omega))).1
      rw [Nat.add_sub_of_le hnj] at eq
      rw [eq] at hit
      exact no_hit ha hak hjk hit
    · have hge := simulation_past ha hn anc he (by omega) hjk
      rcases hit with h|h
      · omega
      · have := h.two_le
        omega

theorem above_one {a : ℕ → ℕ} (ha : IsLexEarliest a) {k : ℕ} (hk : 2 ≤ k) :
    1 < a k := by
  have hzero : a 0 = 0 := initial ha 0 (by decide)
  have hone : a 1 = 1 := initial ha 1 (by decide)
  have h0 : a k ≠ a 0 := ha.1.1.ne (by omega)
  have h1 : a k ≠ a 1 := ha.1.1.ne (by omega)
  omega

theorem sum_parity {a : ℕ → ℕ} (ha : IsLexEarliest a) {k : ℕ}
    (hk : 2 ≤ k) (he : Prior a k) : S a k % 2 = 1 := by
  have h2 : S a 2 = 1 := by
    have hzero : a 0 = 0 := initial ha 0 (by decide)
    have hone : a 1 = 1 := initial ha 1 (by decide)
    simp [S, Finset.sum_range_succ, hzero, hone]
  have hev : Even (∑ t ∈ Finset.Ico 2 k, a t) := by
    exact Finset.even_sum a fun t ht => (Finset.mem_Ico.mp ht).elim (he t)
  obtain ⟨r,hr⟩ := hev
  have := cut (a:=a) hk
  omega

def LocalCover : Prop := ∀ N : ℕ, 55 < N → Even N → Represented N

theorem parity_of_local (cert : Verified) (h : LocalCover) : OMA.R_oeis_a254337_R1.H1 := by
  intro a ha k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases h8 : 8 ≤ k
    · have he : Prior a k := fun j hj hj' => ih j hj' hj
      by_contra hodd
      have hp := sum_parity ha hk he
      have hbig := above_one ha hk
      have hlow := (bounded cert ha hk he).1
      have hN : 55 < S a k + a k := by nlinarith
      apply no_rep cert ha h8 he hbig
      apply h _ hN
      rw [Nat.even_iff] at hodd ⊢
      omega
    · rw [initial ha k (by omega)]
      have hx : ∀ j < 8, 2 ≤ j → Even (b j) := by decide
      exact hx k (by omega) hk

theorem S_mono (a : ℕ → ℕ) : Monotone (S a) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [add_S]
  omega

theorem S_two {a : ℕ → ℕ} (ha : IsLexEarliest a) : S a 2 = 1 := by
  have hzero : a 0 = 0 := initial ha 0 (by decide)
  have hone : a 1 = 1 := initial ha 1 (by decide)
  simp [S, Finset.sum_range_succ, hzero, hone]

theorem cover_of_parity {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hev : ∀ k ≥ 2, Even (a k)) {N : ℕ} (hN : 2 ≤ N) (he : Even N) :
    ∃ j ≥ 2, Hit N (S a j) := by
  have high (m : ℕ) : m+1 ≤ S a (2+m) := by
    induction m with
    | zero => simp [S_two ha]
    | succ m ih =>
      rw [← Nat.add_assoc, add_S]
      have := above_one ha (show 2 ≤ 2+m by omega)
      omega
  have ex : ∃ i, N ≤ S a (2+i) := ⟨N,by have := high N; omega⟩
  obtain ⟨k,hk,hl⟩ : ∃ k ≥ 2, S a k < N ∧ N ≤ S a (k+1) := by
    have hs := Nat.find_spec ex
    cases hx : Nat.find ex with
    | zero => rw [hx] at hs; simp [S_two ha] at hs; omega
    | succ t =>
      refine ⟨2+t,by omega,?_,?_⟩
      · exact lt_of_not_ge (Nat.find_min ex (m:=t) (by omega))
      · rwa [hx, ← Nat.add_assoc] at hs
  obtain ⟨hl,hu⟩ := hl
  rw [add_S] at hu
  have hs := sum_parity ha hk (fun t ht _ => hev t ht)
  have hk' := hev k hk
  rw [Nat.even_iff] at he hk'
  by_cases h1 : N = S a k + 1
  · exact ⟨k,hk,Or.inl h1⟩
  have hq : N-S a k < a k := by omega
  rcases ha.2 k _ hq with ⟨i,hi,e⟩|⟨i,hi,p⟩
  · by_cases h : 2 ≤ i
    · have := Nat.even_iff.mp (hev i h)
      omega
    · have hzero : a 0 = 0 := initial ha 0 (by decide)
      have hone : a 1 = 1 := initial ha 1 (by decide)
      rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> omega
  · have hc := cut (a:=a) hi
    by_cases h : 2 ≤ i
    · exact ⟨i,h,Or.inr (by rwa [show N-S a i = (∑ t ∈ Finset.Ico i k, a t)+(N-S a k) by omega])⟩
    · have hz : a 0 = 0 := initial ha 0 (by decide)
      have hz' : S a i = 0 := by
        rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> simp [S,hz]
      have hp : Nat.Prime N := by
        rwa [show (∑ t ∈ Finset.Ico i k, a t)+(N-S a k) = N by omega] at p
      have := hp.even_iff.mp (Nat.even_iff.mpr he)
      omega

theorem spaced {a : ℕ → ℕ} (ha : IsLexEarliest a) (hev : ∀ k ≥ 2, Even (a k))
    {j k : ℕ} (hj : 2 ≤ j) (hjk : j < k) : S a j + 4 ≤ S a k := by
  obtain ⟨r,hr,he⟩ := big_even ha hj (hev j hj)
  have hm := S_mono a (show j+1 ≤ k by omega)
  rw [add_S] at hm
  omega

theorem prime_cover {a : ℕ → ℕ} (ha : IsLexEarliest a) (hev : ∀ k ≥ 2, Even (a k))
    {N : ℕ} (hn : 4 ≤ N) (he : Even N) :
    ∃ j ≥ 2, ∃ p : ℕ, p.Prime ∧ S a j + p ≤ N ∧ N ≤ S a j + p + 2 := by
  obtain ⟨i,hi,hit⟩ := cover_of_parity ha hev (show 2 ≤ N by omega) he
  have he' : Even (N-2) := by rw [Nat.even_iff] at he ⊢; omega
  obtain ⟨j,hj,hit'⟩ := cover_of_parity ha hev (show 2 ≤ N-2 by omega) he'
  rcases hit with e|h
  · rcases hit' with e'|h'
    · have hji : j < i := lt_of_not_ge fun le => by have := S_mono a le; omega
      have := spaced ha hev hj hji
      omega
    · have := h'.two_le
      exact ⟨j,hj,_,h',by omega,by omega⟩
  · have := h.two_le
    exact ⟨i,hi,_,h,by omega,by omega⟩


/- A bounded-gap consequence for sums of primes and twice triangular numbers. -/
def ShortGaps : Prop :=
  ∀ X : ℕ, 5 ≤ X → Odd X →
    ∃ x p : ℕ, 1 ≤ x ∧ p.Prime ∧ p+x*(x+1) ≤ X ∧ X ≤ p+x*(x+1)+86

theorem short_gaps {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a)
    (hev : ∀ k ≥ 2, Even (a k)) : ShortGaps := by
  intro X hX hodd
  obtain ⟨t,ht⟩ := hodd
  have he : Even (X-1) := by rw [Nat.even_iff]; omega
  obtain ⟨j,hj,p,hp,hl,hu⟩ := prime_cover ha hev (by omega) he
  obtain ⟨h1,h2⟩ := bounded cert ha hj (fun t ht' _ => hev t ht')
  have heq : (j-1)*((j-1)+1)+j = j*j := by
    rw [Nat.sub_add_cancel (by omega), Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
  exact ⟨j-1,p,by omega,hp,by omega,by omega⟩

/- The first hundred terms and the 101 prefix sums use little-endian 8-bit and
16-bit entries. Every entry is checked against the greedy conditions below. -/
namespace PrefixCertificate
def val (k : ℕ) := ((0xc6c4bec2bac0bcb8b2b4b6b0aaaeaca6a8a4a2a09e9c989a969492908c8e888a808684827e7c78767a746a72706e6c6664686062585e5c5a5452564e4c504a464844423c403e383a323630342c262e2a2824201e221a1c1612181014040c0e0a06080100 : ℕ) >>> (8*k)) % 256
def pre (k : ℕ) := ((0x26ab25e52521246323a122e72227216b20b320011f4d1e971de71d3d1c8f1be31b3d1a9519f1194f18af1811177516dd164315ad1519148713f7136b12dd125511cb114b10c510410fbf0f410ec50e4d0dd70d5d0ce90c7f0c0d0b9d0b2f0ac30a5d09f90991093108cf0877081907bd0763070f06bd0667061905cd057d053304ed04a50461041f03e303a30365032d02f302c1028b025b022701fb01d501a7017d01550131011100f300d100b7009b00850073005b004b0037003300270019000f0009000100000000 : ℕ) >>> (16*k)) % 65536
def lim : ℕ := 1048576


/- Double the length of a progression of bits until the next shift exceeds the sieve range. -/
def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let t := d*(1 <<< k)
    let m := multiples d k
    if lim ≤ t then m else m ||| (m <<< t)

def composite : ℕ → ℕ
  | 0 => 3
  | k+1 => composite k ||| (multiples (k+2) 20 <<< (2*(k+2)))

def primes : ℕ := ((1 <<< lim)-1) ^^^ composite 1023

def covered : ℕ → ℕ
  | 0 => 0
  | i+1 => covered i ||| (primes <<< pre (i+2))

def targets : ℕ := (multiples 2 19 >>> 5000) <<< 5000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem cover_bits : (targets &&& covered 99) = targets := by decide +kernel

theorem mult_bit (d k z : ℕ) (hz : z < 2^k) (hx : d*z < lim) :
    (multiples d k).testBit (d*z) = true := by
  induction k generalizing z with
  | zero =>
    obtain rfl : z = 0 := by simp at hz; omega
    simp [multiples]
  | succ k ih =>
    rw [multiples]
    simp only [show (1 : ℕ) <<< k = 2^k by rw [Nat.shiftLeft_eq,one_mul]]
    by_cases h : z < 2^k
    · split
      · exact ih z h hx
      · rw [Nat.testBit_or, ih z h hx, Bool.true_or]
    · have hle := Nat.mul_le_mul_left d (le_of_not_gt h)
      rw [if_neg (by omega), Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true]
      right
      rw [Bool.and_eq_true, decide_eq_true_eq, ← Nat.mul_sub]
      rw [pow_succ] at hz
      exact ⟨hle,ih _ (by omega) (by rw [Nat.mul_sub]; omega)⟩

theorem crossed (d k x : ℕ) (hd : 2 ≤ d) (hu : d ≤ k+1)
    (hx : x < lim) (hl : 2*d ≤ x) (hdiv : d ∣ x) :
    (composite k).testBit x = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [composite, Nat.testBit_or, Bool.or_eq_true]
    rcases lt_or_eq_of_le hu with h|h
    · exact Or.inl (ih (by omega))
    right
    subst d
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hl,?_⟩
    obtain ⟨z,hz⟩ := Nat.dvd_sub hdiv (dvd_mul_left _ 2)
    change x - 2*(k+2) = (k+2)*z at hz
    rw [hz]
    have hb : z ≤ (k+2)*z := Nat.le_mul_of_pos_left _ (by omega)
    unfold lim at *
    apply mult_bit <;> (try unfold lim) <;> omega

set_option maxRecDepth 5000 in
theorem prime_bit (x : ℕ) (hx : x < lim) (hb : (primes.testBit x) = true) :
    Nat.Prime x := by
  have aux (k : ℕ) : ((1 <<< k)-1 : ℕ).testBit x = decide (x < k) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  rw [primes, Nat.testBit_xor, aux,
      decide_eq_true hx, Bool.true_xor, Bool.not_eq_true'] at hb
  have hx2 : 2 ≤ x := by
    have h (t : ℕ) (ht : t < 2) (k : ℕ) : (composite k).testBit t = true := by
      induction k with
      | zero => interval_cases t <;> decide
      | succ k ih => simp [composite,Nat.testBit_or,ih]
    exact le_of_not_gt fun he => by rw [h x he] at hb; contradiction
  by_contra hn
  have hd := Nat.minFac_prime (show x ≠ 1 by omega)
  have hmul : x.minFac*x.minFac ≤ x :=
    (Nat.le_div_iff_mul_le hd.pos).mp (Nat.minFac_le_div (by omega) hn)
  have hd2 := hd.two_le
  have hul : x.minFac ≤ 1023+1 := by unfold lim at hx; nlinarith
  have hl : 2*x.minFac ≤ x := by nlinarith
  rw [crossed _ _ _ hd2 hul hx hl (Nat.minFac_dvd x)] at hb
  contradiction

theorem covered_sound {N i : ℕ} (hn : N < lim)
    (hb : (covered i).testBit N = true) :
    ∃ j, 2 ≤ j ∧ j ≤ i+1 ∧ Nat.Prime (N-pre j) := by
  induction i with
  | zero => simp [covered] at hb
  | succ i ih =>
    rw [covered, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true] at hb
    rcases hb with h|⟨_,h⟩
    · obtain ⟨j,h1,h2,h3⟩ := ih h
      exact ⟨j,h1,by omega,h3⟩
    · exact ⟨i+2,by omega,le_rfl,prime_bit _ (by omega) h⟩

set_option maxRecDepth 5000 in
theorem many {N : ℕ} (hN : Even N) (hl : 5000 ≤ N) (hu : N < lim) :
    ∃ j, 2 ≤ j ∧ j ≤ 100 ∧ Nat.Prime (N-pre j) := by
  have aux (x t : ℕ) (h : t ≤ N) (hx : x.testBit N = true) :
      ((x >>> t) <<< t).testBit N = true := by
    rw [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Bool.and_eq_true,
        decide_eq_true_eq,Nat.add_sub_of_le h]
    exact ⟨h,hx⟩
  have bit : (multiples 2 19).testBit N = true := by
    obtain ⟨z,hz⟩ := hN
    have eq : N = 2*z := by omega
    rw [eq] at hu ⊢
    exact mult_bit 2 19 z (by unfold lim at hu; omega) hu
  have ht : targets.testBit N = true := aux _ 5000 hl bit
  have hb := congrArg (fun a : ℕ => a.testBit N) cover_bits
  simp only [Nat.testBit_and, ht, Bool.true_and] at hb
  exact covered_sound (i:=99) hu hb

/- Small divisors witnessing compositeness of the odd prefix sums, packed in bytes. -/
def divisor (k j : ℕ) := if j < 2 then ((0x13590503070507050b0303290503030b13051d0b473d0503291f0b0513030b0d051303031d051307030b05070503070507031f0d050b03071f0d030b0703050b0d1d130505070b030503030313030703030b0503030b0305070507030503030503030000 : ℕ) >>> (8*k)) % 256 else 2

def CheapComposite (x d : ℕ) : Prop := x < 2 ∨ (2 ≤ d ∧ d < x ∧ x % d = 0)
instance (x d : ℕ) : Decidable (CheapComposite x d) := by unfold CheapComposite; infer_instance
def each (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => each f k && f k

theorem each_iff {f : ℕ → Bool} {k : ℕ} :
    each f k = true ↔ ∀ j < k, f j = true := by
  induction k with
  | zero => simp [each]
  | succ k ih => rw [each,Bool.and_eq_true,ih,Nat.forall_lt_succ_right]

def restricted := primes % (1 <<< 10000)


/- Bits for used values and candidates for which at least one interval sum is prime. -/
def forbidden (k : ℕ) : ℕ → ℕ
  | 0 => restricted >>> pre k
  | i+1 => (forbidden k i ||| (1 <<< val i)) ||| (restricted >>> (pre k - pre (i+1)))

def checkAt (k : ℕ) : Bool :=
  (pre (k+1) == pre k + val k) &&
  (decide (2 ≤ k → val k % 2 = 0)) &&
  each (fun j => !(val j == val k)) k &&
  each (fun j => decide (CheapComposite (pre (k+1)-pre j) (divisor k j))) (k+1) &&
  (((1 <<< val k)-1) &&& forbidden k k == (1 <<< val k)-1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem cert_bool : each checkAt 100 = true := by decide +kernel

theorem cheap_sound {x d : ℕ} (hc : CheapComposite x d) : ¬ Nat.Prime x := by
  intro hp
  rcases hc with h|⟨hl,hu,hd⟩
  · exact h.not_ge hp.two_le
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with e|e <;> omega

theorem restricted_sound {x : ℕ} (hb : restricted.testBit x = true) : Nat.Prime x := by
  have aux (k : ℕ) (h : (primes % (1 <<< k)).testBit x = true) :
      x < k ∧ primes.testBit x = true := by
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact h
  obtain ⟨h,h'⟩ := aux 10000 hb
  exact prime_bit x (by unfold lim; omega) h'

theorem forbidden_sound (k i m : ℕ) (h : (forbidden k i).testBit m = true) :
    (∃ j < i, val j = m) ∨ ∃ j ≤ i, Nat.Prime (pre k - pre j + m) := by
  induction i with
  | zero =>
    rw [forbidden,Nat.testBit_shiftRight] at h
    exact Or.inr ⟨0,le_rfl,by rw [show pre 0 = 0 by decide, Nat.sub_zero]; exact restricted_sound h⟩
  | succ i ih =>
    rw [forbidden,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
      Nat.testBit_shiftRight,show (1:ℕ) <<< val i = 2^val i by rw [Nat.shiftLeft_eq,one_mul],
      Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with (h|h)|h
    · rcases ih h with ⟨j,hj,e⟩|⟨j,hj,e⟩
      · exact Or.inl ⟨j,by omega,e⟩
      · exact Or.inr ⟨j,by omega,e⟩
    · exact Or.inl ⟨i,by omega,h⟩
    · exact Or.inr ⟨i+1,le_rfl,restricted_sound h⟩

theorem mask_has {k u m : ℕ} (he : (((1 <<< k)-1) &&& u) = (1 <<< k)-1)
    (hm : m < k) : u.testBit m = true := by
  have h := congrArg (fun a : ℕ => a.testBit m) he
  simp only [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    decide_eq_true hm, Bool.true_and] at h
  exact h

theorem cert_at {k : ℕ} (hk : k < 100) :
    pre (k+1) = pre k + val k ∧
    (2 ≤ k → val k % 2 = 0) ∧
    (∀ j < k, val j ≠ val k) ∧
    (∀ j ≤ k, ¬ Nat.Prime (pre (k+1)-pre j)) ∧
    (∀ m < val k, (∃ j < k, val j = m) ∨ ∃ j ≤ k, Nat.Prime (pre k - pre j + m)) := by
  have h := each_iff.mp cert_bool k hk
  simp only [checkAt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,each_iff,
    Bool.not_eq_true',beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨⟨e,hv⟩,hu⟩,hc⟩,hm⟩ := h
  exact ⟨e,hv,hu,fun j hj => cheap_sound (hc j (Nat.lt_succ_of_le hj)),
    fun m hlt => forbidden_sound _ _ _ (mask_has hm hlt)⟩
theorem identifies {a : ℕ → ℕ} (ha : IsLexEarliest a) {k : ℕ} (hk : k ≤ 100) :
    S a k = pre k ∧ ∀ j < k, a j = val j := by
  induction k with
  | zero => exact ⟨by simp [S,show pre 0 = 0 by decide],by simp⟩
  | succ k ih =>
    obtain ⟨hs,he⟩ := ih (by omega)
    obtain ⟨heq,_,hu,hp,hm⟩ := cert_at hk
    have sub (j : ℕ) (hj : j ≤ k) : S a j = pre j := by
      induction j with
      | zero => simp [S,show pre 0 = 0 by decide]
      | succ j ih =>
        rw [add_S,ih (by omega),he j (by omega),(cert_at (show j < 100 by omega)).1]
    have segment (j : ℕ) (hj : j ≤ k) :
        (∑ t ∈ Finset.Ico j k, a t) = pre k - pre j := by
      have hc := cut (a:=a) hj
      rw [hs,sub j hj] at hc
      omega
    have eq : a k = val k := by
      rcases lt_trichotomy (a k) (val k) with h|h|h
      · rcases hm _ h with ⟨j,hj,e⟩|⟨j,hj,p⟩
        · exact False.elim (hj.ne (ha.1.1 ((he _ hj).trans e)))
        · exact False.elim (avoid ha hj (by rwa [segment j hj]))
      · exact h
      · rcases ha.2 k _ h with ⟨j,hj,e⟩|⟨j,hj,p⟩
        · exact False.elim (hu _ hj ((he _ hj).symm.trans e))
        · have hc := cut (a:=a) hj
          rw [hs,sub j hj] at hc
          exact False.elim (hp _ hj (by rwa [show pre (k+1)-pre j =
            (∑ t ∈ Finset.Ico j k, a t)+val k by omega]))
    refine ⟨by rw [add_S,eq,hs,heq],?_⟩
    intro j hj
    rcases lt_or_eq_of_le (show j ≤ k by omega) with h|rfl
    · exact he _ h
    · exact eq

theorem initial_parity (cert : Verified) {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {k : ℕ} (hk : 2 ≤ k) (hu : k < 1024) : Even (a k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 100
    · rw [(identifies ha (le_refl 100)).2 k h, Nat.even_iff]
      exact (cert_at h).2.1 hk
    have he : Prior a k := fun j hj hj' => ih j hj' hj (by omega)
    by_contra hodd
    have hp := sum_parity ha hk he
    have nev : Even (S a k + a k) := by rw [Nat.even_iff] at hodd ⊢; omega
    have hbig := above_one ha hk
    obtain ⟨hpos,hlow,hhi⟩ := after_eight cert ha (show 8 ≤ k by omega) he
    have hcap := cap ha hpos he
    have hlo : 5000 ≤ S a k+a k := by nlinarith
    have hlim : S a k+a k < lim := by
      unfold lim
      have hk' : k ≤ 1023 := by omega
      nlinarith
    obtain ⟨j,hj,hj',pr⟩ := many nev hlo hlim
    rw [← (identifies ha hj').1] at pr
    exact no_hit ha hbig (show j ≤ k by omega) (Or.inr pr)

end PrefixCertificate

theorem anchor_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n : ℕ}
    (hn : 8 ≤ n) (he : Prior a (n+1)) (h : Anchor a n)
    (hc : ¬ Nat.Prime (n*(n+1)-1)) : Anchor a (n+1) := by
  obtain ⟨m,hm,hm'⟩ := big_even ha (show 2 ≤ n by omega) (he n (by omega) (by omega))
  have hlo : n ≤ m := by
    by_contra! lt
    obtain ⟨t,ht,e⟩ := h.1.1 m hm lt
    exact ht.ne (ha.1.1 (e.trans hm'.symm))
  have hs := h.2
  have heq : a n = 2*n := by
    by_contra ne
    have hu := h.1.2 0
    simp only [Nat.add_zero,Nat.zero_testBit,Bool.false_eq_true,false_iff] at hu
    have hp := passed ha (show 2 ≤ n by omega) (fun t ht ht' => he t ht (by omega))
      (show 2 ≤ n by omega) (by omega) hu
    apply hc
    rwa [show n*(n+1)-1 = S a n + 2*n by rw [show n*(n+1) = S a n+2*n+1 by nlinarith]; omega]
  constructor
  · have hm1 := h.1.add (j:=0) heq
    exact Marked.reset (i:=1) (n:=n) hm1
  · rw [add_S,heq]
    nlinarith

theorem quiet {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a) {j : ℕ}
    (hj : 8 ≤ j) (he : Prior a j)
    (hc : ∀ r, 8 ≤ r → r < j → j ≤ r+34 → ¬ Nat.Prime (r*(r+1)-1)) :
    Anchor a j := by
  obtain ⟨⟨n,i,g,u,f,w,hn,anc,hs,hf,_,_,_,ht⟩,_⟩ := after_eight cert ha hj he
  have hf' : 0 < f := by cases f with
    | zero => simp [tree] at ht
    | succ => omega
  suffices ∀ l, n ≤ l → l ≤ j → Anchor a l from this j (by omega) le_rfl
  intro l hnl
  induction l, hnl using Nat.le_induction with
  | base => exact fun _ => anc
  | succ l hl ih =>
    intro hlj
    exact anchor_step ha (by omega) (fun t h1 h2 => he t h1 (by omega))
      (ih (by omega)) (hc l (by omega) (by omega) (by omega))


/- An obstructed prime representation requires a nearby prime value of a fixed quadratic. -/
theorem nearby_prime {a : ℕ → ℕ} (cert : Verified) (ha : IsLexEarliest a)
    {k j p : ℕ} (hk : 8 ≤ k) (he : Prior a k) (hj : 8 ≤ j)
    (hbound : j*(j+1)+164 ≤ S a k+a k) (hp : p.Prime)
    (hre : S a k+a k+1 = p+j*(j-1)) :
    ∃ r : ℕ, 8 ≤ r ∧ r < j ∧ j ≤ r+34 ∧ (r*(r+1)-1).Prime := by
  obtain ⟨hpos,_,hu⟩ := after_eight cert ha hk he
  have hcap := cap ha hpos he
  have hjk : j ≤ k := by by_contra! gt; nlinarith
  by_contra! bad
  have hanc := quiet cert ha hj (fun t h1 h2 => he t h1 (by omega)) bad
  have hs := hanc.2
  rw [Nat.mul_sub,mul_one] at hre
  have eq : S a k + a k - S a j = p := by
    have : j ≤ j*j := by nlinarith
    omega
  exact no_hit ha (above_one ha (by omega)) hjk (Or.inr (by rwa [eq]))

theorem even_exhaustion (cert : Verified) {a : ℕ → ℕ}
    (ha : IsLexEarliest a) (he : ∀ k ≥ 2, Even (a k))
    {r : ℕ} (hr : 2 ≤ r) : ∃ j < r+35, a j = 2*r := by
  obtain ⟨⟨n,i,g,u,f,w,hn,anc,hs,hf,_,_,_,ht⟩,_⟩ :=
    after_eight cert ha (show 8 ≤ r+35 by omega) (fun t h _ => he t h)
  have hf' : 0 < f := by cases f with
    | zero => simp [tree] at ht
    | succ => omega
  obtain ⟨j,hj,e⟩ := anc.1.1 r hr (by omega)
  exact ⟨j,by omega,e⟩


/- Necessary conditions on the total sum ending at a first odd occurrence after 1. -/
def Exceptional (N : ℕ) : Prop :=
  1048576 ≤ N ∧ Even N ∧ ¬Represented N ∧
  (∀ j, 2 ≤ j → j ≤ 100 → ¬Nat.Prime (N-PrefixCertificate.pre j)) ∧
  ∀ j p : ℕ, 8 ≤ j → j*(j+1)+164 ≤ N → p.Prime → N+1 = p+j*(j-1) →
    ∃ r : ℕ, 8 ≤ r ∧ r < j ∧ j ≤ r+34 ∧ (r*(r+1)-1).Prime

theorem first_odd_exception (cert : Verified) {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {k : ℕ} (hk : 2 ≤ k) (he : Prior a k) (ho : ¬Even (a k)) :
    Exceptional (S a k + a k) := by
  have hk' : 1024 ≤ k := le_of_not_gt fun h =>
    ho (PrefixCertificate.initial_parity cert ha hk h)
  have hp := sum_parity ha hk he
  have hev : Even (S a k+a k) := by rw [Nat.even_iff] at ho ⊢; omega
  have hbig := above_one ha hk
  have hlow := (bounded cert ha hk he).1
  have hmiss (j : ℕ) (_hj : 2 ≤ j) (hj' : j ≤ 100) :
      ¬ Nat.Prime (S a k + a k - PrefixCertificate.pre j) := by
    rw [← (PrefixCertificate.identifies ha hj').1]
    exact fun pr => no_hit ha hbig (show j ≤ k by omega) (Or.inr pr)
  have hlim : 1048576 ≤ S a k+a k := by
    by_contra! hN
    have hlo : 5000 ≤ S a k+a k := by nlinarith
    obtain ⟨j,hj,hj',pr⟩ := PrefixCertificate.many hev hlo hN
    exact hmiss j hj hj' pr
  exact ⟨hlim,hev,no_rep cert ha (by omega) he hbig,hmiss,
    fun _ _ => nearby_prime cert ha (by omega) he⟩

theorem of_no_exception (cert : Verified) (h : ∀ N, ¬Exceptional N) :
    OMA.R_oeis_a254337_R1.H1 := by
  intro a ha k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_contra ho
    exact h _ (first_odd_exception cert ha hk (fun t ht ht' => ih t ht' ht) ho)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem verified : Verified := by
  unfold Verified
  decide +kernel

theorem even_through_1023 {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {k : ℕ} (hk : 2 ≤ k) (hu : k < 1024) : Even (a k) :=
  PrefixCertificate.initial_parity verified ha hk hu

theorem gaps_of_parity (h : OMA.R_oeis_a254337_R1.H1) : ShortGaps := by
  obtain ⟨a,ha,_⟩ := ParallelA254337.unique_greedy_sequence
  exact short_gaps verified ha (h a ha)

def TailCover : Prop := ∀ N : ℕ, 1048576 ≤ N → Even N → Represented N

theorem suffices_tail (h : TailCover) : OMA.R_oeis_a254337_R1.H1 := by
  intro a ha k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hsmall : k < 1024
    · exact even_through_1023 ha hk hsmall
    have he : Prior a k := fun j hj hj' => ih j hj' hj
    by_contra hodd
    have hp := sum_parity ha hk he
    have hev : Even (S a k+a k) := by rw [Nat.even_iff] at hodd ⊢; omega
    have hbig := above_one ha hk
    have hlow := (bounded verified ha hk he).1
    by_cases hN : 1048576 ≤ S a k+a k
    · exact no_rep verified ha (by omega) he hbig (h _ hN hev)
    have hlo : 5000 ≤ S a k+a k := by nlinarith
    obtain ⟨j,hj,hj',pr⟩ := PrefixCertificate.many hev hlo (lt_of_not_ge hN)
    rw [← (PrefixCertificate.identifies ha hj').1] at pr
    exact no_hit ha hbig (show j ≤ k by omega) (Or.inr pr)

end ShortBlocks

theorem OMA.solution : OMA.R_oeis_a254337_R1.H1 := by
  apply ShortBlocks.of_no_exception ShortBlocks.verified
