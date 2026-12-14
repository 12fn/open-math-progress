import Mathlib

/-!
# A270616: Number of ordered ways to write n as the sum of a positive square, the square of a triangular number, and a generalized pentagonal number (A001318).

Source: https://oeis.org/A270616
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A270616 (Zhi-Wei Sun, Mar 20 2016): a(n) > 0 for all n
> 0, and a(n) = 1 only for n = 1, 8, 29, 34, 5949, 10913.

Conventions:
* The sequence has offset 1 (data 1, 2, 2, 2, 2, 3, 2, 1, 3, 4, 4, 3, ...). `a n` is the number of
  triples (s, t, g) of natural numbers with s a positive square, t the square of a triangular
  number, g a generalized pentagonal number and n = s + t + g, exactly as in the OEIS name.
* Triangular numbers are k*(k+1)/2 with k = 0, 1, 2, ... (0 included), and generalized pentagonal
  numbers (A001318) are z*(3*z-1)/2 with z any integer; the divisions by 2 are exact.
* The ways are counted by the values of the three summands, in this order.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a270616

/-- The condition in the name of A270616 on a tuple, for a given n. -/
def P (n : ℕ) (s t g : ℕ) : Prop :=
  (∃ x : ℕ, 0 < x ∧ s = x ^ 2) ∧ (∃ k : ℕ, t = (k * (k + 1) / 2) ^ 2) ∧
    (∃ z : ℤ, (g : ℤ) = z * (3 * z - 1) / 2) ∧ s + t + g = n

/-- A270616: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}

end OMA.S_oeis_a270616

namespace Sun270616
open OMA.S_oeis_a270616

structure Masks where
  one : ℕ
  two : ℕ

def Masks.join (a b : Masks) : Masks :=
  ⟨a.one ||| b.one, (a.two ||| b.two) ||| (a.one &&& b.one)⟩

def Masks.shift (a : Masks) (d : ℕ) : Masks :=
  ⟨a.one <<< d, a.two <<< d⟩

variable {α : Type}

def Sound (a : Masks) (R : ℕ → α → Prop) : Prop :=
  ∀ m, (a.one.testBit m → ∃ x, R m x) ∧
    (a.two.testBit m → ∃ x y, R m x ∧ R m y ∧ x ≠ y)

theorem merge {a b : Masks} {R S : ℕ → α → Prop}
    (ha : Sound a R) (hb : Sound b S) (h : ∀ m x, R m x → S m x → False) :
    Sound (a.join b) (fun m x => R m x ∨ S m x) := by
  intro m
  simp only [Masks.join, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro (u|v)
    · obtain ⟨x,hx⟩ := (ha m).1 u
      exact ⟨x, .inl hx⟩
    · obtain ⟨x,hx⟩ := (hb m).1 v
      exact ⟨x, .inr hx⟩
  · rintro ((u|v)|⟨u,v⟩)
    · obtain ⟨x,y,hx,hy,hxy⟩ := (ha m).2 u
      exact ⟨x,y,.inl hx,.inl hy,hxy⟩
    · obtain ⟨x,y,hx,hy,hxy⟩ := (hb m).2 v
      exact ⟨x,y,.inr hx,.inr hy,hxy⟩
    · obtain ⟨x,hx⟩ := (ha m).1 u
      obtain ⟨y,hy⟩ := (hb m).1 v
      exact ⟨x,y,.inl hx,.inr hy,fun e => h m y (e ▸ hx) hy⟩

theorem Sound.mono {a : Masks} {R S : ℕ → α → Prop}
    (ha : Sound a R) (h : ∀ m x, R m x → S m x) : Sound a S := by
  intro m
  constructor
  · intro ht
    obtain ⟨x,hx⟩ := (ha m).1 ht
    exact ⟨x,h m x hx⟩
  · intro ht
    obtain ⟨x,y,hx,hy,he⟩ := (ha m).2 ht
    exact ⟨x,y,h m x hx,h m y hy,he⟩

def Extend (R : ℕ → α → Prop) (d m : ℕ) (x : ℕ × α) : Prop :=
  x.1 = d ∧ d ≤ m ∧ R (m-d) x.2

theorem extend {a : Masks} {R : ℕ → α → Prop} (ha : Sound a R) (d : ℕ) :
    Sound (a.shift d) (Extend R d) := by
  intro m
  simp only [Masks.shift, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hm,ht⟩
    obtain ⟨x,hx⟩ := (ha _).1 ht
    exact ⟨(d,x),rfl,hm,hx⟩
  · rintro ⟨hm,ht⟩
    obtain ⟨x,y,hx,hy,hxy⟩ := (ha _).2 ht
    exact ⟨(d,x),(d,y),⟨rfl,hm,hx⟩,⟨rfl,hm,hy⟩,fun e => hxy (congrArg Prod.snd e)⟩

def adjoin (a : Masks) (f : ℕ → ℕ) : ℕ → Masks
  | 0 => ⟨0,0⟩
  | r+1 => (adjoin a f r).join (a.shift (f r))

theorem adjoin_sound {a : Masks} {R : ℕ → α → Prop} (ha : Sound a R)
    {f : ℕ → ℕ} (hf : StrictMono f) (r : ℕ) :
    Sound (adjoin a f r) (fun m x => ∃ i < r, Extend R (f i) m x) := by
  induction r with
  | zero => intro m; simp [adjoin]
  | succ r ih =>
    rw [adjoin]
    refine (merge ih (extend ha (f r)) ?_).mono ?_
    · rintro m x ⟨i,hi,e,_⟩ ⟨e',_⟩
      exact (hf hi).ne (e.symm.trans e')
    · rintro m x (⟨i,hi,h⟩|h)
      · exact ⟨i,Nat.lt_succ_of_lt hi,h⟩
      · exact ⟨r,Nat.lt_succ_self _,h⟩

def pent (z : ℤ) := z * (3*z-1) / 2

theorem pent_nonneg (z : ℤ) : 0 ≤ pent z := by
  apply Int.ediv_nonneg _ (by norm_num)
  rcases le_or_gt z 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

def seed : ℕ → ℕ
  | 0 => 1
  | r+1 => seed r ||| (1 <<< (pent (r+1 : ℕ)).toNat) ||| (1 <<< (pent (-(r+1 : ℕ) : ℤ)).toNat)

theorem seed_sound (r : ℕ) : Sound ⟨seed r,0⟩ (fun m g : ℕ => m = g ∧ ∃ z, (g : ℤ) = pent z) := by
  intro m
  refine ⟨fun ht => ⟨m,rfl,?_⟩,by simp⟩
  change (seed r).testBit m = true at ht
  induction r with
  | zero =>
    change Nat.testBit (2^0) m = true at ht
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at ht
    exact ⟨0,by rw [← ht]; rfl⟩
  | succ r ih =>
    have bit (z : ℤ) (h : Nat.testBit (1 <<< (pent z).toNat) m = true) :
        ∃ z : ℤ, (m : ℤ) = pent z := by
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at h
      exact ⟨z, h ▸ Int.toNat_of_nonneg (pent_nonneg z)⟩
    rw [seed, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at ht
    rcases ht with (h|h)|h
    · exact ih h
    · exact bit _ h
    · exact bit _ h

def quartic (j : ℕ) := (j * (j+1) / 2)^2
def positiveSq (i : ℕ) := (i+1)^2

theorem quartic_inc : StrictMono quartic := by
  apply strictMono_nat_of_lt_succ
  intro j
  apply Nat.pow_lt_pow_left _ (by decide)
  have : (j+1)*(j+1+1) = j*(j+1)+2*(j+1) := by ring
  omega

theorem sq_inc : StrictMono positiveSq := by
  intro i j h
  exact Nat.pow_lt_pow_left (Nat.succ_lt_succ h) (by decide)

def cert (p t s : ℕ) : Masks :=
  adjoin (adjoin ⟨seed p,0⟩ quartic t) positiveSq s

theorem cert_sound (p t s : ℕ) :
    Sound (cert p t s) (fun n (x : ℕ × ℕ × ℕ) => P n x.1 x.2.1 x.2.2) := by
  refine (adjoin_sound (adjoin_sound (seed_sound p) quartic_inc t) sq_inc s).mono ?_
  rintro n ⟨u,v,w⟩ ⟨i,_,hi,h₁,j,_,hj,h₂,hw,hg⟩
  change u = positiveSq i at hi
  change v = quartic j at hj
  change n - positiveSq i - quartic j = w at hw
  exact ⟨⟨i+1,by omega,hi⟩,⟨j,hj⟩,hg,by dsimp; omega⟩

theorem finite_reps (n : ℕ) : Set.Finite {x : ℕ × ℕ × ℕ | P n x.1 x.2.1 x.2.2} := by
  refine (Set.finite_Iic (n,n,n)).subset ?_
  rintro ⟨u,v,w⟩ ⟨_,_,_,he⟩
  change u + v + w = n at he
  change u ≤ n ∧ v ≤ n ∧ w ≤ n
  omega

def exceptional : Finset ℕ := {1,8,29,34,5949,10913}

def Statement (n : ℕ) := 0 < a n ∧ (a n = 1 → n ∈ exceptional)

def excluded : ℕ := 2^0 ||| 2^1 ||| 2^8 ||| 2^29 ||| 2^34 ||| 2^5949 ||| 2^10913

theorem bit_excluded {n : ℕ} (hn : 0 < n) (he : excluded.testBit n) : n ∈ exceptional := by
  simp only [excluded,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at he
  simp only [exceptional,Finset.mem_insert,Finset.mem_singleton]
  omega

def check (b : Masks) (N : ℕ) : Bool :=
  let mask := 2^N - 1
  ((b.one ||| 1) &&& mask == mask) && ((b.two ||| excluded) &&& mask == mask)

theorem certify {b : Masks} {N : ℕ} (hs : Sound b (fun n (x : ℕ × ℕ × ℕ) => P n x.1 x.2.1 x.2.2))
    (hc : check b N) {n : ℕ} (hn : 0 < n) (hlt : n < N) : Statement n := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
  have bits (x y : ℕ) (h : (x ||| y) &&& (2^N-1) = 2^N-1) :
      x.testBit n ∨ y.testBit n := by
    have hh := congrArg (fun r : ℕ => r.testBit n) h
    simpa [hlt] using hh
  have hp := bits _ _ hc.1
  have hm := bits _ _ hc.2
  have hf := finite_reps n
  constructor
  · have h0 : ¬ Nat.testBit (2^0) n := by rw [Nat.testBit_two_pow, decide_eq_true_eq]; omega
    exact (Set.ncard_pos hf).mpr ((hs n).1 (hp.resolve_right h0))
  · intro he
    rcases hm with h|h
    · have ht : 1 < a n := (Set.one_lt_ncard hf).mpr (by
        obtain ⟨x,y,hx,hy,hxy⟩ := (hs n).2 h
        exact ⟨x,hx,y,hy,hxy⟩)
      omega
    · exact bit_excluded hn h

lemma rectangle (q : ℕ) : q < ((2*q).sqrt+1)*((q/2).sqrt+1) := by
  have ha := Nat.lt_succ_sqrt' (2*q)
  have hb := Nat.lt_succ_sqrt' (q/2)
  rw [Nat.succ_eq_add_one] at ha hb
  have hb' : q < 2 * ((q/2).sqrt+1)^2 := by omega
  apply lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
  rw [mul_pow]
  nlinarith [Nat.mul_lt_mul_of_lt_of_lt ha hb']

lemma sq_diff {a b c : ℕ} (ha : a < c.sqrt+1) (hb : b < c.sqrt+1) :
    ((a : ℤ)-b)^2 ≤ c := by
  have h₁ : (a : ℤ)^2 ≤ c := by exact_mod_cast Nat.le_sqrt'.mp (Nat.le_of_lt_succ ha)
  have h₂ : (b : ℤ)^2 ≤ c := by exact_mod_cast Nat.le_sqrt'.mp (Nat.le_of_lt_succ hb)
  rcases le_total (a : ℤ) b with h|h <;> nlinarith

lemma short_vector {q : ℕ} (hq : q % 24 = 1) (r : ℤ) :
    ∃ u v : ℤ, (q : ℤ) ∣ u-r*v ∧ 0 < u^2+6*v^2 ∧ u^2+6*v^2 < 5*q := by
  let : NeZero q := ⟨by omega⟩
  let A := (2*q).sqrt+1
  let B := (q/2).sqrt+1
  let f : Fin A × Fin B → ZMod q := fun x => (x.1.val : ZMod q) - r * x.2.val
  have hc : Fintype.card (ZMod q) < Fintype.card (Fin A × Fin B) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact rectangle q
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨(a.val : ℤ)-c.val,(b.val : ℤ)-d.val,?_,?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    dsimp [f] at he
    linear_combination he
  · have hn : a.val ≠ c.val ∨ b.val ≠ d.val := by
      contrapose! hne
      exact Prod.ext (Fin.ext hne.1) (Fin.ext hne.2)
    rcases hn with h | h
    · have hh : (a.val : ℤ) - c.val ≠ 0 := by omega
      nlinarith [sq_pos_of_ne_zero hh, sq_nonneg ((b.val : ℤ)-d.val)]
    · have hh : (b.val : ℤ) - d.val ≠ 0 := by omega
      nlinarith [sq_pos_of_ne_zero hh, sq_nonneg ((a.val : ℤ)-c.val)]
  · have h₁ := sq_diff (c := 2*q) a.isLt c.isLt
    have h₂ := sq_diff (c := q/2) b.isLt d.isLt
    omega

lemma norm_mod (u v : ℤ) :
    (u^2+6*v^2)%3 ≠ 2 ∧ (u^2+6*v^2)%8 ≠ 3 ∧
    ((u^2+6*v^2)%4 = 0 → u%2 = 0 ∧ v%2 = 0) ∧
    ((u^2+6*v^2)%4 = 1 → v%2 = 0) := by
  have sq8 (x : ℤ) : x^2%8 = 0 ∧ x%2 = 0 ∨ x^2%8 = 1 ∨ x^2%8 = 4 ∧ x%2 = 0 := by
    rw [sq,Int.mul_emod]
    have hx : 0 ≤ x%8 := by omega
    have hx' : x%8 < 8 := by omega
    interval_cases he : x%8 <;> norm_num <;> omega
  have sq3 : u^2%3 ≠ 2 := by
    rw [sq,Int.mul_emod]
    have hx : 0 ≤ u%3 := by omega
    have hx' : u%3 < 3 := by omega
    interval_cases he : u%3 <;> norm_num
  have hu := sq8 u
  have hv := sq8 v
  omega

lemma vector {q : ℕ} (hq : q % 24 = 1) {r : ℤ} (hr : (q : ℤ) ∣ r^2+6) :
    ∃ u v : ℤ, (q : ℤ) ∣ u-r*v ∧ u^2+6*v^2 = q := by
  obtain ⟨u,v,h,hpos,hlt⟩ := short_vector hq r
  have hd : (q : ℤ) ∣ u^2+6*v^2 := by
    rw [show u^2+6*v^2 = (u-r*v)*(u+r*v) + (r^2+6)*v^2 by ring]
    exact dvd_add (dvd_mul_of_dvd_left h (u+r*v)) (dvd_mul_of_dvd_left hr (v^2))
  obtain ⟨k,hk⟩ := hd
  have hk₀ : 0 < k := by
    by_contra! hn
    nlinarith
  have hk₁ : k < 5 := by
    by_contra! hn
    nlinarith
  obtain ⟨hm,hn,he,_⟩ := norm_mod u v
  interval_cases k
  · exact ⟨u,v,h,by omega⟩
  · omega
  · omega
  · obtain ⟨hu,hv⟩ := he (by omega)
    have hu' : 2*(u/2) = u := by omega
    have hv' : 2*(v/2) = v := by omega
    refine ⟨u/2,v/2,?_,?_⟩
    · obtain ⟨l,hl⟩ := h
      have ht : 2*(u/2-r*(v/2)) = (q : ℤ)*l := by linear_combination hu' - r*hv' + hl
      have hp : ((q : ℤ)*l)%2 = 0 := by omega
      rw [Int.mul_emod,show (q : ℤ)%2 = 1 by omega,one_mul,Int.emod_emod] at hp
      refine ⟨l/2,?_⟩
      have hl' : 2*(l/2)=l := by omega
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination ht - (q : ℤ)*hl'
    · apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination (2*(u/2)+u)*hu' + 6*(2*(v/2)+v)*hv' + hk

lemma vector_coprime {q r u v : ℤ} (hq : 1 < q) (hr : q ∣ r^2+6)
    (hu : q ∣ u-r*v) (hn : u^2+6*v^2 = q) : IsCoprime q v := by
  obtain ⟨t,ht⟩ := hu
  obtain ⟨b,hb⟩ := hr
  refine ⟨t^2, b*v + 2*r*t, ?_⟩
  apply mul_left_cancel₀ (show q ≠ 0 by omega)
  linear_combination hn - (q*t + r*v + u)*ht - v^2*hb

lemma canonical_pent {m : ℕ} {w : ℤ} (h : 24*(m : ℤ)+1 = w^2) :
    ∃ z : ℤ, (m : ℤ) = pent z := by
  have he : w % 6 = 1 ∨ w % 6 = 5 := by
    have : w^2%6 = 1 := by omega
    rw [sq,Int.mul_emod] at this
    have h₀ : 0 ≤ w%6 := by omega
    have h₁ : w%6 < 6 := by omega
    interval_cases hh : w%6 <;> norm_num at *
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (6*z-1)^2 = w^2 := by
    rcases he with h₁|h₁
    · exact ⟨(1-w)/6,by rw [show 6*((1-w)/6)-1 = -w by omega, neg_sq]⟩
    · exact ⟨(w+1)/6,by rw [show 6*((w+1)/6)-1 = w by omega]⟩
  refine ⟨z,?_⟩
  unfold pent
  have : z*(3*z-1) = 2*(m : ℤ) := by linarith
  omega

structure Root (n : ℕ) where
  j : ℕ
  q : ℕ
  r : ℤ
  large : 1 < q
  residue : q%24 = 1
  root : (q : ℤ) ∣ r^2+6
  factor : ∃ d : ℕ, 0 < d ∧ 24*n+1 = 24*quartic j + d^2*q

def Link {n : ℕ} (a : Root n) (x : ℕ × ℕ × ℕ) :=
  P n x.1 x.2.1 x.2.2 ∧ x.2.1 = quartic a.j ∧
    ∃ u v : ℤ, (a.q : ℤ) ∣ u-a.r*v ∧ u^2+6*v^2 = a.q ∧
      (4*(x.1 : ℤ))*a.q = (24*(n : ℤ)+1-24*(x.2.1 : ℤ))*v^2

lemma Root.witness {n : ℕ} (a : Root n) : ∃ x, Link a x := by
  obtain ⟨d,hd,he⟩ := a.factor
  have h := a.residue
  obtain ⟨u,v,hu,hv⟩ := vector h a.root
  have hc := vector_coprime (show (1 : ℤ) < a.q by exact_mod_cast a.large) a.root hu hv
  have hv₀ : v ≠ 0 := by
    intro hv'
    have hq := a.large
    rw [hv',Int.isCoprime_iff_gcd_eq_one,Int.gcd_zero_right,Int.natAbs_natCast] at hc
    omega
  have hv₂ : v%2 = 0 := (norm_mod u v).2.2.2 (by omega)
  let b := v/2
  have hb : v = 2*b := by unfold b; omega
  let y := d * b.natAbs
  have hy : 0 < y := Nat.mul_pos hd (Int.natAbs_pos.mpr (by omega))
  have hys : ((y : ℤ)^2) = (d : ℤ)^2*b^2 := by simp [y,mul_pow]
  have he' : 24*(n : ℤ)+1 = 24*(quartic a.j : ℤ) + (d : ℤ)^2*a.q := by exact_mod_cast he
  have e : 24*(n : ℤ)+1 = 24*(quartic a.j : ℤ) + 24*(y : ℤ)^2 + (d*u)^2 := by
    rw [hb] at hv
    linear_combination he' - (d : ℤ)^2*hv - 24*hys
  have hp := sq_nonneg ((d : ℤ)*u)
  have hle : y^2+quartic a.j ≤ n := by
    zify
    omega
  let g := n - (y^2+quartic a.j)
  have hg : y^2+quartic a.j+g = n := Nat.add_sub_of_le hle
  have hg' : (y : ℤ)^2+quartic a.j+g = n := by exact_mod_cast hg
  refine ⟨(y^2,quartic a.j,g),⟨⟨y,hy,rfl⟩,⟨a.j,rfl⟩,canonical_pent (w := d*u) ?_,hg⟩,
    rfl,u,v,hu,hv,?_⟩
  · linarith
  · dsimp
    rw [hb,hys]
    linear_combination -(2*b)^2*he'

def MatchRoot {n : ℕ} (a b : Root n) : Prop :=
  a.j = b.j ∧ a.q = b.q ∧ ((a.q : ℤ) ∣ a.r-b.r ∨ (a.q : ℤ) ∣ a.r+b.r)

lemma same_den {q p : ℕ} {u v m s : ℤ} (hm : 0 < m)
    (hv : IsCoprime (q : ℤ) v) (hu : IsCoprime (p : ℤ) u)
    (he : s*q = m*v^2) (hf : s*p = m*u^2) : q = p := by
  have H : v^2*(p : ℤ) = u^2*(q : ℤ) := by
    apply mul_left_cancel₀ hm.ne'
    linear_combination (q : ℤ)*hf - (p : ℤ)*he
  apply Nat.dvd_antisymm
  · have : (q : ℤ) ∣ p := (show IsCoprime (q : ℤ) (v^2) from hv.pow_right).dvd_of_dvd_mul_left (by rw [H]; exact dvd_mul_left _ _)
    exact_mod_cast this
  · have : (p : ℤ) ∣ q := (show IsCoprime (p : ℤ) (u^2) from hu.pow_right).dvd_of_dvd_mul_left (by rw [← H]; exact dvd_mul_left _ _)
    exact_mod_cast this

lemma same_signed {q u v w z r s : ℤ} (hc : IsCoprime q v)
    (h : q ∣ u-r*v) (k : q ∣ w-s*z) (hu : u^2 = w^2) (hv : v^2 = z^2) :
    q ∣ r-s ∨ q ∣ r+s := by
  have add := dvd_add h k
  have sub := dvd_sub k h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu with he|he <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with hf|hf <;> subst u <;> subst v
  · left
    apply hc.dvd_of_dvd_mul_right
    convert sub using 1
    ring
  · right
    apply hc.dvd_of_dvd_mul_right
    convert sub using 1
    ring
  · right
    apply hc.dvd_of_dvd_mul_right
    convert dvd_neg.mpr add using 1
    ring
  · left
    apply hc.dvd_of_dvd_mul_right
    convert dvd_neg.mpr add using 1
    ring

theorem matching {n : ℕ} {a b : Root n} {x : ℕ × ℕ × ℕ} (h : Link a x) (k : Link b x) :
    MatchRoot a b := by
  obtain ⟨⟨_,_,_,hx⟩,ht,u,v,hv,hn,he⟩ := h
  obtain ⟨_,ht',w,z,hz,hn',he'⟩ := k
  have hv' := vector_coprime (show (1 : ℤ) < a.q by exact_mod_cast a.large) a.root hv hn
  have hz' := vector_coprime (show (1 : ℤ) < b.q by exact_mod_cast b.large) b.root hz hn'
  have hm : 0 < 24*(n : ℤ)+1-24*(x.2.1 : ℤ) := by omega
  have hq := same_den hm hv' hz' he he'
  rw [← hq] at hz hn' he'
  have hh := mul_left_cancel₀ hm.ne' (he.symm.trans he')
  exact ⟨quartic_inc.injective (ht.symm.trans ht'), hq, same_signed hv' hv hz (by omega) hh⟩

theorem two_of_roots {n : ℕ} (a b : Root n) (hd : ¬ MatchRoot a b) : Statement n := by
  obtain ⟨x,hx⟩ := a.witness
  obtain ⟨y,hy⟩ := b.witness
  have h : 1 < OMA.S_oeis_a270616.a n := by
    apply (Set.one_lt_ncard (finite_reps n)).mpr
    exact ⟨x,hx.1,y,hy.1,fun he => hd (matching (he ▸ hx) hy)⟩
  exact ⟨by omega,fun he => by omega⟩


lemma det_zero {q u v w z r : ℤ} (hq : 0 < q)
    (he : u^2+6*v^2 = q) (hf : w^2+6*z^2 = q)
    (h : q ∣ u-r*v) (k : q ∣ w-r*z) : v^2 = z^2 := by
  have hd : q ∣ u*z-w*v := by
    rw [show u*z-w*v = (u-r*v)*z-(w-r*z)*v by ring]
    exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left k _)
  have hs : 6*(u*z-w*v)^2 + (u*w+6*v*z)^2 = q^2 := by
    linear_combination (w^2+6*z^2)*he + q*hf
  obtain ⟨l,hl⟩ := hd
  have hl' : l = 0 := by
    by_contra hn
    have hl₁ : 1 ≤ l^2 := by nlinarith [sq_pos_of_ne_zero hn]
    rw [hl,mul_pow] at hs
    nlinarith [sq_pos_of_pos hq, sq_nonneg (u*w+6*v*z),mul_le_mul_of_nonneg_left hl₁ (sq_nonneg q)]
  rw [hl',mul_zero] at hl
  apply mul_left_cancel₀ hq.ne'
  linear_combination z^2*he - v^2*hf - (u*z+w*v)*hl

lemma single_link {n : ℕ} {a b : Root n} {x y : ℕ × ℕ × ℕ}
    (h : Link a x) (k : Link b y) (he : MatchRoot a b) : x = y := by
  obtain ⟨⟨_,_,_,hx⟩,ht,u,v,hv,hn,hp⟩ := h
  obtain ⟨⟨_,_,_,hy⟩,ht',w,z,hz,hn',hp'⟩ := k
  obtain ⟨hj,hq,hr⟩ := he
  rw [← hq] at hz hn' hp'
  have ht₂ := ht.trans ((congrArg quartic hj).trans ht'.symm)
  have h₀ : (0 : ℤ) < a.q := by have := a.large; omega
  have hsq : v^2 = z^2 := by
    rcases hr with h₁|h₁
    · apply det_zero h₀ hn hn' hv
      rw [show w-a.r*z = w-b.r*z-(a.r-b.r)*z by ring]
      exact dvd_sub hz (dvd_mul_of_dvd_left h₁ _)
    · rw [← neg_sq z]
      refine det_zero h₀ hn (w := w) (by rw [neg_sq]; exact hn') hv ?_
      rw [show w-a.r*(-z) = w-b.r*z+(a.r+b.r)*z by ring]
      exact dvd_add hz (dvd_mul_of_dvd_left h₁ _)
  rw [ht₂,hsq] at hp
  have := mul_right_cancel₀ h₀.ne' (hp.trans hp'.symm)
  exact Prod.ext (by omega) (Prod.ext ht₂ (by omega))

lemma of_primitive {q u v : ℤ} (he : u^2+6*v^2 = q) (h : IsCoprime u v) :
    ∃ r : ℤ, q ∣ r^2+6 ∧ q ∣ u-r*v := by
  have hc : IsCoprime q v := by
    rw [← he,show 6*v^2=6*v*v by ring]
    exact (show IsCoprime (u^2) v from h.pow_left).add_mul_right_left (6*v)
  obtain ⟨i,j,hij⟩ := hc
  refine ⟨u*j,⟨j^2+6*i*(1+j*v),?_⟩,⟨u*i,?_⟩⟩
  · linear_combination j^2*he - 6*(1+j*v)*hij
  · linear_combination -u*hij

lemma scale_out {x y : ℤ} (hy : y ≠ 0) :
    ∃ (d : ℕ) (u v : ℤ), 0 < d ∧ IsCoprime u v ∧ x = d*u ∧ y = d*v := by
  let d := x.gcd y
  have hd : 0 < d := Int.gcd_pos_of_ne_zero_right x hy
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left x y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right x y
  refine ⟨d,u,v,hd,Int.isCoprime_iff_gcd_eq_one.mpr ?_,hu,hv⟩
  have h : d = Int.gcd ((d : ℤ)*u) ((d : ℤ)*v) := congrArg₂ Int.gcd hu hv
  rw [Int.gcd_mul_left,Int.natAbs_natCast] at h
  exact Nat.eq_of_mul_eq_mul_left hd (by simpa using h.symm)

lemma residue_of_scale {d q : ℕ} (h : (d^2*q)%24 = 1) : q%24 = 1 := by
  have ha : d^2%24 = 1 := by
    have h₂ : d%2 ≠ 0 := by
      intro hh
      have hh' : (d^2*q)%2 = 1 := by omega
      rw [sq,Nat.mul_mod,Nat.mul_mod d,hh] at hh'
      simp at hh'
    have h₃ : d%3 ≠ 0 := by
      intro hh
      have hh' : (d^2*q)%3 = 1 := by omega
      rw [sq,Nat.mul_mod,Nat.mul_mod d,hh] at hh'
      simp at hh'
    rw [sq,Nat.mul_mod]
    have hlt : d%24 < 24 := by omega
    interval_cases he : d%24 <;> first | rfl | omega
  rw [Nat.mul_mod,ha,one_mul,Nat.mod_mod] at h
  exact h

lemma pent_disc (z : ℤ) : 24*pent z + 1 = (6*z-1)^2 := by
  have h : z*(3*z-1)%2 = 0 := by
    rw [Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one z with he|he
    · simp [he]
    · simp [show (3*z-1)%2 = 0 by omega]
  have he : 2*pent z = z*(3*z-1) := by unfold pent; omega
  linear_combination 12*he

lemma linked {n : ℕ} {x : ℕ × ℕ × ℕ} (hp : P n x.1 x.2.1 x.2.2) :
    ∃ a : Root n, Link a x := by
  obtain ⟨⟨i,hi,hs⟩,⟨j,hj⟩,⟨z,hz⟩,hsum⟩ := hp
  change x.2.1 = quartic j at hj
  change (x.2.2 : ℤ) = pent z at hz
  have h₁ : (i : ℤ)^2 + quartic j + x.2.2 = n := by
    rw [hs,hj] at hsum
    exact_mod_cast hsum
  have hn : 24*(n : ℤ)+1-24*quartic j = (6*z-1)^2+6*(2*i)^2 := by
    linear_combination -24*h₁ + 24*hz + pent_disc z
  obtain ⟨d,u,v,hd,hc,hu,hv⟩ := scale_out (x := 6*z-1) (show (2 : ℤ)*i ≠ 0 by omega)
  let q := (u^2+6*v^2).toNat
  have hq : u^2+6*v^2 = q := (Int.toNat_of_nonneg (by positivity)).symm
  have hv₀ : v ≠ 0 := by intro h; rw [h,mul_zero] at hv; omega
  have hq₁ : 1 < q := by
    have hh : 1 < (q : ℤ) := by nlinarith [sq_pos_of_ne_zero hv₀, sq_nonneg u]
    omega
  have he : 24*(n : ℤ)+1 = 24*quartic j + (d : ℤ)^2*q := by
    rw [hu,hv] at hn
    linear_combination hn + (d : ℤ)^2*hq
  have he' : 24*n+1 = 24*quartic j + d^2*q := by exact_mod_cast he
  obtain ⟨r,hr,hr'⟩ := of_primitive hq hc
  refine ⟨⟨j,q,r,hq₁,residue_of_scale (d := d) (by omega),hr,d,hd,he'⟩,
    ⟨⟨i,hi,hs⟩,⟨j,hj⟩,⟨z,hz⟩,hsum⟩,hj,u,v,hr',hq,?_⟩
  dsimp
  rw [hj,hs,Nat.cast_pow]
  linear_combination (q : ℤ)*(2*i+(d : ℤ)*v)*hv - v^2*he

theorem criterion (n : ℕ) : 1 < a n ↔ ∃ b c : Root n, ¬ MatchRoot b c := by
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,hne⟩ := (Set.one_lt_ncard (finite_reps n)).mp h
    obtain ⟨b,hb⟩ := linked (x := x) hx
    obtain ⟨c,hc⟩ := linked (x := y) hy
    exact ⟨b,c,fun he => hne (single_link hb hc he)⟩
  · rintro ⟨b,c,h⟩
    obtain ⟨x,hx⟩ := b.witness
    obtain ⟨y,hy⟩ := c.witness
    apply (Set.one_lt_ncard (finite_reps n)).mpr
    exact ⟨x,hx.1,y,hy.1,fun he => h (matching (he ▸ hx) hy)⟩


def HasRoot (m : ℕ) := ∃ r : ℤ, (m : ℤ) ∣ r^2+6

lemma coprime_cast {a b : ℕ} (h : a.Coprime b) : IsCoprime (a : ℤ) (b : ℤ) := by
  simpa [Int.isCoprime_iff_nat_coprime] using h

lemma lift_sq {m : ℕ} (hm : m.Coprime 24) (hr : HasRoot m) : HasRoot (m^2) := by
  have hc : IsCoprime (m : ℤ) 12 := by
    exact_mod_cast coprime_cast (hm.of_dvd_right (by decide : 12 ∣ 24))
  obtain ⟨a,b,hab⟩ := hc
  obtain ⟨r,t,ht⟩ := hr
  refine ⟨r*(1+b*(r^2+6)),?_⟩
  rw [Nat.cast_pow]
  have e : (r*(1+b*(r^2+6)))^2+6 =
      (r^2+6)*((1-12*b)+(r^2+6)*(2*b+b^2*r^2)) := by ring
  rw [e,ht,show 1-12*b = a*m by linarith]
  refine ⟨t*(a+t*(2*b+b^2*r^2)),?_⟩
  ring

lemma combine_roots {p k : ℕ} {u v : ℤ} (hc : p.Coprime k)
    (hu : (p : ℤ) ∣ u^2+6) (hv : (k : ℤ) ∣ v^2+6) :
    ∃ r : ℤ, ((p*k : ℕ) : ℤ) ∣ r^2+6 ∧ (p : ℤ) ∣ r-u ∧ (k : ℤ) ∣ r-v := by
  have hc' := coprime_cast hc
  obtain ⟨a,b,he⟩ := coprime_cast hc
  let r := u*(b*k)+v*(a*p)
  have hp : (p : ℤ) ∣ r-u := by
    refine ⟨a*(v-u),?_⟩
    dsimp [r]
    linear_combination u*he
  have hk : (k : ℤ) ∣ r-v := by
    refine ⟨b*(u-v),?_⟩
    dsimp [r]
    linear_combination v*he
  refine ⟨r,?_,hp,hk⟩
  rw [Nat.cast_mul]
  apply hc'.mul_dvd
  · rw [show r^2+6 = u^2+6+(r-u)*(r+u) by ring]
    exact dvd_add hu (dvd_mul_of_dvd_left hp _)
  · rw [show r^2+6 = v^2+6+(r-v)*(r+v) by ring]
    exact dvd_add hv (dvd_mul_of_dvd_left hk _)

lemma root_prime {p : ℕ} (hp : p.Prime) (h : jacobiSym (-6) p = 1) : HasRoot p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
  refine ⟨r.val,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr]
  norm_num

def Pass (m : ℕ) :=
  ∀ p : ℕ, p.Prime → p^2 ≤ m → p ∣ m → jacobiSym (-6) p = 1

lemma root_of_pass {m : ℕ} (hm : 0 < m) (hc : m.Coprime 24)
    (hj : jacobiSym (-6) m = 1) (hs : Pass m) : HasRoot m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h₁ : m = 1
    · subst m; exact ⟨0,by simp⟩
    by_cases h₂ : m.Prime
    · exact root_prime h₂ hj
    obtain ⟨p,hp,hsmall,k,hpk⟩ : ∃ p, Nat.Prime p ∧ p^2 ≤ m ∧ ∃ k, m = p*k :=
      ⟨m.minFac,Nat.minFac_prime h₁,Nat.minFac_sq_le_self hm h₂,Nat.minFac_dvd m⟩
    subst m
    have hk : 0 < k := Nat.pos_of_mul_pos_left hm
    have hi : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
    have hjp := hs p hp hsmall (dvd_mul_right p k)
    have hjk : jacobiSym (-6) k = 1 := by
      let : NeZero p := ⟨hp.ne_zero⟩
      let : NeZero k := ⟨hk.ne'⟩
      rwa [jacobiSym.mul_right,hjp,one_mul] at hj
    have hck := hc.of_dvd_left (dvd_mul_left k p)
    have hsk : Pass k := fun q hq hl hd =>
      hs q hq (hl.trans hi.le) (dvd_mul_of_dvd_right hd p)
    have hr := ih k hi hk hck hjk hsk
    by_cases hd : p ∣ k
    · obtain ⟨r,hr⟩ := lift_sq hck hr
      have hd' : p*k ∣ k^2 := by rw [sq]; exact mul_dvd_mul_right hd k
      exact ⟨r,dvd_trans (by exact_mod_cast hd' : ((p*k : ℕ) : ℤ) ∣ ((k^2 : ℕ) : ℤ)) hr⟩
    · obtain ⟨u,hu⟩ := root_prime hp hjp
      obtain ⟨v,hv⟩ := hr
      obtain ⟨r,hr,_⟩ := combine_roots (hp.coprime_iff_not_dvd.mpr hd) hu hv
      exact ⟨r,hr⟩
