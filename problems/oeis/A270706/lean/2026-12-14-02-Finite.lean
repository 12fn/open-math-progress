import Pairs
namespace A270706
def triMask : ℕ → ℕ
  | 0 => 0
  | n+1 => triMask n ||| (1 <<< (n*(n+1)/2))
abbrev Masks := ℕ × ℕ
def joinM (a b : Masks) : Masks :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))
def moveM (a : Masks) (d : ℕ) : Masks := (a.1 <<< d, a.2 <<< d)
def squareM (a : ℕ) : ℕ → Masks
  | 0 => (0,0)
  | n+1 => joinM (squareM a n) (a <<< ((n+1)^2),0)
def quarticM (a : Masks) : ℕ → Masks
  | 0 => (0,0)
  | n+1 => joinM (quarticM a n)
      (joinM (moveM a ((n+1)^3*n/2)) (moveM a ((n+1)^3*(n+2)/2)))
def singles : ℕ := (1 <<< 1) ||| (1 <<< 3) ||| (1 <<< 90) ||| (1 <<< 438) ||| (1 <<< 480) ||| (1 <<< 7108)
def testMask (a : Masks) (N : ℕ) := ((1 ||| a.2 ||| (a.1 &&& singles)) &&& ((1 <<< N)-1)) == ((1 <<< N)-1)

open OMA.S_oeis_a270706

def Cert {α : Type} (a : Masks) (P : ℕ → α → Prop) : Prop :=
  ∀ n, (a.1.testBit n → ∃ t, P n t) ∧ (a.2.testBit n → ∃ t u, P n t ∧ P n u ∧ t ≠ u)

lemma cert_empty {α : Type} (P : ℕ → α → Prop) : Cert (0,0) P := by simp [Cert]

lemma cert_join {α : Type} {a b : Masks} {P Q R : ℕ → α → Prop}
    (h : Cert a P) (g : Cert b Q)
    (h1 : ∀ n t, P n t → R n t) (h2 : ∀ n t, Q n t → R n t)
    (hd : ∀ n t, P n t → Q n t → False) : Cert (joinM a b) R := by
  intro n
  simp only [joinM,Nat.testBit_lor,Nat.testBit_land,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (hp|hq)
    · obtain ⟨t,ht⟩ := (h n).1 hp
      exact ⟨t,h1 n t ht⟩
    · obtain ⟨t,ht⟩ := (g n).1 hq
      exact ⟨t,h2 n t ht⟩
  · rintro ((hp|hq)|⟨hp,hq⟩)
    · obtain ⟨t,u,ht,hu,he⟩ := (h n).2 hp
      exact ⟨t,u,h1 n t ht,h1 n u hu,he⟩
    · obtain ⟨t,u,ht,hu,he⟩ := (g n).2 hq
      exact ⟨t,u,h2 n t ht,h2 n u hu,he⟩
    · obtain ⟨t,ht⟩ := (h n).1 hp
      obtain ⟨u,hu⟩ := (g n).1 hq
      exact ⟨t,u,h1 n t ht,h2 n u hu,fun e => hd n u (e ▸ ht) hu⟩

lemma cert_move {α β : Type} {a : Masks} {P : ℕ → α → Prop} {Q : ℕ → β → Prop}
    {d : ℕ} (h : Cert a P) (f : α → β) (hf : Function.Injective f)
    (hh : ∀ n t, P n t → Q (n+d) (f t)) : Cert (moveM a d) Q := by
  intro n
  simp only [moveM,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hb⟩
    obtain ⟨t,ht⟩ := (h _).1 hb
    exact ⟨_,by simpa [Nat.sub_add_cancel hn] using hh _ t ht⟩
  · rintro ⟨hn,hb⟩
    obtain ⟨t,u,ht,hu,he⟩ := (h _).2 hb
    exact ⟨f t,f u,by simpa [Nat.sub_add_cancel hn] using hh _ t ht,
      by simpa [Nat.sub_add_cancel hn] using hh _ u hu,hf.ne he⟩


lemma unit_bit {n d : ℕ} : (1 <<< d : ℕ).testBit n = true ↔ d = n := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq]

lemma cert_tri (Z : ℕ) : Cert (triMask Z,0)
    (fun (n z : ℕ) => triangular z = (n:ℤ)) := by
  induction Z with
  | zero => exact cert_empty _
  | succ Z ih =>
    intro n
    simp only [triMask,Nat.testBit_lor,Bool.or_eq_true,unit_bit,Nat.zero_testBit,
      Bool.false_eq_true,false_implies,and_true]
    rintro (ht|ht)
    · exact (ih n).1 ht
    · exact ⟨Z,by rw [←ht,triangular,Int.natCast_ediv]; push_cast; ring⟩

def baseSol (Y n : ℕ) (t : ℕ × ℕ) :=
  0 < t.1 ∧ t.1 ≤ Y ∧ (t.1:ℤ)^2+triangular t.2 = (n:ℤ)

lemma cert_square (Z Y : ℕ) : Cert (squareM (triMask Z) Y) (baseSol Y) := by
  induction Y with
  | zero => exact cert_empty _
  | succ Y ih =>
    let Q := fun (n : ℕ) (t : ℕ × ℕ) =>
      t.1 = Y+1 ∧ (t.1:ℤ)^2+triangular t.2 = (n:ℤ)
    have hq : Cert (moveM (triMask Z,0) ((Y+1)^2)) Q := by
      refine cert_move (cert_tri Z) (Prod.mk (Y+1)) (by intro a b e; simpa using e) ?_
      intro n z hz
      refine ⟨rfl,?_⟩
      dsimp
      rw [hz]
      ring
    simp only [moveM,Nat.zero_shiftLeft] at hq
    rw [squareM]
    refine cert_join ih hq ?_ ?_ ?_
    · rintro n t ⟨h1,h2,h3⟩
      exact ⟨h1,by omega,h3⟩
    · rintro n t ⟨h1,h2⟩
      exact ⟨by omega,by omega,h2⟩
    · rintro n t ⟨_,h1,_⟩ ⟨h2,_⟩; omega


abbrev Triple := ℤ × ℤ × ℤ

def withX (x : ℤ) (n : ℕ) (t : Triple) := t.1 = x ∧ Represents n t

lemma cert_withX {x : ℤ} {d : ℕ} (hx : x ≠ 0) (hd : x^2*triangular x = d) (Z Y : ℕ) :
    Cert (moveM (squareM (triMask Z) Y) d) (withX x) := by
  refine cert_move (cert_square Z Y) (fun t => (x,(t.1:ℤ),(t.2:ℤ))) ?_ ?_
  · rintro ⟨a,b⟩ ⟨c,d⟩ h; simpa using h
  · rintro n t ⟨h,_,e⟩
    refine ⟨rfl,hx,by dsimp; omega,Int.natCast_nonneg _,?_⟩
    dsimp
    rw [hd]
    linarith

lemma quartic_pos (k : ℕ) :
    ((k:ℤ)+1)^2*triangular (k+1) = (((k+1)^3*(k+2)/2:ℕ):ℤ) := by
  rw [Int.natCast_ediv]
  push_cast
  symm
  apply Int.ediv_eq_of_eq_mul_left (by decide : (2:ℤ) ≠ 0)
  linear_combination -((k:ℤ)+1)^2 * double_T (k+1)

lemma quartic_neg (k : ℕ) :
    (-((k:ℤ)+1))^2*triangular (-(k+1)) = (((k+1)^3*k/2:ℕ):ℤ) := by
  rw [Int.natCast_ediv]
  push_cast
  symm
  apply Int.ediv_eq_of_eq_mul_left (by decide : (2:ℤ) ≠ 0)
  linear_combination -((k:ℤ)+1)^2 * double_T (-(k+1))

def boundedSol (X n : ℕ) (t : Triple) := |t.1| ≤ X ∧ Represents n t

lemma cert_quartic (X Y Z : ℕ) :
    Cert (quarticM (squareM (triMask Z) Y) X) (boundedSol X) := by
  induction X with
  | zero => exact cert_empty _
  | succ X ih =>
    have hx : (X:ℤ)+1 ≠ 0 := by omega
    have h : Cert (joinM (moveM (squareM (triMask Z) Y) ((X+1)^3*X/2))
        (moveM (squareM (triMask Z) Y) ((X+1)^3*(X+2)/2)))
        (fun n (t : Triple) => |t.1| = (X:ℤ)+1 ∧ Represents n t) := by
      refine cert_join (cert_withX (neg_ne_zero.mpr hx) (quartic_neg X) Z Y)
        (cert_withX hx (quartic_pos X) Z Y) ?_ ?_ ?_
      · rintro _ _ ⟨h1,h2⟩; exact ⟨by rw [h1,abs_neg,abs_of_pos (by omega)],h2⟩
      · rintro _ _ ⟨h1,h2⟩; exact ⟨by rw [h1,abs_of_pos (by omega)],h2⟩
      · rintro _ _ ⟨h1,_⟩ ⟨h2,_⟩; omega
    rw [quarticM]
    refine cert_join ih h ?_ ?_ ?_
    · rintro _ _ ⟨h1,h2⟩; exact ⟨by omega,h2⟩
    · rintro _ _ ⟨h1,h2⟩; exact ⟨by omega,h2⟩
    · rintro _ _ ⟨h1,_⟩ ⟨h2,_⟩; omega


def Allowed (n : ℕ) : Prop :=
  n = 1 ∨ n = 3 ∨ n = 90 ∨ n = 438 ∨ n = 480 ∨ n = 7108

def Good (n : ℕ) : Prop :=
  (∃ t, Represents n t) ∧ ((∃! t, Represents n t) → Allowed n)

lemma mask_good {a : Masks} {X N : ℕ}
    (h : Cert a (boundedSol X)) (he : testMask a N = true) {n : ℕ} (hn : 0 < n) (hl : n < N) :
    Good n := by
  unfold testMask at he
  have hh := congrArg (fun m : ℕ => m.testBit n) (eq_of_beq he)
  have h1 : (1:ℕ).testBit n = false := by
    simpa [Nat.testBit_two_pow] using
      (show (2^0:ℕ).testBit n = false by rw [Nat.testBit_two_pow]; simp [hn.ne])
  rw [Nat.shiftLeft_eq,one_mul] at hh
  simp only [Nat.testBit_land,Nat.testBit_lor,Nat.testBit_two_pow_sub_one,
    decide_eq_true hl,h1,Bool.false_or,Bool.and_true,Bool.or_eq_true,Bool.and_eq_true] at hh
  rcases hh with hb|⟨ha,hs⟩
  · obtain ⟨t,u,ht,hu,hne⟩ := (h n).2 hb
    exact ⟨⟨t,ht.2⟩,fun he => False.elim (hne (he.unique ht.2 hu.2))⟩
  · obtain ⟨t,ht⟩ := (h n).1 ha
    refine ⟨⟨t,ht.2⟩,fun _ => ?_⟩
    simp only [singles,Nat.testBit_lor,Bool.or_eq_true,unit_bit] at hs
    unfold Allowed
    omega


set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma bit_verification :
    testMask (quarticM (squareM (triMask 2049) 1449) 35) 2097152 = true := by
  decide +kernel

theorem finite_result {n : ℕ} (hn : 0 < n) (hl : n < 2097152) : Good n :=
  mask_good (cert_quartic 35 1449 2049) bit_verification hn hl

end A270706

#print axioms A270706.finite_result
