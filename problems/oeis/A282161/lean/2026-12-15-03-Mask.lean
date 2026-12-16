import AP

namespace A282161.Check
open OMA.S_oeis_a282161

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a282161.R1.H1.lean (shifted positive squares)
abbrev Mask := ℕ × ℕ

def combine (a b : Mask) : Mask :=
  (a.1 ||| b.1, a.2 ||| b.2 ||| (a.1 &&& b.1))

def Sound (a : Mask) (P : Quad → Prop) : Prop :=
  ∀ n : ℕ, (a.1.testBit n = true → ∃ v ∈ reps n, P v) ∧
    (a.2.testBit n = true → 1 < OMA.S_oeis_a282161.a n)

lemma combine_sound {a b : Mask} {A B C : Quad → Prop}
    (ha : Sound a A) (hb : Sound b B)
    (hA : ∀ v, A v → C v) (hB : ∀ v, B v → C v) (hd : ∀ v, A v → B v → False) :
    Sound (combine a b) C := by
  intro n
  simp only [combine,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (h|h)
    · obtain ⟨v,hv,hvv⟩ := (ha n).1 h
      exact ⟨v,hv,hA _ hvv⟩
    · obtain ⟨v,hv,hvv⟩ := (hb n).1 h
      exact ⟨v,hv,hB _ hvv⟩
  · rintro ((h|h)|⟨h,h'⟩)
    · exact (ha n).2 h
    · exact (hb n).2 h
    obtain ⟨v,hv,hvv⟩ := (ha n).1 h
    obtain ⟨w,hw,hww⟩ := (hb n).1 h'
    exact (Set.one_lt_ncard (finite_reps _)).mpr
      ⟨v,hv,w,hw,by rintro rfl; exact hd _ hvv hww⟩

def sqMask : ℕ → ℕ
  | 0 => 0
  | w+1 => (1 <<< (w+1)^2) ||| sqMask w

lemma sqBit {w n : ℕ} (h : (sqMask w).testBit n = true) :
    ∃ j : ℕ, 0 < j ∧ j^2=n := by
  induction w with
  | zero => simp [sqMask] at h
  | succ w ih =>
    simp only [sqMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_one_eq_true_iff_self_eq_zero] at h
      exact ⟨w+1,by omega,by omega⟩
    exact ih h

abbrev Line := ℕ × ℕ × ℕ × ℕ × ℕ

def key (v : Quad) := (v.1,(v.2.1:ℤ)-2*v.2.2.1)

def tag (l : Line) := (l.1*l.1,(l.2.1:ℤ)-2*l.2.2.1)

def ok (l : Line) : Bool :=
  decide ((12*((l.1*l.1:ℕ):ℤ))^2 + (5*(l.2.1:ℤ)-10*l.2.2.1)^2 = (l.2.2.2.1:ℤ)^2)

def onePoint (w : ℕ) (l : Line) (i : ℕ) : Mask :=
  (sqMask w <<< (l.1^4+(l.2.1+2*i)^2+(l.2.2.1+i)^2),0)

lemma point_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (onePoint w l i) (fun v => key v = tag l ∧ v.2.2.1 = l.2.2.1+i) := by
  obtain ⟨t,y,z,q,b⟩ := l
  have hq : (12*((t*t:ℕ):ℤ))^2 + (5*(y:ℤ)-10*z)^2=(q:ℤ)^2 := of_decide_eq_true hl
  intro n
  simp only [onePoint,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨?_,by simp⟩
  rintro ⟨hle,h⟩
  obtain ⟨j,hj,he⟩ := sqBit h
  refine ⟨(t*t,y+2*i,z+i,j),?_,?_,rfl⟩
  · change P n (t*t) (y+2*i) (z+i) j
    refine ⟨hj,⟨t,rfl⟩,⟨q,?_⟩,?_⟩
    · push_cast at hq ⊢
      linear_combination hq
    · rw [show (t*t)^2=t^4 by ring]
      omega
  · simp only [key, tag, Prod.mk.injEq]
    exact ⟨trivial, by omega⟩

def lineMask (w : ℕ) (l : Line) : ℕ → Mask
  | 0 => (0,0)
  | i+1 => combine (onePoint w l i) (lineMask w l i)

lemma line_sound {l : Line} (hl : ok l = true) (w i : ℕ) :
    Sound (lineMask w l i) (fun v => key v = tag l ∧ v.2.2.1 < l.2.2.1+i) := by
  induction i with
  | zero => intro n; simp [lineMask]
  | succ i ih =>
    apply combine_sound (point_sound hl w i) ih
    · exact fun v h => ⟨h.1,by omega⟩
    · exact fun v h => ⟨h.1,by omega⟩
    · intro v a b; omega

def cover (w : ℕ) : List Line → Mask
  | [] => (0,0)
  | l::ls => combine (lineMask w l l.2.2.2.2) (cover w ls)

lemma cover_sound (w : ℕ) {ls : List Line} (ho : ls.all ok = true)
    (hd : (ls.map tag).Nodup) : Sound (cover w ls) (fun v => key v ∈ ls.map tag) := by
  induction ls with
  | nil => intro n; simp [cover]
  | cons l ls ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ho
    simp only [List.map_cons,List.nodup_cons] at hd
    apply combine_sound (line_sound ho.1 w l.2.2.2.2) (ih ho.2 hd.2)
    · exact fun v h => List.mem_cons.mpr (.inl h.1)
    · exact fun v h => List.mem_cons.mpr (.inr h)
    · exact fun v a b => hd.1 (a.1 ▸ b)

def need : ℕ → ℕ
  | 0 => 0x90808080
  | b+1 => need b ||| (need b <<< (32*2^b))

lemma need_bit (b n : ℕ) (hn : n < 32*2^b) (hh : Hard n) :
    (need b).testBit n = true := by
  induction b generalizing n with
  | zero =>
    have h : n=7 ∨ n=15 ∨ n=23 ∨ n=28 ∨ n=31 := by unfold Hard at hh; omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ b ih =>
    rw [pow_succ] at hn
    simp only [need,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : n < 32*2^b
    · exact .inl (ih n h hh)
    · exact .inr ⟨by omega,ih _ (by omega) (by unfold Hard at *; omega)⟩

def exempt : List ℕ → ℕ
  | [] => 0
  | m::ms => (1 <<< m) ||| exempt ms

lemma exempt_mem {ls : List ℕ} {n : ℕ} (h : (exempt ls).testBit n = true) : n ∈ ls := by
  induction ls with
  | nil => simp [exempt] at h
  | cons m ls ih =>
    simp only [exempt,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with h|h
    · exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons.mpr (.inr (ih h))

def exceptions : List ℕ := [23,28,79,119,191,223,263,463,703,860,1052]

def Verified (b w : ℕ) (ls : List Line) : Prop :=
  ls.all ok = true ∧ (ls.map tag).Nodup ∧
    ((cover w ls).2 ||| exempt exceptions) &&& need b = need b

lemma verified_sound {b w : ℕ} {ls : List Line} (hc : Verified b w ls) (n : ℕ)
    (hn : n < 32*2^b) (hh : Hard n) (hs : n ∉ seeds) : 1 < a n := by
  obtain ⟨ho,hd,he⟩ := hc
  have h := congrArg (fun x => Nat.testBit x n) he
  simp only [Nat.testBit_and,Nat.testBit_or,need_bit b n hn hh,Bool.and_true,
    Bool.or_eq_true] at h
  rcases h with h | h
  · exact (cover_sound w ho hd n).2 h
  · have := exempt_mem h
    exact (hs (by simp [seeds]; right; simpa [exceptions] using this)).elim

end A282161.Check
