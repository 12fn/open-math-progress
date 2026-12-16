import front

namespace A401895.Prefix

structure Interval where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving Repr, DecidableEq

/-- Find two adjacent Farey fractions strictly bracketing the closed interval
[(center-2)/scale, (center+2)/scale]. Each jump takes all available mediants
on the same side. The return value is checked by integer comparisons. -/
def bracket (center scale : ℤ) : ℕ → Interval → Interval
  | 0, e => e
  | steps+1, e =>
    let p := (e.a+e.c)*scale
    if p < (center-2)*(e.b+e.d) then
      let j := ((center-2)*e.b-e.a*scale-1)/(e.c*scale-(center-2)*e.d)
      bracket center scale steps ⟨e.a+j*e.c,e.b+j*e.d,e.c,e.d⟩
    else if (center+2)*(e.b+e.d) < p then
      let j := (e.c*scale-(center+2)*e.d-1)/((center+2)*e.b-e.a*scale)
      bracket center scale steps ⟨e.a,e.b,e.c+j*e.a,e.d+j*e.b⟩
    else e

def separated (center scale bound : ℤ) (e : Interval) : Bool :=
  decide (0 < e.b ∧ 0 < e.d ∧ e.c*e.b-e.a*e.d = 1 ∧
    e.a*scale < (center-2)*e.b ∧ (center+2)*e.d < e.c*scale ∧ bound ≤ e.b+e.d)

theorem denominator_bound {center scale bound num den : ℤ} {e : Interval}
    (check : separated center scale bound e = true)
    (pos : 0 < den) (scalePos : 0 < scale)
    (lo : (center-2)*den ≤ scale*num) (hi : scale*num ≤ (center+2)*den) :
    bound ≤ den := by
  obtain ⟨hb,hd,unimod,left,right,large⟩ := of_decide_eq_true check
  have l : e.a*den < e.b*num := by
    apply lt_of_mul_lt_mul_left (a := scale)
    · calc
        scale*(e.a*den) = (e.a*scale)*den := by ring
        _ < ((center-2)*e.b)*den := mul_lt_mul_of_pos_right left pos
        _ = ((center-2)*den)*e.b := by ring
        _ ≤ (scale*num)*e.b := mul_le_mul_of_nonneg_right lo hb.le
        _ = scale*(e.b*num) := by ring
    · exact scalePos.le
  have r : e.d*num < e.c*den := by
    apply lt_of_mul_lt_mul_left (a := scale)
    · calc
        scale*(e.d*num) = (scale*num)*e.d := by ring
        _ ≤ ((center+2)*den)*e.d := mul_le_mul_of_nonneg_right hi hd.le
        _ = ((center+2)*e.d)*den := by ring
        _ < (e.c*scale)*den := mul_lt_mul_of_pos_right right pos
        _ = scale*(e.c*den) := by ring
    · exact scalePos.le
  have l1 : 1 ≤ e.b*num-e.a*den := by omega
  have r1 : 1 ≤ e.c*den-e.d*num := by omega
  have l2 := mul_le_mul_of_nonneg_right l1 hd.le
  have r2 := mul_le_mul_of_nonneg_right r1 hb.le
  have det := congrArg (· * den) unimod
  nlinarith only [large,l2,r2,det]

/-- Leading and trailing digits simultaneously approximate the same rational
number when the denominator is a divisor of a neighboring power of ten. -/
theorem two_ends_ratio {q p x u z a b sign : ℤ}
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b)
    (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) :
    ∃ t : ℤ, (q*z+sign*u-2)*b ≤ q^2*t ∧ q^2*t ≤ (q*z+sign*u+2)*b := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp low
  refine ⟨a*p+b*v, ?_⟩
  have hs : -b ≤ sign*a ∧ sign*a ≤ b := by rcases sg with rfl | rfl <;> constructor <;> linarith
  have l0 := mul_le_mul_of_nonneg_left left hb.le
  have r0 := mul_lt_mul_of_pos_left right hb
  have l1 : -(2*b) ≤ q*a-u*b := by
    by_contra! neg
    have n := mul_lt_mul_of_pos_right neg (show 0 < p by omega)
    nlinarith only [n, hb, ratio,l0,hs.1,mul_le_mul_of_nonneg_left hp hb.le]
  have r1 : q*a-u*b ≤ 2*b := by
    by_contra! pos
    have n := mul_lt_mul_of_pos_right pos (show 0 < p by omega)
    nlinarith only [n,hb,ratio,r0,hs.2,mul_le_mul_of_nonneg_left hp hb.le]
  have he : q^2*(a*p+b*v)-(q*z+sign*u)*b = sign*(q*a-u*b) := by
    linear_combination -q*ratio - q*b*hv
  rcases sg with rfl | rfl <;> constructor <;> linarith only [he,l1,r1]


def pairChecks (q bound : ℤ) (u z : ℕ) : Bool :=
  ([1,-1] : List ℤ).all fun sign =>
    let center := q*z+sign*u
    separated center (q^2) bound (bracket center (q^2) 1200 ⟨0,1,1,1⟩)

def edgeChecks (q bound : ℤ) (p : Edge) : Bool :=
  pairChecks q bound p.u p.b && pairChecks q bound p.v p.a

theorem pairChecks_sound {q p x a b bound sign : ℤ} {u z : ℕ}
    (checked : pairChecks q bound u z = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b := by
  have mem : sign ∈ ([1,-1] : List ℤ) := by simpa using sg
  have proof := List.all_eq_true.mp checked sign mem
  obtain ⟨t,lo,hi⟩ := two_ends_ratio ppos ha hab hb sg low left right ratio
  exact denominator_bound proof hb (by positivity) lo hi

theorem denominator_from_edges {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    (check : (frontier j).all (edgeChecks (10^(j+1)) bound) = true)
    (x a b sign : ℤ)
    (orientation : x = (Nat.ofDigits 10 s : ℕ) ∨ x = (Nat.ofDigits 10 s.reverse : ℕ))
    (hb : 0 < b) (ha : 0 ≤ a) (sg : sign = 1 ∨ sign = -1)
    (ratio : b*x = a*(10^s.length-sign)) : bound ≤ b := by
  let k := j+1
  let f := edge s k
  let P : ℕ := 10^(s.length-k)
  let Q : ℕ := 10^k
  have Qpos : 0 < (Q : ℤ) := by dsimp [Q]; positivity
  have Ppos : 1 ≤ (P : ℤ) := by
    have h : 0 < P := by dsimp [P]; positivity
    omega
  have pwr : (Q : ℤ)*P = (10 : ℤ)^s.length := by
    dsimp [Q, P]
    push_cast
    rw [← pow_add, Nat.add_sub_of_le len]
  have xlt (w : List ℕ) (sz : w.length = s.length) (ok : ∀ d ∈ w, d < 10) :
      ((Nat.ofDigits 10 w : ℕ) : ℤ) < 10^s.length := by
    rw [← sz]
    exact_mod_cast Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) ok
  have small' : ∀ d ∈ s.reverse, d < 10 := fun d hd => small d (List.mem_reverse.mp hd)
  have xBound : x < 10^s.length := by
    rcases orientation with rfl | rfl
    · exact xlt _ rfl small
    · exact xlt _ List.length_reverse small'
  have lenpos : 0 < s.length := by omega
  have qp : 10 ≤ (10 : ℤ)^s.length := by
    simpa using pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 10) lenpos
  have hab : a ≤ b := by
    by_contra! h
    have bd : x ≤ 10^s.length-sign := by rcases sg with rfl | rfl <;> omega
    have positive : 0 < (10 : ℤ)^s.length-sign := by rcases sg with rfl | rfl <;> omega
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bd hb.le))
      ((mul_lt_mul_of_pos_right h positive).trans_eq ratio.symm)
  rw [← pwr] at ratio
  have seen := List.all_eq_true.mp check f (edge_mem small h7 h8 product j len)
  have both := Bool.and_eq_true_iff.mp seen
  obtain ⟨lo1,lb1,ub1⟩ := ends s small k len
  have ends' := ends s.reverse small' k (by simpa only [List.length_reverse] using len)
  simp only [List.reverse_reverse, List.length_reverse] at ends'
  obtain ⟨lo2,lb2,ub2⟩ := ends'
  have cv (a z : ℕ) (hz : a ≡ z [MOD Q]) : (a : ℤ) ≡ z [ZMOD (Q : ℤ)] :=
    Int.natCast_modEq_iff.mpr hz
  rcases orientation with rfl | rfl
  · apply pairChecks_sound both.2 Qpos Ppos ha hab hb sg (cv _ _ lo1) _ _ ratio
    · exact_mod_cast lb2
    · exact_mod_cast ub2
  · apply pairChecks_sound both.1 Qpos Ppos ha hab hb sg (cv _ _ lo2) _ _ ratio
    · exact_mod_cast lb1
    · exact_mod_cast ub1

end A401895.Prefix
