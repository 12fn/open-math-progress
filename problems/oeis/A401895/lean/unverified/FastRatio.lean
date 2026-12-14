import Ratio
namespace A401895.Prefix
structure Four where
  a : Interval
  b : Interval
  c : Interval
  d : Interval

def testFour (q M : ℤ) (p : Edge) (w : Four) : Bool :=
  decide (separated (q*p.b+p.u) (q^2) M w.a = true ∧
          separated (q*p.b-p.u) (q^2) M w.b = true ∧
          separated (q*p.a+p.v) (q^2) M w.c = true ∧
          separated (q*p.a-p.v) (q^2) M w.d = true)
def testFourList (q M : ℤ) : List Edge → List Four → Bool
  | [],[] => true
  | p::t,w::s => testFour q M p w && testFourList q M t s
  | _,_ => false

theorem testFour_mem {q M : ℤ} {es : List Edge} {ws : List Four}
    (h : testFourList q M es ws = true) {p : Edge} (hp : p ∈ es) : ∃ w, testFour q M p w = true := by
  induction es generalizing ws with
  | nil => simp at hp
  | cons e t ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨w,ht⟩
      · exact ih hs hp

theorem single_witness {q p x a b bound sign : ℤ} {u z : ℕ} {s t : Interval}
    (plus : separated (q*z+u) (q^2) bound s = true)
    (minus : separated (q*z-u) (q^2) bound t = true)
    (qpos : 0 < q) (ppos : 1 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (sg : sign = 1 ∨ sign = -1)
    (low : x ≡ z [ZMOD q]) (left : u*p ≤ x) (right : x < (u+1)*p)
    (ratio : b*x = a*(q*p-sign)) : bound ≤ b := by
  obtain ⟨k,lo,hi⟩ := two_ends_ratio ppos ha hab hb sg low left right ratio
  rcases sg with rfl | rfl
  · simp only [one_mul] at lo hi
    exact denominator_bound plus hb (by positivity) lo hi
  · simp only [neg_one_mul,←sub_eq_add_neg] at lo hi
    exact denominator_bound minus hb (by positivity) lo hi
theorem denominator_from_witnesses {s : List ℕ} (small : ∀ d ∈ s, d < 10)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (product : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 = 2*10^(2*s.length))
    {j : ℕ} (len : j+1 ≤ s.length) {bound : ℤ}
    {ws : List Four} (check : testFourList (10^(j+1)) bound (frontier j) ws = true)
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
  obtain ⟨w,seen⟩ := testFour_mem check (edge_mem small h7 h8 product j len)
  obtain ⟨one,two,three,four⟩ := of_decide_eq_true seen
  obtain ⟨lo1,lb1,ub1⟩ := ends s small k len
  have ends' := ends s.reverse small' k (by simpa only [List.length_reverse] using len)
  simp only [List.reverse_reverse, List.length_reverse] at ends'
  obtain ⟨lo2,lb2,ub2⟩ := ends'
  have cv (a z : ℕ) (hz : a ≡ z [MOD Q]) : (a : ℤ) ≡ z [ZMOD (Q : ℤ)] :=
    Int.natCast_modEq_iff.mpr hz
  rcases orientation with rfl | rfl
  · apply single_witness three four Qpos Ppos ha hab hb sg (cv _ _ lo1) _ _ ratio
    · exact_mod_cast lb2
    · exact_mod_cast ub2
  · apply single_witness one two Qpos Ppos ha hab hb sg (cv _ _ lo2) _ _ ratio
    · exact_mod_cast lb1
    · exact_mod_cast ub1

end A401895.Prefix
