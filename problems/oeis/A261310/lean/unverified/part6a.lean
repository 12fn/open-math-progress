open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def hQuot (i : ℕ) := H i / g i
def hSlack (i j : ℕ) := H j - (H i+g i)
def xInc (i j : ℕ) := X j-X i

theorem inc_eq (i j : ℕ) : xInc i j = 10*(j-i) := by unfold xInc X;omega

theorem hQuot_eq (i : ℕ) : H i = hQuot i * g i :=
  (Nat.div_mul_cancel (Nat.dvd_sub (size_X i) (Nat.gcd_dvd_left _ _))).symm

theorem inc_pos (hij : i < j) : 0 < xInc i j := by rw [inc_eq];omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem hQuot_pos (hi : b < i) (hn : i ≤ n) : 0 < hQuot i := by
  have he := hQuot_eq i
  have hh := (h.size hi hn).1
  by_contra! hv
  rw [Nat.eq_zero_of_le_zero hv,zero_mul,H] at he
  omega

theorem hQuot_denom (hi : b < i) (hn : i < n) :
    hQuot i + (postNum i+1) = denom i := by
  apply Nat.eq_of_mul_eq_mul_right (g_positive i)
  rw [add_mul,←hQuot_eq,←h.pre_eq hi hn,←denom_eq,H]
  exact Nat.sub_add_cancel (h.size hi hn.le).1.le

theorem slack_eq (hi : b < i) (hij : i < j) (hn : j ≤ n) :
    hSlack i j+1 = 11*(j-i) + drift (i+1) j := by
  have h1 := h.advance hi (hij.trans_le hn)
  have h2 := (h.size hi (hij.trans_le hn).le).1
  have h3 := (h.size (hi.trans hij) hn).1
  have hu := h.shift_candidate (by omega : b < i+1) hij hn
  unfold C at hu
  unfold hSlack H X at *
  omega

theorem gap_slack (hi : b < i) (hij : i < j) (hn : j ≤ n) :
    xInc i j ≤ hSlack i j := by
  have := h.slack_eq hi hij hn
  rw [inc_eq]
  omega

theorem hQuot_step (hi : b < i) (hij : i < j) (hn : j ≤ n) :
    (hQuot i+1)*g i+hSlack i j=hQuot j*g j := by
  have hh := h.gap_slack hi hij hn
  have := inc_pos hij
  rw [Nat.succ_mul,←hQuot_eq,←hQuot_eq]
  unfold hSlack at *
  omega

theorem det_hQuot (hi : b < i) (hij : i < j) (hn : j < n) :
    detGap i j + (hQuot i+1)*denom j = denom i*hQuot j := by
  have hp := (h.gap_equations hi.le hij hn).1
  have h₁ := h.hQuot_denom hi (hij.trans hn)
  have h₂ := h.hQuot_denom (hi.trans hij) hn
  unfold detGap at hp ⊢
  have ht := Nat.sub_add_cancel (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hp))
  linarith only [ht,congrArg (· * denom j) h₁,congrArg (denom i * ·) h₂]


theorem det_slack (hi : b < i) (hij : i < j) (hn : j < n) :
    detGap i j * g i + hQuot j * xInc i j = denom j * hSlack i j ∧
    detGap i j * g j + (hQuot i+1) * xInc i j = denom i * hSlack i j := by
  have hx : denom i*g i + xInc i j = denom j*g j := by
    rw [←denom_eq,←denom_eq];unfold xInc X;omega
  have hr := h.det_hQuot hi hij hn
  have hs := h.hQuot_step hi hij hn.le
  constructor
  · linarith only [congrArg (· * g i) hr,congrArg (hQuot j * ·) hx,congrArg (denom j * ·) hs]
  · linarith only [congrArg (· * g j) hr,congrArg ((hQuot i+1) * ·) hx,congrArg (denom i * ·) hs]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Passage
variable {f p m D : ℕ}
theorem eliminate {a c : ℕ} (h₁ : u*a+s=v*p) (h₂ : w*c=(v+1)*p+t)
    (h₃ : d*a+v*e=m*s) (h₄ : D*c+(v+1)*f=m*t) :
    v*w*t*d*p + u*w*v*e*t =
      (v+1)*u*s*D*p + u*w*(v+1)*f*s + s*t*(w*d+u*D) := by
  linarith only [congrArg (· * (w*t*d)) h₁,congrArg (· * (u*s*D)) h₂,
    congrArg (· * (u*w*t)) h₃,congrArg (· * (u*w*s)) h₄]

theorem coarse {A B x y : ℕ} (hl : A*p+x=B*p+y) (hy : x < y) : p+x ≤ y := by
  have hh : B < A := by
    by_contra! ha
    have := Nat.mul_le_mul_right p ha
    omega
  have ht := Nat.mul_le_mul_right p hh
  rw [Nat.succ_mul] at ht
  omega

theorem estimate
    (hh : v*w*t*d*p + u*w*v*e*t =
      (v+1)*u*s*D*p + u*w*(v+1)*f*s + s*t*(w*d+u*D))
    (hu : 0 < u) (hd : 0 < D) (hs : 0 < s) (ht : 0 < t)
    (hc : v*e*t ≤ (v+1)*f*s) :
    p + u*w*v*e*t ≤ u*w*(v+1)*f*s + s*t*(w*d+u*D) := by
  apply coarse (A:=v*w*t*d) (B:=(v+1)*u*s*D)
  · rwa [←add_assoc]
  · have hv : 0 < s*t*(w*d+u*D) := by positivity
    linarith only [hv,Nat.mul_le_mul_left (u*w) hc]

theorem clock_sign {α β : ℕ} (ha : s+1 = 11*α) (hb : t+1 = 11*β)
    (hc : β ≤ α ∨ v ≤ s) : v*(10*α)*t ≤ (v+1)*(10*β)*s := by
  have hh : α*t+α=β*s+β := by
    linarith only [congrArg (· * β) ha,congrArg (α * ·) hb]
  rcases hc with hc|hc
  · linarith only [Nat.mul_le_mul_left v (show α*t ≤ β*s by omega),Nat.zero_le (β*s)]
  · linarith only [Nat.mul_le_mul_right β hc,congrArg (v * ·) hh,Nat.zero_le (v*α)]

end Passage
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k : ℕ}

def turnSign (i j k : ℕ) :=
  hQuot j*xInc i j*hSlack j k ≤ (hQuot j+1)*xInc j k*hSlack i j

def turnLeft (i j k : ℕ) :=
  (hQuot i+1)*hQuot k*hQuot j*xInc i j*hSlack j k
def turnRight (i j k : ℕ) :=
  (hQuot i+1)*hQuot k*(hQuot j+1)*xInc j k*hSlack i j +
    hSlack i j*hSlack j k*(hQuot k*detGap i j+(hQuot i+1)*detGap j k)

namespace Cycle
variable (h : Cycle b n)
include h

theorem third_order (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n) :
    hQuot j*hQuot k*hSlack j k*detGap i j*g j + turnLeft i j k =
      (hQuot j+1)*(hQuot i+1)*hSlack i j*detGap j k*g j + turnRight i j k := by
  have hj := hi.trans hij
  have h1 := h.hQuot_step hi hij (hjk.trans hn).le
  have h2 := h.hQuot_step hj hjk hn.le
  have h3 := (h.det_slack hi hij (hjk.trans hn)).1
  have h4 := (h.det_slack hj hjk hn).2
  unfold turnLeft turnRight
  rw [←add_assoc]
  exact Passage.eliminate h1 h2.symm h3 h4

theorem turn_congruence (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n) :
    turnLeft i j k ≡ turnRight i j k [MOD g j] := by
  have hu := congrArg (· % g j) (h.third_order hi hij hjk hn)
  unfold Nat.ModEq
  simpa only [Nat.mul_add_mod_self_right] using hu

theorem turn_bound (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hs : turnSign i j k) : g j + turnLeft i j k ≤ turnRight i j k := by
  have hu := h.third_order hi hij hjk hn
  unfold turnLeft turnRight at *
  rw [←add_assoc] at hu
  exact Passage.estimate hu (Nat.succ_pos _) (h.gap_equations (hi.trans hij).le hjk hn).1
    ((inc_pos hij).trans_le (h.gap_slack hi hij (hjk.trans hn).le))
    ((inc_pos hjk).trans_le (h.gap_slack (hi.trans hij) hjk hn.le)) hs

theorem neighbor_slack (hi : b < i) (hj : j ∈ events b n) (hp : prevJump b n j=i) :
    hSlack i j+1=11*(j-i) := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have ht : prevJump b n j < j := (previousAt_bound (events b n) hb).2
  rw [hp] at ht
  have hu := (h.previous_candidate hb hn.le).2
  rw [hp] at hu
  have := h.shift_candidate (by omega : b < i+1) ht hn.le
  rw [h.slack_eq hi ht hn.le]
  omega

theorem neighbor_sign (hi : b < i) (hw : Nearest b n i j k)
    (hh : k-j ≤ j-i ∨ hQuot j ≤ hSlack i j) : turnSign i j k := by
  have hv := h.neighbor_slack hi hw.mid hw.first
  have ht := h.neighbor_slack (mem_events.mp hw.mid).1.1 hw.last hw.later
  unfold turnSign
  rw [inc_eq,inc_eq]
  exact Passage.clock_sign hv ht hh
end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k U S G : ℕ}

namespace Passage
theorem term_bound {x y : ℕ} (hu : u ≤ U) (hv : v ≤ U) (hw : w ≤ U)
    (hx : x ≤ S) (hy : y ≤ S) : u*v*w*x*y ≤ U^3*S^2 := by
  rw [pow_succ,sq,sq,←mul_assoc _ S S]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw) hx) hy

theorem tail_bound {D : ℕ} (hu : u ≤ U) (hw : w ≤ U) (hs : s ≤ S) (ht : t ≤ S) :
    s*t*(w*d+u*D) ≤ S^2*U*(d+D) := by
  rw [mul_assoc (S^2),mul_add U,sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul hs ht)
    (Nat.add_le_add (Nat.mul_le_mul_right _ hw) (Nat.mul_le_mul_right _ hu))

theorem factor_bound {p m a : ℕ} (hp : G ≤ p) (ha : G ≤ a) (hs : s ≤ S)
    (hh : d*a ≤ m*s) : G^2*d ≤ m*p*S := by
  calc
    _ = d*G*G := by ring
    _ ≤ d*a*p := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hp
    _ ≤ m*S*p := Nat.mul_le_mul_right _ (hh.trans (Nat.mul_le_mul_left _ hs))
    _ = _ := mul_right_comm _ _ _

end Passage

namespace Cycle
variable (h : Cycle b n)
include h

theorem turn_diff (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hneq : turnLeft i j k ≠ turnRight i j k)
    (hu : hQuot i+1 ≤ U) (hv : hQuot j+1 ≤ U) (hw : hQuot k ≤ U)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S) :
    g j ≤ U^3*S^2+S^2*U*(detGap i j+detGap j k) := by
  have hx := h.third_order hi hij hjk hn
  rcases lt_or_gt_of_ne hneq with hh|hh
  · have hh' := Passage.coarse hx hh
    apply (Nat.le_of_add_right_le hh').trans
    exact Nat.add_le_add (Passage.term_bound hu hw hv
      ((h.gap_slack (hi.trans hij) hjk hn.le).trans ht) hs)
      (Passage.tail_bound hu hw hs ht)
  have hh' := Passage.coarse hx.symm hh
  apply (Nat.le_of_add_right_le hh').trans
  apply le_add_right
  exact Passage.term_bound hu hw (by omega) ((h.gap_slack hi hij (hjk.trans hn).le).trans hs) ht

theorem turn_scaled (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S) :
    G^2*(detGap i j+detGap j k) ≤ 2*X j*S := by
  have h₁ := Passage.factor_bound hm hl hs
    (Nat.le_of_add_right_le (h.det_slack hi hij (hjk.trans hn)).1.le)
  have h₂ := Passage.factor_bound hm hr ht
    (Nat.le_of_add_right_le (h.det_slack (hi.trans hij) hjk hn).2.le)
  rw [denom_eq j]
  linarith only [h₁,h₂]
end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k U S G : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem turn_cubic (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hneq : turnLeft i j k ≠ turnRight i j k)
    (hu : hQuot i+1 ≤ U) (hv : hQuot j+1 ≤ U) (hw : hQuot k ≤ U)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S) :
    G ≤ 2*U^3*S^2 ∨ G^3 ≤ 4*S^3*U*X j := by
  have hx := hm.trans (h.turn_diff hi hij hjk hn hneq hu hv hw hs ht)
  have hy := h.turn_scaled hi hij hjk hn hl hm hr hs ht
  by_cases hc : G ≤ 2*U^3*S^2
  · exact .inl hc
  right
  linarith only [Nat.mul_le_mul_left (G^2) hx,Nat.mul_le_mul_left (G^2) (not_le.mp hc).le,
    Nat.mul_le_mul_left (S^2*U) hy]

theorem forced_balance (hi : b < i) (hij : i < j) (hjk : j < k) (hn : k < n)
    (hu : hQuot i+1 ≤ U) (hv : hQuot j+1 ≤ U) (hw : hQuot k ≤ U)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : hSlack i j ≤ S) (ht : hSlack j k ≤ S)
    (h1 : 2*U^3*S^2 < G) (h2 : 48*S^3*U*X b < G^3) :
    turnLeft i j k = turnRight i j k ∧ ¬turnSign i j k := by
  have he : turnLeft i j k = turnRight i j k := by
    by_contra hn'
    have hp := (h.turn_cubic hi hij hjk hn hn' hu hv hw hl hm hr hs ht).resolve_left h1.not_ge
    have hx := (h.size (hi.trans hij) (hjk.trans hn).le).2
    linarith only [hp,h2,Nat.mul_le_mul_left (4*S^3*U) hx]
  refine ⟨he,fun hs' => ?_⟩
  have := h.turn_bound hi hij hjk hn hs'
  have := g_positive j
  omega

theorem neighbor_increase (hi : b < i) (hnear : Nearest b n i j k)
    (hu : hQuot i+1 ≤ 2^12) (hv : hQuot j+1 ≤ 2^12) (hw : hQuot k ≤ 2^12)
    (hl : G ≤ g i) (hm : G ≤ g j) (hr : G ≤ g k)
    (hs : j-i ≤ 372) (ht : k-j ≤ 372)
    (h1 : 2^61 < G) (h2 : 2^54*X b < G^3) :
    j-i < k-j ∧ 11*(j-i) ≤ hQuot j := by
  obtain ⟨_,hij,hjk,hn⟩ := hnear.indices
  have h₁ := h.neighbor_slack hi hnear.mid hnear.first
  have h₂ := h.neighbor_slack (hi.trans hij) hnear.last hnear.later
  have he := (h.forced_balance (S:=2^12) hi hij hjk hn hu hv hw hl hm hr
    (by omega) (by omega) (by omega) (by omega)).2
  have hx : ¬(k-j ≤ j-i ∨ hQuot j ≤ hSlack i j) := fun hh => he (h.neighbor_sign hi hnear hh)
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Passage
def deficit (v α β : ℕ) := v*β - (v*α+β*(11*α-1))
def span (v α β : ℕ) := v*(11*β-1)+(v+1)*(11*α-1)

variable {α β D : ℕ}

theorem deficit_formula (ha : s+1=11*α) (hb : t+1=11*β) :
    v*α*t + (v*α+β*s) = (v+1)*β*s + v*β := by
  linarith only [congrArg (v*α * ·) hb,congrArg (v*β * ·) ha]

theorem deficit_sum (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D)) :
    0 < deficit v α β ∧ s*t*(w*d+u*D)=10*u*w*deficit v α β := by
  have heq := congrArg (10*u*w * ·) (deficit_formula (v:=v) ha hb)
  have hv : 0 < s*t*(w*d+u*D) := by positivity
  have hm : v*α+β*s < v*β := by
    apply Nat.lt_of_mul_lt_mul_left (a:=10*u*w)
    linarith only [he,heq,hv]
  unfold deficit
  rw [show 11*α-1=s by omega]
  refine ⟨Nat.sub_pos_of_lt hm,?_⟩
  rw [Nat.mul_sub]
  exact (Nat.eq_sub_of_add_eq (by linarith only [he,heq]))

theorem solve (ha : s+1=11*α) (hb : t+1=11*β)
    (hu : 0 < u) (hw : 0 < w) (hd : 0 < d) (hs : 0 < s) (ht : 0 < t)
    (he : u*w*v*(10*α)*t = u*w*(v+1)*(10*β)*s + s*t*(w*d+u*D))
    (hc : v*w*t*d=(v+1)*u*s*D) :
    0 < deficit v α β ∧ t*span v α β*d=10*u*(v+1)*deficit v α β ∧
      s*span v α β*D=10*v*w*deficit v α β := by
  obtain ⟨hp,hx⟩ := deficit_sum ha hb hu hw hd hs ht he
  refine ⟨hp,?_⟩
  unfold span
  rw [show 11*α-1=s by omega,show 11*β-1=t by omega]
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hw
    linarith only [congrArg ((v+1) * ·) hx,congrArg (t * ·) hc]
  · apply Nat.eq_of_mul_eq_mul_left hu
    linarith only [congrArg (v * ·) hx,congrArg (s * ·) hc]

end Passage
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem hQuot_coprime (hi : b < i) (hn : i < n) : (hQuot i).Coprime (denom i) := by
  have hd := Nat.gcd_dvd_left (hQuot i) (denom i)
  have he := Nat.gcd_dvd_right (hQuot i) (denom i)
  have hp := h.hQuot_denom hi hn
  have hf : Nat.gcd (hQuot i) (denom i) ∣ postNum i+1 :=
    (Nat.dvd_add_iff_right hd).mpr (by rw [hp]; exact he)
  exact Nat.coprime_iff_gcd_eq_one.mpr
    (Nat.eq_one_of_dvd_coprimes (pre_coprime (h.pre_eq hi hn)) he hf)

theorem det_hgcd (hi : b < i) (hij : i < j) (hn : j < n) :
    (hQuot j).gcd (detGap i j) = (hQuot j).gcd (hQuot i+1) := by
  have hh := h.det_hQuot hi hij hn
  have hp := h.hQuot_coprime (hi.trans hij) hn
  rw [Nat.gcd_comm (hQuot j) (hQuot i+1), ←hp.symm.gcd_mul_right_cancel, Nat.gcd_comm _ (hQuot j)]
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_left (hQuot j) (detGap i j)
    apply Nat.dvd_gcd hd
    exact (Nat.dvd_add_iff_right (Nat.gcd_dvd_right _ _)).mpr (by
      rw [hh];exact dvd_mul_of_dvd_right hd _)
  · have hd := Nat.gcd_dvd_left (hQuot j) ((hQuot i+1)*denom j)
    apply Nat.dvd_gcd hd
    exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_right _ _)).mpr (by
      rw [hh];exact dvd_mul_of_dvd_right hd _)

theorem balance_formula (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A := Passage.deficit (hQuot j) (j-i) (k-j)
    let Z := Passage.span (hQuot j) (j-i) (k-j)
    0 < A ∧ hSlack j k*Z*detGap i j=10*(hQuot i+1)*(hQuot j+1)*A ∧
      hSlack i j*Z*detGap j k=10*hQuot j*hQuot k*A := by
  obtain ⟨_,hij,hjk,hn⟩ := hw.indices
  have hu := h.third_order hi hij hjk hn
  rw [he] at hu
  have hv := Nat.eq_of_mul_eq_mul_right (g_positive j) (Nat.add_right_cancel hu)
  unfold turnLeft turnRight at he
  rw [inc_eq,inc_eq] at he
  exact Passage.solve (h.neighbor_slack hi hw.mid hw.first)
    (h.neighbor_slack (hi.trans hij) hw.last hw.later)
    (Nat.succ_pos _) (h.hQuot_pos (hi.trans (hij.trans hjk)) hn.le)
    (h.gap_equations hi.le hij (hjk.trans hn)).1
    ((inc_pos hij).trans_le (h.gap_slack hi hij (hjk.trans hn).le))
    ((inc_pos hjk).trans_le (h.gap_slack (hi.trans hij) hjk hn.le)) he hv
end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {k l : ℕ}

theorem fraction_content {x y : ℕ} (h : x*d=y*w) :
    x*(w.gcd d) = w*(x.gcd y) := by
  rw [←Nat.gcd_mul_left,h,mul_comm x w,mul_comm y w,Nat.gcd_mul_left]

namespace Cycle
variable (h : Cycle b n)
include h

theorem balance_content (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    let A := Passage.deficit (hQuot j) (j-i) (k-j)
    let Z := Passage.span (hQuot j) (j-i) (k-j)
    let c := (hQuot k).gcd (hQuot j+1)
    c ∣ hSlack j k ∧
    hSlack i j*Z*c=hQuot k*((hSlack i j*Z).gcd (10*hQuot j*A)) := by
  obtain ⟨_,hij,hjk,hn⟩ := hw.indices
  have hj := hi.trans hij
  have hv := (h.balance_formula hi hw he).2.2
  rw [mul_right_comm (10*hQuot j)] at hv
  dsimp only
  constructor
  · apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) (g j))).mpr
    rw [h.hQuot_step hj hjk hn.le]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  rw [←h.det_hgcd hj hjk hn]
  exact fraction_content hv

theorem balance_cap (hi : b < i) (hw : Nearest b n i j k)
    (he : turnLeft i j k=turnRight i j k) :
    hQuot k ≤ hSlack i j*Passage.span (hQuot j) (j-i) (k-j)*hSlack j k := by
  obtain ⟨hd,hh⟩ := h.balance_content hi hw he
  obtain ⟨_,hij,hjk,hn⟩ := hw.indices
  have ht := (inc_pos hjk).trans_le (h.gap_slack (hi.trans hij) hjk hn.le)
  have hs := (inc_pos hij).trans_le (h.gap_slack hi hij (hjk.trans hn).le)
  have hz : 0 < Passage.span (hQuot j) (j-i) (k-j) := by
    have := h.neighbor_slack hi hw.mid hw.first
    unfold Passage.span
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (by omega))
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd ht hd))
  rw [hh]
  exact Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hs hz))

theorem double_balance (hi : b < i) (hw : Nearest b n i j k) (hv : Nearest b n j k l)
    (he : turnLeft i j k=turnRight i j k) (hf : turnLeft j k l=turnRight j k l) :
    hQuot j*hQuot k*Passage.deficit (hQuot j) (j-i) (k-j)*hSlack k l*
      Passage.span (hQuot k) (k-j) (l-k) =
    (hQuot j+1)*(hQuot k+1)*Passage.deficit (hQuot k) (k-j) (l-k)*hSlack i j*
      Passage.span (hQuot j) (j-i) (k-j) := by
  have h1 := (h.balance_formula hi hw he).2.2
  have h2 := (h.balance_formula (mem_events.mp hw.mid).1.1 hv hf).2.1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 10)
  linarith only [congrArg (· * (hSlack k l * Passage.span (hQuot k) (k-j) (l-k))) h1,
    congrArg (· * (hSlack i j * Passage.span (hQuot j) (j-i) (k-j))) h2]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def eventMass (b t : ℕ) := kept ∅ b t

theorem eventMass_sum (b t : ℕ) : eventMass b t = ∑ i ∈ events b t, g i := by
  rw [eventMass,kept_complement,sdiff_empty]

theorem eventMass_mono (b : ℕ) : Monotone (eventMass b) := mono_kept ∅ b

theorem eventMass_next (ht : b < t) :
    eventMass b (t+1) = eventMass b t + if 1 < g t then g t else 0 := by
  simp only [eventMass,next_kept _ ht,notMem_empty,not_false_eq_true,and_true]

theorem eventMass_nil (b : ℕ) : eventMass b (b+1) = 0 := by
  simp [eventMass,kept]

structure EarlyCut (b n j : ℕ) : Prop where
  at_event : j ∈ events b n
  before : 16*eventMass b j < X b
  after : X b ≤ 16*(eventMass b j+g j)

namespace Cycle
variable (h : Cycle b n)
include h

theorem mass_identity (ht : b < t) (hn : t ≤ n) :
    a t + eventMass b t ≤ X b ∧ X b ≤ a t+eventMass b t+(t-(b+1)) := by
  induction t,ht using Nat.le_induction with
  | base =>
    rw [eventMass_nil,reset h.pos h.start]
    omega
  | succ t ht ih =>
    specialize ih (by omega)
    have := h.advance ht hn
    rw [eventMass_next ht]
    split <;> omega

theorem mass_half (hc : ¬(X n).Prime) : 499*X b < 1000*eventMass b n := by
  have ht := h.time501 hc
  have hm := (h.mass_identity h.lt le_rfl).2
  rw [h.stop] at hm
  unfold T at ht
  omega

theorem early_exists (hc : ¬(X n).Prime) : ∃ j, EarlyCut b n j := by
  have hm := h.mass_half hc
  have hh (t : ℕ) (ht : b < t) (hn : t ≤ n) (hx : X b ≤ 16*eventMass b t) :
      ∃ j, EarlyCut b n j := by
    induction t,ht using Nat.le_induction with
    | base =>
      rw [eventMass_nil] at hx
      unfold X at hx
      omega
    | succ t ht ih =>
      by_cases hb : X b ≤ 16*eventMass b t
      · exact ih (by omega) hb
      rw [eventMass_next ht] at hx
      split at hx
      · rename_i hg
        exact ⟨t,mem_events.mpr ⟨⟨ht,hn⟩,hg⟩,not_le.mp hb,hx⟩
      · omega
  exact hh n h.lt le_rfl (by omega)

theorem event_time (hi : i ∈ events b n) : i-b ≤ eventMass b i+B b := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C i := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C i).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.duration_at ∅ hl hr.le hq (Nat.minFac_dvd _)
  simp only [ignored,filter_empty,card_empty,zero_mul] at ht
  unfold eventMass
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem event_height (hi : i ∈ events b n) :
    eventMass b i ≤ H i ∧ H i ≤ 10+12*eventMass b i+11*B b := by
  have ht := h.event_time hi
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp hi
  have hm := h.mass_identity hl hr.le
  unfold H X at *
  omega

theorem event_height_kept (hi : i ∈ events b n) (E : Finset ℕ) :
    H i ≤ 2^E.card*(10+22*B b+12*kept E b i) := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C i := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C i).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.kept_bound E hl hr.le _ hq (Nat.minFac_dvd _)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show ignored E i ≤ E.card from card_filter_le _ _)))
  omega

variable (cut : EarlyCut b n j)
include cut

theorem early_low (hc : ¬(X n).Prime) : X b < 209*eventMass b j := by
  have ht := h.root_thirty hc
  have hp := h.root112 hc
  have hh := (h.event_height cut.at_event).2
  have hu := cut.after
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp cut.at_event
  have := (h.hstep hl hr).2
  omega

theorem early_omit (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 209*(2^E.card*(10+22*B b+12*kept E b j)) :=
  (h.early_low cut hc).trans_le (Nat.mul_le_mul_left _
    ((h.event_height cut.at_event).1.trans (h.event_height_kept cut.at_event E)))

theorem early_ranges (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    17*X b < 20*a i ∧ 3*X i < 5*X b ∧ X i < 2*a i := by
  have ht := h.event_time cut.at_event
  have hm := h.mass_identity hi (hij.trans (mem_events.mp cut.at_event).1.2.le)
  have hb := h.root_thirty hc
  have hh := cut.before
  have := eventMass_mono b hij
  unfold X at *
  omega

theorem early_quotient (hc : ¬(X n).Prime) (hi : b < i) (hij : i ≤ j) :
    2*hQuot i < denom i := by
  have ht := (h.early_ranges cut hc hi hij).2.2
  apply Nat.lt_of_mul_lt_mul_right (a:=g i)
  rw [mul_assoc,←hQuot_eq,←denom_eq,H]
  have := (h.size hi (hij.trans (mem_events.mp cut.at_event).1.2.le)).1
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem prefix_inside {T : ℕ} {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b T ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (_hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hend : j ≤ T) (hxy : x+y ≤ N)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    Fine.estimate 65 60 0 * (20^(x+y)*(21^23*X b)) <
    966*21^(x+y) * ∑ w ∈ bucket E (i+1) j, 20^23*g w := by
  let D := expense E b T
  let S := ∑ w ∈ bucket E (i+1) j, g w
  let r := if i = b then X b else g i
  have hb := h.bucket_grow E (u:=i+1) (by omega) ij hi.le
  have hk := mono_kept E b hend
  have hm : r*g j ≤ (X b+D)*(D+S) := by
    unfold r
    split
    · rename_i he
      subst i
      have h0 : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
      have := (h.hstep ij hi).2
      apply Nat.mul_le_mul (Nat.le_add_right _ _)
      unfold S D expense
      omega
    · have hu : b < i := by omega
      have := (h.hstep hu (ij.trans hi)).1
      apply (h.separation hu ij hi).trans
      apply Nat.mul_le_mul
      · unfold D expense X; omega
      · unfold D S expense; omega
  have hv : 20^x*(21^23*X b) ≤ 21^x*(20^23*r) := by
    unfold r
    split
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hx
      rw [pow_add,pow_add]
      have ha := Nat.mul_le_mul_left (20^23*21^23*X b) (Nat.pow_le_pow_left (by decide : 20 ≤ 21) k)
      linarith only [ha]
    · exact (hi'.resolve_left (by assumption)).2
  rw [Fine.estimate_middle,← mul_sum]
  apply Fine.bound_mass (by unfold X; omega) hxy hN hc
  calc
    _ = (20^x*(21^23*X b))*(20^y*(21^23*X b)) := by rw [pow_add]; ring
    _ ≤ (21^x*(20^23*r))*(21^y*(20^23*g j)) := Nat.mul_le_mul hv hj.2
    _ = (21^(x+y)*20^46)*(r*g j) := by rw [pow_add]; ring
    _ ≤ (21^(x+y)*20^46)*((X b+D)*(D+S)) := Nat.mul_le_mul_left _ hm

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem prefix_inner {T : ℕ} {E : Finset ℕ} {i j x y N : ℕ}
    (hc : 2*21^N * expense E b T ≤ 20^N * X b) (hN : 160 ≤ N)
    (hx : 23 ≤ x) (hy : 42 ≤ y)
    (lo : b ≤ i) (ij : i < j) (hi : j < n) (hend : j ≤ T)
    (hi' : i = b ∨ Fine.eligible E b x i) (hj : Fine.eligible E b y j) :
    N^2 ≤ (x+y)^2 + 5*betweenCount E i j*x*y := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hnd : N ≤ x+y
    · exact le_trans (Nat.pow_le_pow_left hnd 2) (Nat.le_add_right _ _)
    obtain ⟨t,k,hk,ht⟩ := Fine.pivot_count (h.prefix_inside hc hN hx hy lo ij hi hend (by omega) hi' hj)
    let z := x+y+t
    have hz : 42 ≤ z := by unfold z; omega
    let S := Fine.level (21^23*X b) z (fun i => 20^23*g i) (bucket E (i+1) j)
    have hs (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ Fine.eligible E b z u := by
      obtain ⟨hp,hg⟩ := mem_filter.mp hu
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
      exact ⟨h1,h2,h3,hg⟩
    have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
        N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
      intro u hu v hv huv
      obtain ⟨h1,h2,h3⟩ := hs u hu
      obtain ⟨h4,h5,h6⟩ := hs v hv
      exact ih (v-u) (by omega) (by omega) hz (by omega) huv (h5.trans hi) (h5.le.trans hend) (Or.inr h3) h6 rfl
    obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2.coarse) hg
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    have hl := ih (u-i) (by omega) hx hz lo h1 (h2.trans hi) (h2.le.trans hend) hi' h3 rfl
    have hr := ih (j-v) (by omega) (by omega) hy (by omega) h5 hi hend (Or.inr h6) hj rfl
    rw [between_split h1 huv h5 h6.coarse]
    exact Fine.area_split hx hy ht hl hr hd

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

set_option maxHeartbeats 800000 in
theorem top_flexible {M k l r d t : ℕ} (hd : 42 ≤ d) (hk : t*(t+42) ≤ 966*k)
    (hl : M ≤ (23+(d+t))^2+5*l*23*(d+t))
    (hs : k*(M+(d+t)^2) ≤ 5*r*(d+t)^2) :
    M ≤ (23+d)^2 + 115*d*(l+r) := by
  let z := d+t
  have hp : 0 < z := by unfold z;omega
  have ht : t*z ≤ 23*d*k := by
    unfold z
    linarith only [Nat.mul_le_mul_left d hk, Nat.mul_le_mul_left (t*t) hd]
  have h1 := Nat.mul_le_mul_right (d*z) hl
  have h2 := Nat.mul_le_mul_left (23*d) hs
  have h3 := Nat.mul_le_mul_right (M+z^2) ht
  have h4 := Nat.zero_le (z*t*(529+z*t))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold z at *
  linarith only [h1,h2,h3,h4]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {E : Finset ℕ} {N T : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem prefix_square (hT : T ≤ n) (hc : 2*21^N * expense E b T ≤ 20^N * X b)
    (hN : 160 ≤ N) (hlevel : 42 ≤ d)
    (hass : 2342*(20^d*(21^23*X b)) <
      966*21^d * (20^23 * ∑ w ∈ bucket E (b+1) T, g w)) :
    N^2 ≤ (23+d)^2+115*d*E.card := by
  have hm : Fine.estimate 42 60 0 * (20^d*(21^23*X b)) <
      966*21^d * ∑ w ∈ bucket E (b+1) T, 20^23*g w := by
    rwa [Fine.estimate_root,← mul_sum]
  obtain ⟨t,k,hk,ht⟩ := Fine.pivot_count hm
  let z := d+t
  have hz : 42 ≤ z := by unfold z; omega
  let S := Fine.level (21^23*X b) z (fun i => 20^23*g i) (bucket E (b+1) T)
  have hs (u : ℕ) (hu : u ∈ S) : b < u ∧ u < T ∧ Fine.eligible E b z u := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hu
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have hg : ∀ u ∈ S, ∀ v ∈ S, u < v →
      N^2 ≤ (z+z)^2+5*betweenCount E u v*z*z := by
    intro u hu v hv huv
    obtain ⟨h1,h2,h3⟩ := hs u hu
    obtain ⟨h4,h5,h6⟩ := hs v hv
    exact h.prefix_inner hc hN (by omega) hz h1.le huv (h5.trans_le hT) h5.le (Or.inr h3) h6
  obtain ⟨u,hu,v,hv,huv,hd⟩ := middle_spread (S:=S) hk (fun i hi => (hs i hi).2.2.coarse) hg
  obtain ⟨h1,h2,h3⟩ := hs u hu
  have hl := h.prefix_inner hc hN (le_refl 23) hz le_rfl h1 (h2.trans_le hT) h2.le (Or.inl rfl) h3
  have hp := top_flexible hlevel ht hl hd
  have := mono_ignored E huv
  have : ignored E v ≤ E.card := card_filter_le _ _
  apply hp.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold betweenCount
  omega

theorem early_square (cut : EarlyCut b n j) (hc : 2*21^N*expense E b j ≤ 20^N*X b)
    (hN : 160 ≤ N) : N^2 ≤ 18496+12995*E.card := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_events.mp cut.at_event
  have hg := h.bucket_grow E (u:=b+1) (by omega) hl hr.le
  have he : H (b+1) = 10 := by rw [H,reset h.pos h.start];unfold X;omega
  have hh := (h.event_height cut.at_event).1
  have ht := (h.hstep hl hr).2
  have hp := cut.after
  have hx : X b ≤ 32*(expense E b j+∑ i ∈ bucket E (b+1) j, g i) := by
    unfold expense;omega
  have hd := Fine.ratio_small hc hN
  apply h.prefix_square hr.le hc hN (by decide : 42 ≤ 113)
  have hv : 0 < X b := by unfold X;omega
  linarith only [hd,hx,hv]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k N : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem early_number (cut : EarlyCut b n j) {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b j ≤ c*B b) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 ≤ 18496+12995*E.card := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.early_square cut _ hN
  suffices (2*21^N*expense E b j)^2 ≤ (20^N*X b)^2 by
    by_contra! hlt
    exact not_lt_of_ge this (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ (2*21^N*(c*B b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _
    _ = (2*21^N*c)^2*B b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ (2*21^N*c)^2*(12*X b) := Nat.mul_le_mul_left _ hs
    _ = 12*(2*21^N*c)^2*X b := by ring
    _ ≤ ((20^N)^2*X b)*X b := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring


theorem event_duration (hi : i ∈ events b n) : i-b ≤ (K b i+1)*B b := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
  have hp : 1 < C i := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C i).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hl hr hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hl hr.le))
  have ht := h.duration_at (events b i) hl hr.le hq (Nat.minFac_dvd _)
  rw [kept_complement,sdiff_self,show (⊥ : Finset ℕ)=∅ from rfl,sum_empty] at ht
  have he := Nat.mul_le_mul_right (B b)
    (show ignored (events b i) i ≤ K b i from (card_filter_le _ _).trans (card_events hl).le)
  rw [Nat.succ_mul]
  omega

variable (cut : EarlyCut b n j)
include cut
theorem early_large (hc : ¬(X n).Prime) (hk : K b j ≤ k) (hN : 160 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 ≤ 18496+12995*G b j := by
  have hl := (mem_events.mp cut.at_event).1.1
  rw [←root_card hl]
  apply h.early_number cut hc _ hN hv
  have ht := h.event_duration cut.at_event
  have hu := h.root112 hc
  have hv' := root_kept hl le_rfl
  have hh := Nat.mul_le_mul_right (B b) hk
  have hd : j-(b+1) ≤ j-b := by omega
  unfold expense
  linarith only [ht,hu,hv',hh,hd]

theorem early147 (hc : ¬(X n).Prime) : 147 ≤ K b j := by
  by_contra! hh
  have hx := h.early_large cut hc (show K b j ≤ 150 by omega) (by decide : 160 ≤ 1387)
    (by decide +kernel)
  have hl := (mem_events.mp cut.at_event).1.1
  have hs : overRoot b j ⊆ events b j := by
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have := h.root112 hc
    exact mem_filter.mpr ⟨hi,by omega⟩
  have ht := card_le_card hs
  rw [root_card hl,card_events hl] at ht
  omega

theorem early139 (hc : ¬(X n).Prime) (hk : K b j ≤ 1000) : 139 ≤ G b j := by
  have := h.early_large cut hc hk (by decide : 160 ≤ 1348) (by decide +kernel)
  omega

theorem early111 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^6) : 111 ≤ G b j := by
  have := h.early_large cut hc hk (by decide : 160 ≤ 1207) (by decide +kernel)
  omega

theorem early86 (hc : ¬(X n).Prime) (hk : K b j ≤ 10^9) : 86 ≤ G b j := by
  have := h.early_large cut hc hk (by decide : 160 ≤ 1065) (by decide +kernel)
  omega
end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

structure TrioCycle (b n p q r : ℕ) : Prop where
  chain : Cycle b n
  bad : ¬(X n).Prime
  support : bases b n = {p,q,r}
  pq : p < q
  qr : q < r

namespace Cycle
variable (h : Cycle b n)
include h

theorem three_duration (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    b+2^161 < prevJump b n n := by
  let m := tenth b
  have hl := h.log_lower hc
  have hv := (tenth_root b m hl rfl).2
  have hu := (tenth_pow b m hl rfl).1
  have hb := h.final_post hc
  have hh := h.previous_value h.lt le_rfl
  rw [h.stop,gapTime] at hh
  by_contra! he
  let D := 2^161+11*B b
  have ht : T b n ≤ D := by unfold T D;unfold prevJump at he;omega
  have hd : D ≤ 2^(162+5*m) := by
    unfold D
    rw [pow_add] at hv ⊢
    have := Nat.one_le_pow (5*m) 2 (by decide)
    omega
  have hr : D ≤ (trioRoot m)^10 := by
    unfold trioRoot
    rw [←pow_mul]
    exact hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp := h.three_drift hs (by unfold D;omega) (by unfold D;omega) ht hr
  have hm : m+1 ≤ 2^m := Nat.lt_two_pow_self
  have hf := Nat.mul_le_mul_left (2^42) (Nat.mul_le_mul hm hd)
  have hz := hp.trans_le (Nat.mul_le_mul_right _ hf)
  unfold trioRoot at hz
  rw [←pow_add,←pow_add,←pow_add] at hz
  exact hz.not_ge ((Nat.pow_le_pow_right (by decide) (by omega)).trans hu)
end Cycle

theorem as_trio {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    ∃ p q r, TrioCycle b n p q r := by
  have he := le_antisymm hs (h.support_three hc)
  let r := (bases b n).max' (card_pos.mp (by omega))
  have hr : r ∈ bases b n := max'_mem _ _
  obtain ⟨p,q,hp,hq⟩ := card_eq_two.mp (show ((bases b n).erase r).card=2 by
    rw [card_erase_of_mem hr,he])
  have hh (x : ℕ) (hx : x ∈ ({p,q}:Finset ℕ)) : x < r := by
    rw [←hq] at hx
    exact lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hx).2) (mem_erase.mp hx).1
  have hu : bases b n = {r,p,q} := by rw [←hq,insert_erase hr]
  rcases lt_or_gt_of_ne hp with hp|hp
  · exact ⟨p,q,r,h,hc,by rw [hu];ext; simp only [mem_insert,mem_singleton];tauto,hp,hh q (by simp)⟩
  exact ⟨q,p,r,h,hc,by rw [hu];ext;simp only [mem_insert,mem_singleton];tauto,hp,hh p (by simp)⟩

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem few : (bases b n).card ≤ 3 := by
  rw [f.support]
  exact (card_insert_le _ _).trans (by have := card_insert_le q ({r}:Finset ℕ);simp at this;omega)

theorem max_lt : r < 2^47 := f.chain.three_max f.bad f.few r (by rw [f.support];simp)
theorem duration : b+2^161 < prevJump b n n := f.chain.three_duration f.bad f.few

theorem primes : (p.Prime ∧ p.Coprime 10) ∧ (q.Prime ∧ q.Coprime 10) ∧
    (r.Prime ∧ r.Coprime 10) := by
  exact ⟨bases_prime (b:=b) (n:=n) (by rw [f.support];simp),
    bases_prime (b:=b) (n:=n) (by rw [f.support];simp),
    bases_prime (b:=b) (n:=n) (by rw [f.support];simp)⟩

theorem letter (hi : i ∈ events b n) {a : ℕ} (ha : a.Prime) (hd : a ∣ g i) :
    a=p ∨ a=q ∨ a=r := by
  have hh := uses_bases hi a ha hd
  simpa [f.support] using hh

theorem least (hi : i ∈ events b n) :
    (g i).minFac=p ∨ (g i).minFac=q ∨ (g i).minFac=r :=
  f.letter hi (Nat.minFac_prime (mem_events.mp hi).2.ne') (Nat.minFac_dvd _)

theorem short_wait (hi : i ∈ events b n) : gapTime b n i ≤ r := by
  have := f.least hi
  have := f.pq
  have := f.qr
  exact (f.chain.wait_minFac hi).trans (by omega)

end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem Cycle.prev_time (h : Cycle b n) (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → (g j).minFac ≤ q) :
    i-u ≤ (J (i+1)-J (u+1))*q := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hi
    obtain ⟨v,hv,hvi,hJ,_,hvcase,hw⟩ := h.previous hl hr.le
    specialize hw _ (Nat.minFac_prime hg.ne').one_lt
      ((Nat.minFac_dvd _).trans (jump_coords.mp (dvd_refl (g i))).2)
    have hm := hf i hui le_rfl hg
    have hju := jmono (show u+1 ≤ i from hui)
    rw [J.eq_2 i,if_pos hg,show J i+1-J (u+1)=J i-J (u+1)+1 by omega,Nat.succ_mul]
    by_cases hvu : v ≤ u+1
    · omega
    rcases hvcase with hvcase|⟨j,hj,hg',rfl⟩
    · omega
    have hj' : j ∈ events b n := mem_events.mpr ⟨⟨hj,by omega⟩,hg'⟩
    have := ih j (by omega) hj' (by omega) (fun x hx hy => hf x hx (by omega))
    rw [hJ] at this
    omega

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem away (hu : b ≤ u) (hut : u < t) (ht : t ≤ n)
    (hf : ∀ j, u < j → j < t → 1 < g j → ¬ r ∣ g j) :
    J t < J (u+1)+7 := by
  apply f.chain.two_primes (S:={p,q}) (by have := card_insert_le p ({q}:Finset ℕ);simp at this;omega)
    _ _ (by omega) hut ht
  intro i hi hit hg a ha hd
  rcases f.letter (mem_events.mpr ⟨⟨by omega,hit.trans_le ht⟩,hg⟩) ha hd with h|h|rfl
  · simp [h]
  · simp [h]
  exact (hf i hi hit hg hd).elim

theorem away_span (hu : b ≤ u) (hi : i ∈ events b n) (hui : u < i)
    (hf : ∀ j, u < j → j ≤ i → 1 < g j → ¬ r ∣ g j) :
    i ≤ u+6*q := by
  have hn := (mem_events.mp hi).1.2
  have hm := f.away hu (show u < i+1 by omega) hn (fun j hj h => hf j hj (by omega))
  have he := Nat.mul_le_mul_right q (show J (i+1)-J (u+1) ≤ 6 by omega)
  suffices i-u ≤ (J (i+1)-J (u+1))*q by omega
  apply f.chain.prev_time hu hi hui
  intro j hj hji hg
  have hh := f.least (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩)
  have hh' : (g j).minFac ≠ r := by
    intro he
    exact hf j hj hji hg (he ▸ Nat.minFac_dvd _)
  have := f.pq
  omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem slot_separation (hij : i < j) (hc : d.Coprime 10) (hi : d ∣ X i) (hj : d ∣ X j) :
    i+d ≤ j := by
  have hh := x_time_mod hij.le hc (by
    change X i % d = X j % d
    rw [Nat.mod_eq_zero_of_dvd hi,Nat.mod_eq_zero_of_dvd hj])
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hh
  omega

theorem Cycle.first_from (h : Cycle b n) (ht : b < t) (ht' : t ≤ prevJump b n n) :
    ∃ i ∈ events b n, t ≤ i ∧ prevJump b n i < t := by
  have hh : prevJump b n n ∈ events b n :=
    (h.previous_candidate h.lt le_rfl).1.resolve_left (by omega)
  let E := (events b n).filter (t ≤ ·)
  have he : E.Nonempty := ⟨_,mem_filter.mpr ⟨hh,ht'⟩⟩
  let i := E.min' he
  obtain ⟨hi,h1⟩ := mem_filter.mp (min'_mem E he)
  refine ⟨i,hi,h1,?_⟩
  change i ∈ events b n at hi
  obtain ⟨hl,hr⟩ := (mem_events.mp hi).1
  have ha : prevJump b n i < i := (previousAt_bound _ hl).2
  by_contra! hn
  have hb := (h.previous_candidate hl hr.le).1.resolve_left (by omega)
  exact ha.not_ge (min'_le E _ (mem_filter.mpr ⟨hb,hn⟩))

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem forced (hr : 6*q < r) (ht : b+r ≤ t) (hn : t ≤ prevJump b n n) (hd : r ∣ X t) :
    r ∣ g t := by
  by_contra he
  obtain ⟨i,hi,hit,hj⟩ := f.chain.first_from (by omega : b < t) hn
  have hh := f.short_wait hi
  change i-prevJump b n i ≤ r at hh
  have ht' : t-r < i := by omega
  have hm : i ≤ t-r+6*q := by
    apply f.away_span (by omega) hi ht'
    intro j h1 h2 _ hjr
    have hx := hjr.trans (show g j ∣ X j from Nat.gcd_dvd_right _ _)
    have hc := f.primes.2.2.2
    rcases lt_trichotomy j t with h|rfl|h
    · have := slot_separation h hc hx hd
      omega
    · exact he hjr
    have := slot_separation h hc hd hx
    omega
  omega

theorem interior (hd : r ∣ X t) (hj : t < j) (hj' : j < t+r) : ¬ r ∣ g j := by
  intro hh
  exact hj'.not_ge (slot_separation hj f.primes.2.2.2 hd (hh.trans (Nat.gcd_dvd_right _ _)))

theorem interior_span (hd : r ∣ X t) (ht : b ≤ t) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) : i ≤ t+6*q :=
  f.away_span ht hi h1 (fun _ hu hv _ => f.interior hd hu (hv.trans_lt h2))

end TrioCycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem Cycle.return_drift (h : Cycle b n) (hb : b < i) (hij : i < j) (hn : j ≤ n)
    (hr : 1 < r) (hc : r.Coprime 10) (hi : r ∣ g i) (hj : r ∣ g j) :
    r < drift (i+1) j := by
  have h1 := hi.trans (jump_coords.mp (dvd_refl (g i))).2
  have h2 := hj.trans (jump_coords.mp (dvd_refl (g j))).2
  rw [h.shift_single hb (hij.trans_le hn),h.shift_candidate (show b < i+1 by omega) hij hn,
    add_assoc,←Nat.mul_add] at h1
  have he := hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right h2).mpr h1)
  have he' := drift_even (i+1) j
  have hg := g_positive i
  by_cases hw : drift (i+1) j = 0
  · have hh := Nat.dvd_sub hi he
    rw [show g i-(drift (i+1) j+(g i-1))=1 by omega] at hh
    exact absurd (Nat.dvd_one.mp hh) (by omega)
  have hh := Nat.dvd_sub he hi
  exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hh) (by omega)

theorem X_add_multiple (h : d ∣ X t) (l : ℕ) : d ∣ X (t+d*l) := by
  rw [show X (t+d*l)=X t+10*(d*l) by unfold X;ring]
  exact dvd_add h (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem obstruction (hr : 36*q < r) (ht : b+r ≤ t) (hn : t+r ≤ prevJump b n n)
    (hd : r ∣ X t) (hf : ∀ i ∈ events b n, t < i → i ≤ t+6*q → g i ∣ i-t) :
    False := by
  have hl := f.primes.2.2.1.one_lt
  have hm : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  have h1 := f.forced (by omega) ht (by omega) hd
  have h2 := f.forced (by omega) (by omega : b+r ≤ t+r) hn
    (by simpa using X_add_multiple hd 1)
  have h3 := f.chain.return_drift (by omega) (by omega) (by omega) hl f.primes.2.2.2 h1 h2
  have h4 := f.away (by omega : b ≤ t) (by omega : t < t+r) (by omega)
    (fun _ hi hj _ => f.interior hd hi hj)
  have h5 : drift (t+1) (t+r) ≤ (J (t+r)-J (t+1))*(6*q-1) := by
    apply drift_card (by omega)
    intro i hi hj hg
    have he : i ∈ events b n := mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩
    have hk := f.interior_span hd (by omega) he hi hj
    exact (Nat.le_of_dvd (by omega) (hf i he hi hk)).trans (by omega)
  have h6 := Nat.mul_le_mul_right (6*q-1) (show J (t+r)-J (t+1) ≤ 6 by omega)
  omega

end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {a M N F : ℕ}

def barred (t M a N F : ℕ) := (range N).filter fun l =>
    ∃ j ∈ Icc 1 F, a^2 ∣ X (t+M*l+a*j)

theorem unique_barred (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hi : i < a) (hk : k < a)
    (h1 : a^2 ∣ X (t+M*i+a*j)) (h2 : a^2 ∣ X (t+M*k+a*j)) : i=k := by
  have aux (u w : ℕ) (hu : u < w) (hw : w < a)
      (h3 : a^2 ∣ X (t+M*u+a*j)) (h4 : a^2 ∣ X (t+M*w+a*j)) : False := by
    have hl := Nat.mul_le_mul_left M hu.le
    have hd := x_time_mod (by omega : t+M*u+a*j ≤ t+M*w+a*j) (hc.pow_left 2)
      ((Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr h4).symm)
    rw [show t+M*w+a*j-(t+M*u+a*j)=M*(w-u) by rw [Nat.mul_sub];omega,hM,mul_assoc,sq] at hd
    have hh := hv.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by omega) hd)
    have := Nat.le_of_dvd (by omega) hh
    omega
  rcases lt_trichotomy i k with h|h|h
  · exact (aux i k h hk h1 h2).elim
  · exact h
  exact (aux k i h hi h2 h1).elim

theorem barred_card (t F : ℕ) (hc : a.Coprime 10) (hM : M=a*v) (hv : a.Coprime v)
    (hn : N ≤ a) : (barred t M a N F).card ≤ F := by
  let E := barred t M a N F
  have hh : ∀ i ∈ E, ∃ j ∈ Icc 1 F, a^2 ∣ X (t+M*i+a*j) :=
    fun i hi => (mem_filter.mp hi).2
  choose! f hf hf' using hh
  have he : E.card ≤ (Icc 1 F).card := by
    apply card_le_card_of_injOn f
    · exact fun i hi => hf i hi
    intro i hi k hk he
    have hk' := hf' k hk
    rw [←he] at hk'
    exact unique_barred hc hM hv ((mem_range.mp (mem_filter.mp hi).1).trans_le hn)
      ((mem_range.mp (mem_filter.mp hk).1).trans_le hn) (hf' i hi) hk'
  simpa [Nat.card_Icc] using he

theorem no_square (hc : a.Coprime 10) (ht : a ∣ X (t+M*i))
    (hi : i < N) (he : i ∉ barred t M a N F) (hs : t+M*i < s) (hb : s ≤ t+M*i+F*a) :
    ¬ a^2 ∣ X s := by
  intro hd
  have hu : a ∣ X s := (dvd_pow_self a (by decide : 2 ≠ 0)).trans hd
  have hh := x_time_mod hs.le hc ((Nat.modEq_zero_iff_dvd.mpr ht).trans
    (Nat.modEq_zero_iff_dvd.mpr hu).symm)
  obtain ⟨j,hj⟩ := hh
  have hp : 0 < a := by by_contra! h;rw [show a=0 by omega,zero_mul] at hj;omega
  have hj1 : j ≤ F := Nat.le_of_mul_le_mul_left (by rw [←hj,mul_comm a F];omega) hp
  have hj2 : 1 ≤ j := by by_contra! h;rw [show j=0 by omega,mul_zero] at hj;omega
  exact he (mem_filter.mpr ⟨mem_range.mpr hi,j,mem_Icc.mpr ⟨hj2,hj1⟩,by
    rwa [show t+M*i+a*j=s by omega]⟩)
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {a M N F D : ℕ}

def Aligned (t a D : ℕ) := ∀ i, t < i → i ≤ t+D → ∀ k, a^k ∣ X i → a^k ∣ i-t

theorem aligned_power (hc : a.Coprime 10) (ht : a^s ∣ X t) (hs : D < a^s) :
    Aligned t a D := by
  intro i hi hj k hk
  rcases le_total k s with h|h
  · have he := (pow_dvd_pow a h).trans ht
    exact x_time_mod hi.le (hc.pow_left k) ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hk).symm)
  have he := (pow_dvd_pow a h).trans hk
  have := slot_separation hi (hc.pow_left s) ht he
  omega

theorem aligned_clear (hc : a.Coprime 10) (ht : a ∣ X t)
    (hh : ∀ i, t < i → i ≤ t+D → ¬a^2 ∣ X i) : Aligned t a D := by
  intro i hi hj k hk
  have h : k ≤ 1 := by by_contra! hf;exact hh i hi hj ((pow_dvd_pow a hf).trans hk)
  have he := (pow_dvd_pow a h).trans (show a^1 ∣ X t by simpa using ht)
  exact x_time_mod hi.le (hc.pow_left k) ((Nat.modEq_zero_iff_dvd.mpr he).trans
    (Nat.modEq_zero_iff_dvd.mpr hk).symm)

theorem X_root (b : ℕ) (hm : 0 < M) (hc : M.Coprime 10) :
    ∃ t, b ≤ t ∧ t < b+M ∧ M ∣ X t := by
  obtain ⟨z,hz,hd⟩ := negative_residue hm hc (X b)
  exact ⟨b+z,by omega,by omega,by rwa [show X (b+z)=10*z+X b by unfold X;omega]⟩

theorem aligned_options (hc : a.Coprime 10) (hm : M ∣ X t)
    (hf : (∃ s, a^s ∣ M ∧ D < a^s) ∨ (∃ v, M=a*v ∧ a.Coprime v ∧ N ≤ a ∧ D ≤ F*a)) :
    ∃ E : Finset ℕ, E.card ≤ F ∧ ∀ i < N, i ∉ E → Aligned (t+M*i) a D := by
  rcases hf with ⟨s,hs,hb⟩|⟨v,hv,hv',hn,hf⟩
  · exact ⟨∅,by simp,fun i _ _ => aligned_power hc (hs.trans (X_add_multiple hm i)) hb⟩
  refine ⟨_,barred_card t F hc hv hv' hn,?_⟩
  intro i hi he
  have h : a ∣ X (t+M*i) := (show a ∣ M from ⟨v,hv⟩).trans (X_add_multiple hm i)
  exact aligned_clear hc h (fun s hs hb => no_square hc h hi he hs (by omega))

def Options (M N D a F : ℕ) :=
    (∃ s, a^s ∣ M ∧ D < a^s) ∨ (∃ v, M=a*v ∧ a.Coprime v ∧ N ≤ a ∧ D ≤ F*a)

theorem aligned_pair {G : ℕ} (b : ℕ) (hp : p.Coprime 10) (hq : q.Coprime 10)
    (hm : 0 < M) (hc : M.Coprime 10) (hn : F+G < N)
    (h1 : Options M N D p F) (h2 : Options M N D q G) :
    ∃ t, b ≤ t ∧ t < b+M*N ∧ M ∣ X t ∧ Aligned t p D ∧ Aligned t q D := by
  obtain ⟨t,ht,ht',htm⟩ := X_root b hm hc
  obtain ⟨E,he,he'⟩ := aligned_options hp htm h1
  obtain ⟨R,hr,hr'⟩ := aligned_options hq htm h2
  have hu : ¬range N ⊆ E ∪ R := by
    intro h
    have hh := (card_le_card h).trans (card_union_le _ _)
    rw [card_range] at hh
    omega
  obtain ⟨i,hi,hj⟩ := not_subset.mp hu
  rw [mem_range] at hi
  simp only [mem_union,not_or] at hj
  have hb := Nat.mul_le_mul_left M hi
  rw [Nat.mul_succ] at hb
  exact ⟨t+M*i,by omega,by omega,X_add_multiple htm i,he' i hi hj.1,hr' i hi hj.2⟩

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G D : ℕ}
namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem order : 3 ≤ p ∧ 7 ≤ q := by
  obtain ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,_⟩ := f.primes
  have hl : 3 ≤ p := by by_contra! h;interval_cases p <;> first | revert hp;decide | revert hp';decide
  refine ⟨hl,?_⟩
  have hh : 4 ≤ q := hl.trans_lt f.pq
  by_contra! he
  interval_cases q <;> first | revert hq;decide | revert hq';decide

theorem coprimes : p.Coprime q ∧ p.Coprime r ∧ q.Coprime r := by
  obtain ⟨⟨hp,_⟩,⟨hq,_⟩,hr,_⟩ := f.primes
  exact ⟨(Nat.coprime_primes hp hq).mpr f.pq.ne,
    (Nat.coprime_primes hp hr).mpr (f.pq.trans f.qr).ne,(Nat.coprime_primes hq hr).mpr f.qr.ne⟩

theorem slot_divisor (ht : t < i) (hb : i ≤ t+D) (hp : Aligned t p D) (hq : Aligned t q D)
    (he : i ∈ events b n) (hr : ¬ r ∣ g i) : g i ∣ i-t := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro a k ha hd
  have hx := hd.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _)
  by_cases hk : k = 0
  · simp [hk]
  have hh := (dvd_pow_self a hk).trans hd
  rcases f.letter he ha hh with h|h|h
  · subst a;exact hp i ht hb k hx
  · subst a;exact hq i ht hb k hx
  exact (hr (h ▸ hh)).elim

theorem against_pair (hr : 36*q < r) (hm : 0 < M) (hc : M.Coprime 10)
    (hd : r ∣ M) (hn : F+G < N) (hb : M*N ≤ 2^160)
    (h1 : Options M N (6*q) p F) (h2 : Options M N (6*q) q G) : False := by
  obtain ⟨t,ht,ht',htm,hp,hq⟩ := aligned_pair (b+r) f.primes.1.2 f.primes.2.1.2 hm hc hn h1 h2
  have hdn := f.duration
  have hmax := f.max_lt
  apply f.obstruction hr ht (by omega) (hd.trans htm)
  intro i he hti hi
  exact f.slot_divisor hti hi hp hq he (f.interior (hd.trans htm) hti (by omega))

end TrioCycle

def higher (a D : ℕ) := a^(Nat.log a D+1)

theorem higher_dvd (a D : ℕ) : a ∣ higher a D := dvd_pow_self _ (by omega)
theorem higher_gt (ha : 1 < p) (D : ℕ) : D < higher p D := Nat.lt_pow_succ_log_self ha D
theorem higher_le (p : ℕ) (hD : 0 < D) : higher p D ≤ D*p := by
  unfold higher;rw [pow_succ];exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self p hD.ne')
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem ratio_small (hr : 36*q < r) (hp : p ≤ 2^23) : False := by
  obtain ⟨⟨hp1,hp2⟩,⟨hq1,hq2⟩,hr1,hr2⟩ := f.primes
  obtain ⟨hpq,_,hqr⟩ := f.coprimes
  have hm := f.max_lt
  have hq := f.order.2
  let A := higher p (6*q)
  have ha : 6*q < A := higher_gt hp1.one_lt _
  have ha' : A ≤ 2^68 := by
    exact (higher_le p (by omega : 0 < 6*q)).trans
      ((Nat.mul_le_mul (by omega : 6*q ≤ 2^45) hp).trans (by decide))
  have hv : A.Coprime 10 := hp2.pow_left _
  have hw : q.Coprime A := hpq.symm.pow_right _
  apply f.against_pair (M:=A*q*r) (F:=0) (G:=6) (N:=7) hr (by exact Nat.mul_pos (Nat.mul_pos (by omega) hq1.pos) hr1.pos)
    ((hv.mul_left hq2).mul_left hr2) (dvd_mul_left _ _) (by decide)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha'
      (show q ≤ 2^42 by omega)) hm.le) (show 7 ≤ 2^3 by decide)).trans (by decide)
  · exact .inl ⟨Nat.log p (6*q)+1,dvd_mul_of_dvd_left (dvd_mul_right A q) r,ha⟩
  exact .inr ⟨A*r,by ring,hw.mul_right hqr,hq,le_rfl⟩

theorem ratio_large (hr : 36*q < r) (hp : 2^23 < p) : False := by
  obtain ⟨⟨_,hp2⟩,⟨_,hq2⟩,_,hr2⟩ := f.primes
  obtain ⟨hpq,hpr,hqr⟩ := f.coprimes
  have hm := f.max_lt
  have hq := f.pq
  apply f.against_pair (M:=p*q*r) (F:=2^22) (G:=6) (N:=2^23) hr
    (by exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) f.primes.2.2.1.pos)
    ((hp2.mul_left hq2).mul_left hr2) (dvd_mul_left _ _) (by decide)
  · exact (Nat.mul_le_mul_right (2^23) (Nat.mul_le_mul (Nat.mul_le_mul
      (show p ≤ 2^42 by omega) (show q ≤ 2^42 by omega)) hm.le)).trans (by decide)
  · exact .inr ⟨q*r,by ring,hpq.mul_right hpr,hp.le,by omega⟩
  exact .inr ⟨p*r,by ring,hpq.symm.mul_right hqr,by omega,le_rfl⟩

theorem ratio : r ≤ 36*q := by
  by_contra! hr
  rcases le_or_gt p (2^23) with h|h
  · exact f.ratio_small hr h
  exact f.ratio_large hr h
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def pegs (q r F G : ℕ) : Finset ℕ :=
    insert 0 (((Icc 1 F).image (q*·)) ∪ ((Icc 1 G).image (r*·)))

theorem peg_count (q r F G : ℕ) : (pegs q r F G).card ≤ F+G+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (by simp [Nat.card_Icc]))
    (card_image_le.trans (by simp [Nat.card_Icc]))

theorem peg_of_dvd (hd : q ∣ i) (hi : 0 < i) (hb : i ≤ F*q) :
    i ∈ (Icc 1 F).image (q*·) := by
  obtain ⟨j,rfl⟩ := hd
  have hq : 0 < q := Nat.pos_of_mul_pos_right hi
  rw [mul_comm F q] at hb
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hi,
    Nat.le_of_mul_le_mul_left hb hq⟩,rfl⟩

theorem slot_diff (hc : p.Coprime 10) (ht : p ∣ X t) (hi : p ∣ X i) (hl : t ≤ i) :
    p ∣ i-t :=
  x_time_mod hl hc ((Nat.modEq_zero_iff_dvd.mpr ht).trans (Nat.modEq_zero_iff_dvd.mpr hi).symm)

def nextOffset (p j : ℕ) := p*(j/p+1)

theorem exact_offset (hp : 0 < p) (hi : p ∣ i) (hj : j < i) (hu : i ≤ j+p) :
    i = nextOffset p j := by
  obtain ⟨w,rfl⟩ := hi
  have he : j/p < w := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm])
  have hh : w-1 ≤ j/p := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm,Nat.mul_sub,mul_one];omega)
  unfold nextOffset
  rw [show j/p+1=w by omega]

def shadowSlots (t M p A N : ℕ) (E : Finset ℕ) := (range N).filter fun l =>
    ∃ j ∈ E, p*A ∣ X (t+M*l+nextOffset p j)

theorem unique_shadow (hp : 0 < p) (hc : (p*A).Coprime 10) (hM : M=p*v) (hv : A.Coprime v)
    (hi : i < A) (hk : k < A)
    (h1 : p*A ∣ X (t+M*i+j)) (h2 : p*A ∣ X (t+M*k+j)) : i=k := by
  have aux (u w : ℕ) (hu : u < w) (hw : w < A)
      (h3 : p*A ∣ X (t+M*u+j)) (h4 : p*A ∣ X (t+M*w+j)) : False := by
    have hl := Nat.mul_le_mul_left M hu.le
    have hd := slot_diff hc h3 h4 (by omega)
    rw [show t+M*w+j-(t+M*u+j)=M*(w-u) by rw [Nat.mul_sub];omega,hM,mul_assoc] at hd
    have hh := hv.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hp hd)
    have := Nat.le_of_dvd (by omega) hh
    omega
  rcases lt_trichotomy i k with h|h|h
  · exact (aux i k h hk h1 h2).elim
  · exact h
  exact (aux k i h hi h2 h1).elim

theorem shadow_count (t : ℕ) (E : Finset ℕ) (hp : 0 < p) (hc : (p*A).Coprime 10)
    (hM : M=p*v) (hv : A.Coprime v) (hn : N ≤ A) :
    (shadowSlots t M p A N E).card ≤ E.card := by
  let R := shadowSlots t M p A N E
  have hh : ∀ i ∈ R, ∃ j ∈ E, p*A ∣ X (t+M*i+nextOffset p j) :=
    fun i hi => (mem_filter.mp hi).2
  choose! f hf hf' using hh
  apply card_le_card_of_injOn f
  · exact fun i hi => hf i hi
  intro i hi k hk he
  have hk' := hf' k hk
  rw [←he] at hk'
  exact unique_shadow hp hc hM hv ((mem_range.mp (mem_filter.mp hi).1).trans_le hn)
    ((mem_range.mp (mem_filter.mp hk).1).trans_le hn) (hf' i hi) hk'
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def CommonSlot (t p q r : ℕ) := p ∣ X t ∧ q ∣ X t ∧ r ∣ X t

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem previous_peg (ht : CommonSlot t p q r) (hu : b ≤ t)
    (hi : i ∈ events b n) (_hti : t < i) (hp : p ∣ g i)
    (hq : i ≤ t+F*q) (hr : i ≤ t+G*r) :
    prevJump b n i-t ∈ pegs q r F G := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  have hlt : prevJump b n i < i := (previousAt_bound _ hl).2
  by_cases he : prevJump b n i ≤ t
  · rw [Nat.sub_eq_zero_of_le he];exact mem_insert_self _ _
  obtain ⟨hc,hw⟩ := f.chain.previous_candidate hl hn.le
  have hj := hc.resolve_left (by omega)
  have ha := f.chain.neighbors_coprime hj hw
  have hm := Nat.minFac_dvd (g (prevJump b n i))
  rw [pegs,mem_insert,mem_union]
  right
  rcases f.least hj with h|h|h <;> rw [h] at hm
  · exact (f.primes.1.1.coprime_iff_not_dvd.mp (ha.of_dvd_left hp) hm).elim
  · exact .inl (peg_of_dvd (slot_diff f.primes.2.1.2 ht.2.1 (hm.trans (Nat.gcd_dvd_right _ _))
      (by omega)) (by omega) (by omega))
  exact .inr (peg_of_dvd (slot_diff f.primes.2.2.2 ht.2.2 (hm.trans (Nat.gcd_dvd_right _ _))
    (by omega)) (by omega) (by omega))

theorem peg_position (ht : CommonSlot t p q r)
    (hi : i ∈ events b n) (hti : t < i) (hp : p ∣ g i) :
    t+nextOffset p (prevJump b n i-t)=i := by
  have hh := (f.chain.wait_minFac hi).trans (Nat.minFac_le_of_dvd f.primes.1.1.one_lt hp)
  change i-prevJump b n i ≤ p at hh
  have he : prevJump b n i < i := (previousAt_bound _ (mem_events.mp hi).1.1).2
  have hd := slot_diff f.primes.1.2 ht.1 (hp.trans (Nat.gcd_dvd_right _ _)) hti.le
  rw [←exact_offset f.primes.1.1.pos hd (by omega : prevJump b n i-t < i-t) (by omega)]
  omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

structure ChosenSlot (b n t p q r A D : ℕ) : Prop where
  base : b ≤ t
  finish : t+D < prevJump b n n
  common : CommonSlot t p q r
  small : ∀ i ∈ events b n, t < i → i ≤ t+D → ¬p*A ∣ g i
  mid : ∀ i, t < i → i ≤ t+D → ¬q^2 ∣ X i
  top : ∀ i, t < i → i ≤ t+D → ¬r^2 ∣ X i

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem pick (t : ℕ) (ha : A.Coprime 10) (hav : A.Coprime (q*r))
    (hn : 2*(F+G)+1 < N) (hnq : N ≤ q) (hna : N ≤ A) :
    ∃ i < N, i ∉ shadowSlots t (p*(q*r)) p A N (pegs q r F G) ∧
      i ∉ barred t (p*(q*r)) q N F ∧ i ∉ barred t (p*(q*r)) r N G := by
  obtain ⟨⟨hp,hp'⟩,⟨_,hq⟩,_,hr⟩ := f.primes
  obtain ⟨hpq,hpr,hqr⟩ := f.coprimes
  let M := p*(q*r)
  let B := shadowSlots t M p A N (pegs q r F G)
  let Q := barred t M q N F
  let R := barred t M r N G
  have hb : B.card ≤ F+G+1 :=
    (shadow_count t _ hp.pos (hp'.mul_left ha) rfl hav hna).trans (peg_count ..)
  have hq' : Q.card ≤ F := barred_card t F hq (show M=q*(p*r) by unfold M;ring)
    (hpq.symm.mul_right hqr) hnq
  have hr' : R.card ≤ G := barred_card t G hr (show M=r*(p*q) by unfold M;ring)
    (hpr.symm.mul_right hqr.symm) (hnq.trans f.qr.le)
  have hh : ¬range N ⊆ B ∪ (Q ∪ R) := by
    intro he
    have h1 := (card_le_card he).trans (card_union_le _ _)
    have h2 := card_union_le Q R
    rw [card_range] at h1
    omega
  obtain ⟨i,hi,hj⟩ := not_subset.mp hh
  simp only [mem_union,not_or] at hj
  exact ⟨i,mem_range.mp hi,hj⟩

theorem choose_slot (hn : 2*(F+G)+1 < N) (hnq : N ≤ q) (hna : N ≤ p^k)
    (hn' : N ≤ 2^18) (hq : D ≤ F*q) (hr : D ≤ G*r) (hd : D ≤ 2^160) :
    ∃ t, ChosenSlot b n t p q r (p^k) D := by
  obtain ⟨⟨hp,hp'⟩,⟨hq1,hq'⟩,hr1,hr'⟩ := f.primes
  obtain ⟨hpq,hpr,hqr⟩ := f.coprimes
  let M := p*(q*r)
  obtain ⟨u,hu,hu',hdv⟩ := X_root b (Nat.mul_pos hp.pos (Nat.mul_pos hq1.pos hr1.pos))
    (hp'.mul_left (hq'.mul_left hr'))
  obtain ⟨j,hj,he,h1,h2⟩ := f.pick u (hp'.pow_left k) ((hpq.mul_right hpr).pow_left k) hn hnq hna
  let t := u+M*j
  have ht : M ∣ X t := X_add_multiple hdv j
  have h0 : b ≤ t := hu.trans (Nat.le_add_right ..)
  have hs : CommonSlot t p q r := ⟨(dvd_mul_right _ _).trans ht,
    (dvd_mul_of_dvd_right (dvd_mul_right _ _) p).trans ht,
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) p).trans ht⟩
  have hm := f.max_lt
  have hv : M*N ≤ 2^160 := by
    have := f.pq
    have := f.qr
    exact (Nat.mul_le_mul (Nat.mul_le_mul (show p ≤ 2^47 by omega)
      (Nat.mul_le_mul (show q ≤ 2^47 by omega) hm.le)) hn').trans (by decide)
  have htime : t+D < prevJump b n n := by
    have hh := Nat.mul_le_mul_left M hj
    rw [Nat.mul_succ] at hh
    have := f.duration
    change u < b+M at hu'
    unfold t
    omega
  refine ⟨t,h0,htime,hs,?_,?_,?_⟩
  · intro i hi hi' hi'' ha
    have hl := (dvd_mul_right _ _).trans ha
    have hw := f.previous_peg hs h0 hi hi' hl (by omega : i ≤ t+F*q) (by omega : i ≤ t+G*r)
    apply he
    refine mem_filter.mpr ⟨mem_range.mpr hj,_,hw,?_⟩
    change p*p^k ∣ X (t+_)
    rw [f.peg_position hs hi hi' hl]
    exact ha.trans (Nat.gcd_dvd_right _ _)
  · intro i hi hi'
    exact no_square hq' hs.2.1 hj h1 hi (by change i ≤ t+F*q;omega)
  intro i hi hi'
  exact no_square hr' hs.2.2 hj h2 hi (by change i ≤ t+G*r;omega)
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem fill (ht : b ≤ t) (hd : t+k*r < prevJump b n n) :
    k ≤ J (t+k*r+1)-J (t+1) := by
  obtain ⟨i,hi,h1,h2⟩ := f.chain.first_from (show b < t+k*r+1 by omega) hd
  have h3 := f.short_wait hi
  change i-prevJump b n i ≤ r at h3
  by_contra! hh
  have hl : t < prevJump b n i := by
    have := Nat.mul_le_mul_right r (show 1 ≤ k by omega)
    omega
  have hm := (mem_events.mp hi).1
  have hj := (f.chain.previous_candidate hm.1 hm.2.le).1.resolve_left (by omega)
  have hv : prevJump b n i-t ≤ (J (prevJump b n i+1)-J (t+1))*r := by
    apply f.chain.prev_time ht hj hl
    intro j h h' hg
    have := f.least (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩)
    have := f.pq
    have := f.qr
    omega
  have := jmono (show prevJump b n i+1 ≤ t+k*r+1 by omega)
  have hh' := Nat.mul_le_mul_right r (show J (prevJump b n i+1)-J (t+1)+1 ≤ k by omega)
  rw [Nat.succ_mul] at hh'
  omega

theorem wide_word (ht : b ≤ t) (hd : t+k*r < prevJump b n n) :
    ∃ l, Word (C (t+k*r+1)) l ∧ k ≤ l.length ∧
      ∀ x ∈ l, ∃ i ∈ events b n, t < i ∧ i ≤ t+k*r ∧ x=g i := by
  have hh : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  obtain ⟨l,h,hl,he⟩ := f.chain.word_between (by omega : b < t+1)
    (by omega : t+1 ≤ t+k*r+1) (by omega)
  refine ⟨l,h,hl.symm ▸ f.fill ht hd,?_⟩
  intro x hx
  obtain ⟨i,h1,h2,h3,h4⟩ := he x hx
  exact ⟨i,mem_events.mpr ⟨⟨by omega,by omega⟩,h3⟩,h1,by omega,h4⟩

theorem reduced (hs : ChosenSlot b n t p q r (p^k) D) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+D) {x : ℕ} (hx : x.Prime) {a : ℕ}
    (ha : a ≠ 0) (hd : x^a ∣ g i) :
    (x=p ∧ a ≤ k) ∨ (x=q ∧ a=1) ∨ (x=r ∧ a=1) := by
  have ht := hd.trans (size_X i)
  rcases f.letter hi hx ((dvd_pow_self x ha).trans hd) with h|h|h <;> subst x
  · left;refine ⟨rfl,?_⟩
    by_contra! h
    apply hs.small i hi h1 h2
    rw [←pow_succ']
    exact (pow_dvd_pow p h).trans hd
  · right;left;refine ⟨rfl,?_⟩
    by_contra h
    exact hs.mid i h1 h2 ((pow_dvd_pow q (show 2 ≤ a by omega)).trans ht)
  right;right;refine ⟨rfl,?_⟩
  by_contra h
  exact hs.top i h1 h2 ((pow_dvd_pow r (show 2 ≤ a by omega)).trans ht)

end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

theorem no_product (ht : p ∣ X t) (hu : q ∣ X t) (hc : p.Coprime q) (h1 : t < i)
    (h2 : i ≤ t+D) (h3 : D < p*q) (hp : p ∣ g i) (hq : q ∣ g i) : False := by
  have hm := hc.mul_dvd_of_dvd_of_dvd ht hu
  have he := slot_separation h1 ((x_coprime t).of_dvd_left hm) hm
    ((hc.mul_dvd_of_dvd_of_dvd hp hq).trans (size_X _))
  omega

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem distinct_free (hs : ChosenSlot b n t p q r (p^1) D) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+D) (h3 : D < p*q) :
    g i = p ∨ g i = q ∨ g i = r := by
  have hx : g i = (g i).minFac := by
    apply Nat.dvd_antisymm _ (Nat.minFac_dvd _)
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro x a hx ha
    by_cases he : a = 0
    · simp [he]
    have hh := f.reduced hs hi h1 h2 hx he ha
    have h : a=1 := by omega
    rw [h,pow_one] at ha ⊢
    have hd := Nat.minFac_dvd (g i)
    have hm := f.least hi
    have hk := hs.common
    have hpq := no_product hk.1 hk.2.1 f.coprimes.1 h1 h2 h3
    have hpr := no_product hk.1 hk.2.2 f.coprimes.2.1 h1 h2
      (h3.trans_le (Nat.mul_le_mul_left p f.qr.le))
    have hqr := no_product hk.2.1 hk.2.2 f.coprimes.2.2 h1 h2
      (h3.trans_le (Nat.mul_le_mul f.pq.le f.qr.le))
    rcases hh with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rcases hm with h|h|h <;> rw [h] at hd ⊢ <;>
      first | exact dvd_refl _ | contradiction | solve_by_elim
  rw [hx]
  exact f.least hi

theorem baseline (hq : 890 ≤ q) (hp : 890 ≤ p^k) :
    ∃ t, ChosenSlot b n t p q r (p^k) (12*r) := by
  have := f.ratio
  have := f.max_lt
  exact f.choose_slot (F:=432) (G:=12) (by decide) hq hp (by decide) (by omega) le_rfl (by omega)

theorem least_small : p < 890 := by
  by_contra! h
  have hq := h.trans f.pq.le
  obtain ⟨t,hs⟩ := f.baseline (k:=1) hq (by simpa using h)
  obtain ⟨l,hw,hl,he⟩ := f.wide_word hs.base hs.finish
  have hm : 12*r < p*q := by
    have := f.ratio
    have := Nat.mul_le_mul_right q h
    omega
  have hh : l.length ≤ 11 := by
    apply hw.three_length (S:={p,q,r})
    · intro x hx
      obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
      simpa using f.distinct_free hs hi h1 h2 hm
    · have := f.pq
      have := f.qr
      rw [card_insert_of_notMem (by simp;omega),card_pair f.qr.ne]
    intro x hx
    simp at hx
    have := f.qr
    omega
  omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

structure Center (q r A w d e : ℕ) : Prop where
  pos : 1 ≤ w
  bound : w ≤ A
  left : d ≤ A
  right : e ≤ A
  nl : d ≠ 4
  nr : e ≠ 4
  mixed : w ≠ 1 → d=0 ∧ e=0
  div : r ∣ q*w+d+e-2

theorem Center.flip (H : Center q r A w d e) : Center q r A w e d :=
  ⟨H.pos,H.bound,H.right,H.left,H.nr,H.nl,fun h => (H.mixed h).symm,by
    rw [show q*w+e+d-2=q*w+d+e-2 by omega];exact H.div⟩

theorem small_multiple (hp : 0 < x) (hd : y ∣ x) (hu : x < 2*y) : x=y := by
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := Nat.pos_of_mul_pos_left hp
  by_cases he : j=1
  · simp [he]
  have hh := Nat.mul_le_mul_left y (show 2 ≤ j by omega)
  omega

theorem no_pure (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 d e) (I : Center r q A 1 e f) : False := by
  have hd := H.left
  have he := H.right
  have hf := I.right
  have ha := H.div
  have hb := I.div
  rw [mul_one] at ha hb
  have hh := small_multiple (by omega) ha (by omega)
  have := small_multiple (by omega) hb (by omega)
  exact H.nl (by omega)

theorem no_mixed (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A w d e) (I : Center r q A 1 e f) (hw : w ≠ 1) (hf : f=0) :
    False := by
  obtain ⟨rfl,rfl⟩ := H.mixed hw
  subst f
  have hh : r ∣ q*w-2 := by simpa using H.div
  have hi : q ∣ r-2 := by simpa using I.div
  obtain ⟨m,hm⟩ := hi
  have hp := H.pos
  have hu := H.bound
  have h0 := Nat.mul_le_mul_left q hp
  have ha := Nat.le_of_dvd (show 0 < q*w-2 by omega) hh
  have hb : m ≤ w := Nat.le_of_mul_le_mul_left (by omega : q*m ≤ q*w) (by omega)
  have hc : r ∣ 2*(w+m) := by
    have hd := Nat.dvd_sub (dvd_mul_right r w) (dvd_mul_of_dvd_right hh m)
    rw [Nat.mul_sub,show m*(q*w)=q*m*w by ring,←hm,Nat.sub_mul] at hd
    have := Nat.mul_le_mul_right w (show 2 ≤ r by omega)
    rwa [show r*w-(r*w-2*w-m*2)=2*(w+m) by
      have := Nat.mul_le_mul_left m (show 2 ≤ q*w by omega)
      rw [show m*(q*w)=q*m*w by ring,←hm,Nat.sub_mul] at this;omega] at hd
  have := Nat.le_of_dvd (by omega) hc
  omega

theorem no_mixed_other (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A 1 e f) (he : e=0) (hf : f=0) : False := by
  have hh : r ∣ q-2 := by simpa [he,hf] using H.div
  have := Nat.le_of_dvd (by omega) hh
  omega

end Stripe
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

theorem no_four (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (H : Center q r A x d e) (I : Center r q A y e f) (J : Center q r A z f h)
    (K : Center r q A w h j) (h1 : x=1 ∨ y=1) (h2 : y=1 ∨ z=1) (_h3 : z=1 ∨ w=1) :
    False := by
  by_cases hx : x=1
  · subst x
    have hy : y ≠ 1 := by rintro rfl;exact no_pure hq hr H I
    have hz := h2.resolve_left hy
    subst z
    have hw : w ≠ 1 := by rintro rfl;exact no_pure hq hr J K
    exact no_mixed_other hq hr J (I.mixed hy).2 (K.mixed hw).1
  have hy := h1.resolve_left hx
  subst y
  have hz : z ≠ 1 := by rintro rfl;exact no_pure hq hr J.flip I.flip
  exact no_mixed hq hr H I hx (J.mixed hz).1

def Coeff (p A w : ℕ) := 1 ≤ w ∧ w ≤ A ∧ (w=1 ∨ p ∣ w)
def Light (p A x : ℕ) := p ∣ x ∧ x ≤ A
def Regular (p q r A x : ℕ) := Light p A x ∨
  ∃ w, Coeff p A w ∧ (x=q*w ∨ x=r*w)

theorem Regular.flip (H : Regular p q r A x) : Regular p r q A x := by
  rcases H with h|⟨w,hw,h⟩
  · exact .inl h
  exact .inr ⟨w,hw,h.symm⟩

theorem Coeff.mult (H : Coeff p A w) (hw : w ≠ 1) (q : ℕ) : p ∣ q*w :=
  dvd_mul_of_dvd_right (H.2.2.resolve_left hw) _

theorem separate (hp : 1 < p) (h : Word c (x::y::l)) (hx : p ∣ x) (hy : p ∣ y) :
    False := hp.ne' ((Nat.coprime_self _).mp ((h.coprime.of_dvd_left hx).of_dvd_right hy))

structure AtBig (p q r A c x : ℕ) (l : List ℕ) : Prop where
  coeff : Coeff p A x
  word : Word c (q*x::l)
  rest : ∀ y ∈ l, Regular p q r A y

theorem begin_big (hp : 1 < p) (hw : Word c l) (hlen : 2 ≤ l.length)
    (hf : ∀ y ∈ l, Regular p q r A y) :
    ∃ u x s, l.length ≤ s.length+2 ∧
      (AtBig p q r A u x s ∨ AtBig p r q A u x s) := by
  have aux {c y : ℕ} {l : List ℕ} (h : Word c (y::l)) (hh : ∀ z ∈ l, Regular p q r A z)
      (hb : ∃ w, Coeff p A w ∧ (y=q*w ∨ y=r*w)) :
      ∃ x, AtBig p q r A c x l ∨ AtBig p r q A c x l := by
    obtain ⟨w,hw,rfl|rfl⟩ := hb
    · exact ⟨w,.inl ⟨hw,h,hh⟩⟩
    exact ⟨w,.inr ⟨hw,h,fun z hz => (hh z hz).flip⟩⟩
  match l with
  | [] | [_] => simp at hlen
  | y::z::l =>
    rcases hf y (by simp) with hy|hy
    · have hz := (hf z (by simp)).resolve_left (fun hz => separate hp hw hy.1 hz.1)
      obtain ⟨x,hx⟩ := aux hw.next (fun a ha => hf a (by simp [ha])) hz
      exact ⟨_,x,l,by simp,hx⟩
    obtain ⟨x,hx⟩ := aux hw (fun a ha => hf a (by simp [ha])) hy
    exact ⟨_,x,z::l,by simp,hx⟩

end Stripe
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

structure Hop (A q x y c u d : ℕ) : Prop where
  shift : u=c+10*(q*x-1)+10*d
  limit : d ≤ A
  bad : d ≠ 4
  left : x ≠ 1 → d=0
  right : y ≠ 1 → d=0
  either : x=1 ∨ y=1

theorem AtBig.step (H : AtBig p q r A c x l) (hp : 1 < p)
    (hq : A+1 < q) (hn : 2 ≤ l.length) :
    ∃ u y s d, l.length ≤ s.length+2 ∧ Hop A q x y c u d ∧ AtBig p r q A u y s := by
  have hw := H.word
  have hf := H.rest
  have hg := H.coeff
  match l with
  | [] | [_] => simp at hn
  | z::w::s =>
    rcases hf z (by simp) with hz|⟨y,hy,hz⟩
    · have hh := (hf w (by simp)).resolve_left (fun hw' => separate hp hw.next hz.1 hw'.1)
      have ho := hw.next.first_odd
      have ht := hw.next.first
      have hu := hz.2
      have hv : z ≠ 5 := by
        intro he
        have := (Trio.incoming hw.next).2.2.1
        rw [he] at this
        exact absurd this (by decide)
      have hx : x=1 := by
        by_contra hn
        exact separate hp hw (hg.mult hn _) hz.1
      obtain ⟨y,hy,h|h⟩ := hh
      · subst w
        have hd := hw.congruent_two (dvd_mul_right q x) (dvd_mul_right q y)
        have := Nat.le_of_dvd (show 0 < z-2 by omega) hd
        omega
      subst w
      have hy' : y=1 := by
        by_contra hn
        exact separate hp hw.next hz.1 (hy.mult hn _)
      exact ⟨_,y,s,z-1,by simp,⟨rfl,by omega,by omega,by simp [hx],by simp [hy'],.inl hx⟩,
        hy,hw.next.next,fun a ha => (hf a (by simp [ha])).flip⟩
    rcases hz with h|h
    · subst z
      exact (separate (by omega : 1 < q) hw (dvd_mul_right _ _) (dvd_mul_right _ _)).elim
    subst z
    have he : x=1 ∨ y=1 := by
      by_contra! he
      exact separate hp hw (hg.mult he.1 _) (hy.mult he.2 _)
    exact ⟨_,y,w::s,0,by simp,⟨by simp,by omega,by decide,fun _ => rfl,fun _ => rfl,he⟩,
      hy,hw.next,fun a ha => (hf a (by simp [ha])).flip⟩

theorem center_of (H : AtBig p r q A c x l) (I : AtBig p q r A u y s)
    {t : List ℕ} (J : AtBig p r q A v z t) (h : Hop A r x y c u d) (i : Hop A q y z u v e) :
    Center q r A y d e := by
  refine ⟨I.coeff.1,I.coeff.2.1,h.limit,i.limit,h.bad,i.bad,
    fun he => ⟨h.right he,i.left he⟩,?_⟩
  obtain ⟨h0,_,hc,hd⟩ := Trio.incoming H.word
  have hh := (dvd_mul_right r x).trans hd
  have hi := (dvd_mul_right r z).trans (Trio.incoming J.word).2.1
  have he := Nat.dvd_sub hi hh
  have ha := h.shift
  have hb := i.shift
  have hy := I.word.first
  rw [show v-10-(c+10*(r*x-1))=10*(q*y+d+e-2) by omega] at he
  exact (hc.of_dvd_left (dvd_mul_right _ _)).dvd_of_dvd_mul_left he
end Stripe
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

theorem AtBig.short (H : AtBig p q r A c x l) (hp : 1 < p)
    (hh : (4*A+10 < q ∧ q+2 ≤ r) ∨ (4*A+10 < r ∧ r+2 ≤ q)) :
    l.length < 10 := by
  by_contra! hn
  obtain ⟨_,_,_,_,h1,hx,I⟩ := H.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,h2,hy,J⟩ := I.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,h3,hz,K⟩ := J.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,h4,hw,L⟩ := K.step hp (by omega) (by omega)
  obtain ⟨_,_,_,_,_,hv,M⟩ := L.step hp (by omega) (by omega)
  have ha := center_of H I J hx hy
  have hb := center_of I J K hy hz
  have hc := center_of J K L hz hw
  have hd := center_of K L M hw hv
  rcases hh with ⟨hq,hr⟩|⟨hr,hq⟩
  · exact no_four hq hr hd.flip hc.flip hb.flip ha.flip
      hw.either.symm hz.either.symm hy.either.symm
  exact no_four hr hq ha hb hc hd hy.either hz.either hw.either

theorem short (hp : 1 < p) (hq : 4*A+10 < q) (hr : q+2 ≤ r)
    (hw : Word c l) (hf : ∀ y ∈ l, Regular p q r A y) : l.length < 12 := by
  by_contra! hl
  obtain ⟨u,x,s,hs,h|h⟩ := begin_big hp hw (by omega) hf
  · have := h.short hp (.inl ⟨hq,hr⟩)
    omega
  have := h.short hp (.inr ⟨hq,hr⟩)
  omega
end Stripe
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

theorem power_coeff (hp : p.Prime) (hd : i ∣ p^k) : Stripe.Coeff p (p^k) i := by
  have hh := pow_pos hp.pos k
  refine ⟨Nat.pos_of_dvd_of_pos hd hh,Nat.le_of_dvd hh hd,?_⟩
  obtain ⟨a,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  by_cases ha : a=0
  · left;simp [ha]
  exact .inr (dvd_pow_self p ha)

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem regular (hs : ChosenSlot b n t p q r (p^k) D) (hd : D < q*r)
    (hi : i ∈ events b n) (h1 : t < i) (h2 : i ≤ t+D) :
    Stripe.Regular p q r (p^k) (g i) := by
  have hnr := no_product hs.common.2.1 hs.common.2.2 f.coprimes.2.2 h1 h2 hd
  have aux (w : ℕ) (hq : q ∣ g i → q ∣ w) (hr : r ∣ g i → r ∣ w) : g i ∣ w*p^k := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro x a hx ha
    by_cases he : a=0
    · simp [he]
    rcases f.reduced hs hi h1 h2 hx he ha with ⟨rfl,h⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
    · rw [pow_one] at ha ⊢;exact dvd_mul_of_dvd_left (hq ha) _
    rw [pow_one] at ha ⊢;exact dvd_mul_of_dvd_left (hr ha) _
  have hp := f.primes.1.1
  have hg := (mem_events.mp hi).2
  by_cases hq : q ∣ g i
  · have hv := aux q (fun _ => dvd_refl q) (fun hr => (hnr hq hr).elim)
    obtain ⟨w,hw⟩ := hq
    rw [hw] at hv
    exact .inr ⟨w,power_coeff hp (Nat.dvd_of_mul_dvd_mul_left f.primes.2.1.1.pos hv),.inl hw⟩
  by_cases hr : r ∣ g i
  · have hv := aux r (fun h => (hq h).elim) (fun _ => dvd_refl r)
    obtain ⟨w,hw⟩ := hr
    rw [hw] at hv
    exact .inr ⟨w,power_coeff hp (Nat.dvd_of_mul_dvd_mul_left f.primes.2.2.1.pos hv),.inr hw⟩
  have hv := aux 1 (fun h => (hq h).elim) (fun h => (hr h).elim)
  rw [one_mul] at hv
  have hh := power_coeff hp hv
  exact .inl ⟨hh.2.2.resolve_left hg.ne',hh.2.1⟩

theorem separation : q+2 ≤ r := by
  obtain ⟨_,⟨_,hq⟩,_,hr⟩ := f.primes
  have hq' : ¬2 ∣ q := fun h => absurd (hq.of_dvd_left h) (by decide)
  have hr' : ¬2 ∣ r := fun h => absurd (hr.of_dvd_left h) (by decide)
  have := f.qr
  omega

theorem medium (hq : 890 ≤ q) (hp : 890 ≤ p^k) : q ≤ 4*p^k+10 := by
  by_contra! h
  obtain ⟨t,hs⟩ := f.baseline hq hp
  obtain ⟨l,hw,hl,he⟩ := f.wide_word hs.base hs.finish
  have hm := Nat.mul_lt_mul_of_pos_right (show 12 < q by omega) f.primes.2.2.1.pos
  apply hl.not_gt
  apply Stripe.short f.primes.1.1.one_lt h f.separation hw
  intro x hx
  obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
  exact f.regular hs hm hi h1 h2

theorem middle_bound : q ≤ 4*(889*p)+10 := by
  have := f.order.1
  by_cases hq : 890 ≤ q
  · have hm : 890 ≤ higher p 889 := higher_gt f.primes.1.1.one_lt _
    have hh := f.medium hq hm
    have hu := higher_le p (show 0 < 889 by decide)
    unfold higher at hu
    omega
  omega

theorem compact : p < 890 ∧ q < 2^22 ∧ r < 2^27 := by
  have := f.least_small
  have := f.middle_bound
  have := f.ratio
  omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

theorem sole_peg {x y : ℕ} (h : y ∣ x) (hx : 0 < x) (hu : x < (F+1)*y) :
    x ∈ (Icc 1 F).image (y*·) := by
  obtain ⟨j,rfl⟩ := h
  rw [mul_comm] at hu
  have hj : j < F+1 := Nat.lt_of_mul_lt_mul_right hu
  exact mem_image.mpr ⟨j,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hx,by omega⟩,rfl⟩

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem solo_peg (ht : CommonSlot t p q r) (hu : b ≤ t)
    (hi : i ∈ events b n) (hp : p ∣ g i)
    (hq : i ≤ t+(F+1)*q) (hr : i ≤ t+(G+1)*r) :
    prevJump b n i-t ∈ pegs q r F G := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  have hlt : prevJump b n i < i := (previousAt_bound _ hl).2
  by_cases he : prevJump b n i ≤ t
  · rw [Nat.sub_eq_zero_of_le he];exact mem_insert_self _ _
  obtain ⟨hc,hw⟩ := f.chain.previous_candidate hl hn.le
  have hj := hc.resolve_left (by omega)
  have ha := f.chain.neighbors_coprime hj hw
  have hm := Nat.minFac_dvd (g (prevJump b n i))
  rw [pegs,mem_insert,mem_union]
  right
  rcases f.least hj with h|h|h <;> rw [h] at hm
  · exact (f.primes.1.1.coprime_iff_not_dvd.mp (ha.of_dvd_left hp) hm).elim
  · exact .inl (sole_peg (slot_diff f.primes.2.1.2 ht.2.1 (hm.trans (Nat.gcd_dvd_right _ _))
      (by omega)) (by omega) (by omega))
  exact .inr (sole_peg (slot_diff f.primes.2.2.2 ht.2.2 (hm.trans (Nat.gcd_dvd_right _ _))
    (by omega)) (by omega) (by omega))

theorem solo_select (u : ℕ) (hn : F+G+2 ≤ p^k) :
    ∃ j < F+G+2, j ∉ shadowSlots u (p*(q^2*r^2)) p (p^k) (F+G+2) (pegs q r F G) := by
  obtain ⟨hpq,hpr,_⟩ := f.coprimes
  let E := shadowSlots u (p*(q^2*r^2)) p (p^k) (F+G+2) (pegs q r F G)
  have ha : E.card ≤ F+G+1 := (shadow_count u _ f.primes.1.1.pos
    (f.primes.1.2.mul_left (f.primes.1.2.pow_left k)) rfl
    (((hpq.pow_right 2).mul_right (hpr.pow_right 2)).pow_left k) hn).trans (peg_count ..)
  by_cases he : range (F+G+2) ⊆ E
  · have := card_le_card he
    rw [card_range] at this
    omega
  obtain ⟨j,hj,he⟩ := not_subset.mp he
  exact ⟨j,mem_range.mp hj,he⟩
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem solo (hn : F+G+2 ≤ p^k) (hn' : F+G+2 ≤ 2^18)
    (hq : D ≤ (F+1)*q) (hr : D ≤ (G+1)*r) (hd : D < q^2) :
    ∃ t, ChosenSlot b n t p q r (p^k) D ∧ b+r ≤ t ∧ t+r ≤ prevJump b n n := by
  obtain ⟨⟨hp,hp'⟩,⟨hq1,hq'⟩,hr1,hr'⟩ := f.primes
  let M := p*(q^2*r^2)
  obtain ⟨u,hu,hu',hdv⟩ := X_root (b+r)
    (Nat.mul_pos hp.pos (Nat.mul_pos (pow_pos hq1.pos 2) (pow_pos hr1.pos 2)))
    (hp'.mul_left ((hq'.pow_left 2).mul_left (hr'.pow_left 2)))
  obtain ⟨j,hj,he⟩ := f.solo_select u hn
  let t := u+M*j
  have ht : M ∣ X t := X_add_multiple hdv j
  have h0 : b+r ≤ t := hu.trans (Nat.le_add_right ..)
  have hq2 : q^2 ∣ X t := (dvd_mul_of_dvd_right (dvd_mul_right _ _) p).trans ht
  have hr2 : r^2 ∣ X t := (dvd_mul_of_dvd_right (dvd_mul_left _ _) p).trans ht
  have hs : CommonSlot t p q r := ⟨(dvd_mul_right _ _).trans ht,
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq2,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hr2⟩
  obtain ⟨hp0,hq0,hr0⟩ := f.compact
  have hv : M*(F+G+2) ≤ 2^160 := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul hp0.le (Nat.mul_le_mul
      (Nat.pow_le_pow_left hq0.le 2) (Nat.pow_le_pow_left hr0.le 2))) hn').trans (by decide)
  have htime : t+D < prevJump b n n ∧ t+r ≤ prevJump b n n := by
    have hh := Nat.mul_le_mul_left M hj
    rw [Nat.mul_succ] at hh
    have := f.duration
    have := Nat.pow_le_pow_left hq0.le 2
    change u < b+r+M at hu'
    unfold t
    omega
  refine ⟨t,⟨by omega,htime.1,hs,?_,?_,?_⟩,h0,htime.2⟩
  · intro i hi hi' hi'' ha
    have hl := (dvd_mul_right _ _).trans ha
    have hw := f.solo_peg hs (by omega) hi hl (by omega : i ≤ t+(F+1)*q) (by omega : i ≤ t+(G+1)*r)
    apply he
    refine mem_filter.mpr ⟨mem_range.mpr hj,_,hw,?_⟩
    change p*p^k ∣ X (t+_)
    rw [f.peg_position hs hi hi' hl]
    exact ha.trans (Nat.gcd_dvd_right _ _)
  · intro i hi hi' ha
    have := slot_separation hi (hq'.pow_left 2) hq2 ha
    omega
  intro i hi hi' ha
  have := slot_separation hi (hr'.pow_left 2) hr2 ha
  have := Nat.pow_le_pow_left f.qr.le 2
  omega

theorem no_mix_start (ht : CommonSlot t p q r) (hu : b ≤ t) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) (hp : p ∣ g i) (hq : q ∣ g i) : False := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  have hj := slot_separation h1 f.primes.2.1.2 ht.2.1 (hq.trans (size_X i))
  have hm := (f.chain.wait_minFac hi).trans (Nat.minFac_le_of_dvd f.primes.1.1.one_lt hp)
  change i-prevJump b n i ≤ p at hm
  have hv : prevJump b n i < i := (previousAt_bound _ hl).2
  have := f.pq
  obtain ⟨ha,hb⟩ := f.chain.previous_candidate hl hn.le
  have he := ha.resolve_left (by omega)
  have hw := f.chain.neighbors_coprime he hb
  have hd := Nat.minFac_dvd (g (prevJump b n i))
  rcases f.least he with h|h|h <;> rw [h] at hd
  · exact f.primes.1.1.coprime_iff_not_dvd.mp (hw.of_dvd_left hp) hd
  · exact f.primes.2.1.1.coprime_iff_not_dvd.mp (hw.of_dvd_left hq) hd
  exact f.interior ht.2.2 (by omega) (by omega) hd
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem solo_size (hs : ChosenSlot b n t p q r (p^k) D) (hd : D < r)
    (hi : i ∈ events b n) (h1 : t < i) (h2 : i ≤ t+D) :
    g i ≤ max q (p^k) := by
  have := f.order.2
  have hw := f.regular hs (hd.trans_le (Nat.le_mul_of_pos_left r (by omega))) hi h1 h2
  rcases hw with h|⟨w,hw,h|h⟩
  · exact h.2.trans (le_max_right _ _)
  · have hq : q ∣ g i := ⟨w,h⟩
    have he : w=1 := by
      by_contra hn
      exact f.no_mix_start hs.common hs.base hi h1 (by omega) (h.symm ▸ hw.mult hn q) hq
    rw [h,he,mul_one]
    exact le_max_left _ _
  exact (f.interior hs.common.2.2 h1 (by omega) ⟨w,h⟩).elim

theorem tiny_power : ∃ k, 7 ≤ p^k ∧ p^k ≤ max q 9 := by
  by_cases hp : 7 ≤ p
  · exact ⟨1,by simpa using hp,by rw [pow_one];exact f.pq.le.trans (le_max_left ..)⟩
  obtain ⟨ha,hb⟩ := f.primes.1
  have := f.order.1
  have hh : p=3 := by
    interval_cases p <;> first | rfl | revert ha;decide | revert hb;decide
  exact ⟨2,by rw [hh];decide,by rw [hh];omega⟩

theorem ratio_tight : r ≤ 6*q ∨ (q=7 ∧ r ≤ 48) := by
  by_cases hr : r ≤ 6*q
  · exact .inl hr
  have hq := f.order.2
  obtain ⟨k,hk,hk'⟩ := f.tiny_power
  obtain ⟨t,hs,ht,hn⟩ := f.solo (F:=5) (G:=0) hk (by decide)
    (by omega : 6*q ≤ (5+1)*q) (by omega)
    (by rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hl := f.primes.2.2.1.one_lt
  have hm : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  have hd := hs.common.2.2
  have h1 := f.forced (by omega) ht (by omega) hd
  have h2 := f.forced (by omega) (by omega : b+r ≤ t+r) hn
    (by simpa using X_add_multiple hd 1)
  have h3 := f.chain.return_drift (by omega) (by omega) (by omega) hl f.primes.2.2.2 h1 h2
  have h4 := f.away (by omega : b ≤ t) (by omega : t < t+r) (by omega)
    (fun _ hi hj _ => f.interior hd hi hj)
  have hh := drift_card (p:=max q 9) (by omega : t+1 ≤ t+r) (by
    intro i hi hj hg
    have he : i ∈ events b n := mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩
    exact (f.solo_size hs (by omega) he hi (f.interior_span hd hs.base he hi hj)).trans
      (max_le (le_max_left _ _) hk'))
  have := Nat.mul_le_mul_right (max q 9-1) (show J (t+r)-J (t+1) ≤ 6 by omega)
  have ho : ¬2 ∣ q := fun h => absurd (f.primes.2.1.2.of_dvd_left h) (by decide)
  omega

theorem ratio_seven : r ≤ 7*q := by have := f.ratio_tight;omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def waitSum (l : List ℕ) := (l.map Nat.minFac).sum

@[simp] theorem waitSum_nil : waitSum [] = 0 := rfl
@[simp] theorem waitSum_cons (x : ℕ) (l : List ℕ) : waitSum (x::l) = x.minFac + waitSum l := by
  simp [waitSum]

theorem prev_restrict (hu : u ≤ v) (hv : prevJump b n v < u) :
    prevJump b n v = prevJump b n u := by
  induction v,hu using Nat.le_induction with
  | base => rfl
  | succ v h ih =>
    unfold prevJump at hv ⊢
    rw [previousAt.eq_2] at hv ⊢
    split at hv
    · omega
    rename_i hn
    rw [if_neg hn]
    exact ih hv

theorem Cycle.wait_sum {l : List ℕ} (h : Cycle b n) (hu : b < u) (ht : t ≤ n)
    (hr : Records u t l) : prevJump b n t+1 ≤ u+waitSum l := by
  induction hr with
  | start =>
    have hh : prevJump b n u < u := (previousAt_bound _ hu).2
    omega
  | @idle v l hr hg ih =>
    specialize ih (by omega)
    unfold prevJump
    rw [previousAt.eq_2,if_neg (by intro he;have := he.2.2;omega)]
    exact ih
  | @hit v l hr hg ih =>
    specialize ih (by omega)
    have hv := hu.trans_le hr.le
    have he : v ∈ events b n := mem_events.mpr ⟨⟨hv,ht⟩,hg⟩
    have hw := h.wait_minFac he
    change v-prevJump b n v ≤ (g v).minFac at hw
    unfold prevJump
    rw [previousAt.eq_2,if_pos ⟨hv,he,hg⟩,waitSum_cons]
    omega

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem timed_word (ht : b ≤ t) (hd : t+D < prevJump b n n) :
    ∃ l, Word (C (t+D+1)) l ∧ D < waitSum l+r ∧
      ∀ x ∈ l, ∃ i ∈ events b n, t < i ∧ i ≤ t+D ∧ x=g i := by
  have hh : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  obtain ⟨l,hr,hw⟩ := f.chain.full_record (by omega : b < t+1)
    (by omega : t+1 ≤ t+D+1) (by omega)
  refine ⟨l,hw,?_,?_⟩
  · obtain ⟨i,hi,h1,h2⟩ := f.chain.first_from (show b < t+D+1 by omega) hd
    have hv := f.short_wait hi
    change i-prevJump b n i ≤ r at hv
    rw [prev_restrict h1 h2] at hv
    have := f.chain.wait_sum (by omega) (by omega) hr
    omega
  intro x hx
  obtain ⟨i,h1,h2,h3,h4⟩ := hr.mem hx
  exact ⟨i,mem_events.mpr ⟨⟨by omega,by omega⟩,h3⟩,h1,by omega,h4⟩
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace Word
variable {c : ℕ} {l : List ℕ}

theorem peak_once (h : Word c l) (hp : 1<p) (hq : p<q) (hr : q<r) (h3 : 2*p+q < r)
    (hl : ∀ x ∈ l, x ≠ r → pairLetters p q x) : l.count r ≤ 1 := by
  by_contra! hh
  obtain ⟨a,b,rfl,ha⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<l.count r))
  rw [List.count_append,List.count_eq_zero_of_not_mem ha,List.count_cons_self] at hh
  obtain ⟨u,d,rfl,hu⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<b.count r))
  have := h.split.2.peak_forms hp hq hr
    (fun x hx => hl x (by simp [hx]) (by rintro rfl;contradiction))
  omega

theorem wait_peaks (h : Word c l) (hq : p<q) (hr : q<r)
    (hl : ∀ x ∈ l, x ≠ r → pairLetters p q x) :
    waitSum l ≤ l.length*q + l.count r*(r-q) := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    specialize ih h.next (fun y hy => hl y (by simp [hy]))
    have hx := Nat.minFac_le_of_dvd h.first (dvd_refl x)
    rw [waitSum_cons,List.length_cons,Nat.succ_mul]
    by_cases he : x=r
    · subst x
      rw [List.count_cons_self,Nat.succ_mul]
      omega
    have hh := hl x (by simp) he
    unfold pairLetters at hh
    rw [List.count_cons_of_ne he]
    omega

theorem peak_total (h : Word c l) (hq : p<q) (hr : q<r)
    (hl : ∀ x ∈ l, x ≠ r → pairLetters p q x) (hc : l.count r ≤ k) :
    waitSum l ≤ ((k+1)*4-1)*q + k*(r-q) := by
  have he : ∀ x ∈ l, x ∈ ({p,q,r}:Finset ℕ) := by
    intro x hx
    by_cases hh : x=r
    · simp [hh]
    have := hl x hx hh
    simp [pairLetters] at this ⊢
    tauto
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ ({p,q,r}:Finset ℕ).erase r) → u.length+1 ≤ 4 := by
    intro d u hu ha
    have h3 := hu.size {p,q} (by
      intro x hx
      obtain ⟨hne,hx'⟩ := mem_erase.mp (ha x hx)
      simp at hx' ⊢
      tauto)
    rw [card_pair hq.ne,show bound 2=3 by decide] at h3
    omega
  have hm := h.divide_at he hb
  exact (h.wait_peaks hq hr hl).trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ hc))
end Word
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem peak_conflict (hF : F+G+2 ≤ p) (hq : D ≤ (F+1)*q) (hr : D ≤ (G+1)*r)
    (hd : D < p*q) (hD : 3*r+9*q ≤ D ∨ (3*q < r ∧ 2*r+6*q ≤ D)) : False := by
  have hn := f.least_small
  have hh := hd.trans_le (by rw [sq];exact Nat.mul_le_mul_right q f.pq.le : p*q ≤ q^2)
  obtain ⟨t,hs,_,_⟩ := f.solo (k:=1) (by simpa using hF : F+G+2 ≤ p^1) (by omega) hq hr hh
  obtain ⟨l,hw,hl,he⟩ := f.timed_word hs.base hs.finish
  have hv : ∀ x ∈ l, x ≠ r → Word.pairLetters p q x := by
    intro x hx hne
    obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
    have := f.distinct_free hs hi h1 h2 hd
    unfold Word.pairLetters
    tauto
  have hp := f.primes.1.1.one_lt
  have hm := f.qr
  rcases hD with h|⟨h,h'⟩
  · have := hw.peak_total f.pq f.qr hv (hw.peak_twice hp f.pq f.qr hv)
    omega
  have := f.pq
  have := hw.peak_total f.pq f.qr hv (hw.peak_once hp f.pq f.qr (by omega) hv)
  omega

theorem first_bound : p < 25 := by
  by_contra! hp
  have := f.pq
  have := f.qr
  have hm := Nat.mul_le_mul_right q hp
  have hv : r ≤ 6*q := f.ratio_tight.resolve_right (by omega)
  by_cases hr : 3*q < r
  · exact f.peak_conflict (D:=2*r+6*q) (F:=17) (G:=3) (by omega)
      (by omega) (by omega) (by omega) (.inr ⟨hr,le_rfl⟩)
  have aux (u v : ℕ) (h1 : u+v+2 ≤ 25) (h2 : 3*r+9*q ≤ (u+1)*q)
      (h3 : 3*r+9*q ≤ (v+1)*r) : False :=
    f.peak_conflict (h1.trans hp) h2 h3 (by omega) (.inl le_rfl)
  by_cases h1 : 3*r ≤ 4*q
  · exact aux 12 11 (by decide) (by omega) (by omega)
  by_cases h2 : 3*r ≤ 5*q
  · exact aux 13 9 (by decide) (by omega) (by omega)
  by_cases h3 : r ≤ 2*q
  · exact aux 14 8 (by decide) (by omega) (by omega)
  by_cases h4 : 3*r ≤ 7*q
  · exact aux 15 7 (by decide) (by omega) (by omega)
  by_cases h5 : 3*r ≤ 8*q
  · exact aux 16 6 (by decide) (by omega) (by omega)
  exact aux 17 6 (by decide) (by omega) (by omega)
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

def PreClear (s p q A : ℕ) := ∀ i, s < i → i ≤ s+p+q → q ∣ X i →
    ∀ j, i < j → j ≤ i+p → p ∣ X j → ¬ p*A ∣ X j

theorem Cycle.after_event {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n)
    (hp : a.Prime) (ha : a ∣ g i) : i ≤ prevJump b n i+a := by
  have hh := (h.wait_minFac hi).trans (Nat.minFac_le_of_dvd hp.one_lt ha)
  change i-prevJump b n i ≤ a at hh
  omega

theorem Cycle.linked {a : ℕ} (h : Cycle b n) (hi : i ∈ events b n) (hs : b ≤ s)
    (hj : s < prevJump b n i) (hp : a.Prime) (ha : a ∣ g i) :
    prevJump b n i ∈ events b n ∧ prevJump b n i < i ∧ ¬a ∣ g (prevJump b n i) := by
  obtain ⟨hl,hn⟩ := (mem_events.mp hi).1
  obtain ⟨hh,hc⟩ := h.previous_candidate hl hn.le
  have he := hh.resolve_left (by omega)
  exact ⟨he,(previousAt_bound _ hl).2,
    hp.coprime_iff_not_dvd.mp ((h.neighbors_coprime he hc).of_dvd_left ha)⟩

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem small_power (hi : i ∈ events b n) (hq : ¬q ∣ g i) (hr : ¬r ∣ g i)
    (hp : ¬p*p^k ∣ X i) : g i ≤ p^k := by
  apply Nat.le_of_dvd (pow_pos f.primes.1.1.pos k)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro x a hx hd
  by_cases he : a=0
  · simp [he]
  have hh := (dvd_pow_self _ he).trans hd
  rcases f.letter hi hx hh with h|h|h <;> subst x
  · apply pow_dvd_pow
    by_contra! ha
    apply hp
    rw [←pow_succ']
    exact ((pow_dvd_pow p ha).trans hd).trans (size_X i)
  · exact (hq hh).elim
  exact (hr hh).elim

theorem outside_bound (hs : b ≤ s) (hclear : PreClear s p q (p^k)) (ha : p^k ≤ q)
    (hi : i ∈ events b n) (hsi : s < i)
    (hf : ∀ j, s < j → j ≤ i → ¬ r ∣ g j) :
    (q ∣ g i → i ≤ s+p+q) ∧ (p ∣ g i → i ≤ s+2*p+q) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    let j := prevJump b n i
    have hj0 : j < i := (previousAt_bound _ (mem_events.mp hi).1.1).2
    constructor
    · intro hq
      have hq' : i ≤ j+q := f.chain.after_event hi f.primes.2.1.1 hq
      by_cases hj : j ≤ s
      · omega
      obtain ⟨he,_,hne⟩ := f.chain.linked hi hs (show s < j by omega) f.primes.2.1.1 hq
      have hr := hf j (by omega) hj0.le
      have hp : p ∣ g j := by
        have hd := Nat.minFac_dvd (g j)
        rcases f.least he with h|h|h <;> change (g j).minFac = _ at h <;> rw [h] at hd
        · exact hd
        · exact (hne hd).elim
        exact (hr hd).elim
      let u := prevJump b n j
      have hp' : j ≤ u+p := f.chain.after_event he f.primes.1.1 hp
      by_cases hu : u ≤ s
      · omega
      obtain ⟨hu',hu0,hu1⟩ := f.chain.linked he hs (show s < u by omega) f.primes.1.1 hp
      have hut : u < j := hu0
      have hur := hf u (by omega) (by omega)
      have huq : q ∣ g u := by
        have hd := Nat.minFac_dvd (g u)
        rcases f.least hu' with h|h|h <;> change (g u).minFac = _ at h <;> rw [h] at hd
        · exact (hu1 hd).elim
        · exact hd
        exact (hur hd).elim
      have hb := (ih u (by omega) hu' (by omega) (fun x hx hx' => hf x hx (by omega))).1 huq
      have hh := hclear u (by omega) hb (huq.trans (size_X u)) j hut hp' (hp.trans (size_X j))
      have hsmall : g j ≤ p^k := f.small_power he hne hr hh
      have hw : Nearest b n u j i := ⟨he,hi,rfl,rfl⟩
      have hd := f.chain.return_drift (show b < u by omega) (hut.trans hj0)
        (mem_events.mp hi).1.2.le f.primes.2.1.1.one_lt f.primes.2.1.2 huq hq
      rw [hw.intermediate f.chain] at hd
      omega
    intro hp
    have hp' : i ≤ j+p := f.chain.after_event hi f.primes.1.1 hp
    by_cases hj : j ≤ s
    · omega
    obtain ⟨he,_,hne⟩ := f.chain.linked hi hs (show s < j by omega) f.primes.1.1 hp
    have hr := hf j (by omega) hj0.le
    have hq : q ∣ g j := by
      have hd := Nat.minFac_dvd (g j)
      rcases f.least he with h|h|h <;> change (g j).minFac = _ at h <;> rw [h] at hd
      · exact (hne hd).elim
      · exact hd
      exact (hr hd).elim
    have := (ih j hj0 he (by omega) (fun x hx hx' => hf x hx (by omega))).1 hq
    omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}


def firstTwo (d q : ℕ) : Finset ℕ := {q*(d/q+1),q*(d/q+2)}
theorem firstTwo_mem (h : p < q) (hi : d < i) (hj : i ≤ d+p+q) (hd : q ∣ i) :
    i ∈ firstTwo d q := by
  obtain ⟨k,rfl⟩ := hd
  have ha : d/q < k := (Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr (by rwa [mul_comm])
  have hb : k-2 ≤ d/q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    (by rw [mul_comm q k] at hj;rw [Nat.sub_mul];omega)
  rw [firstTwo,mem_insert,mem_singleton]
  rcases (show k=d/q+1 ∨ k=d/q+2 by omega) with h|h
  · exact .inl (by rw [h])
  exact .inr (by rw [h])

def earlyPegs (M q r : ℕ) := insert M (firstTwo M q ∪ firstTwo (M-r) q)
theorem early_card (M q r : ℕ) : (earlyPegs M q r).card ≤ 5 := by
  have aux (d : ℕ) : (firstTwo d q).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add (aux M) (aux (M-r)))) _)

def Guarded (w M p q r A : ℕ) := ∀ d ∈ earlyPegs M q r,
    ∀ j, w+d < j → j ≤ w+d+p → p ∣ X j → ¬ p*A ∣ X j

theorem guard_of_shadow (hp : 0 < p) (hc : p.Coprime 10) (hu : p ∣ X (u+M*i))
    (hi : i < 6) (he : i ∉ shadowSlots u M p A 6 (earlyPegs M q r)) :
    Guarded (u+M*i) M p q r A := by
  intro d hd j hj hb hdiv ha
  have hh := slot_diff hc hu hdiv (by omega)
  have hq := exact_offset hp hh (by omega : d < j-(u+M*i)) (by omega)
  apply he
  refine mem_filter.mpr ⟨mem_range.mpr hi,d,hd,?_⟩
  rwa [←hq,show u+M*i+(j-(u+M*i))=j by omega]

theorem Guarded.clear {w : ℕ} (hg : Guarded w M p q r A) (hp : p < q) (hc : q.Coprime 10)
    (hq : q ∣ X w) (hd : d=M ∨ d=M-r) : PreClear (w+d) p q A := by
  intro i hi hi' hq' j hj hj' he
  have hh := slot_diff hc hq hq' (by omega)
  have hv := firstTwo_mem hp (by omega : d < i-w) (by omega) hh
  have hpe : i-w ∈ earlyPegs M q r := by
    apply mem_insert_of_mem
    rw [mem_union]
    rcases hd with rfl|rfl
    · exact .inl hv
    exact .inr hv
  exact hg _ hpe j (by omega) (by omega) he
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

structure TwinSlot (b n t p q r A : ℕ) : Prop where
  left : b+r ≤ t
  right : t+r ≤ prevJump b n n
  common : CommonSlot t p q r
  square : q^2 ∣ X t
  before : PreClear (t-r) p q A
  after : PreClear t p q A
  start : ∀ j, t < j → j ≤ t+p → p ∣ X j → ¬p*A ∣ X j

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem twins (ha : 6 ≤ p^k) : ∃ t, TwinSlot b n t p q r (p^k) := by
  obtain ⟨⟨hp,hp'⟩,⟨hq1,hq'⟩,hr1,hr'⟩ := f.primes
  obtain ⟨hpq,hpr,_⟩ := f.coprimes
  let M := p*(q^2*r^2)
  have hm : 0 < M := Nat.mul_pos hp.pos (Nat.mul_pos (pow_pos hq1.pos 2) (pow_pos hr1.pos 2))
  have hq : q^2 ∣ M := dvd_mul_of_dvd_right (dvd_mul_right _ _) p
  have hr : r ∣ M := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) p)
  have hl := Nat.le_of_dvd hm hr
  obtain ⟨u,hu,hu',hdv⟩ := X_root b hm
    (hp'.mul_left ((hq'.pow_left 2).mul_left (hr'.pow_left 2)))
  let E := shadowSlots u M p (p^k) 6 (earlyPegs M q r)
  have he : E.card ≤ 5 := (shadow_count u _ hp.pos
    (hp'.mul_left (hp'.pow_left k)) (show M=p*(q^2*r^2) from rfl)
    (((hpq.pow_right 2).mul_right (hpr.pow_right 2)).pow_left k) ha).trans (early_card ..)
  have he' : ¬range 6 ⊆ E := by
    intro h
    have := card_le_card h
    rw [card_range] at this
    omega
  obtain ⟨i,hi,hni⟩ := not_subset.mp he'
  rw [mem_range] at hi
  let w := u+M*i
  have hw : M ∣ X w := X_add_multiple hdv i
  have ht : M ∣ X (w+M) := by simpa using X_add_multiple hw 1
  have hg := guard_of_shadow hp.pos hp' ((dvd_mul_right p (q^2*r^2)).trans hw) hi hni
  change Guarded w M p q r (p^k) at hg
  have hqt := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hq
  have hq0 := hqt.trans hw
  obtain ⟨hp0,hq2,hr0⟩ := f.compact
  have hv : M ≤ 2^110 := (Nat.mul_le_mul hp0.le (Nat.mul_le_mul
      (Nat.pow_le_pow_left hq2.le 2) (Nat.pow_le_pow_left hr0.le 2))).trans (by decide)
  have h0 : b ≤ w := hu.trans (Nat.le_add_right ..)
  refine ⟨w+M,by omega,?_,⟨(dvd_mul_right _ _).trans ht,hqt.trans ht,hr.trans ht⟩,hq.trans ht,
    ?_,hg.clear f.pq hq' hq0 (.inl rfl),hg M (mem_insert_self _ _)⟩
  · have := Nat.mul_le_mul_left M hi.le
    have := f.duration
    unfold w
    omega
  rw [show w+M-r=w+(M-r) by omega]
  exact hg.clear f.pq hq' hq0 (.inr rfl)

theorem guarded_fire (hr : q+2*p < r) (ht : b+r ≤ t) (hn : t ≤ prevJump b n n)
    (hd : r ∣ X t) (ha : p^k ≤ q) (hg : PreClear (t-r) p q (p^k)) : r ∣ g t := by
  by_contra he
  obtain ⟨i,hi,hit,hj⟩ := f.chain.first_from (by omega : b < t) hn
  have hh := f.short_wait hi
  change i-prevJump b n i ≤ r at hh
  have hf (j : ℕ) (h1 : t-r < j) (h2 : j ≤ i) : ¬r ∣ g j := by
    intro hjr
    have hx := hjr.trans (size_X j)
    have hc := f.primes.2.2.2
    rcases lt_trichotomy j t with h|rfl|h
    · have := slot_separation h hc hx hd
      omega
    · exact he hjr
    have := slot_separation h hc hd hx
    omega
  have hb := f.outside_bound (by omega) hg ha hi (by omega) hf
  have hm := Nat.minFac_dvd (g i)
  rcases f.least hi with h|h|h <;> rw [h] at hm
  · have := hb.2 hm
    omega
  · have := hb.1 hm
    omega
  exact hf i (by omega) le_rfl hm
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem twin_letter (hs : TwinSlot b n t p q r (p^k)) (ha : p^k ≤ q) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i < t+r) :
    (p ∣ g i ∧ g i ≤ p^k) ∨ g i=q := by
  have hr := f.interior hs.common.2.2 h1 h2
  have ht : b ≤ t := by have := hs.left;omega
  have hq := f.pq
  have ho := f.order.2
  by_cases hd : q ∣ g i
  · have hh := (f.outside_bound ht hs.after ha hi h1
      (fun j hj hji => f.interior hs.common.2.2 hj (hji.trans_lt h2))).1 hd
    have hp := fun hp => f.no_mix_start hs.common ht hi h1 h2 hp hd
    right
    apply Nat.dvd_antisymm _ hd
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro x a hx he
    by_cases hw : a=0
    · simp [hw]
    have hv := (dvd_pow_self _ hw).trans he
    rcases f.letter hi hx hv with h|h|h <;> subst x
    · exact (hp hv).elim
    · have he' : a=1 := by
        by_contra hn
        have hw := slot_separation h1 (f.primes.2.1.2.pow_left 2) hs.square
          (((pow_dvd_pow q (show 2 ≤ a by omega)).trans he).trans (size_X _))
        have := Nat.mul_le_mul_right q ho
        rw [sq] at hw
        omega
      rw [he',pow_one]
    exact (hr hv).elim
  have hp : p ∣ g i := by
    have hv := Nat.minFac_dvd (g i)
    rcases f.least hi with h|h|h <;> rw [h] at hv
    · exact hv
    · exact (hd hv).elim
    exact (hr hv).elim
  refine .inl ⟨hp,f.small_power hi hd hr ?_⟩
  have hh := f.chain.after_event hi f.primes.1.1 hp
  by_cases he : prevJump b n i ≤ t
  · exact hs.start i h1 (by omega) (hp.trans (size_X i))
  obtain ⟨hj,hji,hne⟩ := f.chain.linked hi ht (by omega) f.primes.1.1 hp
  have hu := f.interior hs.common.2.2 (by omega : t < prevJump b n i) (hji.trans h2)
  have hq' : q ∣ g (prevJump b n i) := by
    have hv := Nat.minFac_dvd (g (prevJump b n i))
    rcases f.least hj with h|h|h <;> rw [h] at hv
    · exact (hne hv).elim
    · exact hv
    exact (hu hv).elim
  have hv := (f.outside_bound ht hs.after ha hj (by omega)
    (fun j hj hji' => f.interior hs.common.2.2 hj (hji'.trans_lt (hji.trans h2)))).1 hq'
  exact hs.after _ (by omega) hv (hq'.trans (size_X _)) _ hji hh (hp.trans (size_X _))

end TrioCycle

namespace Word
variable {l : List ℕ} {c : ℕ}

theorem light_one (h : Word c l) (hp : 1 < p)
    (hf : ∀ x ∈ l, p ∣ x ∧ x ≤ A) : distance l ≤ A := by
  match l with
  | [] => simp
  | [x] =>
    have := (hf x (by simp)).2
    simp;omega
  | x::y::l =>
    exact (Stripe.separate hp h (hf _ (by simp)).1 (hf _ (by simp)).1).elim

theorem light_total (h : Word c l) (hp : 1 < p) (ha : A ≤ q)
    (hf : ∀ x ∈ l, (p ∣ x ∧ x ≤ A) ∨ x=q) : distance l ≤ q+2*A := by
  by_cases hq : q ∈ l
  · obtain ⟨u,v,rfl,hu⟩ := stride_first hq
    have hl := h.split.1.light_one hp (A:=A) (by
      intro x hx
      exact (hf x (by simp [hx])).resolve_right (by rintro rfl;contradiction))
    have hv : q ∉ v := by
      intro hv
      obtain ⟨s,t,rfl,hs⟩ := stride_first hv
      have hh := h.split.2
      have hw : ∀ x ∈ s, p ∣ x ∧ x ≤ A := by
        intro x hx
        exact (hf x (by simp [hx])).resolve_right (by rintro rfl;contradiction)
      match s with
      | [] => exact hh.different rfl
      | [x] =>
        have hd := hh.congruent_two (dvd_refl _) (dvd_refl _)
        have := hh.next.first
        have := hh.next.first_odd
        have := (hw x (by simp)).2
        have := Nat.le_of_dvd (show 0 < x-2 by omega) hd
        omega
      | x::y::s => exact Stripe.separate hp hh.next (hw x (by simp)).1 (hw y (by simp)).1
    have hr := h.split.2.next.light_one hp (A:=A) (by
      intro x hx
      exact (hf x (by simp [hx])).resolve_right (by rintro rfl;contradiction))
    unfold distance at hl hr ⊢;rw [List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  have := h.light_one hp (A:=A) (fun x hx =>
    (hf x hx).resolve_right (by rintro rfl;contradiction))
  omega
end Word
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem twin_bound (hl : p ≤ p^k) (hk : 6 ≤ p^k) (ha : p^k ≤ q) :
    r ≤ q+2*p^k := by
  by_contra! hr
  obtain ⟨t,hs⟩ := f.twins hk
  have ht := hs.left
  have hn := hs.right
  have hm : prevJump b n n < n := (previousAt_bound _ f.chain.lt).2
  have hd := hs.common.2.2
  have h1 := f.guarded_fire (by omega) ht (by omega) hd ha hs.before
  have h2 := f.guarded_fire (by omega) (by omega : b+r ≤ t+r) hn
    (by simpa using X_add_multiple hd 1) ha (by simpa using hs.after)
  have h3 := f.chain.return_drift (by omega) (by omega) (by omega)
    f.primes.2.2.1.one_lt f.primes.2.2.2 h1 h2
  obtain ⟨l,hrec,hw⟩ := f.chain.full_record (by omega : b < t+1)
    (by omega : t+1 ≤ t+r) (by omega)
  apply h3.not_ge
  rw [←hrec.displacement]
  apply le_trans _ hr.le
  apply hw.light_total f.primes.1.1.one_lt ha
  intro x hx
  obtain ⟨i,hi,hi',hg,rfl⟩ := hrec.mem hx
  exact f.twin_letter hs ha (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩) hi hi'

theorem dichotomy : p=3 ∨ 7 ≤ p := by
  have := f.order.1
  obtain ⟨ha,hb⟩ := f.primes.1
  by_cases h : 7 ≤ p
  · exact .inr h
  left;interval_cases p <;> first | rfl | revert ha;decide | revert hb;decide

theorem nearby (hp : 7 ≤ p) : r ≤ q+2*p := by
  simpa using f.twin_bound (k:=1) (by simp) (by rw [pow_one];omega) (by simpa using f.pq.le)

theorem distance_small (hq : 9 ≤ q) : r ≤ q+2*max p 9 := by
  rcases f.dichotomy with hp|hp
  · have := f.twin_bound (k:=2) (by rw [hp];decide) (by rw [hp];decide) (by rw [hp];omega)
    rw [hp] at this
    omega
  have := f.nearby hp
  omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

def Plain (p q r : ℕ) (l : List ℕ) := ∀ y ∈ l, y=p ∨ y=q ∨ y=r

theorem Plain.flip (H : Plain p q r l) : Plain p r q l := by
  intro y hy
  have := H y hy
  tauto

theorem Plain.tail (H : Plain p q r (x::l)) : Plain p q r l :=
  fun y hy => H y (List.mem_cons_of_mem _ hy)

structure Fixed (p q r c : ℕ) (l : List ℕ) : Prop where
  word : Word c (q::l)
  rest : Plain p q r l

theorem Fixed.big (H : Fixed p q r c l) (hp : 1 < p) : AtBig p q r p c 1 l := by
  have hh : Coeff p p 1 := ⟨le_rfl,hp.le,.inl rfl⟩
  refine ⟨hh,by simpa using H.word,?_⟩
  intro y hy
  rcases H.rest y hy with h|h|h
  · exact .inl ⟨by rw [h],by omega⟩
  · exact .inr ⟨1,hh,.inl (by simpa using h)⟩
  exact .inr ⟨1,hh,.inr (by simpa using h)⟩

theorem Fixed.step (H : Fixed p q r c l) (hp : 1 < p) (hq : p < q) (hn : p < waitSum l) :
    ∃ u s d, waitSum l ≤ p+r+waitSum s ∧ Hop p q 1 1 c u d ∧ Fixed p r q u s := by
  have hw := H.word
  have hf := H.rest
  have h0 := Nat.minFac_le_of_dvd hp (dvd_refl p)
  match l with
  | [] => simp at hn
  | z::l =>
    rcases hf z (by simp) with h|h|h
    · subst z
      match l with
      | [] => simp at hn;omega
      | w::l =>
        have h2 := hw.next.next.first
        have h3 := Nat.minFac_le_of_dvd h2 (dvd_refl w)
        rcases hf.tail w (by simp) with h|h|h
        · exact (hw.next.different h.symm).elim
        · subst w
          have := hw.congruent_two (dvd_refl _) (dvd_refl _)
          have := hw.next.first_odd
          have := Nat.le_of_dvd (show 0 < p-2 by omega) (hw.congruent_two (dvd_refl _) (dvd_refl _))
          omega
        subst w
        have hv : p ≠ 5 := by
          intro he
          have := (Trio.incoming hw.next).2.2.1
          rw [he] at this
          exact absurd this (by decide)
        exact ⟨_,l,p-1,by simp only [waitSum_cons];omega,
          ⟨by simp,by omega,by omega,by simp,by simp,.inl rfl⟩,hw.next.next,hf.tail.tail.flip⟩
    · exact (hw.different h.symm).elim
    subst z
    have := Nat.minFac_le_of_dvd hw.next.first (dvd_refl r)
    exact ⟨_,l,0,by simp only [waitSum_cons];omega,
      ⟨by simp,by omega,by decide,by simp,by simp,.inl rfl⟩,hw.next,hf.tail.flip⟩
end Stripe
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Stripe
variable {p q r A a b c d e f h j k x y z u v w m n : ℕ} {l s : List ℕ}

theorem Fixed.bound (H : Fixed p q r c l) (hp : 1 < p) (hq : q ≤ m) (hr : r ≤ m)
    (hh : (4*p+10 < q ∧ q+2 ≤ r) ∨ (4*p+10 < r ∧ r+2 ≤ q)) :
    waitSum l ≤ 2*m+3*p := by
  by_contra! he
  obtain ⟨_,_,_,h1,hx,I⟩ := H.step hp (by omega) (by omega)
  obtain ⟨_,_,_,h2,hy,J⟩ := I.step hp (by omega) (by omega)
  obtain ⟨_,_,_,h3,hz,K⟩ := J.step hp (by omega) (by omega)
  have ha := center_of (H.big hp) (I.big hp) (J.big hp) hx hy
  have hb := center_of (I.big hp) (J.big hp) (K.big hp) hy hz
  rcases hh with ⟨h,h'⟩|⟨h,h'⟩
  · exact no_pure h h' hb.flip ha.flip
  exact no_pure h h' ha hb

theorem plain_bound (hw : Word c l) (hf : Plain p q r l)
    (hp : 1 < p) (hq : 4*p+10 < q) (hr : q+2 ≤ r) : waitSum l ≤ 3*r+4*p := by
  have hx {c x : ℕ} {l : List ℕ} (h : Word c (x::l)) (hh : Plain p q r (x::l)) (he : x ≠ p) :
      waitSum (x::l) ≤ 3*r+3*p := by
    have := Nat.minFac_le_of_dvd h.first (dvd_refl x)
    rw [waitSum_cons]
    rcases (hh x (by simp)).resolve_left he with h1|h1
    · subst x
      have := (Fixed.mk h hh.tail).bound hp (show q ≤ r by omega) le_rfl (.inl ⟨hq,hr⟩)
      omega
    subst x
    have := (Fixed.mk h hh.tail.flip).bound hp le_rfl (show q ≤ r by omega) (.inr ⟨hq,hr⟩)
    omega
  match l with
  | [] => simp
  | x::l =>
    by_cases h : x=p
    · subst x
      have := Nat.minFac_le_of_dvd hp (dvd_refl p)
      match l with
      | [] => simp;omega
      | y::l =>
        have := hx hw.next hf.tail hw.different.symm
        rw [waitSum_cons]
        omega
    have := hx hw hf h
    omega
end Stripe
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem plain_limit (hf : F+F+2 ≤ p) (hu : 4*r+4*p ≤ (F+1)*q) (hq : 4*p+10 < q) :
    False := by
  have hp := f.first_bound
  have h := f.pq
  have h' := f.qr
  have hh : 4*r+4*p < p*q := hu.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
  have hv := hh.trans_le (by rw [sq];exact Nat.mul_le_mul_right q h.le : p*q ≤ q^2)
  obtain ⟨t,hs,_,_⟩ := f.solo (k:=1) (by rw [pow_one];exact hf : F+F+2 ≤ p^1) (by omega)
    hu (hu.trans (Nat.mul_le_mul_left _ h'.le)) hv
  obtain ⟨l,hw,hl,he⟩ := f.timed_word hs.base hs.finish
  have hm := Stripe.plain_bound hw (p:=p) (q:=q) (r:=r) (by
    intro x hx
    obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
    exact f.distinct_free hs hi h1 h2 hh) f.primes.1.1.one_lt hq f.separation
  omega

theorem regular_limit (ha : 26 ≤ p^k) (hq : 4*p^k+10 < q) (hr : 12*r ≤ 14*q) :
    False := by
  have hv := Nat.mul_lt_mul_of_pos_right (show 14 < q by omega) (show 0 < q by omega)
  have ht : 12*r < q^2 := by rw [sq];omega
  obtain ⟨t,hs,_,_⟩ := f.solo (F:=13) (G:=11) ha (by decide) hr le_rfl ht
  obtain ⟨l,hw,hl,he⟩ := f.wide_word hs.base hs.finish
  have hm := Nat.mul_lt_mul_of_pos_right (show 12 < q by omega) f.primes.2.2.1.pos
  apply hl.not_gt
  apply Stripe.short f.primes.1.1.one_lt hq f.separation hw
  intro x hx
  obtain ⟨i,hi,h1,h2,rfl⟩ := he x hx
  exact f.regular hs hm hi h1 h2

theorem prime_options : p=3 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
  have := f.first_bound
  obtain ⟨hp,hc⟩ := f.primes.1
  interval_cases p <;> first | decide | revert hp;decide | revert hc;decide

theorem middle_tight : q ≤ 206 ∧ (p=3 → q ≤ 118) ∧ (p=11 → q ≤ 132) ∧
    (13 ≤ p → q ≤ 6*p) := by
  have h := f.first_bound
  have h1 : p=3 → q ≤ 118 := by
    intro hp
    by_contra! hh
    have := f.distance_small (by omega)
    exact f.regular_limit (k:=3) (by rw [hp];decide) (by rw [hp];omega) (by omega)
  have h2 : p=7 → q ≤ 206 := by
    intro hp
    by_contra! hh
    have := f.nearby (by omega)
    exact f.regular_limit (k:=2) (by rw [hp];decide) (by rw [hp];omega) (by omega)
  have h3 : p=11 → q ≤ 132 := by
    intro hp
    by_contra! hh
    have := f.nearby (by omega)
    exact f.plain_limit (F:=4) (by omega) (by omega) (by omega)
  have h4 : 13 ≤ p → q ≤ 6*p := by
    intro hp
    by_contra! hh
    have := f.nearby (by omega)
    exact f.plain_limit (F:=5) (by omega) (by omega) (by omega)
  have := f.prime_options
  omega

theorem finite_box : p ≤ 23 ∧ q ≤ 206 ∧ r ≤ q+46 := by
  have := f.prime_options
  have := f.middle_tight.1
  by_cases hq : 9 ≤ q
  · have := f.distance_small hq
    omega
  have := f.ratio_tight
  omega
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

def sizesAt (p q r d : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => [1]
  | k+1, v => 1 :: [p,q,r].flatMap (fun a =>
    if d ≤ a ∧ v%a=0 then (sizesAt p q r d k (v/a)).map (a*·) else [])

def agrees (x : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, y::l => d % (x.gcd y) == 1 % (x.gcd y) && agrees x (d+(y-1)) l

def possible (p q r : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k+1, u, l => [p,q,r].any fun a =>
    let v := nextOffset a u
    (sizesAt p q r (v-u) 6 v).any fun x =>
      1 < x && agrees x 0 l && possible p q r k v (x::l)

def test (p q r : ℕ) := possible p q r 8 0 []
end Route
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

def pool : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]

def qLimit (p : ℕ) := if p=3 then 118 else if p=7 then 206 else if p=11 then 132 else 6*p
def rLimit (p q : ℕ) := if q < 9 then 48 else q+2*max p 9

def pass (p : ℕ) := pool.all fun q =>
  if p < q ∧ 7 ≤ q ∧ q ≤ qLimit p then pool.all fun r =>
    if q < r ∧ r ≤ rLimit p q then !(test p q r) else true
  else true

set_option maxHeartbeats 8000000 in
theorem member (hp : p.Prime) (hl : p ≤ 252) : p ∈ pool := by
  have hh : ∀ i : Fin 253, (i:ℕ).Prime → (i:ℕ) ∈ pool := by decide +kernel
  exact hh ⟨p,by omega⟩ hp
end Route
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

theorem covered (hx : 0 < x) (hv : x ∣ v) (hb : x < 3^(k+1))
    (hs : ∀ a, Nat.Prime a → a ∣ x → a ∈ [p,q,r] ∧ d ≤ a ∧ 3 ≤ a) :
    x ∈ sizesAt p q r d k v := by
  induction k generalizing x v with
  | zero =>
    by_cases h : x=1
    · simp [sizesAt,h]
    have ha := Nat.minFac_prime h
    have hd := Nat.minFac_dvd x
    have := (hs _ ha hd).2.2
    have := Nat.le_of_dvd hx hd
    omega
  | succ k ih =>
    rw [sizesAt,List.mem_cons]
    by_cases h : x=1
    · exact .inl h
    let a := x.minFac
    have ha : a.Prime := Nat.minFac_prime h
    have hd : a ∣ x := Nat.minFac_dvd x
    obtain ⟨he,hf,hg⟩ := hs _ ha hd
    right
    apply List.mem_flatMap.mpr
    refine ⟨a,he,?_⟩
    rw [if_pos ⟨hf,Nat.mod_eq_zero_of_dvd (hd.trans hv)⟩]
    apply List.mem_map.mpr
    refine ⟨x/a,?_,Nat.mul_div_cancel' hd⟩
    apply ih
    · exact Nat.div_pos (Nat.le_of_dvd hx hd) ha.pos
    · apply Nat.dvd_div_of_mul_dvd
      rwa [Nat.mul_div_cancel' hd]
    · rw [pow_succ _ (k+1)] at hb
      exact (Nat.div_lt_iff_lt_mul ha.pos).mpr (hb.trans_le (Nat.mul_le_mul_left _ hg))
    intro b hp hd'
    exact hs b hp (hd'.trans (Nat.div_dvd_of_dvd hd))

theorem agree_step (hc : 10 ≤ c+10*d) (hx : x ∣ c) (hy : y ∣ c+10*d-10)
    (hp : y.Coprime 10) : d ≡ 1 [MOD x.gcd y] := by
  let m := x.gcd y
  have hd : m ∣ c+10*d-10 := (Nat.gcd_dvd_right _ _).trans hy
  have hh : m ∣ c := (Nat.gcd_dvd_left _ _).trans hx
  have he : 10 ≡ c+10*d [MOD m] := (Nat.modEq_iff_dvd' hc).mpr hd
  have hu : 10 ≡ 10*d [MOD m] := by simpa using he.trans ((Nat.modEq_zero_iff_dvd.mpr hh).add_right (10*d))
  apply Nat.ModEq.cancel_left_of_coprime (hp.of_dvd_left (Nat.gcd_dvd_right x y))
  simpa using hu.symm

theorem compatible (hx : x ∣ c) (hw : Word (c+10*d) l) :
    agrees x d l = true := by
  induction l generalizing d with
  | nil => rfl
  | cons y l ih =>
    obtain ⟨h0,hd,hp,_⟩ := Trio.incoming hw
    have he := agree_step h0 hx hd hp
    rw [agrees,Bool.and_eq_true,beq_iff_eq]
    exact ⟨he,ih (d:=d+(y-1)) (by rw [Nat.mul_add,←add_assoc];exact hw.next)⟩

end Route
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {M N F G A D : ℕ}

structure Synced (b n t p q r : ℕ) : Prop where
  base : b ≤ t
  room : t+8*r ≤ prevJump b n n
  pa : Aligned t p (8*r)
  qa : Aligned t q (8*r)
  ra : Aligned t r (8*r)

theorem synchronized_all (f : TrioCycle b n p q r) : ∃ t, Synced b n t p q r := by
  obtain ⟨⟨hp,hp'⟩,⟨hq,hq'⟩,hr,hr'⟩ := f.primes
  let D := 8*r
  let P := higher p D
  let Q := higher q D
  let R := higher r D
  have hD : 0 < D := Nat.mul_pos (by decide) hr.pos
  have h1 : D < P := higher_gt hp.one_lt D
  have h2 : D < Q := higher_gt hq.one_lt D
  have h3 : D < R := higher_gt hr.one_lt D
  have hm : 0 < P*Q*R := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hc : (P*Q*R).Coprime 10 := ((hp'.pow_left _).mul_left (hq'.pow_left _)).mul_left
    (hr'.pow_left _)
  obtain ⟨t,ht,ht',hd⟩ := X_root b hm hc
  have hw := f.finite_box
  have hu : D ≤ 2016 := by unfold D;omega
  have hv : P*Q*R ≤ 2^160 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul (higher_le p hD) (higher_le q hD))
      (higher_le r hD)).trans
    apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu hw.1)
      (Nat.mul_le_mul hu hw.2.1)) (Nat.mul_le_mul hu (show r ≤ 252 by omega))).trans
    decide
  have := f.duration
  refine ⟨t,ht,by omega,?_,?_,?_⟩
  · exact aligned_power hp' ((dvd_mul_of_dvd_left (dvd_mul_right P Q) R).trans hd) h1
  · exact aligned_power hq' ((dvd_mul_of_dvd_left (dvd_mul_left Q P) R).trans hd) h2
  exact aligned_power hr' ((dvd_mul_left R (P*Q)).trans hd) h3

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem sync_dvd (hs : Synced b n t p q r) (hi : i ∈ events b n)
    (h1 : t < i) (h2 : i ≤ t+8*r) : g i ∣ i-t := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro x a hx hd
  by_cases he : a=0
  · simp [he]
  have hh := hd.trans (size_X i)
  rcases f.letter hi hx ((dvd_pow_self _ he).trans hd) with h|h|h <;> subst x
  · exact hs.pa _ h1 h2 _ hh
  · exact hs.qa _ h1 h2 _ hh
  exact hs.ra _ h1 h2 _ hh

theorem advance_slot (hu : b ≤ u) (hn : u < prevJump b n n) :
    ∃ i ∈ events b n, u < i ∧ i ≤ u+r ∧ C i=C (u+1) ∧
      ∀ a, a.Prime → a ∣ g i → a ∈ [p,q,r] ∧ i-u ≤ a ∧ 3 ≤ a := by
  obtain ⟨i,hi,h1,h2⟩ := f.chain.first_from (by omega : b < u+1) hn
  have hh := f.short_wait hi
  change i-prevJump b n i ≤ r at hh
  obtain ⟨hl,hr⟩ := (mem_events.mp hi).1
  refine ⟨i,hi,h1,by omega,?_,?_⟩
  · have he := (f.chain.previous_candidate hl hr.le).2
    rw [prev_restrict h1 h2] at he
    exact he.symm.trans (f.chain.previous_candidate (by omega : b < u+1) (by omega)).2
  intro a ha hd
  have he := f.letter hi ha hd
  have := f.order.1
  have := f.pq
  have := f.qr
  have := f.chain.after_event hi ha hd
  exact ⟨by simpa using he,by omega,by omega⟩
end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

variable {l : List ℕ}

theorem Cycle.push_word (h : Cycle b n) (hi : i ∈ events b n) (hw : Word (C i) l) :
    Word (C (i+1)) (g i::l) := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hi
  have hs := h.shift_single hl hn
  refine .link hg (by unfold C X;omega) ?_ (size_clean i) (by rwa [←hs])
  have hc := (jump_coords.mp (dvd_refl (g i))).2
  rw [show C (i+1)-10=C i-10*g i by omega]
  exact Nat.dvd_sub hc (dvd_mul_left _ _)

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem actual (hs : Synced b n t p q r) (hu : t ≤ u) (hd : u+k*r ≤ t+8*r)
    (hl : Word (C (u+1)) l) : Route.possible p q r k (u-t) l = true := by
  induction k generalizing u l with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at hd
    have hm := hs.base
    have hn := hs.room
    have hr := f.primes.2.2.1.pos
    obtain ⟨i,hi,h1,h2,h3,h4⟩ := f.advance_slot (by omega : b ≤ u) (by omega)
    have hg := (mem_events.mp hi).2
    have ha := f.sync_dvd hs hi (by omega) (by omega)
    have hx := Nat.minFac_dvd (g i)
    have hb := h4 _ (Nat.minFac_prime hg.ne') hx
    have hv := exact_offset (by omega) (hx.trans ha) (by omega : u-t < i-t) (by omega)
    have ha' := f.finite_box
    have hle := Nat.le_of_dvd (show 0 < i-t by omega) ha
    have hc := Route.covered (show 0 < g i by omega) ha (show g i < 3^(6+1) by omega) h4
    rw [Route.possible,List.any_eq_true]
    refine ⟨_,hb.1,?_⟩
    dsimp only
    rw [←hv,show i-t-(u-t)=i-u by omega,List.any_eq_true]
    refine ⟨_,hc,?_⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rw [←h3] at hl
    exact ⟨⟨hg,Route.compatible (c:=C i) (jump_coords.mp (dvd_refl (g i))).2
      (by simpa using hl)⟩,ih (by omega : t ≤ i) (by omega) (f.chain.push_word hi hl)⟩

theorem exists_path : Route.test p q r = true := by
  obtain ⟨t,hs⟩ := synchronized_all f
  simpa [Route.test] using f.actual (k:=8) hs le_rfl le_rfl (.nil _)

end TrioCycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

namespace TrioCycle
variable (f : TrioCycle b n p q r)
include f

theorem limits : q ≤ Route.qLimit p ∧ r ≤ Route.rLimit p q := by
  have h1 := f.prime_options
  have h2 := f.middle_tight
  have h3 := f.ratio_tight
  constructor
  · unfold Route.qLimit
    split_ifs <;> omega
  unfold Route.rLimit
  split
  · omega
  have := f.distance_small (by omega)
  omega

theorem not_pass : Route.pass p ≠ true := by
  intro hh
  have hp := f.pq
  have hq := f.qr
  have ht := f.finite_box
  have hm := f.order.2
  have hn := f.limits
  have ha := List.all_eq_true.mp hh q (Route.member f.primes.2.1.1 (by omega))
  rw [if_pos ⟨hp,hm,hn.1⟩] at ha
  have hb := List.all_eq_true.mp ha r (Route.member f.primes.2.2.1 (by omega))
  rw [if_pos ⟨hq,hn.2⟩,f.exists_path] at hb
  contradiction
end TrioCycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
namespace Route
variable {b n i j k s t u v p q r d e x y c : ℕ} {l : List ℕ}

set_option maxHeartbeats 80000000 in
theorem pass3 : pass 3 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass7 : pass 7 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass11 : pass 11 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass13 : pass 13 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass17 : pass 17 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass19 : pass 19 = true := by decide +kernel
set_option maxHeartbeats 80000000 in
theorem pass23 : pass 23 = true := by decide +kernel
end Route
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j k s t u v p q r d e : ℕ}

theorem TrioCycle.impossible (f : TrioCycle b n p q r) : False := by
  apply f.not_pass
  rcases f.prime_options with h|h|h|h|h|h|h <;> rw [h]
  · exact Route.pass3
  · exact Route.pass7
  · exact Route.pass11
  · exact Route.pass13
  · exact Route.pass17
  · exact Route.pass19
  exact Route.pass23

theorem Cycle.four_factors (h : Cycle b n) (hc : ¬(X n).Prime) :
    4 ≤ (bases b n).card := by
  by_contra! hs
  obtain ⟨p,q,r,f⟩ := as_trio h hc (by omega)
  exact f.impossible

theorem Cycle.prime_of_three (h : Cycle b n) (hs : (bases b n).card ≤ 3) : (X n).Prime := by
  by_contra hc
  have := h.four_factors hc
  omega
end ZeroSpacing

