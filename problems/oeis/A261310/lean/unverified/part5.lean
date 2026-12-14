open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def detector (b n s t j : ℕ) := Nat.gcd (rateLevel s t (prevJump b n j)) (C j)

theorem candidate_clean (j : ℕ) : (C j).Coprime 10 := by
  rw [C,Nat.coprime_add_mul_left_left]
  exact x_coprime _

theorem detect_right (b n s t j : ℕ) : detector b n s t j ∣ C j :=
  Nat.gcd_dvd_right _ _

theorem windowBound.forbid (hw : windowBound j d) (hq : 1 < q) (hd : q ∣ C j)
    (hu : 0 < u) (hl : u < d) : ¬q ∣ a j + u := by
  have := hw q hq hd
  intro hv
  have hh := Nat.dvd_sub hv (dvd_mul_right q (a j/q))
  have he := Nat.div_add_mod (a j) q
  rw [show a j+u-q*(a j/q)=a j%q+u by omega] at hh
  have := Nat.le_of_dvd (by omega) hh
  omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_identity (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    rateLevel s t (prevJump b n j)+10*(s*a j+t*g j) = (s+t)*C j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  rw [h.rate_move hj hr,rateLevel,C]
  linarith only [congrArg (t * ·) (h.advance hl hn)]

theorem detect_left (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    g j ∣ detector b n s t j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  rw [detector,h.rate_move hj hr]
  exact Nat.dvd_gcd (h.rate_dvd hl.le hn) (jump_coords.mp (dvd_refl _)).2

theorem detect_value (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    detector b n s t j ∣ s*a j+t*g j := by
  have hf := (candidate_clean j).of_dvd_left (detect_right b n s t j)
  apply hf.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_right (show detector b n s t j ∣ rateLevel s t (prevJump b n j)
    from Nat.gcd_dvd_left _ _)).mpr
  rw [h.rate_identity hj hr]
  exact dvd_mul_of_dvd_right (detect_right _ _ _ _ _) _


theorem detect_coprime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hc : s.Coprime t) : s.Coprime (detector b n s t j) := by
  have hh : s*gapTime b n j + t = t*g j := by
    rw [show s*gapTime b n j = t*(g j-1) from hr,←Nat.mul_succ]
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (g_positive j)] 
  apply Nat.coprime_of_dvd
  intro p hp hd he
  have hv := he.trans (h.detect_value hj hr)
  have ht := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd (a j))).mpr hv
  rw [←hh] at ht
  exact hp.ne_one ((hc.of_dvd_left hd).eq_one_of_dvd
    ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hd _)).mpr ht))

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem rate_plus (_hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    s*gapTime b n j+t=t*g j := by
  rw [show s*gapTime b n j = t*(g j-1) from hr,←Nat.mul_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (g_positive j)]

theorem divisor_linear (hu : q = 1+s*e) : q.Coprime s := by
  rw [hu,Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left _

namespace Cycle
variable (h : Cycle b n)
include h

theorem detect_wait (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (hq : 1 < q) (hd : q ∣ detector b n s t j) (hs : q.Coprime s)
    (hw : 0 < w) (he : q ∣ s*w+t) : gapTime b n j ≤ w := by
  by_contra! hh
  have hv := hd.trans (h.detect_value hj hr)
  have hu := Nat.dvd_sub hv he
  rw [←rate_plus hj hr,show s*a j+(s*gapTime b n j+t)-(s*w+t) =
      s*(a j+(gapTime b n j-w)) by
        rw [mul_add,Nat.mul_sub];have := Nat.mul_le_mul_left s hh.le;omega] at hu
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  exact (h.gap_window hl hn.le).forbid hq (hd.trans (detect_right _ _ _ _ _))
    (by omega : 0 < gapTime b n j-w) (by omega) (hs.dvd_of_dvd_mul_left hu)

theorem detect_least (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hq : 1 < q) (hd : q ∣ detector b n s t j) (he : q = 1+s*e) :
    g j ≤ q := by
  have hp : 0 < e := Nat.pos_of_mul_pos_left (show 0 < s*e by omega)
  have hv : q ∣ s*(t*e)+t := by
    rw [he,show s*(t*e)+t=t*(1+s*e) by ring]
    exact dvd_mul_left _ _
  have hh := h.detect_wait hj hr hq hd (divisor_linear he) (Nat.mul_pos ht hp) hv
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [←rate_plus hj hr,he,show t*(1+s*e)=s*(t*e)+t by ring]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem previous_clean (hj : j ∈ events b n) :
    (g (prevJump b n j)).Coprime (C j) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hi : b ≤ prevJump b n j ∧ prevJump b n j < j := previousAt_bound _ hl
  rw [←(h.previous_candidate hl hn.le).2,h.candidate_post hi.1 (hi.2.trans hn),
    add_comm,Nat.coprime_add_mul_right_right]
  exact size_clean _

theorem detect_factor (hj : j ∈ events b n) {A : ℕ}
    (ha : A*g j = s*denom (prevJump b n j)+t*heightAfter (prevJump b n j)) :
    detector b n s t j = Nat.gcd A (heightBefore j)*g j := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hi : b ≤ prevJump b n j ∧ prevJump b n j < j := previousAt_bound _ hl
  rw [detector,h.rate_factor hi.1 (hi.2.trans hn),←ha,(h.previous_clean hj).gcd_mul_right_cancel,
    h.candidate_pre hl hn,Nat.gcd_mul_right]

theorem detect_extra (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (he : detector b n s t j = r*g j) (ht : 0 < t) :
    r ∣ heightBefore j ∧
    (r = 1 ∨ (gapTime b n j ≤ r ∧ ∀ e, r = 1+s*e → g j ≤ r)) := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hv := detect_right b n s t j
  rw [he,h.candidate_pre hl hn] at hv
  have hd : r ∣ heightBefore j := (Nat.mul_dvd_mul_iff_right (g_positive j)).mp hv
  have hu : 0 < heightBefore j := by unfold heightBefore;omega
  have hh := Nat.pos_of_dvd_of_pos hd hu
  refine ⟨hd,or_iff_not_imp_left.mpr fun hne => ?_⟩
  have hp : 1 < r := by omega
  have := h.height_wait hj hp hd
  exact ⟨this,fun e => h.detect_least hj hr ht hp (by rw [he];exact dvd_mul_right _ _)⟩

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem rate_odd_divisor (hs : 0 < s) (hl : s ≤ 2) (hq : 1 < q) (hc : q.Coprime 10) :
    ∃ e, q = 1+s*e := by
  have hn : ¬2 ∣ q := fun h => absurd (hc.of_dvd_left h) (by decide)
  interval_cases s
  · exact ⟨q-1,by omega⟩
  · exact ⟨q/2,by omega⟩

namespace Cycle
variable (h : Cycle b n)
include h

theorem detect_prime (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    g j = (detector b n s t j).minFac ∧ (g j).Prime := by
  let D := detector b n s t j
  have hv := h.detect_left hj hr
  have hc := (candidate_clean j).of_dvd_left (detect_right b n s t j)
  have hg := (mem_events.mp hj).2
  have hp := Nat.minFac_prime (show D ≠ 1 by
    intro he
    change g j ∣ D at hv
    rw [he] at hv
    exact hg.ne' (Nat.eq_one_of_dvd_one hv))
  obtain ⟨e,he⟩ := rate_odd_divisor hs hl hp.one_lt (hc.of_dvd_left (Nat.minFac_dvd D))
  have heq : g j = D.minFac := le_antisymm
    (h.detect_least hj hr ht hp.one_lt (Nat.minFac_dvd _) he) (Nat.minFac_le_of_dvd hg hv)
  exact ⟨heq,heq.symm ▸ hp⟩

theorem detect_square (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hs : 0 < s) (hl : s ≤ 2) :
    detector b n s t j = g j ∨ g j ^ 2 ≤ detector b n s t j := by
  rw [(h.detect_prime hj hr ht hs hl).1]
  by_cases hp : (detector b n s t j).Prime
  · exact Or.inl hp.minFac_eq.symm
  right
  exact Nat.minFac_sq_le_self (Nat.gcd_pos_of_pos_right _ (by unfold C X;omega)) hp

theorem natural_min (hj : j ∈ events b n) (hr : fixedRate b n 1 1 j) :
    g j = (C j).minFac := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hp := Nat.minFac_prime (show C j ≠ 1 by unfold C X;omega)
  have hd := Nat.minFac_dvd (C j)
  have hw := h.gap_window hl hn.le _ hp.one_lt hd
  have he := (candidate_clean j).of_dvd_left hd
  have hg' := size_clean j
  have hn : ¬2 ∣ (C j).minFac := fun hx => absurd (he.of_dvd_left hx) (by decide)
  have hu : ¬2 ∣ g j := fun hx => absurd (hg'.of_dvd_left hx) (by decide)
  have ht := Nat.minFac_le_of_dvd hg (jump_coords.mp (dvd_refl (g j))).2
  unfold fixedRate at hr
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem factor_scale {x p k : ℕ} (hx : x=p*k) (hp : p≤k) (ht : t<p)
    (he : t*x ≤ s*p+t) : t^2*x ≤ s^2 := by
  have hh : t*k ≤ s := by
    by_contra! h
    have hu := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul,mul_right_comm t k p, mul_assoc t p k,←hx] at hu
    omega
  rw [hx,show t^2*(p*k)=t*p*(t*k) by ring,sq]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hp).trans hh) hh

namespace Cycle
variable (h : Cycle b n)
include h

theorem comp_scale (hj : j ∈ events b n) (hr : fixedRate b n s t j)
    (ht : 0 < t) (hc : s.Coprime t) (hp : ¬(g j).Prime) :
    (g j = s+1 ∧ t = (g j).minFac) ∨ t^2*g j ≤ s^2 := by
  have hg := (mem_events.mp hj).2
  have hw := h.wait_minFac hj
  have he := rate_plus hj hr
  have hd := hc.dvd_of_dvd_mul_left (show s ∣ t*(g j-1) from
    hr ▸ (dvd_mul_right _ (gapTime b n j)))
  rcases lt_or_ge t (g j).minFac with hl|hl
  · right
    obtain ⟨k,hk⟩ := Nat.minFac_dvd (g j)
    have hh := Nat.minFac_sq_le_self (g_positive j) hp
    rw [sq] at hh
    have hu := Nat.le_of_mul_le_mul_left (hh.trans_eq hk)
      (Nat.minFac_pos (g j))
    apply factor_scale hk hu hl
    rw [←he]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left s hw) _
  left
  obtain ⟨d,hd⟩ := hd
  have hs : 0<s := Nat.pos_of_mul_pos_right (show 0<s*d by omega)
  have hw' : gapTime b n j=t*d := by
    apply Nat.eq_of_mul_eq_mul_left hs
    rw [show s*gapTime b n j=t*(g j-1) from hr,hd,mul_left_comm]
  have hh : d=1 := by
    have := Nat.le_of_mul_le_mul_left
      (show t*d ≤ t*1 by omega) ht
    have := Nat.pos_of_mul_pos_left (show 0<s*d by omega)
    omega
  rw [hh,mul_one] at hd hw'
  omega

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

theorem stride_dvd (hh : ∀ x ∈ l, s ∣ x-1) : s ∣ distance l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [distance_cons]
    exact dvd_add (hh x (by simp)) (ih (fun t ht => hh t (by simp [ht])))

theorem stride_between (h : Word c (r::(u++t::l)))
    (hh : ∀ x ∈ r::u, s ∣ x-1) (hr : p ∣ r) (ht : p ∣ t) :
    s*p ≤ distance (r::u) := by
  obtain ⟨h₁,h₂⟩ := (show Word c ((r::u)++t::l) from h).split
  have he := h₁.positive (by simp)
  have h₀ := h₁
  cases h₁ with
  | link hrc hc hd hp _ =>
    cases h₂ with
    | link htc _ hd' _ _ =>
      have hv := Nat.dvd_sub (ht.trans hd') (hr.trans hd)
      rw [show c + 10 * distance (r :: u)-10-(c-10)=10*distance (r::u) by omega] at hv
      obtain ⟨e,heq⟩ := hh r (by simp)
      have hs := (divisor_linear (show r = 1+s*e by omega)).of_dvd_left hr
      apply Nat.le_of_dvd he
      exact hs.symm.mul_dvd_of_dvd_of_dvd (stride_dvd hh)
        ((hp.of_dvd_left hr).dvd_of_dvd_mul_left hv)


theorem stride_first (hr : r ∈ l) : ∃ u v, l=u++r::v ∧ r ∉ u := by
  induction l with
  | nil => simp at hr
  | cons x l ih =>
    by_cases he : x=r
    · exact ⟨[],l,by simp [he]⟩
    obtain ⟨u,v,h,h'⟩ := ih ((List.mem_cons.mp hr).resolve_left (Ne.symm he))
    exact ⟨x::u,v,by simp [h,Ne.symm he,h']⟩

theorem stride_count (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1) (r : ℕ) :
    s*r*l.count r ≤ distance l+s*r := by
  induction len : l.length using Nat.strong_induction_on generalizing c l with
  | h len ih =>
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.length_cons] at len
      by_cases hx : x=r
      · subst x
        rw [List.count_cons_self,Nat.mul_succ]
        by_cases hm : r ∈ l
        · obtain ⟨u,v,rfl,hne⟩ := stride_first hm
          rw [List.length_append,List.length_cons] at len
          have h' : Word c ((r::u)++r::v) := h
          have hd := h.stride_between (p:=r) (s:=s)
            (fun x hx => hh x (by simp at hx ⊢; tauto)) (dvd_refl _) (dvd_refl _)
          have hv := ih (r::v).length (by simp;omega) h'.split.2
            (fun x hx => hh x (by simp at hx ⊢;tauto)) rfl
          rw [List.count_append,List.count_eq_zero_of_not_mem hne,zero_add,
            show r::(u++r::v)=(r::u)++r::v by rfl,show distance ((r::u)++r::v)=
              distance (r::u)+distance (r::v) by simp [distance,add_assoc]]
          omega
        rw [List.count_eq_zero_of_not_mem hm]
        simp
      rw [List.count_cons_of_ne hx,distance_cons]
      have := ih l.length (by omega) h.next (fun x hx => hh x (by simp [hx])) rfl
      omega

end ZeroSpacing.Word


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

theorem stride_sum (hl : ∀ x ∈ l, x ∈ S) : distance l = ∑ x ∈ S, (x-1)*l.count x := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr := hl r (by simp)
    have he (x : ℕ) : (x-1)*(r::l).count x=(x-1)*l.count x + if r=x then r-1 else 0 := by
      by_cases hx : r=x
      · subst x; simp [Nat.mul_succ]
      simp [List.count_cons_of_ne hx,hx]
    rw [distance_cons,ih (fun x hx => hl x (by simp [hx]))]
    simp_rw [he]
    rw [sum_add_distrib,add_comm]
    simp [hr]

theorem stride_charge (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1) (r : ℕ) :
    s*((r-1)*l.count r) ≤ distance l+s*(r-1) := by
  have hv := h.stride_count hh r
  cases he : l.count r with
  | zero => simp
  | succ k =>
    rw [he,Nat.mul_succ] at hv
    rw [Nat.mul_succ,mul_add]
    apply Nat.add_le_add_right
    rw [←mul_assoc]
    apply (Nat.mul_le_mul_right k (Nat.mul_le_mul_left s (Nat.sub_le r 1))).trans
    omega

theorem stride_mass (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1)
    (hl : ∀ x ∈ l, x ∈ S) :
    s*distance l ≤ S.card*distance l+s*∑ x ∈ S, (x-1) := by
  have hv := sum_le_sum (s:=S) (fun x _ => h.stride_charge hh x)
  rw [←mul_sum,←stride_sum hl,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at hv
  exact hv

theorem stride_max (h : Word c l) (hh : ∀ x ∈ l, s ∣ x-1)
    (hl : ∀ x ∈ l, x ∈ S) (hs : 2*S.card ≤ s) (hp : 0<s) (hr : 0<R)
    (hb : ∀ x ∈ S, x ≤ R) :
    distance l < s*R ∧ l.count R ≤ 1 := by
  have hv := h.stride_mass hh hl
  have hu : ∑ x ∈ S, (x-1) ≤ S.card*(R-1) := by
    simpa using sum_le_sum (s:=S) (fun x hx => Nat.sub_le_sub_right (hb x hx) 1)
  have hh' : distance l ≤ s*(R-1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<s-S.card by omega)
    rw [Nat.sub_mul]
    have hv' := Nat.mul_le_mul_left s
      (hu.trans (Nat.mul_le_mul_right (R-1) (show S.card ≤ s-S.card by omega)))
    rw [mul_left_comm] at hv'
    omega
  have hd := hh'.trans_lt (Nat.mul_lt_mul_of_pos_left (show R-1<R by omega) hp)
  refine ⟨hd,?_⟩
  by_contra! hn
  have := (Nat.mul_le_mul_left (s*R) (show 2 ≤ l.count R by omega)).trans (h.stride_count hh R)
  omega

theorem stride_len (h : Word c l) (hh : ∀ x ∈ S, s ∣ x-1)
    (hl : ∀ x ∈ l, x ∈ S) (hs : 2*S.card ≤ s) (hp : 0<s)
    (hb : ∀ x ∈ S, 0<x) :
    l.length+1 ≤ 2^S.card := by
  induction S using Finset.strongInductionOn generalizing c l with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem _ _
      have hcard := card_erase_of_mem hr
      have hlen := h.stride_max (fun x hx => hh x (hl x hx)) hl hs hp (hb R hr) (fun x hx => le_max' S x hx)
      have hc : (S.erase R).card+1=S.card := by have := card_pos.mpr he;omega
      rw [←hc,pow_succ']
      have hm : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) →
          u.length+1 ≤ 2^(S.erase R).card := by
        intro d u hw hu
        apply ih (S.erase R) (erase_ssubset hr) hw _ hu (by omega)
          (fun x hx => hb x (mem_erase.mp hx).2)
        intro x hx
        exact hh x (mem_erase.mp hx).2
      exact (h.divide_at hl hm).trans (Nat.mul_le_mul_right _ (by omega))
    have : l=[] := by
      by_contra hn
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hn
      exact he ⟨_,hl x hx⟩
    simp [this,Nat.one_le_pow]

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

theorem can_pay (hz : M ∣ c+10*z) (hc : 10 ≤ c)
    (hd : t ∣ c-10) (hp : t.Coprime 10) (ht : t ∣ M) :
    t-1 ≤ z ∧ M ∣ (c+10*(t-1))+10*(z-(t-1)) := by
  have hh := Nat.dvd_sub (ht.trans hz) hd
  rw [show c+10*z-(c-10)=10*(z+1) by omega] at hh
  have := Nat.le_of_dvd (Nat.succ_pos z) (hp.dvd_of_dvd_mul_left hh)
  refine ⟨by omega,?_⟩
  rwa [show c+10*(t-1)+10*(z-(t-1))=c+10*z by omega]

theorem gap_pay (hz : M ∣ c+10*z)
    (hd : t ∣ c+10*d-10) (hp : t.Coprime 10) (ht : t ∣ M)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : r ∣ M)
    (hv : d < r) (hw : d < t) (hn : d ≠ 1) :
    d ≤ z ∧ M ∣ (c+10*d)+10*(z-d) := by
  have hl : d ≤ z := by
    by_contra! hh
    have h₁ := Nat.dvd_sub (hr.trans hz) he
    rw [Nat.add_sub_cancel_left] at h₁
    have h₀ : z=0 := by
      by_contra! h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (hq.dvd_of_dvd_mul_left h₁)
      omega
    rw [h₀,mul_zero,add_zero] at hz
    have h₂ := Nat.dvd_sub hd (ht.trans hz)
    rw [show c+10*d-10-c=10*(d-1) by omega] at h₂
    have := Nat.le_of_dvd (by omega : 0<d-1) (hp.dvd_of_dvd_mul_left h₂)
    omega
  refine ⟨hl,?_⟩
  rwa [show c+10*d+10*(z-d)=c+10*z by omega]


theorem gap_chain (h : Word c l)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ∣ M)
    (hr : r ∈ S) (hp : r.Coprime 10) (hd : r ∣ c) (hz : M ∣ c+10*z) :
    distance l < z+m := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r z with
  | h len ih =>
    rcases h.first_large hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      obtain ⟨ha,hb⟩ := hs' t h3
      obtain ⟨hu,hv'⟩ := hs' r hr
      obtain ⟨h₁,h₂⟩ := gap_pay hz ht' hp' hb hd hp hv' (h1.trans_le hu) (h1.trans_le ha) h2
      obtain ⟨h₃,h₄⟩ := can_pay h₂ hc' ht' hp' hb
      have := ih v.length (by omega) hv (hs.inside h6) h3 hp' hd' h₄ rfl
      omega

theorem barrier (h : Word c l) (hs : smallOffsets S m l)
    (hs' : ∀ t ∈ S, m ≤ t ∧ t ∣ M) (hm : 0 < M) (hp : M.Coprime 10) :
    distance l+2 < M+2*m := by
  rcases h.first_large hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  obtain ⟨z,hz,hdv⟩ := negative_residue hm hp (c+10*d)
  rw [add_comm] at hdv
  cases hw with
  | link ht hc ht' hp' hv =>
    obtain ⟨h₁,h₂⟩ := can_pay hdv hc ht' hp' (hs' t h3).2
    have := hv.gap_chain (hs.inside h6) hs' h3 hp' hd' h₂
    omega



theorem barrier_lcm (hs : ∀ t ∈ S, t.Coprime 10) : (S.lcm id).Coprime 10 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm t (S.lcm id)).Coprime 10
    exact ((hs t (by simp)).mul_left (ih (fun r hr => hs r (by simp [hr])))).of_dvd_left
      (Nat.lcm_dvd_mul _ _)

theorem barrier_reduced (h : Word c l) (hs : smallOffsets S m l)
    (hs' : ∀ t ∈ S, m ≤ t ∧ t ∣ M ∧ t.Coprime 10) (hm : 0 < M) :
    distance l+2 < M+2*m := by
  have hd : S.lcm id ∣ M := Finset.lcm_dvd (fun t ht => (hs' t ht).2.1)
  have hp := barrier_lcm (S:=S) (fun t ht => (hs' t ht).2.2)
  have hh := h.barrier hs (fun t ht => ⟨(hs' t ht).1,Finset.dvd_lcm (f:=id) ht⟩)
    (Nat.pos_of_dvd_of_pos hd hm) hp
  exact hh.trans_le (Nat.add_le_add_right (Nat.le_of_dvd hm hd) _)

theorem segment_word (h : Word c l) (hu : segmentOf u l) : ∃ d, Word d u := by
  obtain ⟨v,w,rfl⟩ := hu
  rw [List.append_assoc] at h
  exact ⟨_,h.split.2.split.1⟩

theorem letter_info (h : Word c l) (hr : r ∈ l) : 1<r ∧ r.Coprime 10 := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hr
  cases h.split.2 with
  | link ht _ _ hp _ => exact ⟨ht,hp⟩

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

theorem only_one (h : Word c l) (hl : ∀ r ∈ l, r=p) (hp : 0<p) : distance l < p := by
  cases l with
  | nil => simpa
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp;omega
    | cons t l =>
      exact absurd (hr.trans (hl t (by simp)).symm) h.different

theorem omit_smallest (h : Word c l) (hh : ∀ r ∈ l, p ≤ r ∧ r ∣ M)
    (hp : 0<p) (hd : p ∣ M) (hm : 0<M)
    (hc : ∀ r ∈ l, r ≠ p → r.Coprime p) :
    distance l+2 < M/p+2*p := by
  let S := l.toFinset.erase p
  have hs : smallOffsets S p l := by
    intro u hu hx
    obtain ⟨d,hw⟩ := h.segment_word hu
    apply hw.only_one _ hp
    intro r hr
    by_contra! he
    exact hx r hr (mem_erase.mpr ⟨he,List.mem_toFinset.mpr (hu.subset hr)⟩)
  apply h.barrier_reduced hs _ (Nat.div_pos (Nat.le_of_dvd hm hd) hp)
  intro r hr
  obtain ⟨he,hri⟩ := mem_erase.mp hr
  have ht := List.mem_toFinset.mp hri
  exact ⟨(hh r ht).1,Nat.dvd_div_of_mul_dvd
    ((hc r ht he).symm.mul_dvd_of_dvd_of_dvd hd (hh r ht).2),(h.letter_info ht).2⟩

theorem omit_prime (h : Word c l) (hh : ∀ r ∈ l, p ≤ r ∧ r ∣ M ∧ r.Prime)
    (hp : p ∈ l) (hm : 0<M) : distance l+2 < M/p+2*p := by
  apply h.omit_smallest (fun r hr => ⟨(hh r hr).1,(hh r hr).2.1⟩)
    (hh p hp).2.2.pos (hh p hp).2.1 hm
  intro r hr he
  exact (Nat.coprime_primes (hh r hr).2.2 (hh p hp).2.2).mpr he


theorem two_small (h : Word c l) (hl : ∀ r ∈ l, r=3 ∨ r=7) : distance l < 9 := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp;omega
    | cons t l =>
      have ht := hl t (by simp)
      have he := h.different
      cases l with
      | nil => simp;omega
      | cons x l =>
        have hx := hl x (by simp)
        have he' := h.next.different
        have hxr : x=r := by omega
        subst x
        have hd := (show Word c (r::([t]++r::l)) from h).between
        rcases hr with rfl|rfl <;> rcases ht with rfl|rfl <;> exact absurd hd (by decide)

theorem omit_two (h : Word c l)
    (hh : ∀ r ∈ l, r=3 ∨ r=7 ∨ (9 ≤ r ∧ r ∣ M)) (hm : 0<M) :
    distance l+2 < M+18 := by
  let S := l.toFinset.filter (fun x => 9 ≤ x)
  have hs : smallOffsets S 9 l := by
    intro u hu hx
    obtain ⟨d,hw⟩ := h.segment_word hu
    apply hw.two_small
    intro r hr
    have ht := hu.subset hr
    have hn : ¬9≤r := fun he => hx r hr (mem_filter.mpr ⟨List.mem_toFinset.mpr ht,he⟩)
    have := hh r ht
    omega
  apply h.barrier_reduced hs _ hm
  intro r hr
  obtain ⟨ht,he⟩ := mem_filter.mp hr
  have ht := List.mem_toFinset.mp ht
  refine ⟨he,?_,(h.letter_info ht).2⟩
  have := hh r ht
  rcases this with h|h|h
  · omega
  · omega
  exact h.2

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

def shortPair (d : ℕ) := d=0 ∨ d=2 ∨ d=6 ∨ d=8
def smallThree (x : ℕ) := x=3 ∨ x=7 ∨ x=11
def blocked (B : ℕ) := B%11=1 ∨ B%11=4 ∨ B%11=5 ∨ B%11=6 ∨ B%11=7 ∨ B%11=10

theorem pair_distance (h : Word c l) (hl : ∀ r ∈ l, r=3 ∨ r=7) :
    shortPair (distance l) := by
  have hv := h.two_small hl
  unfold shortPair
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp;omega
    | cons t l =>
      have ht := hl t (by simp)
      have he := h.different
      rw [distance_cons,distance_cons] at hv ⊢
      omega

theorem single_eleven (h : Word c (11::l)) (hl : ∀ r ∈ l, smallThree r) :
    11 ∉ l := by
  intro hm
  obtain ⟨u,v,rfl,hn⟩ := stride_first hm
  have hd := h.between
  have hp := h.next.split.1.pair_distance (by
    intro r hr
    have hh := hl r (by simp [hr])
    have : r ≠ 11 := by rintro rfl; contradiction
    unfold smallThree at hh;omega)
  rw [distance_cons] at hd
  unfold shortPair at hp;omega

theorem three_distance (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 8 ∨ ∃ x y, shortPair x ∧ shortPair y ∧
      distance l=x+10+y ∧ c%11=(x+10)%11 := by
  by_cases hm : 11∈l
  · obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
    obtain ⟨h₁,h₂⟩ := h.split
    have hv := h₂.single_eleven (fun r hr => hl r (by simp [hr]))
    have hu : 11 ∉ u := by
      intro hi
      obtain ⟨w,x,rfl⟩ := List.append_of_mem hi
      rw [List.append_assoc,List.cons_append] at h hl
      exact h.split.2.single_eleven (fun r hr => hl r (by simp [hr])) (by simp)
    right
    refine ⟨distance u,distance v,h₁.pair_distance ?_,h₂.next.pair_distance ?_,?_,?_⟩
    · intro r hr
      have hh := hl r (by simp [hr])
      have : r ≠ 11 := by rintro rfl;contradiction
      unfold smallThree at hh;omega
    · intro r hr
      have hh := hl r (by simp [hr])
      have : r ≠ 11 := by rintro rfl;contradiction
      unfold smallThree at hh;omega
    · simp [distance,add_assoc]
    cases h₂ with
    | link _ hc hd _ _ => omega
  left
  have := h.two_small (by
    intro r hr
    have hh := hl r hr
    have : r ≠ 11 := by rintro rfl;contradiction
    unfold smallThree at hh;omega)
  omega


theorem three_bound (h : Word c l) (hl : ∀ r ∈ l, smallThree r) :
    distance l ≤ 26 := by
  rcases h.three_distance hl with ha|⟨x,y,hx,hy,hd,_⟩
  · omega
  unfold shortPair at hx hy;omega

theorem three_blocked (h : Word c l) (hl : ∀ r ∈ l, smallThree r)
    (hd : 14 ≤ distance l) (hz : z=0 ∨ z+1=distance l) :
    blocked (c+10*z) := by
  rcases h.three_distance hl with ha|⟨x,y,hx,hy,hd',he⟩
  · omega
  unfold shortPair at hx hy
  unfold blocked
  rcases hz with hz|hz
  · omega
  have hh : (c+10*z+y)%11=1 := by omega
  omega

variable {M : ℕ}
def keptLarge (M x : ℕ) := 13 ≤ x ∧ x ∣ M

theorem three_front (hl : ∀ r ∈ l, smallThree r ∨ keptLarge M r) :
    (∀ r ∈ l, smallThree r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, smallThree t) ∧ keptLarge M r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases hl x (by simp) with hx|hx
    · rcases ih (fun t ht => hl t (by simp [ht])) with ha|⟨u,r,v,he,hu,hr⟩
      · left
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hx
        exact ha t ht
      right
      refine ⟨x::u,r,v,by rw [he];rfl,?_,hr⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hx
      exact hu t ht
    exact .inr ⟨[],x,l,rfl,by simp,hx⟩

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

instance decideBlocked (x : ℕ) : Decidable (blocked x) := by
  unfold blocked
  infer_instance

set_option maxHeartbeats 800000 in
theorem jump_residues : ∀ a t : Fin 11, t.val ≠ 0 →
    ∃ k : Fin 5, ¬ blocked (a.val+t.val*k.val) := by decide +kernel

theorem safe_jump (ht : t%11 ≠ 0) (a : ℕ) :
    ∃ k < 5, ¬blocked (a+t*k) := by
  obtain ⟨k,hk⟩ := jump_residues ⟨a%11,by omega⟩ ⟨t%11,by omega⟩ ht
  have he : (a+t*k.val)%11=(a%11+t%11*k.val)%11 := by
    simp [Nat.add_mod,Nat.mul_mod]
  refine ⟨k.val,k.isLt,?_⟩
  change ¬ blocked (a%11+t%11*k.val) at hk
  unfold blocked at *
  rwa [he]

theorem safe_residue (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) (c : ℕ) :
    ∃ z<5*M, M ∣ c+10*z ∧ ¬blocked (c+10*z) := by
  obtain ⟨z,hz,hd⟩ := negative_residue hm hp c
  obtain ⟨k,hk,hb⟩ := safe_jump (show 10*M%11 ≠ 0 by omega) (c+10*z)
  refine ⟨z+M*k,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left M (show k≤4 by omega)
    omega
  · rw [show c+10*(z+M*k)=(10*z+c)+M*(10*k) by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  rwa [show c+10*(z+M*k)=(c+10*z)+10*M*k by ring]


theorem safe_pay (h : Word c u) (hl : ∀ r ∈ u, smallThree r)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : keptLarge M t)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance u ≤ z := by
  have h₁ := Nat.dvd_sub (hr.2.trans hz) he
  rw [Nat.add_sub_cancel_left] at h₁
  have h₂ := hq.dvd_of_dvd_mul_left h₁
  have h₃ := Nat.dvd_sub hd (ht.2.trans hz)
  rw [show c+10*distance u-10-(c+10*z)=10*(distance u-z-1) by omega] at h₃
  have h₄ := hp.dvd_of_dvd_mul_left h₃
  have hv := h.three_bound hl
  by_contra! hn
  have hw : z=0 ∨ 13 ≤ z := by
    by_cases h0 : z=0
    · exact .inl h0
    exact .inr (hr.1.trans (Nat.le_of_dvd (by omega) h₂))
  have hu : z+1=distance u ∨ 13 ≤ distance u-z-1 := by
    by_cases h0 : z+1=distance u
    · exact .inl h0
    exact .inr (ht.1.trans (Nat.le_of_dvd (by omega) h₄))
  have := h.not_one
  exact hb (h.three_blocked hl (by omega) (by omega))

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M : ℕ}

theorem safe_continue (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hz : M ∣ c+10*z) (hb : ¬blocked (c+10*z))
    (he : r ∣ c) (hq : r.Coprime 10) (hr : keptLarge M r) :
    distance l ≤ z+26 := by
  induction len : l.length using Nat.strong_induction_on generalizing l c z r with
  | h len ih =>
    rcases three_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
    · have := h.three_bound hs;omega
    rw [List.length_append,List.length_cons] at len
    obtain ⟨h₁,h₂⟩ := h.split
    have hd' := h₂.previous_dvd
    cases h₂ with
    | link _ hc hd hp hv =>
      have ha := h₁.safe_pay hu hz hb hd hp ht he hq hr
      have he₁ : c+10*distance u+10*(z-distance u)=c+10*z := by omega
      have hz₁ : M ∣ c+10*distance u+10*(z-distance u) := by rwa [he₁]
      obtain ⟨h₃,h₄⟩ := can_pay hz₁ hc hd hp ht.2
      have he₂ : c+10*distance u+10*(t-1)+10*(z-distance u-(t-1))=c+10*z := by omega
      have hh := ih v.length (by omega) hv (fun x hx => hl x (by simp [hx])) h₄
        (by rw [he₂];exact hb) hd' hp ht rfl
      rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
      omega

theorem barrier_eleven (h : Word c l) (hl : ∀ x ∈ l, smallThree x ∨ keptLarge M x)
    (hm : 0<M) (hp : M.Coprime 10) (hn : ¬11 ∣ M) :
    distance l < 5*M+52 := by
  rcases three_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
  · have := h.three_bound hs;omega
  obtain ⟨h₁,h₂⟩ := h.split
  have hx := h₁.three_bound hu
  obtain ⟨z,hz,hm',hb⟩ := safe_residue hm hp hn (c+10*distance u)
  have hd' := h₂.previous_dvd
  cases h₂ with
  | link _ hc hd hp hv =>
    obtain ⟨h₃,h₄⟩ := can_pay hm' hc hd hp ht.2
    have hh := hv.safe_continue (fun x hx => hl x (by simp [hx])) h₄
      (by rwa [show c+10*distance u+10*(t-1)+10*(z-(t-1))=c+10*distance u+10*z by omega])
      hd' hp ht
    rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
    omega

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

def pairLetters (p q x : ℕ) := x=p ∨ x=q

theorem pair_unique (h : Word c (q::l)) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : q ∉ l := by
  intro hm
  obtain ⟨u,v,rfl,hn⟩ := stride_first hm
  have he : ∀ r ∈ u, r=p := by
    intro r hr
    exact (hl r (by simp [hr])).resolve_right (by rintro rfl;contradiction)
  have hd := h.between
  have hh := h.next.split.1
  have ht := hh.only_one he (by omega)
  have hv := hh.not_one
  rw [distance_cons] at hd
  have ha := Nat.le_of_dvd (by omega : 0 < q-1+distance u) hd
  have hb := Nat.le_of_dvd (by omega : 0 < q-1+distance u-q) (Nat.dvd_sub hd (dvd_refl _))
  omega

theorem single_choice (h : Word c l) (hl : ∀ r ∈ l, r=p) :
    distance l = 0 ∨ distance l=p-1 := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp [hr]
    | cons t l => exact absurd (hr.trans (hl t (by simp)).symm) h.different

theorem pair_choice (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) :
    distance l < p ∨ ∃ x y, (x=0 ∨ x=p-1) ∧ (y=0 ∨ y=p-1) ∧
        distance l=x+(q-1)+y ∧ q ∣ c+10*x-10 ∧ 10 ≤ c+10*x := by
  by_cases hm : q∈l
  · obtain ⟨u,v,rfl,hn⟩ := stride_first hm
    obtain ⟨h₁,h₂⟩ := h.split
    have hv := h₂.pair_unique hp hq (fun r hr => hl r (by simp [hr]))
    right
    refine ⟨distance u,distance v,h₁.single_choice ?_,h₂.next.single_choice ?_,?_,?_⟩
    · intro r hr
      exact (hl r (by simp [hr])).resolve_right (by rintro rfl;contradiction)
    · intro r hr
      exact (hl r (by simp [hr])).resolve_right (by rintro rfl;contradiction)
    · simp [distance,add_assoc]
    cases h₂ with
    | link _ hc hd _ _ => exact ⟨hd,hc⟩
  left
  exact h.only_one (fun r hr => (hl r hr).resolve_right (by rintro rfl;contradiction)) (by omega)

theorem pair_bound (h : Word c l) (hp : 1<p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) : distance l+3 ≤ q+2*p := by
  rcases h.pair_choice hp hq hl with hu|⟨x,y,hx,hy,he,_⟩ <;> omega


def forbiddenPair (p q : ℕ) : Finset ℕ :=
  {10*(p-1)%q,0,10*(p-3)%q,20*(p-2)%q}

theorem forbidden_count (p q : ℕ) : (forbiddenPair p q).card ≤ if p=3 then 2 else 4 := by
  split_ifs with hp
  · subst p
    have he : forbiddenPair 3 q={20%q,0} := by
      ext i
      change i ∈ ({20%q,0,0%q,20%q} : Finset ℕ) ↔ _
      simp;tauto
    rw [he]
    exact (card_insert_le _ _).trans (by simp)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (by simp)) _)) _)

theorem forbidden_of_eq {f B : ℕ} (he : B=f+(c+10*x-10)+q*e) (hd : q ∣ c+10*x-10) :
    B%q=f%q := by
  apply Eq.symm
  exact (Nat.modEq_iff_dvd' (by omega : f≤B)).mpr (by rw [he,Nat.add_assoc,Nat.add_sub_cancel_left]
                                                      exact dvd_add hd (dvd_mul_right _ _))

theorem pair_forbidden (h : Word c l) (hp : 3≤p) (hq : p<q)
    (hl : ∀ r ∈ l, pairLetters p q r) (hd : p≤distance l) (hz : z=0 ∨ z+1=distance l) :
    (c+10*z+10*(p-2))%q ∈ forbiddenPair p q := by
  rcases h.pair_choice (by omega : 1<p) hq hl with hu|⟨x,y,hx,hy,he,hh,hc⟩
  · omega
  simp only [forbiddenPair,mem_insert,mem_singleton]
  rcases hz with hz|hz
  · rcases hx with hx|hx
    · exact Or.inl (forbidden_of_eq (e:=0) (by omega) hh)
    right;left
    simpa using forbidden_of_eq (f:=0) (B:=c+10*z+10*(p-2)) (e:=0) (by omega) hh
  right;right
  rcases hy with hy|hy
  · left;exact forbidden_of_eq (e:=10) (by omega) hh
  right;exact forbidden_of_eq (e:=10) (by omega) hh

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M U W k a : ℕ} {F : Finset ℕ} {A : ℕ → Prop}

theorem skip_holes (hqt : q.Coprime t) (hk : k ≤ q) (hf : F.card < k) (a : ℕ) :
    ∃ i < k, (a+t*i)%q ∉ F := by
  let f := fun i => (a+t*i)%q
  have hin : Set.InjOn f ↑(range k) := by
    intro x hx y hy hxy
    have he : a+t*x ≡ a+t*y [MOD q] := hxy
    have ht : t*x ≡ t*y [MOD q] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he
    exact (ht.cancel_left_of_coprime hqt).eq_of_lt_of_lt ((mem_range.mp hx).trans_le hk)
      ((mem_range.mp hy).trans_le hk)
  by_contra! hn
  have hs : (range k).image f ⊆ F := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hn x (mem_range.mp hx)
  have := card_le_card hs
  rw [card_image_of_injOn hin,card_range] at this
  omega

structure BarrierPlan (A : ℕ → Prop) (q a U W k : ℕ) (F : Finset ℕ) : Prop where
  width : W ≤ 2*U
  size : F.card < k
  choices : k ≤ q
  bounded : ∀ {c l}, Word c l → (∀ r ∈ l, A r) → distance l ≤ W
  blocked : ∀ {c l z}, Word c l → (∀ r ∈ l, A r) →
    U < distance l → (z=0 ∨ z+1=distance l) → (c+10*z+a)%q ∈ F

theorem BarrierPlan.choose (f : BarrierPlan A q a U W k F) (hm : 0<M) (hp : M.Coprime 10)
    (hn : q.Coprime (10*M)) (c : ℕ) :
    ∃ z<k*M, M ∣ c+10*z ∧ (c+10*z+a)%q ∉ F := by
  obtain ⟨z,hz,hd⟩ := negative_residue hm hp c
  obtain ⟨i,hi,hb⟩ := skip_holes hn f.choices f.size (c+10*z+a)
  refine ⟨z+M*i,?_,?_,?_⟩
  · have := Nat.mul_le_mul_right M hi
    rw [Nat.succ_mul,mul_comm i] at this
    omega
  · rw [show c+10*(z+M*i)=(10*z+c)+M*(10*i) by ring]
    exact dvd_add hd (dvd_mul_right _ _)
  rwa [show c+10*(z+M*i)+a=(c+10*z+a)+10*M*i by ring]


theorem BarrierPlan.pay (f : BarrierPlan A q a U W k F) (h : Word c u)
    (hl : ∀ x ∈ u, A x) (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (hd : t ∣ c+10*distance u-10) (hp : t.Coprime 10) (ht : U≤t ∧ t ∣ M)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : U≤r ∧ r ∣ M) :
    distance u ≤ z := by
  have h₁ := Nat.dvd_sub (hr.2.trans hz) he
  rw [Nat.add_sub_cancel_left] at h₁
  have h₂ := hq.dvd_of_dvd_mul_left h₁
  have h₃ := Nat.dvd_sub hd (ht.2.trans hz)
  rw [show c+10*distance u-10-(c+10*z)=10*(distance u-z-1) by omega] at h₃
  have h₄ := hp.dvd_of_dvd_mul_left h₃
  have hv := (f.bounded h hl).trans f.width
  by_contra! hn
  have hw : z=0 ∨ U ≤ z := by
    by_cases h0 : z=0
    · exact .inl h0
    exact .inr (hr.1.trans (Nat.le_of_dvd (by omega) h₂))
  have hu : z+1=distance u ∨ U ≤ distance u-z-1 := by
    by_cases h0 : z+1=distance u
    · exact .inl h0
    exact .inr (ht.1.trans (Nat.le_of_dvd (by omega) h₄))
  have := h.not_one
  exact hb (f.blocked h hl (by omega) (by omega))

theorem plan_front (hl : ∀ r ∈ l, A r ∨ (U≤r ∧ r ∣ M)) :
    (∀ r ∈ l, A r) ∨ ∃ u r v, l=u++r::v ∧
        (∀ t ∈ u, A t) ∧ (U≤r ∧ r ∣ M) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rcases hl x (by simp) with hx|hx
    · rcases ih (fun t ht => hl t (by simp [ht])) with ha|⟨u,r,v,he,hu,hr⟩
      · left
        intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hx
        exact ha t ht
      right
      refine ⟨x::u,r,v,by rw [he];rfl,?_,hr⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hx
      exact hu t ht
    exact .inr ⟨[],x,l,rfl,by simp,hx⟩

theorem BarrierPlan.chain (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hz : M ∣ c+10*z) (hb : (c+10*z+a)%q ∉ F)
    (he : r ∣ c) (hq : r.Coprime 10) (hr : (U≤r ∧ r ∣ M)) :
    distance l ≤ z+W := by
  induction len : l.length using Nat.strong_induction_on generalizing l c z r with
  | h len ih =>
    rcases plan_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
    · have := f.bounded h hs;omega
    rw [List.length_append,List.length_cons] at len
    obtain ⟨h₁,h₂⟩ := h.split
    have hd' := h₂.previous_dvd
    cases h₂ with
    | link _ hc hd hp hv =>
      have ha := f.pay h₁ hu hz hb hd hp ht he hq hr
      have he₁ : c+10*distance u+10*(z-distance u)=c+10*z := by omega
      have hz₁ : M ∣ c+10*distance u+10*(z-distance u) := by rwa [he₁]
      obtain ⟨h₃,h₄⟩ := can_pay hz₁ hc hd hp ht.2
      have he₂ : c+10*distance u+10*(t-1)+10*(z-distance u-(t-1))=c+10*z := by omega
      have hh := ih v.length (by omega) hv (fun x hx => hl x (by simp [hx])) h₄
        (by rw [he₂];exact hb) hd' hp ht rfl
      rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
      omega

theorem BarrierPlan.bound (f : BarrierPlan A q a U W k F) (h : Word c l) (hl : ∀ x ∈ l, A x ∨ (U≤x ∧ x ∣ M))
    (hm : 0<M) (hp : M.Coprime 10) (hn : q.Coprime (10*M)) :
    distance l < k*M+2*W := by
  rcases plan_front hl with hs|⟨u,t,v,rfl,hu,ht⟩
  · have := f.bounded h hs;have := Nat.mul_pos (Nat.zero_lt_of_lt f.size) hm;omega
  obtain ⟨h₁,h₂⟩ := h.split
  have hx := f.bounded h₁ hu
  obtain ⟨z,hz,hm',hb⟩ := f.choose hm hp hn (c+10*distance u)
  have hd' := h₂.previous_dvd
  cases h₂ with
  | link _ hc hd hp hv =>
    obtain ⟨h₃,h₄⟩ := can_pay hm' hc hd hp ht.2
    have hh := f.chain hv (fun x hx => hl x (by simp [hx])) h₄
      (by rwa [show c+10*distance u+10*(t-1)+10*(z-(t-1))=c+10*distance u+10*z by omega])
      hd' hp ht
    rw [show distance (u++t::v)=distance u+(t-1)+distance v by simp [distance,add_assoc]]
    omega



def pairTries (p : ℕ) := if p=3 then 3 else 5

theorem pair_plan (hp : 3≤p) (hq : p<q) (hq' : 5≤q)
    (hu : p≤U) (hw : q+2*p ≤ 2*U+3) :
    BarrierPlan (pairLetters p q) q (10*(p-2)) U (q+2*p-3) (pairTries p)
      (forbiddenPair p q) := by
  refine ⟨by omega,?_,?_,?_,?_⟩
  · have := forbidden_count p q
    unfold pairTries;split_ifs at * <;>omega
  · unfold pairTries;split <;> omega
  · intro c l h hl
    have := h.pair_bound (by omega : 1<p) hq hl;omega
  · intro c l z h hl hd hz
    exact h.pair_forbidden hp hq hl (hu.trans hd.le) hz

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M U H : ℕ}

structure PrimesOf (l : List ℕ) (M R : ℕ) : Prop where
  primes : ∀ r ∈ l, Nat.Prime r
  size : ∀ r ∈ l, r ≤ R
  divides : ∀ r ∈ l, r ∣ M
  positive : 0 < M

theorem prime_lcm (hs : ∀ t ∈ S, t.Coprime p) : (S.lcm id).Coprime p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm t (S.lcm id)).Coprime p
    exact ((hs t (by simp)).mul_left (ih (fun r hr => hs r (by simp [hr])))).of_dvd_left
      (Nat.lcm_dvd_mul _ _)

theorem lcm_pair (h : Word c l) (f : PrimesOf l M R)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p < q)
    (hu : ∀ x ∈ l, x ≠ p → x ≠ q → U ≤ x) :
    ∃ H, 0<H ∧ p*q*H ≤ M ∧ H.Coprime 10 ∧ q.Coprime (10*H) ∧
      ∀ x ∈ l, pairLetters p q x ∨ (U≤x ∧ x ∣ H) := by
  let S := (l.toFinset.erase p).erase q
  let H := S.lcm id
  have hf (x) (hx : x ∈ S) : x∈l ∧ x ≠ p ∧ x ≠ q := by
    simpa [S,and_assoc,and_left_comm,and_comm] using hx
  have hd : H ∣ M := Finset.lcm_dvd (fun x hx => f.divides x (hf x hx).1)
  have ha : H.Coprime p := prime_lcm (fun x hx =>
    (Nat.coprime_primes (f.primes x (hf x hx).1) (f.primes p hp)).mpr (hf x hx).2.1)
  have hb : H.Coprime q := prime_lcm (fun x hx =>
    (Nat.coprime_primes (f.primes x (hf x hx).1) (f.primes q hq)).mpr (hf x hx).2.2)
  have hc : p.Coprime q := (Nat.coprime_primes (f.primes p hp) (f.primes q hq)).mpr hne.ne
  refine ⟨H,Nat.pos_of_dvd_of_pos hd f.positive,Nat.le_of_dvd f.positive
    ((ha.mul_right hb).symm.mul_dvd_of_dvd_of_dvd
      (hc.mul_dvd_of_dvd_of_dvd (f.divides p hp) (f.divides q hq)) hd),
    prime_lcm (fun x hx => (h.letter_info (hf x hx).1).2),
    (h.letter_info hq).2.mul_right hb.symm,?_⟩
  intro x hx
  by_cases he : pairLetters p q x
  · exact .inl he
  unfold pairLetters at he
  push Not at he
  exact .inr ⟨hu x hx he.1 he.2, Finset.dvd_lcm (f:=id) (by simp [S,hx,he])⟩


theorem pair_13 (h : Word c l) (f : PrimesOf l M R)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p < q)
    (hu : ∀ x ∈ l, x ≠ p → x ≠ q → U ≤ x)
    (h3 : 3≤p) (h5 : 5≤q) (ha : p≤U) (hw : q+2*p ≤ 2*U+3)
    (ht : 13*pairTries p ≤ p*q) :
    13*distance l < M+78*R := by
  obtain ⟨H,hh,hM,hp',hq',hl⟩ := h.lcm_pair f hp hq hne hu
  have hd := (pair_plan h3 hne h5 ha hw).bound h hl hh hp' hq'
  have hb := (Nat.mul_le_mul_right H ht).trans hM
  rw [mul_assoc] at hb
  have := f.size q hq
  omega

theorem pair_13_easy (h : Word c l) (f : PrimesOf l M R)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p < q)
    (hu : ∀ x ∈ l, x ≠ p → x ≠ q → U ≤ x) (ht : 13≤p*q)
    (hs : ∀ {c u}, Word c u → (∀ x ∈ u, pairLetters p q x) → distance u ≤ U) :
    13*distance l < M+78*R := by
  obtain ⟨H,hh,hM,hp',hq',hl⟩ := h.lcm_pair f hp hq hne hu
  have hplan : BarrierPlan (pairLetters p q) q 0 U (min U (3*q)) 1 ∅ := by
    refine ⟨by omega,by simp,by omega,?_,?_⟩
    · intro c u h' hu'
      have := h'.pair_bound (f.primes p hp).one_lt hne hu'
      exact le_min (hs h' hu') (by omega)
    intro c u z h' hu' hd _
    exact absurd (hs h' hu') hd.not_ge
  have hd := hplan.bound h hl hh hp' hq'
  have := (Nat.mul_le_mul_right H ht).trans hM
  have := f.size q hq
  rw [one_mul] at hd
  omega

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M U H : ℕ}

theorem letter_shape (h : Word c l) (f : PrimesOf l M R) (hx : x ∈ l) :
    x=3 ∨ x=7 ∨ x=11 ∨ x=13 ∨ 17≤x := by
  obtain ⟨ha,hb⟩ := h.letter_info hx
  have h2 : ¬ 2∣x := fun hd => absurd (hb.of_dvd_left hd) (by decide)
  have h5 : ¬ 5∣x := fun hd => absurd (hb.of_dvd_left hd) (by decide)
  have h9 : x≠9 := by
    intro he
    have hp := f.primes x hx
    rw [he] at hp
    exact absurd hp (by decide)
  omega

theorem odd_difference (h : Word c l) (hq : q ∈ l) (hx : x ∈ l) (he : q<x) :
    q+2 ≤ x := by
  have h2 : ¬ 2∣x := fun hd => absurd ((h.letter_info hx).2.of_dvd_left hd) (by decide)
  have h2' : ¬ 2∣q := fun hd => absurd ((h.letter_info hq).2.of_dvd_left hd) (by decide)
  omega

theorem tiny_with_three (h : Word c l) (f : PrimesOf l M R) (hp : 3∈l) (hq : q∈l)
    (ha : 3<q) (hb : ∀ x∈l, x≠3 → q≤x) :
    13*distance l < M+78*R := by
  by_cases h7 : 7∈l
  · apply h.pair_13_easy f hp h7 (by decide) (U:=11) _ (by decide)
    · intro c u h' hl
      exact (h'.two_small hl).le.trans (by decide)
    intro x hx hne hn
    have := h.letter_shape f hx;omega
  by_cases h13 : 13∈l
  · apply h.pair_13 f hp h13 (by decide) (U:=11) _ (by decide) (by decide)
      (by decide) (by decide) (by decide)
    intro x hx hne hn
    have h7' : x≠7 := by rintro rfl;contradiction
    have := h.letter_shape f hx;omega
  by_cases h11 : 11∈l
  · apply h.pair_13_easy f hp h11 (by decide) (U:=17) _ (by decide)
    · intro c u h' hl
      have := h'.pair_bound (by decide : 1<3) (by decide : 3<11) hl
      omega
    intro x hx hne hn
    have h7' : x≠7 := by rintro rfl;contradiction
    have h13' : x≠13 := by rintro rfl;contradiction
    have := h.letter_shape f hx;omega
  have hv : 17≤q := by
    have := h.letter_shape f hq
    have h7' : q≠7 := by rintro rfl;contradiction
    have h11' : q≠11 := by rintro rfl;contradiction
    have h13' : q≠13 := by rintro rfl;contradiction
    omega
  apply h.pair_13 f hp hq ha (U:=q) _ (by decide) (by omega) (by omega) (by omega)
    (by change 13*3≤3*q;omega)
  exact fun x hx hne _ => hb x hx hne


theorem small_head (h : Word c l) (f : PrimesOf l M R) (hp : p∈l) (hq : q∈l)
    (ha : p<q) (hb : ∀ x∈l, x≠p → q≤x) (ht : p=7 ∨ p=11) :
    13*distance l < M+78*R := by
  have h0 := h.letter_shape f hq
  have hsize : 13*pairTries p≤p*q := by
    unfold pairTries;rw [if_neg (by omega)]
    rcases ht with rfl|rfl <;> omega
  by_cases hx : q=13
  · subst q
    apply h.pair_13 f hp hq ha (U:=17) _ (by omega) (by omega)
      (by omega) (by omega) hsize
    intro x hx hn he
    have := hb x hx hn
    have := h.letter_shape f hx;omega
  apply h.pair_13 f hp hq ha (U:=q+2) _ (by omega) (by omega)
    (by omega) (by omega) hsize
  intro x hx hn he
  exact h.odd_difference hq hx (lt_of_le_of_ne (hb x hx hn) (Ne.symm he))

theorem prime_barrier (h : Word c l) (f : PrimesOf l M R) :
    13*distance l < M+78*R := by
  have hm := f.positive
  by_cases hl : l.toFinset.Nonempty
  · let p := l.toFinset.min' hl
    have hp : p∈l := List.mem_toFinset.mp (min'_mem _ _)
    have ha : ∀ x∈l, p≤x := fun x hx => min'_le _ x (List.mem_toFinset.mpr hx)
    have hr := f.size p hp
    by_cases hh : 13≤p
    · have hd := h.omit_prime (fun x hx => ⟨ha x hx,f.divides x hx,f.primes x hx⟩) hp hm
      have := (Nat.mul_le_mul_right (M/p) hh).trans (Nat.mul_div_le M p)
      omega
    by_cases he : (l.toFinset.erase p).Nonempty
    · let q := (l.toFinset.erase p).min' he
      obtain ⟨hne,hu⟩ := mem_erase.mp (show q∈l.toFinset.erase p from min'_mem _ _)
      have hq := List.mem_toFinset.mp hu
      have hb : ∀ x∈l, x≠p → q≤x :=
        fun x hx hn => min'_le _ x (mem_erase.mpr ⟨hn,List.mem_toFinset.mpr hx⟩)
      have hg := lt_of_le_of_ne (ha q hq) (Ne.symm hne)
      by_cases ht : p=3
      · rw [ht] at hp hg hb
        exact h.tiny_with_three f hp hq hg hb
      have := h.letter_shape f hp
      exact h.small_head f hp hq hg hb (by omega)
    have hsingle := h.only_one (p:=p) (by
      intro x hx;by_contra hn
      exact he ⟨x,mem_erase.mpr ⟨hn,List.mem_toFinset.mpr hx⟩⟩) (f.primes p hp).pos
    omega
  have he : l=[] := by
    by_contra hn
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hn
    exact hl ⟨x,List.mem_toFinset.mpr hx⟩
  rw [he,distance_nil];omega

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {l : List ℕ}

theorem Records.displacement (hh : Records u v l) : distance l = drift u v := by
  induction hh with
  | start => simp [drift]
  | @idle v l hr hg ih =>
    rw [ih,drift,drift, sum_Ico_succ_top hr.le,hg];simp
  | @hit v l hr hg ih =>
    rw [distance_cons,ih,drift,drift,sum_Ico_succ_top hr.le,add_comm]

theorem rate_one_even (i : ℕ) : 2 ∣ rateLevel 1 1 i := by
  unfold rateLevel
  omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem one_prime_word (hu : b < u) (hv : v ≤ n) (hl : Records u v l)
    (hf : ∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) :
    Word.PrimesOf l (rateLevel 1 1 (prevJump b n v)/2) (B b+1) := by
  let M := rateLevel 1 1 (prevJump b n v)
  obtain ⟨he,hd⟩ := h.rate_run hl hu hv hf
  rw [he] at hd
  have hx : ∀ r ∈ l, r.Prime ∧ r ≤ B b+1 ∧ r ∣ M/2 := by
    intro r hr
    obtain ⟨i,hi,hi',hg,rfl⟩ := hl.mem hr
    have hj : i ∈ events b n := mem_events.mpr ⟨⟨hu.trans_le hi,hi'.trans_le hv⟩,hg⟩
    have hr' := hf i hi hi' hg
    have hp := (h.detect_prime hj hr' (by decide) (by decide) (by decide)).2
    have h2 : (g i).Coprime 2 := (size_clean i).of_dvd_right (by decide)
    refine ⟨hp,?_,Nat.dvd_div_of_mul_dvd
      (h2.symm.mul_dvd_of_dvd_of_dvd (rate_one_even _) (hd _ hr))⟩
    have := h.wait_root hj
    unfold fixedRate at hr'
    omega
  exact ⟨fun r hr => (hx _ hr).1,fun r hr => (hx _ hr).2.1,fun r hr => (hx _ hr).2.2,
    by unfold rateLevel X;omega⟩



theorem one_drift (hu : b < u) (ht : u ≤ v) (hv : v ≤ n)
    (hf : ∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) :
    36*drift u v < 12*X b+10*T b n+156*(B b+1) := by
  obtain ⟨l,hr,hw⟩ := h.full_record hu ht hv
  have hd := hw.prime_barrier (h.one_prime_word hu hv hr hf)
  rw [hr.displacement] at hd
  have he := (h.previous_candidate (hu.trans_le ht) hv).2
  have ha := h.shift_candidate hu ht hv
  have hc := h.candidate_cap hu (ht.trans hv)
  have hj : prevJump b n v < v := (previousAt_bound (events b n) (hu.trans_le ht)).2
  change C (prevJump b n v+1) = C v at he
  unfold C X at he ha hc
  unfold rateLevel X at hd
  unfold X T;omega


theorem budget_drift : drift (b+1) n + T b n = X b := by
  have := h.shift_candidate (i:=b+1) (by omega) h.lt le_rfl
  rw [C,C,h.stop,reset h.pos h.start] at this
  have := h.lt
  unfold T X at *
  omega

theorem outside_one (hc : ¬(X n).Prime) (hu : b < u) (ht : u ≤ v) (hv : v ≤ n)
    (hf : ∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) :
    1000*drift u v < 473*X b ∧
    1000*drift u v+26*X b < 1000*drift (b+1) n ∧
    20*drift u v < 19*drift (b+1) n := by
  have hd := h.one_drift hu ht hv hf
  have ha := h.starts_after hc
  have hb : 13*1000000^2 ≤ X b := by unfold N₂ at ha;unfold X;omega
  have := sieve_sqrt_bound hb
  have := h.time501 hc
  have := h.budget_drift
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem prime_tiny10 {y : ℕ} (hy : 1<y) (hc : y.Coprime 10) (hl : y≤10) :
    y=3 ∨ y=7 ∨ y=9 := by
  have h2 : ¬2 ∣ y := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  have h5 : ¬5 ∣ y := fun hd => absurd (hc.of_dvd_left hd) (by decide)
  omega

theorem loss_cancel {x y l : ℕ} (hl : 1≤l) (hk : l≤10) (_hx : 1<x) (hy : 1<y)
    (he : e<y) (hm : 1+11*e=l*x) (hc : y.Coprime 10) (hc' : x.Coprime 10) (hxy : y.Coprime x)
    (hd : 12*x ≡ 2*(1+11*e) [MOD y]) : l=6 := by
  rw [hm,←mul_assoc] at hd
  have ha : 12 ≡ 2*l [MOD y] := hd.cancel_right_of_coprime hxy
  by_contra! hn
  have hb : y ∣ 12-2*l ∧ y ∣ 2*l-12 :=
    ⟨by rcases le_total 12 (2*l) with ht|ht
        · simp [Nat.sub_eq_zero_of_le ht]
        exact (Nat.modEq_iff_dvd' ht).mp ha.symm,
      by rcases le_total 12 (2*l) with ht|ht
         · exact (Nat.modEq_iff_dvd' ht).mp ha
         simp [Nat.sub_eq_zero_of_le ht]⟩
  have ht : y≤10 := by
    rcases lt_or_gt_of_ne hn with hu|hu
    · have := Nat.le_of_dvd (show 0<12-2*l by omega) hb.1;omega
    have := Nat.le_of_dvd (show 0<2*l-12 by omega) hb.2;omega
  rcases prime_tiny10 hy hc ht with rfl|rfl|rfl
  · change 12%3 = (2*l)%3 at ha
    have : 3∣l := by omega
    have := dvd_mul_of_dvd_left this x
    rw [←hm] at this
    have he1 : e=1 := by omega
    rw [he1] at hm
    have he2 : l=3 ∨ l=9 := by omega
    have hx2 : ¬2 ∣ x := fun hd => absurd (hc'.of_dvd_left hd) (by decide)
    rcases he2 with rfl|rfl <;> omega
  · change 12%7 = (2*l)%7 at ha;omega
  change 12%9 = (2*l)%9 at ha;omega


theorem loss_six {x y : ℕ} (hx : 1<x) (hy : 1<y)
    (hxe : e<x) (hye : e<y) (hc : y.Coprime 10) (hc' : x.Coprime 10)
    (hxy : y.Coprime x) (hm : x ∣ 1+11*e)
    (hd : 12*x ≡ 2*(1+11*e) [MOD y]) : 1+11*e=6*x := by
  obtain ⟨l,hl⟩ := hm
  rw [mul_comm x l] at hl
  have h1 : 1 ≤ l := Nat.pos_of_mul_pos_right (show 0<l*x by omega)
  have h2 : l≤10 := by
    have hu : l*x < 11*x := by omega
    have := Nat.lt_of_mul_lt_mul_right hu;omega
  have := loss_cancel h1 h2 hx hy hye hl hc hc' hxy hd
  rwa [←this]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def lossFit (e x : ℕ) := e<x ∧ x.Coprime 10 ∧ (3∣x → x≤e+3)

instance decideLoss (e x : ℕ) : Decidable (lossFit e x) := by
  unfold lossFit
  infer_instance

def thirdCheck (e x d z : ℕ) := z ∣ e+12*d-1 → lossFit e z →
    3 ∣ z ∧ 3 ∣ (x+d+z-2*e)

instance decideThirdCheck (e x d z : ℕ) : Decidable (thirdCheck e x d z) := by
  unfold thirdCheck;infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem loss_table : ∀ i : Fin 10, ∀ j : Fin 5,
    let e := 7+12*i.val
    let x := 13+22*i.val
    let d := 2+2*j.val
    lossFit e x → lossFit e (e+d) → (e+d).Coprime x →
      ∀ z : Fin 120, thirdCheck e x d z.val := by decide +kernel


set_option maxHeartbeats 1500000 in
theorem loss_classify {x y z : ℕ} (hx : lossFit e x) (hy : lossFit e y) (hz : lossFit e z)
    (hh : y.Coprime x) (he : 1+11*e=6*x) (hd : y≤e+11)
    (hv : z ∣ 12*y-(1+11*e)) :
    3 ∣ z ∧ 3 ∣ (x+y+z-3*e) := by
  have h1 := hx.1
  have h2 := hx.2.1
  have h3 : ¬2 ∣ x := fun hh => absurd (h2.of_dvd_left hh) (by decide)
  have h4 : ¬2 ∣ y := fun hh => absurd (hy.2.1.of_dvd_left hh) (by decide)
  have h5 := hy.1
  have h6 := hz.1
  have h7 : z.Coprime 2 := hz.2.1.of_dvd_right (by decide)
  have hu := Nat.le_of_dvd (show 0<12*y-(1+11*e) by omega)
    (h7.mul_dvd_of_dvd_of_dvd hv (by omega))
  obtain ⟨i,hi,he',hx'⟩ : ∃ i, i<10 ∧ e=7+12*i ∧ x=13+22*i :=
    ⟨e/12,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hy'⟩ : ∃ j, j<5 ∧ y=e+(2+2*j) :=
    ⟨(y-e-2)/2,by omega,by omega⟩
  have ht := loss_table ⟨i,hi⟩ ⟨j,hj⟩
  change lossFit (7+12*i) (13+22*i) → lossFit (7+12*i) (7+12*i+(2+2*j)) →
    (7+12*i+(2+2*j)).Coprime (13+22*i) → ∀ z : Fin 120,
      thirdCheck (7+12*i) (13+22*i) (2+2*j) z.val at ht
  rw [←he',←hx',←hy'] at ht
  have ht' : thirdCheck e x (2+2*j) z := ht hx hy hh ⟨z,by omega⟩
  rw [show x+y+z-3*e=x+(2+2*j)+z-2*e by omega]
  exact ht' (by rwa [show e+12*(2+2*j)-1=12*y-(1+11*e) by omega]) hz

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {x y z k : ℕ}

theorem loss_mod (hh : 11*X i + 10*x = C i +110*g i +10*y) :
    x ≡ y [MOD g i] := by
  have hx : g i ∣ 11*X i := dvd_mul_of_dvd_right (size_X _) _
  have hc : g i ∣ C i +110*g i :=
    dvd_add (jump_coords.mp (dvd_refl _)).2 (dvd_mul_left _ _)
  apply Nat.ModEq.cancel_left_of_coprime (size_clean i)
  calc
    10*x ≡ 11*X i + 10*x [MOD g i] := by
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hx]
    _ = C i +110*g i +10*y := hh
    _ ≡ 10*y [MOD g i] := by
      simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hc]

namespace Cycle
variable (h : Cycle b n)
include h

theorem loss_valid (hi : i ∈ events b n) (he : g i=gapTime b n i+e) : lossFit e (g i) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  have := gapPos hi
  refine ⟨by omega,size_clean _,?_⟩
  intro hd
  have := h.gap_window hl hn.le 3 (by decide) (hd.trans (jump_coords.mp (dvd_refl _)).2)
  omega

theorem loss_move (hi : i ∈ events b n) (hj : j ∈ events b n)
    (hv : prevJump b n j=i) (he : g j=gapTime b n j+e) :
    X j +10*e=X i+10*g j ∧ C j+10*g i=C i+10 ∧ (g j).Coprime (g i) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  obtain ⟨⟨hl',hn'⟩,_⟩ := mem_events.mp hj
  have hd := (h.previous_candidate hl' hn'.le).2
  rw [hv] at hd
  have hh : i<j := hv ▸ (show prevJump b n j < j from (previousAt_bound _ hl').2)
  refine ⟨?_,?_,h.neighbors_coprime hi hd⟩
  · change g j=j-prevJump b n j+e at he
    unfold X;omega
  have := h.advance hl hn
  unfold C X at hd ⊢
  omega


theorem loss_reset (hi : i ∈ events b n) (hv : prevJump b n i=b)
    (he : g i=gapTime b n i+e) :
    X i+10*e=X b+10*g i ∧ C i=11*X b+10 ∧ g i ∣ 1+11*e := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  have hd := (h.previous_candidate hl hn.le).2
  rw [hv] at hd
  have h1 : X i+10*e=X b+10*g i := by
    change g i=i-prevJump b n i+e at he
    unfold X;omega
  have h2 : C i=11*X b+10 := by
    rw [←hd,C,reset h.pos h.start];unfold X;omega
  have h3 := loss_mod (i:=i) (x:=1+11*e) (y:=0) (by omega)
  exact ⟨h1,h2,Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h3)⟩


theorem loss_double (hi : i ∈ events b n) (hj : j ∈ events b n)
    (ha : prevJump b n i=b) (hb : prevJump b n j=i)
    (he : g i=gapTime b n i+e) (hf : g j=gapTime b n j+e) :
    1+11*e=6*g i ∧ 11 ∣ C j ∧ g j ≤ e+11 := by
  obtain ⟨hxi,hci,hm⟩ := h.loss_reset hi ha he
  obtain ⟨hxj,hcj,hco⟩ := h.loss_move hi hj hb hf
  have hv := (loss_mod (i:=j) (x:=2*(1+11*e)) (y:=12*g i) (by omega)).symm
  have h6 := loss_six (mem_events.mp hi).2 (mem_events.mp hj).2
    (h.loss_valid hi he).1 (h.loss_valid hj hf).1 (size_clean _) (size_clean _) hco hm hv
  have h11 : 11 ∣ C j := by omega
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hw := h.gap_window hl hn.le _ (by decide : 1<11) h11
  exact ⟨h6,h11,by omega⟩

theorem loss_triple (hi : i ∈ events b n) (hj : j ∈ events b n) (hk : k ∈ events b n)
    (ha : prevJump b n i=b) (hb : prevJump b n j=i) (hc : prevJump b n k=j)
    (he : g i=gapTime b n i+e) (hf : g j=gapTime b n j+e) (hg : g k=gapTime b n k+e) :
    3 ∣ X b := by
  obtain ⟨hxi,hci,hm⟩ := h.loss_reset hi ha he
  obtain ⟨hxj,hcj,hco⟩ := h.loss_move hi hj hb hf
  obtain ⟨hxk,hck,_⟩ := h.loss_move hj hk hc hg
  obtain ⟨h6,_,h11⟩ := h.loss_double hi hj ha hb he hf
  have hx := h.loss_valid hi he
  have hy := h.loss_valid hj hf
  have hz := h.loss_valid hk hg
  have hj' := hy.1
  have hv := loss_mod (i:=k) (x:=1+11*e) (y:=12*g j) (by omega)
  obtain ⟨hd,ht⟩ := loss_classify hx hy hz hco h6 h11
    ((Nat.modEq_iff_dvd' (by omega)).mp hv)
  have := hd.trans (size_X _)
  have := hx.1
  have := hz.1
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

variable {k f : ℕ}

structure Nearest (b n i j k : ℕ) : Prop where
  mid : j ∈ events b n
  last : k ∈ events b n
  first : prevJump b n j = i
  later : prevJump b n k = j

namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem indices : b ≤ i ∧ i < j ∧ j < k ∧ k < n := by
  have h1 : b≤prevJump b n j ∧ prevJump b n j < j :=
    previousAt_bound _ (mem_events.mp w.mid).1.1
  have h2 : prevJump b n k < k := (previousAt_bound _ (mem_events.mp w.last).1.1).2
  rw [w.first] at h1
  rw [w.later] at h2
  exact ⟨h1.1,h1.2,h2,(mem_events.mp w.last).1.2⟩

theorem times : gapTime b n j=j-i ∧ gapTime b n k=k-j := by
  change j-prevJump b n j=j-i ∧ k-prevJump b n k=k-j
  rw [w.first,w.later];simp

theorem intermediate (h : Cycle b n) : drift (i+1) k=g j-1 := by
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have h₁ := (h.previous_candidate (mem_events.mp w.mid).1.1 (by omega)).2
  have h₂ := (h.previous_candidate (mem_events.mp w.last).1.1 hn.le).2
  rw [w.first] at h₁
  rw [w.later] at h₂
  have h₃ := h.shift_single (mem_events.mp w.mid).1.1 (by omega)
  have := h.shift_candidate (i:=i+1) (by omega) (show i+1≤k by omega) hn.le
  omega

theorem aligned (h : Cycle b n) :
    heightAfter i*(j-i)=denom i+detGap i j*g j ∧
    heightAfter i*(k-i)+denom i*(g j-1)=denom i+detGap i k*g k := by
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have h₁ := (h.neighbor_equations w.mid).2.1
  rw [w.first,w.times.1] at h₁
  have h₂ := (h.gap_equations hl (hm.trans ht) hn).2.1
  rw [w.intermediate h] at h₂
  exact ⟨h₁,h₂⟩

theorem change_loss (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k) :
    detGap i k*g k+10*postNum i*g j+heightAfter i*f =
    heightAfter i*g k+2*detGap i j*g j+heightAfter i*e := by
  obtain ⟨h₁,h₂⟩ := w.aligned h
  obtain ⟨hl,hm,ht,hn⟩ := w.indices
  have hg := (mem_events.mp w.mid).2
  have hp := congrArg (heightAfter i * ·) (show k-i+f+e=g j+g k by omega)
  have hq := congrArg (heightAfter i * ·) he
  have hr := congrArg (denom i * ·) (show g j-1+1=g j by omega)
  have hs := congrArg (· * g j) (show heightAfter i=denom i+10*postNum i by rfl)
  linarith only [h₁,h₂,hp,hq,hr,hs]

end Nearest
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}
variable {k f : ℕ}
namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem clean_pair (h : Cycle b n) : (g k).Coprime (g j) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp w.last
  have := (h.previous_candidate hl hn.le).2
  rw [w.later] at this
  exact h.neighbors_coprime w.mid this

theorem mod_last (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k)
    (hd : q ∣ g k) (hm : e ≡ f [MOD q]) :
    detGap i j ≡ 5*postNum i [MOD q] := by
  have hv := w.change_loss h he hf
  have hu : 10*postNum i*g j + heightAfter i*f ≡
      2*detGap i j*g j+heightAfter i*e [MOD q] := by
    calc
      _ ≡ detGap i k*g k+10*postNum i*g j+heightAfter i*f [MOD q] := by
        exact Nat.ModEq.add_right _ (by
          simpa only [zero_add] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (detGap i k))).symm.add_right
              (10*postNum i*g j))
      _ = _ := hv
      _ ≡ _ [MOD q] := Nat.ModEq.add_right _ (by
          simpa only [zero_add] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (heightAfter i))).add_right
              (2*detGap i j*g j))
  have hv' := (Nat.ModEq.add_right_cancel (hm.symm.mul_left (heightAfter i)) hu).symm
  have hp := (w.clean_pair h).of_dvd_left hd
  have ht := (size_clean k).of_dvd_left hd
  have hh := Nat.ModEq.cancel_right_of_coprime hp hv'
  rw [show 10*postNum i=2*(5*postNum i) by omega] at hh
  exact Nat.ModEq.cancel_left_of_coprime (ht.of_dvd_right (by decide : 2 ∣ 10)) hh


theorem mod_middle (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k)
    (hd : q ∣ g j) (hm : e ≡ f [MOD q]) :
    detGap i k ≡ heightAfter i [MOD q] := by
  have hv := w.change_loss h he hf
  have hu : detGap i k*g k + heightAfter i*f ≡
      heightAfter i*g k+heightAfter i*e [MOD q] := by
    calc
      _ ≡ detGap i k*g k+10*postNum i*g j+heightAfter i*f [MOD q] := by
        exact Nat.ModEq.add_right _ (by
          simpa only [add_zero] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (10*postNum i))).symm.add_left
              (detGap i k*g k))
      _ = _ := hv
      _ ≡ _ [MOD q] := Nat.ModEq.add_right _ (by
          simpa only [add_zero] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd (2*detGap i j))).add_left
              (heightAfter i*g k))
  have hv' := Nat.ModEq.add_right_cancel (hm.symm.mul_left (heightAfter i)) hu
  exact Nat.ModEq.cancel_right_of_coprime ((w.clean_pair h).symm.of_dvd_left hd) hv'

end Nearest
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}
variable {k f : ℕ}
namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem outer_cap (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+f=g k)
    (hd : q ∣ g k) (hm : e ≡ f [MOD q]) (hne : detGap i j ≠ 5*postNum i) :
    g i*q < jumpLevel i := by
  have ht := w.mod_last h he hf hd hm
  have ha := h.high_det (A:=1) w.mid (by rw [one_mul];exact (h.gap_control w.mid).1)
  rw [w.first,mul_one,heightAfter] at ha
  have hq : q < denom i+5*postNum i := by
    have := denom_strict i
    rcases lt_or_gt_of_ne hne with hh|hh
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp ht)
      omega
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp ht.symm)
    omega
  obtain ⟨hl,hi,hj,hk⟩ := w.indices
  rw [jumpLevel,h.post_eq hl (by omega),denom_eq i,←mul_assoc,←add_mul,mul_comm (g i)]
  exact Nat.mul_lt_mul_of_pos_right hq (g_positive _)

theorem straight (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k)
    (hd : detGap i j = 5*postNum i) :
    detGap i k = heightAfter i := by
  have hv := w.change_loss h he hf
  rw [hd,←mul_assoc 2,show 2*5=10 by decide] at hv
  exact Nat.eq_of_mul_eq_mul_right (g_positive k) (by omega)

theorem straight_post (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k)
    (hd : detGap i j = 5*postNum i) :
    10 < denom k ∧ denom i*(postNum k+2) = postNum i*(denom k-10) := by
  have hv := w.straight h he hf hd
  have hh := denom_strict i
  unfold detGap heightAfter at hv
  rw [mul_add,mul_one] at hv
  constructor
  · by_contra! hn
    have := Nat.mul_le_mul_left (postNum i) hn
    rw [mul_comm _ 10] at this
    omega
  rw [mul_add,Nat.mul_sub,mul_comm (postNum i) 10]
  omega

end Nearest
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

theorem divided_height {a b F G : ℕ} (ha : 0<a) (hf : a<F)
    (he : a*G=F*b) : 1<F/a.gcd F ∧ F/a.gcd F ∣ G := by
  have hg := Nat.gcd_pos_of_pos_left F ha
  have hh := Nat.coprime_div_gcd_div_gcd hg
  have hd := Nat.gcd_dvd_right a F
  have hp := Nat.mul_div_cancel' hd
  have hv := Nat.le_of_dvd ha (Nat.gcd_dvd_left a F)
  constructor
  · by_contra! hl
    have := Nat.mul_le_mul_left (a.gcd F) hl
    omega
  apply hh.symm.dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [hp,←mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left a F),he]
  exact dvd_mul_right _ _

variable {k f : ℕ}
namespace Nearest
variable (w : Nearest b n i j k)
include w

theorem straight_height (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k)
    (hd : detGap i j = 5*postNum i) :
    let q := heightAfter i/postFactor i
    1 < q ∧ q ∣ heightBefore k ∧ gapTime b n k ≤ q := by
  obtain ⟨ha,hb⟩ := w.straight_post h he hf hd
  have heq : denom i * heightBefore k=heightAfter i*(denom k-10) := by
    unfold heightBefore heightAfter
    rw [add_mul,mul_assoc 10,←hb]
    have hu := Nat.sub_add_cancel ha.le
    linarith only [congrArg (denom i * ·) hu]
  have hp : 0<postNum i := by
    obtain ⟨hl,hi,hj,hk⟩ := w.indices
    have hv := h.mid (i+1) (by omega) (by omega)
    rw [h.post_eq hl (by omega)] at hv
    by_contra! hh
    rw [show postNum i=0 by omega,zero_mul] at hv
    contradiction
  have hh := divided_height (denom_strict i) (by unfold heightAfter;omega) heq
  rw [height_factor] at hh
  exact ⟨hh.1,hh.2,h.height_wait w.last hh.1 hh.2⟩

theorem equal_shortfall (h : Cycle b n) (he : j-i+e=g j) (hf : k-j+e=g k) :
    g i*g k < jumpLevel i ∨
      detGap i j=5*postNum i ∧ detGap i k=heightAfter i ∧
      10 < denom k ∧ heightAfter i/postFactor i ∣ heightBefore k ∧
      gapTime b n k ≤ heightAfter i/postFactor i := by
  by_cases hd : detGap i j=5*postNum i
  · have hh := w.straight_height h he hf hd
    exact .inr ⟨hd,w.straight h he hf hd,(w.straight_post h he hf hd).1,hh.2⟩
  exact .inl (w.outer_cap h he hf (dvd_refl _) (Nat.ModEq.refl _) hd)

end Nearest
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def postShift (i : ℕ) := X i - a (i+1)
def shortfall (b n j : ℕ) := g j-gapTime b n j

theorem short_add (h : Cycle b n) (hj : j ∈ events b n) :
    gapTime b n j+shortfall b n j=g j :=
  Nat.add_sub_of_le (h.gap_control hj).1

namespace Cycle
variable (h : Cycle b n)
include h

theorem shift_def (hl : b ≤ i) (hn : i < n) :
    postShift i + a (i+1)=X i := by
  have := h.decrease (by omega : b < b+1) (show b+1 ≤ i+1 by omega) hn
  have := reset h.pos h.start
  apply Nat.sub_add_cancel
  unfold X at *;omega

theorem shift_scale (hl : b ≤ i) (hn : i < n) :
    postShift i=11*(i-b)+drift (b+1) (i+1) ∧
    jumpLevel i+5*drift (b+1) (i+1)=6*X b+5*(i-b) := by
  have ha := h.shift_candidate (i:=b+1) (by omega) (show b+1 ≤ i+1 by omega) hn
  have := h.shift_def hl hn
  rw [C,C,reset h.pos h.start] at ha
  unfold jumpLevel X at *
  omega

theorem shift_step (hj : j ∈ events b n) (hs : prevJump b n j=i) :
    postShift j+1=postShift i+11*gapTime b n j+g j ∧
    jumpLevel j + 5*shortfall b n j=jumpLevel i+5 ∧
    C j+10*postShift i=11*X i+10 := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have hh : b≤prevJump b n j ∧ prevJump b n j < j := previousAt_bound _ hl
  rw [hs] at hh
  have := h.shift_def hh.1 (hh.2.trans hn)
  have := h.shift_def hl.le hn
  have := h.advance hl hn
  have := short_add h hj
  have hc := (h.previous_candidate hl hn.le).2
  rw [hs] at hc
  have ht : gapTime b n j=j-i := by change j-prevJump b n j=_;rw [hs]
  unfold C jumpLevel X at *;omega

theorem shift_divisor (hj : j ∈ events b n) (hs : prevJump b n j=i) :
    postShift i ≡ 1+11*shortfall b n j [MOD g j] := by
  have he := (h.shift_step hj hs).1
  have hv := short_add h hj
  have hd := h.shift_def (mem_events.mp hj).1.1.le (mem_events.mp hj).1.2
  have ht := Nat.dvd_sub (size_X j) (Nat.dvd_sub
    (show g j ∣ a j from Nat.gcd_dvd_left _ _) (dvd_refl _))
  have := h.advance (mem_events.mp hj).1.1 (mem_events.mp hj).1.2
  rw [show X j-(a j-g j)=postShift j by omega] at ht
  have hp : g j ∣ 12*g j := dvd_mul_left _ _
  have hu : postShift j+(1+11*shortfall b n j)=postShift i+12*g j := by omega
  apply Eq.symm
  calc
    (1+11*shortfall b n j)%g j = (postShift j+(1+11*shortfall b n j))%g j := by
      simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd ht]
    _ = postShift i%g j := by rw [hu];simp [Nat.add_mod,Nat.mod_eq_zero_of_dvd hp]



theorem short_size (hj : j ∈ events b n) (hs : prevJump b n j=i) :
    g j ≤ max (postShift i) (11*shortfall b n j+11) := by
  have hv := h.shift_divisor hj hs
  rcases lt_trichotomy (postShift i) (1+11*shortfall b n j) with hl|he|hl
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hv)
    omega
  · have hc := (h.shift_step hj hs).2.2
    have hd : 11 ∣ C j := by omega
    obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
    have := h.gap_window hl hn.le 11 (by decide) hd
    have := short_add h hj
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hv.symm)
  omega

theorem reset_clean (hp : (X b).Prime) (hj : j ∈ events b n) :
    (g j).Coprime (j-b) := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hj
  have ha := h.advance hl hn
  have := h.decrease (i:=b+1) (by omega) hl hn.le
  have := reset h.pos h.start
  have hv : ¬ X b ∣ g j := by
    intro hd
    have hh := Nat.le_of_dvd (g_positive j) hd
    have he : j=b+1 := by omega
    subst j
    have hco := x_coprime b
    have := size_X (b+1)
    have hx := hd.trans this
    have ht : X b ∣ 10 := by
      have hv := Nat.dvd_sub hx (dvd_refl (X b))
      rwa [show X (b+1)-X b=10 by unfold X;omega] at hv
    exact hp.ne_one (hco.eq_one_of_dvd ht)
  have hc := (hp.coprime_iff_not_dvd.mpr hv).symm
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_coprimes hc (Nat.gcd_dvd_left _ _)
    ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (g j) (j-b)) 10)).mpr
      (by rw [show X b+10*(j-b)=X j by unfold X;omega]
          exact (Nat.gcd_dvd_left _ _).trans (size_X _))))

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

structure LiftStep (b n i j : ℕ) : Prop where
  jump : j ∈ events b n
  prev : prevJump b n j=i
  stays : 6*X b ≤ jumpLevel j

namespace Cycle
variable (h : Cycle b n)
include h

theorem below_reset (hj : j ∈ events b n) : g j < X b := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have := h.advance hl hn
  have := h.decrease (i:=b+1) (by omega) hl hn.le
  have := reset h.pos h.start
  by_contra! hh
  have he : j=b+1 := by omega
  have hb : g j = X b := by omega
  have hd := size_X j
  rw [hb,he] at hd
  have ht := Nat.dvd_sub hd (dvd_refl (X b))
  rw [show X (b+1)-X b=10 by unfold X;omega] at ht
  have := (x_coprime b).eq_one_of_dvd ht
  omega

theorem level_three (hp : (X b).Prime) (hj : j ∈ events b n)
    (he : jumpLevel j=6*X b) : g j=3 := by
  have hv := (h.level_at_jump hj).2
  rw [he] at hv
  have hq := h.below_reset hj
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd : X b ∣ g j =>
    hq.not_ge (Nat.le_of_dvd (g_positive j) hd))
  have hd : g j ∣ 6 := hc.symm.dvd_of_dvd_mul_right hv
  have hx := Nat.le_of_dvd (by decide : 0<6) hd
  have := rate_shape (mem_events.mp hj).2 (size_clean j)
  omega

theorem past_shift (hi : b ≤ i) (hn : i < n)
    (ht : i=b+t) (he : jumpLevel i=6*X b+5*u) :
    postShift i+u=12*t := by
  obtain ⟨ha,hb⟩ := h.shift_scale hi hn
  omega

theorem lifting_start (w : LiftStep b n b j) :
    j=b+2 ∧ g j=3 ∧ jumpLevel j=6*X b ∧ X b%3=1 := by
  have hf : jumpLevel b=6*X b := by rw [jumpLevel,reset h.pos h.start];omega
  have hv := (h.shift_step w.jump w.prev).2.1
  have hs := w.stays
  have hh := h.shift_divisor w.jump w.prev
  rw [postShift,reset h.pos h.start, Nat.sub_self] at hh
  have h1 := (Nat.modEq_iff_dvd' (Nat.zero_le _)).mp hh
  rw [Nat.sub_zero] at h1
  have := Nat.le_of_dvd (show 0 < 1+11*shortfall b n j by omega) h1
  have h2 := (mem_events.mp w.jump).2
  have h3 : shortfall b n j=1 := by omega
  rw [h3] at h1
  have h4 : g j ∣ 3 := by
    have hco := (size_clean j).pow_right 2
    have hd : g j ∣ 3*10^2 := h1.trans (by decide)
    exact hco.dvd_of_dvd_mul_right hd
  have hg : g j=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h4).resolve_left h2.ne'
  have ha := short_add h w.jump
  have hx := size_X j
  have ht : gapTime b n j=j-b := by change j-prevJump b n j=_;rw [w.prev]
  rw [hg] at hx
  unfold X at *
  omega

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem lifting_more (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) :
    j=i+g j ∧ jumpLevel j=6*X b+5 ∧ g j ∣ 12*(i-b)-1 ∧ (g j).Prime := by
  have hv := (h.shift_step w.jump w.prev).2.1
  have hs := w.stays
  have hf : shortfall b n j=0 := by
    by_contra! hn
    have hg := h.level_three hp w.jump (by omega)
    have hg' := h.level_three hp hi he
    obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp w.jump
    have hc := (h.previous_candidate hl hn.le).2
    rw [w.prev] at hc
    have := h.neighbors_coprime hi hc
    rw [hg,hg'] at this
    exact absurd this (by decide)
  have ht : gapTime b n j=j-i := by change j-prevJump b n j=_;rw [w.prev]
  have ha := short_add h w.jump
  have hg := (mem_events.mp w.jump).2
  have hm := h.wait_minFac w.jump
  have hh := Nat.minFac_le (g_positive j)
  have hprime := Nat.minFac_prime hg.ne'
  have hp' : (g j).minFac=g j := by omega
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  have hd := (h.shift_scale hl.le hn).1
  have he' := (h.shift_scale hl.le hn).2
  have hu : postShift i=12*(i-b) := by omega
  have hx := h.shift_divisor w.jump w.prev
  rw [hu,hf,mul_zero,add_zero] at hx
  exact ⟨by omega,by omega,(Nat.modEq_iff_dvd' (by omega)).mp hx.symm,
    hp' ▸ hprime⟩

theorem lift_known (hp : (X b).Prime) (w : LiftStep b n i j)
    (hi : i ∈ events b n) (he : jumpLevel i=6*X b) (ht : i=b+t)
    (hq : q.Prime) (hd : 12*t-1 ∣ q*10) :
    j=b+(t+q) ∧ g j=q ∧ jumpLevel j=6*X b+5 := by
  obtain ⟨ha,hb,hc,hp'⟩ := h.lifting_more hp w hi he
  rw [ht,Nat.add_sub_cancel_left] at hc
  have hg := (size_clean j).dvd_of_dvd_mul_right (hc.trans hd)
  have := ((Nat.dvd_prime hq).mp hg).resolve_left hp'.ne_one
  exact ⟨by omega,this,hb⟩


theorem lift_back (w : LiftStep b n i j) (hi : i ∈ events b n)
    (he : jumpLevel i=6*X b+5) (ht : i=b+t) (ht' : t%3=1) (hp : X b%3=1) :
    j=b+(t+1) ∧ g j=3 ∧ jumpLevel j=6*X b := by
  obtain ⟨⟨hl,hn⟩,_⟩ := mem_events.mp hi
  obtain ⟨⟨hl',hn'⟩,hg⟩ := mem_events.mp w.jump
  have hx := h.past_shift hl.le hn ht (u:=1) he
  obtain ⟨_,ha,hb⟩ := h.shift_step w.jump w.prev
  have h3 : 3 ∣ C j := by unfold X at hb hp;omega
  have := h.gap_window hl' hn'.le _ (by decide : 1<3) h3
  have hh := w.stays
  have hva := short_add h w.jump
  have := rate_shape hg (size_clean j)
  have hg' : g j=3 := by omega
  have hdx := size_X j
  rw [hg'] at hdx
  have hh' := gapPos w.jump
  have hu : gapTime b n j=j-i := by change j-prevJump b n j=_;rw [w.prev]
  have hj : j=b+(t+1) := by unfold X at hp hdx;omega
  exact ⟨hj,hg',by omega⟩

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v q r d e : ℕ}

variable {k l m : ℕ}

theorem six_congr {P : ℕ} (h20 : P%20=9) (h3 : P%3=1) (h23 : 23 ∣ P+250)
    (h311 : 311 ∣ P+3370) (h811 : 811 ∣ P+11490) :
    P%348064980=225275389 := by
  have combine {t d : ℕ} (h : d ∣ P+t) (h' : d ∣ 225275389+t) :
      P ≡ 225275389 [MOD d] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) ((Nat.modEq_zero_iff_dvd.mpr h).trans
      (Nat.modEq_zero_iff_dvd.mpr h').symm)
  change P ≡ 225275389 [MOD 429180*811]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 429180 811)).mp
  refine ⟨?_,combine h811 (by decide)⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1380 311)).mp
  refine ⟨?_,combine h311 (by decide)⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 60 23)).mp
  refine ⟨?_,combine h23 (by decide)⟩
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 20 3)).mp ⟨h20,h3⟩

namespace Cycle
variable (h : Cycle b n)
include h

set_option maxRecDepth 8192 in
theorem lift_six (hp : (X b).Prime)
    (h1 : LiftStep b n b i) (h2 : LiftStep b n i j) (h3 : LiftStep b n j k)
    (h4 : LiftStep b n k l) (h5 : LiftStep b n l m) (h6 : LiftStep b n m r) :
    i=b+2 ∧ j=b+25 ∧ k=b+26 ∧ l=b+337 ∧ m=b+338 ∧ r=b+1149 ∧
    g i=3 ∧ g j=23 ∧ g k=3 ∧ g l=311 ∧ g m=3 ∧ g r=811 ∧
    jumpLevel r=6*X b+5 ∧ X b%348064980=225275389 := by
  obtain ⟨a1,b1,c1,hp'⟩ := h.lifting_start h1
  obtain ⟨a2,b2,c2⟩ := h.lift_known hp h2 h1.jump c1 a1 (q:=23) (by decide) (by decide)
  obtain ⟨a3,b3,c3⟩ := h.lift_back h3 h2.jump c2 a2 (by decide) hp'
  obtain ⟨a4,b4,c4⟩ := h.lift_known hp h4 h3.jump c3 a3 (q:=311) (by decide) (by decide)
  obtain ⟨a5,b5,c5⟩ := h.lift_back h5 h4.jump c4 a4 (by decide) hp'
  obtain ⟨a6,b6,c6⟩ := h.lift_known hp h6 h5.jump c5 a5 (q:=811) (by decide) (by decide)
  refine ⟨a1,a2,a3,a4,a5,a6,b1,b2,b3,b4,b5,b6,c6,?_⟩
  have hb := value_parity h.pos
  rw [h.start] at hb
  have hh := size_X j
  have ht := size_X l
  have hu := size_X r
  rw [b2,a2] at hh
  rw [b4,a4] at ht
  rw [b6,a6] at hu
  refine six_congr ?_ hp' ?_ ?_ ?_
  · unfold X;omega
  · rw [show X b+250=X (b+(2+23)) by unfold X;omega];exact hh
  · rw [show X b+3370=X (b+337) by unfold X;omega];exact ht
  · rw [show X b+11490=X (b+1149) by unfold X;omega];exact hu

end Cycle
end ZeroSpacing



open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}

def powers (A : Finset ℕ) (m : ℕ) :=
  insert 1 ((A ×ˢ range (m+1)).image fun e => e.1^e.2)

def pairs (A : Finset ℕ) (m : ℕ) :=
  (powers A m ×ˢ powers A m).image fun e => e.1 * e.2

theorem pairs_card (A : Finset ℕ) (m : ℕ) :
    (pairs A m).card ≤ (1+A.card*(m+1))^2 := by
  have hh : (powers A m).card ≤ 1+A.card*(m+1) := by
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range,add_comm]
  apply card_image_le.trans
  rw [card_product,sq]
  exact Nat.mul_le_mul hh hh

theorem pair_product (hx : x ∈ powers A m) (hy : y ∈ powers A m) :
    x*y ∈ pairs A m :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem own_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ powers A m :=
  mem_insert_of_mem (mem_image.mpr ⟨(p,v),mem_product.mpr ⟨hp,mem_range.mpr (Nat.lt_succ_of_le hi)⟩,rfl⟩)


theorem single_power (hp : p ∈ A) (hi : v ≤ m) : p^v ∈ pairs A m := by
  simpa using pair_product (own_power hp hi) (show 1 ∈ powers A m from mem_insert_self _ _)

theorem cover (hx : 1 < x) (hs : usesPrimes S x) (ha : S ⊆ A)
    (hc : S.card ≤ 2) (ht : t ≤ 2^m) :
    ∃ d ∈ pairs A m, d ∣ x ∧ min x t ≤ d := by
  have hf : x.primeFactors ⊆ S := fun p hp =>
    hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hu := hf.trans ha
  by_cases hh : ∃ p ∈ x.primeFactors, m ≤ x.factorization p
  · obtain ⟨p,hp,hv⟩ := hh
    exact ⟨_,single_power (hu hp) (le_refl m),
      (pow_dvd_pow _ hv).trans (Nat.ordProj_dvd _ _),
      (min_le_right _ _).trans (ht.trans
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))⟩
  push Not at hh
  refine ⟨x,?_,dvd_refl _,min_le_left _ _⟩
  have he := Nat.prod_factorization_pow_eq_self (show x ≠ 0 by omega)
  rw [Finsupp.prod,Nat.support_factorization] at he
  have hl := (card_le_card hf).trans hc
  have hn : x.primeFactors.Nonempty := ⟨x.minFac,Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hx.ne',Nat.minFac_dvd _,by omega⟩⟩
  have hv := card_pos.mpr hn
  rcases (show x.primeFactors.card=1 ∨ x.primeFactors.card=2 by omega) with h|h
  · obtain ⟨p,hp⟩ := card_eq_one.mp h
    have h₁ : p ∈ x.primeFactors := by simp [hp]
    rw [hp,prod_singleton] at he
    exact he ▸ single_power (hu h₁) (hh p h₁).le
  obtain ⟨p,q,hpq,h⟩ := card_eq_two.mp h
  have h₁ : p ∈ x.primeFactors := by simp [h]
  have h₂ : q ∈ x.primeFactors := by simp [h]
  rw [h,prod_pair hpq] at he
  exact he ▸ pair_product (own_power (hu h₁) (hh p h₁).le) (own_power (hu h₂) (hh q h₂).le)
end ZeroSpacing.Density

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}

def mass (v : ℕ) (l : List ℕ) := (l.map (fun x => min x v)).sum

def bill (d v : ℕ) (l : List ℕ) :=
  (l.map (fun x => if d ∣ x then min d v else 0)).sum

theorem mass_cons : mass v (x::l) = min x v + mass v l := by simp [mass]

theorem bill_cons : bill d v (x::l) = (if d ∣ x then min d v else 0) + bill d v l := by
  simp [bill]

theorem charge_future (hl : Logbook u t l) (hu : u ≤ t) (ht : t ≤ y) (hd : d ∣ g y) :
    u + bill d v l ≤ y := by
  induction hl generalizing y with
  | nil => simpa [bill] using hu.trans ht
  | @step t i l hi hit hg he hw prev ih =>
    rw [bill_cons]
    split
    next h =>
      have hh := spacing_dvd h hd (hit.trans_le ht)
      have := ih hi le_rfl h
      omega
    next => simpa using ih hi (hit.le.trans ht) hd

theorem charge_span (hl : Logbook u t l)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v) :
    bill d v l ≤ 2*v := by
  induction hl with
  | nil => simp [bill]
  | @step t i l hi hit hg he hw prev ih =>
    rw [bill_cons]
    split
    next h =>
      have := charge_future (v:=v) prev hi le_rfl h
      have := hs i hi hit hg
      omega
    next => simpa using ih (fun j hj hj' hg' => hs j hj (hj'.trans hit) hg')

theorem billed (hf : ∀ x ∈ l, ∃ d ∈ A, d ∣ x ∧ min x v ≤ d) :
    mass v l ≤ ∑ d ∈ A, bill d v l := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    obtain ⟨d,hd,hx,hv⟩ := hf x (by simp)
    simp only [mass_cons,bill_cons,sum_add_distrib]
    apply Nat.add_le_add _ (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)))
    apply le_trans _ (single_le_sum (f:=fun i => if i ∣ x then min i v else 0)
      (fun _ _ => Nat.zero_le _) hd)
    rw [if_pos hx]
    omega


theorem mass_span (hl : Logbook u t l) (h : Word c l) (hh : 2 ≤ l.length)
    (hs : ∀ i, u ≤ i → i < t → 1 < g i → i ≤ u+v)
    (ha : ∀ x ∈ l, usesPrimes A x) (hc : A.card ≤ 3) (hm : v ≤ 2^m) :
    mass v l ≤ (1+3*(m+1))^2*(2*v) := by
  apply (billed (A:=pairs A m) ?_).trans
  · apply le_trans (b:=∑ _d ∈ pairs A m, 2*v)
    · exact sum_le_sum fun d _ => charge_span hl hs
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((pairs_card A m).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _) 2))
  intro x hx
  obtain ⟨hx',y,hy,hy',hxy⟩ := nearby h hh hx
  have hd := ha y hy _ (Nat.minFac_prime hy'.ne') (Nat.minFac_dvd _)
  exact cover hx' (Word.erase_middle hxy (ha x hx)) (erase_subset _ _)
    (by rw [card_erase_of_mem hd];omega) hm

end ZeroSpacing.Density

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}
structure Frame (S : Finset ℕ) (r : ℕ) : Prop where
  top : r.Prime
  big : 2^47 ≤ r
  few : S.card ≤ 2
  good : ∀ p ∈ S, Nat.Prime p ∧ p < r

abbrev N : ℕ := 2^49
abbrev U : ℕ := 2^44
abbrev L : ℕ := 2^20

namespace Frame
variable (f : Frame S r)
include f

theorem power_info {d : ℕ} (hd : d ∈ moduli S t) :
    t < d ∧ Nat.Coprime r d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨h₁,h₂⟩ := f.good p hp
  exact ⟨Nat.lt_pow_succ_log_self h₁.one_lt _,
    (f.top.coprime_iff_not_dvd.mpr (fun h => h₂.not_ge (Nat.le_of_dvd h₁.pos h))).pow_right _⟩

theorem other (hs : usesPrimes S x) : ¬r ∣ x := by
  intro hd
  exact lt_irrefl r (f.good _ (hs r f.top hd)).2

end Frame

def smallSteps (S : Finset ℕ) := insert 0 ((S ×ˢ range 45).image (fun a => a.1^a.2 - 1))
def offsets (S : Finset ℕ) :=
  (smallSteps S ×ˢ smallSteps S).image (fun a => a.1 + a.2)
def regular (S : Finset ℕ) := (moduli S U ×ˢ offsets S) ×ˢ (univ : Finset Bool)

theorem Frame.regular_count (f : Frame S r) : (regular S).card ≤ 4*91^2 := by
  have hm : (moduli S U).card ≤ 2 := card_image_le.trans f.few
  have hh : (smallSteps S).card ≤ 91 := by
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range]
    have := f.few
    omega
  have hd : (offsets S).card ≤ 91^2 := by
    apply card_image_le.trans
    rw [card_product,sq];exact Nat.mul_le_mul hh hh
  unfold regular
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hd)).trans (by decide)


def codes (S : Finset ℕ) (r : ℕ) : Finset Code :=
  regular S ∪ (((pairs S 45).filter fun d => U < d ∧ Nat.Coprime r d).image
    (fun d => ((d,0),true)))

theorem Frame.code_count (f : Frame S r) : (codes S r).card ≤ 4*91^2 + 93^2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add f.regular_count
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  apply (pairs_card S 45).trans
  apply Nat.pow_le_pow_left
  have := f.few
  omega

theorem Frame.code_info (f : Frame S r) {k : Code} (hk : k ∈ codes S r) :
    U < k.1.1 ∧ Nat.Coprime r k.1.1 := by
  rcases mem_union.mp hk with h|h
  · exact f.power_info (mem_product.mp (mem_product.mp h).1).1
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hd).2

theorem Frame.separation (f : Frame S r) {k : Code} (hk : k ∈ codes S r)
    (hx : stamp r k x) (hy : stamp r k y) (hxy : x < y) : U*r < y-x := by
  obtain ⟨⟨a,d⟩,b⟩ := k
  have he : x ≡ y [MOD r] := by
    unfold stamp at hx hy
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hx hy
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
  have hr := (Nat.modEq_iff_dvd' hxy.le).mp he
  obtain ⟨ha,hc⟩ := f.code_info hk
  rw [mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left ha f.top.pos).trans_le
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      (hc.mul_dvd_of_dvd_of_dvd hr (Nat.dvd_sub hy.1 hx.1)))

def stampRule (S : Finset ℕ) (r : ℕ) :=
  ∀ {c t : ℕ} {l : List ℕ}, Word c l → timely t l = true → letters S r l → 14 ≤ l.length →
    ∃ k ∈ codes S r, ∃ x, c ≤ x ∧ x < c+10*distance (l.take 14) ∧ stamp r k x

theorem Frame.stamp_length (f : Frame S r) (hs : stampRule S r)
    (h : Word c l) (ht : timely t l = true) (ha : letters S r l)
    (hd : 10*distance l ≤ U*r) (E : Finset Code)
    (he : ∀ k ∈ codes S r, ∀ x, c ≤ x → x < c+10*distance l → stamp r k x → k ∈ E) :
    l.length < 14*(E.card+1) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E l c t with
  | h n ih =>
    by_cases hh : 14 ≤ l.length
    · obtain ⟨k,hk,x,hx,hx',hv⟩ := hs h ht ha hh
      have hd' : distance (l.take 14) + distance (l.drop 14) = distance l := by
        rw [←distance_cat,List.take_append_drop]
      have hm := he k hk x hx (by omega) hv
      have hcard := card_erase_add_one hm
      obtain ⟨t',ht'⟩ := timely_after (l:=l.take 14) (w:=l.drop 14) (t:=t)
        (by rwa [List.take_append_drop])
      have hh' := ih _ (by omega : (E.erase k).card < n) (h.cut 14).2 ht'
        (fun y hy => ha _ (List.drop_subset _ _ hy)) (by omega) (E.erase k) (by
          intro k' hk' y hy hy' hv'
          refine mem_erase.mpr ⟨?_,he k' hk' y (by omega) (by omega) hv'⟩
          rintro rfl
          have := f.separation hk hv hv' (by omega)
          omega) rfl
      rw [List.length_drop] at hh'
      omega
    · omega


end ZeroSpacing.Density

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d : ℕ} {u l w : List ℕ}
theorem Frame.find_r (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 7 ≤ l.length) :
    ∃ u x w, l=u++x::w ∧ r ∣ x ∧ u.length ≤ 6 ∧ ∀ y ∈ u, usesPrimes S y := by
  have hq : ∃ x ∈ l, r ∣ x := by
    by_contra! hh
    have hv := h.six ht (h.two_comparable f.few (fun y hy => no_r (ha _ hy) (hh _ hy)))
    omega
  obtain ⟨u,x,w,rfl,hx,hu⟩ := first_cut hq
  have hb : ∀ y ∈ u, usesPrimes S y := fun y hy =>
    no_r (ha y (List.mem_append_left _ hy)) (hu _ hy)
  exact ⟨_,_,_,rfl,hx,h.split.1.six (timely_part ht) (h.split.1.two_comparable f.few hb),hb⟩

theorem Frame.pure (f : Frame S r) (hx : 1 < x) (hy : 1 < y)
    (hs : usesPrimes S x) (ht : usesPrimes S y) (hc : x.Coprime y) :
    ∃ p ∈ S, ∃ i, x=p^i := by
  have hh := ht _ (Nat.minFac_prime hy.ne') (Nat.minFac_dvd _)
  have hv : (S.erase y.minFac).card ≤ 1 := by
    rw [card_erase_of_mem hh];have := f.few;omega
  have hm := Word.erase_middle hc hs
  have hn := hm _ (Nat.minFac_prime hx.ne') (Nat.minFac_dvd _)
  exact ⟨_,(mem_erase.mp hn).2,_,Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    (fun hp hd => card_le_one.mp hv _ (hm _ hp hd) _ hn)⟩

theorem Frame.small_step (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (ha : low S U x) :
    x-1 ∈ smallSteps S := by
  obtain ⟨hu,y,hy,hy',hc⟩ := nearby h hl hx
  obtain ⟨p,hp,i,rfl⟩ := f.pure hu hy' (hs _ hx) (hs _ hy) hc
  have hh : i ≤ Nat.log p U := by
    by_contra! ht
    exact ha _ (mem_image_of_mem _ hp) (pow_dvd_pow _ ht)
  have hi : i < 45 := by
    by_contra! hge
    have hh' := (Nat.pow_le_pow_right (f.good _ hp).1.pos hh).trans
      (Nat.pow_log_le_self p (show U ≠ 0 by decide))
    exact (by decide : ¬ 2^45 ≤ U) ((Nat.pow_le_pow_left (f.good _ hp).1.two_le _).trans
      ((Nat.pow_le_pow_right (f.good _ hp).1.pos hge).trans hh'))
  exact mem_insert_of_mem (mem_image.mpr ⟨(p,i),mem_product.mpr ⟨hp,mem_range.mpr hi⟩,rfl⟩)


theorem Frame.offset (f : Frame S r) (h : Word c l) (hs : ∀ z ∈ l, usesPrimes S z)
    (hu : u ⊆ l) (hl : u.length < l.length) (hv : u.length ≤ 2)
    (ha : ∀ x ∈ u, low S U x) : distance u ∈ offsets S := by
  have h0 : 0 ∈ smallSteps S := mem_insert_self _ _
  cases u with
  | nil => exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨h0,h0⟩,rfl⟩
  | cons x u =>
    have ht : 2 ≤ l.length := by rw [List.length_cons] at hl;omega
    have hh (z) (hz : z ∈ x::u) := f.small_step h ht hs (hu hz) (ha _ hz)
    cases u with
    | nil =>
      exact mem_image.mpr ⟨(x-1,0),mem_product.mpr ⟨hh x (by simp),h0⟩,by simp⟩
    | cons y u =>
      cases u with
      | nil => exact mem_image.mpr ⟨(x-1,y-1),
          mem_product.mpr ⟨hh x (by simp),hh y (by simp)⟩,by simp⟩
      | cons z u => simp at hv

theorem Frame.large_letter (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ x ∈ l, U < x := by
  have hv : r < distance l := by
    by_cases h0 : distance l = 0
    · rw [h0,mul_zero,add_zero] at hd
      have h1 := Nat.dvd_sub hc hd
      rw [show c-(c-10)=10 by omega] at h1
      exact (f.top.ne_one (hp.eq_one_of_dvd h1)).elim
    have h1 := Nat.dvd_sub hd hc
    rw [show c+10*distance l-10-c=10*(distance l-1) by omega] at h1
    exact lt_of_le_of_lt (Nat.le_of_dvd (by have := h.not_one;omega : 0 < distance l-1)
      (hp.dvd_of_dvd_mul_left h1)) (by omega)

  by_contra! hh
  have hm := Word.distance_size hh
  have ht' : 2^47 ≤ 6*U := f.big.trans
    (hv.le.trans (hm.trans (Nat.mul_le_mul_right _ hl)))
  exact absurd ht' (by decide)

theorem Frame.pure_big (f : Frame S r) (h : Word c l) (hl : 2 ≤ l.length)
    (hs : ∀ z ∈ l, usesPrimes S z) (hx : x ∈ l) (hu : U < x) : ¬ low S U x := by
  obtain ⟨ha,y,hy,hy',hc⟩ := nearby h hl hx
  obtain ⟨p,hp,i,rfl⟩ := f.pure ha hy' (hs _ hx) (hs _ hy) hc
  intro ha'
  have hh : i ≤ Nat.log p U := by
    by_contra! ht
    exact ha' _ (mem_image_of_mem _ hp) (pow_dvd_pow _ ht)
  exact hu.not_ge ((Nat.pow_le_pow_right (f.good _ hp).1.pos hh).trans
    (Nat.pow_log_le_self p (show U ≠ 0 by decide)))


end ZeroSpacing.Density

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d : ℕ} {u l w : List ℕ}
theorem Frame.mark (f : Frame S r) (h : Word c l) (hl : l.length ≤ 6)
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
    (ht : 10 ≤ c) (hp : r.Coprime 10) :
    ∃ k ∈ codes S r, ∃ x, c-10 ≤ x ∧ x ≤ c+10*distance l ∧ stamp r k x := by

  obtain ⟨a,ha,hu⟩ := f.large_letter h hl hc hd ht hp
  by_cases hh' : 2 ≤ l.length
  case neg =>
    obtain ⟨u,w,rfl⟩ := List.append_of_mem ha
    rw [List.length_append,List.length_cons] at hh'
    have he : u=[] := List.length_eq_zero_iff.mp (by omega)
    subst u
    rw [List.nil_append] at h
    have hs' := hs a ha
    obtain ⟨d,hd',hdx,hb⟩ := cover h.first hs' (Subset.refl S) f.few
      (by decide : U+1 ≤ 2^45)
    have hk : d ∈ (pairs S 45).filter (fun d => U < d ∧ Nat.Coprime r d) :=
      mem_filter.mpr ⟨hd',by omega,
        (f.top.coprime_iff_not_dvd.mpr (f.other hs')).of_dvd_right hdx⟩
    refine ⟨((d,0),true),mem_union_right _
      (mem_image.mpr ⟨d,hk,rfl⟩),c-10,le_rfl,by omega,hdx.trans (incoming h).2.1,?_⟩
    change c-10+10 ≡ 10*0 [MOD r]
    rw [Nat.sub_add_cancel ht,mul_zero,Nat.modEq_zero_iff_dvd]
    exact hc
  have hb := f.pure_big h hh' hs ha hu
  obtain ⟨u,z,w,rfl,hz,hh⟩ := near_cut (l:=l) (P:=fun x => ¬low S U x) ⟨a,ha,hb⟩ hl
  unfold low at hz
  push Not at hz
  obtain ⟨q,hq,hqz⟩ := hz
  have hv := incoming h.split.2
  rw [distance_cat,distance_cons] at hd ⊢
  rcases hh with ⟨hu,ha⟩ | ⟨hw,hb⟩
  · have he := f.offset h hs (List.subset_append_left u _) (by simp) hu (by simpa using ha)
    refine ⟨((q,distance u),true),mem_union_left _ (mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩),
      c+10*distance u-10,by omega,by omega,hqz.trans hv.2.1,?_⟩
    change c+10*distance u-10+10 ≡ 10*distance u [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega),show c+10*distance u-10+10-10*distance u=c by omega]
    exact hc
  · have he := f.offset (u:=w) h hs (by intro a ha;simp [ha]) (by simp;omega) hw (by simpa using hb)
    refine ⟨((q,distance w),false),mem_union_left _ (mem_product.mpr ⟨mem_product.mpr ⟨hq,he⟩,mem_univ _⟩),
      c+10*distance u+10*(z-1),by omega,by omega,hqz.trans hv.2.2.2,?_⟩
    change c+10*distance u+10*(z-1)+10*distance w ≡ 10 [MOD r]
    apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' (by omega)]
    rwa [show c+10*distance u+10*(z-1)+10*distance w-10 =
      c+10*(distance u+(z-1+distance w))-10 by omega]


theorem Frame.fourteen (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : 14 ≤ l.length) :
    ∃ k ∈ codes S r, ∃ x, c ≤ x ∧ x < c+10*distance l ∧ stamp r k x := by
  obtain ⟨a,x,b,rfl,hx,ha',_⟩ := f.find_r h ht ha (by omega)
  have hw := h.split.2
  obtain ⟨t',ht'⟩ := timely_after ht
  have hv : 7 ≤ b.length := by simp only [List.length_append,List.length_cons] at hl;omega
  obtain ⟨w,y,d,rfl,hy,hw',hs⟩ := f.find_r hw.next (Word.clock_next ht')
    (fun z hz => ha z (by simp [hz])) hv
  have hu := hw.next.split
  obtain ⟨hc,_,hp,hq⟩ := incoming hw
  have hd := hy.trans (incoming hu.2).2.1
  have h1 := hw.first
  have h2 := hu.2.first
  obtain ⟨k,hk,v,hv,hv',he⟩ := f.mark hu.1 hw' hs (hx.trans hq) hd
    (by omega) (hp.of_dvd_left hx)
  simp only [distance_cat,distance_cons]
  exact ⟨k,hk,v,by omega,by omega,he⟩

theorem Frame.rule (f : Frame S r) : stampRule S r := by
  intro c t l h ht ha hl
  exact f.fourteen (h.cut 14).1 (timely_part (w:=l.drop 14) (t:=t)
    (by rwa [List.take_append_drop])) (fun x hx => ha _ (List.take_subset _ _ hx)) (by simp [hl])


theorem Frame.enough_distance (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) : U*r < 10*distance l := by
  by_contra! hd
  have hs := f.stamp_length f.rule h ht ha hd (codes S r) (fun _ hk _ _ _ _ => hk)
  have := f.code_count
  unfold L at *
  omega

end ZeroSpacing.Density


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}

theorem mass_cut (l : List ℕ) (u v : ℕ) :
    mass v l = mass v (l.take u) + mass v (l.drop u) := by
  have hh : mass v (l.take u ++ l.drop u) = mass v (l.take u) + mass v (l.drop u) := by
    simp [mass]
  rwa [List.take_append_drop] at hh

theorem distance_min (l : List ℕ) (v : ℕ) : min (distance l) v ≤ mass v l := by
  induction l with
  | nil => simp [distance]
  | cons x l ih =>
    rw [mass_cons,distance_cons]
    omega

theorem Frame.block_mass (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : L ≤ l.length) (hv : U*r ≤ v) : U*r ≤ 10*mass v l := by
  have := f.enough_distance h ht ha hl
  have := distance_min l v
  omega

theorem Frame.blocks (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : m*L ≤ l.length) (hv : U*r ≤ v) :
    m*(U*r) ≤ 10*mass v l := by
  induction m generalizing c t l with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul] at hl ⊢
    have ht' : timely t (l.take L ++ l.drop L) = true := by rwa [List.take_append_drop]
    obtain ⟨t',ht''⟩ := timely_after ht'
    have hm := f.block_mass (h.cut L).1 (timely_part ht')
      (fun x hx => ha x (List.take_subset _ _ hx)) (by simp;omega) hv
    have hh := ih (h.cut L).2 ht'' (fun x hx => ha x (List.drop_subset _ _ hx))
      (by rw [List.length_drop];exact Nat.le_sub_of_add_le hl)
    rw [mass_cut l L]
    omega

theorem Frame.sparse (f : Frame S r) (h : Word c l) (ht : timely t l = true)
    (ha : letters S r l) (hl : N ≤ l.length) :
    610^2*(2*(N*r)) < mass (N*r) l := by
  have := f.blocks (m:=2^29) (v:=N*r) h ht ha ((by decide : 2^29*L ≤ N).trans hl)
    (Nat.mul_le_mul_right _ (by decide : U ≤ N))
  have := f.top.pos
  unfold N U at *
  omega

end ZeroSpacing.Density


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

open Density
namespace Cycle
variable (h : Cycle b n)
include h

theorem prefix_clock (hf : ∀ p ∈ bases b n, p ≤ r)
    (hv : v ≤ n) (ht : b < v) :
    ∀ i, b+1 ≤ i → i < v → 1 < g i → i ≤ b+1+K b v*r := by
  have hb : clockSum b v ≤ ∑ _i ∈ events b v, r := by
    apply sum_le_sum
    intro j hj
    obtain ⟨⟨hj,hj'⟩,hg⟩ := mem_events.mp hj
    have ha : j ∈ events b n := mem_events.mpr ⟨⟨hj,hj'.trans_le hv⟩,hg⟩
    exact hf _ (uses_bases ha _ (Nat.minFac_prime hg.ne') (Nat.minFac_dvd _))
  rw [sum_const,smul_eq_mul,card_events ht] at hb
  intro i hi hi' hg
  have := (h.clock_time hi (hi'.trans_le hv) hg).trans ((clock_mono b hi').trans hb)
  omega

set_option maxHeartbeats 800000 in
theorem three_max (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    ∀ p ∈ bases b n, p < 2^47 := by
  intro p hp
  by_contra! hh
  let r := (bases b n).max' ⟨p,hp⟩
  have hr : r ∈ bases b n := max'_mem _ _
  have hi : Density.Frame ((bases b n).erase r) r := by
    refine ⟨(bases_prime hr).1,hh.trans (le_max' _ p hp),?_,?_⟩
    · rw [card_erase_of_mem hr];omega
    intro q hq
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    exact ⟨(bases_prime hq).1,lt_of_le_of_ne (le_max' _ _ hq) hne⟩
  obtain ⟨v,hv,hv',he⟩ := choose_jumps (h.three_huge hc hs) h.lt
  obtain ⟨l,hl,hl'⟩ := h.record (Nat.lt_succ_self b) hv hv'
  have hk : K b v = N := by unfold K N;omega
  have hw := h.record_word hl (Nat.lt_succ_self b) hv'
  have ht := h.passes_timing hl (Nat.lt_succ_self b) hv' (one_dvd _)
  have ha : ∀ x ∈ l, usesPrimes (bases b n) x := by
    intro x hx
    obtain ⟨i,hi,hit,hg,rfl⟩ := hl.mem hx
    exact uses_bases (mem_events.mpr ⟨⟨hi,hit.trans_le hv'⟩,hg⟩)
  have hg : N ≤ l.length := by rw [hl'];exact hk.ge
  have h₁ := hi.sparse hw ht (by unfold Trio.letters;rw [insert_erase hr];exact ha) hg
  have hf := h.prefix_clock (r:=r) (fun q hq => le_max' _ q hq) hv' hv
  rw [hk] at hf
  have hd : N*r ≤ 2^202 :=
    (Nat.mul_le_mul_left N ((h.three_small hc hs).2 r hr).le).trans (by decide)
  have h₂ := mass_span (v:=N*r) (m:=202) hl hw ((by decide : 2 ≤ N).trans hg) hf ha hs hd
  rw [show 1+3*(202+1)=610 by decide] at h₂
  exact h₁.not_ge h₂

end Cycle
end ZeroSpacing



open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n D R H m : ℕ}
theorem dense_far (hk : (m+1)*(D+1) ≤ 2^(114+9*m)) (h₂ : R ≤ 2^(118+5*m)) :
    let d := 11*R + 2^47*(D+1)
    d ≤ (trioRoot m)^10 ∧ 2^42*((m+1)*d)*trioRoot m ≤ 2^(222+10*m) := by
  intro d
  have h1 : (m+1)*(11*R) ≤ 2^(161+9*m) := by
    have ha : m+1 ≤ 2^m := Nat.lt_two_pow_self
    apply (Nat.mul_le_mul ha (Nat.mul_le_mul (by decide : 11 ≤ 2^4) h₂)).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (m+1)*(2^47*(D+1)) ≤ 2^(161+9*m) := by
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ hk).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hd : (m+1)*d ≤ 2^(162+9*m) := by
    unfold d
    rw [mul_add,show 162+9*m=161+9*m+1 by omega,pow_succ 2 (161+9*m)];omega
  constructor
  · apply (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos m)) hd).trans
    unfold trioRoot
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)).trans
  unfold trioRoot
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


namespace Cycle
variable (h : Cycle b n)
include h

theorem three_many (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3)
    (hm : tenth b=m) :
    2^(114+9*m) < (m+1)*(K b n+1) := by
  obtain ⟨_,h₂⟩ := tenth_root _ _ (h.log_lower hc) hm
  by_contra! hk
  obtain ⟨hr,hu⟩ := dense_far hk h₂
  have ht := h.speed_support hc (h.three_max hc hs)
  have hd : T b n ≤ 11*B b+2^47*(K b n+1) := by rw [mul_add];omega
  have hv := h.three_drift hs (by omega) (by omega) hd hr
  exact hv.not_ge (hu.trans (tenth_pow b m (h.log_lower hc) hm).1)

theorem three_long (hc : ¬(X n).Prime) (hs : (bases b n).card ≤ 3) :
    2^(114+8*tenth b) ≤ K b n := by
  have hh := h.three_many hc hs rfl
  by_contra! hn
  have hu : (tenth b+1)*(K b n+1) ≤ 2^(114+9*tenth b) := by
    apply (Nat.mul_le_mul (show tenth b+1 ≤ 2^tenth b from Nat.lt_two_pow_self)
      (show K b n+1 ≤ 2^(114+8*tenth b) by omega)).trans
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact hh.not_ge hu

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

def marked (x p c : ℕ) : Prop :=
  10 ≤ c ∧ x ∣ c-10 ∧ p ∣ c+10*(x-2) ∧ Nat.Coprime x p ∧ Nat.Coprime (x*p) 10

instance (x p c : ℕ) : Decidable (marked x p c) := by unfold marked;infer_instance

theorem marked_head (h : Word c (x::y::l)) (hp : p ∣ y) : marked x p c := by
  obtain ⟨hc,hx,ht,_⟩ := Trio.incoming h
  obtain ⟨_,hy,hu,_⟩ := Trio.incoming h.next
  have := h.first
  refine ⟨hc,hx,?_,h.coprime.of_dvd_right hp,ht.mul_left (hu.of_dvd_left hp)⟩
  rw [show c+10*(x-1)-10=c+10*(x-2) by omega] at hy
  exact hp.trans hy

theorem mark_gap (h : marked x p c) (h' : marked x p (c+10*d))
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p) ≤ d := by
  obtain ⟨hc,hx,hp,hu,hv⟩ := h
  have h1 := Nat.dvd_sub h'.2.1 hx
  rw [show c+10*d-10-(c-10)=10*d by omega] at h1
  have h2 := Nat.dvd_sub h'.2.2.1 hp
  rw [show c+10*d+10*(x-2)-(c+10*(x-2))=10*d by omega] at h2
  have ht := hv.dvd_of_dvd_mul_left (hu.mul_dvd_of_dvd_of_dvd h1 h2)
  exact Nat.le_of_dvd hd ((hv.of_dvd_right (by decide : 2 ∣ 10)).symm.mul_dvd_of_dvd_of_dvd he ht)

def visits (x p : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | c, z::l => (if marked x p c then 1 else 0) + visits x p (c+10*(z-1)) l

theorem step_even (h : Word c (z::l)) : 2 ∣ z-1 := by
  have := h.first_odd
  omega

theorem from_anchor (h : Word c l) (hm : marked x p r) (hc : c=r+10*d)
    (he : 2 ∣ d) (hd : 0<d) : 2*(x*p)*visits x p c l ≤ d+distance l := by
  induction l generalizing r d c with
  | nil => simp [visits]
  | cons z l ih =>
    rw [visits,distance_cons]
    have hz := h.first
    split
    next hf =>
      have hv := mark_gap hm (by rwa [←hc]) he hd
      have hh := ih h.next hf (d:=z-1) rfl h.step_even (by omega)
      rw [Nat.mul_add,Nat.mul_one];omega
    next =>
      rw [zero_add]
      exact (ih h.next hm (d:=d+(z-1)) (by omega) (dvd_add he h.step_even)
        (by omega)).trans (by omega)


theorem mark_sum (h : Word c l) (x p : ℕ) :
    2*(x*p)*visits x p c l ≤ distance l+2*(x*p) := by
  induction l generalizing c with
  | nil => simp [visits]
  | cons z l ih =>
    rw [visits,distance_cons]
    split
    next hf =>
      have hz := h.first
      have hh := h.next.from_anchor hf (d:=z-1) rfl h.step_even (by omega)
      rw [Nat.mul_add,Nat.mul_one];omega
    next =>
      rw [zero_add]
      have := ih h.next
      omega

theorem lower_charge {a b j k : ℕ} (hab : a ≤ b) (hj : b*j ≤ k+b) :
    a*j ≤ k+a := by
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.mul_succ] at hj ⊢
    have := Nat.mul_le_mul_right j hab
    omega

theorem mark_charge (h : Word c l) (x : ℕ) (hp : P ≤ p) :
    2*P*((x-1)*visits x p c l) ≤ distance l+2*P*(x-1) := by
  rw [←mul_assoc]
  apply lower_charge _ (h.mark_sum x p)
  rw [mul_assoc,mul_comm P]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) hp)

theorem mark_single (h : Word c l) (hp : P ≤ p) (hd : distance l < 2*P*x) :
    visits x p c l ≤ 1 := by
  by_contra! hh
  have hv : 2*P*x ≤ 2*(x*p) := by
    rw [mul_assoc,mul_comm P]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
  have := (Nat.mul_le_mul_left _ (show 2 ≤ visits x p c l by omega)).trans (h.mark_sum x p)
  omega

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

def offers (A : Finset ℕ) (l : List ℕ) := ∀ x ∈ l, ∃ p ∈ A, p ∣ x

def loadAt (A : Finset ℕ) (x c : ℕ) := ∑ p ∈ A, if marked x p c then 1 else 0

def register (A : Finset ℕ) (x c : ℕ) (l : List ℕ) := ∑ p ∈ A, visits x p c l

def edgePaid (S A : Finset ℕ) (c : ℕ) (l : List ℕ) :=
  ∑ x ∈ S, (x-1)*register A x c l

theorem load_pos (h : Word c (x::y::l)) (ha : offers A (x::y::l)) :
    1 ≤ loadAt A x c := by
  obtain ⟨p,hp,hd⟩ := ha y (by simp)
  apply le_trans _ (single_le_sum (f:=fun q => if marked x q c then 1 else 0)
    (fun _ _ => Nat.zero_le _) hp)
  rw [if_pos (h.marked_head hd)]

theorem register_cons (A : Finset ℕ) (r x c : ℕ) (l : List ℕ) :
    register A r c (x::l) = loadAt A r c + register A r (c+10*(x-1)) l := by
  simp only [register,visits,sum_add_distrib,loadAt]

theorem paid_cons (h : Word c (x::y::l)) (ha : offers A (x::y::l)) (hx : x ∈ S) :
    x-1 + edgePaid S A (c+10*(x-1)) (y::l) ≤ edgePaid S A c (x::y::l) := by
  simp only [edgePaid,register_cons,mul_add,sum_add_distrib]
  apply Nat.add_le_add_right
  apply le_trans _ (single_le_sum (f:=fun r => (r-1)*loadAt A r c) (fun _ _ => Nat.zero_le _) hx)
  exact Nat.le_mul_of_pos_right _ (h.load_pos ha)

theorem offers.tail (ha : offers A (x::l)) : offers A l :=
  fun y hy => ha y (List.mem_cons_of_mem _ hy)

theorem paid_distance (h : Word c l) (ha : offers A l)
    (hs : ∀ x ∈ l, x ∈ S) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ edgePaid S A c l+R := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    have := ih h.next ha.tail (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hx := hs x (by simp)
    rw [distance_cons]
    cases l with
    | nil => have := hb x hx;simp only [distance_nil];omega
    | cons y l => have := h.paid_cons ha hx;omega

theorem registered (h : Word c l) (ha : offers A l) (x : ℕ) :
    l.count x ≤ register A x c l+1 := by
  induction l generalizing c with
  | nil => simp
  | cons z l ih =>
    have := ih h.next ha.tail
    rw [register_cons]
    by_cases hz : z=x
    · subst z
      rw [List.count_cons_self]
      cases l with
      | nil => simp
      | cons y l => have := h.load_pos ha;omega
    rw [List.count_cons_of_ne hz]
    omega


theorem register_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (x : ℕ) :
    2*P*((x-1)*register A x c l) ≤ A.card*(distance l+2*P*(x-1)) := by
  have hh := sum_le_sum (s:=A) (fun p hp => h.mark_charge x (hs p hp))
  rwa [←mul_sum,←mul_sum,sum_const,smul_eq_mul] at hh

theorem paid_upper (h : Word c l) (hs : ∀ p ∈ A, P ≤ p) (S : Finset ℕ) :
    2*P*edgePaid S A c l ≤ S.card*A.card*distance l+2*P*(A.card*∑ x ∈ S, (x-1)) := by
  have hh := sum_le_sum (s:=S) (fun x _ => h.register_upper hs x)
  rw [←mul_sum,←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at hh
  unfold edgePaid
  apply hh.trans
  exact le_of_eq (by ring)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem edge_scaling {D H : ℕ} (hs : m+1 ≤ P) (hr : 0<R) (hh : H ≤ (m+1)*R)
    (hd : 2*P*D ≤ m*D + 2*P*H) : D < 2*P*R := by
  by_contra! he
  have h₁ := Nat.mul_le_mul_right D hs
  have h₂ := Nat.mul_le_mul_left (2*P) (hh.trans (Nat.mul_le_mul_right R hs))
  have h₃ := Nat.mul_le_mul_left P he
  have hp : 0 < 2*P*R := Nat.mul_pos (by omega) hr
  rw [add_mul,one_mul] at h₁
  rw [show 2*P*(P*R)=P*(2*P*R) by ring] at h₂
  rw [mul_assoc 2] at hd
  omega

theorem edge_distance (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l < 2*P*R := by
  have hu : ∑ x ∈ S, (x-1) ≤ S.card*R := by
    simpa using sum_le_sum (s:=S) (fun x hx => (Nat.sub_le x 1).trans (hb x hx))
  apply edge_scaling (H:=A.card*(∑ x ∈ S, (x-1))+R) hs hr
  · rw [add_mul,one_mul,mul_comm S.card,mul_assoc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _
  have hh := Nat.mul_le_mul_left (2*P) (h.paid_distance ha hl hb)
  rw [mul_add] at hh
  have := h.paid_upper hp S
  rw [mul_add (2*P) _ R]
  omega

theorem edge_count (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : offers A l) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    l.count R ≤ A.card+1 := by
  have hh := h.edge_distance hl ha hp hs hr hb
  have hu := sum_le_sum (s:=A) (fun p h' => h.mark_single (hp p h') hh)
  rw [sum_const,smul_eq_mul,mul_one] at hu
  exact (h.registered ha R).trans (Nat.add_le_add_right hu 1)


theorem edge_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (ha : ∀ x ∈ S, ∃ p ∈ A, p ∣ x) (hp : ∀ p ∈ A, P ≤ p)
    (hs : S.card*A.card+1 ≤ P) (hb : ∀ x ∈ S, 0 < x) :
    l.length+1 ≤ (A.card+2)^S.card := by
  induction S using Finset.strongInductionOn generalizing c l with
  | _ S ih =>
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem _ _
      have hc := card_erase_add_one hr
      have hlen := h.edge_count hl (fun x hx => ha x (hl x hx)) hp hs (hb R hr)
        (fun x hx => le_max' _ _ hx)
      rw [←hc,pow_succ']
      have hm : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) →
          u.length+1 ≤ (A.card+2)^(S.erase R).card := by
        intro d u hw hu
        exact ih (S.erase R) (erase_ssubset hr) hw hu
          (fun x hx => ha x (mem_erase.mp hx).2)
          ((Nat.add_le_add_right (Nat.mul_le_mul_right A.card (by omega)) 1).trans hs)
          (fun x hx => hb x (mem_erase.mp hx).2)
      exact (h.divide_at hl hm).trans (Nat.mul_le_mul_right _ (by omega))
    have : l=[] := by
      by_contra hn
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l hn
      exact he ⟨_,hl x hx⟩
    simp [this,Nat.one_le_pow]

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem even_size (h : Word c l) : 2 ∣ distance l := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    rw [distance_cons]
    exact dvd_add h.step_even (ih h.next)

theorem twice_odd (hx : ¬2 ∣ x) (hd : x ∣ d) (he : 2 ∣ d) : 2*x ∣ d :=
  ((by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr hx).mul_dvd_of_dvd_of_dvd he hd

theorem gap_exact (h : Word c (R::(u++R::l))) (hl : u.length ≤ 3)
    (hs : ∀ z ∈ u, z ≤ R) : distance u = R+1 := by
  have hv := (show Word c ((R::u)++R::l) from h).split.1
  have hm := twice_odd h.first_odd h.between hv.even_size
  have hd := hv.positive (by simp)
  have hu := (distance_size hs).trans (Nat.mul_le_mul_right _ hl)
  have h1 := Nat.le_of_dvd hd hm
  have h2 := Nat.dvd_sub hm (dvd_refl _)
  rw [distance_cons] at h1 h2
  have hr := h.first
  by_contra! hh
  have := Nat.le_of_dvd (show 0<R-1+distance u-2*R by omega) h2
  omega

theorem gap_shift (h : Word c (R::(u++R::l))) (hd : 1≤distance u) :
    R ∣ distance u-1 := by
  have hh := Nat.dvd_sub h.between (dvd_refl _)
  have := h.first
  rwa [distance_cons,show R-1+distance u-R=distance u-1 by omega] at hh


theorem crossed_impossible (h : Word c (R::x::y::R::y::x::R::l))
    (he : R+3=x+y) : False := by
  have hh := h.next
  have hk := hh.next
  have hxo := hh.first_odd
  have hyo := hk.first_odd
  have hx := hh.first
  have hy := hk.first
  have hd := hk.congruent_two (dvd_refl _) (dvd_refl _)
  have h5 : x ≠ 5 := by
    intro h5
    have hp := (Trio.incoming hh).2.2.1
    rw [h5] at hp
    exact absurd hp (by decide)
  have hl : 5 < x := by
    by_contra! hu
    have ht := Nat.dvd_sub (dvd_refl _) hd
    have := Nat.le_of_dvd (show 0<y-(R-2) by omega) ht
    omega
  have h₁ := Nat.dvd_sub hd (dvd_refl _)
  rw [show R-2-y=x-5 by omega] at h₁
  have h₁' := Nat.le_of_dvd (show 0<x-5 by omega) (twice_odd hyo h₁ (by omega))
  have hu : Word (c+10*(R-1)) (x::([y,R,y]++x::R::l)) := hh
  have h₂ := hu.gap_shift (by simp [distance];omega)
  simp only [distance_cons,distance_nil] at h₂
  have h₃ := Nat.dvd_sub h₂ (dvd_refl _)
  rw [show (y-1+(R-1+(y-1+0))-1)-x=3*y-7 by omega] at h₃
  have := Nat.le_of_dvd (show 0<3*y-7 by omega) (twice_odd hxo h₃ (by omega))
  omega

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem one_shape (h : Word c l) (hl : ∀ r ∈ l, r=p) :
    l=[] ∨ l=[p] := by
  cases l with
  | nil => simp
  | cons r l =>
    have hr := hl r (by simp)
    cases l with
    | nil => simp [hr]
    | cons t l => exact absurd (hr.trans (hl t (by simp)).symm) h.different

theorem peak_forms (h : Word c (R::(u++R::l))) (hp : 1<p) (hq : p<q) (hr : q<R)
    (hu : ∀ x ∈ u, pairLetters p q x) :
    (u=[p,q] ∧ R+3=p+q) ∨ (u=[q,p] ∧ R+3=q+p) ∨
      (u=[p,q,p] ∧ R+4=2*p+q) := by
  have hl := h.next.split.1.size {p,q} (by simpa [pairLetters] using hu)
  rw [card_pair hq.ne] at hl
  have hd := h.gap_exact (hl.trans (show bound 2 ≤ 3 by decide)) (by
    intro z hz
    rcases hu z hz with rfl|rfl <;> omega)
  have hw := h.next.split.1
  by_cases hh : q ∈ u
  · obtain ⟨a,b,rfl,hne⟩ := stride_first hh
    have hv := hw.split.2.pair_unique hp hq (fun z hz => hu z (by simp [hz]))
    have h1 := hw.split.1.one_shape (p:=p) (by
      intro r hr
      exact (hu r (by simp [hr])).resolve_right (by rintro rfl;contradiction))
    have h2 := hw.split.2.next.one_shape (p:=p) (by
      intro r hr
      exact (hu r (by simp [hr])).resolve_right (by rintro rfl;contradiction))
    rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
      simp [distance] at hd ⊢ <;> omega
  have := hw.only_one (p:=p) (fun z hz => (hu _ hz).resolve_right (by rintro rfl;contradiction))
    (by omega)
  omega

theorem same_gap (h : Word c (R::(u++R::(u++R::l)))) : False := by
  have hu : Word c ((R::u)++((R::u)++R::l)) := h
  exact hu.split.1.no_repeat (by simp) hu.split.1 hu.split.2.split.1 (by simp)


theorem no_three_peaks (h : Word c (R::(u++R::(v++R::l))))
    (hp : 1<p) (hq : p<q) (hr : q<R) (hu : ∀ x ∈ u, pairLetters p q x)
    (hv : ∀ x ∈ v, pairLetters p q x) : False := by
  have h1 := h.peak_forms hp hq hr hu
  have h2 := h.next.split.2.peak_forms hp hq hr hv
  rcases h1 with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩ <;>
    rcases h2 with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  · exact h.same_gap
  · exact crossed_impossible (x:=p) (y:=q) h ha
  · omega
  · exact crossed_impossible (x:=q) (y:=p) h ha
  · exact h.same_gap
  · omega
  · omega
  · omega
  · exact h.same_gap

theorem peak_twice (h : Word c l) (hp : 1<p) (hq : p<q) (hr : q<R)
    (hl : ∀ x ∈ l, x ≠ R → pairLetters p q x) : l.count R ≤ 2 := by
  by_contra! hh
  obtain ⟨a,b,rfl,ha⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<l.count R))
  rw [List.count_append,List.count_eq_zero_of_not_mem ha,List.count_cons_self] at hh
  obtain ⟨u,d,rfl,hu⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<b.count R))
  rw [List.count_append,List.count_eq_zero_of_not_mem hu,List.count_cons_self] at hh
  obtain ⟨v,e,rfl,hv⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<d.count R))
  apply h.split.2.no_three_peaks hp hq hr
  · exact fun x hx => hl x (by simp [hx]) (by rintro rfl;contradiction)
  exact fun x hx => hl x (by simp [hx]) (by rintro rfl;contradiction)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem three_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : S.card=3) (hf : ∀ x ∈ S, 1<x) : l.length ≤ 11 := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  let R := S.max' hn
  have hr : R ∈ S := max'_mem _ _
  have hc : (S.erase R).card=2 := by rw [card_erase_of_mem hr];omega
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ 4 := by
    intro d u hu ha
    have := hu.size _ ha
    rw [hc,show bound 2 = 3 by decide] at this
    omega
  have he : ∃ p q, p<q ∧ S.erase R={p,q} := by
    obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hc
    rcases lt_or_gt_of_ne hpq with hh|hh
    · exact ⟨p,q,hh,he⟩
    exact ⟨q,p,hh,by rw [he,pair_comm]⟩
  obtain ⟨p,q,hpq,he⟩ := he
  have hp : p ∈ S.erase R := by simp [he]
  have hq : q ∈ S.erase R := by simp [he]
  have hq' : q < R := lt_of_le_of_ne (le_max' S _ (mem_erase.mp hq).2) (mem_erase.mp hq).1
  have ht := h.peak_twice (hf _ (mem_erase.mp hp).2) hpq hq' (by
    intro x hx hne
    have := mem_erase.mpr ⟨hne,hl x hx⟩
    simpa [he,pairLetters] using this)
  have := h.divide_at hl hb
  omega


theorem via_windows {k : ℕ} (h : Word c l) (hs : ∀ x ∈ l, x ∈ S)
    (ih : ∀ {d u}, Word d u → ∀ y ∈ S, (∀ x ∈ u, x ∈ S.erase y) → u.length ≤ k) :
    l.length ≤ k+S.card*(S.card-1)^k := by
    have sub (i) : window l k i ⊆ l :=
      fun {_} hx => List.drop_subset _ _ (List.take_subset _ _ hx)
    have hw (i) (hi : i ∈ range (l.length-k)) : (window l k i).length = k+1 := by
      rw [window,List.length_take,List.length_drop]
      have := mem_range.mp hi
      omega
    have hb (i) (hi : i ∈ range (l.length-k)) : l ⊆ window l k i := by
      intro y hy
      by_contra hn
      have hl := ((h.cut i).2.cut (k+1)).1
      have hh : (window l k i).length ≤ k :=
        ih hl y (hs _ hy) (by
          intro r hr
          refine mem_erase.mpr ⟨?_,hs r (sub i hr)⟩
          rintro rfl
          exact hn hr)
      rw [hw i hi] at hh
      exact Nat.not_succ_le_self k hh
    have hle : (range (l.length-k)).card ≤ (windows S k).card := by
      apply card_le_card_of_injOn (window l k)
      · exact fun i hi => mem_windows ((h.cut i).2.cut (k+1)).1
          (fun r hr => hs r (sub i hr)) (hw i hi)
      · intro i hi j hj he
        have := mem_range.mp hi
        have := mem_range.mp hj
        rcases lt_trichotomy i j with hh|hh|hh
        · exact False.elim (h.distinct_windows hh (by omega) (hb i hi) he)
        · exact hh
        · exact False.elim (h.distinct_windows hh (by omega) (hb j hj) he.symm)

    have hcard := hle.trans (count_windows S k)
    rw [card_range] at hcard
    omega

theorem four_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : S.card=4) (hf : ∀ x ∈ S, 1<x) : l.length ≤ 708599 := by
  apply (h.via_windows (k:=11) hl ?_).trans
  · rw [hs];decide
  intro d u hw y hy hv
  exact hw.three_length hv (by rw [card_erase_of_mem hy,hs])
    (fun x hx => hf _ (mem_erase.mp hx).2)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem gap_displacement (hu : ∀ x ∈ u, x ≤ R) : distance u ≤ u.length*(R-1) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [distance_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun z hz => hu z (List.mem_cons_of_mem _ hz)))
      (Nat.sub_le_sub_right (hu x (by simp)) 1)

theorem gap_offsets {k : ℕ} (h : Word c l) (hk : 0<k) (hr : 0<R)
    (hu : ∀ x ∈ l, x ∉ A → x ∈ S) (hs : ∀ x ∈ S, x ≤ R)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    smallOffsets A (k*R) l := by
  intro w hw hh
  have hv : ∀ x ∈ w, x ∈ S := fun x hx => hu x (hw.subset hx) (hh x hx)
  obtain ⟨a,b,rfl⟩ := hw
  have ht := hb h.split.1.split.2 hv
  apply (gap_displacement (u:=w) (R:=R) (fun x hx => hs x (hv x hx))).trans_lt
  exact (Nat.mul_le_mul_right _ ht).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hk)

theorem take_min (hc : A.card=m+1) :
    ∃ x B, x ∈ A ∧ B.card=m ∧ B=A.erase x ∧ (∀ z ∈ A, x ≤ z) := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let x := A.min' hn
  have hx : x ∈ A := min'_mem _ _
  exact ⟨x,A.erase x,hx,by rw [card_erase_of_mem hx,hc];omega,rfl,fun z hz => min'_le _ _ hz⟩

theorem force_min (h : Word c l) (hd : 2^78*R < distance l) (hr : 0<R)
    (ho : smallOffsets A m l) (hp : 0 < m) (hm : m ≤ 2^32)
    (hc : 0 < A.card) (ha : A.card ≤ 5)
    (hu : ∀ x ∈ A, p ≤ x) (hb : ∀ x ∈ A, x ≤ R) :
    p ≤ 40*A.card^2*m := by
  by_contra! hn
  have hq : m ≤ p := by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0<40*A.card^2)).trans hn.le
  have hh := h.segment_separation hp ho (fun x hx => ⟨hu x hx,hb x hx⟩) hq hn.le
  have hv := Nat.mul_le_mul_right R
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left ha 2)) hm)
  have := Nat.le_mul_of_pos_right m hr
  have := Nat.mul_le_mul_right R hm
  omega
end ZeroSpacing.Word


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem next_cap {k H : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : 2^78*R < distance l) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R)
    (ha : A ⊆ S) (hc : A.card=m+1) (hm : m+1 ≤ 5)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) (hu : k*H ≤ 2^32)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 40*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 40*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min hc
  have ho := h.gap_offsets hk hh (fun y hy hn => mem_sdiff.mpr ⟨hl y hy,hn⟩) hf hv
  have hl' := h.force_min hd hr ho (Nat.mul_pos hk hh) hu (by omega) (by omega) hx'
    (fun y hy => hb y (ha hy))
  rw [hc] at hl'
  refine ⟨x,_,hx,hl',he,(erase_subset _ _).trans ha,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  by_cases he' : y=x
  · rwa [he']
  have hh' := hf y (mem_sdiff.mpr ⟨hy,fun hv => hn (mem_erase.mpr ⟨he',hv⟩)⟩)
  exact (hh'.trans (Nat.le_mul_of_pos_left _ hk)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem five_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 25 ∧ B.card=4 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 25) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min (m:=4) hs
  have hv : x ≤ 25 := by
    by_contra! hn
    have hh' := h.edge_length hl (A:=S) (fun z hz => ⟨z,hz,dvd_refl _⟩) hx'
      (by rw [hs];omega) (fun z hz => (hf z hz).bot_lt)
    rw [hs] at hh'
    exact hh.not_ge hh'
  refine ⟨x,_,hx,hv,he,erase_subset _ _,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  rwa [show y=x from by_contra fun hne => hn (mem_erase.mpr ⟨hne,hy⟩)]

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem five_shift (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R) :
    distance l ≤ 2^78*R := by
  by_contra! hd
  obtain ⟨x,A₄,hx,hx',c₄,a₄,f₄,p₄⟩ := h.five_floor hl hs hf hh
  obtain ⟨y,A₃,hy,hy',c₃,a₃,f₃,p₃⟩ := h.next_cap (m:=3) (k:=1) hl hd hr hb a₄ c₄
    (by decide) f₄ (by decide) (by decide) (by decide) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset a₄,hs,c₄] at this
      exact this.trans (by decide))
  change y ≤ 16000 at hy'
  change ∀ z ∈ S \ A₃, z ≤ 16000 at f₃
  obtain ⟨z,A₂,hz,hz',c₂,a₂,f₂,p₂⟩ := h.next_cap (m:=2) (k:=3) hl hd hr hb a₃ c₃
    (by decide) f₃ (by decide) (by decide) (by decide) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset a₃,hs,c₃] at this
      exact this.trans (by decide))
  change z ≤ 17280000 at hz'
  change ∀ a ∈ S \ A₂, a ≤ 17280000 at f₂
  obtain ⟨t,A₁,ht,ht',c₁,a₁,_,p₁⟩ := h.next_cap (m:=1) (k:=11) hl hd hr hb a₂ c₂
    (by decide) f₂ (by decide) (by decide) (by decide) (by
      intro d w hw ha
      exact hw.three_length ha (by rw [card_sdiff_of_subset a₂,hs,c₂])
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  obtain ⟨m,rfl⟩ := card_eq_one.mp c₁
  rw [prod_singleton] at p₁
  have hu : distance l < ∏ a ∈ S, a := h.under
    (fun x hx => dvd_prod_of_mem (fun i => i) (hl x hx))
    (prod_pos fun a ha => (hf a ha).bot_lt)
  rw [p₄,p₃,p₂,p₁] at hu
  have he := Nat.mul_le_mul hx' (Nat.mul_le_mul hy'
    (Nat.mul_le_mul hz' (Nat.mul_le_mul ht' (hb m (a₁ (by simp))))))
  apply hd.not_ge (hu.le.trans (he.trans ?_))
  rw [←mul_assoc,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem five_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) : l.length+1 < 2^99 := by
  by_cases hh : 7^5 < l.length+1
  case neg => omega
  have hn : S.Nonempty := card_pos.mp (by omega)
  let R := S.max' hn
  have hr : R ∈ S := max'_mem _ _
  have hp := hf R hr
  have hd := h.five_shift hl hs hf hh hp.bot_lt (fun x hx => le_max' S x hx)
  have hc : l.count R ≤ 2^79 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<R-1)
    exact ((count_distance l R).trans hd).trans (by omega)
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ 708600 := by
    intro d u hu ha
    exact Nat.succ_le_succ (hu.four_length ha (by rw [card_erase_of_mem hr,hs])
      (fun x hx => hf _ (mem_erase.mp hx).2))
  have := h.divide_at hl hb
  omega

end ZeroSpacing.Word
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem sizes_product (hc : ¬(X n).Prime) :
    2^112 ≤ 144*2^(sizes b n).card*(K b n+1) := by
  have hr := h.root112 hc
  have hb : B b*B b ≤ 12*X b := by
    have hh : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  apply hr.trans
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < B b)
  apply (hb.trans (Nat.mul_le_mul_left _ (h.size_bound hc))).trans
  exact le_of_eq (by ring)

theorem six_sizes (hc : ¬(X n).Prime) : 6 ≤ (sizes b n).card := by
  have h5 := h.five_sizes hc ((show N₁ ≤ N₂ by decide +kernel).trans (h.starts_after hc))
  by_contra! hh
  have he : (sizes b n).card=5 := by omega
  have hk := h.sizes_product hc
  obtain ⟨l,hw,hl,hv⟩ := h.word h.lt le_rfl
  have hm := hw.five_length (by
    intro r hr
    obtain ⟨i,hi,hj,hg,rfl⟩ := hv _ hr
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩)) he (by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact (mem_events.mp hi).2)
  rw [he] at hk
  omega
end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m r t d x y c D R U b : ℕ} {l u v : List ℕ} {S : Finset ℕ}

def spot (b r t d x : ℕ) : Prop := place r t d x ∧ t.Coprime 10 ∧ x%20=b

instance (b r t d x : ℕ) : Decidable (spot b r t d x) := by unfold spot;infer_instance

def visits20 (b c D r t d : ℕ) := (Ico c (c+10*D)).filter (spot b r t d)

theorem spot_space (h : spot b r t d x) (hh : spot b r t d y) (hxy : x < y) :
    x + 20*(r.lcm t) ≤ y := by
  obtain ⟨⟨hx,h1,h2,_,hp⟩,ht,hb⟩ := h
  obtain ⟨⟨hy,h3,h4,_,_⟩,_,hb'⟩ := hh
  have hu := Nat.dvd_sub h4 h2
  rw [show y+10*d-10-(x+10*d-10)=y-x by omega] at hu
  have hg : Nat.lcm r t ∣ y-x := Nat.lcm_dvd (Nat.dvd_sub h3 h1) hu
  have hd : 20 ∣ y-x := (Nat.modEq_iff_dvd' hxy.le).mp (hb.trans hb'.symm)
  have hv := (hp.mul_left ht).of_dvd_left (Nat.lcm_dvd_mul _ _)
  have hc : Nat.Coprime 20 (r.lcm t) :=
    ((hv.mul_right hv).of_dvd_right (by decide : 20 ∣ 10*10)).symm
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (hc.mul_dvd_of_dvd_of_dvd hd hg)
  omega

theorem visits_scale (b c D r t d : ℕ) :
    2*((visits20 b c D r t d).card-1)*(r*t) ≤ D*r.gcd t := by
  let E := visits20 b c D r t d
  by_cases he : E.card = 0
  · change 2*(E.card-1)*(r*t) ≤ _
    rw [he];simp
  obtain ⟨x,hx,y,hy,_,hz⟩ :=
    spread id (S:=E) (R:=20*r.lcm t) (show E.card-1 < E.card by omega)
      (fun i hi j hj => spot_space (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h1 := mem_Ico.mp (mem_filter.mp hx).1
  have h2 := mem_Ico.mp (mem_filter.mp hy).1
  simp only [id_eq] at hz
  rw [mul_left_comm (E.card-1)] at hz
  have h4 : 2*(E.card-1)*r.lcm t ≤ D := by rw [mul_assoc];omega
  have hh := Nat.mul_le_mul_right (r.gcd t) h4
  rwa [mul_assoc _ (r.lcm t),Nat.lcm_mul_gcd] at hh

def credit20 (b : ℕ) (S : Finset ℕ) (m x : ℕ) :=
  ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, if spot b r t d x then 2*t else 0

def budget20 (b : ℕ) (S : Finset ℕ) (m c D : ℕ) :=
  ∑ x ∈ Ico c (c+10*D), credit20 b S m x

theorem credit20_ge (hr : r ∈ S) (ht : t ∈ S) (hd : d < m) (hp : spot b r t d x) :
    2*t ≤ credit20 b S m x := by
  unfold credit20
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) ht)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hd))
  rw [if_pos hp]

theorem budget20_eq (b : ℕ) (S : Finset ℕ) (m c D : ℕ) :
    budget20 b S m c D = ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, (visits20 b c D r t d).card*(2*t) := by
  unfold budget20 credit20
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

theorem budget20_split (b : ℕ) (S : Finset ℕ) (m c d D : ℕ) :
    budget20 b S m c (d+D) = budget20 b S m c d + budget20 b S m (c+10*d) D := by
  unfold budget20
  rw [Nat.mul_add,← add_assoc]
  exact (sum_Ico_consecutive _ (by omega) (by omega)).symm


end ZeroSpacing.Word


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m r t d x y c D R U b : ℕ} {l u v : List ℕ} {S : Finset ℕ}
theorem payment20 (b m c D : ℕ) (hu : 0 < U) (hr : U ≤ r) (ht : t ≤ R) :
    U*(∑ d ∈ range m, (visits20 b c D r t d).card*(2*t)) ≤ m*(2*U*R+D) := by
  let E := offsets c D m r t
  let H := fun d => (visits20 b c D r t d).card
  have he : (∑ d ∈ range m, H d*(2*t)) = ∑ d ∈ E, H d*(2*t) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hne
    have : H i=0 := by
      by_contra! h
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      exact hne (mem_filter.mpr ⟨hi,card_pos.mpr ⟨x,mem_filter.mpr
        ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩⟩⟩)
    rw [this,zero_mul]
  have h1 (d) (_ : d ∈ E) :
      U*(H d*(2*t)) ≤ 2*U*R+D*(r.gcd t) := by
    have hv : 2*(H d-1)*(U*t) ≤ D*r.gcd t :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans (visits_scale b c D r t d)
    calc
      _ ≤ U*((H d-1+1)*(2*t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2*U*t+2*(H d-1)*(U*t) := by ring
      _ ≤ 2*U*R+D*r.gcd t := Nat.add_le_add (Nat.mul_le_mul_left _ ht)
        hv
      _ = _ := by ring
  have h2 : E.card ≤ m := (card_le_card (filter_subset _ _)).trans (by simp)
  have h3 : E.card*r.gcd t ≤ m := offsets_card (hu.trans_le hr)
  change U*(∑ d ∈ range m, H d*(2*t)) ≤ _
  rw [he,mul_sum]
  apply (sum_le_sum h1).trans
  rw [sum_const,smul_eq_mul]
  linarith only [Nat.mul_le_mul_right (2*U*R) h2,Nat.mul_le_mul_right (D) h3]

theorem efficient_budget20 (b m c D : ℕ) (hu : 0 < U) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*budget20 b S m c D ≤ S.card^2*m*(2*U*R+D) := by
  rw [budget20_eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ S, ∑ _t ∈ S, m*(2*U*R+D) := by
      apply sum_le_sum; intro r hr; rw [Finset.mul_sum]
      exact sum_le_sum (fun t ht => payment20 b m c D hu (hS r hr).1 (hS t ht).2)
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m r t d x y c D R U b : ℕ} {l u v : List ℕ} {S : Finset ℕ}
theorem cover20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + budget20 b S m c (distance l) := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r with
  | h len ih =>
    rcases h.first_large hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      have he : place r t d c := ⟨hc,hd,ht',h2,hp⟩
      have hh := ih v.length (by omega) hv (by have := h.even_size;have := hv.even_size;omega) (hs.inside h6) h3
        (by omega) hp' hd' rfl
      have ha : 2*t ≤ budget20 b S m c (d+(t-1)) :=
        (credit20_ge hr h3 h1 ⟨he,hp',hb⟩).trans (single_le_sum (f := credit20 b S m)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      have := hs' t h3
      rw [h4,budget20_split,Nat.mul_add 10 d,← add_assoc c]
      omega


theorem total20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+budget20 b S m c (distance l) := by
  rcases h.first_large hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  cases hw with
  | link ht hc ht' hp hv =>
    have hh := hv.cover20 (b:=b) (by have := h.even_size; have := hv.even_size;omega) (hs.inside h6) (fun y hy => (hs' y hy).1) h3
      (by omega) hp hd'
    have := hs' t h3
    rw [h4,budget20_split,Nat.mul_add 10 d,← add_assoc c]
    omega

theorem tight20 (h : Word c l) (hm : 0 < m)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 2*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  have hb := h.total20 rfl hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  have hh := efficient_budget20 (c%20) m c (distance l) (hm.trans_le hu) hs'
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  linarith only [Nat.mul_le_mul_left U hb,hh,Nat.mul_le_mul_right (distance l) ha]


end ZeroSpacing.Word


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

def shortLight (S : Finset ℕ) (m L : ℕ) :=
  ∀ {d : ℕ} {w : List ℕ}, Word d w → (∀ x ∈ w, x ∈ S) → distance w < m ∧ w.length+1 ≤ L

theorem max_once {L : ℕ} (h : Word c l) (hh : shortLight S m L)
    (hl : ∀ x ∈ l, x=R ∨ x ∈ S) (hr : m ≤ R) : l.count R ≤ 1 := by
  by_contra! hn
  obtain ⟨a,b,rfl,ha⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<l.count R))
  rw [List.count_append,List.count_eq_zero_of_not_mem ha,List.count_cons_self] at hn
  obtain ⟨u,w,rfl,hu⟩ := stride_first (List.count_pos_iff.mp (by omega : 0<b.count R))
  have hd := (hh h.split.2.next.split.1 (by
    intro x hx
    exact (hl x (by simp [hx])).resolve_left (by rintro rfl;contradiction))).1
  have hw := h.split.2
  have ht : Word (c+10*distance a) ((R::u)++R::w) := hw
  have hp := Nat.le_of_dvd (ht.split.1.positive (by simp))
    (twice_odd hw.first_odd hw.between ht.split.1.even_size)
  rw [distance_cons] at hp
  omega

theorem top_multiplicity (h : Word c l) (hr : R ∈ A) (hh : smallOffsets A m l)
    (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) (hb : ∀ x ∈ A, x ≤ R) (hm : 0 < m) :
    l.count R+1 ≤ 10*A.card^2*m := by
  have hc := card_pos.mpr (show A.Nonempty from ⟨R,hr⟩)
  have hv : 0<A.card^2 := by positivity
  have hq : m ≤ 2*A.card^2*m := Nat.le_mul_of_pos_left _ (by positivity)
  have hd := h.tight20 hm hh (fun x hx => ⟨ha x hx,hb x hx⟩) hq le_rfl
  have hp := hq.trans (ha R hr)
  have he := h.stride_count (s:=2) (by
    intro x hx
    have h2 : ¬2 ∣ x := fun hd => absurd ((h.letter_info hx).2.of_dvd_left hd) (by decide)
    omega) R
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*R by omega)
  have ht : R ≤ A.card^2*m*R := Nat.le_mul_of_pos_left _ (by positivity)
  rw [mul_add, mul_one,show 2*R*(10*A.card^2*m)=20*(A.card^2*m*R) by ring]
  rw [show 2*A.card^2*m*R=2*(A.card^2*m*R) by ring] at hd
  omega

theorem light_cut {B : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S ∨ x ∈ A.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B := by
  apply h.divide_at (S:=S ∪ A) (fun x hx => mem_union.mpr (hl x hx))
  intro d w hw hs
  apply hb hw
  intro x hx
  obtain ⟨hne,hy⟩ := mem_erase.mp (hs x hx)
  exact (mem_union.mp hy).imp_right fun h => mem_erase.mpr ⟨hne,h⟩

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem short_omit {L : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) : smallOffsets A m l := by
  intro u hu hv
  have hh : ∀ x ∈ u, x ∈ S := fun x hx => (hl _ (hu.subset hx)).resolve_right (hv _ hx)
  obtain ⟨a,b,rfl⟩ := hu
  exact (hs h.split.1.split.2 hh).1

theorem ladder_length {L n : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S ∨ x ∈ A)
    (hs : shortLight S m L) (hm : 0 < m)
    (hc : A.card=n+1) (ha : ∀ x ∈ A, 2*A.card^2*m ≤ x) :
    l.length+1 ≤ (10*A.card^2*m)^n*(2*L) := by
  induction n generalizing A c l with
  | zero =>
    obtain ⟨R,rfl⟩ := card_eq_one.mp hc
    have hr := ha R (mem_singleton_self _)
    rw [card_singleton] at hr
    have hh := h.max_once (R:=R) hs (by simpa [or_comm] using hl) (by omega)
    have ht := h.light_cut (R:=R) (B:=L) hl (by
      intro d u hw hu
      exact (hs hw (by simpa using hu)).2)
    rw [pow_zero,one_mul]
    exact ht.trans (Nat.mul_le_mul_right _ (by omega))
  | succ n ih =>
    have hn : A.Nonempty := card_pos.mp (by omega)
    let R := A.max' hn
    have hr : R ∈ A := max'_mem _ _
    have hh := h.top_multiplicity hr (h.short_omit hl hs) ha (fun x hx => le_max' _ _ hx) hm
    have hk := card_erase_add_one hr
    have hv := Nat.pow_le_pow_left (show (A.erase R).card ≤ A.card by omega) 2
    rw [pow_succ',mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_right _ hh)
    apply h.light_cut hl
    intro d u hw hu
    exact (ih hw hu (by omega) (fun x hx =>
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hv)).trans (ha _ (mem_erase.mp hx).2))).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv)) _))

theorem short_by_count {k H : ℕ} (hk : 0<k) (hh : 0<H)
    (hs : ∀ x ∈ S, x ≤ H)
    (hb : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S) → w.length ≤ k) :
    shortLight S (k*H) (k+1) := by
  intro d w hw hu
  have ht := hb hw hu
  refine ⟨?_,by omega⟩
  apply (gap_displacement (u:=w) (R:=H) (fun x hx => hs x (hu x hx))).trans_lt
  exact (Nat.mul_le_mul_right _ ht).trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hk)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem peel_grid {k H N : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : N < l.length+1)
    (ha : A ⊆ S) (hc : A.card=m+1)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) 
    (hu : (10*(m+1)^2*(k*H))^m*(2*(k+1)) ≤ N)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 2*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 2*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min hc
  have hs : shortLight (S \ A) (k*H) (k+1) := short_by_count hk hh hf hv
  have hl' : x ≤ 2*(m+1)^2*(k*H) := by
    by_contra! hn
    have ht := h.ladder_length (A:=A) (by
      intro y hy
      by_cases he : y ∈ A
      · exact .inr he
      exact .inl (mem_sdiff.mpr ⟨hl _ hy,he⟩)) hs (by positivity) hc
      (by rw [hc];exact fun y hy => hn.le.trans (hx' _ hy))
    rw [hc] at ht
    exact hd.not_ge (ht.trans hu)
  refine ⟨x,_,hx,hl',he,(erase_subset _ _).trans ha,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  by_cases he' : y=x
  · rwa [he']
  have hh' := hf y (mem_sdiff.mpr ⟨hy,fun hv => hn (mem_erase.mpr ⟨he',hv⟩)⟩)
  exact (hh'.trans (Nat.le_mul_of_pos_left _ hk)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem six_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hh : 8^6 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 36 ∧ B.card=5 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 36) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min (m:=5) hs
  have hv : x ≤ 36 := by
    by_contra! hn
    have hh' := h.edge_length hl (A:=S) (fun z hz => ⟨z,hz,dvd_refl _⟩) hx'
      (by rw [hs];omega) (fun z hz => (hf z hz).bot_lt)
    rw [hs] at hh'
    exact hh.not_ge hh'
  refine ⟨x,_,hx,hv,he,erase_subset _ _,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  rwa [show y=x from by_contra fun hne => hn (mem_erase.mpr ⟨hne,hy⟩)]

end ZeroSpacing.Word


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem six_product (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hd : 2^98 < l.length+1) :
    ∃ R ∈ S, (∏ i ∈ S.erase R, i) ≤ 2^106 := by
  obtain ⟨a,A₅,_,ha,c₅,s₅,f₅,p₅⟩ := h.six_floor hl hs hf ((by decide : 8^6 ≤ 2^98).trans_lt hd)
  obtain ⟨b,A₄,_,hb,c₄,s₄,f₄,p₄⟩ := h.peel_grid (m:=4) (k:=1) hl hd s₅ c₅
    f₅ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      have := hw.size _ hu
      rw [card_sdiff_of_subset s₅,hs,c₅] at this
      exact this.trans (by decide))
  change b ≤ 1800 at hb
  change ∀ z ∈ S \ A₄, z ≤ 1800 at f₄
  obtain ⟨x,A₃,_,hx,c₃,s₃,f₃,p₃⟩ := h.peel_grid (m:=3) (k:=3) hl hd s₄ c₄
    f₄ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      have := hw.size _ hu
      rw [card_sdiff_of_subset s₄,hs,c₄] at this
      exact this.trans (by decide))
  change x ≤ 172800 at hx
  change ∀ z ∈ S \ A₃, z ≤ 172800 at f₃
  obtain ⟨y,A₂,_,hy,c₂,s₂,f₂,p₂⟩ := h.peel_grid (m:=2) (k:=11) hl hd s₃ c₃
    f₃ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      exact hw.three_length hu (by rw [card_sdiff_of_subset s₃,hs,c₃])
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  change y ≤ 34214400 at hy
  change ∀ z ∈ S \ A₂, z ≤ 34214400 at f₂
  obtain ⟨z,A₁,_,hz,c₁,s₁,_,p₁⟩ := h.peel_grid (m:=1) (k:=708599) hl hd s₂ c₂
    f₂ (by decide) (by decide) (by decide) (by
      intro d w hw hu
      exact hw.four_length hu (by rw [card_sdiff_of_subset s₂,hs,c₂])
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  obtain ⟨R,rfl⟩ := card_eq_one.mp c₁
  have hr : R ∈ S := s₁ (by simp)
  refine ⟨R,hr,?_⟩
  have he := mul_prod_erase S (fun i => i) hr
  rw [p₅,p₄,p₃,p₂,p₁,prod_singleton] at he
  have hv : (∏ i ∈ S.erase R, i) = a*(b*(x*(y*z))) := by
    apply Nat.eq_of_mul_eq_mul_left (hf R hr).bot_lt
    exact he.trans (by ring)
  rw [hv]
  exact (Nat.mul_le_mul ha (Nat.mul_le_mul hb
    (Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)))).trans (by decide)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem five_parity (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) : l.length+1 ≤ (2^77+2)*708600 := by
  by_cases hh : 7^5 < l.length+1
  case neg => omega
  have hn : S.Nonempty := card_pos.mp (by omega)
  let R := S.max' hn
  have hr : R ∈ S := max'_mem _ _
  have hp := hf R hr
  have hd := h.five_shift hl hs hf hh hp.bot_lt (fun x hx => le_max' S x hx)
  have hc : l.count R ≤ 2^77+1 := by
    have he := h.stride_count (s:=2) (by
      intro x hx
      have h2 : ¬2 ∣ x := fun hd => absurd ((h.letter_info hx).2.of_dvd_left hd) (by decide)
      omega) R
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*R)
    omega
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ 708600 := by
    intro d u hu ha
    exact Nat.succ_le_succ (hu.four_length ha (by rw [card_erase_of_mem hr,hs])
      (fun x hx => hf _ (mem_erase.mp hx).2))
  exact (h.divide_at hl hb).trans (Nat.mul_le_mul_right _ (by omega))

theorem six_span (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hd : 2^98 < l.length+1) : distance l < 2^212 := by
  obtain ⟨R,hr,hp⟩ := h.six_product hl hs hf hd
  let M := ∏ i ∈ S.erase R, i
  have hm : 0 < M := prod_pos (fun i hi => (hf _ (mem_erase.mp hi).2).bot_lt)
  have hs' : (S.erase R).card=5 := by rw [card_erase_of_mem hr,hs]
  have hh : shortLight (S.erase R) M ((2^77+2)*708600) := by
    intro d u hw hu
    exact ⟨hw.under (fun i hi => dvd_prod_of_mem (fun i => i) (hu _ hi)) hm,
      hw.five_parity hu hs' (fun x hx => hf _ (mem_erase.mp hx).2)⟩
  have hv : R < M := by
    by_contra! hh'
    have hc := h.max_once (R:=R) hh (by
      intro x hx
      by_cases he : x=R
      · exact .inl he
      exact .inr (mem_erase.mpr ⟨he,hl x hx⟩)) hh'
    have := h.divide_at (R:=R) hl (B:=(2^77+2)*708600) (fun hw hu => (hh hw hu).2)
    omega
  have he := h.under (d:=∏ i ∈ S, i) (fun i hi => dvd_prod_of_mem (fun i => i) (hl i hi))
    (prod_pos fun i hi => (hf _ hi).bot_lt)
  rw [←mul_prod_erase _ (fun i => i) hr] at he
  exact he.trans_le ((Nat.mul_le_mul (hv.le.trans hp) hp).trans (by decide))
end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h
theorem word_total {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = K b t ∧
      distance l+a t+(t-(b+1))=X b ∧
      ∀ r ∈ l, ∃ i, b < i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.nil _, by simp [K],by simp [reset h.pos h.start],by simp⟩
  | succ t ht ih =>
    obtain ⟨l,hw,hl,hh,he⟩ := ih (by omega)
    have hs := h.advance ht hi
    have hg := h.pos_g ht hi
    have hj := jmono ht
    by_cases he' : 1 < g t
    · have hx : (X t).Coprime 10 := by
        rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,Word.link he' (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_,?_,?_,?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
      · rw [List.length_cons,hl,K,K,J.eq_2 t,if_pos he']; omega
      · rw [distance_cons];omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨t,ht,by omega,he',rfl⟩
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩
    · refine ⟨l,?_,?_,?_,?_⟩
      · rwa [show C (t+1)=C t by unfold C X; omega]
      · rw [hl,K,K,J.eq_2 t,if_neg he',add_zero]
      · omega
      · intro r hr
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩

theorem large_displacement (hc : ¬(X n).Prime) :
    ∃ l, Word (C n) l ∧ l.length=K b n ∧ (∀ x ∈ l, x ∈ sizes b n) ∧
      2^220 < distance l := by
  obtain ⟨l,hw,hl,hd,he⟩ := h.word_total h.lt le_rfl
  refine ⟨l,hw,hl,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hj,hg,rfl⟩ := he x hx
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩)
  have ht := h.time501 hc
  have hp : 2^222 ≤ X b := (Nat.pow_le_pow_right (by decide : 0<2) (h.log_lower hc)).trans
    (Nat.pow_log_le_self _ (by unfold X;omega))
  rw [h.stop] at hd
  unfold T at ht
  omega

theorem seven_sizes (hc : ¬(X n).Prime) : 7 ≤ (sizes b n).card := by
  have h6 := h.six_sizes hc
  by_contra! hh
  have he : (sizes b n).card=6 := by omega
  have hk := h.sizes_product hc
  rw [he] at hk
  obtain ⟨l,hw,hl,hv,hd⟩ := h.large_displacement hc
  have hm := hw.six_span hv he (by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem_events.mp hi).2) (by omega)
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem letters_cost (h : Word c l) : l.length ≤ distance l := by
  induction l generalizing c with
  | nil => simp
  | cons r l ih =>
    rw [List.length_cons,distance_cons]
    have := h.first
    have := ih h.next
    omega

theorem low_mod {M : ℕ} (hm : 0 < M) : shortLight M.divisors M M := by
  intro d w hw ha
  have ht := hw.under (d:=M) (fun r hr => (Nat.mem_divisors.mp (ha _ hr)).1) hm
  exact ⟨ht,hw.letters_cost.trans_lt ht⟩

theorem small_twice (n : ℕ) : 2*(n+1) ≤ 2^(n+1) := by
  rw [pow_succ',Nat.mul_le_mul_left_iff (by decide)]
  exact Nat.lt_two_pow_self

theorem modulus_length {M Q j : ℕ} (h : Word c l)
    (hl : ∀ x ∈ l, x ∣ M ∨ x ∈ S)
    (hs : S.card=j+1) (hm : 0 < M)
    (ha : ∀ x ∈ S, 2*S.card^2*M ≤ x)
    (hu : 10*S.card^2*M ≤ Q) :
    (l.length+1)^2 ≤ Q^(2^(j+1)) := by
  have hh := h.ladder_length (S:=M.divisors) (by
    intro x hx
    exact (hl _ hx).imp_left fun hd => Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩)
    (low_mod hm) hm hs ha
  have hv : 2*M ≤ 10*S.card^2*M := by
    apply Nat.mul_le_mul_right
    rw [hs]
    have : 1 ≤ (j+1)^2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have he : l.length+1 ≤ Q^(j+1) := by
    rw [pow_succ]
    exact hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (hv.trans hu))
  apply (Nat.pow_le_pow_left he 2).trans
  rw [←pow_mul,mul_comm (j+1)]
  exact Nat.pow_le_pow_right (by omega) (small_twice j)


theorem modulus_dichotomy {M Q j : ℕ} (h : Word c l)
    (hl : ∀ x ∈ l, x ∣ M ∨ x ∈ S)
    (hs : S.card=j) (hm : 0 < M) (hf : ∀ x ∈ S, 0<x)
    (hu : 10*S.card^2*M ≤ Q) (hq : M ≤ Q) :
    (l.length+1)^2 ≤ Q^(2^j) ∨ distance l < Q^(2^j) := by
  induction j generalizing S M Q with
  | zero =>
    rw [card_eq_zero.mp hs] at hl
    exact Or.inr (by simpa using (h.under (d:=M) (by simpa using hl) hm).trans_le hq)
  | succ j ih =>
    by_cases ha : ∀ x ∈ S, 2*S.card^2*M ≤ x
    · exact Or.inl (h.modulus_length hl hs hm ha hu)
    push Not at ha
    obtain ⟨x,hx,hlt⟩ := ha
    have he : (S.erase x).card=j := by rw [card_erase_of_mem hx,hs];omega
    have hv : ∀ y ∈ l, y ∣ M*x ∨ y ∈ S.erase x := by
      intro y hy
      rcases hl y hy with hd|hs'
      · exact .inl (dvd_mul_of_dvd_left hd _)
      by_cases hh : y=x
      · subst y;exact .inl (dvd_mul_left x M)
      exact .inr (mem_erase.mpr ⟨hh,hs'⟩)
    have ht : x ≤ Q := hlt.le.trans ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by decide : 2 ≤ 10))).trans hu)
    have hw : 10*(S.erase x).card^2*(M*x) ≤ Q^2 := by
      rw [←mul_assoc,sq Q]
      exact Nat.mul_le_mul ((Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))).trans hu) ht
    rw [pow_succ' 2 j,pow_mul Q]
    exact ih hv he (Nat.mul_pos hm (hf x hx)) (fun z hz => hf _ (mem_erase.mp hz).2) hw
      (by rw [sq];exact Nat.mul_le_mul hq ht)

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

def boundedPart (S A : Finset ℕ) (n H P : ℕ) : Prop :=
  A ⊆ S ∧ A.card=n ∧ (∀ x ∈ S \ A, x ≤ H) ∧
     (∏ i ∈ S, i) ≤ P*(∏ i ∈ A, i)

theorem start_part (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hf : ∀ x ∈ S, 1<x) (hc : S.card=n+1) (ha : S.card*S.card ≤ U)
    (hd : (S.card+2)^S.card < l.length+1) :
    ∃ B, boundedPart S B n U U := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min hc
  have hv : x ≤ U := by
    by_contra! hn
    have hh := h.edge_length hl (A:=S) (fun z hz => ⟨z,hz,dvd_refl _⟩) hx'
      (by omega) (fun z hz => (hf z hz).bot_lt)
    exact hd.not_ge hh
  refine ⟨S.erase x,erase_subset _ _,he,?_,?_⟩
  · intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    rwa [show y=x from by_contra fun hne => hn (mem_erase.mpr ⟨hne,hy⟩)]
  rw [←mul_prod_erase _ (fun i => i) hx]
  exact Nat.mul_le_mul_right _ hv

theorem grow_part (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hd : N < l.length+1)
    (hb : boundedPart S A (m+1) H P) (hk : 0<k) (hh : 0<H)
    (hn : J^(m+1) ≤ N) (hu : 10*S.card^2*(k*H) ≤ J) (hj : 2*(k+1) ≤ J)
    (hy : 2*S.card^2*(k*H) ≤ Y)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ B, boundedPart S B m Y (P*Y) := by
  obtain ⟨ha,hc,hf,hp⟩ := hb
  have hle : m+1 ≤ S.card := hc.ge.trans (card_le_card ha)
  have hle' : 2*(m+1)^2*(k*H) ≤ Y :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))).trans hy
  obtain ⟨x,B,_,hx,hB,hB',hf',he⟩ := h.peel_grid hl hd ha hc hf hk hh (by
    apply le_trans _ hn
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))).trans hu) m) hj) hv
  refine ⟨B,hB',hB,fun y hy => (hf' y hy).trans hle',hp.trans ?_⟩
  rw [he,mul_assoc P]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hx.trans hle'))

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

def guardScale (U : ℕ) := 2^9*U^4
def wideScale (U : ℕ) := (guardScale U)^2
def spanLimit (U n : ℕ) := (wideScale U)^(2^n)

theorem plus_two_pow (hn : 2 ≤ n) : n+2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ];omega

theorem guard_high (hu : 98 ≤ U) : 2^24 ≤ guardScale U :=
  (by decide : 2^24 ≤ 2^9*98^4).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 4))

theorem wide_high (hu : 98 ≤ U) : 2^48 ≤ wideScale U :=
  (by decide : 2^48 ≤ (2^24)^2).trans (Nat.pow_le_pow_left (guard_high hu) 2)

theorem guard_below (hu : 98 ≤ U) (hn : 2 ≤ n) (hm : m ≤ n+5) :
    (guardScale U)^m ≤ spanLimit U n := by
  have := plus_two_pow hn
  have := guard_high hu
  rw [spanLimit,wideScale,←pow_mul]
  apply Nat.pow_le_pow_right <;> omega

theorem wide_below (hu : 98 ≤ U) (hn : 2 ≤ n) (hm : m ≤ n+2) :
    (wideScale U)^m ≤ spanLimit U n := by
  have := wide_high hu
  exact Nat.pow_le_pow_right (by omega) (hm.trans (plus_two_pow hn))

theorem guard_one (hu : 98 ≤ U) : 5*U*(1*U) ≤ guardScale U := by
  have hh := Nat.pow_le_pow_right (show 0<U by omega) (by decide : 2 ≤ 4)
  unfold guardScale
  linarith only [hh,Nat.zero_le (U^2)]

theorem guard_two (hu : 98 ≤ U) : 5*U*(3*U^2) ≤ guardScale U := by
  have hh := Nat.pow_le_pow_right (show 0<U by omega) (by decide : 3 ≤ 4)
  unfold guardScale
  linarith only [hh,Nat.zero_le (U^3)]

theorem wide_three (hu : 98 ≤ U) : 5*U*(11*(3*U^3)) ≤ wideScale U := by
  have hh := Nat.pow_le_pow_right (show 0<U by omega) (by decide : 4 ≤ 8)
  unfold wideScale guardScale
  linarith only [hh,Nat.zero_le (U^4)]

theorem wide_four (hu : 98 ≤ U) : 5*U*(708599*(33*U^4)) ≤ wideScale U := by
  have hh := Nat.mul_le_mul_left (U^5) (Nat.pow_le_pow_left hu 3)
  unfold wideScale guardScale
  linarith only [hh,Nat.zero_le (U^5)]

theorem stock_scale (U : ℕ) :
    5*U*(U * U^2 * (3*U^3) * (33*U^4) * (708599*33*U^5)) ≤ (wideScale U)^2 := by
  unfold wideScale guardScale
  linarith only [Nat.zero_le (U^16)]

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

theorem scale_lower (hs : 7 ≤ S.card) (he : 2*S.card^2=U) : 98 ≤ U :=
  (by decide : 98 ≤ 2*7^2).trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 2)).trans he.le)

set_option maxHeartbeats 600000 in
theorem five_part (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=n+5)
    (hf : ∀ x ∈ S, 1<x) (hn : 2 ≤ n) (he : 2*S.card^2=U)
    (hd : spanLimit U n < l.length+1) :
    ∃ A, boundedPart S A n (708599*33*U^5)
      (U * U^2 * (3*U^3) * (33*U^4) * (708599*33*U^5)) := by
  have hu := scale_lower (S:=S) (by omega) he
  have hg := guard_high hu
  have hw := wide_high hu
  have ha : 10*S.card^2=5*U := by omega
  have hv : S.card*S.card ≤ U := by rw [sq] at he;omega
  have hc : S.card+2 ≤ guardScale U := by
    have hv' := (Nat.le_mul_of_pos_right _ (by omega : 0 < S.card)).trans hv
    have := guard_one hu
    have := Nat.le_mul_of_pos_right (5*U) (by omega : 0 < 1*U)
    omega
  obtain ⟨A₁,h₁⟩ := h.start_part (n:=n+4) hl hf (by omega) hv
    (((Nat.pow_le_pow_left hc _).trans (guard_below hu hn hs.le)).trans_lt hd)
  obtain ⟨A₂,h₂⟩ := h.grow_part (m:=n+3) (k:=1) (Y:=U^2) hl hd h₁ (by decide) (by omega)
    (guard_below hu hn (by omega)) (by rw [ha];exact guard_one hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset h₁.1,h₁.2.1,hs,show n+5-(n+4)=1 by omega] at this
      exact this.trans (by decide))
  obtain ⟨A₃,h₃⟩ := h.grow_part (m:=n+2) (k:=3) (Y:=3*U^3) hl hd h₂ (by decide) (by positivity)
    (guard_below hu hn (by omega)) (by rw [ha];exact guard_two hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      have := hw.size _ ha
      rw [card_sdiff_of_subset h₂.1,h₂.2.1,hs,show n+5-(n+3)=2 by omega] at this
      exact this.trans (by decide))
  obtain ⟨A₄,h₄⟩ := h.grow_part (m:=n+1) (k:=11) (Y:=33*U^4) hl hd h₃ (by decide) (by positivity)
    (wide_below hu hn (by omega)) (by rw [ha];exact wide_three hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      exact hw.three_length ha (by rw [card_sdiff_of_subset h₃.1,h₃.2.1,hs];omega)
        (fun i hi => hf _ (mem_sdiff.mp hi).1))
  exact h.grow_part (m:=n) (k:=708599) hl hd h₄ (by decide) (by positivity)
    (wide_below hu hn (by omega)) (by rw [ha];exact wide_four hu) (by omega)
    (by rw [he];exact le_of_eq (by ring)) (by
      intro d w hw ha
      exact hw.four_length ha (by rw [card_sdiff_of_subset h₄.1,h₄.2.1,hs];omega)
        (fun i hi => hf _ (mem_sdiff.mp hi).1))

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

theorem boundedPart.product (h : boundedPart S A n H P) (hf : ∀ x ∈ S, 1<x) :
    (∏ i ∈ S \ A, i) ≤ P := by
  have hh := h.2.2.2
  rw [←prod_sdiff h.1] at hh
  exact Nat.le_of_mul_le_mul_right hh
    (prod_pos (fun x hx => (hf _ (h.1 hx)).bot_lt))

theorem span_dichotomy (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=n+5)
    (hf : ∀ x ∈ S, 1<x) (hn : 2 ≤ n) (he : 2*S.card^2=U) :
    l.length+1 ≤ spanLimit U n ∨ distance l < (spanLimit U n)^2 := by
  by_cases hd : l.length+1 ≤ spanLimit U n
  · exact .inl hd
  obtain ⟨A,hb⟩ := h.five_part hl hs hf hn he (not_le.mp hd)
  let M := ∏ i ∈ S \ A, i
  have hh : ∀ x ∈ l, x ∣ M ∨ x ∈ A := by
    intro x hx
    by_cases h' : x ∈ A
    · exact .inr h'
    exact .inl (dvd_prod_of_mem (fun i => i) (mem_sdiff.mpr ⟨hl _ hx,h'⟩))
  have hm : 0<M := prod_pos (fun i hi => (hf _ (mem_sdiff.mp hi).1).bot_lt)
  have hu := scale_lower (S:=S) (by omega) he
  have hv : 5*U*M ≤ (wideScale U)^2 :=
    (Nat.mul_le_mul_left _ (hb.product hf)).trans (stock_scale _)
  have ha : 10*A.card^2 ≤ 5*U := by
    have := Nat.pow_le_pow_left (card_le_card hb.1) 2
    omega
  have hw := h.modulus_dichotomy hh hb.2.1 hm (fun x hx => (hf x (hb.1 hx)).bot_lt)
    ((Nat.mul_le_mul_right _ ha).trans hv) ((Nat.le_mul_of_pos_left _ (by omega)).trans hv)
  rw [←pow_mul,mul_comm 2,pow_mul] at hw
  rcases hw with ht | ht
  · rw [sq,sq] at ht
    exact False.elim ((Nat.mul_lt_mul_of_lt_of_lt (not_le.mp hd) (not_le.mp hd)).not_ge ht)
  exact .inr ht

end ZeroSpacing.Word

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def sizeCeiling (s : ℕ) := 1728*4^s*(Word.spanLimit (2*s^2) (s-5))^2
namespace Cycle
variable (h : Cycle b n)
include h

theorem square_clock (hc : ¬(X n).Prime) :
    X b ≤ 1728*4^(sizes b n).card*(K b n+1)^2 := by
  have hb : B b*B b ≤ 12*X b := by
    have hv : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  have hh := Nat.mul_le_mul (h.size_bound hc) (h.size_bound hc)
  rw [mul_mul_mul_comm _ (B b)] at hh
  apply Nat.le_of_mul_le_mul_right _ (show 0<X b by unfold X;omega)
  apply (hh.trans (Nat.mul_le_mul_left _ hb)).trans
  rw [show 4=2^2 by decide,pow_right_comm]
  exact le_of_eq (by ring)

theorem size_ceiling (hc : ¬(X n).Prime) : X b ≤ sizeCeiling (sizes b n).card := by
  obtain ⟨l,hw,hl,hd,he⟩ := h.word_total h.lt le_rfl
  have h7 := h.seven_sizes hc
  have hv : ∀ x ∈ l, x ∈ sizes b n := by
    intro x hx
    obtain ⟨i,hi,hj,hg,rfl⟩ := he x hx
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩)
  have hf : ∀ x ∈ sizes b n, 1<x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_events.mp hi).2
  have ht := hw.span_dichotomy (n:=(sizes b n).card-5) hv (by omega) hf (by omega) rfl
  unfold sizeCeiling
  rcases ht with ht|ht
  · rw [hl] at ht
    exact (h.square_clock hc).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2))
  have hh := h.time501 hc
  rw [h.stop] at hd
  unfold T at hh
  exact le_trans (by omega : X b ≤ 3*(Word.spanLimit (2*(sizes b n).card^2)
    ((sizes b n).card-5))^2) (Nat.mul_le_mul_right _
      ((by decide : 3 ≤ 1728).trans (Nat.le_mul_of_pos_right _ (by positivity))))

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {N x : ℕ} {E : Finset ℕ}

theorem Fine.eligible.high (he : Fine.eligible E b x i) (hx : x ≤ 62) :
    1001*X b < 7000*g i := by
  have hh : 20^62*(21^23*X b) ≤ 21^62*(20^23*g i) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hx
    rw [hd,pow_add,pow_add,mul_right_comm (20^x),mul_right_comm (21^x)]
    exact Nat.mul_le_mul he.2 (Nat.pow_le_pow_left (by decide) _)
  have hg := g_positive i
  have hp : 1001*(21^62*20^23) < 7000*(20^62*21^23) := by decide +kernel
  have := Nat.mul_lt_mul_of_pos_right hp hg
  rw [←mul_assoc,←mul_assoc] at hh
  omega

namespace Cycle
variable (h : Cycle b n)
include h

theorem third_unique (hi : b < i) (hj : j < n) (hij : i < j)
    (hd : denom i=3) (he : denom j=3) : False := by
  have hx := (h.size hi (hij.trans hj).le).1
  have hm : postNum i ≤ 1 := by
    by_contra! hp
    have hh := Nat.mul_le_mul_right (g i) (show 3 ≤ postNum i+1 by omega)
    rw [←h.pre_eq hi (hij.trans hj),←hd,←denom_eq] at hh
    omega
  have hg := (h.gap_equations hi.le hij hj).1
  rw [detGap,hd,he] at hg
  omega

theorem third_forced (hi : i ∈ bucket E (b+1) n) (hx : x ≤ 62)
    (he : Fine.eligible E b x i) (hh : 1000*expense E b n ≤ X b) :
    denom i=3 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_bucket.mp hi
  have hv := (h.size hl hr.le).1
  have hg := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hl hr))
  change g i ≤ a i at hg
  have h₁ : denom i ≠ 1 := by
    have ha := denom_eq i
    intro hu;rw [hu,one_mul] at ha;omega
  have h₅ : denom i ≠ 5 := by intro hd;have := denom_clean i;rw [hd] at this;exact absurd this (by decide)
  by_contra hn
  have hd : 7 ≤ denom i := by have := denom_mod_two i;omega
  have hq := Nat.mul_le_mul_right (g i) hd
  rw [←denom_eq] at hq
  have ht : X i ≤ X b + expense E b n := by unfold X expense;omega
  have := he.high hx
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Plateau
open ZeroSpacing.Profile (scale price scale_pos scale_next price_drop price_anti
  deposit dues deposit_step deposit_end rank_sum eligible_scaled label_exists substantial)
def cap (t : ℕ) : ℚ := t/744 - 1/23 + 1/(t:ℚ)
def ceiling (t : ℕ) : ℚ :=
  scale t * (((t:ℚ)^2+20*(t+21))/744 - t/23 +
    1 - 40/66 + 20*(t+20)/66^2)

theorem cap_pos {t : ℕ} (ht : 46 ≤ t) : 0 ≤ cap t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have : (0:ℚ) ≤ 1/(t:ℚ) := by positivity
  unfold cap;linarith


theorem ceiling_at_cut : ceiling 63 + (Profile.price 46-Profile.price 63)/46 < 98/100 := by
  norm_num [Profile.price,ceiling,scale]
set_option maxHeartbeats 500000 in
theorem ceiling_next {t : ℕ} (ht : 46 ≤ t) :
    (Profile.price t - Profile.price (t+1))*cap t + ceiling (t+1) ≤ ceiling t := by
  have hh : 0 < (t:ℚ) := by exact_mod_cast (by omega : 0 < t)
  rw [price_drop ht,ceiling,ceiling,cap,scale_next (by omega),Nat.cast_add,Nat.cast_one]
  apply sub_nonneg.mp
  have hv := scale_pos t
  convert (show 0 ≤ scale t * 20 * ((t:ℚ)-66)^2/(21*66^2*t) by positivity) using 1
  field_simp
  ring

theorem ceiling_end {t : ℕ} (ht : 46 ≤ t) : Profile.price t * cap t ≤ ceiling t := by
  have hh : (46:ℚ) ≤ t := by exact_mod_cast ht
  have hv : 0 < (t:ℚ) := by linarith
  rw [Profile.price,cap,ceiling,mul_comm (t : ℚ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (scale_pos t).le
  rw [mul_add,mul_one_div_cancel hv.ne']
  linarith

variable {S : Finset ℕ} {x : ℕ → ℕ} {H t : ℕ}
theorem deposit_le (hu : ∀ i ∈ S, x i ≤ H)
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t)
    (hl : 46 ≤ t) (ht : t ≤ H) : deposit S x t ≤ ceiling t := by
  induction ht using Nat.decreasingInduction with
  | self =>
    rw [deposit_end hu]
    exact (mul_le_mul_of_nonneg_left (hb H hl le_rfl)
      (mul_nonneg (by positivity) (scale_pos H).le)).trans (ceiling_end hl)
  | of_succ t ht ih =>
    have hh := mul_le_mul_of_nonneg_left (hb t hl ht.le) (sub_nonneg.mpr (price_anti hl))
    linarith only [hh,deposit_step S x t,ceiling_next hl,ih (by omega)]



theorem below_cut (he : ∀ t, 46 ≤ t → t < 63 → dues S x t ≤ 1/46)
    (hl : 46 ≤ t) (ht : t ≤ 63) :
    deposit S x t ≤ deposit S x 63 + (Profile.price t - Profile.price 63)/46 := by
  induction ht using Nat.decreasingInduction with
  | self => simp
  | of_succ t ht ih =>
    have hh := mul_le_mul_of_nonneg_left (he t hl ht) (sub_nonneg.mpr (price_anti hl))
    linarith only [hh,deposit_step S x t,ih (by omega)]
theorem scaled_sum {P : ℕ} (hp : 0 < P) (ht : 63 ≤ H)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ H)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ P * scale (x i))
    (hb : ∀ t, 46 ≤ t → t ≤ H → dues S x t ≤ cap t)
    (he : ∀ t, 46 ≤ t → t < 63 → dues S x t ≤ 1/46) :
    100 * (∑ i ∈ S, g i) < 98 * P := by
  have hx : ∑ i ∈ S, (g i : ℚ) ≤ (P:ℚ)*deposit S x 46 := by
    rw [deposit,mul_sum]
    apply sum_le_sum
    intro i hi
    rw [max_eq_right (hl i hi),Profile.price,mul_comm (x i:ℚ),mul_assoc (scale _)]
    have hv : 0 < (x i:ℚ) := by exact_mod_cast (show 0 < x i by have := hl i hi;omega)
    rw [mul_one_div_cancel hv.ne',mul_one]
    exact hg i hi
  have hh : deposit S x 46 < 98/100 := by
    have hu' := deposit_le hu hb (by decide : 46 ≤ 63) ht
    exact (below_cut he (le_refl 46) (by decide)).trans_lt
      (lt_of_le_of_lt (add_le_add_left hu' _) ceiling_at_cut)
  have hv := hx.trans_lt (mul_lt_mul_of_pos_left hh (by exact_mod_cast hp))
  exact_mod_cast (show (100:ℚ)*(∑ i ∈ S,(g i:ℚ)) < 98*P by linarith)


end ZeroSpacing.Plateau

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Plateau
open ZeroSpacing.Profile (scale price scale_pos scale_next price_drop price_anti
  deposit dues deposit_step deposit_end rank_sum eligible_scaled label_exists substantial)
variable {t : ℕ}
theorem rank_dues {S : Finset ℕ} (rank x : ℕ → ℕ) (ht : 46 ≤ t)
    {K : ℕ} (hk : 0 < K)
    (hx : ∀ i ∈ S, 46 ≤ x i)
    (hu : ∀ i ∈ S, rank i ≤ K)
    (hf : ∀ i ∈ S, 744*K ≤ rank i * 23 * x i)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i < j → rank i ≤ rank j ∧
      744*K ≤ (rank j - rank i)*x i*x j) : dues S x t ≤ cap t := by
  let F := S.filter (fun i => x i ≤ t)
  have hF : F ⊆ S := filter_subset _ _
  rw [dues]
  rcases F.eq_empty_or_nonempty with he|hn
  · rw [show S.filter (fun i => x i ≤ t) = ∅ from he,sum_empty]
    exact cap_pos ht
  obtain ⟨j,hj,hv⟩ := rank_sum rank x ht hn
    (fun i hi => ⟨hx i (hF hi),(mem_filter.mp hi).2⟩)
    (fun i hi => hf i (hF hi))
    (fun i hi j hj => hp i (hF hi) j (hF hj))
  have hh := hv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu j (hF hj) :
    (rank j:ℚ) ≤ K) (by positivity))
  push_cast at hh
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < K by exact_mod_cast hk)
  unfold cap
  change (K:ℚ) * (∑ i ∈ F, 1/(x i:ℚ)) ≤ _
  linarith only [hh]

structure Sparse (E : Finset ℕ) (b n N : ℕ) : Prop where
  cost : 2 * 21^N * expense E b n ≤ 20^N * X b
  long : 1200 ≤ N
  few : 3875 * E.card ≤ N^2

theorem rank_arith {N x y k K : ℕ} (hx : x ≤ N/5) (hy : y ≤ N/5)
    (hk : 3875*K ≤ N^2) (hd : N^2 ≤ (x+y)^2+5*k*x*y) :
    744*K ≤ (k+1)*x*y := by
  have hh : 25*(x+y)^2 ≤ N^2 + 125*x*y := by
    rcases le_total x y with he|he
    · have hv := Nat.pow_le_pow_left (by omega : 5*y ≤ N) 2
      nlinarith only [hv,Nat.mul_le_mul_left x he,Nat.zero_le (x*y)]
    · have hv := Nat.pow_le_pow_left (by omega : 5*x ≤ N) 2
      nlinarith only [hv,Nat.mul_le_mul_right y he,Nat.zero_le (x*y)]
  linarith only [hd,hk,hh,Nat.zero_le K]

variable {b n N : ℕ} {E : Finset ℕ} (h : Cycle b n) (w : Sparse E b n N)
include h w

theorem rank_initial {i x : ℕ} (hi : i ∈ bucket E (b+1) n) (hl : 46 ≤ x)
    (hu : x ≤ N/5) (he : Fine.eligible E b x i) :
    744 * E.card ≤ ignored E (i+1) * 23 * x := by
  obtain ⟨⟨hb,hn⟩,hf⟩ := mem_bucket.mp hi
  have ht := w.long
  have hs := h.fine_inner_square w.cost (by omega) le_rfl (by omega)
    le_rfl (show b < i from hb) hn (Or.inl rfl) he
  have hh := rank_arith (by omega) hu w.few hs
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  rw [next_ignored,if_pos hf,betweenCount]
  omega


theorem rank_pair {i j x y : ℕ} (hi : i ∈ bucket E (b+1) n) (hj : j ∈ bucket E (b+1) n)
    (hij : i < j) (hx : 46 ≤ x) (hy : 46 ≤ y) (hu : x ≤ N/5) (hv : y ≤ N/5)
    (he : Fine.eligible E b x i) (hf : Fine.eligible E b y j) :
    744 * E.card ≤ (ignored E (j+1) - ignored E (i+1)) * x * y := by
  obtain ⟨⟨hb,_⟩,_⟩ := mem_bucket.mp hi
  obtain ⟨⟨_,hn⟩,hj'⟩ := mem_bucket.mp hj
  have ht := w.long
  have hs := h.fine_inner_square w.cost (by omega) (by omega) (by omega)
    (by omega) hij hn (Or.inr he) hf
  have hh := rank_arith hu hv w.few hs
  apply hh.trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have := mono_ignored E (show i+1 ≤ j from hij)
  rw [next_ignored E j,if_pos hj',betweenCount];omega


theorem few_early {S : Finset ℕ} {x : ℕ → ℕ} (hs : S ⊆ bucket E (b+1) n)
    (hl : ∀ i ∈ S, 46 ≤ x i) (he : ∀ i ∈ S, Fine.eligible E b (x i) i)
    (t : ℕ) (_ht : 46 ≤ t) (hu : t < 63) : dues S x t ≤ 1/46 := by
  let F := S.filter (fun i => x i ≤ t)
  have hh := Fine.ratio_small w.cost (by have := w.long;omega)
  have hp (i) (hi : i ∈ F) : b < i ∧ i < n ∧ denom i=3 := by
    obtain ⟨ha,hx⟩ := mem_filter.mp hi
    have hv := (mem_bucket.mp (hs ha)).1
    exact ⟨hv.1,hv.2,h.third_forced (hs ha) (by omega : x i ≤ 62) (he _ ha) hh⟩
  have hc : F.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hi',hd⟩ := hp i hi
    obtain ⟨hj,hj',hd'⟩ := hp j hj
    rcases lt_trichotomy i j with hu|hu|hu
    · exact (h.third_unique hi hj' hu hd hd').elim
    · exact hu
    exact (h.third_unique hj hi' hu hd' hd).elim
  change (∑ i ∈ F, 1/(x i:ℚ)) ≤ _
  apply le_trans (b:=∑ _i ∈ F, (1:ℚ)/46)
  · apply sum_le_sum
    intro i hi
    have he' : (46:ℚ) ≤ x i := by exact_mod_cast hl i (mem_filter.mp hi).1
    exact one_div_le_one_div_of_le (by norm_num) he'
  rw [sum_const,nsmul_eq_mul]
  have : (F.card:ℚ) ≤ 1 := by exact_mod_cast hc
  linarith
theorem core_bound {S : Finset ℕ} {x : ℕ → ℕ} (hs : S ⊆ bucket E (b+1) n)
    (hl : ∀ i ∈ S, 46 ≤ x i) (hu : ∀ i ∈ S, x i ≤ N/5)
    (he : ∀ i ∈ S, Fine.eligible E b (x i) i)
    (hg : ∀ i ∈ S, (g i : ℚ) ≤ X b * scale (x i)) :
    100 * (∑ i ∈ S, g i) < 98 * X b := by
  have hb : 0 < X b := by unfold X;omega
  have := w.long
  rcases S.eq_empty_or_nonempty with hn|hn
  · rw [hn,sum_empty];omega
  apply scaled_sum hb (by omega : 63 ≤ N/5) hl hu hg ?_ (few_early h w hs hl he)
  intro t ht _
  have hk : 0 < E.card := by
    obtain ⟨i,hi⟩ := hn
    exact card_pos.mpr ⟨i,(mem_bucket.mp (hs hi)).2⟩
  exact rank_dues (fun i => ignored E (i+1)) x ht hk hl
    (fun _ _ => card_filter_le _ _)
    (fun i hi => rank_initial h w (hs hi) (hl i hi) (hu i hi) (he i hi))
    (fun i hi j hj hij => ⟨mono_ignored E (by omega),
      rank_pair h w (hs hi) (hs hj) hij (hl i hi) (hl j hj) (hu i hi) (hu j hj)
        (he i hi) (he j hj)⟩)


end ZeroSpacing.Plateau

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Plateau
open ZeroSpacing.Profile (scale price scale_pos scale_next price_drop price_anti
  deposit dues deposit_step deposit_end rank_sum eligible_scaled label_exists substantial)
variable {b n N i : ℕ} {E : Finset ℕ}

theorem low_label (h : Cycle b n) (w : Sparse E b n N) (hi : i ∈ bucket E (b+1) n) :
    (g i:ℚ) ≤ X b * scale 46 := by
  obtain ⟨⟨hl,hr⟩,_⟩ := mem_bucket.mp hi
  have hv := (h.size hl hr.le).1
  have hh := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hl hr))
  change g i ≤ a i at hh
  have h₁ : denom i ≠ 1 := by
    have he := denom_eq i
    intro hu;rw [hu,one_mul] at he;omega
  have h₃ : 3 ≤ denom i := by have := denom_mod_two i;omega
  have hq := Nat.mul_le_mul_right (g i) h₃
  rw [←denom_eq] at hq
  have ht : X i ≤ X b + expense E b n := by unfold X expense;omega
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  have hx : 3000 * g i ≤ 1001 * X b := by omega
  have hz : (3000:ℚ) * g i ≤ 1001 * X b := by exact_mod_cast hx
  have hy : (1001:ℚ)/3000 ≤ scale 46 := by norm_num [scale]
  linarith only [hz,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℚ) (X b))]


theorem large_sum (h : Cycle b n) (w : Sparse E b n N) :
    100 * (∑ i ∈ bucket E (b+1) n with substantial b N i, g i) < 98 * X b := by
  let S := (bucket E (b+1) n).filter (substantial b N)
  have hp : ∀ i ∈ S, ∃ x, 46 ≤ x ∧ x ≤ N/5 ∧ Fine.eligible E b x i ∧
      (g i:ℚ) ≤ X b * scale x := by
    intro i hi
    obtain ⟨he,hg⟩ := mem_filter.mp hi
    exact label_exists (mem_bucket.mp he).2 (low_label h w he) (by have := w.long;omega) hg
  choose! x hx using hp
  exact core_bound h w (S:=S) (x:=x) (filter_subset _ _)
    (fun i hi => (hx i hi).1)
    (fun i hi => (hx i hi).2.1)
    (fun i hi => (hx i hi).2.2.1)
    (fun i hi => (hx i hi).2.2.2)

theorem tail_step {H : ℕ} (h : 240 ≤ H) :
    2500 * ((H:ℚ)+2)^2 * scale (H+2) ≤ 2500 * ((H:ℚ)+1)^2 * scale (H+1) := by
  have hp : (240:ℚ) ≤ H := by exact_mod_cast h
  have hh : 20*((H:ℚ)+2)^2 ≤ 21*((H:ℚ)+1)^2 := by nlinarith
  rw [scale_next (by omega : 24 ≤ H+1)]
  linarith only [mul_le_mul_of_nonneg_right hh (scale_pos (H+1)).le]

theorem tail_scale {H : ℕ} (hh : 240 ≤ H) :
    2500 * ((H:ℚ)+1)^2 * scale (H+1) < 3875 := by
  induction H,hh using Nat.le_induction with
  | base => norm_num [scale]
  | succ H ht ih =>
    rw [Nat.cast_succ,add_assoc,show (1:ℚ)+1=2 by norm_num]
    exact (tail_step ht).trans_lt ih

variable (w : Sparse E b n N)
include w

theorem tail_card :
    100 * (E.card:ℚ) * scale (N/5+1) < 1 := by
  have hs : 3875 * E.card ≤ 25 * (N/5+1)^2 := by
    apply w.few.trans
    have := Nat.pow_le_pow_left (by omega : N ≤ 5*(N/5+1)) 2
    rw [mul_pow] at this
    exact this
  have he : 3875 * (E.card:ℚ) ≤ 25 * ((↑(N/5):ℚ)+1)^2 := by exact_mod_cast hs
  have hh := tail_scale (by have := w.long;omega : 240 ≤ N/5)
  linarith only [hh,mul_le_mul_of_nonneg_right he (scale_pos (N/5+1)).le]


theorem small_sum :
    100 * (∑ i ∈ bucket E (b+1) n with ¬substantial b N i, g i) < X b := by
  let F := (bucket E (b+1) n).filter fun i => ¬substantial b N i
  have hf : F ⊆ E := fun i hi => (mem_bucket.mp (mem_filter.mp hi).1).2
  have hg : ∑ i ∈ F, (g i:ℚ) ≤ (E.card:ℚ) * (X b * scale (N/5+1)) := by
    calc
      _ ≤ ∑ _i ∈ F, (X b:ℚ) * scale (N/5+1) :=
        sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ = (F.card:ℚ) * (X b * scale (N/5+1)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hf)
        (mul_nonneg (by positivity) (scale_pos _).le)
  have hp : 0 < (X b:ℚ) := by unfold X;positivity
  have hx := mul_lt_mul_of_pos_left (tail_card w) hp
  have hh : 100 * (∑ i ∈ F, (g i:ℚ)) < X b := by linarith only [hg,hx]
  exact_mod_cast hh

theorem impossible (h : Cycle b n) : False := by
  have hh := large_sum h w
  have hu := small_sum w
  have hx := h.bucket_total E
  have hd := Fine.ratio_small w.cost (by have := w.long;omega)
  rw [←sum_filter_add_sum_filter_not _ (substantial b N) g] at hx
  omega


end ZeroSpacing.Plateau


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle
theorem weighted_sharp {b n N : ℕ} (h : Cycle b n) {E : Finset ℕ}
    (hc : 2 * 21^N * expense E b n ≤ 20^N * X b)
    (hl : 1200 ≤ N) : N^2 < 3875 * E.card := by
  by_contra! hh
  exact Plateau.impossible ⟨hc,hl,hh⟩ h

end ZeroSpacing.Cycle

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem sharp_number {E : Finset ℕ} {N c : ℕ} (hc : ¬(X n).Prime)
    (hd : expense E b n ≤ c*B b) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) : N^2 < 3875*E.card := by
  have hu : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    apply (Nat.sqrt_le _).trans
    unfold X
    omega
  apply h.weighted_sharp _ hN
  suffices (2*21^N*expense E b n)^2 ≤ (20^N*X b)^2 by
    by_contra! hlt
    exact not_lt_of_ge this (Nat.pow_lt_pow_left hlt (by decide))
  calc
    _ ≤ (2*21^N*(c*B b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hd) _
    _ = (2*21^N*c)^2*B b^2 := by rw [← mul_assoc,mul_pow]
    _ ≤ (2*21^N*c)^2*(12*X b) := Nat.mul_le_mul_left _ hs
    _ = 12*(2*21^N*c)^2*X b := by ring
    _ ≤ ((20^N)^2*X b)*X b := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ hu))
    _ = _ := by ring

theorem sharp_heavy {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*(12*k+12))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*G b n := by
  rw [← root_card h.lt]
  apply h.sharp_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have h3 := root_kept h.lt (le_refl n)
  unfold expense
  linarith only [h1,h2,h3,Nat.mul_le_mul_right (B b) hk]

theorem sharp_width {N k : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k) (hN : 1200 ≤ N)
    (hv : 12*(2*21^N*((k+12)*(k+1)))^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(exceptional b n).card := by
  apply h.sharp_number hc _ hN hv
  have h1 : 20 ≤ B b := by
    have := h.starts_after hc
    apply Nat.le_sqrt.mpr
    unfold N₂ at this
    unfold X
    omega
  have h2 : T b n ≤ (k+1)*B b :=
    (h.time_bound hc).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hk _))
  have h3 := (kept_threshold h.lt (le_refl n)).trans (Nat.mul_le_mul hk h2)
  unfold T at h2
  unfold expense
  linarith only [h1,h2,h3,Nat.le_mul_of_pos_left (B b) (show 0 < k+1 by omega)]


theorem feedback_sharp {k j c N : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ k)
    (hj : j ≤ (giant b n).card) (hs : 288+864*k ≤ 24*c + 853*j)
    (hN : 1200 ≤ N) (hv : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂) :
    N^2 < 3875*(giant b n).card := by
  apply h.sharp_number hc _ hN hv
  have ht := h.expense_feedback hc
  have hh : 288+864*K b n ≤ 24*c+853*(giant b n).card := by omega
  linarith only [ht,Nat.mul_le_mul_right (B b) hh]

end ZeroSpacing.Cycle


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def highCount (b n t : ℕ) := (aboveSize b n (t*B b)).card

theorem high_bound (hl : b < n) (t : ℕ) : highCount b n t ≤ K b n :=
  (card_le_card (filter_subset _ _)).trans_eq (card_events hl)

theorem high_kept (hl : b < n) (t : ℕ) :
    kept (aboveSize b n (t*B b)) b n + highCount b n t*(t*B b) ≤ K b n*(t*B b) := by
  rw [kept_complement]
  have ht : (∑ i ∈ events b n \ aboveSize b n (t*B b), g i) ≤
      ∑ _i ∈ events b n \ aboveSize b n (t*B b), t*B b := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hh,hf⟩ := mem_sdiff.mp hi
    exact le_of_not_gt fun hv => hf (mem_filter.mpr ⟨hh,hv⟩)
  apply (Nat.add_le_add_right ht _).trans
  rw [sum_const,smul_eq_mul,highCount,←add_mul,card_sdiff_add_card_eq_card
    (show aboveSize b n (t*B b) ⊆ events b n from filter_subset _ _),card_events hl]

namespace Cycle
variable (h : Cycle b n)
include h

theorem dual_wait (hc : ¬(X n).Prime) (hi : i ∈ events b n) :
    256 * gapTime b n i + (if 9 * B b < g i then 224 * B b else 0) +
      (if 257 * B b < g i then 31 * B b else 0) ≤ 256 * B b := by
  have hv := h.wait_product hi
  have ht : 1000 ≤ B b := le_trans (by decide) (h.root112 hc)
  have hh := Nat.mul_le_mul_left (B b) ht
  by_cases ha : 257 * B b < g i
  · have hx := (Nat.mul_le_mul_left (gapTime b n i) ha.le).trans_lt hv
    rw [if_pos ha,if_pos (by omega : 9*B b < g i)]
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 257 * B b)
    nlinarith only [hx,ht,hh]
  rw [if_neg ha]
  split
  · rename_i he
    have hx := (Nat.mul_le_mul_left (gapTime b n i) he.le).trans_lt hv
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 9 * B b)
    nlinarith only [hx,ht,hh]
  have := h.wait_root hi
  omega

theorem dual_clock (hc : ¬(X n).Prime) :
    256*T b n + (224*highCount b n 9 + 31*highCount b n 257)*B b ≤
      (256+256*K b n)*B b := by
  have hh := sum_le_sum (s:=events b n) (fun i hi => h.dual_wait hc hi)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
    sum_const,smul_eq_mul,sum_const,smul_eq_mul,sum_const,smul_eq_mul,card_events h.lt] at hh
  have hv := h.final_post hc
  have ha := h.previous_value h.lt le_rfl
  rw [h.stop] at ha
  have ht := waits_full h.lt
  have hx : T b n ≤ (∑ i ∈ events b n, gapTime b n i) + B b := by unfold T;omega
  unfold highCount aboveSize
  linarith only [hh,hx]
end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem dual_step {c k N v : ℕ} (hc : ¬(X n).Prime)
    (hk : K b n ≤ k) (hp : i ≤ highCount b n 9) (hq : j ≤ highCount b n 257)
    (hr : s ≤ highCount b n t)
    (hs : 256*(12+(11+t)*k) ≤ 256*c+11*(224*i+31*j)+256*t*s)
    (hn : 1200 ≤ N) (hx : 12*(2*21^N*c)^2 ≤ (20^N)^2*X N₂)
    (hv : 3875*v ≤ N^2+3874) :
    v ≤ highCount b n t := by
  have hd : expense (aboveSize b n (t*B b)) b n ≤ c*B b := by
    have he : 256*(12+(11+t)*K b n) ≤ 256*c+11*(224*highCount b n 9+
        31*highCount b n 257)+256*t*highCount b n t := by
      apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk) _)).trans
      exact hs.trans (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
          (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq))) _)
        (Nat.mul_le_mul_left _ hr))
    unfold expense
    change 20+11*T b n+_ ≤ _
    linarith only [h.dual_clock hc, high_kept h.lt t, Nat.mul_le_mul_right (B b) he,
      h.many_units_scale hc]
  have hh := h.sharp_number hc hd hn hx
  unfold highCount
  omega
end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

set_option maxHeartbeats 1000000 in
theorem jumps533 (hc : ¬(X n).Prime) : 533 ≤ K b n := by
  by_contra! hh
  have hk : K b n ≤ 532 := by omega
  have lo0 : 0 ≤ highCount b n 9 := Nat.zero_le _
  have hi0 : 0 ≤ highCount b n 257 := Nat.zero_le _
  have lo472 := h.dual_step (c:=10652) (N:=1351) (v:=472) hc hk lo0 hi0 lo0
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi435 := h.dual_step (c:=142588) (N:=1297) (v:=435) hc hk lo0 hi0 hi0
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo502 := h.dual_step (c:=1282) (N:=1394) (v:=502) hc hk lo472 hi435 lo472
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi459 := h.dual_step (c:=25671) (N:=1333) (v:=459) hc hk lo472 hi435 hi435
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo511 := h.dual_step (c:=691) (N:=1407) (v:=511) hc hk lo502 hi459 lo502
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi463 := h.dual_step (c:=19182) (N:=1339) (v:=463) hc hk lo502 hi459 hi459
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo516 := h.dual_step (c:=518) (N:=1413) (v:=516) hc hk lo511 hi463 lo511
    (by decide) (by decide) (by decide +kernel) (by decide)
  have hi464 := h.dual_step (c:=18062) (N:=1340) (v:=464) hc hk lo511 hi463 hi463
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo519 := h.dual_step (c:=424) (N:=1417) (v:=519) hc hk lo516 hi464 lo516
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo521 := h.dual_step (c:=368) (N:=1420) (v:=521) hc hk lo519 hi464 lo519
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo522 := h.dual_step (c:=331) (N:=1422) (v:=522) hc hk lo521 hi464 lo521
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo523 := h.dual_step (c:=312) (N:=1423) (v:=523) hc hk lo522 hi464 lo522
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo524 := h.dual_step (c:=294) (N:=1424) (v:=524) hc hk lo523 hi464 lo523
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo525 := h.dual_step (c:=275) (N:=1426) (v:=525) hc hk lo524 hi464 lo524
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo526 := h.dual_step (c:=256) (N:=1427) (v:=526) hc hk lo525 hi464 lo525
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo527 := h.dual_step (c:=238) (N:=1429) (v:=527) hc hk lo526 hi464 lo526
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo528 := h.dual_step (c:=219) (N:=1430) (v:=528) hc hk lo527 hi464 lo527
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo530 := h.dual_step (c:=200) (N:=1432) (v:=530) hc hk lo528 hi464 lo528
    (by decide) (by decide) (by decide +kernel) (by decide)
  have lo533 := h.dual_step (c:=163) (N:=1436) (v:=533) hc hk lo530 hi464 lo530
    (by decide) (by decide) (by decide +kernel) (by decide)

  exact hh.not_ge (lo533.trans (high_bound h.lt _))
end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

variable {m k : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem next_square (hc : ¬(X n).Prime) : (B b+1)^2 ≤ 12*X b := by
  have hb := h.many_units_scale hc
  have hv : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
  nlinarith only [hb,hv,Nat.mul_le_mul_left (B b) hb]

theorem fast_kept (s : ℕ) : kept (fast b n s) b n ≤ K b n*(2^s*(B b+1)) := by
  apply kept_cap h.lt
  intro i hi hn
  by_contra! hh
  exact hn (mem_filter.mpr ⟨hi,hh⟩)

theorem fast_expense (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) :
    64*expense (fast b n s) b n ≤ 65*2^(k+s)*(B b+1) := by
  have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
  have hb := h.many_units_scale hc
  have h1 := h.fast_kept s
  have h2 : 2^10 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
  have h3 : 2^10 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk'
  have h4 := Nat.mul_le_mul_right (B b+1) (Nat.mul_le_mul_left (2^k) h2)
  rw [pow_add]
  unfold expense
  linarith only [ht,hb,h1,h3,h4,Nat.zero_le (2^k * B b),Nat.mul_le_mul_right (2^s*(B b+1)) hk,
    Nat.mul_le_mul_right (B b) hk,Nat.mul_le_mul_right (B b) h3]

theorem fast_cost (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) :
    2^(5*m+1)*expense (fast b n s) b n ≤ X b := by
  have hp : 0 < X b := by unfold X;omega
  have he := h.fast_expense hc hk hk' hs
  have hu : 2^(2*(k+s+5*m+1)+4) ≤ X b :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hl).trans (Nat.pow_log_le_self _ hp.ne')
  let w := 2^(k+s+5*m+1)
  have hw : w^2*16 ≤ X b := by
    unfold w
    rw [←pow_mul,mul_comm _ 2]
    rwa [pow_add _ _ 4] at hu
  have hb := h.next_square hc
  have hx : (65*w*(B b+1))^2 ≤ (64*X b)^2 := by
    rw [mul_pow,mul_pow,mul_pow]
    calc
      _ ≤ 65^2*w^2*(12*X b) := Nat.mul_le_mul_left _ hb
      _ ≤ 64^2*X b^2 := by
        nlinarith only [Nat.mul_le_mul_right (X b) hw,Nat.zero_le (w^2*X b)]
  have hf : 65*w*(B b+1) ≤ 64*X b :=
    le_of_not_gt fun ht => hx.not_gt (Nat.pow_lt_pow_left ht (by decide))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  apply le_trans _ hf
  unfold w
  rw [show k+s+5*m+1=k+s+(5*m+1) by omega,pow_add 2 (k+s)]
  linarith only [Nat.mul_le_mul_left (2^(5*m+1)) he]


theorem fast_card_sharp (hc : ¬(X n).Prime) (hk : K b n ≤ 2^k) (hk' : 10 ≤ k) (hs : 10 ≤ s) (hm : 3 ≤ m)
    (hl : 2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b)) : m^2 ≤ (fast b n s).card := by
  by_contra! hh
  have hx := h.fast_cost hc hk hk' hs hl
  have hv := h.precise_drop (fast b n s)
  have hq : (fast b n s).card.sqrt < m := by
    by_contra! hq
    exact hh.not_ge ((Nat.pow_le_pow_left hq 2).trans (Nat.le_sqrt'.mp le_rfl))
  exact hv.not_ge ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hx)

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem fast_to_high (s : ℕ) : (fast b n s).card ≤ (highRatio b n (2*s)).card := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(h.fast_jump hi).le⟩

theorem sixtyfour60 (hc : ¬(X n).Prime) (hk : K b n ≤ 2^38) :
    64 ≤ (highRatio b n 60).card := by
  have hl := h.log_lower hc
  exact (h.fast_card_sharp (s:=30) (m:=8) hc hk (by decide) (by decide)
    (by decide) (by omega)).trans (h.fast_to_high 30)

theorem sixtyfour28 (hc : ¬(X n).Prime) (hk : K b n ≤ 2^54) :
    64 ≤ (highRatio b n 28).card := by
  have hl := h.log_lower hc
  exact (h.fast_card_sharp (s:=14) (m:=8) hc hk (by decide) (by decide)
    (by decide) (by omega)).trans (h.fast_to_high 14)

theorem ratios372 (hc : ¬(X n).Prime) (hk : K b n ≤ 1024) :
    372 ≤ (highRatio b n 28).card := by
  have hd : expense (fast b n 14) b n ≤ (12+1024*(12+2^14))*B b := by
    have ht : n-(b+1) ≤ (K b n+1)*B b := h.time_bound hc
    have hb := h.root112 hc
    have hg := h.fast_kept 14
    unfold expense
    linarith only [ht,hb,hg,Nat.mul_le_mul_right (B b) hk,hk]
  have hr := h.sharp_number hc hd (by decide : 1200 ≤ 1200) (by decide +kernel)
  exact le_trans (by omega) (h.fast_to_high 14)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def swiftCut (b : ℕ) := 19 + (Nat.log 2 (X b)-222)/12
def swiftD (b : ℕ) := 2^(54 + (Nat.log 2 (X b)-222)/3)

theorem swift_multiplier {L : ℕ} (hl : 222 ≤ L) :
    2^(54+(L-222)/3) * (4*(L+1)) ≤ 2^(64+5*(L-222)/12) := by
  have hh : 4*(L+1) ≤ 2^(10+(L-222)/12) := by
    have hv := Nat.lt_two_pow_self (n:=(L-222)/12)
    rw [pow_add]
    omega
  apply (Nat.mul_le_mul_left _ hh).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Cycle.swift_split {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    swiftD b * (4*(Nat.log 2 (X b)+1)) ≤ K b n ∨
    X b ^ 4 * strongGap b n (swiftCut b) < strongVol b n (swiftCut b) := by
  have hl := h.log_lower hc
  by_cases hk : K b n ≤ 2^(64+5*(Nat.log 2 (X b)-222)/12)
  · right

    have hc25 := h.fast_card_sharp (s:=swiftCut b) (m:=5) hc hk (by omega)
      (by unfold swiftCut;omega) (by decide) (by unfold swiftCut;omega)
    have he : 4*(Nat.log 2 (X b)+1) ≤ 2*swiftCut b*(fast b n (swiftCut b)).card := by
      apply le_trans _ (Nat.mul_le_mul_left _ hc25)
      unfold swiftCut
      omega
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    have hx := ht.trans_le (Nat.pow_le_pow_right (by decide) he)
    have hu := prod_le_prod' (s:=fast b n (swiftCut b)) (fun i hi => (h.fast_jump hi).le)
    rw [prod_mul_distrib,prod_const,←pow_mul] at hu
    exact (Nat.mul_lt_mul_of_pos_right hx (strongGap_pos b n (swiftCut b))).trans_le hu
  · exact .inl ((swift_multiplier hl).trans (not_le.mp hk).le)

def swiftBound (b n : ℕ) :=
  (swiftD b+1)^K b n * strongVol b n (swiftCut b) ≤
    swiftD b ^ K b n * ((X b)^4 * strongGap b n (swiftCut b))

theorem Cycle.no_swift {b n : ℕ} (h : Cycle b n) (hc : ¬(X n).Prime) :
    ¬swiftBound b n := by
  have hp : 0 < swiftD b := by unfold swiftD;positivity
  have hg := strongGap_pos b n (swiftCut b)
  unfold swiftBound
  apply not_le.mpr
  rcases h.swift_split hc with hk|hk
  · have hu := ratio_block hp _ hk
    have ht : X b^4 < 2^(4*(Nat.log 2 (X b)+1)) := by
      rw [mul_comm 4,pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
    rw [←mul_assoc,mul_comm (swiftD b ^ _)]
    exact (Nat.mul_lt_mul_of_pos_right
      ((Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < swiftD b ^ K b n)).trans_le hu)
      hg).trans_le (Nat.mul_le_mul_left _ (h.strong_le _))
  · exact (Nat.mul_lt_mul_of_pos_left hk (by positivity : 0 < swiftD b ^ K b n)).trans_le
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem root_thirty (hc : ¬(X n).Prime) : 2^30 * B b ≤ X b := by
  have hb := h.root112 hc
  have h1 := h.next_square hc
  nlinarith only [h1, Nat.mul_le_mul_right (B b) hb, Nat.zero_le (B b)]

theorem eight_mass (hc : ¬(X n).Prime) {E : Finset ℕ} (he : E.card ≤ 8) :
    X b < 2^20 * kept E b n := by
  have hs := Nat.sqrt_le_sqrt he
  rw [show Nat.sqrt 8=2 by decide +kernel] at hs
  have hu := h.precise_drop E
  rw [max_eq_right hs] at hu
  have ht := h.drop_time hc E
  unfold T at ht
  have hv := Nat.mul_le_mul_right (B b) (Nat.add_le_add_right he 1)
  have hb := h.root_thirty hc
  have hh := h.root112 hc
  unfold expense at hu
  norm_num only [Nat.reduceAdd,Nat.reduceMul,Nat.reducePow] at hu
  linarith only [hh,hb,ht,hv,hu]

end Cycle

def trimProd (b n w : ℕ) (E : Finset ℕ) := ∏ i ∈ events b n \ E, (w+g i)

theorem trim_mass {E : Finset ℕ} {A : ℕ} (hw : 0 < w)
    (he : ∀ i ∈ events b n \ E, g i ≤ w)
    (hp : trimProd b n w E ≤ 2^A * w^(events b n \ E).card) :
    kept E b n ≤ 2*(A*w) := by
  have hh := prod_le_prod' (s:=events b n \ E) (fun i hi => by
    simpa only [min_eq_left (he i hi)] using soft_min hw (g i))
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,prod_pow] at hh
  have ht := hh.trans (Nat.pow_le_pow_left hp (2*w))
  rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (2*w),mul_left_comm A 2 w] at ht
  rw [kept_complement]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right ht (by positivity))

end ZeroSpacing



open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def truncScale (b : ℕ) := X b / (2^21*softTarget (Nat.log 2 (X b)))

def truncLimit (b n w A : ℕ) :=
  let E := aboveSize b n w
  2^(((A+8)/9)*E.card)*trimProd b n w E ≤ (X b)^4*w^(events b n \ E).card

def truncBound (b n : ℕ) :=
  truncLimit b n (truncScale b) (softTarget (Nat.log 2 (X b)))

theorem trim_lower (b n w : ℕ) (E : Finset ℕ) :
    w^(events b n \ E).card ≤ trimProd b n w E := by
  unfold trimProd
  simpa only [prod_const] using prod_le_prod' (s:=events b n \ E)
    (fun i _ => Nat.le_add_right w (g i))

theorem trunc_few {A : ℕ} (hw : 0 < w) (ha : X b ^ 4 < 2^A)
    (ht : truncLimit b n w A) : (aboveSize b n w).card ≤ 8 := by
  by_contra! hh
  let E := aboveSize b n w
  have hu : A ≤ (A+8)/9*E.card := by
    apply le_trans _ (Nat.mul_le_mul_left _ (show 9 ≤ E.card from hh))
    omega
  have hp := ha.trans_le (Nat.pow_le_pow_right (by decide) hu)
  have hv := Nat.mul_lt_mul_of_pos_right hp (by positivity : 0 < w^(events b n \ E).card)
  exact hv.not_ge ((Nat.mul_le_mul_left _ (trim_lower b n w E)).trans ht)

theorem truncScale_pos (hl : 222 ≤ Nat.log 2 (X b)) : 0 < truncScale b := by
  let L := Nat.log 2 (X b)
  have hh : 4*(L+1) ≤ 2^(10+(L-222)/12) := by
    have hv := Nat.lt_two_pow_self (n:=(L-222)/12)
    rw [pow_add]
    omega
  apply Nat.div_pos _ (by unfold softTarget; positivity)
  apply (Nat.mul_le_mul_left (2^21) hh).trans
  rw [←pow_add]
  have hp : 0 < X b := by unfold X;omega
  exact (Nat.pow_le_pow_right (by decide) (show 21+(10+(L-222)/12) ≤ L by
    unfold L;omega)).trans (Nat.pow_log_le_self _ hp.ne')

namespace Cycle
variable (h : Cycle b n)
include h

theorem no_truncLimit {A : ℕ} (hc : ¬(X n).Prime) (hw : 0 < w)
    (ha : X b ^ 4 < 2^A) (hs : 2^21*A*w ≤ X b) : ¬truncLimit b n w A := by
  intro ht
  let E := aboveSize b n w
  have hh := h.eight_mass hc (trunc_few hw ha ht)
  have he : ∀ i ∈ events b n \ E, g i ≤ w := by
    intro i hi
    obtain ⟨hi,hf⟩ := mem_sdiff.mp hi
    exact le_of_not_gt (fun hg => hf (mem_filter.mpr ⟨hi,hg⟩))
  have hv : trimProd b n w E ≤ 2^A*w^(events b n \ E).card := by
    exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(((A+8)/9)*E.card))).trans
      (ht.trans (Nat.mul_le_mul_right _ ha.le))
  have hu := trim_mass hw he hv
  change X b < 2^20*kept E b n at hh
  linarith only [hh,hu,hs]

theorem no_trunc (hc : ¬(X n).Prime) : ¬truncBound b n := by
  apply h.no_truncLimit hc (truncScale_pos (h.log_lower hc))
  · unfold softTarget
    rw [mul_comm 4,pow_mul]
    exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide) _) (by decide)
  · exact Nat.mul_div_le _ _

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

theorem cap_card (b n w : ℕ) : (aboveSize b n w).card*w ≤ cappedMass b n w := by
  have he : ∑ i ∈ aboveSize b n w, min (g i) w = (aboveSize b n w).card*w := by
    calc
      _ = ∑ _i ∈ aboveSize b n w, w := sum_congr rfl fun i hi =>
        min_eq_right (mem_filter.mp hi).2.le
      _ = _ := by rw [sum_const,smul_eq_mul]
  rw [←he]
  exact sum_le_sum_of_subset (filter_subset _ _)

variable {N m : ℕ}
namespace Cycle
variable (h : Cycle b n)
include h

theorem cap_info (hc : ¬(X n).Prime) (hw : B b ≤ w) (hm : cappedMass b n w < m*w) :
    (aboveSize b n w).card < m ∧ expense (aboveSize b n w) b n ≤ (12*m+12)*w := by
  have hu := h.root112 hc
  have ht := h.soft_time hc hw
  have hk := capped_below b n w 0
  simp only [pow_zero,one_mul,mul_one] at hk
  unfold T at ht
  unfold expense
  refine ⟨Nat.lt_of_mul_lt_mul_right ((cap_card b n w).trans_lt hm),?_⟩
  linarith only [hu,hw,hm,ht,hk]

theorem cap_quadratic (hc : ¬(X n).Prime) (hw : B b ≤ w) (hu : 3 ≤ u)
    (hp : 2^(5*u+1)*((12*u^2+12)*w) ≤ X b) :
    u^2*w ≤ cappedMass b n w := by
  by_contra! hh
  obtain ⟨he,hv⟩ := h.cap_info hc hw hh
  have hs : (aboveSize b n w).card.sqrt < u := by
    by_contra! hs
    exact he.not_ge (Nat.le_sqrt'.mp hs)
  have hd := h.precise_drop (aboveSize b n w)
  exact hd.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hv).trans hp)

theorem cap_sharp (hc : ¬(X n).Prime) (hw : B b ≤ w)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 2*21^N*((12*m+12)*w) ≤ 20^N*X b) : m*w ≤ cappedMass b n w := by
  by_contra! hh
  obtain ⟨he,hv⟩ := h.cap_info hc hw hh
  have := h.weighted_sharp ((Nat.mul_le_mul_left _ hv).trans hp) hN
  omega

theorem cap_number (hc : ¬(X n).Prime) (hs : 1 ≤ s)
    (hN : 1200 ≤ N) (hm : 3875*(m-1) ≤ N^2)
    (hp : 12*(2*21^N*((12*m+12)*s))^2 ≤ (20^N)^2*X N₂) :
    m*(s*B b) ≤ cappedMass b n (s*B b) := by
  by_contra! hh
  obtain ⟨he,hv⟩ := h.cap_info hc (Nat.le_mul_of_pos_left _ hs) hh
  rw [←mul_assoc] at hv
  have := h.sharp_number hc hv hN hp
  omega

theorem cap480 (hc : ¬(X n).Prime) : 480*B b ≤ cappedMass b n (B b) := by
  simpa only [one_mul] using h.cap_number (s:=1) (m:=480) (N:=1363) hc
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem cap406 (hc : ¬(X n).Prime) : 406*(256*B b) ≤ cappedMass b n (256*B b) :=
  h.cap_number (N:=1253) hc (by decide) (by decide) (by decide) (by decide +kernel)

theorem cap380 (hc : ¬(X n).Prime) : 380*(2048*B b) ≤ cappedMass b n (2048*B b) :=
  h.cap_number (N:=1212) hc (by decide) (by decide) (by decide) (by decide +kernel)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure ConstrainedCycle (b n : ℕ) : Prop extends TightCycle b n where
  fails_strong : ¬strongBound b n
  jumps_min : 533 ≤ K b n
  sizes_min : 7 ≤ (sizes b n).card
  sizes_grow : X b ≤ sizeCeiling (sizes b n).card
  trio_max : (bases b n).card ≤ 3 → ∀ p ∈ bases b n, p < 2^47
  trio_min : (bases b n).card ≤ 3 → 2^(114+8*tenth b) ≤ K b n
  unit_rate : ∀ u v, b < u → u ≤ v → v ≤ n →
    (∀ i, u ≤ i → i < v → 1 < g i → fixedRate b n 1 1 i) →
    20*drift u v < 19*drift (b+1) n
  high60 : K b n ≤ 2^38 → 64 ≤ (highRatio b n 60).card
  high28 : K b n ≤ 2^54 → 64 ≤ (highRatio b n 28).card
  high_short : K b n ≤ 1024 → 372 ≤ (highRatio b n 28).card
  fast_count : ∀ k s m, K b n ≤ 2^k → 10 ≤ k → 10 ≤ s → 3 ≤ m →
    2*(k+s+5*m+1)+4 ≤ Nat.log 2 (X b) → m^2 ≤ (fast b n s).card
  eight : ∀ E : Finset ℕ, E.card ≤ 8 → X b < 2^20 * kept E b n
  mass_low : 480*B b ≤ cappedMass b n (B b)
  mass_mid : 406*(256*B b) ≤ cappedMass b n (256*B b)
  mass_top : 380*(2048*B b) ≤ cappedMass b n (2048*B b)
  mass_all : ∀ w u, B b ≤ w → 3 ≤ u → 2^(5*u+1)*((12*u^2+12)*w) ≤ X b →
    u^2*w ≤ cappedMass b n w

theorem constrained_obstruction (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬(X n).Prime) :
    ∃ b n, ConstrainedCycle b n ∧ ¬swiftBound b n ∧ ¬softBound b n ∧
      ¬truncBound b n ∧ ¬(X n).Prime := by
  obtain ⟨b,n,hr,ha,hv,hc⟩ := tight_obstruction hb
  have h := hr.chain
  refine ⟨b,n,?_,h.no_swift hc,hv,h.no_trunc hc,hc⟩
  exact ⟨hr,ha,h.jumps533 hc,h.seven_sizes hc,h.size_ceiling hc,h.three_max hc,h.three_long hc,
    fun _ _ hu ht hn hf => (h.outside_one hc hu ht hn hf).2.2,h.sixtyfour60 hc,
    h.sixtyfour28 hc,h.ratios372 hc,fun _ _ _ => h.fast_card_sharp hc,fun _ => h.eight_mass hc,
    h.cap480 hc,h.cap406 hc,h.cap380 hc,fun _ _ => h.cap_quadratic hc⟩

theorem of_swift (hf : ∀ b n, ConstrainedCycle b n →
    swiftBound b n ∨ softBound b n ∨ truncBound b n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,hu,_⟩ := constrained_obstruction ⟨n,hn,hz,hc⟩
  exact (hf b t h).elim hr (fun hv => hv.elim hs hu)

theorem of_constrained (hf : ∀ b n, ConstrainedCycle b n → ¬swiftBound b n →
    ¬softBound b n → ¬truncBound b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,h,hr,hs,hu,ht⟩ := constrained_obstruction ⟨n,hn,hz,hc⟩
  exact ht (hf b t h hr hs hu)
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem first_above (he : (aboveSize b n w).Nonempty) :
    ∃ j ∈ aboveSize b n w, ignored (aboveSize b n w) j = 0 ∧
      g j ≤ 10+11*B b+12*kept (aboveSize b n w) b j := by
  let E := aboveSize b n w
  let j := E.min' he
  have hj : j ∈ E := min'_mem E he
  obtain ⟨⟨hb,hn⟩,hg⟩ := mem_events.mp (mem_filter.mp hj).1
  have ho : ignored E j = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun i hi =>
      (mem_filter.mp hi).2.not_ge (min'_le E i (mem_filter.mp hi).1)
  have hp : 1 < C j := by unfold C X;omega
  have hq := (Nat.minFac_prime hp.ne').one_lt
  have hsq : (C j).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self hp.le (h.jump_comp hb hn hg))).trans
      (Nat.sqrt_le_sqrt (h.candidate_cap hb hn.le))
  have hu := h.kept_bound E hb hn.le _ hq (Nat.minFac_dvd _)
  rw [ho,pow_zero,one_mul] at hu
  have := (h.hstep hb hn).2
  refine ⟨j,hj,ho,?_⟩
  change g j ≤ 10+11*B b+12*kept E b j
  omega

theorem small_before (hc : ¬(X n).Prime) (hw : w < X b) :
    w < 10+22*B b+12*kept (aboveSize b n w) b n := by
  rcases (aboveSize b n w).eq_empty_or_nonempty with he|he
  · have hh := h.kept_necessary hc (aboveSize b n w)
    rw [card_eq_zero.mpr he,pow_zero,one_mul] at hh
    exact hw.trans_le hh
  obtain ⟨j,hj,_,hh⟩ := h.first_above he
  obtain ⟨hi,hg⟩ := mem_filter.mp hj
  have := mono_kept (aboveSize b n w) b (mem_events.mp hi).1.2.le
  omega

end Cycle
end ZeroSpacing

