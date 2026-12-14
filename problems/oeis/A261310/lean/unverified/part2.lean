
open OMA.S_oeis_a261310

namespace ZeroSpacing

inductive TopTwo (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start : TopTwo q q 0 0 0
  | step {c v m s r d : ℕ} : TopTwo q c v m s → Prior c v r d →
      TopTwo q (c+10*(r-1)) (v+d+r) (max m r) (max s (min m r))

namespace TopTwo
variable {q c v m s : ℕ}

theorem forget (h : TopTwo q c v m s) : Reach q c v m := by
  induction h with
  | start => exact .start
  | step _ hp ih => exact .step ih hp

theorem bounds (h : TopTwo q c v m s) :
    s ≤ m ∧ m+s ≤ v ∧ q+10*((m-1)+(s-1)) ≤ c ∧ c ≤ q+10*v ∧ 10*v ≤ c := by
  induction h with
  | start => omega
  | @step c v m s r d h hr ih =>
    have := hr.nontriv
    have := hr.room
    omega

theorem attest (h : TopTwo q c v m s) (ho : q%2=1) (hm : 0 < m) :
    ∃ x u, c-10*v ≤ x ∧ x ≤ q ∧ x%2 = 1 ∧ m ∣ x ∧ 3*m ≤ x ∧
      m ≤ u ∧ u ≤ v ∧ m ∣ u ∧ x+10*u ≤ c := by
  induction h with
  | start => omega
  | @step c v m s r d h hr ih =>
    have hroom := hr.room
    have hpos := hr.nontriv
    have := hr.measure
    obtain ⟨hodd,_,hl,_,_⟩ := h.forget.bounds ho
    by_cases hmr : m ≤ r
    · rw [max_eq_right hmr]
      have hv : r ∣ c+10*(r-1) := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
      have hw : r ∣ v+d+r := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
      exact ⟨_,v+d+r,le_rfl,by omega,by omega, Nat.dvd_sub hv (dvd_mul_of_dvd_right hw 10),
        prior_scale hr hodd,by omega,le_rfl,hw,by omega⟩
    · rw [max_eq_left (by omega : r ≤ m)]
      obtain ⟨x,u,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := ih (by omega)
      exact ⟨x,u,by omega,h2,h3,h4,h5,h6,by omega,h8,by omega⟩


def Paired (q c v m s : ℕ) := ∃ a b x y u w : ℕ,
    ((a=m ∧ b=s) ∨ (a=s ∧ b=m)) ∧
    c-10*v ≤ y ∧ y < x ∧ x ≤ q ∧ x%2=1 ∧ y%2=1 ∧
    a ∣ x ∧ b ∣ y ∧ 3*a ≤ x ∧ 3*b ≤ y ∧ a ∣ u ∧ b ∣ w ∧
    a ≤ u ∧ u ≤ w ∧ w+b ≤ v ∧ x ≤ y+10*(w-u+1)

theorem paired (h : TopTwo q c v m s) (ho : q%2=1) (hs : 0 < s) :
    Paired q c v m s := by
  induction h with
  | start => omega
  | @step c v m s r d h hr ih =>
    have hroom := hr.room
    have hpos := hr.nontriv
    have he := hr.measure
    have hv := h.bounds
    have hodd := (h.forget.bounds ho).1
    by_cases hrs : r ≤ s
    · rw [max_eq_left (by omega : r ≤ m),max_eq_left (by omega : min m r ≤ s)]
      obtain ⟨a,b,x,y,u,w,hp,hy,hx,hxq,ha,hb,hax,hby,h1,h2,hau,hbw,h3,h4,h5,h6⟩ := ih (by omega)
      exact ⟨a,b,x,y,u,w,hp,by omega,hx,hxq,ha,hb,hax,hby,h1,h2,hau,hbw,h3,h4,by omega,h6⟩
    obtain ⟨x,u,hl,hq,hx,hxm,h3,hmu,hu,hd,hbound⟩ := h.attest ho (by omega)
    have hdv : r ∣ c+10*(r-1) := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
    have hdw : r ∣ v+d+r := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
    refine ⟨m,r,x,_,u,v+d,?_,le_rfl,by omega,hq,hx,by omega,hxm,
      Nat.dvd_sub hdv (dvd_mul_of_dvd_right hdw 10),h3,prior_scale hr hodd,hd,hr.val,
      hmu,by omega,le_rfl,by omega⟩
    omega


theorem small (h : TopTwo q c v m s) : 11*v ≤ c := by
  cases h with
  | start => omega
  | step _ hr => have := hr.room; have := hr.nontriv; omega

theorem product (h : TopTwo q c v m s) (ho : q%2=1) :
    m*s ≤ q*(11*(v-m-s)+10) := by
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a,b,x,y,u,w,hp,hy,hx,hxq,_,_,hax,hby,_,_,hau,hbw,h3,h4,h5,h6⟩ :=
    h.paired ho (by omega)
  have hab : m*s=a*b := by rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have hl := h.bounds
  have hup : u ≤ q := by have := h.small; omega
  have hd := Nat.dvd_sub (Nat.mul_dvd_mul hax hbw) (Nat.mul_dvd_mul hau hby)
  have hlt : u*y < x*w := by
    rw [mul_comm u]
    exact (Nat.mul_lt_mul_of_pos_right hx (by omega : 0 < u)).trans_le (Nat.mul_le_mul_left _ h4)
  rw [hab]
  apply (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd).trans
  calc
    _ = x*(w-u)+u*(x-y) := by
      have hwu := Nat.mul_le_mul_left x h4
      have hxy := Nat.mul_le_mul_left u hx.le
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm u x] at *
      omega
    _ ≤ q*(w-u)+q*(x-y) := Nat.add_le_add (Nat.mul_le_mul_right _ hxq) (Nat.mul_le_mul_right _ hup)
    _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)


theorem quotient_bound {b w y : ℕ} (_hb : 0 < b) (hby : b ∣ y) (hbw : b ∣ w)
    (hy : y%2 = 1) (hlt : y < 3*w) (hu : w < 4*b) : 2*y ≤ 5*w := by
  obtain ⟨l,rfl⟩ := hby
  obtain ⟨e,rfl⟩ := hbw
  have hle : l < 3*e := Nat.lt_of_mul_lt_mul_left
    (by rw [mul_left_comm b 3 e]; exact hlt : b*l < b*(3*e))
  have he : e < 4 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm b 4]; exact hu : b*e < b*4)
  have hn : l ≠ 8 := by rintro rfl; omega
  rw [mul_left_comm 2 b, mul_left_comm 5 b]
  exact Nat.mul_le_mul_left _ (by omega)

theorem large_rest (h : TopTwo q c v m s) (ho : q%2=1) (hx : c ≤ 12*v) :
    q ≤ 100*(v-m-s)+2000 := by
  by_contra! hq
  obtain ⟨hsm,hms,hc,hcv,hv⟩ := h.bounds
  obtain ⟨_,_,hxq,hm,_⟩ := h.forget.bounds ho
  obtain ⟨a,b,x,y,u,w,hp,hy,hxy,hxq',hodd,hodd',hax,hby,ha,hb,hau,hbw,h3,h4,h5,h6⟩ :=
    h.paired ho (by omega)
  have hbp : 0 < b := by omega
  have hbl := Nat.le_of_dvd (by omega : 0 < w) hbw
  have h5a : x < 5*a := by omega
  have he : x = 3*a := by
    obtain ⟨l,hh⟩ := hax
    rw [mul_comm] at hh
    have hl : l < 5 := Nat.lt_of_mul_lt_mul_right (hh ▸ h5a : l*a < 5*a)
    interval_cases l <;> omega
  have hbound := quotient_bound hbp hby hbw hodd' (by omega) (by omega)
  omega
end TopTwo

theorem Touches.two_jumps {q c v m s : ℕ} (h : Touches c v) (a : TopTwo q c v m s)
    (hq : q%2 = 1) :
    ∃ x y z t, TopTwo q x y z t ∧ x ≤ 12*y ∧ q ≤ 100*(y-z-t)+2000 := by
  induction h generalizing m s with
  | near hx => exact ⟨_,_,_,_,a,hx,a.large_rest hq hx⟩
  | jump hp _ ih => exact ih (a.step hp)

theorem of_two_removed
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m s, TopTwo (X n) c v m s → 100*(v-m-s)+2000 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_no_crossing
  intro n hn hc ht
  obtain ⟨c,v,m,s,hr,_,he⟩ := ht.two_jumps TopTwo.start (by unfold X; omega)
  exact (not_le_of_gt (h n hn hc c v m s hr)) he

end ZeroSpacing



namespace ZeroSpacing

theorem negative_residue {M : ℕ} (hm : 0 < M) (hc : M.Coprime 10) (c : ℕ) :
    ∃ z < M, M ∣ 10*z+c := by
  obtain ⟨y,_,_,hy⟩ := positive_residue hm hc (M-c%M)
  refine ⟨y%M, Nat.mod_lt _ hm, Nat.dvd_of_mod_eq_zero ?_⟩
  have h1 := ((Nat.mod_modEq y M).mul_left 10).trans hy
  have h2 := h1.add (Nat.mod_modEq c M).symm
  rw [Nat.sub_add_cancel (Nat.mod_lt _ hm).le] at h2
  exact h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl M))

theorem Prior.pay {c v r d M z : ℕ} (hr : Prior c v r d)
    (hc : M.Coprime 10) (hd : r ∣ M) (hz : M ∣ 10*z+c) :
    r ≤ z+1 ∧ M ∣ 10*(z+1-r)+(c+10*(r-1)) := by
  have hroom := hr.room
  have hv : r ∣ 10*(z+1) := by
    have := Nat.dvd_sub (hd.trans hz) hr.divisor
    rwa [show 10*z+c-(c-10)=10*(z+1) by omega] at this
  have hl := Nat.le_of_dvd (Nat.succ_pos z) ((hc.of_dvd_left hd).dvd_of_dvd_mul_left hv)
  have hn := hr.nontriv
  exact ⟨hl,by rw [show 10*(z+1-r)+(c+10*(r-1))=10*z+c by omega]; exact hz⟩

theorem TopTwo.cap {q c v m s : ℕ} (h : TopTwo q c v m s) (ho : q%2 = 1) :
    c ≤ 11*q := by
  have := (h.forget.bounds ho).2.2.1
  have := h.small
  omega

theorem TopTwo.composite {q c v m s : ℕ} (h : TopTwo q c v m s) (hn : ¬ q.Prime) :
    ¬ c.Prime := by
  cases h with
  | start => exact hn
  | step _ hr => exact hr.composite

theorem TopTwo.prime_bound {q c v m s : ℕ} (h : TopTwo q c v m s)
    (ho : q%2=1) (hn : ¬ q.Prime) :
    c.minFac ≤ (11*q).sqrt := by
  have hc := (h.forget.bounds ho).1
  exact (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) (h.composite hn))).trans
    (Nat.sqrt_le_sqrt (h.cap ho))

theorem Prior.run_bound {c v r d : ℕ} (hr : Prior c v r d) :
    d < c.minFac ∧ (c+10*(r-1)).minFac ≤ r := by
  have h := hr.room
  have hn := hr.nontriv
  have hd := hr.clear_run c.minFac (Nat.minFac_prime (by omega : c ≠ 1)).one_lt (Nat.minFac_dvd _)
  have hv : r ∣ c+10*(r-1) := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
  exact ⟨by omega, Nat.minFac_le_of_dvd hn hv⟩


inductive Fund (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | start : Fund q q 0 0 0 0 0 0 1 0
  | change {c v m s e S F M z L y : ℕ} :
    Fund q c v m s e S F M z → L.Coprime 10 → L ∣ 10*y+c → Fund q c v m s e S (F+y) L y
  | retain {c v m s e S F M z r d : ℕ} :
    Fund q c v m s e S F M z → Prior c v r d → r ∣ M →
    Fund q (c+10*(r-1)) (v+d+r) (max m r) (max s (min m r)) e S F M (z+1-r)
  | discard {c v m s e S F M z r d : ℕ} :
    Fund q c v m s e S F M z → Prior c v r d → e < 2 →
    Fund q (c+10*(r-1)) (v+d+r) (max m r) (max s (min m r)) (e+1) (S+r) F 1 0

namespace Fund
variable {q c v m s e S F M z : ℕ}

theorem top (h : Fund q c v m s e S F M z) : TopTwo q c v m s := by
  induction h with
  | start => exact .start
  | change _ _ _ ih => exact ih
  | retain _ hr _ ih | discard _ hr _ ih => exact .step ih hr

theorem bounds (h : Fund q c v m s e S F M z) :
    e ≤ 2 ∧ (e = 0 → S = 0) ∧ (e = 1 → S ≤ m) ∧ S ≤ m+s ∧
    M.Coprime 10 ∧ M ∣ 10*z+c := by
  induction h with
  | start => simp
  | change _ hl hy ih => exact ⟨ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,hl,hy⟩
  | retain _ hr hd ih =>
    have h := ih.2.2.2.2
    exact ⟨ih.1,ih.2.1,by omega,by omega,h.1,(hr.pay h.1 hd h.2).2⟩
  | discard _ hr _ ih =>
    exact ⟨by omega,by omega,by omega,by omega,Nat.coprime_one_left _,one_dvd _⟩


theorem budget (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime) :
    2*v+2*c.minFac+5*z ≤ 2*S+5*F+2*(e+1)*(11*q).sqrt := by
  induction h with
  | start =>
    have := (TopTwo.start (q := q)).prime_bound ho hn
    omega
  | change _ _ _ ih => omega
  | @retain c v m s e S F M z r d h hr hd ih =>
    have hv := h.bounds.2.2.2.2
    have hl := (hr.pay hv.1 hd hv.2).1
    have hh := hr.run_bound
    have h3 : 3 ≤ r := by
      have hodd := (h.top.forget.bounds ho).1
      have hroom := hr.room
      have hn := hr.nontriv
      have hdiv := hr.divisor
      by_contra! hh
      rw [show r = 2 by omega] at hdiv
      omega
    omega
  | @discard c v m s e S F M z r d h hr he ih =>
    have hh := hr.run_bound
    have hnext := (h.top.step hr).prime_bound ho hn
    rw [Nat.mul_add 2 (e+1) 1, Nat.add_mul]
    omega

theorem necessary (h : Fund q c v m s e S F M z) (ho : q%2=1) (hn : ¬q.Prime)
    (hx : c ≤ 12*v) : q ≤ 250*F+300*(11*q).sqrt+2000 := by
  have h1 := h.top.large_rest ho hx
  have h2 := h.budget ho hn
  obtain ⟨he,_,_,hl,_⟩ := h.bounds
  have h3 := Nat.mul_le_mul_right (11*q).sqrt (show 2*(e+1) ≤ 6 by omega)
  omega

end Fund

open OMA.S_oeis_a261310

theorem of_budget
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m s, TopTwo (X n) c v m s →
        ∃ e S F M z, Fund (X n) c v m s e S F M z ∧
          250*F+300*(11*X n).sqrt+2000 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_no_crossing
  intro n hn hc ht
  obtain ⟨c,v,m,s,hr,hx,_⟩ := ht.two_jumps TopTwo.start (by unfold X; omega)
  obtain ⟨e,S,F,M,z,hf,hlt⟩ := h n hn hc c v m s hr
  exact (not_le_of_gt hlt) (hf.necessary (by unfold X; omega) hc hx)

end ZeroSpacing


open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def denom (i : ℕ) := X i / g i

theorem denom_div {i z L : ℕ} (hd : g i ∣ z) (hl : denom i ∣ L) :
    X i ∣ L*z := by
  obtain ⟨s,rfl⟩ := hd
  obtain ⟨t,rfl⟩ := hl
  refine ⟨t*s,?_⟩
  calc
    _ = (X i / g i * g i)*(t*s) := by unfold denom; ring
    _ = X i*(t*s) := by
      rw [Nat.div_mul_cancel (show g i ∣ X i from Nat.gcd_dvd_right _ _)]

theorem ratio_gap {p q u v L : ℕ} (hp : 0 < p) (hpq : p < q) (hu : u ≤ p)
    (hv : 0 < v) (hvu : v ≤ u) (hl : 0 < L) (hu' : p ∣ L*u) (hv' : q ∣ L*v) :
    q ≤ L*((q-p)+(u-v)) := by
  obtain ⟨z,hz⟩ := hu'
  obtain ⟨w,hw⟩ := hv'
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ Nat.mul_pos hl hv : 0 < q*w)
  have hwz : w < z := Nat.lt_of_mul_lt_mul_left (calc
    p*w < q*w := Nat.mul_lt_mul_of_pos_right hpq hw0
    _ = L*v := hw.symm
    _ ≤ L*u := Nat.mul_le_mul_left L hvu
    _ = p*z := hz)
  have hzl : z ≤ L := Nat.le_of_mul_le_mul_left (by
    rw [← hz, mul_comm p]; exact Nat.mul_le_mul_left _ hu) hp
  have he := Nat.mul_le_mul_right (q-p) hzl
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm z q, mul_comm z p] at he
  rw [Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  have hpz := Nat.mul_le_mul_right z hpq.le
  have hpl := Nat.mul_le_mul_left L hpq.le
  have hvu' := Nat.mul_le_mul_left L hvu
  have hq := Nat.mul_le_mul_left q (show w+1 ≤ z from hwz)
  rw [Nat.mul_add,mul_one] at hq
  omega


def ceiling (x m : ℕ) := (x+m-1)/m

theorem ceiling_le {x m d : ℕ} (hm : 0 < m) (h : x ≤ m*d) : ceiling x m ≤ d := by
  apply Nat.le_of_lt_succ
  rw [ceiling,Nat.div_lt_iff_lt_mul hm,Nat.succ_mul,mul_comm d]
  omega

def toll (b i j : ℕ) : ℕ :=
  ceiling (X j) (if i = b then denom j else Nat.lcm (denom i) (denom j))

def endH (b i : ℕ) := if i=b then 0 else H i + g i

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem denom_pos {i : ℕ} (lo : b < i) (hi : i < n) : 0 < denom i :=
  Nat.div_pos (Nat.le_of_dvd (by unfold X; omega : 0 < X i)
    (show g i ∣ X i from Nat.gcd_dvd_right _ _)) (h.pos_g lo hi)

theorem denom_gap {i j : ℕ} (lo : b < i) (ij : i < j) (hi : j < n) :
    X j ≤ Nat.lcm (denom i) (denom j) * (H j - (H i + g i)) := by
  have hu := h.advance lo (ij.trans hi)
  have hv := h.decrease (i := i+1) (by omega) ij hi.le
  have hxi := (h.size lo (ij.trans hi).le).1
  have hxj := (h.size (lo.trans ij) hi.le).1
  have hdiv : g i ∣ a (i+1) :=
    (Nat.dvd_add_iff_left (dvd_refl (g i))).mpr (hu.symm ▸ (Nat.gcd_dvd_left (a i) (X i) : g i ∣ a i))
  have hxx : X i < X j := by unfold X; omega
  rw [show H j - (H i + g i) = (X j-X i)+(a (i+1)-a j) by unfold H; omega]
  exact ratio_gap (by unfold X; omega) hxx (by omega) (Nat.pos_of_ne_zero (h.mid j (lo.trans ij) hi))
    (by omega) (Nat.lcm_pos (h.denom_pos lo (ij.trans hi)) (h.denom_pos (lo.trans ij) hi))
    (denom_div hdiv (Nat.dvd_lcm_left _ _))
    (denom_div (Nat.gcd_dvd_left _ _) (Nat.dvd_lcm_right _ _))


theorem toll_bound {i j : ℕ} (lo : b ≤ i) (ij : i < j) (hi : j < n) :
    toll b i j + endH b i ≤ H j := by
  have hj := lo.trans_lt ij
  have hpos := h.denom_pos hj hi
  rcases lo.eq_or_lt with he | he
  · subst i
    rw [toll,endH,if_pos rfl,if_pos rfl,Nat.add_zero]
    apply ceiling_le hpos
    have hd : g j ∣ H j := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt (h.size hj hi.le).1) hd
    exact calc
      X j = denom j * g j := (Nat.div_mul_cancel (show g j ∣ X j from Nat.gcd_dvd_right _ _)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hle
  · have hgap := h.denom_gap he ij hi
    have hle := ceiling_le (Nat.lcm_pos (h.denom_pos he (ij.trans hi)) hpos) hgap
    have hl := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by unfold X; omega : 0 < X j) hgap)
    rw [toll,endH,if_neg (by omega : i ≠ b),if_neg (by omega : i ≠ b)]
    omega

end Cycle

def selectAt (E : Finset ℕ) (i : ℕ) := i ∈ E ∧ 1 < g i

instance (E : Finset ℕ) (i : ℕ) : Decidable (selectAt E i) := by
  unfold selectAt
  infer_instance

def previousAt (E : Finset ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => b
  | t+1 => if b < t ∧ selectAt E t then t else previousAt E b t

def bills (E : Finset ℕ) (b t : ℕ) :=
  ∑ i ∈ Ico (b+1) t, if selectAt E i then toll b (previousAt E b i) i else 0

def fees (E : Finset ℕ) (b t : ℕ) :=
  ∑ i ∈ Ico (b+1) t, if selectAt E i then min (g i) (C i / g i) else 0

theorem previousAt_base (E : Finset ℕ) {b t : ℕ} (ht : t ≤ b+1) : previousAt E b t = b := by
  induction t with
  | zero => rfl
  | succ t ih => rw [previousAt, if_neg (by omega), ih (by omega)]

theorem previousAt_bound (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    b ≤ previousAt E b t ∧ previousAt E b t < t := by
  induction t, ht using Nat.le_induction with
  | base => rw [previousAt_base E le_rfl]; omega
  | succ t ht ih => rw [previousAt]; split <;> omega


theorem bills_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    bills E b (t+1) = bills E b t + if selectAt E t then toll b (previousAt E b t) t else 0 := by
  unfold bills
  exact sum_Ico_succ_top ht _

theorem fees_succ (E : Finset ℕ) {b t : ℕ} (ht : b < t) :
    fees E b (t+1) = fees E b t + if selectAt E t then min (g t) (C t/g t) else 0 := by
  unfold fees
  exact sum_Ico_succ_top ht _

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem bills_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    bills E b t+H t ≤ 10+11*(t-(b+1))+kept E b t+endH b (previousAt E b t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have hh : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
    simp [hh,bills]; omega
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := (h.hstep ht hi).1
    have hg := h.pos_g ht hi
    rw [bills_succ E ht,next_kept E ht,previousAt]
    by_cases he : selectAt E t
    · rw [if_pos he,if_pos (show b < t ∧ selectAt E t from ⟨ht,he⟩), show endH b t = H t + g t by rw [endH,if_neg (by omega)]]
      have hl := previousAt_bound E ht
      have := h.toll_bound hl.1 hl.2 hi
      omega
    · rw [if_neg he,if_neg (show ¬(b < t ∧ selectAt E t) from fun hx => he hx.2)]
      have hf : 1 < g t → t ∉ E := fun h1 h2 => he ⟨h2,h1⟩
      by_cases ha : 1 < g t
      · rw [if_pos (show 1 < g t ∧ t ∉ E from ⟨ha,hf ha⟩)]; omega
      · rw [if_neg (show ¬(1 < g t ∧ t ∉ E) from fun ht => ha ht.1)]; omega

theorem bills_total (E : Finset ℕ) : bills E b n ≤ 10+11*(n-(b+1))+kept E b n := by
  have hb := h.bills_bound E h.lt le_rfl
  have hp := (previousAt_bound E h.lt).2
  have he : endH b (previousAt E b n) ≤ H n := by
    rw [endH,show H n = X n by simp [H,h.stop]]
    have hx : X (previousAt E b n) ≤ X n := by unfold X; omega
    split
    · omega
    · have ht := (previousAt_bound E h.lt).1
      have hh := h.advance (i := previousAt E b n) (by omega) hp
      have := (h.size (i := previousAt E b n) (by omega) hp.le).1
      unfold H
      omega
  omega



theorem fee_divisor {t : ℕ} (ht : b < t) (hi : t < n) (hg : 1 < g t) :
    1 < min (g t) (C t/g t) ∧ min (g t) (C t/g t) ∣ C t ∧
    C t / g t ≤ 11 * denom t := by
  have hd : g t ∣ C t :=
    dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have hp := h.pos_g ht hi
  have hlt := (h.size ht hi.le).1
  have ha := h.advance ht hi
  have hc : 1 < C t/g t := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    unfold C; omega
  refine ⟨by omega,?_,?_⟩
  · rcases le_total (g t) (C t / g t) with hf | hf
    · rw [min_eq_left hf]; exact hd
    · rw [min_eq_right hf]; exact Nat.div_dvd_of_dvd hd
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [Nat.div_mul_cancel hd,mul_assoc,denom,
      Nat.div_mul_cancel (show g t ∣ X t from Nat.gcd_dvd_right _ _)]
    unfold C; omega

theorem fees_bound (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∀ q, 1 < q → q ∣ C t →
      t-(b+1) + a t % q < kept E b t + fees E b t + q := by
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq _
    simpa [fees,kept] using Nat.mod_lt (a (b+1)) (show 0 < q by omega)
  | succ t ht ih =>
    specialize ih (by omega)
    have hs := h.advance ht hi
    have hg := h.pos_g ht hi
    intro q hq hd
    rw [next_kept E ht,fees_succ E ht]
    by_cases hj : 1 < g t
    · obtain ⟨h1,h2,_⟩ := h.fee_divisor ht hi hj
      specialize ih _ h1 h2
      have := Nat.mod_lt (a (t+1)) (show 0 < q by omega)
      by_cases he : t ∈ E
      · rw [if_pos (show selectAt E t from ⟨he,hj⟩)]; omega
      · rw [if_pos (show 1 < g t ∧ t ∉ E from ⟨hj,he⟩)]; omega
    · have hu : g t=1 := by omega
      have eq : C (t+1) = C t := by unfold C X; omega
      rw [eq] at hd
      specialize ih q hq hd
      have hnd : ¬ q ∣ a t := by
        intro hqv
        have hX := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hqv 10)).mpr hd
        have hh : q ∣ g t := Nat.dvd_gcd hqv hX
        rw [hu] at hh
        have := Nat.eq_one_of_dvd_one hh
        omega
      rw [hu] at hs
      have hmod := dec_mod (u := a (t+1)) hq (hs.symm ▸ hnd)
      rw [hs] at hmod
      omega


theorem fees_total (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    n-(b+1) < kept E b n + fees E b n + B b := by
  have hn : X n ≠ 1 := by unfold X; omega
  have hmin := (Nat.minFac_prime hn).one_lt
  have ht : C n = X n := by simp [C,h.stop]
  have hcap := h.candidate_cap h.lt le_rfl
  rw [ht] at hcap
  have hsq : (X n).minFac ≤ B b :=
    (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by unfold X; omega) hc)).trans (Nat.sqrt_le_sqrt hcap)
  have hh := h.fees_bound E h.lt le_rfl _ hmin (by rw [ht]; exact Nat.minFac_dvd _)
  omega

theorem gap_necessary (E : Finset ℕ) (hc : ¬ (X n).Prime) :
    bills E b n < 11*B b + 12*kept E b n + 11*fees E b n := by
  have := h.bills_total E
  have := h.fees_total E hc
  omega

end Cycle

theorem of_gap_bills
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      ∃ E : Finset ℕ, 11*B b + 12*kept E b n + 11*fees E b n ≤ bills E b n ∨
        2^E.card*(10+22*B b+12*kept E b n) < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,hp,hbad,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  obtain ⟨E,hE|hE⟩ := h b m hl hh hp
  · exact (not_le_of_gt (hh.gap_necessary E hbad)) hE
  · exact (not_le_of_gt hE) (hh.kept_necessary hbad E)
end ZeroSpacing


open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

inductive Word : ℕ → List ℕ → Prop
  | nil (c : ℕ) : Word c []
  | link {c r : ℕ} {l : List ℕ} (hr : 1 < r) (hc : 10 ≤ c)
    (hd : r ∣ c-10) (hp : r.Coprime 10) (tail : Word (c+10*(r-1)) l) : Word c (r::l)

def distance (l : List ℕ) := (l.map (fun r => r-1)).sum

@[simp] theorem distance_nil : distance [] = 0 := rfl

@[simp] theorem distance_cons (r : ℕ) (l : List ℕ) :
    distance (r::l) = r - 1 + distance l := by simp [distance]

namespace Word
variable {c d : ℕ} {l u w : List ℕ}

theorem split (h : Word c (u++l)) : Word c u ∧ Word (c+10*distance u) l := by
  induction u generalizing c with
  | nil => exact ⟨.nil c, by simpa using h⟩
  | cons r u ih =>
    cases h with
    | link hr hc hd hp ht =>
      obtain ⟨h₁,h₂⟩ := ih ht
      exact ⟨.link hr hc hd hp h₁, by rw [distance_cons,Nat.mul_add,← Nat.add_assoc]; exact h₂⟩

theorem cut (h : Word c l) (i : ℕ) : Word c (l.take i) ∧ Word (c+10*distance (l.take i)) (l.drop i) :=
  split (by rw [List.take_append_drop]; exact h)

theorem positive (h : Word c l) (hn : l ≠ []) : 0 < distance l := by
  cases h with
  | nil => contradiction
  | link hr hc hd hp ht => rw [distance_cons]; omega

theorem divides (h : Word c w) (hh : Word (c+10*d) w) :
    ∀ r ∈ w, r ∣ d := by
  induction h with
  | nil => simp
  | @link c r l hr hc hd hp ht ih =>
    cases hh with
    | link _ _ hd' _ ht' =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl|hs
      · have hv := Nat.dvd_sub hd' hd
        rw [show c+10*d-10-(c-10)=10*d by omega] at hv
        exact hp.dvd_of_dvd_mul_left hv
      · exact ih (by rwa [add_right_comm] at ht') s hs


theorem modulus (h : Word c l) (hd : ∀ r ∈ l, r ∣ d) :
    ∃ m, 0 < m ∧ m.Coprime 10 ∧ m ∣ d ∧ ∀ r ∈ l, r ∣ m := by
  induction h with
  | nil => exact ⟨1, by decide,by decide,one_dvd _,by simp⟩
  | @link c r l hr hc hv hp ht ih =>
    obtain ⟨m,hm,ha,hb,he⟩ := ih (fun s hs => hd _ (List.mem_cons_of_mem _ hs))
    refine ⟨r.lcm m,Nat.lcm_pos (by omega) hm,
      (hp.mul_left ha).of_dvd_left (Nat.lcm_dvd_mul _ _),
      Nat.lcm_dvd (hd _ (by simp)) hb,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · exact Nat.dvd_lcm_left _ _
    · exact (he s hs).trans (Nat.dvd_lcm_right _ _)

theorem spend (h : Word c l) {m z : ℕ} (hz : m ∣ 10*z+c)
    (hd : ∀ r ∈ l, r ∣ m) : distance l ≤ z := by
  induction h generalizing z with
  | nil => simp
  | @link c r l hr hc hv hp ht ih =>
    have hy := (hd r (by simp)).trans hz
    have he := Nat.dvd_sub hy hv
    rw [show 10*z+c-(c-10) = 10*(z+1) by omega] at he
    have hle := Nat.le_of_dvd (Nat.succ_pos z) (hp.dvd_of_dvd_mul_left he)
    have hz' : m ∣ 10*(z+1-r)+(c+10*(r-1)) := by
      rwa [show 10*(z+1-r)+(c+10*(r-1))=10*z+c by omega]
    have := ih hz' (fun s hs => hd s (List.mem_cons_of_mem _ hs))
    rw [distance_cons]
    omega

theorem under (h : Word c l) (hd : ∀ r ∈ l, r ∣ d) (hp : 0 < d) : distance l < d := by
  obtain ⟨m,hm,ha,hb,he⟩ := h.modulus hd
  obtain ⟨z,hz,hv⟩ := negative_residue hm ha c
  exact lt_of_le_of_lt (h.spend hv he) (hz.trans_le (Nat.le_of_dvd hp hb))

theorem no_repeat (h : Word c u) (hu : u ≠ []) (h₁ : Word c w)
    (h₂ : Word (c+10*distance u) w) : ¬u ⊆ w :=
  fun hs => lt_irrefl _ (h.under (fun r hr => h₁.divides h₂ r (hs hr)) (h.positive hu))

theorem different {x y : ℕ} (h : Word c (x::y::l)) : x ≠ y := by
  rintro rfl
  have hh := split (u := [x]) (l := x::l) h
  exact hh.1.no_repeat (by simp) hh.1 (split (u := [x]) (l := l) hh.2).1 (by simp)


def tails (S : Finset ℕ) (x : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k+1 => (S.erase x).biUnion fun y => (tails S y k).image (List.cons y)

def windows (S : Finset ℕ) (k : ℕ) :=
  S.biUnion fun x => (tails S x k).image (List.cons x)

theorem count_tails {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (k : ℕ) :
    (tails S x k).card ≤ (S.card-1)^k := by
  induction k generalizing x with
  | zero => simp [tails]
  | succ k ih =>
    rw [tails, pow_succ']
    apply card_biUnion_le.trans
    apply (sum_le_sum (g := fun _ => (S.card-1)^k) (fun y hy =>
      card_image_le.trans (ih (mem_erase.mp hy).2))).trans
    simp [card_erase_of_mem hx]

theorem count_windows (S : Finset ℕ) (k : ℕ) :
    (windows S k).card ≤ S.card*(S.card-1)^k := by
  unfold windows
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => (S.card-1)^k) (fun x hx =>
      card_image_le.trans (count_tails hx k))).trans
  simp

theorem mem_tails {S : Finset ℕ} {x : ℕ} (h : Word c (x::l)) (hs : ∀ y ∈ l, y ∈ S) :
    l ∈ tails S x l.length := by
  induction l generalizing c x with
  | nil => simp [tails]
  | cons y l ih =>
    have hh := h.different
    cases h with
    | link _ _ _ _ ht =>
      rw [List.length_cons,tails]
      exact mem_biUnion.mpr ⟨y,mem_erase.mpr ⟨hh.symm,hs _ (by simp)⟩,mem_image.mpr
        ⟨l,ih ht (fun r hr => hs r (List.mem_cons_of_mem _ hr)),rfl⟩⟩

theorem mem_windows {S : Finset ℕ} {k : ℕ} (h : Word c l) (hs : ∀ y ∈ l, y ∈ S)
    (hl : l.length=k+1) : l ∈ windows S k := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    rw [List.length_cons] at hl
    rw [← Nat.succ.inj hl]
    exact mem_biUnion.mpr ⟨x,hs _ (by simp),mem_image.mpr
      ⟨_,h.mem_tails (fun r hr => hs r (List.mem_cons_of_mem _ hr)),rfl⟩⟩


def window (l : List ℕ) (k i : ℕ) := (l.drop i).take (k+1)

theorem distinct_windows (h : Word c l) {i j k : ℕ} (ij : i < j) (hj : j ≤ l.length)
    (hs : l ⊆ window l k i) : window l k i ≠ window l k j := by
  intro he
  have hh := (h.cut i).2
  have h₁ := (hh.cut (k+1)).1
  have h₂ := hh.cut (j-i)
  have h₃ := (h₂.2.cut (k+1)).1
  rw [List.drop_drop,Nat.add_sub_of_le ij.le] at h₃
  unfold window at he hs
  rw [← he] at h₃
  apply h₂.1.no_repeat _ h₁ h₃
  · exact fun {_} hx => hs (List.drop_subset _ _ (List.take_subset _ _ hx))
  · intro hd
    have := congrArg List.length hd
    rw [List.length_take,List.length_drop,List.length_nil] at this
    omega

def bound : ℕ → ℕ
  | 0 => 0
  | s+1 => bound s + (s+1)*s^(bound s)

theorem size (h : Word c l) (S : Finset ℕ) (hs : ∀ y ∈ l, y ∈ S) :
    l.length ≤ bound S.card := by
  induction eqs : S.card generalizing l c S with
  | zero =>
    have he := card_eq_zero.mp eqs
    cases l with
    | nil => simp
    | cons x l =>
      have := hs x (by simp)
      simp [he] at this
  | succ s ih =>
    let k := bound s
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
      have hh : (window l k i).length ≤ bound s :=
        ih hl (S.erase y) (by
          intro r hr
          refine mem_erase.mpr ⟨?_,hs r (sub i hr)⟩
          rintro rfl
          exact hn hr)
          (by rw [card_erase_of_mem (hs _ hy),eqs]; omega)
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
    rw [card_range,eqs,Nat.add_sub_cancel] at hcard
    rw [bound]
    change l.length ≤ k + (s+1)*s^k
    omega



end Word

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem word {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = K b t ∧
      ∀ r ∈ l, ∃ i, b < i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.nil _, by simp [K],by simp⟩
  | succ t ht ih =>
    obtain ⟨l,hw,hl,he⟩ := ih (by omega)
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
      refine ⟨g t::l,Word.link he' (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_,?_,?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
      · rw [List.length_cons,hl,K,K,J.eq_2 t,if_pos he']; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨t,ht,by omega,he',rfl⟩
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩
    · refine ⟨l,?_,?_,?_⟩
      · rwa [show C (t+1)=C t by unfold C X; omega]
      · rw [hl,K,K,J.eq_2 t,if_neg he',add_zero]
      · intro r hr
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩

theorem bound_by_sizes (S : Finset ℕ) (hs : ∀ i, b < i → i < n → 1 < g i → g i ∈ S) :
    K b n ≤ Word.bound S.card := by
  obtain ⟨l,hw,hl,he⟩ := h.word h.lt le_rfl
  rw [← hl]
  apply hw.size
  intro r hr
  obtain ⟨i,h1,h2,h3,rfl⟩ := he r hr
  exact hs i h1 h2 h3

theorem four_sizes (hk : 28 ≤ K b n) (S : Finset ℕ)
    (hs : ∀ i, b < i → i < n → 1 < g i → g i ∈ S) : 4 ≤ S.card := by
  have hb := h.bound_by_sizes S hs
  by_contra! he
  have ha : Word.bound S.card ≤ 27 := by interval_cases S.card <;> decide
  omega

end Cycle
end ZeroSpacing



open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

theorem size_spacing {i j r : ℕ} (hi : g i = r) (hj : g j = r) (hij : i < j) :
    i+r ≤ j := by
  have di : r ∣ X i := hi ▸ (Nat.gcd_dvd_right (a i) (X i) : g i ∣ X i)
  have dj : r ∣ X j := hj ▸ (Nat.gcd_dvd_right (a j) (X j) : g j ∣ X j)
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hd := Nat.dvd_sub dj di
  rw [show X j-X i = 10*(j-i) by unfold X; omega] at hd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((hx.of_dvd_left di).dvd_of_dvd_mul_left hd)
  omega

def events (b n : ℕ) := (Ico (b+1) n).filter fun i => 1 < g i

def sizes (b n : ℕ) := (events b n).image g

def exceptional (b n : ℕ) := (events b n).filter fun i => T b n < g i

def ordinary (b n : ℕ) := (events b n) \ exceptional b n


variable {b n i : ℕ}

theorem mem_events : i ∈ events b n ↔ (b < i ∧ i < n) ∧ 1 < g i := by
  simp [events]

theorem mem_ordinary : i ∈ ordinary b n ↔ ((b < i ∧ i < n) ∧ 1 < g i) ∧ g i ≤ T b n := by
  simp only [ordinary,exceptional,mem_sdiff,mem_filter,mem_events,not_and,not_lt]
  tauto

theorem unique_exceptional (b n : ℕ) : Set.InjOn g (exceptional b n : Set ℕ) := by
  intro i hi j hj he
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  rw [mem_events] at hi hj
  unfold T at h1 h2
  rcases lt_trichotomy i j with h|h|h
  · have := size_spacing he rfl h; omega
  · exact h
  · have := size_spacing rfl he h; omega

theorem sizes_card (b n : ℕ) :
    (sizes b n).card = (exceptional b n).card + ((ordinary b n).image g).card := by
  have hu : (sizes b n) = (exceptional b n).image g ∪ (ordinary b n).image g := by
    have he : events b n = exceptional b n ∪ ordinary b n := by
      unfold ordinary
      exact (union_sdiff_of_subset (filter_subset _ _)).symm
    rw [sizes,he,image_union]
  have hd : Disjoint ((exceptional b n).image g) ((ordinary b n).image g) := by
    rw [disjoint_left]
    intro r hr ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,hg⟩ := mem_image.mp ha
    have := (mem_filter.mp hi).2
    have := (mem_ordinary.mp hj).2
    omega
  rw [hu,card_union_of_disjoint hd,card_image_of_injOn (unique_exceptional b n)]

theorem ordinary_sum (b n r : ℕ) :
    ∑ i ∈ (ordinary b n).filter (fun j => g j = r), g i ≤ 2*T b n := by
  let S := (ordinary b n).filter (fun j => g j = r)
  have hs (i) (hi : i ∈ S) := mem_filter.mp hi
  suffices S.card*r ≤ 2*T b n by
    calc
      ∑ i ∈ S, g i = ∑ _i ∈ S, r := sum_congr rfl (fun i hi => (hs i hi).2)
      _ ≤ _ := by simpa using this
  by_cases he : S.card = 0
  · rw [he,zero_mul]; omega
  obtain ⟨i,hi,j,hj,_,hd⟩ := spread (R := r) id (S := S) (show S.card-1<S.card by omega)
    (fun i hi j hj => size_spacing (hs i hi).2 (hs j hj).2)
  have hy := mem_ordinary.mp (hs i hi).1
  have hz := mem_ordinary.mp (hs j hj).1
  have := (hs i hi).2
  simp only [id_eq, Nat.mul_sub_right_distrib,one_mul] at hd
  unfold T at *
  omega


theorem ordinary_bound (b n : ℕ) :
    kept (exceptional b n) b n ≤ ((ordinary b n).image g).card*(2*T b n) := by
  have he : kept (exceptional b n) b n = ∑ i ∈ ordinary b n, g i := by
    have hu : ordinary b n = (Ico (b+1) n).filter (fun i => 1 < g i ∧ i ∉ exceptional b n) := by
      ext i
      simp [ordinary,events, and_assoc]
    rw [kept,hu,sum_filter]
  have hh := sum_fiberwise_of_maps_to (s := ordinary b n) (t := (ordinary b n).image g)
    (g := g) (fun i hi => mem_image_of_mem _ hi) g
  rw [he,← hh]
  simpa using sum_le_sum (s := (ordinary b n).image g) (fun r _ => ordinary_sum b n r)

namespace Cycle
variable (h : Cycle b n)
include h

theorem relaxed (E : Finset ℕ) {t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    H t ≤ 2^ignored E t * (10+11*(t-(b+1))+kept E b t) := by
  induction t, ht using Nat.le_induction with
  | base =>
    have he : H (b+1) = 10 := by rw [H,reset h.pos h.start]; unfold X; omega
    rw [he]
    exact le_trans (by omega : 10 ≤ 10+11*(b+1-(b+1))+kept E b (b+1))
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  | succ t ht ih =>
    specialize ih (by omega)
    obtain ⟨he,hle⟩ := h.hstep ht hi
    have hp := Nat.one_le_iff_ne_zero.mpr (Nat.two_pow_pos (ignored E t)).ne'
    rw [next_kept E ht,next_ignored E t]
    rw [show 10+11*(t+1-(b+1))=10+11*(t-(b+1))+11 by omega]
    by_cases hm : t ∈ E
    · rw [if_pos hm,if_neg (show ¬(1 < g t ∧ t ∉ E) from fun ha => ha.2 hm),add_zero,
        pow_succ',mul_assoc, add_right_comm (10+11*(t-(b+1))) 11,Nat.mul_add _ _ 11]
      omega
    · rw [if_neg hm,add_zero (ignored E t)]
      by_cases hj : 1 < g t
      · rw [if_pos ⟨hj,hm⟩,add_add_add_comm,Nat.mul_add _ _ (11+g t)]
        have := Nat.le_mul_of_pos_left (11+g t) hp
        omega
      · rw [if_neg (show ¬(1 < g t ∧ t ∉ E) from fun ha => hj ha.1),add_zero,
          add_right_comm (10+11*(t-(b+1))) 11,Nat.mul_add _ _ 11]
        omega

theorem relaxed_total (E : Finset ℕ) :
    X b ≤ 2^E.card * (10+11*T b n+kept E b n) := by
  have hl : X b ≤ H n := by have := h.lt; rw [H,h.stop]; unfold X; omega
  exact (hl.trans (h.relaxed E h.lt le_rfl)).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (card_filter_le _ _)))


theorem few_values :
    X b ≤ 2^(sizes b n).card * (10+11*T b n) := by
  apply (h.relaxed_total (exceptional b n)).trans
  rw [sizes_card,pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  let s := ((ordinary b n).image g).card
  have hn : s+1 ≤ 2^s := Nat.lt_two_pow_self
  have hh := Nat.mul_le_mul_right (10+11*T b n) hn
  rw [Nat.add_mul,one_mul,Nat.mul_add s,mul_left_comm s] at hh
  have hk := ordinary_bound b n
  change _ ≤ s * (2*T b n) at hk
  rw [mul_left_comm s] at hk
  change _ ≤ 2^s*(10+11*T b n)
  omega

theorem size_bound (hc : ¬ (X n).Prime) :
    X b ≤ 2^(sizes b n).card * (12*(K b n+1))*B b := by
  have hr : T b n ≤ (K b n+1)*B b := h.time_bound hc
  have hpos : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
  have := Nat.le_mul_of_pos_left (B b) (show 0 < K b n+1 by omega)
  apply h.few_values.trans
  rw [mul_assoc,mul_assoc 12]
  exact Nat.mul_le_mul_left _ (by omega)

theorem length_bound :
    K b n ≤ Word.bound (sizes b n).card :=
  h.bound_by_sizes _ (fun _i hi ht hg => mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,ht⟩,hg⟩))

theorem size_product (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) :
    2^100 ≤ 2^(sizes b n).card * (K b n+1) := by
  have hp : 0 < X b := by unfold X; omega
  have hx := h.size_bound hc
  have hs : B b * B b ≤ 12*X b := by
    have hbnd := Nat.sqrt_le (11*X b+10)
    have := h.pos
    unfold B X at *
    omega
  by_contra! hh
  rw [mul_left_comm _ 12] at hx
  have hle : X b ≤ (12*2^100)*B b :=
    hx.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh.le))
  have hm := Nat.mul_le_mul hle hle
  rw [mul_mul_mul_comm (12*2^100)] at hm
  have ha := hm.trans (Nat.mul_le_mul_left _ hs)
  rw [← mul_assoc] at ha
  have hl := Nat.le_of_mul_le_mul_right ha hp
  norm_num at hl
  unfold N₁ at hb
  unfold X at hl
  omega


theorem five_sizes (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) :
    5 ≤ (sizes b n).card := by
  have hm := h.size_product hc hb
  have hh := h.length_bound
  by_contra! hr
  have hle : Word.bound (sizes b n).card ≤ 30502389939975 := by
    interval_cases (sizes b n).card <;> decide +kernel
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show (sizes b n).card ≤ 4 by omega)
  have ht := Nat.mul_le_mul hpow (show K b n + 1 ≤ 30502389939976 by omega)
  exact (by decide : ¬ (2:ℕ)^100 ≤ 2^4*30502389939976) (hm.trans ht)

theorem many_sizes (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) (hk : K b n ≤ 10^9) :
    71 ≤ (sizes b n).card := by
  by_contra! hr
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (sizes b n).card ≤ 70 by omega)) (Nat.add_le_add_right hk 1)
  exact (by decide : ¬ (2:ℕ)^100 ≤ 2^70*(10^9+1)) ((h.size_product hc hb).trans ht)
end Cycle

theorem of_size_product
    (h : ∀ b n, N₁ ≤ b → Cycle b n → (X b).Prime →
      2^(sizes b n).card * (12*(K b n+1))*B b < X b) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,m,hl,hh,hp,hbad,_⟩ := obstruction ⟨n,hn,hz,hc⟩
  exact (not_le_of_gt (h b m hl hh hp)) (hh.size_bound hbad)
end ZeroSpacing



open Finset OMA.S_oeis_a261310
namespace ZeroSpacing

def apart (r s : ℕ) := ¬ r ∣ s ∧ ¬ s ∣ r

theorem spacing_dvd {i j r : ℕ} (hi : r ∣ g i) (hj : r ∣ g j) (hij : i < j) :
    i+r ≤ j := by
  have di : r ∣ X i := hi.trans (Nat.gcd_dvd_right _ _)
  have dj : r ∣ X j := hj.trans (Nat.gcd_dvd_right _ _)
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hd := Nat.dvd_sub dj di
  rw [show X j-X i = 10*(j-i) by unfold X; omega] at hd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((hx.of_dvd_left di).dvd_of_dvd_mul_left hd)
  omega

theorem exceptional_apart {b n i j : ℕ} (hi : i ∈ exceptional b n) (hj : j ∈ exceptional b n)
    (hne : i ≠ j) : apart (g i) (g j) := by
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  rw [mem_events] at hi hj
  unfold T at h1 h2
  constructor
  · intro hd
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := spacing_dvd (dvd_refl _) hd hl; omega
    · have := spacing_dvd hd (dvd_refl _) hl; omega
  · intro hd
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := spacing_dvd hd (dvd_refl _) hl; omega
    · have := spacing_dvd (dvd_refl _) hd hl; omega

theorem kept_threshold {b n t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    kept (exceptional b n) b t ≤ K b t * T b n := by
  induction t, ht using Nat.le_induction with
  | base => simp [kept,K]
  | succ t ht ih =>
    specialize ih (by omega)
    have hj := jmono ht
    rw [next_kept _ ht]
    by_cases hg : 1 < g t
    · rw [show K b (t+1)=K b t+1 by rw [K,K,J.eq_2 t,if_pos hg]; omega,Nat.add_mul,one_mul]
      split
      · rename_i he
        have hu : g t ≤ T b n := le_of_not_gt fun he' =>
          he.2 (mem_filter.mpr ⟨mem_events.mpr ⟨⟨ht,hi⟩,hg⟩,he'⟩)
        omega
      · omega
    · rw [show K b (t+1)=K b t by rw [K,K,J.eq_2 t,if_neg hg,add_zero],
        if_neg (fun hh => hg hh.1),add_zero]
      exact ih

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem threshold_bound (hc : ¬ (X n).Prime) :
    X b ≤ (12*(2^(exceptional b n).card*(K b n+1)^2))*B b := by
  have ht : T b n ≤ (K b n+1)*B b := h.time_bound hc
  have hpos : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
  have hx := kept_threshold h.lt le_rfl
  apply (h.relaxed_total (exceptional b n)).trans
  rw [mul_left_comm 12, mul_assoc]
  apply Nat.mul_le_mul_left
  have hh := Nat.mul_le_mul_left (K b n) ht
  nlinarith only [hx, ht, hh,hpos,Nat.zero_le ((K b n)^2*B b),Nat.zero_le (K b n*B b)]


theorem threshold_sq (hc : ¬ (X n).Prime) :
    X b ≤ (12*(2^(exceptional b n).card*(K b n+1)^2))^2*12 := by
  have hp : 0 < X b := by unfold X; omega
  have hx := h.threshold_bound hc
  have hs : B b ^ 2 ≤ 12*X b := by
    have hbnd := Nat.sqrt_le (11*X b+10)
    have := h.pos
    rw [sq]
    unfold B X at *
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← sq,mul_assoc]
  exact (Nat.pow_le_pow_left hx 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs)

theorem threshold_product (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) :
    2^100 ≤ 2^(exceptional b n).card*(K b n+1)^2 := by
  by_contra! hh
  have hx := (h.threshold_sq hc).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 hh.le) 2))
  norm_num at hx
  unfold N₁ at hb
  unfold X at hx
  omega

theorem threshold_many (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) (hk : K b n ≤ 10^9) :
    41 ≤ (exceptional b n).card := by
  by_contra! hn
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show (exceptional b n).card ≤ 40 by omega)
  have hx := (h.threshold_product hc hb).trans
    (Nat.mul_le_mul hp (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2))
  exact (by decide : ¬ (2:ℕ)^100 ≤ 2^40*(10^9+1)^2) hx

theorem threshold_few (hc : ¬ (X n).Prime) (he : (exceptional b n).card ≤ 2) :
    X b ≤ 2^15*(K b n+1)^4 := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
  calc
    _ ≤ (12*(2^2*(K b n+1)^2))^2*12 := (h.threshold_sq hc).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ hp)) 2))
    _ = 27648*(K b n+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
end Cycle

namespace Word

variable {c r s t : ℕ} {l : List ℕ}

theorem coprime (h : Word c (r::s::l)) : r.Coprime s := by
  cases h with
  | link hr hc hd hp ht =>
    cases ht with
    | link _ _ hd' _ _ =>
      have hv : r ∣ c+10*(r-1) := by
        rw [show c+10*(r-1)=(c-10)+10*r by omega]
        exact dvd_add hd (dvd_mul_left _ _)
      have he := Nat.dvd_sub ((Nat.gcd_dvd_left r s).trans hv)
        ((Nat.gcd_dvd_right r s).trans hd')
      rw [show c+10*(r-1)-(c+10*(r-1)-10)=10 by omega] at he
      exact Nat.eq_one_of_dvd_one (by
        rw [← hp.gcd_eq_one]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) he)

theorem apart_next (h : Word c (r::s::l)) : apart r s := by
  have hx := h.coprime.gcd_eq_one
  cases h with
  | link hr _ _ _ ht =>
    cases ht with
    | link hs _ _ _ _ =>
      exact ⟨fun hd => by rw [Nat.gcd_eq_left hd] at hx; omega,
        fun hd => by rw [Nat.gcd_eq_right hd] at hx; omega⟩


theorem valley (h : Word c (r::s::t::l)) (ha : r ∣ t ∨ t ∣ r) :
    min r t < s := by
  cases h with
  | link hr hc hd hp hw =>
    cases hw with
    | link hs _ _ hp' ht =>
      cases ht with
      | link ht _ hdiv _ _ =>
        have h3 : 3 ≤ s := by
          by_contra! hn
          rw [show s=2 by omega] at hp'
          exact (by decide : ¬ Nat.Coprime 2 10) hp'
        have hmr : min r t ∣ r := by
          rcases ha with h|h
          · rw [min_eq_left (Nat.le_of_dvd (by omega : 0 < t) h)]
          · rw [min_eq_right (Nat.le_of_dvd (by omega : 0 < r) h)]; exact h
        have hmt : min r t ∣ t := by
          rcases ha with h|h
          · rw [min_eq_left (Nat.le_of_dvd (by omega : 0 < t) h)]; exact h
          · rw [min_eq_right (Nat.le_of_dvd (by omega : 0 < r) h)]
        have h1 := Nat.dvd_sub (hmt.trans hdiv) (hmr.trans hd)
        have h2 := Nat.dvd_sub h1 (dvd_mul_of_dvd_right hmr 10)
        rw [show c+10*(r-1)+10*(s-1)-10-(c-10)-10*r=10*(s-2) by omega] at h2
        have := Nat.le_of_dvd (show 0 < s-2 by omega)
          ((hp.of_dvd_left hmr).dvd_of_dvd_mul_left h2)
        omega

def comparable : List ℕ → Prop
  | r::s::t::l => (r ∣ t ∨ t ∣ r) ∧ comparable (s::t::l)
  | _ => True

theorem double {x y : ℕ} (h : x < y) (hc : x ∣ y ∨ y ∣ x) (hp : 0 < x) :
    2*x ≤ y := by
  rcases hc with h1|h1
  · obtain ⟨j,hj⟩ := h1
    have h2 : 2 ≤ j := by
      by_contra! hn
      interval_cases j <;> simp_all
    exact (Nat.mul_le_mul_right x h2).trans (by rw [mul_comm]; exact hj.ge)
  · have := Nat.le_of_dvd hp h1
    omega


theorem next (h : Word c (r::l)) : Word (c+10*(r-1)) l := by
  cases h; assumption

theorem first (h : Word c (r::l)) : 1 < r := by
  cases h; assumption

theorem comparable_tail (u : comparable (r::l)) : comparable l := by
  match l with
  | [] => trivial
  | [_] => trivial
  | _::_::_ => rw [comparable] at u; exact u.2

theorem down (h : Word c (r::s::l)) (u : comparable (r::s::l)) (hd : s < r) :
    2^(r::s::l).length ≤ (2*r)^2 := by
  induction len : l.length using Nat.strong_induction_on generalizing c r s l with
  | h len ih =>
    have hr := h.first
    have hs := h.next.first
    cases l with
    | nil => norm_num; nlinarith
    | cons t l =>
      rw [comparable] at u
      have hst : t < s := by have := h.valley u.1; omega
      have ht := h.next.next.first
      have h2 : 2*t ≤ r := double (by omega) u.1.symm (by omega)
      cases l with
      | nil => norm_num; nlinarith
      | cons w l =>
        have hu := u.2
        rw [comparable] at hu
        have hwt : w < t := by have := h.next.valley hu.1; omega
        have hi := ih l.length (by simp at len; omega) h.next.next hu.2 hwt rfl
        rw [List.length_cons,List.length_cons,pow_succ,pow_succ]
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)) (by
          nlinarith only [Nat.pow_le_pow_left h2 2])

theorem peak {A : ℕ} (h : Word c (r::l)) (u : comparable (r::l))
    (ha : ∀ x ∈ r::l, x ≤ A) : 2^(r::l).length * r^2 ≤ (2*A)^4 := by
  induction len : l.length using Nat.strong_induction_on generalizing c r l with
  | h len ih =>
    have hr := h.first
    have hrA := ha r (by simp)
    have hsA := Nat.pow_le_pow_left hrA 2
    have hA : 1 ≤ A^2 := Nat.one_le_pow 2 _ (by omega)
    cases l with
    | nil =>
      norm_num
      nlinarith only [hsA,Nat.mul_le_mul_left (A^2) hA,Nat.zero_le (A^4)]
    | cons s l =>
      have hs := h.next.first
      have hsa := ha s (by simp)
      have hu : r ≠ s := h.different
      rcases lt_or_gt_of_ne hu with hlt|hgt
      · cases l with
        | nil =>
          norm_num
          nlinarith only [hsA,Nat.mul_le_mul_left (A^2) hA,Nat.zero_le (A^4)]
        | cons t l =>
          have ht := h.next.next.first
          rw [comparable] at u
          rcases lt_or_gt_of_ne h.next.different with hst|hdt
          · have h2 : 2*r ≤ t := double (by omega) u.1 (by omega)
            have hi := ih l.length (by simp at len; omega) h.next.next (comparable_tail u.2)
              (fun x hx => ha x (by simp [hx])) rfl
            rw [List.length_cons,List.length_cons,pow_succ,pow_succ]
            apply le_trans _ hi
            nlinarith only [Nat.mul_le_mul_left (2^(t::l).length) (Nat.pow_le_pow_left h2 2)]
          · have hh := h.next.down u.2 hdt
            rw [List.length_cons,pow_succ]
            apply (Nat.mul_le_mul (Nat.mul_le_mul_right 2 hh) hsA).trans
            nlinarith only [Nat.mul_le_mul_right (A^2) (Nat.pow_le_pow_left hsa 2),Nat.zero_le (A^4)]
      · exact (Nat.mul_le_mul (h.down u hgt) hsA).trans (by
          nlinarith only [Nat.mul_le_mul_right (A^2) hsA,Nat.zero_le (A^4)])



theorem short {A : ℕ} (h : Word c l) (u : comparable l)
    (ha : ∀ x ∈ l, x ≤ A) (hp : 0 < A) : 2^l.length ≤ (2*A)^4 := by
  cases l with
  | nil => simpa using Nat.one_le_pow 4 (2*A) (by omega)
  | cons r l =>
    have := h.first
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (h.peak u ha)

theorem triple (h : Word c l) (hbad : ¬ comparable l) :
    ∃ u v r s t, l = u++r::s::t::v ∧ apart r s ∧ apart s t ∧ apart r t := by
  induction l generalizing c with
  | nil => exact False.elim (hbad trivial)
  | cons r l ih =>
    cases l with
    | nil => exact False.elim (hbad trivial)
    | cons s l =>
      cases l with
      | nil => exact False.elim (hbad trivial)
      | cons t l =>
        rw [comparable] at hbad
        by_cases hc : r ∣ t ∨ t ∣ r
        · obtain ⟨u,v,x,y,z,he,ha⟩ := ih h.next (fun ht => hbad ⟨hc,ht⟩)
          exact ⟨r::u,v,x,y,z,by rw [he]; rfl,ha⟩
        · exact ⟨[],l,r,s,t,rfl,h.apart_next,h.next.apart_next,not_or.mp hc⟩

set_option exponentiation.threshold 512 in
theorem grows (k : ℕ) (hk : 316 ≤ k) : 2^80*(k+1)^16 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hh : (k+1+1)^16 ≤ 2*(k+1)^16 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32^16)
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left (by omega : 32*(k+1+1) ≤ 33*(k+1)) 16).trans
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    rw [pow_succ _ k]
    calc
      _ ≤ 2^80*(2*(k+1)^16) := Nat.mul_le_mul_left _ hh
      _ = 2^80*(k+1)^16*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)
end Word

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem has_triple_or_large (hc : ¬(X n).Prime) (hk : 316 ≤ K b n) :
    3 ≤ (exceptional b n).card ∨
      ∃ l u v r s t, Word (C n) l ∧ l.length = K b n ∧
        (∀ x ∈ l, x ∈ sizes b n) ∧ l = u++r::s::t::v ∧ apart r s ∧ apart s t ∧ apart r t := by
  by_cases hl : 3 ≤ (exceptional b n).card
  · exact .inl hl
  right
  obtain ⟨l,hw,he,hi⟩ := h.word h.lt le_rfl
  have hn : ¬Word.comparable l := by
    intro hu
    have hb := h.threshold_few hc (by omega)
    have bound : ∀ x ∈ l, x ≤ 12*X b := by
      intro x hx
      obtain ⟨i,h1,h2,h3,rfl⟩ := hi x hx
      exact (Nat.le_of_dvd (show 0 < X i by unfold X; omega)
        (show g i ∣ X i from Nat.gcd_dvd_right _ _)).trans (h.size h1 h2.le).2
    have hh := hw.short hu bound (by unfold X; omega)
    rw [he] at hh
    apply (not_le_of_gt (Word.grows _ hk))
    calc
      _ ≤ (2*(12*X b))^4 := hh
      _ ≤ (2*(12*(2^15*(K b n+1)^4)))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)) _
      _ ≤ (2^20*(K b n+1)^4)^4 :=
        Nat.pow_le_pow_left (by rw [← mul_assoc 12,← mul_assoc 2]; exact Nat.mul_le_mul_right _ (by decide)) _
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul]
  obtain ⟨u,v,r,s,t,hh⟩ := hw.triple hn
  refine ⟨l,u,v,r,s,t,hw,he,?_,hh⟩
  intro x hx
  obtain ⟨i,h1,h2,h3,rfl⟩ := hi x hx
  exact mem_image_of_mem _ (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩)


theorem antichain (hc : ¬(X n).Prime) (hk : 316 ≤ K b n) :
    ∃ r ∈ sizes b n, ∃ s ∈ sizes b n, ∃ t ∈ sizes b n,
      apart r s ∧ apart s t ∧ apart r t := by
  rcases h.has_triple_or_large hc hk with he|⟨l,u,v,r,s,t,_,_,hmem,hl,ha⟩
  · obtain ⟨i,hi,j,hj,k,hk,h1,h2,h3⟩ := two_lt_card.mp he
    exact ⟨g i,mem_image_of_mem _ (mem_filter.mp hi).1,g j,mem_image_of_mem _ (mem_filter.mp hj).1,
      g k,mem_image_of_mem _ (mem_filter.mp hk).1,exceptional_apart hi hj h1,
      exceptional_apart hj hk h3,exceptional_apart hi hk h2⟩
  · exact ⟨r,hmem _ (by simp [hl]),s,hmem _ (by simp [hl]),t,hmem _ (by simp [hl]),ha⟩

theorem not_two_chains (hc : ¬(X n).Prime) (hk : 316 ≤ K b n)
    (S U : Set ℕ) (hs : ∀ r ∈ S, ∀ s ∈ S, r ∣ s ∨ s ∣ r)
    (hu : ∀ r ∈ U, ∀ s ∈ U, r ∣ s ∨ s ∣ r) :
    ¬ ∀ t ∈ sizes b n, t ∈ S ∨ t ∈ U := by
  intro hcover
  obtain ⟨r,hr,s,hk',t,ht,a1,a2,a3⟩ := h.antichain hc hk
  have h1 := not_or.mpr a1
  have h2 := not_or.mpr a2
  have h3 := not_or.mpr a3
  rcases hcover r hr with h₁|h₁ <;> rcases hcover s hk' with h₂|h₂
  · exact h1 (hs _ h₁ _ h₂)
  · rcases hcover t ht with h₃|h₃
    · exact h3 (hs _ h₁ _ h₃)
    · exact h2 (hu _ h₂ _ h₃)
  · rcases hcover t ht with h₃|h₃
    · exact h2 (hs _ h₂ _ h₃)
    · exact h3 (hu _ h₁ _ h₃)
  · exact h1 (hu _ h₁ _ h₂)

end Cycle
end ZeroSpacing



open Finset
namespace ZeroSpacing.Word

def place (r t d x : ℕ) :=
  10 ≤ x ∧ r ∣ x ∧ t ∣ x+10*d-10 ∧ d ≠ 1 ∧ r.Coprime 10

instance (r t d x : ℕ) : Decidable (place r t d x) := by unfold place; infer_instance

variable {m r t d x y c D R U : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem place_gap (h : place r t d x) (hh : place r t d y) (hxy : x < y) :
    x + r.lcm t ≤ y := by
  obtain ⟨hx,h1,h2,_⟩ := h
  obtain ⟨hy,h3,h4,_⟩ := hh
  have ht := Nat.dvd_sub h4 h2
  rw [show y+10*d-10-(x+10*d-10)=y-x by omega] at ht
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.lcm_dvd (Nat.dvd_sub h3 h1) ht)
  omega

theorem place_gcd (h : place r t d x) (hd : d < m) : r.gcd t ≤ m := by
  obtain ⟨hx,h1,h2,h3,h4⟩ := h
  have h5 := (Nat.gcd_dvd_left r t).trans h1
  have h6 := (Nat.gcd_dvd_right r t).trans h2
  have h7 := h4.of_dvd_left (Nat.gcd_dvd_left r t)
  by_cases h0 : d = 0
  · have hs := Nat.dvd_sub h5 h6
    rw [show x-(x+10*d-10)=10 by omega] at hs
    have hh := Nat.eq_one_of_dvd_one (by
      rw [← h7.gcd_eq_one]; exact Nat.dvd_gcd (dvd_refl _) hs : (r.gcd t) ∣ 1)
    omega
  · have hs := Nat.dvd_sub h6 h5
    rw [show x+10*d-10-x=10*(d-1) by omega] at hs
    have := Nat.le_of_dvd (show 0 < d-1 by omega) (h7.dvd_of_dvd_mul_left hs)
    omega

def hits (c D r t d : ℕ) := (Ico c (c+10*D)).filter (place r t d)

theorem hits_bound (c D : ℕ) (hd : d < m) :
    ((hits c D r t d).card-1)*(r*t) ≤ 10*D*m := by
  let E := hits c D r t d
  by_cases h : E.card = 0
  · change (E.card-1)*(r*t) ≤ _
    rw [h]; simp
  obtain ⟨x,hx,y,hy,hxy,hz⟩ :=
    spread id (S := E) (R := r.lcm t) (show E.card-1 < E.card by omega)
      (fun i hi j hj => place_gap (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h1 := mem_Ico.mp (mem_filter.mp hx).1
  have h2 := mem_Ico.mp (mem_filter.mp hy).1
  have h3 := place_gcd (mem_filter.mp hx).2 hd
  simp only [id_eq] at hz
  have h4 : (E.card-1)*r.lcm t ≤ 10*D := by omega
  have hh := Nat.mul_le_mul h4 h3
  rw [mul_assoc, Nat.lcm_mul_gcd] at hh
  exact hh


def income (S : Finset ℕ) (m x : ℕ) :=
  ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, if place r t d x then 2*t else 0

def paid (S : Finset ℕ) (m c D : ℕ) :=
  ∑ x ∈ Ico c (c+10*D), income S m x

theorem income_ge (hr : r ∈ S) (ht : t ∈ S) (hd : d < m) (hp : place r t d x) :
    2*t ≤ income S m x := by
  unfold income
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) hr)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) ht)
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hd))
  rw [if_pos hp]

theorem paid_eq (S : Finset ℕ) (m c D : ℕ) :
    paid S m c D = ∑ r ∈ S, ∑ t ∈ S, ∑ d ∈ range m, (hits c D r t d).card*(2*t) := by
  unfold paid income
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

theorem one_hit (c D : ℕ) (hr : U ≤ r) (ht : t ≤ R) (hd : d < m) :
    U*((hits c D r t d).card*(2*t)) ≤ 2*U*R+20*D*m := by
  let k := (hits c D r t d).card
  have hh : (k-1)*(U*t) ≤ 10*D*m :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans (hits_bound c D hd)
  calc
    U*(k*(2*t)) ≤ U*((k-1+1)*(2*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 2*U*t+2*((k-1)*(U*t)) := by ring
    _ ≤ 2*U*R+2*(10*D*m) := Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ hh)
    _ = _ := by ring

theorem paid_le (m c D : ℕ) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*paid S m c D ≤ S.card^2*m*(2*U*R+20*D*m) := by
  rw [paid_eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ S, ∑ _t ∈ S, ∑ _d ∈ range m, (2*U*R+20*D*m) := by
      apply sum_le_sum; intro r hr; rw [Finset.mul_sum]
      apply sum_le_sum; intro t ht; rw [Finset.mul_sum]
      exact sum_le_sum (fun d hd => one_hit c D (hS r hr).1 (hS t ht).2 (mem_range.mp hd))
    _ = _ := by simp only [sum_const,smul_eq_mul,card_range]; ring


theorem not_one (h : Word c l) : distance l ≠ 1 := by
  cases h with
  | nil => simp
  | @link c r l hr _ _ hp _ =>
    rw [distance_cons]
    intro he
    rw [show r=2 by omega] at hp
    exact (by decide : ¬ Nat.Coprime 2 10) hp

theorem front (h : Word c l) (hm : 0 < m) (hs : ∀ r ∈ l, r ∣ m ∨ r ∈ S) :
    distance l < m ∨ ∃ d t v, d < m ∧ d ≠ 1 ∧ t ∈ S ∧
      distance l = d+(t-1)+distance v ∧ v.length < l.length ∧ v ⊆ l ∧
      Word (c+10*d) (t::v) := by
  by_cases he : ∃ t ∈ l, ¬ t ∣ m
  · obtain ⟨u,t,v,hu,ht,hl⟩ : ∃ u t v, (∀ r ∈ u, r ∣ m) ∧ ¬t ∣ m ∧ l=u++t::v := by
      clear h hs
      induction l with
      | nil => simp at he
      | cons x l ih =>
        by_cases hx : x ∣ m
        · obtain ⟨u,t,v,hu,ht,hl⟩ := ih (by simpa [hx] using he)
          refine ⟨x::u,t,v,?_,ht,by rw [hl]; rfl⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · exact hx
          · exact hu _ hr
        · exact ⟨[],x,l,by simp,hx,rfl⟩
    subst l
    obtain ⟨h1,h2⟩ := h.split
    exact .inr ⟨distance u,t,v,h1.under hu hm,h1.not_one,(hs _ (by simp)).resolve_left ht,
      by simp [distance,add_assoc],by simp; omega,
      fun {_} hx => by simp [hx],h2⟩
  · exact .inl (h.under (fun t ht => not_not.mp (fun hnd => he ⟨t,ht,hnd⟩)) hm)

theorem paid_split (S : Finset ℕ) (m c d D : ℕ) :
    paid S m c (d+D) = paid S m c d + paid S m (c+10*d) D := by
  unfold paid
  rw [Nat.mul_add,← add_assoc]
  exact (sum_Ico_consecutive _ (by omega) (by omega)).symm

theorem previous_dvd (h : Word c (t::l)) : t ∣ c+10*(t-1) := by
  cases h with
  | link hr hc hd _ _ =>
    rw [show c+10*(t-1) = c-10+10*t by omega]
    exact dvd_add hd (dvd_mul_left _ _)

theorem paid_after (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + paid S m c (distance l) := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r with
  | h len ih =>
    rcases h.front hm hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      have he : place r t d c := ⟨hc,hd,ht',h2,hp⟩
      have hh := ih v.length (by omega) hv (fun z hz => hs z (h6 hz)) h3
        (by omega) hp' hd' rfl
      have ha : 2*t ≤ paid S m c (d+(t-1)) :=
        (income_ge hr h3 h1 he).trans (single_le_sum (f := income S m)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      have := hs' t h3
      rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
      omega


theorem paid_total (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+paid S m c (distance l) := by
  rcases h.front hm hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  cases hw with
  | link ht hc ht' hp hv =>
    have hh := hv.paid_after hm (fun z hz => hs z (h6 hz)) (fun y hy => (hs' y hy).1) h3
      (by omega) hp hd'
    have := hs' t h3
    rw [h4,paid_split,Nat.mul_add 10 d,← add_assoc c]
    omega

theorem paired_bound (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U) :
    U*distance l ≤ U*(2*m+R)+S.card^2*m*(2*U*R+20*distance l*m) := by
  have hb := h.paid_total hm hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  apply (Nat.mul_le_mul_left U hb).trans
  rw [Nat.mul_add]
  exact Nat.add_le_add_left (paid_le m c (distance l) hs') _

theorem separated_bound (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 40*S.card^2*m^2 ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  have hh := h.paired_bound hm hs hs' hu
  nlinarith only [hh,Nat.mul_le_mul_right (distance l) ha]

end ZeroSpacing.Word



open Finset
namespace ZeroSpacing.Word
variable {m i s A R t c d B : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem peel (hm : 0 < m) (h0 : m ≤ A^(4^i)) (ha : 40*(s+1)^2 ≤ A)
    (hi : i+S.card ≤ s) (hs : ∀ r ∈ S, 1 < r) :
    ∃ M : ℕ, 0 < M ∧ M ≤ A^(4^s) ∧ m ∣ M ∧
      ∃ V : Finset ℕ, V ⊆ S ∧ (∀ r ∈ S, r ∣ M ∨ r ∈ V) ∧ ∀ r ∈ V, A*M^2 ≤ r := by
  have hp : 0 < A := lt_of_lt_of_le (by positivity) ha
  induction len : S.card using Nat.strong_induction_on generalizing S m i with
  | h len ih =>
    by_cases he : ∃ r ∈ S, r < A*m^2
    · obtain ⟨r,hr,hl⟩ := he
      have he := card_erase_of_mem hr
      have hv := card_pos.mpr ⟨r,hr⟩
      have ht := hs r hr
      have h1 : m*r ≤ A^(4^(i+1)) := by
        calc
          _ ≤ m*(A*m^2) := Nat.mul_le_mul_left _ hl.le
          _ = A*m^3 := by ring
          _ ≤ A*(A^(4^i))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h0 _)
          _ = A^(1+4^i*3) := by rw [← pow_mul,pow_add,pow_one]
          _ ≤ _ := Nat.pow_le_pow_right hp (by rw [pow_succ]; have := Nat.one_le_pow i 4 (by omega); omega)
      obtain ⟨M,h2,h3,h4,V,h5,h6,h7⟩ := ih (S.erase r).card (by omega) (S := S.erase r)
        (Nat.mul_pos hm (by omega)) h1 (by omega) (fun t ht => hs t (mem_erase.mp ht).2) rfl
      refine ⟨M,h2,h3,(dvd_mul_right m r).trans h4,V,h5.trans (erase_subset _ _),?_,h7⟩
      intro t ht
      by_cases hrt : t = r
      · subst t; exact .inl ((dvd_mul_left r m).trans h4)
      · exact h6 t (mem_erase.mpr ⟨hrt,ht⟩)
    · refine ⟨m,hm,h0.trans (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right (by decide : 0 < 4)
        (by omega))),dvd_refl _,S,Subset.rfl,fun _ hr => .inr hr,?_⟩
      exact fun r hr => le_of_not_gt (fun h => he ⟨r,hr,h⟩)


theorem bounded_shift (h : Word c l) (hp : 0 < R)
    (hs : ∀ r ∈ S, 1 < r ∧ r ≤ R) (hl : ∀ r ∈ l, r ∈ S)
    (ha : 40*(S.card+1)^2 ≤ A) : distance l ≤ A^(4^S.card+1)*R := by
  have ha1 : 40 ≤ A := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (S.card+1)^2)).trans ha
  have ha0 : 0 < A := by omega
  obtain ⟨m,hm,h0,_,V,hv,h1,h2⟩ := peel (i := 0) (m := 1) (S := S) (by decide)
    (by simp; omega) ha (by omega) (fun r hr => (hs r hr).1)
  have hn : 40*(V.card+1)^2 ≤ A := le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (card_le_card hv) _) _)) ha
  have hu : m ≤ A*m^2 := by
    have := Nat.le_mul_of_pos_left (m^2) ha0
    nlinarith
  have hx := h.separated_bound hm (fun r hr => h1 _ (hl r hr))
    (fun r hr => ⟨h2 _ hr,(hs r (hv hr)).2⟩) hu
    (Nat.mul_le_mul_right _ (by nlinarith only [hn,Nat.zero_le V.card]))
  apply hx.trans
  rw [pow_succ A,mul_comm _ A]
  apply le_trans _ (Nat.mul_le_mul_right R (Nat.mul_le_mul_left A h0))
  have hle : 6+4*V.card^2 ≤ A := by nlinarith only [hn,Nat.zero_le V.card]
  have h3 := Nat.le_mul_of_pos_right m hp
  have h4 := Nat.le_mul_of_pos_left R hm
  nlinarith only [Nat.mul_le_mul_right (m*R) hle,h3,h4]

theorem count_distance (l : List ℕ) (r : ℕ) : l.count r*(r-1) ≤ distance l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x=r
    · subst x; rw [List.count_cons_self, Nat.add_mul, one_mul,distance_cons]; omega
    · rw [List.count_cons_of_ne hx,distance_cons]; omega

theorem divide_at (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ B) :
    l.length+1 ≤ (l.count R+1)*B := by
  induction len : l.length using Nat.strong_induction_on generalizing c l with
  | h len ih =>
    rw [← len]
    by_cases hm : R ∈ l
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem hm
      rw [List.length_append,List.length_cons] at len ⊢
      obtain ⟨hu,hv⟩ := h.split
      have hl1 := ih u.length (by omega) hu (fun x hx => hl _ (by simp [hx])) rfl
      have hl2 := ih v.length (by omega) hv.next (fun x hx => hl _ (by simp [hx])) rfl
      rw [List.count_append,List.count_cons_self,
        show u.count R + (v.count R+1)+1 = (u.count R+1)+(v.count R+1) by omega,Nat.add_mul]
      omega
    · rw [List.count_eq_zero_of_not_mem hm,zero_add,one_mul]
      exact hb h (fun x hx => mem_erase.mpr ⟨by rintro rfl; exact hm hx,hl x hx⟩)



theorem double_exp (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hs : ∀ x ∈ S, 1 < x) (ha : 40*(S.card+1)^2 ≤ A) :
    l.length+1 ≤ A^(4^(S.card+1)) := by
  have hp : 40 ≤ A := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) ha
  have ha0 : 0 < A := by omega
  induction idx : S.card using Nat.strong_induction_on generalizing S l c with
  | h idx ih =>
    rw [← idx]
    by_cases he : S.Nonempty
    · let R := S.max' he
      have hr : R ∈ S := max'_mem S he
      have hR := hs R hr
      have h1 : l.count R < A^(4^S.card+2) := by
        let C := A^(4^S.card+1)
        have h2 : distance l ≤ C*R := h.bounded_shift (by omega)
          (fun r h => ⟨hs _ h,le_max' S r h⟩) hl ha
        have h3 := (count_distance l R).trans h2
        have h4 : l.count R ≤ 2*C := by
          apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < R-1)
          apply h3.trans
          rw [mul_comm 2, mul_assoc]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ A (4^S.card+1), mul_comm]
        exact h4.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega : 2 < A) (by positivity))
      have h5 : (S.erase R).card+1=S.card := by
        rw [card_erase_of_mem hr]
        have := card_pos.mpr he; omega
      have h6 : l.length+1 ≤ (l.count R+1)*A^(4^S.card) := by
        apply h.divide_at hl
        intro d u hw hu
        rw [← h5]
        apply ih (S.erase R).card (by omega) hw hu
          (fun x hx => hs _ (mem_erase.mp hx).2) _ rfl
        rw [h5]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans ha
      apply h6.trans
      calc
        _ ≤ A^(4^S.card+2)*A^(4^S.card) := Nat.mul_le_mul_right _ h1
        _ = A^(4^S.card+2+4^S.card) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right ha0 (by
          rw [pow_succ 4]; have := Nat.one_le_pow S.card 4 (by omega); omega)
    · cases l with
      | nil => exact Nat.one_le_pow _ _ ha0
      | cons x l => exact False.elim (he ⟨x,hl _ (by simp)⟩)

end ZeroSpacing.Word

namespace ZeroSpacing.Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem double_count : K b n+1 ≤ (40*((sizes b n).card+1)^2)^(4^((sizes b n).card+1)) := by
  obtain ⟨l,hw,he,hi⟩ := h.word h.lt le_rfl
  rw [← he]
  apply hw.double_exp _ _ le_rfl
  · intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hi r hr
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩)
  · intro r hr
    obtain ⟨i,h1,rfl⟩ := mem_image.mp hr
    exact (mem_events.mp h1).2

theorem size_upper (hc : ¬(X n).Prime) :
    X b ≤ 1728*(2^(sizes b n).card*(K b n+1))^2 := by
  have hp : 0 < X b := by unfold X; omega
  have hs : B b ^ 2 ≤ 12*X b := by
    have hsq := Nat.sqrt_le (11*X b+10)
    have := h.pos
    rw [sq]; unfold B X at *; omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← sq]
  apply (Nat.pow_le_pow_left (h.size_bound hc) 2).trans
  rw [mul_pow]
  exact le_trans (Nat.mul_le_mul_left _ hs) (by ring_nf; exact le_rfl)

end ZeroSpacing.Cycle



open OMA.S_oeis_a261310
namespace ZeroSpacing.Power

def pattern : List ℕ → ℕ → ℕ → Prop
  | [], _, n => n=1
  | e::l, B, n => ∃ p v, p.Prime ∧ B < p ∧ v < p ∧ pattern l B v ∧ n=p^e*v

structure Weighted (E u W n : ℕ) : Prop where
  total : n ≡ (10^u)^W [MOD F E]
  parts : ∀ d, d ∣ n → ∃ i ≤ W, d ≡ (10^u)^i [MOD F E] ∧
    (i=0 → d=1) ∧ (i=W → d=n)

variable {E u W V n m p b B : ℕ}

theorem Weighted.unit (E u : ℕ) : Weighted E u 0 1 := by
  constructor
  · simp; rfl
  · intro d hd
    obtain rfl := Nat.eq_one_of_dvd_one hd
    exact ⟨0,le_rfl,by simp; rfl,by simp⟩

theorem Weighted.times (hn : Weighted E u W n) (hm : Weighted E u V m) :
    Weighted E u (W+V) (n*m) := by
  constructor
  · rw [pow_add]; exact hn.total.mul hm.total
  · intro d hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i,hi,h1,h2,h3⟩ := hn.parts _ hx
    obtain ⟨j,hj,h4,h5,h6⟩ := hm.parts _ hy
    refine ⟨i+j,by omega,by rw [pow_add]; exact h1.mul h4,?_,?_⟩
    · intro he; rw [h2 (by omega),h5 (by omega),one_mul]
    · intro he; rw [h3 (by omega),h6 (by omega)]

theorem Weighted.power {a : ℕ} (hp : p.Prime) (ha : 0 < a) (b : ℕ)
    (hc : p ≡ (10^u)^a [MOD F E]) : Weighted E u (a*b) (p^b) := by
  constructor
  · rw [pow_mul]; exact hc.pow _
  · intro d hd
    obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
    refine ⟨a*j,Nat.mul_le_mul_left _ hj, by rw [pow_mul]; exact hc.pow _,?_,?_⟩
    · intro he; rw [show j=0 from (Nat.eq_of_mul_eq_mul_left ha (he.trans (Nat.mul_zero a).symm)),pow_zero]
    · intro he; rw [Nat.eq_of_mul_eq_mul_left ha he]


theorem auxiliary_prime (E u B : ℕ) : ∃ p > B, p.Prime ∧
    p ≡ 1 [MOD 60] ∧ p ≡ (10^u)^2 [MOD F E] := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder (coprime E).symm 1 ((10^u)^2)
  have h1 := coprime_transfer hz (Nat.coprime_one_left _)
  have h2 := coprime_transfer hz'
    ((((coprime E).symm.of_dvd_left (by decide : 10 ∣ 60)).pow_left u).pow_left 2)
  have hf := positive E
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq B (by positivity) (h1.mul_right h2)
  exact ⟨p,hp,hpr,(he.of_dvd (dvd_mul_right _ _)).trans hz,(he.of_dvd (dvd_mul_left _ _)).trans hz'⟩

theorem pattern_tail (l : List ℕ) (E u B : ℕ) :
    ∃ n, pattern l B n ∧ Weighted E u (2*l.sum) n ∧ n ≡ 1 [MOD 60] := by
  induction l with
  | nil => exact ⟨1,rfl,by simpa using Weighted.unit E u,Nat.ModEq.refl _⟩
  | cons e l ih =>
    obtain ⟨v,hv,hw,h1⟩ := ih
    obtain ⟨p,hp,hpr,h2,h3⟩ := auxiliary_prime E u (B+v)
    refine ⟨p^e*v,⟨p,v,hpr,by omega,by omega,hv,rfl⟩,?_,?_⟩
    · rw [List.sum_cons,Nat.mul_add]
      exact (Weighted.power hpr (by decide : 0 < 2) e h3).times hw
    · simpa using (h2.pow e).mul h1

theorem weighted_exclusion {e N : ℕ} (he : 0 < e) (hu : Odd u) (hi : e*u ≡ 1 [MOD 2^e])
    (hw : Weighted e u e N) (hn : 6 ≤ n) (hx : X (n-1) = N)
    (h3 : 3 ∣ X n) : a n ≠ 0 := by
  intro hz
  have hrough : ∀ d, 1 < d → d < 3 → ¬ d ∣ X (n-1) := by
    intro d h h'
    rw [show d=2 by omega]
    unfold X
    omega
  obtain ⟨d,hd,hd',hdvd,hc⟩ := terminal_condition hn (by decide : 1 < 3) hn h3 hrough hz
  rw [hx] at hd' hdvd
  obtain ⟨i,hle,hp,h0,hN⟩ := hw.parts _ hdvd
  have hit : i < e := by omega
  obtain ⟨q,hq,hqf,hqd⟩ := blocked (e := e) hu (Nat.ModEq.refl (10^u)) (by omega : 0 < i) hit
  have hd1 := ((hp.add_right 1).dvd_iff hqf).mpr hqd
  have h10 : 10 ≤ N := by unfold X at hx; omega
  have hf := (Nat.modEq_iff_dvd' h10).mp
    (hw.total.trans (residue he hi (Nat.ModEq.refl (10^u)))).symm
  have hq' : q ∣ X (n-2) := by
    rw [show X (n-2)=N-10 by unfold X at *; omega]
    exact hqf.trans hf
  have := Nat.dvd_gcd hd1 hq'
  rw [hc.gcd_eq_one] at this
  have := Nat.eq_one_of_dvd_one this
  omega


theorem patterned {e : ℕ} (he : Odd e) (l : List ℕ) (B : ℕ) :
    ∃ n > B, n % 2 = 0 ∧ 3 ∣ X n ∧ pattern (e::l) B (X (n-1)) ∧ a n ≠ 0 := by
  let E := e + 2*l.sum
  have hoe : Odd E := by
    obtain ⟨m,hm⟩ := he
    exact ⟨m+l.sum,by unfold E; omega⟩
  obtain ⟨u,hu,hi⟩ := inverse hoe
  obtain ⟨v,hv,hw,hm⟩ := pattern_tail l E u B
  obtain ⟨p,hp,hpr,h59,hr⟩ := getprime (e := E) (u := u) (10*B+60+v)
  have hd : 60 ∣ p+1 := by unfold Nat.ModEq at h59; omega
  have hd' : 60 ∣ p^e+1 := hd.trans (by simpa using he.nat_add_dvd_pow_add_pow p 1)
  have hne : e ≠ 0 := by rintro rfl; simp at he
  let N := p^e*v
  have hnv : 0 < v := by unfold Nat.ModEq at hm; omega
  have hpe : p ≤ p^e := by simpa using Nat.pow_le_pow_right hpr.pos (show 1 ≤ e by omega)
  have hN : p ≤ N := hpe.trans (Nat.le_mul_of_pos_right _ hnv)
  have hn60 : 60 ∣ N+1 := by
    have hm' : N+1 ≡ p^e+1 [MOD 60] := by
      simpa [N] using (hm.mul_left (p^e)).add_right 1
    exact (hm'.dvd_iff (dvd_refl _)).mpr hd'
  have hw' : Weighted E u E N := by
    have heq : p ≡ (10^u)^1 [MOD F E] := by rw [pow_one]; exact hr
    have he' := (Weighted.power hpr (by decide : 0 < 1) e heq).times hw
    rwa [one_mul] at he'
  let n := (N+1)/10
  have hn : 6 ≤ n := by unfold n; omega
  have hx : X (n-1) = N := by unfold X n; omega
  have h3 : 3 ∣ X n := by unfold X n; omega
  refine ⟨n,by unfold n; omega,by unfold n; omega,h3,?_,
    weighted_exclusion (by unfold E; omega) hu hi hw' hn hx h3⟩
  rw [hx]
  exact ⟨p,v,hpr,by omega,by omega,hv,rfl⟩

end ZeroSpacing.Power



open OMA.S_oeis_a261310

namespace Verify

theorem appendClear {t v i j : ℕ} (h : Clear t v i) (h' : Clear (t+i) (v-i) j) :
    Clear t v (i+j) := by
  intro x hx
  by_cases he : x < i
  · exact h x he
  · have h1 := h' (x-i) (by omega)
    rwa [show v-i-(x-i) = v-x by omega,show t+i+(x-i)=t+x by omega] at h1

theorem p2243 : Nat.Prime 2243 := luc 2243 2 [2, 19, 59] ⟨p2, p19, p59, trivial⟩ (by decide +kernel)
theorem p2749 : Nat.Prime 2749 := luc 2749 6 [2, 2, 3, 229] ⟨p2, p2, p3, p229, trivial⟩ (by decide +kernel)
theorem p3449 : Nat.Prime 3449 := luc 3449 3 [2, 2, 2, 431] ⟨p2, p2, p2, p431, trivial⟩ (by decide +kernel)
theorem p3499 : Nat.Prime 3499 := luc 3499 2 [2, 3, 11, 53] ⟨p2, p3, p11, p53, trivial⟩ (by decide +kernel)
theorem p3673 : Nat.Prime 3673 := luc 3673 5 [2, 2, 2, 3, 3, 3, 17] ⟨p2, p2, p2, p3, p3, p3, p17, trivial⟩ (by decide +kernel)
theorem p3911 : Nat.Prime 3911 := luc 3911 13 [2, 5, 17, 23] ⟨p2, p5, p17, p23, trivial⟩ (by decide +kernel)
theorem p3917 : Nat.Prime 3917 := luc 3917 2 [2, 2, 11, 89] ⟨p2, p2, p11, p89, trivial⟩ (by decide +kernel)
theorem p4337 : Nat.Prime 4337 := luc 4337 3 [2, 2, 2, 2, 271] ⟨p2, p2, p2, p2, p271, trivial⟩ (by decide +kernel)
theorem p4463 : Nat.Prime 4463 := luc 4463 5 [2, 23, 97] ⟨p2, p23, p97, trivial⟩ (by decide +kernel)
theorem p4637 : Nat.Prime 4637 := luc 4637 2 [2, 2, 19, 61] ⟨p2, p2, p19, p61, trivial⟩ (by decide +kernel)
theorem p5471 : Nat.Prime 5471 := luc 5471 7 [2, 5, 547] ⟨p2, p5, p547, trivial⟩ (by decide +kernel)
theorem p5483 : Nat.Prime 5483 := luc 5483 2 [2, 2741] ⟨p2, p2741, trivial⟩ (by decide +kernel)
theorem p5503 : Nat.Prime 5503 := luc 5503 3 [2, 3, 7, 131] ⟨p2, p3, p7, p131, trivial⟩ (by decide +kernel)
theorem p5507 : Nat.Prime 5507 := luc 5507 2 [2, 2753] ⟨p2, p2753, trivial⟩ (by decide +kernel)
theorem p5743 : Nat.Prime 5743 := luc 5743 10 [2, 3, 3, 11, 29] ⟨p2, p3, p3, p11, p29, trivial⟩ (by decide +kernel)
theorem p5857 : Nat.Prime 5857 := luc 5857 7 [2, 2, 2, 2, 2, 3, 61] ⟨p2, p2, p2, p2, p2, p3, p61, trivial⟩ (by decide +kernel)
theorem p6353 : Nat.Prime 6353 := luc 6353 3 [2, 2, 2, 2, 397] ⟨p2, p2, p2, p2, p397, trivial⟩ (by decide +kernel)
theorem p6661 : Nat.Prime 6661 := luc 6661 6 [2, 2, 3, 3, 5, 37] ⟨p2, p2, p3, p3, p5, p37, trivial⟩ (by decide +kernel)
theorem p6899 : Nat.Prime 6899 := luc 6899 2 [2, 3449] ⟨p2, p3449, trivial⟩ (by decide +kernel)
theorem p6911 : Nat.Prime 6911 := luc 6911 7 [2, 5, 691] ⟨p2, p5, p691, trivial⟩ (by decide +kernel)
theorem p6983 : Nat.Prime 6983 := luc 6983 5 [2, 3491] ⟨p2, p3491, trivial⟩ (by decide +kernel)
theorem p8263 : Nat.Prime 8263 := luc 8263 3 [2, 3, 3, 3, 3, 3, 17] ⟨p2, p3, p3, p3, p3, p3, p17, trivial⟩ (by decide +kernel)
theorem p8527 : Nat.Prime 8527 := luc 8527 5 [2, 3, 7, 7, 29] ⟨p2, p3, p7, p7, p29, trivial⟩ (by decide +kernel)
theorem p8707 : Nat.Prime 8707 := luc 8707 5 [2, 3, 1451] ⟨p2, p3, p1451, trivial⟩ (by decide +kernel)
theorem p9643 : Nat.Prime 9643 := luc 9643 2 [2, 3, 1607] ⟨p2, p3, p1607, trivial⟩ (by decide +kernel)
theorem p9689 : Nat.Prime 9689 := luc 9689 3 [2, 2, 2, 7, 173] ⟨p2, p2, p2, p7, p173, trivial⟩ (by decide +kernel)
theorem p10061 : Nat.Prime 10061 := luc 10061 3 [2, 2, 5, 503] ⟨p2, p2, p5, p503, trivial⟩ (by decide +kernel)
theorem p11171 : Nat.Prime 11171 := luc 11171 2 [2, 5, 1117] ⟨p2, p5, p1117, trivial⟩ (by decide +kernel)
theorem p12239 : Nat.Prime 12239 := luc 12239 13 [2, 29, 211] ⟨p2, p29, p211, trivial⟩ (by decide +kernel)
theorem p12583 : Nat.Prime 12583 := luc 12583 5 [2, 3, 3, 3, 233] ⟨p2, p3, p3, p3, p233, trivial⟩ (by decide +kernel)
theorem p12973 : Nat.Prime 12973 := luc 12973 14 [2, 2, 3, 23, 47] ⟨p2, p2, p3, p23, p47, trivial⟩ (by decide +kernel)
theorem p13799 : Nat.Prime 13799 := luc 13799 7 [2, 6899] ⟨p2, p6899, trivial⟩ (by decide +kernel)
theorem p13903 : Nat.Prime 13903 := luc 13903 3 [2, 3, 7, 331] ⟨p2, p3, p7, p331, trivial⟩ (by decide +kernel)
theorem p13967 : Nat.Prime 13967 := luc 13967 5 [2, 6983] ⟨p2, p6983, trivial⟩ (by decide +kernel)
theorem p13997 : Nat.Prime 13997 := luc 13997 2 [2, 2, 3499] ⟨p2, p2, p3499, trivial⟩ (by decide +kernel)
theorem p14197 : Nat.Prime 14197 := luc 14197 11 [2, 2, 3, 7, 13, 13] ⟨p2, p2, p3, p7, p13, p13, trivial⟩ (by decide +kernel)
theorem p16061 : Nat.Prime 16061 := luc 16061 12 [2, 2, 5, 11, 73] ⟨p2, p2, p5, p11, p73, trivial⟩ (by decide +kernel)
theorem p16447 : Nat.Prime 16447 := luc 16447 3 [2, 3, 2741] ⟨p2, p3, p2741, trivial⟩ (by decide +kernel)
theorem p16607 : Nat.Prime 16607 := luc 16607 5 [2, 19, 19, 23] ⟨p2, p19, p19, p23, trivial⟩ (by decide +kernel)
theorem p16921 : Nat.Prime 16921 := luc 16921 17 [2, 2, 2, 3, 3, 5, 47] ⟨p2, p2, p2, p3, p3, p5, p47, trivial⟩ (by decide +kernel)
theorem p17519 : Nat.Prime 17519 := luc 17519 13 [2, 19, 461] ⟨p2, p19, p461, trivial⟩ (by decide +kernel)
theorem p18311 : Nat.Prime 18311 := luc 18311 13 [2, 5, 1831] ⟨p2, p5, p1831, trivial⟩ (by decide +kernel)
theorem p18617 : Nat.Prime 18617 := luc 18617 3 [2, 2, 2, 13, 179] ⟨p2, p2, p2, p13, p179, trivial⟩ (by decide +kernel)
theorem p19379 : Nat.Prime 19379 := luc 19379 2 [2, 9689] ⟨p2, p9689, trivial⟩ (by decide +kernel)
theorem p19457 : Nat.Prime 19457 := luc 19457 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p19, trivial⟩ (by decide +kernel)
theorem p20123 : Nat.Prime 20123 := luc 20123 2 [2, 10061] ⟨p2, p10061, trivial⟩ (by decide +kernel)
theorem p20143 : Nat.Prime 20143 := luc 20143 5 [2, 3, 3, 3, 373] ⟨p2, p3, p3, p3, p373, trivial⟩ (by decide +kernel)
theorem p20297 : Nat.Prime 20297 := luc 20297 3 [2, 2, 2, 43, 59] ⟨p2, p2, p2, p43, p59, trivial⟩ (by decide +kernel)
theorem p21673 : Nat.Prime 21673 := luc 21673 10 [2, 2, 2, 3, 3, 7, 43] ⟨p2, p2, p2, p3, p3, p7, p43, trivial⟩ (by decide +kernel)
theorem p22003 : Nat.Prime 22003 := luc 22003 2 [2, 3, 19, 193] ⟨p2, p3, p19, p193, trivial⟩ (by decide +kernel)
theorem p22469 : Nat.Prime 22469 := luc 22469 2 [2, 2, 41, 137] ⟨p2, p2, p41, p137, trivial⟩ (by decide +kernel)
theorem p24061 : Nat.Prime 24061 := luc 24061 10 [2, 2, 3, 5, 401] ⟨p2, p2, p3, p5, p401, trivial⟩ (by decide +kernel)
theorem p24631 : Nat.Prime 24631 := luc 24631 3 [2, 3, 5, 821] ⟨p2, p3, p5, p821, trivial⟩ (by decide +kernel)
theorem p25439 : Nat.Prime 25439 := luc 25439 7 [2, 7, 23, 79] ⟨p2, p7, p23, p79, trivial⟩ (by decide +kernel)
theorem p25951 : Nat.Prime 25951 := luc 25951 3 [2, 3, 5, 5, 173] ⟨p2, p3, p5, p5, p173, trivial⟩ (by decide +kernel)
theorem p26227 : Nat.Prime 26227 := luc 26227 3 [2, 3, 3, 31, 47] ⟨p2, p3, p3, p31, p47, trivial⟩ (by decide +kernel)
theorem p26833 : Nat.Prime 26833 := luc 26833 5 [2, 2, 2, 2, 3, 13, 43] ⟨p2, p2, p2, p2, p3, p13, p43, trivial⟩ (by decide +kernel)
theorem p27739 : Nat.Prime 27739 := luc 27739 3 [2, 3, 3, 23, 67] ⟨p2, p3, p3, p23, p67, trivial⟩ (by decide +kernel)
theorem p27779 : Nat.Prime 27779 := luc 27779 2 [2, 17, 19, 43] ⟨p2, p17, p19, p43, trivial⟩ (by decide +kernel)
theorem p28879 : Nat.Prime 28879 := luc 28879 3 [2, 3, 4813] ⟨p2, p3, p4813, trivial⟩ (by decide +kernel)
theorem p29363 : Nat.Prime 29363 := luc 29363 2 [2, 53, 277] ⟨p2, p53, p277, trivial⟩ (by decide +kernel)
theorem p30403 : Nat.Prime 30403 := luc 30403 5 [2, 3, 3, 3, 563] ⟨p2, p3, p3, p3, p563, trivial⟩ (by decide +kernel)
theorem p30841 : Nat.Prime 30841 := luc 30841 7 [2, 2, 2, 3, 5, 257] ⟨p2, p2, p2, p3, p5, p257, trivial⟩ (by decide +kernel)
theorem p31741 : Nat.Prime 31741 := luc 31741 6 [2, 2, 3, 5, 23, 23] ⟨p2, p2, p3, p5, p23, p23, trivial⟩ (by decide +kernel)
theorem p32251 : Nat.Prime 32251 := luc 32251 3 [2, 3, 5, 5, 5, 43] ⟨p2, p3, p5, p5, p5, p43, trivial⟩ (by decide +kernel)
theorem p33871 : Nat.Prime 33871 := luc 33871 15 [2, 3, 5, 1129] ⟨p2, p3, p5, p1129, trivial⟩ (by decide +kernel)
theorem p35083 : Nat.Prime 35083 := luc 35083 2 [2, 3, 3, 1949] ⟨p2, p3, p3, p1949, trivial⟩ (by decide +kernel)
theorem p35353 : Nat.Prime 35353 := luc 35353 5 [2, 2, 2, 3, 3, 491] ⟨p2, p2, p2, p3, p3, p491, trivial⟩ (by decide +kernel)
theorem p36847 : Nat.Prime 36847 := luc 36847 3 [2, 3, 3, 23, 89] ⟨p2, p3, p3, p23, p89, trivial⟩ (by decide +kernel)
theorem p36923 : Nat.Prime 36923 := luc 36923 2 [2, 18461] ⟨p2, p18461, trivial⟩ (by decide +kernel)
theorem p37097 : Nat.Prime 37097 := luc 37097 3 [2, 2, 2, 4637] ⟨p2, p2, p2, p4637, trivial⟩ (by decide +kernel)
theorem p37379 : Nat.Prime 37379 := luc 37379 2 [2, 11, 1699] ⟨p2, p11, p1699, trivial⟩ (by decide +kernel)
theorem p37747 : Nat.Prime 37747 := luc 37747 3 [2, 3, 3, 3, 3, 233] ⟨p2, p3, p3, p3, p3, p233, trivial⟩ (by decide +kernel)
theorem p39199 : Nat.Prime 39199 := luc 39199 17 [2, 3, 47, 139] ⟨p2, p3, p47, p139, trivial⟩ (by decide +kernel)
theorem p39383 : Nat.Prime 39383 := luc 39383 5 [2, 7, 29, 97] ⟨p2, p7, p29, p97, trivial⟩ (by decide +kernel)
theorem p41357 : Nat.Prime 41357 := luc 41357 2 [2, 2, 7, 7, 211] ⟨p2, p2, p7, p7, p211, trivial⟩ (by decide +kernel)
theorem p42953 : Nat.Prime 42953 := luc 42953 3 [2, 2, 2, 7, 13, 59] ⟨p2, p2, p2, p7, p13, p59, trivial⟩ (by decide +kernel)
theorem p43963 : Nat.Prime 43963 := luc 43963 12 [2, 3, 17, 431] ⟨p2, p3, p17, p431, trivial⟩ (by decide +kernel)
theorem p44519 : Nat.Prime 44519 := luc 44519 13 [2, 22259] ⟨p2, p22259, trivial⟩ (by decide +kernel)
theorem p44851 : Nat.Prime 44851 := luc 44851 10 [2, 3, 5, 5, 13, 23] ⟨p2, p3, p5, p5, p13, p23, trivial⟩ (by decide +kernel)
theorem p44939 : Nat.Prime 44939 := luc 44939 2 [2, 22469] ⟨p2, p22469, trivial⟩ (by decide +kernel)
theorem p46747 : Nat.Prime 46747 := luc 46747 2 [2, 3, 3, 7, 7, 53] ⟨p2, p3, p3, p7, p7, p53, trivial⟩ (by decide +kernel)
theorem p46807 : Nat.Prime 46807 := luc 46807 3 [2, 3, 29, 269] ⟨p2, p3, p29, p269, trivial⟩ (by decide +kernel)
theorem p47807 : Nat.Prime 47807 := luc 47807 5 [2, 11, 41, 53] ⟨p2, p11, p41, p53, trivial⟩ (by decide +kernel)
theorem p48079 : Nat.Prime 48079 := luc 48079 6 [2, 3, 3, 2671] ⟨p2, p3, p3, p2671, trivial⟩ (by decide +kernel)
theorem p49121 : Nat.Prime 49121 := luc 49121 3 [2, 2, 2, 2, 2, 5, 307] ⟨p2, p2, p2, p2, p2, p5, p307, trivial⟩ (by decide +kernel)
theorem p51893 : Nat.Prime 51893 := luc 51893 2 [2, 2, 12973] ⟨p2, p2, p12973, trivial⟩ (by decide +kernel)
theorem p55829 : Nat.Prime 55829 := luc 55829 2 [2, 2, 17, 821] ⟨p2, p2, p17, p821, trivial⟩ (by decide +kernel)
theorem p55987 : Nat.Prime 55987 := luc 55987 2 [2, 3, 7, 31, 43] ⟨p2, p3, p7, p31, p43, trivial⟩ (by decide +kernel)
theorem p56053 : Nat.Prime 56053 := luc 56053 2 [2, 2, 3, 3, 3, 3, 173] ⟨p2, p2, p3, p3, p3, p3, p173, trivial⟩ (by decide +kernel)
theorem p57859 : Nat.Prime 57859 := luc 57859 2 [2, 3, 9643] ⟨p2, p3, p9643, trivial⟩ (by decide +kernel)
theorem p57947 : Nat.Prime 57947 := luc 57947 5 [2, 7, 4139] ⟨p2, p7, p4139, trivial⟩ (by decide +kernel)
theorem p60917 : Nat.Prime 60917 := luc 60917 2 [2, 2, 97, 157] ⟨p2, p2, p97, p157, trivial⟩ (by decide +kernel)
theorem p60961 : Nat.Prime 60961 := luc 60961 7 [2, 2, 2, 2, 2, 3, 5, 127] ⟨p2, p2, p2, p2, p2, p3, p5, p127, trivial⟩ (by decide +kernel)
theorem p62483 : Nat.Prime 62483 := luc 62483 2 [2, 7, 4463] ⟨p2, p7, p4463, trivial⟩ (by decide +kernel)
theorem p63127 : Nat.Prime 63127 := luc 63127 3 [2, 3, 3, 3, 7, 167] ⟨p2, p3, p3, p3, p7, p167, trivial⟩ (by decide +kernel)
theorem p67447 : Nat.Prime 67447 := luc 67447 3 [2, 3, 3, 3, 1249] ⟨p2, p3, p3, p3, p1249, trivial⟩ (by decide +kernel)
theorem p67493 : Nat.Prime 67493 := luc 67493 2 [2, 2, 47, 359] ⟨p2, p2, p47, p359, trivial⟩ (by decide +kernel)
theorem p68491 : Nat.Prime 68491 := luc 68491 10 [2, 3, 3, 5, 761] ⟨p2, p3, p3, p5, p761, trivial⟩ (by decide +kernel)
theorem p69341 : Nat.Prime 69341 := luc 69341 3 [2, 2, 5, 3467] ⟨p2, p2, p5, p3467, trivial⟩ (by decide +kernel)
theorem p69829 : Nat.Prime 69829 := luc 69829 10 [2, 2, 3, 11, 23, 23] ⟨p2, p2, p3, p11, p23, p23, trivial⟩ (by decide +kernel)
theorem p70313 : Nat.Prime 70313 := luc 70313 3 [2, 2, 2, 11, 17, 47] ⟨p2, p2, p2, p11, p17, p47, trivial⟩ (by decide +kernel)
theorem p70753 : Nat.Prime 70753 := luc 70753 5 [2, 2, 2, 2, 2, 3, 11, 67] ⟨p2, p2, p2, p2, p2, p3, p11, p67, trivial⟩ (by decide +kernel)
theorem p72073 : Nat.Prime 72073 := luc 72073 5 [2, 2, 2, 3, 3, 7, 11, 13] ⟨p2, p2, p2, p3, p3, p7, p11, p13, trivial⟩ (by decide +kernel)
theorem p73847 : Nat.Prime 73847 := luc 73847 5 [2, 36923] ⟨p2, p36923, trivial⟩ (by decide +kernel)
theorem p79873 : Nat.Prime 79873 := luc 79873 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p13, trivial⟩ (by decide +kernel)
theorem p89363 : Nat.Prime 89363 := luc 89363 5 [2, 7, 13, 491] ⟨p2, p7, p13, p491, trivial⟩ (by decide +kernel)
theorem p89939 : Nat.Prime 89939 := luc 89939 2 [2, 193, 233] ⟨p2, p193, p233, trivial⟩ (by decide +kernel)
theorem p91541 : Nat.Prime 91541 := luc 91541 2 [2, 2, 5, 23, 199] ⟨p2, p2, p5, p23, p199, trivial⟩ (by decide +kernel)
theorem p93169 : Nat.Prime 93169 := luc 93169 11 [2, 2, 2, 2, 3, 3, 647] ⟨p2, p2, p2, p2, p3, p3, p647, trivial⟩ (by decide +kernel)
theorem p94343 : Nat.Prime 94343 := luc 94343 5 [2, 43, 1097] ⟨p2, p43, p1097, trivial⟩ (by decide +kernel)
theorem p95311 : Nat.Prime 95311 := luc 95311 3 [2, 3, 3, 3, 5, 353] ⟨p2, p3, p3, p3, p5, p353, trivial⟩ (by decide +kernel)
theorem p97117 : Nat.Prime 97117 := luc 97117 2 [2, 2, 3, 8093] ⟨p2, p2, p3, p8093, trivial⟩ (by decide +kernel)
theorem p101527 : Nat.Prime 101527 := luc 101527 5 [2, 3, 16921] ⟨p2, p3, p16921, trivial⟩ (by decide +kernel)
theorem p105913 : Nat.Prime 105913 := luc 105913 10 [2, 2, 2, 3, 3, 1471] ⟨p2, p2, p2, p3, p3, p1471, trivial⟩ (by decide +kernel)
theorem p107197 : Nat.Prime 107197 := luc 107197 2 [2, 2, 3, 8933] ⟨p2, p2, p3, p8933, trivial⟩ (by decide +kernel)
theorem p112913 : Nat.Prime 112913 := luc 112913 3 [2, 2, 2, 2, 7057] ⟨p2, p2, p2, p2, p7057, trivial⟩ (by decide +kernel)
theorem p115201 : Nat.Prime 115201 := luc 115201 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p5, trivial⟩ (by decide +kernel)
theorem p119923 : Nat.Prime 119923 := luc 119923 3 [2, 3, 11, 23, 79] ⟨p2, p3, p11, p23, p79, trivial⟩ (by decide +kernel)
theorem p121501 : Nat.Prime 121501 := luc 121501 2 [2, 2, 3, 3, 3, 3, 3, 5, 5, 5] ⟨p2, p2, p3, p3, p3, p3, p3, p5, p5, p5, trivial⟩ (by decide +kernel)
theorem p124181 : Nat.Prime 124181 := luc 124181 2 [2, 2, 5, 7, 887] ⟨p2, p2, p5, p7, p887, trivial⟩ (by decide +kernel)
theorem p126011 : Nat.Prime 126011 := luc 126011 2 [2, 5, 12601] ⟨p2, p5, p12601, trivial⟩ (by decide +kernel)
theorem p140297 : Nat.Prime 140297 := luc 140297 3 [2, 2, 2, 13, 19, 71] ⟨p2, p2, p2, p13, p19, p71, trivial⟩ (by decide +kernel)
theorem p140333 : Nat.Prime 140333 := luc 140333 2 [2, 2, 35083] ⟨p2, p2, p35083, trivial⟩ (by decide +kernel)
theorem p142297 : Nat.Prime 142297 := luc 142297 10 [2, 2, 2, 3, 7, 7, 11, 11] ⟨p2, p2, p2, p3, p7, p7, p11, p11, trivial⟩ (by decide +kernel)
theorem p145267 : Nat.Prime 145267 := luc 145267 2 [2, 3, 11, 31, 71] ⟨p2, p3, p11, p31, p71, trivial⟩ (by decide +kernel)
theorem p149861 : Nat.Prime 149861 := luc 149861 2 [2, 2, 5, 59, 127] ⟨p2, p2, p5, p59, p127, trivial⟩ (by decide +kernel)
theorem p158233 : Nat.Prime 158233 := luc 158233 5 [2, 2, 2, 3, 19, 347] ⟨p2, p2, p2, p3, p19, p347, trivial⟩ (by decide +kernel)
theorem p169667 : Nat.Prime 169667 := luc 169667 2 [2, 7, 12119] ⟨p2, p7, p12119, trivial⟩ (by decide +kernel)
theorem p175853 : Nat.Prime 175853 := luc 175853 2 [2, 2, 43963] ⟨p2, p2, p43963, trivial⟩ (by decide +kernel)
theorem p198313 : Nat.Prime 198313 := luc 198313 5 [2, 2, 2, 3, 8263] ⟨p2, p2, p2, p3, p8263, trivial⟩ (by decide +kernel)
theorem p203227 : Nat.Prime 203227 := luc 203227 2 [2, 3, 33871] ⟨p2, p3, p33871, trivial⟩ (by decide +kernel)
theorem p209267 : Nat.Prime 209267 := luc 209267 2 [2, 19, 5507] ⟨p2, p19, p5507, trivial⟩ (by decide +kernel)
theorem p209449 : Nat.Prime 209449 := luc 209449 13 [2, 2, 2, 3, 3, 2909] ⟨p2, p2, p2, p3, p3, p2909, trivial⟩ (by decide +kernel)
theorem p211283 : Nat.Prime 211283 := luc 211283 2 [2, 149, 709] ⟨p2, p149, p709, trivial⟩ (by decide +kernel)
theorem p212701 : Nat.Prime 212701 := luc 212701 2 [2, 2, 3, 5, 5, 709] ⟨p2, p2, p3, p5, p5, p709, trivial⟩ (by decide +kernel)
theorem p214849 : Nat.Prime 214849 := luc 214849 17 [2, 2, 2, 2, 2, 2, 3, 3, 373] ⟨p2, p2, p2, p2, p2, p2, p3, p3, p373, trivial⟩ (by decide +kernel)
theorem p226483 : Nat.Prime 226483 := luc 226483 3 [2, 3, 37747] ⟨p2, p3, p37747, trivial⟩ (by decide +kernel)
theorem p227489 : Nat.Prime 227489 := luc 227489 3 [2, 2, 2, 2, 2, 7109] ⟨p2, p2, p2, p2, p2, p7109, trivial⟩ (by decide +kernel)
theorem p231169 : Nat.Prime 231169 := luc 231169 17 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 43] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, p7, p43, trivial⟩ (by decide +kernel)
theorem p238627 : Nat.Prime 238627 := luc 238627 2 [2, 3, 3, 3, 3, 3, 491] ⟨p2, p3, p3, p3, p3, p3, p491, trivial⟩ (by decide +kernel)
theorem p242873 : Nat.Prime 242873 := luc 242873 3 [2, 2, 2, 7, 4337] ⟨p2, p2, p2, p7, p4337, trivial⟩ (by decide +kernel)
theorem p245071 : Nat.Prime 245071 := luc 245071 3 [2, 3, 3, 5, 7, 389] ⟨p2, p3, p3, p5, p7, p389, trivial⟩ (by decide +kernel)
theorem p252409 : Nat.Prime 252409 := luc 252409 7 [2, 2, 2, 3, 13, 809] ⟨p2, p2, p2, p3, p13, p809, trivial⟩ (by decide +kernel)
theorem p254213 : Nat.Prime 254213 := luc 254213 2 [2, 2, 7, 7, 1297] ⟨p2, p2, p7, p7, p1297, trivial⟩ (by decide +kernel)
theorem p293473 : Nat.Prime 293473 := luc 293473 5 [2, 2, 2, 2, 2, 3, 3, 1019] ⟨p2, p2, p2, p2, p2, p3, p3, p1019, trivial⟩ (by decide +kernel)
theorem p296047 : Nat.Prime 296047 := luc 296047 3 [2, 3, 3, 16447] ⟨p2, p3, p3, p16447, trivial⟩ (by decide +kernel)
theorem p299723 : Nat.Prime 299723 := luc 299723 2 [2, 149861] ⟨p2, p149861, trivial⟩ (by decide +kernel)
theorem p312401 : Nat.Prime 312401 := luc 312401 3 [2, 2, 2, 2, 5, 5, 11, 71] ⟨p2, p2, p2, p2, p5, p5, p11, p71, trivial⟩ (by decide +kernel)
theorem p313987 : Nat.Prime 313987 := luc 313987 3 [2, 3, 43, 1217] ⟨p2, p3, p43, p1217, trivial⟩ (by decide +kernel)
theorem p323093 : Nat.Prime 323093 := luc 323093 3 [2, 2, 7, 11, 1049] ⟨p2, p2, p7, p11, p1049, trivial⟩ (by decide +kernel)
theorem p340409 : Nat.Prime 340409 := luc 340409 3 [2, 2, 2, 17, 2503] ⟨p2, p2, p2, p17, p2503, trivial⟩ (by decide +kernel)
theorem p352357 : Nat.Prime 352357 := luc 352357 2 [2, 2, 3, 29363] ⟨p2, p2, p3, p29363, trivial⟩ (by decide +kernel)
theorem p364213 : Nat.Prime 364213 := luc 364213 2 [2, 2, 3, 3, 67, 151] ⟨p2, p2, p3, p3, p67, p151, trivial⟩ (by decide +kernel)
theorem p386891 : Nat.Prime 386891 := luc 386891 2 [2, 5, 7, 5527] ⟨p2, p5, p7, p5527, trivial⟩ (by decide +kernel)
theorem p391057 : Nat.Prime 391057 := luc 391057 11 [2, 2, 2, 2, 3, 8147] ⟨p2, p2, p2, p2, p3, p8147, trivial⟩ (by decide +kernel)
theorem p394489 : Nat.Prime 394489 := luc 394489 11 [2, 2, 2, 3, 3, 5479] ⟨p2, p2, p2, p3, p3, p5479, trivial⟩ (by decide +kernel)
theorem p396971 : Nat.Prime 396971 := luc 396971 2 [2, 5, 7, 53, 107] ⟨p2, p5, p7, p53, p107, trivial⟩ (by decide +kernel)
theorem p424519 : Nat.Prime 424519 := luc 424519 3 [2, 3, 70753] ⟨p2, p3, p70753, trivial⟩ (by decide +kernel)
theorem p476087 : Nat.Prime 476087 := luc 476087 5 [2, 13, 18311] ⟨p2, p13, p18311, trivial⟩ (by decide +kernel)
theorem p479239 : Nat.Prime 479239 := luc 479239 15 [2, 3, 79873] ⟨p2, p3, p79873, trivial⟩ (by decide +kernel)
theorem p485389 : Nat.Prime 485389 := luc 485389 6 [2, 2, 3, 3, 97, 139] ⟨p2, p2, p3, p3, p97, p139, trivial⟩ (by decide +kernel)
theorem p500693 : Nat.Prime 500693 := luc 500693 2 [2, 2, 41, 43, 71] ⟨p2, p2, p41, p43, p71, trivial⟩ (by decide +kernel)
theorem p517091 : Nat.Prime 517091 := luc 517091 2 [2, 5, 7, 83, 89] ⟨p2, p5, p7, p83, p89, trivial⟩ (by decide +kernel)
theorem p523307 : Nat.Prime 523307 := luc 523307 2 [2, 7, 37379] ⟨p2, p7, p37379, trivial⟩ (by decide +kernel)
theorem p523403 : Nat.Prime 523403 := luc 523403 2 [2, 11, 37, 643] ⟨p2, p11, p37, p643, trivial⟩ (by decide +kernel)
theorem p541927 : Nat.Prime 541927 := luc 541927 3 [2, 3, 3, 7, 11, 17, 23] ⟨p2, p3, p3, p7, p11, p17, p23, trivial⟩ (by decide +kernel)
theorem p564149 : Nat.Prime 564149 := luc 564149 2 [2, 2, 13, 19, 571] ⟨p2, p2, p13, p19, p571, trivial⟩ (by decide +kernel)
theorem p604651 : Nat.Prime 604651 := luc 604651 3 [2, 3, 5, 5, 29, 139] ⟨p2, p3, p5, p5, p29, p139, trivial⟩ (by decide +kernel)
theorem p616799 : Nat.Prime 616799 := luc 616799 7 [2, 7, 13, 3389] ⟨p2, p7, p13, p3389, trivial⟩ (by decide +kernel)
theorem p624803 : Nat.Prime 624803 := luc 624803 2 [2, 312401] ⟨p2, p312401, trivial⟩ (by decide +kernel)
theorem p662339 : Nat.Prime 662339 := luc 662339 2 [2, 61, 61, 89] ⟨p2, p61, p61, p89, trivial⟩ (by decide +kernel)
theorem p689951 : Nat.Prime 689951 := luc 689951 11 [2, 5, 5, 13799] ⟨p2, p5, p5, p13799, trivial⟩ (by decide +kernel)
theorem p774661 : Nat.Prime 774661 := luc 774661 7 [2, 2, 3, 5, 12911] ⟨p2, p2, p3, p5, p12911, trivial⟩ (by decide +kernel)
theorem p809737 : Nat.Prime 809737 := luc 809737 5 [2, 2, 2, 3, 33739] ⟨p2, p2, p2, p3, p33739, trivial⟩ (by decide +kernel)
theorem p903029 : Nat.Prime 903029 := luc 903029 2 [2, 2, 7, 32251] ⟨p2, p2, p7, p32251, trivial⟩ (by decide +kernel)
theorem p931691 : Nat.Prime 931691 := luc 931691 2 [2, 5, 93169] ⟨p2, p5, p93169, trivial⟩ (by decide +kernel)
theorem p937627 : Nat.Prime 937627 := luc 937627 2 [2, 3, 31, 71, 71] ⟨p2, p3, p31, p71, p71, trivial⟩ (by decide +kernel)
theorem p972079 : Nat.Prime 972079 := luc 972079 3 [2, 3, 19, 8527] ⟨p2, p3, p19, p8527, trivial⟩ (by decide +kernel)
theorem p992363 : Nat.Prime 992363 := luc 992363 2 [2, 7, 73, 971] ⟨p2, p7, p73, p971, trivial⟩ (by decide +kernel)
theorem p1001387 : Nat.Prime 1001387 := luc 1001387 2 [2, 500693] ⟨p2, p500693, trivial⟩ (by decide +kernel)
theorem p1046807 : Nat.Prime 1046807 := luc 1046807 5 [2, 523403] ⟨p2, p523403, trivial⟩ (by decide +kernel)
theorem p1047887 : Nat.Prime 1047887 := luc 1047887 5 [2, 7, 29, 29, 89] ⟨p2, p7, p29, p29, p89, trivial⟩ (by decide +kernel)
theorem p1053071 : Nat.Prime 1053071 := luc 1053071 13 [2, 5, 31, 43, 79] ⟨p2, p5, p31, p43, p79, trivial⟩ (by decide +kernel)
theorem p1096831 : Nat.Prime 1096831 := luc 1096831 6 [2, 3, 3, 5, 7, 1741] ⟨p2, p3, p3, p5, p7, p1741, trivial⟩ (by decide +kernel)
theorem p1154581 : Nat.Prime 1154581 := luc 1154581 14 [2, 2, 3, 5, 7, 2749] ⟨p2, p2, p3, p5, p7, p2749, trivial⟩ (by decide +kernel)
theorem p1212919 : Nat.Prime 1212919 := luc 1212919 3 [2, 3, 7, 28879] ⟨p2, p3, p7, p28879, trivial⟩ (by decide +kernel)
theorem p1245689 : Nat.Prime 1245689 := luc 1245689 3 [2, 2, 2, 47, 3313] ⟨p2, p2, p2, p47, p3313, trivial⟩ (by decide +kernel)
theorem p1255949 : Nat.Prime 1255949 := luc 1255949 2 [2, 2, 313987] ⟨p2, p2, p313987, trivial⟩ (by decide +kernel)
theorem p1274617 : Nat.Prime 1274617 := luc 1274617 5 [2, 2, 2, 3, 3, 3, 3, 7, 281] ⟨p2, p2, p2, p3, p3, p3, p3, p7, p281, trivial⟩ (by decide +kernel)
theorem p1311173 : Nat.Prime 1311173 := luc 1311173 2 [2, 2, 163, 2011] ⟨p2, p2, p163, p2011, trivial⟩ (by decide +kernel)
theorem p1324679 : Nat.Prime 1324679 := luc 1324679 11 [2, 662339] ⟨p2, p662339, trivial⟩ (by decide +kernel)
theorem p1329593 : Nat.Prime 1329593 := luc 1329593 3 [2, 2, 2, 11, 29, 521] ⟨p2, p2, p2, p11, p29, p521, trivial⟩ (by decide +kernel)
theorem p1368439 : Nat.Prime 1368439 := luc 1368439 13 [2, 3, 79, 2887] ⟨p2, p3, p79, p2887, trivial⟩ (by decide +kernel)
theorem p1386821 : Nat.Prime 1386821 := luc 1386821 3 [2, 2, 5, 69341] ⟨p2, p2, p5, p69341, trivial⟩ (by decide +kernel)
theorem p1388171 : Nat.Prime 1388171 := luc 1388171 2 [2, 5, 7, 7, 2833] ⟨p2, p5, p7, p7, p2833, trivial⟩ (by decide +kernel)
theorem p1406077 : Nat.Prime 1406077 := luc 1406077 2 [2, 2, 3, 7, 19, 881] ⟨p2, p2, p3, p7, p19, p881, trivial⟩ (by decide +kernel)
theorem p1408661 : Nat.Prime 1408661 := luc 1408661 2 [2, 2, 5, 11, 19, 337] ⟨p2, p2, p5, p11, p19, p337, trivial⟩ (by decide +kernel)
theorem p1458533 : Nat.Prime 1458533 := luc 1458533 2 [2, 2, 17, 89, 241] ⟨p2, p2, p17, p89, p241, trivial⟩ (by decide +kernel)
theorem p1506803 : Nat.Prime 1506803 := luc 1506803 2 [2, 11, 68491] ⟨p2, p11, p68491, trivial⟩ (by decide +kernel)
theorem p1560049 : Nat.Prime 1560049 := luc 1560049 11 [2, 2, 2, 2, 3, 7, 4643] ⟨p2, p2, p2, p2, p3, p7, p4643, trivial⟩ (by decide +kernel)
theorem p1567637 : Nat.Prime 1567637 := luc 1567637 2 [2, 2, 7, 55987] ⟨p2, p2, p7, p55987, trivial⟩ (by decide +kernel)
theorem p1583843 : Nat.Prime 1583843 := luc 1583843 2 [2, 13, 60917] ⟨p2, p13, p60917, trivial⟩ (by decide +kernel)
theorem p1742677 : Nat.Prime 1742677 := luc 1742677 2 [2, 2, 3, 13, 11171] ⟨p2, p2, p3, p13, p11171, trivial⟩ (by decide +kernel)
theorem p1887607 : Nat.Prime 1887607 := luc 1887607 5 [2, 3, 3, 7, 71, 211] ⟨p2, p3, p3, p7, p71, p211, trivial⟩ (by decide +kernel)
theorem p1984727 : Nat.Prime 1984727 := luc 1984727 5 [2, 992363] ⟨p2, p992363, trivial⟩ (by decide +kernel)
theorem p2032271 : Nat.Prime 2032271 := luc 2032271 13 [2, 5, 203227] ⟨p2, p5, p203227, trivial⟩ (by decide +kernel)
theorem p2064151 : Nat.Prime 2064151 := luc 2064151 3 [2, 3, 3, 3, 5, 5, 11, 139] ⟨p2, p3, p3, p3, p5, p5, p11, p139, trivial⟩ (by decide +kernel)
theorem p2068061 : Nat.Prime 2068061 := luc 2068061 2 [2, 2, 5, 53, 1951] ⟨p2, p2, p5, p53, p1951, trivial⟩ (by decide +kernel)
theorem p2152849 : Nat.Prime 2152849 := luc 2152849 7 [2, 2, 2, 2, 3, 44851] ⟨p2, p2, p2, p2, p3, p44851, trivial⟩ (by decide +kernel)
theorem p2262569 : Nat.Prime 2262569 := luc 2262569 3 [2, 2, 2, 7, 11, 3673] ⟨p2, p2, p2, p7, p11, p3673, trivial⟩ (by decide +kernel)
theorem p2425729 : Nat.Prime 2425729 := luc 2425729 14 [2, 2, 2, 2, 2, 2, 2, 3, 6317] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p6317, trivial⟩ (by decide +kernel)
theorem p2498179 : Nat.Prime 2498179 := luc 2498179 2 [2, 3, 59, 7057] ⟨p2, p3, p59, p7057, trivial⟩ (by decide +kernel)
theorem p2729869 : Nat.Prime 2729869 := luc 2729869 2 [2, 2, 3, 227489] ⟨p2, p2, p3, p227489, trivial⟩ (by decide +kernel)
theorem p3027293 : Nat.Prime 3027293 := luc 3027293 2 [2, 2, 17, 44519] ⟨p2, p2, p17, p44519, trivial⟩ (by decide +kernel)
theorem p3051253 : Nat.Prime 3051253 := luc 3051253 5 [2, 2, 3, 3, 131, 647] ⟨p2, p2, p3, p3, p131, p647, trivial⟩ (by decide +kernel)
theorem p3197449 : Nat.Prime 3197449 := luc 3197449 7 [2, 2, 2, 3, 3, 3, 113, 131] ⟨p2, p2, p2, p3, p3, p3, p113, p131, trivial⟩ (by decide +kernel)
theorem p3342071 : Nat.Prime 3342071 := luc 3342071 13 [2, 5, 149, 2243] ⟨p2, p5, p149, p2243, trivial⟩ (by decide +kernel)
theorem p3390839 : Nat.Prime 3390839 := luc 3390839 7 [2, 11, 79, 1951] ⟨p2, p11, p79, p1951, trivial⟩ (by decide +kernel)
theorem p3454769 : Nat.Prime 3454769 := luc 3454769 3 [2, 2, 2, 2, 263, 821] ⟨p2, p2, p2, p2, p263, p821, trivial⟩ (by decide +kernel)
theorem p3521677 : Nat.Prime 3521677 := luc 3521677 5 [2, 2, 3, 293473] ⟨p2, p2, p3, p293473, trivial⟩ (by decide +kernel)
theorem p3541957 : Nat.Prime 3541957 := luc 3541957 2 [2, 2, 3, 11, 26833] ⟨p2, p2, p3, p11, p26833, trivial⟩ (by decide +kernel)
theorem p3660721 : Nat.Prime 3660721 := luc 3660721 19 [2, 2, 2, 2, 3, 5, 7, 2179] ⟨p2, p2, p2, p2, p3, p5, p7, p2179, trivial⟩ (by decide +kernel)
theorem p3899981 : Nat.Prime 3899981 := luc 3899981 3 [2, 2, 5, 7, 89, 313] ⟨p2, p2, p5, p7, p89, p313, trivial⟩ (by decide +kernel)
theorem p3900097 : Nat.Prime 3900097 := luc 3900097 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 37, 61] ⟨p2, p2, p2, p2, p2, p2, p3, p3, p3, p37, p61, trivial⟩ (by decide +kernel)
theorem p4217321 : Nat.Prime 4217321 := luc 4217321 15 [2, 2, 2, 5, 59, 1787] ⟨p2, p2, p2, p5, p59, p1787, trivial⟩ (by decide +kernel)
theorem p4232519 : Nat.Prime 4232519 := luc 4232519 7 [2, 499, 4241] ⟨p2, p499, p4241, trivial⟩ (by decide +kernel)
theorem p4265731 : Nat.Prime 4265731 := luc 4265731 3 [2, 3, 3, 3, 5, 7, 37, 61] ⟨p2, p3, p3, p3, p5, p7, p37, p61, trivial⟩ (by decide +kernel)
theorem p4393969 : Nat.Prime 4393969 := luc 4393969 7 [2, 2, 2, 2, 3, 91541] ⟨p2, p2, p2, p2, p3, p91541, trivial⟩ (by decide +kernel)
theorem p4470407 : Nat.Prime 4470407 := luc 4470407 5 [2, 103, 21701] ⟨p2, p103, p21701, trivial⟩ (by decide +kernel)
theorem p4491937 : Nat.Prime 4491937 := luc 4491937 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 1733] ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, p1733, trivial⟩ (by decide +kernel)
theorem p4573553 : Nat.Prime 4573553 := luc 4573553 3 [2, 2, 2, 2, 197, 1451] ⟨p2, p2, p2, p2, p197, p1451, trivial⟩ (by decide +kernel)
theorem p4726679 : Nat.Prime 4726679 := luc 4726679 11 [2, 11, 214849] ⟨p2, p11, p214849, trivial⟩ (by decide +kernel)
theorem p4846409 : Nat.Prime 4846409 := luc 4846409 3 [2, 2, 2, 7, 37, 2339] ⟨p2, p2, p2, p7, p37, p2339, trivial⟩ (by decide +kernel)
theorem p4922677 : Nat.Prime 4922677 := luc 4922677 2 [2, 2, 3, 3, 11, 31, 401] ⟨p2, p2, p3, p3, p11, p31, p401, trivial⟩ (by decide +kernel)
theorem p5789981 : Nat.Prime 5789981 := luc 5789981 2 [2, 2, 5, 7, 41357] ⟨p2, p2, p5, p7, p41357, trivial⟩ (by decide +kernel)
theorem p5912999 : Nat.Prime 5912999 := luc 5912999 7 [2, 7, 13, 53, 613] ⟨p2, p7, p13, p53, p613, trivial⟩ (by decide +kernel)
theorem p5920997 : Nat.Prime 5920997 := luc 5920997 2 [2, 2, 233, 6353] ⟨p2, p2, p233, p6353, trivial⟩ (by decide +kernel)
theorem p6046511 : Nat.Prime 6046511 := luc 6046511 7 [2, 5, 604651] ⟨p2, p5, p604651, trivial⟩ (by decide +kernel)
theorem p6690517 : Nat.Prime 6690517 := luc 6690517 2 [2, 2, 3, 7, 23, 3463] ⟨p2, p2, p3, p7, p23, p3463, trivial⟩ (by decide +kernel)
theorem p7039027 : Nat.Prime 7039027 := luc 7039027 2 [2, 3, 3, 391057] ⟨p2, p3, p3, p391057, trivial⟩ (by decide +kernel)
theorem p7710739 : Nat.Prime 7710739 := luc 7710739 3 [2, 3, 7, 7, 26227] ⟨p2, p3, p7, p7, p26227, trivial⟩ (by decide +kernel)
theorem p8747243 : Nat.Prime 8747243 := luc 8747243 2 [2, 7, 624803] ⟨p2, p7, p624803, trivial⟩ (by decide +kernel)
theorem p9020819 : Nat.Prime 9020819 := luc 9020819 2 [2, 577, 7817] ⟨p2, p577, p7817, trivial⟩ (by decide +kernel)
theorem p9100513 : Nat.Prime 9100513 := luc 9100513 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3511] ⟨p2, p2, p2, p2, p2, p3, p3, p3, p3, p3511, trivial⟩ (by decide +kernel)
theorem p9323233 : Nat.Prime 9323233 := luc 9323233 5 [2, 2, 2, 2, 2, 3, 97117] ⟨p2, p2, p2, p2, p2, p3, p97117, trivial⟩ (by decide +kernel)
theorem p9376271 : Nat.Prime 9376271 := luc 9376271 11 [2, 5, 937627] ⟨p2, p5, p937627, trivial⟩ (by decide +kernel)
theorem p9453359 : Nat.Prime 9453359 := luc 9453359 11 [2, 4726679] ⟨p2, p4726679, trivial⟩ (by decide +kernel)
theorem p9990803 : Nat.Prime 9990803 := luc 9990803 2 [2, 977, 5113] ⟨p2, p977, p5113, trivial⟩ (by decide +kernel)
theorem p10794799 : Nat.Prime 10794799 := luc 10794799 3 [2, 3, 3, 7, 7, 12239] ⟨p2, p3, p3, p7, p7, p12239, trivial⟩ (by decide +kernel)
theorem p11034689 : Nat.Prime 11034689 := luc 11034689 3 [2, 2, 2, 2, 2, 2, 7, 24631] ⟨p2, p2, p2, p2, p2, p2, p7, p24631, trivial⟩ (by decide +kernel)
theorem p11514523 : Nat.Prime 11514523 := luc 11514523 3 [2, 3, 41, 46807] ⟨p2, p3, p41, p46807, trivial⟩ (by decide +kernel)
theorem p11980139 : Nat.Prime 11980139 := luc 11980139 2 [2, 17, 352357] ⟨p2, p17, p352357, trivial⟩ (by decide +kernel)
theorem p12093023 : Nat.Prime 12093023 := luc 12093023 5 [2, 6046511] ⟨p2, p6046511, trivial⟩ (by decide +kernel)
theorem p12283727 : Nat.Prime 12283727 := luc 12283727 5 [2, 7, 13, 67493] ⟨p2, p7, p13, p67493, trivial⟩ (by decide +kernel)
theorem p12695147 : Nat.Prime 12695147 := luc 12695147 2 [2, 2389, 2657] ⟨p2, p2389, p2657, trivial⟩ (by decide +kernel)
theorem p13108747 : Nat.Prime 13108747 := luc 13108747 2 [2, 3, 7, 19, 16427] ⟨p2, p3, p7, p19, p16427, trivial⟩ (by decide +kernel)
theorem p14655299 : Nat.Prime 14655299 := luc 14655299 2 [2, 7, 1046807] ⟨p2, p7, p1046807, trivial⟩ (by decide +kernel)
theorem p15700609 : Nat.Prime 15700609 := luc 15700609 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 11, 59] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p3, p7, p11, p59, trivial⟩ (by decide +kernel)
theorem p19865501 : Nat.Prime 19865501 := luc 19865501 2 [2, 2, 5, 5, 5, 67, 593] ⟨p2, p2, p5, p5, p5, p67, p593, trivial⟩ (by decide +kernel)
theorem p22767181 : Nat.Prime 22767181 := luc 22767181 2 [2, 2, 3, 5, 229, 1657] ⟨p2, p2, p3, p5, p229, p1657, trivial⟩ (by decide +kernel)
theorem p23091667 : Nat.Prime 23091667 := luc 23091667 2 [2, 3, 13, 296047] ⟨p2, p3, p13, p296047, trivial⟩ (by decide +kernel)
theorem p23856611 : Nat.Prime 23856611 := luc 23856611 2 [2, 5, 17, 140333] ⟨p2, p5, p17, p140333, trivial⟩ (by decide +kernel)
theorem p24223967 : Nat.Prime 24223967 := luc 24223967 5 [2, 13, 931691] ⟨p2, p13, p931691, trivial⟩ (by decide +kernel)
theorem p25151767 : Nat.Prime 25151767 := luc 25151767 5 [2, 3, 113, 37097] ⟨p2, p3, p113, p37097, trivial⟩ (by decide +kernel)
theorem p26079601 : Nat.Prime 26079601 := luc 26079601 17 [2, 2, 2, 2, 3, 5, 5, 103, 211] ⟨p2, p2, p2, p2, p3, p5, p5, p103, p211, trivial⟩ (by decide +kernel)
theorem p26762069 : Nat.Prime 26762069 := luc 26762069 2 [2, 2, 6690517] ⟨p2, p2, p6690517, trivial⟩ (by decide +kernel)
theorem p27786179 : Nat.Prime 27786179 := luc 27786179 2 [2, 7, 1984727] ⟨p2, p7, p1984727, trivial⟩ (by decide +kernel)
theorem p29310599 : Nat.Prime 29310599 := luc 29310599 13 [2, 14655299] ⟨p2, p14655299, trivial⟩ (by decide +kernel)
theorem p31081493 : Nat.Prime 31081493 := luc 31081493 2 [2, 2, 13, 19, 163, 193] ⟨p2, p2, p13, p19, p163, p193, trivial⟩ (by decide +kernel)
theorem p33990767 : Nat.Prime 33990767 := luc 33990767 5 [2, 877, 19379] ⟨p2, p877, p19379, trivial⟩ (by decide +kernel)
theorem p34041101 : Nat.Prime 34041101 := luc 34041101 2 [2, 2, 5, 5, 31, 79, 139] ⟨p2, p2, p5, p5, p31, p79, p139, trivial⟩ (by decide +kernel)
theorem p37149727 : Nat.Prime 37149727 := luc 37149727 3 [2, 3, 17, 364213] ⟨p2, p3, p17, p364213, trivial⟩ (by decide +kernel)
theorem p38411929 : Nat.Prime 38411929 := luc 38411929 7 [2, 2, 2, 3, 3, 3, 163, 1091] ⟨p2, p2, p2, p3, p3, p3, p163, p1091, trivial⟩ (by decide +kernel)
theorem p41591327 : Nat.Prime 41591327 := luc 41591327 5 [2, 7, 53, 56053] ⟨p2, p7, p53, p56053, trivial⟩ (by decide +kernel)
theorem p45536767 : Nat.Prime 45536767 := luc 45536767 3 [2, 3, 11, 689951] ⟨p2, p3, p11, p689951, trivial⟩ (by decide +kernel)
theorem p45650291 : Nat.Prime 45650291 := luc 45650291 2 [2, 5, 7, 31, 109, 193] ⟨p2, p5, p7, p31, p109, p193, trivial⟩ (by decide +kernel)
theorem p46058093 : Nat.Prime 46058093 := luc 46058093 2 [2, 2, 11514523] ⟨p2, p2, p11514523, trivial⟩ (by decide +kernel)
theorem p51585761 : Nat.Prime 51585761 := luc 51585761 6 [2, 2, 2, 2, 2, 5, 19, 71, 239] ⟨p2, p2, p2, p2, p2, p5, p19, p71, p239, trivial⟩ (by decide +kernel)
theorem p55784503 : Nat.Prime 55784503 := luc 55784503 6 [2, 3, 3, 43, 72073] ⟨p2, p3, p3, p43, p72073, trivial⟩ (by decide +kernel)
theorem p62162987 : Nat.Prime 62162987 := luc 62162987 2 [2, 31081493] ⟨p2, p31081493, trivial⟩ (by decide +kernel)
theorem p67024193 : Nat.Prime 67024193 := luc 67024193 3 [2, 2, 2, 2, 2, 2, 191, 5483] ⟨p2, p2, p2, p2, p2, p2, p191, p5483, trivial⟩ (by decide +kernel)
theorem p72248723 : Nat.Prime 72248723 := luc 72248723 5 [2, 7, 13, 396971] ⟨p2, p7, p13, p396971, trivial⟩ (by decide +kernel)
theorem p72771871 : Nat.Prime 72771871 := luc 72771871 15 [2, 3, 5, 2425729] ⟨p2, p3, p5, p2425729, trivial⟩ (by decide +kernel)
theorem p78253711 : Nat.Prime 78253711 := luc 78253711 6 [2, 3, 5, 227, 11491] ⟨p2, p3, p5, p227, p11491, trivial⟩ (by decide +kernel)
theorem p81297641 : Nat.Prime 81297641 := luc 81297641 7 [2, 2, 2, 5, 23, 97, 911] ⟨p2, p2, p2, p5, p23, p97, p911, trivial⟩ (by decide +kernel)
theorem p81371489 : Nat.Prime 81371489 := luc 81371489 3 [2, 2, 2, 2, 2, 11, 231169] ⟨p2, p2, p2, p2, p2, p11, p231169, trivial⟩ (by decide +kernel)
theorem p100607069 : Nat.Prime 100607069 := luc 100607069 2 [2, 2, 25151767] ⟨p2, p2, p25151767, trivial⟩ (by decide +kernel)
theorem p103640683 : Nat.Prime 103640683 := luc 103640683 2 [2, 3, 1193, 14479] ⟨p2, p3, p1193, p14479, trivial⟩ (by decide +kernel)
theorem p106433983 : Nat.Prime 106433983 := luc 106433983 3 [2, 3, 3, 5912999] ⟨p2, p3, p3, p5912999, trivial⟩ (by decide +kernel)
theorem p138277673 : Nat.Prime 138277673 := luc 138277673 3 [2, 2, 2, 13, 1329593] ⟨p2, p2, p2, p13, p1329593, trivial⟩ (by decide +kernel)
theorem p140399317 : Nat.Prime 140399317 := luc 140399317 2 [2, 2, 3, 3, 3899981] ⟨p2, p2, p3, p3, p3899981, trivial⟩ (by decide +kernel)
theorem p145100299 : Nat.Prime 145100299 := luc 145100299 3 [2, 3, 7, 3454769] ⟨p2, p3, p7, p3454769, trivial⟩ (by decide +kernel)
theorem p163096601 : Nat.Prime 163096601 := luc 163096601 6 [2, 2, 2, 5, 5, 73, 11171] ⟨p2, p2, p2, p5, p5, p73, p11171, trivial⟩ (by decide +kernel)
theorem p219848401 : Nat.Prime 219848401 := luc 219848401 14 [2, 2, 2, 2, 3, 3, 5, 5, 173, 353] ⟨p2, p2, p2, p2, p3, p3, p5, p5, p173, p353, trivial⟩ (by decide +kernel)
theorem p226880617 : Nat.Prime 226880617 := luc 226880617 7 [2, 2, 2, 3, 9453359] ⟨p2, p2, p2, p3, p9453359, trivial⟩ (by decide +kernel)
theorem p238833011 : Nat.Prime 238833011 := luc 238833011 2 [2, 5, 13, 211, 8707] ⟨p2, p5, p13, p211, p8707, trivial⟩ (by decide +kernel)
theorem p240756827 : Nat.Prime 240756827 := luc 240756827 2 [2, 5471, 22003] ⟨p2, p5471, p22003, trivial⟩ (by decide +kernel)
theorem p244157107 : Nat.Prime 244157107 := luc 244157107 2 [2, 3, 19, 379, 5651] ⟨p2, p3, p19, p379, p5651, trivial⟩ (by decide +kernel)
theorem p269340083 : Nat.Prime 269340083 := luc 269340083 2 [2, 11, 137, 89363] ⟨p2, p11, p137, p89363, trivial⟩ (by decide +kernel)
theorem p285189529 : Nat.Prime 285189529 := luc 285189529 17 [2, 2, 2, 3, 13, 13, 70313] ⟨p2, p2, p2, p3, p13, p13, p70313, trivial⟩ (by decide +kernel)
theorem p332953883 : Nat.Prime 332953883 := luc 332953883 2 [2, 1553, 107197] ⟨p2, p1553, p107197, trivial⟩ (by decide +kernel)
theorem p341387213 : Nat.Prime 341387213 := luc 341387213 2 [2, 2, 19, 4491937] ⟨p2, p2, p19, p4491937, trivial⟩ (by decide +kernel)
theorem p370552729 : Nat.Prime 370552729 := luc 370552729 22 [2, 2, 2, 3, 7, 13, 169667] ⟨p2, p2, p2, p3, p7, p13, p169667, trivial⟩ (by decide +kernel)
theorem p405718561 : Nat.Prime 405718561 := luc 405718561 11 [2, 2, 2, 2, 2, 3, 3, 5, 13, 21673] ⟨p2, p2, p2, p2, p2, p3, p3, p5, p13, p21673, trivial⟩ (by decide +kernel)
theorem p417273617 : Nat.Prime 417273617 := luc 417273617 3 [2, 2, 2, 2, 26079601] ⟨p2, p2, p2, p2, p26079601, trivial⟩ (by decide +kernel)
theorem p429418999 : Nat.Prime 429418999 := luc 429418999 3 [2, 3, 3, 23856611] ⟨p2, p3, p3, p23856611, trivial⟩ (by decide +kernel)
theorem p486724709 : Nat.Prime 486724709 := luc 486724709 2 [2, 2, 769, 158233] ⟨p2, p2, p769, p158233, trivial⟩ (by decide +kernel)
theorem p496351981 : Nat.Prime 496351981 := luc 496351981 10 [2, 2, 3, 3, 5, 727, 3793] ⟨p2, p2, p3, p3, p5, p727, p3793, trivial⟩ (by decide +kernel)
theorem p550751011 : Nat.Prime 550751011 := luc 550751011 2 [2, 3, 5, 2129, 8623] ⟨p2, p3, p5, p2129, p8623, trivial⟩ (by decide +kernel)
theorem p621844099 : Nat.Prime 621844099 := luc 621844099 7 [2, 3, 103640683] ⟨p2, p3, p103640683, trivial⟩ (by decide +kernel)
theorem p669414037 : Nat.Prime 669414037 := luc 669414037 5 [2, 2, 3, 55784503] ⟨p2, p2, p3, p55784503, trivial⟩ (by decide +kernel)
theorem p834351043 : Nat.Prime 834351043 := luc 834351043 3 [2, 3, 7, 19865501] ⟨p2, p3, p7, p19865501, trivial⟩ (by decide +kernel)
theorem p947283107 : Nat.Prime 947283107 := luc 947283107 2 [2, 7, 11, 11, 23, 41, 593] ⟨p2, p7, p11, p11, p23, p41, p593, trivial⟩ (by decide +kernel)
theorem p966673181 : Nat.Prime 966673181 := luc 966673181 3 [2, 2, 5, 11, 4393969] ⟨p2, p2, p5, p11, p4393969, trivial⟩ (by decide +kernel)
theorem p973449419 : Nat.Prime 973449419 := luc 973449419 2 [2, 486724709] ⟨p2, p486724709, trivial⟩ (by decide +kernel)
theorem p1042934777 : Nat.Prime 1042934777 := luc 1042934777 3 [2, 2, 2, 13, 19, 19, 27779] ⟨p2, p2, p2, p13, p19, p19, p27779, trivial⟩ (by decide +kernel)
theorem p1109456801 : Nat.Prime 1109456801 := luc 1109456801 3 [2, 2, 2, 2, 2, 5, 5, 1386821] ⟨p2, p2, p2, p2, p2, p5, p5, p1386821, trivial⟩ (by decide +kernel)
theorem p1119298049 : Nat.Prime 1119298049 := luc 1119298049 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 353, 563] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p11, p353, p563, trivial⟩ (by decide +kernel)
theorem p1290659137 : Nat.Prime 1290659137 := luc 1290659137 5 [2, 2, 2, 2, 2, 2, 3, 13, 517091] ⟨p2, p2, p2, p2, p2, p2, p3, p13, p517091, trivial⟩ (by decide +kernel)
theorem p1392233191 : Nat.Prime 1392233191 := luc 1392233191 3 [2, 3, 5, 17, 2729869] ⟨p2, p3, p5, p17, p2729869, trivial⟩ (by decide +kernel)
theorem p1474573379 : Nat.Prime 1474573379 := luc 1474573379 2 [2, 23, 127, 252409] ⟨p2, p23, p127, p252409, trivial⟩ (by decide +kernel)
theorem p1487031311 : Nat.Prime 1487031311 := luc 1487031311 19 [2, 5, 17, 8747243] ⟨p2, p5, p17, p8747243, trivial⟩ (by decide +kernel)
theorem p1501330433 : Nat.Prime 1501330433 := luc 1501330433 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 209449] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p7, p209449, trivial⟩ (by decide +kernel)
theorem p1555660903 : Nat.Prime 1555660903 := luc 1555660903 5 [2, 3, 3511, 73847] ⟨p2, p3, p3511, p73847, trivial⟩ (by decide +kernel)
theorem p1626563971 : Nat.Prime 1626563971 := luc 1626563971 2 [2, 3, 3, 3, 5, 19, 313, 1013] ⟨p2, p3, p3, p3, p5, p19, p313, p1013, trivial⟩ (by decide +kernel)
theorem p1756931149 : Nat.Prime 1756931149 := luc 1756931149 10 [2, 2, 3, 3, 3, 3, 7, 774661] ⟨p2, p2, p3, p3, p3, p3, p7, p774661, trivial⟩ (by decide +kernel)
theorem p1946898839 : Nat.Prime 1946898839 := luc 1946898839 7 [2, 973449419] ⟨p2, p973449419, trivial⟩ (by decide +kernel)
theorem p2056010233 : Nat.Prime 2056010233 := luc 2056010233 5 [2, 2, 2, 3, 359, 238627] ⟨p2, p2, p2, p3, p359, p238627, trivial⟩ (by decide +kernel)
theorem p2405516101 : Nat.Prime 2405516101 := luc 2405516101 14 [2, 2, 3, 5, 5, 13, 616799] ⟨p2, p2, p3, p5, p5, p13, p616799, trivial⟩ (by decide +kernel)
theorem p2672162819 : Nat.Prime 2672162819 := luc 2672162819 2 [2, 13, 2287, 44939] ⟨p2, p13, p2287, p44939, trivial⟩ (by decide +kernel)
theorem p3292680541 : Nat.Prime 3292680541 := luc 3292680541 2 [2, 2, 3, 5, 1511, 36319] ⟨p2, p2, p3, p5, p1511, p36319, trivial⟩ (by decide +kernel)
theorem p3354037991 : Nat.Prime 3354037991 := luc 3354037991 13 [2, 5, 691, 485389] ⟨p2, p5, p691, p485389, trivial⟩ (by decide +kernel)
theorem p3452356273 : Nat.Prime 3452356273 := luc 3452356273 10 [2, 2, 2, 2, 3, 29, 1553, 1597] ⟨p2, p2, p2, p2, p3, p29, p1553, p1597, trivial⟩ (by decide +kernel)
theorem p3510799003 : Nat.Prime 3510799003 := luc 3510799003 3 [2, 3, 3, 61, 3197449] ⟨p2, p3, p3, p61, p3197449, trivial⟩ (by decide +kernel)
theorem p4172267303 : Nat.Prime 4172267303 := luc 4172267303 5 [2, 7, 283, 1053071] ⟨p2, p7, p283, p1053071, trivial⟩ (by decide +kernel)
theorem p5426168609 : Nat.Prime 5426168609 := luc 5426168609 3 [2, 2, 2, 2, 2, 7, 24223967] ⟨p2, p2, p2, p2, p2, p7, p24223967, trivial⟩ (by decide +kernel)
theorem p6000653077 : Nat.Prime 6000653077 := luc 6000653077 2 [2, 2, 3, 11, 1787, 25439] ⟨p2, p2, p3, p11, p1787, p25439, trivial⟩ (by decide +kernel)
theorem p7845160093 : Nat.Prime 7845160093 := luc 7845160093 2 [2, 2, 3, 7, 7, 11, 1212919] ⟨p2, p2, p3, p7, p7, p11, p1212919, trivial⟩ (by decide +kernel)
theorem p8343478217 : Nat.Prime 8343478217 := luc 8343478217 3 [2, 2, 2, 1042934777] ⟨p2, p2, p2, p1042934777, trivial⟩ (by decide +kernel)
theorem p10206090149 : Nat.Prime 10206090149 := luc 10206090149 2 [2, 2, 17, 41, 3660721] ⟨p2, p2, p17, p41, p3660721, trivial⟩ (by decide +kernel)
theorem p10235984351 : Nat.Prime 10235984351 := luc 10235984351 19 [2, 5, 5, 163, 1255949] ⟨p2, p5, p5, p163, p1255949, trivial⟩ (by decide +kernel)
theorem p11705549423 : Nat.Prime 11705549423 := luc 11705549423 5 [2, 7, 6733, 124181] ⟨p2, p7, p6733, p124181, trivial⟩ (by decide +kernel)
theorem p13844234143 : Nat.Prime 13844234143 := luc 13844234143 3 [2, 3, 3, 547, 1406077] ⟨p2, p3, p3, p547, p1406077, trivial⟩ (by decide +kernel)
theorem p17036706481 : Nat.Prime 17036706481 := luc 17036706481 19 [2, 2, 2, 2, 3, 5, 6661, 10657] ⟨p2, p2, p2, p2, p3, p5, p6661, p10657, trivial⟩ (by decide +kernel)
theorem p18260815151 : Nat.Prime 18260815151 := luc 18260815151 13 [2, 5, 5, 101, 691, 5233] ⟨p2, p5, p5, p101, p691, p5233, trivial⟩ (by decide +kernel)
theorem p21550419701 : Nat.Prime 21550419701 := luc 21550419701 2 [2, 2, 5, 5, 173, 1245689] ⟨p2, p2, p5, p5, p173, p1245689, trivial⟩ (by decide +kernel)
theorem p27634267933 : Nat.Prime 27634267933 := luc 27634267933 2 [2, 2, 3, 199, 223, 51893] ⟨p2, p2, p3, p199, p223, p51893, trivial⟩ (by decide +kernel)
theorem p30440909333 : Nat.Prime 30440909333 := luc 30440909333 2 [2, 2, 43, 5743, 30817] ⟨p2, p2, p43, p5743, p30817, trivial⟩ (by decide +kernel)
theorem p37552593431 : Nat.Prime 37552593431 := luc 37552593431 11 [2, 5, 11, 341387213] ⟨p2, p5, p11, p341387213, trivial⟩ (by decide +kernel)
theorem p37838467691 : Nat.Prime 37838467691 := luc 37838467691 2 [2, 5, 241, 15700609] ⟨p2, p5, p241, p15700609, trivial⟩ (by decide +kernel)
theorem p39805913209 : Nat.Prime 39805913209 := luc 39805913209 7 [2, 2, 2, 3, 6829, 242873] ⟨p2, p2, p2, p3, p6829, p242873, trivial⟩ (by decide +kernel)
theorem p43100839403 : Nat.Prime 43100839403 := luc 43100839403 2 [2, 21550419701] ⟨p2, p21550419701, trivial⟩ (by decide +kernel)
theorem p43467608003 : Nat.Prime 43467608003 := luc 43467608003 2 [2, 7, 13, 238833011] ⟨p2, p7, p13, p238833011, trivial⟩ (by decide +kernel)
theorem p68551102483 : Nat.Prime 68551102483 := luc 68551102483 2 [2, 3, 157, 72771871] ⟨p2, p3, p157, p72771871, trivial⟩ (by decide +kernel)
theorem p92043487493 : Nat.Prime 92043487493 := luc 92043487493 2 [2, 2, 11, 2089, 1001387] ⟨p2, p2, p11, p2089, p1001387, trivial⟩ (by decide +kernel)
theorem p128471829403 : Nat.Prime 128471829403 := luc 128471829403 2 [2, 3, 7, 73, 197, 212701] ⟨p2, p3, p7, p73, p197, p212701, trivial⟩ (by decide +kernel)
theorem p135747025927 : Nat.Prime 135747025927 := luc 135747025927 5 [2, 3, 16061, 1408661] ⟨p2, p3, p16061, p1408661, trivial⟩ (by decide +kernel)
theorem p163079599087 : Nat.Prime 163079599087 := luc 163079599087 3 [2, 3, 3, 19, 5003, 95311] ⟨p2, p3, p3, p19, p5003, p95311, trivial⟩ (by decide +kernel)
theorem p173324625569 : Nat.Prime 173324625569 := luc 173324625569 3 [2, 2, 2, 2, 2, 9601, 564149] ⟨p2, p2, p2, p2, p2, p9601, p564149, trivial⟩ (by decide +kernel)
theorem p200660924489 : Nat.Prime 200660924489 := luc 200660924489 3 [2, 2, 2, 31, 6421, 126011] ⟨p2, p2, p2, p31, p6421, p126011, trivial⟩ (by decide +kernel)
theorem p201529282613 : Nat.Prime 201529282613 := luc 201529282613 2 [2, 2, 7, 19, 7879, 48079] ⟨p2, p2, p7, p19, p7879, p48079, trivial⟩ (by decide +kernel)
theorem p212348763593 : Nat.Prime 212348763593 := luc 212348763593 3 [2, 2, 2, 7, 61, 62162987] ⟨p2, p2, p2, p7, p61, p62162987, trivial⟩ (by decide +kernel)
theorem p233627438771 : Nat.Prime 233627438771 := luc 233627438771 2 [2, 5, 11, 199, 271, 39383] ⟨p2, p5, p11, p199, p271, p39383, trivial⟩ (by decide +kernel)
theorem p234143673563 : Nat.Prime 234143673563 := luc 234143673563 2 [2, 29, 433, 9323233] ⟨p2, p29, p433, p9323233, trivial⟩ (by decide +kernel)
theorem p261728905901 : Nat.Prime 261728905901 := luc 261728905901 2 [2, 2, 5, 5, 7, 11, 33990767] ⟨p2, p2, p5, p5, p7, p11, p33990767, trivial⟩ (by decide +kernel)
theorem p271393350757 : Nat.Prime 271393350757 := luc 271393350757 2 [2, 2, 3, 11, 2056010233] ⟨p2, p2, p3, p11, p2056010233, trivial⟩ (by decide +kernel)
theorem p274204409933 : Nat.Prime 274204409933 := luc 274204409933 2 [2, 2, 68551102483] ⟨p2, p2, p68551102483, trivial⟩ (by decide +kernel)
theorem p319486069403 : Nat.Prime 319486069403 := luc 319486069403 2 [2, 12583, 12695147] ⟨p2, p12583, p12695147, trivial⟩ (by decide +kernel)
theorem p468287347127 : Nat.Prime 468287347127 := luc 468287347127 5 [2, 234143673563] ⟨p2, p234143673563, trivial⟩ (by decide +kernel)
theorem p477027781469 : Nat.Prime 477027781469 := luc 477027781469 2 [2, 2, 7, 17036706481] ⟨p2, p2, p7, p17036706481, trivial⟩ (by decide +kernel)
theorem p482627060821 : Nat.Prime 482627060821 := luc 482627060821 7 [2, 2, 3, 3, 5, 757, 3541957] ⟨p2, p2, p3, p3, p5, p757, p3541957, trivial⟩ (by decide +kernel)
theorem p548408819867 : Nat.Prime 548408819867 := luc 548408819867 2 [2, 274204409933] ⟨p2, p274204409933, trivial⟩ (by decide +kernel)
theorem p617852523049 : Nat.Prime 617852523049 := luc 617852523049 7 [2, 2, 2, 3, 23, 1119298049] ⟨p2, p2, p2, p3, p23, p1119298049, trivial⟩ (by decide +kernel)
theorem p645863140003 : Nat.Prime 645863140003 := luc 645863140003 2 [2, 3, 73, 1474573379] ⟨p2, p3, p73, p1474573379, trivial⟩ (by decide +kernel)
theorem p1838894064893 : Nat.Prime 1838894064893 := luc 1838894064893 2 [2, 2, 47, 2311, 4232519] ⟨p2, p2, p47, p2311, p4232519, trivial⟩ (by decide +kernel)
theorem p2305457697001 : Nat.Prime 2305457697001 := luc 2305457697001 19 [2, 2, 2, 3, 5, 5, 5, 3023, 254213] ⟨p2, p2, p2, p3, p5, p5, p5, p3023, p254213, trivial⟩ (by decide +kernel)
theorem p2541640612307 : Nat.Prime 2541640612307 := luc 2541640612307 2 [2, 61, 9677, 2152849] ⟨p2, p61, p9677, p2152849, trivial⟩ (by decide +kernel)
theorem p2714155513843 : Nat.Prime 2714155513843 := luc 2714155513843 3 [2, 3, 16903, 26762069] ⟨p2, p3, p16903, p26762069, trivial⟩ (by decide +kernel)
theorem p3186118738459 : Nat.Prime 3186118738459 := luc 3186118738459 2 [2, 3, 3, 112913, 1567637] ⟨p2, p3, p3, p112913, p1567637, trivial⟩ (by decide +kernel)
theorem p3782672439881 : Nat.Prime 3782672439881 := luc 3782672439881 3 [2, 2, 2, 5, 1459, 3221, 20123] ⟨p2, p2, p2, p5, p1459, p3221, p20123, trivial⟩ (by decide +kernel)
theorem p7034993635531 : Nat.Prime 7034993635531 := luc 7034993635531 2 [2, 3, 5, 7, 227, 7927, 18617] ⟨p2, p3, p5, p7, p227, p7927, p18617, trivial⟩ (by decide +kernel)
theorem p8137210946861 : Nat.Prime 8137210946861 := luc 8137210946861 2 [2, 2, 5, 271, 1501330433] ⟨p2, p2, p5, p271, p1501330433, trivial⟩ (by decide +kernel)
theorem p8874875631871 : Nat.Prime 8874875631871 := luc 8874875631871 7 [2, 3, 3, 5, 14009, 7039027] ⟨p2, p3, p3, p5, p14009, p7039027, trivial⟩ (by decide +kernel)
theorem p11019609178547 : Nat.Prime 11019609178547 := luc 11019609178547 2 [2, 181, 30440909333] ⟨p2, p181, p30440909333, trivial⟩ (by decide +kernel)
theorem p11340580521799 : Nat.Prime 11340580521799 := luc 11340580521799 7 [2, 3, 3, 11, 19, 1597, 1887607] ⟨p2, p3, p3, p11, p19, p1597, p1887607, trivial⟩ (by decide +kernel)
theorem p11501498498509 : Nat.Prime 11501498498509 := luc 11501498498509 2 [2, 2, 3, 3, 319486069403] ⟨p2, p2, p3, p3, p319486069403, trivial⟩ (by decide +kernel)
theorem p12733882755547 : Nat.Prime 12733882755547 := luc 12733882755547 2 [2, 3, 5231, 405718561] ⟨p2, p3, p5231, p405718561, trivial⟩ (by decide +kernel)
theorem p16766028108689 : Nat.Prime 16766028108689 := luc 16766028108689 3 [2, 2, 2, 2, 23, 1973, 23091667] ⟨p2, p2, p2, p2, p23, p1973, p23091667, trivial⟩ (by decide +kernel)
theorem p16778568781001 : Nat.Prime 16778568781001 := luc 16778568781001 3 [2, 2, 2, 5, 5, 5, 13, 1290659137] ⟨p2, p2, p2, p5, p5, p5, p13, p1290659137, trivial⟩ (by decide +kernel)
theorem p20718363002471 : Nat.Prime 20718363002471 := luc 20718363002471 14 [2, 5, 7, 29, 10206090149] ⟨p2, p5, p7, p29, p10206090149, trivial⟩ (by decide +kernel)
theorem p28375850241139 : Nat.Prime 28375850241139 := luc 28375850241139 10 [2, 3, 29, 163079599087] ⟨p2, p3, p29, p163079599087, trivial⟩ (by decide +kernel)
theorem p33532056217379 : Nat.Prime 33532056217379 := luc 33532056217379 2 [2, 16766028108689] ⟨p2, p16766028108689, trivial⟩ (by decide +kernel)
theorem p36701091305971 : Nat.Prime 36701091305971 := luc 36701091305971 7 [2, 3, 5, 7, 13, 293, 5419, 8467] ⟨p2, p3, p5, p7, p13, p293, p5419, p8467, trivial⟩ (by decide +kernel)
theorem p38965966489277 : Nat.Prime 38965966489277 := luc 38965966489277 2 [2, 2, 53, 113, 1626563971] ⟨p2, p2, p53, p113, p1626563971, trivial⟩ (by decide +kernel)
theorem p49750454210771 : Nat.Prime 49750454210771 := luc 49750454210771 6 [2, 5, 61, 113, 349, 2068061] ⟨p2, p5, p61, p113, p349, p2068061, trivial⟩ (by decide +kernel)
theorem p59828266870451 : Nat.Prime 59828266870451 := luc 59828266870451 6 [2, 5, 5, 13, 92043487493] ⟨p2, p5, p5, p13, p92043487493, trivial⟩ (by decide +kernel)
theorem p64591617480167 : Nat.Prime 64591617480167 := luc 64591617480167 5 [2, 7, 17, 271393350757] ⟨p2, p7, p17, p271393350757, trivial⟩ (by decide +kernel)
theorem p108831704867773 : Nat.Prime 108831704867773 := luc 108831704867773 2 [2, 2, 3, 47, 39199, 4922677] ⟨p2, p2, p3, p47, p39199, p4922677, trivial⟩ (by decide +kernel)
theorem p170366337648391 : Nat.Prime 170366337648391 := luc 170366337648391 19 [2, 3, 5, 13, 3911, 5503, 20297] ⟨p2, p3, p5, p13, p3911, p5503, p20297, trivial⟩ (by decide +kernel)
theorem p209021760830797 : Nat.Prime 209021760830797 := luc 209021760830797 2 [2, 2, 3, 19, 1847, 496351981] ⟨p2, p2, p3, p19, p1847, p496351981, trivial⟩ (by decide +kernel)
theorem p239592986639407 : Nat.Prime 239592986639407 := luc 239592986639407 3 [2, 3, 3, 3, 31, 31, 59, 78253711] ⟨p2, p3, p3, p3, p31, p31, p59, p78253711, trivial⟩ (by decide +kernel)
theorem p286384755898313 : Nat.Prime 286384755898313 := luc 286384755898313 3 [2, 2, 2, 1867, 16607, 1154581] ⟨p2, p2, p2, p1867, p16607, p1154581, trivial⟩ (by decide +kernel)
theorem p485213757255919 : Nat.Prime 485213757255919 := luc 485213757255919 3 [2, 3, 3, 67, 647, 621844099] ⟨p2, p3, p3, p67, p647, p621844099, trivial⟩ (by decide +kernel)
theorem p548698931886239 : Nat.Prime 548698931886239 := luc 548698931886239 7 [2, 7, 17, 2305457697001] ⟨p2, p7, p17, p2305457697001, trivial⟩ (by decide +kernel)
theorem p614952375184247 : Nat.Prime 614952375184247 := luc 614952375184247 5 [2, 11, 386891, 72248723] ⟨p2, p11, p386891, p72248723, trivial⟩ (by decide +kernel)
theorem p647744898357289 : Nat.Prime 647744898357289 := luc 647744898357289 13 [2, 2, 2, 3, 3, 36847, 244157107] ⟨p2, p2, p2, p3, p3, p36847, p244157107, trivial⟩ (by decide +kernel)
theorem p678506884720991 : Nat.Prime 678506884720991 := luc 678506884720991 19 [2, 5, 13, 17, 29, 311, 34041101] ⟨p2, p5, p13, p17, p29, p311, p34041101, trivial⟩ (by decide +kernel)
theorem p858815250197479 : Nat.Prime 858815250197479 := luc 858815250197479 3 [2, 3, 7, 977, 69829, 299723] ⟨p2, p3, p7, p977, p69829, p299723, trivial⟩ (by decide +kernel)
theorem p1344501453800249 : Nat.Prime 1344501453800249 := luc 1344501453800249 3 [2, 2, 2, 20143, 8343478217] ⟨p2, p2, p2, p20143, p8343478217, trivial⟩ (by decide +kernel)
theorem p1634797868366809 : Nat.Prime 1634797868366809 := luc 1634797868366809 7 [2, 2, 2, 3, 3, 131, 173324625569] ⟨p2, p2, p2, p3, p3, p131, p173324625569, trivial⟩ (by decide +kernel)
theorem p1689371970306959 : Nat.Prime 1689371970306959 := luc 1689371970306959 7 [2, 7, 19, 63127, 100607069] ⟨p2, p7, p19, p63127, p100607069, trivial⟩ (by decide +kernel)
theorem p1794598881241129 : Nat.Prime 1794598881241129 := luc 1794598881241129 7 [2, 2, 2, 3, 47, 30841, 51585761] ⟨p2, p2, p2, p3, p47, p30841, p51585761, trivial⟩ (by decide +kernel)
theorem p3165747135988951 : Nat.Prime 3165747135988951 := luc 3165747135988951 3 [2, 3, 3, 5, 5, 7034993635531] ⟨p2, p3, p3, p5, p5, p7034993635531, trivial⟩ (by decide +kernel)
theorem p4369880937135407 : Nat.Prime 4369880937135407 := luc 4369880937135407 7 [2, 7, 11, 28375850241139] ⟨p2, p7, p11, p28375850241139, trivial⟩ (by decide +kernel)
theorem p4435628096370089 : Nat.Prime 4435628096370089 := luc 4435628096370089 3 [2, 2, 2, 113, 523307, 9376271] ⟨p2, p2, p2, p113, p523307, p9376271, trivial⟩ (by decide +kernel)
theorem p8588152501974791 : Nat.Prime 8588152501974791 := luc 8588152501974791 13 [2, 5, 858815250197479] ⟨p2, p5, p858815250197479, trivial⟩ (by decide +kernel)
theorem p14639548480279553 : Nat.Prime 14639548480279553 := luc 14639548480279553 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 175853, 81297641] ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p175853, p81297641, trivial⟩ (by decide +kernel)
theorem p18688252957873747 : Nat.Prime 18688252957873747 := luc 18688252957873747 2 [2, 3, 13, 239592986639407] ⟨p2, p3, p13, p239592986639407, trivial⟩ (by decide +kernel)
theorem p22456589524956751 : Nat.Prime 22456589524956751 := luc 22456589524956751 6 [2, 3, 5, 5, 5, 43, 71, 811, 12093023] ⟨p2, p3, p5, p5, p5, p43, p71, p811, p12093023, trivial⟩ (by decide +kernel)
theorem p27057904508106869 : Nat.Prime 27057904508106869 := luc 27057904508106869 2 [2, 2, 11, 614952375184247] ⟨p2, p2, p11, p614952375184247, trivial⟩ (by decide +kernel)
theorem p44903590548677143 : Nat.Prime 44903590548677143 := luc 44903590548677143 3 [2, 3, 27786179, 269340083] ⟨p2, p3, p27786179, p269340083, trivial⟩ (by decide +kernel)
theorem p54015769200234811 : Nat.Prime 54015769200234811 := luc 54015769200234811 3 [2, 3, 5, 19, 31, 18743, 163096601] ⟨p2, p3, p5, p19, p31, p18743, p163096601, trivial⟩ (by decide +kernel)
theorem p103275090282258623 : Nat.Prime 103275090282258623 := luc 103275090282258623 5 [2, 7, 13, 641, 2389, 370552729] ⟨p2, p7, p13, p641, p2389, p370552729, trivial⟩ (by decide +kernel)
theorem p103447408519304893 : Nat.Prime 103447408519304893 := luc 103447408519304893 5 [2, 2, 3, 3, 3, 3, 3, 3, 7, 19, 209267, 1274617] ⟨p2, p2, p3, p3, p3, p3, p3, p3, p7, p19, p209267, p1274617, trivial⟩ (by decide +kernel)
theorem p116958703421863903 : Nat.Prime 116958703421863903 := luc 116958703421863903 5 [2, 3, 13108747, 1487031311] ⟨p2, p3, p13108747, p1487031311, trivial⟩ (by decide +kernel)
theorem p148660169079065689 : Nat.Prime 148660169079065689 := luc 148660169079065689 28 [2, 2, 2, 3, 3, 3, 11, 79, 5641, 140399317] ⟨p2, p2, p2, p3, p3, p3, p11, p79, p5641, p140399317, trivial⟩ (by decide +kernel)
theorem p152454041890345319 : Nat.Prime 152454041890345319 := luc 152454041890345319 11 [2, 19, 349, 577, 1663, 11980139] ⟨p2, p19, p349, p577, p1663, p11980139, trivial⟩ (by decide +kernel)
theorem p158317054881482243 : Nat.Prime 158317054881482243 := luc 158317054881482243 2 [2, 394489, 200660924489] ⟨p2, p394489, p200660924489, trivial⟩ (by decide +kernel)
theorem p171763050039495821 : Nat.Prime 171763050039495821 := luc 171763050039495821 2 [2, 2, 5, 8588152501974791] ⟨p2, p2, p5, p8588152501974791, trivial⟩ (by decide +kernel)
theorem p326047151639861989 : Nat.Prime 326047151639861989 := luc 326047151639861989 6 [2, 2, 3, 7, 73, 6911, 14197, 541927] ⟨p2, p2, p3, p7, p73, p6911, p14197, p541927, trivial⟩ (by decide +kernel)
theorem p414694270833859459 : Nat.Prime 414694270833859459 := luc 414694270833859459 2 [2, 3, 3, 13, 41, 67, 1123, 2719, 211283] ⟨p2, p3, p3, p13, p41, p67, p1123, p2719, p211283, trivial⟩ (by decide +kernel)
theorem p419317254757572439 : Nat.Prime 419317254757572439 := luc 419317254757572439 3 [2, 3, 103, 678506884720991] ⟨p2, p3, p103, p678506884720991, trivial⟩ (by decide +kernel)
theorem p451436188909954559 : Nat.Prime 451436188909954559 := luc 451436188909954559 11 [2, 27739, 8137210946861] ⟨p2, p27739, p8137210946861, trivial⟩ (by decide +kernel)
theorem p476369302556040191 : Nat.Prime 476369302556040191 := luc 476369302556040191 14 [2, 5, 11, 17, 41, 607, 10235984351] ⟨p2, p5, p11, p17, p41, p607, p10235984351, trivial⟩ (by decide +kernel)
theorem p490778724292101677 : Nat.Prime 490778724292101677 := luc 490778724292101677 2 [2, 2, 41, 4470407, 669414037] ⟨p2, p2, p41, p4470407, p669414037, trivial⟩ (by decide +kernel)
theorem p626143331404278679 : Nat.Prime 626143331404278679 := luc 626143331404278679 3 [2, 3, 19, 2161, 2541640612307] ⟨p2, p3, p19, p2161, p2541640612307, trivial⟩ (by decide +kernel)
theorem p674897690529787763 : Nat.Prime 674897690529787763 := luc 674897690529787763 2 [2, 29, 12283727, 947283107] ⟨p2, p29, p12283727, p947283107, trivial⟩ (by decide +kernel)
theorem p1386748007300400887 : Nat.Prime 1386748007300400887 := luc 1386748007300400887 5 [2, 31, 383, 13997, 4172267303] ⟨p2, p31, p383, p13997, p4172267303, trivial⟩ (by decide +kernel)
theorem p1573157137368746521 : Nat.Prime 1573157137368746521 := luc 1573157137368746521 13 [2, 2, 2, 3, 3, 5, 4369880937135407] ⟨p2, p2, p2, p3, p3, p5, p4369880937135407, trivial⟩ (by decide +kernel)
theorem p2906708562617077793 : Nat.Prime 2906708562617077793 := luc 2906708562617077793 3 [2, 2, 2, 2, 2, 7, 7, 683, 2714155513843] ⟨p2, p2, p2, p2, p2, p7, p7, p683, p2714155513843, trivial⟩ (by decide +kernel)
theorem p4238155752801394033 : Nat.Prime 4238155752801394033 := luc 4238155752801394033 5 [2, 2, 2, 2, 3, 3, 3, 3, 3, 7, 25951, 6000653077] ⟨p2, p2, p2, p2, p3, p3, p3, p3, p3, p7, p25951, p6000653077, trivial⟩ (by decide +kernel)
theorem p4503754094849440159 : Nat.Prime 4503754094849440159 := luc 4503754094849440159 6 [2, 3, 7, 13, 17, 485213757255919] ⟨p2, p3, p7, p13, p17, p485213757255919, trivial⟩ (by decide +kernel)
theorem p5972315505385875917 : Nat.Prime 5972315505385875917 := luc 5972315505385875917 2 [2, 2, 43, 353, 491, 883, 226880617] ⟨p2, p2, p43, p353, p491, p883, p226880617, trivial⟩ (by decide +kernel)
theorem p7442161878130736389 : Nat.Prime 7442161878130736389 := luc 7442161878130736389 2 [2, 2, 3, 233, 11393, 233627438771] ⟨p2, p2, p3, p233, p11393, p233627438771, trivial⟩ (by decide +kernel)
theorem p8484619494294645589 : Nat.Prime 8484619494294645589 := luc 8484619494294645589 6 [2, 2, 3, 3, 3, 67, 109, 919, 11705549423] ⟨p2, p2, p3, p3, p3, p67, p109, p919, p11705549423, trivial⟩ (by decide +kernel)
theorem p9675995041997498327 : Nat.Prime 9675995041997498327 := luc 9675995041997498327 5 [2, 7, 19, 31, 383, 797, 1699, 2262569] ⟨p2, p7, p19, p31, p383, p797, p1699, p2262569, trivial⟩ (by decide +kernel)
theorem p10939285771578449447 : Nat.Prime 10939285771578449447 := luc 10939285771578449447 5 [2, 7, 7, 7, 19, 37, 47, 482627060821] ⟨p2, p7, p7, p7, p19, p37, p47, p482627060821, trivial⟩ (by decide +kernel)
theorem p13601398911964968817 : Nat.Prime 13601398911964968817 := luc 13601398911964968817 5 [2, 2, 2, 2, 3, 3, 3, 245071, 128471829403] ⟨p2, p2, p2, p2, p3, p3, p3, p245071, p128471829403, trivial⟩ (by decide +kernel)
theorem p15094093980130839241 : Nat.Prime 15094093980130839241 := luc 15094093980130839241 11 [2, 2, 2, 3, 5, 7, 139, 271, 477027781469] ⟨p2, p2, p2, p3, p5, p7, p139, p271, p477027781469, trivial⟩ (by decide +kernel)
theorem p16737129743253228623 : Nat.Prime 16737129743253228623 := luc 16737129743253228623 5 [2, 49121, 170366337648391] ⟨p2, p49121, p170366337648391, trivial⟩ (by decide +kernel)
theorem p18901013847552478189 : Nat.Prime 18901013847552478189 := luc 18901013847552478189 10 [2, 2, 3, 3, 3, 37, 751, 2064151, 3051253] ⟨p2, p2, p3, p3, p3, p37, p751, p2064151, p3051253, trivial⟩ (by decide +kernel)
theorem p34925043172378704029 : Nat.Prime 34925043172378704029 := luc 34925043172378704029 2 [2, 2, 19, 109, 105913, 39805913209] ⟨p2, p2, p19, p109, p105913, p39805913209, trivial⟩ (by decide +kernel)
theorem p45913403820199589351 : Nat.Prime 45913403820199589351 := luc 45913403820199589351 13 [2, 5, 5, 17, 54015769200234811] ⟨p2, p5, p5, p17, p54015769200234811, trivial⟩ (by decide +kernel)
theorem p84468962400579102601 : Nat.Prime 84468962400579102601 := luc 84468962400579102601 11 [2, 2, 2, 3, 3, 5, 5, 29, 1458533, 1109456801] ⟨p2, p2, p2, p3, p3, p5, p5, p29, p1458533, p1109456801, trivial⟩ (by decide +kernel)
theorem p108090098276386563817 : Nat.Prime 108090098276386563817 := luc 108090098276386563817 5 [2, 2, 2, 3, 4503754094849440159] ⟨p2, p2, p2, p3, p4503754094849440159, trivial⟩ (by decide +kernel)
theorem p110987933723150554207 : Nat.Prime 110987933723150554207 := luc 110987933723150554207 7 [2, 3, 3, 37, 419, 1873, 212348763593] ⟨p2, p3, p3, p37, p419, p1873, p212348763593, trivial⟩ (by decide +kernel)
theorem p177514025639632785463 : Nat.Prime 177514025639632785463 := luc 177514025639632785463 3 [2, 3, 41, 226483, 3186118738459] ⟨p2, p3, p41, p226483, p3186118738459, trivial⟩ (by decide +kernel)
theorem p183855032599561922987 : Nat.Prime 183855032599561922987 := luc 183855032599561922987 2 [2, 4919, 18688252957873747] ⟨p2, p4919, p18688252957873747, trivial⟩ (by decide +kernel)
theorem p191539393225818508531 : Nat.Prime 191539393225818508531 := luc 191539393225818508531 2 [2, 3, 3, 5, 11, 3917, 340409, 145100299] ⟨p2, p3, p3, p5, p11, p3917, p340409, p145100299, trivial⟩ (by decide +kernel)
theorem p467946460450866148537 : Nat.Prime 467946460450866148537 := luc 467946460450866148537 10 [2, 2, 2, 3, 31, 971, 647744898357289] ⟨p2, p2, p2, p3, p31, p971, p647744898357289, trivial⟩ (by decide +kernel)
theorem p1755860758583447519599 : Nat.Prime 1755860758583447519599 := luc 1755860758583447519599 7 [2, 3, 7, 7, 5972315505385875917] ⟨p2, p3, p7, p7, p5972315505385875917, trivial⟩ (by decide +kernel)
theorem p2434606978313964778603 : Nat.Prime 2434606978313964778603 := luc 2434606978313964778603 2 [2, 3, 3929, 103275090282258623] ⟨p2, p3, p3929, p103275090282258623, trivial⟩ (by decide +kernel)
theorem p7245961774720446475727 : Nat.Prime 7245961774720446475727 := luc 7245961774720446475727 5 [2, 7, 7, 47, 1573157137368746521] ⟨p2, p7, p7, p47, p1573157137368746521, trivial⟩ (by decide +kernel)
theorem p18649973054050227951487 : Nat.Prime 18649973054050227951487 := luc 18649973054050227951487 5 [2, 3, 89, 34925043172378704029] ⟨p2, p3, p89, p34925043172378704029, trivial⟩ (by decide +kernel)
theorem p19220664323577605458883 : Nat.Prime 19220664323577605458883 := luc 19220664323577605458883 2 [2, 13, 41, 43, 419317254757572439] ⟨p2, p13, p41, p43, p419317254757572439, trivial⟩ (by decide +kernel)
theorem p51803728807204570424047 : Nat.Prime 51803728807204570424047 := luc 51803728807204570424047 3 [2, 3, 7, 13, 23, 191, 1560049, 13844234143] ⟨p2, p3, p7, p13, p23, p191, p1560049, p13844234143, trivial⟩ (by decide +kernel)
theorem p53954246905840139866103 : Nat.Prime 53954246905840139866103 := luc 53954246905840139866103 5 [2, 223, 5387, 22456589524956751] ⟨p2, p223, p5387, p22456589524956751, trivial⟩ (by decide +kernel)
theorem p80251029281807412797191 : Nat.Prime 80251029281807412797191 := luc 80251029281807412797191 6 [2, 3, 5, 17, 461, 9020819, 37838467691] ⟨p2, p3, p5, p17, p461, p9020819, p37838467691, trivial⟩ (by decide +kernel)
theorem p190922155863953388603097 : Nat.Prime 190922155863953388603097 := luc 190922155863953388603097 5 [2, 2, 2, 3, 17, 467946460450866148537] ⟨p2, p2, p2, p3, p17, p467946460450866148537, trivial⟩ (by decide +kernel)
theorem p1554111864216137112721411 : Nat.Prime 1554111864216137112721411 := luc 1554111864216137112721411 2 [2, 3, 5, 51803728807204570424047] ⟨p2, p3, p5, p51803728807204570424047, trivial⟩ (by decide +kernel)
theorem p2026681919104601040124211 : Nat.Prime 2026681919104601040124211 := luc 2026681919104601040124211 2 [2, 5, 107, 179, 191, 263, 4573553, 46058093] ⟨p2, p5, p107, p179, p191, p263, p4573553, p46058093, trivial⟩ (by decide +kernel)
theorem p2185316277727511880341431 : Nat.Prime 2185316277727511880341431 := luc 2185316277727511880341431 3 [2, 3, 5, 229, 1663, 2939, 46747, 1392233191] ⟨p2, p3, p5, p229, p1663, p2939, p46747, p1392233191, trivial⟩ (by decide +kernel)
theorem p3954655606289838031967107 : Nat.Prime 3954655606289838031967107 := luc 3954655606289838031967107 2 [2, 3, 1597, 198313, 4846409, 429418999] ⟨p2, p3, p1597, p198313, p4846409, p429418999, trivial⟩ (by decide +kernel)
theorem p12493431810325443548273951 : Nat.Prime 12493431810325443548273951 := luc 12493431810325443548273951 17 [2, 5, 5, 13, 19220664323577605458883] ⟨p2, p5, p5, p13, p19220664323577605458883, trivial⟩ (by decide +kernel)
theorem p16213455352836808320993689 : Nat.Prime 16213455352836808320993689 := luc 16213455352836808320993689 3 [2, 2, 2, 2026681919104601040124211] ⟨p2, p2, p2, p2026681919104601040124211, trivial⟩ (by decide +kernel)
theorem p26188979973516177941109661 : Nat.Prime 26188979973516177941109661 := luc 26188979973516177941109661 2 [2, 2, 3, 5, 83, 569, 5857, 479239, 3292680541] ⟨p2, p2, p3, p5, p83, p569, p5857, p479239, p3292680541, trivial⟩ (by decide +kernel)
theorem p41564809713342327432113081 : Nat.Prime 41564809713342327432113081 := luc 41564809713342327432113081 3 [2, 2, 2, 5, 13, 43467608003, 1838894064893] ⟨p2, p2, p2, p5, p13, p43467608003, p1838894064893, trivial⟩ (by decide +kernel)
theorem p63254647809857388218467087 : Nat.Prime 63254647809857388218467087 := luc 63254647809857388218467087 6 [2, 3, 3, 23, 13967, 10939285771578449447] ⟨p2, p3, p3, p23, p13967, p10939285771578449447, trivial⟩ (by decide +kernel)
theorem p67702372069016618364956221 : Nat.Prime 67702372069016618364956221 := luc 67702372069016618364956221 14 [2, 2, 3, 3, 5, 89, 2498179, 37149727, 45536767] ⟨p2, p2, p3, p3, p5, p89, p2498179, p37149727, p45536767, trivial⟩ (by decide +kernel)
theorem p106406664475418129352333457 : Nat.Prime 106406664475418129352333457 := luc 106406664475418129352333457 15 [2, 2, 2, 2, 3, 3, 79, 2207, 4238155752801394033] ⟨p2, p2, p2, p2, p3, p3, p79, p2207, p4238155752801394033, trivial⟩ (by decide +kernel)
theorem p247943839116638939132508457 : Nat.Prime 247943839116638939132508457 := luc 247943839116638939132508457 10 [2, 2, 2, 3, 1388171, 7442161878130736389] ⟨p2, p2, p2, p3, p1388171, p7442161878130736389, trivial⟩ (by decide +kernel)
theorem p471401639523291202939973899 : Nat.Prime 471401639523291202939973899 := luc 471401639523291202939973899 2 [2, 3, 3, 26188979973516177941109661] ⟨p2, p3, p3, p26188979973516177941109661, trivial⟩ (by decide +kernel)
theorem p651108263368105429613589767 : Nat.Prime 651108263368105429613589767 := luc 651108263368105429613589767 5 [2, 67, 139, 55829, 626143331404278679] ⟨p2, p67, p139, p55829, p626143331404278679, trivial⟩ (by decide +kernel)
theorem p10966338127636022448712576351 : Nat.Prime 10966338127636022448712576351 := luc 10966338127636022448712576351 3 [2, 3, 3, 3, 5, 5, 13, 1506803, 414694270833859459] ⟨p2, p3, p3, p3, p5, p5, p13, p1506803, p414694270833859459, trivial⟩ (by decide +kernel)
theorem p41767166171584264527897163261 : Nat.Prime 41767166171584264527897163261 := luc 41767166171584264527897163261 10 [2, 2, 3, 5, 41591327, 16737129743253228623] ⟨p2, p2, p3, p5, p41591327, p16737129743253228623, trivial⟩ (by decide +kernel)
theorem p67371902886469210406042431979 : Nat.Prime 67371902886469210406042431979 := luc 67371902886469210406042431979 6 [2, 61, 167, 17519, 903029, 209021760830797] ⟨p2, p61, p167, p17519, p903029, p209021760830797, trivial⟩ (by decide +kernel)
theorem p83102195603140646616742500179 : Nat.Prime 83102195603140646616742500179 := luc 83102195603140646616742500179 2 [2, 11, 23, 31, 10794799, 490778724292101677] ⟨p2, p11, p23, p31, p10794799, p490778724292101677, trivial⟩ (by decide +kernel)
theorem p157233506182494479790565960451 : Nat.Prime 157233506182494479790565960451 := luc 157233506182494479790565960451 2 [2, 5, 5, 1439, 2185316277727511880341431] ⟨p2, p5, p5, p1439, p2185316277727511880341431, trivial⟩ (by decide +kernel)
theorem p157412595781613568117360340789 : Nat.Prime 157412595781613568117360340789 := luc 157412595781613568117360340789 6 [2, 2, 3, 19, 81371489, 8484619494294645589] ⟨p2, p2, p3, p19, p81371489, p8484619494294645589, trivial⟩ (by decide +kernel)
theorem p267588653270724295236976962463 : Nat.Prime 267588653270724295236976962463 := luc 267588653270724295236976962463 3 [2, 3, 521, 1277, 4441, 15094093980130839241] ⟨p2, p3, p521, p1277, p4441, p15094093980130839241, trivial⟩ (by decide +kernel)
theorem p1253014985147527935836914897831 : Nat.Prime 1253014985147527935836914897831 := luc 1253014985147527935836914897831 7 [2, 3, 5, 41767166171584264527897163261] ⟨p2, p3, p5, p41767166171584264527897163261, trivial⟩ (by decide +kernel)
theorem p3144670123649889595811319209021 : Nat.Prime 3144670123649889595811319209021 := luc 3144670123649889595811319209021 2 [2, 2, 5, 157233506182494479790565960451] ⟨p2, p2, p5, p157233506182494479790565960451, trivial⟩ (by decide +kernel)
theorem p10650517374720924751880547138119 : Nat.Prime 10650517374720924751880547138119 := luc 10650517374720924751880547138119 17 [2, 73, 83, 1946898839, 451436188909954559] ⟨p2, p73, p83, p1946898839, p451436188909954559, trivial⟩ (by decide +kernel)
theorem p34232259686191197620764638355903 : Nat.Prime 34232259686191197620764638355903 := luc 34232259686191197620764638355903 3 [2, 3, 3, 71, 140297, 190922155863953388603097] ⟨p2, p3, p3, p71, p140297, p190922155863953388603097, trivial⟩ (by decide +kernel)
theorem p283829242100860703162121206578367 : Nat.Prime 283829242100860703162121206578367 := luc 283829242100860703162121206578367 5 [2, 83, 11501498498509, 148660169079065689] ⟨p2, p83, p11501498498509, p148660169079065689, trivial⟩ (by decide +kernel)
theorem p3487543355678139951640365638151829 : Nat.Prime 3487543355678139951640365638151829 := luc 3487543355678139951640365638151829 2 [2, 2, 3, 3, 3, 11, 131, 331, 67702372069016618364956221] ⟨p2, p2, p3, p3, p3, p11, p131, p331, p67702372069016618364956221, trivial⟩ (by decide +kernel)
theorem p11338979714415694935530945942609219 : Nat.Prime 11338979714415694935530945942609219 := luc 11338979714415694935530945942609219 2 [2, 38411929, 106433983, 1386748007300400887] ⟨p2, p38411929, p106433983, p1386748007300400887, trivial⟩ (by decide +kernel)
theorem p12793928792419967936357716307997889 : Nat.Prime 12793928792419967936357716307997889 := luc 12793928792419967936357716307997889 7 [2, 2, 2, 2, 2, 2, 3, 101, 2032271, 5426168609, 59828266870451] ⟨p2, p2, p2, p2, p2, p2, p3, p101, p2032271, p5426168609, p59828266870451, trivial⟩ (by decide +kernel)
theorem p14308946987692126033170678592089413 : Nat.Prime 14308946987692126033170678592089413 := luc 14308946987692126033170678592089413 2 [2, 2, 11, 13, 3452356273, 7245961774720446475727] ⟨p2, p2, p11, p13, p3452356273, p7245961774720446475727, trivial⟩ (by decide +kernel)
theorem p51175715169679871745430865231991557 : Nat.Prime 51175715169679871745430865231991557 := luc 51175715169679871745430865231991557 2 [2, 2, 12793928792419967936357716307997889] ⟨p2, p2, p12793928792419967936357716307997889, trivial⟩ (by decide +kernel)
theorem p288884270952891235532587664512714697 : Nat.Prime 288884270952891235532587664512714697 := luc 288884270952891235532587664512714697 3 [2, 2, 2, 13, 211, 19457, 809737, 22767181, 36701091305971] ⟨p2, p2, p2, p13, p211, p19457, p809737, p22767181, p36701091305971, trivial⟩ (by decide +kernel)
theorem p1860686831990350144340391527521391957 : Nat.Prime 1860686831990350144340391527521391957 := luc 1860686831990350144340391527521391957 2 [2, 2, 13, 17, 115201, 966673181, 18901013847552478189] ⟨p2, p2, p13, p17, p115201, p966673181, p18901013847552478189, trivial⟩ (by decide +kernel)
theorem p3046295990074376893239351282976429219 : Nat.Prime 3046295990074376893239351282976429219 := luc 3046295990074376893239351282976429219 7 [2, 3, 7, 19, 257, 7710739, 3510799003, 548698931886239] ⟨p2, p3, p7, p19, p257, p7710739, p3510799003, p548698931886239, trivial⟩ (by decide +kernel)
theorem p4428526056376790010249497896708146817 : Nat.Prime 4428526056376790010249497896708146817 := luc 4428526056376790010249497896708146817 5 [2, 2, 2, 2, 2, 2, 2, 3, 1123, 4463, 3027293, 67024193, 11340580521799] ⟨p2, p2, p2, p2, p2, p2, p2, p3, p1123, p4463, p3027293, p67024193, p11340580521799, trivial⟩ (by decide +kernel)
theorem p4727251261496149616130323752099746119 : Nat.Prime 4727251261496149616130323752099746119 := luc 4727251261496149616130323752099746119 7 [2, 11, 13, 67, 3900097, 63254647809857388218467087] ⟨p2, p11, p13, p67, p3900097, p63254647809857388218467087, trivial⟩ (by decide +kernel)
theorem p14444213547644561776629383225635734851 : Nat.Prime 14444213547644561776629383225635734851 := luc 14444213547644561776629383225635734851 2 [2, 5, 5, 288884270952891235532587664512714697] ⟨p2, p5, p5, p288884270952891235532587664512714697, trivial⟩ (by decide +kernel)
theorem p808875958668095459491245460635601151657 : Nat.Prime 808875958668095459491245460635601151657 := luc 808875958668095459491245460635601151657 3 [2, 2, 2, 7, 14444213547644561776629383225635734851] ⟨p2, p2, p2, p7, p14444213547644561776629383225635734851, trivial⟩ (by decide +kernel)
theorem p71895563452836833868897631143037191910079 : Nat.Prime 71895563452836833868897631143037191910079 := luc 71895563452836833868897631143037191910079 11 [2, 7, 468287347127, 10966338127636022448712576351] ⟨p2, p7, p468287347127, p10966338127636022448712576351, trivial⟩ (by decide +kernel)
theorem p224282359921186265595837213212945704517971 : Nat.Prime 224282359921186265595837213212945704517971 := luc 224282359921186265595837213212945704517971 10 [2, 3, 5, 1742677, 9100513, 471401639523291202939973899] ⟨p2, p3, p5, p1742677, p9100513, p471401639523291202939973899, trivial⟩ (by decide +kernel)
theorem p849002083111800684817572661617847406425343 : Nat.Prime 849002083111800684817572661617847406425343 := luc 849002083111800684817572661617847406425343 5 [2, 97, 6317, 67447, 550751011, 18649973054050227951487] ⟨p2, p97, p6317, p67447, p550751011, p18649973054050227951487, trivial⟩ (by decide +kernel)
theorem p1601980585119362228946916667330803116682561 : Nat.Prime 1601980585119362228946916667330803116682561 := luc 1601980585119362228946916667330803116682561 11 [2, 2, 2, 2, 2, 2, 3, 5, 17, 541, 1634797868366809, 110987933723150554207] ⟨p2, p2, p2, p2, p2, p2, p3, p5, p17, p541, p1634797868366809, p110987933723150554207, trivial⟩ (by decide +kernel)
theorem p2127234582460917533302825479605006476486139 : Nat.Prime 2127234582460917533302825479605006476486139 := luc 2127234582460917533302825479605006476486139 2 [2, 11, 31741, 3046295990074376893239351282976429219] ⟨p2, p11, p31741, p3046295990074376893239351282976429219, trivial⟩ (by decide +kernel)
theorem p172003648654523148320479172595298762995697703 : Nat.Prime 172003648654523148320479172595298762995697703 := luc 172003648654523148320479172595298762995697703 5 [2, 79, 42953, 89939, 20718363002471, 13601398911964968817] ⟨p2, p79, p42953, p89939, p20718363002471, p13601398911964968817, trivial⟩ (by decide +kernel)
theorem p47448080609948962623316879354152088708689555017 : Nat.Prime 47448080609948962623316879354152088708689555017 := luc 47448080609948962623316879354152088708689555017 3 [2, 2, 2, 31, 37, 163, 201529282613, 157412595781613568117360340789] ⟨p2, p2, p2, p31, p37, p163, p201529282613, p157412595781613568117360340789, trivial⟩ (by decide +kernel)
theorem p1379638707432483017438873933411301279516763674503 : Nat.Prime 1379638707432483017438873933411301279516763674503 := luc 1379638707432483017438873933411301279516763674503 5 [2, 35353, 285189529, 38965966489277, 1755860758583447519599] ⟨p2, p35353, p285189529, p38965966489277, p1755860758583447519599, trivial⟩ (by decide +kernel)
theorem p34258343529703720321150913781715958160957098380163 : Nat.Prime 34258343529703720321150913781715958160957098380163 := luc 34258343529703720321150913781715958160957098380163 2 [2, 103, 37552593431, 4428526056376790010249497896708146817] ⟨p2, p103, p37552593431, p4428526056376790010249497896708146817, trivial⟩ (by decide +kernel)
theorem p500514253548258275565468424144242176856780487978741 : Nat.Prime 500514253548258275565468424144242176856780487978741 := luc 500514253548258275565468424144242176856780487978741 18 [2, 2, 3, 3, 3, 3, 5, 13, 5023, 417273617, 11338979714415694935530945942609219] ⟨p2, p2, p3, p3, p3, p3, p5, p13, p5023, p417273617, p11338979714415694935530945942609219, trivial⟩ (by decide +kernel)
theorem p6616883967284672681406650866013092191387051550019489467 : Nat.Prime 6616883967284672681406650866013092191387051550019489467 := luc 6616883967284672681406650866013092191387051550019489467 2 [2, 3, 3, 3, 3, 3, 17, 3271, 1368439, 834351043, 2672162819, 80251029281807412797191] ⟨p2, p3, p3, p3, p3, p3, p17, p3271, p1368439, p834351043, p2672162819, p80251029281807412797191, trivial⟩ (by decide +kernel)
theorem p151701194826300888561946112443380097781785623670038878331437 : Nat.Prime 151701194826300888561946112443380097781785623670038878331437 := luc 151701194826300888561946112443380097781785623670038878331437 2 [2, 2, 7, 1583843, 8874875631871, 158317054881482243, 2434606978313964778603] ⟨p2, p2, p7, p1583843, p8874875631871, p158317054881482243, p2434606978313964778603, trivial⟩ (by decide +kernel)
theorem p212984100442660893556031719174071935436183143847345077237729 : Nat.Prime 212984100442660893556031719174071935436183143847345077237729 := luc 212984100442660893556031719174071935436183143847345077237729 3 [2, 2, 2, 2, 2, 11, 79, 1047887, 1756931149, 16778568781001, 247943839116638939132508457] ⟨p2, p2, p2, p2, p2, p11, p79, p1047887, p1756931149, p16778568781001, p247943839116638939132508457, trivial⟩ (by decide +kernel)
theorem p680908370342896602799385094783483211443751659476095445421643 : Nat.Prime 680908370342896602799385094783483211443751659476095445421643 := luc 680908370342896602799385094783483211443751659476095445421643 5 [2, 3, 3, 11, 3354037991, 326047151639861989, 3144670123649889595811319209021] ⟨p2, p3, p3, p11, p3354037991, p326047151639861989, p3144670123649889595811319209021, trivial⟩ (by decide +kernel)
theorem p968504773894951955801198627973712605156668448848939582755699 : Nat.Prime 968504773894951955801198627973712605156668448848939582755699 := luc 968504773894951955801198627973712605156668448848939582755699 2 [2, 3, 17, 19, 43, 142297, 1096831, 2405516101, 286384755898313, 108090098276386563817] ⟨p2, p3, p17, p19, p43, p142297, p1096831, p2405516101, p286384755898313, p108090098276386563817, trivial⟩ (by decide +kernel)
theorem p9520815741103665160876983410946400144426818448139964245330663 : Nat.Prime 9520815741103665160876983410946400144426818448139964245330663 := luc 9520815741103665160876983410946400144426818448139964245330663 7 [2, 7, 7, 37, 157, 191, 63467, 1379638707432483017438873933411301279516763674503] ⟨p2, p7, p7, p37, p157, p191, p63467, p1379638707432483017438873933411301279516763674503, trivial⟩ (by decide +kernel)
theorem p11406708775025945519257523361142372531252601465290286810759093 : Nat.Prime 11406708775025945519257523361142372531252601465290286810759093 := luc 11406708775025945519257523361142372531252601465290286810759093 2 [2, 2, 1061, 3165747135988951, 849002083111800684817572661617847406425343] ⟨p2, p2, p1061, p3165747135988951, p849002083111800684817572661617847406425343, trivial⟩ (by decide +kernel)
theorem p81656574496631189297510658721719657165969030259351794101298494089 : Nat.Prime 81656574496631189297510658721719657165969030259351794101298494089 := luc 81656574496631189297510658721719657165969030259351794101298494089 17 [2, 2, 2, 3, 3, 1171, 968504773894951955801198627973712605156668448848939582755699] ⟨p2, p2, p2, p3, p3, p1171, p968504773894951955801198627973712605156668448848939582755699, trivial⟩ (by decide +kernel)
theorem p898222319462943082272617245938916228825534398075325934030207574589 : Nat.Prime 898222319462943082272617245938916228825534398075325934030207574589 := luc 898222319462943082272617245938916228825534398075325934030207574589 2 [2, 2, 3, 11, 13, 11019609178547, 177514025639632785463, 267588653270724295236976962463] ⟨p2, p2, p3, p11, p13, p11019609178547, p177514025639632785463, p267588653270724295236976962463, trivial⟩ (by decide +kernel)
theorem p9880445514092373904998789705328078517080878378828585274332283320229 : Nat.Prime 9880445514092373904998789705328078517080878378828585274332283320229 := luc 9880445514092373904998789705328078517080878378828585274332283320229 6 [2, 2, 3, 3, 24061, 11406708775025945519257523361142372531252601465290286810759093] ⟨p2, p2, p3, p3, p24061, p11406708775025945519257523361142372531252601465290286810759093, trivial⟩ (by decide +kernel)
theorem s1806 : Prefix 742332495423919902704642352015633246963354820539561764557271425 7423324954239199027046423520156332469633548205395617645572714225 := jump s1805 (direct 742332495423919902704642352015633246963354820539561764557271423 7423324954239199027046423520156332469633548205395617645572714229 1 (by decide +kernel)) (by decide +kernel)
theorem s1807 : Prefix 742332495423919902704642352015633246963354820539561764557271428 7423324954239199027046423520156332469633548205395617645572714216 := jump s1806 (direct 742332495423919902704642352015633246963354820539561764557271425 7423324954239199027046423520156332469633548205395617645572714225 2 (by decide +kernel)) (by decide +kernel)
theorem s1808 : Prefix 742332495423919902704642352015633246963354820539561764557271448 7423324954239199027046423520156332469633548205395617645572714150 := jump s1807 (direct 742332495423919902704642352015633246963354820539561764557271428 7423324954239199027046423520156332469633548205395617645572714216 19 (by decide +kernel)) (by decide +kernel)
theorem s1809 : Prefix 742332495423919902704642352015633246963354820539561764557271449 7423324954239199027046423520156332469633548205395617645572714147 := jump s1808 (direct 742332495423919902704642352015633246963354820539561764557271448 7423324954239199027046423520156332469633548205395617645572714150 0 (by decide +kernel)) (by decide +kernel)
theorem s1810 : Prefix 742332495423919902704642352015633246963354820539561764557271458 7423324954239199027046423520156332469633548205395617645572714128 := jump s1809 (direct 742332495423919902704642352015633246963354820539561764557271449 7423324954239199027046423520156332469633548205395617645572714147 8 (by decide +kernel)) (by decide +kernel)
theorem s1811 : Prefix 742332495423919902704642352015633246963354820539561764557271461 7423324954239199027046423520156332469633548205395617645572714123 := jump s1810 (direct 742332495423919902704642352015633246963354820539561764557271458 7423324954239199027046423520156332469633548205395617645572714128 2 (by decide +kernel)) (by decide +kernel)
theorem s1812 : Prefix 742332495423919902704642352015633246963354820539561764557271463 7423324954239199027046423520156332469633548205395617645572714109 := jump s1811 (direct 742332495423919902704642352015633246963354820539561764557271461 7423324954239199027046423520156332469633548205395617645572714123 1 (by decide +kernel)) (by decide +kernel)
theorem s1813 : Prefix 742332495423919902704642352015633246963354820539561764557283210 7423324954239199027046423520156332469633548205395617645572686146 := jump s1812 (factored 742332495423919902704642352015633246963354820539561764557271463 7423324954239199027046423520156332469633548205395617645572714109 11746 [16217, 261728905901, 1344501453800249, 14308946987692126033170678592089413] ⟨p16217, p261728905901, p1344501453800249, p14308946987692126033170678592089413, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1814 : Prefix 742332495423919902704642352015633246963354820539561764557283212 7423324954239199027046423520156332469633548205395617645572686142 := jump s1813 (direct 742332495423919902704642352015633246963354820539561764557283210 7423324954239199027046423520156332469633548205395617645572686146 1 (by decide +kernel)) (by decide +kernel)
theorem s1815 : Prefix 742332495423919902704642352015633246963354820539561764557283216 7423324954239199027046423520156332469633548205395617645572686132 := jump s1814 (direct 742332495423919902704642352015633246963354820539561764557283212 7423324954239199027046423520156332469633548205395617645572686142 3 (by decide +kernel)) (by decide +kernel)
theorem s1816 : Prefix 742332495423919902704642352015633246963354820539561764557400766 7423324954239199027046423520156332469633548205395617645572448660 := jump s1815 (factored 742332495423919902704642352015633246963354820539561764557283216 7423324954239199027046423520156332469633548205395617645572686132 117549 [119923, 680908370342896602799385094783483211443751659476095445421643] ⟨p119923, p680908370342896602799385094783483211443751659476095445421643, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1817 : Prefix 742332495423919902704642352015633246963354820539561764557400772 7423324954239199027046423520156332469633548205395617645572448636 := jump s1816 (direct 742332495423919902704642352015633246963354820539561764557400766 7423324954239199027046423520156332469633548205395617645572448660 5 (by decide +kernel)) (by decide +kernel)
theorem s1818 : Prefix 8165657449663118929751065872171965716596903025935179410129849409 81656574496631189297510658721719657165969030259351794101298494089 := restart s1817 p81656574496631189297510658721719657165969030259351794101298494089
theorem s1819 : Prefix 8165657449663118929751065872171965716596903025935179410129849411 81656574496631189297510658721719657165969030259351794101298494085 := jump s1818 (direct 8165657449663118929751065872171965716596903025935179410129849409 81656574496631189297510658721719657165969030259351794101298494089 1 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1820 : Prefix 8165657449663118929751065872171965716596903025935179410129849589 81656574496631189297510658721719657165969030259351794101298493625 := jump s1819 (appendClear (i:=88) (j:=89) (direct 8165657449663118929751065872171965716596903025935179410129849411 81656574496631189297510658721719657165969030259351794101298494085 88 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025935179410129849499 81656574496631189297510658721719657165969030259351794101298493997 89 (by decide +kernel))) (by decide +kernel)
theorem s1821 : Prefix 8165657449663118929751065872171965716596903025935179410129849592 81656574496631189297510658721719657165969030259351794101298493616 := jump s1820 (direct 8165657449663118929751065872171965716596903025935179410129849589 81656574496631189297510658721719657165969030259351794101298493625 2 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1822 : Prefix 8165657449663118929751065872171965716596903025935179410129849972 81656574496631189297510658721719657165969030259351794101298492774 := jump s1821 (appendClear (i:=189) (j:=190) (appendClear (i:=94) (j:=95) (direct 8165657449663118929751065872171965716596903025935179410129849592 81656574496631189297510658721719657165969030259351794101298493616 94 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025935179410129849686 81656574496631189297510658721719657165969030259351794101298493522 95 (by decide +kernel))) (appendClear (i:=95) (j:=95) (direct 8165657449663118929751065872171965716596903025935179410129849781 81656574496631189297510658721719657165969030259351794101298493427 95 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025935179410129849876 81656574496631189297510658721719657165969030259351794101298493332 95 (by decide +kernel)))) (by decide +kernel)
theorem s1823 : Prefix 8165657449663118929751065872171965716596903025935179410129850003 81656574496631189297510658721719657165969030259351794101298492697 := jump s1822 (direct 8165657449663118929751065872171965716596903025935179410129849972 81656574496631189297510658721719657165969030259351794101298492774 30 (by decide +kernel)) (by decide +kernel)
theorem s1824 : Prefix 8165657449663118929751065872171965716596903025935179410129850005 81656574496631189297510658721719657165969030259351794101298492693 := jump s1823 (direct 8165657449663118929751065872171965716596903025935179410129850003 81656574496631189297510658721719657165969030259351794101298492697 1 (by decide +kernel)) (by decide +kernel)
theorem s1825 : Prefix 8165657449663118929751065872171965716596903025935179410129854392 81656574496631189297510658721719657165969030259351794101298474404 := jump s1824 (factored 8165657449663118929751065872171965716596903025935179410129850005 81656574496631189297510658721719657165969030259351794101298492693 4386 [13903, 12733882755547, 476369302556040191, 10650517374720924751880547138119] ⟨p13903, p12733882755547, p476369302556040191, p10650517374720924751880547138119, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1826 : Prefix 8165657449663118929751065872171965716596903025935179410129854452 81656574496631189297510658721719657165969030259351794101298471646 := jump s1825 (direct 8165657449663118929751065872171965716596903025935179410129854392 81656574496631189297510658721719657165969030259351794101298474404 59 (by decide +kernel)) (by decide +kernel)
theorem s1827 : Prefix 8165657449663118929751065872171965716596903025935179410129854454 81656574496631189297510658721719657165969030259351794101298471642 := jump s1826 (direct 8165657449663118929751065872171965716596903025935179410129854452 81656574496631189297510658721719657165969030259351794101298471646 1 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1828 : Prefix 8165657449663118929751065872171965716596903025935179410129854597 81656574496631189297510658721719657165969030259351794101298471259 := jump s1827 (appendClear (i:=71) (j:=71) (direct 8165657449663118929751065872171965716596903025935179410129854454 81656574496631189297510658721719657165969030259351794101298471642 71 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025935179410129854525 81656574496631189297510658721719657165969030259351794101298471571 71 (by decide +kernel))) (by decide +kernel)
theorem s1829 : Prefix 8165657449663118929751065872171965716596903025935179410130082782 81656574496631189297510658721719657165969030259351794101297919982 := jump s1828 (factored 8165657449663118929751065872171965716596903025935179410129854597 81656574496631189297510658721719657165969030259351794101298471259 228184 [323093, 332953883, 64591617480167, 674897690529787763, 191539393225818508531] ⟨p323093, p332953883, p64591617480167, p674897690529787763, p191539393225818508531, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1830 : Prefix 8165657449663118929751065872171965716596903025935179410130082784 81656574496631189297510658721719657165969030259351794101297919978 := jump s1829 (direct 8165657449663118929751065872171965716596903025935179410130082782 81656574496631189297510658721719657165969030259351794101297919982 1 (by decide +kernel)) (by decide +kernel)
theorem s1831 : Prefix 8165657449663118929751065872171965716596903025935179410130082790 81656574496631189297510658721719657165969030259351794101297919966 := jump s1830 (direct 8165657449663118929751065872171965716596903025935179410130082784 81656574496631189297510658721719657165969030259351794101297919978 5 (by decide +kernel)) (by decide +kernel)
theorem s1832 : Prefix 8165657449663118929751065872171965716596903025935179410130082812 81656574496631189297510658721719657165969030259351794101297919872 := jump s1831 (direct 8165657449663118929751065872171965716596903025935179410130082790 81656574496631189297510658721719657165969030259351794101297919966 21 (by decide +kernel)) (by decide +kernel)
theorem s1833 : Prefix 8165657449663118929751065872171965716596903025935179410130082815 81656574496631189297510658721719657165969030259351794101297919859 := jump s1832 (direct 8165657449663118929751065872171965716596903025935179410130082812 81656574496631189297510658721719657165969030259351794101297919872 2 (by decide +kernel)) (by decide +kernel)
theorem s1834 : Prefix 8165657449663118929751065872171965716596903025935179410130082817 81656574496631189297510658721719657165969030259351794101297919855 := jump s1833 (direct 8165657449663118929751065872171965716596903025935179410130082815 81656574496631189297510658721719657165969030259351794101297919859 1 (by decide +kernel)) (by decide +kernel)
theorem s1835 : Prefix 8165657449663118929751065872171965716596903025935248666669279735 81656574496631189297510658721719657165969030259351616013053855165 := jump s1834 (factored 8165657449663118929751065872171965716596903025935179410130082817 81656574496631189297510658721719657165969030259351794101297919855 69256539196917 [108831704867773, 4435628096370089, 1860686831990350144340391527521391957] ⟨p108831704867773, p4435628096370089, p1860686831990350144340391527521391957, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1836 : Prefix 8165657449663118929751065872171965716596903025935248666669336272 81656574496631189297510658721719657165969030259351616013053737668 := jump s1835 (factored 8165657449663118929751065872171965716596903025935248666669279735 81656574496631189297510658721719657165969030259351616013053855165 56536 [60961, 4265731, 41564809713342327432113081, 83102195603140646616742500179] ⟨p60961, p4265731, p41564809713342327432113081, p83102195603140646616742500179, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1837 : Prefix 8165657449663118929751065872171965716596903025935248666669428813 81656574496631189297510658721719657165969030259351616013053550785 := jump s1836 (factored 8165657449663118929751065872171965716596903025935248666669336272 81656574496631189297510658721719657165969030259351616013053737668 92540 [94343, 9520815741103665160876983410946400144426818448139964245330663] ⟨p94343, p9520815741103665160876983410946400144426818448139964245330663, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1838 : Prefix 8165657449663118929751065872171965716596903025935248666669428816 81656574496631189297510658721719657165969030259351616013053550780 := jump s1837 (direct 8165657449663118929751065872171965716596903025935248666669428813 81656574496631189297510658721719657165969030259351616013053550785 2 (by decide +kernel)) (by decide +kernel)
theorem s1839 : Prefix 8165657449663118929751065872171965716596903025935248666669428856 81656574496631189297510658721719657165969030259351616013053550698 := jump s1838 (direct 8165657449663118929751065872171965716596903025935248666669428816 81656574496631189297510658721719657165969030259351616013053550780 39 (by decide +kernel)) (by decide +kernel)
theorem s1840 : Prefix 8165657449663118929751065872171965716596903025935248666677327687 81656574496631189297510658721719657165969030259351616013016341269 := jump s1839 (factored 8165657449663118929751065872171965716596903025935248666669428856 81656574496631189297510658721719657165969030259351616013053550698 7898830 [29310599, 645863140003, 47448080609948962623316879354152088708689555017] ⟨p29310599, p645863140003, p47448080609948962623316879354152088708689555017, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1841 : Prefix 8165657449663118929751065872171965716596903025935248666677327690 81656574496631189297510658721719657165969030259351616013016341264 := jump s1840 (direct 8165657449663118929751065872171965716596903025935248666677327687 81656574496631189297510658721719657165969030259351616013016341269 2 (by decide +kernel)) (by decide +kernel)
theorem s1842 : Prefix 8165657449663118929751065872171965716596903025935248666677327703 81656574496631189297510658721719657165969030259351616013016341223 := jump s1841 (direct 8165657449663118929751065872171965716596903025935248666677327690 81656574496631189297510658721719657165969030259351616013016341264 12 (by decide +kernel)) (by decide +kernel)
theorem s1843 : Prefix 8165657449663118929751065872171965716596903025935248666677327705 81656574496631189297510658721719657165969030259351616013016341213 := jump s1842 (direct 8165657449663118929751065872171965716596903025935248666677327703 81656574496631189297510658721719657165969030259351616013016341223 1 (by decide +kernel)) (by decide +kernel)
theorem s1844 : Prefix 8165657449663118929751065872171965716596903025935248666677327741 81656574496631189297510658721719657165969030259351616013016341105 := jump s1843 (direct 8165657449663118929751065872171965716596903025935248666677327705 81656574496631189297510658721719657165969030259351616013016341213 35 (by decide +kernel)) (by decide +kernel)
theorem s1845 : Prefix 8165657449663118929751065872171965716596903025959767611343157958 81656574496631189297510658721719657165969030259300039163842404020 := jump s1844 (factored 8165657449663118929751065872171965716596903025935248666677327741 81656574496631189297510658721719657165969030259351616013016341105 24518944665830216 [27057904508106869, 116958703421863903, 283829242100860703162121206578367] ⟨p27057904508106869, p116958703421863903, p283829242100860703162121206578367, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1846 : Prefix 8165657449663118929751065872171965716596903025959767611343157961 81656574496631189297510658721719657165969030259300039163842404015 := jump s1845 (direct 8165657449663118929751065872171965716596903025959767611343157958 81656574496631189297510658721719657165969030259300039163842404020 2 (by decide +kernel)) (by decide +kernel)
theorem s1847 : Prefix 8165657449663118929751065872171965716596903025959767611343157976 81656574496631189297510658721719657165969030259300039163842403964 := jump s1846 (direct 8165657449663118929751065872171965716596903025959767611343157961 81656574496631189297510658721719657165969030259300039163842404015 14 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1848 : Prefix 8165657449663118929751065872171965716596903025959767611343161159 81656574496631189297510658721719657165969030259300039163842386899 := jump s1847 (appendClear (i:=1591) (j:=1591) (appendClear (i:=795) (j:=796) (appendClear (i:=397) (j:=398) (appendClear (i:=198) (j:=199) (appendClear (i:=99) (j:=99) (direct 8165657449663118929751065872171965716596903025959767611343157976 81656574496631189297510658721719657165969030259300039163842403964 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343158075 81656574496631189297510658721719657165969030259300039163842403865 99 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343158174 81656574496631189297510658721719657165969030259300039163842403766 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343158273 81656574496631189297510658721719657165969030259300039163842403667 100 (by decide +kernel)))) (appendClear (i:=199) (j:=199) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343158373 81656574496631189297510658721719657165969030259300039163842403567 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343158472 81656574496631189297510658721719657165969030259300039163842403468 100 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343158572 81656574496631189297510658721719657165969030259300039163842403368 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343158671 81656574496631189297510658721719657165969030259300039163842403269 100 (by decide +kernel))))) (appendClear (i:=398) (j:=398) (appendClear (i:=199) (j:=199) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343158771 81656574496631189297510658721719657165969030259300039163842403169 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343158870 81656574496631189297510658721719657165969030259300039163842403070 100 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343158970 81656574496631189297510658721719657165969030259300039163842402970 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343159069 81656574496631189297510658721719657165969030259300039163842402871 100 (by decide +kernel)))) (appendClear (i:=199) (j:=199) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343159169 81656574496631189297510658721719657165969030259300039163842402771 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343159268 81656574496631189297510658721719657165969030259300039163842402672 100 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343159368 81656574496631189297510658721719657165969030259300039163842402572 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343159467 81656574496631189297510658721719657165969030259300039163842402473 100 (by decide +kernel)))))) (appendClear (i:=795) (j:=796) (appendClear (i:=397) (j:=398) (appendClear (i:=198) (j:=199) (appendClear (i:=99) (j:=99) (direct 8165657449663118929751065872171965716596903025959767611343159567 81656574496631189297510658721719657165969030259300039163842402373 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343159666 81656574496631189297510658721719657165969030259300039163842402274 99 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343159765 81656574496631189297510658721719657165969030259300039163842402175 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343159864 81656574496631189297510658721719657165969030259300039163842402076 100 (by decide +kernel)))) (appendClear (i:=199) (j:=199) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343159964 81656574496631189297510658721719657165969030259300039163842401976 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343160063 81656574496631189297510658721719657165969030259300039163842401877 100 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343160163 81656574496631189297510658721719657165969030259300039163842401777 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343160262 81656574496631189297510658721719657165969030259300039163842401678 100 (by decide +kernel))))) (appendClear (i:=398) (j:=398) (appendClear (i:=199) (j:=199) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343160362 81656574496631189297510658721719657165969030259300039163842401578 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343160461 81656574496631189297510658721719657165969030259300039163842401479 100 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343160561 81656574496631189297510658721719657165969030259300039163842401379 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343160660 81656574496631189297510658721719657165969030259300039163842401280 100 (by decide +kernel)))) (appendClear (i:=199) (j:=199) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343160760 81656574496631189297510658721719657165969030259300039163842401180 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343160859 81656574496631189297510658721719657165969030259300039163842401081 100 (by decide +kernel))) (appendClear (i:=99) (j:=100) (direct 8165657449663118929751065872171965716596903025959767611343160959 81656574496631189297510658721719657165969030259300039163842400981 99 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025959767611343161058 81656574496631189297510658721719657165969030259300039163842400882 100 (by decide +kernel))))))) (by decide +kernel)
theorem s1849 : Prefix 8165657449663118929751065872171965716596903025959767611343161160 81656574496631189297510658721719657165969030259300039163842386892 := jump s1848 (direct 8165657449663118929751065872171965716596903025959767611343161159 81656574496631189297510658721719657165969030259300039163842386899 0 (by decide +kernel)) (by decide +kernel)
theorem s1850 : Prefix 8165657449663118929751065872171965716596903025959767611343161162 81656574496631189297510658721719657165969030259300039163842386888 := jump s1849 (direct 8165657449663118929751065872171965716596903025959767611343161160 81656574496631189297510658721719657165969030259300039163842386892 1 (by decide +kernel)) (by decide +kernel)
theorem s1851 : Prefix 8165657449663118929751065872171965716596903025960200396170044883 81656574496631189297510658721719657165969030259297917007045196209 := jump s1850 (factored 8165657449663118929751065872171965716596903025959767611343161162 81656574496631189297510658721719657165969030259300039163842386888 432784826883720 [1689371970306959, 152454041890345319, 3487543355678139951640365638151829] ⟨p1689371970306959, p152454041890345319, p3487543355678139951640365638151829, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1852 : Prefix 8165657449663118929751065872171965716596903025960200396170044885 81656574496631189297510658721719657165969030259297917007045196205 := jump s1851 (direct 8165657449663118929751065872171965716596903025960200396170044883 81656574496631189297510658721719657165969030259297917007045196209 1 (by decide +kernel)) (by decide +kernel)
theorem s1853 : Prefix 8165657449663118929751065872171965716596903025960200515769506642 81656574496631189297510658721719657165969030259297916751698708522 := jump s1852 (factored 8165657449663118929751065872171965716596903025960200396170044885 81656574496631189297510658721719657165969030259297917007045196205 119599461756 [135747025927, 6616883967284672681406650866013092191387051550019489467] ⟨p135747025927, p6616883967284672681406650866013092191387051550019489467, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1854 : Prefix 8165657449663118929751065872171965716596903025960200515769506658 81656574496631189297510658721719657165969030259297916751698708490 := jump s1853 (direct 8165657449663118929751065872171965716596903025960200515769506642 81656574496631189297510658721719657165969030259297916751698708522 15 (by decide +kernel)) (by decide +kernel)
theorem s1855 : Prefix 8165657449663118929751065872171965716596903025960200515769506659 81656574496631189297510658721719657165969030259297916751698708487 := jump s1854 (direct 8165657449663118929751065872171965716596903025960200515769506658 81656574496631189297510658721719657165969030259297916751698708490 0 (by decide +kernel)) (by decide +kernel)
theorem s1856 : Prefix 8165657449663118929751065872171965716596903025960200515769506699 81656574496631189297510658721719657165969030259297916751698708339 := jump s1855 (direct 8165657449663118929751065872171965716596903025960200515769506659 81656574496631189297510658721719657165969030259297916751698708487 39 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1857 : Prefix 8165657449663118929751065872171965716596903025960200515769509398 81656574496631189297510658721719657165969030259297916751698698644 := jump s1856 (appendClear (i:=1349) (j:=1349) (appendClear (i:=674) (j:=675) (appendClear (i:=337) (j:=337) (appendClear (i:=168) (j:=169) (appendClear (i:=84) (j:=84) (direct 8165657449663118929751065872171965716596903025960200515769506699 81656574496631189297510658721719657165969030259297916751698708339 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769506783 81656574496631189297510658721719657165969030259297916751698708255 84 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769506867 81656574496631189297510658721719657165969030259297916751698708171 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769506951 81656574496631189297510658721719657165969030259297916751698708087 85 (by decide +kernel)))) (appendClear (i:=168) (j:=169) (appendClear (i:=84) (j:=84) (direct 8165657449663118929751065872171965716596903025960200515769507036 81656574496631189297510658721719657165969030259297916751698708002 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769507120 81656574496631189297510658721719657165969030259297916751698707918 84 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769507204 81656574496631189297510658721719657165969030259297916751698707834 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769507288 81656574496631189297510658721719657165969030259297916751698707750 85 (by decide +kernel))))) (appendClear (i:=337) (j:=338) (appendClear (i:=168) (j:=169) (appendClear (i:=84) (j:=84) (direct 8165657449663118929751065872171965716596903025960200515769507373 81656574496631189297510658721719657165969030259297916751698707665 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769507457 81656574496631189297510658721719657165969030259297916751698707581 84 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769507541 81656574496631189297510658721719657165969030259297916751698707497 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769507625 81656574496631189297510658721719657165969030259297916751698707413 85 (by decide +kernel)))) (appendClear (i:=169) (j:=169) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769507710 81656574496631189297510658721719657165969030259297916751698707328 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769507794 81656574496631189297510658721719657165969030259297916751698707244 85 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769507879 81656574496631189297510658721719657165969030259297916751698707159 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769507963 81656574496631189297510658721719657165969030259297916751698707075 85 (by decide +kernel)))))) (appendClear (i:=674) (j:=675) (appendClear (i:=337) (j:=337) (appendClear (i:=168) (j:=169) (appendClear (i:=84) (j:=84) (direct 8165657449663118929751065872171965716596903025960200515769508048 81656574496631189297510658721719657165969030259297916751698706990 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769508132 81656574496631189297510658721719657165969030259297916751698706906 84 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769508216 81656574496631189297510658721719657165969030259297916751698706822 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769508300 81656574496631189297510658721719657165969030259297916751698706738 85 (by decide +kernel)))) (appendClear (i:=168) (j:=169) (appendClear (i:=84) (j:=84) (direct 8165657449663118929751065872171965716596903025960200515769508385 81656574496631189297510658721719657165969030259297916751698706653 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769508469 81656574496631189297510658721719657165969030259297916751698706569 84 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769508553 81656574496631189297510658721719657165969030259297916751698706485 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769508637 81656574496631189297510658721719657165969030259297916751698706401 85 (by decide +kernel))))) (appendClear (i:=337) (j:=338) (appendClear (i:=168) (j:=169) (appendClear (i:=84) (j:=84) (direct 8165657449663118929751065872171965716596903025960200515769508722 81656574496631189297510658721719657165969030259297916751698706316 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769508806 81656574496631189297510658721719657165969030259297916751698706232 84 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769508890 81656574496631189297510658721719657165969030259297916751698706148 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769508974 81656574496631189297510658721719657165969030259297916751698706064 85 (by decide +kernel)))) (appendClear (i:=169) (j:=169) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769509059 81656574496631189297510658721719657165969030259297916751698705979 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769509143 81656574496631189297510658721719657165969030259297916751698705895 85 (by decide +kernel))) (appendClear (i:=84) (j:=85) (direct 8165657449663118929751065872171965716596903025960200515769509228 81656574496631189297510658721719657165969030259297916751698705810 84 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903025960200515769509312 81656574496631189297510658721719657165969030259297916751698705726 85 (by decide +kernel))))))) (by decide +kernel)
theorem s1858 : Prefix 8165657449663118929751065872171965716596903025960200515769509400 81656574496631189297510658721719657165969030259297916751698698636 := jump s1857 (direct 8165657449663118929751065872171965716596903025960200515769509398 81656574496631189297510658721719657165969030259297916751698698644 1 (by decide +kernel)) (by decide +kernel)
theorem s1859 : Prefix 8165657449663118929751065872171965716596903025960200515769509429 81656574496631189297510658721719657165969030259297916751698698501 := jump s1858 (direct 8165657449663118929751065872171965716596903025960200515769509400 81656574496631189297510658721719657165969030259297916751698698636 28 (by decide +kernel)) (by decide +kernel)
theorem s1860 : Prefix 8165657449663118929751065872171965716596903025960200515769509431 81656574496631189297510658721719657165969030259297916751698698497 := jump s1859 (direct 8165657449663118929751065872171965716596903025960200515769509429 81656574496631189297510658721719657165969030259297916751698698501 1 (by decide +kernel)) (by decide +kernel)
theorem s1861 : Prefix 8165657449663118929751065872171965716596903025960200515769509452 81656574496631189297510658721719657165969030259297916751698698446 := jump s1860 (direct 8165657449663118929751065872171965716596903025960200515769509431 81656574496631189297510658721719657165969030259297916751698698497 20 (by decide +kernel)) (by decide +kernel)
theorem s1862 : Prefix 8165657449663118929751065872171965716596903025960200515772377301 81656574496631189297510658721719657165969030259297916751692308921 := jump s1861 (factored 8165657449663118929751065872171965716596903025960200515769509452 81656574496631189297510658721719657165969030259297916751698698446 2867848 [3521677, 53954246905840139866103, 4727251261496149616130323752099746119] ⟨p3521677, p53954246905840139866103, p4727251261496149616130323752099746119, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1863 : Prefix 8165657449663118929751065872171965716596903025960200515772377302 81656574496631189297510658721719657165969030259297916751692308910 := jump s1862 (direct 8165657449663118929751065872171965716596903025960200515772377301 81656574496631189297510658721719657165969030259297916751692308921 0 (by decide +kernel)) (by decide +kernel)
theorem s1864 : Prefix 8165657449663118929751065872171965716596903025960200515772377305 81656574496631189297510658721719657165969030259297916751692308905 := jump s1863 (direct 8165657449663118929751065872171965716596903025960200515772377302 81656574496631189297510658721719657165969030259297916751692308910 2 (by decide +kernel)) (by decide +kernel)
theorem s1865 : Prefix 8165657449663118929751065872171965716596903025960200515772377311 81656574496631189297510658721719657165969030259297916751692308857 := jump s1864 (direct 8165657449663118929751065872171965716596903025960200515772377305 81656574496631189297510658721719657165969030259297916751692308905 5 (by decide +kernel)) (by decide +kernel)
theorem s1866 : Prefix 8165657449663118929751065872171965716596903025960200515772377312 81656574496631189297510658721719657165969030259297916751692308840 := jump s1865 (direct 8165657449663118929751065872171965716596903025960200515772377311 81656574496631189297510658721719657165969030259297916751692308857 0 (by decide +kernel)) (by decide +kernel)
theorem s1867 : Prefix 8165657449663118929751065872171965716596903025960200515772377314 81656574496631189297510658721719657165969030259297916751692308836 := jump s1866 (direct 8165657449663118929751065872171965716596903025960200515772377312 81656574496631189297510658721719657165969030259297916751692308840 1 (by decide +kernel)) (by decide +kernel)
theorem s1868 : Prefix 8165657449663118929751065872171965716596903025960200515772377333 81656574496631189297510658721719657165969030259297916751692306527 := jump s1867 (direct 8165657449663118929751065872171965716596903025960200515772377314 81656574496631189297510658721719657165969030259297916751692308836 18 (by decide +kernel)) (by decide +kernel)
theorem s1869 : Prefix 8165657449663118929751065872171965716596903025960200515772377335 81656574496631189297510658721719657165969030259297916751692306523 := jump s1868 (direct 8165657449663118929751065872171965716596903025960200515772377333 81656574496631189297510658721719657165969030259297916751692306527 1 (by decide +kernel)) (by decide +kernel)
theorem s1870 : Prefix 8165657449663118929751065872171965716596903025961759133382440541 81656574496631189297510658721719657165969030259294563535201002189 := jump s1869 (factored 8165657449663118929751065872171965716596903025960200515772377335 81656574496631189297510658721719657165969030259297916751692306523 1558617610063205 [1794598881241129, 500514253548258275565468424144242176856780487978741] ⟨p1794598881241129, p500514253548258275565468424144242176856780487978741, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1871 : Prefix 8165657449663118929751065872171965716596903025961759133382462231 81656574496631189297510658721719657165969030259294563535200922553 := jump s1870 (factored 8165657449663118929751065872171965716596903025961759133382440541 81656574496631189297510658721719657165969030259294563535201002189 21689 [57947, 9675995041997498327, 1601980585119362228946916667330803116682561] ⟨p57947, p9675995041997498327, p1601980585119362228946916667330803116682561, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1872 : Prefix 8165657449663118929751065872171965716596903025961759133382462234 81656574496631189297510658721719657165969030259294563535200922548 := jump s1871 (direct 8165657449663118929751065872171965716596903025961759133382462231 81656574496631189297510658721719657165969030259294563535200922553 2 (by decide +kernel)) (by decide +kernel)
theorem s1873 : Prefix 8165657449663118929751065872171965716596903025961759133382462239 81656574496631189297510658721719657165969030259294563535200922531 := jump s1872 (direct 8165657449663118929751065872171965716596903025961759133382462234 81656574496631189297510658721719657165969030259294563535200922548 4 (by decide +kernel)) (by decide +kernel)
theorem s1874 : Prefix 8165657449663118929751065872171965716596903042628176177216522016 81656574496631189297510658721719657165969030196714742671167273404 := jump s1873 (factored 8165657449663118929751065872171965716596903025961759133382462239 81656574496631189297510658721719657165969030259294563535200922531 16666417043834059776 [45913403820199589351, 183855032599561922987, 106406664475418129352333457] ⟨p45913403820199589351, p183855032599561922987, p106406664475418129352333457, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1875 : Prefix 8165657449663118929751065872171965716596903042628176177216522019 81656574496631189297510658721719657165969030196714742671167273399 := jump s1874 (direct 8165657449663118929751065872171965716596903042628176177216522016 81656574496631189297510658721719657165969030196714742671167273404 2 (by decide +kernel)) (by decide +kernel)
theorem s1876 : Prefix 8165657449663118929751065872171965716596903042628176177216522035 81656574496631189297510658721719657165969030196714742671167273365 := jump s1875 (direct 8165657449663118929751065872171965716596903042628176177216522019 81656574496631189297510658721719657165969030196714742671167273399 15 (by decide +kernel)) (by decide +kernel)
theorem s1877 : Prefix 8165657449663118929751065872171965716596903042628176177216522037 81656574496631189297510658721719657165969030196714742671167273245 := jump s1876 (direct 8165657449663118929751065872171965716596903042628176177216522035 81656574496631189297510658721719657165969030196714742671167273365 1 (by decide +kernel)) (by decide +kernel)
theorem s1878 : Prefix 8165657449663118929751065872171965716596903042628176177216522040 81656574496631189297510658721719657165969030196714742671167273234 := jump s1877 (direct 8165657449663118929751065872171965716596903042628176177216522037 81656574496631189297510658721719657165969030196714742671167273245 2 (by decide +kernel)) (by decide +kernel)
theorem s1879 : Prefix 8165657449663118929751065872171965716596903042628176177216522044 81656574496631189297510658721719657165969030196714742671167273224 := jump s1878 (direct 8165657449663118929751065872171965716596903042628176177216522040 81656574496631189297510658721719657165969030196714742671167273234 3 (by decide +kernel)) (by decide +kernel)
theorem s1880 : Prefix 8165657449663118929751065872171965716596903042628176177216540477 81656574496631189297510658721719657165969030196714742671167224389 := jump s1879 (factored 8165657449663118929751065872171965716596903042628176177216522044 81656574496631189297510658721719657165969030196714742671167273224 18432 [30403, 171763050039495821, 172003648654523148320479172595298762995697703] ⟨p30403, p171763050039495821, p172003648654523148320479172595298762995697703, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1881 : Prefix 8165657449663118929751065872171965716596903042628176177216540482 81656574496631189297510658721719657165969030196714742671167224378 := jump s1880 (direct 8165657449663118929751065872171965716596903042628176177216540477 81656574496631189297510658721719657165969030196714742671167224389 4 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1882 : Prefix 8165657449663118929751065872171965716596903042628176177216541376 81656574496631189297510658721719657165969030196714742671167219974 := jump s1881 (appendClear (i:=446) (j:=447) (appendClear (i:=223) (j:=223) (appendClear (i:=111) (j:=112) (direct 8165657449663118929751065872171965716596903042628176177216540482 81656574496631189297510658721719657165969030196714742671167224378 111 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216540593 81656574496631189297510658721719657165969030196714742671167224267 112 (by decide +kernel))) (appendClear (i:=111) (j:=112) (direct 8165657449663118929751065872171965716596903042628176177216540705 81656574496631189297510658721719657165969030196714742671167224155 111 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216540816 81656574496631189297510658721719657165969030196714742671167224044 112 (by decide +kernel)))) (appendClear (i:=223) (j:=224) (appendClear (i:=111) (j:=112) (direct 8165657449663118929751065872171965716596903042628176177216540928 81656574496631189297510658721719657165969030196714742671167223932 111 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216541039 81656574496631189297510658721719657165969030196714742671167223821 112 (by decide +kernel))) (appendClear (i:=112) (j:=112) (direct 8165657449663118929751065872171965716596903042628176177216541151 81656574496631189297510658721719657165969030196714742671167223709 112 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216541263 81656574496631189297510658721719657165969030196714742671167223597 112 (by decide +kernel))))) (by decide +kernel)
theorem s1883 : Prefix 8165657449663118929751065872171965716596903042628176177216541415 81656574496631189297510658721719657165969030196714742671167219769 := jump s1882 (direct 8165657449663118929751065872171965716596903042628176177216541376 81656574496631189297510658721719657165969030196714742671167219974 38 (by decide +kernel)) (by decide +kernel)
theorem s1884 : Prefix 8165657449663118929751065872171965716596903042628176177216541417 81656574496631189297510658721719657165969030196714742671167219765 := jump s1883 (direct 8165657449663118929751065872171965716596903042628176177216541415 81656574496631189297510658721719657165969030196714742671167219769 1 (by decide +kernel)) (by decide +kernel)
theorem s1885 : Prefix 8165657449663118929751065872171965716596903042628176177216541436 81656574496631189297510658721719657165969030196714742671167219718 := jump s1884 (direct 8165657449663118929751065872171965716596903042628176177216541417 81656574496631189297510658721719657165969030196714742671167219765 18 (by decide +kernel)) (by decide +kernel)
theorem s1886 : Prefix 8165657449663118929751065872171965716596903042628176177216541438 81656574496631189297510658721719657165969030196714742671167219714 := jump s1885 (direct 8165657449663118929751065872171965716596903042628176177216541436 81656574496631189297510658721719657165969030196714742671167219718 1 (by decide +kernel)) (by decide +kernel)
theorem s1887 : Prefix 8165657449663118929751065872171965716596903042628176177216541441 81656574496631189297510658721719657165969030196714742671167219689 := jump s1886 (direct 8165657449663118929751065872171965716596903042628176177216541438 81656574496631189297510658721719657165969030196714742671167219714 2 (by decide +kernel)) (by decide +kernel)
theorem s1888 : Prefix 8165657449663118929751065872171965716596903042628176177216541444 81656574496631189297510658721719657165969030196714742671167219684 := jump s1887 (direct 8165657449663118929751065872171965716596903042628176177216541441 81656574496631189297510658721719657165969030196714742671167219689 2 (by decide +kernel)) (by decide +kernel)
theorem s1889 : Prefix 8165657449663118929751065872171965716596903042628176177216541447 81656574496631189297510658721719657165969030196714742671167219621 := jump s1888 (direct 8165657449663118929751065872171965716596903042628176177216541444 81656574496631189297510658721719657165969030196714742671167219684 2 (by decide +kernel)) (by decide +kernel)
theorem s1890 : Prefix 8165657449663118929751065872171965716596903042628176177216541458 81656574496631189297510658721719657165969030196714742671167219600 := jump s1889 (direct 8165657449663118929751065872171965716596903042628176177216541447 81656574496631189297510658721719657165969030196714742671167219621 10 (by decide +kernel)) (by decide +kernel)
theorem s1891 : Prefix 8165657449663118929751065872171965716596903042628176177216541459 81656574496631189297510658721719657165969030196714742671167219597 := jump s1890 (direct 8165657449663118929751065872171965716596903042628176177216541458 81656574496631189297510658721719657165969030196714742671167219600 0 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1892 : Prefix 8165657449663118929751065872171965716596903042628176177216541754 81656574496631189297510658721719657165969030196714742671167218906 := jump s1891 (appendClear (i:=147) (j:=147) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216541459 81656574496631189297510658721719657165969030196714742671167219597 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216541532 81656574496631189297510658721719657165969030196714742671167219524 74 (by decide +kernel))) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216541606 81656574496631189297510658721719657165969030196714742671167219450 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216541679 81656574496631189297510658721719657165969030196714742671167219377 74 (by decide +kernel)))) (by decide +kernel)
theorem s1893 : Prefix 8165657449663118929751065872171965716596903042628176177216541755 81656574496631189297510658721719657165969030196714742671167218877 := jump s1892 (direct 8165657449663118929751065872171965716596903042628176177216541754 81656574496631189297510658721719657165969030196714742671167218906 0 (by decide +kernel)) (by decide +kernel)
theorem s1894 : Prefix 8165657449663118929751065872171965716596903042628176177216541756 81656574496631189297510658721719657165969030196714742671167218874 := jump s1893 (direct 8165657449663118929751065872171965716596903042628176177216541755 81656574496631189297510658721719657165969030196714742671167218877 0 (by decide +kernel)) (by decide +kernel)
theorem s1895 : Prefix 8165657449663118929751065872171965716596903042628176177216780129 81656574496631189297510658721719657165969030196714742671163589663 := jump s1894 (factored 8165657449663118929751065872171965716596903042628176177216541756 81656574496631189297510658721719657165969030196714742671167218874 238372 [3390839, 43100839403, 1554111864216137112721411, 3954655606289838031967107] ⟨p3390839, p43100839403, p1554111864216137112721411, p3954655606289838031967107, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1896 : Prefix 8165657449663118929751065872171965716596903042628176177216780130 81656574496631189297510658721719657165969030196714742671163589660 := jump s1895 (direct 8165657449663118929751065872171965716596903042628176177216780129 81656574496631189297510658721719657165969030196714742671163589663 0 (by decide +kernel)) (by decide +kernel)
theorem s1897 : Prefix 8165657449663118929751065872171965716596903042628176177216780136 81656574496631189297510658721719657165969030196714742671163589644 := jump s1896 (direct 8165657449663118929751065872171965716596903042628176177216780130 81656574496631189297510658721719657165969030196714742671163589660 5 (by decide +kernel)) (by decide +kernel)
theorem s1898 : Prefix 8165657449663118929751065872171965716596903042628176177216780139 81656574496631189297510658721719657165969030196714742671163589639 := jump s1897 (direct 8165657449663118929751065872171965716596903042628176177216780136 81656574496631189297510658721719657165969030196714742671163589644 2 (by decide +kernel)) (by decide +kernel)
theorem s1899 : Prefix 8165657449663118929751065872171965716596903042628176177216780166 81656574496631189297510658721719657165969030196714742671163589510 := jump s1898 (direct 8165657449663118929751065872171965716596903042628176177216780139 81656574496631189297510658721719657165969030196714742671163589639 26 (by decide +kernel)) (by decide +kernel)
theorem s1900 : Prefix 8165657449663118929751065872171965716596903042628176177216780263 81656574496631189297510658721719657165969030196714742671163589305 := jump s1899 (direct 8165657449663118929751065872171965716596903042628176177216780166 81656574496631189297510658721719657165969030196714742671163589510 96 (by decide +kernel)) (by decide +kernel)
theorem s1901 : Prefix 8165657449663118929751065872171965716596903042628176177216780286 81656574496631189297510658721719657165969030196714742671163589240 := jump s1900 (direct 8165657449663118929751065872171965716596903042628176177216780263 81656574496631189297510658721719657165969030196714742671163589305 22 (by decide +kernel)) (by decide +kernel)
theorem s1902 : Prefix 8165657449663118929751065872171965716596903042628176177216780290 81656574496631189297510658721719657165969030196714742671163589226 := jump s1901 (direct 8165657449663118929751065872171965716596903042628176177216780286 81656574496631189297510658721719657165969030196714742671163589240 3 (by decide +kernel)) (by decide +kernel)
theorem s1903 : Prefix 8165657449663118929751065872171965716596903042628176177216780292 81656574496631189297510658721719657165969030196714742671163589222 := jump s1902 (direct 8165657449663118929751065872171965716596903042628176177216780290 81656574496631189297510658721719657165969030196714742671163589226 1 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1904 : Prefix 8165657449663118929751065872171965716596903042628176177216780466 81656574496631189297510658721719657165969030196714742671163586668 := jump s1903 (appendClear (i:=86) (j:=87) (direct 8165657449663118929751065872171965716596903042628176177216780292 81656574496631189297510658721719657165969030196714742671163589222 86 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216780378 81656574496631189297510658721719657165969030196714742671163589136 87 (by decide +kernel))) (by decide +kernel)
theorem s1905 : Prefix 8165657449663118929751065872171965716596903042628176177216780469 81656574496631189297510658721719657165969030196714742671163586663 := jump s1904 (direct 8165657449663118929751065872171965716596903042628176177216780466 81656574496631189297510658721719657165969030196714742671163586668 2 (by decide +kernel)) (by decide +kernel)
theorem s1906 : Prefix 8165657449663118929751065872171965716596903042628176177216780471 81656574496631189297510658721719657165969030196714742671163586631 := jump s1905 (direct 8165657449663118929751065872171965716596903042628176177216780469 81656574496631189297510658721719657165969030196714742671163586663 1 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1907 : Prefix 8165657449663118929751065872171965716596903042628176177216783008 81656574496631189297510658721719657165969030196714742671163568514 := jump s1906 (appendClear (i:=1268) (j:=1268) (appendClear (i:=634) (j:=634) (appendClear (i:=317) (j:=317) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216780471 81656574496631189297510658721719657165969030196714742671163586631 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216780550 81656574496631189297510658721719657165969030196714742671163586552 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216780629 81656574496631189297510658721719657165969030196714742671163586473 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216780708 81656574496631189297510658721719657165969030196714742671163586394 80 (by decide +kernel)))) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216780788 81656574496631189297510658721719657165969030196714742671163586314 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216780867 81656574496631189297510658721719657165969030196714742671163586235 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216780946 81656574496631189297510658721719657165969030196714742671163586156 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781025 81656574496631189297510658721719657165969030196714742671163586077 80 (by decide +kernel))))) (appendClear (i:=317) (j:=317) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216781105 81656574496631189297510658721719657165969030196714742671163585997 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781184 81656574496631189297510658721719657165969030196714742671163585918 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216781263 81656574496631189297510658721719657165969030196714742671163585839 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781342 81656574496631189297510658721719657165969030196714742671163585760 80 (by decide +kernel)))) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216781422 81656574496631189297510658721719657165969030196714742671163585680 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781501 81656574496631189297510658721719657165969030196714742671163585601 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216781580 81656574496631189297510658721719657165969030196714742671163585522 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781659 81656574496631189297510658721719657165969030196714742671163585443 80 (by decide +kernel)))))) (appendClear (i:=634) (j:=634) (appendClear (i:=317) (j:=317) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216781739 81656574496631189297510658721719657165969030196714742671163585363 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781818 81656574496631189297510658721719657165969030196714742671163585284 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216781897 81656574496631189297510658721719657165969030196714742671163585205 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216781976 81656574496631189297510658721719657165969030196714742671163585126 80 (by decide +kernel)))) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216782056 81656574496631189297510658721719657165969030196714742671163585046 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216782135 81656574496631189297510658721719657165969030196714742671163584967 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216782214 81656574496631189297510658721719657165969030196714742671163584888 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216782293 81656574496631189297510658721719657165969030196714742671163584809 80 (by decide +kernel))))) (appendClear (i:=317) (j:=317) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216782373 81656574496631189297510658721719657165969030196714742671163584729 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216782452 81656574496631189297510658721719657165969030196714742671163584650 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216782531 81656574496631189297510658721719657165969030196714742671163584571 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216782610 81656574496631189297510658721719657165969030196714742671163584492 80 (by decide +kernel)))) (appendClear (i:=158) (j:=159) (appendClear (i:=79) (j:=79) (direct 8165657449663118929751065872171965716596903042628176177216782690 81656574496631189297510658721719657165969030196714742671163584412 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216782769 81656574496631189297510658721719657165969030196714742671163584333 79 (by decide +kernel))) (appendClear (i:=79) (j:=80) (direct 8165657449663118929751065872171965716596903042628176177216782848 81656574496631189297510658721719657165969030196714742671163584254 79 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216782927 81656574496631189297510658721719657165969030196714742671163584175 80 (by decide +kernel))))))) (by decide +kernel)
theorem s1908 : Prefix 8165657449663118929751065872171965716596903042628176177216783010 81656574496631189297510658721719657165969030196714742671163568510 := jump s1907 (direct 8165657449663118929751065872171965716596903042628176177216783008 81656574496631189297510658721719657165969030196714742671163568514 1 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1909 : Prefix 8165657449663118929751065872171965716596903042628176177216785368 81656574496631189297510658721719657165969030196714742671163562902 := jump s1908 (appendClear (i:=1178) (j:=1179) (appendClear (i:=589) (j:=589) (appendClear (i:=294) (j:=295) (appendClear (i:=147) (j:=147) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783010 81656574496631189297510658721719657165969030196714742671163568510 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783083 81656574496631189297510658721719657165969030196714742671163568437 74 (by decide +kernel))) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783157 81656574496631189297510658721719657165969030196714742671163568363 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783230 81656574496631189297510658721719657165969030196714742671163568290 74 (by decide +kernel)))) (appendClear (i:=147) (j:=148) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783304 81656574496631189297510658721719657165969030196714742671163568216 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783377 81656574496631189297510658721719657165969030196714742671163568143 74 (by decide +kernel))) (appendClear (i:=74) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783451 81656574496631189297510658721719657165969030196714742671163568069 74 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783525 81656574496631189297510658721719657165969030196714742671163567995 74 (by decide +kernel))))) (appendClear (i:=294) (j:=295) (appendClear (i:=147) (j:=147) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783599 81656574496631189297510658721719657165969030196714742671163567921 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783672 81656574496631189297510658721719657165969030196714742671163567848 74 (by decide +kernel))) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783746 81656574496631189297510658721719657165969030196714742671163567774 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783819 81656574496631189297510658721719657165969030196714742671163567701 74 (by decide +kernel)))) (appendClear (i:=147) (j:=148) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216783893 81656574496631189297510658721719657165969030196714742671163567627 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216783966 81656574496631189297510658721719657165969030196714742671163567554 74 (by decide +kernel))) (appendClear (i:=74) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784040 81656574496631189297510658721719657165969030196714742671163567480 74 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784114 81656574496631189297510658721719657165969030196714742671163567406 74 (by decide +kernel)))))) (appendClear (i:=589) (j:=590) (appendClear (i:=294) (j:=295) (appendClear (i:=147) (j:=147) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784188 81656574496631189297510658721719657165969030196714742671163567332 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784261 81656574496631189297510658721719657165969030196714742671163567259 74 (by decide +kernel))) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784335 81656574496631189297510658721719657165969030196714742671163567185 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784408 81656574496631189297510658721719657165969030196714742671163567112 74 (by decide +kernel)))) (appendClear (i:=147) (j:=148) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784482 81656574496631189297510658721719657165969030196714742671163567038 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784555 81656574496631189297510658721719657165969030196714742671163566965 74 (by decide +kernel))) (appendClear (i:=74) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784629 81656574496631189297510658721719657165969030196714742671163566891 74 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784703 81656574496631189297510658721719657165969030196714742671163566817 74 (by decide +kernel))))) (appendClear (i:=295) (j:=295) (appendClear (i:=147) (j:=148) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784777 81656574496631189297510658721719657165969030196714742671163566743 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784850 81656574496631189297510658721719657165969030196714742671163566670 74 (by decide +kernel))) (appendClear (i:=74) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216784924 81656574496631189297510658721719657165969030196714742671163566596 74 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216784998 81656574496631189297510658721719657165969030196714742671163566522 74 (by decide +kernel)))) (appendClear (i:=147) (j:=148) (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216785072 81656574496631189297510658721719657165969030196714742671163566448 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216785145 81656574496631189297510658721719657165969030196714742671163566375 74 (by decide +kernel))) (appendClear (i:=74) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177216785219 81656574496631189297510658721719657165969030196714742671163566301 74 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177216785293 81656574496631189297510658721719657165969030196714742671163566227 74 (by decide +kernel))))))) (by decide +kernel)
theorem s1910 : Prefix 8165657449663118929751065872171965716596903042628176177216785371 81656574496631189297510658721719657165969030196714742671163562897 := jump s1909 (direct 8165657449663118929751065872171965716596903042628176177216785368 81656574496631189297510658721719657165969030196714742671163562902 2 (by decide +kernel)) (by decide +kernel)
theorem s1911 : Prefix 8165657449663118929751065872171965716596903042628176177221012021 81656574496631189297510658721719657165969030196714742671153415251 := jump s1910 (factored 8165657449663118929751065872171965716596903042628176177216785371 81656574496631189297510658721719657165969030196714742671163562897 4226649 [5920997, 151701194826300888561946112443380097781785623670038878331437] ⟨p5920997, p151701194826300888561946112443380097781785623670038878331437, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1912 : Prefix 8165657449663118929751065872171965716596903042628176177221012023 81656574496631189297510658721719657165969030196714742671153415241 := jump s1911 (direct 8165657449663118929751065872171965716596903042628176177221012021 81656574496631189297510658721719657165969030196714742671153415251 1 (by decide +kernel)) (by decide +kernel)
theorem s1913 : Prefix 8165657449663118929751065872171965716596903042628176177221012108 81656574496631189297510658721719657165969030196714742671153414976 := jump s1912 (direct 8165657449663118929751065872171965716596903042628176177221012023 81656574496631189297510658721719657165969030196714742671153415241 84 (by decide +kernel)) (by decide +kernel)
theorem s1914 : Prefix 8165657449663118929751065872171965716596903042628176177221012111 81656574496631189297510658721719657165969030196714742671153414963 := jump s1913 (direct 8165657449663118929751065872171965716596903042628176177221012108 81656574496631189297510658721719657165969030196714742671153414976 2 (by decide +kernel)) (by decide +kernel)
theorem s1915 : Prefix 8165657449663118929751065872171965716596903042628176177221012113 81656574496631189297510658721719657165969030196714742671153414953 := jump s1914 (direct 8165657449663118929751065872171965716596903042628176177221012111 81656574496631189297510658721719657165969030196714742671153414963 1 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1916 : Prefix 8165657449663118929751065872171965716596903042628176177221013155 81656574496631189297510658721719657165969030196714742671153407715 := jump s1915 (appendClear (i:=520) (j:=521) (appendClear (i:=260) (j:=260) (appendClear (i:=130) (j:=130) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012113 81656574496631189297510658721719657165969030196714742671153414953 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012178 81656574496631189297510658721719657165969030196714742671153414888 65 (by decide +kernel))) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012243 81656574496631189297510658721719657165969030196714742671153414823 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012308 81656574496631189297510658721719657165969030196714742671153414758 65 (by decide +kernel)))) (appendClear (i:=130) (j:=130) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012373 81656574496631189297510658721719657165969030196714742671153414693 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012438 81656574496631189297510658721719657165969030196714742671153414628 65 (by decide +kernel))) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012503 81656574496631189297510658721719657165969030196714742671153414563 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012568 81656574496631189297510658721719657165969030196714742671153414498 65 (by decide +kernel))))) (appendClear (i:=260) (j:=261) (appendClear (i:=130) (j:=130) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012633 81656574496631189297510658721719657165969030196714742671153414433 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012698 81656574496631189297510658721719657165969030196714742671153414368 65 (by decide +kernel))) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012763 81656574496631189297510658721719657165969030196714742671153414303 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012828 81656574496631189297510658721719657165969030196714742671153414238 65 (by decide +kernel)))) (appendClear (i:=130) (j:=131) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221012893 81656574496631189297510658721719657165969030196714742671153414173 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221012958 81656574496631189297510658721719657165969030196714742671153414108 65 (by decide +kernel))) (appendClear (i:=65) (j:=66) (direct 8165657449663118929751065872171965716596903042628176177221013023 81656574496631189297510658721719657165969030196714742671153414043 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221013088 81656574496631189297510658721719657165969030196714742671153413978 66 (by decide +kernel)))))) (by decide +kernel)
theorem s1917 : Prefix 8165657449663118929751065872171965716596903042628176177221013157 81656574496631189297510658721719657165969030196714742671153407711 := jump s1916 (direct 8165657449663118929751065872171965716596903042628176177221013155 81656574496631189297510658721719657165969030196714742671153407715 1 (by decide +kernel)) (by decide +kernel)
theorem s1918 : Prefix 8165657449663118929751065872171965716596903042628176177221050027 81656574496631189297510658721719657165969030196714742671153312983 := jump s1917 (factored 8165657449663118929751065872171965716596903042628176177221013157 81656574496631189297510658721719657165969030196714742671153407711 36869 [57859, 62483, 1324679, 9990803, 548408819867, 34232259686191197620764638355903] ⟨p57859, p62483, p1324679, p9990803, p548408819867, p34232259686191197620764638355903, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1919 : Prefix 8165657449663118929751065872171965716596903042628176177221050031 81656574496631189297510658721719657165969030196714742671153312967 := jump s1918 (direct 8165657449663118929751065872171965716596903042628176177221050027 81656574496631189297510658721719657165969030196714742671153312983 3 (by decide +kernel)) (by decide +kernel)
theorem s1920 : Prefix 8165657449663118929751065872171965716596903042628176177221050036 81656574496631189297510658721719657165969030196714742671153312956 := jump s1919 (direct 8165657449663118929751065872171965716596903042628176177221050031 81656574496631189297510658721719657165969030196714742671153312967 4 (by decide +kernel)) (by decide +kernel)
theorem s1921 : Prefix 8165657449663118929751065872171965716596903042628176177221050126 81656574496631189297510658721719657165969030196714742671153311896 := jump s1920 (direct 8165657449663118929751065872171965716596903042628176177221050036 81656574496631189297510658721719657165969030196714742671153312956 89 (by decide +kernel)) (by decide +kernel)
theorem s1922 : Prefix 8165657449663118929751065872171965716596903042628176177221050129 81656574496631189297510658721719657165969030196714742671153311885 := jump s1921 (direct 8165657449663118929751065872171965716596903042628176177221050126 81656574496631189297510658721719657165969030196714742671153311896 2 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1923 : Prefix 8165657449663118929751065872171965716596903042628176177221051812 81656574496631189297510658721719657165969030196714742671153308186 := jump s1922 (appendClear (i:=841) (j:=841) (appendClear (i:=420) (j:=421) (appendClear (i:=210) (j:=210) (appendClear (i:=105) (j:=105) (direct 8165657449663118929751065872171965716596903042628176177221050129 81656574496631189297510658721719657165969030196714742671153311885 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221050234 81656574496631189297510658721719657165969030196714742671153311780 105 (by decide +kernel))) (appendClear (i:=105) (j:=105) (direct 8165657449663118929751065872171965716596903042628176177221050339 81656574496631189297510658721719657165969030196714742671153311675 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221050444 81656574496631189297510658721719657165969030196714742671153311570 105 (by decide +kernel)))) (appendClear (i:=210) (j:=211) (appendClear (i:=105) (j:=105) (direct 8165657449663118929751065872171965716596903042628176177221050549 81656574496631189297510658721719657165969030196714742671153311465 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221050654 81656574496631189297510658721719657165969030196714742671153311360 105 (by decide +kernel))) (appendClear (i:=105) (j:=106) (direct 8165657449663118929751065872171965716596903042628176177221050759 81656574496631189297510658721719657165969030196714742671153311255 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221050864 81656574496631189297510658721719657165969030196714742671153311150 106 (by decide +kernel))))) (appendClear (i:=420) (j:=421) (appendClear (i:=210) (j:=210) (appendClear (i:=105) (j:=105) (direct 8165657449663118929751065872171965716596903042628176177221050970 81656574496631189297510658721719657165969030196714742671153311044 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221051075 81656574496631189297510658721719657165969030196714742671153310939 105 (by decide +kernel))) (appendClear (i:=105) (j:=105) (direct 8165657449663118929751065872171965716596903042628176177221051180 81656574496631189297510658721719657165969030196714742671153310834 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221051285 81656574496631189297510658721719657165969030196714742671153310729 105 (by decide +kernel)))) (appendClear (i:=210) (j:=211) (appendClear (i:=105) (j:=105) (direct 8165657449663118929751065872171965716596903042628176177221051390 81656574496631189297510658721719657165969030196714742671153310624 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221051495 81656574496631189297510658721719657165969030196714742671153310519 105 (by decide +kernel))) (appendClear (i:=105) (j:=106) (direct 8165657449663118929751065872171965716596903042628176177221051600 81656574496631189297510658721719657165969030196714742671153310414 105 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221051705 81656574496631189297510658721719657165969030196714742671153310309 106 (by decide +kernel)))))) (by decide +kernel)
theorem s1924 : Prefix 8165657449663118929751065872171965716596903042628176177221160859 81656574496631189297510658721719657165969030196714742671153077639 := jump s1923 (factored 8165657449663118929751065872171965716596903042628176177221051812 81656574496631189297510658721719657165969030196714742671153308186 109046 [121501, 972079, 138277673, 84468962400579102601, 651108263368105429613589767] ⟨p121501, p972079, p138277673, p84468962400579102601, p651108263368105429613589767, trivial⟩ (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1925 : Prefix 8165657449663118929751065872171965716596903042628176177221161628 81656574496631189297510658721719657165969030196714742671153075984 := jump s1924 (appendClear (i:=384) (j:=384) (appendClear (i:=192) (j:=192) (appendClear (i:=96) (j:=96) (direct 8165657449663118929751065872171965716596903042628176177221160859 81656574496631189297510658721719657165969030196714742671153077639 96 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221160955 81656574496631189297510658721719657165969030196714742671153077543 96 (by decide +kernel))) (appendClear (i:=96) (j:=96) (direct 8165657449663118929751065872171965716596903042628176177221161051 81656574496631189297510658721719657165969030196714742671153077447 96 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221161147 81656574496631189297510658721719657165969030196714742671153077351 96 (by decide +kernel)))) (appendClear (i:=192) (j:=192) (appendClear (i:=96) (j:=96) (direct 8165657449663118929751065872171965716596903042628176177221161243 81656574496631189297510658721719657165969030196714742671153077255 96 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221161339 81656574496631189297510658721719657165969030196714742671153077159 96 (by decide +kernel))) (appendClear (i:=96) (j:=96) (direct 8165657449663118929751065872171965716596903042628176177221161435 81656574496631189297510658721719657165969030196714742671153077063 96 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221161531 81656574496631189297510658721719657165969030196714742671153076967 96 (by decide +kernel))))) (by decide +kernel)
theorem s1926 : Prefix 8165657449663118929751065872171965716596903042628176177221161630 81656574496631189297510658721719657165969030196714742671153075980 := jump s1925 (direct 8165657449663118929751065872171965716596903042628176177221161628 81656574496631189297510658721719657165969030196714742671153075984 1 (by decide +kernel)) (by decide +kernel)
theorem s1927 : Prefix 8165657449663118929751065872171965716596903042628176177221161636 81656574496631189297510658721719657165969030196714742671153075916 := jump s1926 (direct 8165657449663118929751065872171965716596903042628176177221161630 81656574496631189297510658721719657165969030196714742671153075980 5 (by decide +kernel)) (by decide +kernel)
theorem s1928 : Prefix 8165657449663118929751065872171965716596903042628176177221161639 81656574496631189297510658721719657165969030196714742671153075905 := jump s1927 (direct 8165657449663118929751065872171965716596903042628176177221161636 81656574496631189297510658721719657165969030196714742671153075916 2 (by decide +kernel)) (by decide +kernel)
theorem s1929 : Prefix 8165657449663118929751065872171965716596903042628176177221161644 81656574496631189297510658721719657165969030196714742671153075894 := jump s1928 (direct 8165657449663118929751065872171965716596903042628176177221161639 81656574496631189297510658721719657165969030196714742671153075905 4 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1930 : Prefix 8165657449663118929751065872171965716596903042628176177221162019 81656574496631189297510658721719657165969030196714742671153075099 := jump s1929 (appendClear (i:=187) (j:=187) (appendClear (i:=93) (j:=94) (direct 8165657449663118929751065872171965716596903042628176177221161644 81656574496631189297510658721719657165969030196714742671153075894 93 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221161737 81656574496631189297510658721719657165969030196714742671153075801 94 (by decide +kernel))) (appendClear (i:=93) (j:=94) (direct 8165657449663118929751065872171965716596903042628176177221161831 81656574496631189297510658721719657165969030196714742671153075707 93 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221161924 81656574496631189297510658721719657165969030196714742671153075614 94 (by decide +kernel)))) (by decide +kernel)
theorem s1931 : Prefix 8165657449663118929751065872171965716596903042628176177221162026 81656574496631189297510658721719657165969030196714742671153075080 := jump s1930 (direct 8165657449663118929751065872171965716596903042628176177221162019 81656574496631189297510658721719657165969030196714742671153075099 6 (by decide +kernel)) (by decide +kernel)
theorem s1932 : Prefix 8165657449663118929751065872171965716596903042628176177221162097 81656574496631189297510658721719657165969030196714742671153074693 := jump s1931 (direct 8165657449663118929751065872171965716596903042628176177221162026 81656574496631189297510658721719657165969030196714742671153075080 70 (by decide +kernel)) (by decide +kernel)
theorem s1933 : Prefix 8165657449663118929751065872171965716596903042628176177221162098 81656574496631189297510658721719657165969030196714742671153074690 := jump s1932 (direct 8165657449663118929751065872171965716596903042628176177221162097 81656574496631189297510658721719657165969030196714742671153074693 0 (by decide +kernel)) (by decide +kernel)
theorem s1934 : Prefix 8165657449663118929751065872171965716596903042628176177221162099 81656574496631189297510658721719657165969030196714742671153074683 := jump s1933 (direct 8165657449663118929751065872171965716596903042628176177221162098 81656574496631189297510658721719657165969030196714742671153074690 0 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1935 : Prefix 8165657449663118929751065872171965716596903042628176177221162632 81656574496631189297510658721719657165969030196714742671153073510 := jump s1934 (appendClear (i:=266) (j:=266) (appendClear (i:=133) (j:=133) (appendClear (i:=66) (j:=67) (direct 8165657449663118929751065872171965716596903042628176177221162099 81656574496631189297510658721719657165969030196714742671153074683 66 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221162165 81656574496631189297510658721719657165969030196714742671153074617 67 (by decide +kernel))) (appendClear (i:=66) (j:=67) (direct 8165657449663118929751065872171965716596903042628176177221162232 81656574496631189297510658721719657165969030196714742671153074550 66 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221162298 81656574496631189297510658721719657165969030196714742671153074484 67 (by decide +kernel)))) (appendClear (i:=133) (j:=133) (appendClear (i:=66) (j:=67) (direct 8165657449663118929751065872171965716596903042628176177221162365 81656574496631189297510658721719657165969030196714742671153074417 66 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221162431 81656574496631189297510658721719657165969030196714742671153074351 67 (by decide +kernel))) (appendClear (i:=66) (j:=67) (direct 8165657449663118929751065872171965716596903042628176177221162498 81656574496631189297510658721719657165969030196714742671153074284 66 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221162564 81656574496631189297510658721719657165969030196714742671153074218 67 (by decide +kernel))))) (by decide +kernel)
theorem s1936 : Prefix 8165657449663118929751065872171965716596903042628176177221162635 81656574496631189297510658721719657165969030196714742671153073505 := jump s1935 (direct 8165657449663118929751065872171965716596903042628176177221162632 81656574496631189297510658721719657165969030196714742671153073510 2 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1937 : Prefix 8165657449663118929751065872171965716596903042628176177221163069 81656574496631189297510658721719657165969030196714742671153072303 := jump s1936 (appendClear (i:=216) (j:=217) (appendClear (i:=108) (j:=108) (direct 8165657449663118929751065872171965716596903042628176177221162635 81656574496631189297510658721719657165969030196714742671153073505 108 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221162743 81656574496631189297510658721719657165969030196714742671153073397 108 (by decide +kernel))) (appendClear (i:=108) (j:=109) (direct 8165657449663118929751065872171965716596903042628176177221162851 81656574496631189297510658721719657165969030196714742671153073289 108 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221162959 81656574496631189297510658721719657165969030196714742671153073181 109 (by decide +kernel)))) (by decide +kernel)
theorem s1938 : Prefix 8165657449663118929751065872171965716596903042628176177221163098 81656574496631189297510658721719657165969030196714742671153072148 := jump s1937 (direct 8165657449663118929751065872171965716596903042628176177221163069 81656574496631189297510658721719657165969030196714742671153072303 28 (by decide +kernel)) (by decide +kernel)
theorem s1939 : Prefix 8165657449663118929751065872171965716596903042628176177221163105 81656574496631189297510658721719657165969030196714742671153071921 := jump s1938 (direct 8165657449663118929751065872171965716596903042628176177221163098 81656574496631189297510658721719657165969030196714742671153072148 6 (by decide +kernel)) (by decide +kernel)
theorem s1940 : Prefix 8165657449663118929751065872171965716596903042628176177221163106 81656574496631189297510658721719657165969030196714742671153071918 := jump s1939 (direct 8165657449663118929751065872171965716596903042628176177221163105 81656574496631189297510658721719657165969030196714742671153071921 0 (by decide +kernel)) (by decide +kernel)
theorem s1941 : Prefix 8165657449663118929751065872171965716596903042628176177221163107 81656574496631189297510658721719657165969030196714742671153071911 := jump s1940 (direct 8165657449663118929751065872171965716596903042628176177221163106 81656574496631189297510658721719657165969030196714742671153071918 0 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1942 : Prefix 8165657449663118929751065872171965716596903042628176177221163255 81656574496631189297510658721719657165969030196714742671153071535 := jump s1941 (appendClear (i:=73) (j:=74) (direct 8165657449663118929751065872171965716596903042628176177221163107 81656574496631189297510658721719657165969030196714742671153071911 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221163180 81656574496631189297510658721719657165969030196714742671153071838 74 (by decide +kernel))) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1943 : Prefix 8165657449663118929751065872171965716596903042628176177221164179 81656574496631189297510658721719657165969030196714742671153069089 := jump s1942 (appendClear (i:=461) (j:=462) (appendClear (i:=230) (j:=231) (appendClear (i:=115) (j:=115) (direct 8165657449663118929751065872171965716596903042628176177221163255 81656574496631189297510658721719657165969030196714742671153071535 115 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221163370 81656574496631189297510658721719657165969030196714742671153071420 115 (by decide +kernel))) (appendClear (i:=115) (j:=116) (direct 8165657449663118929751065872171965716596903042628176177221163485 81656574496631189297510658721719657165969030196714742671153071305 115 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221163600 81656574496631189297510658721719657165969030196714742671153071190 116 (by decide +kernel)))) (appendClear (i:=231) (j:=231) (appendClear (i:=115) (j:=116) (direct 8165657449663118929751065872171965716596903042628176177221163716 81656574496631189297510658721719657165969030196714742671153071074 115 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221163831 81656574496631189297510658721719657165969030196714742671153070959 116 (by decide +kernel))) (appendClear (i:=115) (j:=116) (direct 8165657449663118929751065872171965716596903042628176177221163947 81656574496631189297510658721719657165969030196714742671153070843 115 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164062 81656574496631189297510658721719657165969030196714742671153070728 116 (by decide +kernel))))) (by decide +kernel)
theorem s1944 : Prefix 8165657449663118929751065872171965716596903042628176177221164180 81656574496631189297510658721719657165969030196714742671153069086 := jump s1943 (direct 8165657449663118929751065872171965716596903042628176177221164179 81656574496631189297510658721719657165969030196714742671153069089 0 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1945 : Prefix 8165657449663118929751065872171965716596903042628176177221166246 81656574496631189297510658721719657165969030196714742671153061220 := jump s1944 (appendClear (i:=1032) (j:=1033) (appendClear (i:=516) (j:=516) (appendClear (i:=258) (j:=258) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164180 81656574496631189297510658721719657165969030196714742671153069086 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164244 81656574496631189297510658721719657165969030196714742671153069022 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164309 81656574496631189297510658721719657165969030196714742671153068957 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164373 81656574496631189297510658721719657165969030196714742671153068893 65 (by decide +kernel)))) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164438 81656574496631189297510658721719657165969030196714742671153068828 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164502 81656574496631189297510658721719657165969030196714742671153068764 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164567 81656574496631189297510658721719657165969030196714742671153068699 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164631 81656574496631189297510658721719657165969030196714742671153068635 65 (by decide +kernel))))) (appendClear (i:=258) (j:=258) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164696 81656574496631189297510658721719657165969030196714742671153068570 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164760 81656574496631189297510658721719657165969030196714742671153068506 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164825 81656574496631189297510658721719657165969030196714742671153068441 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221164889 81656574496631189297510658721719657165969030196714742671153068377 65 (by decide +kernel)))) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221164954 81656574496631189297510658721719657165969030196714742671153068312 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165018 81656574496631189297510658721719657165969030196714742671153068248 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165083 81656574496631189297510658721719657165969030196714742671153068183 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165147 81656574496631189297510658721719657165969030196714742671153068119 65 (by decide +kernel)))))) (appendClear (i:=516) (j:=517) (appendClear (i:=258) (j:=258) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165212 81656574496631189297510658721719657165969030196714742671153068054 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165276 81656574496631189297510658721719657165969030196714742671153067990 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165341 81656574496631189297510658721719657165969030196714742671153067925 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165405 81656574496631189297510658721719657165969030196714742671153067861 65 (by decide +kernel)))) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165470 81656574496631189297510658721719657165969030196714742671153067796 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165534 81656574496631189297510658721719657165969030196714742671153067732 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165599 81656574496631189297510658721719657165969030196714742671153067667 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165663 81656574496631189297510658721719657165969030196714742671153067603 65 (by decide +kernel))))) (appendClear (i:=258) (j:=259) (appendClear (i:=129) (j:=129) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165728 81656574496631189297510658721719657165969030196714742671153067538 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165792 81656574496631189297510658721719657165969030196714742671153067474 65 (by decide +kernel))) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165857 81656574496631189297510658721719657165969030196714742671153067409 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221165921 81656574496631189297510658721719657165969030196714742671153067345 65 (by decide +kernel)))) (appendClear (i:=129) (j:=130) (appendClear (i:=64) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221165986 81656574496631189297510658721719657165969030196714742671153067280 64 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221166050 81656574496631189297510658721719657165969030196714742671153067216 65 (by decide +kernel))) (appendClear (i:=65) (j:=65) (direct 8165657449663118929751065872171965716596903042628176177221166115 81656574496631189297510658721719657165969030196714742671153067151 65 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177221166180 81656574496631189297510658721719657165969030196714742671153067086 65 (by decide +kernel))))))) (by decide +kernel)
theorem s1946 : Prefix 8165657449663118929751065872171965716596903042628176177221166247 81656574496631189297510658721719657165969030196714742671153061217 := jump s1945 (direct 8165657449663118929751065872171965716596903042628176177221166246 81656574496631189297510658721719657165969030196714742671153061220 0 (by decide +kernel)) (by decide +kernel)
theorem s1947 : Prefix 8165657449663118929751065872171965716596903042628176177221166250 81656574496631189297510658721719657165969030196714742671153061208 := jump s1946 (direct 8165657449663118929751065872171965716596903042628176177221166247 81656574496631189297510658721719657165969030196714742671153061217 2 (by decide +kernel)) (by decide +kernel)
theorem s1948 : Prefix 8165657449663118929751065872171965716596903042628176177221166258 81656574496631189297510658721719657165969030196714742671153061170 := jump s1947 (direct 8165657449663118929751065872171965716596903042628176177221166250 81656574496631189297510658721719657165969030196714742671153061208 7 (by decide +kernel)) (by decide +kernel)
theorem s1949 : Prefix 8165657449663118929751065872171965716596903042628176177221967961 81656574496631189297510658721719657165969030196714742671148917397 := jump s1948 (factored 8165657449663118929751065872171965716596903042628176177221166258 81656574496631189297510658721719657165969030196714742671153061170 801702 [3342071, 7845160093, 34258343529703720321150913781715958160957098380163] ⟨p3342071, p7845160093, p34258343529703720321150913781715958160957098380163, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1950 : Prefix 8165657449663118929751065872171965716596903042628176177221967964 81656574496631189297510658721719657165969030196714742671148917392 := jump s1949 (direct 8165657449663118929751065872171965716596903042628176177221967961 81656574496631189297510658721719657165969030196714742671148917397 2 (by decide +kernel)) (by decide +kernel)
theorem s1951 : Prefix 8165657449663118929751065872171965716596903042628176177221967967 81656574496631189297510658721719657165969030196714742671148917383 := jump s1950 (direct 8165657449663118929751065872171965716596903042628176177221967964 81656574496631189297510658721719657165969030196714742671148917392 2 (by decide +kernel)) (by decide +kernel)
theorem s1952 : Prefix 8165657449663118929751065872171965716596903042628176177222307953 81656574496631189297510658721719657165969030196714742671148101311 := jump s1951 (factored 8165657449663118929751065872171965716596903042628176177221967967 81656574496631189297510658721719657165969030196714742671148917383 339985 [476087, 33532056217379, 44903590548677143, 1253014985147527935836914897831] ⟨p476087, p33532056217379, p44903590548677143, p1253014985147527935836914897831, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1953 : Prefix 8165657449663118929751065872171965716596903042628176177222307954 81656574496631189297510658721719657165969030196714742671148101308 := jump s1952 (direct 8165657449663118929751065872171965716596903042628176177222307953 81656574496631189297510658721719657165969030196714742671148101311 0 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1954 : Prefix 8165657449663118929751065872171965716596903042628176177222308096 81656574496631189297510658721719657165969030196714742671148101016 := jump s1953 (appendClear (i:=70) (j:=71) (direct 8165657449663118929751065872171965716596903042628176177222307954 81656574496631189297510658721719657165969030196714742671148101308 70 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177222308024 81656574496631189297510658721719657165969030196714742671148101238 71 (by decide +kernel))) (by decide +kernel)
theorem s1955 : Prefix 8165657449663118929751065872171965716596903042628176177222308106 81656574496631189297510658721719657165969030196714742671148100994 := jump s1954 (direct 8165657449663118929751065872171965716596903042628176177222308096 81656574496631189297510658721719657165969030196714742671148101016 9 (by decide +kernel)) (by decide +kernel)
theorem s1956 : Prefix 8165657449663118929751065872171965716596903042628176177222308116 81656574496631189297510658721719657165969030196714742671148100962 := jump s1955 (direct 8165657449663118929751065872171965716596903042628176177222308106 81656574496631189297510658721719657165969030196714742671148100994 9 (by decide +kernel)) (by decide +kernel)
theorem s1957 : Prefix 8165657449663118929751065872171965716596903042628176177222308119 81656574496631189297510658721719657165969030196714742671148100957 := jump s1956 (direct 8165657449663118929751065872171965716596903042628176177222308116 81656574496631189297510658721719657165969030196714742671148100962 2 (by decide +kernel)) (by decide +kernel)
theorem s1958 : Prefix 8165657449663118929751065872171965716596903042628176177222308125 81656574496631189297510658721719657165969030196714742671148100945 := jump s1957 (direct 8165657449663118929751065872171965716596903042628176177222308119 81656574496631189297510658721719657165969030196714742671148100957 5 (by decide +kernel)) (by decide +kernel)
theorem s1959 : Prefix 8165657449663118929751065872171965716596903042628176177222308131 81656574496631189297510658721719657165969030196714742671148100929 := jump s1958 (direct 8165657449663118929751065872171965716596903042628176177222308125 81656574496631189297510658721719657165969030196714742671148100945 5 (by decide +kernel)) (by decide +kernel)
theorem s1960 : Prefix 8165657449663118929751065872171965716596903042628176177222308132 81656574496631189297510658721719657165969030196714742671148100916 := jump s1959 (direct 8165657449663118929751065872171965716596903042628176177222308131 81656574496631189297510658721719657165969030196714742671148100929 0 (by decide +kernel)) (by decide +kernel)
theorem s1961 : Prefix 8165657449663118929751065872171965716596903042628176177222308134 81656574496631189297510658721719657165969030196714742671148100912 := jump s1960 (direct 8165657449663118929751065872171965716596903042628176177222308132 81656574496631189297510658721719657165969030196714742671148100916 1 (by decide +kernel)) (by decide +kernel)
theorem s1962 : Prefix 8165657449663118929751065872171965716596903042628176177222308183 81656574496631189297510658721719657165969030196714742671148099935 := jump s1961 (direct 8165657449663118929751065872171965716596903042628176177222308134 81656574496631189297510658721719657165969030196714742671148100912 48 (by decide +kernel)) (by decide +kernel)
theorem s1963 : Prefix 8165657449663118929751065872171965716596903042628176177222308185 81656574496631189297510658721719657165969030196714742671148099931 := jump s1962 (direct 8165657449663118929751065872171965716596903042628176177222308183 81656574496631189297510658721719657165969030196714742671148099935 1 (by decide +kernel)) (by decide +kernel)
theorem s1964 : Prefix 8165657449663118929751065872171965716596903042628176177437130433 81656574496631189297510658721719657165969030196714742670692520857 := jump s1963 (factored 8165657449663118929751065872171965716596903042628176177222308185 81656574496631189297510658721719657165969030196714742671148099931 214822247 [240756827, 3782672439881, 14639548480279553, 67371902886469210406042431979] ⟨p240756827, p3782672439881, p14639548480279553, p67371902886469210406042431979, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1965 : Prefix 8165657449663118929751065872171965716596903042628176177437130436 81656574496631189297510658721719657165969030196714742670692520852 := jump s1964 (direct 8165657449663118929751065872171965716596903042628176177437130433 81656574496631189297510658721719657165969030196714742670692520857 2 (by decide +kernel)) (by decide +kernel)
theorem s1966 : Prefix 8165657449663118929751065872171965716596903042628176177437130510 81656574496631189297510658721719657165969030196714742670692520568 := jump s1965 (direct 8165657449663118929751065872171965716596903042628176177437130436 81656574496631189297510658721719657165969030196714742670692520852 73 (by decide +kernel)) (by decide +kernel)
theorem s1967 : Prefix 8165657449663118929751065872171965716596903042628176177437130527 81656574496631189297510658721719657165969030196714742670692520535 := jump s1966 (direct 8165657449663118929751065872171965716596903042628176177437130510 81656574496631189297510658721719657165969030196714742670692520568 16 (by decide +kernel)) (by decide +kernel)
theorem s1968 : Prefix 8165657449663118929751065872171965716596903042628176177437130529 81656574496631189297510658721719657165969030196714742670692520531 := jump s1967 (direct 8165657449663118929751065872171965716596903042628176177437130527 81656574496631189297510658721719657165969030196714742670692520535 1 (by decide +kernel)) (by decide +kernel)
theorem s1969 : Prefix 8165657449663118929751065872171965716596903042628176177437130545 81656574496631189297510658721719657165969030196714742670692520487 := jump s1968 (direct 8165657449663118929751065872171965716596903042628176177437130529 81656574496631189297510658721719657165969030196714742670692520531 15 (by decide +kernel)) (by decide +kernel)
theorem s1970 : Prefix 8165657449663118929751065872171965716596903042628176177437130547 81656574496631189297510658721719657165969030196714742670692520483 := jump s1969 (direct 8165657449663118929751065872171965716596903042628176177437130545 81656574496631189297510658721719657165969030196714742670692520487 1 (by decide +kernel)) (by decide +kernel)
theorem s1971 : Prefix 8165657449663118929751065872171965716596903042628176177437130560 81656574496631189297510658721719657165969030196714742670692519852 := jump s1970 (direct 8165657449663118929751065872171965716596903042628176177437130547 81656574496631189297510658721719657165969030196714742670692520483 12 (by decide +kernel)) (by decide +kernel)
theorem s1972 : Prefix 8165657449663118929751065872171965716596903042628176177437130571 81656574496631189297510658721719657165969030196714742670692519829 := jump s1971 (direct 8165657449663118929751065872171965716596903042628176177437130560 81656574496631189297510658721719657165969030196714742670692519852 10 (by decide +kernel)) (by decide +kernel)
theorem s1973 : Prefix 8165657449663118929751065872171965716596903042628176177440734062 81656574496631189297510658721719657165969030196714742670684699018 := jump s1972 (factored 8165657449663118929751065872171965716596903042628176177437130571 81656574496631189297510658721719657165969030196714742670692519829 3603490 [4217321, 212984100442660893556031719174071935436183143847345077237729] ⟨p4217321, p212984100442660893556031719174071935436183143847345077237729, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1974 : Prefix 8165657449663118929751065872171965716596903042628176177440734063 81656574496631189297510658721719657165969030196714742670684699015 := jump s1973 (direct 8165657449663118929751065872171965716596903042628176177440734062 81656574496631189297510658721719657165969030196714742670684699018 0 (by decide +kernel)) (by decide +kernel)
theorem s1975 : Prefix 8165657449663118929751065872171965716596903042628176177441045185 81656574496631189297510658721719657165969030196714742670683963375 := jump s1974 (factored 8165657449663118929751065872171965716596903042628176177440734063 81656574496631189297510658721719657165969030196714742670684699015 311121 [424519, 45650291, 27634267933, 103447408519304893, 16213455352836808320993689] ⟨p424519, p45650291, p27634267933, p103447408519304893, p16213455352836808320993689, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1976 : Prefix 8165657449663118929751065872171965716596903042628176177441045197 81656574496631189297510658721719657165969030196714742670683962703 := jump s1975 (direct 8165657449663118929751065872171965716596903042628176177441045185 81656574496631189297510658721719657165969030196714742670683963375 11 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1977 : Prefix 8165657449663118929751065872171965716596903042628176177441047185 81656574496631189297510658721719657165969030196714742670683958045 := jump s1976 (appendClear (i:=993) (j:=994) (appendClear (i:=496) (j:=497) (appendClear (i:=248) (j:=248) (appendClear (i:=124) (j:=124) (direct 8165657449663118929751065872171965716596903042628176177441045197 81656574496631189297510658721719657165969030196714742670683962703 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441045321 81656574496631189297510658721719657165969030196714742670683962579 124 (by decide +kernel))) (appendClear (i:=124) (j:=124) (direct 8165657449663118929751065872171965716596903042628176177441045445 81656574496631189297510658721719657165969030196714742670683962455 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441045569 81656574496631189297510658721719657165969030196714742670683962331 124 (by decide +kernel)))) (appendClear (i:=248) (j:=249) (appendClear (i:=124) (j:=124) (direct 8165657449663118929751065872171965716596903042628176177441045693 81656574496631189297510658721719657165969030196714742670683962207 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441045817 81656574496631189297510658721719657165969030196714742670683962083 124 (by decide +kernel))) (appendClear (i:=124) (j:=125) (direct 8165657449663118929751065872171965716596903042628176177441045941 81656574496631189297510658721719657165969030196714742670683961959 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441046065 81656574496631189297510658721719657165969030196714742670683961835 125 (by decide +kernel))))) (appendClear (i:=497) (j:=497) (appendClear (i:=248) (j:=249) (appendClear (i:=124) (j:=124) (direct 8165657449663118929751065872171965716596903042628176177441046190 81656574496631189297510658721719657165969030196714742670683961710 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441046314 81656574496631189297510658721719657165969030196714742670683961586 124 (by decide +kernel))) (appendClear (i:=124) (j:=125) (direct 8165657449663118929751065872171965716596903042628176177441046438 81656574496631189297510658721719657165969030196714742670683961462 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441046562 81656574496631189297510658721719657165969030196714742670683961338 125 (by decide +kernel)))) (appendClear (i:=248) (j:=249) (appendClear (i:=124) (j:=124) (direct 8165657449663118929751065872171965716596903042628176177441046687 81656574496631189297510658721719657165969030196714742670683961213 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441046811 81656574496631189297510658721719657165969030196714742670683961089 124 (by decide +kernel))) (appendClear (i:=124) (j:=125) (direct 8165657449663118929751065872171965716596903042628176177441046935 81656574496631189297510658721719657165969030196714742670683960965 124 (by decide +kernel)) (direct 8165657449663118929751065872171965716596903042628176177441047059 81656574496631189297510658721719657165969030196714742670683960841 125 (by decide +kernel)))))) (by decide +kernel)
theorem s1978 : Prefix 8165657449663118929751065872171965716596903042628176177441047190 81656574496631189297510658721719657165969030196714742670683958030 := jump s1977 (direct 8165657449663118929751065872171965716596903042628176177441047185 81656574496631189297510658721719657165969030196714742670683958045 4 (by decide +kernel)) (by decide +kernel)
theorem s1979 : Prefix 8165657449663118929751065872171965716596903042628176177441047191 81656574496631189297510658721719657165969030196714742670683958027 := jump s1978 (direct 8165657449663118929751065872171965716596903042628176177441047190 81656574496631189297510658721719657165969030196714742670683958030 0 (by decide +kernel)) (by decide +kernel)
theorem s1980 : Prefix 8165657449663118929751065872171965716596903042628176177441047198 81656574496631189297510658721719657165969030196714742670683958014 := jump s1979 (direct 8165657449663118929751065872171965716596903042628176177441047191 81656574496631189297510658721719657165969030196714742670683958027 6 (by decide +kernel)) (by decide +kernel)
theorem s1981 : Prefix 8165657449663118929751065872171965716600310321343081379888166097 81656574496631189297510658721719657165953129486189512024688565165 := jump s1980 (factored 8165657449663118929751065872171965716596903042628176177441047198 81656574496631189297510658721719657165969030196714742670683958014 3407278714905202447118898 [12493431810325443548273951, 71895563452836833868897631143037191910079] ⟨p12493431810325443548273951, p71895563452836833868897631143037191910079, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1982 : Prefix 8165657449663118929751065872171965716600310321343081379888166098 81656574496631189297510658721719657165953129486189512024688565162 := jump s1981 (direct 8165657449663118929751065872171965716600310321343081379888166097 81656574496631189297510658721719657165953129486189512024688565165 0 (by decide +kernel)) (by decide +kernel)
theorem s1983 : Prefix 8165657449663118929751065872171965716600310321343081379888300397 81656574496631189297510658721719657165953129486189512024688285597 := jump s1982 (factored 8165657449663118929751065872171965716600310321343081379888166098 81656574496631189297510658721719657165953129486189512024688565162 134298 [145267, 2906708562617077793, 2127234582460917533302825479605006476486139] ⟨p145267, p2906708562617077793, p2127234582460917533302825479605006476486139, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1984 : Prefix 8165657449663118929751065872171965716600310321343081379888300402 81656574496631189297510658721719657165953129486189512024688285574 := jump s1983 (direct 8165657449663118929751065872171965716600310321343081379888300397 81656574496631189297510658721719657165953129486189512024688285597 4 (by decide +kernel)) (by decide +kernel)
theorem s1985 : Prefix 8165657449663118929751065872171965716600310321343081379888300403 81656574496631189297510658721719657165953129486189512024688285515 := jump s1984 (direct 8165657449663118929751065872171965716600310321343081379888300402 81656574496631189297510658721719657165953129486189512024688285574 0 (by decide +kernel)) (by decide +kernel)
theorem s1986 : Prefix 8165657449663118929751065872171965716600310321343081379888300405 81656574496631189297510658721719657165953129486189512024688285511 := jump s1985 (direct 8165657449663118929751065872171965716600310321343081379888300403 81656574496631189297510658721719657165953129486189512024688285515 1 (by decide +kernel)) (by decide +kernel)
theorem s1987 : Prefix 8165657449663118929751065872171965716600310321343081379888300464 81656574496631189297510658721719657165953129486189512024688285350 := jump s1986 (direct 8165657449663118929751065872171965716600310321343081379888300405 81656574496631189297510658721719657165953129486189512024688285511 58 (by decide +kernel)) (by decide +kernel)
theorem s1988 : Prefix 8165657449663118929751065872171965716600310321343081379888300480 81656574496631189297510658721719657165953129486189512024688285306 := jump s1987 (direct 8165657449663118929751065872171965716600310321343081379888300464 81656574496631189297510658721719657165953129486189512024688285350 15 (by decide +kernel)) (by decide +kernel)
theorem s1989 : Prefix 8165657449663118929751065872171965716600310321343081379888300483 81656574496631189297510658721719657165953129486189512024688285301 := jump s1988 (direct 8165657449663118929751065872171965716600310321343081379888300480 81656574496631189297510658721719657165953129486189512024688285306 2 (by decide +kernel)) (by decide +kernel)
theorem s1990 : Prefix 8165657449663118929751065872171965716600310321343081379888300496 81656574496631189297510658721719657165953129486189512024688285248 := jump s1989 (direct 8165657449663118929751065872171965716600310321343081379888300483 81656574496631189297510658721719657165953129486189512024688285301 12 (by decide +kernel)) (by decide +kernel)
theorem s1991 : Prefix 8165657449663118929751065872171965716600310321343081379888300498 81656574496631189297510658721719657165953129486189512024688285244 := jump s1990 (direct 8165657449663118929751065872171965716600310321343081379888300496 81656574496631189297510658721719657165953129486189512024688285248 1 (by decide +kernel)) (by decide +kernel)
theorem s1992 : Prefix 8165657449663118929751065872171965716600310321343081380921609642 81656574496631189297510658721719657165953129486189512022099315198 := jump s1991 (factored 8165657449663118929751065872171965716600310321343081379888300498 81656574496631189297510658721719657165953129486189512024688285244 1033309143 [1555660903, 18260815151, 617852523049, 51175715169679871745430865231991557] ⟨p1555660903, p18260815151, p617852523049, p51175715169679871745430865231991557, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s1993 : Prefix 8165657449663118929751065872171965716600310321343081380921609695 81656574496631189297510658721719657165953129486189512022099315093 := jump s1992 (direct 8165657449663118929751065872171965716600310321343081380921609642 81656574496631189297510658721719657165953129486189512022099315198 52 (by decide +kernel)) (by decide +kernel)
theorem s1994 : Prefix 8165657449663118929751065872171965716600310321343081380921609698 81656574496631189297510658721719657165953129486189512022099315088 := jump s1993 (direct 8165657449663118929751065872171965716600310321343081380921609695 81656574496631189297510658721719657165953129486189512022099315093 2 (by decide +kernel)) (by decide +kernel)
theorem s1995 : Prefix 8165657449663118929751065872171965716600310321343081380921609768 81656574496631189297510658721719657165953129486189512022099314940 := jump s1994 (direct 8165657449663118929751065872171965716600310321343081380921609698 81656574496631189297510658721719657165953129486189512022099315088 69 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s1996 : Prefix 8165657449663118929751065872171965716600310321343081380921610021 81656574496631189297510658721719657165953129486189512022099314315 := jump s1995 (appendClear (i:=126) (j:=126) (direct 8165657449663118929751065872171965716600310321343081380921609768 81656574496631189297510658721719657165953129486189512022099314940 126 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921609894 81656574496631189297510658721719657165953129486189512022099314814 126 (by decide +kernel))) (by decide +kernel)
theorem s1997 : Prefix 8165657449663118929751065872171965716600310321343081380921610060 81656574496631189297510658721719657165953129486189512022099313516 := jump s1996 (direct 8165657449663118929751065872171965716600310321343081380921610021 81656574496631189297510658721719657165953129486189512022099314315 38 (by decide +kernel)) (by decide +kernel)
theorem s1998 : Prefix 8165657449663118929751065872171965716600310321343081380921610061 81656574496631189297510658721719657165953129486189512022099313513 := jump s1997 (direct 8165657449663118929751065872171965716600310321343081380921610060 81656574496631189297510658721719657165953129486189512022099313516 0 (by decide +kernel)) (by decide +kernel)
theorem s1999 : Prefix 8165657449663118929751065872171965716600310321343081380921610162 81656574496631189297510658721719657165953129486189512022099313256 := jump s1998 (direct 8165657449663118929751065872171965716600310321343081380921610061 81656574496631189297510658721719657165953129486189512022099313513 100 (by decide +kernel)) (by decide +kernel)
theorem s2000 : Prefix 8165657449663118929751065872171965716600310321343081380921610178 81656574496631189297510658721719657165953129486189512022099313182 := jump s1999 (direct 8165657449663118929751065872171965716600310321343081380921610162 81656574496631189297510658721719657165953129486189512022099313256 15 (by decide +kernel)) (by decide +kernel)
theorem s2001 : Prefix 8165657449663118929751065872171965716600310321343081380921610181 81656574496631189297510658721719657165953129486189512022099313177 := jump s2000 (direct 8165657449663118929751065872171965716600310321343081380921610178 81656574496631189297510658721719657165953129486189512022099313182 2 (by decide +kernel)) (by decide +kernel)
theorem s2002 : Prefix 8165657449663118929751065872171965716600310321343081380921610212 81656574496631189297510658721719657165953129486189512022099313106 := jump s2001 (direct 8165657449663118929751065872171965716600310321343081380921610181 81656574496631189297510658721719657165953129486189512022099313177 30 (by decide +kernel)) (by decide +kernel)
theorem s2003 : Prefix 8165657449663118929751065872171965716600310321343081380921610214 81656574496631189297510658721719657165953129486189512022099313102 := jump s2002 (direct 8165657449663118929751065872171965716600310321343081380921610212 81656574496631189297510658721719657165953129486189512022099313106 1 (by decide +kernel)) (by decide +kernel)
theorem s2004 : Prefix 8165657449663118929751065872171965716600310321343081380921610319 81656574496631189297510658721719657165953129486189512022099308275 := jump s2003 (direct 8165657449663118929751065872171965716600310321343081380921610214 81656574496631189297510658721719657165953129486189512022099313102 104 (by decide +kernel)) (by decide +kernel)
theorem s2005 : Prefix 8165657449663118929751065872171965716600310321343081380921610329 81656574496631189297510658721719657165953129486189512022099308243 := jump s2004 (direct 8165657449663118929751065872171965716600310321343081380921610319 81656574496631189297510658721719657165953129486189512022099308275 9 (by decide +kernel)) (by decide +kernel)
theorem s2006 : Prefix 8165657449663118929751065872171965716600310321343081380921610331 81656574496631189297510658721719657165953129486189512022099308239 := jump s2005 (direct 8165657449663118929751065872171965716600310321343081380921610329 81656574496631189297510658721719657165953129486189512022099308243 1 (by decide +kernel)) (by decide +kernel)
theorem s2007 : Prefix 8165657449663118929751065872171965716600310321343081380921610341 81656574496631189297510658721719657165953129486189512022099308213 := jump s2006 (direct 8165657449663118929751065872171965716600310321343081380921610331 81656574496631189297510658721719657165953129486189512022099308239 9 (by decide +kernel)) (by decide +kernel)
theorem s2008 : Prefix 8165657449663118929751065872171965716600310321343081380921610343 81656574496631189297510658721719657165953129486189512022099308209 := jump s2007 (direct 8165657449663118929751065872171965716600310321343081380921610341 81656574496631189297510658721719657165953129486189512022099308213 1 (by decide +kernel)) (by decide +kernel)
theorem s2009 : Prefix 8165657449663118929751065872171965716600310321343081380921610344 81656574496631189297510658721719657165953129486189512022099308166 := jump s2008 (direct 8165657449663118929751065872171965716600310321343081380921610343 81656574496631189297510658721719657165953129486189512022099308209 0 (by decide +kernel)) (by decide +kernel)
theorem s2010 : Prefix 8165657449663118929751065872171965716600310321343081380921610345 81656574496631189297510658721719657165953129486189512022099308155 := jump s2009 (direct 8165657449663118929751065872171965716600310321343081380921610344 81656574496631189297510658721719657165953129486189512022099308166 0 (by decide +kernel)) (by decide +kernel)
theorem s2011 : Prefix 8165657449663118929751065872171965716600310321343081380921610346 81656574496631189297510658721719657165953129486189512022099308128 := jump s2010 (direct 8165657449663118929751065872171965716600310321343081380921610345 81656574496631189297510658721719657165953129486189512022099308155 0 (by decide +kernel)) (by decide +kernel)
theorem s2012 : Prefix 8165657449663118929751065872171965716600310321343081380921610390 81656574496631189297510658721719657165953129486189512022099307862 := jump s2011 (direct 8165657449663118929751065872171965716600310321343081380921610346 81656574496631189297510658721719657165953129486189512022099308128 43 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s2013 : Prefix 8165657449663118929751065872171965716600310321343081380921610972 81656574496631189297510658721719657165953129486189512022099303314 := jump s2012 (appendClear (i:=290) (j:=291) (appendClear (i:=145) (j:=145) (appendClear (i:=72) (j:=73) (direct 8165657449663118929751065872171965716600310321343081380921610390 81656574496631189297510658721719657165953129486189512022099307862 72 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921610462 81656574496631189297510658721719657165953129486189512022099307790 73 (by decide +kernel))) (appendClear (i:=72) (j:=73) (direct 8165657449663118929751065872171965716600310321343081380921610535 81656574496631189297510658721719657165953129486189512022099307717 72 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921610607 81656574496631189297510658721719657165953129486189512022099307645 73 (by decide +kernel)))) (appendClear (i:=145) (j:=146) (appendClear (i:=72) (j:=73) (direct 8165657449663118929751065872171965716600310321343081380921610680 81656574496631189297510658721719657165953129486189512022099307572 72 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921610752 81656574496631189297510658721719657165953129486189512022099307500 73 (by decide +kernel))) (appendClear (i:=73) (j:=73) (direct 8165657449663118929751065872171965716600310321343081380921610825 81656574496631189297510658721719657165953129486189512022099307427 73 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921610898 81656574496631189297510658721719657165953129486189512022099307354 73 (by decide +kernel))))) (by decide +kernel)
theorem s2014 : Prefix 8165657449663118929751065872171965716600310321343081380921610978 81656574496631189297510658721719657165953129486189512022099303296 := jump s2013 (direct 8165657449663118929751065872171965716600310321343081380921610972 81656574496631189297510658721719657165953129486189512022099303314 5 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s2015 : Prefix 8165657449663118929751065872171965716600310321343081380921612403 81656574496631189297510658721719657165953129486189512022099297089 := jump s2014 (appendClear (i:=712) (j:=712) (appendClear (i:=356) (j:=356) (appendClear (i:=178) (j:=178) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921610978 81656574496631189297510658721719657165953129486189512022099303296 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921611067 81656574496631189297510658721719657165953129486189512022099303207 89 (by decide +kernel))) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921611156 81656574496631189297510658721719657165953129486189512022099303118 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921611245 81656574496631189297510658721719657165953129486189512022099303029 89 (by decide +kernel)))) (appendClear (i:=178) (j:=178) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921611334 81656574496631189297510658721719657165953129486189512022099302940 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921611423 81656574496631189297510658721719657165953129486189512022099302851 89 (by decide +kernel))) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921611512 81656574496631189297510658721719657165953129486189512022099302762 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921611601 81656574496631189297510658721719657165953129486189512022099302673 89 (by decide +kernel))))) (appendClear (i:=356) (j:=356) (appendClear (i:=178) (j:=178) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921611690 81656574496631189297510658721719657165953129486189512022099302584 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921611779 81656574496631189297510658721719657165953129486189512022099302495 89 (by decide +kernel))) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921611868 81656574496631189297510658721719657165953129486189512022099302406 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921611957 81656574496631189297510658721719657165953129486189512022099302317 89 (by decide +kernel)))) (appendClear (i:=178) (j:=178) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921612046 81656574496631189297510658721719657165953129486189512022099302228 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921612135 81656574496631189297510658721719657165953129486189512022099302139 89 (by decide +kernel))) (appendClear (i:=89) (j:=89) (direct 8165657449663118929751065872171965716600310321343081380921612224 81656574496631189297510658721719657165953129486189512022099302050 89 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921612313 81656574496631189297510658721719657165953129486189512022099301961 89 (by decide +kernel)))))) (by decide +kernel)
theorem s2016 : Prefix 8165657449663118929751065872171965716600310321343081380921612407 81656574496631189297510658721719657165953129486189512022099297079 := jump s2015 (direct 8165657449663118929751065872171965716600310321343081380921612403 81656574496631189297510658721719657165953129486189512022099297089 3 (by decide +kernel)) (by decide +kernel)
theorem s2017 : Prefix 8165657449663118929751065872171965716600310321343081380921612422 81656574496631189297510658721719657165953129486189512022099297042 := jump s2016 (direct 8165657449663118929751065872171965716600310321343081380921612407 81656574496631189297510658721719657165953129486189512022099297079 14 (by decide +kernel)) (by decide +kernel)
theorem s2018 : Prefix 8165657449663118929751065872171965716600310321343081380921612425 81656574496631189297510658721719657165953129486189512022099297031 := jump s2017 (direct 8165657449663118929751065872171965716600310321343081380921612422 81656574496631189297510658721719657165953129486189512022099297042 2 (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 3000000 in
theorem s2019 : Prefix 8165657449663118929751065872171965716600310321343081380921613797 81656574496631189297510658721719657165953129486189512022099293597 := jump s2018 (appendClear (i:=685) (j:=686) (appendClear (i:=342) (j:=343) (appendClear (i:=171) (j:=171) (appendClear (i:=85) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921612425 81656574496631189297510658721719657165953129486189512022099297031 85 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921612510 81656574496631189297510658721719657165953129486189512022099296946 86 (by decide +kernel))) (appendClear (i:=85) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921612596 81656574496631189297510658721719657165953129486189512022099296860 85 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921612681 81656574496631189297510658721719657165953129486189512022099296775 86 (by decide +kernel)))) (appendClear (i:=171) (j:=172) (appendClear (i:=85) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921612767 81656574496631189297510658721719657165953129486189512022099296689 85 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921612852 81656574496631189297510658721719657165953129486189512022099296604 86 (by decide +kernel))) (appendClear (i:=86) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921612938 81656574496631189297510658721719657165953129486189512022099296518 86 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921613024 81656574496631189297510658721719657165953129486189512022099296432 86 (by decide +kernel))))) (appendClear (i:=343) (j:=343) (appendClear (i:=171) (j:=172) (appendClear (i:=85) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921613110 81656574496631189297510658721719657165953129486189512022099296346 85 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921613195 81656574496631189297510658721719657165953129486189512022099296261 86 (by decide +kernel))) (appendClear (i:=86) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921613281 81656574496631189297510658721719657165953129486189512022099296175 86 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921613367 81656574496631189297510658721719657165953129486189512022099296089 86 (by decide +kernel)))) (appendClear (i:=171) (j:=172) (appendClear (i:=85) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921613453 81656574496631189297510658721719657165953129486189512022099296003 85 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921613538 81656574496631189297510658721719657165953129486189512022099295918 86 (by decide +kernel))) (appendClear (i:=86) (j:=86) (direct 8165657449663118929751065872171965716600310321343081380921613624 81656574496631189297510658721719657165953129486189512022099295832 86 (by decide +kernel)) (direct 8165657449663118929751065872171965716600310321343081380921613710 81656574496631189297510658721719657165953129486189512022099295746 86 (by decide +kernel)))))) (by decide +kernel)
theorem s2020 : Prefix 8165657449663118929751065872171965716600310321343081380921613799 81656574496631189297510658721719657165953129486189512022099293593 := jump s2019 (direct 8165657449663118929751065872171965716600310321343081380921613797 81656574496631189297510658721719657165953129486189512022099293597 1 (by decide +kernel)) (by decide +kernel)
theorem s2021 : Prefix 8165657449663118929751065872171965716600310321343081380921613800 81656574496631189297510658721719657165953129486189512022099293586 := jump s2020 (direct 8165657449663118929751065872171965716600310321343081380921613799 81656574496631189297510658721719657165953129486189512022099293593 0 (by decide +kernel)) (by decide +kernel)
theorem s2022 : Prefix 8165657449663118929751065872171965716600310321343081380921688701 81656574496631189297510658721719657165953129486189512022099117159 := jump s2021 (factored 8165657449663118929751065872171965716600310321343081380921613800 81656574496631189297510658721719657165953129486189512022099293586 74900 [101527, 219848401, 49750454210771, 808875958668095459491245460635601151657] ⟨p101527, p219848401, p49750454210771, p808875958668095459491245460635601151657, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s2023 : Prefix 8165657449663118929751065872171965716600310321343081380921688711 81656574496631189297510658721719657165953129486189512022099117133 := jump s2022 (direct 8165657449663118929751065872171965716600310321343081380921688701 81656574496631189297510658721719657165953129486189512022099117159 9 (by decide +kernel)) (by decide +kernel)
theorem s2024 : Prefix 8165657449663118929751065872171965716600310321343081380921688712 81656574496631189297510658721719657165953129486189512022099117130 := jump s2023 (direct 8165657449663118929751065872171965716600310321343081380921688711 81656574496631189297510658721719657165953129486189512022099117133 0 (by decide +kernel)) (by decide +kernel)
theorem s2025 : Prefix 8165657449663118929751065872171965716600310321343081380921713021 81656574496631189297510658721719657165953129486189512022099045015 := jump s2024 (factored 8165657449663118929751065872171965716600310321343081380921688712 81656574496631189297510658721719657165953129486189512022099117130 24308 [47807, 1311173, 5789981, 11034689, 224282359921186265595837213212945704517971] ⟨p47807, p1311173, p5789981, p11034689, p224282359921186265595837213212945704517971, trivial⟩ (by decide +kernel)) (by decide +kernel)
theorem s2026 : Prefix 8165657449663118929751065872171965716600310321343081380921713024 81656574496631189297510658721719657165953129486189512022099044956 := jump s2025 (direct 8165657449663118929751065872171965716600310321343081380921713021 81656574496631189297510658721719657165953129486189512022099045015 2 (by decide +kernel)) (by decide +kernel)
theorem s2027 : Prefix 8165657449663118929751065872171965716600310321343081380921713089 81656574496631189297510658721719657165953129486189512022099044821 := jump s2026 (direct 8165657449663118929751065872171965716600310321343081380921713024 81656574496631189297510658721719657165953129486189512022099044956 64 (by decide +kernel)) (by decide +kernel)
theorem s2028 : Prefix 8165657449663118929751065872171965716600310321343081380921713090 81656574496631189297510658721719657165953129486189512022099044818 := jump s2027 (direct 8165657449663118929751065872171965716600310321343081380921713089 81656574496631189297510658721719657165953129486189512022099044821 0 (by decide +kernel)) (by decide +kernel)
theorem s2029 : Prefix 8165657449663118929751065872171965716600310321343081380921713114 81656574496631189297510658721719657165953129486189512022099044758 := jump s2028 (direct 8165657449663118929751065872171965716600310321343081380921713090 81656574496631189297510658721719657165953129486189512022099044818 23 (by decide +kernel)) (by decide +kernel)
theorem s2030 : Prefix 8165657449663118929751065872171965716600310321343081380921713116 81656574496631189297510658721719657165953129486189512022099044750 := jump s2029 (direct 8165657449663118929751065872171965716600310321343081380921713114 81656574496631189297510658721719657165953129486189512022099044758 1 (by decide +kernel)) (by decide +kernel)
theorem s2031 : Prefix 8165657449663118929751065872171965716600310321343081380921713118 81656574496631189297510658721719657165953129486189512022099044738 := jump s2030 (direct 8165657449663118929751065872171965716600310321343081380921713116 81656574496631189297510658721719657165953129486189512022099044750 1 (by decide +kernel)) (by decide +kernel)
theorem s2032 : Prefix 8165657449663118929751065872171965716600310321343081380921713120 81656574496631189297510658721719657165953129486189512022099044734 := jump s2031 (direct 8165657449663118929751065872171965716600310321343081380921713118 81656574496631189297510658721719657165953129486189512022099044738 1 (by decide +kernel)) (by decide +kernel)
theorem s2033 : Prefix 8165657449663118929751065872171965716600310321343081380921713131 81656574496631189297510658721719657165953129486189512022099044695 := jump s2032 (direct 8165657449663118929751065872171965716600310321343081380921713120 81656574496631189297510658721719657165953129486189512022099044734 10 (by decide +kernel)) (by decide +kernel)
theorem s2034 : Prefix 8165657449663118929751065872171965716600310321343081380921713132 81656574496631189297510658721719657165953129486189512022099044692 := jump s2033 (direct 8165657449663118929751065872171965716600310321343081380921713131 81656574496631189297510658721719657165953129486189512022099044695 0 (by decide +kernel)) (by decide +kernel)
theorem s2035 : Prefix 8165657449663118929751065872171965716600310321343081380921713139 81656574496631189297510658721719657165953129486189512022099044663 := jump s2034 (direct 8165657449663118929751065872171965716600310321343081380921713132 81656574496631189297510658721719657165953129486189512022099044692 6 (by decide +kernel)) (by decide +kernel)
theorem s2036 : Prefix 8165657449663118929751065872171965716600310321343081380921713141 81656574496631189297510658721719657165953129486189512022099044659 := jump s2035 (direct 8165657449663118929751065872171965716600310321343081380921713139 81656574496631189297510658721719657165953129486189512022099044663 1 (by decide +kernel)) (by decide +kernel)
theorem s2037 : Prefix 8165657449663118929751065872171965716600310321343081380921713151 81656574496631189297510658721719657165953129486189512022099044309 := jump s2036 (direct 8165657449663118929751065872171965716600310321343081380921713141 81656574496631189297510658721719657165953129486189512022099044659 9 (by decide +kernel)) (by decide +kernel)
theorem s2038 : Prefix 8165657449663118929751065872171965716600310321343081380921713153 81656574496631189297510658721719657165953129486189512022099044305 := jump s2037 (direct 8165657449663118929751065872171965716600310321343081380921713151 81656574496631189297510658721719657165953129486189512022099044309 1 (by decide +kernel)) (by decide +kernel)
theorem s2039 : Prefix 89822231946294308227261724593891622882553439807532593403020757459 898222319462943082272617245938916228825534398075325934030207574589 := restart s2038 p898222319462943082272617245938916228825534398075325934030207574589
theorem s2040 : Prefix 89822231946294308227261724593891622882553439807532593403020757461 898222319462943082272617245938916228825534398075325934030207574585 := jump s2039 (direct 89822231946294308227261724593891622882553439807532593403020757459 898222319462943082272617245938916228825534398075325934030207574589 1 (by decide +kernel)) (by decide +kernel)
theorem s2041 : Prefix 89822231946294308227261724593891622882553439807532593403020757462 898222319462943082272617245938916228825534398075325934030207574568 := jump s2040 (direct 89822231946294308227261724593891622882553439807532593403020757461 898222319462943082272617245938916228825534398075325934030207574585 0 (by decide +kernel)) (by decide +kernel)
theorem s2042 : Prefix 89822231946294308227261724593891622882553439807532593403020757464 898222319462943082272617245938916228825534398075325934030207574558 := jump s2041 (direct 89822231946294308227261724593891622882553439807532593403020757462 898222319462943082272617245938916228825534398075325934030207574568 1 (by decide +kernel)) (by decide +kernel)
theorem s2043 : Prefix 988044551409237390499878970532807851708087837882858527433228332023 9880445514092373904998789705328078517080878378828585274332283320229 := restart s2042 p9880445514092373904998789705328078517080878378828585274332283320229

theorem verified64 : ∀ n, 1 ≤ n → n ≤ 988044551409237390499878970532807851708087837882858527433228332022 → a n = 0 → (10*n+9).Prime :=
  fun n hn hle => s2043.ok n hn (Nat.lt_succ_of_le hle)
theorem reached64 : a 988044551409237390499878970532807851708087837882858527433228332022 = 0 := by
  have hc := factored 89822231946294308227261724593891622882553439807532593403020757464 898222319462943082272617245938916228825534398075325934030207574558 898222319462943082272617245938916228825534398075325934030207574558 [9880445514092373904998789705328078517080878378828585274332283320229] ⟨p9880445514092373904998789705328078517080878378828585274332283320229,trivial⟩ (by decide +kernel)
  exact (skip s2042 hc le_rfl).val.trans (Nat.sub_self _)
end Verify

open OMA.S_oeis_a261310

namespace ZeroSpacing


theorem sum_pow {t : ℕ} (ht : 0 < t) (x y : ℕ) : x^t+y^t ≤ (x+y)^t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right (x+y) ih, Nat.zero_le (x^t*y), Nat.zero_le (y^t*x)]

structure Block (W m Q S E : ℕ) : Prop where
  pos : 0 < Q
  le : Q ≤ W
  cover : W ≤ Q*S
  pay : 2*(Q+2)^(m-1)+1+m*S ≤ E

theorem Block.power {W m Q S E t : ℕ} (h : Block W m Q S E) (ht : 0 < t) :
    Block (W^t) m (Q^t) (S^t) (E^t) := by
  refine ⟨pow_pos h.pos _, Nat.pow_le_pow_left h.le _,
    by rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h.cover _, ?_⟩
  have h₂ := Nat.le_self_pow ht.ne' 2
  have hq := (Nat.add_le_add_left h₂ (Q^t)).trans (sum_pow ht Q 2)
  have hm := Nat.mul_le_mul h₂ (Nat.pow_le_pow_left hq (m-1))
  rw [← Nat.pow_mul, Nat.mul_comm t, Nat.pow_mul, ← Nat.mul_pow] at hm
  have hv := Nat.mul_le_mul_right (S^t) (Nat.le_self_pow ht.ne' m)
  rw [← Nat.mul_pow] at hv
  apply le_trans _ (Nat.pow_le_pow_left h.pay t)
  apply le_trans _ (sum_pow ht _ _)
  exact Nat.add_le_add ((Nat.add_le_add hm (by simp : 1 ≤ 1^t)).trans (sum_pow ht _ _)) hv

def price (E z : ℕ) : ℕ → ℕ
  | 0 => z
  | i+1 => 2*price E z i+E

theorem price_sum (E z i : ℕ) : price E z i + E = 2^i*(z+E) := by
  induction i with
  | zero => simp [price]
  | succ i ih => rw [price, pow_succ, mul_right_comm, ← ih]; omega


theorem Bounded.grow {b n W k z z' : ℕ} (h : Bounded b n W k z) (hz : z ≤ z') :
    Bounded b n W k z' :=
  fun i hi hin hg => (h i hi hin hg).trans (Nat.mul_le_mul_right _ hz)

theorem Block.iterate {b n W m Q S E k z : ℕ} (f : Block W m Q S E)
    (h : Cycle b n) (hw : W*cost b n ≤ X b) (c : Bounded b n W k z) (i : ℕ) :
    Bounded b n W (k+i*m) (price E z i) := by
  induction i with
  | zero => simpa [price] using c
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, price]
    exact h.heavy_group ih hw m Q S E f.pos f.le f.cover f.pay

def Scalable (W k z : ℕ) : Prop :=
  ∀ ⦃b n : ℕ⦄, Cycle b n → ∀ {t : ℕ}, 0 < t → W^t*cost b n ≤ X b →
    Bounded b n (W^t) (t*k) ((2*z)^t)

namespace Scalable
variable {W k z m Q S E : ℕ}

theorem start (W : ℕ) : Scalable W 0 1 := by
  intro b n h t ht hw
  rw [mul_zero]
  exact (h.start_group hw).grow (Nat.one_le_pow _ _ (by decide))

theorem next (c : Scalable W k z) (f : Block W m Q S E) :
    Scalable W (k+m) (2*z+E) := by
  intro b n h t ht hw
  rw [Nat.mul_add]
  apply ((f.power ht).iterate h hw (c h ht hw) t).grow
  rw [Nat.mul_pow 2 (2*z+E)]
  exact (Nat.le_add_right _ _).trans ((price_sum _ _ _).le.trans
    (Nat.mul_le_mul_left _ (sum_pow ht _ _)))

theorem steps (c : Scalable W k z) (f : Block W m Q S E) (i : ℕ) :
    Scalable W (k+i*m) (price E z i) := by
  induction i with
  | zero => simpa [price]
  | succ i ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, price]
    exact ih.next f

theorem finish (c : Scalable W k z) (hz : 2*z < W)
    {b n t : ℕ} (h : Cycle b n) (ht : 0 < t) (hw : W^t*cost b n ≤ X b) :
    t*k < G b n :=
  h.finish_group (c h ht hw) (Nat.pow_lt_pow_left hz ht.ne')

end Scalable


theorem Scalable.advance {W k z : ℕ} (c : Scalable W k z) (m i Q S : ℕ)
    (hq : 0 < Q) (hl : Q ≤ W) (hs : W ≤ Q*S) :
    Scalable W (k+i*m) (price (2*(Q+2)^(m-1)+1+m*S) z i) :=
  c.steps (show Block W m Q S _ from ⟨hq,hl,hs,le_rfl⟩) i

set_option maxHeartbeats 1500000 in
theorem Cycle.at_scale {b n t : ℕ} (h : Cycle b n) (ht : 0 < t)
    (hw : (2^140)^t*cost b n ≤ X b) : t*330 < G b n := by
  have f0 := Scalable.start (2^140)
  have f1 := f0.advance 1 69 (2^140) (2^0) (by decide) (by decide) (by decide)
  have f2 := f1.advance 2 24 (2^70) (2^70) (by decide) (by decide) (by decide)
  have f3 := f2.advance 3 12 (2^47) (2^93) (by decide) (by decide) (by decide)
  have f4 := f3.advance 4 7 (2^35) (2^105) (by decide) (by decide) (by decide)
  have f5 := f4.advance 5 5 (2^28) (2^112) (by decide) (by decide) (by decide)
  have f6 := f5.advance 6 3 (2^23) (2^117) (by decide) (by decide) (by decide)
  have f7 := f6.advance 7 3 (2^20) (2^120) (by decide) (by decide) (by decide)
  have f8 := f7.advance 8 2 (2^18) (2^122) (by decide) (by decide) (by decide)
  have f9 := f8.advance 9 1 (2^16) (2^124) (by decide) (by decide) (by decide)
  have f10 := f9.advance 10 1 (2^14) (2^126) (by decide) (by decide) (by decide)
  have f11 := f10.advance 11 1 (2^13) (2^127) (by decide) (by decide) (by decide)
  have f12 := f11.advance 12 1 (2^12) (2^128) (by decide) (by decide) (by decide)
  have f13 := f12.advance 13 1 (2^11) (2^129) (by decide) (by decide) (by decide)
  have f14 := f13.advance 14 1 (2^10) (2^130) (by decide) (by decide) (by decide)
  exact f14.finish (by decide +kernel) h ht hw

end ZeroSpacing


open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def mark : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p::l, c => 2*mark l c + if p ∣ c then 0 else 1

def silent (l : List ℕ) (r : ℕ) := ∀ q ∈ l, q ∣ r-1

def covered : List ℕ → ℕ → Prop
  | [], _ => False
  | p::l, r => covered l r ∨ (silent l r ∧ 1 < p ∧ p ∣ r)

theorem mark_lt (l : List ℕ) (c : ℕ) : mark l c < 2^l.length := by
  induction l with
  | nil => simp [mark]
  | cons p l ih =>
    rw [mark,List.length_cons,pow_succ]; split <;> omega

theorem silent.eq {l : List ℕ} {r c : ℕ} (h : silent l r) :
    mark l c = mark l (c+10*(r-1)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hd := dvd_mul_of_dvd_right (h p (by simp)) 10
    have hv := ih (fun q hq => h q (by simp [hq]))
    rw [mark,mark,hv]; simp only [← Nat.dvd_add_iff_left hd]

theorem covered.lt {l : List ℕ} {r c : ℕ} (h : covered l r)
    (hr : 0 < r) (hd : r ∣ c+10*(r-1)) (hp : r.Coprime 10) :
    mark l (c+10*(r-1)) < mark l c := by
  induction l with
  | nil => exact False.elim h
  | cons p l ih =>
    rw [covered] at h
    rw [mark,mark]
    rcases h with h|⟨hs,hp',hv⟩
    · specialize ih h
      split_ifs <;> omega
    · have hl := hv.trans hd
      have hn : ¬p ∣ c := by
        intro hpc
        have hh := dvd_add hpc (dvd_mul_of_dvd_right hv 10)
        rw [show c+10*r=c+10*(r-1)+10 by omega, ← Nat.dvd_add_iff_right hl] at hh
        have := Nat.eq_one_of_dvd_coprimes hp hv hh
        omega
      rw [hs.eq (c:=c), if_pos hl, if_neg hn]
      omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem digit_step {i : ℕ} (hi : b < i) (hi' : i < n) (l : List ℕ) :
    (covered l (g i) → mark l (C i) < mark l (C (i+1))) ∧
    (silent l (g i) → mark l (C i) = mark l (C (i+1))) := by
  have hs := h.advance hi hi'
  have hg := h.pos_g hi hi'
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hd : g i ∣ X i := Nat.gcd_dvd_right _ _
  have hv : g i ∣ C i := dvd_add hd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
  have he : C i = C (i+1)+10*(g i-1) := by unfold C X; omega
  rw [he] at hv ⊢
  exact ⟨fun hf => hf.lt hg hv (hx.of_dvd_left hd),fun hf => hf.eq.symm⟩

theorem through_marks {l : List ℕ} {j : ℕ}
    (hf : ∀ i ∈ events b n, covered l (g i) ∨ (i=j ∧ silent l (g i)))
    {t : ℕ} (ht : b < t) (ht' : t ≤ n) :
    K b t ≤ mark l (C t) + if j < t then 1 else 0 := by
  induction t, ht using Nat.le_induction with
  | base => simp [K]
  | succ i hi ih =>
    specialize ih (by omega)
    have hc := h.digit_step hi ht' l
    have hj := jmono hi
    have hg := h.pos_g hi ht'
    by_cases hgi : 1 < g i
    · rw [K,J.eq_2 i,if_pos hgi]
      unfold K at ih
      rcases hf i (mem_events.mpr ⟨⟨hi,ht'⟩,hgi⟩) with hv|⟨rfl,hv⟩
      · have := hc.1 hv; split_ifs at * <;> omega
      · rw [hc.2 hv] at ih
        split_ifs at * <;> omega
    · have hs : silent l (g i) := fun q _ => by rw [show g i=1 by omega]; simp
      rw [hc.2 hs] at ih
      rw [K,J.eq_2 i,if_neg hgi]
      unfold K at ih
      split_ifs at * <;> omega


theorem marks {l : List ℕ} (hf : ∀ i ∈ events b n, covered l (g i)) :
    K b n < 2^l.length := by
  have hs := h.through_marks (l:=l) (j:=n) (fun i hi => .inl (hf i hi)) h.lt le_rfl
  simpa using lt_of_le_of_lt (show K b n ≤ mark l (C n) by simpa using hs) (mark_lt l _)

theorem marks_last {l : List ℕ} {p : ℕ} (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hp : T b n < p) : K b n ≤ 2^l.length := by
  by_cases hu : ∀ i ∈ events b n, covered l (g i)
  · exact (h.marks hu).le
  push Not at hu
  obtain ⟨j,hj,hj'⟩ := hu
  have hv := hf j hj
  rw [covered] at hv
  have hh := (hv.resolve_left hj').2.2
  have ha : ∀ i ∈ events b n, covered l (g i) ∨ (i=j ∧ silent l (g i)) := by
    intro i hi
    have hs := hf i hi
    rw [covered] at hs
    rcases hs with hv|⟨ht,_,hd⟩
    · exact .inl hv
    right
    refine ⟨?_,ht⟩
    rw [mem_events] at hi hj
    unfold T at hp
    rcases lt_trichotomy i j with h1|h1|h1
    · have := spacing_dvd hd hh h1; omega
    · exact h1
    · have := spacing_dvd hh hd h1; omega
  have := h.through_marks ha h.lt le_rfl
  have := mark_lt l (C n)
  split_ifs at * <;> omega
end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
set_option exponentiation.threshold 1024

theorem times_le_pow {t : ℕ} (ht : 1 ≤ t) {a : ℕ} (ha : 2 ≤ a) : t*a ≤ a^t := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [pow_succ,Nat.succ_mul]
    calc
      _ ≤ t*a*2 := by have := Nat.mul_le_mul_right a ht; omega
      _ ≤ _ := Nat.mul_le_mul ih ha

theorem product_powers (a b c t : ℕ) (ht : 0 < t) :
    a*(b^t*c^t)^2 ≤ (a*(b*c)^2)^t := by
  rw [← Nat.mul_pow,← Nat.pow_mul,Nat.mul_comm t,Nat.pow_mul,Nat.mul_pow a]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow ht.ne' a)

namespace Cycle
variable {b n t : ℕ} (h : Cycle b n)
include h

theorem scale_reset (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n ≤ t*330) :
    X b < (2^308)^t := by
  by_contra! hu
  have hv : 12*K b n+31 ≤ (2^12)^t :=
    le_trans (by omega) (times_le_pow ht (show 2 ≤ 2^12 by decide))
  have hw : (2^140)^t*cost b n ≤ X b := by
    apply h.scale_cost hc
    calc
      _ ≤ 12*((2^140)^t*(2^12)^t)^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hv) _)
      _ ≤ _ := product_powers _ _ _ _ ht
      _ ≤ (2^308)^t := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := hu
  exact (not_lt_of_ge ((counts_le h.lt).1.trans hk)) (h.at_scale ht hw)

theorem scale_duration (hc : ¬(X n).Prime) (ht : 0 < t) (hk : K b n+1 ≤ t*512) :
    T b n < (2^320)^t := by
  have hr := h.scale_reset hc (t:=2*t) (by omega) (by omega)
  have hv : K b n+1 ≤ (2^9)^t := hk.trans (times_le_pow ht (by decide))
  have hb : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    exact (Nat.sqrt_le _).trans (by unfold X; omega)
  have ht' : T b n ≤ (K b n+1)*B b := h.time_bound hc
  by_contra! hu
  have hs : ((2^320)^t)^2 < ((2^320)^t)^2 := by
    calc
      _ ≤ ((2^9)^t*B b)^2 :=
        Nat.pow_le_pow_left (hu.trans (ht'.trans (Nat.mul_le_mul_right _ hv))) _
      _ = ((2^9)^t)^2*(B b)^2 := Nat.mul_pow _ _ _
      _ < ((2^9)^t)^2*(12*(2^308)^(2*t)) :=
        Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hb (Nat.mul_lt_mul_of_pos_left hr (by decide)))
          (by positivity)
      _ = 12*((2^9)^t*(2^308)^t)^2 := by rw [Nat.mul_comm 2 t,Nat.pow_mul,Nat.mul_pow]; ring
      _ ≤ _ := product_powers _ _ _ _ ht
      _ ≤ ((2^320)^2)^t := Nat.pow_le_pow_left (by decide) _
      _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
  exact lt_irrefl _ hs


theorem cover_small {p : ℕ} {l : List ℕ} (hc : ¬ (X n).Prime) (hk : 316 ≤ K b n)
    (hf : ∀ i ∈ events b n, covered (p::l) (g i))
    (hu : ∃ i ∈ events b n, p ∣ g i) :
    p < (2^320)^(2^(l.length-8)) := by
  have hmk := h.marks hf
  rw [List.length_cons,pow_succ] at hmk
  have hl : 8 ≤ l.length := by
    by_contra! hh
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show l.length ≤ 7 by omega)
    omega
  let t := 2^(l.length-8)
  have ht : 0 < t := by unfold t; positivity
  have he : 2^l.length = t * 256 := by
    unfold t
    rw [show (256:ℕ) = 2^8 by decide, ← pow_add,Nat.sub_add_cancel hl]
  have hd := h.scale_duration hc ht (by omega)
  by_cases hp : p ≤ T b n
  · exact hp.trans_lt hd
  have hsh := h.marks_last hf (lt_of_not_ge hp)
  have hs := h.scale_reset hc ht (by omega)
  obtain ⟨i,hi,hp⟩ := hu
  obtain ⟨⟨hi,hi'⟩,hg⟩ := mem_events.mp hi
  have hav := h.decrease (show b < b+1 by omega) hi hi'.le
  rw [reset h.pos h.start] at hav
  have hstep := h.advance hi hi'
  have := Nat.le_of_dvd (show 0 < g i by omega) hp
  exact (lt_of_le_of_lt (by omega : p ≤ X b) hs).trans_le (Nat.pow_le_pow_left (by decide) _)

end Cycle

def rapid : List ℕ → Prop
  | [] => True
  | p::l => 2*l.prod+1 ≤ p ∧ rapid l

theorem rapid_growth {l : List ℕ} (hl : rapid l) (hn : l ≠ []) :
    6^(2^(l.length-1)) ≤ 2*l.prod := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [rapid] at hl
    rw [List.length_cons,Nat.add_sub_cancel,List.prod_cons]
    by_cases he : l = []
    · subst l
      simp at hl ⊢
      omega
    have hh := ih hl.2 he
    have hp := hl.1
    have ht : 0 < l.length := List.length_pos_iff.mpr he
    rw [show 2^l.length=2^(l.length-1)*2 by rw [← pow_succ,Nat.sub_add_cancel ht],pow_mul]
    exact (Nat.pow_le_pow_left hh 2).trans (by nlinarith only [Nat.mul_le_mul_right l.prod hp,Nat.zero_le l.prod])

theorem rapid_large {p : ℕ} {l : List ℕ} (hl : rapid (p::l)) (hh : 8 ≤ l.length) :
    (2^320)^(2^(l.length-8)) ≤ p := by
  rw [rapid] at hl
  have he : l ≠ [] := by intro h; simp [h] at hh
  have hv := rapid_growth hl.2 he
  rw [show l.length-1 = 7+(l.length-8) by omega,pow_add,pow_mul] at hv
  exact (Nat.pow_le_pow_left (by decide : 2^320 ≤ 6^(2^7)) _).trans (hv.trans (by omega))


theorem Cycle.rapid_prime {b n : ℕ} (h : Cycle b n) (hk : 316 ≤ K b n) {l : List ℕ}
    (hl : rapid l) (hf : ∀ i ∈ events b n, covered l (g i)) : (X n).Prime := by
  by_contra hc
  induction l with
  | nil =>
    have := h.marks hf
    simp at this
    omega
  | cons p l ih =>
    by_cases hu : ∃ i ∈ events b n, p ∣ g i
    · have hh : 8 ≤ l.length := by
        have hmk := h.marks hf
        rw [List.length_cons,pow_succ] at hmk
        by_contra! hh
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show l.length ≤ 7 by omega)
        omega
      exact not_lt_of_ge (rapid_large hl hh) (h.cover_small hc hk hf hu)
    apply ih (show rapid l from (show _ ∧ rapid l from hl).2)
    intro i hi
    have hv := hf i hi
    rw [covered] at hv
    exact hv.resolve_right fun hx => hu ⟨i,hi,hx.2.2⟩

end ZeroSpacing


open OMA.S_oeis_a261310
namespace ZeroSpacing

def fits (r : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, s::l => d % (Nat.gcd r s) == 0 && fits r (d+(s-1)) l

def prune (alphabet : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | k+1, l => alphabet.all (fun r => !(fits r (r-1) l) || prune alphabet k (r::l))

namespace Word
variable {c r d k : ℕ} {l : List ℕ}

theorem fits_of_dvd (h : Word (c+10*d) l) (hc : 10 ≤ c)
    (hd : r ∣ c-10) (hp : r.Coprime 10) : fits r d l = true := by
  induction l generalizing d with
  | nil => rfl
  | cons s l ih =>
    cases h with
    | link hs hc' hd' hp' ht =>
      have h1 := Nat.gcd_dvd_left r s
      have h2 := Nat.gcd_dvd_right r s
      have hm := Nat.dvd_sub (h2.trans hd') (h1.trans hd)
      rw [show c+10*d-10-(c-10) = 10*d by omega] at hm
      have hv := (hp.of_dvd_left h1).dvd_of_dvd_mul_left hm
      rw [Nat.add_assoc,← Nat.mul_add] at ht
      simp only [fits,Bool.and_eq_true,beq_iff_eq]
      exact ⟨Nat.mod_eq_zero_of_dvd hv,ih ht⟩

theorem passes {a : List ℕ} (h : Word c l) (hl : ∀ r ∈ l, r ∈ a)
    {u w : List ℕ} (he : l = u++w) :
    prune a u.length w = false := by
  subst l
  induction u using List.reverseRecOn generalizing w with
  | nil => rfl
  | append_singleton u r ih =>
    rw [List.append_assoc,List.singleton_append] at h hl
    have ht := (Word.split h).2
    have hr : r ∈ a := hl r (by simp)
    have hh := ih h hl
    cases ht with
    | link _ hc hd hp ht =>
      have hf := ht.fits_of_dvd hc hd hp
      rw [List.length_append,List.length_singleton,prune]
      apply Bool.eq_false_iff.mpr
      intro ht'
      have := List.all_eq_true.mp ht' r hr
      simp [hf,hh] at this


theorem pruned {a : List ℕ} (h : Word c l) (hl : ∀ r ∈ l, r ∈ a) (he : prune a k [] = true) :
    l.length < k := by
  by_contra! hn
  have hv := (h.cut k).1
  have hh := hv.passes (fun r hr => hl r (List.mem_of_mem_take hr))
    (u:=l.take k) (w:=[]) (by simp)
  rw [List.length_take, min_eq_left hn,he] at hh
  contradiction

end Word
def choices : List ℕ := ([1,3,9,27,81,243] : List ℕ).flatMap fun x =>
    ([1,7,49] : List ℕ).flatMap fun y => ([1,11,121] : List ℕ).map fun z => x*y*z
def alpha := choices.filter fun r => 1 < r

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
theorem short_alpha : prune alpha 8 [] = true := by decide +kernel


theorem in_alpha {r : ℕ} (hr : 1 < r) (hd : r ∣ 1440747) : r ∈ alpha := by
  obtain ⟨x,y,hx,hy,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show r ∣ 3^5*7^2*11^2 from hd)
  obtain ⟨z,w,hz,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hz
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hw
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hy
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨3^i,?_, List.mem_flatMap.mpr
    ⟨7^j,?_,List.mem_map.mpr ⟨11^k,?_,rfl⟩⟩⟩, by simp [hr]⟩
  · interval_cases i <;> decide
  · interval_cases j <;> decide
  · interval_cases k <;> decide

theorem Word.short_smooth {l : List ℕ} {c : ℕ} (h : Word c l)
    (hd : ∀ r ∈ l, 1 < r ∧ r ∣ 1440747) : l.length < 8 :=
  h.pruned (fun r hr => in_alpha (hd r hr).1 (hd r hr).2) short_alpha

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def few (r : ℕ) := ∀ p, Nat.Prime p → p ∣ r → p = 3 ∨ p = 7 ∨ p = 11

theorem few.decomp {r : ℕ} (hf : few r) (hd : ¬ r ∣ 1440747) :
    729 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r := by
  by_contra! hu
  apply hd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hz : k = 0
  · simp [hz]
  have h1 := hf p hp (dvd_trans (dvd_pow_self _ hz) hk)
  rcases h1 with rfl|rfl|rfl
  · have : k ≤ 5 := by
      by_contra! h
      exact hu.1 ((pow_dvd_pow 3 (show 6 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 3 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.1 ((pow_dvd_pow 7 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 7 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2 ((pow_dvd_pow 11 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 11 this).trans (by decide)

theorem few.small {r : ℕ} (hf : few r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 11 ∧ q ∣ r := by
  have hp := Nat.minFac_prime hr.ne'
  have hv := Nat.minFac_dvd r
  exact ⟨_,hp.one_lt,by have := hf _ hp hv; omega,hv⟩

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem word_between {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n) :
    ∃ l, Word (C t) l ∧ l.length = J t - J u ∧
      ∀ r ∈ l, ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ r = g i := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨[],.nil _, by simp,by simp⟩
  | succ t ht ih =>
    obtain ⟨l,hw,hl,he⟩ := ih (by omega)
    have hs := h.advance (hu.trans_le ht) hi
    have hg := h.pos_g (hu.trans_le ht) hi
    have hj := jmono ht
    by_cases he' : 1 < g t
    · have hx : (X t).Coprime 10 := by
        rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
      have hd : g t ∣ X t := Nat.gcd_dvd_right _ _
      have hv : g t ∣ a (t+1) :=
        (Nat.dvd_add_iff_left (dvd_refl (g t))).mpr
          (hs.symm ▸ (Nat.gcd_dvd_left (a t) (X t) : g t ∣ a t))
      refine ⟨g t::l,Word.link he' (by unfold C X; omega) ?_ (hx.of_dvd_left hd) ?_,?_,?_⟩
      · rw [show C (t+1)-10=X t+10*a (t+1) by unfold C X; omega]
        exact dvd_add hd (dvd_mul_of_dvd_right hv _)
      · rwa [show C (t+1)+10*(g t-1)=C t by unfold C X; omega]
      · rw [List.length_cons,hl,J.eq_2 t,if_pos he']; omega
      · intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · exact ⟨t,ht,by omega,he',rfl⟩
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩
    · refine ⟨l,?_,?_,?_⟩
      · rwa [show C (t+1)=C t by unfold C X; omega]
      · rw [hl,J.eq_2 t,if_neg he',add_zero]
      · intro r hr
        obtain ⟨i,h1,h2,h3,h4⟩ := he r hr
        exact ⟨i,h1,by omega,h3,h4⟩

theorem interval_short {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → g i ∣ 1440747) : J t < J u + 8 := by
  obtain ⟨l,hw,hl,he⟩ := h.word_between hu ht hi
  have hv := hw.short_smooth (by
    intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := he r hr
    exact ⟨h3,hf i h1 h2 h3⟩)
  omega


theorem elapsed {i j d : ℕ} (hi : b < i) (hij : i ≤ j) (hj : j < n)
    (hgi : 1 < g i) (hgj : 1 < g j)
    (hf : ∀ t, i < t → t ≤ j → 1 < g t → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g t) :
    j + J i*d ≤ i + J j*d := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases hij.eq_or_lt with he|he
    · subst j; exact le_rfl
    obtain ⟨u,hu,huj,hju,_,hh,hq⟩ := h.previous (hi.trans he) hj.le
    have hui : i < u := by
      by_contra! hle
      have hv := jmono hle
      have hw := jmono (show i+1 ≤ j from he)
      rw [J.eq_2 i,if_pos hgi] at hw
      omega
    obtain ⟨p,hp,hpd,hpg⟩ := hf j he le_rfl hgj
    have hs := hq p hp (hpg.trans (dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)))
    rcases hh with hh|⟨v,hv,hgv,rfl⟩
    · omega
    have hh := ih v huj (by omega) (by omega) hgv
      (fun t ht ht' => hf t ht (by omega))
    rw [J.eq_2 v,if_pos hgv] at hju
    rw [← hju,Nat.add_mul,one_mul]
    omega

theorem first_out {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 8 ≤ J t) :
    ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ ¬ g i ∣ 1440747 ∧ J i < J u + 8 := by
  classical
  have hex : ∃ i, u ≤ i ∧ i < t ∧ 1 < g i ∧ ¬ g i ∣ 1440747 := by
    by_contra! hh
    exact (not_lt_of_ge hk) (h.interval_short hu ht hi hh)
  obtain ⟨h1,h2,h3,h4⟩ := Nat.find_spec hex
  refine ⟨_,h1,h2,h3,h4,h.interval_short hu h1 (h2.le.trans hi) ?_⟩
  intro i h5 h6 h7
  by_contra hv
  exact Nat.find_min hex h6 ⟨h5,h6.trans h2,h7,hv⟩


omit h in
theorem too_close {a b c d r s t u : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h4 : d < a+343) (hr : r ∣ g a) (hs : s ∣ g b) (ht : t ∣ g c) (hu : u ∣ g d)
    (hr' : r=729 ∨ r=343 ∨ r=1331) (hs' : s=729 ∨ s=343 ∨ s=1331)
    (ht' : t=729 ∨ t=343 ∨ t=1331) (hu' : u=729 ∨ u=343 ∨ u=1331) : False := by
  have neq {i j p q : ℕ} (hi : a ≤ i) (hj : j ≤ d) (hij : i < j)
      (hp : p ∣ g i) (hq : q ∣ g j) (hlo : 343 ≤ p) : p ≠ q := by
    rintro rfl
    have := spacing_dvd hp hq hij
    omega
  have h1' := neq le_rfl (by omega) h1 hr hs (by omega)
  have h2' := neq le_rfl (by omega) (h1.trans h2) hr ht (by omega)
  have h3' := neq le_rfl le_rfl (h1.trans (h2.trans h3)) hr hu (by omega)
  have h4' := neq (by omega) (by omega) h2 hs ht (by omega)
  have h5' := neq (by omega) le_rfl (h2.trans h3) hs hu (by omega)
  have h6' := neq (by omega) le_rfl h3 ht hu (by omega)
  grind

theorem short_few {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hf : ∀ i, u ≤ i → i < t → 1 < g i → few (g i)) : J t < J u + 32 := by
  by_contra! hk
  have aux {i : ℕ} (hui : u ≤ i) (hit : i ≤ t) (hki : J i+8 ≤ J t) :
      ∃ j r, i ≤ j ∧ j < t ∧ 1 < g j ∧ J j < J i + 8 ∧ r ∣ g j ∧
        (r=729 ∨ r=343 ∨ r=1331) := by
    obtain ⟨j,h1,h2,h3,h4,h5⟩ := h.first_out (hu.trans_le hui) hit hi hki
    have hv := (hf j (hui.trans h1) h2 h3).decomp h4
    rcases hv with hv|hv|hv
    · exact ⟨j,729,h1,h2,h3,h5,hv,by simp⟩
    · exact ⟨j,343,h1,h2,h3,h5,hv,by simp⟩
    · exact ⟨j,1331,h1,h2,h3,h5,hv,by simp⟩
  obtain ⟨i,r,h1,h2,h3,h4,h5,h6⟩ := aux le_rfl ht (by omega)
  have h7 : J i.succ = J i+1 := by rw [J.eq_2 i,if_pos h3]
  obtain ⟨j,s,g1,g2,g3,g4,g5,g6⟩ := aux (by omega) h2 (by omega)
  have g7 : J j.succ = J j+1 := by rw [J.eq_2 j,if_pos g3]
  obtain ⟨k,v,f1,f2,f3,f4,f5,f6⟩ := aux (by omega) g2 (by omega)
  have f7 : J k.succ = J k+1 := by rw [J.eq_2 k,if_pos f3]
  obtain ⟨l,w,e1,e2,e3,e4,e5,e6⟩ := aux (by omega) f2 (by omega)
  have hh := h.elapsed (d:=11) (hu.trans_le h1) (show i ≤ l by omega)
    (by omega) h3 e3 (fun z hzi hzl hz => (hf z (by omega) (by omega) hz).small hz)
  exact too_close g1 f1 e1 (by omega) h5 g5 f5 e5 h6 g6 f6 e6


theorem has_prime {u t : ℕ} (hu : b < u) (ht : u ≤ t) (hi : t ≤ n)
    (hk : J u + 32 ≤ J t) :
    ∃ i p, u ≤ i ∧ i < t ∧ 1 < g i ∧ 13 ≤ p ∧ Nat.Prime p ∧ p ∣ g i := by
  have hv := mt (h.short_few hu ht hi) (not_lt_of_ge hk)
  unfold few at hv
  push Not at hv
  obtain ⟨i,h1,h2,h3,p,h4,h5,h6,h7,h8⟩ := hv
  refine ⟨i,p,h1,h2,h3,?_,h4,h5⟩
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hp := hx.of_dvd_left (h5.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _))
  by_contra! hh
  interval_cases p <;> contradiction

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing


def bases (b n : ℕ) : Finset ℕ :=
  (events b n).biUnion fun i => (g i).primeFactors

def periodMass (S : Finset ℕ) (d : ℕ → ℕ) : ℕ :=
  ∏ p ∈ S, p^(Nat.log p (d p))

def singled (b n : ℕ) (d : ℕ → ℕ) : Finset ℕ :=
  (bases b n).biUnion fun p => (events b n).filter fun i => p^(Nat.log p (d p)+1) ∣ g i

def spans (b n : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ p ∈ bases b n, ∀ i ∈ events b n, ∀ j ∈ events b n,
    p ∣ g i → p ∣ g j → j ≤ i + d p

variable {b n : ℕ} {d : ℕ → ℕ}

theorem bases_prime {p : ℕ} (hp : p ∈ bases b n) : p.Prime ∧ p.Coprime 10 := by
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp h
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  exact ⟨h1,hx.of_dvd_left (h2.trans (Nat.gcd_dvd_right _ _))⟩

theorem period_pos : 0 < periodMass (bases b n) d :=
  prod_pos fun _ hp => pow_pos (bases_prime hp).1.pos _

theorem period_coprime : (periodMass (bases b n) d).Coprime 10 :=
  Nat.Coprime.prod_left fun _ hp => (bases_prime hp).2.pow_left _

theorem singled_card (hs : spans b n d) : (singled b n d).card ≤ (bases b n).card := by
  apply card_biUnion_le.trans
  have h1 (p) (hp : p ∈ bases b n) :
      ((events b n).filter fun i => p^(Nat.log p (d p)+1) ∣ g i).card ≤ 1 := by
    let q := p^(Nat.log p (d p)+1)
    have hq : d p < q := Nat.lt_pow_succ_log_self (bases_prime hp).1.one_lt _
    have hv : p ∣ q := dvd_pow_self _ (by omega)
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hpi⟩ := mem_filter.mp hi
    obtain ⟨hj,hpj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with ha|ha|ha
    · have hle := hs p hp i hi j hj (hv.trans hpi) (hv.trans hpj)
      have ht : i+q ≤ j := spacing_dvd hpi hpj ha
      omega
    · exact ha
    · have hle := hs p hp j hj i hi (hv.trans hpj) (hv.trans hpi)
      have ht : j+q ≤ i := spacing_dvd hpj hpi ha
      omega
  simpa using sum_le_sum h1

theorem retained_dvd {i : ℕ} (hi : i ∈ events b n) (hh : i ∉ singled b n d) :
    g i ∣ periodMass (bases b n) d := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases he : k=0
  · simp [he]
  have hu : p ∈ bases b n := mem_biUnion.mpr ⟨i,hi,
    Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self _ he).trans hk,by have := (mem_events.mp hi).2; omega⟩⟩
  have hv : k ≤ Nat.log p (d p) := by
    by_contra! h
    exact hh (mem_biUnion.mpr ⟨p,hu,mem_filter.mpr ⟨hi,(pow_dvd_pow p h).trans hk⟩⟩)
  exact (pow_dvd_pow p hv).trans (dvd_prod_of_mem (fun p => p^(Nat.log p (d p))) hu)


namespace Cycle
variable (h : Cycle b n)
include h

theorem support_mass (hc : ¬(X n).Prime) :
    X b ≤ 2^(singled b n d).card *
      (10+22*B b+18*((singled b n d).card+1)*periodMass (bases b n) d) := by
  apply h.robust_multiple hc _ period_pos period_coprime
  intro i hi hi' he
  by_cases hg : 1 < g i
  · exact retained_dvd (mem_events.mpr ⟨⟨hi,hi'⟩,hg⟩) he
  rw [show g i = 1 by have := h.pos_g hi hi'; omega]
  exact one_dvd _

theorem support_product (hc : ¬(X n).Prime) (hs : spans b n d) {D s : ℕ} (hD : 1 ≤ D)
    (hd : ∀ p ∈ bases b n, d p ≤ D) (hs' : (bases b n).card ≤ s) :
    X b ≤ 2^s*(10+22*B b+18*(s+1)*D^s) := by
  have hv := (singled_card hs).trans hs'
  have hm : periodMass (bases b n) d ≤ D^s := by
    calc
      _ ≤ ∏ _p ∈ bases b n, D := prod_le_prod' fun p hp =>
        (Nat.pow_le_pow_right (bases_prime hp).1.pos
          (Nat.log_mono_right (b:=p) (hd p hp))).trans
            (Nat.pow_log_le_self p (by omega : D ≠ 0))
      _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hD hs'
  exact (h.support_mass (d:=d) hc).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hv)
      (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hm) _))

theorem time_spans {r : ℕ}
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ g i) :
    spans b n (fun _ => 1+K b n*r) := by
  intro p _ i hi j hj _ _
  dsimp only
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp hi
  obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp hj
  by_cases hl : i ≤ j
  · have hv := h.elapsed (d:=r) h1 hl h5 h3 h6
      (fun t ht ht' hg => hr t (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩))
    have hh : J j ≤ K b n+J i := by
      have := jmono (show b+1 ≤ i from h1)
      have := jmono h5.le
      unfold K
      omega
    have := Nat.mul_le_mul_right r hh
    rw [Nat.add_mul] at this
    omega
  · omega

theorem support_size (hc : ¬(X n).Prime) {r s : ℕ} (hs : (bases b n).card ≤ s)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ g i) :
    X b ≤ 2^s*(10+22*B b+18*(s+1)*(1+K b n*r)^s) :=
  h.support_product hc (h.time_spans hr) (by omega) (fun _ _ => le_rfl) hs


theorem support_alt (hc : ¬(X n).Prime) {r s : ℕ} (hs : (bases b n).card ≤ s)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ r ∧ q ∣ g i) :
    X b ≤ 23232*4^s ∨ X b ≤ 2^(s+1)*(10+18*(s+1)*(1+K b n*r)^s) := by
  have h0 := h.support_size hc hs hr
  by_cases he : X b ≤ 2^(s+1)*(10+18*(s+1)*(1+K b n*r)^s)
  · exact .inr he
  left
  rw [pow_succ, mul_right_comm] at he
  rw [add_right_comm,mul_add (2^s),← mul_assoc _ 22] at h0
  have hm : X b ≤ 44*2^s*B b := by
    linarith only [he,h0]
  have hb : B b * B b ≤ 12*X b := (Nat.sqrt_le _).trans
    (by have := h.pos; unfold X; omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X b by unfold X; omega)
  calc
    _ ≤ (44*2^s*B b)*(44*2^s*B b) := Nat.mul_le_mul hm hm
    _ = (44*2^s)^2*(B b*B b) := by ring
    _ ≤ (44*2^s)^2*(12*X b) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [mul_pow,← pow_mul,mul_comm s 2,pow_mul]; norm_num; ring

theorem eight_bases (hc : ¬(X n).Prime) (hb : N₁ ≤ b) (hk : K b n ≤ 10^6)
    (hr : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ 100 ∧ q ∣ g i) :
    8 ≤ (bases b n).card := by
  by_contra! hv
  have hl : X N₁ ≤ X b := by unfold X; omega
  rcases h.support_alt hc (show (bases b n).card ≤ 7 by omega) hr with h1 | h1
  · exact not_le_of_gt (by decide +kernel : 23232*4^7 < X N₁) (hl.trans h1)
  have h2 : X N₁ ≤ 2^(7+1)*(10+18*(7+1)*(1+10^6*100)^7) := (hl.trans h1).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)) _))
  exact (by decide +kernel : ¬ (X N₁ ≤ 2^(7+1)*(10+18*(7+1)*(1+10^6*100)^7))) h2

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def bucket (E : Finset ℕ) (u v : ℕ) := (Ico u v).filter (· ∈ E)
def expense (E : Finset ℕ) (b n : ℕ) := 20+11*(n-(b+1))+kept E b n
def selected (E : Finset ℕ) (b Q x i : ℕ) := i ∈ E ∧ X b ≤ Q^x * g i

theorem mem_bucket {E : Finset ℕ} {i u v : ℕ} :
    i ∈ bucket E u v ↔ (u ≤ i ∧ i < v) ∧ i ∈ E := by simp [bucket]

theorem mono_ignored (E : Finset ℕ) : Monotone (ignored E) := by
  intro u v hu
  apply card_le_card; intro i hi; exact mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2).trans_le hu⟩

theorem mono_kept (E : Finset ℕ) (b : ℕ) : Monotone (kept E b) := by
  intro u v huv
  exact sum_le_sum_of_subset (Ico_subset_Ico_right huv)

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem bucket_grow (E : Finset ℕ) {u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n) :
    H v + kept E b u ≤ H u+11*(v-u)+kept E b v+∑ i ∈ bucket E u v, g i := by
  induction v, huv using Nat.le_induction with
  | base => simp [bucket]
  | succ v huv ih =>
    specialize ih (by omega)
    have hs := (h.hstep (hu.trans_le huv) hv).1
    rw [next_kept E (hu.trans_le huv)]
    by_cases he : v ∈ E
    · have hp : bucket E u (v+1) = insert v (bucket E u v) := by
        ext i
        rw [mem_bucket,mem_insert,mem_bucket]
        by_cases hv : i=v
        · subst i; simp [he,huv]
        · simp [hv,show i < v+1 ↔ i < v by omega]
      rw [hp,sum_insert (by simp [bucket]),if_neg (by simp [he])]
      omega
    · have hp : bucket E u (v+1) = bucket E u v := by
        ext i
        rw [mem_bucket,mem_bucket]
        by_cases hv : i=v
        · subst i; simp [he]
        · simp [show i < v+1 ↔ i < v by omega]
      rw [hp]
      by_cases hg : 1 < g v
      · rw [if_pos ⟨hg,he⟩]; omega
      · rw [if_neg (fun hh => hg hh.1)]; omega

theorem bucket_total (E : Finset ℕ) :
    X b ≤ expense E b n + ∑ i ∈ bucket E (b+1) n, g i := by
  have hs := h.bucket_grow E (u:=b+1) (by omega) h.lt le_rfl
  have h0 : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have hn : X b ≤ H n := by have := h.lt; rw [H, h.stop]; unfold X; omega
  unfold expense
  omega


theorem bucket_inside {E : Finset ℕ} {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 65536 ≤ Q) (hc : Q^N * expense E b n ≤ X b)
    (hx : selected E b Q x i) (hy : selected E b Q y j) (hxy : x+y+1 ≤ N) :
    1024 * X b < Q^(x+y+1) * ∑ w ∈ bucket E (i+1) j, g w := by
  let D := H j - (H i + g i)
  have hp : 0 < X b := by unfold X; omega
  have hm : X b ≤ 12 * Q^(x+y) * D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ Q^x * g i * (Q^y * g j) := Nat.mul_le_mul hx.2 hy.2
      _ = Q^(x+y) * (g i * g j) := by rw [pow_add]; ring
      _ ≤ Q^(x+y) * (12*X b * D) :=
        Nat.mul_le_mul_left _ ((h.separation lo ij hi).trans
          (Nat.mul_le_mul_right _ (h.size lo (ij.trans hi).le).2))
      _ = X b * (12 * Q^(x+y) * D) := by ring
  have hh := h.bucket_grow E (u := i+1) (v := j) (by omega) ij hi.le
  have hh' := mono_kept E b hi.le
  have hj := (h.hstep lo (ij.trans hi)).1
  let S := ∑ w ∈ bucket E (i+1) j, g w
  have hd : D ≤ expense E b n + S := by unfold D S expense; omega
  have hw := (Nat.mul_le_mul_right (expense E b n)
    (Nat.pow_le_pow_right (show 0 < Q by omega) hxy)).trans hc
  have h1 : Q*X b ≤ 12*(Q^(x+y+1)*(expense E b n+S)) := by
    calc
      _ ≤ Q*(12*Q^(x+y)*D) := Nat.mul_le_mul_left Q hm
      _ = 12*(Q^(x+y+1)*D) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_add] at h1
  have := Nat.mul_le_mul_right (X b) hq
  change 1024 * X b < Q^(x+y+1) * S
  omega


variable {E : Finset ℕ}
set_option maxHeartbeats 800000 in
theorem bucket_divide {Q N : ℕ} (hq : 65536 ≤ Q) (hc : Q^N*expense E b n ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : selected E b Q x i) (hy : selected E b Q y j) :
    ignored E i + ((triangle M N x y).card+1) ≤ ignored E j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · have hm := h.bucket_inside lo ij hi hq hc hx hy hxy
      rcases band (show 16 ≤ Q by omega) g (bucket E (i+1) j) hm with ⟨u,hu,hg⟩ | ⟨t,_,ht⟩
      · obtain ⟨⟨hil,huj⟩,hbu⟩ := mem_bucket.mp hu
        have hhu : selected E b Q (x+y+1) u := ⟨hbu,hg⟩
        have hl := ih (u-i) (by omega) lo hil (huj.trans hi) hx hhu rfl
        have hr := ih (j-u) (by omega) (by omega) huj hi hhu hy rfl
        have := tri_size M N x y
        omega
      · let z := x+y+1+t
        let R := (triangle M N z z).card+1
        let S := level Q (X b) z g (bucket E (i+1) j)
        have members (u : ℕ) (hu : u ∈ S) : i < u ∧ u < j ∧ selected E b Q z u := by
          obtain ⟨hp,hg⟩ := mem_filter.mp hu
          obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
          exact ⟨h1,h2,h3,hg⟩
        have hgap : ∀ u ∈ S, ∀ v ∈ S, u < v → ignored E u+R ≤ ignored E v := by
          intro u hu v hv huv
          obtain ⟨h1,h2,h3⟩ := members u hu
          obtain ⟨h4,h5,h6⟩ := members v hv
          exact ih (v-u) (by omega) (lo.trans h1) huv (h5.trans hi) h3 h6 rfl
        obtain ⟨u,hu,v,hv,huv,hd⟩ := spread (ignored E) ht hgap
        obtain ⟨h1,h2,h3⟩ := members u hu
        obtain ⟨h4,h5,h6⟩ := members v hv
        have hl := ih (u-i) (by omega) lo h1 (h2.trans hi) hx h3 rfl
        have hr := ih (j-v) (by omega) (lo.trans h4) h5 hi h6 hy rfl
        have := pivot_budget M N x y t
        unfold R at hd
        unfold z at hd hl hr
        omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := mono_ignored E (show i+1 ≤ j from ij)
      rw [next_ignored, if_pos hx.1] at hh
      omega


theorem bucket_half {i : ℕ} (hi : i ∈ bucket E (b+1) n) : 2*g i ≤ X b + expense E b n := by
  obtain ⟨⟨hbi,hin⟩,_⟩ := mem_bucket.mp hi
  have hs := (h.size hbi hin.le).1
  have ha := Nat.gcd_le_left (X i) (Nat.pos_of_ne_zero (h.mid i hbi hin))
  change g i ≤ a i at ha
  have hd : g i ∣ X i - g i := Nat.dvd_sub (Nat.gcd_dvd_right _ _) (dvd_refl _)
  have := Nat.le_of_dvd (by omega : 0 < X i-g i) hd
  unfold X expense at *
  omega

theorem bucket_top {Q M : ℕ} (hq : 65536 ≤ Q) (hc : Q^(5*M)*expense E b n ≤ X b)
    (hm : 0 < M) :
    ∃ t, (if t = 0 then 1 else 64*8^t) <
      (level Q (X b) (1+t) g (bucket E (b+1) n)).card := by
  let S := bucket E (b+1) n
  have hp : 0 < X b := by unfold X; omega
  have hu : 65536*expense E b n ≤ X b := (Nat.mul_le_mul_right _
    (hq.trans (by simpa using (Nat.pow_le_pow_right (by omega : 0 < Q)
      (by omega : 1 ≤ 5*M))))).trans hc
  have hall : X b ≤ expense E b n + ∑ i ∈ S, g i := h.bucket_total E
  have h0 : 1024*X b < Q^1 * ∑ i ∈ S, g i := by
    rw [pow_one]
    have := Nat.mul_le_mul_right (∑ i ∈ S, g i) hq
    omega
  rcases band (show 16 ≤ Q by omega) g S h0 with ⟨i,hi,hgi⟩ | ⟨t,ht,hc'⟩
  · have hbucket_half := h.bucket_half hi
    have he := add_sum_erase S g hi
    have h1 : 1024*X b < Q^1 * ∑ j ∈ S.erase i, g j := by
      rw [pow_one]
      have := Nat.mul_le_mul_right (∑ j ∈ S.erase i, g j) hq
      omega
    rcases band (show 16 ≤ Q by omega) g (S.erase i) h1 with ⟨j,hj,hgj⟩ | ⟨t,ht,hc'⟩
    · refine ⟨0, ?_⟩
      rw [if_pos rfl, Nat.add_zero]
      exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨mem_of_mem_erase hj,hgj⟩,i,
        mem_filter.mpr ⟨hi,hgi⟩,(mem_erase.mp hj).1⟩
    · refine ⟨t,?_⟩
      rw [if_neg ht.ne']
      exact hc'.trans_le (card_le_card (filter_subset_filter _ (erase_subset _ _)))
  · exact ⟨t, by rw [if_neg ht.ne']; exact hc'⟩


theorem bucket_quadratic {Q M : ℕ} (hq : 65536 ≤ Q)
    (hc : Q^(5*M)*expense E b n ≤ X b) :
    M^2 ≤ 4*E.card := by
  by_cases hm : M = 0
  · simp [hm]
  obtain ⟨t,ht⟩ := h.bucket_top hq hc (Nat.pos_of_ne_zero hm)
  let S := level Q (X b) (1+t) g (bucket E (b+1) n)
  let R := (triangle M (5*M) (1+t) (1+t)).card+1
  have members (i : ℕ) (hi : i ∈ S) : b < i ∧ i < n ∧ selected E b Q (1+t) i := by
    obtain ⟨hp,hg⟩ := mem_filter.mp hi
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_bucket.mp hp
    exact ⟨h1,h2,h3,hg⟩
  have gap : ∀ i ∈ S, ∀ j ∈ S, i < j → ignored E i+R ≤ ignored E j := by
    intro i hi j hj hij
    exact h.bucket_divide hq hc M (members i hi).1 hij (members j hj).2.1
      (members i hi).2.2 (members j hj).2.2
  obtain ⟨i,hi,j,hj,_,hd⟩ := spread (ignored E) ht gap
  have := mono_ignored E (show b+1 ≤ i from (members i hi).1)
  have := mono_ignored E (members j hj).2.1.le
  have he := many_fit M t
  unfold R at hd
  have hv : ignored E n ≤ E.card := card_filter_le _ _
  omega





theorem duration_at (E : Finset ℕ) {t q : ℕ} (ht : b < t) (hi : t ≤ n)
    (hq : 1 < q) (hd : q ∣ C t) :
    t-(b+1)+1 ≤ ignored E t*B b + kept E b t+q := by
  induction t using Nat.strong_induction_on generalizing q with
  | h t ih =>
    obtain ⟨u,hu,hut,_,_,hh,hv⟩ := h.previous ht hi
    specialize hv q hq hd
    rcases hh with rfl|⟨i,h1,h2,rfl⟩
    · omega
    have hk := mono_kept E b hut
    have he := Nat.mul_le_mul_right (B b) (mono_ignored E hut)
    rw [next_ignored] at he
    rw [next_kept E h1] at hk
    by_cases hmem : i ∈ E
    · have hpt : 1 < C i := by unfold C X; omega
      have hq' := (Nat.minFac_prime hpt.ne').one_lt
      have hc := h.jump_comp h1 (lt_of_lt_of_le hut hi) h2
      have hsq : (C i).minFac ≤ B b :=
        (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc)).trans
          (Nat.sqrt_le_sqrt (h.candidate_cap h1 (by omega)))
      specialize ih i hut h1 (by omega) hq' (Nat.minFac_dvd _)
      rw [if_pos hmem,Nat.add_mul,one_mul] at he
      omega
    · have hv : g i ∣ C i := dvd_add (Nat.gcd_dvd_right _ _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      specialize ih i hut h1 (by omega) h2 hv
      rw [if_pos ⟨h2,hmem⟩] at hk
      rw [if_neg hmem,Nat.add_zero] at he
      omega

theorem drop_time (hc : ¬(X n).Prime) (E : Finset ℕ) :
    T b n + 1 ≤ (E.card+1)*B b + kept E b n := by
  have hx : 1 < X n := by unfold X; omega
  have hm := (Nat.minFac_prime hx.ne').one_lt
  have hsq : (X n).minFac ≤ B b := by
    apply (Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hc)).trans
    have hh := h.candidate_cap h.lt le_rfl
    rw [C,h.stop,mul_zero,add_zero] at hh
    exact Nat.sqrt_le_sqrt hh
  have hf := h.duration_at E h.lt le_rfl hm
    (by rw [C,h.stop,mul_zero,add_zero]; exact Nat.minFac_dvd _)
  have he := Nat.mul_le_mul_right (B b) (show ignored E n ≤ E.card from card_filter_le _ _)
  rw [Nat.add_mul,one_mul,T]
  omega

theorem drop_bound (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*expense E b n := by
  by_contra! hh
  rw [show 10*(E.card.sqrt+1)=5*(2*(E.card.sqrt+1)) by omega] at hh
  have hv := h.bucket_quadratic (le_refl 65536) hh
  have := Nat.lt_succ_sqrt E.card
  nlinarith

theorem drop_necessary (hc : ¬(X n).Prime) (E : Finset ℕ) :
    X b < 65536^(10*(E.card.sqrt+1))*((11*E.card+31)*B b+12*kept E b n) := by
  apply (h.drop_bound E).trans_le
  apply Nat.mul_le_mul_left
  have hv := h.drop_time hc E
  have hb : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  unfold expense
  unfold T at hv
  nlinarith only [hv,hb]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def thin (b n w : ℕ) : Prop :=
  ∀ S : Finset ℕ, S ⊆ sizes b n →
    (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) → S.card ≤ w

theorem card_events {b t : ℕ} (ht : b < t) : (events b t).card = K b t := by
  induction t,ht using Nat.le_induction with
  | base => simp [events,K]
  | succ t ht ih =>
    have hj := jmono (show b+1 ≤ t from ht)
    by_cases hg : 1 < g t
    · have he : events b (t+1) = insert t (events b t) := by
        ext i
        rw [mem_events,mem_insert,mem_events]
        by_cases h : i = t
        · subst i; simp [show b < t from ht,hg]
        · simp [h,show i < t+1 ↔ i < t by omega]
      rw [he,card_insert_of_notMem (by simp [mem_events]),ih,K,K,J.eq_2 t,if_pos hg]
      omega
    · have he : events b (t+1) = events b t := by
        ext i
        rw [mem_events,mem_events]
        by_cases h : i = t
        · subst i; simp [hg]
        · simp [show i < t+1 ↔ i < t by omega]
      rw [he,ih,K,K,J.eq_2 t,if_neg hg,add_zero]

variable {b n w : ℕ}

theorem thin.large (h : thin b n w) : (exceptional b n).card ≤ w := by
  rw [← card_image_of_injOn (unique_exceptional b n)]
  apply h
  · exact image_mono g (filter_subset _ _)
  intro r hr s hs hd
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
  by_cases he : i=j
  · rw [he]
  exact ((exceptional_apart hi hj he).1 hd).elim

theorem thin.band {d : ℕ} {S : Finset ℕ} (h : thin b n w)
    (hs : S ⊆ ordinary b n)
    (hb : ∀ i ∈ S, T b n < 2*d*g i ∧ d*g i ≤ T b n) :
    ∑ i ∈ S, g i ≤ w*(2*T b n) := by
  have hw : (S.image g).card ≤ w := by
    apply h
    · exact image_mono g (hs.trans sdiff_subset)
    intro r hr s hs' hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs'
    obtain ⟨a,ha⟩ := hd
    by_cases hh : a = 1
    · rw [ha,hh,mul_one]
    have hg := (mem_ordinary.mp (hs hj)).1.2
    have h2 : 2 ≤ a := by by_contra! h; rw [show a=0 by omega,mul_zero] at ha; omega
    have hle : 2*d*g i ≤ d*g j := by
      rw [ha,← mul_assoc,mul_comm 2, mul_right_comm d]
      exact Nat.mul_le_mul_left _ h2
    exact (not_le_of_gt (hb i hi).1 (hle.trans (hb j hj).2)).elim
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=S.image g) (g:=g)
    (fun i hi => mem_image_of_mem _ hi) g]
  calc
    _ ≤ ∑ _r ∈ S.image g, 2*T b n := by
      apply sum_le_sum
      intro r _
      exact (sum_le_sum_of_subset (filter_subset_filter _ hs)).trans (ordinary_sum b n r)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2*T b n) hw


def smallAt (b n k : ℕ) := (ordinary b n).filter (fun i => 2^k*g i ≤ T b n)

theorem thin.decompose (h : thin b n w) (k : ℕ) :
    ∑ i ∈ ordinary b n, g i ≤ (∑ i ∈ smallAt b n k, g i)+k*(w*(2*T b n)) := by
  induction k with
  | zero =>
    have he : smallAt b n 0 = ordinary b n :=
      filter_eq_self.mpr (fun i hi => by simpa using (mem_ordinary.mp hi).2)
    simp [he]
  | succ k ih =>
    let f := fun i => 2^(k+1)*g i ≤ T b n
    let S := (smallAt b n k).filter (fun i => ¬ f i)
    have hb : ∑ i ∈ S, g i ≤ w*(2*T b n) := by
      apply h.band (d:=2^k) ((filter_subset _ _).trans (filter_subset _ _))
      intro i hi
      obtain ⟨hi,hv⟩ := mem_filter.mp hi
      exact ⟨by rw [← pow_succ']; exact lt_of_not_ge hv,(mem_filter.mp hi).2⟩
    have he : (smallAt b n k).filter f = smallAt b n (k+1) := by
      ext i
      simp only [smallAt,f,mem_filter]
      have hv := Nat.mul_le_mul_right (g i) (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show k ≤ k+1 by omega))
      exact ⟨fun hh => ⟨hh.1.1,hh.2⟩,fun hh => ⟨⟨hh.1,hv.trans hh.2⟩,hh.2⟩⟩
    have hh := sum_filter_add_sum_filter_not (smallAt b n k) f g
    rw [he] at hh
    change _ + (∑ i ∈ S, g i) = _ at hh
    rw [Nat.succ_mul]
    omega

theorem thin.mass (h : thin b n w) (ht : b < n) {k : ℕ} (hk : K b n ≤ 2^k) :
    kept (exceptional b n) b n ≤ (1+2*w*k)*T b n := by
  have he : kept (exceptional b n) b n = ∑ i ∈ ordinary b n, g i := by
    have hu : ordinary b n = (Ico (b+1) n).filter (fun i => 1 < g i ∧ i ∉ exceptional b n) := by
      ext i
      simp [ordinary,events,and_assoc]
    rw [kept,hu,sum_filter]
  have hc : (smallAt b n k).card ≤ 2^k :=
    (card_le_card (show smallAt b n k ⊆ events b n from
      (filter_subset _ _).trans sdiff_subset)).trans ((card_events ht).le.trans hk)
  have hh : ∑ i ∈ smallAt b n k, g i ≤ T b n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ smallAt b n k, T b n := sum_le_sum fun _ hi => (mem_filter.mp hi).2
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (T b n) hc
  rw [he]
  exact (h.decompose k).trans ((Nat.add_le_add_right hh _).trans (by apply le_of_eq; ring))


def growth (w : ℕ) := min (2^w) (65536^(10*(w.sqrt+1)))

namespace Cycle
variable (h : Cycle b n)
include h

theorem narrow {k : ℕ} (hw : thin b n w) (hk : K b n ≤ 2^k) :
    X b ≤ growth w*(20+(12+2*w*k)*T b n) := by
  have hr := hw.mass h.lt hk
  have hm : 20+11*T b n+kept (exceptional b n) b n ≤ 20+(12+2*w*k)*T b n :=
    by linarith only [hr]
  rw [growth,min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · exact (h.relaxed_total (exceptional b n)).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hw.large) (by omega))
  · exact (h.drop_bound (exceptional b n)).le.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (Nat.sqrt_le_sqrt hw.large) _))) hm)

theorem narrow_bad {k : ℕ} (hc : ¬(X n).Prime) (hw : thin b n w) (hk : K b n ≤ 2^k) :
    X b ≤ 12*(growth w*(14+2*w*k)*(K b n+1))^2 := by
  have hp : 0 < X b := by unfold X; omega
  have hh : X b ≤ (growth w*(14+2*w*k)*(K b n+1))*B b := by
    apply (h.narrow hw hk).trans
    rw [mul_assoc _ (K b n+1),mul_assoc (growth w)]
    apply Nat.mul_le_mul_left
    have ht : T b n ≤ (K b n+1)*B b := h.time_bound hc
    have hb : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
    have hs := Nat.le_mul_of_pos_left (B b) (show 0 < K b n+1 by omega)
    linarith only [Nat.mul_le_mul_left (12+2*w*k) ht,hb,hs]
  have hb : B b ^ 2 ≤ 12*X b := by
    have := h.pos
    rw [sq]
    exact (Nat.sqrt_le _).trans (by unfold X; omega)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← sq]
  apply (Nat.pow_le_pow_left hh 2).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ hb).trans
  exact le_of_eq (by ring)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def N₂ := 988044551409237390499878970532807851708087837882858527433228332022

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem starts_after (hc : ¬(X n).Prime) : N₂ ≤ b := by
  have hn : N₂ < n := by
    by_contra! hh
    exact hc (Verify.verified64 n (h.pos.trans h.lt.le) hh h.stop)
  by_contra! hh
  exact h.mid _ hh hn Verify.reached64

theorem wide {k w j : ℕ} (hc : ¬(X n).Prime) (hk : K b n ≤ j) (hj : j ≤ 2^k)
    (hw : 12*(2^w*(14+2*w*k)*(j+1))^2 < X N₂) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ w < S.card := by
  have hl : X N₂ ≤ X b := by have := h.starts_after hc; unfold X; omega
  by_contra! hh
  apply not_le_of_gt hw
  apply (hl.trans (h.narrow_bad hc (show thin b n w from hh) (hk.trans hj))).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (min_le_left _ _)) (Nat.add_le_add_right hk _)) _)

theorem width68 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^9) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 67 < S.card :=
  h.wide hc hk (k:=30) (by decide) (by decide +kernel)

theorem width78 (hc : ¬(X n).Prime) (hk : K b n ≤ 10^6) :
    ∃ S : Finset ℕ, S ⊆ sizes b n ∧
      (∀ r ∈ S, ∀ s ∈ S, r ∣ s → r=s) ∧ 77 < S.card :=
  h.wide hc hk (k:=20) (by decide) (by decide +kernel)

theorem prime_of_thin (hk : K b n ≤ 10^9) (hw : thin b n 67) : (X n).Prime := by
  by_contra hc
  obtain ⟨S,h1,h2,h3⟩ := h.width68 hc hk
  exact (not_le_of_gt h3) (hw S h1 h2)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def shortRuns (b n : ℕ) (A : ℕ → Prop) (L : ℕ) :=
  ∀ u t, b < u → u ≤ t → t ≤ n →
    (∀ i, u ≤ i → i < t → 1 < g i → A (g i)) → J t < J u + L

theorem shortRuns.bound {b n L : ℕ} {A : ℕ → Prop} (h : shortRuns b n A L)
    {u t : ℕ} (hu : b < u) (hut : u ≤ t) (ht : t ≤ n)
    (E : Finset ℕ) (he : ∀ i ∈ E, u ≤ i ∧ i < t)
    (ha : ∀ i, u ≤ i → i < t → 1 < g i → i ∉ E → A (g i)) :
    J t < J u + L*(E.card+1) := by
  induction hcE : E.card using Nat.strong_induction_on generalizing E t with
  | h c ih =>
    by_cases hn : E.Nonempty
    · let j := E.max' hn
      have hj : j ∈ E := max'_mem _ _
      obtain ⟨huj,hjt⟩ := he j hj
      have hv : J t < J (j+1)+L := by
        apply h _ _ (by omega) hjt ht
        intro i hi hit hg
        exact ha i (by omega) hit hg (fun hi' => by
          have hhi : i ≤ j := le_max' _ _ hi'
          omega)
      have hc := card_erase_of_mem hj
      have hpos := card_pos.mpr hn
      have hh := ih (E.erase j).card (by omega) huj (by omega) (E.erase j)
        (fun i hi => by
          have hi' : i ∈ E := mem_of_mem_erase hi
          have hhi : i ≤ j := le_max' _ _ hi'
          exact ⟨(he i hi').1,lt_of_le_of_ne hhi (mem_erase.mp hi).1⟩)
        (fun i hi hij hg hi' => ha i hi (hij.trans hjt) hg
          (fun he' => hi' (mem_erase.mpr ⟨hij.ne,he'⟩))) rfl
      rw [show (E.erase j).card+1=c by omega] at hh
      rw [Nat.mul_succ]
      rw [J.eq_2 j] at hv
      split at hv <;> omega
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty] at hcE
      subst c
      simpa using h u t hu hut ht (fun i hi hit hg => ha i hi hit hg (fun hv => hn ⟨i,hv⟩))

theorem choose_jumps {b n k : ℕ} (hk : k ≤ K b n) (hn : b < n) :
    ∃ t, b < t ∧ t ≤ n ∧ J t = J (b+1)+k := by
  unfold K at hk
  have hs := jmono (show b+1 ≤ n from hn)
  let f := fun t => J t ≤ J (b+1)+k
  let t := Nat.findGreatest f n
  have hu : f (b+1) := Nat.le_add_right _ _
  have ht : b+1 ≤ t := Nat.le_findGreatest hn hu
  have htn : t ≤ n := Nat.findGreatest_le _
  have hle : J t ≤ J (b+1)+k := Nat.findGreatest_spec (P:=f) hn hu
  refine ⟨t,ht,htn,?_⟩
  by_cases he : t=n
  · rw [he] at hle ⊢; omega
  have hx : ¬ f (t+1) := Nat.findGreatest_is_greatest (P:=f) (Nat.lt_succ_self t) (by omega)
  unfold f at hx
  rw [J.eq_2 t] at hx
  split at hx <;> omega


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem local_slots {A : ℕ → Prop} {L d : ℕ} (ha : shortRuns b n A L)
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (S : Finset ℕ) (hs : ∀ r ∈ S, d*(L*(S.card+1)) ≤ r)
    (hu : ∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i) :
    K b n < L*(S.card+1) := by
  by_contra! hk
  obtain ⟨t,ht,htn,hjt⟩ := choose_jumps hk h.lt
  have hev (i) (hi : i ∈ events b t) : i ∈ events b n := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp hi
    exact mem_events.mpr ⟨⟨h1,h2.trans_le htn⟩,h3⟩
  have hgap {i j r : ℕ} (hr : r ∈ S) (hi : i ∈ events b t) (hj : j ∈ events b t)
      (hri : r ∣ g i) (hrj : r ∣ g j) (hij : i < j) : False := by
    obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp hi
    obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp hj
    have hel := h.elapsed (d:=d) h1 hij.le (h5.trans_le htn) h3 h6
      (fun x hx hxj hg => hd x (mem_events.mpr ⟨⟨by omega,by omega⟩,hg⟩))
    have hji := jmono (show b+1 ≤ i from h1)
    have hjj := jmono (show j+1 ≤ t from h5)
    rw [J.eq_2 j,if_pos h6] at hjj
    have hd' : 1 < d := by
      obtain ⟨q,hq,hl,_⟩ := hd i (hev i hi)
      omega
    have hx := Nat.mul_le_mul_right d (show J j+1 ≤ J i+L*(S.card+1) by omega)
    rw [Nat.add_mul,one_mul,Nat.add_mul, Nat.mul_comm (L*(S.card+1))] at hx
    have hh := spacing_dvd hri hrj hij
    have := hs r hr
    omega
  let hit := fun r => (events b t).filter fun i => r ∣ g i
  have hc (r) (hr : r ∈ S) : (hit r).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    obtain ⟨hj,hrj⟩ := mem_filter.mp hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hgap hr hi hj hri hrj h)
    · exact h
    · exact False.elim (hgap hr hj hi hrj hri h)
  have he : (S.biUnion hit).card ≤ S.card :=
    card_biUnion_le.trans (by simpa using sum_le_sum hc)
  have hle := ha.bound (show b < b+1 by omega) ht htn (S.biUnion hit) (by
    intro i hi
    obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hi
    exact (mem_events.mp (mem_filter.mp hi).1).1) (by
    intro i h1 h2 h3 h4
    have hv := mem_events.mpr ⟨⟨h1,h2⟩,h3⟩
    apply (hu i (hev i hv)).resolve_right
    rintro ⟨r,hr,hri⟩
    exact h4 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hv,hri⟩⟩))
  have := Nat.mul_le_mul_left L (Nat.add_le_add_right he 1)
  omega


theorem finite_runs (F : Finset ℕ) : shortRuns b n (· ∈ F) (Word.bound F.card+1) := by
  intro u t hu hut ht ha
  obtain ⟨l,hw,hl,hg⟩ := h.word_between hu hut ht
  have hm := hw.size F (by
    intro r hr
    obtain ⟨i,h1,h2,h3,rfl⟩ := hg r hr
    exact ha i h1 h2 h3)
  omega

theorem sparse_factors {p q : ℕ} {F : Finset ℕ}
    (hs : bases b n ⊆ F)
    (hf : ∀ r ∈ F, p ≤ r ∧ r ≤ q)
    (hp : q*((Word.bound F.card+1)*(F.card^2+1)) ≤ p^2) :
    K b n < (Word.bound F.card+1)*(F.card^2+1) := by
  let S := (F ×ˢ F).image (fun a => a.1 * a.2)
  have hc : S.card ≤ F.card^2 := by
    apply card_image_le.trans
    rw [card_product,sq]
  have key {i r : ℕ} (hi : i ∈ events b n) (hr : Nat.Prime r) (hd : r ∣ g i) : r ∈ F :=
    hs (mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
      ⟨hr,hd,by have := (mem_events.mp hi).2; omega⟩⟩)
  have hd : ∀ i ∈ events b n, ∃ r, 1 < r ∧ r ≤ q ∧ r ∣ g i := by
    intro i hi
    obtain ⟨r,hr,hr'⟩ := Nat.exists_prime_and_dvd (mem_events.mp hi).2.ne'
    exact ⟨r,hr.one_lt,(hf _ (key hi hr hr')).2,hr'⟩
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _))
  apply h.local_slots (h.finite_runs F) hd S
  · intro r hr
    obtain ⟨⟨a,c⟩,hh,rfl⟩ := mem_image.mp hr
    obtain ⟨ha,hc'⟩ := mem_product.mp hh
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc 1))).trans
    exact hp.trans (by rw [sq]; exact Nat.mul_le_mul (hf _ ha).1 (hf _ hc').1)
  intro i hi
  by_cases hv : Nat.Prime (g i)
  · exact .inl (key hi hv (dvd_refl _))
  right
  obtain ⟨r,hr,hr',hl⟩ := (Nat.not_prime_iff_exists_dvd_lt (mem_events.mp hi).2).mp hv
  obtain ⟨u,hu⟩ := hr
  have hu' : u ≠ 1 := by intro he; rw [he,mul_one] at hu; omega
  obtain ⟨r',hp',hd'⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  obtain ⟨u',hp'',hd''⟩ := Nat.exists_prime_and_dvd hu'
  have h1 := key hi hp' (hd'.trans (show r ∣ g i from ⟨u,hu⟩))
  have h2 := key hi hp'' (hd''.trans (show u ∣ g i by rw [hu]; exact dvd_mul_left _ _))
  exact ⟨r'*u',mem_image.mpr ⟨(r',u'),mem_product.mpr ⟨h1,h2⟩,rfl⟩,
    by rw [hu]; exact mul_dvd_mul hd' hd''⟩

theorem sparse_three {p q : ℕ} (hs : (bases b n).card ≤ 3)
    (hf : ∀ r ∈ bases b n, p ≤ r ∧ r ≤ q)
    (hp : q*280 ≤ p^2) : (X n).Prime := by
  have hle : (Word.bound (bases b n).card+1)*((bases b n).card^2+1) ≤ 280 := by
    generalize (bases b n).card = s at *
    interval_cases s <;> decide +kernel
  have hk := h.sparse_factors Subset.rfl hf ((Nat.mul_le_mul_left _ hle).trans hp)
  exact prime_of_tail_bound h (by omega)

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem extend_runs {A B : ℕ → Prop} {L d r : ℕ} (ha : shortRuns b n A L)
    (hr : d*L < r) (hd : ∀ x, 1 < x → B x → ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ x)
    (hb : ∀ x, B x → A x ∨ r ∣ x) : shortRuns b n B (2*L) := by
  classical
  intro u t hu hut ht hf
  let E := (Ico u t).filter (fun i => 1 < g i ∧ ¬ A (g i))
  have mem (i : ℕ) : i ∈ E ↔ (u ≤ i ∧ i < t) ∧ 1 < g i ∧ ¬ A (g i) := by simp [E]
  have hv {i : ℕ} (hi : i ∈ E) : r ∣ g i := by
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (mem i).mp hi
    exact (hb _ (hf i h1 h2 h3)).resolve_left h4
  have hn {i j : ℕ} (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) : False := by
    let F := E.filter (· < j)
    have hn : F.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hij⟩⟩
    let k := F.max' hn
    have hk : k ∈ F := max'_mem _ _
    obtain ⟨hke,hkj⟩ := mem_filter.mp hk
    obtain ⟨⟨h1,h2⟩,h3,_⟩ := (mem k).mp hke
    obtain ⟨⟨h4,h5⟩,h6,_⟩ := (mem j).mp hj
    have hlen : J j < J (k+1)+L := by
      apply ha _ _ (by omega) hkj (by omega)
      intro m hm hm' hgm
      by_contra hbad
      have hmf : m ∈ F := mem_filter.mpr
        ⟨(mem m).mpr ⟨⟨by omega,by omega⟩,hgm,hbad⟩,hm'⟩
      have hh : m ≤ k := le_max' _ _ hmf
      omega
    rw [J.eq_2 k,if_pos h3] at hlen
    have hel := h.elapsed (d:=d) (hu.trans_le h1) hkj.le (h5.trans_le ht) h3 h6
      (fun m hm hm' hgm => hd _ hgm (hf m (by omega) (by omega) hgm))
    have hl := Nat.mul_le_mul_right d (show J j ≤ J k+L by omega)
    rw [Nat.add_mul,mul_comm L] at hl
    have := spacing_dvd (hv hke) (hv hj) hkj
    omega
  have hc : E.card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (hn hi hj h)
    · exact h
    · exact False.elim (hn hj hi h)
  have hh := ha.bound hu hut ht E (fun i hi => ((mem i).mp hi).1) (by
    intro i hi hit hgi hi'
    by_contra hv
    exact hi' ((mem i).mpr ⟨⟨hi,hit⟩,hgi,hv⟩))
  have hl := Nat.mul_le_mul_left L (show E.card+1 ≤ 2 by omega)
  omega

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def times (b n r : ℕ) := (events b n).filter (fun i => r ∣ g i)

namespace Cycle
variable {b n d : ℕ} (h : Cycle b n)
include h

theorem repeat_rate (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (r : ℕ) : (times b n r).card*r ≤ r+K b n*d := by
  by_cases hn : (times b n r).card = 0
  · rw [hn,zero_mul]; omega
  obtain ⟨i,hi,j,hj,_,hg⟩ := spread (R:=r) id (S:=times b n r)
    (show (times b n r).card-1 < (times b n r).card by omega)
    (fun i hi j hj => spacing_dvd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp (mem_filter.mp hi).1
  obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp (mem_filter.mp hj).1
  simp only [id_eq,Nat.mul_sub_right_distrib,one_mul] at hg
  have hel := h.elapsed (d:=d) h1 (by omega) h5 h3 h6
    (fun x hx hxj hgg => hd x (mem_events.mpr ⟨⟨by omega,by omega⟩,hgg⟩))
  have hle : J j ≤ J i + K b n := by
    have := jmono (show b+1 ≤ i from h1)
    have := jmono h5.le
    unfold K
    omega
  have := Nat.mul_le_mul_right d hle
  rw [Nat.add_mul] at this
  omega

theorem weighted_rate {N L r w : ℕ}
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (hr : 0 < r) (hw : N*L*d ≤ r*w) :
    N*L*(times b n r).card ≤ N*L + K b n*w := by
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    _ = N*L*((times b n r).card*r) := by ring
    _ ≤ N*L*(r+K b n*d) := Nat.mul_le_mul_left _ (h.repeat_rate hd r)
    _ = N*L*r+K b n*(N*L*d) := by ring
    _ ≤ N*L*r+K b n*(r*w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _
    _ = _ := by ring


theorem rate_sum {A : ℕ → Prop} {L N : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (hs : ∀ r ∈ S, 0 < r ∧ N*L*d ≤ r*w r)
    (hu : ∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i) :
    N*(K b n+1) ≤ N*L*(S.card+1)+K b n*∑ r ∈ S, w r := by
  let E := S.biUnion (times b n)
  have hle := ha.bound (show b < b+1 by omega) h.lt le_rfl E (by
    intro i hi
    obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hi
    exact (mem_events.mp (mem_filter.mp hi).1).1) (by
    intro i h1 h2 h3 h4
    have hv := mem_events.mpr ⟨⟨h1,h2⟩,h3⟩
    apply (hu i hv).resolve_right
    rintro ⟨r,hr,hri⟩
    exact h4 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hv,hri⟩⟩))
  have hl : K b n+1 ≤ L*(E.card+1) := by
    unfold K
    have := jmono (show b+1 ≤ n from h.lt)
    omega
  have hf : N*L*E.card ≤ N*L*S.card+K b n*∑ r ∈ S, w r := by
    calc
      _ ≤ N*L*∑ r ∈ S, (times b n r).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ r ∈ S, N*L*(times b n r).card := mul_sum _ _ _
      _ ≤ ∑ r ∈ S, (N*L+K b n*w r) :=
        sum_le_sum fun r hr => h.weighted_rate hd (hs r hr).1 (hs r hr).2
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum,Nat.mul_comm S.card]
  have hh := Nat.mul_le_mul_left N hl
  rw [← Nat.mul_assoc, Nat.mul_succ (N*L)] at hh
  rw [Nat.mul_succ (N*L)]
  omega

theorem rate_bound {A : ℕ → Prop} {L N : ℕ} {S : Finset ℕ} {w : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hd : ∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i)
    (hs : ∀ r ∈ S, 0 < r ∧ N*L*d ≤ r*w r)
    (hu : ∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i)
    (hn : 0 < N) (hw : 2*∑ r ∈ S, w r ≤ N) :
    K b n < 2*L*(S.card+1) := by
  have ht := h.rate_sum ha hd hs hu
  apply Nat.lt_of_mul_lt_mul_left (a:=N)
  nlinarith only [ht,Nat.mul_le_mul_left (K b n) hw,hn]

end Cycle
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def neighbours (a : List ℕ) (s : ℕ) : List ℕ :=
  a.filter (fun r => (r-1) % (Nat.gcd r s) == 0)

def seconds (a : List ℕ) (s t : ℕ) : List ℕ :=
  (neighbours a s).filter (fun r => (r-1+(s-1)) % (Nat.gcd r t) == 0)

def options (a : List ℕ) : List ℕ → List ℕ
  | [] => a
  | [s] => neighbours a s
  | s::t::_ => seconds a s t

theorem options_complete {a l : List ℕ} {r : ℕ} (hr : r ∈ a) (hf : fits r (r-1) l = true) :
    r ∈ options a l := by
  cases l with
  | nil => exact hr
  | cons s l =>
    simp only [fits,Bool.and_eq_true] at hf
    have hs : r ∈ neighbours a s := List.mem_filter.mpr ⟨hr,hf.1⟩
    cases l with
    | nil => exact hs
    | cons t l =>
      have ht := hf.2
      rw [fits,Bool.and_eq_true] at ht
      exact List.mem_filter.mpr ⟨hs, ht.1⟩

def quick (a : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => false
  | k+1, l => (options a l).all (fun r => !(fits r (r-1) l) || quick a k (r::l))

theorem quick_valid {a l : List ℕ} {k : ℕ} (hq : quick a k l = true) :
    prune a k l = true := by
  induction k generalizing l with
  | zero => contradiction
  | succ k ih =>
    rw [quick] at hq
    rw [prune]
    apply List.all_eq_true.mpr
    intro r hr
    by_cases hf : fits r (r-1) l = true
    · have hx := List.all_eq_true.mp hq _ (options_complete hr hf)
      simp [hf] at hx ⊢
      exact ih hx
    · simp [hf]

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
def moreChoices : List ℕ := ([1,3,9,27,81] : List ℕ).flatMap fun x =>
  ([1,7,49] : List ℕ).flatMap fun y => ([1,11,121] : List ℕ).flatMap fun z =>
    ([1,13,169] : List ℕ).map fun w => x*y*z*w
def moreAlpha := moreChoices.filter fun r => 1 < r


def checks (l : List ℕ) := l.all (fun r => quick moreAlpha 12 [r])
theorem combine_checks {l u : List ℕ} (hl : checks l = true) (hu : checks u = true) :
    checks (l++u) = true := by
  simpa only [checks,List.all_append,Bool.and_eq_true] using And.intro hl hu

def cuts : List ℕ := [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] ++ [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] ++ [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] ++ [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] ++ [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] ++ [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] ++ [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] ++ [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] ++ [121, 539, 13689, 5577, 42471, 552123, 351351] ++ [169, 567, 20449, 5733, 43659, 670761, 429429] ++ [21, 637, 231, 6237, 50193, 1002001, 567567] ++ [33, 847, 273, 7007, 51597, 1656369, 693693] ++ [39, 891, 429, 7371, 53361, 3003, 819819] ++ [63, 1053, 693, 7623, 61347, 9009, 891891] ++ [77, 1089, 819, 10647, 68607, 21021, 1054053] ++ [91, 1183, 1001, 11011, 74529, 27027, 1288287] ++ [99, 1323, 1287, 11583, 77077, 33033, 2081079] ++ [117, 1521, 1617, 13013, 91091, 39039, 2459457]
set_option maxHeartbeats 18000000 in
theorem checks_0 : checks [3, 143, 1573, 1911, 14157, 95823, 63063, 3006003] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_1 : checks [7, 147, 1859, 2079, 14553, 127413, 81081, 3864861] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_2 : checks [9, 189, 3267, 2457, 16731, 143143, 99099, 6243237] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_3 : checks [11, 297, 3969, 2541, 17199, 150579, 117117, 7378371] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_4 : checks [13, 351, 4563, 3549, 17787, 160083, 189189, 9018009] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_5 : checks [27, 363, 5929, 3861, 22869, 184041, 231231, 11594583] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_6 : checks [49, 441, 8281, 4719, 24843, 223587, 273273, 27054027] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_7 : checks [81, 507, 9801, 4851, 31941, 480249, 297297, 81162081] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_8 : checks [121, 539, 13689, 5577, 42471, 552123, 351351] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_9 : checks [169, 567, 20449, 5733, 43659, 670761, 429429] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_10 : checks [21, 637, 231, 6237, 50193, 1002001, 567567] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_11 : checks [33, 847, 273, 7007, 51597, 1656369, 693693] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_12 : checks [39, 891, 429, 7371, 53361, 3003, 819819] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_13 : checks [63, 1053, 693, 7623, 61347, 9009, 891891] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_14 : checks [77, 1089, 819, 10647, 68607, 21021, 1054053] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_15 : checks [91, 1183, 1001, 11011, 74529, 27027, 1288287] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_16 : checks [99, 1323, 1287, 11583, 77077, 33033, 2081079] = true := by decide +kernel
set_option maxHeartbeats 18000000 in
theorem checks_17 : checks [117, 1521, 1617, 13013, 91091, 39039, 2459457] = true := by decide +kernel
end ZeroSpacing

namespace ZeroSpacing
set_option maxHeartbeats 15000000 in
theorem more_short : prune moreAlpha 13 [] = true := by
  apply quick_valid
  change checks moreAlpha = true
  have he : ∀ r ∈ moreAlpha, r ∈ cuts := by
    intro r hr
    have ho : moreAlpha.all (fun x => cuts.contains x) = true := by decide +kernel
    simpa using List.all_eq_true.mp ho r hr
  have hc :=
    combine_checks checks_0 ( combine_checks checks_1 ( combine_checks checks_2 ( combine_checks checks_3 ( combine_checks checks_4 ( combine_checks checks_5 ( combine_checks checks_6 ( combine_checks checks_7 ( combine_checks checks_8 ( combine_checks checks_9 ( combine_checks checks_10 ( combine_checks checks_11 ( combine_checks checks_12 ( combine_checks checks_13 ( combine_checks checks_14 ( combine_checks checks_15 ( combine_checks checks_16 (checks_17)))))))))))))))))
  exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp hc r (he r hr))
end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

theorem more_mem {r : ℕ} (hr : 1 < r) (hd : r ∣ 81162081) : r ∈ moreAlpha := by
  obtain ⟨x,w,hx,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show r ∣ 3^4*7^2*11^2*13^2 from hd)
  obtain ⟨y,z,hy,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨a,c,ha,hc,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hy
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp ha
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp hc
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 11)).mp hz
  obtain ⟨l,hl,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 13)).mp hw
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨3^i,?_,List.mem_flatMap.mpr
    ⟨7^j,?_,List.mem_flatMap.mpr ⟨11^k,?_,List.mem_map.mpr ⟨13^l,?_,rfl⟩⟩⟩⟩, by simp [hr]⟩
  · interval_cases i <;> decide
  · interval_cases j <;> decide
  · interval_cases k <;> decide
  · interval_cases l <;> decide

def four (r : ℕ) := ∀ p, Nat.Prime p → p ∣ r → p = 3 ∨ p = 7 ∨ p = 11 ∨ p = 13

theorem four.decompose {r : ℕ} (hf : four r) :
    r ∣ 81162081 ∨ 243 ∣ r ∨ 343 ∣ r ∨ 1331 ∣ r ∨ 2197 ∣ r := by
  by_contra! hu
  apply hu.1
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  by_cases hz : k = 0
  · simp [hz]
  have h1 := hf p hp (dvd_trans (dvd_pow_self _ hz) hk)
  rcases h1 with rfl|rfl|rfl|rfl
  · have : k ≤ 4 := by
      by_contra! h
      exact hu.2.1 ((pow_dvd_pow 3 (show 5 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 3 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2.1 ((pow_dvd_pow 7 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 7 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2.2.1 ((pow_dvd_pow 11 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 11 this).trans (by decide)
  · have : k ≤ 2 := by
      by_contra! h
      exact hu.2.2.2.2 ((pow_dvd_pow 13 (show 3 ≤ k by omega)).trans hk)
    exact (pow_dvd_pow 13 this).trans (by decide)

theorem four.small {r : ℕ} (hf : four r) (hr : 1 < r) :
    ∃ q, 1 < q ∧ q ≤ 13 ∧ q ∣ r := by
  have hp := Nat.minFac_prime hr.ne'
  have hv := Nat.minFac_dvd r
  exact ⟨_,hp.one_lt,by have := hf _ hp hv; omega,hv⟩


namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem four_bound : shortRuns b n four 208 := by
  let P := fun r => four r ∧ r ∣ 81162081
  have h0 : shortRuns b n P 13 := by
    intro u t hu hut ht ha
    obtain ⟨l,hw,hl,hg⟩ := h.word_between hu hut ht
    have hm := hw.pruned (a:=moreAlpha) (by
      intro r hr
      obtain ⟨i,h1,h2,h3,rfl⟩ := hg r hr
      exact more_mem h3 (ha i h1 h2 h3).2) more_short
    omega
  let P1 := fun r => four r ∧ (r ∣ 81162081 ∨ 243 ∣ r)
  have h1 : shortRuns b n P1 26 :=
    h.extend_runs h0 (by decide : 13*13 < 243) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  let P2 := fun r => four r ∧ ((r ∣ 81162081 ∨ 243 ∣ r) ∨ 343 ∣ r)
  have h2 : shortRuns b n P2 52 :=
    h.extend_runs h1 (by decide : 13*26 < 343) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  let P3 := fun r => four r ∧ (((r ∣ 81162081 ∨ 243 ∣ r) ∨ 343 ∣ r) ∨ 1331 ∣ r)
  have h3 : shortRuns b n P3 104 :=
    h.extend_runs h2 (by decide : 13*52 < 1331) (fun _ hr hh => hh.1.small hr)
      (fun _ hh => hh.2.imp_left (fun hv => ⟨hh.1,hv⟩))
  apply h.extend_runs h3 (by decide : 13*104 < 2197) (fun _ hr hh => hh.small hr)
  intro r hh
  have := hh.decompose
  unfold P3
  tauto

theorem prime_large_factor
    (hc : ¬(X n).Prime) :
    ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i := by
  have hk : 316 ≤ K b n := by
    by_contra! hl
    exact hc (prime_of_tail_bound h (by omega))
  have hv := h.four_bound (b+1) n (by omega) h.lt le_rfl
  have hn : ¬ J n < J (b+1)+208 := by unfold K at hk; omega
  have he := mt hv hn
  unfold four at he
  push Not at he
  obtain ⟨i,h1,h2,h3,p,h4,h5,h6,h7,h8,h9⟩ := he
  refine ⟨i,mem_events.mpr ⟨⟨h1,h2⟩,h3⟩,p,?_,h4,h5⟩
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hp := hx.of_dvd_left (h5.trans (show g i ∣ X i from Nat.gcd_dvd_right _ _))
  by_contra! hh
  interval_cases p <;> contradiction

end Cycle
end ZeroSpacing


open OMA.S_oeis_a261310 Finset

namespace ZeroSpacing

def RateCover (b n : ℕ) : Prop :=
  ∃ (A : ℕ → Prop) (L N d : ℕ) (S : Finset ℕ) (w : ℕ → ℕ),
    shortRuns b n A L ∧
    (∀ i ∈ events b n, ∃ q, 1 < q ∧ q ≤ d ∧ q ∣ g i) ∧
    (∀ r ∈ S, 0 < r ∧ N*L*d ≤ r*w r) ∧
    (∀ i ∈ events b n, A (g i) ∨ ∃ r ∈ S, r ∣ g i) ∧
    0 < N ∧ 2*(∑ r ∈ S, w r) ≤ N ∧ L*(S.card+1) ≤ 158

theorem Cycle.prime_of_rate {b n : ℕ} (h : Cycle b n) (hf : RateCover b n) :
    (X n).Prime := by
  obtain ⟨A,L,N,d,S,w,h1,h2,h3,h4,h5,h6,h7⟩ := hf
  have hn := h.rate_bound h1 h2 h3 h4 h5 h6
  rw [mul_assoc] at hn
  exact prime_of_tail_bound h (by omega)

structure Restrictions (b n : ℕ) : Prop where
  later : N₂ ≤ b
  chain : Cycle b n
  prime : (X b).Prime
  count : 316 ≤ K b n
  huge : 10^9 < K b n ∨ 151 ≤ G b n
  width : K b n ≤ 10^9 → ¬ thin b n 67
  width' : K b n ≤ 10^6 → ¬ thin b n 77
  factor : ∃ i ∈ events b n, ∃ p, 17 ≤ p ∧ p.Prime ∧ p ∣ g i
  heavy : ∀ t, 0 < t → (2^140)^t*cost b n ≤ X b → t*330 < G b n
  support : ∀ d, spans b n d →
    X b ≤ 2^(singled b n d).card *
      (10+22*B b+18*((singled b n d).card+1)*periodMass (bases b n) d)
  retained : ∀ E : Finset ℕ, X b < 65536^(10*(E.card.sqrt+1))*((11*E.card+31)*B b+12*kept E b n)
  uncovered : ¬ RateCover b n
  history : History (X b) (X n) 0 (K b n)
  crossing : Touches (X n) 0

theorem restrictions_of_bad (hb : ∃ n, 1 ≤ n ∧ a n = 0 ∧ ¬ (X n).Prime) :
    ∃ b n, Restrictions b n ∧ ¬ (X n).Prime := by
  obtain ⟨b,n,_,h,hp,hc,hk,hg,hh,ht,_⟩ := obstruction hb
  refine ⟨b,n,⟨h.starts_after hc,h,hp,hk,hg,fun hl hw => hc (h.prime_of_thin hl hw),?_,
    h.prime_large_factor hc,fun _ ht hw => h.at_scale ht hw,
    fun _ _ => h.support_mass hc,h.drop_necessary hc,
    fun hf => hc (h.prime_of_rate hf),hh,ht⟩,hc⟩
  intro hl hw
  obtain ⟨S,hs,hi,hcard⟩ := h.width78 hc hl
  exact not_le_of_gt hcard (hw S hs hi)

theorem of_restrictions (h : ∀ b n, Restrictions b n → (X n).Prime) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  intro n hn hz
  by_contra hc
  obtain ⟨b,t,hr,ht⟩ := restrictions_of_bad ⟨n,hn,hz,hc⟩
  exact ht (h b t hr)

end ZeroSpacing

open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

def waitSize (i : ℕ) := (g i).minFac
def clockSum (b t : ℕ) := ∑ i ∈ events b t, waitSize i

theorem clock_mono (b : ℕ) : Monotone (clockSum b) := by
  intro u v huv
  exact sum_le_sum_of_subset (filter_subset_filter _ (Ico_subset_Ico_right huv))

theorem clock_add {b i : ℕ} (hi : b < i) (hg : 1 < g i) :
    clockSum b (i+1) = clockSum b i + waitSize i := by
  have he : events b (i+1) = insert i (events b i) := by
    ext j
    rw [mem_events,mem_insert,mem_events]
    by_cases h : j = i
    · subst j; simp [hi,hg]
    · simp [h,show j < i+1 ↔ j < i by omega]
  rw [clockSum,he,sum_insert (by simp [mem_events]),add_comm]
  rfl

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem clock_time {t : ℕ} (hi : b < t) (ht : t < n) (hg : 1 < g t) :
    t-b ≤ clockSum b (t+1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain ⟨u,hu,hut,_,_,hh,hv⟩ := h.previous hi ht.le
    have hd : g t ∣ C t := dvd_add (Nat.gcd_dvd_right _ _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    specialize hv (waitSize t) (Nat.minFac_prime hg.ne').one_lt ((Nat.minFac_dvd _).trans hd)
    rw [clock_add hi hg]
    rcases hh with rfl|⟨i,h1,h2,rfl⟩
    · omega
    have hj := ih i hut h1 (by omega) h2
    have hc := clock_mono b hut
    omega

theorem clock_repeat (r : ℕ) : (times b n r).card*r ≤ r+clockSum b n := by
  by_cases hn : (times b n r).card = 0
  · rw [hn,zero_mul]; omega
  obtain ⟨i,hi,j,hj,_,hg⟩ := spread (R:=r) id (S:=times b n r)
    (show (times b n r).card-1 < (times b n r).card by omega)
    (fun i hi j hj => spacing_dvd (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  obtain ⟨⟨h1,h2⟩,h3⟩ := mem_events.mp (mem_filter.mp hi).1
  obtain ⟨⟨h4,h5⟩,h6⟩ := mem_events.mp (mem_filter.mp hj).1
  simp only [id_eq,Nat.mul_sub_right_distrib,one_mul] at hg
  have := (h.clock_time h4 h5 h6).trans (clock_mono b h5)
  omega


theorem block_time {A : ℕ → Prop} {L d : ℕ} {S : Finset ℕ} {u : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hu : ∀ i ∈ events b n, (A (g i) ∧ waitSize i ≤ d) ∨
      ∃ r ∈ S, r ∣ g i ∧ waitSize i ≤ u r) :
    clockSum b n ≤ d*L+∑ r ∈ S, (d*L+u r)*(times b n r).card := by
  let E := S.biUnion (times b n)
  have hle := ha.bound (show b < b+1 by omega) h.lt le_rfl E (by
    intro i hi
    obtain ⟨r,hr,hi⟩ := mem_biUnion.mp hi
    exact (mem_events.mp (mem_filter.mp hi).1).1) (by
    intro i h1 h2 h3 h4
    have hv := mem_events.mpr ⟨⟨h1,h2⟩,h3⟩
    apply And.left ((hu i hv).resolve_right ?_)
    rintro ⟨r,hr,hri,_⟩
    exact h4 (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hv,hri⟩⟩))
  have hl : K b n ≤ L*(E.card+1) := by unfold K; omega
  have hc : d*K b n ≤ d*L*(∑ r ∈ S, (times b n r).card)+d*L := by
    rw [← Nat.mul_succ, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hl.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right card_biUnion_le _)))
  have hs (i : ℕ) (hi : i ∈ events b n) :
      waitSize i ≤ d+∑ r ∈ S, if r ∣ g i then u r else 0 := by
    rcases hu i hi with hh|⟨r,hr,hd,hv⟩
    · exact hh.2.trans (Nat.le_add_right _ _)
    apply hv.trans
    apply le_trans _ (Nat.le_add_left _ _)
    have hk := single_le_sum (f:= fun r => if r ∣ g i then u r else 0)
      (fun _ _ => Nat.zero_le _) hr
    rwa [if_pos hd] at hk
  have hv := sum_le_sum hs
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_events h.lt,sum_comm,mul_comm _ d] at hv
  have he (r) : (∑ i ∈ events b n, if r ∣ g i then u r else 0) =
      u r*(times b n r).card := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]; rfl
  simp_rw [he] at hv
  unfold clockSum
  simp_rw [Nat.add_mul]
  rw [sum_add_distrib,← mul_sum]
  omega


theorem block_bound {A : ℕ → Prop} {L d N : ℕ} {S : Finset ℕ} {u w : ℕ → ℕ}
    (ha : shortRuns b n A L)
    (hu : ∀ i ∈ events b n, (A (g i) ∧ waitSize i ≤ d) ∨
      ∃ r ∈ S, r ∣ g i ∧ waitSize i ≤ u r)
    (hs : ∀ r ∈ S, 0 < r ∧ N*(d*L+u r) ≤ r*w r)
    (hn : 0 < N) (hw : 2*(∑ r ∈ S, w r) ≤ N) :
    clockSum b n ≤ 2*(d*L+∑ r ∈ S, (d*L+u r)) := by
  let D := clockSum b n
  let c := fun r => d*L+u r
  have ht (r) (hr : r ∈ S) :
      N*(c r*(times b n r).card) ≤ N*c r+D*w r := by
    apply Nat.le_of_mul_le_mul_right _ (hs r hr).1
    calc
      _ = N*c r*((times b n r).card*r) := by ring
      _ ≤ N*c r*(r+D) := Nat.mul_le_mul_left _ (h.clock_repeat r)
      _ = N*c r*r+D*(N*c r) := by ring
      _ ≤ N*c r*r+D*(r*w r) := Nat.add_le_add_left (Nat.mul_le_mul_left D (hs r hr).2) _
      _ = _ := by ring
  have hsum := sum_le_sum ht
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hsum
  have hm : N*D ≤ N*(d*L+∑ r ∈ S, c r)+D*(∑ r ∈ S, w r) := by
    apply (Nat.mul_le_mul_left N (h.block_time ha hu)).trans
    rw [Nat.mul_add,Nat.mul_add N (d*L) (∑ r ∈ S, c r),Nat.add_assoc]
    exact Nat.add_le_add_left hsum _
  change D ≤ 2*(d*L+∑ r ∈ S, c r)
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith only [hm,Nat.mul_le_mul_left D hw]

end Cycle
end ZeroSpacing

