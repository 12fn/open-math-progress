import PellAux
namespace OMA.A274721.Weight
open Classical
open PellAux PellAux.Reduced Finset
variable {d a : ℤ}

noncomputable def base (d q : ℤ) : ℤ :=
  if h : ∃ p : ℤ, q ∣ d-p^2 then h.choose else 0

theorem split_mod (s : Reduced d a) :
    ∃ e f : ℕ, e*f = s.q.toNat ∧ (e:ℤ) ∣ s.p-base d s.q ∧ (f:ℤ) ∣ s.p+base d s.q := by
  have ex : ∃ p : ℤ, s.q ∣ d-p^2 := ⟨s.p,s.factor⟩
  have h : s.q ∣ d-(base d s.q)^2 := by
    rw [base,dif_pos ex]; exact ex.choose_spec
  have m : s.q ∣ (s.p-base d s.q)*(s.p+base d s.q) := by
    rw [show (s.p-base d s.q)*(s.p+base d s.q) = (d-(base d s.q)^2)-(d-s.p^2) by ring]
    exact dvd_sub h s.factor
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_mul,show s.q.natAbs = s.q.toNat by have := s.pos; omega,
    Nat.dvd_mul] at m
  obtain ⟨e,f,x,y,k⟩ := m
  exact ⟨e,f,k,Int.natCast_dvd.mpr x,Int.natCast_dvd.mpr y⟩

abbrev Triple := ℕ × ℕ × ℕ
def mass (c : Triple) : ℕ := c.1 * c.2.1 * c.2.2

structure Encodes (s : Reduced d a) (c : Triple) (f r : ℕ) : Prop where
  gpos : 0 < c.1
  ipos : 0 < c.2.1
  kpos : 0 < c.2.2
  eq : c.1*c.2.1*f = s.q.toNat
  gcd : Nat.gcd (c.1*c.2.1) f = c.1
  left : (↑(c.1*c.2.1) : ℤ) ∣ s.p-base d s.q
  right : (f:ℤ) ∣ s.p+base d s.q
  rem : r = (a-s.p).toNat / Nat.lcm (c.1*c.2.1) f
  low : r < c.1
  last : f = c.2.2+r

theorem enc (s : Reduced d a) : ∃ c : Triple, ∃ f r, Encodes s c f r := by
  obtain ⟨e,f,eq,u,v⟩ := split_mod s
  have hq := s.pos
  have hi := s.hi
  have hl := s.lower
  have hp : 0 < e*f := by omega
  have ep := Nat.pos_of_mul_pos_right hp
  have fp := Nat.pos_of_mul_pos_left hp
  let g := Nat.gcd e f
  have gl : 0 < g := Nat.gcd_pos_of_pos_left f ep
  obtain ⟨i,ei⟩ : g ∣ e := Nat.gcd_dvd_left _ _
  have ip := Nat.pos_of_mul_pos_left (show 0 < g*i by omega)
  let r := (a-s.p).toNat / Nat.lcm e f
  have rl : r < g := by
    apply (Nat.div_lt_iff_lt_mul (Nat.lcm_pos ep fp)).mpr
    unfold g; rw [Nat.gcd_mul_lcm,eq]; omega
  have gf := Nat.le_of_dvd fp (show g ∣ f from Nat.gcd_dvd_right _ _)
  refine ⟨(g,i,f-r),f,r,gl,ip,by dsimp;omega,?_,?_,?_,v,?_,rl,by dsimp;omega⟩
  · simpa only [← ei] using eq
  · dsimp; rw [← ei]
  · simpa only [← ei] using u
  · dsimp; rw [← ei]


theorem same {s t : Reduced d a} {c : Triple} {f u r v : ℕ}
    (h : Encodes s c f r) (j : Encodes t c u v) : s=t := by
  have hf : c.1 ∣ f := h.gcd ▸ Nat.gcd_dvd_right _ _
  have hu : c.1 ∣ u := j.gcd ▸ Nat.gcd_dvd_right _ _
  have er : r = v := by
    have lr := h.low
    have lv := j.low
    apply Nat.ModEq.eq_of_lt_of_lt _ lr lv
    apply Nat.ModEq.add_left_cancel' c.2.2
    rw [← h.last,← j.last]
    exact (Nat.mod_eq_zero_of_dvd hf).trans (Nat.mod_eq_zero_of_dvd hu).symm
  subst v
  have ef : f = u := h.last.trans j.last.symm
  subst u
  have eq : s.q = t.q := by
    have := h.eq.symm.trans j.eq
    have := s.pos
    have := t.pos
    omega
  apply Reduced.unique _ eq
  let e := c.1*c.2.1
  let l := Nat.lcm e f
  have dl : (e:ℤ) ∣ t.p-s.p := by
    have h' := h.left
    rw [eq] at h'
    simpa [e] using dvd_sub j.left h'
  have dr : (f:ℤ) ∣ t.p-s.p := by
    have h' := h.right
    rw [eq] at h'
    simpa using dvd_sub j.right h'
  have dd : (l:ℤ) ∣ t.p-s.p :=
    Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp dl) (Int.natCast_dvd.mp dr))
  have md : (a-s.p).toNat ≡ (a-t.p).toNat [MOD l] := by
    rw [Nat.modEq_iff_dvd]
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr s.hi), Int.toNat_of_nonneg (sub_nonneg.mpr t.hi)]
    rw [show a - t.p - (a - s.p) = -(t.p-s.p) by ring]; exact dvd_neg.mpr dd
  have g : (a-s.p).toNat / l = (a-t.p).toNat / l := h.rem.symm.trans j.rem
  have u1 := Nat.div_add_mod (a-s.p).toNat l
  rw [g,show (a-s.p).toNat%l = (a-t.p).toNat%l from md,Nat.div_add_mod] at u1
  have := s.hi; have := t.hi
  omega

noncomputable def triple (s : Reduced d a) := (enc s).choose

theorem triple_inj : Function.Injective (triple (d:=d) (a:=a)) := by
  intro s t eq
  obtain ⟨_,_,h⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
  obtain ⟨_,_,j⟩ : ∃ f r, Encodes t (triple t) f r := (enc t).choose_spec
  rw [eq] at h
  exact same h j


def box (B : ℕ) := Icc 1 B ×ˢ (Icc 1 B ×ˢ Icc 1 B)

theorem in_box (s : Reduced d a) :
    triple s ∈ box (2*a.toNat+1) ∧ mass (triple s) ≤ s.q.toNat := by
  obtain ⟨f,r,h⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
  have bound : mass (triple s) ≤ s.q.toNat := by
    unfold mass
    rw [← h.eq]
    apply Nat.mul_le_mul_left
    exact h.last.symm ▸ Nat.le_add_right _ _
  refine ⟨?_,bound⟩
  have g := h.gpos
  have i := h.ipos
  have k := h.kpos
  have x : 1 ≤ (triple s).1 * (triple s).2.1 := by exact Nat.mul_pos g i
  have y : (triple s).1 * (triple s).2.1 ≤ mass (triple s) := Nat.le_mul_of_pos_right _ k
  have z : (triple s).2.2 ≤ mass (triple s) := Nat.le_mul_of_pos_left _ x
  have := Nat.le_mul_of_pos_left (triple s).2.1 g
  have := Nat.le_mul_of_pos_right (triple s).1 i
  have := s.upper; have := s.hi
  simp only [box,mem_product,mem_Icc]
  omega

open Real

noncomputable def cost (R : ℝ) (k : ℕ) := max 0 (log (R/k))

theorem log_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*log (y/x) ≤ y-x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rwa [mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at h

theorem sum_cost_aux (R : ℝ) (hR : 0 < R) (n : ℕ) :
    (∑ i ∈ Icc 1 n, cost R i) ≤ R ∧
    ((n:ℝ) ≤ R → (∑ i ∈ Icc 1 n, cost R i) ≤ n*log (R/n) + n) := by
  induction n with
  | zero => simp [hR.le]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hp : (0:ℝ) < n+1 := by positivity
    have hp' : (0:ℝ) < (↑(n+1:ℕ):ℝ) := by positivity
    rcases le_or_gt (↑(n+1:ℕ):ℝ) R with h | h
    · have he : cost R (n+1) = log (R/(↑(n+1:ℕ):ℝ)) :=
        max_eq_right (log_nonneg ((one_le_div hp').mpr h))
      rw [he]
      push_cast at *
      suffices (∑ i ∈ Icc 1 n, cost R i) + log (R/(n+1)) ≤
          (n+1)*log (R/(n+1)) + (n+1) by
        exact ⟨this.trans (by linarith [log_aux hp hR]),fun _ => this⟩
      by_cases hn : n=0
      · simp [hn]
      have hn' : 0 < (n:ℝ) := by positivity
      have b := ih.2 (by linarith)
      have l := log_aux hn' hp
      rw [log_div hR.ne' hn'.ne'] at b
      rw [log_div hp.ne' hn'.ne'] at l
      rw [log_div hR.ne' hp.ne']
      linarith
    · have he : cost R (n+1) = 0 := max_eq_left
        (log_nonpos (by positivity) ((div_le_one hp').mpr h.le))
      exact ⟨by rw [he,add_zero]; exact ih.1,fun h' => (h.not_ge h').elim⟩


noncomputable def fee (B : ℕ) (c : Triple) := cost B (mass c)

theorem fee_total (B : ℕ) (h : 0 < B) :
    ∑ c ∈ box B, fee B c ≤ B*(1+log B)^2 := by
  have b : 0 < (B:ℝ) := by positivity
  have harm : ∑ i ∈ Icc 1 B, (i:ℝ)⁻¹ ≤ 1+log B := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log B
  unfold box
  simp only [sum_product]
  calc
    _ ≤ ∑ i ∈ Icc 1 B, ∑ j ∈ Icc 1 B, (B:ℝ)*(i:ℝ)⁻¹*(j:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have ip : 0 < i := (mem_Icc.mp hi).1
      have jp : 0 < j := (mem_Icc.mp hj).1
      have ss := (sum_cost_aux (B/(i:ℝ)/j) (by positivity) B).1
      simpa only [fee,cost,mass,Nat.cast_mul,div_eq_mul_inv,
        mul_inv_rev, mul_assoc,mul_comm,mul_left_comm] using ss
    _ = (B:ℝ)*(∑ i ∈ Icc 1 B, (i:ℝ)⁻¹)^2 := by
      simp only [← Finset.mul_sum,← mul_assoc,sq]
      rw [← Finset.sum_mul,← Finset.mul_sum]
    _ ≤ _ := by gcongr

theorem step_cost (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2)
    {s : Reduced d a} {w : ℤ√d} (h : Rep s w) :
    ∃ v, Rep (step hl hu s) v ∧ 0 < v.im ∧
      log (size a v) ≤ log (size a w) + fee (2*a.toNat+1) (triple s) := by
  obtain ⟨v,hv,pv,bv⟩ := advance hl hu h
  refine ⟨v,hv,pv,?_⟩
  let B := 2*a.toNat+1
  let u := mass (triple s)
  have ui : 0 < u := by
    obtain ⟨_,_,e⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
    exact Nat.mul_pos (Nat.mul_pos e.gpos e.ipos) e.kpos
  have le : (u:ℤ) ≤ s.q := by
    have : u ≤ s.q.toNat := (in_box s).2
    have := s.pos; omega
  have pv' : 0 < size a v := by have := hv.re; unfold size; positivity
  have pw' : 0 < size a w := by have := h.re; have := h.im; unfold size; positivity
  have e : (B:ℤ) = 2*a+1 := by unfold B; omega
  have b : (u:ℤ)*size a v ≤ (B:ℤ)*size a w := by
    rw [e]; exact (mul_le_mul_of_nonneg_right le pv'.le).trans bv
  apply le_trans _ (add_le_add_right (le_max_right 0 (log ((B:ℝ)/u))) _)
  have ur : 0 < (u:ℝ) := by positivity
  have vr : 0 < (size a v:ℝ) := by exact_mod_cast pv'
  have wr : 0 < (size a w:ℝ) := by exact_mod_cast pw'
  rw [← log_mul wr.ne' (by unfold B; positivity)]
  apply log_le_log vr
  rw [← mul_div_assoc,le_div_iff₀ ur,mul_comm _ (u:ℝ),mul_comm _ (B:ℝ)]
  exact_mod_cast b


theorem first_period (hl : a^2 < d) (hu : d < (a+1)^2) (s : Reduced d a) :
    ∃ n : ℕ, 0 < n ∧ (step hl hu)^[n] s = s ∧
      Set.InjOn (fun i => triple ((step hl hu)^[i] s)) (↑(range n)) := by
  obtain ⟨n,pn,_,e⟩ := returns hl hu s
  have ex : ∃ m : ℕ, 0 < m ∧ (step hl hu)^[m] s = s := ⟨n,pn,e⟩
  refine ⟨Nat.find ex,(Nat.find_spec ex).1,(Nat.find_spec ex).2,?_⟩
  have aux {i j : ℕ} (lt : i < j) (le : j < Nat.find ex)
      (eq : (step hl hu)^[i] s = (step hl hu)^[j] s) : False := by
    have r : (step hl hu)^[j-i] s = s := by
      apply (step_inj hl hu).iterate i
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le lt.le]
      exact eq.symm
    have := Nat.find_min' ex (m:=j-i) ⟨by omega,r⟩
    omega
  intro i hi j hj eq
  have l := triple_inj eq
  by_contra ne
  rcases lt_or_gt_of_ne ne with h | h
  · exact aux h (mem_range.mp hj) l
  · exact aux h (mem_range.mp hi) l.symm

theorem orbit_cost (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) (n : ℕ) :
    ∃ w, Rep ((step hl hu)^[n] (start ha d)) w ∧
      (0 < n → 0 < w.im) ∧ log (size a w) ≤
        ∑ i ∈ range n, fee (2*a.toNat+1) (triple ((step hl hu)^[i] (start ha d))) := by
  induction n with
  | zero =>
    refine ⟨1,?_,by simp,by simp [size]⟩
    rw [Function.iterate_zero_apply]
    constructor <;> simp [start]
  | succ n ih =>
    obtain ⟨w,h,_,b⟩ := ih
    obtain ⟨v,hv,pv,sv⟩ := step_cost ha hl hu h
    rw [Function.iterate_succ_apply',sum_range_succ]
    exact ⟨v,hv,fun _ => pv,sv.trans (add_le_add_left b _)⟩

theorem short_unit (ha : 0 < a) (hl : a^2 < d) (hu : d < (a+1)^2) :
    let B := 2*a.toNat+1
    ∃ w : ℤ√d, 0 < w.re ∧ 0 < w.im ∧ w.norm^2=1 ∧ log (size a w) ≤ B*(1+log B)^2 := by
  let B := 2*a.toNat+1
  obtain ⟨n,pn,e,hi⟩ := first_period hl hu (start ha d)
  obtain ⟨w,hw,hy,l⟩ := orbit_cost ha hl hu n
  rw [e] at hw
  refine ⟨w,hw.re,hy pn,by simpa [start] using hw.norm,l.trans ?_⟩
  let f := fun i => triple ((step hl hu)^[i] (start ha d))
  have sub : (range n).image f ⊆ box B := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact (in_box _).1
  apply le_trans _ (fee_total B (by unfold B; omega))
  rw [← sum_image (f:=fee B) (g:=f) hi]
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; exact le_max_left _ _)


open Pell Zsqrtd

theorem height {x D s : ℕ} (hx : 0 < x) (hs : 2 ≤ s)
    (eq : x^2+1 = D * (17^s)^2) :
    let B := 2*D.sqrt+1
    (s:ℝ)*log 17 ≤ B*(1+log B)^2 := by
  let z : ℤ√(D:ℤ) := ⟨x,17^s⟩
  have hx' : 0 < z.re := Int.natCast_pos.mpr hx
  have he : (x:ℤ)^2+1 = (D:ℤ)*((17:ℤ)^s)^2 := by exact_mod_cast eq
  have hz : z.norm = -1 := by
    simp only [z,norm_def]; nlinarith
  have hd : 1 < (D:ℤ) := by
    by_contra! h
    have hn : D ≤ 1 := by omega
    interval_cases D
    · simp at eq
    · rw [Nat.cast_one,one_mul,← pow_mul] at he
      exact not17power (by positivity) (by omega) he
  obtain ⟨g,hg,eg⟩ := fundamental hd hz hx' hs rfl
  let a : ℤ := D.sqrt
  have h₁ : a^2 < (D:ℤ) := by
    have h : a*a ≤ (D:ℤ) := by unfold a; exact_mod_cast Nat.sqrt_le D
    rw [sq]
    exact lt_of_le_of_ne h (fun e => hg.d_nonsquare ⟨a,e.symm⟩)
  have h₂ : (D:ℤ) < (a+1)^2 := by
    unfold a; rw [sq]; exact_mod_cast Nat.lt_succ_sqrt D
  have ha : 0 < a := by
    have an : 0 ≤ a := by unfold a; positivity
    by_contra! h
    rw [show a=0 by omega] at h₂
    norm_num at h₂; omega
  have lo : ((17:ℤ)^s)^2 ≤ g.x := by
    change _ ≤ (g:ℤ√(D:ℤ)).re
    rw [eg,sq z,re_mul]
    simp only [z]
    nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg ((17:ℤ)^s))]
  obtain ⟨w,wx,wy,wn,l⟩ := short_unit ha h₁ h₂
  let u : Solution₁ (D:ℤ) := ⟨w^2,norm_eq_one_iff_mem_unitary.mp (by
    rw [sq,norm_mul,← sq,wn])⟩
  have ux : u.x = w.re*w.re + (D:ℤ)*w.im*w.im := by
    change (w^2).re = _; rw [sq,re_mul]
  have hux : 1 < u.x := by
    rw [ux]
    have h : 0 < (D:ℤ)*w.im*w.im := by have := hg.d_pos; positivity
    nlinarith
  have hi : u.x ≤ size a w ^ 2 := by
    rw [ux]; unfold size
    nlinarith [mul_le_mul_of_nonneg_right h₂.le (sq_nonneg w.im),
      show 0 < (a+1)*w.re*w.im by positivity]
  have v := le_of_sq_le_sq (lo.trans ((hg.x_le_x hux).trans hi)) (by unfold size; positivity)
  rw [← Real.log_pow]
  simp only [a,Int.toNat_natCast] at l
  exact (log_le_log (by positivity) (by exact_mod_cast v)).trans l

theorem log17 : 8 < 3 * log 17 := by
  have e : exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h : exp 8 < (17:ℝ)^3 := by
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ)*1 by norm_num, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ e (exp_pos 1).le (by decide : 8 ≠ 0)) (by norm_num)
  have t := Real.log_lt_log (Real.exp_pos 8) h
  rw [log_exp,log_pow] at t
  norm_num at t
  exact t

theorem logB : log 600001 < 14 := by
  have e : 2.7 < exp 1 := by linarith [Real.exp_one_gt_d9]
  have h : 600001 < exp 14 := by
    rw [show (14:ℝ) = (↑(14:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact lt_trans (by norm_num : (600001:ℝ)<2.7^14)
      (pow_lt_pow_left₀ e (by norm_num) (by decide))
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h


theorem cofactor {x n M : ℕ} (hx : 0 < x) (hn : 105000000 < n)
    (eq : x^2+1 = 17^n*M) : 90000000000 < 17^(n%2)*M := by
  let D := 17^(n%2)*M
  let B := 2*D.sqrt+1
  have he : x^2+1 = D * (17^(n/2))^2 := by
    rw [eq]; unfold D
    rw [← pow_mul,mul_right_comm,← pow_add,show n%2+n/2*2=n by omega]
  have h : ((n/2:ℕ):ℝ)*log 17 ≤ B*(1+log B)^2 := height hx (by omega) he
  by_contra! hle
  have ht : D.sqrt ≤ 300000 :=
    (Nat.sqrt_le_sqrt hle).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  have bl : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by unfold B; omega)
  have bu : (B:ℝ) ≤ 600001 := by exact_mod_cast (show B ≤ 600001 by unfold B; omega)
  have lo := Real.log_nonneg bl
  have hi := (Real.log_le_log (by linarith : (0:ℝ) < B) bu).trans logB.le
  have hu : (B:ℝ)*(1+log B)^2 ≤ 600001*(1+14:ℝ)^2 := by gcongr
  have ns : (52500000:ℝ) ≤ (↑(n/2:ℕ):ℝ) :=
    by exact_mod_cast (show 52500000 ≤ n/2 by omega)
  nlinarith [log17,h.trans hu]

end OMA.A274721.Weight

#print axioms OMA.A274721.Weight.cofactor
