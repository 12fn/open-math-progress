import Weight
namespace OMA.A274721.KernelBound
open PellAux PellAux.Reduced Zsqrtd Pell
variable {d : ℤ} {z : ℤ√d}

def shrink (z : ℤ√d) : ℤ√(d*z.im^2) := ⟨z.re,1⟩

theorem shrink_pow (z : ℤ√d) (n : ℕ) :
    (z^n).re = (shrink z ^ n).re ∧ (z^n).im = z.im*(shrink z ^ n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ z n,pow_succ (shrink z) n,re_mul,re_mul,im_mul,im_mul,ih.1,ih.2]
    simp only [shrink]
    constructor <;> ring

theorem not_double {p : ℕ} (hp : p.Prime) (hz : z.norm = -1) (hy : 0 < z.im)
    (hb : 17 ∣ z.im) : ¬289 ∣ (shrink z ^ p).im := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hn : z.norm^2 = 1 := by rw [hz];decide
  have hnd : ¬17 ∣ z.re^(p-1) := fun h => scalar_real hn hb (pr.dvd_of_dvd_pow h)
  have e := (first_terms hb (p-1)).2
  rw [Nat.sub_add_cancel hp.one_le,(shrink_pow z p).2,Nat.cast_sub hp.one_le,
    Nat.cast_one,sub_add_cancel,mul_comm (289:ℤ),mul_comm _ z.im,← mul_sub,
    Int.mul_dvd_mul_iff_left hy.ne'] at e
  intro dd
  have h := (dvd_sub_right dd).mp e
  have h17 := (pr.dvd_or_dvd ((by decide : (17:ℤ) ∣ 289).trans h)).resolve_right hnd
  have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 17) hp).mp
    (by exact_mod_cast h17)
  subst p
  apply hnd
  exact (Int.mul_dvd_mul_iff_left (by decide : (17:ℤ) ≠ 0)).mp
    (show 17*17 ∣ 17*z.re^(17-1:ℕ) from h)

theorem drop_factor {b c : ℤ} (hc : ¬289 ∣ c) {s : ℕ} (hs : 1 ≤ s)
    (div : (17:ℤ)^s ∣ b*c) : (17:ℤ)^(s-1) ∣ b := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  by_cases h : 17 ∣ c
  · obtain ⟨v,rfl⟩ := h
    have nv : ¬17 ∣ v := fun g => hc (mul_dvd_mul_left (17:ℤ) g)
    apply pr.pow_dvd_of_dvd_mul_right _ nv
    have e : (17:ℤ)^s = 17*17^(s-1) := by rw [← pow_succ',Nat.sub_add_cancel hs]
    rwa [e,mul_left_comm b,Int.mul_dvd_mul_iff_left (by decide : (17:ℤ) ≠ 0)] at div
  · exact (pow_dvd_pow _ (Nat.sub_le s 1)).trans (pr.pow_dvd_of_dvd_mul_right _ h div)


theorem prime_factor_bound {p s : ℕ} (hp : p.Prime) (hd : 0 < d)
    (pe : 2 < p) (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^p).im) :
    (17:ℤ)^s ≤ 4*z.re^2+1 := by
  have pr : Prime (17:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have d1 : 17 ∣ (z^p).im := (dvd_pow_self _ (by omega : s ≠ 0)).trans div
  rw [(shrink_pow z p).2] at div
  by_cases hb : 17 ∣ z.im
  · have he := drop_factor (not_double hp hz hy hb) (by omega) div
    have l := Int.le_of_dvd hy he
    have hle : (17:ℤ)^s ≤ (z.im)^2 := by
      have h' := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 17) (by omega : s ≤ (s-1)*2)
      rw [pow_mul] at h'
      exact h'.trans (pow_le_pow_left₀ (by positivity) l 2)
    rw [norm_def] at hz
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ d from hd) (sq_nonneg z.im)]
  · obtain ⟨t,_,ht,htp,ti⟩ := scalar_index hz hp.pos d1
    have tp := (hp.eq_one_or_self_of_dvd t htp).resolve_left (by
      rintro rfl; rw [pow_one] at ti; exact hb ti)
    have sv := pr.pow_dvd_of_dvd_mul_left s hb div
    have eq : (shrink z).norm = -1 := by
      simp only [shrink,norm_def]; rw [norm_def] at hz; nlinarith
    have ep := rank_three_dvd hp (by omega) eq rfl hs pe sv
    rw [ep, pow_succ _ 2, sq (shrink z), im_mul, re_mul, im_mul] at sv
    simp only [shrink,mul_one,one_mul] at sv
    rw [norm_def] at hz
    apply Int.le_of_dvd (by positivity)
    rw [show 4*z.re^2+1 = z.re*z.re + d*z.im^2+(z.re+z.re)*z.re by nlinarith]
    exact sv


theorem long_power {p s : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^p).im) (hn : (z^p).norm = -1) :
    (17:ℤ)^(3*s) ≤ 16*(z^p).re^2 := by
  have pe : 2 < p := by
    by_contra! h
    rw [show p = 2 by have := hp.two_le; omega, sq, norm_mul, hz] at hn
    contradiction
  have hl := prime_factor_bound hp hd pe hz hx hy hs div
  have lo : 4*z.re^3+3*z.re ≤ (z^p).re := by
    have h : (z^3).re = 4*z.re^3+3*z.re := by
      rw [pow_succ _ 2,sq,re_mul,re_mul,im_mul]
      rw [norm_def] at hz
      linear_combination -3*z.re*hz
    rw [← h,show p=3+(p-3) by omega,pow_add,re_mul]
    obtain ⟨rx,ry⟩ := growth hd hx hy (p-3)
    obtain ⟨a,b⟩ := growth hd hx hy 3
    have : 0 ≤ (z^(p-3)).im := le_trans (by positivity) ry
    have : 0 ≤ (z^3).im := le_trans (by positivity) b
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by omega) rx)
      (by positivity)
  rw [Nat.mul_comm,pow_mul]
  calc
    _ ≤ (4*z.re^2+1)^3 := pow_le_pow_left₀ (by positivity) hl _
    _ ≤ 16*(4*z.re^3+3*z.re)^2 := by
      have : 1 ≤ z.re := hx
      nlinarith [one_le_pow₀ this (n:=2),sq_nonneg (z.re^2),sq_nonneg (z.re^3)]
    _ ≤ _ := by gcongr

theorem no_power {s : ℕ} (hd : 0 < d)
    (hz : z.norm = -1) (hx : 0 < z.re) (hy : 0 < z.im)
    {k : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (div : (17:ℤ)^s ∣ (z^k).im)
    (hn : (z^k).norm = -1) (short : 16*(z^k).re^2 < (17:ℤ)^(3*s)) :
    k = 1 := by
  by_contra ne
  obtain ⟨p,hp,⟨m,hm⟩⟩ := Nat.exists_prime_and_dvd ne
  have pm : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ hk)
  have e : z^k = (z^m)^p := by rw [← pow_mul,mul_comm,← hm]
  rw [e] at div hn short
  have hw : (z^m).norm = -1 := by
    by_contra h
    have he : (z^m).norm = 1 := by
      have h1 : ((z^m).norm-1)*((z^m).norm+1) = 0 := by nlinarith [norm_sq_pow hz m]
      rcases mul_eq_zero.mp h1 with h1|h1 <;> omega
    have h1 (j : ℕ) : ((z^m)^j).norm = 1 := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ (z^m),Zsqrtd.norm_mul,he,ih,one_mul]
    rw [h1] at hn
    contradiction
  obtain ⟨u,v⟩ := growth hd hx hy m
  exact short.not_ge (long_power hp hd hw (by omega)
    (lt_of_lt_of_le (by positivity) v) hs div hn)


theorem minimal {s : ℕ} (hd : 1 < d) (hz : z.norm = -1)
    (hx : 0 < z.re) (hy : 0 < z.im) (hs : 2 ≤ s)
    (div : (17:ℤ)^s ∣ z.im) (short : 16*z.re^2 < (17:ℤ)^(3*s)) :
    ∃ g : Solution₁ d, IsFundamental g ∧ (g : ℤ√d) = z^2 := by
  obtain ⟨g,w,k,hg,hw,u,v,hk,hsq,e⟩ := generator hd hz hx hy
  subst z
  have ke := no_power (by omega) hw u v hk hs div hz short
  rw [ke,pow_one] at *
  exact ⟨g,hg,hsq.symm⟩

theorem short_enough {x n : ℕ} (hn : 8 ≤ n) (hx : x < 5^n) :
    16*(x:ℤ)^2 < (17:ℤ)^(3*(n/2)) := by
  have hh (s : ℕ) (hs : 4 ≤ s) : 16*((5:ℤ)^(2*s+1))^2 < 17^(3*s) := by
    induction s,hs using Nat.le_induction with
    | base => decide
    | succ s _ ih =>
      rw [show 2*(s+1)+1=2*s+1+2 by omega, pow_add, mul_pow,
        show 3*(s+1)=3*s+3 by omega,pow_add (17:ℤ)]
      nlinarith [show 0 < (17:ℤ)^(3*s) by positivity]
  apply lt_of_le_of_lt _ (hh (n/2) (by omega))
  have he : (x:ℤ) ≤ 5^n := by exact_mod_cast hx.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (he.trans (pow_le_pow_right₀ (by decide) (by omega))) 2) (by decide)


open Weight Finset Real

theorem gcd_small {D g : ℕ} (hd : Squarefree D) (h : g^2 ∣ 2^2*D) : g ≤ 2 := by
  let c := g.gcd 2
  have cp : 0 < c := Nat.gcd_pos_of_pos_right _ (by decide)
  have p : (g/c).Coprime (2/c) := Nat.coprime_div_gcd_div_gcd cp
  have d1 : c*(g/c) = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have d2 : c*(2/c) = 2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have e : (g/c)^2 ∣ (2/c)^2*D := by
    rw [← Nat.mul_dvd_mul_iff_left (pow_pos cp 2), ← mul_assoc,← mul_pow,← mul_pow,d1,d2]
    exact h
  have l := (Nat.Coprime.pow_right 2 (p.pow_left 2)).dvd_of_dvd_mul_left e
  have t := Nat.isUnit_iff.mp (hd (g/c) (by rwa [← sq]))
  have le := Nat.le_of_dvd (by decide : 0 < 2) (show c ∣ 2 from Nat.gcd_dvd_right _ _)
  rw [t,mul_one] at d1
  omega

theorem first_coord {D : ℕ} {a : ℤ} (hd : Squarefree D) (s : Reduced (D:ℤ) a) :
    (triple s).1 ≤ 2 := by
  obtain ⟨f,r,h⟩ : ∃ f r, Encodes s (triple s) f r := (enc s).choose_spec
  let g := (triple s).1
  have l : g ∣ (triple s).1*(triple s).2.1 := dvd_mul_right _ _
  have b : g ∣ f := by unfold g; rw [← h.gcd]; exact Nat.gcd_dvd_right _ _
  have q : g^2 ∣ s.q.toNat := by rw [← h.eq,sq]; exact mul_dvd_mul l b
  have qi : (g:ℤ)^2 ∣ s.q := by
    have u := Int.natCast_dvd_natCast.mpr q
    rwa [Nat.cast_pow,Int.toNat_of_nonneg s.pos.le] at u
  have hi : (g:ℤ) ∣ 2*s.p := by
    have l' := (Int.natCast_dvd_natCast.mpr l).trans h.left
    have b' := (Int.natCast_dvd_natCast.mpr b).trans h.right
    simpa only [sub_add_add_cancel,← two_mul] using dvd_add l' b'
  have v : (g:ℤ)^2 ∣ (2:ℤ)^2 * (D:ℤ) := by
    have h1 := dvd_mul_of_dvd_right (qi.trans s.factor) ((2:ℤ)^2)
    have h2 := pow_dvd_pow_of_dvd hi 2
    rw [show (2:ℤ)^2 * (D:ℤ) = 2^2 * ((D:ℤ)-s.p^2)+(2*s.p)^2 by ring]
    exact dvd_add h1 h2
  apply gcd_small hd
  exact_mod_cast v


def small_box (B : ℕ) := Icc 1 2 ×ˢ (Icc 1 B ×ˢ Icc 1 B)

theorem smaller_fee (B : ℕ) (h : 0 < B) :
    ∑ c ∈ small_box B, fee B c ≤ B*(1+log B)*(3/2) := by
  have b : 0 < (B:ℝ) := by positivity
  have harm : ∑ i ∈ Icc 1 B, (i:ℝ)⁻¹ ≤ 1+log B := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
      using harmonic_le_one_add_log B
  unfold small_box
  simp only [sum_product]
  calc
    _ ≤ ∑ i ∈ Icc (1:ℕ) 2, ∑ j ∈ Icc 1 B, (B:ℝ)*(i:ℝ)⁻¹*(j:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have ip : 0 < i := (mem_Icc.mp hi).1
      have jp : 0 < j := (mem_Icc.mp hj).1
      have ss := (sum_cost_aux (B/(i:ℝ)/j) (by positivity) B).1
      simpa only [fee,cost,mass,Nat.cast_mul,div_eq_mul_inv,
        mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using ss
    _ = (B:ℝ)*(∑ i ∈ Icc 1 B, (i:ℝ)⁻¹)*(3/2) := by
      rw [show Icc (1:ℕ) 2 = {1,2} by decide]
      simp [← Finset.mul_sum]; ring
    _ ≤ _ := by gcongr

theorem small_unit {D : ℕ} {a : ℤ} (ha : 0 < a) (hl : a^2 < (D:ℤ))
    (hu : (D:ℤ) < (a+1)^2) (hd : Squarefree D) :
    let B := 2*a.toNat+1
    ∃ w : ℤ√(D:ℤ), 0 < w.re ∧ 0 < w.im ∧ w.norm^2=1 ∧ log (size a w) ≤ B*(1+log B)*(3/2) := by
  let B := 2*a.toNat+1
  obtain ⟨n,pn,e,hi⟩ := first_period hl hu (start ha D)
  obtain ⟨w,hw,hy,l⟩ := orbit_cost ha hl hu n
  rw [e] at hw
  refine ⟨w,hw.re,hy pn,by simpa [start] using hw.norm,l.trans ?_⟩
  let f := fun i => triple ((step hl hu)^[i] (start ha D))
  have sub : (range n).image f ⊆ small_box B := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    let s := (step hl hu)^[i] (start ha D)
    obtain ⟨m,k⟩ := mem_product.mp (in_box s).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp m).1,first_coord hd s⟩,k⟩
  apply le_trans _ (smaller_fee B (by unfold B; omega))
  rw [← sum_image (f:=fee B) (g:=f) hi]
  exact sum_le_sum_of_subset_of_nonneg sub (by intros; exact le_max_left _ _)


theorem squarefree_height {x D n y : ℕ} (hp : 0 < x) (hn : 8 ≤ n)
    (hx : x < 5^n) (hD : Squarefree D) (hy : 17^(n/2) ∣ y)
    (eq : x^2+1 = D*y^2) :
    let B := 2*D.sqrt+1
    (↑(n/2:ℕ):ℝ)*log 17 ≤ B*(1+log B)*(3/2) := by
  let z : ℤ√(D:ℤ) := ⟨x,y⟩
  have hx' : 0 < z.re := Int.natCast_pos.mpr hp
  have he : (x:ℤ)^2+1 = (D:ℤ)*(y:ℤ)^2 := by exact_mod_cast eq
  have hz : z.norm = -1 := by
    simp only [z,norm_def]; nlinarith
  have yp : 0 < y := by
    by_contra! h
    rw [show y=0 by omega] at eq
    simp at eq
  have hd : 1 < (D:ℤ) := by
    by_contra! h
    have hn : D ≤ 1 := by omega
    interval_cases D
    · simp at eq
    · rw [one_mul] at eq
      have : x < y := by nlinarith
      nlinarith
  obtain ⟨g,hg,eg⟩ := minimal hd hz hx' (Int.natCast_pos.mpr yp)
    (show 2 ≤ n/2 by omega) (show (17:ℤ)^(n/2) ∣ (y:ℤ) by exact_mod_cast hy)
    (short_enough hn hx)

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
  have lo : ((17:ℤ)^(n/2))^2 ≤ g.x := by
    change _ ≤ (g:ℤ√(D:ℤ)).re
    rw [eg,sq z,re_mul]
    simp only [z]
    have low : (17:ℤ)^(n/2) ≤ (y:ℤ) := by exact_mod_cast Nat.le_of_dvd yp hy
    nlinarith [mul_le_mul_of_nonneg_right hd.le (sq_nonneg (y:ℤ)),
      pow_le_pow_left₀ (by positivity) low 2]
  obtain ⟨w,wx,wy,wn,l⟩ := small_unit ha h₁ h₂ hD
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


theorem squarefree_large {x D n y : ℕ} (hp : 0 < x) (hn : 105000000 < n)
    (hx : x < 5^n) (hD : Squarefree D) (hy : 17^(n/2) ∣ y)
    (eq : x^2+1 = D*y^2) : 6250000000000 < D := by
  let B := 2*D.sqrt+1
  have h : ((n/2:ℕ):ℝ)*log 17 ≤ B*(1+log B)*(3/2) :=
    squarefree_height hp (by omega) hx hD hy eq
  by_contra! hle
  have ht : D.sqrt ≤ 2500000 :=
    (Nat.sqrt_le_sqrt hle).trans (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide)))
  have bl : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by unfold B; omega)
  have bu : (B:ℝ) ≤ 5000001 := by exact_mod_cast (show B ≤ 5000001 by unfold B; omega)
  have lo := Real.log_nonneg bl
  have hi : log B ≤ 16 := by
    apply le_trans (log_le_log (by linarith) bu)
    have e : 2.7 < exp 1 := by linarith [Real.exp_one_gt_d9]
    apply le_of_lt
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    rw [show (16:ℝ) = (↑(16:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact lt_trans (by norm_num : (5000001:ℝ)<2.7^16)
      (pow_lt_pow_left₀ e (by norm_num) (by decide))
  have hu : (B:ℝ)*(1+log B)*(3/2) ≤ 5000001*(1+16:ℝ)*(3/2) := by gcongr
  have ns : (52500000:ℝ) ≤ (↑(n/2:ℕ):ℝ) :=
    by exact_mod_cast (show 52500000 ≤ n/2 by omega)
  nlinarith [log17,h.trans hu]

end OMA.A274721.KernelBound

#print axioms OMA.A274721.KernelBound.squarefree_large
