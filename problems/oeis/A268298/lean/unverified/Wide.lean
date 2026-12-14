import OddDigit
open Finset OMA.S_oeis_a268298
namespace A268298

lemma eight_exp {b : ℕ} (hb : 16 ≤ b) :
    4*(12*b+1)*440^b < 6^(4*b-4) := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    rw [pow_succ,show 4*(b+1)-4=4*b-4+4 by omega,pow_add]
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 6^4))
    nlinarith [Nat.mul_le_mul_right (440^b) (by omega :
      4*(12*(b+1)+1)*440 ≤ 4*(12*b+1)*6^4)]

lemma eight_final {D l b : ℕ} (hd : 128 ≤ D) (hl : 3*D ≤ 2*l) (hu : 2*l ≤ 5*D)
    (hb : b=(D+7)/8) : 2*mag (D*l) b < mag (D*l) D := by
  have hb0 : 0 < b := by omega
  have h1 : 2*b ≤ D*l/b := (Nat.le_div_iff_mul_le hb0).mpr (Nat.mul_le_mul (by omega) (by omega))
  have h2 : D*l/b ≤ 160*b := by
    apply Nat.div_le_of_le_mul
    nlinarith [Nat.mul_le_mul (by omega : D ≤ 8*b) (by omega : l ≤ 20*b)]
  have h3 : mag (D*l) b ≤ 440^b := by
    have hm := choose_prev_upper (n := D*l/b) (c := 1) hb0 (by omega) (by omega)
    rw [one_mul] at hm
    exact hm.trans (weight_upper (p := b) (d := 1) (a := 1) (b := 159)
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by decide +kernel))
  let m := D/2
  have hm : 4*b-4 ≤ m ∧ m ≤ 4*b := by dsimp [m];omega
  have he : (3*m).choose m ≤ mag (D*l) D := by
    rw [mag_prod (by omega : 0 < D) rfl]
    apply le_trans _ (Nat.choose_le_choose _ (by omega : 3*m ≤ l))
    rw [← Nat.choose_symm (by omega : D-1 ≤ 3*m)]
    have hdis : 3*m-(D-1)=m ∨ 3*m-(D-1)=m+1 := by dsimp [m];omega
    rcases hdis with h|h
    · rw [h]
    · rw [h];exact Nat.choose_le_succ_of_lt_half_left (by omega)
  have h4 := weight_lower (p := m) (n := 3*m) (k := m) (d := 1) (a := 1) (b := 2) (c := 6)
    (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by decide)
  have h5 := (eight_exp (by omega : 16 ≤ b)).trans_le (Nat.pow_le_pow_right (by decide) hm.1)
  nlinarith [Nat.mul_le_mul (by omega : 3*m+1 ≤ 12*b+1) he,
    Nat.mul_le_mul_left (12*b+1) h3]

lemma wide_abs {D l x y : ℕ} (hd : 128 ≤ D) (hl : 3*D ≤ 2*l) (hp : x*y = D*l)
    (h : min x y = D) : |B x y| = (mag (D*l) D : ℤ) := by
  have he : |B l D| = (mag (D*l) D : ℤ) := by
    rw [mag_prod (by omega : 0 < D) rfl,B,F,F,Nat.choose_eq_zero_of_lt (by omega : D < l-1),
      Nat.cast_zero,mul_zero,sub_zero,abs_mul]
    simp
  rcases min_choice x y with hx|hy
  · have hh := hx.symm.trans h
    subst x
    have he' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp
    rw [he',show B D l = -B l D by unfold B;ring,abs_neg]
    exact he
  · have hh := hy.symm.trans h
    subst y
    rw [mul_comm x D] at hp
    rw [Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) hp]
    exact he

lemma wide_sum {α : Type*} [DecidableEq α] {D l : ℕ} (S : Finset α)
    (z : α → ℕ) (w : α → ℤ) {j : α} (hj : j ∈ S) (hj' : z j = D)
    (hd : 128 ≤ D) (hl : 3*D ≤ 2*l)
    (hu : 2*l ≤ 5*D) (hinj : Set.InjOn z ↑S) (hpos : ∀ i ∈ S, 0 < z i)
    (hsmall : ∀ i ∈ S, z i = D ∨ z i ≤ ((D+7)/8))
    (hmag : ∀ i ∈ S, |w i| = (mag (D*l) (z i) : ℤ)) :
    ∑ i ∈ S, w i ≠ 0 := by
  have hs : (S.erase j).image z ⊆ Ico 1 (((D+7)/8)+1) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',Nat.lt_succ_of_le ((hsmall i hi').resolve_left
      (fun he => hne' (hinj hi' hj (he.trans hj'.symm))))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag (D*l)) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _)),sum_Ico_succ_top (by omega : 1 ≤ ((D+7)/8))] at h1
  have hd' : 9*(((D+7)/8))^2 ≤ D*l := by
    nlinarith [Nat.mul_le_mul (by omega : 3*((D+7)/8) ≤ D) (by omega : 3*((D+7)/8) ≤ l)]
  have h2 := mag_total (by omega : 0 < ((D+7)/8)) hd'
  have h3 := eight_final hd hl hu rfl
  have hh : ∑ i ∈ S.erase j, mag (D*l) (z i) < mag (D*l) D := by omega
  intro he
  have h4 := abs_sum_le_sum_abs w (S.erase j)
  have h5 := sum_erase_add S w hj
  rw [he] at h5
  rw [eq_neg_of_add_eq_zero_left h5,abs_neg,hmag j hj,hj'] at h4
  have h6 : (∑ i ∈ S.erase j, |w i|) = ∑ i ∈ S.erase j, (mag (D*l) (z i) : ℤ) :=
    sum_congr rfl (fun i hi => hmag i (mem_of_mem_erase hi))
  rw [h6,← Nat.cast_sum] at h4
  exact (not_le_of_gt hh) (by exact_mod_cast h4)

theorem wide_gap {k M D l a₀ b₀ : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M)
    (hd : 128 ≤ D) (hP : 3^(k+1)*M = D*l) (hgap : 3*D ≤ 2*l) (hu : 2*l ≤ 5*D)
    (ha : 1 < a₀) (hab : a₀*b₀=M) (htop : min (3^(k+1)*b₀) a₀ = D)
    (h : ∀ f g : ℕ, f*g=M → 1 < f →
      min (3^(k+1)*g) f = D ∨ min (3^(k+1)*g) f ≤ ((D+7)/8)) :
    a (3^k*M) ≠ 1 := by
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal.erase (1,M)
  have hM0 : 0 < M := by omega
  have ht : 2 < t := by
    have : 0 < 3^k := by positivity
    dsimp [t];rw [pow_succ];omega
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hj : (a₀,b₀) ∈ S := mem_erase.mpr ⟨by simp [ha.ne'], Nat.mem_divisorsAntidiagonal.mpr ⟨hab,hM0.ne'⟩⟩
  have hmem {z : ℕ × ℕ} (hz : z ∈ S) : z ∈ M.divisorsAntidiagonal := mem_of_mem_erase hz
  have hpos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < t*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hmem hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hmem hz))⟩
  have hl (z : ℕ × ℕ) (hz : z ∈ S) : min (t*z.2) z.1 = D ∨ min (t*z.2) z.1 ≤ ((D+7)/8) := by
    have he := (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1
    apply h z.1 z.2 he
    have hn := (mem_erase.mp hz).1
    have hp := (hpos hz).2
    by_contra! h'
    have hu : z.1 = 1 := by omega
    rw [hu,one_mul] at he
    exact hn (Prod.ext hu he)
  intro he
  have hh := paired (k := k) hM0 h3
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM0.ne'⟩
  have h2 : B (t*M) 1 = 1 := by
    have hub := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hub
  rw [he,← sum_erase_add _ _ h1, h2] at hh
  apply wide_sum S (fun z => min (t*z.2) z.1) (fun z => B (t*z.2) z.1)
    hj htop hd hgap hu ((min_inj (by omega) ht3 h3).mono (erase_subset _ _))
    (fun z hz => lt_min (hpos hz).1 (hpos hz).2) hl
  · intro z hz
    have hp : t*z.2*z.1 = D*l := by
      rw [← hP,← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];dsimp [t];ring
    rcases hl z hz with hh|hh
    · rw [hh];exact wide_abs hd hgap hp hh
    apply abs_B_min (hpos hz).1 (hpos hz).2 hp.symm
    nlinarith [Nat.mul_le_mul (by omega : 3*min (t*z.2) z.1 ≤ D) (by omega : 3*min (t*z.2) z.1 ≤ l)]
  · exact add_right_cancel (hh.symm.trans (zero_add _).symm)


theorem prime_wide {p k s : ℕ} (hp : p.Prime) (hp17 : 17 ≤ p) (hs : 0 < s)
    (hl : 3*p ≤ 2*3^(k+1)) (hu : 3^(k+1) ≤ 2*p) :
    a (3^k*p^(2*s+1)) ≠ 1 := by
  let t := 3^(k+1)
  change t ≤ 2*p at hu
  change 3*p ≤ 2*t at hl
  have hp0 := hp.pos
  have hM := one_lt_pow₀ hp.one_lt (by omega : 2*s+1 ≠ 0)
  have h3 : ¬ 3 ∣ p^(2*s+1) := fun hd => (by omega : p ≠ 3)
    ((hp.eq_one_or_self_of_dvd 3 (Nat.prime_three.dvd_of_dvd_pow hd)).resolve_left (by decide)).symm
  have hd : 128 ≤ p^(s+1) := by
    have : 17^2 ≤ p^(s+1) := by gcongr;omega
    omega
  have he : p^(s+1)*p^s = p^(2*s+1) := by rw [← pow_add,show s+1+s=2*s+1 by omega]
  have hh := Nat.mul_le_mul_right (p^s) hl
  have hh' := Nat.mul_le_mul_right (p^s) hu
  have hD : p^(s+1) = p*p^s := pow_succ' _ _
  apply wide_gap hM h3 hd (l := t*p^s)
    (by change t*_=_;rw [← he];ring) (by nlinarith) (by nlinarith)
    (by omega : 1 < p^(s+1)) he (min_eq_right (by change p^(s+1) ≤ t*p^s;nlinarith))
  intro f g hfg hf
  obtain ⟨j,hj,hjf⟩ := (Nat.dvd_prime_pow hp).mp (show f ∣ p^(2*s+1) from ⟨g,hfg.symm⟩)
  subst f
  have hg : g=p^(2*s+1-j) := by
    apply Nat.mul_left_cancel (by positivity : 0 < p^j)
    rw [hfg,← pow_add,Nat.add_sub_of_le hj]
  change min (t*g) (p^j) = _ ∨ min (t*g) (p^j) ≤ _
  rcases lt_trichotomy j (s+1) with h|h|h
  · right
    apply (min_le_right _ _).trans
    have h1 := Nat.pow_le_pow_right hp0 (by omega : j ≤ s)
    have h2 := Nat.mul_le_mul_right (p^s) hp17
    omega
  · left
    rw [hg,h,show 2*s+1-(s+1)=s by omega]
    exact min_eq_right (by nlinarith)
  · right
    apply (min_le_left _ _).trans
    have h1 : p*g ≤ p^s := by
      rw [hg,← pow_succ']
      exact Nat.pow_le_pow_right hp0 (by omega)
    have h2 := Nat.mul_le_mul_right g hu
    have h3 := Nat.mul_le_mul_right (p^s) hp17
    rw [mul_assoc] at h2
    omega
#print axioms prime_wide
