namespace PrimeCollision
open OMA.S_oeis_a242292 Finset
set_option maxHeartbeats 0 in
theorem big_prime_lifts :
    80464 < (88607 : ℕ) ∧ Prim 38480 88607 ∧
    ¬ 88607^2 ∣ (2^38480-38480 : ℕ) ∧ 88607^2 ∣ (2^80464-80464 : ℕ) ∧
    ¬ 88607^3 ∣ (2^80464-80464 : ℕ) := by
  refine ⟨by decide,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  apply prim_by_scan (d := 16)
  · norm_num
  · decide +kernel
  · decide
  · decide +kernel

end PrimeCollision

namespace PrimeCollision

open Finset

def icoeff (B : ℕ) (D : Finset ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  (-1:ℤ)^(B-j) * (B.choose j : ℤ) * ∏ u ∈ D, ((j:ℤ)+t-u)

def isum (B : ℕ) (D : Finset ℕ) (t x y : ℤ) : ℤ :=
  ∑ j ∈ range (B+1), icoeff B D t j * x^j * y^(B-j)

theorem icoeff_shift (B : ℕ) (D : Finset ℕ) (t : ℤ) (j : ℕ) :
    ((j+1:ℕ):ℤ) * icoeff (B+1) D t (j+1) =
      ((B+1:ℕ):ℤ) * icoeff B D (t+1) j := by
  have he := congrArg (fun u : ℕ => (u:ℤ)) (Nat.add_one_mul_choose_eq B j)
  simp only [Int.natCast_mul] at he
  unfold icoeff
  rw [Nat.add_sub_add_right]
  have hprod : (∏ u ∈ D, (((j+1:ℕ):ℤ) + t - u)) = ∏ u ∈ D, ((j:ℤ) + (t+1) - u) := by
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  rw [hprod]
  linear_combination -((-1:ℤ)^(B-j) * ∏ u ∈ D, ((j:ℤ)+(t+1)-u)) * he

theorem isum_step (B : ℕ) {D : Finset ℕ} {u : ℕ} (hu : u ∉ D) (t x y : ℤ) :
    isum (B+1) (insert u D) t x y =
      (B+1:ℤ)*x*isum B D (t+1) x y + (t-u)*isum (B+1) D t x y := by
  have h : ∀ j, icoeff (B+1) (insert u D) t j =
      (j:ℤ)*icoeff (B+1) D t j + (t-u)*icoeff (B+1) D t j := by
    intro j
    unfold icoeff
    rw [prod_insert hu]
    ring
  unfold isum
  conv_lhs => simp only [h, add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ', mul_sum]
    simp only [Int.natCast_zero, zero_mul, add_zero]
    apply sum_congr rfl
    intro j _
    rw [icoeff_shift, pow_succ, Nat.add_sub_add_right, Int.natCast_add, Int.natCast_one]
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring

theorem isum_dvd (B : ℕ) (D : Finset ℕ) (t x y : ℤ) :
    (x-y)^(B-D.card) ∣ isum B D t x y := by
  induction D using Finset.induction_on generalizing B t with
  | empty =>
    have h : isum B ∅ t x y = (x-y)^B := by
      rw [sub_eq_add_neg, add_pow]
      unfold isum
      apply sum_congr rfl
      intro j _
      simp only [icoeff,prod_empty,mul_one]
      rw [show -y = -1*y by ring,mul_pow]
      ring
    simp [h]
  | @insert u D hu ih =>
    cases B with
    | zero => simp
    | succ B =>
      rw [isum_step B hu, card_insert_of_notMem hu,Nat.add_sub_add_right]
      exact dvd_add (dvd_mul_of_dvd_right (ih B _) _)
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : B-D.card ≤ B+1-D.card)).trans (ih (B+1) _)) _)

theorem icoeff_vanish {B j : ℕ} {D : Finset ℕ} (hj : j ∈ D) :
    icoeff B D 0 j = 0 := by
  unfold icoeff
  rw [prod_eq_zero hj (by simp), mul_zero]

theorem icoeff_nonzero {B j : ℕ} {D : Finset ℕ} (hj : j ∉ D) (hb : j ≤ B) :
    icoeff B D 0 j ≠ 0 := by
  unfold icoeff
  apply mul_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (by decide)) (Int.natCast_ne_zero.mpr (Nat.choose_pos hb).ne')
  apply prod_ne_zero_iff.mpr
  intro u hu
  have : j ≠ u := fun e => hj (e ▸ hu)
  simp [sub_eq_zero, this]


theorem factor_prod_size {B j : ℕ} {D : Finset ℕ} (hj : j ≤ B)
    (hd : D ⊆ range (B+1)) :
    (∏ u ∈ D, ((j:ℤ)+0-u)).natAbs ≤ B^D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert u D hu ih =>
    have hub := mem_range.mp (hd (mem_insert_self _ _))
    rw [prod_insert hu, card_insert_of_notMem hu, Int.natAbs_mul, pow_succ']
    apply Nat.mul_le_mul (by omega)
    exact ih ((subset_insert _ _).trans hd)

theorem icoeff_size {B j n : ℕ} {D : Finset ℕ} (hj : j ≤ B)
    (hd : D ⊆ range (B+1)) (hb : B ≤ n) (hn : 0 < n) (hc : D.card ≤ B) :
    (icoeff B D 0 j).natAbs ≤ 2^B*n^B := by
  unfold icoeff
  rw [Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  simp only [Int.natAbs_neg,Int.natAbs_one,one_pow,one_mul]
  exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) ((factor_prod_size hj hd).trans
    ((Nat.pow_le_pow_left hb D.card).trans (Nat.pow_le_pow_right hn hc)))



structure IGrid (n k v B H A W : ℕ) (D : Finset ℕ) (f t : ℕ → ℕ) : Prop where
  sub : D ⊆ range (B+1)
  cards : D.card + v ≤ B
  center : H ∉ D
  small : H ≤ B
  fcenter : f H = H
  tcenter : t H = 0
  valid : ∀ j ≤ B, j ∉ D → f j ≤ B ∧ t j ≤ W ∧ (j ≠ H → A < t j) ∧
    j*k+H*n = H*k + f j*n + t j

def iterm (B : ℕ) (D : Finset ℕ) (k n : ℕ) (f t : ℕ → ℕ) (j : ℕ) : ℤ :=
  icoeff B D 0 j * 2^(t j) * (k:ℤ)^(B-j) * (n:ℤ)^(f j)

def iaux (B : ℕ) (D : Finset ℕ) (k n : ℕ) (f t : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range (B+1), iterm B D k n f t j

variable {n k v B H A W L : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ}

theorem IGrid.term_bound (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hkn : k < n) (hn : n ≤ 2^L) {j : ℕ} (hj : j ≤ B) (_hd : j ∉ D) :
    (iterm B D k n f t j).natAbs ≤ 2^(B+L*B+t j+L*(B-j)+L*f j) := by
  have hc := icoeff_size hj hg.sub hb (by omega : 0 < n) (by have := hg.cards; omega)
  unfold iterm
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, show (2:ℤ).natAbs = 2 by rfl]
  simp only [pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))) le_rfl)
    (Nat.pow_le_pow_left (hkn.le.trans hn) _)) (Nat.pow_le_pow_left hn _)

theorem IGrid.center_bound (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hkn : k < n) (hn : n ≤ 2^L) :
    (iterm B D k n f t H).natAbs ≤ 2^(B+2*L*B) := by
  apply (hg.term_bound hb hkn hn hg.small hg.center).trans
  rw [hg.fcenter,hg.tcenter,show B+L*B+0+L*(B-H)+L*H = B+2*L*B by
    rw [add_assoc,← Nat.mul_add, Nat.sub_add_cancel hg.small]; ring]

theorem IGrid.size (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hkn : k < n) (hn : n ≤ 2^L) :
    (iaux B D k n f t).natAbs ≤ 2^(2*B+3*L*B+W) := by
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (2^(B+3*L*B+W)) ?_).trans ?_)
  · intro j hj
    have hj' : j ≤ B := Nat.le_of_lt_succ (mem_range.mp hj)
    by_cases hd : j ∈ D
    · simp [iterm,icoeff_vanish hd]
    apply (hg.term_bound hb hkn hn hj' hd).trans
    apply Nat.pow_le_pow_right (by decide)
    obtain ⟨hf,ht,_⟩ := hg.valid j hj' hd
    have := Nat.mul_le_mul_left L (Nat.sub_le B j)
    nlinarith only [Nat.mul_le_mul_left L hf,ht,this]
  · rw [card_range,smul_eq_mul, show 2*B+3*L*B+W = B+(B+3*L*B+W) by omega,pow_add 2 B]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self


theorem IGrid.ne_zero (hg : IGrid n k v B H A W D f t) (hb : B ≤ n)
    (hk : 0 < k) (hkn : k < n) (hn : n ≤ 2^L) (ha : B+2*L*B ≤ A) :
    iaux B D k n f t ≠ 0 := by
  let F := iterm B D k n f t
  have hz : F H ≠ 0 := by
    have hc := icoeff_nonzero hg.center hg.small
    have hn' := hk.trans hkn
    unfold F iterm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc (by positivity)) (by positivity)) (by positivity)
  have hd : (2:ℤ)^(A+1) ∣ ∑ j ∈ (range (B+1)).erase H, F j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hjh,hb'⟩ := mem_erase.mp hj
    by_cases he : j ∈ D
    · simp [F,iterm,icoeff_vanish he]
    have ht := (hg.valid j (Nat.le_of_lt_succ (mem_range.mp hb')) he).2.2.1 hjh
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (pow_dvd_pow _ ht) _) _) _
  intro he
  have hd' : (2:ℤ)^(A+1) ∣ F H := by
    apply (dvd_add_right hd).mp
    rw [sum_erase_add _ _ (mem_range.mpr (Nat.lt_succ_of_le hg.small))]
    change _ ∣ iaux B D k n f t
    rw [he]
    exact dvd_zero _
  have hd'' := Int.natAbs_dvd_natAbs.mpr hd'
  rw [Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hd''
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_of_le ha)).not_ge
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd'').trans (hg.center_bound hb hkn hn))



theorem int_exp_dvd {a p : ℕ} (h : p ∣ 2^a-a) :
    (p:ℤ) ∣ 2^a - (a:ℤ) := by
  have hd := Int.natCast_dvd_natCast.mpr h
  rw [Int.ofNat_sub Nat.lt_two_pow_self.le,Int.natCast_pow] at hd
  exact hd

theorem IGrid.modEq (hg : IGrid n k v B H A W D f t) {r : ℕ}
    (hr : r ∣ 2^n-n) :
    (2:ℤ)^(H*k)*iaux B D k n f t ≡
      2^(H*n)*isum B D 0 (2^k) k [ZMOD (r:ℤ)] := by
  have hn : (n:ℤ) ≡ 2^n [ZMOD (r:ℤ)] := Int.modEq_iff_dvd.mpr (int_exp_dvd hr)
  unfold iaux isum
  rw [mul_sum,mul_sum]
  apply Int.ModEq.sum
  intro j hj
  by_cases hd : j ∈ D
  · simp [iterm,icoeff_vanish hd]
  have he := (hg.valid j (Nat.le_of_lt_succ (mem_range.mp hj)) hd).2.2.2
  unfold iterm
  rw [← mul_assoc]
  refine ((hn.pow (f j)).mul_left _).trans ?_
  have he' : (2:ℤ)^(H*k)*2^(t j)*(2^n)^(f j) = 2^(H*n)*(2^k)^j := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    rw [mul_comm n,mul_comm k j]
    omega
  rw [show (2:ℤ)^(H*k)*(icoeff B D 0 j * 2^(t j) * (k:ℤ)^(B-j))*(2^n)^(f j) =
    (2^(H*k)*2^(t j)*(2^n)^(f j)) * (icoeff B D 0 j * (k:ℤ)^(B-j)) by ring,he']
  ring_nf
  exact Int.ModEq.refl _



theorem IGrid.dvd (hg : IGrid n k v B H A W D f t) {p : ℕ}
    (hp : p.Coprime 2) (hk : p ∣ 2^k-k) (hn : p^v ∣ 2^n-n) :
    p^v ∣ (iaux B D k n f t).natAbs := by
  have h : ((p^v:ℕ):ℤ) ∣ isum B D 0 (2^k) k := by
    rw [Int.natCast_pow]
    have hcard := hg.cards
    exact ((pow_dvd_pow _ (by omega : v ≤ B-D.card)).trans
      (pow_dvd_pow_of_dvd (int_exp_dvd hk) _)).trans (isum_dvd _ _ _ _ _)
  have hd := Int.modEq_zero_iff_dvd.mp ((hg.modEq hn).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)))
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hh
  exact ((hp.pow_left v).pow_right _).dvd_of_dvd_mul_left hh

theorem IGrid.bound (hg : IGrid n k v B H A W D f t) {p : ℕ}
    (hp : p.Coprime 2) (hk : p ∣ 2^k-k) (hn : p^v ∣ 2^n-n) (hb : B ≤ n)
    (hk' : 0 < k) (hkn : k < n) (hl : n ≤ 2^L) (ha : B+2*L*B ≤ A) :
    p^v ≤ 2^(2*B+3*L*B+W) :=
  (Nat.le_of_dvd (Int.natAbs_pos.mpr (hg.ne_zero hb hk' hkn hl ha))
    (hg.dvd hp hk hn)).trans (hg.size hb hkn hl)



theorem igrid_of_points {S : Finset ℕ} (hsub : S ⊆ range (B+1)) (hcard : v < S.card)
    (hh : H ≤ B) (hpts : ∀ j ∈ S, ∃ g w : ℕ, g ≤ B ∧ w ≤ W ∧ A < w ∧
      j*k+H*n = H*k + g*n + w) :
    ∃ D f t, IGrid n k v B H A W D f t := by
  let T := insert H S
  have ht : H ∈ T := mem_insert_self _ _
  have ht' : T ⊆ range (B+1) := insert_subset (mem_range.mpr (by omega)) hsub
  let R (j g w : ℕ) := g ≤ B ∧ w ≤ W ∧ (j ≠ H → A < w) ∧
    j*k+H*n = H*k + g*n + w ∧ (j = H → g = H ∧ w = 0)
  have he : ∀ j, ∃ g w, j ∈ T → R j g w := by
    intro j
    by_cases he : j = H
    · subst j
      exact ⟨H,0,fun _ => ⟨hh,by omega,by simp,by simp,by simp⟩⟩
    by_cases hs : j ∈ S
    · obtain ⟨g,w,hg,hw,ha,h⟩ := hpts j hs
      exact ⟨g,w,fun _ => ⟨hg,hw,fun _ => ha,h,by simp [he]⟩⟩
    exact ⟨0,0,fun h => False.elim (by simp [T,he,hs] at h)⟩
  choose f t h using he
  refine ⟨range (B+1) \ T,f,t,sdiff_subset,?_,by simp [ht],hh,
    ((h H ht).2.2.2.2 rfl).1,((h H ht).2.2.2.2 rfl).2,?_⟩
  · have := card_le_card (subset_insert H S)
    rw [card_sdiff_of_subset ht',card_range]
    have hc := card_le_card ht'
    rw [card_range] at hc
    unfold T at hc
    unfold T
    omega
  intro j hj hd
  have h1 := h j (by
    by_contra hn
    exact hd (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩))
  exact ⟨h1.1,h1.2.1,h1.2.2.1,h1.2.2.2.1⟩

theorem ibin {h q : ℕ} (hn : 0 < n) (hh : 0 < h) (hcov : n ≤ q*h) (v k : ℕ) :
    ∃ S : Finset ℕ, ∃ i₀ : ℕ, v < S.card ∧ i₀ ≤ v*q ∧
      ∀ i ∈ S, i ≤ v*q ∧ i₀*k%n ≤ i*k%n ∧ i*k%n < i₀*k%n + h := by
  let F (i : ℕ) := i*k%n/h
  have hf : ∀ i ∈ range (v*q+1), F i ∈ range q := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hh).mpr ((Nat.mod_lt _ hn).trans_le hcov))
  obtain ⟨y,_,hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (by simp [mul_comm] : (range q).card*v < (range (v*q+1)).card)
  let S := (range (v*q+1)).filter fun i => F i = y
  obtain ⟨i₀,h₀,hmin⟩ := exists_min_image S (fun i => i*k%n) (card_pos.mp (lt_of_le_of_lt v.zero_le hy))
  obtain ⟨h₀',h₀y⟩ := mem_filter.mp h₀
  refine ⟨S,i₀,hy,Nat.le_of_lt_succ (mem_range.mp h₀'),?_⟩
  intro i hi
  obtain ⟨hi',hiy⟩ := mem_filter.mp hi
  refine ⟨Nat.le_of_lt_succ (mem_range.mp hi'),hmin i hi,?_⟩
  have e₀ := Nat.div_add_mod (i₀*k%n) h
  have e := Nat.div_add_mod (i*k%n) h
  have := Nat.mod_lt (i*k%n) hh
  unfold F at h₀y hiy
  rw [h₀y] at e₀
  rw [hiy] at e
  omega


theorem shifted_grid {h q x y z w d : ℕ} (hkn : k < n) (hh : 0 < h)
    (hcov : n ≤ q*h) (hx : x ≤ 2*(v*q)) (hy : y ≤ 2*(v*q))
    (hz : z ≤ 2*(v*q)) (hw : w ≤ 2*(v*q))
    (he : x*k+w*n=y*k+z*n+d) (hd : A < d) (hd' : d ≤ A+h) :
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) A (A+2*h) D f t := by
  obtain ⟨S,i₀,hS,hi₀,hs⟩ := ibin (Nat.zero_lt_of_lt hkn) hh hcov v k
  let H := 3*(v*q)
  let J (i : ℕ) := H+x+i-(y+i₀)
  have hj (i : ℕ) : J i+(y+i₀) = H+x+i := Nat.sub_add_cancel (by unfold H; omega)
  have hsub : S.image J ⊆ range (6*(v*q)+1) := by
    intro j hj'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    have := (hs i hi).1
    apply mem_range.mpr
    unfold J H
    omega
  have hc : v < (S.image J).card := by
    rw [card_image_of_injOn]
    · exact hS
    intro a _ b _ h
    have := hj a
    have := hj b
    omega
  refine igrid_of_points hsub hc (by omega) ?_
  intro j hj'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
  obtain ⟨hie,hlo,hhi⟩ := hs i hi
  have h₀ : i₀*k/n ≤ v*q := Nat.div_le_of_le_mul
    (by rw [mul_comm n]; exact Nat.mul_le_mul hi₀ hkn.le)
  have h₁ : i*k/n ≤ v*q := Nat.div_le_of_le_mul
    (by rw [mul_comm n]; exact Nat.mul_le_mul hie hkn.le)
  let g := H+z+i*k/n-(w+i₀*k/n)
  let t := d+i*k%n-i₀*k%n
  have hlow : w+i₀*k/n ≤ H := (Nat.add_le_add hw h₀).trans (by unfold H; omega)
  have hhigh : H+z+i*k/n ≤ 6*(v*q) := (Nat.add_le_add (Nat.add_le_add_left hz H) h₁).trans (by unfold H; omega)
  have hg : g+(w+i₀*k/n) = H+z+i*k/n := Nat.sub_add_cancel (hlow.trans ((Nat.le_add_right H z).trans (Nat.le_add_right _ _)))
  have ht : t+i₀*k%n = d+i*k%n := Nat.sub_add_cancel (by omega)
  refine ⟨g,t,(Nat.sub_le _ _).trans hhigh,by omega,by omega,?_⟩
  change J i*k+H*n = H*k + g*n + t
  linear_combination k * (hj i) - n * hg - ht + he +
    Nat.div_add_mod (i₀*k) n - Nat.div_add_mod (i*k) n



theorem multiplied_grid {h q x y z w e : ℕ} (hkn : k < n) (hh : 0 < h)
    (hcov : n ≤ q*h) (hv : 0 < v) (hx : x ≤ q) (hy : y ≤ q)
    (hz : z ≤ q) (hw : w ≤ q) (he : x*k+w*n=y*k+z*n+e)
    (hlo : 16*q*L < e) (hhi : e < h) :
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  let A := 16*(v*q)*L
  let m := A/e+1
  have he' : 0 < e := by omega
  have hme : m ≤ v := (Nat.div_lt_iff_lt_mul he').mpr (by
    unfold A
    rw [show 16*(v*q)*L = v*(16*q*L) by ring]
    exact Nat.mul_lt_mul_of_pos_left hlo hv)
  have hmul (i : ℕ) (hi : i ≤ q) : m*i ≤ 2*(v*q) :=
    (Nat.mul_le_mul hme hi).trans (by omega)
  apply shifted_grid hkn hh hcov (hmul _ hx) (hmul _ hy) (hmul _ hz) (hmul _ hw) (d := m*e)
  · linear_combination m * he
  · change A < (A/e+1)*e
    rw [mul_comm]
    exact Nat.lt_mul_div_succ A he'
  · unfold m A
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hhi.le

theorem short_grid_or_related {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  have hn := hk.trans hkn
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hnL
    omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hn.trans_le hnq)
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hqL := Nat.le_mul_of_pos_right q hl
  have hqk : q < k := by nlinarith only [hek,hqL,hq]
  have hk3 : 3 ≤ k := by nlinarith only [hek,hqL,hq]
  by_cases hkh : k < h
  · right
    exact multiplied_grid hkn hh hnq hv (show 1 ≤ q from hq) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by simp) (by nlinarith only [hek,hqL,hq]) hkh
  obtain ⟨a,b,e,ha,haq,hb,hbq,he,hr⟩ := short_relation (le_of_not_gt hkh) hkn hh hnq
  by_cases hde : 16*q*L < e
  · right
    rcases hr with hr|hr
    · exact multiplied_grid hkn hh hnq hv haq (Nat.zero_le _) hbq (Nat.zero_le _)
        (by simpa using hr) hde he
    · exact multiplied_grid hkn hh hnq hv (Nat.zero_le _) haq (Nat.zero_le _) hbq
        (by simpa using hr) hde he
  have hub : 2^e*n^q < p := by
    apply lt_of_le_of_lt _ hlarge
    calc
      _ ≤ 2^e*(2^L)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL _)
      _ = 2^(e+L*q) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hde,hqL,hq])
  have hu : n^q < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e)).trans_lt hub
  have hka := (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haq)
  have hnb := Nat.pow_le_pow_right hn hbq
  have hpn' := (dvd_pow_self p hv.ne').trans hpn
  have hkp : k < p := hkn.trans ((Nat.le_self_pow hq.ne' _).trans_lt hu)
  left
  rcases hr with hr|hr
  · have h := (shift_mod (pow_congr hpk) (pow_congr hpn') hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul_left _ hnb).trans_lt hub)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (negative_shift_ne hk3 hkn hb (a := a) (e := 0) (by omega)
        (by simpa using h.symm)).elim
    exact ⟨⟨hk3,hkn,a,b,e,ha,hb,he',hr,h⟩,
      lift_shared hp hkp hk ha ((haq.trans hqk.le).trans_lt hkp) hpk hpn hr h⟩
  · exact (negative_shift_ne hk3 hkn hb hr
      ((shift_mod (pow_congr hpn') (pow_congr hpk) hr).eq_of_lt_of_lt
        (hnb.trans_lt hu) ((Nat.mul_le_mul_left _ hka).trans_lt hub))).elim



theorem lifted_power_bound {n k p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hp : p.Prime) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : p^v ∣ 2^n-n) :
    (Related n k ∧ p^v ∣ 2^k-k) ∨ p^v ≤ 2^(4*h) := by
  rcases short_grid_or_related hnL hk hkn hp hv hq hnq hlarge hpk hpn with he|⟨D,f,t,hg⟩
  · exact Or.inl he
  right
  have hlo : 2^(80*(v*q)*L) < p^v := by
    rw [show 80*(v*q)*L = (80*q*L)*v by ring,pow_mul]
    exact Nat.pow_lt_pow_left hlarge hv.ne'
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hl : 2 ≤ L := by
    by_contra! he
    have h := hnL.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : L ≤ 1))
    norm_num at h
    have : k = 1 := by omega
    rw [this] at hpk
    norm_num at hpk
    exact hp.ne_one hpk
  have hcp : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have hsmall := Nat.le_of_dvd (by decide : 0 < 2) hd
    have : 0 < 80*q*L := by positivity
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 80*q*L from this)
    omega)
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hu : p^v ≤ 2^(40*(v*q)*L+2*h) :=
    (hg.bound hcp hpk hpn (by nlinarith only [hbn,hel]) hk hkn hnL
      (by nlinarith only [hel])).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hu)
  exact hu.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hh]))

end PrimeCollision

namespace PrimeCollision
namespace ZeroGrid

open Polynomial Finset
open scoped Polynomial.Bivariate
noncomputable section

def degX (f : ℚ[X][Y]) := (Bivariate.swap f).natDegree

theorem coeff_swap (f : ℚ[X][Y]) (i j : ℕ) :
    ((Bivariate.swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add,coeff_add,hf,hg]
    | monomial m a =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp [coeff_monomial, *]

theorem degX_coeff (f : ℚ[X][Y]) (j : ℕ) : (f.coeff j).natDegree ≤ degX f := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

theorem degX_mul {f g : ℚ[X][Y]} (hf : f ≠ 0) (hg : g ≠ 0) :
    degX (f*g) = degX f + degX g := by
  unfold degX
  rw [map_mul,natDegree_mul (by simpa using hf) (by simpa using hg)]

def translate (a b : ℚ) (f : ℚ[X][Y]) : ℚ[X][Y] :=
  (f.map (taylorAlgHom a).toRingHom).comp (C (C b)*Y)

theorem translate_coeff (a b : ℚ) (f : ℚ[X][Y]) (j : ℕ) :
    (translate a b f).coeff j = taylor a (f.coeff j) * C b ^ j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold translate at *
    rw [Polynomial.map_add,add_comp,coeff_add,hf,hg,coeff_add,map_add,add_mul]
  | monomial m c =>
    unfold translate
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      mul_comp,C_comp,pow_comp,X_comp,mul_pow,← mul_assoc,← C_pow,← C_mul,coeff_C_mul_X_pow]
    by_cases he : m = j
    · subst m
      simp
    · simp [Ne.symm he]

theorem translate_eval (a b x y : ℚ) (f : ℚ[X][Y]) :
    (translate a b f).evalEval x y = f.evalEval (x+a) (b*y) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    unfold translate at *
    rw [Polynomial.map_add,add_comp,evalEval_add,hf,hg,evalEval_add]
  | monomial m c =>
    unfold translate
    rw [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
      mul_comp,C_comp,pow_comp,X_comp]
    simp [evalEval_C,taylor_eval]


theorem deg_translate (a b : ℚ) (f : ℚ[X][Y]) :
    (translate a b f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [translate_coeff,coeff_eq_zero_of_natDegree_lt hj,map_zero,zero_mul]

theorem deg_trans_coeff (a b : ℚ) (f : ℚ[X][Y]) (j : ℕ) :
    ((translate a b f).coeff j).natDegree ≤ degX f := by
  rw [translate_coeff,← C_pow]
  apply natDegree_mul_le.trans
  rw [natDegree_taylor,natDegree_C,add_zero]
  exact degX_coeff f _

theorem sylvester_bound (a b : ℚ) (f : ℚ[X][Y]) :
    (resultant f (translate a b f)).natDegree ≤ 2 * degX f * f.natDegree := by
  let g := translate a b f
  have hentry : ∀ i j, ((sylvester f g f.natDegree g.natDegree) i j).natDegree ≤ degX f := by
    intro i j
    induction j using Fin.addCases
    · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · exact deg_trans_coeff _ _ _ _
      · simp
    · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · exact degX_coeff _ _
      · simp
  rw [resultant,Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum (fun i _ => hentry (σ i) i)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  nlinarith only [Nat.mul_le_mul_right (degX f) (deg_translate a b f)]


theorem translate_not_dvd {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1)
    {f : ℚ[X][Y]} {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
    ¬ f ∣ translate a b f := by
  have hn : f ≠ 0 := by intro e; simp [e] at hi
  have hne : translate a b f ≠ 0 := by
    intro e
    have he := congrArg (fun p : ℚ[X][Y] => p.coeff i) e
    simp only [translate_coeff,coeff_zero] at he
    exact (mul_ne_zero (by simpa using hi) (pow_ne_zero _ (by simpa using hb.ne'))) he
  rintro ⟨g,hg⟩
  have hg' : g ≠ 0 := by intro e; simp [e] at hg; contradiction
  have hdeg := deg_translate a b f
  rw [hg,natDegree_mul hn hg'] at hdeg
  have hgc := eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)
  have he (r : ℕ) (hr : f.coeff r ≠ 0) : b^r = (g.coeff 0).leadingCoeff := by
    have he := translate_coeff a b f r
    rw [hg,hgc,coeff_mul_C] at he
    have hh := congrArg leadingCoeff he
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_taylor,leadingCoeff_pow,leadingCoeff_C] at hh
    exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hr) hh.symm
  exact hij (pow_right_injective₀ hb hb1 ((he i hi).trans (he j hj).symm))

theorem resultant_nonzero {b : ℚ} (a : ℚ) (hb : 0 < b) (hb1 : b ≠ 1)
    {f : ℚ[X][Y]} (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {i j : ℕ} (hi : f.coeff i ≠ 0) (hj : f.coeff j ≠ 0) (hij : i ≠ j) :
    resultant f (translate a b f) ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ := algebraMap ℚ[X] K
  have hφ := IsFractionRing.injective ℚ[X] K
  have hp := hf.isPrimitive hdeg
  have hir : Irreducible (f.map φ) :=
    (hp.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hf
  have hnd := translate_not_dvd a hb hb1 hi hj hij
  have hc : IsCoprime (f.map φ) ((translate a b f).map φ) :=
    hir.coprime_iff_not_dvd.mpr (mt (hp.dvd_iff_fraction_map_dvd_fraction_map K).mpr hnd)
  have h := resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hφ,natDegree_map_eq_of_injective hφ,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])


theorem resultant_root {x y a b : ℚ} {f : ℚ[X][Y]} (hdeg : f.natDegree ≠ 0)
    (hf : f.evalEval x y = 0) (hg : f.evalEval (x+a) (b*y) = 0) :
    (resultant f (translate a b f)).IsRoot x := by
  obtain ⟨p,q,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f (translate a b f)
    le_rfl le_rfl (Or.inl hdeg)
  have h := congrArg (evalEval x y) he
  rw [evalEval_add,evalEval_mul,evalEval_mul,translate_eval,hf,hg,evalEval_C,zero_mul,
    zero_mul,zero_add] at h
  exact h.symm

def square (m : ℕ) := range m ×ˢ range m
def xx (n : ℕ) (i : ℕ × ℕ) : ℕ := i.1 + i.2*n
def yy (n : ℕ) (i : ℕ × ℕ) : ℕ := 2^i.1 * n^i.2
def diff (m : ℕ) (u : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (u.2.1+m-u.1.1,u.2.2+m-u.1.2)
def zeros (n m : ℕ) (f : ℚ[X][Y]) : Finset (ℕ × ℕ) :=
  (square m).filter fun i => f.evalEval (xx n i : ℚ) (yy n i : ℚ) = 0

variable {n m q : ℕ} {i j : ℕ × ℕ} {f : ℚ[X][Y]}

theorem mem_square : i ∈ square m ↔ i.1 < m ∧ i.2 < m := by simp [square]

theorem xx_inj (hm : m ≤ n) (hi : i ∈ square m) (hj : j ∈ square m)
    (he : xx n i = xx n j) : i = j := by
  have hi' := (mem_square.mp hi).1
  have hj' := (mem_square.mp hj).1
  have hn : 0 < n := by omega
  have e := congrArg (· % n) he
  unfold xx at *
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (hi'.trans_le hm),Nat.mod_eq_of_lt (hj'.trans_le hm)] at e
  rw [e] at he
  exact Prod.ext e (Nat.eq_of_mul_eq_mul_right hn (Nat.add_left_cancel he))

theorem yy_pos (hn : 0 < n) (i : ℕ × ℕ) : 0 < yy n i := by unfold yy; positivity

theorem yy_le_aux (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (he : yy n i = yy n j) : i.2 ≤ j.2 := by
  by_contra! h
  have hdv : q ∣ n^(i.2-j.2) := hd.trans (dvd_pow_self _ (by omega))
  unfold yy at he
  rw [← Nat.sub_add_cancel h.le,pow_add,← mul_assoc] at he
  have hh := Nat.eq_of_mul_eq_mul_right (pow_pos hn j.2) he
  exact hq2 (hq.dvd_of_dvd_pow (hh ▸ dvd_mul_of_dvd_right hdv _ : q ∣ 2^j.1))

theorem yy_inj (hn : 0 < n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (he : yy n i = yy n j) : i = j := by
  have h := le_antisymm (yy_le_aux hn hq hd hq2 he) (yy_le_aux hn hq hd hq2 he.symm)
  unfold yy at he
  rw [h] at he
  exact Prod.ext (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right (pow_pos hn _) he)) h

theorem diff_eq {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hu : u.1 ∈ square m) (hv : v.1 ∈ square m)
    (he : diff m u = diff m v) : u.2 + v.1 = v.2 + u.1 := by
  rw [mem_square] at hu hv
  simp only [diff,Prod.mk.injEq] at he
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega


theorem xx_add (i j : ℕ × ℕ) (n : ℕ) : xx n (i+j) = xx n i + xx n j := by
  simp only [xx,Prod.fst_add,Prod.snd_add]
  ring

theorem yy_add (i j : ℕ × ℕ) (n : ℕ) : yy n (i+j) = yy n i * yy n j := by
  simp only [yy,Prod.fst_add,Prod.snd_add,pow_add]
  ring

theorem diff_coords {u v : (ℕ × ℕ) × (ℕ × ℕ)} (hn : 0 < n)
    (hu : u.1 ∈ square m) (hv : v.1 ∈ square m) (he : diff m u = diff m v) :
    (xx n v.1 : ℚ) + ((xx n u.2 : ℚ) - xx n u.1) = xx n v.2 ∧
    (yy n u.2 : ℚ) / yy n u.1 * yy n v.1 = yy n v.2 := by
  have hx := congrArg (xx n) (diff_eq hu hv he)
  have hy := congrArg (yy n) (diff_eq hu hv he)
  rw [xx_add,xx_add] at hx
  rw [yy_add,yy_add] at hy
  constructor
  · have : (xx n u.2 : ℚ) + xx n v.1 = xx n v.2 + (xx n u.1 : ℚ) := by exact_mod_cast hx
    linarith only [this]
  · rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (yy_pos hn u.1).ne')]
    exact_mod_cast hy

theorem fiber_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) (c : ℕ × ℕ) :
    ((zeros n m f).offDiag.filter fun u => diff m u = c).card ≤ 2 * degX f * f.natDegree := by
  let F := (zeros n m f).offDiag.filter fun u => diff m u = c
  have hF (u) (hu : u ∈ F) : u.1 ∈ square m ∧ u.2 ∈ square m ∧ u.1 ≠ u.2 ∧ diff m u = c := by
    obtain ⟨h,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp h
    exact ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃,hc⟩
  change F.card ≤ _
  rcases eq_empty_or_nonempty F with h|⟨u,hu⟩
  · simp [h]
  let a := (xx n u.2 : ℚ) - xx n u.1
  let b := (yy n u.2 : ℚ) / yy n u.1
  have hb : 0 < b := div_pos (by exact_mod_cast yy_pos hn _) (by exact_mod_cast yy_pos hn _)
  have hb1 : b ≠ 1 := by
    intro he
    have he1 := (div_eq_one_iff_eq (by exact_mod_cast (yy_pos hn u.1).ne')).mp he
    exact (hF u hu).2.2.1 (yy_inj hn hq hd hq2 (by exact_mod_cast he1.symm))
  let R := resultant f (translate a b f)
  have hR : R ≠ 0 := resultant_nonzero a hb hb1 hf hdeg hr hs hrs
  refine le_trans ?_ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans (sylvester_bound a b f)))
  apply card_le_card_of_injOn (fun v => (xx n v.1 : ℚ))
  · intro v hv
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    obtain ⟨he₁,he₂⟩ := diff_coords hn (hF u hu).1 (hF v hv).1
      ((hF u hu).2.2.2.trans (hF v hv).2.2.2.symm)
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots hR).mpr
    apply resultant_root hdeg (mem_filter.mp h₁).2
    unfold a b
    rw [he₁,he₂]
    exact (mem_filter.mp h₂).2
  intro v hv w hw he
  have he' : v.1 = w.1 := xx_inj hm (hF v hv).1 (hF w hw).1 (Nat.cast_injective (R := ℚ) he)
  have hsum := diff_eq (hF v hv).1 (hF w hw).1 ((hF v hv).2.2.2.trans (hF w hw).2.2.2.symm)
  rw [he'] at hsum
  exact Prod.ext he' (add_right_cancel hsum)


theorem pair_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (zeros n m f).card * (zeros n m f).card - (zeros n m f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (zeros n m f).offDiag, diff m u ∈ square (2*m) := by
    intro u hu
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hu
    have := mem_square.mp (mem_filter.mp h₂).1
    apply mem_square.mpr
    unfold diff
    constructor <;> dsimp <;> omega
  have h := card_le_mul_card_image_of_maps_to hm' _ (fun c _ => fiber_bound hn hm hq hd hq2
    hf hdeg hr hs hrs c)
  rw [offDiag_card, square,card_product,card_range] at h
  exact h.trans_eq (by ring)

theorem single_bound (hn : 0 < n) (hm : m ≤ n) (hf : f ≠ 0)
    (h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree) :
    (zeros n m f).card ≤ degX f := by
  have hlead : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have he : f = C (f.coeff f.natDegree)*Y^f.natDegree := by
    apply Polynomial.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · subst j; rfl
    · exact by_contra fun hj => ‹j ≠ f.natDegree› (h j hj)
  refine le_trans ?_ ((Multiset.toFinset_card_le (f.coeff f.natDegree).roots).trans
    ((card_roots' _).trans (degX_coeff f _)))
  apply card_le_card_of_injOn (fun i => (xx n i : ℚ))
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [he,evalEval_mul,evalEval_C,evalEval_pow,evalEval_X] at hi'
    exact Multiset.mem_toFinset.mpr ((mem_roots hlead).mpr
      ((mul_eq_zero.mp hi').resolve_right (pow_ne_zero _ (by exact_mod_cast (yy_pos hn i).ne'))))
  intro i hi j hj heq
  exact xx_inj hm (mem_filter.mp hi).1 (mem_filter.mp hj).1 (Nat.cast_injective (R := ℚ) heq)

theorem pair_arithmetic {z A B R : ℕ} (hb : 0 < B) (hp : z*z-z ≤ 8*m*m*A*B) (hr : 0 < R) :
    R*z ≤ (2*m+R)*(A+R^2*B) := by
  have hz : (z-1)^2 ≤ 8*m*m*A*B := by
    rcases z with _|z
    · simp
    rw [Nat.succ_sub_one]
    exact le_trans (show z^2 ≤ z.succ*z.succ-z.succ by
      rw [Nat.le_sub_iff_add_le (Nat.le_mul_of_pos_left _ (by omega))]
      nlinarith) hp
  have he : R*(z-1) ≤ 2*m*(A+R^2*B) := by
    apply le_of_not_gt
    intro h
    apply (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
    rw [mul_pow]
    exact (Nat.mul_le_mul_left (R^2) hz).trans (by
      nlinarith only [Nat.zero_le ((2*m*A)^2),Nat.zero_le ((2*m*R^2*B)^2)])
  have hu : R ≤ R*(A+R^2*B) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [add_mul]
  exact le_trans (show R*z ≤ R*(z-1)+R by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega))
    (Nat.add_le_add he hu)

theorem irreducible_zeros (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(zeros n m f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) ((single_bound hn hm hf.ne_zero h).trans (by omega))
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hj)
    omega
  exact pair_arithmetic hdeg (pair_bound hn hm hq hd hq2 hf hdeg.ne' hj
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem zero_bound (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(zeros n m f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : zeros n m x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (xx n i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p ha hp ih =>
    have hsub : zeros n m (p*a) ⊆ zeros n m p ∪ zeros n m a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero ha,natDegree_mul hp.ne_zero ha]
    have h₁ := irreducible_zeros hn hm hq hd hq2 hp.irreducible hr
    have h₂ := ih ha
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem grid_nonzero (hn : 0 < n) (hm : m ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ square m, f.evalEval (xx n i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : zeros n m f = square m := filter_true_of_mem h
  have hu := zero_bound hn hm hq hd hq2 hr f hf
  rw [he,square,card_product,card_range] at hu
  exact hbig.not_ge hu



end
end ZeroGrid
end PrimeCollision

namespace PrimeCollision.ZeroGrid
open Finset

def delta (d : ℕ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, f => f
  | r+1, f => delta d r (fun x => f (x+d) - f x)

theorem delta_add (d r : ℕ) (f g : ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => f y + g y) x = delta d r f x + delta d r g x := by
  induction r generalizing f g with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,delta,← ih]
    congr 2
    funext i
    ring

theorem delta_mul (d r : ℕ) (c : ℤ) (f : ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => c*f y) x = c*delta d r f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,← ih]
    simp only [mul_sub]

theorem delta_sum {ι : Type} (d r : ℕ) (s : Finset ι) (f : ι → ℕ → ℤ) (x : ℕ) :
    delta d r (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, delta d r (f i) x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    simp only [delta, ← sum_sub_distrib]
    exact ih (fun i y => f i (y+d)-f i y)

theorem delta_all {d r : ℕ} {M : ℤ} (hd : 0 < d) (f : ℕ → ℤ)
    (h : ∀ x, M ∣ delta d r f x) (hi : ∀ x < d*r, M ∣ f x) :
    ∀ x, M ∣ f x := by
  induction r generalizing f with
  | zero => exact h
  | succ r ih =>
    have he : ∀ x, M ∣ f (x+d)-f x := by
      apply ih (fun x => f (x+d)-f x) h
      intro x hx
      rw [Nat.mul_succ] at hi
      exact dvd_sub (hi _ (by omega)) (hi _ (by omega))
    intro x
    induction x using Nat.strong_induction_on with
    | h x hx =>
      by_cases hxd : x < d
      · exact hi x (hxd.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
      have hh := he (x-d)
      rw [Nat.sub_add_cancel (by omega)] at hh
      exact (dvd_sub_left (hx (x-d) (by omega))).mp hh

def basisSeq (a b x : ℕ) : ℤ := (x:ℤ)^a * 2^(x*b)

theorem basis_step (a b d x : ℕ) :
    basisSeq a b (x+d) - basisSeq a b x =
      ((2:ℤ)^(d*b)-1)*basisSeq a b x +
        ∑ i ∈ range a, ((d:ℤ)^(a-i)*(a.choose i:ℤ)*2^(d*b))*basisSeq i b x := by
  unfold basisSeq
  rw [Nat.add_mul,pow_add,Int.natCast_add,add_pow,sum_range_succ]
  simp only [Nat.sub_self,pow_zero,Nat.choose_self,Int.natCast_one,mul_one]
  rw [add_mul,sum_mul]
  have he : ∑ i ∈ range a, (x:ℤ)^i * (d:ℤ)^(a-i) * (a.choose i:ℤ) * (2^(x*b)*2^(d*b)) =
      ∑ i ∈ range a, ((d:ℤ)^(a-i)*(a.choose i:ℤ)*2^(d*b))*((x:ℤ)^i*2^(x*b)) := by
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  ring


theorem delta_dvd {p d : ℕ} (hd : (p:ℤ) ∣ 2^d-1)
    (a b w r : ℕ) (hr : a+w ≤ r) (x : ℕ) :
    (p:ℤ)^w ∣ delta d r (basisSeq a b) x := by
  induction r generalizing w a with
  | zero =>
    rw [show w = 0 by omega,pow_zero]
    exact one_dvd _
  | succ r ih =>
    rcases w with _|w
    · simp
    have hpow : (p:ℤ) ∣ 2^(d*b)-1 := by
      rw [pow_mul]
      exact hd.trans (sub_one_dvd_pow_sub_one _ _)
    rw [delta]
    simp_rw [basis_step]
    rw [delta_add,delta_mul,delta_sum]
    apply dvd_add
    · rw [pow_succ']
      exact mul_dvd_mul hpow (ih a w (by omega))
    apply dvd_sum
    intro i hi
    have := mem_range.mp hi
    rw [delta_mul]
    exact dvd_mul_of_dvd_right (ih i (w+1) (by omega)) _

abbrev Coef (T S : ℕ) := Fin T × Fin S → ℤ

def polyVal {T S : ℕ} (c : Coef T S) (x y : ℕ) : ℤ :=
  ∑ i, c i * ((x:ℤ)^(i.1.val) * (y:ℤ)^(i.2.val))

theorem poly_exp {T S : ℕ} (c : Coef T S) (x : ℕ) :
    polyVal c x (2^x) = ∑ i, c i * basisSeq i.1.val i.2.val x := by
  simp [polyVal,basisSeq,pow_mul]

theorem poly_all {T S p w d : ℕ} (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d) (c : Coef T S)
    (hi : ∀ x < d*(T+w), (p:ℤ)^w ∣ polyVal c x (2^x)) :
    ∀ x, (p:ℤ)^w ∣ polyVal c x (2^x) := by
  refine delta_all hd' (fun x => polyVal c x (2^x)) ?_ hi
  intro x
  simp_rw [poly_exp]
  rw [delta_sum]
  apply dvd_sum
  intro i _
  rw [delta_mul]
  exact dvd_mul_of_dvd_right (delta_dvd hd _ _ w _ (Nat.add_le_add_right i.1.isLt.le _) x) _



theorem poly_sub {T S : ℕ} (a b : Coef T S) (x y : ℕ) :
    polyVal (a-b) x y = polyVal a x y - polyVal b x y := by
  simp [polyVal,sub_mul,sum_sub_distrib]

theorem poly_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1)
    (hd' : 0 < d) (hcard : (p^w)^(d*(T+w)) < Z^(T*S)) :
    ∃ c : Coef T S, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ Z) ∧
      ∀ x, (p:ℤ)^w ∣ polyVal c x (2^x) := by
  have : NeZero (p^w) := ⟨(pow_pos hp _).ne'⟩
  let liftC (a : Fin T × Fin S → Fin Z) : Coef T S := fun i => ((a i).val:ℤ)
  let F (a : Fin T × Fin S → Fin Z) (i : Fin (d*(T+w))) : ZMod (p^w) :=
    (polyVal (liftC a) i.val (2^i.val) : ℤ)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod]
    exact hcard)
  refine ⟨liftC a - liftC b,?_,?_,poly_all hd hd' _ ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) i)
  · intro i
    simp only [Pi.sub_apply,liftC]
    omega
  intro x hx
  rw [poly_sub,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun he ⟨x,hx⟩

theorem poly_bound {T S x y Z X Y : ℕ} {c : Coef T S}
    (hc : ∀ i, (c i).natAbs ≤ Z) (hx : x ≤ X) (hy : y ≤ Y) (hx' : 0 < X) (hy' : 0 < Y) :
    (polyVal c x y).natAbs ≤ T*S*(Z*(X^T * Y^S)) := by
  refine (Int.natAbs_sum_le _ _).trans ((sum_le_card_nsmul _ _ (Z*(X^T*Y^S)) ?_).trans_eq ?_)
  · intro i _
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hc _) (Nat.mul_le_mul
      ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hx' i.1.isLt.le))
      ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hy' i.2.isLt.le)))
  · simp

theorem poly_mod {T S M x y z : ℕ} (c : Coef T S) (h : y ≡ z [MOD M]) :
    polyVal c x y ≡ polyVal c x z [ZMOD (M:ℤ)] := by
  apply Int.ModEq.sum
  intro i _
  exact (((Int.natCast_modEq_iff.mpr h).pow _).mul_left _).mul_left _



end PrimeCollision.ZeroGrid

namespace PrimeCollision.ZeroGrid
open Polynomial Finset
open scoped Polynomial.Bivariate
noncomputable section

variable {T S p n m w d Z R : ℕ}

def bpoly (c : Coef T S) : ℚ[X][Y] :=
  ∑ i, monomial i.2.val (monomial i.1.val (c i : ℚ))

theorem bcoeff (c : Coef T S) (j : Fin T × Fin S) :
    ((bpoly c).coeff j.2.val).coeff j.1.val = (c j : ℚ) := by
  unfold bpoly
  rw [finsetSum_coeff,finsetSum_coeff]
  rw [sum_eq_single j]
  · simp
  · intro i _ hij
    rw [coeff_monomial]
    split
    next he =>
      have hne : i.1.val ≠ j.1.val := fun h => hij (Prod.ext (Fin.ext h) (Fin.ext he))
      rw [coeff_monomial,if_neg hne]
    next => simp
  · simp

theorem bpoly_nonzero {c : Coef T S} (hc : c ≠ 0) : bpoly c ≠ 0 := by
  intro h
  apply hc
  funext j
  have := bcoeff c j
  simp [h] at this
  change c j = 0
  exact_mod_cast this.symm

theorem bpoly_X (c : Coef T S) : degX (bpoly c) ≤ T := by
  unfold degX bpoly
  rw [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [Bivariate.swap_monomial_monomial]
  exact (natDegree_monomial_le _).trans i.1.isLt.le

theorem bpoly_Y (c : Coef T S) : (bpoly c).natDegree ≤ S := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans i.2.isLt.le

theorem bpoly_eval (c : Coef T S) (x y : ℕ) :
    (bpoly c).evalEval (x:ℚ) (y:ℚ) = (polyVal c x y : ℚ) := by
  unfold bpoly polyVal
  rw [evalEval_finsetSum,Int.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial,evalEval_mul,evalEval_C,eval_monomial,evalEval_pow,evalEval_X]
  push_cast
  ring


theorem grid_congr (h : p^w ∣ 2^n-n) (i : ℕ × ℕ) :
    yy n i ≡ 2^(xx n i) [MOD p^w] := by
  have he := (Nat.modEq_iff_dvd' Nat.lt_two_pow_self.le).mpr h
  unfold xx yy
  rw [pow_add,mul_comm i.2,pow_mul]
  exact (he.pow _).mul_left _

theorem grid_upper (hn : 0 < n) (hm : m ≤ n) {i : ℕ × ℕ} (hi : i ∈ square m) :
    xx n i ≤ n^2 ∧ yy n i ≤ 2^m*n^m := by
  obtain ⟨h1,h2⟩ := mem_square.mp hi
  unfold xx yy
  constructor
  · calc
      _ ≤ n + i.2 * n := Nat.add_le_add_right (h1.le.trans hm) _
      _ = (i.2 + 1) * n := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (h2.trans_le hm)
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1.le)
      (Nat.pow_le_pow_right hn h2.le)

theorem grid_modulus_bound {q : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2) (hr : 0 < R)
    (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hcard : (p^w)^(d*(T+w)) < Z^(T*S))
    (hbig : (2*m+R)*(T + R^2*S) < R*(m*m)) (h : p^w ∣ 2^n-n) :
    p^w ≤ T*S*(Z*((n^2)^T * (2^m*n^m)^S)) := by
  obtain ⟨c,hc,hsize,he⟩ := poly_exists hp hd hd' hcard
  obtain ⟨i,hi,hi'⟩ := grid_nonzero hn hm hq hqn hq2 hr (bpoly_nonzero hc)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X c)
      (Nat.mul_le_mul_left _ (bpoly_Y c)))).trans_lt hbig)
  rw [bpoly_eval] at hi'
  have hne : polyVal c (xx n i) (yy n i) ≠ 0 := fun h0 => hi' (by rw [h0,Int.cast_zero])
  have hv := he (xx n i)
  rw [← Int.natCast_pow] at hv
  have hdv := Int.modEq_zero_iff_dvd.mp ((poly_mod (x := xx n i) c (grid_congr h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hv))
  have hdv' := Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.natAbs_natCast] at hdv'
  obtain ⟨hx,hy⟩ := grid_upper hn hm hi
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdv').trans
    (poly_bound hsize hx hy (by positivity) (by positivity))



theorem square_parameters {L : ℕ} (hs : S = 40*d*L) (hs' : 0 < S)
    (hl : 0 < L) (hr : R = 6*S) (ht : T = R^2*S) (hm : m = R^2)
    (hwt : w ≤ 16*L*T) :
    (2*m+R)*(T+R^2*S) < R*(m*m) ∧ w*(d*(T+w)) < (w/2+1)*(T*S) := by
  have ht' : 0 < T := by rw [ht,hr]; positivity
  constructor
  · rw [hm,ht,hr]
    have hp : 0 < (S:ℕ)^4 := by positivity
    nlinarith only [hp,Nat.mul_le_mul_left (S^4) (show 1 ≤ S from hs')]
  calc
    w*(d*(T+w)) ≤ (w/2+1)*2*(d*(T+w)) := Nat.mul_le_mul_right _ (by omega)
    _ < (w/2+1)*(T*S) := by
      rw [mul_assoc]
      apply Nat.mul_lt_mul_of_pos_left _ (by omega)
      have hd' : 0 < d := by by_contra! he; simp [hs,Nat.eq_zero_of_le_zero he] at hs'
      rw [hs]
      nlinarith only [Nat.mul_le_mul_left d hwt,Nat.mul_le_mul_left (d*T) hl,
        (show 0 < d*T by positivity)]

theorem square_size {L : ℕ} (hl : 0 < L) (hl' : n ≤ 2^L) (hs : 0 < S)
    (hm : 0 < m) (ht : T = m*S) :
    T*S*(Z*((n^2)^T * (2^m*n^m)^S)) ≤ Z*2^(6*L*T) := by
  have ht' : 0 < T := by rw [ht]; positivity
  have h1 : T*S ≤ 2^(2*L*T) := by
    have hs' : S ≤ T := by rw [ht]; exact Nat.le_mul_of_pos_left _ hm
    apply le_trans (Nat.mul_le_mul (Nat.lt_two_pow_self.le : T ≤ 2^T)
      (Nat.lt_two_pow_self.le : S ≤ 2^S))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [hs',Nat.le_mul_of_pos_left T hl])
  have h2 : (n^2)^T ≤ 2^(2*L*T) := by
    rw [pow_mul 2 (2*L),mul_comm 2 L,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hl' _) _
  have h3 : (2^m*n^m)^S ≤ 2^(2*L*T) := by
    rw [ht,← mul_assoc,pow_mul 2 (2*L*m),pow_mul 2 (2*L),mul_comm 2 L,pow_mul,sq,mul_pow (2^L) (2^L)]
    have hu : 2 ≤ 2^L := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L from hl)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (Nat.pow_le_pow_left hl' _)) _
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))).trans_eq ?_
  rw [show 6*L*T = 2*L*T + (2*L*T + 2*L*T) by ring, pow_add, pow_add]
  ring



theorem square_cancel {L : ℕ} (hp : p ≤ 2^L) (hl : 0 < L) (ht : 0 < T)
    (hh : p^w ≤ p^(w/2+1)*2^(6*L*T)) (hp' : 0 < p) : p^w < 2^(16*L*T) := by
  have hleft := Nat.pow_le_pow_left hh 2
  rw [sq (p^w),mul_pow,← pow_mul,← pow_mul] at hleft
  have he : p^((w/2+1)*2) ≤ p^w * 2^(2*L) := by
    rw [mul_comm 2 L,pow_mul 2 L]
    exact (Nat.pow_le_pow_right hp' (by omega : (w/2+1)*2 ≤ w+2)).trans
      (by rw [pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2))
  apply Nat.lt_of_mul_lt_mul_left (a := p^w)
  apply lt_of_le_of_lt (hleft.trans (Nat.mul_le_mul_right _ he))
  rw [mul_assoc,← pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact Nat.pow_lt_pow_right (by decide) (by nlinarith only [hl,Nat.le_mul_of_pos_right L ht])



theorem short_period_bound {q v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hp : 2 ≤ p) (hpn : p ≤ n) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*d^3*L^4) := by
  let S := 40*d*L
  let R := 6*S
  let m := R^2
  let T := m*S
  let w := min v (16*L*T)
  have hs : 0 < S := by unfold S; positivity
  have hr : 0 < R := by unfold R; positivity
  have hm : 0 < m := by unfold m; positivity
  have ht : 0 < T := by unfold T; positivity
  have hp' : 0 < p := by omega
  rw [show 36864000*d^3*L^4 = 16*L*T by unfold T m R S; ring]
  by_cases hmn : m ≤ n
  · obtain ⟨hbig,hsmall⟩ := square_parameters (d := d) (T := T) (R := R) (m := m)
      rfl hs hl rfl rfl rfl (show w ≤ 16*L*T from min_le_right _ _)
    have hc : (p^w)^(d*(T+w)) < (p^(w/2+1))^(T*S) := by
      rw [← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right hp hsmall
    have hh := grid_modulus_bound hn hmn hq hqn hq2 hr hp' hd hd' hc hbig
      ((pow_dvd_pow _ (min_le_left v (16*L*T))).trans h)
    have hw := square_cancel (hpn.trans hnL) hl ht (hh.trans
      (square_size hl hnL hs hm rfl)) hp'
    have hw' : w < 16*L*T := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left hp w).trans_lt hw)
    have hwe : w = v := by unfold w at *; omega
    rwa [hwe] at hw
  · have hu : n < 16*L*T := (lt_of_not_ge hmn).trans_le ((Nat.le_mul_of_pos_right m hs).trans
      (Nat.le_mul_of_pos_left _ (by positivity)))
    exact ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h).trans
      (Nat.sub_le _ _)).trans_lt (Nat.pow_lt_pow_right (by decide) hu)



theorem power_of_two_case {j v : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 2^d-1) (hd' : 0 < d) (hn : n = 2^j) (h : p^v ∣ 2^n-n) :
    p^v ≤ (2^d-1)*(n-j) := by
  have hnj : j < n := hn.symm ▸ Nat.lt_two_pow_self
  have he : 2^n-n = 2^j*(2^(n-j)-1) := by
    rw [Nat.mul_sub,mul_one,← pow_add,Nat.add_sub_of_le hnj.le,← hn]
  have hnp : ¬ p ∣ 2 := fun e => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp e).symm
  rw [he] at h
  have hh := (((hp.coprime_iff_not_dvd.mpr hnp).pow_left v).pow_right j).dvd_of_dvd_mul_left h
  have h1 : p^v ∣ (2^d)^(n-j)-1^(n-j) := by
    rw [one_pow,← pow_mul,mul_comm d,pow_mul]
    exact hh.trans (Nat.sub_one_dvd_pow_sub_one _ _)
  have : Fact p.Prime := ⟨hp⟩
  have hx : 1 < 2^d := Nat.one_lt_two_pow hd'.ne'
  have hnj' := (Nat.sub_pos_of_lt hnj).ne'
  have hu := (padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hx hnj')).ne').mp h1
  rw [padicValNat.pow_sub_pow (hp.odd_of_ne_two hp2) hx hd (fun h => hnp (hp.dvd_of_dvd_pow h))
    hnj'] at hu
  apply (Nat.pow_le_pow_right hp.pos hu).trans
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.sub_pos_of_lt hx) pow_padicValNat_dvd)
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hnj) pow_padicValNat_dvd)

theorem period_bound {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2^d-1)
    (hd' : 0 < d) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*d^3*L^4) := by
  by_cases hn' : ∃ j : ℕ, n = 2^j
  · obtain ⟨j,hj⟩ := hn'
    have hdl : d + L < 36864000*d^3*L^4 := by
      have hu : d*L ≤ d^3*L^4 := Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
        (Nat.le_self_pow (by decide) _)
      have hv := Nat.le_mul_of_pos_left L hd'
      have hw := Nat.le_mul_of_pos_right d hl
      rw [mul_assoc]
      omega
    apply lt_of_le_of_lt (power_of_two_case hp hp2 hd hd' hj h)
    exact (Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hnL)).trans_lt
      (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) hdl)
  have hw : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ∣ 2 := by
    by_contra! hh
    refine hn' ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hh q hq hd)).symm
  obtain ⟨q,hq,hqn,hq2⟩ := hw
  apply short_period_bound hn hl hnL hq hqn hq2 hp.two_le hpn _ hd' h
  have h' := Int.natCast_dvd_natCast.mpr hd
  rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide)),Int.natCast_pow,Int.natCast_one] at h'
  exact h'



theorem odd_prime_bound {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (h : p^v ∣ 2^n-n) :
    p^v < 2^(36864000*(p-1)^3*L^4) := by
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm
  exact period_bound hn hl hnL hp hp2 hpn
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he) (Nat.sub_pos_of_lt hp.one_lt) h

end
end PrimeCollision.ZeroGrid

namespace PrimeCollision.ZeroGrid

open Finset Polynomial
open scoped Polynomial.Bivariate
noncomputable section

variable {n d A J m q : ℕ} {i j : ℕ × ℕ} {f : ℚ[X][Y]}

def lattice (n d A J : ℕ) : Finset (ℕ × ℕ) :=
  ((range (A*d)) ×ˢ range J).filter fun i => d ∣ xx n i

theorem lat_mem : i ∈ lattice n d A J ↔ i.1 < A*d ∧ i.2 < J ∧ d ∣ xx n i := by
  simp [lattice,and_assoc]

theorem lat_sub (ha : A*d ≤ n) (hj : J ≤ n) : lattice n d A J ⊆ square n := by
  intro i hi
  obtain ⟨h1,h2,_⟩ := lat_mem.mp hi
  exact mem_square.mpr ⟨h1.trans_le ha,h2.trans_le hj⟩

theorem lat_card (hd : 0 < d) : A*J ≤ (lattice n d A J).card := by
  let r (j : ℕ) := (d-j*n%d)%d
  have hr (j : ℕ) : r j < d := Nat.mod_lt _ hd
  have hr' (j : ℕ) : d ∣ r j + j*n := by
    apply Nat.dvd_of_mod_eq_zero
    unfold r
    rw [Nat.mod_add_mod,← Nat.add_mod_mod]
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hd).le,Nat.mod_self]
  let F (i : ℕ × ℕ) := (r i.2+d*i.1,i.2)
  have h : (range A ×ˢ range J).card ≤ (lattice n d A J).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨hi,hj⟩ := mem_product.mp hi
      apply lat_mem.mpr
      dsimp [F,xx]
      refine ⟨?_,mem_range.mp hj,?_⟩
      · have he := Nat.mul_le_mul_left d (show i.1+1 ≤ A from mem_range.mp hi)
        rw [Nat.mul_succ,mul_comm d A] at he
        have := hr i.2
        omega
      · rw [add_right_comm]
        exact dvd_add (hr' _) (dvd_mul_right _ _)
    intro i _ j _ h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨h,hj⟩ := h
    rw [hj] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)) hj
  simpa using h

def deltas (n d A J : ℕ) := (lattice n d A J).offDiag.image (diff n)

theorem delta_props (ha : A*d ≤ n) (hj : J ≤ n) (hi : i ∈ deltas n d A J) :
    n < i.1+A*d ∧ i.1 < n+A*d ∧ n < i.2+J ∧ i.2 < n+J ∧
    xx n i ≡ xx n (n,n) [MOD d] := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hu
  obtain ⟨h1a,h1b,h1c⟩ := lat_mem.mp h1
  obtain ⟨h2a,h2b,h2c⟩ := lat_mem.mp h2
  refine ⟨by simp only [diff]; omega,by simp only [diff]; omega,
    by simp only [diff]; omega,by simp only [diff]; omega,?_⟩
  have e : diff n u + u.1 = (n,n) + u.2 := by
    ext <;> simp only [diff,Prod.fst_add,Prod.snd_add] <;> omega
  have he := congrArg (xx n) e
  rw [xx_add,xx_add] at he
  have h := congrArg (· % d) he
  rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd h1c,add_zero,Nat.mod_mod,
    Nat.add_mod,Nat.mod_eq_zero_of_dvd h2c,add_zero,Nat.mod_mod] at h



theorem deltas_card (ha : A*d ≤ n) (hj : J ≤ n) (hd : 0 < d) :
    (deltas n d A J).card ≤ 4*(A*J) := by
  let F (i : ℕ × ℕ) := ((i.1+A*d-n)/d,i.2+J-n)
  have h : (deltas n d A J).card ≤ (range (2*A) ×ˢ range (2*J)).card := by
    apply card_le_card_of_injOn F
    · intro i hi
      obtain ⟨h1,h2,h3,h4,_⟩ := delta_props ha hj hi
      simp only [F,mem_coe,mem_product,mem_range]
      rw [Nat.div_lt_iff_lt_mul hd,mul_assoc]
      constructor <;> omega
    intro i hi j hj' he
    obtain ⟨h1,h2,h3,h4,h5⟩ := delta_props ha hj hi
    obtain ⟨k1,k2,k3,k4,k5⟩ := delta_props ha hj hj'
    simp only [F,Prod.mk.injEq] at he
    have e : i.2 = j.2 := by omega
    have hcon : i.1 ≡ j.1 [MOD d] := by
      have h := h5.trans k5.symm
      unfold xx at h
      rw [e] at h
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h
    have hmod : (i.1+A*d-n)%d = (j.1+A*d-n)%d := by
      apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl n)
      rw [Nat.sub_add_cancel h1.le,Nat.sub_add_cancel k1.le]
      exact hcon.add_right _
    have e₁ := Nat.div_add_mod (i.1+A*d-n) d
    have e₂ := Nat.div_add_mod (j.1+A*d-n) d
    rw [he.1,hmod] at e₁
    exact Prod.ext (by omega) e
  rw [card_product,card_range,card_range] at h
  exact h.trans_eq (by ring)

def hits (n d A J : ℕ) (f : ℚ[X][Y]) :=
  (lattice n d A J).filter fun i => f.evalEval (xx n i : ℚ) (yy n i : ℚ) = 0

theorem hits_sub (ha : A*d ≤ n) (hj : J ≤ n) : hits n d A J f ⊆ zeros n n f :=
  filter_subset_filter _ (lat_sub ha hj)

theorem hits_pair (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2)
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0)
    {r s : ℕ} (hr : f.coeff r ≠ 0) (hs : f.coeff s ≠ 0) (hrs : r ≠ s) :
    (hits n d A J f).card * (hits n d A J f).card - (hits n d A J f).card ≤
      8*m*m*degX f*f.natDegree := by
  have hm' : ∀ u ∈ (hits n d A J f).offDiag, diff n u ∈ deltas n d A J := by
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
    exact mem_image.mpr ⟨u,mem_offDiag.mpr
      ⟨(mem_filter.mp h₁).1,(mem_filter.mp h₂).1,h₃⟩,rfl⟩
  have h : (hits n d A J f).offDiag.card ≤ 2*degX f*f.natDegree*(deltas n d A J).card := by
    apply card_le_mul_card_image_of_maps_to hm'
    intro c _
    apply le_trans _ (fiber_bound hn le_rfl hq hqn hq2 hf hdeg hr hs hrs c)
    apply card_le_card
    apply filter_subset_filter
    intro u hu
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hu
    exact mem_offDiag.mpr ⟨hits_sub ha hj h₁,hits_sub ha hj h₂,h₃⟩
  rw [offDiag_card] at h
  exact (h.trans (Nat.mul_le_mul_left _ (deltas_card ha hj hd))).trans_eq (by rw [hm]; ring)


theorem irreducible_hits (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hf : Irreducible f) {R : ℕ} (hr : 0 < R) :
    R*(hits n d A J f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  by_cases h : ∀ j, f.coeff j ≠ 0 → j = f.natDegree
  · exact Nat.mul_le_mul (by omega) (((card_le_card (hits_sub ha hj)).trans (single_bound hn le_rfl hf.ne_zero h)).trans (by omega))
  push Not at h
  obtain ⟨j,hcoef,hj'⟩ := h
  have hdeg : 0 < f.natDegree := by
    have := le_of_not_gt (mt coeff_eq_zero_of_natDegree_lt hcoef)
    omega
  exact pair_arithmetic hdeg (hits_pair hn ha hj hd' hm hq hd hq2 hf hdeg.ne' hcoef
    (show f.coeff f.natDegree ≠ 0 from leadingCoeff_ne_zero.mpr hf.ne_zero) hj') hr



theorem hits_bound (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (f : ℚ[X][Y]) (hf : f ≠ 0) :
    R*(hits n d A J f).card ≤ (2*m+R)*(degX f + R^2*f.natDegree) := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ x hx =>
    have he : hits n d A J x = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      exact (hx.map (evalEvalRingHom (xx n i : ℚ) (yy n i : ℚ))).ne_zero (mem_filter.mp hi).2
    simp [he]
  | h₃ a p hane hp ih =>
    have hsub : hits n d A J (p*a) ⊆ hits n d A J p ∪ hits n d A J a := by
      intro i hi
      obtain ⟨hi,hz⟩ := mem_filter.mp hi
      rw [evalEval_mul,mul_eq_zero] at hz
      exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hi,h⟩) (fun h => mem_filter.mpr ⟨hi,h⟩))
    have hu := (card_le_card hsub).trans (card_union_le _ _)
    rw [degX_mul hp.ne_zero hane,natDegree_mul hp.ne_zero hane]
    have h₁ := irreducible_hits hn ha hj hd' hm hq hd hq2 hp.irreducible hr
    have h₂ := ih hane
    exact (Nat.mul_le_mul_left R hu).trans (by rw [mul_add]; exact (Nat.add_le_add h₁ h₂).trans_eq (by ring))

theorem lattice_nonzero (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n) (hd' : 0 < d)
    (hm : A*J = m*m) (hq : q.Prime) (hd : q ∣ n)
    (hq2 : ¬ q ∣ 2) {R : ℕ} (hr : 0 < R) (hf : f ≠ 0)
    (hbig : (2*m+R)*(degX f + R^2*f.natDegree) < R*(m*m)) :
    ∃ i ∈ lattice n d A J, f.evalEval (xx n i : ℚ) (yy n i : ℚ) ≠ 0 := by
  by_contra! h
  have he : hits n d A J f = lattice n d A J := filter_true_of_mem h
  have hu := hits_bound hn ha hj hd' hm hq hd hq2 hr f hf
  rw [he] at hu
  rw [← hm] at hbig
  exact hbig.not_ge ((Nat.mul_le_mul_left R (lat_card hd')).trans hu)

end
end PrimeCollision.ZeroGrid

namespace PrimeCollision.ZeroGrid
open Finset
noncomputable section

theorem delta_at_mul (d r : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    delta 1 r (fun t => f (d*t)) x = delta d r f (d*x) := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih =>
    rw [delta,delta,← ih]
    simp only [Nat.mul_succ]

theorem poly_class {T S p w d : ℕ} (hd : (p:ℤ) ∣ 2^d-1) (c : Coef T S)
    (hi : ∀ x < T+w, (p:ℤ)^w ∣ polyVal c (d*x) (2^(d*x))) :
    ∀ x, d ∣ x → (p:ℤ)^w ∣ polyVal c x (2^x) := by
  rintro _ ⟨x,rfl⟩
  refine delta_all (r := T+w) (by decide : 0 < 1)
    (fun x => polyVal c (d*x) (2^(d*x))) ?_ (by simpa using hi) x
  intro t
  rw [delta_at_mul d _ (fun x => polyVal c x (2^x))]
  simp_rw [poly_exp]
  rw [delta_sum]
  apply dvd_sum
  intro i _
  rw [delta_mul]
  exact dvd_mul_of_dvd_right (delta_dvd hd _ _ w _ (Nat.add_le_add_right i.1.isLt.le _) _) _

theorem class_exists {T S p w d Z : ℕ} (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1)
    (hcard : (p^w)^(T+w) < Z^(T*S)) :
    ∃ c : Coef T S, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ Z) ∧
      ∀ x, d ∣ x → (p:ℤ)^w ∣ polyVal c x (2^x) := by
  have : NeZero (p^w) := ⟨(pow_pos hp _).ne'⟩
  let liftC (a : Fin T × Fin S → Fin Z) : Coef T S := fun i => ((a i).val:ℤ)
  let F (a : Fin T × Fin S → Fin Z) (i : Fin (T+w)) : ZMod (p^w) :=
    (polyVal (liftC a) (d*i.val) (2^(d*i.val)) : ℤ)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_prod]
    exact hcard)
  refine ⟨liftC a - liftC b,?_,?_,poly_class hd _ ?_⟩
  · intro h
    apply hab
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrFun (sub_eq_zero.mp h) i)
  · intro i
    simp only [Pi.sub_apply,liftC]
    omega
  intro x hx
  rw [poly_sub,← Int.natCast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
  exact congrFun he ⟨x,hx⟩


variable {n p d A J T S Z m w R c : ℕ}

theorem class_modulus_bound {q : ℕ} (hn : 0 < n) (ha : A*d ≤ n) (hj : J ≤ n)
    (hm : A*J = m*m) (hq : q.Prime) (hqn : q ∣ n) (hq2 : ¬ q ∣ 2) (hr : 0 < R)
    (hp : 0 < p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hcard : (p^w)^(T+w) < Z^(T*S))
    (hbig : (2*m+R)*(T + R^2*S) < R*(m*m)) (h : p^w ∣ 2^n-n) :
    p^w ≤ T*S*(Z*((n^2)^T * (2^(A*d)*n^J)^S)) := by
  obtain ⟨a,hc,hsize,he⟩ := class_exists hp hd hcard
  obtain ⟨i,hi,hi'⟩ := lattice_nonzero hn ha hj hd' hm hq hqn hq2 hr (bpoly_nonzero hc)
    ((Nat.mul_le_mul_left _ (Nat.add_le_add (bpoly_X a)
      (Nat.mul_le_mul_left _ (bpoly_Y a)))).trans_lt hbig)
  rw [bpoly_eval] at hi'
  have hne : polyVal a (xx n i) (yy n i) ≠ 0 := fun h0 => hi' (by rw [h0,Int.cast_zero])
  obtain ⟨h1,h2,h3⟩ := lat_mem.mp hi
  have hv := he (xx n i) h3
  rw [← Int.natCast_pow] at hv
  have hdv := Int.modEq_zero_iff_dvd.mp ((poly_mod (x := xx n i) a (grid_congr h i)).trans
    (Int.modEq_zero_iff_dvd.mpr hv))
  have hdv' := Int.natAbs_dvd_natAbs.mpr hdv
  rw [Int.natAbs_natCast] at hdv'
  have hx := (grid_upper hn le_rfl (lat_sub ha hj hi)).1
  have hy : yy n i ≤ 2^(A*d)*n^J := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h1.le)
    (Nat.pow_le_pow_right hn h2.le)
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdv').trans
    (poly_bound hsize hx hy (by positivity) (by positivity))



theorem class_size (hp : 2 ≤ p) (hc : 0 < c) (hn : n ≤ p^c) (_hs : 0 < S)
    (hj : 0 < J) (ht : T = J*S) (hy : 2^(A*d) ≤ p^(c*J)) :
    T*S*(Z*((n^2)^T * (2^(A*d)*n^J)^S)) ≤ Z*p^(6*c*T) := by
  have hp' : 0 < p := by omega
  have h1 : T*S ≤ p^(2*c*T) := by
    have hs' : S ≤ T := by rw [ht]; exact Nat.le_mul_of_pos_left _ hj
    have hn' (i : ℕ) : i ≤ p^i := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp _)
    apply le_trans (Nat.mul_le_mul (hn' T) (hn' S))
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp' (by nlinarith only [hs',Nat.le_mul_of_pos_left T hc])
  have h2 : (n^2)^T ≤ p^(2*c*T) := by
    rw [pow_mul p (2*c),mul_comm 2 c,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hn _) _
  have h3 : (2^(A*d)*n^J)^S ≤ p^(2*c*T) := by
    rw [ht,← mul_assoc,pow_mul p (2*c*J),show 2*c*J = c*J+c*J by ring,pow_add]
    have hyl : n^J ≤ p^(c*J) := by rw [pow_mul]; exact Nat.pow_le_pow_left hn J
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hy hyl) _
  refine (Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3))).trans_eq ?_
  rw [show 6*c*T = 2*c*T + (2*c*T + 2*c*T) by ring, pow_add, pow_add]
  ring

theorem class_power {q b v : ℕ} (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hq2 : ¬ q ∣ 2) (hp : 2 ≤ p) (hd : (p:ℤ) ∣ 2^d-1) (hd' : 0 < d)
    (hc : 0 < c) (hnc : n ≤ p^c) (hb : 0 < b) (hdb : 2^d ≤ p^(c*b^2))
    (h : p^v ∣ 2^n-n) : v < 36864000*c^4*b^2 := by
  let S := 40*c
  let A := (6*S)^2
  let J := A*b^2
  let R := 6*S*b
  let m := A*b
  let T := J*S
  let w := min v (16*c*T)
  have hp' : 0 < p := by omega
  have hs : 0 < S := by unfold S; positivity
  have ha : 0 < A := by unfold A; positivity
  have hj : 0 < J := by unfold J; positivity
  have hr : 0 < R := by unfold R; positivity
  have ht : 0 < T := by unfold T; positivity
  have hm : A*J = m*m := by unfold J m; ring
  have hy : 2^(A*d) ≤ p^(c*J) := by
    rw [mul_comm A d,pow_mul,show c*J = c*b^2*A by unfold J; ring,pow_mul]
    exact Nat.pow_le_pow_left hdb _
  rw [show 36864000*c^4*b^2 = 16*c*T by unfold T J A S; ring]
  by_cases hfit : A*d ≤ n ∧ J ≤ n
  · have hbig : (2*m+R)*(T+R^2*S) < R*(m*m) := by
      unfold T J m A R
      have hu := Nat.mul_le_mul_right (S^4*b^3) (show 1 ≤ S from hs)
      nlinarith only [hu,show 0 < S^4*b^3 by positivity]
    have hwt : w ≤ 16*c*T := min_le_right _ _
    have hsmall : 2*(T+w) < T*S := by
      unfold S
      nlinarith only [Nat.le_mul_of_pos_left T hc,hwt,ht]
    have hcard : (p^w)^(T+w) < (p^(w/2+1))^(T*S) := by
      rw [← pow_mul,← pow_mul]
      apply Nat.pow_lt_pow_right hp
      apply lt_of_le_of_lt (Nat.mul_le_mul_right (T+w) (by omega : w ≤ (w/2+1)*2))
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left hsmall (by omega)
    have hu := class_modulus_bound hn hfit.1 hfit.2 hm hq hqn hq2 hr hp' hd hd' hcard hbig
      ((pow_dvd_pow _ (min_le_left v (16*c*T))).trans h)
    have hv := hu.trans (class_size hp hc hnc hs hj rfl hy)
    rw [← pow_add] at hv
    have he := (Nat.pow_le_pow_iff_right hp).mp hv
    have : 0 < c*T := by positivity
    have hw : w < 16*c*T := by rw [mul_assoc 6] at he; rw [mul_assoc 16]; omega
    unfold w at hw
    omega
  have he : 2^n ≤ p^(c*J) := by
    by_cases hh : J ≤ n
    · have hdn : n < A*d := by omega
      exact (Nat.pow_le_pow_right (by decide) hdn.le).trans hy
    · exact (Nat.pow_le_pow_left hp n).trans (Nat.pow_le_pow_right hp'
        ((le_of_not_ge hh).trans (Nat.le_mul_of_pos_left _ hc)))
  have hle := ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) h).trans
    (Nat.sub_le _ _)).trans he
  have hvt := (Nat.pow_le_pow_iff_right hp).mp hle
  exact hvt.trans_lt (by
    have h1 : J ≤ T := Nat.le_mul_of_pos_right _ hs
    nlinarith only [Nat.mul_le_mul_left c h1,show 0 < c*T by positivity])



theorem period_sqrt {L : ℕ} (hl : 0 < L) (d : ℕ) :
    ∃ b : ℕ, 0 < b ∧ d < L*b^2 ∧ L*b^2 ≤ 4*(d+L) := by
  let a := Nat.sqrt (d/L)
  refine ⟨a+1,by omega,?_,?_⟩
  · rw [mul_comm L,← Nat.div_lt_iff_lt_mul hl,sq]
    exact Nat.lt_succ_sqrt _
  have he : a*a ≤ d/L := Nat.sqrt_le _
  have hd := (Nat.mul_le_mul_right L he).trans (Nat.div_mul_le_self _ _)
  have hu : (a+1)^2 ≤ 4*(a*a+1) := by nlinarith [Nat.zero_le ((a-1)^2)]
  nlinarith only [Nat.mul_le_mul_left L hu,hd]

theorem linear_period {v L : ℕ} (hn : 0 < n) (hl : 0 < L) (hnL : n ≤ 2^L)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ≤ n) (hd : p ∣ 2^d-1)
    (hd' : 0 < d) (hc : 0 < c) (hpc : 2^L ≤ p^c) (h : p^v ∣ 2^n-n) :
    p^v ≤ 2^(147456000*c^4*(d+L)) := by
  by_cases hn' : ∃ j : ℕ, n = 2^j
  · obtain ⟨j,hj⟩ := hn'
    refine (power_of_two_case hp hp2 hd hd' hj h).trans
      ((Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.sub_le _ _).trans hnL)).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))
  have hw : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ ¬ q ∣ 2 := by
    by_contra! hh
    refine hn' ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
    intro q hq hd
    exact ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp (hh q hq hd)).symm
  obtain ⟨q,hq,hqn,hq2⟩ := hw
  obtain ⟨b,hb,hdb,hb'⟩ := period_sqrt hl d
  have he : 2^d ≤ p^(c*b^2) := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) hdb.le).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left hpc _
  have h' := Int.natCast_dvd_natCast.mpr hd
  rw [Int.ofNat_sub (Nat.one_le_pow _ _ (by decide)),Int.natCast_pow,Int.natCast_one] at h'
  have hv := class_power hn hq hqn hq2 hp.two_le h' hd' hc (hnL.trans hpc) hb he h
  apply (Nat.pow_le_pow_left (hpn.trans hnL) v).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_left L hv.le,Nat.mul_le_mul_left (36864000*c^4) hb']



end
end PrimeCollision.ZeroGrid

namespace PrimeCollision
open Finset
theorem eighth_power_log {m : ℕ} (hm : 128 ≤ m) : (4*m)^8 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hu := Nat.pow_le_pow_left (show 128*(4*(m+1)) ≤ 129*(4*m) by omega) 8
    rw [mul_pow 128,mul_pow 129] at hu
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128^8)
    refine hu.trans ((Nat.mul_le_mul (by decide : 129^8 ≤ 128^8*2) ih).trans_eq ?_)
    rw [mul_assoc,pow_succ' 2 m]

theorem cube_low {m p : ℕ} (hm : 128 ≤ m) (hp : p^8 < 2^(4*m)) :
    p^3*(4*m)^4 ≤ 4^m := by
  have hp' : p^2 ≤ 2^m := by
    apply le_of_not_gt
    intro h
    have h' := Nat.pow_lt_pow_left h (by decide : (4:ℕ) ≠ 0)
    rw [← pow_mul,← pow_mul,mul_comm m] at h'
    exact h'.not_ge hp.le
  apply le_of_not_gt
  intro h
  apply (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
  rw [mul_pow,← pow_mul,← pow_mul,show 3*2 = 2*3 by rfl,pow_mul p 2]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left hp' 3) (eighth_power_log hm)).trans_eq
  rw [← pow_mul,← pow_add,show (4:ℕ) = 2^2 by rfl,← pow_mul,← pow_mul]
  congr 1
  ring

theorem low_bound {n p m : ℕ} (hm : 128 ≤ m) (hl : 4^m ≤ n) (hu : n ≤ 4^(2*m))
    (hp : p.Prime) (hpm : p ≤ 4^m) :
    p^(2^n-n).factorization p ≤ 2^(1300000000000*4^m) := by
  have hn : 0 < n := hp.pos.trans_le (hpm.trans hl)
  have h1 : 0 < 4*m := by omega
  have h2 : n ≤ 2^(4*m) := hu.trans_eq (by
    rw [show (4:ℕ) = 2^2 by rfl,← pow_mul]; congr 1; ring)
  have h3 : 4*m ≤ 4^m := by
    have he := eighth_power_log hm
    exact (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans
      (he.trans (Nat.pow_le_pow_left (by decide) _))
  rcases eq_or_ne p 2 with rfl|hp2
  · exact (two_part hn).trans (h2.trans (Nat.pow_le_pow_right (by decide)
      (h3.trans (Nat.le_mul_of_pos_left _ (by decide)))))
  by_cases h : p^8 < 2^(4*m)
  · apply (ZeroGrid.odd_prime_bound hn h1 h2 hp hp2 (hpm.trans hl)
      (Nat.ordProj_dvd _ _)).le.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_assoc]
    exact Nat.mul_le_mul (by decide)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)).trans (cube_low hm h))
  have hc := hp.coprime_iff_not_dvd.mpr (fun hd =>
    hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
  have he := (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).symm
  have hd := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp he
  apply (ZeroGrid.linear_period hn h1 h2 hp hp2 (hpm.trans hl) hd (Nat.sub_pos_of_lt hp.one_lt)
    (by decide : 0 < 8) (le_of_not_gt h) (Nat.ordProj_dvd _ _)).trans
  apply Nat.pow_le_pow_right (by decide)
  norm_num
  omega



theorem low_mass {n m : ℕ} (hm : 128 ≤ m) (hl : 4^m ≤ n) (hu : n ≤ 4^(2*m)) :
    (smallPart (2^n-n) (4^m))^m ≤ 2^(6500000000000*(4^m)^2) := by
  let S := smallPrimes (2^n-n) (4^m)
  have hsub : S ⊆ (2*4^m).primesLE := by
    intro p hp
    obtain ⟨hp,hpm⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hp⟩
  have hc : m*S.card ≤ 5*4^m := by
    have he := card_le_card hsub
    rw [Nat.primesLE_card_eq_primeCounting] at he
    exact (Nat.mul_le_mul_left _ he).trans (pi_bound m)
  unfold smallPart
  calc
    _ ≤ (∏ _p ∈ S, 2^(1300000000000*4^m))^m := by
      apply Nat.pow_le_pow_left
      apply prod_le_prod'
      intro p hp
      exact low_bound hm hl hu (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2
    _ = 2^((1300000000000*4^m)*(m*S.card)) := by rw [prod_const,← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ hc).trans_eq (by ring))

theorem low_eighth {n m : ℕ} (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) :
    (smallPart (2^n-n) (4^m))^8 < 2^n := by
  have hm' : 128 ≤ m := by omega
  have hl' : 4^m ≤ n := (Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : m ≤ 2*m-2)).trans hl.le
  have hbig : (4^m)^2 < n*16 := by
    rw [← pow_mul,mul_comm m,← Nat.sub_add_cancel (by omega : 2 ≤ 2*m),pow_add]
    exact Nat.mul_lt_mul_of_pos_right hl (by decide)
  apply lt_of_not_ge
  intro h
  have h1 := Nat.pow_le_pow_left h m
  rw [← pow_mul,← pow_mul,mul_comm 8,pow_mul _ m] at h1
  have h2 := h1.trans (Nat.pow_le_pow_left (low_mass hm' hl' hu) _)
  rw [← pow_mul] at h2
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := Nat.mul_le_mul_left n hm
  norm_num at h4
  nlinarith only [h3,h4,hbig]



theorem large_factor {n m : ℕ} (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2^n-n ∧ n < p^2 := by
  by_contra! h
  have hn : 2 ≤ n := by have := Nat.one_le_pow (2*m-2) 4 (by decide); omega
  have h1 : smallPrimes (2^n-n) (4^m) = (2^n-n).primeFactors := by
    apply filter_true_of_mem
    intro p hp
    have hle := (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).trans hu
    rw [mul_comm 2 m,pow_mul] at hle
    exact le_of_not_gt (fun he => (Nat.pow_lt_pow_left he (by decide : (2:ℕ) ≠ 0)).not_ge hle)
  have he := low_eighth hm hl hu
  unfold smallPart at he
  rw [h1,← Nat.prod_primeFactors_pow_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'] at he
  have h2 : 2^(n-1) ≤ 2^n-n := by
    have h3 : n ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (show n-1+1 ≤ 2^(n-1) from Nat.lt_two_pow_self)
    have h4 : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  apply he.not_ge
  refine le_trans ?_ (Nat.pow_le_pow_left h2 8)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)




end PrimeCollision

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

def Above (A M : ℕ) := ∀ p, p.Prime → p ∣ M → A < p

theorem Above.coprime {M A i : ℕ} (ha : Above A M) (hi : 0 < i) (hi' : i ≤ A) :
    M.Coprime i := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpi
  exact (ha _ hp hpm).not_ge ((Nat.le_of_dvd hi hpi).trans hi')

theorem into_gcd_power {M u v : ℕ} (h : M ∣ u^v) : M ∣ (u.gcd M)^v :=
  (Nat.dvd_gcd h (dvd_refl M)).trans (gcd_pow_left_dvd_pow_gcd (a := u) (b := M))

theorem composite_lift {M k n a b e v : ℕ} (hc : M.Coprime 2)
    (ha : 0 < a) (ha' : Above a M) (hM : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n)
    (hr : a*k = b*n+e) (he : k^a = 2^e * n^b) :
    M ∣ 2^k-k := by
  have hm : k^a ≡ (2^k)^a [MOD M] := by
    rw [he, ← pow_mul, mul_comm k, hr, add_comm, pow_add, mul_comm b, pow_mul]
    exact ((pow_congr hn).pow b).mul_left _
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left Nat.lt_two_pow_self.le a)).mp hm
  rw [← geom_sum₂_mul_of_ge Nat.lt_two_pow_self.le a, mul_comm] at hdiv
  refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.coprime_of_dvd ?_) hdiv
  intro p hp hpm
  have hd := hp.dvd_of_dvd_pow (hpm.trans hM)
  have hs : (∑ i ∈ range a, (2^k)^i * k^(a-1-i)) ≡
      ∑ _i ∈ range a, k^(a-1) [MOD p] := by
    apply Nat.ModEq.sum
    intro i hi
    have hi' := mem_range.mp hi
    calc
      _ ≡ k^i * k^(a-1-i) [MOD p] := ((pow_congr hd).symm.pow i).mul_right _
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ a-1)]
  rw [sum_const, card_range, smul_eq_mul] at hs
  intro hv
  have hx := (hs.dvd_iff (dvd_refl _)).mp hv
  rcases hp.dvd_mul.mp hx with h|h
  · exact (ha' p hp hpm).not_ge (Nat.le_of_dvd ha h)
  · have hd' := hp.dvd_of_dvd_pow h
    have hh := dvd_add hd hd'
    rw [Nat.sub_add_cancel Nat.lt_two_pow_self.le] at hh
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm (hp.dvd_of_dvd_pow hh)) hc

theorem IGrid.dvd_any {n k v B H A W M g : ℕ} {D : Finset ℕ} {f t : ℕ → ℕ}
    (hg : IGrid n k v B H A W D f t) (hp : M.Coprime 2) (hk : g ∣ 2^k-k)
    (hn : M ∣ 2^n-n) (hM : M ∣ g^v) :
    M ∣ (iaux B D k n f t).natAbs := by
  have h : (M:ℤ) ∣ isum B D 0 (2^k) k := by
    apply (Int.natCast_dvd_natCast.mpr hM).trans
    rw [Int.natCast_pow]
    have hcard := hg.cards
    exact ((pow_dvd_pow _ (by omega : v ≤ B-D.card)).trans
      (pow_dvd_pow_of_dvd (int_exp_dvd hk) _)).trans (isum_dvd _ _ _ _ _)
  have hd := Int.modEq_zero_iff_dvd.mp ((hg.modEq hn).trans
    (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h _)))
  have hh := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_pow,show (2:ℤ).natAbs = 2 by rfl] at hh
  exact (hp.pow_right _).dvd_of_dvd_mul_left hh

theorem composite_grid {n k M p v L q h : ℕ} (hnL : n ≤ 2^L) (hk : 0 < k) (hkn : k < n)
    (hc : M.Coprime 2) (haM : Above q M) (hM : M ∣ (2^k-k)^v) (hv : 0 < v) (hq : 0 < q) (hnq : n ≤ q*h)
    (hlarge : 2^(80*q*L) < p) (hpk : p ∣ 2^k-k) (hpn : M ∣ 2^n-n) (hpn' : p ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k ∧ M ∣ 2^k-k) ∨
    ∃ D f t, IGrid n k v (6*(v*q)) (3*(v*q)) (16*(v*q)*L) (16*(v*q)*L+2*h) D f t := by
  have hn := hk.trans hkn
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hnL
    omega
  have hh : 0 < h := Nat.pos_of_mul_pos_left (hn.trans_le hnq)
  have hek : 80*q*L < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlarge.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hpk).trans
      (Nat.sub_le _ _)))
  have hqL := Nat.le_mul_of_pos_right q hl
  have hqk : q < k := by nlinarith only [hek,hqL,hq]
  have hk3 : 3 ≤ k := by nlinarith only [hek,hqL,hq]
  by_cases hkh : k < h
  · right
    exact multiplied_grid hkn hh hnq hv (show 1 ≤ q from hq) (Nat.zero_le _)
      (Nat.zero_le _) (Nat.zero_le _) (by simp) (by nlinarith only [hek,hqL,hq]) hkh
  obtain ⟨a,b,e,ha,haq,hb,hbq,he,hr⟩ := short_relation (le_of_not_gt hkh) hkn hh hnq
  by_cases hde : 16*q*L < e
  · right
    rcases hr with hr|hr
    · exact multiplied_grid hkn hh hnq hv haq (Nat.zero_le _) hbq (Nat.zero_le _)
        (by simpa using hr) hde he
    · exact multiplied_grid hkn hh hnq hv (Nat.zero_le _) haq (Nat.zero_le _) hbq
        (by simpa using hr) hde he
  have hub : 2^e*n^q < p := by
    apply lt_of_le_of_lt _ hlarge
    calc
      _ ≤ 2^e*(2^L)^q := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnL _)
      _ = 2^(e+L*q) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith only [hde,hqL,hq])
  have hu : n^q < p := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^e)).trans_lt hub
  have hka := (Nat.pow_le_pow_left hkn.le a).trans (Nat.pow_le_pow_right hn haq)
  have hnb := Nat.pow_le_pow_right hn hbq
  left
  rcases hr with hr|hr
  · have h := (shift_mod (pow_congr hpk) (pow_congr hpn') hr).eq_of_lt_of_lt
      (hka.trans_lt hu) ((Nat.mul_le_mul_left _ hnb).trans_lt hub)
    rcases Nat.eq_zero_or_pos e with rfl|he'
    · exact (negative_shift_ne hk3 hkn hb (a := a) (e := 0) (by omega)
        (by simpa using h.symm)).elim
    have hrel : Related n k := ⟨hk3,hkn,a,b,e,ha,hb,he',hr,h⟩
    have hnqk : n ≤ q*k :=
      (Nat.le_mul_of_pos_left _ hb).trans ((by omega : b*n ≤ a*k).trans (Nat.mul_le_mul_right k haq))
    exact ⟨no_power_two_ratio hrel hub hnqk hpk hpn',hrel,
      composite_lift hc ha (fun r hr hd => haq.trans_lt (haM r hr hd)) hM hpn hr h⟩
  · exact (negative_shift_ne hk3 hkn hb hr
      ((shift_mod (pow_congr hpn') (pow_congr hpk) hr).eq_of_lt_of_lt
        (hnb.trans_lt hu) ((Nat.mul_le_mul_left _ hka).trans_lt hub))).elim






theorem group_bound {n k M v L q h : ℕ} (hnL : n ≤ 2^L) (hl : 2 ≤ L)
    (hk : 0 < k) (hkn : k < n) (hc : M.Coprime 2) (ha : Above q M)
    (hq : 0 < q) (hnq : n ≤ q*h) (hm : M ∣ (2^k-k)^v) (hn : M ∣ 2^n-n) :
    ((¬∃ j : ℕ, n = 2^j) ∧ Related n k ∧ M ∣ 2^k-k) ∨ M ≤ 2^(max (80*q*L*v) (4*h)) := by
  by_cases hu : M ≤ 2^(max (80*q*L*v) (4*h))
  · exact Or.inr hu
  have hlo : 2^(80*(v*q)*L) < M := by
    rw [show 80*(v*q)*L = 80*q*L*v by ring]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left _ _)).trans_lt (lt_of_not_ge hu)
  have hv : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hm
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hm
    exact hu (hle.trans (Nat.one_le_pow _ _ (by decide)))
  let g := (2^k-k).gcd M
  have hm' : M ∣ g^v := into_gcd_power hm
  have hgm : g ∣ M := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt Nat.lt_two_pow_self)
  have hlarge : 2^(80*q*L) < g := by
    have hgv := hlo.trans_le (Nat.le_of_dvd (pow_pos hg v) hm')
    rw [show 80*(v*q)*L = 80*q*L*v by ring,pow_mul] at hgv
    exact lt_of_not_ge (fun h => hgv.not_ge (Nat.pow_le_pow_left h _))
  have hgk : g ∣ 2^k-k := Nat.gcd_dvd_left _ _
  rcases composite_grid hnL hk hkn hc ha hm hv hq hnq hlarge hgk hn (hgm.trans hn) with
    he|⟨D,f,t,hgrid⟩
  · exact Or.inl he
  have hbn : 80*(v*q)*L < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (hlo.trans_le ((Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) hn).trans
      (Nat.sub_le _ _)))
  have hel := Nat.mul_le_mul_left (v*q) hl
  have hb : 6*(v*q) ≤ n := by nlinarith only [hbn,hel]
  have hnz := hgrid.ne_zero hb hk hkn hnL (by nlinarith only [hel])
  have hlim : M ≤ 2^(40*(v*q)*L+2*h) :=
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (hgrid.dvd_any hc hgk hn hm')).trans
      (hgrid.size hb hkn hnL)).trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hel]))
  have hh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hlo.trans_le hlim)
  exact Or.inr (hlim.trans (Nat.pow_le_pow_right (by decide) (le_max_of_le_right
    (by nlinarith only [hh]))))





open scoped Classical
noncomputable def suppliedPrimes (n A k : ℕ) : Finset ℕ :=
  (2^n-n).primeFactors.filter fun p => A < p ∧ Prim k p

noncomputable def suppliedPart (n A k : ℕ) : ℕ :=
  ∏ p ∈ suppliedPrimes n A k, p^(2^n-n).factorization p

def exponentRatio (n k p : ℕ) : ℕ :=
  ((2^n-n).factorization p-1) / (2^k-k).factorization p + 1

noncomputable def growth (n A k : ℕ) : ℕ :=
  (suppliedPrimes n A k).sup (exponentRatio n k)

theorem supplied_dvd (n A k : ℕ) : suppliedPart n A k ∣ 2^n-n := by
  let z := 2^n-n
  have he : z = ∏ p ∈ z.primeFactors, p^z.factorization p :=
    Nat.prod_primeFactors_pow_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'
  exact (prod_dvd_prod_of_subset (suppliedPrimes n A k) z.primeFactors
    (fun p => p^z.factorization p) (filter_subset _ _)).trans (dvd_of_eq he.symm)

theorem prime_supplied {n A k p : ℕ} (hp : p.Prime) (h : p ∣ suppliedPart n A k) :
    p ∈ suppliedPrimes n A k := by
  obtain ⟨q,hq,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  have hq' := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  rw [← (hq'.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hpq)]
  exact hq

theorem supplied_above (n A k : ℕ) : Above A (suppliedPart n A k) := by
  intro p hp h
  exact (mem_filter.mp (prime_supplied hp h)).2.1

theorem growth_ge {n A k p : ℕ} (hp : p ∈ suppliedPrimes n A k) :
    (2^n-n).factorization p ≤ growth n A k * (2^k-k).factorization p := by
  have hprim := (mem_filter.mp hp).2.2
  have hu : 0 < (2^k-k).factorization p :=
    (hprim.1.dvd_iff_one_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hprim.2.1
  have hlo : exponentRatio n k p ≤ growth n A k := le_sup hp
  have he := Nat.lt_mul_div_succ ((2^n-n).factorization p-1) hu
  apply le_trans _ (Nat.mul_le_mul_right _ hlo)
  rw [mul_comm]
  unfold exponentRatio
  omega

theorem supplied_power (n A k : ℕ) : suppliedPart n A k ∣ (2^k-k)^growth n A k := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hpa
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp
  have hs := prime_supplied hp ((dvd_pow_self p ha.ne').trans hpa)
  have he := (hp.pow_dvd_iff_le_factorization (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp
    (hpa.trans (supplied_dvd n A k))
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'),Nat.factorization_pow]
  exact he.trans (growth_ge hs)

theorem supplied_pos (n A k : ℕ) : 0 < suppliedPart n A k :=
  Nat.pos_of_dvd_of_pos (supplied_dvd n A k) (Nat.sub_pos_of_lt Nat.lt_two_pow_self)

open scoped Classical in
noncomputable def sourceSet (n A : ℕ) : Finset ℕ :=
  (Ico 1 n).filter fun k => (suppliedPrimes n A k).Nonempty

theorem supplied_cover {n A : ℕ} (hn : 0 < n) (h : ¬ ∃ p, Prim n p) :
    2^n-n ≤ (∏ k ∈ sourceSet n A, suppliedPart n A k)*smallPart (2^n-n) A := by
  apply cover_part (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (prod_pos fun k _ => supplied_pos n A k)
  intro p v hp ha hpn hpv
  let P := fun k : ℕ => 0 < k ∧ p ∣ 2^k-k
  have hex : ∃ k, P k := ⟨n,hn,hpn⟩
  let k := Nat.find hex
  obtain ⟨hk,hpk⟩ := Nat.find_spec hex
  have hprim : Prim k p := ⟨hp,hpk,fun i hi hik hpi => Nat.find_min hex hik ⟨hi,hpi⟩⟩
  have hkn : k < n := lt_of_le_of_ne (Nat.find_min' hex ⟨hn,hpn⟩)
    fun he => h ⟨p,he ▸ hprim⟩
  have hs : p ∈ suppliedPrimes n A k := mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,(Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne'⟩,ha,hprim⟩
  have hK : k ∈ sourceSet n A := mem_filter.mpr ⟨mem_Ico.mpr ⟨hk,hkn⟩,p,hs⟩
  exact (pow_dvd_pow _ ((hp.pow_dvd_iff_le_factorization
    (Nat.sub_pos_of_lt Nat.lt_two_pow_self).ne').mp hpv)).trans
      ((dvd_prod_of_mem (fun p => p^(2^n-n).factorization p) hs).trans
        (dvd_prod_of_mem (suppliedPart n A) hK))




theorem bit_choice {b v n A L : ℕ} (hb : b ≤ n) (hv : 0 < v) (hl : 2 ≤ L)
    (ha : n ≤ A^2) (hbig : 2048*n*L*v < b^2) :
    ∃ q h : ℕ, 0 < q ∧ q ≤ A ∧ n ≤ q*h ∧ max (80*q*L*v) (4*h) < b := by
  have hbn : 2048*n < b^2 := lt_of_le_of_lt
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans (Nat.le_mul_of_pos_right _ hv)) hbig
  have hb16 : 16 ≤ b := by nlinarith
  let h := b/8
  let q := n/h+1
  have hh : 0 < h := by unfold h; omega
  have hq : 0 < q := Nat.succ_pos _
  have hqh : n ≤ q*h := by rw [mul_comm]; exact (Nat.lt_mul_div_succ n hh).le
  have hqb : q*b ≤ 17*n := by
    have he : q*h ≤ n+h := by
      unfold q
      rw [Nat.add_mul,one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have h1 : b ≤ 16*h := by unfold h; omega
    have h2 : 8*h ≤ b := by unfold h; omega
    nlinarith only [he,h2,hb,Nat.mul_le_mul_left q h1]
  have hqA : q ≤ A := by
    have hn : 0 < n := by omega
    have h1 : q^2*n ≤ n^2 := by
      apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2048)
      have h2 := Nat.pow_le_pow_left hqb 2
      nlinarith only [h2,Nat.mul_le_mul_left (q^2) hbn.le,sq_nonneg n]
    rw [sq n] at h1
    exact le_of_not_gt (fun h => (Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)).not_ge
      ((Nat.le_of_mul_le_mul_right h1 hn).trans ha))
  refine ⟨q,h,hq,hqA,hqh,max_lt ?_ (by unfold h; omega)⟩
  apply Nat.lt_of_mul_lt_mul_right (a := b)
  nlinarith only [Nat.mul_le_mul_right (80*L*v) hqb,hbig,Nat.zero_le (n*L*v)]



noncomputable def sourceBits (n A k : ℕ) := Nat.log 2 (suppliedPart n A k) + 1

noncomputable def lightSources (n A L : ℕ) :=
  (sourceSet n A).filter fun k => sourceBits n A k ^ 2 ≤ 2048*n*L*growth n A k

theorem heavy_source {n A k L : ℕ} (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (hk : k ∈ sourceSet n A) (h : k ∉ lightSources n A L) :
    (¬ ∃ j : ℕ, n = 2^j) ∧ Related n k ∧ suppliedPart n A k ∣ 2^k-k := by
  have hbig : 2048*n*L*growth n A k < sourceBits n A k ^ 2 :=
    lt_of_not_ge (fun he => h (mem_filter.mpr ⟨hk,he⟩))
  obtain ⟨hk',p,hp⟩ := mem_filter.mp hk
  obtain ⟨hk0,hkn⟩ := mem_Ico.mp hk'
  have hpos := supplied_pos n A k
  have hb : sourceBits n A k ≤ n := by
    have he := (Nat.pow_log_le_self 2 hpos.ne').trans
      (Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (supplied_dvd n A k))
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (he.trans_lt (Nat.sub_lt (by positivity) (by omega)))
  have hv : 0 < growth n A k :=
    lt_of_lt_of_le (show 0 < exponentRatio n k p from Nat.succ_pos _) (le_sup hp)
  obtain ⟨q,h,hq,hqa,hqn,hmax⟩ := bit_choice hb hv hl ha hbig
  have hc := (supplied_above n A k).coprime (by decide : 0 < 2) ha2
  have hq' : Above q (suppliedPart n A k) := fun p hp hd => hqa.trans_lt (supplied_above n A k p hp hd)
  rcases group_bound hnL hl hk0 hkn hc hq' hq hqn (supplied_power n A k) (supplied_dvd n A k)
    with he|hle
  · exact he
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_log_le_self 2 hpos.ne').trans hle)
  unfold sourceBits at hmax
  -- Equality with the exact power of two must be excluded by oddness.
  have heq : max (80*q*L*growth n A k) (4*h) = Nat.log 2 (suppliedPart n A k) := by omega
  rw [heq] at hle
  have hp2 : 0 < Nat.log 2 (suppliedPart n A k) := by
    rw [← heq]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpow := le_antisymm hle (Nat.pow_log_le_self 2 hpos.ne')
  have hd : 2 ∣ suppliedPart n A k := hpow.symm ▸ dvd_pow_self 2 hp2.ne'
  exact ((supplied_above n A k 2 Nat.prime_two hd).not_ge ha2).elim



noncomputable def lightBits (n A L : ℕ) := ∑ k ∈ lightSources n A L, sourceBits n A k

noncomputable def growthTotal (n A : ℕ) := ∑ k ∈ sourceSet n A, growth n A k

theorem light_bits_square (n A L : ℕ) :
    (lightBits n A L)^2 ≤ 2048*n*L*(sourceSet n A).card*growthTotal n A := by
  let S := lightSources n A L
  have hsub : S ⊆ sourceSet n A := filter_subset _ _
  have hsq : (lightBits n A L)^2 ≤ S.card * ∑ k ∈ S, (sourceBits n A k)^2 := by
    simpa [lightBits,S] using sum_mul_sq_le_sq_mul_sq S (fun _ => 1) (sourceBits n A)
  have hsum : ∑ k ∈ S, (sourceBits n A k)^2 ≤ 2048*n*L*growthTotal n A := by
    unfold growthTotal
    rw [mul_sum]
    apply le_trans _ (sum_le_sum_of_subset hsub)
    exact sum_le_sum fun k hk => (mem_filter.mp hk).2
  exact (hsq.trans (Nat.mul_le_mul (card_le_card hsub) hsum)).trans_eq (by ring)

theorem growth_cover (hc : okRelations = true) {n A L : ℕ}
    (hn : 0 < n) (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (h : ¬ ∃ p, Prim n p) :
    2^n-n ≤ 2^(n/2 + lightBits n A L) * smallPart (2^n-n) A := by
  let S := lightSources n A L
  let E := sourceSet n A \ S
  have hsub : S ⊆ sourceSet n A := filter_subset _ _
  have hE (k) (hk : k ∈ E) := heavy_source hl hnL ha ha2
    (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  have hsum : 2*(∑ k ∈ E,k) ≤ n := by
    rcases E.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    exact sum_bound hc hn (hE i hi).1 (fun k hk => (hE k hk).2.1)
  have he : ∏ k ∈ E, suppliedPart n A k ≤ 2^(n/2) := by
    calc
      _ ≤ ∏ k ∈ E, 2^k := prod_le_prod' fun k hk =>
        (Nat.le_of_dvd (Nat.sub_pos_of_lt Nat.lt_two_pow_self) (hE k hk).2.2).trans (Nat.sub_le _ _)
      _ = _ := prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : ∏ k ∈ S, suppliedPart n A k ≤ 2^lightBits n A L := by
    calc
      _ ≤ ∏ k ∈ S, 2^sourceBits n A k := prod_le_prod' fun k _ =>
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (suppliedPart n A k)).le
      _ = _ := prod_pow_eq_pow_sum _ _ _
  refine (supplied_cover hn h).trans (Nat.mul_le_mul_right _ ?_)
  rw [← prod_sdiff hsub, pow_add]
  exact Nat.mul_le_mul he hs


end PrimeCollision

namespace PrimeCollision
open Finset OMA.S_oeis_a242292

theorem growth_lower (hc : okRelations = true) {n A L : ℕ}
    (hn : 8 ≤ n) (hl : 2 ≤ L) (hnL : n ≤ 2^L) (ha : n ≤ A^2)
    (ha2 : 2 ≤ A) (hsmall : (smallPart (2^n-n) A)^8 < 2^n)
    (h : ¬ ∃ p, Prim n p) :
    n < 32768*L*(sourceSet n A).card*growthTotal n A := by
  have he := growth_cover hc (by omega : 0 < n) hl hnL ha ha2 h
  have h2 : 2^(n-1) ≤ 2^n-n := by
    have h3 : n ≤ 2^(n-1) := by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      (show n-1+1 ≤ 2^(n-1) from Nat.lt_two_pow_self)
    have h4 : 2^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    omega
  have h3 := Nat.pow_le_pow_left (h2.trans he) 8
  rw [mul_pow,← pow_mul,← pow_mul] at h3
  have h4 := h3.trans_lt (Nat.mul_lt_mul_of_pos_left hsmall (by positivity))
  rw [← pow_add] at h4
  have h5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h4
  have h6 : n < 4*lightBits n A L := by omega
  have h7 := Nat.pow_lt_pow_left h6 (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow] at h7
  have h8 := h7.trans_le (Nat.mul_le_mul_left _ (light_bits_square n A L))
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  nlinarith only [h8]

theorem growth_obstruction (hc : okRelations = true) {n m : ℕ}
    (hm : 2^50 ≤ m) (hl : 4^(2*m-2) < n) (hu : n ≤ 4^(2*m)) (h : ¬ ∃ p, Prim n p) :
    n < 131072*m*(sourceSet n (4^m)).card*growthTotal n (4^m) := by
  have h1 : n ≤ 2^(4*m) := hu.trans_eq (by
    rw [show 4*m = 2*(2*m) by ring,pow_mul 2 2]; rfl)
  have h2 : n ≤ (4^m)^2 := by rw [← pow_mul,mul_comm m]; exact hu
  have h3 : 8 ≤ n := le_trans (by decide : 8 ≤ 4^2)
    ((Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ 2*m-2)).trans hl.le)
  have h4 : 2 ≤ 4^m := (show 2 ≤ 4 by decide).trans (Nat.le_self_pow (by omega) _)
  exact (growth_lower hc h3 (by omega : 2 ≤ 4*m) h1 h2 h4 (low_eighth hm hl hu) h).trans_eq (by ring)

end PrimeCollision
