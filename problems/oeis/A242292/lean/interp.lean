import Mathlib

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

#print axioms multiplied_grid


