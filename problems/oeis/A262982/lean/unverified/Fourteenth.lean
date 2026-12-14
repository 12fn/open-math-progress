import Thirteenth
open OMA.S_oeis_a262982 Finset
namespace Sun262982.Short
open Products Frequencies Averages Variance Residues Periods Blocks Bilinear

def U (p : ℕ) := p*(p-1)
def fat (t : ℕ) (A : Finset ℕ) := (A ×ˢ range (t^42)).image fun v => U v.1 + v.2

lemma save {c t i j : ℕ} (ht : 10^10 ≤ t) (hc : c ≤ 10^10) (h : i < j) :
    c*t^i ≤ t^j := by
  calc
    _ ≤ t*t^i := Nat.mul_le_mul_right _ (hc.trans ht)
    _ = t^(i+1) := (pow_succ' ..).symm
    _ ≤ t^j := Nat.pow_le_pow_right (by omega) h

lemma U_eq {p : ℕ} (h : 0 < p) : U p+p=p^2 := by
  rw [U,← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel h,sq]

lemma U_le (p : ℕ) : U p ≤ p^2 := by rw [U,sq];exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

lemma U_mono : Monotone U := fun _ _ h => Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

lemma U_gap {x y w : ℕ} (h : x < y) (hw : w ≤ x) : U x+w ≤ U y := by
  have hh := U_mono (show x+1 ≤ y from h)
  rw [U,Nat.add_sub_cancel] at hh
  nlinarith only [hh,U_le x,hw]

lemma U_diff {a p t : ℕ} (ha : a ≤ p) (hp : p ≤ 4*t^78) (hg : p ≤ a+t^62) :
    U p ≤ U a+8*t^140 := by
  have h₁ : p^2-a^2 ≤ 8*t^140 := by
    have he : p^2-a^2 = (p-a)*(p+a) := (Nat.sq_sub_sq p a).trans (mul_comm ..)
    rw [he]
    exact (Nat.mul_le_mul (show p-a ≤ t^62 by omega)
      (show p+a ≤ 8*t^78 by omega)).trans (le_of_eq (by ring))
  have h₂ : a^2 ≤ U a+a := by
    rcases a.eq_zero_or_pos with rfl|h
    · simp
    · rw [U_eq h]
  rcases p.eq_zero_or_pos with rfl|h
  · simp [U]
  have := U_eq h
  omega

structure Block (t a : ℕ) (P : Finset ℕ) : Prop where
  many : t^61 ≤ #P
  valid : ∀ p ∈ P, t^78 ≤ p ∧ p ≤ 4*t^78 ∧ a ≤ p ∧ p ≤ a+t^62

lemma fat_card {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    #(fat t P) = #P*t^42 := by
  have hh : t^42 ≤ t^78 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [fat,card_image_of_injOn,card_product,card_range]
  rintro ⟨p,i⟩ h ⟨q,j⟩ h' he
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨h₃,h₄⟩ := mem_product.mp h'
  have hi : i < t^42 := mem_range.mp h₂
  have hj : j < t^42 := mem_range.mp h₄
  change U p+i = U q+j at he
  rcases lt_trichotomy p q with h|h|h
  · have := U_gap h (hh.trans (hp.valid p h₁).1);omega
  · subst q;exact Prod.ext rfl (Nat.add_left_cancel he)
  · have := U_gap h (hh.trans (hp.valid q h₃).1);omega

lemma fat_mem {t a x : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t)
    (hx : x ∈ fat t P) :
    x ≤ 17*t^156 ∧ U a ≤ x ∧ x ≤ U a+9*t^140 := by
  obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  obtain ⟨_,h₃,h₄,h₅⟩ := hp.valid p h₁
  have hh : i < t^42 := mem_range.mp h₂
  have hu := U_diff h₄ h₃ h₅
  have hh' : U p ≤ 16*t^156 :=
    (U_le p).trans ((Nat.pow_le_pow_left h₃ 2).trans (le_of_eq (by ring)))
  have := U_mono h₄
  have h6 : t^42 ≤ t^140 := Nat.pow_le_pow_right (by omega) (by decide)
  have h7 : t^42 ≤ t^156 := Nat.pow_le_pow_right (by omega) (by decide)
  change U p+i ≤ _ ∧ _ ≤ U p+i ∧ U p+i ≤ _
  omega


lemma choose_modulus {t n a b : ℕ} (ht : 10^10 ≤ t) (hl : t^400 ≤ n)
    (hu : n ≤ 2*t^400) (ha : U a ≤ 17*t^156) (hb : U b ≤ 17*t^156) :
    ∃ m : ℕ, t^200 ≤ m ∧ m ≤ 4*t^200 ∧
      tri m+U a*U b ≤ n ∧ n ≤ tri m+U a*U b+m := by
  have hp := save (c := 579) (i := 312) (j := 400) ht (by decide) (by decide)
  have hp' := Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 200 ≤ 312)
  have h₁ : tri (t^200)+U a*U b ≤ n := by
    nlinarith only [tri_twice (t^200),Nat.mul_le_mul ha hb,hp,hp',hl]
  have h₂ : n ≤ tri (4*t^200) := by
    nlinarith only [tri_twice (4*t^200),hu,Nat.zero_le (t^400),Nat.zero_le (t^200)]
  obtain ⟨m,hm,h₃,h₄⟩ := floor_aux tri (by decide) (fun i => by rw [tri_succ];omega)
    (n-U a*U b) (4*t^200) (by omega)
  have h₅ : t^200 ≤ m := by
    by_contra! h
    have hh : tri (m+1) ≤ tri (t^200) := by
      have he := Nat.mul_le_mul (show m+1 ≤ t^200 from h) (Nat.add_le_add_right h 1)
      exact Nat.div_le_div_right he
    omega
  rw [tri_succ] at h₄
  exact ⟨m,h₅,hm,by omega,by omega⟩

lemma loss_product {x y a b L R : ℕ} (ha : a ≤ x) (_hb : b ≤ y)
    (hx : x ≤ a+R) (hy : y ≤ b+R) (hxl : x ≤ L) (hyl : y ≤ L) :
    x*y ≤ a*b+2*L*R := by
  have h := Nat.mul_le_mul_right y hx
  have h' := Nat.mul_le_mul_left a hy
  nlinarith only [h,h',Nat.mul_le_mul_right R hyl,Nat.mul_le_mul_right R (ha.trans hxl)]

lemma lower_shift {t m n B V W s : ℕ} (ht : 10^10 ≤ t)
    (hm : t^200 ≤ m) (h₁ : tri m+B ≤ n) (h₂ : n ≤ tri m+B+m)
    (hB : B ≤ V) (hv : V ≤ B+306*t^296)
    (hw : W ≤ V) (hv' : V ≤ W+34*t^198) (hs : s ≤ 4*t^198)
    (he : tri m+t^198+V+s ≡ n [MOD m]) :
    ∃ z, 0 < z ∧ W+tri z ≤ n ∧ n ≤ W+tri z+39*t^198 := by
  have ht' : 0 < t := by omega
  have hd : 0 < t^198 := by positivity
  have hm' : 0 < m := (by positivity : 0 < t^200).trans_le hm
  have hh : n ≤ tri m+t^198+V+s := by
    by_contra! h
    have hi := (Nat.modEq_iff_dvd' h.le).mp he
    have := Nat.le_of_dvd (by omega : 0 < n-(tri m+t^198+V+s)) hi
    omega
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hh).mp he.symm
  have hD : t^198 ≤ t^296 := Nat.pow_le_pow_right ht' (by decide)
  have hj' : m*j ≤ 311*t^296 := by omega
  have hj₁ : j ≤ 311*t^96 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^200)
    exact ((Nat.mul_le_mul_right j hm).trans hj').trans (le_of_eq (by ring))
  have hj₂ := hj₁.trans (save ht (by decide) (by decide : 96 < 98))
  have hsmall : j < m := by
    have hh := Nat.pow_lt_pow_right (by omega : 1 < t) (by decide : 98 < 200)
    omega
  have hsq : j^2 ≤ t^198 := by
    have h := Nat.pow_le_pow_left hj₂ 2
    rw [← pow_mul] at h
    exact h.trans (Nat.pow_le_pow_right ht' (by decide))
  let z := m-j
  have hz : z+j=m := Nat.sub_add_cancel hsmall.le
  have htj : 2*tri z+2*(m*j)+j=2*tri m+j^2 := by
    nlinarith only [tri_twice z,tri_twice m,hz,congrArg (fun i => i^2) hz,
      congrArg (·*j) hz]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) j
  exact ⟨z,by omega,by omega,by omega⟩


def Good (t n : ℕ) (u : ℕ × ℕ) :=
  ∃ z, 0 < z ∧ U u.1*U u.2+tri z ≤ n ∧ n ≤ U u.1*U u.2+tri z+39*t^198

noncomputable def ways (t n : ℕ) (P Q : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (P ×ˢ Q).filter (Good t n)

lemma ways_mem {t n : ℕ} {P Q : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ ways t n P Q ↔ (u.1 ∈ P ∧ u.2 ∈ Q) ∧ Good t n u := by
  classical
  simp [ways]

lemma thick_hits {t n m a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hm : t^200 ≤ m)
    (h₁ : tri m+U a*U b ≤ n) (h₂ : n ≤ tri m+U a*U b+m) :
    #(found (fat t P) (fat t Q) (t^198) m n (tri m+t^198)) ≤ #(ways t n P Q)*(t^42)^2 := by
  let S := ways t n P Q ×ˢ (range (t^42) ×ˢ range (t^42))
  have he : #S = #(ways t n P Q)*(t^42)^2 := by simp only [S,card_product,card_range,sq (t^42)]
  rw [← he]
  apply card_le_card_of_surjOn (fun v : (ℕ × ℕ) × ℕ × ℕ =>
    (U v.1.1+v.2.1,U v.1.2+v.2.2))
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,s,hs,hm'⟩ := found_mem h
  obtain ⟨hx',ha,hx₂⟩ := fat_mem hp ht hx
  obtain ⟨hy',hb,hy₂⟩ := fat_mem hq ht hy
  have hv := loss_product ha hb hx₂ hy₂ hx' hy'
  rw [show 2*(17*t^156)*(9*t^140) = 306*t^296 by ring] at hv
  obtain ⟨⟨p,i⟩,hpi,he₁⟩ := mem_image.mp hx
  obtain ⟨⟨q,j⟩,hqj,he₂⟩ := mem_image.mp hy
  change U p+i = x at he₁
  change U q+j = y at he₂
  obtain ⟨hp',hi⟩ := mem_product.mp hpi
  obtain ⟨hq',hj⟩ := mem_product.mp hqj
  have hi' : i < t^42 := mem_range.mp hi
  have hj' : j < t^42 := mem_range.mp hj
  have hw := loss_product (a := U p) (b := U q) (R := t^42)
    (by omega) (by omega) (by omega) (by omega) hx' hy'
  rw [show 2*(17*t^156)*t^42 = 34*t^198 by ring] at hw
  have hh := lower_shift ht hm h₁ h₂ (Nat.mul_le_mul ha hb) hv
    (Nat.mul_le_mul (by omega : U p ≤ x) (by omega : U q ≤ y)) hw hs hm'
  refine ⟨((p,q),i,j),mem_product.mpr ⟨ways_mem.mpr ⟨⟨hp',hq'⟩,hh⟩,
    mem_product.mpr ⟨hi,hj⟩⟩,Prod.ext he₁ he₂⟩


lemma fat_many {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    t^103 ≤ #(fat t P) := by
  rw [fat_card hp ht, show t^103 = t^61*t^42 by ring]
  exact Nat.mul_le_mul_right _ hp.many

lemma base_small {t a : ℕ} {P : Finset ℕ} (hp : Block t a P) (ht : 10^10 ≤ t) :
    U a ≤ 17*t^156 := by
  obtain ⟨p,hp'⟩ := card_pos.mp ((by positivity : 0 < t^103).trans_le (fat_many hp ht))
  obtain ⟨h₁,h₂,_⟩ := fat_mem hp ht hp'
  exact h₂.trans h₁

lemma block_estimate {t n a b : ℕ} {P Q : Finset ℕ} (hp : Block t a P) (hq : Block t b Q)
    (ht : 10^10 ≤ t) (hl : t^400 ≤ n) (hu : n ≤ 2*t^400) :
    #P * #Q ≤ 8*t^2*#(ways t n P Q) := by
  obtain ⟨m,hm,hm',hm₁,hm₂⟩ := choose_modulus ht hl hu (base_small hp ht) (base_small hq ht)
  have ht' : 0 < t := by omega
  have : NeZero m := ⟨((by positivity : 0 < t^200).trans_le hm).ne'⟩
  have ha : fat t P ⊆ range m := by
    intro x hx
    have := (fat_mem hp ht hx).1
    have := save (c := 18) ht (by decide) (by decide : 156 < 200)
    have : 0 < t^156 := by positivity
    exact mem_range.mpr (by omega)
  have hb : ∀ x ∈ fat t Q, ∀ y ∈ fat t Q, y ≤ x+9*t^140 := by
    intro x hx y hy
    have := (fat_mem hq ht hx).2.1
    have := (fat_mem hq ht hy).2.2
    omega
  have h₁ : 16*m^3 ≤ #(fat t P)*#(fat t Q)*(t^198)^2 := by
    calc
      _ ≤ 16*(4*t^200)^3 := by gcongr
      _ = 1024*t^600 := by ring
      _ ≤ t^602 := save ht (by decide) (by decide)
      _ = t^103*t^103*(t^198)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (fat_many hp ht) (fat_many hq ht))
  have h₂ : 16*(9*t^140)^2*m ≤ (t^198)^3 := by
    calc
      _ ≤ 16*(9*t^140)^2*(4*t^200) := Nat.mul_le_mul_left _ hm'
      _ = 5184*t^480 := by ring
      _ ≤ t^594 := save ht (by decide) (by decide)
      _ = _ := by ring
  have h := many_pairs ha hb ((Nat.pow_le_pow_right ht' (by decide : 198 ≤ 200)).trans hm)
    (by positivity) h₁ h₂ n (tri m+t^198)
  have h' := h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm') (thick_hits hp hq ht hm hm₁ hm₂))
  rw [fat_card hp ht, fat_card hq ht] at h'
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (t^42)^2*t^198)
  convert! h' using 1 <;> ring

#print axioms block_estimate
