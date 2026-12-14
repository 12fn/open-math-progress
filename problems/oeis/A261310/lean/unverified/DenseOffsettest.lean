import DenseCodes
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
    (hs : ∀ z ∈ l, usesPrimes S z) (hc : r ∣ c) (hd : r ∣ c+10*distance l-10)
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


