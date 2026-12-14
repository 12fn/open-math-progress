import TrioCut
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}


theorem nearby (h : Word c l) (hl : 2 ≤ l.length) (hx : x ∈ l) :
    1 < x ∧ ∃ y ∈ l, 1 < y ∧ x.Coprime y := by
  induction l generalizing c with
  | nil => simp at hx
  | cons z l ih =>
    cases l with
    | nil => simp at hl
    | cons y l =>
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨h.first,y,by simp,h.next.first,h.coprime⟩
      by_cases hh : x = y
      · subst y
        exact ⟨h.next.first,z,by simp,h.first,h.coprime.symm⟩
      have ht : 2 ≤ (y::l).length := by cases l <;> simp_all
      obtain ⟨hp,u,hu,hg,hc⟩ := ih h.next ht hx
      exact ⟨hp,u,List.mem_cons_of_mem _ hu,hg,hc⟩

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
  have hi : i < 76 := by
    by_contra! hge
    have hh' := (Nat.pow_le_pow_right (f.good _ hp).1.pos hh).trans
      (Nat.pow_log_le_self p (show U ≠ 0 by decide))
    exact (by decide : ¬ 2^76 ≤ U) ((Nat.pow_le_pow_left (f.good _ hp).1.two_le _).trans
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
    ∃ x ∈ l, ¬low S U x := by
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
  have hu : ∀ x ∈ l, 1 < x := by
    intro x hx
    obtain ⟨a,b,he⟩ := List.append_of_mem hx
    rw [he] at h
    exact h.split.2.first
  have hm := Word.distance_size (l:=l) (fun x hx => f.low_bound (hu _ hx) (hs _ hx) (hh _ hx))
  have ht' : 2^153 ≤ 6*U^2 := f.big.trans
    (hv.le.trans (hm.trans (Nat.mul_le_mul_right _ hl)))
  exact absurd ht' (by decide)

end ZeroSpacing.Trio

