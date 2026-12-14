import PackLog
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m c D U R d r t x : ℕ} {S : Finset ℕ} {l : List ℕ}

def offsets (c D m r t : ℕ) :=
  (range m).filter fun d => 0 < (hits c D r t d).card

theorem offset_congr (hp : place r t d x) : d % (r.gcd t) = 1 % (r.gcd t) := by
  obtain ⟨hx,h1,h2,h3,h4⟩ := hp
  have h5 := (Nat.gcd_dvd_left r t).trans h1
  have h6 := (Nat.gcd_dvd_right r t).trans h2
  have h7 := h4.of_dvd_left (Nat.gcd_dvd_left r t)
  by_cases hz : d=0
  · have hv := Nat.dvd_sub h5 h6
    rw [show x-(x+10*d-10)=10 by omega] at hv
    rw [h7.eq_one_of_dvd hv,hz]; rfl
  · have hv := Nat.dvd_sub h6 h5
    rw [show x+10*d-10-x=10*(d-1) by omega] at hv
    have hm := h7.dvd_of_dvd_mul_left hv
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mpr hm |>.symm

theorem offsets_card (hr : 0 < r) : (offsets c D m r t).card * r.gcd t ≤ m := by
  let h := r.gcd t
  have hh : 0 < h := Nat.gcd_pos_of_pos_left _ hr
  by_cases he : h=1
  · rw [show r.gcd t=1 from he,mul_one]
    exact (card_le_card (filter_subset _ _)).trans (by simp)
  let E := offsets c D m r t
  have key (d) (hd : d ∈ E) : d < m ∧ d%h = 1 ∧ d ≠ 1 := by
    obtain ⟨hm,hp⟩ := mem_filter.mp hd
    obtain ⟨x,hx⟩ := card_pos.mp hp
    have hv := (mem_filter.mp hx).2
    exact ⟨mem_range.mp hm,(offset_congr hv).trans (Nat.mod_eq_of_lt (by omega : 1 < h)),hv.2.2.2.1⟩
  by_cases hz : E.card = 0
  · change E.card*h ≤ _
    rw [hz,zero_mul]; omega
  have hl (i) (hi : i ∈ E) (j) (hj : j ∈ E) (hij : i < j) : i+h ≤ j := by
    have he : i ≡ j [MOD h] := (key i hi).2.1.trans (key j hj).2.1.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((Nat.modEq_iff_dvd' hij.le).mp he)
    omega
  obtain ⟨u,hu,v,hv,_,hgap⟩ :=
    spread id (show E.card-1<E.card by omega) hl
  obtain ⟨h1,h2,h3⟩ := key u hu
  have h4 := (key v hv).1
  have h5 : h ≤ u := by
    by_contra! hu
    rw [Nat.mod_eq_of_lt hu] at h2
    contradiction
  change E.card*h ≤ _
  simp only [id_eq] at hgap
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ E.card),add_mul,one_mul]
  omega

theorem hits_scale (c D r t d : ℕ) :
    ((hits c D r t d).card-1)*(r*t) ≤ 10*D*r.gcd t := by
  let E := hits c D r t d
  by_cases he : E.card = 0
  · change (E.card-1)*(r*t) ≤ _
    rw [he];simp
  obtain ⟨x,hx,y,hy,_,hz⟩ :=
    spread id (S:=E) (R:=r.lcm t) (show E.card-1 < E.card by omega)
      (fun i hi j hj => place_gap (mem_filter.mp hi).2 (mem_filter.mp hj).2)
  have h1 := mem_Ico.mp (mem_filter.mp hx).1
  have h2 := mem_Ico.mp (mem_filter.mp hy).1
  simp only [id_eq] at hz
  have h4 : (E.card-1)*r.lcm t ≤ 10*D := by omega
  have hh := Nat.mul_le_mul_right (r.gcd t) h4
  rwa [mul_assoc,Nat.lcm_mul_gcd] at hh


theorem pay_offsets (m c D : ℕ) (hu : 0 < U) (hr : U ≤ r) (ht : t ≤ R) :
    U*(∑ d ∈ range m, (hits c D r t d).card*(2*t)) ≤ m*(2*U*R+20*D) := by
  let E := offsets c D m r t
  let H := fun d => (hits c D r t d).card
  have he : (∑ d ∈ range m, H d*(2*t)) = ∑ d ∈ E, H d*(2*t) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hne
    have : H i=0 := Nat.eq_zero_of_not_pos (fun h => hne (mem_filter.mpr ⟨hi,h⟩))
    rw [this,zero_mul]
  have h1 (d) (_ : d ∈ E) :
      U*(H d*(2*t)) ≤ 2*U*R+20*D*(r.gcd t) := by
    have hv : (H d-1)*(U*t) ≤ 10*D*r.gcd t :=
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr)).trans (hits_scale c D r t d)
    calc
      _ ≤ U*((H d-1+1)*(2*t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 2*U*t+2*((H d-1)*(U*t)) := by ring
      _ ≤ 2*U*R+2*(10*D*r.gcd t) := Nat.add_le_add (Nat.mul_le_mul_left _ ht)
        (Nat.mul_le_mul_left _ hv)
      _ = _ := by ring
  have h2 : E.card ≤ m := (card_le_card (filter_subset _ _)).trans (by simp)
  have h3 : E.card*r.gcd t ≤ m := offsets_card (hu.trans_le hr)
  change U*(∑ d ∈ range m, H d*(2*t)) ≤ _
  rw [he,mul_sum]
  apply (sum_le_sum h1).trans
  rw [sum_const,smul_eq_mul]
  linarith only [Nat.mul_le_mul_right (2*U*R) h2,Nat.mul_le_mul_right (20*D) h3]

theorem efficient_paid (m c D : ℕ) (hu : 0 < U) (hS : ∀ r ∈ S, U ≤ r ∧ r ≤ R) :
    U*paid S m c D ≤ S.card^2*m*(2*U*R+20*D) := by
  rw [paid_eq,Finset.mul_sum]
  calc
    _ ≤ ∑ _r ∈ S, ∑ _t ∈ S, m*(2*U*R+20*D) := by
      apply sum_le_sum; intro r hr; rw [Finset.mul_sum]
      exact sum_le_sum (fun t ht => pay_offsets m c D hu (hS r hr).1 (hS t ht).2)
    _ = _ := by simp only [sum_const,smul_eq_mul]; ring

theorem linear_separation (h : Word c l) (hm : 0 < m)
    (hs : ∀ t ∈ l, t ∣ m ∨ t ∈ S) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 40*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  have hb := h.paid_total hm hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  have hh := efficient_paid m c (distance l) (hm.trans_le hu) hs'
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  linarith only [Nat.mul_le_mul_left U hb,hh,Nat.mul_le_mul_right (distance l) ha]

end ZeroSpacing.Word

