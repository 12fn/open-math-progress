import CapMass
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Density
open ZeroSpacing.Trio (Code stamp moduli low letters distance_cat timely_part timely_after
  first_cut near_cut no_r nearby incoming)
variable {A S : Finset ℕ} {b n p r x y c t z v m d u : ℕ} {l w : List ℕ}
structure Frame (S : Finset ℕ) (r : ℕ) : Prop where
  top : r.Prime
  big : 2^47 ≤ r
  few : S.card ≤ 2
  good : ∀ p ∈ S, Nat.Prime p ∧ p < r

abbrev N : ℕ := 2^49
abbrev U : ℕ := 2^44
abbrev L : ℕ := 2^20

namespace Frame
variable (f : Frame S r)
include f

theorem power_info {d : ℕ} (hd : d ∈ moduli S t) :
    t < d ∧ Nat.Coprime r d := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
  obtain ⟨h₁,h₂⟩ := f.good p hp
  exact ⟨Nat.lt_pow_succ_log_self h₁.one_lt _,
    (f.top.coprime_iff_not_dvd.mpr (fun h => h₂.not_ge (Nat.le_of_dvd h₁.pos h))).pow_right _⟩

theorem other (hs : usesPrimes S x) : ¬r ∣ x := by
  intro hd
  exact lt_irrefl r (f.good _ (hs r f.top hd)).2

end Frame

def smallSteps (S : Finset ℕ) := insert 0 ((S ×ˢ range 45).image (fun a => a.1^a.2 - 1))
def offsets (S : Finset ℕ) :=
  (smallSteps S ×ˢ smallSteps S).image (fun a => a.1 + a.2)
def regular (S : Finset ℕ) := (moduli S U ×ˢ offsets S) ×ˢ (univ : Finset Bool)

theorem Frame.regular_count (f : Frame S r) : (regular S).card ≤ 4*91^2 := by
  have hm : (moduli S U).card ≤ 2 := card_image_le.trans f.few
  have hh : (smallSteps S).card ≤ 91 := by
    apply (card_insert_le _ _).trans
    apply (Nat.add_le_add_right card_image_le 1).trans
    rw [card_product,card_range]
    have := f.few
    omega
  have hd : (offsets S).card ≤ 91^2 := by
    apply card_image_le.trans
    rw [card_product,sq];exact Nat.mul_le_mul hh hh
  unfold regular
  rw [card_product,card_product,card_univ,Fintype.card_bool]
  exact (Nat.mul_le_mul_right 2 (Nat.mul_le_mul hm hd)).trans (by decide)


def codes (S : Finset ℕ) (r : ℕ) : Finset Code :=
  regular S ∪ (((pairs S 45).filter fun d => U < d ∧ Nat.Coprime r d).image
    (fun d => ((d,0),true)))

theorem Frame.code_count (f : Frame S r) : (codes S r).card ≤ 4*91^2 + 93^2 := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add f.regular_count
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  apply (pairs_card S 45).trans
  apply Nat.pow_le_pow_left
  have := f.few
  omega

theorem Frame.code_info (f : Frame S r) {k : Code} (hk : k ∈ codes S r) :
    U < k.1.1 ∧ Nat.Coprime r k.1.1 := by
  rcases mem_union.mp hk with h|h
  · exact f.power_info (mem_product.mp (mem_product.mp h).1).1
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp hd).2

theorem Frame.separation (f : Frame S r) {k : Code} (hk : k ∈ codes S r)
    (hx : stamp r k x) (hy : stamp r k y) (hxy : x < y) : U*r < y-x := by
  obtain ⟨⟨a,d⟩,b⟩ := k
  have he : x ≡ y [MOD r] := by
    unfold stamp at hx hy
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hx hy
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
  have hr := (Nat.modEq_iff_dvd' hxy.le).mp he
  obtain ⟨ha,hc⟩ := f.code_info hk
  rw [mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left ha f.top.pos).trans_le
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      (hc.mul_dvd_of_dvd_of_dvd hr (Nat.dvd_sub hy.1 hx.1)))

def stampRule (S : Finset ℕ) (r : ℕ) :=
  ∀ {c t : ℕ} {l : List ℕ}, Word c l → timely t l = true → letters S r l → 14 ≤ l.length →
    ∃ k ∈ codes S r, ∃ x, c ≤ x ∧ x < c+10*distance (l.take 14) ∧ stamp r k x

theorem Frame.stamp_length (f : Frame S r) (hs : stampRule S r)
    (h : Word c l) (ht : timely t l = true) (ha : letters S r l)
    (hd : 10*distance l ≤ U*r) (E : Finset Code)
    (he : ∀ k ∈ codes S r, ∀ x, c ≤ x → x < c+10*distance l → stamp r k x → k ∈ E) :
    l.length < 14*(E.card+1) := by
  induction hn : E.card using Nat.strong_induction_on generalizing E l c t with
  | h n ih =>
    by_cases hh : 14 ≤ l.length
    · obtain ⟨k,hk,x,hx,hx',hv⟩ := hs h ht ha hh
      have hd' : distance (l.take 14) + distance (l.drop 14) = distance l := by
        rw [←distance_cat,List.take_append_drop]
      have hm := he k hk x hx (by omega) hv
      have hcard := card_erase_add_one hm
      obtain ⟨t',ht'⟩ := timely_after (l:=l.take 14) (w:=l.drop 14) (t:=t)
        (by rwa [List.take_append_drop])
      have hh' := ih _ (by omega : (E.erase k).card < n) (h.cut 14).2 ht'
        (fun y hy => ha _ (List.drop_subset _ _ hy)) (by omega) (E.erase k) (by
          intro k' hk' y hy hy' hv'
          refine mem_erase.mpr ⟨?_,he k' hk' y (by omega) (by omega) hv'⟩
          rintro rfl
          have := f.separation hk hv hv' (by omega)
          omega) rfl
      rw [List.length_drop] at hh'
      omega
    · omega


end ZeroSpacing.Density


