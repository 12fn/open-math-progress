import TrioBase
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Trio
variable {S : Finset ℕ} {p r x y c t z v : ℕ} {l w u : List ℕ}

abbrev Code := (ℕ × ℕ) × Bool

def stamp (r : ℕ) (k : Code) (x : ℕ) : Prop :=
  k.1.1 ∣ x ∧ (if k.2 then x+10 ≡ 10*k.1.2 [MOD r] else x+10*k.1.2 ≡ 10 [MOD r])

theorem Frame.separation (f : Frame S r) {k : Code} (hk : k ∈ codes S)
    (hx : stamp r k x) (hy : stamp r k y) (hxy : x < y) : U*r < y-x := by
  obtain ⟨⟨a,d⟩,b⟩ := k
  have hm := (mem_product.mp (mem_product.mp hk).1).1
  have he : x ≡ y [MOD r] := by
    unfold stamp at hx hy
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hx hy
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
    · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) (hx.2.trans hy.2.symm)
  have hr := (Nat.modEq_iff_dvd' hxy.le).mp he
  obtain ⟨ha,hc⟩ := f.power_info hm
  rw [mul_comm]
  exact (Nat.mul_lt_mul_of_pos_left ha f.top.pos).trans_le
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hxy)
      (hc.mul_dvd_of_dvd_of_dvd hr (Nat.dvd_sub hy.1 hx.1)))

theorem distance_cat (l w : List ℕ) : distance (l++w) = distance l+distance w := by
  simp [distance]

theorem timely_after (ht : timely t (l++w) = true) : ∃ t', timely t' w = true := by
  induction l generalizing t with
  | nil => exact ⟨_,ht⟩
  | cons x l ih => exact ih (Word.clock_next (r:=x) ht)


def letters (S : Finset ℕ) (r : ℕ) (l : List ℕ) :=
  ∀ x ∈ l, usesPrimes (insert r S) x

def stampRule (S : Finset ℕ) (r : ℕ) :=
  ∀ {c t : ℕ} {l : List ℕ}, Word c l → timely t l = true → letters S r l → 14 ≤ l.length →
    ∃ k ∈ codes S, ∃ x, c ≤ x ∧ x < c+10*distance (l.take 14) ∧ stamp r k x

theorem Frame.stamp_length (f : Frame S r) (hs : stampRule S r)
    (h : Word c l) (ht : timely t l = true) (ha : letters S r l)
    (hd : 10*distance l ≤ U*r) (E : Finset Code)
    (he : ∀ k ∈ codes S, ∀ x, c ≤ x → x < c+10*distance l → stamp r k x → k ∈ E) :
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

end ZeroSpacing.Trio

