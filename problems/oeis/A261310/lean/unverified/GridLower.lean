import GridUpper
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {m r t d x y c D R U b : ℕ} {l u v : List ℕ} {S : Finset ℕ}
theorem cover20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t)
    (hr : r ∈ S) (hc : 10 ≤ c) (hp : r.Coprime 10) (hd : r ∣ c) :
    distance l ≤ m + budget20 b S m c (distance l) := by
  induction len : l.length using Nat.strong_induction_on generalizing l c r with
  | h len ih =>
    rcases h.first_large hs with hu | ⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
    · omega
    have hd' := hw.previous_dvd
    cases hw with
    | link ht hc' ht' hp' hv =>
      have he : place r t d c := ⟨hc,hd,ht',h2,hp⟩
      have hh := ih v.length (by omega) hv (by have := h.even_size;have := hv.even_size;omega) (hs.inside h6) h3
        (by omega) hp' hd' rfl
      have ha : 2*t ≤ budget20 b S m c (d+(t-1)) :=
        (credit20_ge hr h3 h1 ⟨he,hp',hb⟩).trans (single_le_sum (f := credit20 b S m)
          (fun _ _ => Nat.zero_le _) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
      have := hs' t h3
      rw [h4,budget20_split,Nat.mul_add 10 d,← add_assoc c]
      omega


theorem total20 (h : Word c l) (hb : c%20=b)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, m ≤ t ∧ t ≤ R) :
    distance l ≤ 2*m+R+budget20 b S m c (distance l) := by
  rcases h.first_large hs with hu|⟨d,t,v,h1,h2,h3,h4,h5,h6,hw⟩
  · omega
  have hd' := hw.previous_dvd
  cases hw with
  | link ht hc ht' hp hv =>
    have hh := hv.cover20 (b:=b) (by have := h.even_size; have := hv.even_size;omega) (hs.inside h6) (fun y hy => (hs' y hy).1) h3
      (by omega) hp hd'
    have := hs' t h3
    rw [h4,budget20_split,Nat.mul_add 10 d,← add_assoc c]
    omega

theorem tight20 (h : Word c l) (hm : 0 < m)
    (hs : smallOffsets S m l) (hs' : ∀ t ∈ S, U ≤ t ∧ t ≤ R) (hu : m ≤ U)
    (ha : 2*S.card^2*m ≤ U) :
    distance l ≤ 2*(2*m+R+2*S.card^2*m*R) := by
  have hb := h.total20 rfl hs (fun t ht => ⟨hu.trans (hs' t ht).1,(hs' t ht).2⟩)
  have hh := efficient_budget20 (c%20) m c (distance l) (hm.trans_le hu) hs'
  apply Nat.le_of_mul_le_mul_left _ (hm.trans_le hu)
  linarith only [Nat.mul_le_mul_left U hb,hh,Nat.mul_le_mul_right (distance l) ha]


end ZeroSpacing.Word

