import Half
import Certified

namespace OMA.DecimalMultinomial

open OMA.S_oeis_a384955

def halfCap (s : ℕ) := allowance 16 s - spend s - 1
def tens (s : ℕ) := s/5 + s/25 + s/125
def divisor (s B : ℕ) := 10^(tens s)*2^(B/12)*3^(B/22)*7^(B/74)

def halfRows (B u : ℕ) : Bool :=
  (List.range (B/74+1)).all fun x =>
    (List.range (B/22+1)).all fun v =>
      if v < 2*x then true else
        (List.range (B/12+1)).all fun h =>
          if h < v || h < 3*x || B < 8*h+9*v+7*x then true else
          exceedsCharge 12 (u * 2^(B/12-h) * 3^(B/22-v) * 7^(B/74-x)) B

def checkHalf (s : ℕ) : Bool :=
  if s < 45 || (27 ≤ s && s%3 != 0) || (54 ≤ s && s%9 != 0) then true
  else if allowance 16 s ≤ spend s then true
  else
    let B := halfCap s
    let g := divisor s B
    s.factorial % g == 0 && halfRows B (s.factorial/g)

theorem halfRows_sound {B u h v x : ℕ} (hc : halfRows B u = true)
    (hh : 12*h ≤ B) (hv : 22*v ≤ B) (hx : 74*x ≤ B)
    (hvh : v ≤ h) (hxv : 2*x ≤ v) (hxh : 3*x ≤ h) (hc' : 8*h+9*v+7*x ≤ B) :
    B < decimalTotal charge (u * 2^(B/12-h) * 3^(B/22-v) * 7^(B/74-x)) := by
  have rx := List.all_eq_true.mp hc x (List.mem_range.mpr (by omega : x < B/74+1))
  have rv := List.all_eq_true.mp rx v (List.mem_range.mpr (by omega : v < B/22+1))
  simp only [if_neg (by omega : ¬v < 2*x)] at rv
  have rh := List.all_eq_true.mp rv h (List.mem_range.mpr (by omega : h < B/12+1))
  simp only [decide_eq_false (by omega : ¬h < v), decide_eq_false (by omega : ¬h < 3*x),
    decide_eq_false (by omega : ¬B < 8*h+9*v+7*x), Bool.or_self, Bool.false_eq_true,
    if_false] at rh
  exact exceedsCharge_sound _ _ _ rh

theorem checkHalf_sound (m t : ℕ) (hm : 0 < m)
    (hr : (Nat.digits 10 m).length ≤ 2*total nonzeroPlace (Nat.digits 10 m))
    (hn : a (10^t*m) = 10^t*m) (hs : 45 ≤ (Nat.digits 10 m).sum)
    (hc : checkHalf (Nat.digits 10 m).sum = true) : False := by
  let n := 10^t*m
  let ds := Nat.digits 10 n
  let s := (Nat.digits 10 m).sum
  let B := halfCap s
  have hsum : ds.sum = s := by simp [ds,n,s,trailing_digits m t hm]
  have h₃ : s%3 = 0 := by
    have h := three_dvd_sum hn (by change 27 ≤ ds.sum; rw [hsum]; exact le_trans (by decide) hs)
    change 3 ∣ ds.sum at h
    rw [hsum] at h
    omega
  have h₉ (hh : 54 ≤ s) : s%9 = 0 := by
    have h := nine_dvd_sum hn (by change 54 ≤ ds.sum; rw [hsum]; exact hh)
    change 9 ∣ ds.sum at h
    rw [hsum] at h
    omega
  have hb := fixed_budget 16 m t (by unfold digitEstimate; decide +kernel) hm
    (by change 8*_ ≤ 16*total nonzeroPlace (Nat.digits 10 m); omega) hn
  change total (weight 16) (Nat.digits 10 m) + spend s < allowance 16 s at hb
  rw [← charge_eq _ (fun _ hx => Nat.digits_lt_base (by decide) hx)] at hb
  have hB : total charge ds ≤ B := by
    change total charge (Nat.digits 10 (10^t*m)) ≤ allowance 16 s - spend s - 1
    rw [total_shift charge rfl]
    omega
  have hsmall : ¬s < 45 := Nat.not_lt.mpr hs
  have hsieve : (decide (54 ≤ s) && (s%9 != 0)) = false := by
    by_cases hh : 54 ≤ s <;> simp [hh,h₉]
  change checkHalf s = true at hc
  simp only [checkHalf, decide_eq_false hsmall, h₃, bne_self_eq_false, Bool.and_false, hsieve,
    Bool.or_self, Bool.false_eq_true, if_false, if_neg (by omega : ¬allowance 16 s ≤ spend s),
    Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hg,hrows⟩ := hc
  have hd : ∀ d ∈ ds, d < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  obtain ⟨hh,hv,hx,hcomb⟩ := charge_bounds ds hd
  obtain ⟨_,_,_,hvh,hxv,hxh⟩ := signature_bounds ds hd
  have hg' : divisor s B ∣ ds.sum.factorial := by rw [hsum]; exact Nat.dvd_of_mod_eq_zero hg
  have he := scaled_candidate n (tens s) (B/12) (B/22) (B/74) hn
    (by change total delta ds ≤ B/12; omega) (by change total threes ds ≤ B/22; omega)
    (by change total sevens ds ≤ B/74; omega) hg'
  let Q := s.factorial / (divisor s B) * 2^(B/12-total delta ds) *
    3^(B/22-total threes ds) * 7^(B/74-total sevens ds)
  change 10^(tens s) * (ds.sum.factorial / (divisor s B) * _ * _ * _) = 10^(total fives ds)*n at he
  rw [hsum] at he
  change 10^(tens s)*Q = 10^(total fives ds)*n at he
  have hQ := congrArg (fun z => total charge (Nat.digits 10 z)) he
  change total charge (Nat.digits 10 (10^(tens s)*Q)) = total charge (Nat.digits 10 (10^(total fives ds)*n)) at hQ
  rw [total_shift charge rfl, total_shift charge rfl] at hQ
  have bad := halfRows_sound hrows (hh.trans hB) (hv.trans hB) (hx.trans hB) hvh hxv hxh (hcomb.trans hB)
  change B < total charge (Nat.digits 10 Q) at bad
  rw [hQ] at bad
  exact (Nat.not_lt.mpr hB) bad

end OMA.DecimalMultinomial
