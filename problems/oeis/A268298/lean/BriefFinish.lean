import BriefDigits
open Finset OMA.S_oeis_a268298
namespace A268298

theorem brief_no_top {p k r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hu : p<41)
    (hr : 7 ≤ r) (hl : 2*p^r<3*3^(k+1)) : a (3^k*p^r) ≠ 1 := by
  intro he
  have ht := (inner_endpoint (r:=r-2) hp (by omega) (by omega) (k:=k)
    (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ r)])).1
  rw [Nat.sub_add_cancel (by omega : 2 ≤ r)] at ht
  rcases Nat.even_or_odd r with ⟨m,hm⟩|ho
  · rw [hm,← two_mul] at he
    have := (even_restriction hp (by omega) (by omega : 0 < m) he).2.1
    omega
  have hc : p ≡ 2 [MOD 3] := by
    rcases three_classes hp (by omega) with h|h
    · by_cases hh : 139 ≤ r
      · exact (short_force hp hp5 ho hh ht hl he).1
      obtain ⟨s,rfl⟩ := ho
      exact (brief_one hp hp5 hu h (by omega) (by omega) hl ht he).elim
    exact h
  have hb := brief_band hp hp5 hu hc hr hl he
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hmod : p%3=2 := hc
  have hne : p≠5 := by unfold briefBand at hb;omega
  have hp29 : p ≤ 29 := by unfold briefBand at hb;omega
  have hq : 6*(p/6)+5=p := by omega
  have hf : briefTest p r ≠ true := by
    obtain ⟨s,rfl⟩ := ho
    have hk := Nat.log_eq_of_pow_le_of_lt_pow ht.le
      (show p^(2*s+1)<3^(k+1+1) by rw [pow_succ' 3 (k+1)];omega)
    rw [briefTest,hk,show (2*s+1)/2=s by omega]
    intro hh
    exact of_decide_eq_true hh hl hb (brief_first hp hp5 (by omega) he)
  by_cases hh : 139 ≤ r
  · obtain ⟨_,w,hw,hw'⟩ := short_force hp hp5 ho hh ht hl he
    have hd := brief_digits hp hp5 hu hc hr hl ht he
    have hcheck (h : w<7) : briefTest p (3^w*47)=true ∧ briefTest p (3^w*133)=true ∧
        (w ≤ 2 → briefTest p (3^w*51)=true) := by
      have hx := brief_big_check ⟨w,h⟩ hw ⟨p/6,by omega⟩ (by dsimp;omega)
      dsimp only at hx
      rwa [hq] at hx
    rcases hw' with hh|hh|hh
    · by_cases h : w<7
      · apply hf;rw [hh];exact (hcheck h).1
      apply hd
      left
      exact brief_residue_11421 hp hp5 hc (by omega : 2 ≤ w-5)
        (by rw [hh,show (11421:ℕ)=3^5*47 by decide,← mul_assoc,← pow_add,
          Nat.sub_add_cancel (by omega : 5 ≤ w)]) hr hl he
    · by_cases h : w≤2
      · apply hf;rw [hh];exact (hcheck (by omega)).2.2 h
      apply hd
      right;right
      exact brief_residue_153 hp hp5 hc (by omega : 2 ≤ w-1)
        (by rw [hh,show (153:ℕ)=3^1*51 by decide,← mul_assoc,← pow_add,
          Nat.sub_add_cancel (by omega : 1 ≤ w)]) hr hl he
    by_cases h : w<7
    · apply hf;rw [hh];exact (hcheck h).2.1
    apply hd
    right;left
    exact brief_residue_32319 hp hp5 hc (by omega : 2 ≤ w-5)
      (by rw [hh,show (32319:ℕ)=3^5*133 by decide,← mul_assoc,← pow_add,
        Nat.sub_add_cancel (by omega : 5 ≤ w)]) hr hl he
  obtain ⟨s,rfl⟩ := ho
  have hx := brief_small_check ⟨s,by omega⟩ (by dsimp;omega) ⟨p/6,by omega⟩ (by dsimp;omega)
  dsimp only at hx
  rw [hq] at hx
  exact hf hx
#print axioms brief_no_top
