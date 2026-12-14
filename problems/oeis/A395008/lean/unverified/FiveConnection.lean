
namespace ThreeSquareSpread
open OMA.S_oeis_a395008

theorem nat_rep_of_int {n : ℕ} {a b c : ℤ} (he : a^2+b^2+c^2=(n:ℤ)) :
    ∃ x y z : ℕ, Rep n x y z ∧ (x-z:ℕ) = (ModThreeSpread.span a b c).toNat := by
  obtain ⟨x,y,z,hz,hzy,hyx,hs,hw⟩ := ModThreeSpread.sorted_norm_span a b c
  rw [he] at hs
  lift z to ℕ using hz
  lift y to ℕ using (by omega : 0 ≤ y)
  lift x to ℕ using (by omega : 0 ≤ x)
  have hzy' : z ≤ y := by exact_mod_cast hzy
  have hyx' : y ≤ x := by exact_mod_cast hyx
  have hs' : n=x^2+y^2+z^2 := by exact_mod_cast hs.symm
  refine ⟨x,y,z,⟨hzy',hyx',hs'⟩,?_⟩
  rw [← Int.natCast_sub (hzy'.trans hyx')] at hw
  exact_mod_cast congrArg Int.toNat hw

theorem width_le_int_span {n : ℕ} {a b c : ℤ} (he : a^2+b^2+c^2=(n:ℤ)) :
    (width n:ℤ) ≤ ModThreeSpread.span a b c := by
  obtain ⟨x,y,z,hr,hw⟩ := nat_rep_of_int he
  obtain ⟨s,hs,hsl⟩ := (spread_attains n (x-z)).mpr ⟨x,y,z,hr,le_rfl⟩
  have hbound : width n ≤ (ModThreeSpread.span a b c).toNat := by simpa [width,hs,←hw] using hsl
  have hsp := ModThreeSpread.span_nonneg a b c
  have hh : (width n:ℤ) ≤ ((ModThreeSpread.span a b c).toNat:ℤ) := by exact_mod_cast hbound
  simpa only [Int.toNat_of_nonneg hsp] using hh

theorem width_bound_of_balanced {n : ℕ} (hn : ModThreeSpread.Balanced (n:ℤ)) :
    2*(width n)^2 ≤ n := by
  obtain ⟨a,b,c,he,hw⟩ := hn
  have hs := width_le_int_span he
  have hz := ModThreeSpread.span_nonneg a b c
  have hsq : (width n:ℤ)^2 ≤ (ModThreeSpread.span a b c)^2 :=
    (sq_le_sq₀ (by positivity) hz).mpr hs
  have : (2:ℤ)*(width n)^2 ≤ n := by omega
  exact_mod_cast this

theorem width_bound_twentyfive (m : ℕ) :
    2*(width (25*m))^2 ≤ 25*m ∨ width (25*m) ≤ 4*width m := by
  cases hs : spread (25*m) with
  | none => exact Or.inl (by simp [width,hs])
  | some s =>
    obtain ⟨x,y,z,hr,hw⟩ := (spread_attains (25*m) s).mp ⟨s,hs,le_rfl⟩
    have hrep : ∃ x y z : ℤ, x^2+y^2+z^2=25*(m:ℤ) := by
      refine ⟨x,y,z,?_⟩
      exact_mod_cast hr.2.2.symm
    obtain ⟨a,b,c,he⟩ := ModThreeSpread.descent_twentyfive m hrep
    obtain ⟨a',b',c',hr',hw'⟩ := nat_rep_of_int he
    obtain ⟨v,hv,hvl⟩ := (spread_attains m (a'-c')).mpr ⟨a',b',c',hr',le_rfl⟩
    obtain ⟨x',y',z',ht,hd⟩ := (spread_attains m v).mp ⟨v,hv,le_rfl⟩
    have hn : (x':ℤ)^2+(y':ℤ)^2+(z':ℤ)^2=(m:ℤ) := by exact_mod_cast ht.2.2.symm
    have hzy : (z':ℤ) ≤ y' := by exact_mod_cast ht.1
    have hyx : (y':ℤ) ≤ x' := by exact_mod_cast ht.2.1
    rcases ModThreeSpread.five_rep_bound hn (by positivity) hzy hyx with hbal | ⟨a,b,c,he,hw⟩
    · apply Or.inl
      apply width_bound_of_balanced
      exact_mod_cast hbal
    · apply Or.inr
      have he' : a^2+b^2+c^2=((25*m:ℕ):ℤ) := by exact_mod_cast he
      have hs := width_le_int_span he'
      have hd' : (x':ℤ)-(z':ℤ) ≤ v := by
        rw [← Int.natCast_sub (ht.1.trans ht.2.1)]
        exact_mod_cast hd
      have hv' : width m=v := by simp [width,hv]
      rw [hv']
      have : (width (25*m):ℤ) ≤ 4*v := by omega
      exact_mod_cast this

theorem not_record_twentyfive {n : ℕ} (hg : 256 < n) (hdiv : 25 ∣ n) :
    n ∉ recordsThrough n := by
  obtain ⟨m,rfl⟩ := hdiv
  intro hr
  rcases width_bound_twentyfive m with hw | hw
  · obtain ⟨b,hb,hbn,hbound⟩ := half_lower_envelope (25*m) hg
    have hlt := ((record_iff (by omega : 0<25*m)).mp hr).2 b hb hbn
    have hh := Nat.pow_lt_pow_left hlt (by decide : 2≠0)
    omega
  · have hlt := ((record_iff (by omega : 0<25*m)).mp hr).2 (16*m) (by omega) (by omega)
    have h16 : width (16*m)=4*width m := by simpa using width_scale m 2
    omega

end ThreeSquareSpread
