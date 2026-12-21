import Finite

open Finset
namespace OrdinalSched
variable {m H : ℕ} {r u : ℝ} {i : Fin m} {a : ℕ → Fin m}

namespace Poly
theorem contact (ok : LocalRate (profile a) i r u H)
    (best : ∀ v, u < v → ¬LocalRate (profile a) i r v H) :
    ∃ A D : ℚ, (0:ℝ) < D ∧ u = (r-A)/D := by
  classical
  let S := (samples_finite m H).toFinset
  let T := S.filter (fun x => mass H x < m)
  have ne : T.Nonempty := by
    have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
    refine ⟨0,mem_filter.mpr ⟨?_,by simp [hm]⟩⟩
    simp [S,samples]
  let c := cost (beginAt H a) i
  obtain ⟨x,hx,least⟩ := T.exists_min_image (fun x => (r-c x)/(m-mass H x)) ne
  let v := (r-c x)/(m-mass H x)
  have mem : x ∈ samples m H := by simpa [S] using (mem_filter.mp hx).1
  have p : 0 < (m:ℝ)-mass H x := sub_pos.mpr (mem_filter.mp hx).2
  have left : u ≤ v := by
    apply (le_div_iff₀ p).mpr
    have e : c x + u * (m-mass H x) ≤ r := local_iff.mp ok x mem
    linarith
  have eq : u = v := by
    apply left.eq_or_lt.resolve_right
    intro lt
    apply best v lt
    rw [local_iff]
    intro y hy
    rcases lt_or_ge (mass H y) (m:ℝ) with l|l
    · have h : y ∈ T := mem_filter.mpr ⟨by simpa [S] using hy,l⟩
      have b : v ≤ (r-c y)/(m-mass H y) := least y h
      change c y + v * (m-mass H y) ≤ r
      linarith [(le_div_iff₀ (sub_pos.mpr l)).mp b]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right left (sub_nonpos.mpr l)))
      (local_iff.mp ok y hy)
  obtain ⟨⟨A,ha⟩,⟨P,hp⟩⟩ := samples_rat (beginAt H a) i mem
  refine ⟨A,m-P,?_,?_⟩
  · push_cast; rwa [← hp]
  · push_cast; rw [← hp,← ha]; exact eq

theorem finiteStrict (comp : competitive a r)
    (irr : ¬ ∃ q : ℚ, r = q) (K : ℕ) :
    ∃ z < r, ∀ i, LocalRate (profile a) i z 0 K := by
  classical
  let S := (samples_finite m K).toFinset
  let T := (univ : Finset (Fin m)) ×ˢ S
  have ne : T.Nonempty := ⟨(a 0,0),by simp [T,S,samples]⟩
  let c := fun w : Fin m × Vec K => cost (beginAt K a) w.1 w.2
  obtain ⟨⟨i,x⟩,h,high⟩ := T.exists_max_image c ne
  have mem : x ∈ samples m K := by simpa [T,S] using h
  have ok : LocalRate (profile a) i r 0 K := by
    intro X g _ t fit
    simpa using (equivalence _ _).mp comp X g t fit i
  have bound : c (i,x) ≤ r := by simpa [c] using local_iff.mp ok x mem
  refine ⟨c (i,x),bound.lt_of_ne (fun e => irr ?_),fun l => local_iff.mpr ?_⟩
  · rw [← e]; exact (samples_rat (beginAt K a) i mem).1
  intro y hy
  simpa [c] using high (l,y) (by simp [T,S,hy])

end Poly

theorem slopeSum {s : Schedule m} {d : Fin m → ℕ} {f : Fin m → ℝ}
    (nn : ∀ i, 0 ≤ f i) (dom : ∀ i k, rc s i k ≤ line s i (d i) (f i) k) :
    1 ≤ ∑ i, f i := by
  by_contra! lt
  obtain ⟨k,hk⟩ := exists_nat_gt ((∑ i, rc s i (d i))/(1-∑ i, f i))
  have b (i) : rc s i k ≤ rc s i (d i) + f i * k := by
    apply (dom i k).trans
    exact add_le_add (rcMono s i (min_le_right _ _))
      (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _)) (nn i))
  have total := sum_le_sum (s := univ) fun i _ => b i
  rw [sum_add_distrib,← sum_mul] at total
  have eq : ∑ i, rc s i k = (k:ℝ) := by simp [rc, ← Nat.cast_sum,s.total]
  linarith [(div_lt_iff₀ (sub_pos.mpr lt)).mp hk]

theorem rational_ratio (hm : 0 < m) : ∃ q : ℚ, ratio m = q := by
  classical
  by_contra irr
  obtain ⟨a,h⟩ := (optimum hm).1
  obtain ⟨d,u,cert,top,dom⟩ := lines h
  have eq : ∑ i, u i = 1 := by
    apply le_antisymm _ (slopeSum cert.1 dom)
    by_contra! lt
    obtain ⟨z,zl,w,ok⟩ := strictStep cert dom lt (Poly.finiteStrict h irr)
    exact zl.not_ge ((optimum hm).2 ⟨w,ok⟩)
  choose A D hD form using fun i => Poly.contact (cert.2.1 i) (top i)
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have dp : 0 < ∑ i, 1 / (D i:ℝ) :=
    sum_pos (fun i _ => one_div_pos.mpr (hD i)) univ_nonempty
  apply irr
  refine ⟨(1 + ∑ i, A i / D i) / (∑ i, 1 / D i),?_⟩
  push_cast
  rw [eq_div_iff dp.ne',mul_sum]
  have e : ∑ i, u i = ∑ i, (ratio m * (1 / (D i:ℝ)) - A i / (D i:ℝ)) := by
    apply sum_congr rfl; intro i _; rw [form]; ring
  rw [sum_sub_distrib,eq] at e
  linarith

#print axioms rational_ratio
end OrdinalSched
