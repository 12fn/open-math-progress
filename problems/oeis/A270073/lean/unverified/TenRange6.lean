import TenPacked6
namespace FourSquareRefinement.TenSieve
variable {p q l m n k x y : ℕ}
lemma read.out {z : ℕ} (h : read q z) : ∃ x y a b, smooth q x y a b :=
  ⟨_,_,_,_,h⟩

lemma ranged (h : eligible p q) (hl : 1487≤q) (hu : q<100000) :
    ∃ x y a b, smooth q x y a b := by
  have hp := h.1
  have hc := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp
    (show ¬q≤316 by omega))
  have hi : q/40/100<25 := by omega
  have hj : q/40%100<100 := Nat.mod_lt _ (by decide)
  have hz : 100*(q/40/100)+q/40%100=q/40 := by omega
  have hs := smooth_cert ⟨q/40/100,hi⟩ ⟨q/40%100,hj⟩
  change row (100*(q/40/100)+q/40%100) _ at hs
  rw [hz] at hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs
  rcases positions h with ht|ht|ht|ht
  · rw [show 40*(q/40)+7=q by omega] at h₁
    exact (h₁ hl hc.gcd_eq_one).out
  · rw [show 40*(q/40)+11=q by omega] at h₂
    exact (h₂ hl hc.gcd_eq_one).out
  · rw [show 40*(q/40)+19=q by omega] at h₃
    exact (h₃ hl hc.gcd_eq_one).out
  rw [show 40*(q/40)+23=q by omega] at h₄
  exact (h₄ hl hc.gcd_eq_one).out

theorem range_bound (h : MinimalFailure p m) (hp : p.Prime)
    (hq : eligible p q) (hh : q<100000) : m<35*q := by
  by_contra! hv
  obtain ⟨l,he,hl,hm,hn⟩ := obstruction h hp hq (by omega)
  have hu : 1487≤l := by
    by_contra! ht
    obtain ⟨x,y,hxy⟩ := possible he ht
    exact hn x y hxy
  obtain ⟨x,y,a,b,hxy⟩ := ranged he hu (by omega)
  obtain ⟨s,hs,ht⟩ := drop_smooth h hp he (by omega) hxy
  exact (not_le.mpr ht) (hm s hs)
end FourSquareRefinement.TenSieve
