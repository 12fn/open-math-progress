import ReductionVector
namespace A282161.Sum
open Finset

lemma scale_dvd {g h : ℕ} {r s x y : ℤ} (hxy : IsCoprime x y)
    (hr : (g:ℤ)*r=h*x) (hs : (g:ℤ)*s=h*y) : g ∣ h := by
  obtain ⟨a,b,e⟩ := hxy
  apply Int.ofNat_dvd.mp
  exact ⟨a*r+b*s,by linear_combination -a*hr - b*hs - (h:ℤ)*e⟩

lemma tag_unique {v v' : Mark} {u : ℕ} {w : ℤ}
    (hg : 0 < v.1) (h : Tagged v u w) (h' : Tagged v' u w) : v=v' := by
  obtain ⟨r,s,h₁,hu,hw,hb⟩ := h
  obtain ⟨x,y,h₂,hx,hy,hb'⟩ := h'
  have e := hu.symm.trans hx
  have e' := hw.symm.trans hy
  have hgg := Nat.dvd_antisymm (scale_dvd h₂.prim e e') (scale_dvd h₁.prim e.symm e'.symm)
  rw [← hgg] at e e'
  have hne : (v.1:ℤ) ≠ 0 := by omega
  have hr := mul_left_cancel₀ hne e
  have hs := mul_left_cancel₀ hne e'
  subst x y
  apply Prod.ext hgg
  apply Nat.ModEq.eq_of_lt_of_lt _ hb hb'
  rw [Nat.modEq_iff_dvd]
  apply h₁.cod.dvd_of_dvd_mul_right
  rw [show ((v'.2:ℤ)-v.2)*s=(r-v.2*s)-(r-v'.2*s) by ring]
  exact dvd_sub h₁.root h₂.root

def norms (k : ℕ) := (range (k+1) ×ˢ range (k+1)).filter
  fun x => x.1^2+5*x.2^2=k

lemma mem_norms {k : ℕ} {v : ℕ × ℕ} : v ∈ norms k ↔ v.1^2+5*v.2^2=k := by
  rw [norms,mem_filter,and_iff_right_iff_imp]
  intro h
  exact mem_product.mpr ⟨mem_range.mpr (by nlinarith),mem_range.mpr (by nlinarith)⟩

lemma norm_lower {k : ℕ} (h5 : k%5=1 ∨ k%5=4) :
    R k ≤ 2*(norms k).card := by
  have hh : ∀ v ∈ labels k, ∃ u : ℕ, ∃ w : ℤ, (u:ℤ)^2+5*w^2=k ∧ Tagged v u w :=
    fun _ h => mark_vector (mem_labels.mp h) h5
  choose! u w hu using hh
  have hc : (labels k).card ≤ (({true,false}:Finset Bool) ×ˢ norms k).card := by
    apply card_le_card_of_injOn (fun v => (decide (0 ≤ w v),u v,(w v).natAbs))
    · intro v hv
      apply mem_product.mpr
      constructor
      · simp;omega
      apply mem_norms.mpr
      apply Int.natCast_inj.mp
      dsimp only
      push_cast [sq_abs]
      exact (hu v hv).1
    intro v hv v' hv' e
    obtain ⟨he,hf⟩ := Prod.mk.inj e
    obtain ⟨he',ha⟩ := Prod.mk.inj hf
    have hw : w v=w v' := by simp only [decide_eq_decide] at he;omega
    have h := (hu v hv).2
    rw [hw,he'] at h
    exact tag_unique (mem_labels.mp hv).1 h (hu v' hv').2
  rw [card_product,show ({true,false}:Finset Bool).card=2 by decide] at hc
  exact (label_count (by omega : ¬5 ∣ k)).2.trans (by exact_mod_cast hc)
end A282161.Sum
