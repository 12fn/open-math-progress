import FiveStep
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem next_cap {k H : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : 2^78*R < distance l) (hr : 0<R) (hb : ∀ x ∈ S, x ≤ R)
    (ha : A ⊆ S) (hc : A.card=m+1) (hm : m+1 ≤ 5)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) (hu : k*H ≤ 2^32)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 40*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 40*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min hc
  have ho := h.gap_offsets hk hh (fun y hy hn => mem_sdiff.mpr ⟨hl y hy,hn⟩) hf hv
  have hl' := h.force_min hd hr ho (Nat.mul_pos hk hh) hu (by omega) (by omega) hx'
    (fun y hy => hb y (ha hy))
  rw [hc] at hl'
  refine ⟨x,_,hx,hl',he,(erase_subset _ _).trans ha,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  by_cases he' : y=x
  · rwa [he']
  have hh' := hf y (mem_sdiff.mpr ⟨hy,fun hv => hn (mem_erase.mpr ⟨he',hv⟩)⟩)
  exact (hh'.trans (Nat.le_mul_of_pos_left _ hk)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem five_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) (hh : 7^5 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 25 ∧ B.card=4 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 25) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min (m:=4) hs
  have hv : x ≤ 25 := by
    by_contra! hn
    have hh' := h.edge_length hl (A:=S) (fun z hz => ⟨z,hz,dvd_refl _⟩) hx'
      (by rw [hs];omega) (fun z hz => (hf z hz).bot_lt)
    rw [hs] at hh'
    exact hh.not_ge hh'
  refine ⟨x,_,hx,hv,he,erase_subset _ _,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  rwa [show y=x from by_contra fun hne => hn (mem_erase.mpr ⟨hne,hy⟩)]

end ZeroSpacing.Word

