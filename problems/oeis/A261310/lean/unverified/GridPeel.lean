import GapTower
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem peel_grid {k H N : ℕ} (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hd : N < l.length+1)
    (ha : A ⊆ S) (hc : A.card=m+1)
    (hf : ∀ x ∈ S \ A, x ≤ H) (hk : 0<k) (hh : 0<H) 
    (hu : (10*(m+1)^2*(k*H))^m*(2*(k+1)) ≤ N)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ x B, x ∈ A ∧ x ≤ 2*(m+1)^2*(k*H) ∧
      B.card=m ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 2*(m+1)^2*(k*H)) ∧
      (∏ a ∈ A, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min hc
  have hs : shortLight (S \ A) (k*H) (k+1) := short_by_count hk hh hf hv
  have hl' : x ≤ 2*(m+1)^2*(k*H) := by
    by_contra! hn
    have ht := h.ladder_length (A:=A) (by
      intro y hy
      by_cases he : y ∈ A
      · exact .inr he
      exact .inl (mem_sdiff.mpr ⟨hl _ hy,he⟩)) hs (by positivity) hc
      (by rw [hc];exact fun y hy => hn.le.trans (hx' _ hy))
    rw [hc] at ht
    exact hd.not_ge (ht.trans hu)
  refine ⟨x,_,hx,hl',he,(erase_subset _ _).trans ha,?_,(mul_prod_erase _ (fun i => i) hx).symm⟩
  intro y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  by_cases he' : y=x
  · rwa [he']
  have hh' := hf y (mem_sdiff.mpr ⟨hy,fun hv => hn (mem_erase.mpr ⟨he',hv⟩)⟩)
  exact (hh'.trans (Nat.le_mul_of_pos_left _ hk)).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem six_floor (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=6)
    (hf : ∀ x ∈ S, 1<x) (hh : 8^6 < l.length+1) :
    ∃ x B, x ∈ S ∧ x ≤ 36 ∧ B.card=5 ∧ B ⊆ S ∧ (∀ y ∈ S \ B, y ≤ 36) ∧
      (∏ a ∈ S, a) = x*∏ a ∈ B, a := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min (m:=5) hs
  have hv : x ≤ 36 := by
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

