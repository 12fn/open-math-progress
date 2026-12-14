import LightMod
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d m R P k H N J Y n U g : ℕ} {l u : List ℕ} {A S : Finset ℕ}

def boundedPart (S A : Finset ℕ) (n H P : ℕ) : Prop :=
  A ⊆ S ∧ A.card=n ∧ (∀ x ∈ S \ A, x ≤ H) ∧
     (∏ i ∈ S, i) ≤ P*(∏ i ∈ A, i)

theorem start_part (h : Word c l) (hl : ∀ x ∈ l, x ∈ S)
    (hf : ∀ x ∈ S, 1<x) (hc : S.card=n+1) (ha : S.card*S.card ≤ U)
    (hd : (S.card+2)^S.card < l.length+1) :
    ∃ B, boundedPart S B n U U := by
  obtain ⟨x,B,hx,he,rfl,hx'⟩ := take_min hc
  have hv : x ≤ U := by
    by_contra! hn
    have hh := h.edge_length hl (A:=S) (fun z hz => ⟨z,hz,dvd_refl _⟩) hx'
      (by omega) (fun z hz => (hf z hz).bot_lt)
    exact hd.not_ge hh
  refine ⟨S.erase x,erase_subset _ _,he,?_,?_⟩
  · intro y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    rwa [show y=x from by_contra fun hne => hn (mem_erase.mpr ⟨hne,hy⟩)]
  rw [←mul_prod_erase _ (fun i => i) hx]
  exact Nat.mul_le_mul_right _ hv

theorem grow_part (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hd : N < l.length+1)
    (hb : boundedPart S A (m+1) H P) (hk : 0<k) (hh : 0<H)
    (hn : J^(m+1) ≤ N) (hu : 10*S.card^2*(k*H) ≤ J) (hj : 2*(k+1) ≤ J)
    (hy : 2*S.card^2*(k*H) ≤ Y)
    (hv : ∀ {d w}, Word d w → (∀ x ∈ w, x ∈ S \ A) → w.length ≤ k) :
    ∃ B, boundedPart S B m Y (P*Y) := by
  obtain ⟨ha,hc,hf,hp⟩ := hb
  have hle : m+1 ≤ S.card := hc.ge.trans (card_le_card ha)
  have hle' : 2*(m+1)^2*(k*H) ≤ Y :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))).trans hy
  obtain ⟨x,B,_,hx,hB,hB',hf',he⟩ := h.peel_grid hl hd ha hc hf hk hh (by
    apply le_trans _ hn
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 2))).trans hu) m) hj) hv
  refine ⟨B,hB',hB,fun y hy => (hf' y hy).trans hle',hp.trans ?_⟩
  rw [he,mul_assoc P]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hx.trans hle'))

end ZeroSpacing.Word

