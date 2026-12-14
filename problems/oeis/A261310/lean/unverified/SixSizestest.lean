import FiveShift
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R P : ℕ} {l u v w : List ℕ} {A S : Finset ℕ}

theorem five_length (h : Word c l) (hl : ∀ x ∈ l, x ∈ S) (hs : S.card=5)
    (hf : ∀ x ∈ S, 1<x) : l.length+1 < 2^99 := by
  by_cases hh : 7^5 < l.length+1
  case neg => omega
  have hn : S.Nonempty := card_pos.mp (by omega)
  let R := S.max' hn
  have hr : R ∈ S := max'_mem _ _
  have hp := hf R hr
  have hd := h.five_shift hl hs hf hh hp.bot_lt (fun x hx => le_max' S x hx)
  have hc : l.count R ≤ 2^79 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<R-1)
    exact ((count_distance l R).trans hd).trans (by omega)
  have hb : ∀ {d u}, Word d u → (∀ x ∈ u, x ∈ S.erase R) → u.length+1 ≤ 708600 := by
    intro d u hu ha
    exact Nat.succ_le_succ (hu.four_length ha (by rw [card_erase_of_mem hr,hs])
      (fun x hx => hf _ (mem_erase.mp hx).2))
  have := h.divide_at hl hb
  omega

end ZeroSpacing.Word
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem sizes_product (hc : ¬(X n).Prime) :
    2^112 ≤ 144*2^(sizes b n).card*(K b n+1) := by
  have hr := h.root112 hc
  have hb : B b*B b ≤ 12*X b := by
    have hh : B b*B b ≤ 11*X b+10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  apply hr.trans
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < B b)
  apply (hb.trans (Nat.mul_le_mul_left _ (h.size_bound hc))).trans
  exact le_of_eq (by ring)

theorem six_sizes (hc : ¬(X n).Prime) : 6 ≤ (sizes b n).card := by
  have h5 := h.five_sizes hc ((show N₁ ≤ N₂ by decide +kernel).trans (h.starts_after hc))
  by_contra! hh
  have he : (sizes b n).card=5 := by omega
  have hk := h.sizes_product hc
  obtain ⟨l,hw,hl,hv⟩ := h.word h.lt le_rfl
  have hm := hw.five_length (by
    intro r hr
    obtain ⟨i,hi,hj,hg,rfl⟩ := hv _ hr
    exact mem_image_of_mem _ (mem_events.mpr ⟨⟨hi,hj⟩,hg⟩)) he (by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      exact (mem_events.mp hi).2)
  rw [he] at hk
  omega
end Cycle
end ZeroSpacing

