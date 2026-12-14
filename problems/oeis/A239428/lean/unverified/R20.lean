import R19
namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset

theorem population_le {N : ℕ} (hn : 0 < N) (hc : N ≤ 8*(order N)^2*(enters N).card) :
    (population N).card ≤ 2*(targets N).card := by
  have hp := card_le_card (enters_sub N)
  have hm := hc.trans (Nat.mul_le_mul_left (8*(order N)^2) hp)
  have hc' : N ≤ 16*(order N)^2*(population N).card := by
    linarith only [hm,hn]
  have hv := many_pairs hn (Subset.rfl : population N ⊆ population N) hc'
  have hs := sum_le_card_nsmul (targets N) (fun n => (fiber (population N) n).card)
    (population N).card (fun n _ => fiber_size N (3*N) n)
  rw [smul_eq_mul] at hs
  have hg : 0 < (population N).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hm
    omega
  apply Nat.le_of_mul_le_mul_right _ hg
  linarith only [hv,hs]

open scoped Classical
noncomputable section
def short (N H : ℕ) :=
  (enters N).filter fun x => ∃ j ∈ Icc 1 H, ∃ b : Bool, gateAt j b x

def long (N H : ℕ) := enters N \ short N H

theorem stays {x H N : ℕ} (hn : 0 < N) (hx : x ∈ long N H) :
    ∀ j ≤ H, intervalCount (x+j) = intervalCount x := by
  obtain ⟨hx',hh⟩ := mem_sdiff.mp hx
  obtain ⟨hl,hu,_,_⟩ := enter_info hn hx'
  simp only [short,mem_filter,hx',true_and] at hh
  push Not at hh
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have ha : ¬ (x+(j+1)).Prime := hh _ (mem_Icc.mpr ⟨by omega,hj⟩) false
    have hb : ¬ (2*(x+(j+1))-1).Prime := hh _ (mem_Icc.mpr ⟨by omega,hj⟩) true
    have ht := step_eq (x+j) (by omega)
    rw [show 2*(x+j)+1=2*(x+(j+1))-1 by omega,add_assoc,if_neg ha,if_neg hb] at ht
    exact ht.trans (ih (by omega))

theorem apart {x y H N : ℕ} (hn : 0 < N) (hx : x ∈ long N H)
    (hy : y ∈ long N H) (hlt : x < y) : x+H < y := by
  by_contra! h
  have he := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have h₁ := stays hn hx (y-x) (by omega)
  have h₂ := stays hn hx (y-1-x) (by omega)
  rw [Nat.add_sub_of_le hlt.le] at h₁
  rw [Nat.add_sub_of_le (by omega : x ≤ y-1)] at h₂
  omega

theorem long_count {N H : ℕ} (hn : 0 < N) (hh : H ≤ N) :
    (long N H).card * H ≤ (population N).card := by
  have hs : Set.MapsTo (fun z : ℕ × ℕ => z.1+z.2) ↑(long N H ×ˢ range H) ↑(population N) := by
    rintro ⟨x,i⟩ hx
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hl,hu,hp,_⟩ := enter_info hn (mem_sdiff.mp hx).1
    have he := mem_range.mp hi
    change x+i ∈ population N
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,by rwa [stays hn hx i he.le]⟩
  have hi : Set.InjOn (fun z : ℕ × ℕ => z.1+z.2) ↑(long N H ×ˢ range H) := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hl := mem_range.mp hi
    have hu := mem_range.mp hj
    change x+i=y+j at he
    rcases lt_trichotomy x y with ht|ht|ht
    · have := apart hn hx hy ht
      omega
    · exact Prod.ext ht (show i=j by omega)
    · have := apart hn hy hx ht
      omega
  have ht := card_le_card_of_injOn _ hs hi
  rwa [card_product,card_range] at ht

theorem short_count {N H : ℕ} (hn : 0 < N) (hh : H ≤ N)
    (ht : 2*(population N).card < H*(enters N).card) :
    (enters N).card ≤ 2*(short N H).card := by
  have he : (long N H).card + (short N H).card = (enters N).card :=
    card_sdiff_add_card_eq_card (by intro x hx; simp only [short,mem_filter] at hx;exact hx.1)
  have hl := long_count hn hh
  by_contra! h
  have hc : H*(enters N).card ≤ H*(2*(long N H).card) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith only [hc,ht,hl]
end
end A239428.Frequency
