import CountDigit
namespace A262954.Pack
open Finset
open scoped Classical
section
variable {s t i j n m d w k X Y Z r H L U K A R : ℕ} {f : ℕ → ℕ}

def active (A U : ℕ) := {i ∈ range U | flag A i = 1}
def cells (X U A : ℕ) := range X ×ˢ active A U
def addr (p : ℕ × ℕ) := fourth p.1 + p.2
def fiber (X U A n : ℕ) := {p ∈ cells X U A | addr p = n}

theorem sum_active (A U : ℕ) :
    present U A = ∑ i ∈ active A U, (2^7)^i := by
  rw [pres_eq,encode,active,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have := flag_le A i
  rcases (by omega : flag A i=0 ∨ flag A i=1) with h|h <;> simp [h]

theorem compact_sum (X U A : ℕ) :
    series 7 fourth X (Nat.log 2 X+1)*present U A =
    ∑ p ∈ cells X U A, (2^7)^addr p := by
  have hx : Monotone fourth := by intro a b hab; unfold fourth;gcongr
  rw [series_eq hx,sum_active,cells,sum_product,sum_mul]
  exact sum_congr rfl fun i _ => by simp [addr,pow_add,mul_sum]

theorem compact_eq (X U A : ℕ) : ∃ K, U ≤ K ∧
    series 7 fourth X (Nat.log 2 X+1)*present U A =
      encode 7 K (fun i => (fiber X U A i).card) := by
  let S := cells X U A
  let K := S.sup addr + 1 + U
  have he : ∀ p ∈ S, addr p ∈ range K := by
    intro p hp
    have hh : addr p ≤ S.sup addr := le_sup (f:=addr) hp
    rw [mem_range]
    unfold K;omega
  refine ⟨K,by unfold K;omega,?_⟩
  rw [compact_sum,encode,← sum_fiberwise_of_maps_to he (fun p => (2^7)^addr p)]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

theorem fiber_inj (X U A n : ℕ) : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑(fiber X U A n) := by
  intro p hp q hq he
  have hh : fourth p.1 + p.2 = fourth q.1 + q.2 :=
    (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  change p.1=q.1 at he
  rw [he] at hh
  exact Prod.ext he (Nat.add_left_cancel hh)

theorem fiber_card (X U A n : ℕ) : (fiber X U A n).card ≤ X := by
  apply le_trans _ (card_range X).le
  exact card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    (fiber_inj ..)

theorem addr_good (he : checksum K (binary Y Z H) = Y*(Z+H)) {p : ℕ × ℕ}
    (h : p ∈ fiber X U (binary Y Z H) n) :
    ∃ y, OMA.S_oeis_a262954.P n p.1 y := by
  obtain ⟨hp,hn⟩ := mem_filter.mp h
  have ht := (mem_filter.mp (mem_product.mp hp).2).2
  obtain ⟨q,hq⟩ := card_pos.mp (flag_hit he ht)
  have hv := good q (mem_filter.mp hq).2
  have hz : q.1.val=0 := by have := q.1.isLt;omega
  change p.1^4+p.2 = n at hn
  obtain ⟨hy,z,hz'⟩ := hv
  rw [hz] at hz'
  refine ⟨_,hy,z,?_⟩
  norm_num at hz'
  omega

theorem fiber_good (he : checksum K (binary Y Z H) = Y*(Z+H))
    (hh : 2 ≤ (fiber X U (binary Y Z H) n).card) : GoalAt n := by
  obtain ⟨p,hp,q,hq,hh⟩ := one_lt_card.mp hh
  obtain ⟨y,hy⟩ := addr_good he hp
  obtain ⟨v,hv⟩ := addr_good he hq
  exact ofTwo hy hv (.inl (fun h => hh (fiber_inj _ _ _ _ hp hq h)))

end
end A262954.Pack
