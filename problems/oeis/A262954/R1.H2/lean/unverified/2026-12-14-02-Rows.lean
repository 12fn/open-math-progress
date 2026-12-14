import Base
namespace A262954.BoxSum
open Finset DivSum Local Arc
open scoped Classical
noncomputable section
variable {n x d v H L X Y T R U a b : ℕ} {c B : ℝ} {f g : ℕ → ℝ}

variable {A : ℕ → ℕ → ℝ} {r : ℕ → ℕ}

def partialD (A : ℕ → ℕ → ℝ) (l d : ℕ) := ∑ x ∈ range l, A x d
def rect (A : ℕ → ℕ → ℝ) (l X : ℕ) := block (partialD A l) 0 X
def weighted (A : ℕ → ℕ → ℝ) (r : ℕ → ℕ) (H T : ℕ) :=
  ∑ x ∈ range H, block (fun d => W T (r x) d * A x d) 0 (5*T)

theorem initial (ha : Antitone r) (H v : ℕ) :
    ∃ L ≤ H, ((range H).filter fun x => v < r x) = range L := by
  let S := (range H).filter fun x => v < r x
  by_cases he : S.Nonempty
  · let a := S.max' he
    obtain ⟨hh,hk⟩ := mem_filter.mp (show a ∈ S from max'_mem S he)
    refine ⟨a+1,mem_range.mp hh,?_⟩
    ext x
    rw [mem_range,Nat.lt_succ_iff]
    refine ⟨fun hx => le_max' S x hx,?_⟩
    intro hx
    exact mem_filter.mpr ⟨mem_range.mpr (hx.trans_lt (mem_range.mp hh)),hk.trans_le (ha hx)⟩
  exact ⟨0,Nat.zero_le _,by rw [range_zero];exact not_nonempty_iff_eq_empty.mp he⟩

theorem decompose (ha : Antitone r) (hl : ∀ x < H, 2*T^2 ≤ r x)
    (hu : ∀ x < H, r x ≤ 5*T^2) (A : ℕ → ℕ → ℝ) :
    ∃ l : ℕ → ℕ, (∀ v, l v ≤ H) ∧ weighted A r H T =
      block (fun d => W T (2*T^2) d * partialD A H d) 0 (5*T) +
      ∑ v ∈ Ico (2*T^2) (5*T^2),
        block (fun d => piece T v d * partialD A (l v) d) 0 (5*T) := by
  choose l hh he using initial ha H
  refine ⟨l,hh,?_⟩
  let V := Ico (2*T^2) (5*T^2)
  have hw (d : ℕ) (hd : d ∈ Ioc 0 (5*T)) (x : ℕ) (hx : x ∈ range H) :
      W T (r x) d*A x d = W T (2*T^2) d*A x d +
        ∑ v ∈ V, if v < r x then piece T v d * A x d else 0 := by
    rw [W_diff (mem_Ioc.mp hd).1 _ _ _ (hl x (mem_range.mp hx)),add_mul,sum_mul,← sum_filter]
    have h₀ := hu x (mem_range.mp hx)
    rw [show V.filter (fun v => v < r x)=Ico (2*T^2) (r x) by ext; simp [V]; omega]
  unfold weighted block
  rw [sum_comm,sum_comm (s:=Ico (2*T^2) (5*T^2)),← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_congr rfl (hw d hd),sum_add_distrib,partialD,mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [← sum_filter,he v,partialD,mul_sum]

theorem weighted_le (ha : Antitone r) (hl : ∀ x < H, 2*T^2 ≤ r x)
    (hu : ∀ x < H, r x ≤ 5*T^2) (ht : 0<T) (hn : 0 ≤ B)
    (hb : ∀ l ≤ H, ∀ i, T ≤ i → i ≤ 5*T → |rect A l i| ≤ B) :
    |weighted A r H T| ≤ 7*T*B := by
  obtain ⟨l,hh,he⟩ := decompose ha hl hu A
  rw [he]
  apply (abs_add_le ..).trans
  apply (add_le_add (base_bound ht (hb H le_rfl))
    ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun v hv =>
      interval_bound ht hn (hb (l v) (hh v)) (mem_Ico.mp hv).1 (mem_Ico.mp hv).2)))).trans
  rw [sum_const,Nat.card_Ico,show 5*T^2-2*T^2=3*T^2 by omega,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by field_simp;ring)
end
end A262954.BoxSum
