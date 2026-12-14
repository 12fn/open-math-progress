import R85
namespace A239428.Valley
open A239428.Grid OMA.S_oeis_a239428
open Finset Filter
open Triple (order order_tends)
open scoped Classical

theorem saving_le {N : ℕ} (hn : 0 < N) (hk : 0 < order N) : saving (order N) ≤ N :=
  (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.div_le_self _ 2).trans ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans
      (root_low hk)))).trans (Nat.pow_log_le_self 2 hn.ne')

theorem rare {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, (irregular A N).card * saving (order N) ≤ 2*len (order N)*N := by
  filter_upwards [shift_to_pole ha,rare_poles ha,order_tends.eventually
    (eventually_gt_atTop 0),eventually_gt_atTop 0] with N ht hp hk hn
  let v := len (order N)
  let F := fun q => (poles A N q).image (·+q)
  have hs : irregular A N ⊆ Ioc N (N+v) ∪ (Icc 1 v).biUnion F := by
    intro n h
    by_cases hl : N+v < n
    · obtain ⟨q,hq,he⟩ := ht _ h hl
      have hq' : q ≤ v := (mem_Icc.mp hq).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,
        mem_image.mpr ⟨n-q,he,Nat.sub_add_cancel (by omega)⟩⟩)
    · exact mem_union_left _ (mem_Ioc.mpr
        ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,by omega⟩)
  have h₁ := (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add
    (le_refl _) card_biUnion_le))
  rw [Nat.card_Ioc,Nat.add_sub_cancel_left] at h₁
  have h₂ (q) (h : q ∈ Icc 1 v) : (F q).card*saving (order N) ≤ N :=
    (Nat.mul_le_mul_right _ card_image_le).trans
      (hp _ (mem_Icc.mp h).1 (mem_Icc.mp h).2).le
  have h₃ := sum_le_sum h₂
  rw [← sum_mul,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h₃
  change (irregular A N).card * saving (order N) ≤ 2*v*N
  linarith only [h₃,Nat.mul_le_mul_right (saving (order N)) h₁,
    Nat.mul_le_mul_left v (saving_le hn hk)]

theorem alternative {A : ℝ} (ha : 0 < A) :
    ∀ᶠ N : ℕ in atTop, ∃ D ⊆ Ioc N (2*N),
      D.card * saving (order N) ≤ 2*len (order N)*N ∧
      ∀ n ∈ Ioc N (2*N), n ∉ D → a n ≤ 1 →
      ∀ d ∈ Icc 1 (len (order N)),
        A*(order N:ℝ)^2*len (order N)*(ordered (n-d)).card ≤ N := by
  filter_upwards [rare ha] with N hn
  refine ⟨irregular A N,filter_subset ..,hn,?_⟩
  intro n hn hh hc d hd
  by_contra! h
  exact hh (mem_filter.mpr ⟨hn,hc,d,(mem_Icc.mp hd).1,(mem_Icc.mp hd).2,h⟩)
end A239428.Valley
#print axioms A239428.Valley.alternative
