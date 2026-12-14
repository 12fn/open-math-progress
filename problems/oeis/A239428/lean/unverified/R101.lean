import R100
namespace A239428.Search
open OMA.S_oeis_a239428
open Triple (order order_tends)
open Finset Filter

theorem least_family :
    ∃ B : ℕ, ∀ M : ℕ, ∃ y H : ℕ, M < y ∧ M ≤ H ∧
      (∀ s ≤ 2*H, (intervalCount s).Prime → Least (y+s) s) ∧
      ∀ s ∈ Ioc H (2*H), order (y+s)*order (order (y+s)) < B*s := by
  obtain ⟨D,hD⟩ := long_desert
  let B := 4*(D+1)
  have hb : 0 < B := by unfold B;omega
  refine ⟨B,?_⟩
  intro M
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  obtain ⟨U,hU⟩ := eventually_atTop.mp ((order_tends.eventually (eventually_ge_atTop (B*M))).and
    ((order_tends.comp order_tends).eventually (eventually_ge_atTop 1)))
  obtain ⟨n,hn,he⟩ := hD (U+2*T+2*M)
  obtain ⟨hk,hl⟩ := hU n (by omega)
  change 1 ≤ order (order n) at hl
  let L := order n * order (order n)
  let H := L/B
  have hH : M ≤ H := by
    rw [show H=L/B from rfl,Nat.le_div_iff_mul_le hb,mul_comm M]
    exact hk.trans (Nat.le_mul_of_pos_right _ hl)
  obtain ⟨y,hy',hu,hy,hg⟩ := before (n := n) (hT _ (by omega))
  have hd : L ≤ D*(n-y) := he _ (by omega) (by rwa [show n-(n-y)=y by omega])
  have h₁ : B*H ≤ L := Nat.mul_div_le _ _
  have h₂ : y+2*H ≤ n := by
    have he' : B*(2*H) ≤ B*(n-y) := by
      unfold B at *
      linarith only [hd,h₁,Nat.zero_le (n-y),Nat.zero_le (D*(n-y))]
    have ht := Nat.le_of_mul_le_mul_left he' hb
    omega
  refine ⟨y,H,by omega,hH,fun s hs hp => least_of_gap hy hg (by omega) (by omega) hp,?_⟩
  intro s hs
  obtain ⟨hs,ht⟩ := mem_Ioc.mp hs
  have ho : order (y+s) ≤ order n := Nat.log_mono_right (by omega)
  have he : L < B*(H+1) := Nat.lt_mul_div_succ L hb
  exact lt_of_le_of_lt (Nat.mul_le_mul ho (Nat.log_mono_right (b := 2) ho))
    (he.trans_le (Nat.mul_le_mul_left B hs))

theorem fixed_least {s : ℕ} (hs : (intervalCount s).Prime) (M : ℕ) :
    ∃ n > M, Least n s := by
  obtain ⟨_,hh⟩ := least_family
  obtain ⟨y,H,hy,hH,he,_⟩ := hh (M+s)
  exact ⟨y+s,by omega,he s (by omega) hs⟩

theorem large_least :
    ∃ B : ℕ, ∀ M : ℕ, ∃ n > M, ∃ s, Least n s ∧ order n * order (order n) < B*s := by
  obtain ⟨B,hh⟩ := least_family
  obtain ⟨T,hT⟩ := eventually_atTop.mp interval_good
  refine ⟨B,?_⟩
  intro M
  obtain ⟨y,H,hy,hH,he,hg⟩ := hh (M+T)
  obtain ⟨s,hl,hu,hp⟩ := hT H (by omega)
  exact ⟨y+s,by omega,s,he s hu hp,hg s (mem_Ioc.mpr ⟨hl,hu⟩)⟩
end A239428.Search
#print axioms A239428.Search.large_least
