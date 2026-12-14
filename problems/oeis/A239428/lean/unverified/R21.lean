import R20
namespace A239428.Frequency
open OMA.S_oeis_a239428 A239428.Sift
open Triple (order depth large)
open Filter Finset
open scoped Classical

theorem settings {N H : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N) :
    Four.Settings (large (order N)) (depth (order N)) (8*N) H := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < N)
  have hd := Triple.deep_enough hk
  have he := Triple.disc_log (2*N)
  rw [show 4*(2*N)=8*N by omega,show order (2*N) = order N+1 by
    rw [mul_comm 2 N];exact Nat.log_mul_base (by decide) (by omega)] at he
  refine ⟨⟨?_,hd,by omega,?_,?_⟩,?_⟩ <;> unfold large at * <;> omega

abbrev Index := ℕ × ℕ × Bool × Bool

def indices (H : ℕ) : Finset Index :=
  Icc 1 H ×ˢ Icc 1 H ×ˢ (univ : Finset (Bool × Bool))

def testset (Y t : ℕ) (i : Index) :=
  Four.candidates Y t i.1 i.2.1 true i.2.2.1 true i.2.2.2

theorem short_info {N H x : ℕ} (hn : 1 ≤ N) (hx : x ∈ short N H) :
    N < x ∧ x ≤ 2*N ∧ (2*x-1).Prime ∧ ∃ j ∈ Icc 1 H, ∃ b, gateAt j b x := by
  simp only [short,mem_filter] at hx
  obtain ⟨hx,hj⟩ := hx
  obtain ⟨hl,hu,_,hp⟩ := enter_info hn hx
  exact ⟨hl,hu,hp,hj⟩

theorem inject_short {N H t Y : ℕ} (hn : 1 ≤ N) (hy : Y ≤ N) :
    (fiber (short N H) t).card ≤ ∑ i ∈ indices H, (testset Y t i).card := by
  refine le_trans ?_ (card_biUnion_le (s := indices H) (t := testset Y t))
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨x,y⟩ h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hy'⟩ := mem_product.mp hh
    obtain ⟨hx₁,hx₂,hx₃,j,hj,b,hb⟩ := short_info hn hx
    obtain ⟨hy₁,hy₂,hy₃,k,hk,d,hd⟩ := short_info hn hy'
    change x+y=t at he
    refine mem_biUnion.mpr ⟨(j,k,b,d),by simp [indices,hj,hk],?_⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr ?_,?_,?_,hx₃,?_⟩,hb⟩,?_⟩
    · dsimp;omega
    · dsimp;omega
    · dsimp;omega
    · change (2*(t-x)-1).Prime
      rwa [show t-x=y by omega]
    · change gateAt k d (t-x)
      rwa [show t-x=y by omega]
  · rintro ⟨x,y⟩ hx ⟨u,v⟩ hu he
    have h₁ : x+y=t := (mem_filter.mp hx).2
    have h₂ : u+v=t := (mem_filter.mp hu).2
    change x=u at he
    exact Prod.ext he (by dsimp;omega)

theorem bounded_short {N H t : ℕ} (hk : 1600 ≤ order N) (hh : H ≤ order N)
    (ht : t ∈ targets N) :
    ((fiber (short N H) t).card:ℝ) ≤ 4*(H:ℝ)^2 *
      Four.error (large (order N)) (depth (order N)) (8*N) := by
  have ho : order N ≤ N := Nat.log_le_self _ _
  have hp := Triple.depth_pow (by omega : 0 < N)
  have hd := (Nat.le_self_pow (by decide : 80 ≠ 0) (depth (order N))).trans hp
  obtain ⟨ht₁,ht₂⟩ := mem_Ioc.mp (mem_filter.mp ht).1
  have hs (i) (hi : i ∈ indices H) :
      ((testset (depth (order N)) t i).card:ℝ) ≤
        Four.error (large (order N)) (depth (order N)) (8*N) := by
    obtain ⟨j,k,b,d⟩ := i
    simp only [indices,mem_product,mem_Icc] at hi
    exact Four.candidate_bound (settings hk hh) (t := t) (j := j) (k := k)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      true b true d
  have hb := sum_le_card_nsmul (indices H) _ _ hs
  have hic : (indices H).card = 4*H^2 := by simp [indices,Nat.card_Icc];ring
  rw [nsmul_eq_mul,hic,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← Nat.cast_sum] at hb
  exact (Nat.cast_le.mpr (inject_short (by omega) hd)).trans hb
end A239428.Frequency
