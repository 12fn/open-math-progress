import R94
namespace A239428.Search
open OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Triple (order depth base)
open Finset Filter
open Real (log)

def sieveSet (b k : ℕ) := (range (2*k)).filter (fun i => (b+1+i).Prime)

theorem counting (b k : ℕ) :
    Nat.primeCounting (b+2*k) = Nat.primeCounting b + (sieveSet b k).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show b+2*k+1=b+1+2*k by omega,Nat.count_add,Nat.count_eq_card_filter_range _ (2*k)]
  rfl

theorem exclude {p b k : ℕ} (hp : p.Prime) (hb : p ≤ b) :
    (support (sieveSet b k) p).card+1 ≤ p := by
  let u := back p 0 ((b+1)%p)
  have hu : u < p := Nat.mod_lt _ hp.pos
  have he : u ∉ support (sieveSet b k) p := by
    intro h
    obtain ⟨x,hx,h⟩ := mem_image.mp h
    have hd : p ∣ b+1+x := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,h]
      exact back_add hp.pos (Nat.mod_lt _ hp.pos)
    exact Nat.not_prime_of_dvd_of_lt hd hp.two_le (by omega) (mem_filter.mp hx).2
  have hs : insert u (support (sieveSet b k) p) ⊆ range p := by
    intro a ha
    rcases mem_insert.mp ha with h|h
    · exact mem_range.mpr (by omega)
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hh := card_le_card hs
  rwa [card_insert_of_notMem he,card_range] at hh

theorem uniform :
    ∃ D : ℕ, ∀ k b : ℕ, 1600 ≤ order k → k ≤ b →
      order k*(sieveSet b k).card ≤ D*k := by
  have h₀ := Triple.base_pos 8
  obtain ⟨D,hD⟩ := exists_nat_gt ((20480:ℝ)*(1+10*log 8)/base 8)
  rw [div_lt_iff₀ h₀] at hD
  refine ⟨D,?_⟩
  intro k b hk hb
  have h₁ : order k ≤ k := Nat.log_le_self _ _
  have h₂ := Triple.depth_pow (by omega : 0 < k)
  have h₃ := Triple.deep_enough hk
  unfold Triple.large at h₃
  let Y := depth (order k)
  have hy : 8 ≤ Y := by unfold Y;omega
  have hh : Y ≤ k := (Nat.le_self_pow (by decide : 80 ≠ 0) _).trans h₂
  have ht := Translates.general_bound (K := 8) (s := 1) (P := primes 8 Y)
    (X := 2*k) (A := sieveSet b k) le_rfl hy le_rfl (by decide) Subset.rfl
    (by simp;norm_num) (by
      rw [pow_one]
      exact (Nat.pow_le_pow_right (by omega : 0 < Y) (by decide : 40 ≤ 80)).trans
        (h₂.trans (by omega))) (filter_subset ..)
    (fun p h => exclude (prime_info.mp h).1 ((prime_info.mp h).2.2.trans (hh.trans hb)))
  simp only [Nat.cast_mul,Nat.cast_ofNat,pow_one] at ht
  have hl : (order k:ℝ) ≤ 320*log Y := Triple.depth_log hk
  have he : (order k:ℝ)*(sieveSet b k).card ≤ (D:ℝ)*k := by
    apply le_of_mul_le_mul_right _ h₀
    linarith only [ht,mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_right hl (show 0 ≤ (sieveSet b k).card * base 8 by positivity)]
  exact_mod_cast he
end A239428.Search
