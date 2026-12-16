import D27
namespace A239428.Classes
open Finset Filter OMA.S_oeis_a239428 A239428.Sift A239428.Residues
open Real (log)
open scoped Classical


variable {A : Finset ℕ} {N K L Y q k p : ℕ} {R : ℕ → Finset ℕ} {c : ℝ}

theorem tax_more (hq : 0 < q) (he : tax q ≤ 1/8) (hp : p.Prime) (hl : 8 ≤ p) :
    tax (q*p) ≤ 1/2 := by
  unfold tax at *
  rw [Nat.primeFactors_mul hq.ne' hp.ne_zero,hp.primeFactors]
  have ht := sum_union_inter (s₁ := q.primeFactors) (s₂ := {p}) (f := fun i => 2/(i:ℝ))
  rw [sum_singleton] at ht
  have hh : 0 ≤ ∑ i ∈ q.primeFactors ∩ {p}, 2/(i:ℝ) := sum_nonneg fun _ _ => by positivity
  have hu : 2/(p:ℝ) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < p)]
    linarith only [show (8:ℝ) ≤ p by exact_mod_cast hl]
  linarith

theorem two_classes (A : Finset ℕ) (a b : ℕ) (hc : q.Coprime p) :
    bucket (bucket A q a) p b ⊆
      bucket A (q*p) ((Nat.chineseRemainder hc a b).val%(q*p)) := by
  intro x hx
  obtain ⟨hx,hb⟩ := mem_filter.mp hx
  obtain ⟨hx,ha⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,Nat.chineseRemainder_modEq_unique hc
    (show x ≡ a [MOD q] from ha.trans (by rw [← ha,Nat.mod_mod]))
    (show x ≡ b [MOD p] from hb.trans (by rw [← hb,Nat.mod_mod]))⟩

theorem double_bucket (s : Setup A N K Y) (hq : 0 < q) (he : tax q ≤ 1/8) (hv : q ≤ Y)
    (hp : p ∈ primes K Y) (hu : ¬ p ∣ q) (a b : ℕ) :
    ((bucket (bucket A q a) p b).card:ℝ) * (q*(factor K*log Y^2)) ≤ 32*(N:ℝ)/p := by
  obtain ⟨hpr,hpl,hpy⟩ := prime_info.mp hp
  have hc := (hpr.coprime_iff_not_dvd.mpr hu).symm
  have hY : 0 < Y := by omega
  have hh : Y^40*(q*p) ≤ N := calc
    _ ≤ Y^40*Y^2 := by rw [sq]; gcongr
    _ ≤ Y^80 := by rw [← pow_add];exact Nat.pow_le_pow_right hY (by decide)
    _ ≤ _ := s.hn
  have hf := factor_pos K
  rw [le_div_iff₀ (by exact_mod_cast hpr.pos : (0:ℝ) < p)]
  have h := spread_one s (Nat.mul_pos hq hpr.pos) hh
    (tax_more hq he hpr (s.hk.trans hpl.le)) ((Nat.chineseRemainder hc a b).val%(q*p))
  rw [Nat.cast_mul] at h
  have hs := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (two_classes A a b hc))
  linarith only [h,mul_le_mul_of_nonneg_right hs
    (show (0:ℝ) ≤ q*(p:ℝ)*(factor K*log Y^2) by positivity)]

end A239428.Classes
