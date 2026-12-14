import J77
namespace A239428.Partial
open OMA.S_oeis_a239428 Finset Sift
open Coarse Spread Frequency Filter
open Triple (order)
open _root_.Nat hiding log
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M : ℕ} {A U : Finset ℕ}

open Translates (rank pow_rank rank_pos)

variable {l : ℕ}

theorem long_bound (hl : 4096 ≤ l) (hn : N = 2^l) (hm : 0 < M)
    (hc : length l M ≤ l) (ht : N ≤ 16*(order N)^2*(missed N (length l M)).card) :
    N ≤ 2^133*(rank l)^2*(rich N M).card := by
  have he : order N = l := hn ▸ Nat.log_pow (by decide : 1 < 2) l
  have hk : 8 ≤ l/80 := by omega
  have hx : (2^(l/80))^80 ≤ N := by
    rw [hn,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := size_bounds hl hm hc
  have hh := rich_long hk hx (by omega) h₃ (hn.symm ▸ h₄) ht h₁ (hc.trans h₂) h₅
  rw [show order (size l) = 2*order l from Nat.log_pow (by decide : 1 < 2) _] at hh
  apply hh.trans
  unfold rank
  exact le_of_eq (by ring)

theorem frequency :
    ∀ᶠ l : ℕ in atTop, ∀ M > 0, length l M ≤ l →
      2^l ≤ 2^138*(rank l)^8*M^2*(rich (2^l) M).card := by
  have hp : Tendsto (fun l : ℕ => 2^l) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [hp.eventually dichotomy,eventually_ge_atTop 4096] with l ht hl
  intro M hm hc
  have he : order (2^l) = l := Nat.log_pow (by decide : 1 < 2) _
  rcases ht (length l M) with h|h
  · have hh := rich_short (by omega : 1600 ≤ order (2^l)) (by rwa [he] : length l M ≤ _)
      (by rw [he];exact target_threshold hm hc : 4096*(order (2^l))^4*M ≤ 2^l) h
    rw [he,length,show order l+1 = rank l from rfl] at hh
    apply hh.trans
    calc
      _ = (2^120*400^2)*(rank l)^8*M^2*(rich (2^l) M).card := by ring
      _ ≤ _ := by gcongr;decide
  · apply (long_bound hl rfl hm hc h).trans
    have hu : 2^133*(rank l)^2 ≤ 2^138*(rank l)^8 := by
      have := rank_pos l
      gcongr <;> decide
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.le_mul_of_pos_right _ (by positivity)))

end
end A239428.Partial
