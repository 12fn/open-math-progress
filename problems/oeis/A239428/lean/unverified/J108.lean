import J107
namespace A239428.Thin
open OMA.S_oeis_a239428 Finset Sift Frequency Translates Partial Filter Asymmetric Collision
open Triple (order base)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q a₀ s K v Z R : ℕ} {A U B T E : Finset ℕ}

theorem inner_grid :
    ∀ᶠ H : ℕ in atTop, ∀ k, k^20 ≤ H → 2^220 ≤ k → order H ≤ k →
      ∀ M, 2^130*M ≤ k →
      ∃ n, 0 < n ∧ n ≤ H ∧ ∃ f, Select f (k^2) n ∧
        H ≤ 2^127*(scores f n (k^2) (k^3) H M).card := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (unremoved.and (Triple.order_tends.eventually (eventually_ge_atTop 640)))
  filter_upwards [eventually_ge_atTop (2*B)] with H hH
  intro k hl hk ho M hm
  have hp : 2 ≤ k := by omega
  have hu : k^3 ≤ H := (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 20)).trans hl
  have hx : k^2*2 ≤ H := (Nat.mul_le_mul_left (k^2) hp).trans (by rw [← pow_succ];exact hu)
  let n := H/k^2*k^2
  have hv : H < n+k^2 := by
    unfold n
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have hn : n ≤ H := Nat.div_mul_le_self ..
  obtain ⟨hc,he⟩ := hB n (by omega)
  have hh : order n ≤ k := (Nat.log_mono_right hn).trans ho
  have hg := grid he hc (Nat.pow_le_pow_left hh 2) (dvd_mul_left (k^2) _)
  obtain ⟨f,hf⟩ := selection (k^2) n
  have ht : 0 < n := by
    have hkp : 0 < k^2 := by positivity
    omega
  refine ⟨n,ht,hn,f,hf,score_mass hf ht hn hu (Nat.pow_le_pow_right (by omega) (by decide)) (by positivity) ?_ ?_⟩
  · exact (Nat.mul_le_mul_right _ hm).trans (pow_succ' ..).ge
  exact (by omega : H ≤ 2*n).trans hg

theorem two_scales (h : Setup N H (J*H) k Z)
    (he : J*H ≤ 8*(order (J*H))^2*(enters (J*H)).card)
    (hm : 2^130*M ≤ k) (hn : X ≤ N) (hx : 2*N+3*(J*H) ≤ 3*X)
    (hc : 2*N ≤ 2^124*(H*(cells N H 0).card))
    (hi : ∃ n, 0 < n ∧ n ≤ H ∧ ∃ f, Select f (k^2) n ∧
        H ≤ 2^127*(scores f n (k^2) (k^3) H M).card) :
    X ≤ 2^254*factor (J*H)*(goodTotals X M).card := by
  obtain ⟨g,hg⟩ := selection H N
  have hp := h.basic
  have h₀ : 1 ≤ factor (J*H) := by
    unfold factor
    rw [h.level]
    have h₁ : 0 < k := hp.1
    have h₂ := rank_pos k
    have h₃ := rank_pos (rank k)
    exact Nat.succ_le_of_lt (by positivity)
  rcases cases_grid h he hg (by omega : M ≤ k) hn hx hc with ha|ha
  · exact ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  obtain ⟨n,hl,hu,f,hf,hb⟩ := hi
  have ht := push_scores (k:=k) (M:=M) hf hg hl (by have := h.hi;omega) hn (by omega) (by omega)
  linarith only [hn,ha,
    Nat.mul_le_mul_left (tall g N H k).card hb,ht,
    Nat.mul_le_mul_right (goodTotals X M).card h₀]

end
end A239428.Thin
