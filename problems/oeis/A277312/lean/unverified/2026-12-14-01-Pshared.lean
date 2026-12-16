import Pmem
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def WeakOverlap (R p k l : ℕ) : Prop :=
  ∀ g u v : ℕ, g.Prime → v.Prime → g ∣ k → l = g*(u*v) →
    (R:ℝ)*(Real.log g - Real.log u) ≤ 1280 * Real.log p

theorem shared_regular :
    Regular fun R p => ∀ k < p^2, k - carmichael k = p →
      ∀ l < p^2, l - carmichael l = p → k ≠ l → WeakOverlap R p k l := by
  obtain ⟨s,hs,ha⟩ := peers_scale
  refine ⟨_,hs.union sharedOut_light,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with R h hr p hp hsc Y hY hy hout k hk he
    l hl hf hne g u v hg hv hdk hdl
  rw [mem_union,not_or] at hout
  have hb := h p hp hsc Y hY hy hout.1
  have h2 := (level_ge R).trans_lt (scale_prime hsc hr)
  obtain ⟨hpk,ho,hsk,hn⟩ := witness_shape hp h2.ne' hk he
  obtain ⟨hpl,ho',hsl,hn'⟩ := witness_shape hp h2.ne' hl hf
  have h1 := two_lam_lt (by omega) ho hsk hn
  have h3 := two_lam_lt (by omega) ho' hsl hn'
  have hd := in_layers (by omega) ho hsk hn (by omega : k ≤ Y) (hb k hk he)
  have hD := in_layers (by omega) ho' hsl hn' (by omega : l ≤ Y) (hb l hl hf)
  have hD' := layers_two (by omega) ho' hsl hn'
  obtain ⟨m,hm⟩ := hdk
  have hu := Nat.pos_of_dvd_of_pos
    (hdl ▸ (dvd_mul_right u v).trans (dvd_mul_left _ _) : u ∣ l) (by omega)
  by_contra! hh
  refine hout.2 (sharedOut_mem hg hv hm hdl hne hsk hsl he hf hd hD hD'
    (by omega) (by omega) ?_)
  have hg0 := hg.pos
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,← le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linarith only [hh,scale_compare hr hsc hy (by omega)]
#print axioms shared_regular
end OMA.A277312
