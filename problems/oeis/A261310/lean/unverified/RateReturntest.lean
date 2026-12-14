import RateTurn
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_return {k q : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hp : prevJump b n j = i) (hq : prevJump b n k = j)
    (h₁ : fixedRate b n s t j) (h₂ : fixedRate b n u v k)
    (hd : q ∣ g i) (he : q ∣ g k) (hl : u*t ≤ s*v) :
    q ∣ (s*v-u*t)*postFactor j := by
  obtain ⟨⟨hb,hn⟩,_⟩ := mem_events.mp hj
  have hi : b ≤ i ∧ i < j := hp ▸ (show b ≤ prevJump b n j ∧ prevJump b n j < j
    from previousAt_bound _ hb)
  have ha := h.rate_move hj h₁
  have hc := h.rate_move hk h₂
  rw [hp] at ha
  rw [hq] at hc
  have hh : q ∣ rateLevel s t j := ha ▸ hd.trans (h.rate_dvd hi.1 (hi.2.trans hn))
  have hv : q ∣ rateLevel u v j := hc.symm ▸ he.trans
    (h.rate_dvd (mem_events.mp hk).1.1.le (mem_events.mp hk).1.2)
  have hco : (g i).Coprime (g j) := by
    have he' := h.neighbor_product hj
    dsimp only at he'
    rw [hp,mul_comm (heightAfter _),mul_comm (heightBefore _)] at he'
    exact common_ten (size_clean i) he'
  exact (hco.of_dvd_left hd).dvd_of_dvd_mul_right
    ((Nat.dvd_gcd hh hv).trans (h.rate_turn hb.le hn hl))

theorem rate_return_prime {k p : ℕ} (hj : j ∈ events b n) (hk : k ∈ events b n)
    (hp : prevJump b n j = i) (hq : prevJump b n k = j)
    (h₁ : fixedRate b n s t j) (h₂ : fixedRate b n u v k)
    (hd : p ∣ g i) (he : p ∣ g k) (hl : u*t ≤ s*v)
    (hr : p.Prime) (hw : gapTime b n j < p) : p ∣ s*v-u*t := by
  apply (hr.dvd_mul.mp (h.rate_return hj hk hp hq h₁ h₂ hd he hl)).resolve_right
  intro hm
  have hv := hm.trans (Nat.gcd_dvd_left (denom j) (postNum j))
  have hxi := hd.trans (size_X i)
  have hxj := hv.trans (show denom j ∣ X j from ⟨_,denom_eq j⟩)
  have hi : i < j := hp ▸ (show prevJump b n j < j from
    (previousAt_bound (events b n) (mem_events.mp hj).1.1).2)
  have hu := x_time_mod hi.le ((x_coprime i).of_dvd_left hxi)
    ((Nat.ModEq_zero_iff_dvd.mpr hxi).trans (Nat.ModEq_zero_iff_dvd.mpr hxj).symm)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hi) hu
  unfold gapTime at hw
  unfold prevJump at hp
  omega

end Cycle
end ZeroSpacing

