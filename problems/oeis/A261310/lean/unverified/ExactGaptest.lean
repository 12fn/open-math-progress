import Balanced
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing

structure AtLimit (b n i j : ℕ) : Prop where
  jump : j ∈ events b n
  prev : prevJump b n j = i
  wait : gapTime b n j = g j

namespace AtLimit
variable {b n i j : ℕ} (hij : AtLimit b n i j)
include hij

theorem time : b ≤ i ∧ i < j ∧ j < n ∧ j-i = g j := by
  obtain ⟨⟨hl,hr⟩,hg⟩ := mem_events.mp hij.jump
  have hp := previousAt_bound (events b n) hl
  have hw := hij.wait
  unfold gapTime at hw
  have he := hij.prev
  unfold prevJump at he
  omega

theorem abscissa : X j = X i + 10 * g j := by
  have := hij.time;unfold X;omega

theorem size_prime (h : Cycle b n) : (g j).Prime := by
  have hl := h.wait_minFac hij.jump
  rw [hij.wait] at hl
  have hg := (mem_events.mp hij.jump).2
  have he := le_antisymm (Nat.minFac_le (g_positive j)) hl
  exact he ▸ Nat.minFac_prime hg.ne'

theorem clean (h : Cycle b n) : (g i).Coprime (g j) := by
  have he := h.neighbor_product hij.jump
  dsimp only at he
  rw [hij.prev,mul_comm (heightAfter _),mul_comm (heightBefore _)] at he
  exact common_ten (size_clean i) he

theorem shifted_value (h : Cycle b n) : g j ∣ a (i+1) + 1 := by
  obtain ⟨hl,hr,hj,_⟩ := hij.time
  have he := h.previous_value (by omega : b < j) hj.le
  rw [hij.prev,hij.wait] at he
  exact he ▸ Nat.dvd_add (size_value _) (dvd_refl _)


theorem size_denom (h : Cycle b n) : g j ∣ denom i := by
  have he := size_X j
  rw [hij.abscissa] at he
  have hx := (Nat.dvd_add_iff_left (dvd_mul_left _ _)).mpr he
  rw [denom_eq] at hx
  exact (hij.clean h).symm.dvd_of_dvd_mul_right hx

theorem factor (h : Cycle b n) :
    ∃ u, 0 < u ∧ u.Coprime 10 ∧ X i = u * (g i * g j) ∧ denom j = u * g i + 10 := by
  obtain ⟨u,hu⟩ := hij.size_denom h
  have hm := denom_strict i
  rw [hu] at hm
  have hc := (denom_clean i).of_dvd_left (show u ∣ denom i from ⟨g j,hu.trans (mul_comm _ _)⟩)
  have hx : X i = u * (g i * g j) := by rw [denom_eq,hu];ring
  refine ⟨u,Nat.pos_of_mul_pos_right hm,hc,hx,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (g_positive j)
  rw [←denom_eq,hij.abscissa,hx]; ring

theorem large (h : Cycle b n) (hh : X i < 3 * (g i * g j)) : X i = g i * g j := by
  obtain ⟨u,hu,hc,he,_⟩ := hij.factor h
  rw [he] at hh
  have hb := Nat.lt_of_mul_lt_mul_right hh
  have : u=1 := by
    by_contra! hn
    rw [show u=2 by omega] at hc
    exact absurd hc (by decide)
  rw [he,this,one_mul]

theorem equal_factor {k u : ℕ} (hx : X i=u*(g i*g j))
    (hy : X j=u*(g j*g k)) : u = 1 ∧ g k = g i+10 := by
  have he : u*g i + 10 = u*g k := by
    apply Nat.eq_of_mul_eq_mul_right (g_positive j)
    calc
      _ = X j := by rw [hij.abscissa,hx];ring
      _ = _ := by rw [hy];ring
  have hd : u ∣ 10 := (Nat.dvd_add_iff_right (dvd_mul_right u (g i))).mpr
    (he ▸ dvd_mul_right u (g k))
  have hx' : u ∣ X i := ⟨_,hx⟩
  have hu := ((x_coprime i).of_dvd_left hx').eq_one_of_dvd hd
  rw [hu,one_mul,one_mul] at he
  exact ⟨hu,he.symm⟩


theorem step_two (h : Cycle b n) {k : ℕ} (hjk : AtLimit b n j k)
    (ha : X i < 3*(g i*g j)) (hb : X j < 3*(g j*g k)) :
    g k = g i + 10 :=
  (hij.equal_factor (u:=1) (by rw [one_mul,hij.large h ha])
    (by rw [one_mul,hjk.large h hb])).2

theorem five (h : Cycle b n) {k l m : ℕ} (hjk : AtLimit b n j k)
    (hkl : AtLimit b n k l) (hlm : AtLimit b n l m) (ha : ¬ 3 ∣ g i) :
    3*(g i*g j) ≤ X i ∨ 3*(g j*g k) ≤ X j ∨ 3*(g k*g l) ≤ X k ∨ 3*(g l*g m) ≤ X l := by
  by_contra! hh
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := hh
  have he := hij.step_two h hjk ha₁ ha₂
  have hf := hkl.step_two h hlm ha₃ ha₄
  have h3 : Nat.Prime 3 := by decide
  have hu : ¬ 3 ∣ g k := fun ht =>
    absurd ((Nat.prime_dvd_prime_iff_eq h3 (hjk.size_prime h)).mp ht) (by omega)
  have hv : ¬ 3 ∣ g m := fun ht =>
    absurd ((Nat.prime_dvd_prime_iff_eq h3 (hlm.size_prime h)).mp ht) (by omega)
  omega

end AtLimit
end ZeroSpacing

