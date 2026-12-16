import V2
open OMA.S_oeis_a262954
namespace A262954.Shorten
open Finset Sift SplitSieve Linear
open RedLog (pool mem_pool rate)
open Moments (seen)
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b X Y Z M N U V d s t L : ℕ} {S T : Finset ℕ}

def skip (n p U i : ℕ) : Prop := ∀ q ∈ primes U, q ≠ p → ¬q ∣ Sift.residual n i

def line (a m L : ℕ) := (range L).image (fun j => a+m*j)

structure Strip (n r p a m : ℕ) : Prop where
  pos : 0 < m
  size : m ≤ r^9
  start : a < m
  power : ∀ q : ℕ, q.Prime → q ≠ p → q.Coprime m
  exactOrder : ∀ i ∈ line a m (r^3), ∃ s t : ℕ, s^2*t = Sift.residual n i ∧
    r^3 ≤ s^2 ∧ ¬ p ∣ t

theorem fits (ha : a < m) (hm : m ≤ r^9) (hi : i ∈ line a m (r^3)) : i < r^12 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  rw [show 12=9+3 by decide,pow_add]
  exact (Wave.digit_lt ha (mem_range.mp hj)).trans_le (Nat.mul_le_mul_right _ hm)

theorem Simple.build (h : Simple n p) (hr : 1 < r) (hp : p ≤ r^3) (hw : (2*r^12)^4 ≤ n) :
    ∃ a m, Strip n r p a m := by
  obtain ⟨k,hk,hl,hu⟩ := choose_power h.1 hr hp
  obtain ⟨u,hu',he,he'⟩ := h.escape hk
  let d := (p^k)^2
  have hm : d*p ≤ r^9 := (Nat.mul_le_mul hu hp).trans (pow_add r 6 3).ge
  have hc : (d*p).Coprime 2 := by
    have hc := Nat.coprime_two_right.mpr (h.1.odd_of_ne_two h.2.1)
    exact ((hc.pow_left k).pow_left 2).mul_left hc
  obtain ⟨a,ha,ha'⟩ := index_residue (a:=phase n) hc hu'
  refine ⟨a,d*p,⟨by omega,hm,ha,?_,?_⟩⟩
  · intro q hq hh
    have ht := (Nat.coprime_primes hq h.1).mpr hh
    exact ((ht.pow_right k).pow_right 2).mul_right ht
  intro i hi
  have hx := (phase_spec hw (fits ha hm hi)).1
  have ht : point n i ≡ u [MOD d*p] := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ((ha' _).mpr ((Nat.add_mul_mod_self_left ..).trans
      (Nat.mod_eq_of_lt ha))).trans (Nat.mod_eq_of_lt hu').symm
  have hq : 8*(point n i)^4 ≤ 8*n+1 := by unfold point;omega
  have hs : Sift.residual n i = 8*n+1-8*(point n i)^4 := by unfold Sift.residual point;omega
  have hd : d ∣ Sift.residual n i := by
    rw [hs,← Nat.modEq_iff_dvd' hq]
    exact (((ht.of_dvd (dvd_mul_right ..)).pow 4).mul_left 8).trans he
  obtain ⟨t,ht'⟩ := hd
  refine ⟨p^k,t,ht'.symm,hl,?_⟩
  intro hf
  have hv : d*p ∣ Sift.residual n i := ht'.symm ▸ mul_dvd_mul_left d hf
  rw [hs,← Nat.modEq_iff_dvd' hq] at hv
  exact he' (((ht.pow 4).mul_left 8).symm.trans hv)

theorem Strip.success (g : Strip n r p a m) (hw : (2*r^12)^4 ≤ n)
    (hm : 8*n+1 ≤ r^49) (hi : i ∈ line a m (r^3)) (hh : skip n p (r^23) i) :
    ∃ y, P n (point n i) y := by
  obtain ⟨s,t,he,hs,hp⟩ := g.exactOrder i hi
  have h : t ≤ (r^23)^2 := by
    apply le_of_mul_le_mul_left _ (by have h₀ : 0 < r := Nat.pos_of_ne_zero (by intro h; have := g.size; have := g.pos; subst r; simp_all); positivity : 0 < r^3)
    rw [← pow_mul,← pow_add]
    exact (Nat.mul_le_mul_right t hs).trans (he.le.trans ((RedLog.residual_le ..).trans hm))
  by_contra hf
  obtain ⟨q,hq,ht⟩ := hit hw (fits g.start g.size hi) hf he h
  exact hh q hq (by rintro rfl;contradiction) (ht.trans ⟨s^2,by rw [mul_comm,he]⟩)


end
end A262954.Shorten
