import RayPolyG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} [l.NeBot] {s r t w : Multiset ℕ} {B v : ℝ} {u : ℕ → ℝ}
  {a b : ℕ}

lemma OnRay.uniform_drop (h : OnRay l s r B v u) :
    ∃ N, (∀ i ≥ N, rayRate r B i < 1) ∧
    (∀ i ≥ N, rayRate r B (i+1) < rayRate r B i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (rayRate_drop r h.hb h.hu)
  refine ⟨N+1,fun i hi => ?_,fun i hi => hN i (by omega)⟩
  have hh := (hN (i-1) (by omega)).trans_le (h.ht _)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh

lemma OnRay.prime_equal (h : OnRay l s r B v u) (g : OnRay l t w B v u)
    (hp : Peak r B)
    (ha : a ∈ r) (ham : ∀ i ∈ r, i ≤ a) (ha0 : 0 < a)
    (hb : b ∈ w) (hbm : ∀ i ∈ w, i ≤ b) (hb0 : 0 < b) :
    ∃ A C : ℝ, 0 < v ∧ 0 < A ∧ 0 < C ∧ ∀ n : ℕ, ∃ p ≥ n,
      rayRate r B (p-a) = rayRate w B (p-b) ∧
      rayLead s v (p-a)*C = rayLead t v (p-b)*A := by
  obtain ⟨N,hN,hN'⟩ := h.uniform_drop
  obtain ⟨M,hM,hM'⟩ := g.uniform_drop
  obtain ⟨m,K,hm,hk⟩ := peak_unit hp
  let A := rayD s r B v N
  let C₀ := rayD t w B v M
  have he (n : ℕ) : 0 < v ∧ 0 < A ∧ 0 < C₀ ∧ ∃ p ≥ n,
      rayRate r B (p-a) = rayRate w B (p-b) ∧
      rayLead s v (p-a)*C₀ = rayLead t v (p-b)*A := by
    obtain ⟨p,hl,pp⟩ := Nat.exists_infinite_primes (n+a+b+N+M+K+1)
    haveI : Fact p.Prime := ⟨pp⟩
    have hu := hk p (by omega)
    obtain ⟨hc,hd⟩ := first_new_prime hu hm ha ham ha0 (by omega)
    obtain ⟨hc',hd'⟩ := first_new_prime hu hm hb hbm hb0 (by omega)
    have hx := h.compare g hu hc hc' (hN _ (by omega)) (hM _ (by omega))
      (fun i hi => hN' i (by omega)) (fun i hi => hM' i (by omega)) hd hd'
    rw [rayD_fixed hN (by omega : N ≤ p-a),rayD_fixed hM (by omega : M ≤ p-b)] at hx
    exact ⟨hx.1,hx.2.1,hx.2.2.1,p,by omega,hx.2.2.2⟩
  exact ⟨A,C₀,(he 0).1,(he 0).2.1,(he 0).2.2.1,fun n => (he n).2.2.2⟩

lemma max_rate_order (ha : a ∈ r) (ha0 : 0 < a) (hp : 0 < B)
    (he : ∀ n : ℕ, ∃ p ≥ n, rayRate r B (p-a) = rayRate w B (p-b)) :
    a ≤ b := by
  by_contra! hl
  have hh (N : ℕ) : ∃ j ≥ N, (sigPolyVal r j : ℝ)*1 = (sigPolyVal w (j+(a-b)) : ℝ)*B^(a-b) := by
    obtain ⟨p,hp',hg⟩ := he (N+a)
    refine ⟨p-a+1,by omega,?_⟩
    rw [rayRate,rayRate,show p-b+2=(a-b)+(p-a+2) by omega,pow_add B (a-b),← mul_assoc] at hg
    rw [mul_one,show p-a+1+(a-b)=p-b+1 by omega]
    exact mul_right_cancel₀ (pow_ne_zero _ hp.ne') hg
  have hg := ray_proportion hh 0
  rw [realCount_zero ha ha0,zero_mul,zero_add,realCount_val _ (by omega)] at hg
  have hx : 0 < (sigPolyVal w (a-b) : ℝ) := by
    exact_mod_cast sigPolyVal_pos (by omega : 1 ≤ a-b)
  exact (show 0 < (sigPolyVal w (a-b) : ℝ)*B^(a-b) by positivity).ne hg

end
end Granvik
