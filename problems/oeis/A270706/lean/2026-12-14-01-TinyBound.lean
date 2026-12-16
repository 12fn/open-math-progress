import Packet
namespace A270706.Pocket
open Finset Real Filter Smooth Average Curve
open scoped Topology
set_option exponentiation.threshold 5000
noncomputable section
open scoped Classical

lemma bound_box {e m T p b x d : ℝ} (hm : 0 ≤ m) (hp : 1 ≤ p)
    (hb : 0 < b) (hx : 0 < x) (hd : d^2 ≤ 2*m) (ht : T ≤ 13*(x/b))
    (h : e*(x/(16*p))^2 ≤ 960^2 * (4*(x*(T+x*((1+12*p)/b))) * (8*(6*d)^2))) :
    e*b ≤ 100000000000000*m*p^3 := by
  have hp0 : 0 < p := by linarith
  let z := 26*x*p/b
  have hz : T+x*((1+12*p)/b) ≤ z := by
    apply (add_le_add_left ht _).trans
    unfold z
    field_simp
    nlinarith
  have h1 : e*(x/(16*p))^2 ≤ 960^2 * (4*(x*z)*(576*m)) := by
    apply h.trans
    have hd' : 8*(6*d)^2 ≤ 576*m := by linarith
    have h0 : 0 ≤ z := by unfold z;positivity
    gcongr
  unfold z at h1
  field_simp at h1
  nlinarith [mul_nonneg hm (pow_nonneg hp0.le 3)]

open Fine
lemma short_window {B X m : ℕ} (hB : Large B) (hx : (ceilingK B)^2 ≤ X)
    (hm : 12000 ≤ m) (hX : 128*X^4 ≤ m) (ht : 1+log m ≤ (X:ℝ)/B)
    {E : Finset ℕ} (he : ∀ n ∈ E, 3*m ≤ 4*n ∧ n < m)
    (hf : ∀ n ∈ E, ((listX n X).card:ℝ) ≤ (X:ℝ)/(16*penalty B)) :
    (E.card:ℝ)*B ≤ 100000000000000*m*(penalty B)^3 := by
  obtain ⟨hS,h1,_,h3,h4⟩ := setup hB hx
  have h0 : 0 < X := by omega
  have hb : 0 < B := by have := hB.hb;omega
  have hp : 0 < penalty B := by linarith [hB.hP]
  obtain ⟨u,hu,hv,hw⟩ := uniform_major hS.hb
  obtain ⟨hd,hD,hq⟩ := Fourier.setup_window hm hX h0
  have hdn : 0 < boundD m := by omega
  have ha (n : ℕ) (hn : n ∈ E) := hq n (he n hn).1 (he n hn).2
  have hi := short_bound (fun n hn => (ha n hn).1) (fun n hn => (ha n hn).2)
    h1 hb hd hS hu hv h4 (h3.trans hd) (by positivity : 0 < (X:ℝ)/(16*penalty B)) hf
    (fun n _ => gain hB hx hdn (hw n))
  have hd' : 6*boundD m ≤ 12*m := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (boundD m)
    omega
  have hh := log_bounded (by omega : 1 ≤ m) (by omega : 1 ≤ 6*boundD m) hd'
  push_cast at hh
  have ht' : 1+log (6*(boundD m:ℝ)) ≤ 13*((X:ℝ)/B) := by
    linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m)]
  exact bound_box (by positivity) hB.hP (by positivity) (by positivity)
    (by exact_mod_cast hD : (boundD m:ℝ)^2 ≤ 2*m) ht' hi

end
end A270706.Pocket
