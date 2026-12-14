import R2d
open OMA.S_oeis_a262954
namespace A262954

namespace Local
open Finset Wave Sift
open scoped ComplexConjugate
noncomputable section

theorem residue_perm {d c : ℕ} (hd : 0 < d) (hc : d.Coprime c) (t : ℕ)
    (f : ℕ → ℂ) (hf : ∀ i j, i ≡ j [MOD d] → f i = f j) :
    ∑ i ∈ range d, f (c*i+t) = ∑ i ∈ range d, f i := by
  let g (i : ℕ) := (c*i+t)%d
  have hm : Set.MapsTo g (range d) (↑(range d) : Set ℕ) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)
  have hi : Set.InjOn g (range d) := by
    intro x hx y hy h
    exact (Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' t (show c*x+t ≡ c*y+t [MOD d] from h))).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have hs := surjOn_of_injOn_of_card_le _ hm hi le_rfl
  exact sum_of_injOn g hi hm (fun _ h hn => (hn (hs h)).elim)
    (fun _ _ => hf _ _ (Nat.ModEq.symm (Nat.mod_mod ..)))

theorem ram_unit {d c : ℕ} (hd : 0 < d) (hc : d.Coprime c) (x y : ℕ) :
    ram d (c*x) (c*y) = ram d x y := by
  rw [ram_formula hd,ram_formula hd]
  refine sum_congr rfl fun e he => ?_
  have h := hc.of_dvd_left (Nat.mem_divisors.mp he).1
  have hv : c*x ≡ c*y [MOD e] ↔ x ≡ y [MOD e] :=
    ⟨Nat.ModEq.cancel_left_of_coprime h,fun hh => hh.mul_left _⟩
  simp only [hv]

theorem ram_congr {d x y u v : ℕ} (hx : x ≡ u [MOD d]) (hy : y ≡ v [MOD d]) :
    ram d x y = ram d u v := by
  by_cases hd : 0 < d
  · unfold ram
    apply sum_congr rfl
    intro a _
    rw [chord,chord,psi_eq hd (hx.mul_left a),psi_eq hd (hy.mul_left a)]
  · have : d = 0 := by omega
    simp [this,ram,red]

theorem ram_add {d : ℕ} (hd : 0 < d) (x y z : ℕ) :
    ram d (x+z) (y+z) = ram d x y := by
  rw [ram_formula hd,ram_formula hd]
  refine sum_congr rfl fun e _ => ?_
  have hv : x+z ≡ y+z [MOD e] ↔ x ≡ y [MOD e] :=
    ⟨Nat.ModEq.add_right_cancel' z,fun h => h.add_right z⟩
  simp only [hv]

def cubic (d n : ℕ) := ∑ x ∈ range d, ∑ i ∈ range d, ∑ z ∈ range d,
  ram d (poly x i z) n


theorem psi_two : psi 2 1 = -1 := by
  rw [psi,e,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  ring

theorem ram_flip {m : ℕ} (hm : 0 < m) (x y : ℕ) :
    ram (2*m) (x+m) y = -ram (2*m) x y := by
  rw [ram,ram,← sum_neg_distrib]
  apply sum_congr rfl
  intro a ha
  have h := (mem_red.mp ha).2.of_dvd_left (dvd_mul_right 2 m)
  have ht : a%2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_left.mp h)
  have he : psi (2*m) (a*m) = -1 := by
    rw [mul_comm 2 m,mul_comm a m,psi_cancel hm]
    exact (psi_eq (by decide : 0 < 2) (show a ≡ 1 [MOD 2] from ht)).trans psi_two
  rw [chord,chord,mul_add,psi_add,he]
  ring

theorem cubic_even {d : ℕ} (hd : 0 < d) (h₂ : 2 ∣ d) (n : ℕ) : cubic d n = 0 := by
  obtain ⟨m,rfl⟩ := h₂
  have hm : 0 < m := by omega
  unfold cubic
  apply sum_eq_zero
  intro x _
  let f (i : ℕ) := ∑ z ∈ range (2*m), ram (2*m) (poly x i z) n
  have hf (i j : ℕ) (h : i ≡ j [MOD 2*m]) : f i = f j := by
    exact sum_congr rfl fun _ _ =>
      ram_congr (poly_congr (Nat.ModEq.refl _) h (Nat.ModEq.refl _)) (Nat.ModEq.refl _)
  have ht (i : ℕ) : f (1*i+m) = -f i := by
    unfold f
    rw [one_mul,← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    have hh : poly x (i+m) z ≡ poly x i z + m [MOD 2*m] := by
      rw [show poly x (i+m) z = poly x i z+m+2*m*(2*i+m+1) by unfold poly; ring]
      exact digit_mod ..
    exact (ram_congr hh (Nat.ModEq.refl _)).trans (ram_flip hm _ _)
  have he := residue_perm hd (Nat.coprime_one_right _) m f hf
  simp_rw [ht,sum_neg_distrib] at he
  change (∑ i ∈ range (2*m), f i) = 0
  linear_combination -he / 2


theorem cubic_odd {d : ℕ} (hd : 0 < d) (h : d%2 = 1) (n : ℕ) :
    cubic d n = coeff 2 (n+1) d (range d) := by
  have h₂ : d.Coprime 2 := coprime_c (.inr rfl) h
  have h₄ : d.Coprime 4 := h₂.pow_right 2
  have h₈ : d.Coprime 8 := h₂.pow_right 3
  let F (x i z : ℕ) := ram d (8*x^4 + i^2 + 2*z^2) (8*(n+1)+1)
  have he (x i z : ℕ) : ram d (poly x i z) n = F x (4*i+3) (2*z+0) := by
    unfold F
    rw [← ram_unit hd h₈,← ram_add hd _ _ 9]
    unfold poly
    ring_nf
  unfold cubic coeff
  simp_rw [he]
  have hz (x i : ℕ) := residue_perm hd h₂ 0 (F x i)
    (fun _ _ h => ram_congr (Nat.ModEq.add_left _ ((h.pow 2).mul_left 2)) (Nat.ModEq.refl _))
  have hi (x : ℕ) := residue_perm hd h₄ 3 (fun i => ∑ z ∈ range d, F x i z)
    (fun _ _ h => sum_congr rfl fun _ _ =>
      ram_congr (((h.pow 2).add_left _).add_right _) (Nat.ModEq.refl _))
  simp_rw [hz,hi]
  simp_rw [sum_mul]
  rw [sum_comm (s := red d)]
  refine sum_congr rfl fun x _ => ?_
  unfold F ram
  simp_rw [sum_comm (s := range d) (t := red d)]
  refine sum_congr rfl fun a _ => ?_
  unfold G
  rw [mul_assoc,sum_mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [chord,chord,mul_add,mul_add,psi_add,psi_add,← mul_assoc a 2]
  ring

theorem cubic_eval {d : ℕ} (hd : 0 < d) (n : ℕ) :
    cubic d n = (d:ℂ)^3 * b (n+1) d := by
  by_cases h : d%2 = 1
  · rw [cubic_odd hd h,coeff_full (.inr rfl) h,b,if_pos h]
    push_cast
    have ht : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  · rw [cubic_even hd (by omega),b,if_neg h]
    simp


def waveR (d n x i z : ℕ) := (ram d (poly x i z) n).re

theorem waveR_le (d n x i z : ℕ) : |waveR d n x i z| ≤ d := by
  apply le_trans (Complex.abs_re_le_norm _)
  apply le_trans (norm_sum_le ..)
  simp only [chord,psi,_root_.norm_mul,RCLike.norm_conj,e_norm,one_mul]
  have h : (red d).card ≤ d := (card_filter_le ..).trans_eq (card_range _)
  simpa using (show ((red d).card:ℝ) ≤ d by exact_mod_cast h)

theorem waveR_sum {d : ℕ} (hd : 0 < d) (n x i z : ℕ) :
    ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d,
      waveR d n (x+a) (i+t) (z+u) = (d:ℝ)^3 * b (n+1) d := by
  let F (x i z : ℕ) := ram d (poly x i z) n
  have hz (x i : ℕ) : ∑ u ∈ range d, F x i (z+u) = ∑ u ∈ range d, F x i u := by
    simpa only [one_mul,add_comm _ z] using residue_perm hd (Nat.coprime_one_right d) z
      (F x i) (fun _ _ h => ram_congr (poly_congr (.refl _) (.refl _) h) (.refl _))
  have hi (x : ℕ) : ∑ t ∈ range d, ∑ u ∈ range d, F x (i+t) u =
      ∑ t ∈ range d, ∑ u ∈ range d, F x t u := by
    simpa only [one_mul,add_comm _ i] using residue_perm hd (Nat.coprime_one_right d) i
      (fun t => ∑ u ∈ range d, F x t u)
      (fun _ _ h => sum_congr rfl fun _ _ => ram_congr (poly_congr (.refl _) h (.refl _)) (.refl _))
  have hx : ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d, F (x+a) t u = cubic d n := by
    simpa only [one_mul,add_comm _ x,cubic,F] using residue_perm hd (Nat.coprime_one_right d) x
      (fun a => ∑ t ∈ range d, ∑ u ∈ range d, F a t u)
      (fun _ _ h => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        ram_congr (poly_congr h (.refl _) (.refl _)) (.refl _))
  have he : ∑ a ∈ range d, ∑ t ∈ range d, ∑ u ∈ range d, F (x+a) (i+t) (z+u) =
      (d:ℂ)^3 * b (n+1) d := by
    simp_rw [hz,hi,hx,cubic_eval hd]
  rw [show (d:ℂ)^3 * b (n+1) d = (((d:ℝ)^3 * b (n+1) d : ℝ):ℂ) by push_cast; rfl] at he
  simpa only [F,waveR,Complex.re_sum,Complex.ofReal_re] using congrArg Complex.re he

end
end Local
end A262954
