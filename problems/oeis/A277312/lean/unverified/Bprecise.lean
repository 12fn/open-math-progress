import Brow
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Filter Real ArithmeticFunction

structure FullMod (R m : ℕ) : Prop where
  cyc : Cyclic m
  support : smallMods R ⊆ (carmichael m).primeFactors

lemma FullMod.disjoint {R m : ℕ} (h : FullMod R m) : Disjoint m.primeFactors (smallMods R) :=
  h.cyc.cop.disjoint_primeFactors.mono_right h.support

def evenCap (X R m : ℕ) := (capped X R m).filter (2 ∣ ·)

def preciseCover (R X V : ℕ) (A : Finset ℕ) :=
  A.biUnion fun m => (evenCap X R m).biUnion (rowK X V m)

lemma precise_row_count {R k X V m g : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m)
    (hd : g ∈ evenCap X R m) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hr : High R) (hs : FullMod R m) :
    ((rowK X V m g).card:ℝ) ≤
      (4 * X * feeCost ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹ *
        (ratio g ^ 2 * (g:ℝ)⁻¹) + (V:ℝ)^640 := by
  obtain ⟨hd,h2⟩ := mem_filter.mp hd
  obtain ⟨hd,hgcap⟩ := mem_filter.mp hd
  have ht := ho.trim_bound hr hX hm hd hgcap hdm hsize hs.support
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hgm : g*m = b + carmichael m := (Nat.sub_add_cancel
    (hl.le.trans (Nat.le_mul_of_pos_left m hg))).symm
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hN : ((X/(m*g)+1:ℕ):ℝ) * (m*g:ℝ) ≤ 2 * (X:ℝ) := by
    have hh : (X/(m*g)+1)*(m*g) ≤ 2*X := by
      rw [add_mul,one_mul]; have := Nat.div_mul_le_self X (m*g); omega
    exact_mod_cast hh
  unfold rowK
  refine le_trans (Nat.cast_le.mpr card_image_le)
    ((corrected_bound hV hg hb hL hgm).trans (add_le_add_left ?_ _))
  have he : ratio (2*g*b) ≤ ratio g * feeCost := by
    rw [ratio_split hg hb h2 (Nat.dvd_of_mem_divisors hgd) hgm hs.cyc.cop]
    exact mul_le_mul_of_nonneg_left ht (ratio_pos _).le
  have h0 := ratio_pos (2*g*b)
  have hv0 := Real.log_pos (by exact_mod_cast hV : (1:ℝ) < V)
  have hm0 : 0 < m := by omega
  calc
    _ ≤ 2 * ((X/(m*g)+1:ℕ):ℝ) * (ratio g * feeCost)^2 / (Real.log V)^2 := by gcongr
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hN (sq_nonneg (ratio g * feeCost))
      field_simp
      nlinarith only [hh]

lemma evenCap_avg {R k X m : ℕ} (hm : 2 < m) (h : m ≤ X)
    (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hr : High R) :
    ∑ g ∈ evenCap X R m, ratio g ^ 2 * (g:ℝ)⁻¹ ≤ sharpW R * Real.exp 8 := by
  have hl := lam_pos (show 0 < m by omega)
  have hs := (ho.lam_support hdm).trans (show baseCap R ≤ upperCap R by unfold upperCap; omega)
  have hu := ((lam_le_self (show 0 < m by omega)).trans (h.trans hsize)).trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  refine le_trans ?_ ((avg_ratio_uniform hl).trans
    (mul_le_mul_of_nonneg_right (sharp_ratio hl hu hs hr.hu) (by positivity)))
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans
    ((filter_subset _ _).trans (filter_subset _ _))) fun _ _ _ => by positivity

#print axioms precise_row_count
#print axioms evenCap_avg
