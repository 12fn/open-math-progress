import Plight
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


lemma in_layers {R Y k : ℕ} (hk : 2 < k) (ho : Odd k) (hs : Squarefree k) (hn : ¬ k.Prime)
    (hy : k ≤ Y) (hb : k ≤ peers R*carmichael k) :
    layers k ∈ Icc 1 (min (peers R) Y) := by
  have h0 := lam_pos (by omega : 0 < k)
  refine mem_Icc.mpr ⟨(by have := layers_two hk ho hs hn; omega),le_min ?_ ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ h0
    rw [layer_identity]
    exact (Nat.totient_le _).trans hb
  · exact (Nat.div_le_self ..).trans ((Nat.totient_le _).trans hy)

lemma sharedOut_mem {R Y k l p m u g v : ℕ} (hg : g.Prime) (hv : v.Prime)
    (hk : k = g*m) (hl : l = g*(u*v)) (hne : k ≠ l)
    (hsk : Squarefree k) (hsl : Squarefree l)
    (he : k - carmichael k = p) (hf : l - carmichael l = p)
    (hd : layers k ∈ Icc 1 (min (peers R) Y))
    (hD : layers l ∈ Icc 1 (min (peers R) Y)) (hD' : 2 ≤ layers l)
    (hy : k ≤ Y) (hy' : l ≤ Y) (hf' : (u:ℝ)*Real.exp (20*Real.log Y/R) ≤ g) :
    p ∈ sharedOut R Y := by
  have hh := Nat.pos_of_ne_zero hsk.ne_zero
  have hh' := Nat.pos_of_ne_zero hsl.ne_zero
  have hmd : m ∣ k := hk ▸ dvd_mul_left ..
  have hud : u ∣ l := hl ▸ (dvd_mul_right u v).trans (dvd_mul_left _ _)
  have hm := Nat.pos_of_dvd_of_pos hmd hh
  have hu := Nat.pos_of_dvd_of_pos hud hh'
  have hn : m ≠ u*v := fun h => hne (hk.trans ((congrArg (g * ·) h).trans hl.symm))
  have hkey := key_divisor hg hu (mem_Icc.mp hd).1 hD' ((key_eq hg hk hsk he).trans (congrArg (layers k * ·) hk))
    (key_two hg hv hl hsl hf hD') hn
  have hmU : (m,u) ∈ shortPairs R Y := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hm,(Nat.le_of_dvd hh hmd).trans hy⟩,
      mem_Icc.mpr ⟨hu,(Nat.le_of_dvd hh' hud).trans hy'⟩⟩,?_⟩
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg m)).trans ?_
    exact_mod_cast (show m*g ≤ Y by rwa [mul_comm,← hk])
  refine mem_biUnion.mpr ⟨_,hmU,mem_biUnion.mpr ⟨(layers k,layers l),mem_product.mpr
    ⟨hd,hD⟩,mem_image.mpr ⟨_,hkey,?_⟩⟩⟩
  dsimp only [divKey]
  rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (keySlope_pos hu hD'),← hk]
  exact he

lemma scale_compare {R p Y : ℕ} (hr : 1 ≤ R) (he : scale p = R) (hy : Y ≤ sizeR R)
    (h0 : 0 < Y) : Real.log Y ≤ 64 * Real.log p := by
  have hp2 := (level_ge R).trans_lt (scale_prime he hr)
  have h' := scale_lt he hr
  have hh : 0 < sizeR (R-1) := by have := block_lower hr; have := level_ge R; omega
  have ha := Real.log_le_log (Nat.cast_pos.mpr hh : 0 < (sizeR (R-1):ℝ))
    (Nat.cast_le.mpr h'.le)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at ha
  have hb := Real.log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ p by exact_mod_cast hp2.le)
  linarith only [adjacent_log hr,ha,hb,Real.log_le_log (by positivity : (0:ℝ) < Y)
    (Nat.cast_le.mpr hy)]
#print axioms sharedOut_mem
end OMA.A277312
