import Arat2
namespace OMA.A277312
open OMA.TotientPrimePairs Finset Real Nat ArithmeticFunction

lemma sharp_row_count {R k X V m g : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m)
    (hd : g ∈ divs X m) (hgcap : g ≤ capG R) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ((row X V m g).card:ℝ) ≤
      (4 * X * sharpW R ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹ * (g:ℝ)⁻¹ + (V:ℝ)^640 := by
  obtain ⟨hgd,hmg⟩ := mem_filter.mp hd
  have hg := Nat.pos_of_mem_divisors hgd
  have hL := lam_pos (show 0 < m by omega)
  have hl := lam_lt (show 1 < m by omega)
  let b := g*m - carmichael m
  have hgm : g*m = b + carmichael m := (Nat.sub_add_cancel
    (hl.le.trans (Nat.le_mul_of_pos_left m hg))).symm
  have hb : 0 < b := by have := Nat.le_mul_of_pos_left m hg; omega
  have hE : 2*g*b*carmichael m ≤ X^5 := by
    have hg' := (Nat.le_mul_of_pos_left g (show 0 < m by omega)).trans hmg
    have hm' := (Nat.le_mul_of_pos_right m hg).trans hmg
    have hb' : b ≤ X := (Nat.sub_le _ _).trans ((mul_comm g m).le.trans hmg)
    calc
      _ ≤ X*X*X*X := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hX hg') hb') (hl.le.trans hm')
      _ = X^4 := by ring
      _ ≤ X^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsg := ho.total_support hdm hm (mem_Icc.mpr ⟨hg,hgcap⟩) (Nat.dvd_of_mem_divisors hgd)
  have hr := sharp_ratio (show 0 < 2*g*b*carmichael m by positivity)
    (hE.trans (Nat.pow_le_pow_left hsize _)) hsg hlog
  have hN : ((X/(m*g)+1:ℕ):ℝ) * (m*g:ℝ) ≤ 2 * (X:ℝ) := by
    have ht : (X/(m*g)+1)*(m*g) ≤ 2*X := by
      rw [add_mul, one_mul]; have := Nat.div_mul_le_self X (m*g); omega
    exact_mod_cast ht
  unfold row
  refine le_trans (Nat.cast_le.mpr card_image_le)
    ((sieve_bound hV hg hb hL hgm).trans (add_le_add_left ?_ _))
  have h0 := ratio_pos (2*g*b*carmichael m)
  have hv0 := Real.log_pos (by exact_mod_cast hV : (1:ℝ) < V)
  have hm0 : 0 < m := by omega
  calc
    _ ≤ 2 * ((X/(m*g)+1:ℕ):ℝ) * sharpW R ^ 2 / (Real.log V)^2 := by gcongr
    _ ≤ _ := by
      have ht := mul_le_mul_of_nonneg_right hN (sq_nonneg (sharpW R))
      field_simp
      nlinarith only [ht]

def capped (X R m : ℕ) := (divs X m).filter (· ≤ capG R)

def sharpCover (R X V : ℕ) (A : Finset ℕ) :=
  A.biUnion fun m => (capped X R m).biUnion (row X V m)

lemma sharp_divs_count {R k X m : ℕ} (hm : 2 < m) (h : m ≤ X)
    (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ∑ g ∈ capped X R m, (g:ℝ)⁻¹ ≤ sharpW R := by
  have hl := lam_pos (show 0 < m by omega)
  have hs := (ho.lam_support hdm).trans (show baseCap R ≤ upperCap R by unfold upperCap; omega)
  have hu := ((lam_le_self (show 0 < m by omega)).trans (h.trans hsize)).trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  refine le_trans ?_ ((divsum hl).trans (sharp_ratio hl hu hs hlog))
  exact sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
    fun _ _ _ => by positivity

lemma sharp_fibers_count {R k X V m : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V) (hm : 2 < m) (h : m ≤ X)
    (hτ : (divs X m).card ≤ V^350) (ho : Ordinary R X k) (hdm : m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    (((capped X R m).biUnion (row X V m)).card : ℝ) ≤
    (4 * X * sharpW R ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hd => sharp_row_count hX hV hm (mem_filter.mp hd).1 (mem_filter.mp hd).2 ho hdm hsize hlog)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · refine (mul_le_mul_of_nonneg_left (sharp_divs_count hm h ho hdm hsize hlog) (by positivity :
      0 ≤ (4 * (X:ℝ) * sharpW R ^ 2 / (Real.log V)^2) * (m:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by ring)
  · have hc : ((capped X R m).card:ℝ) ≤ (V:ℝ)^350 := by
      exact_mod_cast ((card_filter_le _ _).trans hτ : (capped X R m).card ≤ V^350)
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (V:ℝ)^640)).trans
      (le_of_eq (by rw [← pow_add]))

lemma sharpCover_count {R X V : ℕ} (hX : 2 ≤ X) (hV : 2 ≤ V)
    (hτ : ∀ m ≤ X, (divs X m).card ≤ V^350) {A : Finset ℕ} (ha : A ⊆ Icc 3 (X / V^1000))
    (ho : ∀ m ∈ A, ∃ k, Ordinary R X k ∧ m ∣ k)
    (hsize : X ≤ sizeR R) (hlog : Real.log (sizeR R) ≤ (2:ℝ)^(5*R)) :
    ((sharpCover R X V A).card : ℝ) ≤
    4 * X * sharpW R ^ 3 * (∑ m ∈ A, (m:ℝ)⁻¹) / (Real.log V)^2 + (X:ℝ)/(V:ℝ)^10 := by
  have hV0 : 0 < V := by omega
  unfold sharpCover
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  have hstep (m : ℕ) (hm : m ∈ A) :
      (((capped X R m).biUnion (row X V m)).card : ℝ) ≤
        (4 * X * sharpW R ^ 3 / (Real.log V)^2) * (m:ℝ)⁻¹ + (V:ℝ)^990 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp (ha hm)
    have h := hu.trans (Nat.div_le_self ..)
    obtain ⟨k,hk,hd⟩ := ho m hm
    exact sharp_fibers_count hX hV hl h (hτ m h) hk hd hsize hlog
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply _root_.add_le_add
  · exact le_of_eq (by ring)
  · have hc : (A).card ≤ X / V^1000 :=
      (card_le_card ha).trans (by rw [Nat.card_Icc]; generalize X / V^1000 = u; omega)
    have hh : ((A).card:ℝ) * (V:ℝ)^1000 ≤ X := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hc
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]
    exact hh



#print axioms sharpCover_count
