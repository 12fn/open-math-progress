import Ram
import Weight
namespace A270706
open Finset
noncomputable section

lemma rem_range (d : ℕ) : 0 ≤ remainder d ∧ remainder d ≤ 2/((d:ℝ)+1) := by
  exact ⟨div_nonneg (charSum_bds d).1 (by positivity),
    div_le_div_of_nonneg_right (charSum_bds d).2 (by positivity)⟩

lemma balance_tail {d D : ℕ} (h : d ≤ D) :
    balance D + 2/((D:ℝ)+1) ≤ balance d + 2/((d:ℝ)+1) := by
  induction D, h using Nat.le_induction with
  | base => exact le_rfl
  | succ D _ ih =>
    rw [balance_step]
    push_cast
    have he := mul_le_mul_of_nonneg_right (charSum_bds (D+1)).2 (recip_drop D)
    simp only [div_eq_mul_inv] at he ih ⊢
    linarith

lemma weight_interval {d : ℕ} (hd : 0 < d) :
    1/2 ≤ mainWeight 1 d ∧ mainWeight 1 d ≤ 2 := by
  have h1 : balance 1 = 1/2 := by norm_num [balance,mainWeight,denoms,remainder,charSum,chi]
  have hl := balance_mono (show 1 ≤ d from hd)
  have hu := balance_upper d
  rw [h1] at hl
  unfold balance at hl hu
  obtain ⟨h2,h3⟩ := rem_range d
  constructor <;> linarith

lemma weight_short {q D : ℕ} (hq : 0 < q) (hd : q ≤ D) :
    |mainWeight 1 (D/q)-mainWeight 1 D| ≤ 2*q/(D:ℝ) := by
  have hh := Nat.div_le_self D q
  have ht := balance_tail hh
  have hl := balance_mono hh
  have he : 2/(((D/q:ℕ):ℝ)+1) ≤ 2*(q:ℝ)/D := by
    have h0 : 0 < D := by omega
    have h1 : (D:ℝ) < ((D/q:ℕ)+1:ℝ)*q := by
      exact_mod_cast ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (D/q)))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  apply le_trans _ he
  rw [abs_le]
  unfold balance at ht hl
  obtain ⟨h1,h2⟩ := rem_range D
  obtain ⟨h3,h4⟩ := rem_range (D/q)
  constructor <;> linarith

def row (n D X b q : ℕ) : ℝ := amp 1 D q * segment n q X b

lemma row_error {q D X : ℕ} (hq : 0 < q) (hd : q ≤ D) (hx : X ≤ D) (n b : ℕ) :
    |row n D X b q - (X:ℝ)*mainWeight 1 D*coeffMean n q| ≤ 10*q := by
  have hh := Nat.div_pos hd hq
  have hq' : (0:ℝ) < q := by positivity
  have hd' : (0:ℝ) < D := by exact_mod_cast hq.trans_le hd
  have h1 : |mainWeight 1 (D/q)| ≤ 2 := by
    obtain ⟨hl,hu⟩ := weight_interval hh
    rwa [abs_of_nonneg (by linarith)]
  have h2 := weight_short hq hd
  let a := mainWeight 1 (D/q)
  let c := mainWeight 1 D
  let t := primitiveAF n q
  have e : row n D X b q - (X:ℝ)*c*coeffMean n q =
      ((chi q:ℝ)/q)*(a*(segment n q X b-X*t)+(a-c)*X*t) := by
    unfold row amp a c t coeffMean; ring
  rw [e,abs_mul,abs_div,Nat.abs_cast]
  have h3 : |a*(segment n q X b-X*t)+(a-c)*X*t| ≤ 2*(4*(q:ℝ)^2)+(2*q/(D:ℝ))*X*q := (abs_add_le (a*(segment n q X b-X*t)) ((a-c)*X*t)).trans (by
    rw [abs_mul,abs_mul,abs_mul (a-c),Nat.abs_cast]
    exact add_le_add (mul_le_mul h1 (segment_error hq n X b) (abs_nonneg _) (by norm_num))
      (mul_le_mul (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg X))
        (prim_abs hq n) (abs_nonneg _) (by positivity)))
  apply (mul_le_mul (div_le_div_of_nonneg_right (chi_abs q) hq'.le) h3
    (abs_nonneg _) (by positivity)).trans
  have hx' : (X:ℝ) ≤ D := by exact_mod_cast hx
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hx' (sq_nonneg (q:ℝ))]

lemma retained_sum {K D X : ℕ} {u : Finset ℕ} (hk : K ≤ D)
    (hx : X ≤ D) (hu : u ⊆ Icc 1 K) (n b : ℕ) :
    X*mainWeight 1 D*(∑ q ∈ u, coeffMean n q) ≤
      (∑ q ∈ u, row n D X b q) + 10*(K:ℝ)^2 := by
  rw [mul_sum]
  have hu' : (u.card:ℝ) ≤ K := by
    exact_mod_cast (show u.card ≤ K by simpa using card_le_card hu)
  calc
    _ ≤ ∑ q ∈ u, (row n D X b q+10*K) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨h1,h2⟩ := mem_Icc.mp (hu hq)
      have hh := (abs_le.mp (row_error h1 (h2.trans hk) hx n b)).1
      linarith [show (q:ℝ) ≤ K by exact_mod_cast h2]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hu' (Nat.cast_nonneg (α := ℝ) K)]

def penalty (B : ℕ) : ℝ := (38403*Real.log B)^degree

lemma penalty_pos {B : ℕ} (hb : 2 ≤ B) : 0 < penalty B := by
  have hh : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  unfold penalty
  positivity

theorem major_lower {B : ℕ} (hb : 2 ≤ B) :
    ∃ u : Finset ℕ, Icc 1 B ⊆ u ∧ u ⊆ Icc 1 (B^rangePower) ∧
    ∀ {D X : ℕ}, B^rangePower ≤ D → X ≤ D →
      80*((B^rangePower:ℕ):ℝ)^2*penalty B ≤ X → ∀ n b : ℕ,
      (X:ℝ) ≤ 8*penalty B*(∑ q ∈ u, row n D X b q) := by
  obtain ⟨u,h1,h2,h3⟩ := uniform_major hb
  refine ⟨u,h1,h2,?_⟩
  intro D X hd hx ht n b
  have hp := penalty_pos hb
  have hd0 : 0 < D := (pow_pos (show 0 < B by omega) rangePower).trans_le hd
  have hw := (weight_interval hd0).1
  have hm : 1 ≤ 2*(∑ q ∈ u, coeffMean n q)*penalty B := h3 n
  have hj := mul_le_mul_of_nonneg_left hm (show 0 ≤ (X:ℝ)*mainWeight 1 D from
    mul_nonneg (by positivity) (by linarith))
  have hh := mul_le_mul_of_nonneg_left (retained_sum hd hx h2 n b) hp.le
  linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) X)]


end
end A270706
#print axioms A270706.major_lower
