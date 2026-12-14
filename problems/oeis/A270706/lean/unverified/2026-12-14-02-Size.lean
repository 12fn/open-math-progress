import Blocks
namespace A270706
open Finset Real
noncomputable section

lemma G_small {P X : ℕ} (hp : 0 < P) (hx : 0 < X) :
    G (P*(3*X+1)) ≤ 8*(4*P*X)^4 := by
  have hi : P*(3*X+1) ≤ 4*P*X := by nlinarith
  have hj : P*(3*X+1)+1 ≤ 2*(4*P*X) := by nlinarith
  calc
    _ ≤ 4*(4*P*X)^3*(2*(4*P*X)) := by unfold G; gcongr
    _ = _ := by ring

lemma length_choice {P : ℕ} (hp : 0 < P) {U : ℝ} (hu : 0 < U) :
    ∃ V : ℕ, ∀ D : ℕ, V ≤ D →
      ∃ X : ℕ, 0 < X ∧ U*(1+log D) ≤ X ∧ G (P*(3*X+1)) < D := by
  let C := 8*(4*(P:ℝ)*(9*U+1))^4
  obtain ⟨V,hV⟩ := exists_nat_gt (C^2)
  refine ⟨V,fun D hd => ?_⟩
  have hd' : C^2 < (D:ℝ) := hV.trans_le (by exact_mod_cast hd)
  have hd0 : 0 < D := by exact_mod_cast lt_of_le_of_lt (sq_nonneg _) hd'
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd0
  let r := (D:ℝ)^(1/8:ℝ)
  have hr : 1 ≤ r := one_le_rpow hd1 (by norm_num)
  have he : (r^4)^2 = D := by
    rw [←pow_mul]
    unfold r
    rw [←rpow_mul_natCast (by positivity),show (1/8:ℝ)*↑(4*2:ℕ) = 1 by norm_num,rpow_one]
  have hc : C < r^4 := by nlinarith [show 0 ≤ r^4 by positivity]
  let X := ⌊U*(1+log D)⌋₊+1
  have hx : U*(1+log D) < X := by simpa [X] using Nat.lt_floor_add_one (U*(1+log D))
  have hl : log D ≤ r/(1/8:ℝ) := log_le_rpow_div (by positivity) (by norm_num)
  have hx' : (X:ℝ) ≤ (9*U+1)*r := by
    have hdlog := log_nonneg hd1
    have hf := Nat.floor_le (show 0 ≤ U*(1+log D) by positivity)
    unfold X
    push_cast
    nlinarith
  have hx0 : 0 < X := Nat.succ_pos _
  refine ⟨X,hx0,hx.le,?_⟩
  apply lt_of_le_of_lt (G_small hp hx0)
  suffices 8*(4*(P:ℝ)*X)^4 < D by exact_mod_cast this
  calc
    _ ≤ 8*(4*(P:ℝ)*((9*U+1)*r))^4 := by gcongr
    _ = C*r^4 := by unfold C; ring
    _ < r^4*r^4 := mul_lt_mul_of_pos_right hc (by positivity)
    _ = _ := by rw [←sq,he]


lemma cutoff_sq (n : ℕ) : n ≤ (cutoff n)^2 ∧ (cutoff n)^2 ≤ 8*n+1 := by
  unfold cutoff
  have h1 := Nat.lt_succ_sqrt (8*n+1)
  have h2 := Nat.sqrt_le (8*n+1)
  have h3 : 1 ≤ Nat.sqrt (8*n+1) := Nat.le_sqrt.mpr (by omega)
  constructor <;> nlinarith

lemma prog_threshold {P M S F J : ℕ} {δ w : ℝ}
    (hp : 0 < P) (hP : P = 8*M) (hs : 0 < S) (hf : F = 2*P*S)
    (hd : 0 < δ) (hw : 0 < w) (hS : 6 ≤ δ*w*S)
    (hrare : ∀ R : ℕ, 0 < R → Rare P R w δ) :
    ∃ t : ℕ, ∀ N ≥ t, ∀ n : ℕ, F*N ≤ n → n ≤ J*N →
    ∀ E : Finset ℕ, E ⊆ Icc 1 N → (∀ j ∈ E, ¬ DoubleRep (n+M*j)) →
      (E.card:ℝ) ≤ 3*(δ*N) := by
  let R := 8*J+1
  obtain ⟨T,U,hu,hr⟩ := hrare R (Nat.succ_pos _)
  obtain ⟨V,hv⟩ := length_choice hp hu
  let Z := 2*S+T+V
  refine ⟨R+Z^2,fun N hN n hn hn' E hE he => ?_⟩
  let D := cutoff n
  have hd1 : F*N ≤ D^2 := hn.trans (cutoff_sq n).1
  have hf' : 0 < F := by rw [hf]; positivity
  have hdn : N ≤ D^2 := (Nat.le_mul_of_pos_left _ hf').trans hd1
  have hz : Z ≤ D := by nlinarith
  have hd0 : 0 < D := by unfold Z at hz; omega
  have hds : 2*S ≤ D := by unfold Z at hz; omega
  have hd2 : D^2 ≤ R*N := by
    apply (cutoff_sq n).2.trans
    unfold R at *
    nlinarith
  have hdn' : D ≤ N := by nlinarith
  obtain ⟨X,hx,hux,hg⟩ := hv D (by unfold Z at hz; omega)
  let H := D/S
  have hhs : H*S ≤ D := Nat.div_mul_le_self _ _
  have hhh : D ≤ 2*H*S := by
    have hhi : D < (H+1)*S := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_succ_self H)
    nlinarith
  have hh0 : 1 ≤ H := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hm : P*N ≤ H*D := by
    rw [hf] at hd1
    apply le_of_mul_le_mul_right _ hs
    nlinarith [Nat.mul_le_mul_right D hhh]
  have hb : 6*(H:ℝ) ≤ δ*w*D := by
    have ht : (H:ℝ)*S ≤ D := by exact_mod_cast hhs
    nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ δ*w by positivity),
      mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg (α := ℝ) H)]
  exact few_failures hP hp hw hr rfl hd0 (by unfold Z at hz; omega)
    hdn' hd2 hh0 hm hb hx hux hg hE he

end
end A270706
