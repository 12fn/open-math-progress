import Arithmetic

namespace OMA.S_oeis_a197988
open PowerSeries
set_option maxHeartbeats 2000000

def triangularCount (n : ℕ) : ℕ := (n+1).choose 2
def compositionCount (n : ℕ) : ℕ := 2*(n+2).choose 3
def tailTriangleCount (n : ℕ) : ℕ :=
  ∑ u ∈ Finset.range ((n+2)/3), triangularCount (n-3*u)

lemma triangularCount_step (n : ℕ) : triangularCount (n+1)=triangularCount n+n+1 := by
  simpa only [triangularCount,Nat.choose_one_right,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using Nat.choose_succ_succ (n+1) 1

lemma compositionCount_step (n : ℕ) :
    compositionCount (n+1)=compositionCount n+2*triangularCount (n+1) := by
  unfold compositionCount triangularCount
  rw [show n+1+2=(n+2)+1 by omega,Nat.choose_succ_succ]
  ring

lemma tailTriangleCount_step (n : ℕ) :
    tailTriangleCount (n+3)=tailTriangleCount n+triangularCount (n+3) := by
  unfold tailTriangleCount
  rw [show (n+3+2)/3=(n+2)/3+1 by omega,Finset.sum_range_succ']
  simp only [Nat.mul_zero,Nat.sub_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  congr 1
  omega

def triangularSeries : PowerSeries ℚ := mk fun n => (triangularCount n : ℚ)
def compositionSeries : PowerSeries ℚ := mk fun n => (compositionCount n : ℚ)
def tailTriangleSeries : PowerSeries ℚ := mk fun n => (tailTriangleCount n : ℚ)

lemma triangularSeries_step : triangularSeries*(1-X)=linearSeries := by
  rw [mul_sub,mul_one]
  ext n
  have hx := coeff_mul_X_pow' triangularSeries 1 n
  simp only [pow_one] at hx
  rw [map_sub,hx]
  simp only [triangularSeries,linearSeries,coeff_mk]
  cases n with
  | zero => norm_num [triangularCount]
  | succ n =>
    simp only [show 1≤n+1 by omega,if_true,Nat.add_sub_cancel,triangularCount_step]
    push_cast
    ring

lemma triangularSeries_gf : triangularSeries*(1-X)^3=X := by
  calc
    triangularSeries*(1-X)^3 = (triangularSeries*(1-X))*(1-X)^2 := by ring
    _ = X := by rw [triangularSeries_step,linearSeries_gf]

lemma compositionSeries_step : compositionSeries*(1-X)=2*triangularSeries := by
  rw [mul_sub,mul_one]
  ext n
  have hx := coeff_mul_X_pow' compositionSeries 1 n
  simp only [pow_one] at hx
  have hc := coeff_nat_mul 2 n triangularSeries
  norm_num at hc
  rw [map_sub,hx,hc]
  simp only [compositionSeries,triangularSeries,coeff_mk]
  cases n with
  | zero => norm_num [compositionCount,triangularCount]
  | succ n =>
    simp only [show 1≤n+1 by omega,if_true,Nat.add_sub_cancel,compositionCount_step]
    push_cast
    ring

lemma compositionSeries_gf : compositionSeries*(1-X)^4=2*X := by
  calc
    compositionSeries*(1-X)^4 = (compositionSeries*(1-X))*(1-X)^3 := by ring
    _ = 2*X := by rw [compositionSeries_step, mul_assoc,triangularSeries_gf]

lemma tailTriangleSeries_step : tailTriangleSeries*(1-X^3)=triangularSeries := by
  rw [mul_sub,mul_one]
  ext n
  simp only [map_sub,coeff_mul_X_pow',tailTriangleSeries,triangularSeries,coeff_mk]
  rcases n with _|_|_|n
  · norm_num [tailTriangleCount,triangularCount,Finset.sum_range_succ]
  · norm_num [tailTriangleCount,triangularCount,Finset.sum_range_succ]
  · norm_num [tailTriangleCount,triangularCount,Finset.sum_range_succ]
  · simp only [show 3≤n+3 by omega,if_true,Nat.add_sub_cancel,tailTriangleCount_step]
    push_cast
    ring

lemma tailTriangleSeries_gf : tailTriangleSeries*((1-X)^4*(1+X+X^2))=X := by
  calc
    tailTriangleSeries*((1-X)^4*(1+X+X^2)) =
        (tailTriangleSeries*(1-X^3))*(1-X)^3 := by ring
    _ = X := by rw [tailTriangleSeries_step,triangularSeries_gf]

lemma markedSeries_from_strip_sums :
    markedSeries+(1+2*X+2*X^3+X^4)*tailTriangleSeries=
      (1+X+X^2)*compositionSeries := by
  have hm := markedSeries_gf
  have ht := tailTriangleSeries_gf
  have hc := compositionSeries_gf
  have hd : ((1-X)^4*(1+X+X^2) : PowerSeries ℚ)≠0 := by
    intro hz
    have hh := congrArg (coeff 0) hz
    norm_num [map_mul] at hh
  apply mul_right_cancel₀ hd
  calc
    (markedSeries+(1+2*X+2*X^3+X^4)*tailTriangleSeries)*((1-X)^4*(1+X+X^2)) =
      markedSeries*((1-X)^4*(1+X+X^2))+
        (1+2*X+2*X^3+X^4)*(tailTriangleSeries*((1-X)^4*(1+X+X^2))) := by ring
    _ = (1+X+X^2)*(2*X)*(1+X+X^2) := by rw [hm,ht]; ring
    _ = ((1+X+X^2)*compositionSeries)*((1-X)^4*(1+X+X^2)) := by
      rw [← hc]
      ring

lemma coeff_tailTriangle_shift (n k : ℕ) :
    coeff n (tailTriangleSeries*X^k)=(tailTriangleCount (n-k) : ℚ) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · simp only [tailTriangleSeries,compositionSeries,coeff_mk]
  · have he : n-k=0 := by omega
    simp [he,tailTriangleCount]

lemma coeff_composition_shift (n k : ℕ) :
    coeff n (compositionSeries*X^k)=(compositionCount (n-k) : ℚ) := by
  rw [coeff_mul_X_pow']
  split_ifs with h
  · simp only [tailTriangleSeries,compositionSeries,coeff_mk]
  · have he : n-k=0 := by omega
    simp [he,compositionCount]

lemma markedCount_from_strip_sums (n : ℕ) :
    markedCount n+tailTriangleCount n+2*tailTriangleCount (n-1)+
        2*tailTriangleCount (n-3)+tailTriangleCount (n-4)=
      compositionCount n+compositionCount (n-1)+compositionCount (n-2) := by
  have hs : markedSeries+tailTriangleSeries+(2:ℕ)•(tailTriangleSeries*X^1)+
      (2:ℕ)•(tailTriangleSeries*X^3)+tailTriangleSeries*X^4=
      compositionSeries+compositionSeries*X^1+compositionSeries*X^2 := by
    convert markedSeries_from_strip_sums using 1 <;> (try simp only [nsmul_eq_mul]) <;> ring
  have hc := congrArg (coeff n) hs
  simp only [map_add,map_nsmul,coeff_markedSeries,coeff_tailTriangle_shift,
    coeff_composition_shift] at hc
  simp only [tailTriangleSeries,compositionSeries,coeff_mk] at hc
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at hc
  exact_mod_cast hc

lemma weighted_pair_line_count (m : ℕ) :
    ((Finset.range (m+1)).filter (fun k => 0<k ∧ 2*k≤ m)).card+
      ((Finset.range (m+1)).filter (fun k => 2*k< m)).card=m := by
  have h1 : (Finset.range (m+1)).filter (fun k => 0<k ∧ 2*k≤ m)=Finset.Icc 1 (m/2) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
    omega
  have h2 : (Finset.range (m+1)).filter (fun k => 2*k< m)=Finset.range ((m+1)/2) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [h1,h2,Nat.card_Icc,Finset.card_range]
  omega

lemma rectangle_coordinates (N A B k l : ℕ) (hAB : A+B=3*N) :
    (2*k+l≤A ∧ k+2*l≤B ∧ (2*k+l)%3=A%3) ↔
      ∃! t : ℕ×ℕ, k+l+t.1+t.2=N ∧ 2*k+l+3*t.1=A := by
  constructor
  · rintro ⟨ha,hb,hm⟩
    refine ⟨((A-(2*k+l))/3,(B-(k+2*l))/3),?_,?_⟩
    · dsimp only
      constructor <;> omega
    · rintro ⟨u,v⟩ ⟨hs,ht⟩
      apply Prod.ext <;> dsimp only at hs ht ⊢ <;> omega
  · rintro ⟨⟨u,v⟩,⟨hs,ht⟩,_⟩
    dsimp only at hs ht
    omega

end OMA.S_oeis_a197988
