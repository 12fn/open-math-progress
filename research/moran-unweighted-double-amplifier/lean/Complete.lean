import Local
import Verify
open Finset Filter Topology
noncomputable section
namespace Moran
def K : Net Site := ⟨fun i j => decide (i ≠ j), fun _ => 1, 127⟩
def upper (bd : Bool) : ℝ := ((if bd then 1 else 126) + 1/1000000)/2
def tableK (bd : Bool) (i j : Site) := if i = j then 0 else upper bd
lemma Kedge (i j : Site) : K.edge i j = if i = j then 0 else 1 := by
  by_cases e : i = j <;> simp [Net.edge,K,e]
lemma Kdeg (i : Site) : K.deg i = 127 := by
  have e (j : Site) : K.edge i j + (if i = j then 1 else 0) = 1 := by
    rw [Kedge]; split <;> rfl
  have hh := sum_congr (s₁ := univ) rfl (fun j _ => e j)
  rw [sum_add_distrib] at hh
  unfold Net.deg
  simp [Site] at hh
  omega
lemma Kvalid : K.Valid := by
  refine ⟨fun i j => ?_,fun i => ?_,by decide,fun i => ?_⟩
  · simp [K,eq_comm]
  · simp [K]
  · rw [Kdeg]; rfl

variable (bd : Bool)
lemma KQ (i j : Site) : K.Q bd i j = K.edge i j := by
  unfold Net.Q
  change K.edge i j * (if bd then 1 else 1) = _
  simp
lemma Kout (i : Site) : out (K.q bd) i = 127 := by
  simp only [out,Net.q,KQ,← Nat.cast_sum]
  exact_mod_cast Kdeg i
lemma common {i j : Site} (ne : i ≠ j) : (∑ k, K.edge k i * K.edge k j) = 126 := by
  have e (k : Site) : K.edge k i * K.edge k j + (if j = k then 1 else 0) = K.edge i k := by
    by_cases a : k = i
    · subst k; simp [Kedge, Ne.symm ne]
    by_cases b : k = j
    · subst k; simp [Kedge,ne]
    simp [Kedge,a,b,Ne.symm a,Ne.symm b]
  have hh := sum_congr (s₁ := univ) rfl (fun k _ => e k)
  rw [sum_add_distrib] at hh
  simp only [Fintype.sum_ite_eq] at hh
  have t : (∑ k, K.edge i k) = 127 := Kdeg i
  rw [t] at hh
  omega
lemma Kinc {i j : Site} (ne : i ≠ j) : inc (K.q bd) (tableK bd) i j = 126 * upper bd := by
  have e (k : Site) : tableK bd k j = (K.edge k j : ℝ) * upper bd := by
    by_cases b : k = j <;> simp [Kedge,b,tableK]
  simp only [inc,Net.q,KQ,e,← mul_assoc,← sum_mul, ← Nat.cast_mul,← Nat.cast_sum,common ne]
  norm_num
lemma KA {i j : Site} (ne : i ≠ j) :
    K.a bd 1 i j = if bd then 1 else 126 := by
  cases bd
  · simp [Net.a,Net.A,KQ,common ne]
  · simp only [Net.a,Net.A,Net.wt,if_true,KQ,Kedge,if_neg (Ne.symm ne)]
    norm_num [K]
lemma hi : K.Cert bd 1 (tableK bd) (-1) := by
  refine ⟨Kvalid,by norm_num,fun i => by simp [tableK],fun i j => by
    simp [tableK,eq_comm],fun i j ne => ?_⟩
  rw [E, Kinc bd ne,Kinc bd (Ne.symm ne),Kout,Kout,KA bd ne]
  cases bd <;> norm_num [tableK,ne,upper]

lemma Kmass : (∑ i, ∑ j, tableK bd i j) = 128 * (127 * upper bd) := by
  have e (i j : Site) : tableK bd i j = (K.edge i j : ℝ) * upper bd := by
    by_cases b : i = j <;> simp [Kedge,b,tableK]
  have t (i : Site) : (∑ j, tableK bd i j) = 127 * upper bd := by
    simp only [e,← sum_mul,← Nat.cast_sum]
    rw [show (∑ j, K.edge i j) = 127 from Kdeg i]
    norm_num
  simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
lemma KW : (∑ i, K.w bd 1 i) = if bd then 128 else 128 * 127 := by
  cases bd
  · norm_num [Net.w,Net.wt,Kdeg,Site]
  · norm_num [Net.w,Net.wt,K,Site]
end Moran
