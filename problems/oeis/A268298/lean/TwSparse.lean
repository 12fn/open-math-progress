import ThFixed
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_sparse_mag {k n : ℕ} (r : TmRow k n) (j : Fin n) (h : 3*r.x j≤r.Q) :
    |r.W j|=(mag (3^(k+1)*r.M) (r.x j) : ℤ) := by
  have h1 : 1<r.x j := lt_min (tm_row_props r j).1 (tm_row_props r j).2.1
  have h2 : r.Q*r.Q ≤ 3^(k+1)*r.M := Nat.sqrt_le _
  rw [tm_row_factor r j] at h2
  have h3 : r.x j+1<r.y j := by nlinarith [Nat.mul_le_mul h h]
  rw [mag_prod (by omega : 0<r.x j) (tm_row_factor r j)]
  exact tmG_exact (tm_row_props r j).1 (tm_row_props r j).2.1 h3

lemma tw_sparse {k n : ℕ} (r : TmRow k n) (S : Finset (Fin n)) (hne : S.Nonempty)
    (h : ∀ j ∈ S, 3*r.x j≤r.Q) :
    ∑ j ∈ S, r.W j ≠ 0 ∧ ∃ j ∈ S, |∑ l ∈ S, r.W l| ≤
      ((r.y j).choose (r.x j-1):ℤ)+((r.y j).choose (r.x j-1):ℤ) := by
  let P := 3^(k+1)*r.M
  have hq : r.Q*r.Q ≤ P := Nat.sqrt_le _
  have hpos : ∀ j ∈ S, 0<r.x j := fun j _ => Nat.zero_lt_of_lt
    (lt_min (tm_row_props r j).1 (tm_row_props r j).2.1)
  have hl : ∀ j ∈ S, 44*(r.x j)^2 ≤ 5*P := by
    intro j hj; nlinarith [Nat.mul_le_mul (h j hj) (h j hj)]
  have hmag : ∀ j ∈ S, |r.W j|=(mag P (r.x j):ℤ) := fun j hj => tw_sparse_mag r j (h j hj)
  have hinj := (tm_row_inj r).injOn (s:=↑S)
  refine ⟨tm_signed_sparse S r.x r.W hne hinj hpos hl hmag,?_⟩
  obtain ⟨j,hj,hm⟩ := S.exists_max_image r.x hne
  have hs : (S.erase j).image r.x ⊆ Finset.Ico 1 (r.x j) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hne',hi'⟩ := mem_erase.mp hi
    exact mem_Ico.mpr ⟨hpos i hi',lt_of_le_of_ne (hm i hi')
      (fun he => hne' (hinj hi' hj he))⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f := mag P) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_image (hinj.mono (erase_subset _ _))] at h1
  have hh := h1.trans_lt (tm_mag_total (hpos j hj) (hl j hj))
  refine ⟨j,hj,?_⟩
  have h2 := abs_sum_le_sum_abs r.W S
  have h3 : (∑ i ∈ S, |r.W i|) = ∑ i ∈ S, (mag P (r.x i) : ℤ) := sum_congr rfl hmag
  rw [h3,←Nat.cast_sum,←sum_erase_add S (fun i => mag P (r.x i)) hj] at h2
  rw [←mag_prod (hpos j hj) (tm_row_factor r j)]
  exact h2.trans (by exact_mod_cast Nat.add_le_add_right hh.le (mag P (r.x j)))
