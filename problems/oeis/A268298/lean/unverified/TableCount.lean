import TableFactor
open Finset OMA.S_oeis_a268298
namespace A268298

lemma square_cover {N D : ℕ} (hd : 0 < D) (hn : D^2 ≤ N) :
    ∃ B : ℕ, D ∣ B ∧ Nat.sqrt N < B ∧ B^2 ≤ 4*N := by
  let K := Nat.sqrt N
  have h1 : D ≤ K := Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have h2 := Nat.mod_lt K hd
  have h3 := Nat.mod_add_div K D
  refine ⟨D*(K/D+1),dvd_mul_right _ _,?_,?_⟩
  · rw [mul_add,mul_one]
    change K < _
    omega
  have h4 : D*(K/D+1) ≤ 2*K := by rw [mul_add,mul_one];omega
  apply (Nat.pow_le_pow_left h4 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left 4 (by simpa [K,sq] using (Nat.le_sqrt.mp (le_refl (Nat.sqrt N))))

lemma table_count {N B : ℕ} (hB : Nat.sqrt (27*N)<B) :
    #{n ∈ range N | a n = 1} ≤ (tableEntries B).card := by
  apply card_le_card_of_injOn (fun n => 3*n)
  · intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨x,y,hxy,hx,hy⟩ := solution_product h2
    have h := Nat.mul_le_mul_left 27 (mem_range.mp h1).le
    have aux (u : ℕ) (hu : u^2 ≤ 27*N) : u ∈ range B :=
      mem_range.mpr (lt_of_le_of_lt (Nat.le_sqrt.mpr (by simpa [sq] using hu)) hB)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨aux _ (hx.trans h),aux _ (hy.trans h)⟩,hxy⟩
  · intro x _ y _ h;dsimp only at h;omega

theorem level_density_bound {ε : ℝ} (he : 0 < ε) : ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (↑(#{n ∈ range N | a n = 1}):ℝ) ≤ ε*N := by
  obtain ⟨D,hd,h⟩ := tableDecay (by positivity : 0 < ε/108)
  refine ⟨D^2,?_⟩
  intro N hn
  obtain ⟨B,hm,hB,hu⟩ := square_cover hd (by omega : D^2 ≤ 27*N)
  have h1 : (B:ℝ)^2 ≤ 108*N := by exact_mod_cast (show B^2 ≤ 108*N by omega)
  have h2 := (Nat.cast_le (α:=ℝ)).mpr (table_count hB)
  apply (h2.trans (h B hm)).trans
  nlinarith [mul_le_mul_of_nonneg_left h1 he.le]
#print axioms level_density_bound
