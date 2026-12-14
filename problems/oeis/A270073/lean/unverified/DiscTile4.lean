import DiscBlock4
namespace FourSquareRefinement.Disc
open Finset
variable {M L R i j : ℕ}

def tiles (R : ℕ) : Finset (ℕ × ℕ) :=
  (blocks (R/900) ×ˢ mask).image fun z =>
    (30*z.1.1+z.2.1,30*z.1.2+z.2.2)

lemma tile_mem (h : (i+1)^2+(j+1)^2≤R)
    (h2 : ¬(2 ∣ i+1 ∧ 2 ∣ j+1)) (h3 : ¬(3 ∣ i+1 ∧ 3 ∣ j+1))
    (h5 : ¬(5 ∣ i+1 ∧ 5 ∣ j+1)) : (i,j) ∈ tiles R := by
  have he : (i/30)^2+(j/30)^2 ≤ R/900 := by
    have hu (x : ℕ) : 900*(x/30)^2≤(x+1)^2 := by
      have hv : 30*(x/30)≤x+1 := by omega
      nlinarith [Nat.pow_le_pow_left hv 2]
    have hi := hu i
    have hj := hu j
    omega
  exact mem_image.mpr ⟨((i/30,j/30),(i%30,j%30)),
    mem_product.mpr ⟨block_mem he,mask_enter h2 h3 h5⟩,
    Prod.ext (Nat.div_add_mod _ _) (Nat.div_add_mod _ _)⟩

lemma tile_bound (R : ℕ) :
    1000 * #(tiles R) ≤ 576*(817*(R/900)+1000*(2*(R/900).sqrt+1)) := by
  have h : #(tiles R) ≤ #(blocks (R/900))*576 := by
    apply card_image_le.trans
    rw [card_product,mask_size]
  have ht := blocks_size (R/900)
  omega

lemma tile_limit (h : 2^32≤R) : 10*(4* #(tiles R)+4) ≤ 21*R := by
  have ht := tile_bound R
  have hh : 900*(R/900).sqrt^2 ≤ R := by
    have hh : (R/900).sqrt^2 ≤ R/900 := Nat.le_sqrt'.mp le_rfl
    omega
  have hl : 2000≤(R/900).sqrt := by rw [Nat.le_sqrt']; omega
  have he := Nat.mul_le_mul_left (R/900).sqrt hl
  rw [sq] at hh
  omega


end FourSquareRefinement.Disc
