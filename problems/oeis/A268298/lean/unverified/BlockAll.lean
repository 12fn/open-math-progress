import BlockLow
open Finset OMA.S_oeis_a268298
namespace A268298

lemma dyadic_all {u v s : ℕ} (hu : 0 < u) (hv : v=27 ∨ 81 ≤ v) (ho : Odd v)
    (hl : u*2^s < 2*v) (hz : s=0 → u<v) :
    ∑ j ∈ range (s+3+1), G (v*2^(s+3-j)) (u*2^j) < 0 := by
  rcases lt_or_ge v (2*(u*2^s)) with h|h
  · exact dyadic_low hu hv ho hl h hz
  obtain ⟨z,hz'⟩ := ho
  have h0 : 2*(u*2^s)<v := by omega
  have hi : u ≤ u*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have hj : v ≤ v*2^s := Nat.le_mul_of_pos_right _ (by positivity)
  have h1 := even_block_neg (f:=u) (g:=1) (r:=s+2) (t:=v) ⟨z,hz'⟩ (by omega) hu
    (by decide) (by rw [show v*1*2^(s+2)=4*(v*2^s) by ring];omega)
    (by rw [show u*1*2^(s+2+1)=8*(u*2^s) by ring];omega)
  simpa only [mul_one] using h1

lemma dyadic_range {k L s : ℕ} (ho : Odd L) (h3 : ¬3 ∣ L*2^(s+3))
    (hk : 2 ≤ k) (hl : L*2^s < 2*3^(k+1)) (hz : s=0 → L<3^(k+1)) :
    a (3^k*(L*2^(s+3))) < 1 := by
  apply even_reduce (r:=s+2) ho h3
  intro f g he hf hg
  have h1 := (Nat.le_mul_of_pos_right _ hg.pos).trans_eq he
  have h2 := Nat.le_mul_of_pos_right (3^(k+1)) hg.pos
  apply dyadic_all (s:=s) hf _ (((show Odd 3 by decide).pow).mul hg)
    ((Nat.mul_le_mul_right _ h1).trans_lt (hl.trans_le (Nat.mul_le_mul_left _ h2)))
    (fun hs => h1.trans_lt ((hz hs).trans_le h2))
  rcases eq_or_lt_of_le hk with rfl|hk
  · obtain ⟨w,hw⟩ := hg
    norm_num
    omega
  · exact .inr ((show 3^4 ≤ 3^(k+1) by exact Nat.pow_le_pow_right (by decide) (by omega)).trans h2)
