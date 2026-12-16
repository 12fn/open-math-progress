import BoxTiny4
namespace FourSquareRefinement.Boxes
open Finset QuarticEdge
variable {p q K R D N : ℕ} {v : ZMod p} {x y a b u w : ℤ}

variable [Fact p.Prime]
noncomputable def dirs (p : ℕ) [Fact p.Prime] := Sieve.bad p \ small p
noncomputable def targets (p K : ℕ) [Fact p.Prime] := (box 0 K).filter fun z => (z.1:ZMod p)/z.2 ∈ dirs p
lemma dirs_card (hp : p%4=3) (hl : side p<p) : 1000000* #(dirs p)≥499991*p := by
  have hu : 1000000≤p := by unfold side at hl; omega
  have ht := small_card hu
  have hh := Sieve.manyBad hp
  unfold dirs
  have hs := card_sdiff_add_card_inter (Sieve.bad p) (small p)
  have ht' : #(Sieve.bad p ∩ small p) ≤ #(small p) := card_le_card inter_subset_right
  omega

lemma within (hK : K<p) (hz : (x,y) ∈ box 0 K) : (y:ZMod p)≠0 := by
  have hy : 0<y ∧ y≤K := mem_Ioc.mp (mem_product.mp hz).2
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hd
  have := Int.le_of_dvd hy.1 hd
  omega

lemma ntargets (hK : K<p) : #(targets p K)=∑ v ∈ dirs p, count v K := by
  rw [targets,← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro v _
  unfold count fiber
  congr 1
  apply filter_congr
  rintro ⟨x,y⟩ hz
  simp only [value,div_eq_iff (within hK hz),sub_eq_zero]

lemma pad_size (p : ℕ) : 100000*(2*pad p)≤ side p := by
  have h : (3000000*p).sqrt^2 ≤ 3000000*p := Nat.le_sqrt'.mp le_rfl
  have h' : p<(p.sqrt+1)^2 := Nat.lt_succ_sqrt' p
  have h₁ : (3000000*p).sqrt<2048*(p.sqrt+1) := by nlinarith
  unfold pad side; omega

lemma target_lower (hp : p%4=3) (hl : side p<p) :
    4999*(side p)^2 ≤ 10000* #(targets p (side p)) := by
  have h := sum_le_sum (s:=dirs p) (fun v hv =>
    lower (large_cover (mem_sdiff.mp hv).2) (side p))
  rw [sum_const,smul_eq_mul,← mul_sum,← ntargets hl] at h
  have hh := pad_size p
  have hu := dirs_card hp hl
  have h₁ : 99999*side p≤100000*(side p-2*pad p) := by omega
  have ht := Nat.mul_le_mul hu (Nat.pow_le_pow_left h₁ 2)
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  nlinarith only [ht,h,Nat.zero_le (p* #(targets p (side p)))]


end FourSquareRefinement.Boxes
