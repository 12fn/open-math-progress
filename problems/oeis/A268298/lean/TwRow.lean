import TwSparse
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

structure TwRow (d m : ℕ) where
  k : ℕ
  n : ℕ
  r : TmRow k n
  c : ℕ
  large : 3≤c
  mode : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M
  e : Fin m ↪ Fin n
  tail : (Finset.univ \ Finset.univ.image e).Nonempty
  wide : ∀ j, j∉Finset.univ.image e → c*r.x j<r.Q

lemma tw_off {d m : ℕ} (w : TwRow d m) {j : Fin w.n} (h : j∉Finset.univ.image w.e) :
    3*w.r.x j ≤ w.r.Q :=
  (Nat.mul_le_mul_right _ w.large).trans (w.wide j h).le

lemma tw_sum {d m : ℕ} (w : TwRow d m) (S : Finset (Fin m)) :
    (∑ j ∈ Finset.univ \ S.image w.e, w.r.W j) + ∑ j ∈ S, w.r.W (w.e j)=0 := by
  have h := sum_sdiff (f:=w.r.W) (subset_univ (S.image w.e))
  rw [sum_image w.e.injective.injOn,tm_row_sum] at h
  exact h

lemma tw_small {d m : ℕ} (w : TwRow d m) :
    ∃ j, w.c*w.r.x j<w.r.Q ∧ |∑ l, w.r.W (w.e l)| ≤
      ((w.r.y j).choose (w.r.x j-1):ℤ)+((w.r.y j).choose (w.r.x j-1):ℤ) := by
  obtain ⟨_,j,hj,hh⟩ := tw_sparse w.r _ w.tail fun j hj => tw_off w (mem_sdiff.mp hj).2
  rw [eq_neg_of_add_eq_zero_left (tw_sum w _),abs_neg] at hh
  exact ⟨j,w.wide j (mem_sdiff.mp hj).2,hh⟩

lemma tw_ends {d m : ℕ} (w : TwRow d m) (S : Finset (Fin m))
    (h : ∀ j, j∉S → 3*w.r.x (w.e j)≤w.r.Q) :
    ∑ j ∈ S, w.r.W (w.e j)≠0 := by
  have hh : (Finset.univ \ S.image w.e).Nonempty := by
    obtain ⟨j,hj⟩ := w.tail
    exact ⟨j,mem_sdiff.mpr ⟨mem_univ _,fun hf => (mem_sdiff.mp hj).2 (image_subset_image
      (subset_univ S) hf)⟩⟩
  have hs : ∀ j ∈ Finset.univ \ S.image w.e, 3*w.r.x j≤w.r.Q := by
    intro j hj
    by_cases he : j ∈ Finset.univ.image w.e
    · obtain ⟨l,_,rfl⟩ := mem_image.mp he
      exact h l (fun hl => (mem_sdiff.mp hj).2 (mem_image_of_mem _ hl))
    exact tw_off w he
  have hn := (tw_sparse _ _ hh hs).1
  intro hf
  exact hn (by simpa only [hf,add_zero] using tw_sum w S)
