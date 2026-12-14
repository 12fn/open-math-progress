import TzLeader
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_pair {k p n B C L U : ℕ} (r : TmRow k n) (hp : p.Prime)
    (hu : U≤C*p) (he : r.M=L*p) (hf : 3^(k+1)*r.M=U*p)
    (hout : ∀ i, (∀ j, |r.W j|≤|r.W i|) → ∀ j, j∉tzGood p B r →
        (4:ℤ)*↑(U*p:ℕ)*|r.W j| < |r.W i|) :
    ∃ i ∈ tzGood p B r, ∃ j ∈ tzGood p B r, r.x i < r.x j ∧ U*p < 18*(r.x j)^2 ∧
      |r.W i|≤8*((B*C:ℕ)+1:ℤ)*|r.W j| ∧ |r.W j|≤8*((B*C:ℕ)+1:ℤ)*|r.W i| := by
  obtain ⟨j,hj⟩ := th_row_index (g:=L) r hp.one_lt ((mul_comm _ _).trans he.symm)
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j,mem_univ j⟩
  have hz (i : Fin n) (_ : i ∈ Finset.univ) : 0<r.x i ∧ r.x i≤U*p ∧ 0 < |r.W i| := by
    obtain ⟨ha,hb,_⟩ := tz_mag r i
    rw [←hf,tm_row_factor r i]
    exact ⟨by omega,Nat.le_mul_of_pos_right _ (by omega),lt_of_lt_of_le (by positivity) (tz_large r i)⟩
  have hm (i : Fin n) (_ : i∈Finset.univ) (h : 18*(r.x i)^2≤U*p) :
      |r.W i|=(mag (U*p) (r.x i):ℤ) := by
    rw [←hf] at h ⊢
    apply tw_sparse_mag
    apply Nat.le_sqrt.mpr
    nlinarith
  obtain ⟨i,_,l,_,hi,hl,hneq,hs,h1,h2⟩ := tz_leader _ (by positivity) (tz_count r hp hu hf)
    _ r.x r.W hne (tm_row_inj r).injOn hz hm (fun i _ h => hout i (fun j => h j (mem_univ j)))
    (by simpa using tz_total r hf) (tm_row_sum r)
  push_cast at h2
  have h3 : |r.W l|≤8*((B*C:ℕ)+1:ℤ)*|r.W i| := by
    apply h1.trans
    exact le_mul_of_one_le_left (abs_nonneg _) (by omega)
  have h4 : |r.W i|≤8*((B*C:ℕ)+1:ℤ)*|r.W l| := by push_cast; linarith
  rcases lt_or_gt_of_ne ((tm_row_inj r).ne hneq) with hl'|hl'
  · rw [max_eq_right hl'.le] at hs
    exact ⟨i,hi,l,hl,hl',hs,h4,h3⟩
  rw [max_eq_left hl'.le] at hs
  exact ⟨l,hl,i,hi,hl',hs,h3,h4⟩
