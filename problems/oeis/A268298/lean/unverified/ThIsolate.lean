import ThLimit
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_all_zero {ι : Type} [Fintype ι] [DecidableEq ι] (s : TmSystem ι)
    (S : Finset ι) {l : ι} (hl : l∈S) (ha : ∀ j ∈ S, 0 < s.a j ∧ s.a j<1)
    (hz : ∀ᶠ i in atTop, ∑ k ∈ S, s.W k i=0) :
    ∀ᶠ i in atTop, ∑ k ∈ S.filter (fun k => s.a k=s.a l), s.W k i=0 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image s.a ⟨l,hl⟩
    have hh := tm_cluster_zero s S hj (ha j hj).1 (fun k hk => ⟨hmin k hk,(ha k hk).2⟩) hz
    by_cases he : s.a l=s.a j
    · rw [he];exact hh
    let R := S.filter (fun k => s.a k=s.a j)
    have hs : R⊆S := filter_subset _ _
    have hsub : S \ R ⊂ S := ⟨sdiff_subset, fun hf =>
      (mem_sdiff.mp (hf hj)).2 (mem_filter.mpr ⟨hj,rfl⟩)⟩
    have h0 : ∀ᶠ i in atTop, ∑ k ∈ S \ R, s.W k i=0 := by
      filter_upwards [hh,hz] with i hi hi'
      change ∑ k ∈ R, s.W k i=0 at hi
      have := sum_sdiff (f:=fun k => s.W k i) hs
      rw [hi,hi',add_zero] at this
      exact this
    have hl' : l∈S \ R := mem_sdiff.mpr ⟨hl,fun hf => he (mem_filter.mp hf).2⟩
    have he' : (S \ R).filter (fun k => s.a k=s.a l)=S.filter (fun k => s.a k=s.a l) := by
      ext k
      simp only [R,mem_filter,Finset.mem_sdiff];grind
    rw [←he']
    exact ih _ hsub hl' (fun k hk => ha k (hsub.1 hk)) h0

lemma th_prime {ι : Type} [Fintype ι] (s : TmSystem ι) {p : ℕ} (hp : 1<p)
    (mate : ∀ j, s.a j=1 → ∃ l, s.a l=1/(p:ℝ)) : False := by
  classical
  by_cases h : 3≤p
  · apply tm_impossible s
    intro j hj
    obtain ⟨l,hl⟩ := mate j hj
    refine ⟨l,?_⟩
    rw [hl]
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)⟩
  have hp2 : p=2 := by omega
  let S := Finset.univ.filter (fun j => 0 < s.a j ∧ s.a j<1)
  have ha : ∀ j, j∈S ↔ 0 < s.a j ∧ s.a j<1 := by simp [S]
  obtain ⟨hz,k,hk⟩ := tm_inside_zero s S ha
  obtain ⟨l,hl⟩ := mate k hk
  norm_num [hp2] at hl
  have hl' := (ha l).mpr (by rw [hl];norm_num)
  have h0 := th_all_zero s S hl' (fun j hj => (ha j).mp hj) hz
  have h1 := th_sum s (S.filter (fun j => s.a j=s.a l))
    ⟨l,mem_filter.mpr ⟨hl',rfl⟩⟩ (fun j hj => (mem_filter.mp hj).2.trans hl)
  obtain ⟨i,hi,hi'⟩ := (h0.and h1).exists
  exact hi' hi
