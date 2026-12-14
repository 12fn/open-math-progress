import D17
namespace A239428.Runs
open Finset Ramp OMA.S_oeis_a239428
open scoped Classical

theorem residual_nonneg (n d : ℕ) : 0 ≤ residual n d := by
  rw [residual_sum]
  exact sum_nonneg fun x _ => by unfold profile;positivity

theorem reached {n d : ℕ} (h : 0 < residual n d) :
    ∃ x ∈ ordered n, d+2 ≤ back x + back (n-x) := by
  rw [residual_sum] at h
  by_contra! hn
  apply h.not_ge
  apply sum_nonpos
  intro x hx
  have he : choices n d x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨hl,hu,hv,_⟩ := mem_choices.mp ha
    have := depth.mp hu
    have := depth.mp hv
    have := hn x hx
    omega
  simp [profile,he]

theorem terminal_bend {n d t : ℕ} (ha : a n ≤ 1) (hd : t < d)
    (hp : 0 < residual n d) : bend (residual n) t ≤ 0 := by
  by_contra! h
  obtain ⟨x,hx,h₁⟩ := positive h
  obtain ⟨y,hy,h₂⟩ := reached hp
  rcases collapse ha (mem_filter.mp hx).1 hy with he|he
  · subst y
    omega
  rw [show n-x=y by omega] at h₁
  rw [show n-y=x by omega] at h₂
  omega

theorem concave {n d i j : ℕ} (ha : a n ≤ 1) (hi : i ≤ j) (hj : j ≤ d)
    (hp : 0 < residual n d) :
    residual n (j+1)-residual n j ≤ residual n (i+1)-residual n i := by
  induction j,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have ht := terminal_bend ha (show j < d by omega) hp
    unfold bend at ht
    specialize ih (by omega)
    rw [show j+1+1=j+2 by rfl]
    omega

theorem criterion
    (h : ∀ n > 1000001, (∃ d t : ℕ, t < d ∧ 0 < residual n d ∧ 0 < bend (residual n) t)
      ∨ ∃ D : Finset ℕ, 6 < ∑ t ∈ D, |bend (residual n) t|) :
    (∀ n : ℕ, 9 < n → 0 < a n) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ))) := by
  apply reduction.mpr
  intro n hn
  rcases le_or_gt n 1000001 with hi|hi
  · exact Seg.through_million hn hi
  by_contra! ha
  rcases h n hi with ⟨d,t,ht,hp,hb⟩|⟨D,hD⟩
  · exact hb.not_ge (terminal_bend ha ht hp)
  · exact hD.not_ge (rare_bends ha D)

end A239428.Runs
