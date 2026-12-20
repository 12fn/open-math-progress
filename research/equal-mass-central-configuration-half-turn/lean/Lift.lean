import Bounds
import Data

/-! Interpret the five kernel checks on the integer tables as real inequalities. -/
namespace Half

lemma lift_checks (v : I → ℤ) (t : P → I → ℤ) (c : Mat ℤ)
    (hf : testFrame v) (hg : ∀ a b, testGap v a b)
    (hp : ∀ i, testPoint v t i) (ht : ∀ a j, testPair v t a j)
    (hb : ∀ i k, testMat v t c i k) :
    Good (liftV v) (fun a => liftV (t a)) (fun i => liftV (c i)) := by
  constructor
  · unfold testFrame at hf
    rify at hf
    norm_num [S, liftV] at hf ⊢
    obtain ⟨h1,h2,h3,h4⟩ := hf
    refine ⟨h1, ?_, ?_, ?_⟩ <;> linarith
  · intro i
    have h := (hp i).1
    rify at h
    norm_num [S,liftV,abs_div] at h ⊢
    linarith
  · intro a
    have h := (hp (a,false)).2.1
    rify at h
    rw [castRad, recover, rad_s] at h
    norm_num [S] at h
    linarith
  · intro a l
    rcases hg a l with h|h
    · exact Or.inl h
    right
    rify at h
    simp only [castRad, recover, rad_s, ← mul_sub, abs_mul] at h
    norm_num [S] at h
    linarith
  · intro a j
    have h := ht a j
    unfold testPair at h
    split at h
    · rename_i he
      rw [if_pos he]
      simp [liftV,h]
    · rename_i he
      rw [if_neg he]
      obtain ⟨h1,h2,h3,h4⟩ := h
      rify at h1 h2 h3 h4
      rw [castSq, recover, sq_s] at h3
      have e : (↑(t a j) : ℝ) = (S : ℝ) * liftV (t a) j := congrFun (recover (t a)) j
      simp only [castSq, recover, sq_s, e] at h4
      rw [show (S:ℝ)^2 * sq (liftV v) a j * ((S:ℝ)*liftV (t a) j)^2 - (S:ℝ)^4 =
            (S:ℝ)^4 * (sq (liftV v) a j * liftV (t a) j ^ 2 - 1) by ring, abs_mul] at h4
      rw [e] at h1 h2
      norm_num [S,eps] at h1 h2 h3 h4 ⊢
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · intro i
    have h := (hp i).2.2
    rify at h
    rw [castRes, recover, recoverM, res_s, abs_mul] at h
    norm_num [S,eps] at h ⊢
    linarith
  · intro i k
    have h := (hb i k).1
    rify at h
    norm_num [S,liftV,abs_div] at h ⊢
    linarith
  · intro i k
    have h := (hb i k).2
    rify at h
    rw [castDef, recover, recoverM, recoverM, defect_s, abs_mul] at h
    norm_num [S] at h ⊢
    linarith

theorem witness : Good (liftV pInt) (fun a => liftV (wInt a)) (fun i => liftV (bInt i)) :=
  lift_checks pInt wInt bInt checkedFrame checkedGap checkedPoint checkedPair checkedMat

end Half
