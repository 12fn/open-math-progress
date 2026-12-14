import TrioBoth
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v : ℕ} {l : List ℕ}


def rateLevel (s t i : ℕ) := s*X i + t*(X i + 10*a (i+1))
def fixedRate (b n s t i : ℕ) := s*gapTime b n i = t*(g i-1)

namespace Cycle
variable (h : Cycle b n)
include h

theorem rate_dvd (hb : b ≤ i) (hn : i < n) : g i ∣ rateLevel s t i := by
  have hv : g i ∣ a (i+1) := ⟨postNum i,(h.post_eq hb hn).trans (mul_comm _ _)⟩
  exact dvd_add (dvd_mul_of_dvd_right (size_X _) _)
    (dvd_mul_of_dvd_right (dvd_add (size_X _) (dvd_mul_of_dvd_right hv _)) _)

theorem rate_move (hj : j ∈ events b n) (hr : fixedRate b n s t j) :
    rateLevel s t (prevJump b n j) = rateLevel s t j := by
  obtain ⟨⟨hl,hn⟩,hg⟩ := mem_events.mp hj
  have hu := (previousAt_bound (events b n) hl).2
  have he := (h.previous_candidate hl hn.le).2
  have hd := h.shift_single hl hn
  have hx : X j = X (prevJump b n j) + 10*gapTime b n j := by
    unfold X prevJump gapTime;omega
  have hy : X (prevJump b n j)+10*a (prevJump b n j+1) =
      X j + 10*a (j+1)+10*(g j-1) := by
    unfold C X at he hd
    unfold X;omega
  unfold rateLevel
  rw [hy]
  unfold fixedRate at hr
  linarith only [congrArg (s * ·) hx,hr]

theorem rate_start (s t : ℕ) : rateLevel s t b = (s+11*t)*X b := by
  rw [rateLevel,reset h.pos h.start]
  ring

theorem rate_run (hrec : Records u v l) (hu : b < u) (hv : v ≤ n)
    (hf : ∀ j, u ≤ j → j < v → 1 < g j → fixedRate b n s t j) :
    rateLevel s t (prevJump b n u) = rateLevel s t (prevJump b n v) ∧
    ∀ r ∈ l, r ∣ rateLevel s t (prevJump b n u) := by
  induction hrec with
  | start => simp
  | @idle j l hr hg ih =>
    have hh : ¬(b < j ∧ selectAt (events b n) j) := by unfold selectAt;omega
    have he : prevJump b n (j+1) = prevJump b n j := by
      rw [prevJump,previousAt.eq_2,if_neg hh];rfl
    rw [he];exact ih (by omega) (fun i hi hi' => hf i hi (by omega))
  | @hit j l hr hg ih =>
    have hj := mem_events.mpr (show (b < j ∧ j < n) ∧ 1 < g j from ⟨⟨hu.trans_le hr.le,hv⟩,hg⟩)
    have he : prevJump b n (j+1) = j := by
      rw [prevJump,previousAt.eq_2,if_pos ⟨hu.trans_le hr.le,hj,hg⟩]
    obtain ⟨hp,hq⟩ := ih (by omega) (fun i hi hi' => hf i hi (by omega))
    have hh := hp.trans (h.rate_move hj (hf j hr.le (by omega) hg))
    rw [he]
    refine ⟨hh,?_⟩
    intro r hrl
    rcases List.mem_cons.mp hrl with rfl|hrl
    · rw [hh];exact h.rate_dvd (by have := hr.le;omega) hv
    exact hq _ hrl

end Cycle
end ZeroSpacing

