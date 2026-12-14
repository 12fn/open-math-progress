import TwMate
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tw_no_rows {p m : ℕ} (w : ℕ → TwRow p m) (hp : 1<p)
    (hc : Tendsto (fun i => (w i).c) atTop atTop)
    (hq : Tendsto (fun i => (w i).r.Q) atTop atTop)
    (a : Fin m → ℝ) (ha : a ∈ Set.Icc 0 1)
    (hr : ∀ j, TmLim (fun i => (w i).r.Q) (fun i => (w i).r.x ((w i).e j)) (a j)) : False := by
  refine th_prime (ι:=Fin m) (p:=p)
    { q := fun i => (w i).r.Q
      P := fun i => 3^((w i).k+1)*(w i).r.M
      x := fun j i => (w i).r.x ((w i).e j)
      y := fun j i => (w i).r.y ((w i).e j)
      W := fun j i => (w i).r.W ((w i).e j)
      a := a
      top := hq
      pos := fun i => tm_row_pos _
      big := fun i => by rw [sq];exact Nat.sqrt_le _
      small := ?_
      size := tm_root_limit (fun _ => rfl) hq
      lower := fun j i => lt_min (tm_row_props (w i).r ((w i).e j)).1 (tm_row_props (w i).r ((w i).e j)).2.1
      xy := fun _ _ => min_le_max
      factor := fun j i => tm_row_factor _ _
      inj := fun i => (tm_row_inj (w i).r).comp (w i).e.injective
      coef := fun j i => tmG_exact (tm_row_props (w i).r ((w i).e j)).1 (tm_row_props (w i).r ((w i).e j)).2.1
      bound := fun j i => tmG_bound (tm_row_props (w i).r ((w i).e j)).1 (tm_row_props (w i).r ((w i).e j)).2.1
      rate := hr
      range_a := fun j => ⟨ha.1 j,ha.2 j⟩
      total := Or.inr ⟨tw_thin w hq hc,tw_zero w a hr⟩
      } hp (fun j hj => tw_mate (j:=j) w hp hc hq hr hj)
  intro i
  have h1 := tm_row_pos (w i).r
  have h2 : 3^((w i).k+1)*(w i).r.M < ((w i).r.Q+1)*((w i).r.Q+1) := Nat.lt_succ_sqrt _
  nlinarith

lemma tw_no_seq {p m : ℕ} (w : ℕ → TwRow p m) (hp : 1<p)
    (hc : Tendsto (fun i => (w i).c) atTop atTop)
    (hq : Tendsto (fun i => (w i).r.Q) atTop atTop) : False := by
  let f := fun (i : ℕ) (j : Fin m) => ((w i).r.x ((w i).e j):ℝ)/(w i).r.Q
  have hx : ∀ i, f i∈Set.Icc (0:Fin m → ℝ) 1 := by
    intro i
    have h := tm_row_pos (w i).r
    constructor
    · intro j;change 0≤((w i).r.x ((w i).e j):ℝ)/(w i).r.Q;positivity
    intro j
    change ((w i).r.x ((w i).e j):ℝ)/(w i).r.Q≤1
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast tm_row_q (w i).r ((w i).e j)
  obtain ⟨a,ha,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq hx
  exact tw_no_rows (w ∘ φ) hp (hc.comp hφ.tendsto_atTop) (hq.comp hφ.tendsto_atTop) a ha (tendsto_pi_nhds.mp h)
