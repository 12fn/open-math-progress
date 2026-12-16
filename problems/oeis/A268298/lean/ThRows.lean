import ThMate
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma th_no_rows {p m : ℕ} {k : ℕ → ℕ} (r : (i : ℕ) → TmRow (k i) m)
    (hp : p.Prime) (hd : ∀ i, p∣(r i).M)
    (hq : Tendsto (fun i => (r i).Q) atTop atTop)
    (a : Fin m → ℝ) (ha : a ∈ Set.Icc 0 1)
    (hr : ∀ j, TmLim (fun i => (r i).Q) (fun i => (r i).x j) (a j)) : False := by
  refine th_prime (ι:=Fin m) (p:=p)
    { q := fun i => (r i).Q
      P := fun i => 3^(k i+1)*(r i).M
      x := fun j i => (r i).x j
      y := fun j i => (r i).y j
      W := fun j i => (r i).W j
      a := a
      top := hq
      pos := fun i => tm_row_pos _
      big := fun i => by rw [sq];exact Nat.sqrt_le _
      small := ?_
      size := tm_root_limit (fun _ => rfl) hq
      lower := fun j i => lt_min (tm_row_props (r i) j).1 (tm_row_props (r i) j).2.1
      xy := fun _ _ => min_le_max
      factor := fun j i => tm_row_factor _ _
      inj := fun i => tm_row_inj _
      coef := fun j i => tmG_exact (tm_row_props (r i) j).1 (tm_row_props (r i) j).2.1
      bound := fun j i => tmG_bound (tm_row_props (r i) j).1 (tm_row_props (r i) j).2.1
      rate := hr
      range_a := fun j => ⟨ha.1 j,ha.2 j⟩
      total := Or.inl ⟨fun i => tm_row_sum _,th_low hp hd hq hr⟩
      } hp.one_lt (fun j hj => th_mate (j:=j) hp hd hq hr hj)
  intro i
  have h1 := tm_row_pos (r i)
  have h2 : 3^(k i+1)*(r i).M < ((r i).Q+1)*((r i).Q+1) := Nat.lt_succ_sqrt _
  nlinarith

lemma th_no_seq {p m : ℕ} {k : ℕ → ℕ} (r : (i : ℕ) → TmRow (k i) m)
    (hp : p.Prime) (hd : ∀ i, p∣(r i).M)
    (hq : Tendsto (fun i => (r i).Q) atTop atTop) : False := by
  let f := fun (i : ℕ) (j : Fin m) => ((r i).x j:ℝ)/(r i).Q
  have hx : ∀ i, f i∈Set.Icc (0:Fin m → ℝ) 1 := by
    intro i
    have h := tm_row_pos (r i)
    constructor
    · intro j;change 0≤((r i).x j:ℝ)/(r i).Q;positivity
    intro j
    change ((r i).x j:ℝ)/(r i).Q≤1
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast tm_row_q (r i) j
  obtain ⟨a,ha,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq hx
  exact th_no_rows (k:=k ∘ φ) (fun i => r (φ i)) hp (fun i => hd (φ i)) (hq.comp hφ.tendsto_atTop) a ha (tendsto_pi_nhds.mp h)
