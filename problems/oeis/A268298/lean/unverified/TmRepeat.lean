import TmLim
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tm_repeat {ι : Type} [Fintype ι] (a : ι → ℝ)
    {P : (ι → ℝ) → Prop} (hP : ∀ᶠ x in 𝓝 (0:ι → ℝ), P x) :
    ∃ (k : ℕ) (m : ι → ℤ), 0<k ∧ P (fun j => (k:ℝ)*a j-m j) := by
  let f := fun (n : ℕ) (j : ι) => Int.fract (n*a j)
  have hh : ∀ n, f n ∈ Set.Icc (0:ι → ℝ) 1 := fun n =>
    ⟨fun j => Int.fract_nonneg _,fun j => (Int.fract_lt_one _).le⟩
  obtain ⟨b,_,φ,hφ,hb⟩ := isCompact_Icc.tendsto_subseq hh
  have h1 := (hb.comp (tendsto_add_atTop_nat 1)).sub hb
  rw [sub_self] at h1
  obtain ⟨n,hn⟩ := (h1.eventually hP).exists
  have hx := hφ (show n<n+1 by omega)
  refine ⟨φ (n+1)-φ n,fun j => ⌊φ (n+1)*a j⌋-⌊φ n*a j⌋,by omega,?_⟩
  convert! hn using 1
  funext j
  simp only [Function.comp_apply,Pi.sub_apply,f,Int.fract,Nat.cast_sub hx.le,Int.cast_sub]
  ring

def tmCarry (d e : ℝ) : Prop :=
  ∃ i j : ℤ, i<e ∧ e< i+1 ∧ j<d ∧ d< j+1 ∧ e-i<d-j

lemma tm_carry_open {α : Type} {l : Filter α} {d e : α → ℝ} {a b : ℝ}
    (hd : Tendsto d l (𝓝 a)) (he : Tendsto e l (𝓝 b))
    (h : tmCarry a b) : ∀ᶠ x in l, tmCarry (d x) (e x) := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  filter_upwards [he.eventually (lt_mem_nhds h1),he.eventually (gt_mem_nhds h2),
    hd.eventually (lt_mem_nhds h3),hd.eventually (gt_mem_nhds h4),
    (he.sub_const (i:ℝ)).eventually_lt (hd.sub_const (j:ℝ)) h5] with x h1 h2 h3 h4 h5
  exact ⟨i,j,h1,h2,h3,h4,h5⟩

lemma tm_carry_shift {d e : ℝ} (h : tmCarry d e) (m n : ℤ) :
    tmCarry (d+m) (e+n) := by
  obtain ⟨i,j,h1,h2,h3,h4,h5⟩ := h
  refine ⟨i+n,j+m,?_⟩
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

lemma tm_shift {ι : Type} [Fintype ι] (S : Finset ι) (a b : ι → ℝ)
    {h : ℝ} (hh : -1<h) (h0 : ∀ j ∈ S, tmCarry (a j*h) (b j*h)) :
    ∃ u : ℝ, 0<u ∧ ∀ j ∈ S, tmCarry (a j*u) (b j*u) := by
  let v : ι × Bool → ℝ := fun z => if z.2 then b z.1 else a z.1
  have he : ∀ᶠ x in 𝓝 (0:ι × Bool → ℝ), ∀ j ∈ S,
      tmCarry (x (j,false)+a j*h) (x (j,true)+b j*h) := by
    rw [eventually_all_finset]
    intro j hj
    have h1 := (continuous_apply (j,false) : Continuous (fun x : ι × Bool → ℝ => x (j,false))).tendsto 0
    have h2 := (continuous_apply (j,true) : Continuous (fun x : ι × Bool → ℝ => x (j,true))).tendsto 0
    simp only [Pi.zero_apply] at h1 h2
    have h3 := h1.add_const (a j*h)
    have h4 := h2.add_const (b j*h)
    rw [zero_add] at h3 h4
    exact tm_carry_open h3 h4 (h0 j hj)
  obtain ⟨k,m,hk,hk'⟩ := tm_repeat v he
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast (show 1≤k by omega)
  refine ⟨k+h,?_,?_⟩
  · linarith
  intro j hj
  have ht := tm_carry_shift (hk' j hj) (m (j,false)) (m (j,true))
  simp only [v,Bool.false_eq_true,if_false,if_true] at ht
  convert! ht using 1 <;> ring
