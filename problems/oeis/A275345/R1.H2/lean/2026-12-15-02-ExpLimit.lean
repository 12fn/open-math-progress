import ExpG
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


variable {l : Filter ℕ} {p m : ℕ} {r a b x : ℝ} {f g : ℕ → ℝ}

def ScLim (l : Filter ℕ) (r : ℝ) (f : ℕ → ℝ) (a : ℝ) :=
  Tendsto (fun n => f n / r^n) l (𝓝 a)

lemma ScLim.add (h : ScLim l r f a) (k : ScLim l r g b) :
    ScLim l r (fun n => f n + g n) (a+b) := by
  unfold ScLim at *
  simpa only [add_div] using h.add k

lemma ScLim.sub (h : ScLim l r f a) (k : ScLim l r g b) :
    ScLim l r (fun n => f n - g n) (a-b) := by
  unfold ScLim at *
  simpa only [sub_div] using h.sub k

lemma ScLim.times (h : ScLim l r f a) (k : Tendsto g l (𝓝 b)) :
    ScLim l r (fun n => f n*g n) (a*b) := by
  unfold ScLim at *
  simpa only [div_mul_eq_mul_div] using h.mul k

lemma ScLim.product {s : ℝ} (h : ScLim l r f a) (k : ScLim l s g b) :
    ScLim l (r*s) (fun n => f n*g n) (a*b) := by
  unfold ScLim at *
  simpa only [mul_pow,div_mul_div_comm] using h.mul k

lemma ScLim.weaken (h : ScLim l r f a) (hl : l ≤ atTop) (hr : 0 < r) (hb : r < b) :
    ScLim l b f 0 := by
  have hp : 0 < b := hr.trans hb
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr.le hp.le)
    ((div_lt_one hp).mpr hb)).mono_left hl
  unfold ScLim at *
  have he := h.mul hh
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  rw [div_pow]
  field_simp

lemma ScLim.zero_mono (h : ScLim l r f 0) (hl : l ≤ atTop) (hr : 0 < r) (hb : r ≤ b) :
    ScLim l b f 0 := by
  rcases hb.eq_or_lt with rfl|hh
  · exact h
  exact h.weaken hl hr hh

lemma ScLim.small [l.NeBot] (hl : l ≤ atTop) (h : ScLim l r f a)
    (hr : 0 < r) (he : ExpSum p m f) (hx : ¬ Clean p m r) : a = 0 := by
  obtain ⟨S,c,hs,hf⟩ := he
  have line {y : ℝ} (hy : 0 < y) (hm : ∀ i ∈ S, c i ≠ 0 → i ≤ y) :
      ScLim l y f (if y ∈ S then c y else 0) := by
    have hu : Tendsto (fun n : ℕ => ∑ i ∈ S, c i*i^n/y^n) l
        (𝓝 (∑ i ∈ S, if y=i then c i else 0)) := by
      refine tendsto_finsetSum S (f := fun i n => c i*i^n/y^n) fun i hi => ?_
      by_cases hz : c i = 0
      · simp [hz]
      by_cases he : y=i
      · subst i
        simp only [if_true,mul_div_assoc,div_self (pow_ne_zero _ hy.ne'),mul_one]
        exact tendsto_const_nhds
      have hi' := lt_of_le_of_ne (hm i hi hz) (Ne.symm he)
      have hd := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (hs i hi).1.le hy.le) ((div_lt_one hy).mpr hi')).mono_left hl
      simpa only [if_neg he,div_pow,mul_zero,mul_div_assoc] using
        (tendsto_const_nhds (x := c i)).mul hd
    rw [Finset.sum_ite_eq] at hu
    simpa only [ScLim,hf,Finset.sum_div] using hu
  by_cases ht : ∀ i ∈ S, c i ≠ 0 → i ≤ r
  · have hi : r ∉ S := fun hi => hx (hs _ hi)
    have hh := line hr ht
    rw [if_neg hi] at hh
    exact tendsto_nhds_unique h hh
  push Not at ht
  obtain ⟨i,hi,hc,hgt⟩ := ht
  let T := S.filter (fun j => c j ≠ 0)
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image id ⟨i,Finset.mem_filter.mpr ⟨hi,hc⟩⟩
  obtain ⟨hys,hc'⟩ := Finset.mem_filter.mp hy
  have hh : r < y := hgt.trans_le (hmax i (Finset.mem_filter.mpr ⟨hi,hc⟩))
  have hk := line (hr.trans hh) (fun j hj hj' => hmax _ (Finset.mem_filter.mpr ⟨hj,hj'⟩))
  rw [if_pos hys] at hk
  exact (hc' (tendsto_nhds_unique hk (h.weaken hl hr hh))).elim

end
end Granvik
