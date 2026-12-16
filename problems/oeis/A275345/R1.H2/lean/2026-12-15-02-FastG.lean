import ExpLimit
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


structure Fast (l : Filter ℕ) (r : ℝ) (f : ℕ → ℝ) (a : ℝ) : Prop where
  lim : Tendsto f l (𝓝 a)
  err : ScLim l r (fun n => f n-a) 0

variable {l : Filter ℕ} {r a b x : ℝ} {f g : ℕ → ℝ}

lemma ScLim.congr (h : ScLim l r f a) (he : ∀ n, f n = g n) : ScLim l r g a := by
  rwa [← funext he]

lemma ScLim.one (h : ScLim l 1 f a) : Tendsto f l (𝓝 a) := by
  simpa [ScLim] using h

lemma Fast.reg (h : Tendsto f l (𝓝 a)) : Fast l 1 f a := by
  refine ⟨h,?_⟩
  simpa [ScLim] using h.sub_const a

lemma Fast.const (l : Filter ℕ) (r a : ℝ) : Fast l r (fun _ => a) a :=
  ⟨tendsto_const_nhds,by simp [ScLim]; exact tendsto_const_nhds⟩

lemma Fast.congr (h : Fast l r f a) (he : ∀ n, f n=g n) : Fast l r g a := by
  rwa [← funext he]

lemma Fast.add (h : Fast l r f a) (k : Fast l r g b) :
    Fast l r (fun n => f n + g n) (a+b) := by
  refine ⟨h.lim.add k.lim,?_⟩
  have ht := h.err.add k.err
  rw [zero_add] at ht
  exact ht.congr fun n => by ring

lemma Fast.mul (h : Fast l r f a) (k : Fast l r g b) :
    Fast l r (fun n => f n * g n) (a*b) := by
  refine ⟨h.lim.mul k.lim,?_⟩
  have ht := (h.err.times k.lim).add (k.err.times (tendsto_const_nhds (x := a)))
  rw [zero_mul,zero_mul,zero_add] at ht
  exact ht.congr fun n => by ring

lemma Fast.neg (h : Fast l r f a) : Fast l r (fun n => -f n) (-a) := by
  simpa using (Fast.const l r (-1)).mul h

lemma Fast.sub (h : Fast l r f a) (k : Fast l r g b) :
    Fast l r (fun n => f n-g n) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma Fast.pow (h : Fast l r f a) (k : ℕ) : Fast l r (fun n => f n^k) (a^k) := by
  induction k with
  | zero => simpa using Fast.const l r 1
  | succ k ih => simp only [pow_succ]; exact ih.mul h

lemma Fast.zero_rate (hl : l ≤ atTop) (hx : 0 ≤ x) (h : x < r) (hu : r ≤ 1) :
    Fast l r (fun n => x^n) 0 := by
  refine ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one hx (h.trans_le hu)).mono_left hl,?_⟩
  have hr := hx.trans_lt h
  simpa only [ScLim,sub_zero,div_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hx hr.le)
      ((div_lt_one hr).mpr h)).mono_left hl

structure Model (p m : ℕ) (l : Filter ℕ) (r v : ℝ) (F : ℕ → ℝ → ℝ) (a b : ℝ) : Prop where
  exp : ∀ x : ℕ → ℝ, ExpSum p m x → ExpSum p m (fun n => F n (x n))
  val : ∀ t, r ≤ t → t ≤ 1 → ∀ x : ℕ → ℝ, Fast l t x v →
    Fast l t (fun n => F n (x n)) a
  sec : ∀ t, r ≤ t → t ≤ 1 → ∀ x y : ℕ → ℝ, Fast l t x v → Fast l t y v →
    ∃ D : ℕ → ℝ, Fast l t D b ∧ ∀ n, F n (x n)-F n (y n) = (x n-y n)*D n

end
end Granvik
