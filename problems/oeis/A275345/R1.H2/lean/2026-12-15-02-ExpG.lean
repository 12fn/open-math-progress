import LogMass
namespace Granvik
open Polynomial OMA.S_oeis_a275345
noncomputable section

open Filter Topology


def Clean (p m : ℕ) (x : ℝ) := 0 < x ∧
  ∃ a b : ℕ, ¬ p ∣ a ∧ ¬ p ∣ b ∧ x^m * b = a

def ExpSum (p m : ℕ) (f : ℕ → ℝ) := ∃ (S : Finset ℝ) (c : ℝ → ℝ),
  (∀ x ∈ S, Clean p m x) ∧ ∀ n, f n = ∑ x ∈ S, c x * x^n

variable {p m : ℕ} [Fact p.Prime] {x y : ℝ} {f g : ℕ → ℝ}

lemma Clean.mul (h : Clean p m x) (k : Clean p m y) : Clean p m (x*y) := by
  obtain ⟨hx,a,b,ha,hb,he⟩ := h
  obtain ⟨hy,c,d,hc,hd,hf⟩ := k
  refine ⟨mul_pos hx hy,a*c,b*d,mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨ha,hc⟩),
    mt (Fact.out : p.Prime).dvd_mul.mp (not_or.mpr ⟨hb,hd⟩),?_⟩
  rw [mul_pow,Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm,he,hf]

lemma ExpSum.single (h : Clean p m x) (a : ℝ) : ExpSum p m (fun n => a*x^n) :=
  ⟨{x},fun _ => a,by simpa,by simp⟩

lemma ExpSum.const (p m : ℕ) [Fact p.Prime] (a : ℝ) : ExpSum p m (fun _ => a) := by
  have h := (Fact.out : p.Prime).not_dvd_one
  simpa using ExpSum.single (m := m) (x := 1) ⟨one_pos,1,1,h,h,by simp⟩ a

lemma ExpSum.add (h : ExpSum p m f) (k : ExpSum p m g) :
    ExpSum p m (fun n => f n+g n) := by
  obtain ⟨S,c,hs,he⟩ := h
  obtain ⟨T,d,ht,hf⟩ := k
  refine ⟨S ∪ T,fun x => (if x ∈ S then c x else 0)+(if x ∈ T then d x else 0),?_,?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (hs x) (ht x)
  intro n
  simp only [he,hf,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,← Finset.sum_filter]
  congr 1
  · congr 1; ext; simp
  · congr 1; ext; simp

lemma ExpSum.sum {ι : Type} (S : Finset ι) {f : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, ExpSum p m (f i)) :
    ExpSum p m (fun n => ∑ i ∈ S, f i n) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ExpSum.const p m 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma ExpSum.mul (h : ExpSum p m f) (k : ExpSum p m g) :
    ExpSum p m (fun n => f n*g n) := by
  obtain ⟨S,c,hs,he⟩ := h
  obtain ⟨T,d,ht,hf⟩ := k
  simp only [he,hf,Finset.sum_mul,Finset.mul_sum]
  refine ExpSum.sum (p := p) (m := m) T (f := fun j n => ∑ i ∈ S, c i*i^n*(d j*j^n)) fun j hj => ?_
  refine ExpSum.sum (p := p) (m := m) S (f := fun i n => c i*i^n*(d j*j^n)) fun i hi => ?_
  simp only [mul_mul_mul_comm (c i) _ (d j),← mul_pow]
  exact ExpSum.single ((hs i hi).mul (ht j hj)) _

lemma ExpSum.sub (h : ExpSum p m f) (k : ExpSum p m g) :
    ExpSum p m (fun n => f n-g n) := by
  simpa [sub_eq_add_neg] using h.add ((ExpSum.const p m (-1)).mul k)

lemma ExpSum.pow (h : ExpSum p m f) (d : ℕ) :
    ExpSum p m (fun n => f n^d) := by
  induction d with
  | zero => simp only [pow_zero];exact ExpSum.const _ _ _
  | succ d ih => simp only [pow_succ];exact ih.mul h

end
end Granvik
