import Applied7
namespace A262954.Wide
open Finset Sift Bilinear LowFreq MainWeight DivSum
open SplitSieve (point)
open scoped Classical
open Majority
open Wave (e e_add e_norm)
open Spectrum (bits)
noncomputable section
variable {c n M R T U d a i b L H A X W q V k j m s h p r e Y Z : ℕ} {u v t z ε : ℝ}
variable {l h' : ℝ}

def partialSum (f : ℕ → ℝ) (X : ℕ) := ∑ i ∈ Ioc 0 X, f i

def within (f : ℕ → ℝ) (Y X : ℕ) (l u : ℝ) :=
  ∀ i, Y≤ i → i≤X → l≤partialSum f i ∧ partialSum f i≤u

theorem pref_center (f w : ℕ → ℝ) (u : ℝ) (hx : 0<X) :
    BoxSum.block (fun i => w i * (f i - if i=1 then u else 0)) 0 X =
      partialSum (fun i => w i*f i) X - w 1*u := by
  unfold BoxSum.block partialSum
  simp only [mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  rw [sum_ite_eq',if_pos (mem_Ioc.mpr ⟨Nat.one_pos,hx⟩)]

theorem weighted_within (hy : 0<Y) (hx : Y≤X) {f w : ℕ → ℝ} (h : within f Y X l u)
    (hf : ∀ i, 0< i → i≤Y → w i = w Y) (hw : ∀ i, 0≤w i) (ha : Antitone w) :
    w 1*l ≤ partialSum (fun i => w i*f i) X ∧ partialSum (fun i => w i*f i) X ≤ w 1*u := by
  let z := (l+u)/2
  have hb (i) (hi : Y≤ i) (ht : i≤X) :
      |BoxSum.block (fun i => f i - if i=1 then z else 0) 0 i| ≤ (u-l)/2 := by
    have he := pref_center f (fun _ => 1) z (hy.trans_le hi)
    simp only [one_mul] at he
    rw [he,abs_le]
    unfold z
    constructor <;> linarith only [h i hi ht]
  have hh := BoxSum.flat_abel hy hx hf hb (fun i _ _ => hw i) (fun i _ _ => ha (Nat.le_succ i))
  rw [pref_center _ _ _ (hy.trans_le hx),← hf 1 (by decide) hy,abs_le] at hh
  unfold z at hh
  constructor <;> linarith only [hh]

def reducedCoeff (c n d : ℕ) := if d%2=1 ∧ ¬7∣d then coeff c n d else 0

theorem as_partialSum (c n X : ℕ) (w : ℕ → ℝ) :
    primeSum c n X w = partialSum (fun d => w d * reducedCoeff c n d) X := by
  have he : (Ioc 0 X).filter (fun d => d%2=1 ∧ ¬7∣d) = reducedSet X := by
    ext d;rw [mem_filter,mem_Ioc,reduced_mem];tauto
  unfold partialSum reducedCoeff primeSum
  simp only [mul_ite,mul_zero,← sum_filter,he]
  exact sum_congr rfl fun d _ => mul_comm ..

theorem trim_partialSum (hx : Y≤X) (f : ℕ → ℝ) (hs : ∀ i, Y< i → f i=0) :
    partialSum f X = partialSum f Y := by
  symm
  apply sum_subset (Ioc_subset_Ioc le_rfl hx)
  intro i hi hh
  apply hs i
  rw [mem_Ioc] at hi hh;omega

end
end A262954.Wide
