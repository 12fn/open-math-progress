import CoreBW
namespace BW
noncomputable section
set_option maxHeartbeats 1200000

lemma far {x c : ℝ} {k : ℕ} (hx : 0 < x) (hk : 2 ≤ k) (hc : 0 ≤ c)
    (hck : c ≤ k) (h : 2*x ≤ k) :
    0 ≤ series x c k ∧ series x c k ≤ 2*k*b x k := by
  constructor
  · apply tsum_nonneg
    intro i
    have hi : (k:ℝ) ≤ ↑(i+k) := by simp
    exact mul_nonneg (sub_nonneg.mpr (hck.trans hi)) (bpos hx (by omega)).le
  let f := fun n : ℕ => (↑(n+k) : ℝ)*b x (n+k)
  have hf : Summable f := by simpa [f] using ssum hx hk 0
  have hs := (summable_nat_add_iff 1).mpr hf
  have hh : series x c k ≤ ∑' i, (2*f i - 2*f (i+1)) := by
    apply Summable.tsum_le_tsum _ (ssum hx hk c) ((hf.mul_left 2).sub (hs.mul_left 2))
    intro i
    have hi : 2 ≤ i+k := by omega
    have hp : (2:ℝ) ≤ ↑(i+k) := by exact_mod_cast hi
    have he : 2*x ≤ ↑(i+k) := h.trans (by simp)
    have hb := bpos hx hi
    dsimp only [f]
    rw [show i+1+k=i+k+1 by omega, brec hx hi]
    have hw : 2 * ((↑(i+k):ℝ)+1) * (x*(↑(i+k)-1)/(↑(i+k)+1)^2) ≤ ↑(i+k) := by
      have hn : 0 < (↑(i+k):ℝ)+1 := by linarith
      field_simp
      nlinarith
    push_cast at *
    nlinarith [mul_le_mul_of_nonneg_right hw hb.le, mul_nonneg hc hb.le]
  refine hh.trans (le_of_eq ?_)
  rw [(hf.mul_left 2).tsum_sub (hs.mul_left 2), (hf.mul_left 2).tsum_eq_zero_add]
  simp [f, mul_assoc]

end

structure Box where
  lo : ℕ
  hi : ℕ
  neg : ℕ
  den : ℕ

def box (x l k : ℕ) : ℕ → Box
| 0 => ⟨0,2*k,0,1⟩
| n+1 =>
  let p := box x l (k+1) n
  let t := x*(k-1)
  let d := p.den*(k+1)^2
  ⟨(k+1)*d+t*p.lo,(k+1)*d+t*p.hi,2*l*d+t*p.neg,d⟩

lemma boxed {x l k n : ℕ} (hx : 0 < x) (hl : 2 ≤ l) (hk : 2 ≤ k)
    (h : 2*x ≤ k+n) (hc : 2*l ≤ k+n) :
    let p := box x l k n
    0 < p.den ∧
    ((p.lo:ℝ)-p.neg)*b x k ≤ series x (2*l-1) k * p.den ∧
    series x (2*l-1) k * p.den ≤ ((p.hi:ℝ)-p.neg)*b x k := by
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  have hj : (2:ℝ) ≤ k := by exact_mod_cast hk
  induction n generalizing k with
  | zero =>
    have hc' : (2:ℝ)*l ≤ k := by exact_mod_cast hc
    have hl' : (2:ℝ) ≤ l := by exact_mod_cast hl
    have ht := far hp hk (show 0 ≤ (2:ℝ)*l-1 by linarith)
      (by linarith) (by exact_mod_cast h)
    simpa [box] using ht
  | succ n ih =>
    let p := box x l (k+1) n
    obtain ⟨hd,ha,hb⟩ := ih (k:=k+1) (by omega) (by omega) (by omega) (by push_cast; linarith)
    have hd' : 0 < p.den := hd
    have hw : (0:ℝ) < (k+1)^2 := by positivity
    have eq : b x (k+1)*((k:ℝ)+1)^2 = b x k * (x*(k-1:ℝ)) := by
      rw [brec hp hk, mul_assoc, div_mul_cancel₀ _ hw.ne']
    have ha' := mul_le_mul_of_nonneg_right ha hw.le
    have hb' := mul_le_mul_of_nonneg_right hb hw.le
    rw [mul_assoc _ (b x (k+1)), eq] at ha' hb'
    rw [box, series_step hp hk]
    dsimp only
    refine ⟨Nat.mul_pos hd (by positivity), ?_, ?_⟩ <;>
      push_cast [Nat.cast_sub (show 1 ≤ k by omega)] <;> linarith only [ha',hb']

def left (l : ℕ) := if l < 8 then 2*l else 2*l+1

def test (l : ℕ) : Bool :=
  let x := left l
  let a := box x l l 120
  let b' := box (x+1) l l 120
  let t := if l = 2 then 2 else 0
  decide (x*a.hi < x*a.neg + t*a.den ∧
      (x+1)*b'.neg + t*b'.den < (x+1)*b'.lo)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tested : ∀ i : Fin 26, test (i.val+2) = true := by decide +kernel

lemma bonus_eq {l : ℕ} (x : ℝ) :
    x*bonus x l = (↑(if l = 2 then 2 else 0 : ℕ) : ℝ)*b x l := by
  by_cases h : l=2
  · subst l
    norm_num [bonus,b,Nat.factorial]
    ring
  simp [h, bonus]

lemma small {l : ℕ} (hl : 2 ≤ l) (hs : l < 28) :
    D (left l) l < 0 ∧ 0 < D (↑(left l)+1) l := by
  have ht := tested ⟨l-2,by omega⟩
  simp only [test, Nat.sub_add_cancel hl, decide_eq_true_eq] at ht
  have h : 2*l ≤ left l ∧ left l ≤ 2*l+1 := by unfold left; split <;> omega
  have hp : 0 < left l := by omega
  have hn : (0:ℝ) < left l := by exact_mod_cast hp
  have hnn : (0:ℝ) < ↑(left l+1) := by positivity
  obtain ⟨hd,_,hu⟩ := boxed (n:=120) hp hl hl (by omega) (by omega)
  obtain ⟨he,hv,_⟩ := boxed (n:=120) (show 0 < left l+1 by omega) hl hl (by omega) (by omega)
  have hd' : (0:ℝ) < (box (left l) l l 120).den := by exact_mod_cast hd
  have he' : (0:ℝ) < (box (left l+1) l l 120).den := by exact_mod_cast he
  constructor
  · have hi := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr ht.1) (bpos hn hl)
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul] at hi
    unfold D
    apply sub_neg.mpr
    apply lt_of_mul_lt_mul_right _ hd'.le
    apply lt_of_mul_lt_mul_left _ hn.le
    linarith only [hi, mul_le_mul_of_nonneg_left hu hn.le,
      congrArg (fun z => z * (↑(box (left l) l l 120).den:ℝ)) (bonus_eq (l:=l) ↑(left l))]
  · rw [← Nat.cast_one (R:=ℝ), ← Nat.cast_add]
    have hi := mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℝ) |>.mpr ht.2) (bpos hnn hl)
    rw [Nat.cast_add, Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hi
    unfold D
    apply sub_pos.mpr
    apply lt_of_mul_lt_mul_right _ he'.le
    apply lt_of_mul_lt_mul_left _ hnn.le
    linarith only [hi, mul_le_mul_of_nonneg_left hv hnn.le,
      congrArg (fun z => z * (↑(box (left l+1) l l 120).den:ℝ)) (bonus_eq (l:=l) ↑(left l+1))]
