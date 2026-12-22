import Moments
noncomputable section
namespace Walk
open Finset
variable {n : ℕ}

theorem toggle (hn : 7 ≤ n) (i : Fin n) :
    ∃ w : Cube n, syn hn w = 0 ∧ w i = 1 := by
  obtain ⟨a,ha⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [nonzeroSize]; have := large hn; omega : 1 < Fintype.card (NZ n)) (col hn i)
  have ha' : a.val ≠ (col hn i).val := fun h => ha (Subtype.ext h)
  have hb : (col hn i).val + a.val ≠ 0 := by
    intro h
    exact ha' (add_left_cancel (h.trans (twice (col hn i).val).symm))
  obtain ⟨j,hj⟩ := covers hn _ a.property
  obtain ⟨l,hl⟩ := covers hn _ hb
  have hji : i ≠ j := by rintro rfl; exact ha' hj.symm
  have hli : i ≠ l := by
    rintro rfl
    exact a.property (add_left_cancel (hl.symm.trans (add_zero _).symm))
  refine ⟨unitAt i + unitAt j + unitAt l,?_,?_⟩
  · simp only [syn_add,syn_unit,hj,hl,twice]
  · simp [unitAt,hji,hli]

def raw (hn : 7 ≤ n) (s : Seed n) (x : Cube n) :=
  2 * hit hn (x+s.1) + bit (x s.2.1) s.2.2

theorem raw_flip (hn : 7 ≤ n) (s : Seed n) {w : Cube n}
    (hw : syn hn w = 0) (hi : w s.2.1 = 1) (x : Cube n) :
    raw hn s (x+w) = raw hn (s.1,s.2.1,!s.2.2) x := by
  have h (a : ZMod 2) (b : Bool) : bit (a+1) b = bit a (!b) := by
    have ht : a+1 = 0 ↔ a ≠ 0 := (by decide : ∀ c : ZMod 2, c+1 = 0 ↔ c ≠ 0) a
    cases b <;> simp [bit,ht]
  unfold raw hit
  rw [add_right_comm x w, syn_add hn (x+s.1), hw, add_zero, Pi.add_apply,hi,h]

theorem raw_pair (hn : 7 ≤ n) (s : Seed n) (j : Fin n) :
    av (fun x => raw hn s x * raw hn s (x+unitAt j)) =
    2*p n + (if j = s.2.1 then 0 else 1/2) := by
  obtain ⟨w,hw,hi⟩ := toggle hn s.2.1
  let f := fun x => raw hn s x * raw hn s (x+unitAt j)
  have e (x : Cube n) :
      f x + f (x+w) =
        2 * (hit hn (x+s.1) + hit hn (x+(unitAt j+s.1)) +
          (if j = s.2.1 then 0 else 1/2)) := by
    unfold f
    rw [add_right_comm x w (unitAt j),raw_flip hn s hw hi,raw_flip hn s hw hi]
    let g := fun b => raw hn (s.1,s.2.1,b) x * raw hn (s.1,s.2.1,b) (x+unitAt j)
    have pair := coin_pair (x s.2.1) ((x+unitAt j) s.2.1)
      (2*hit hn (x+s.1)) (2*hit hn (x+unitAt j+s.1))
    have he : (if x s.2.1 = (x+unitAt j) s.2.1 then (1:ℝ)/2 else 0) =
        (if j = s.2.1 then 0 else 1/2) := by
      by_cases h : j = s.2.1 <;> simp [unitAt,h, Ne.symm]
    have zero : hit hn (x+s.1) * hit hn (x+unitAt j+s.1) = 0 := by
      unfold hit
      rw [nextSyn hn s x j]
      by_cases h : syn hn (x+s.1) = 0 <;> simp [h,(col hn j).property]
    rw [he] at pair
    change av g = _ at pair
    have gb : av g = (g s.2.2 + g (!s.2.2))/2 := by
      cases s.2.2 <;> simp [av,add_comm]
    rw [gb] at pair
    rw [← add_assoc x (unitAt j) s.1]
    change g s.2.2 + g (!s.2.2) = _
    linarith
  have hh := congrArg av (funext e)
  rw [av_add,shift w f,av_mul,av_add,av_const,av_add,shift,shift,density] at hh
  change av f = _
  linarith

def edgeProduct (f : Cube n → ℝ) :=
  av (fun j => av (fun x => f x * f (x+unitAt j)))

theorem raw_edge (hn : 7 ≤ n) (s : Seed n) :
    edgeProduct (raw hn s) = 2*p n + agreement n := by
  have : NeZero n := ⟨by omega⟩
  unfold edgeProduct
  simp_rw [raw_pair hn s, av_add,av_const]
  congr 1
  have eq (i : Fin n) : (if i = s.2.1 then (0:ℝ) else 1/2) =
      1/2 + (-1/2) * (if i = s.2.1 then 1 else 0) := by
    split <;> norm_num
  simp_rw [eq,av_add,av_const,av_mul]
  simp [av,agreement]
  ring

theorem bit_mean (i : Fin n) (b : Bool) : av (fun x : Cube n => bit (x i) b) = 1/2 := by
  let g := fun x : Cube n => bit (x i) b
  have h (x : Cube n) : g x + g (x+unitAt i) = 1 := by
    have ht : x i+1 = 0 ↔ x i ≠ 0 := (by decide : ∀ c : ZMod 2, c+1 = 0 ↔ c ≠ 0) _
    by_cases hx : x i = 0 <;> cases b <;> simp [g,unitAt,bit,ht,hx]
  have hh := congrArg av (funext h)
  rw [av_add,shift,av_const] at hh
  change av g = _
  linarith
theorem spatial_mean (hn : 7 ≤ n) (s : Seed n) :
    av (field hn s) = av (base hn) + 1/2 := by
  unfold field
  rw [av_add,shift,bit_mean]

theorem spatial (hn : 7 ≤ n) (s : Seed n) :
    av (field hn s) ^ 2 < edgeProduct (field hn s) := by
  have lo (x : Cube n) : 0 ≤ raw hn s x := by
    unfold raw hit
    rcases bit_cases (x s.2.1) s.2.2 with h|h <;> split <;> linarith
  have le (x : Cube n) : raw hn s x ≤ field hn s x := by
    unfold raw field base
    linarith [(off_bounds (x+s.1)).1]
  have he : edgeProduct (raw hn s) ≤ edgeProduct (field hn s) :=
    av_mono (fun _ => av_mono (fun _ => mul_le_mul (le _) (le _) (lo _) (nonneg _ _ _)))
  apply lt_of_lt_of_le _ he
  rw [raw_edge,spatial_mean]
  have hl : (1:ℝ)/n ≤ 1/7 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  obtain ⟨h1,h2⟩ := base_bound hn
  have ub : av (base hn) ≤ 2*p n + 1/100 := by
    unfold base
    rw [av_add,av_mul,density]
    have h : av (offset (n:=n)) ≤ 1/100 := by
      rw [← av_const (α:=Cube n) (1/100)]
      exact av_mono (fun x => (off_bounds x).2.le)
    linarith
  unfold agreement
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ 26/100 + av (base hn) by linarith)]
end Walk
