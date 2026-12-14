import TzRow
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

lemma tz_witness {d k n p : ℕ} (r : TmRow k n) (hd : 1<d) (hp : 18*d<p)
    (hm : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M) (j : Fin n) (hj : p≤18*r.x j) :
    ∃ l, p≤100*d*tzM (r.x l) (r.y l) := by
  obtain ⟨hx,hy,_⟩ := tz_mag r j
  have aux (l : Fin n) (h : r.x j≤d*r.x l) (hu : 5*r.x l≤4*r.y l) :
      p≤100*d*tzM (r.x l) (r.y l) := by
    have h1 := (tz_mag r l).1
    have h2 : r.x l≤4*tzM (r.x l) (r.y l) := by unfold tzM;omega
    nlinarith [Nat.mul_le_mul_left d h2]
  by_cases h : 5*r.x j≤4*r.y j
  · exact ⟨j,aux _ (Nat.le_mul_of_pos_left _ (by omega)) h⟩
  obtain ⟨l,h1,h2⟩ := tw_move_all r hm j (by omega)
  have h3 : 2*r.x l≤r.y j := (Nat.mul_le_mul_right _ hd).trans h2
  have h4 : r.x l<r.x j := by omega
  have h5 : r.y j≤r.y l := by
    have hh := (tm_row_factor r j).symm.trans (tm_row_factor r l)
    have h0 := (tz_mag r l).1
    nlinarith
  exact ⟨l,aux l h1 (by omega)⟩

lemma tz_max {d k n p U L : ℕ} (r : TmRow k n) (hd : 1<d) (hp : 18*d<p)
    (hm : 3^(k+1)=d ∨ d.Prime ∧ d∣r.M) (he : r.M=L*p) (hu : U=3^(k+1)*L)
    (hp' : p≤18*U) (i : Fin n) (hi : ∀ j, |r.W j|≤|r.W i|) :
    (2:ℤ)^p ≤ |r.W i|^(100*d) := by
  obtain ⟨j,hj⟩ := th_row_index (g:=L) r (by omega : 1<p) ((mul_comm _ _).trans he.symm)
  rw [←hu] at hj
  obtain ⟨l,hl⟩ := tz_witness r hd hp hm j (by omega)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) hl).trans (by
    rw [mul_comm (100*d),pow_mul];exact pow_le_pow_left₀ (by positivity)
      ((tz_large r l).trans (hi l)) _)
