import WindowFinish5
namespace FourSquareRefinement.High
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

open Stepanov
lemma term_le (hf : f.natDegree≤64) (a : Ix r s) :
    (term Q h f a).natDegree≤Q*r+s+64*h := by
  unfold term
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow]
  have hu := calc
    (X^(Q*a.1.val)*f^(a.2.2.val*h)).natDegree
       ≤ (X^(Q*a.1.val) : F[X]).natDegree+(f^(a.2.2.val*h)).natDegree := natDegree_mul_le
    _ ≤ Q*r+1*h*64 := by rw [natDegree_X_pow,natDegree_pow]; gcongr <;> omega
  omega

lemma turn_le (hf : f.natDegree≤64) (k : ℕ) (A : F[X]) :
    (turn f k A).natDegree ≤ A.natDegree+64 := by
  unfold turn
  apply (natDegree_add_le _ _).trans
  apply max_le
  · apply natDegree_mul_le.trans
    have := natDegree_derivative_le A
    omega
  apply natDegree_mul_le.trans
  have he := natDegree_mul_le (p:=C (k:F)) (q:=derivative f)
  rw [natDegree_C] at he
  have := natDegree_derivative_le f
  omega

lemma turn_many (hf : f.natDegree≤64) (k l j : ℕ) :
    ((turn f k)^[l] (X^j)).natDegree≤j+64*l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact (turn_le hf k _).trans (by omega)

lemma row_le (hf : f.natDegree≤64) {l : ℕ} (hl : l<D) (a : Ix r s) :
    (row f h e l a).natDegree < s+r+64*D := by
  apply lt_of_le_of_lt natDegree_mul_le
  have he := natDegree_mul_le (p:=(X:F[X])^a.1.val) (q:=C (e^a.2.2.val))
  rw [natDegree_X_pow,natDegree_C] at he
  have := turn_many hf (a.2.2.val*h) l a.2.1.val
  omega

variable [Fintype F] [CharP F p]

lemma point_count (hc : Fintype.card F=Q) (hz : (Q:F)=0)
    (hQ : 2*h≤Q) (hs : s≤h) (hd : D*(s+r+64*D)<r*s*2)
    (hD : 0<D) (hp : D≤p) {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤64)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^h=e) :
    S.card*D≤Q*r+s+64*h := by
  obtain ⟨c,hcn,hb⟩ := choose_coeff hd (row (X*g) h e) (fun _ hl => row_le hf hl)
  have hn := blend_ne hQ hs hg hcn
  refine (count S hD hn ?_).trans (blend_le (term_le hf))
  intro y hy
  obtain ⟨h₁,h₂⟩ := hx y hy
  apply multiplicity hp hn h₁
  intro l hl
  rw [row_eval hz (by rw [← hc];exact FiniteField.pow_card _) h₂,hb l hl,eval_zero]

lemma params (hr : 1≤r) (hp : 40*r≤p) :
    (2*r-1)*(300*r^2+r+64*(2*r-1))<r*(300*r^2)*2 ∧
    300*r^2≤(p^2-1)/2 := by
  constructor
  · calc
      _ ≤ (2*r-1)*(300*r^2+r+64*(2*r)) := by gcongr;omega
      _ < _ := by rw [Nat.sub_mul];have : 0<r^2 := by positivity
                  have : 0<r^3 := by positivity
                  rw [tsub_lt_iff_right (Nat.mul_le_mul_right _ (show 1≤2*r by omega))]
                  nlinarith
  have : (40*r)^2≤p^2 := by gcongr
  have : 0<r^2 := by positivity
  linarith [show p^2≤2*((p^2-1)/2)+2 by omega]

lemma numeric {m : ℕ} (hp : 80≤p) (hr : r=p/40)
    (hm : m*(2*r-1)≤p^2*r+300*r^2+64*((p^2-1)/2)) :
    2*m≤p^2+9000*p := by
  have hr' : 40*r≤p ∧ p≤80*r ∧ 2≤r := by omega
  have hsq : 1600*r^2≤p^2 := by nlinarith [Nat.pow_le_pow_left hr'.1 2]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*r-1)
  rw [mul_assoc, Nat.mul_sub (p^2+9000*p),mul_one]
  apply Nat.le_sub_of_add_le
  nlinarith [show 2*((p^2-1)/2)≤p^2 by omega,
    Nat.mul_le_mul_left p hr'.2.1]

theorem upper (hc : Fintype.card F=p^2) (hp : 80≤p)
    {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤64)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^((p^2-1)/2)=e) :
    2*S.card≤p^2+9000*p := by
  let r := p/40
  obtain ⟨hd,hs⟩ := params (p:=p) (r:=r) (by unfold r;omega) (by unfold r;omega)
  apply numeric hp (r:=r) rfl
  apply point_count hc _ _ hs hd (by unfold r;omega) (by unfold r;omega) hg hf S hx
  · rw [Nat.cast_pow,CharP.cast_eq_zero F p];norm_num
  omega


end FourSquareRefinement.High
