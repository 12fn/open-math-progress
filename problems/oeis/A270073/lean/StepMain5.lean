import StepRow5
namespace FourSquareRefinement.Stepanov
open Polynomial Finset
variable {F : Type*} [Field F] {p Q h r s D : ℕ} {f P : F[X]} {x e : F}

variable [Fintype F] [CharP F p]

lemma point_count (hc : Fintype.card F=Q) (hz : (Q:F)=0)
    (hQ : 2*h≤Q) (hs : s≤h) (hd : D*(s+r+4*D)<r*s*2)
    (hD : 0<D) (hp : D≤p) {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤4)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^h=e) :
    S.card*D≤Q*r+s+4*h := by
  obtain ⟨c,hcn,hb⟩ := choose_coeff hd (row (X*g) h e) (fun _ hl => row_le hf hl)
  have hn := blend_ne hQ hs hg hcn
  refine (count S hD hn ?_).trans (blend_le (term_le hf))
  intro y hy
  obtain ⟨h₁,h₂⟩ := hx y hy
  apply multiplicity hp hn h₁
  intro l hl
  rw [row_eval hz (by rw [← hc];exact FiniteField.pow_card _) h₂,hb l hl,eval_zero]

lemma params (hr : 1≤r) (hp : 10*r≤p) :
    (2*r-1)*(24*r^2+r+4*(2*r-1))<r*(24*r^2)*2 ∧
    24*r^2≤(p^2-1)/2 := by
  constructor
  · calc
      _ ≤ (2*r-1)*(24*r^2+r+4*(2*r)) := by gcongr;omega
      _ < _ := by rw [Nat.sub_mul];have : 0<r^2 := by positivity
                  have : 0<r^3 := by positivity
                  rw [tsub_lt_iff_right (Nat.mul_le_mul_right _ (show 1≤2*r by omega))]
                  nlinarith
  have : (10*r)^2≤p^2 := by gcongr
  have : 0<r^2 := by positivity
  linarith [show p^2≤2*((p^2-1)/2)+2 by omega]

lemma numeric {m : ℕ} (hp : 20≤p) (hr : r=p/10)
    (hm : m*(2*r-1)≤p^2*r+24*r^2+4*((p^2-1)/2)) :
    2*m≤p^2+200*p := by
  have hr' : 10*r≤p ∧ p≤20*r ∧ 2≤r := by omega
  have hsq : 100*r^2≤p^2 := by nlinarith [Nat.pow_le_pow_left hr'.1 2]
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*r-1)
  rw [mul_assoc, Nat.mul_sub (p^2+200*p),mul_one]
  apply Nat.le_sub_of_add_le
  nlinarith [show 2*((p^2-1)/2)≤p^2 by omega,
    Nat.mul_le_mul_left p hr'.2.1]

theorem upper (hc : Fintype.card F=p^2) (hp : 20≤p)
    {g : F[X]} (hg : g.eval 0≠0) (hf : (X*g).natDegree≤4)
    (S : Finset F) (hx : ∀ x∈S, (X*g).eval x≠0 ∧ ((X*g).eval x)^((p^2-1)/2)=e) :
    2*S.card≤p^2+200*p := by
  let r := p/10
  obtain ⟨hd,hs⟩ := params (p:=p) (r:=r) (by unfold r;omega) (by unfold r;omega)
  apply numeric hp (r:=r) rfl
  apply point_count hc _ _ hs hd (by unfold r;omega) (by unfold r;omega) hg hf S hx
  · rw [Nat.cast_pow,CharP.cast_eq_zero F p];norm_num
  omega

end FourSquareRefinement.Stepanov
