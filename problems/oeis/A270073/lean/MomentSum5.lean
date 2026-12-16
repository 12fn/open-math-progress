import MomentBase5
namespace FourSquareRefinement.Moment
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} {f : F[X]} {x a b c d : F}

variable [CharP F p]

lemma chi_power (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (hx : χ x=1) : x≠0 ∧ x^((p^2-1)/2)=1 := by
  have h₂ : ringChar F≠2 := by rw [ringChar.eq F p];omega
  have h : quadraticChar F x=1 := by unfold χ at hx;exact_mod_cast hx
  have he := quadraticChar_eq_pow_of_char_ne_two' h₂ x
  have hs : p^2%2=1 := by rw [sq,Nat.mul_mod,ho]
  rw [hc,h,Int.cast_one,show p^2/2=(p^2-1)/2 by omega] at he
  exact ⟨fun hz => by rw [hz,chi_zero] at hx;norm_num at hx, he.symm⟩

theorem complete_sum (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    {g : F[X]} (hg : g.eval 0≠0) (hd : (X*g).natDegree≤4) :
    (∑ x : F, χ ((X*g).eval x))≤201*(p:ℝ) := by
  let S := univ.filter (fun x : F => χ ((X*g).eval x)=1)
  have hs : 2*S.card≤p^2+200*p :=
    Stepanov.upper hc hp hg hd S (e:=1) (fun _ hx => chi_power hc hp ho (mem_filter.mp hx).2)
  have hv := sum_estimate (X*g) (mul_ne_zero X_ne_zero (by intro he; simp [he] at hg))
  rw [hc,Nat.cast_pow] at hv
  change _≤2*(S.card:ℝ)+_ at hv
  linarith only [hv,show (2:ℝ)*S.card≤(p:ℝ)^2+200*p by exact_mod_cast hs,
    show ((X*g).natDegree:ℝ)≤4 by exact_mod_cast hd,show (20:ℝ)≤p by exact_mod_cast hp]

noncomputable def corr (a b c d : F) :=
  ∑ x : F, χ (x+a)*χ (x+b)*χ (x+c)*χ (x+d)

lemma single (hc : Fintype.card F=p^2) (hp : 20≤p) (ho : p%2=1)
    (hb : a≠b) (hc' : a≠c) (hd : a≠d) : corr a b c d≤201*(p:ℝ) := by
  let g := (X+C (b-a))*(X+C (c-a))*(X+C (d-a))
  have hg : g.eval 0≠0 := by simp [g,sub_ne_zero,hb.symm,hc'.symm,hd.symm]
  have ht : (X*g).natDegree≤4 := by
    unfold g
    compute_degree!
  have hu := complete_sum hc hp ho hg ht
  rw [← Equiv.sum_comp (Equiv.addRight a)] at hu
  convert hu using 1
  unfold corr
  apply sum_congr rfl
  intro y _
  simp only [g,Equiv.coe_addRight,eval_mul,eval_X,eval_add,eval_C,chi_mul,
    show y+a+(b-a)=y+b by ring,show y+a+(c-a)=y+c by ring,show y+a+(d-a)=y+d by ring]
  ring

end FourSquareRefinement.Moment
