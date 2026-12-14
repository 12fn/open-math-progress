import LossStart
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing
variable {b n i j s t u v w q r d e : ℕ}

def lossFit (e x : ℕ) := e<x ∧ x.Coprime 10 ∧ (3∣x → x≤e+3)

instance decideLoss (e x : ℕ) : Decidable (lossFit e x) := by
  unfold lossFit
  infer_instance

def thirdCheck (e x d z : ℕ) := z ∣ e+12*d-1 → lossFit e z →
    3 ∣ z ∧ 3 ∣ (x+d+z-2*e)

instance decideThirdCheck (e x d z : ℕ) : Decidable (thirdCheck e x d z) := by
  unfold thirdCheck;infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem loss_table : ∀ i : Fin 10, ∀ j : Fin 5,
    let e := 7+12*i.val
    let x := 13+22*i.val
    let d := 2+2*j.val
    lossFit e x → lossFit e (e+d) → (e+d).Coprime x →
      ∀ z : Fin 120, thirdCheck e x d z.val := by decide +kernel


set_option maxHeartbeats 1500000 in
theorem loss_classify {x y z : ℕ} (hx : lossFit e x) (hy : lossFit e y) (hz : lossFit e z)
    (hh : y.Coprime x) (he : 1+11*e=6*x) (hd : y≤e+11)
    (hv : z ∣ 12*y-(1+11*e)) :
    3 ∣ z ∧ 3 ∣ (x+y+z-3*e) := by
  have h1 := hx.1
  have h2 := hx.2.1
  have h3 : ¬2 ∣ x := fun hh => absurd (h2.of_dvd_left hh) (by decide)
  have h4 : ¬2 ∣ y := fun hh => absurd (hy.2.1.of_dvd_left hh) (by decide)
  have h5 := hy.1
  have h6 := hz.1
  have h7 : z.Coprime 2 := hz.2.1.of_dvd_right (by decide)
  have hu := Nat.le_of_dvd (show 0<12*y-(1+11*e) by omega)
    (h7.mul_dvd_of_dvd_of_dvd hv (by omega))
  obtain ⟨i,hi,he',hx'⟩ : ∃ i, i<10 ∧ e=7+12*i ∧ x=13+22*i :=
    ⟨e/12,by omega,by omega,by omega⟩
  obtain ⟨j,hj,hy'⟩ : ∃ j, j<5 ∧ y=e+(2+2*j) :=
    ⟨(y-e-2)/2,by omega,by omega⟩
  have ht := loss_table ⟨i,hi⟩ ⟨j,hj⟩
  change lossFit (7+12*i) (13+22*i) → lossFit (7+12*i) (7+12*i+(2+2*j)) →
    (7+12*i+(2+2*j)).Coprime (13+22*i) → ∀ z : Fin 120,
      thirdCheck (7+12*i) (13+22*i) (2+2*j) z.val at ht
  rw [←he',←hx',←hy'] at ht
  have ht' : thirdCheck e x (2+2*j) z := ht hx hy hh ⟨z,by omega⟩
  rw [show x+y+z-3*e=x+(2+2*j)+z-2*e by omega]
  exact ht' (by rwa [show e+12*(2+2*j)-1=12*y-(1+11*e) by omega]) hz

end ZeroSpacing


