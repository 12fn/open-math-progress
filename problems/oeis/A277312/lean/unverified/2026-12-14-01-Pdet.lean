import Prow
namespace OMA.A277312
open Finset Filter Real ArithmeticFunction OMA.S_oeis_a277312


def determinant (m u d D : ℕ) :=
  Nat.dist (D*u*(D*m.totient+d*u.totient)) (u.totient*(D*d*m))

lemma split_product {g u v D p : ℕ} (hg : 1 ≤ g) (hD : 2 ≤ D)
    (he : divKey u D g * v + u.totient * (g-1) = D*p) :
    divKey u D g * divKey u D v = D * (keySlope u D * p + u.totient*u) := by
  unfold divKey at *
  have hc := keySlope_add (u:=u) hD
  have h1 := Nat.sub_add_cancel hg
  linarith only [congrArg (fun x => keySlope u D * x) he,
    congrArg (fun x => u.totient*x) hc,
    congrArg (fun x => keySlope u D * u.totient * x) h1]

lemma key_elimination {u v g C B H M d D : ℕ}
    (hg : 1 ≤ g) (hc : C+B = D*u)
    (he : d*(C*g+B)*v + H*(g-1) = g*M) :
    (C*g+B)*(d*C*v+H)+B*M = (C*g+B)*M + D*u*H ∧
    g*(d*C*v+H)+D*d*(u*v) = g*M+(d*C*v+H) := by
  have h1 := Nat.sub_add_cancel hg
  constructor
  · linarith only [congrArg (fun x => C*x) he,congrArg (fun x => C*H*x) h1,
      congrArg (fun x => H*x) hc]
  · linarith only [he,congrArg (fun x => H*x) h1,congrArg (fun x => d*v*x) hc]

lemma key_divisor {m u v g d D p : ℕ}
    (hg : g.Prime) (hu : 0 < u) (hd : 0 < d) (hD : 2 ≤ D)
    (he : d*p + (g-1)*m.totient = d*(g*m))
    (hf : divKey u D g * v + u.totient * (g-1) = D*p)
    (hne : m ≠ u*v) :
    divKey u D g ∈ (determinant m u d D).divisors := by
  let C := keySlope u D
  let B := u.totient
  let H := D*m.totient+d*B
  let M := D*d*m
  let T := d*C*v+H
  have hh : d*(C*g+B)*v + H*(g-1) = g*M := by
    unfold H M C B
    unfold divKey at hf
    linarith only [congrArg (fun x => D*x) he,congrArg (fun x => d*x) hf]
  obtain ⟨h1,h2⟩ := key_elimination hg.one_lt.le (keySlope_add hD) hh
  have ht : T ≠ M := by
    intro ht
    change g*T + D*d*(u*v) = g*M+T at h2
    rw [ht] at h2
    have h3 : D*d*(u*v) = D*d*m := Nat.add_left_cancel h2
    exact hne (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < D*d) h3).symm
  have h4 : determinant m u d D = divKey u D g * Nat.dist T M := by
    change Nat.dist (D*u*H) (B*M) = (C*g+B)*Nat.dist T M
    rw [← Nat.dist_mul_left]
    unfold Nat.dist
    change (C*g+B)*T+B*M = (C*g+B)*M+D*u*H at h1
    omega
  rw [h4]
  have ht' := Nat.dist_pos_of_ne ht
  have hp : 0 < divKey u D g := Nat.add_pos_right _ (Nat.totient_pos.mpr hu)
  exact Nat.mem_divisors.mpr ⟨dvd_mul_right ..,by positivity⟩
#print axioms key_divisor
end OMA.A277312
