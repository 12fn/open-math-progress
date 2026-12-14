import BriefRange
open Finset OMA.S_oeis_a268298
namespace A268298

lemma brief_compare {N K M J x u : ℕ} (hx : 2048 ≤ x)
    (hk : 0 < K) (hn : K < N) (hj : 0 < J) (hm : 2*J ≤ M) (hu : 0 < u)
    (h1 : M^M ≤ u*(J^J*(M-J)^(M-J))) (h2 : (2*u)*(K^K*(N-K)^(N-K)) ≤ N^N)
    (h3 : (u*N*(N-K))*(N*2048+1)*1^2048 < 2^2048) :
    (M*(x+1)).choose (J*(x+1)) < (N*x).choose (K*x-1) := by
  have hx0 : 0 < x := by omega
  have hU := weight_upper (n:=M*(x+1)) (k:=J*(x+1)) (a:=J) (b:=M-J) (p:=x+1) (d:=1) (c:=u)
    (by decide) hj (by omega) (by ring) (by nlinarith)
    (by rw [Nat.add_sub_of_le (by omega : J ≤ M),mul_one]) (by rwa [Nat.add_sub_of_le (by omega : J ≤ M),pow_one])
  have hL := weight_lower (n:=N*x) (k:=K*x) (a:=K) (b:=N-K) (p:=x) (d:=1) (c:=2*u)
    (by decide) hk (by omega) (by ring) (by nlinarith)
    (by rw [Nat.add_sub_of_le hn.le,mul_one]) (by rw [Nat.add_sub_of_le hn.le,mul_one];omega)
    (by rw [← Nat.sub_mul];nlinarith) (by rw [← Nat.sub_mul];nlinarith)
    (by rwa [Nat.add_sub_of_le hn.le,pow_one])
  have hK := choose_prev_lower (k:=K*x) (n:=N*x) (c:=N) (by positivity) (by nlinarith)
    (by have := Nat.mul_le_mul_left N (Nat.le_mul_of_pos_left x hk);have hx1 := Nat.le_mul_of_pos_left x hk;have hx2 := Nat.mul_le_mul_right x hn.le;omega)
  have hE := exp_poly (by decide) (by decide) hx h3 (by decide)
  rw [one_pow,mul_one] at hE
  have hN : 0 < N := by omega
  have hD : 0 < N-K := by omega
  apply (Nat.mul_lt_mul_left (Nat.mul_pos (Nat.mul_pos hN hD) (Nat.succ_pos (N*x)))).mp
  calc
    _ ≤ N*(N-K)*(N*x+1)*u^(x+1) := Nat.mul_le_mul_left _ hU
    _ = u*N*(N-K)*(N*x+1)*u^x := by rw [pow_succ];ring
    _ < 2^x*u^x := Nat.mul_lt_mul_of_pos_right hE (by positivity)
    _ = (2*u)^x := (mul_pow _ _ _).symm
    _ ≤ (N*x+1)*(N*x).choose (K*x)*(N-K) := hL
    _ ≤ (N*x+1)*(N*(N*x).choose (K*x-1))*(N-K) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
    _ = _ := by rw [Nat.succ_eq_add_one];ring

