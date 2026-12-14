import Adjacent
open Finset OMA.S_oeis_a268298
namespace A268298

lemma weighted_pair {N K M J x l u d W : ℕ} (hx : d ≤ x) (hd : 0 < d)
    (hk : 0 < K) (hn : K < N) (hj : 0 < J) (hm : 2*J ≤ M) (hl : 0 < l)
    (h1 : M^M ≤ u*(J^J*(M-J)^(M-J))) (h2 : l*(K^K*(N-K)^(N-K)) ≤ N^N)
    (h3 : (W*N*(N-K))*(N*d+1)*u^d < l^d) (h4 : (d+1)*u ≤ d*l) :
    W*(M*x).choose (J*x-1) < (N*x).choose (K*x-1) := by
  have hx0 : 0 < x := by omega
  have hu := weight_upper (n:=M*x) (k:=J*x) (a:=J) (b:=M-J) (p:=x) (d:=1) (c:=u)
    (by decide) hj (by omega) (by ring) (by nlinarith)
    (by rw [Nat.add_sub_of_le (by omega : J ≤ M),mul_one]) (by rwa [Nat.add_sub_of_le (by omega : J ≤ M),pow_one])
  have hJ := choose_prev_upper (k:=J*x) (n:=M*x) (c:=1) (by positivity) (by nlinarith)
    (by rw [one_mul];have := Nat.mul_le_mul_right x hm;rw [mul_assoc] at this;omega)
  rw [one_mul] at hJ
  have hL := weight_lower (n:=N*x) (k:=K*x) (a:=K) (b:=N-K) (p:=x) (d:=1) (c:=l)
    (by decide) hk (by omega) (by ring) (by nlinarith)
    (by rw [Nat.add_sub_of_le hn.le,mul_one]) (by rw [Nat.add_sub_of_le hn.le,mul_one];omega)
    (by rw [← Nat.sub_mul];nlinarith) (by rw [← Nat.sub_mul];nlinarith)
    (by rwa [Nat.add_sub_of_le hn.le,pow_one])
  have hK := choose_prev_lower (k:=K*x) (n:=N*x) (c:=N) (by positivity) (by nlinarith)
    (by have := Nat.mul_le_mul_left N (Nat.le_mul_of_pos_left x hk);have hx1 := Nat.le_mul_of_pos_left x hk;have hx2 := Nat.mul_le_mul_right x hn.le;omega)
  have hE := exp_poly hd hl hx h3 h4
  have hN : 0 < N := by omega
  have hD : 0 < N-K := by omega
  apply (Nat.mul_lt_mul_left (by positivity : 0 < N*(N-K)*(N*x+1))).mp
  calc
    _ ≤ N*(N-K)*(N*x+1)*(W*u^x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hJ.trans hu))
    _ = W*N*(N-K)*(N*x+1)*u^x := by ring
    _ < l^x := hE
    _ ≤ (N*x+1)*(N*x).choose (K*x)*(N-K) := hL
    _ ≤ (N*x+1)*(N*(N*x).choose (K*x-1))*(N-K) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK)
    _ = _ := by ring

lemma thirteen_weight {x : ℕ} (hx : 13 ≤ x) :
    2*(143*x).choose (9*x-1) < (99*x).choose (13*x-1) :=
  weighted_pair (l:=2^55) (u:=2^49) hx (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
#print axioms thirteen_weight
