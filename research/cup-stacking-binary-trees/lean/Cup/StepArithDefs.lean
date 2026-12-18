/-
Step Theorem (proof.md, Theorem 7.2): the constants of Section 7 and the numerical hypotheses (N1)-(N7),
stated over ℚ for an arbitrary data set `StepCase`, and the four data sets of `asym.json`.
-/
import Cup.AsymData

namespace Cup

open Finset

/-- Data for one residue `r = h mod 4`. -/
structure StepCase where
  d : ℕ
  m : ℕ
  E : List PEdge
  th16 : List ℤ
  u : List ℤ
  w : List ℤ
  R : List (List ℚ)

/-- eps = 1/5000. -/
def sEps : ℚ := 1 / 5000
/-- V = 1000. -/
def sV : ℚ := 1000
/-- N = 20. -/
def sN : ℕ := 20
/-- gamma = (7/2 + 6 eps) / (V - 2). -/
def sGam : ℚ := (7 / 2 + 6 * sEps) / (sV - 2)
/-- eta = (1 + gamma) eps + gamma / 4. -/
def sEta : ℚ := (1 + sGam) * sEps + sGam / 4

/-- `z.1`: the sum of the four entries. -/
def s1 (z : ℕ → ℚ) : ℚ := ∑ k ∈ range 4, z k
/-- `||z||`: the sum of the absolute values of the four entries. -/
def n1 (z : ℕ → ℚ) : ℚ := ∑ k ∈ range 4, |z k|

namespace StepCase

variable (D : StepCase)

/-- number of edges of the pair graph -/
def nE : ℕ := D.E.length
/-- the `e`-th edge -/
def ed (e : ℕ) : PEdge := D.E.getD e ⟨0, 0, 0, 0⟩
/-- the entry `R[e, b]` -/
def Rq (e b : ℕ) : ℚ := (D.R.getD e []).getD b 0
/-- theta0_c -/
def th0 (c : ℕ) : ℚ := ((D.th16.getD c 0 : ℤ) : ℚ) / 16
def uq (c : ℕ) : ℚ := ((D.u.getD c 0 : ℤ) : ℚ)
def wq (c : ℕ) : ℚ := ((D.w.getD c 0 : ℤ) : ℚ)

/-- The incidence matrix `A` of the pair graph: row = node `(c, k)`, column = edge `e`
(2 for a loop at `(c, k)`). -/
def A (c k e : ℕ) : ℚ :=
  (if (D.ed e).c = c ∧ (D.ed e).i = k then 1 else 0) + (if (D.ed e).c' = c ∧ (D.ed e).j = k then 1 else 0)
/-- The matrix `B`: `B[j, e] = 1` iff the receiver kind of `e` is `j`. -/
def Bm (j e : ℕ) : ℚ := if (D.ed e).j = j then 1 else 0

/-- rho_(e,c)[k] = R[e,(c,k)] + R[e,beta]/8 -/
def rho (e c k : ℕ) : ℚ := D.Rq e (4 * c + k) + D.Rq e (4 * D.m) / 8
/-- (B R)[j, b] -/
def BR (j b : ℕ) : ℚ := ∑ e ∈ range D.nE, D.Bm j e * D.Rq e b
/-- Dm_(j,c)[k] = (B R)[j,(c,k)] + (B R)[j,beta]/8 - 1/8 -/
def Dm (j c k : ℕ) : ℚ := D.BR j (4 * c + k) + D.BR j (4 * D.m) / 8 - 1 / 8

/-- The matrix `M0` (rows `j = 2, 3`): the column of `u` and the column of `w`. -/
def M0u (j : ℕ) : ℚ := ∑ c ∈ range D.m, D.uq c * s1 (D.Dm j c) / 4
def M0w (j : ℕ) : ℚ := ∑ c ∈ range D.m, D.wq c * s1 (D.Dm j c) / 4
def dMj (j : ℕ) : ℚ := sEta * ∑ c ∈ range D.m, (|D.uq c| + |D.wq c|) * n1 (D.Dm j c)
/-- dM = eta * max_(j=2,3) sum_c (|u_c| + |w_c|) ||Dm_(j,c)|| -/
def dM : ℚ := max (D.dMj 2) (D.dMj 3)
def det : ℚ := D.M0u 2 * D.M0w 3 - D.M0w 2 * D.M0u 3
/-- `||M0^-1||` (maximum absolute row sum of the inverse, written out for a 2 x 2 matrix) -/
def ninv : ℚ :=
  max (|D.M0w 3 / D.det| + |D.M0w 2 / D.det|) (|D.M0u 3 / D.det| + |D.M0u 2 / D.det|)
/-- mu = ||M0^-1|| / (1 - ||M0^-1|| dM) -/
def mu : ℚ := D.ninv / (1 - D.ninv * D.dM)
def e0j (j : ℕ) : ℚ := sEta * ∑ c ∈ range D.m, D.th0 c * n1 (D.Dm j c)
/-- astar = mu * eta * max_(j=2,3) sum_c theta0_c ||Dm_(j,c)|| -/
def astar : ℚ := D.mu * max (D.e0j 2) (D.e0j 3)
/-- zeta_c = (|u_c| + |w_c|) (astar + 2^-N) -/
def zeta (c : ℕ) : ℚ := (|D.uq c| + |D.wq c|) * (D.astar + 1 / 2 ^ sN)
/-- kM = (maximum absolute row sum of M0) + dM -/
def kM : ℚ := max (|D.M0u 2| + |D.M0w 2|) (|D.M0u 3| + |D.M0w 3|) + D.dM
/-- lo_(e,c) = rho_(e,c).1 / 4 - eta ||rho_(e,c)|| -/
def lo (e c : ℕ) : ℚ := s1 (D.rho e c) / 4 - sEta * n1 (D.rho e c)
def lam (e c : ℕ) : ℚ :=
  if 0 ≤ D.lo e c then (D.th0 c - D.zeta c) * D.lo e c else (D.th0 c + D.zeta c) * D.lo e c

/-- (N1) `C R = I`, where `C` consists of the rows of `A` (nodes `(c,k)`, column index `4c+k`) and the row
`B_0` (column index `4m`). -/
def N1 : Prop :=
  ∀ b < 4 * D.m + 1,
    (∀ c < D.m, ∀ k < 4, ∑ e ∈ range D.nE, D.A c k e * D.Rq e b = if 4 * c + k = b then 1 else 0) ∧
      ∑ e ∈ range D.nE, D.Bm 0 e * D.Rq e b = if b = 4 * D.m then 1 else 0

/-- (N2) `Dm_(0,c) = 0` for all `c`, and `sum_c theta0_c Dm_(j,c).1 = 0` for `j = 1, 2, 3`. -/
def N2 : Prop :=
  (∀ c < D.m, ∀ k < 4, D.Dm 0 c k = 0) ∧
    ∀ j < 4, 1 ≤ j → ∑ c ∈ range D.m, D.th0 c * s1 (D.Dm j c) = 0

/-- (N3) `det M0 ≠ 0` and `||M0^-1|| dM < 1`. -/
def N3 : Prop := D.det ≠ 0 ∧ D.ninv * D.dM < 1

/-- (N4) `theta0_c - zeta_c > 0`; `sum theta0 = 1`; `sum u = sum w = 0`. -/
def N4 : Prop :=
  (∀ c < D.m, 0 < D.th0 c - D.zeta c) ∧ ∑ c ∈ range D.m, D.th0 c = 1 ∧
    ∑ c ∈ range D.m, D.uq c = 0 ∧ ∑ c ∈ range D.m, D.wq c = 0

/-- (N5) for every edge `e`: `sum_c lam_(e,c) ≥ 0`. -/
def N5 : Prop := ∀ e < D.nE, 0 ≤ ∑ c ∈ range D.m, D.lam e c

/-- (N6) `4 kM 2^-N / (1 - 4 eta) + 4 |E| / (2^N (1 - 3/V) (1 - 4 eta)) ≤ eps`. -/
def N6 : Prop :=
  4 * D.kM * (1 / 2 ^ sN) / (1 - 4 * sEta) + 4 * (D.nE : ℚ) / (2 ^ sN * (1 - 3 / sV) * (1 - 4 * sEta)) ≤ sEps

/-- (N7) `V ≥ 4N + 25`, `N ≥ 5`, `6 eps ≤ 1/2`, `2(m+2) - d ≤ 16`. -/
def N7 : Prop := 4 * (sN : ℚ) + 25 ≤ sV ∧ 5 ≤ sN ∧ 6 * sEps ≤ 1 / 2 ∧ 2 * (D.m + 2) ≤ 16 + D.d

/-- Structural facts about the data that the proof uses silently: at most 6 classes, the edges of the pair
graph are distinct, their ends are nodes `(c, k)` with `c < m`, `k < 4`, and `theta0 ≥ 0`. -/
def WF : Prop :=
  D.m ≤ 6 ∧ D.E.Nodup ∧ (∀ e ∈ D.E, e.c < D.m ∧ e.i < 4 ∧ e.c' < D.m ∧ e.j < 4) ∧ ∀ c < D.m, 0 ≤ D.th0 c

instance : Decidable D.N1 := by unfold N1; infer_instance
instance : Decidable D.N2 := by unfold N2; infer_instance
instance : Decidable D.N3 := by unfold N3; infer_instance
instance : Decidable D.N4 := by unfold N4; infer_instance
instance : Decidable D.N5 := by unfold N5; infer_instance
instance : Decidable D.N6 := by unfold N6; infer_instance
instance : Decidable D.N7 := by unfold N7; infer_instance
instance : Decidable D.WF := by unfold WF; infer_instance

end StepCase

/-- The data set for `h ≡ r (mod 4)` (proof.md Section 7, table; file `asym.json`). -/
def stepCase : ℕ → StepCase
  | 0 => ⟨stepD 0, stepM 0, pairEdges 0, asymTh16_0, asymU_0, asymW_0, asymR_0⟩
  | 1 => ⟨stepD 1, stepM 1, pairEdges 1, asymTh16_1, asymU_1, asymW_1, asymR_1⟩
  | 2 => ⟨stepD 2, stepM 2, pairEdges 2, asymTh16_2, asymU_2, asymW_2, asymR_2⟩
  | _ => ⟨stepD 3, stepM 3, pairEdges 3, asymTh16_3, asymU_3, asymW_3, asymR_3⟩

end Cup
