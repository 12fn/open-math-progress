import Field128

namespace Q99
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev I := Fin 99
def power (u : K) (j : ℕ) : K :=
  if j == 0 then 1 else if u.v == 0 then 0 else K.e (K.log u * j)

lemma power_eq (u : K) (j : ℕ) : power u j = u^j := by
  have ep (k : ℕ) : (K.e k)^j = K.e (k*j) := by
    induction j with
    | zero => rw [pow_zero,Nat.mul_zero]; rfl
    | succ n ih => rw [pow_succ, ih, K.prod, Nat.mul_succ]
  by_cases hj : j = 0
  · simp [hj, power]
  by_cases hu : u = 0
  · simp [hu, power, hj, K.v_zero]
  simp only [power, beq_iff_eq, hj, K.nz hu, if_false, ← ep, ← K.toLog hu]

def sqn (u : K) (j : ℕ) := power u (2^j)
theorem sqn_eq (u : K) (j : ℕ) : sqn u j = u ^ 2 ^ j := power_eq _ _

-- Each low byte is the singleton. The next 14 bytes seed orbits of length 7.
def entry (word i : ℕ) : K :=
  if i == 0 then K.num word
  else sqn (K.num (K.byte word (1+(i-1)/7))) ((i-1)%7)

def x := entry 0x1b1a19180f0e0d0c0b0a0908030200
def a := entry 0x1473023648212a0a57483c58213f01
def b := entry 0x104f166640600c6d3d410a43601d00

def site (i : I) := x i.val

-- A left inverse on these labels shortens the distinctness check.
def ix := K.byte 0x2720000000001912423b50490000261f514a352e433c5f58342d5e5700001811615a2922000037300000413a0000332c453e00001b14534c4f48251e5d5617101a13443d000060592a23463f625b00000000524b2821362f38311c150000544d000000005c554e470d060c050e070a034039322b241d160f0b04090208010000

lemma index_site (i : I) : ix (site i).v = i.val := by
  have h : sweep (fun j => ix (x j).v == j) 99 = true := by decide +kernel
  exact beq_iff_eq.mp (swept h i.isLt)

theorem distinct : Function.Injective site := by
  intro i j H
  apply Fin.ext
  rw [←index_site i, ←index_site j, H]

def L (i : ℕ) (v : K) : K :=
  a i * sqn v 1 + b i * sqn v 2 + sqn (a i * v) 6 + sqn (b i * v) 5

theorem radical (i : I) (v : K) : L i.val v = 0 ↔ v = 0 ∨ v = 1 := by
  have h : sweep (fun k => sweep (fun j =>
    (((L k (K.num j)).v == 0) == ((j == 0) || (j == 1)))) 128) 99 = true := by
    decide +kernel
  have m := swept (swept h i.isLt) v.bound
  simp only [K.num_v, beq_iff_eq] at m
  rw [K.ext_iff, K.v_zero, ←beq_iff_eq, m, Bool.or_eq_true, beq_iff_eq, beq_iff_eq,
    K.ext_iff (x:=v) (y:=0), K.ext_iff (x:=v) (y:=1)]
  rfl

def total (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → K) (n : ℕ) :
    total f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

def moments (c : ℕ → K) (len : ℕ) :=
  sweep (fun j => (total (fun i => c i * power (x i) j) 99).v == 0) len

theorem from_moments {c : ℕ → K} {n : ℕ} (h : moments c n = true)
    {j : ℕ} (hj : j < n) : ∑ i : I, c i.val * site i ^ j = 0 := by
  have m := swept h hj
  simp only [beq_iff_eq, total_eq, power_eq] at m
  exact K.ext m

theorem momentA {j : ℕ} (hj : j < 19) : ∑ i : I, a i.val * site i ^ j = 0 :=
  from_moments (by decide +kernel) hj

theorem momentB {j : ℕ} (hj : j < 31) : ∑ i : I, b i.val * site i ^ j = 0 :=
  from_moments (by decide +kernel) hj

#print axioms distinct
#print axioms radical
#print axioms momentA
#print axioms momentB
end Q99
