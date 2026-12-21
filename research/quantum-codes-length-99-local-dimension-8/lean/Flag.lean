import Distance

namespace Q99
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def error (d : ℕ) : Word := fun i => K.num (K.byte d i.val)
def syn (d j : ℕ) :=
  total (fun i => L i (K.num (K.byte d i)) * power (x i) j) 99

lemma syn_eq (d j : ℕ) : syn d j = syndrome (error d) j := by
  simp only [syn,total_eq,power_eq]
  rfl

def test (r t d : ℕ) : Bool :=
  sweep (fun i => ((L i (K.num (K.byte d i))).v != 0) == decide (i ≤ r)) 99 &&
  sweep (fun j => (syn d j).v == 0) r &&
  sweep (fun v => (tr (syn d r * K.num v)).v == 0) (2^t)

theorem witness {r t d : ℕ} (hr : 0 < r) (h7 : r ≤ 7) (h : test r t d = true) :
    weight (error d) = r+1 ∧ Dual r t (error d) := by
  simp only [test,Bool.and_eq_true] at h
  constructor
  · let q : I := ⟨r, by omega⟩
    have H : Finset.univ.filter (fun i => label (error d) i ≠ 0) = Finset.Iic q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
      have e := beq_iff_eq.mp (swept h.1.1 i.isLt)
      change L i.val (K.num (K.byte d i.val)) ≠ 0 ↔ i.val ≤ r
      rw [Ne, K.ext_iff, K.v_zero, ←ne_eq, ←bne_iff_ne, e, decide_eq_true_eq]
    rw [weight,H,Fin.card_Iic]
  intro c hc
  rw [test_eq]
  apply Finset.sum_eq_zero
  intro j _
  rcases lt_trichotomy j.val r with hj|hj|hj
  · have z : syn d j.val = 0 := K.ext (beq_iff_eq.mp (swept h.1.2 hj))
    rw [←syn_eq,z,zero_mul,tr_zero]
  · have h0 : j.val ≠ 0 := by omega
    have b := hc.2 j h0
    rw [bits,if_neg h0,if_neg (by omega),if_pos hj] at b
    have z := beq_iff_eq.mp (swept h.2 b)
    rw [K.num_v,syn_eq] at z
    rw [hj]
    exact K.ext z
  have h0 : j.val ≠ 0 := by omega
  have b := hc.2 j h0
  rw [bits,if_neg h0,if_neg (by omega),if_neg (by omega),pow_zero] at b
  have z : c j = 0 := K.ext (Nat.lt_one_iff.mp b)
  rw [z,mul_zero,tr_zero]

-- Stabilizer data in the binary symplectic quotient, represented by L.
def Parameters (r t k : ℕ) : Prop :=
  (stab r t).card = 8^(99-k) ∧
  (0 ∈ stab r t ∧ ∀ u ∈ stab r t, ∀ v ∈ stab r t, u+v ∈ stab r t) ∧
  (∀ w : Word, label w ∈ stab r t → Dual r t w) ∧
  (∀ w, Dual r t w → weight w ≤ r → label w = 0) ∧
  ∃ w, Dual r t w ∧ label w ∉ stab r t ∧ weight w = r+1

theorem certify (r t k d : ℕ) (hr : 0 < r) (h7 : r ≤ 7) (ht : t ≤ 7)
    (size : (∏ j : J, 2 ^ bits r t j) = 8^(99-k))
    (ok : test r t d = true) : Parameters r t k := by
  refine ⟨(count ht).trans size, additive ht, ?_, pure h7, ?_⟩
  · intro w h c _
    obtain ⟨f,_,hf⟩ := (mem_iff ht _).1 h
    change tr (∑ i, label w i * ev c i) = 0
    rw [←hf]
    exact commute f c
  obtain ⟨hw,hd⟩ := witness hr h7 ok
  refine ⟨error d,hd,outside ht _ ?_ (by omega),hw⟩
  intro z
  have w0 : weight (error d) = 0 := by simp [weight,z]
  omega

theorem records :
    Parameters 3 1 92 ∧ Parameters 4 0 90 ∧ Parameters 5 2 87 ∧
    Parameters 6 1 85 ∧ Parameters 7 0 83 := by
  refine ⟨certify _ _ _ 0x1a0a625a ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ 0x085e283a2a ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ 0x142a7a305c0a ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ 0x021046743e2e46 ?_ ?_ ?_ ?_ ?_,
    certify _ _ _ 0x02420e5a406c3660 ?_ ?_ ?_ ?_ ?_⟩
  all_goals decide +kernel

#print axioms alternating
#print axioms binary
#print axioms local_radical
#print axioms records
end Q99
