import ChainValue
open Finset OMA.S_oeis_a268298
namespace A268298

lemma not_three_pow2 {u : ℕ} (hu : ¬3 ∣ u) (i : ℕ) : ¬3 ∣ u*2^i := by
  intro hd
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
    ((Nat.prime_three.dvd_mul.mp hd).resolve_left hu))

lemma split_pair {u v s : ℕ} (hu : ¬3 ∣ u) (hv : 3 ∣ v)
    (hl : u ≤ 2*(v*2^s)) (hh : v ≤ 2*(u*2^s)) :
    ∃ i j : ℕ, i+j=s ∧ u*2^i < 2*(v*2^j) ∧ v*2^j < 2*(u*2^i) ∧ u*2^i ≠ v*2^j := by
  have hh' : v*2^(s-s) < 2*(u*2^s) := by
    rw [Nat.sub_self,pow_zero,mul_one]
    apply lt_of_le_of_ne hh
    intro he
    exact not_three_pow2 hu (s+1) (by rw [show u*2^(s+1)=2*(u*2^s) by ring,← he];exact hv)
  have ex : ∃ i, v*2^(s-i) < 2*(u*2^i) := ⟨s,hh'⟩
  let i := Nat.find ex
  have hi : i ≤ s := Nat.find_min' ex hh'
  have hd (j : ℕ) : 3 ∣ v*2^j := dvd_mul_of_dvd_left hv _
  refine ⟨i,s-i,Nat.add_sub_of_le hi,?_,Nat.find_spec ex,fun he =>
    not_three_pow2 hu i (he.symm ▸ hd (s-i))⟩
  apply lt_of_le_of_ne
  · by_cases h0 : i = 0
    · simpa [h0] using hl
    have hh' : ¬v*2^(s-(i-1)) < 2*(u*2^(i-1)) := Nat.find_min ex (show i-1 < i by omega)
    rw [show s-(i-1)=s-i+1 by omega, show v*2^(s-i+1)=2*(v*2^(s-i)) by ring,
      show 2*(u*2^(i-1))=u*2^i by
        rw [← mul_assoc,mul_comm 2 u,mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ i)]] at hh'
    exact le_of_not_gt hh'
  intro he
  exact not_three_pow2 hu i (by rw [he];exact dvd_mul_of_dvd_right (hd _) _)

lemma split_shift {u v r d : ℕ} (hu : ¬3 ∣ u) (hv : 3 ∣ v)
    (hl : 2^(2*d+1)*u ≤ v*2^r) (hh : 2^(2*d+1)*v ≤ u*2^r) :
    ∃ i j : ℕ, d ≤ i ∧ d ≤ j ∧ i+j+2=r ∧ u*2^i < 2*(v*2^j) ∧
      v*2^j < 2*(u*2^i) ∧ u*2^i ≠ v*2^j := by
  have hr : 2*d+2 ≤ r := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ 2*d+1 by omega)
    have h2 := hl.trans (Nat.mul_le_mul_left v h1)
    have h3 := hh.trans (Nat.mul_le_mul_left u h1)
    rw [mul_comm v] at h2
    rw [mul_comm u] at h3
    have he := Nat.eq_of_mul_eq_mul_left (by positivity) (le_antisymm h2 h3)
    exact hu (he.symm ▸ hv)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
  rw [hs,show 2*d+2+s=(2*d+1)+(s+1) by omega,pow_add 2 (2*d+1),pow_succ 2 s] at hl hh
  have hl' : u ≤ 2*(v*2^s) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(2*d+1))).mp
    convert hl using 1
    ring
  have hh' : v ≤ 2*(u*2^s) := by
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < 2^(2*d+1))).mp
    convert hh using 1
    ring
  obtain ⟨i,j,hij,h1,h2,h3⟩ := split_pair hu hv hl' hh'
  refine ⟨i+d,j+d,by omega,by omega,by omega,?_,?_,?_⟩
  · rw [pow_add,pow_add,← mul_assoc,← mul_assoc v,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  · rw [pow_add,pow_add,← mul_assoc,← mul_assoc u,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right h2 (by positivity)
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc v]
  exact fun he => h3 (Nat.eq_of_mul_eq_mul_right (by positivity) he)

structure Leader (P d w a : ℕ) (n : ℤ) : Prop where
  index : ∃ i, d ≤ i ∧ a = w*2^i
  lo : 4*a^2 < P
  hi : P < 8*a^2
  factor : a ∣ P
  lower : (mag P a : ℤ) < 200*n
  upper : n ≤ 4*mag P a

lemma Leader.pos {P d w a : ℕ} {n : ℤ} (h : Leader P d w a n) : 0 < n := by
  have := h.lower
  omega

lemma Leader.size {P d w a b : ℕ} {n : ℤ} (h : Leader P d w a n)
    (hb : 8*b^2 ≤ P) : b < a := by
  by_contra! hf
  exact (not_lt_of_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf 2)).trans hb)) h.hi

lemma make_leader {u v r d i j P : ℕ} (hu : Odd u) (hv : Odd v) (hd : 1 ≤ d)
    (hi : d ≤ i) (hj : d ≤ j) (hr : i+j+2=r)
    (he : u*2^i < v*2^j) (hf : v*2^j < 2*(u*2^i)) (hP : P = u*v*2^r)
    (hsize : 524288 ≤ P) : Leader P d u (u*2^i) (chainPart P u r - chainPart P v r) := by
  have h : P=4*(u*2^i)*(v*2^j) := by
    rw [hP,← hr,pow_add 2 (i+j),pow_add]
    ring
  have hp : 0 < u*2^i := Nat.mul_pos hu.pos (by positivity)
  have hlo : 4*(u*2^i)^2 < P := by rw [h];nlinarith
  have hhi : P < 8*(u*2^i)^2 := by rw [h];nlinarith
  have ha : 256 ≤ u*2^i := by nlinarith
  obtain ⟨h1,h2⟩ := chainPart_gap hu.pos hv.pos (i:=i-1) (j:=j-1) (r:=r)
    (by omega) (by omega) (by rw [Nat.sub_add_cancel (by omega : 1 ≤ i)])
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]) ha he hf h
  exact ⟨⟨i,hi,rfl⟩,hlo,hhi,⟨4*(v*2^j),by rw [h];ring⟩,h1,h2⟩

lemma chain_leader {u v r d P : ℕ} (hu : Odd u) (hv : Odd v) (hd : 1 ≤ d)
    (hu3 : ¬3 ∣ u) (hv3 : 3 ∣ v)
    (hl : 2^(2*d+1)*u ≤ v*2^r) (hh : 2^(2*d+1)*v ≤ u*2^r)
    (hP : P = u*v*2^r) (hsize : 524288 ≤ P) :
    (∃ a, Leader P d u a (-chain r u v)) ∨ (∃ a, Leader P d v a (chain r u v)) := by
  obtain ⟨i,j,hi,hj,hr,h1,h2,h3⟩ := split_shift hu3 hv3 hl hh
  rw [chain_value hu hv (by omega : 0 < r) hP,neg_sub]
  rcases lt_or_gt_of_ne h3 with h|h
  · exact Or.inl ⟨_,make_leader hu hv hd hi hj hr h h2 hP hsize⟩
  exact Or.inr ⟨_,make_leader hv hu hd hj hi (by omega) h h1 (by rwa [mul_comm v]) hsize⟩

lemma Leader.prox {P d w a e v b : ℕ} {n m : ℤ} (h : Leader P d w a n)
    (g : Leader P e v b m) : a^2 < 2*b^2 := by
  have := h.lo
  have := g.hi
  omega
#print axioms chain_leader
