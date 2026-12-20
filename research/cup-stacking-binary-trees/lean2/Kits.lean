import Buffer
import Core
import Primer61
import Primer62
import Primer73
import Primer74

namespace Cup.Large
open Multiset

lemma reserve_count {r w i Q k n : ℕ} (hw : 0 < w)
    (hb : 2*(r*w) ≤ 3*(i*Q)) (en : 3*Q*k ≤ 2*w*n) : r*k ≤ i*n := by
  apply Nat.le_of_mul_le_mul_left _ hw
  nlinarith only [Nat.mul_le_mul_right k hb,Nat.mul_le_mul_right i en]

lemma kit_le {r i W k : ℕ} {v : V4}
    (h0 : r*k ≤ i*v.n0) (h1 : r*2 ≤ i*v.n1) (h2 : r*2 ≤ i*v.n2) (h3 : r*k ≤ i*v.n3) :
    r • kit W k ≤ i • packets W v := by
  have part (x n m : ℕ) (h : r*n ≤ i*m) :
      r • replicate n x ≤ i • replicate m x := by
    apply le_iff_count.mpr
    intro a
    rw [count_nsmul,count_nsmul,count_replicate,count_replicate]
    split <;> simp [h]
  unfold kit packets
  simp only [smul_add]
  have a := add_le_add (add_le_add (part (W-3) _ _ h3) (part W _ _ h0))
    (add_le_add (part (W-2) _ _ h2) (part (W-1) _ _ h1))
  exact a.trans_eq (by ac_rfl)

theorem converter {W w s cap k : ℕ} {v : V4}
    (st : IsState W s v) (hw : 0 < w)
    (hk : W ≤ 3*k+2)
    (hc : cap + (k*(W-3)+2*(W-2)+(k*W+2*(W-1))) ≤ w)
    (e0 : 3*(15*2^(s-3))*k ≤ 2*w*v.n0)
    (e1 : 3*(15*2^(s-3))*2 ≤ 2*w*v.n1)
    (e2 : 3*(15*2^(s-3))*2 ≤ 2*w*v.n2)
    (e3 : 3*(15*2^(s-3))*k ≤ 2*w*v.n3) :
    Converter w W s cap := by
  intro i r a ha hm hb hr
  let p := i • packets W v
  have le : r.card • kit W k ≤ p+a :=
    (kit_le (reserve_count hw hb e0) (reserve_count hw hb e1)
      (reserve_count hw hb e2) (reserve_count hw hb e3)).trans (by simp [p])
  have bound (x) (hx : x ∈ p+a) : 0 < x ∧ x ≤ W := by
    rcases mem_add.mp hx with h|h
    · have H := st.1
      have e : x ∈ packets W v := mem_of_mem_nsmul h
      simp only [packets,mem_add,mem_replicate] at e
      omega
    exact ha _ h
  refine ⟨p,?_,fun x hx => (bound x hx).2,
    packFlex (kit_flex st.1 hk) le bound (fun x hx => by have := hr x hx;omega) ?_⟩
  · unfold p
    rw [supply_mul,packetPop st.1]
    exact st.2.2.groups i
  · have he : (packets W v).sum = 15*2^(s-3) := by simpa [packets] using st.mass
    unfold p;rw [sum_add,sum_nsmul,smul_eq_mul,he];exact hm

lemma core31 (w : ℕ) (hw : 5400 ≤ w) (hu : w < 7600) : Core w 31 12 := by
  have e := Nat.mul_le_mul hu.le hu.le
  refine ⟨by omega,by decide,by decide,?_,?_,by omega,?_,?_⟩
  · rw [mul_assoc];unfold mass;omega
  · unfold mass; norm_num;omega
  · apply converter (k := 20) Primer62 <;> norm_num <;> omega
  · apply converter (k := 20) Primer61 <;> norm_num <;> omega

lemma core37 (w : ℕ) (hw : 7600 ≤ w) (hu : w < 65536) : Core w 37 12 := by
  have e := Nat.mul_le_mul hu.le hu.le
  refine ⟨by omega,by decide,by decide,?_,?_,by omega,?_,?_⟩
  · rw [mul_assoc];unfold mass;omega
  · unfold mass; norm_num;omega
  · apply converter (k := 24) Primer74 <;> norm_num <;> omega
  · apply converter (k := 24) Primer73 <;> norm_num <;> omega

end Cup.Large
