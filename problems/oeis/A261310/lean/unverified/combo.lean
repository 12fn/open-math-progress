
end Cycle

def Heavy (b Q d i : ℕ) := B b < g i ∧ X b ≤ Q^d * g i

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem heavy_no_large {Q d u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hn : ∀ i, u ≤ i → i < v → ¬ Heavy b Q d i) :
    Q^d * H v ≤ Q^d * (H u + 11*(v-u) + (J v - J u)*B b) + (L b v - L b u)*X b := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    specialize ih (by omega) (fun i hi hiv => hn i hi (by omega))
    have hj := mono_L b huv
    have hJ := jmono huv
    have hB : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
    rw [(h.hstep (hu.trans_le huv) hv).1, L, J, show v+1-u = v-u+1 by omega]
    by_cases hg : B b < g v
    · have hh : Q^d * g v < X b := lt_of_not_ge (fun hq => hn v huv (by omega) ⟨hg,hq⟩)
      rw [if_pos hg, if_pos (show 1 < g v by omega),
        show L b v + 1 - L b u = L b v - L b u + 1 by omega,
        show J v + 1 - J u = J v - J u + 1 by omega]
      nlinarith only [ih, hh, Nat.zero_le (Q^d), Nat.zero_le (Q^d * B b)]
    rw [if_neg hg, Nat.add_zero (L b v)]
    split
    · rw [show J v + 1 - J u = J v - J u + 1 by omega]
      nlinarith only [ih, Nat.zero_le (Q^d), Nat.mul_le_mul_left (Q^d) (le_of_not_gt hg)]
    · rename_i hu'
      rw [Nat.add_zero (J v)]
      nlinarith only [ih, Nat.mul_le_mul_left (Q^d) (le_of_not_gt hu')]

theorem heavy_find_large {Q d N u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hq : 12*(G b n+1) < Q) (hd : d ≤ N)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b)
    (hl : (G b n+1)*X b + Q^d*H u < Q^d*(H v+10)) :
    ∃ i, u ≤ i ∧ i < v ∧ Heavy b Q d i := by
  by_contra! hn
  have h₁ := h.heavy_no_large hu huv hv hn
  have hk : L b v - L b u ≤ G b n := by
    have := mono_L b hv
    have := mono_L b (show b+1 ≤ u from hu)
    unfold G
    omega
  have ht : v-u ≤ T b n := by unfold T; omega
  have hK : J v - J u ≤ K b n := by
    have := jmono hv
    have := jmono (show b+1 ≤ u from hu)
    unfold K
    omega
  have hbound : 11*(v-u)+(J v-J u)*B b+10 ≤ 11*T b n+K b n*B b+20 := by
    have := Nat.mul_le_mul_right (B b) hK
    omega
  have h₂ := (Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < Q by omega) hd)
    hbound).trans hc
  nlinarith only [hl, h₁, h₂, Nat.mul_le_mul_right (X b) hk]

theorem heavy_inside {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 12*(G b n+1) < Q) (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) (hxy : x+y+1 ≤ N) :
    ∃ t, i < t ∧ t < j ∧ Heavy b Q (x+y+1) t := by
  let D := H j - (H i + g i)
  have hp : 0 < X b := by unfold X; omega
  have hm : X b ≤ 12 * Q^(x+y) * D := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ Q^x * g i * (Q^y * g j) := Nat.mul_le_mul hx.2 hy.2
      _ = Q^(x+y) * (g i * g j) := by rw [pow_add]; ring
      _ ≤ Q^(x+y) * (12*X b * D) :=
        Nat.mul_le_mul_left _ ((h.separation lo ij hi).trans
          (Nat.mul_le_mul_right _ (h.size lo (ij.trans hi).le).2))
      _ = X b * (12 * Q^(x+y) * D) := by ring
  have hd : H j + 10 = H (i+1) + D := by
    have hz : H i + g i ≤ H j := by
      by_contra! hn
      have := h.separation lo ij hi
      rw [Nat.sub_eq_zero_of_le hn.le, Nat.mul_zero] at this
      exact (Nat.not_lt_of_ge this) (Nat.mul_pos (by have := hx.1; omega) (by have := hy.1; omega))
    have := (h.hstep lo (ij.trans hi)).1
    unfold D
    omega
  apply h.heavy_find_large (u := i+1) (v := j) (by omega) ij hi.le hq hxy hc
  rw [hd, Nat.mul_add]
  have hlt := Nat.mul_lt_mul_of_pos_right hq hp
  have hm' := Nat.mul_le_mul_left Q hm
  rw [pow_succ]
  nlinarith only [hlt, hm']

theorem heavy_first_two {Q N : ℕ} (hq : 12*(G b n+1) < Q)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b) (hN : 2 ≤ N) :
    ∃ i j, b < i ∧ i < j ∧ j < n ∧ Heavy b Q 2 i ∧ Heavy b Q 1 j := by
  have hp : 0 < X b := by unfold X; omega
  have hs : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have he : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hh := Nat.mul_lt_mul_of_pos_right (show G b n+1 < Q by omega) hp
  have hj : (G b n+1)*X b + Q^1*H (b+1) < Q^1*(H n+10) := by
    rw [hs, pow_one]
    nlinarith only [hh, Nat.mul_le_mul_left Q he]
  obtain ⟨j, hbj, hjn, hgj⟩ := h.heavy_find_large (by omega) h.lt le_rfl hq (by omega) hc hj
  have hi : (G b n+1)*X b + Q^2*H (b+1) < Q^2*(H j+10) := by
    have hm := hgj.2.trans (Nat.mul_le_mul_left _ (h.hstep hbj hjn).2)
    rw [hs, pow_two]
    rw [pow_one] at hm
    nlinarith only [hh, Nat.mul_le_mul_left Q hm]
  obtain ⟨i, hbi, hij, hgi⟩ := h.heavy_find_large (by omega) hbj hjn.le hq hN hc hi
  exact ⟨i,j,hbi,hij,hjn,hgi,hgj⟩

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem heavy_divide {Q N : ℕ} (hq : 12*(G b n+1) < Q)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : Heavy b Q x i) (hy : Heavy b Q y j) :
    (triangle M N x y).card + 1 + L b i ≤ L b j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · obtain ⟨t, hit, htj, ht⟩ := h.heavy_inside lo ij hi hq hc hx hy hxy
      have hl := ih (t-i) (by omega) lo hit (htj.trans hi) hx ht rfl
      have hr := ih (j-t) (by omega) (lo.trans hit) htj hi ht hy rfl
      have := tri_size M N x y
      omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := mono_L b (show i+1 ≤ j from ij)
      rw [L, if_pos hx.1] at hh
      omega

theorem heavy_jump_tree {Q N : ℕ} (hq : 12*(G b n+1) < Q)
    (hc : Q^N * (11*T b n + K b n * B b + 20) ≤ X b) (hN : 2 ≤ N) (M : ℕ) :
    (triangle M N 2 1).card + 2 ≤ G b n := by
  obtain ⟨i,j,hbi,hij,hjn,hx,hy⟩ := h.heavy_first_two hq hc hN
  have := h.heavy_divide hq hc M hbi hij hjn hx hy
  have hj := mono_L b (show j+1 ≤ n from hjn)
  rw [L, if_pos hy.1] at hj
  have := mono_L b (show b+1 ≤ i from hbi)
  unfold G
  omega

end Cycle

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem heavy_quadratic {Q M : ℕ} (hq : 12*(G b n+1) < Q) (hm : 2 ≤ M)
    (hc : Q^(5*M) * (11*T b n + K b n * B b + 20) ≤ X b) :
    M^2 + 8 ≤ 4*G b n := by
  have := h.heavy_jump_tree hq hc (by omega) M
  have := tri_lower hm (show 5*M ≤ 5*M+1 by omega)
  omega

theorem combined_bound (hcomp : ¬ (X n).Prime) :
    X b < 11532 * (K b n + 1)^2 *
      (12*(G b n+1)+1)^(20*((G b n).sqrt+1)) := by
  let k := G b n
  let Q := 12*(k+1)+1
  let M := 2*(k.sqrt+1)
  have hq : 12*(G b n+1) < Q := Nat.lt_succ_self _
  have hm : 2 ≤ M := by unfold M; omega
  have hsq : 4*k < M^2 := by
    unfold M
    have hlt : k < (k.sqrt+1)^2 := Nat.sqrt_lt'.mp (by omega)
    nlinarith only [hlt]
  have hh : X b < Q^(5*M) * (11*T b n + K b n * B b + 20) := by
    by_contra! hn
    have := h.heavy_quadratic hq hm hn
    unfold k at hsq
    omega
  have ht : T b n ≤ (K b n+1)*B b := h.time_bound hcomp
  have hb1 : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  have htt : 11*T b n + K b n * B b + 20 ≤ 31*(K b n+1)*B b := by
    nlinarith only [ht, hb1, Nat.zero_le (K b n*B b)]
  have hbb : B b * B b ≤ 12 * X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  have hle := hh.trans_le (Nat.mul_le_mul_left _ htt)
  apply Nat.lt_of_mul_lt_mul_left (a := X b)
  calc
    X b * X b < (Q^(5*M)*(31*(K b n+1)*B b)) * (Q^(5*M)*(31*(K b n+1)*B b)) :=
      Nat.mul_lt_mul_of_lt_of_lt hle hle
    _ = Q^(5*M+5*M)*(31*(K b n+1))^2*(B b * B b) := by rw [pow_add]; ring
    _ ≤ Q^(5*M+5*M)*(31*(K b n+1))^2*(12*X b) := Nat.mul_le_mul_left _ hbb
    _ = X b * (11532 * (K b n+1)^2 * Q^(20*(k.sqrt+1))) := by
      rw [show 5*M+5*M = 20*(k.sqrt+1) by unfold M; omega]
      ring

end Cycle
