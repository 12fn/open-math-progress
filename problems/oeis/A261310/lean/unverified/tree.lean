
end Cycle

def T (b n : ℕ) := n - (b+1)
def Large (b Q d i : ℕ) := 1 < g i ∧ X b ≤ Q^d * g i

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem no_large {Q d u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hn : ∀ i, u ≤ i → i < v → ¬ Large b Q d i) :
    Q^d * H v ≤ Q^d * (H u + 11*(v-u)) + (J v - J u)*X b := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    specialize ih (by omega) (fun i hi hiv => hn i hi (by omega))
    have hj := jmono huv
    rw [(h.hstep (hu.trans_le huv) hv).1, J, show v+1-u = v-u+1 by omega]
    split
    · rename_i hg
      have hh : Q^d * g v < X b := lt_of_not_ge (fun hq => hn v huv (by omega) ⟨hg,hq⟩)
      rw [show J v + 1 - J u = J v - J u + 1 by omega]
      nlinarith only [ih, hh, Nat.zero_le (Q^d)]
    · rename_i hg
      rw [Nat.add_zero (J v)]
      nlinarith only [ih, Nat.mul_le_mul_left (Q^d) (le_of_not_gt hg)]

theorem find_large {Q d N u v : ℕ} (hu : b < u) (huv : u ≤ v) (hv : v ≤ n)
    (hq : 12*(K b n+1) < Q) (hd : d ≤ N)
    (hc : Q^N * (11*T b n + 20) ≤ X b)
    (hl : (K b n+1)*X b + Q^d*H u < Q^d*(H v+10)) :
    ∃ i, u ≤ i ∧ i < v ∧ Large b Q d i := by
  by_contra! hn
  have h₁ := h.no_large hu huv hv hn
  have hk : J v - J u ≤ K b n := by
    have := jmono hv
    have := jmono (show b+1 ≤ u from hu)
    unfold K
    omega
  have ht : v-u ≤ T b n := by unfold T; omega
  have h₂ := (Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < Q by omega) hd)
    (show 11*(v-u)+10 ≤ 11*T b n+20 by omega)).trans hc
  nlinarith only [hl, h₁, h₂, Nat.mul_le_mul_right (X b) hk]

theorem inside {Q N i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hq : 12*(K b n+1) < Q) (hc : Q^N * (11*T b n + 20) ≤ X b)
    (hx : Large b Q x i) (hy : Large b Q y j) (hxy : x+y+1 ≤ N) :
    ∃ t, i < t ∧ t < j ∧ Large b Q (x+y+1) t := by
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
  apply h.find_large (u := i+1) (v := j) (by omega) ij hi.le hq hxy hc
  rw [hd, Nat.mul_add]
  have hlt := Nat.mul_lt_mul_of_pos_right hq hp
  have hm' := Nat.mul_le_mul_left Q hm
  rw [pow_succ]
  nlinarith only [hlt, hm']

theorem first_two {Q N : ℕ} (hq : 12*(K b n+1) < Q)
    (hc : Q^N * (11*T b n + 20) ≤ X b) (hN : 2 ≤ N) :
    ∃ i j, b < i ∧ i < j ∧ j < n ∧ Large b Q 2 i ∧ Large b Q 1 j := by
  have hp : 0 < X b := by unfold X; omega
  have hs : H (b+1) = 10 := by rw [H, reset h.pos h.start]; unfold X; omega
  have he : X b ≤ H n := by
    have := h.lt
    rw [H, h.stop]
    unfold X
    omega
  have hh := Nat.mul_lt_mul_of_pos_right (show K b n+1 < Q by omega) hp
  have hj : (K b n+1)*X b + Q^1*H (b+1) < Q^1*(H n+10) := by
    rw [hs, pow_one]
    nlinarith only [hh, Nat.mul_le_mul_left Q he]
  obtain ⟨j, hbj, hjn, hgj⟩ := h.find_large (by omega) h.lt le_rfl hq (by omega) hc hj
  have hi : (K b n+1)*X b + Q^2*H (b+1) < Q^2*(H j+10) := by
    have hm := hgj.2.trans (Nat.mul_le_mul_left _ (h.hstep hbj hjn).2)
    rw [hs, pow_two]
    rw [pow_one] at hm
    nlinarith only [hh, Nat.mul_le_mul_left Q hm]
  obtain ⟨i, hbi, hij, hgi⟩ := h.find_large (by omega) hbj hjn.le hq hN hc hi
  exact ⟨i,j,hbi,hij,hjn,hgi,hgj⟩

end Cycle

open Finset

def square (M : ℕ) := Icc 1 M ×ˢ Icc 1 M
def triangle (M N x y : ℕ) := (square M).filter fun z =>
  Nat.Coprime z.1 z.2 ∧ (x+1)*z.1 + (y+1)*z.2 ≤ N+1

theorem mem_triangle {a b M N x y : ℕ} :
    (a,b) ∈ triangle M N x y ↔
      ((1 ≤ a ∧ a ≤ M) ∧ (1 ≤ b ∧ b ≤ M)) ∧
      Nat.Coprime a b ∧ (x+1)*a + (y+1)*b ≤ N+1 := by
  simp [triangle, square]

theorem tri_size (M N x y : ℕ) :
    (triangle M N x y).card ≤
      (triangle M N x (x+y+1)).card + (triangle M N (x+y+1) y).card + 1 := by
  let l : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (a+b,b)
  let r : ℕ × ℕ → ℕ × ℕ := fun (a,b) => (a,a+b)
  have hs : triangle M N x y ⊆ insert (1,1)
      ((triangle M N x (x+y+1)).image l ∪ (triangle M N (x+y+1) y).image r) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩, hp, ht⟩ := mem_triangle.mp hz
    rcases lt_trichotomy b a with h | h | h
    · apply mem_insert_of_mem
      apply mem_union_left
      refine mem_image.mpr ⟨(a-b,b), mem_triangle.mpr ⟨by omega,
        (Nat.coprime_sub_self_left h.le).mpr hp, ?_⟩, ?_⟩
      · nlinarith only [ht, congrArg (fun k => (x+1)*k) (Nat.sub_add_cancel h.le)]
      · simp [l, Nat.sub_add_cancel h.le]
    · subst b
      have := (Nat.coprime_self a).mp hp
      simp [this]
    · apply mem_insert_of_mem
      apply mem_union_right
      refine mem_image.mpr ⟨(a,b-a), mem_triangle.mpr ⟨by omega,
        (Nat.coprime_sub_self_right h.le).mpr hp, ?_⟩, ?_⟩
      · nlinarith only [ht, congrArg (fun k => (y+1)*k) (Nat.sub_add_cancel h.le)]
      · simp [r, Nat.add_sub_of_le h.le]
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))

theorem tri_empty {M N x y : ℕ} (h : N < x+y+1) :
    triangle M N x y = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨a,b⟩ hz
  obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, _, ht⟩ := mem_triangle.mp hz
  have := Nat.le_mul_of_pos_right (x+1) ha
  have := Nat.le_mul_of_pos_right (y+1) hb
  omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem divide {Q N : ℕ} (hq : 12*(K b n+1) < Q)
    (hc : Q^N * (11*T b n + 20) ≤ X b) (M : ℕ)
    {i j x y : ℕ} (lo : b < i) (ij : i < j) (hi : j < n)
    (hx : Large b Q x i) (hy : Large b Q y j) :
    (triangle M N x y).card + 1 + J i ≤ J j := by
  induction len : j-i using Nat.strong_induction_on generalizing i j x y with
  | h len ih =>
    by_cases hxy : x+y+1 ≤ N
    · obtain ⟨t, hit, htj, ht⟩ := h.inside lo ij hi hq hc hx hy hxy
      have hl := ih (t-i) (by omega) lo hit (htj.trans hi) hx ht rfl
      have hr := ih (j-t) (by omega) (lo.trans hit) htj hi ht hy rfl
      have := tri_size M N x y
      omega
    · rw [tri_empty (by omega : N < x+y+1), card_empty]
      have hh := jmono (show i+1 ≤ j from ij)
      rw [J, if_pos hx.1] at hh
      omega

theorem jump_tree {Q N : ℕ} (hq : 12*(K b n+1) < Q)
    (hc : Q^N * (11*T b n + 20) ≤ X b) (hN : 2 ≤ N) (M : ℕ) :
    (triangle M N 2 1).card + 2 ≤ K b n := by
  obtain ⟨i,j,hbi,hij,hjn,hx,hy⟩ := h.first_two hq hc hN
  have := h.divide hq hc M hbi hij hjn hx hy
  have hj := jmono (show j+1 ≤ n from hjn)
  rw [J, if_pos hy.1] at hj
  have := jmono (show b+1 ≤ i from hbi)
  unfold K
  omega

end Cycle

theorem sum_floor (M k : ℕ) (hk : 2 ≤ k) :
    4*k*(∑ d ∈ Ico 2 (k+1), (M/d)^2) + 4*M^2 ≤ 3*k*M^2 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
    have h := Nat.div_mul_le_self M 2
    nlinarith only [Nat.mul_le_mul h h]
  | succ k hk ih =>
    rw [sum_Ico_succ_top (show 2 ≤ k+1 by omega)]
    have hh := Nat.div_mul_le_self M (k+1)
    have hq : k*(k+1)*(M/(k+1))^2 ≤ M^2 := by
      have h1 := Nat.mul_le_mul_right ((M/(k+1))^2)
        (Nat.mul_le_mul_right (k+1) (Nat.le_succ k))
      nlinarith only [h1, Nat.mul_le_mul hh hh]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
    nlinarith only [Nat.mul_le_mul_left (k+1) ih, hq]

theorem sq_card (M : ℕ) : (square M).card = M^2 := by
  simp [square, Nat.card_Icc, pow_two]

def multiples (M d : ℕ) :=
  (square (M/d)).image (fun z => (d*z.1, d*z.2))

theorem cover {M N : ℕ} (hM : 5*M ≤ N+1) :
    square M ⊆ triangle M N 2 1 ∪ (Ico 2 (M+1)).biUnion (multiples M) := by
  rintro ⟨a,b⟩ hab
  have hh : (1 ≤ a ∧ a ≤ M) ∧ (1 ≤ b ∧ b ≤ M) := by
    simpa [square] using hab
  by_cases h : a.Coprime b
  · exact mem_union_left _ (mem_triangle.mpr ⟨hh,h,by omega⟩)
  let d := a.gcd b
  have hd : 2 ≤ d := by
    have hd1 : d ≠ 1 := h
    have hd2 : 0 < d := Nat.gcd_pos_of_pos_left _ hh.1.1
    omega
  have ha : d ∣ a := Nat.gcd_dvd_left _ _
  have hb : d ∣ b := Nat.gcd_dvd_right _ _
  have hda := Nat.le_of_dvd hh.1.1 ha
  have hdb := Nat.le_of_dvd hh.2.1 hb
  apply mem_union_right
  refine mem_biUnion.mpr ⟨d, mem_Ico.mpr ⟨hd,by omega⟩, ?_⟩
  unfold multiples
  refine mem_image.mpr ⟨(a/d,b/d), ?_, ?_⟩
  · simp only [square, mem_product, mem_Icc]
    exact ⟨⟨Nat.div_pos hda (by omega), Nat.div_le_div_right hh.1.2⟩,
           ⟨Nat.div_pos hdb (by omega), Nat.div_le_div_right hh.2.2⟩⟩
  · simp [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]

theorem tri_lower {M N : ℕ} (hm : 2 ≤ M) (hM : 5*M ≤ N+1) :
    M^2 ≤ 4*(triangle M N 2 1).card := by
  have hs : ((Ico 2 (M+1)).biUnion (multiples M)).card ≤
      ∑ d ∈ Ico 2 (M+1), (M/d)^2 := by
    apply card_biUnion_le.trans
    apply Finset.sum_le_sum
    intro d _
    exact card_image_le.trans (sq_card _).le
  have hh := (card_le_card (cover hM)).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left hs _))
  rw [sq_card] at hh
  have hf := sum_floor M M hm
  have hp : 0 < M := by omega
  have he := Nat.le_of_mul_le_mul_left
    (show M * (4*(∑ d ∈ Ico 2 (M+1), (M/d)^2)) ≤ M * (3*M^2) by
      nlinarith only [hf, Nat.zero_le (M^2)]) hp
  omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem quadratic {Q M : ℕ} (hq : 12*(K b n+1) < Q) (hm : 2 ≤ M)
    (hc : Q^(5*M) * (11*T b n + 20) ≤ X b) :
    M^2 + 8 ≤ 4*K b n := by
  have := h.jump_tree hq hc (by omega) M
  have := tri_lower hm (show 5*M ≤ 5*M+1 by omega)
  omega

theorem jump_lower (hcomp : ¬ (X n).Prime) :
    X b < (12*(K b n+1)+1)^(20*((K b n).sqrt+1)+4) := by
  let k := K b n
  let Q := 12*(k+1)+1
  let M := 2*(k.sqrt+1)
  have hq : 12*(K b n+1) < Q := Nat.lt_succ_self _
  have hm : 2 ≤ M := by unfold M; omega
  have hp : 0 < X b := by unfold X; omega
  have hsq : 4*k < M^2 := by
    unfold M
    have hlt : k < (k.sqrt+1)^2 := Nat.sqrt_lt'.mp (by omega)
    nlinarith only [hlt]
  have hh : X b < Q^(5*M) * (11*T b n+20) := by
    by_contra! hn
    have := h.quadratic hq hm hn
    unfold k at hsq
    omega
  have ht : T b n ≤ (k+1)*B b := h.time_bound hcomp
  have hb1 : 1 ≤ B b := Nat.le_sqrt.mpr (by omega)
  have htt : 11*T b n + 20 ≤ 31*(k+1)*B b := by
    nlinarith only [ht, hb1, Nat.zero_le (k*B b)]
  have hbb : B b * B b ≤ 12 * X b := by
    have hs : B b * B b ≤ 11 * X b + 10 := Nat.sqrt_le _
    have := h.pos
    unfold X at *
    omega
  have hQ : 12*(31*(k+1))^2 ≤ Q^4 := by
    unfold Q
    ring_nf
    omega
  have hle := hh.trans_le (Nat.mul_le_mul_left _ htt)
  apply Nat.lt_of_mul_lt_mul_left (a := X b)
  calc
    X b * X b < (Q^(5*M)*(31*(k+1)*B b)) * (Q^(5*M)*(31*(k+1)*B b)) :=
      Nat.mul_lt_mul_of_lt_of_lt hle hle
    _ = Q^(5*M+5*M)*(31*(k+1))^2*(B b * B b) := by rw [pow_add]; ring
    _ ≤ Q^(5*M+5*M)*(31*(k+1))^2*(12*X b) := Nat.mul_le_mul_left _ hbb
    _ = X b * (Q^(5*M+5*M)*(12*(31*(k+1))^2)) := by ring
    _ ≤ X b * (Q^(5*M+5*M)*Q^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ)
    _ = X b * Q^(20*(k.sqrt+1)+4) := by
      rw [← pow_add, show 5*M+5*M+4 = 20*(k.sqrt+1)+4 by unfold M; omega]

end Cycle
