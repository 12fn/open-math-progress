import DP
open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R1 Finset Real Filter Topology
namespace HeightSwitch.Wide
noncomputable section
namespace Lattice
open _root_.HeightSwitch.Wide.Bounds

/-! ## Continued fraction parameters for the finite sieve -/

structure Step where
  u : ℕ
  v : ℕ
  prevNum : ℕ
  prevDen : ℕ
  num : ℕ
  den : ℕ
  sign : ℤ

def Step.next (c : Step) : Step :=
  let k := c.u / c.v
  ⟨c.v,c.u%c.v,c.num,c.den,c.prevNum+k*c.num,c.prevDen+k*c.den,-c.sign⟩

def initial : Step := ⟨S.toNat,leftS.lo.toNat,0,1,1,0,1⟩

def Step.inv (c : Step) := c.sign*c.prevDen
def guessRoot (n : ℕ) : ℕ → ℕ
  | 0 => let k := n.log2/2+1; (2^(k/64))^64 * 2^(k%64)
  | i+1 =>
    let x := guessRoot n i
    min x ((x+n/x)/2)

def Step.last (c : Step) := c.den-1

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*leftS.lo-M*S) 0 * (B:ℤ)

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*rightS.hi-M*S) 0 * (B:ℤ)

def bit (m mask k : ℕ) := ((mask >>> (k%m))%2 == 1)
def passes (k : ℕ) : Bool :=
  bit 64 144680414395695635 k &&
  bit 63 288872697407275667 k &&
  bit 65 20863489977805260307 k &&
  bit 11 571 k &&
  bit 17 107287 k &&
  bit 19 199411 k &&
  bit 23 340831 k &&
  bit 29 332473075 k &&
  bit 31 303908791 k

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  let r := guessRoot k 17
  !passes k || decide (k < A ∨ B < k ∨ r^2 < k ∧ k < (r+1)^2)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

def band (A B p M : ℕ) (v : ℤ) : Bool :=
  let lo := lower p M B
  let hi := upper p M B
  let D := 2*(A:ℤ)
  let l := -((-lo)/S)
  let m := ((D*hi+p*S)/(D*S)+1-l).toNat
  decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lo ∧
    D*hi+p*S < (l+m)*D*S) && clearRun A B M v l m

def scan (c : Step) (A : ℕ) : ℕ → ℕ
  | 0 => A
  | j+1 =>
    if c.last < A then scan c.next A j
    else if band A c.last c.num c.den c.inv then scan c.next (c.last+1) j
    else A

def after : ℕ → Step
  | 0 => initial
  | n+1 => (after n).next

def start : ℕ → ℕ
  | 0 => 103^2
  | n+1 => (after n).last+1


def limit := 18*(10^204)^10*10^7+1

lemma covered : 18*(10^249)^2*10 < limit := by decide +kernel
lemma deep : 18*(10^204)^10*10^7 < limit := by decide +kernel

lemma bit_ok (m mask : ℕ) (hm : 0 < m) (h : ∀ i : Fin m, bit m mask (i.val^2) = true)
    (L : ℕ) : bit m mask (L^2) = true := by
  have hs := h ⟨L%m, Nat.mod_lt _ hm⟩
  unfold bit at hs ⊢
  rw [Nat.pow_mod L 2 m]
  exact hs

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
lemma square_ok (L : ℕ) : passes (L^2) = true := by
  unfold passes
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨bit_ok 64 144680414395695635 (by decide) (by decide +kernel) L,
    bit_ok 63 288872697407275667 (by decide) (by decide +kernel) L⟩,
    bit_ok 65 20863489977805260307 (by decide) (by decide +kernel) L⟩,
    bit_ok 11 571 (by decide) (by decide +kernel) L⟩,
    bit_ok 17 107287 (by decide) (by decide +kernel) L⟩,
    bit_ok 19 199411 (by decide) (by decide +kernel) L⟩,
    bit_ok 23 340831 (by decide) (by decide +kernel) L⟩,
    bit_ok 29 332473075 (by decide) (by decide +kernel) L⟩,
    bit_ok 31 303908791 (by decide) (by decide +kernel) L⟩

lemma clearRun_spec {A B M : ℕ} {v d : ℤ} {j : ℕ} (ht : clearRun A B M v d j = true)
    (u : ℤ) (hl : d ≤ u) (hu : u < d+j) : clearAt A B M v u = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [clearRun,Bool.and_eq_true] at ht
    rcases lt_or_eq_of_le (show u ≤ d+j by omega) with h|rfl
    · exact ih ht.1 h
    · exact ht.2

lemma excluded {A B p M L n : ℕ} {v : ℤ} (hl : A ≤ L^2) (hr : L^2 ≤ B) (hM : B < M)
    (hv : (v*p)%M = 1%M)
    (he : clearAt A B M v (p*(L:ℤ)^2-M*n) = true) : False := by
  have hp : v*p ≡ 1 [ZMOD (M:ℤ)] := hv
  have ht : (p:ℤ)*(L:ℤ)^2-M*n ≡ (p:ℤ)*(L:ℤ)^2 [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd,sub_sub_cancel]
    exact dvd_mul_right _ _
  have heq : v*(p*(L:ℤ)^2-M*n) ≡ (L:ℤ)^2 [ZMOD (M:ℤ)] := by
    apply (ht.mul_left v).trans
    rw [← mul_assoc]
    simpa using hp.mul_right ((L:ℤ)^2)
  have hb := hr
  have hlt : (L:ℤ)^2 < M := by exact_mod_cast hb.trans_lt hM
  have hval : (v*(p*(L:ℤ)^2-M*n)%M).toNat = L^2 := by
    rw [heq, Int.emod_eq_of_lt (by positivity) hlt,← Int.natCast_pow,Int.toNat_natCast]
  unfold clearAt at he
  simp only [hval,square_ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at he
  rcases he with h|h|h
  · exact h.not_ge (hl)
  · exact h.not_ge hb
  · have hh : guessRoot (L^2) 17 < L := lt_of_not_ge (fun hle => h.1.not_ge (Nat.pow_le_pow_left hle 2))
    exact h.2.not_ge (Nat.pow_le_pow_left hh 2)

def Threat (s q : ℝ) (L : ℕ) : Prop :=
  ∃ n : ℕ, n ≤ L^2 ∧ 0 < (L:ℝ)^2-s*n-q ∧ 2*(L:ℝ)^2*((L:ℝ)^2-s*n-q) ≤ 1

lemma band_impossible {A B p M L n : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true)
    (h₁ : lower p M B ≤ ((p:ℤ)*L^2-M*n)*S)
    (h₂ : (2*(A:ℤ))*(((p:ℤ)*L^2-M*n)*S) ≤ (2*(A:ℤ))*upper p M B+p*S) : False := by
  let D := 2*(A:ℤ)
  let l := -((-lower p M B)/S)
  let m := ((D*upper p M B+p*S)/(D*S)+1-l).toNat
  let d := (p:ℤ)*L^2-M*n
  have hp : (0:ℤ) < S := by exact_mod_cast S_pos
  have hd : 0 < D := by dsimp [D]; positivity
  change (decide (B < M ∧ (v*p)%M = 1%M ∧ (l-1)*S < lower p M B ∧
    D*upper p M B+p*S < (l+m)*D*S) && clearRun A B M v l m) = true at ht
  rw [Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hM,hv,ha,hb⟩,hc⟩ := ht
  have hd1 : l ≤ d := by
    have hu : l-1 < d := lt_of_mul_lt_mul_right (ha.trans_le h₁) hp.le
    exact Int.sub_one_lt_iff.mp hu
  have hd2 : d < l+m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hd hp).le
    rw [← mul_assoc (l+m:ℤ),show d*(D*S) = D*(d*S) by ring]
    exact lt_of_le_of_lt h₂ hb
  exact excluded hl hr hM hv (clearRun_spec hc d hd1 hd2)

lemma mul_interval {a b x y N : ℝ} (ha : a ≤ x) (hb : x ≤ b) (hy : 0 ≤ y) (hn : y ≤ N) :
    min a 0*N ≤ x*y ∧ x*y ≤ max b 0*N := by
  constructor
  · exact (mul_le_mul_of_nonpos_left hn (min_le_right a 0)).trans
      (mul_le_mul_of_nonneg_right ((min_le_left a 0).trans ha) hy)
  · exact (mul_le_mul_of_nonneg_right (hb.trans (le_max_left b 0)) hy).trans
      (mul_le_mul_of_nonneg_left hn (le_max_right b 0))

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hn.trans (hr)
  have ha : (A:ℝ) ≤ (L:ℝ)^2 := by exact_mod_cast hl
  have hp := Nat.cast_nonneg (α := ℝ) p
  have h₁ := mul_interval
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.1 hp) (le_refl ((M:ℝ)*S)))
    (sub_le_sub (mul_le_mul_of_nonneg_left hs.2 hp) (le_refl ((M:ℝ)*S)))
    (Nat.cast_nonneg (α := ℝ) n) hn'
  have h₂ := add_le_add (mul_le_mul_of_nonneg_left hq.1 hp) h₁.1
  have h₃ := add_le_add (mul_le_mul_of_nonneg_left hq.2 hp) h₁.2
  have h₄ : 2*(A:ℝ)*((L:ℝ)^2-s*n-q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [ha]) hr0.le) hr1
  dsimp only [betweenS] at h₂ h₃
  have hS := S_pos
  apply band_impossible (n := n) hA hl hr ht
  · rw [← Int.cast_le (R := ℝ),lower]
    push_cast
    linear_combination h₂ + (p:ℝ)*(S:ℝ)*hr0.le
  · rw [← Int.cast_le (R := ℝ),upper]
    push_cast
    linear_combination 2*(A:ℝ)*h₃ + (p:ℝ)*(S:ℝ)*h₄

lemma scan_safe {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    (c : Step) (A fuel L : ℕ) (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 < scan c A fuel) :
    ¬ Threat s q L := by
  induction fuel generalizing c A with
  | zero => rw [scan] at hr; exact (hr.not_ge hl).elim
  | succ j ih =>
    rw [scan] at hr
    split at hr
    · exact ih c.next A hA hl hr
    · split at hr
      · rename_i ht
        rcases le_or_gt (L^2) c.last with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim

lemma threat_of_small {K : ℝ} (hk : 0 < K) (hm : IsMaxOn heightDensity (Set.Ioi 0) K)
    (h : ℕ) (hh : 100 < h) (hg : grid (K^2) h < 0.18) :
    Threat (K^2) (shiftQ (K^2)) (h+2) := by
  obtain ⟨_,hp,_,he,_⟩ := grid_facts hk hm h (by omega)
  have hs := (precise_scale hk hm).2
  unfold sHi at hs
  have hx : 0 < residual (K^2) (previous (K^2) h) h := by rw [he]; positivity
  refine ⟨previous (K^2) h,?_,?_,?_⟩
  · unfold residual at hx
    have ht : (previous (K^2) h:ℝ) ≤ ((h:ℝ)+2)^2 := by
      nlinarith only [hx,(shift_range hk hm).1,
        mul_le_mul_of_nonneg_right (scale_bounds hk hm).1 (Nat.cast_nonneg (α := ℝ)
          (previous (K^2) h)), Nat.cast_nonneg (α := ℝ) (previous (K^2) h)]
    exact_mod_cast ht
  · push_cast
    exact hx
  · push_cast
    change 2*((h:ℝ)+2)^2*residual (K^2) (previous (K^2) h) h ≤ _
    rw [he]
    unfold grid at hg
    linarith only [mul_le_mul_of_nonneg_left hg.le (sq_nonneg K),hs]

def Block (i j : ℕ) := start j ≤ scan (after i) (start i) (j-i)

instance (i j : ℕ) : Decidable (Block i j) := by unfold Block; infer_instance

def Safe (L i j : ℕ) : Prop := start i ≤ L^2 → L^2 < start j →
  ∀ s q : ℝ, Fits betweenS s → Fits ⟨leftQ.lo,rightQ.hi⟩ q → ¬ Threat s q L

lemma block_safe {i j : ℕ} (h : Block i j) (L : ℕ) : Safe L i j := by
  intro hl hr s q hs hq
  have hp : 0 < start i := by cases i <;> simp [start]
  exact scan_safe hs hq (after i) (start i) (j-i) L hp hl (hr.trans_le h)

lemma Safe.join {i j k L : ℕ} (h : Safe L i j) (g : Safe L j k) : Safe L i k := by
  intro hl hr
  rcases lt_or_ge (L^2) (start j) with ht|ht
  · exact h hl ht
  · exact g ht hr

end Lattice
end
end HeightSwitch.Wide
