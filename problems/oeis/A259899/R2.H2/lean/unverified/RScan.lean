import RBounds
namespace HeightSwitch.Rapid.Fast
open Finset OMA.S_oeis_a259899
open HeightSwitch.Lattice (Step Threat threat_of_small mul_interval)
open Data

def bit (m b x : ℕ) : Bool := decide ((b / 2^(x%m))%2 = 1)
def full (m b : ℕ) : Bool := (List.range m).all fun v => bit m b (v^2)

lemma square_bit {m b : ℕ} (hm : 0 < m) (hf : full m b = true) (L : ℕ) :
    bit m b (L^2) = true := by
  unfold full at hf
  have hu := List.all_eq_true.mp hf (L%m) (List.mem_range.mpr (Nat.mod_lt L hm))
  have hh : (L%m)^2 % m = L^2 % m := by simp [pow_two,Nat.mul_mod_mod,Nat.mod_mul_mod]
  simpa only [bit,hh] using hu

def masks (x : ℕ) :=
  bit 64 144680414395695635 x &&
  bit 63 288872697407275667 x &&
  bit 55 615814660213299 x &&
  bit 221 1902691931378299041757545416576313148667104431336290058356702519827 x &&
  bit 19 199411 x &&
  bit 23 340831 x &&
  bit 29 332473075 x &&
  bit 31 303908791 x &&
  bit 37 96068509339 x &&
  bit 41 1870503675703 x &&
  bit 43 3678700564051 x &&
  bit 47 4626135339999 x &&
  bit 53 5310023542746835 x &&
  bit 59 156326468341437115 x &&
  bit 61 1662926210933060155 x &&
  bit 67 61808106872519771731 x &&
  bit 71 20052041432995567487 x &&
  bit 73 9059857384996697084767 x &&
  bit 79 89932533647391829339959 x

lemma square_masks (L : ℕ) : masks (L^2) = true := by
  simp only [masks,Bool.and_eq_true]
  repeat' first | constructor | exact square_bit (by decide) (by decide +kernel) L

def clearAt (A B M : ℕ) (v d : ℤ) : Bool :=
  let k := (v*d % M).toNat
  if k < A ∨ B < k then true else
    !(masks k)

def clearRun (A B M : ℕ) (v d : ℤ) : ℕ → Bool
  | 0 => true
  | j+1 => clearRun A B M v d j && clearAt A B M v (d+j)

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

  simp only [clearAt,hval,hl.not_gt,hr.not_gt,or_self,if_false,square_masks,Bool.not_true,
    Bool.false_eq_true] at he


noncomputable section
variable [Data] [Precision]
def initial : Step := ⟨S.toNat,sl.toNat,0,1,1,0,1⟩

def lower (p M B : ℕ) : ℤ :=
  p*leftQ.lo + min (p*sl-M*S) 0 * (B:ℤ)

def upper (p M B : ℕ) : ℤ :=
  p*rightQ.hi + max (p*su-M*S) 0 * (B:ℤ)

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
    if (c.den-1) < A then scan c.next A j
    else if band A (c.den-1) c.num c.den c.inv then scan c.next ((c.den-1)+1) j
    else A


def limit (fuel : ℕ) := scan initial (103^2) fuel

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

lemma threat_impossible {s q : ℝ} (hs : Fits betweenS s) (hq : Fits ⟨leftQ.lo,rightQ.hi⟩ q)
    {A B p M L : ℕ} {v : ℤ} (hA : 0 < A) (hl : A ≤ L^2) (hr : L^2 ≤ B)
    (ht : band A B p M v = true) (he : Threat s q L) : False := by
  obtain ⟨n,hn,hr0,hr1⟩ := he
  have hn' : (n:ℝ) ≤ (B:ℝ) := by exact_mod_cast hn.trans hr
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
        rcases le_or_gt (L^2) (c.den-1) with h|h
        · exact threat_impossible hs hq hA hl h ht
        · exact ih c.next _ (Nat.succ_pos _) h hr
      · exact (hr.not_ge hl).elim



def state : ℕ → Step
  | 0 => initial
  | n+1 => (state n).next

def cut (i : ℕ) := max (103^2) (state i).prevDen
def OK (i len : ℕ) := cut (i+len) ≤ scan (state i) (cut i) len
instance (i len : ℕ) : Decidable (OK i len) := by unfold OK; infer_instance

def UpTo (i : ℕ) := ∀ (s q : ℝ), Fits betweenS s → Fits ⟨leftQ.lo,rightQ.hi⟩ q →
  ∀ L : ℕ, 103 ≤ L → L^2 < cut i → ¬ Threat s q L

omit [Precision] in
lemma start : UpTo 0 := by
  intro s q hs hq L hL he
  have ht : cut 0 = 103^2 := rfl
  rw [ht] at he
  exact False.elim (he.not_ge (Nat.pow_le_pow_left hL 2))

lemma more {i len : ℕ} (h : UpTo i) (he : OK i len) : UpTo (i+len) := by
  intro s q hs hq L hL hu
  rcases lt_or_ge (L^2) (cut i) with hl|hl
  · exact h s q hs hq L hL hl
  · exact scan_safe hs hq (state i) (cut i) len L
      (lt_of_lt_of_le (by decide : 0 < 103^2) (le_max_left _ _)) hl (hu.trans_le he)

end
end HeightSwitch.Rapid.Fast
