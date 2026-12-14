import MarkBand
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {H J : ℝ}

def SquareFault (p c : ℕ) : Prop :=
  2 ≤ c ∧ c ≤ p ∧ (p*c-32).Prime ∧ (¬c.Prime ∨ c^2 ≤ p)

lemma MarkUp.fault (h : MarkUp H i) (w : LogWindow B J H) (hf : FastControl B)
    (hh : SquareFault (joint i) c) :
    ∃ k, MarkDown J k ∧ LargestAt (joint i) k ∧ a k = joint i * c := by
  have hi := h.1
  have hs := joint_spec (by omega : 2 ≤ i)
  have hp := hs.2.1
  obtain ⟨hl,hf'⟩ := h.log_floor
  have hp' := (h.high w hf).1
  have hb : B^10 ≤ joint i := by
    apply le_of_lg hp.pos
    rw [lg_pow]; norm_num; exact w.base.trans hp'.le
  have hb' := hf.1
  have h35 : 35 < joint i := by
    have hh := (Nat.pow_lt_pow_right (by omega : 1 < B) (by decide : 1 < 10))
    rw [pow_one] at hh
    omega
  obtain ⟨hc,hcp,hpr,hbad⟩ := hh
  have hy : joint i*c < a (i+1) := by
    have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2
    apply lt_of_lg (by omega)
    rw [lg_prod hp.pos (by omega)]
    linarith [lg_le (by omega : 0 < c) hcp]
  have he : joint i*c-32+32 = joint i*c := by
    have := hpr.two_le
    omega
  obtain ⟨k,hk,hki,hke⟩ := saturated hs.1 hp hs.2.2.1 hpr
    (by rw [he]; exact dvd_mul_right _ _) (by rwa [he])
  rw [he] at hke
  have hk3 : 3 ≤ k := by
    have := Nat.le_mul_of_pos_right (joint i) (by omega : 0 < c)
    by_contra! hle
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · have : a 1 = 34 := rfl
      omega
    have : a 2 = 35 := rfl
    omega
  have ht : BadTerm (joint i) k c := by
    refine ⟨hp,hk3,hke,hc,(Nat.pow_le_pow_left hcp _).trans
      (Nat.pow_le_pow_right hp.pos (by decide)),?_⟩
    exact hbad
  have hg := ht.largest hcp
  exact ⟨k,w.bad_down hf ht hp' hl hcp,hg,hke⟩

def BandSource (B : ℕ) (J : ℝ) (p : ℕ) : Prop :=
  ∃ H : ℝ, LogWindow B J H ∧ ∃ i, MarkUp H i ∧ joint i = p

def BandFaults (B : ℕ) (J : ℝ) : Set (ℕ × ℕ) :=
  {z | BandSource B J z.1 ∧ SquareFault z.1 z.2}

lemma all_faults (hn : ¬Perm) (hf : FastControl B) (J : ℝ) :
    (BandFaults B J).Finite ∧ (BandFaults B J).ncard ≤ markCount J := by
  classical
  have he (z : ℕ × ℕ) (hz : z ∈ BandFaults B J) :
      ∃ k, MarkDown J k ∧ LargestAt z.1 k ∧ a k = z.1*z.2 := by
    obtain ⟨⟨H,w,i,hi,he⟩,hh⟩ := hz
    rw [← he] at hh ⊢
    exact hi.fault w hf hh
  choose! g hg using he
  have hm : Set.MapsTo g (BandFaults B J) {i | MarkDown J i} := fun z hz => (hg z hz).1
  have hi : Set.InjOn g (BandFaults B J) := by
    intro x hx y hy he
    obtain ⟨_,h1,h2⟩ := hg x hx
    obtain ⟨_,h3,h4⟩ := hg y hy
    rw [he] at h1 h2
    have hp := h1.unique h3
    apply Prod.ext hp
    apply Nat.eq_of_mul_eq_mul_left h1.1.pos
    rw [← h2,hp,h4]
  have hfin := marks_finite hn J
  exact ⟨Set.Finite.of_injOn hm hi hfin,
    Set.ncard_le_ncard_of_injOn g hm hi hfin⟩


def OneFault (p : ℕ) : Prop := ∀ c d : ℕ, SquareFault p c → SquareFault p d → c = d

lemma multi_bound (hn : ¬Perm) (hf : FastControl B) (P : Finset ℕ)
    (hP : ∀ p ∈ P, BandSource B J p ∧ ¬OneFault p) :
    2 * P.card ≤ markCount J := by
  classical
  have he (p : ℕ) (hp : p ∈ P) : ∃ c d : ℕ, SquareFault p c ∧ SquareFault p d ∧ c ≠ d := by
    have hh := (hP p hp).2
    unfold OneFault at hh
    push Not at hh
    exact hh
  choose! c d hh using he
  let S := P ×ˢ (Finset.univ : Finset Bool)
  let f (z : ℕ × Bool) := (z.1,if z.2 then c z.1 else d z.1)
  have hm : Set.MapsTo f ↑S (BandFaults B J) := by
    rintro ⟨p,b⟩ hz
    have hp := (Finset.mem_product.mp hz).1
    refine ⟨(hP p hp).1,?_⟩
    cases b
    · exact (hh p hp).2.1
    · exact (hh p hp).1
  have hi : Set.InjOn f ↑S := by
    rintro ⟨p,b⟩ hx ⟨q,b'⟩ hy he
    have hp := (Finset.mem_product.mp hx).1
    have he' := congrArg Prod.fst he
    change p = q at he'
    subst q
    have hne := (hh p hp).2.2
    change c p ≠ d p at hne
    cases b <;> cases b' <;> simp_all only [f,Prod.mk.injEq,if_true,Bool.false_eq_true,if_false] <;> grind
  obtain ⟨hfin,hbd⟩ := all_faults hn hf J
  have hle := (Set.ncard_le_ncard_of_injOn f hm hi hfin).trans hbd
  rw [Set.ncard_coe_finset] at hle
  simpa [S,Finset.card_product,mul_comm] using hle

#print axioms all_faults
#print axioms multi_bound

