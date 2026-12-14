import CutExit
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1
variable {A B U V W X Y Z q c l i j k m n e d r s t K C N p u v x y : ℕ}
variable {b D M : ℕ}
variable {H J R U₀ δ : ℝ}
variable {L : ℕ}
variable {F G H₁ J₁ : ℕ → ℕ} {R₁ : ℕ}
variable {Q T : ℕ → ℕ} {P : ℕ → ℕ → Prop}
variable {S : Finset ℕ} {H₂ : ℕ → ℕ}
variable {f g : ℕ → ℕ} {t₁ t₂ : ℕ → ℕ} {marks : ℕ → ℕ → ℕ}
variable {I : Finset (ℕ × ℕ)} {Z₁ : ℕ × ℕ → ℕ → ℕ} {P₁ : ℕ → ℕ → ℕ}
variable {E T₁ : Finset ℕ} {a₁ a₂ a₃ a₄ : ℕ}

def DownCut (U i : ℕ) : Prop :=
  2 ≤ i ∧ U < joint i ∧ joint (i+1) ≤ U ∧ a (i+1) = joint i * joint (i+1)

lemma CutWalk.left_down (h : CutWalk X Y U t u) (hs : SafeSweep E U t u)
    (hi : t < i) (hi' : i < u) (hup : UpCut U i) (he : joint i ∈ E) :
    ∃ j, t < j ∧ j < i ∧ DownCut U j ∧ Still (joint i) (j+1) i := by
  have hprior : ∃ k < i, UpCut U k ∧ joint k = joint i := by
    by_contra! hn
    exact hs _ he i hi hi' (Or.inl ⟨hup,rfl,hn⟩)
  obtain ⟨k,hki,hk,hke⟩ := hprior
  have hn := (h.low.trans_lt (h.mid i hi hi').1).ne
  obtain ⟨j,htj,hji,hne,hrest⟩ := final_before (P := fun j => joint j ≠ joint i) hn hi
  have still : Still (joint i) (j+1) i := by
    intro v hv hv'
    rcases hv'.eq_or_lt with rfl|hlt
    · rfl
    exact of_not_not (hrest _ hv hlt)
  have hj := still (j+1) le_rfl hji
  have hk' : k < j := by
    by_contra! hle
    have ha := still (k+1) (by omega) hki
    exact hk.2.2.1.not_ge (ha.le.trans hup.2.1)
  have heq := h.prod j htj (hji.trans hi') (by rwa [hj])
  have hdiv := (joint_spec (Nat.le_succ_of_le (h.start.trans htj))).2.2.1
  have hdp : joint k ∣ a (j+1) := by rw [hke,← hj]; exact hdiv
  have hle := later_ge hk.1 (by omega : k+1 ≤ j+1) (joint_spec hk.1).2.1
    (joint_spec hk.1).2.2.1 hdp
  rw [hk.2.2.2,heq,hj,hke,mul_comm (joint j)] at hle
  have hgt := hk.2.2.1.trans_le (Nat.le_of_mul_le_mul_left hle (joint_spec hup.1).2.1.pos)
  have ht : t < j := htj.lt_of_ne (fun he => by
    rw [← he] at hgt
    exact hgt.not_ge (h.low.trans h.base))
  exact ⟨j,ht,hji,⟨h.start.trans htj,hgt,hj.le.trans hup.2.1,heq⟩,still⟩

#print axioms CutWalk.left_down

lemma CutWalk.right_down (h : CutWalk X Y U t u) (hs : SafeSweep E U t u)
    (hi : t < i) (hi' : i < u) (hup : UpCut U i) (he : joint (i+1) ∈ E) :
    ∃ j, i < j ∧ j < u ∧ DownCut U j ∧ Still (joint (i+1)) (i+1) j := by
  have hafter : ∃ k > i, UpCut U k ∧ joint (k+1) = joint (i+1) := by
    by_contra! hn
    exact hs _ he i hi hi' (Or.inr ⟨hup,rfl,hn⟩)
  obtain ⟨k,hik,hk,hke⟩ := hafter
  have hx := ((h.wall i hi hi' hup).trans_lt h.high).ne
  have hlt : i+1 < u := lt_of_le_of_ne hi' (fun h => hx (congrArg joint h))
  have hex : ∃ j > i, joint (j+1) ≠ joint (i+1) :=
    ⟨u-1,by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]; exact hx.symm⟩
  obtain ⟨hij,hne⟩ := Nat.find_spec hex
  have hju := Nat.find_min' hex (show i < u-1 ∧ joint (u-1+1) ≠ joint (i+1) from
    ⟨by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]; exact hx.symm⟩)
  set j := Nat.find hex
  have still : Still (joint (i+1)) (i+1) j := by
    intro v hv hv'
    rcases hv.eq_or_lt with rfl|hlt'
    · rfl
    by_contra hh
    have hle : j ≤ v-1 := Nat.find_min' hex ⟨by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩
    omega
  have hj := still j hij le_rfl
  have hjk : j < k := by
    by_contra! hle
    exact hup.2.2.1.not_ge ((still k hik hle).ge.trans hk.2.1)
  have hj' := h.start.trans (hi.trans hij).le
  have heq := h.prod j (hi.trans hij).le (by omega) (by rw [hj]; exact hne.symm)
  have hdp : joint j ∣ a (k+1) := by rw [hj,← hke,hk.2.2.2]; exact dvd_mul_left _ _
  have hle := later_ge hj' (by omega : j+1 ≤ k+1) (joint_spec hj').2.1
    (joint_spec hj').2.2.1 hdp
  rw [heq,hk.2.2.2,hke,← hj,mul_comm (joint k)] at hle
  have hlo := (Nat.le_of_mul_le_mul_left hle (joint_spec hj').2.1.pos).trans hk.2.1
  exact ⟨j,hij,by omega,⟨hj',hup.2.2.1.trans_eq hj.symm,hlo,heq⟩,still⟩

#print axioms CutWalk.right_down

lemma CutWalk.before_high (h : CutWalk X Y U t u)
    (hi : t < i) (hi' : i ≤ u) (hgt : U < joint i) :
    ∃ j, t < j ∧ j < i ∧ UpCut U j ∧ ∀ k, j < k → k ≤ i → U < joint k := by
  have hlt : t+1 < i := lt_of_le_of_ne hi (by intro he; rw [← he] at hgt; exact hgt.not_ge h.enter)
  obtain ⟨j,hj,hji,hlo,ht⟩ := final_before (P := fun j => joint j ≤ U) h.enter hlt
  have hh (k : ℕ) (hk : j < k) (hk' : k ≤ i) : U < joint k := by
    rcases hk'.eq_or_lt with rfl|hl
    · exact hgt
    exact lt_of_not_ge (ht k hk hl)
  exact ⟨j,hj,hji,h.up hj (hji.trans_le hi') hlo (hh _ (by omega) hji),hh⟩

lemma CutWalk.last_clean (h : CutWalk X Y U t u) (hs : SafeSweep E U t u) :
    ∃ j, t < j ∧ j < u ∧ UpCut U j ∧ joint (j+1) ∉ E := by
  obtain ⟨j,hj,hj',hup,hh⟩ := h.before_high h.lt le_rfl (h.ceiling.trans_lt h.high)
  refine ⟨j,hj,hj',hup,fun he => ?_⟩
  obtain ⟨k,hk,hku,hdown,_⟩ := h.right_down hs hj hj' hup he
  exact (hh _ (by omega : j < k+1) hku).not_ge hdown.2.2.1

structure Zig (E : Finset ℕ) (U i j k : ℕ) : Prop where
  left : UpCut U i
  center : DownCut U j
  right : UpCut U k
  lt : i < j
  gt : j < k
  high : Still (joint (i+1)) (i+1) j
  low : Still (joint k) (j+1) k
  first : joint j ∈ E
  second : joint (j+1) ∈ E

lemma CutWalk.extend (h : CutWalk X Y U t u) (hs : SafeSweep E U t u)
    (hi : t < k) (hi' : k < u) (hup : UpCut U k) (he : joint k ∈ E)
    (hb : ∀ i, t < i → i < k → UpCut U i → joint (i+1) ∈ E) :
    ∃ i j, t < i ∧ Zig E U i j k := by
  obtain ⟨j,hj,hjk,hd,hl⟩ := h.left_down hs hi hi' hup he
  obtain ⟨i,hti,hij,hiu,hall⟩ := h.before_high hj (by omega) hd.2.1
  have hmem := hb i hti (hij.trans hjk) hiu
  obtain ⟨v,hv,hv',hd',hh⟩ := h.right_down hs hti (by omega) hiu hmem
  have heq : v = j := by
    rcases lt_trichotomy v j with hlt|h|hlt
    · exact ((hall _ (by omega : i < v+1) hlt).not_ge hd'.2.2.1).elim
    · exact h
    exact (hiu.2.2.1.not_ge ((hh (j+1) (by omega) hlt).ge.trans hd.2.2.1)).elim
  subst v
  refine ⟨i,j,hti,hiu,hd,hup,hij,hjk,hh,hl,?_,?_⟩
  · rwa [hh j hij le_rfl]
  rwa [hl (j+1) le_rfl hjk]

#print axioms CutWalk.extend
