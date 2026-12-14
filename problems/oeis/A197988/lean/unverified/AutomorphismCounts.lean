import IsomorphismEquivalence
import ReflectionSquare

namespace OMA.S_oeis_a197988

namespace RimDirectIsomorphism

def refl (M : MapData) : RimDirectIsomorphism M M where
  equiv := Equiv.refl _
  flip_eq _ := rfl
  turn_eq _ := rfl
  root_cycle := Equiv.Perm.SameCycle.refl _ _

def trans {M N P : MapData} (f : RimDirectIsomorphism M N)
    (g : RimDirectIsomorphism N P) : RimDirectIsomorphism M P where
  equiv := f.equiv.trans g.equiv
  flip_eq d := (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
  turn_eq d := (congrArg g.equiv (f.turn_eq d)).trans (g.turn_eq _)
  root_cycle := (map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
    f.root_cycle).trans g.root_cycle

end RimDirectIsomorphism

namespace RimReverseIsomorphism

def transDirect {M N P : MapData} (f : RimReverseIsomorphism M N)
    (g : RimDirectIsomorphism N P) : RimReverseIsomorphism M P where
  equiv := f.equiv.trans g.equiv
  flip_eq d := (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
  turn_eq d := by
    change g.equiv (f.equiv (M.turn d))=P.turn.symm (g.equiv (f.equiv d))
    rw [f.turn_eq]
    apply P.turn.injective
    rw [P.turn.apply_symm_apply,← g.turn_eq,N.turn.apply_symm_apply]
  root_cycle := by
    have hh := map_perm_sameCycle _ _ _ (directIsomorphism_preserves_face g.toDirectIsomorphism)
      f.root_cycle
    rw [g.flip_eq] at hh
    exact hh.trans g.root_cycle

def transReverse {M N P : MapData} {word : List ℕ} (f : RimReverseIsomorphism M N)
    (g : RimReverseIsomorphism N P) (hP : IsPatch word P) : RimDirectIsomorphism M P where
  equiv := f.equiv.trans g.equiv
  flip_eq d := (congrArg g.equiv (f.flip_eq d)).trans (g.flip_eq _)
  turn_eq d := by
    change g.equiv (f.equiv (M.turn d))=P.turn (g.equiv (f.equiv d))
    rw [f.turn_eq,reverse_turn_inverse g.equiv g.turn_eq]
  root_cycle := by
    have hh := map_perm_sameCycle (face N) (face P).symm
      (fun d => P.flip (g.equiv d)) (g.conjugates_face hP) f.root_cycle
    have hh' := Equiv.Perm.sameCycle_inv.mp hh
    rw [g.flip_eq,(hP.1 _).1] at hh'
    exact hh'.trans g.root_cycle

end RimReverseIsomorphism

lemma direct_aut_count_one_or_three {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    Nat.card (RimDirectIsomorphism M M)=1 ∨ Nat.card (RimDirectIsomorphism M M)=3 := by
  classical
  let := finite_rim_direct hM (N:=M)
  by_cases he : ∃ f : RimDirectIsomorphism M M, f.equiv≠1
  · right
    obtain ⟨f,hf⟩ := he
    have h3 := rim_direct_cube hn hM f
    have h2 : f.equiv^2≠1 := by
      intro hh
      apply hf
      calc
        f.equiv = f.equiv^3 := by rw [show (3:ℕ)=2+1 by rfl,pow_succ,hh,one_mul]
        _ = 1 := h3
    have h21 : f.equiv^2≠f.equiv := by
      intro hh
      have heq : f.equiv*f.equiv=f.equiv*1 := by simpa only [pow_two,mul_one] using hh
      exact hf (mul_left_cancel heq)
    let q : Fin 3 → RimDirectIsomorphism M M :=
      ![RimDirectIsomorphism.refl M,f,f.trans f]
    have h01 : q 0≠q 1 := by
      intro hh
      have hd := congrArg (fun a : RimDirectIsomorphism M M => a.equiv) hh
      exact hf hd.symm
    have h02 : q 0≠q 2 := by
      intro hh
      have hd := congrArg (fun a : RimDirectIsomorphism M M => a.equiv) hh
      apply h2
      exact Equiv.ext (fun d => (congrArg (fun e : Equiv.Perm (Fin M.size) => e d) hd).symm)
    have h12 : q 1≠q 2 := by
      intro hh
      have hd := congrArg (fun a : RimDirectIsomorphism M M => a.equiv) hh
      apply h21
      exact Equiv.ext (fun d => (congrArg (fun e : Equiv.Perm (Fin M.size) => e d) hd).symm)
    have hi : Function.Injective q := by
      intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact False.elim (h01 hab)
        | exact False.elim (h01 hab.symm)
        | exact False.elim (h02 hab)
        | exact False.elim (h02 hab.symm)
        | exact False.elim (h12 hab)
        | exact False.elim (h12 hab.symm)
    have hl := Nat.card_le_card_of_injective q hi
    have hu := rim_direct_count_le_three hn hM hM
    norm_num at hl
    omega
  · left
    have hall : ∀ f : RimDirectIsomorphism M M, f.equiv=1 := by simpa using he
    have hs : Subsingleton (RimDirectIsomorphism M M) := by
      constructor
      intro f g
      apply f.ext hM g M.root
      rw [hall f,hall g]
    let := hs
    let : Nonempty (RimDirectIsomorphism M M) := ⟨RimDirectIsomorphism.refl M⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨hs,⟨RimDirectIsomorphism.refl M⟩⟩

lemma reverse_aut_count_if_nonempty {word : List ℕ} {M : MapData} (hM : IsPatch word M)
    (f : RimReverseIsomorphism M M) :
    Nat.card (RimReverseIsomorphism M M)=Nat.card (RimDirectIsomorphism M M) := by
  let := finite_rim_direct hM (N:=M)
  let := finite_rim_reverse hM (N:=M)
  apply Nat.le_antisymm
  · apply Nat.card_le_card_of_injective (fun g => f.transReverse g hM)
    intro g h he
    apply g.ext hM h M.root
    have hh := congrArg (fun a : RimDirectIsomorphism M M => a.equiv (f.equiv.symm M.root)) he
    simpa [RimReverseIsomorphism.transReverse] using hh
  · apply Nat.card_le_card_of_injective (fun g => f.transDirect g)
    intro g h he
    apply g.ext hM h M.root
    have hh := congrArg (fun a : RimReverseIsomorphism M M => a.equiv (f.equiv.symm M.root)) he
    simpa [RimReverseIsomorphism.transDirect] using hh

lemma signed_aut_count_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let c := Nat.card (RimDirectIsomorphism M M ⊕ RimReverseIsomorphism M M)
    c=1 ∨ c=2 ∨ c=3 ∨ c=6 := by
  classical
  let := finite_rim_direct hM (N:=M)
  let := finite_rim_reverse hM (N:=M)
  dsimp only
  rw [Nat.card_sum]
  have hd := direct_aut_count_one_or_three hn hM
  by_cases hr : Nonempty (RimReverseIsomorphism M M)
  · obtain ⟨f⟩ := hr
    rw [reverse_aut_count_if_nonempty hM f]
    omega
  · let : IsEmpty (RimReverseIsomorphism M M) := not_nonempty_iff.mp hr
    rw [Nat.card_of_isEmpty (α:=RimReverseIsomorphism M M)]
    omega

lemma automorphism_profile_cases {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d := Nat.card (RimDirectIsomorphism M M)
    let r := Nat.card (RimReverseIsomorphism M M)
    (d=1 ∧ r=0) ∨ (d=1 ∧ r=1) ∨ (d=3 ∧ r=0) ∨ (d=3 ∧ r=3) := by
  classical
  dsimp only
  have hd := direct_aut_count_one_or_three hn hM
  by_cases hr : Nonempty (RimReverseIsomorphism M M)
  · obtain ⟨f⟩ := hr
    rw [reverse_aut_count_if_nonempty hM f]
    omega
  · let : IsEmpty (RimReverseIsomorphism M M) := not_nonempty_iff.mp hr
    rw [Nat.card_of_isEmpty (α:=RimReverseIsomorphism M M)]
    omega

lemma automorphism_weight_balance {n : ℕ} {M : MapData} (hn : 0<n)
    (hM : IsPatch (boundary n) M) :
    let d := Nat.card (RimDirectIsomorphism M M)
    let r := Nat.card (RimReverseIsomorphism M M)
    6/(d+r)+3*(2*r/(d+r))+2*(3*(d-1)/(d+r))=6 := by
  have hp := automorphism_profile_cases hn hM
  dsimp only at hp ⊢
  rcases hp with ⟨hd,hr⟩|⟨hd,hr⟩|⟨hd,hr⟩|⟨hd,hr⟩ <;> rw [hd,hr] <;> decide

end OMA.S_oeis_a197988
