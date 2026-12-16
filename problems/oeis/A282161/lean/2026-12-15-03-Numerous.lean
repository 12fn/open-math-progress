import Balance
namespace A282161.Brun
open Finset

def translated (m n N p : ℕ) :=
  (range p).filter fun i => (N+i)%p ∈ banned m n p

lemma translated_count {m p : ℕ} (hp : Inert p) (hm : Root m) (n N : ℕ) :
    (translated m n N p).card ≤ 4 := by
  refine le_trans ?_ (banned_count hp hm n)
  apply card_le_card_of_injOn (fun i => (N+i)%p)
  · exact fun _ h => (mem_filter.mp h).2
  intro i hi j hj h
  exact (Nat.ModEq.add_left_cancel (Nat.ModEq.refl N) (show N+i ≡ N+j [MOD p] from h)).eq_of_lt_of_lt
    (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)

lemma quantitative {z B : ℕ} (hz : 2 ≤ z) (hb : B ≤ z)
    (s : ℕ) (h : z^2048 ≤ 2*(B+10)^4*s) : z^2020 ≤ s := by
  have h₁ : B+10 ≤ z^4 := by
    have h' := Nat.pow_le_pow_left hz 3
    rw [pow_succ z 3];nlinarith
  have h₂ : 2*(B+10)^4 ≤ z^28 := by
    calc
      _ ≤ z^12*(z^4)^4 := Nat.mul_le_mul (hz.trans (Nat.le_self_pow (by decide) _))
        (Nat.pow_le_pow_left h₁ _)
      _ = _ := by rw [← pow_mul,← pow_add]
  apply Nat.le_of_mul_le_mul_left _ (show 0<z^28 by positivity)
  rw [← pow_add]
  exact h.trans (Nat.mul_le_mul_right _ h₂)

def scaleI (N i : ℕ) := 1+90*(N+i)
lemma many_avoid {z m : ℕ} (hz : 2 ≤ z) (hm : Root m) (n : ℕ) :
    ∃ S : Finset ℕ, z^2020 ≤ S.card ∧ ∀ i ∈ S, i < z^2048 ∧
      ∀ p ≤ z, Inert p → ¬(m*(scaleI (z^2048) i)^4 ≡ 5*n [MOD p]) := by
  classical
  let N := z^2048
  let f : Rule := {
    bad := fun p => if Inert p then translated m n N p else ∅
    size := by
      intro p
      split
      · exact translated_count ‹_› hm n N
      · simp
    small := by
      intro p r hr
      split at hr
      · exact mem_range.mp (mem_filter.mp hr).1
      · simp at hr }
  let A := (Icc 1 z).filter Inert
  obtain ⟨j,h₁,h₂⟩ := height_bound hz
  have hA : ∀ p ∈ A, valid p ∧ p ≤ height j := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨qualify hp',le_trans (mem_Icc.mp hp).2 h₁⟩
  have hL : height j^1024 ≤ N := by
    unfold N
    rw [show 2048=2*1024 by decide,pow_mul]
    exact Nat.pow_le_pow_left h₂ _
  have hcard : A.card ≤ z := (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Icc])
  refine ⟨f.sift N 1 0 A,quantitative hz hcard _ (f.lower_sieve j hA N hL),?_⟩
  intro i hi
  obtain ⟨h,-,he⟩ := mem_filter.mp hi
  refine ⟨mem_range.mp h,?_⟩
  intro p hp hin hc
  have hn := he p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hin.1.pos,hp⟩,hin⟩)
  simp only [f,if_pos hin] at hn
  have hmod : (N+i%p)%p ≡ N+i [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.mod_mod,Nat.add_mod_mod]
  exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hin.1.pos),
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hin.1.pos),
      ((((hmod.mul_left 90).add_left 1).pow 4).mul_left m).trans hc⟩⟩)
end A282161.Brun
