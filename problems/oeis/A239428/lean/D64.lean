import D63
namespace A239428.Spectrum
open Finset Filter Moment
open Triple (base base_pos)
open Real (log)
open scoped Classical ComplexConjugate
noncomputable section
variable {P : ℕ} [NeZero P] {A : Finset ℕ} {N Y K v r : ℕ}


open OMA.S_oeis_a239428
variable {ι : Type} {I : Finset ι} {τ : ℝ} {w : ι → ℕ} {s M : ℕ}

def active (b L M : ℕ) (I : Finset ι) (w : ι → ℕ) : Finset ℕ :=
  (Ioc b (b+L)).filter fun n => ∀ i ∈ I, M < a (n+w i)

def shifts (P : ℕ) (w : ι → ℕ) (s : ℕ) (i : ι) : ZMod P := (w i:ZMod P)-s

theorem transfer (g : Gate A N Y v) (hp : P = 5*N) (ht : 0 < τ)
    (hm : 2*(M:ℝ)*log Y^4 ≤ τ*P)
    (hw : ∀ i ∈ I, w i < N) (hs : ∃ i ∈ I, w i = s) :
    (origins A Y τ I (shifts P w s)).card ≤ (active N (3*N) M I w).card := by
  obtain ⟨i,hi,rfl⟩ := hs
  have h₀ (t) (hh : t ∈ origins A Y τ I (shifts P w (w i))) :
      2*N < t.val ∧ t.val ≤ 4*N := by
    apply location g hp
    simpa only [shifts,sub_self,add_zero] using ht.trans ((mem_filter.mp hh).2 i hi)
  have hh := hw i hi
  apply card_le_card_of_injOn (fun t => t.val-w i)
  · intro t h
    have h' := h₀ t h
    change t.val-w i ∈ active N (3*N) M I w
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
    intro j hj
    have h₁ := hw j hj
    have he : (t + shifts P w (w i) j).val = t.val-w i+w j := by
      have : t + shifts P w (w i) j = ↑(t.val-w i+w j) := by
        rw [Nat.cast_add,Nat.cast_sub (by omega),ZMod.natCast_zmod_val,shifts]
        ring
      rw [this,ZMod.val_natCast_of_lt (by omega)]
    have hc := hm.trans_lt (lower_a g hp ((mem_filter.mp h).2 j hj))
    rw [he] at hc
    by_contra! hle
    exact hc.not_ge (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr hle) (by norm_num)) (by positivity))
  · intro t h t' h' he
    have ha := h₀ t h
    have hb := h₀ t' h'
    apply ZMod.val_injective P
    change t.val-w i = t'.val-w i at he
    omega

end

end A239428.Spectrum
