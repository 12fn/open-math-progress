import FastDefs
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace BaseCert
open OMA.S_oeis_a338024

def low (s : Board) : Fin 3 → Fin 4 := fun i => s (i.castAdd 6)
def high (s : Board) : Cert.Board := fun i => s (Fin.natAdd 3 i)

lemma encode_split (s : Board) : (encode s).val = (encodeSmall (low s)).val + 64*(Cert.encode (high s)).val := by
  simp only [encode, encodeSmall, Cert.encode, finFunctionFinEquiv_apply]
  change (∑ i : Fin (3+6), (s i).val * 4^i.val) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, pow_add, low, high]
  norm_num
  rw [Finset.mul_sum]
  congr 1
  funext i
  ring

lemma potential_split (s : Board) : potential (encode s) =
    offset (Cert.encode (high s)) + layer (shape (Cert.encode (high s))) (encodeSmall (low s)) := by
  have hcode := encode_split s
  have hlo := (encodeSmall (low s)).isLt
  have he₁ : (⟨(encode s).val / 64, by omega⟩ : Fin 4096) = Cert.encode (high s) := by apply Fin.ext; dsimp; omega
  have he₂ : (⟨(encode s).val % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) = encodeSmall (low s) := by apply Fin.ext; dsimp; omega
  simp only [potential, he₁, he₂]

lemma clear_cases : ∀ c v : Fin 4, v ≠ c → v ≠ c+1 → v = c+2 ∨ v = c+3 := by decide

lemma clearSmall_surjective (c : Fin 4) (s : Fin 3 → Fin 4)
    (h : ∀ i, s i ≠ c ∧ s i ≠ c+1) : ∃ b : Fin 8, clearSmall c b = s := by
  let b : Fin 3 → Fin 2 := fun i => if s i = c+2 then 0 else 1
  refine ⟨finFunctionFinEquiv b, ?_⟩
  funext i
  simp only [clearSmall, Equiv.symm_apply_apply]
  by_cases hi : s i = c+2
  · simp [b, hi]
  · have he : s i = c+3 := (clear_cases c (s i) (h i).1 (h i).2).resolve_left hi
    simp only [b, if_neg hi]
    change c+2+1 = s i
    rw [he]
    simp [add_assoc]

lemma board_good (hp : ∀ r, primaryGood r) (hs : ∀ s, secondaryGood s)
    (s : Board) (k : Fin 9) (hl : Legal s k) :
    potential (encode (Function.update s k (s k+1))) ≤ potential (encode s)+1 := by
  rw [potential_split, potential_split]
  induction k using Fin.addCases (m := 3) (n := 6) with
  | left k =>
    have hh : Legal (low s) k := by intro j hj; exact hl (j.castAdd 6) hj
    have ht : low (Function.update s (k.castAdd 6) (s (k.castAdd 6)+1)) =
        Function.update (low s) k (low s k+1) :=
      Function.update_comp_eq_of_injective s (fun _ _ h => Fin.castAdd_inj.mp h) k _
    have hb : high (Function.update s (k.castAdd 6) (s (k.castAdd 6)+1)) = high s := by
      funext i
      apply Function.update_of_ne
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hcert := hp (shape (Cert.encode (high s))) (encodeSmall (low s)) k
    have hd : decodeSmall (encodeSmall (low s)) = low s := finFunctionFinEquiv.symm_apply_apply _
    rw [hd] at hcert
    have hhcert := hcert hh
    rw [ht, hb]
    omega
  | right k =>
    have hh : Cert.legal (high s) k := by intro j hj; exact hl (Fin.natAdd 3 j) ((Fin.natAdd_lt_natAdd_iff 3).mpr hj)
    have hclear : ∀ i : Fin 3, low s i ≠ high s k ∧ low s i ≠ high s k+1 := by
      intro i
      exact hl (i.castAdd 6) (by simp [Fin.lt_def]; omega)
    obtain ⟨b, he⟩ := clearSmall_surjective (high s k) (low s) hclear
    have ht : low (Function.update s (Fin.natAdd 3 k) (s (Fin.natAdd 3 k)+1)) = low s := by
      funext i
      apply Function.update_of_ne
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hb : high (Function.update s (Fin.natAdd 3 k) (s (Fin.natAdd 3 k)+1)) =
        Function.update (high s) k (high s k+1) :=
      Function.update_comp_eq_of_injective s (fun _ _ h => (Fin.natAdd_inj 3).mp h) k _
    have hcert := hs (Cert.encode (high s)) k
    have hd : Cert.decode (Cert.encode (high s)) = high s := finFunctionFinEquiv.symm_apply_apply _
    rw [hd] at hcert
    have hhcert := hcert hh b
    dsimp only at hhcert
    rw [he] at hhcert
    simpa only [ht, hb] using hhcert

lemma good_from_blocks (hp : ∀ r, primaryGood r) (hs : ∀ s, secondaryGood s)
    (s : Code) : good s := by
  intro k hk
  have hh := board_good hp hs (decode s) k hk
  have he : encode (decode s) = s := finFunctionFinEquiv.apply_symm_apply _
  simpa only [he] using hh
end BaseCert
