import BaseData
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace BaseCert
instance {n : ℕ} (s : Fin n → Fin 4) (k : Fin n) : Decidable (OMA.S_oeis_a338024.Legal s k) :=
  inferInstanceAs (Decidable (∀ j : Fin n, j < k → s j ≠ s k ∧ s j ≠ s k+1))
def decodeSmall (s : Fin 64) : Fin 3 → Fin 4 := finFunctionFinEquiv.symm s
def encodeSmall (s : Fin 3 → Fin 4) : Fin 64 := finFunctionFinEquiv s
def clearSmall (c : Fin 4) (b : Fin 8) : Fin 3 → Fin 4 :=
  fun i => c + 2 + ((finFunctionFinEquiv.symm b i : Fin 2).castLE (by decide : 2 ≤ 4))
def primaryGood (r : Fin 256) : Prop := ∀ s : Fin 64, ∀ k : Fin 3,
  OMA.S_oeis_a338024.Legal (decodeSmall s) k →
    layer r (encodeSmall (Function.update (decodeSmall s) k (decodeSmall s k+1))) ≤ layer r s+1
instance (r : Fin 256) : Decidable (primaryGood r) := inferInstanceAs (Decidable (∀ s : Fin 64, ∀ k : Fin 3,
  OMA.S_oeis_a338024.Legal (decodeSmall s) k →
    layer r (encodeSmall (Function.update (decodeSmall s) k (decodeSmall s k+1))) ≤ layer r s+1))
def secondaryGood (s : Fin 4096) : Prop := ∀ k : Fin 6, Cert.legal (Cert.decode s) k → ∀ b : Fin 8,
  let lo := encodeSmall (clearSmall (Cert.decode s k) b)
  let t := Cert.encode (Function.update (Cert.decode s) k (Cert.decode s k+1))
  offset t + layer (shape t) lo ≤ offset s + layer (shape s) lo + 1
instance (s : Fin 4096) : Decidable (secondaryGood s) := inferInstanceAs (Decidable (∀ k : Fin 6,
  Cert.legal (Cert.decode s) k → ∀ b : Fin 8,
  offset (Cert.encode (Function.update (Cert.decode s) k (Cert.decode s k+1))) +
    layer (shape (Cert.encode (Function.update (Cert.decode s) k (Cert.decode s k+1))))
      (encodeSmall (clearSmall (Cert.decode s k) b)) ≤
  offset s + layer (shape s) (encodeSmall (clearSmall (Cert.decode s k) b)) + 1))
end BaseCert
