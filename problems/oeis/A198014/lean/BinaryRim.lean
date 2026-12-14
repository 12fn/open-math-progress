import RimGeometry
namespace OMA.A198014Work
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def BinaryRimPattern {k : ℕ} [NeZero k] (b : Fin k → Bool) : Prop :=
  (∀ i, b i=true → b (i+1)=true ∨ b (i-1)=true) ∧
  (∀ i, b i=true → b (i+2)=true → b (i+1)=true) ∧
  (∀ i, ¬ (b i=true ∧ b (i+1)=true ∧ b (i+2)=true ∧ b (i+3)=true))

def BinaryRimArc {k : ℕ} [NeZero k] (b : Fin k → Bool) : Prop :=
  ∃ i, (∀ j, b j=true ↔ j=i ∨ j=i+1) ∨
    (∀ j, b j=true ↔ j=i ∨ j=i+1 ∨ j=i+2)

instance {k : ℕ} [NeZero k] (b : Fin k → Bool) : Decidable (BinaryRimPattern b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))
instance {k : ℕ} [NeZero k] (b : Fin k → Bool) : Decidable (BinaryRimArc b) :=
  inferInstanceAs (Decidable (∃ i, _))

theorem binary_rim_five : ∀ b : Fin 5 → Bool,
    BinaryRimPattern b → (∃ i,b i=true) → BinaryRimArc b := by decide

theorem binary_rim_six : ∀ b : Fin 6 → Bool,
    BinaryRimPattern b → (∃ i,b i=true) → BinaryRimArc b := by decide

end OMA.A198014Work
