import Mathlib
set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace SevenDescent

def Certificate (x y z : ℤ) : Prop :=
  (x%7=0 ∧ y%7=0 ∧ z%7=0) ∨
  (((-2)*x+(6)*y+(3)*z)%49=0 ∧ ((6)*x+(3)*y+(-2)*z)%49=0 ∧ ((3)*x+(-2)*y+(6)*z)%49=0) ∨
  (((6)*x+(-2)*y+(3)*z)%49=0 ∧ ((-2)*x+(3)*y+(6)*z)%49=0 ∧ ((3)*x+(6)*y+(-2)*z)%49=0) ∨
  (((-2)*x+(6)*y+(-3)*z)%49=0 ∧ ((6)*x+(3)*y+(2)*z)%49=0 ∧ ((3)*x+(-2)*y+(-6)*z)%49=0) ∨
  (((6)*x+(-2)*y+(-3)*z)%49=0 ∧ ((-2)*x+(3)*y+(-6)*z)%49=0 ∧ ((3)*x+(6)*y+(2)*z)%49=0) ∨
  (((-2)*x+(-6)*y+(3)*z)%49=0 ∧ ((6)*x+(-3)*y+(-2)*z)%49=0 ∧ ((3)*x+(2)*y+(6)*z)%49=0) ∨
  (((6)*x+(2)*y+(3)*z)%49=0 ∧ ((-2)*x+(-3)*y+(6)*z)%49=0 ∧ ((3)*x+(-6)*y+(-2)*z)%49=0) ∨
  (((-2)*x+(-6)*y+(-3)*z)%49=0 ∧ ((6)*x+(-3)*y+(2)*z)%49=0 ∧ ((3)*x+(2)*y+(-6)*z)%49=0) ∨
  (((6)*x+(2)*y+(-3)*z)%49=0 ∧ ((-2)*x+(-3)*y+(-6)*z)%49=0 ∧ ((3)*x+(-6)*y+(2)*z)%49=0)
instance (x y z : ℤ) : Decidable (Certificate x y z) := inferInstanceAs (Decidable (_ ∨ _))
theorem block0 : ∀ y z : Fin 49, ((0:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 0 y.val z.val := by decide +kernel
theorem block1 : ∀ y z : Fin 49, ((1:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 1 y.val z.val := by decide +kernel
theorem block2 : ∀ y z : Fin 49, ((2:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 2 y.val z.val := by decide +kernel
theorem block3 : ∀ y z : Fin 49, ((3:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 3 y.val z.val := by decide +kernel
theorem block4 : ∀ y z : Fin 49, ((4:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 4 y.val z.val := by decide +kernel
theorem block5 : ∀ y z : Fin 49, ((5:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 5 y.val z.val := by decide +kernel
theorem block6 : ∀ y z : Fin 49, ((6:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 6 y.val z.val := by decide +kernel
theorem block7 : ∀ y z : Fin 49, ((7:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 7 y.val z.val := by decide +kernel
theorem block8 : ∀ y z : Fin 49, ((8:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 8 y.val z.val := by decide +kernel
theorem block9 : ∀ y z : Fin 49, ((9:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 9 y.val z.val := by decide +kernel
theorem block10 : ∀ y z : Fin 49, ((10:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 10 y.val z.val := by decide +kernel
theorem block11 : ∀ y z : Fin 49, ((11:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 11 y.val z.val := by decide +kernel
theorem block12 : ∀ y z : Fin 49, ((12:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 12 y.val z.val := by decide +kernel
theorem block13 : ∀ y z : Fin 49, ((13:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 13 y.val z.val := by decide +kernel
theorem block14 : ∀ y z : Fin 49, ((14:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 14 y.val z.val := by decide +kernel
theorem block15 : ∀ y z : Fin 49, ((15:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 15 y.val z.val := by decide +kernel
theorem block16 : ∀ y z : Fin 49, ((16:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 16 y.val z.val := by decide +kernel
theorem block17 : ∀ y z : Fin 49, ((17:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 17 y.val z.val := by decide +kernel
theorem block18 : ∀ y z : Fin 49, ((18:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 18 y.val z.val := by decide +kernel
theorem block19 : ∀ y z : Fin 49, ((19:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 19 y.val z.val := by decide +kernel
theorem block20 : ∀ y z : Fin 49, ((20:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 20 y.val z.val := by decide +kernel
theorem block21 : ∀ y z : Fin 49, ((21:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 21 y.val z.val := by decide +kernel
theorem block22 : ∀ y z : Fin 49, ((22:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 22 y.val z.val := by decide +kernel
theorem block23 : ∀ y z : Fin 49, ((23:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 23 y.val z.val := by decide +kernel
theorem block24 : ∀ y z : Fin 49, ((24:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 24 y.val z.val := by decide +kernel
theorem block25 : ∀ y z : Fin 49, ((25:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 25 y.val z.val := by decide +kernel
theorem block26 : ∀ y z : Fin 49, ((26:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 26 y.val z.val := by decide +kernel
theorem block27 : ∀ y z : Fin 49, ((27:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 27 y.val z.val := by decide +kernel
theorem block28 : ∀ y z : Fin 49, ((28:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 28 y.val z.val := by decide +kernel
theorem block29 : ∀ y z : Fin 49, ((29:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 29 y.val z.val := by decide +kernel
theorem block30 : ∀ y z : Fin 49, ((30:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 30 y.val z.val := by decide +kernel
theorem block31 : ∀ y z : Fin 49, ((31:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 31 y.val z.val := by decide +kernel
theorem block32 : ∀ y z : Fin 49, ((32:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 32 y.val z.val := by decide +kernel
theorem block33 : ∀ y z : Fin 49, ((33:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 33 y.val z.val := by decide +kernel
theorem block34 : ∀ y z : Fin 49, ((34:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 34 y.val z.val := by decide +kernel
theorem block35 : ∀ y z : Fin 49, ((35:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 35 y.val z.val := by decide +kernel
theorem block36 : ∀ y z : Fin 49, ((36:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 36 y.val z.val := by decide +kernel
theorem block37 : ∀ y z : Fin 49, ((37:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 37 y.val z.val := by decide +kernel
theorem block38 : ∀ y z : Fin 49, ((38:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 38 y.val z.val := by decide +kernel
theorem block39 : ∀ y z : Fin 49, ((39:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 39 y.val z.val := by decide +kernel
theorem block40 : ∀ y z : Fin 49, ((40:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 40 y.val z.val := by decide +kernel
theorem block41 : ∀ y z : Fin 49, ((41:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 41 y.val z.val := by decide +kernel
theorem block42 : ∀ y z : Fin 49, ((42:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 42 y.val z.val := by decide +kernel
theorem block43 : ∀ y z : Fin 49, ((43:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 43 y.val z.val := by decide +kernel
theorem block44 : ∀ y z : Fin 49, ((44:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 44 y.val z.val := by decide +kernel
theorem block45 : ∀ y z : Fin 49, ((45:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 45 y.val z.val := by decide +kernel
theorem block46 : ∀ y z : Fin 49, ((46:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 46 y.val z.val := by decide +kernel
theorem block47 : ∀ y z : Fin 49, ((47:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 47 y.val z.val := by decide +kernel
theorem block48 : ∀ y z : Fin 49, ((48:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate 48 y.val z.val := by decide +kernel

theorem residue_certificate : ∀ x y z : Fin 49,
    ((x.val:ℤ)^2+(y.val:ℤ)^2+(z.val:ℤ)^2)%49=0 → Certificate x.val y.val z.val := by
  intro x
  fin_cases x
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
  · exact block47
  · exact block48

end SevenDescent
#print axioms SevenDescent.residue_certificate
