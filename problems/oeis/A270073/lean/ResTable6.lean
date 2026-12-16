import RationalSaving6
namespace FourSquareRefinement.Residue
open Finset Real Weight
open scoped ArithmeticFunction
def tab (k : Fin 7) (x : ZMod 24) : ℤ :=
  (((( ![40210710958665,159538994581785,23164127385945,27595585952025,163901749924185,19349122912665,164451363133785] : Fin 7 → ℕ) k / 4^x.val % 4 : ℕ) : ℤ)-1)

def pref (k : Fin 7) (x : ZMod 24) : ℤ :=
  (((( ![1423178940042906776730,1266257479454219871450,1433596449089578481370,1432278186013211075802,1264940503115732956890,1434872259553195313370,1264899327507238631130] : Fin 7 → ℕ) k / 8^x.val % 8 : ℕ) : ℤ)-2)

set_option maxHeartbeats 3000000 in
lemma mul_tab : ∀ (k : Fin 7) (a b : ZMod 24), tab k (a*b)=tab k a*tab k b := by decide +kernel

lemma step_tab : ∀ (k : Fin 7) (a : ZMod 24), pref k (a+1)=pref k a+tab k (a+1) := by decide +kernel

lemma size_tab : ∀ (k : Fin 7) (a : ZMod 24),
    -2≤pref k a ∧ pref k a≤4 ∧ |tab k a|≤1 := by decide +kernel

lemma init : ∀ k : Fin 7, pref k 0=0 ∧ pref k 1=1 ∧
    0≤pref k 2 ∧ 0≤pref k 3 ∧ 0≤pref k 4 := by decide +kernel
end FourSquareRefinement.Residue
