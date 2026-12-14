import J117
namespace A239428.Local
open OMA.S_oeis_a239428 Finset Sift Frequency Filter
open Triple (order)
open A239428.Basis (defect)
open Cyclic (Pack)
open Real (log)
open scoped Classical
noncomputable section
variable {k b x y z n m t j r d p w X Y H N D C L M J q : ℕ} {A U : Finset ℕ}

def size (n : ℕ) := 2^127*(2^116+(order n)^2)
def rest (j n : ℕ) := size^[j] n

theorem size_mono : Monotone size := by
  intro a b h
  unfold size
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.pow_le_pow_left (Nat.log_mono_right h) _) _)

theorem rest_mono (j : ℕ) : Monotone (rest j) := size_mono.iterate _

theorem obtain_pack (hn : 53 ≤ n) (j : ℕ) :
    ∃ m, 53 ≤ m ∧ m ≤ n ∧ m ≤ rest j n ∧ Pack (j*Spread.cost) (n-m) := by
  induction j generalizing n with
  | zero => exact ⟨n,hn,le_rfl,le_rfl,by rw [Nat.sub_self];exact Cyclic.empty_pack _⟩
  | succ j ih =>
    have hu : (order n/80)^2 ≤ 2^116+(order n)^2 :=
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) _).trans (Nat.le_add_left ..)
    obtain ⟨t,ht,ht',hl,hp⟩ := Spread.step_down hn (Nat.le_add_right ..) hu
    obtain ⟨m,hm,hm',hh,hq⟩ := ih ht
    refine ⟨m,hm,hm'.trans ht',hh.trans (rest_mono j (show t ≤ size n from hl)),?_⟩
    rw [Nat.succ_mul,show n-m=t-m+(n-t) by omega]
    exact hq.join hp

theorem shorten (hx : x+53 ≤ n) (hh : rest j n ≤ H)
    (h : ∀ i ≤ H, defect (x+53+i) ≤ b) : defect n ≤ j*Spread.cost+b := by
  obtain ⟨m,hm,hm',hu,hp⟩ := obtain_pack (show 53 ≤ n-x by omega) j
  have ht := h (m-53) (by have := hu.trans ((rest_mono j (Nat.sub_le n x)).trans hh);omega)
  rw [show x+53+(m-53)=x+m by omega] at ht
  have he := Coarse.accumulate (show 53 ≤ x+m by omega) hp
  rw [show x+m+(n-x-m)=n by omega] at he
  omega

end
end A239428.Local
