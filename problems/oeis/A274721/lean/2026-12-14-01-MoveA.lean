import Check10
namespace OMA.A274721.Interpolation.Shifted
noncomputable section
open Polynomial PrimeFactor
variable {n l k D s r : ℕ}

def index (r : ℕ) : Col l → ℕ := Sum.elim (fun j => j.val+r) (fun j => j.val)

def reflect (l : ℕ) : Equiv.Perm (Col l) :=
  (mirror l).trans (Equiv.sumComm _ _)

def cut (l r t : ℕ) := min l (min t ((t+r)/2))

def charge (l r t : ℕ) :=
  t*cut l r t - ∑ i : Col l, (cut l r t - index r i)

theorem lower_sum (r : ℕ) (u : Finset (Col l)) (σ : Equiv.Perm (Col l)) :
    charge l r u.card ≤ ∑ i ∈ u, index r (σ i) := by
  let d := cut l r u.card
  have h : (∑ i ∈ u, (d-index r (σ i))) ≤ ∑ i : Col l, (d-index r i) := by
    rw [← Equiv.sum_comp σ (fun i => d-index r i)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have z : (∑ _i ∈ u, d) ≤ ∑ i ∈ u, (index r (σ i) + (d-index r (σ i))) :=
    Finset.sum_le_sum fun i _ => by omega
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib] at z
  exact Nat.sub_le_iff_le_add.mpr (z.trans (Nat.add_le_add_left h _))

theorem cell (c : GaussianInt) (r : ℕ) (j : Row k D) (i : Col l)
    (h : weighted j = true) :
    J^(index r i) * star J^(index r (reflect l i)) ∣ mat s l k D (J^r*c) j i := by
  cases j with
  | inl j => contradiction
  | inr j =>
    cases i with
    | inl i =>
      change J^(i.val+r) * star J^i.rev.val ∣ jet l 0 (J^r*c) j.val i.val
      rw [show i.rev.val = l-1-i.val by rw [Fin.val_rev]; omega,pow_add,jet]
      exact ⟨c * ((0+i.val).choose j.val : GaussianInt),by ring⟩
    | inr i =>
      change J^i.val * star J^(i.rev.val+r) ∣ jet l s (star (J^r*c)) j.val i.val
      rw [show i.rev.val = l-1-i.val by rw [Fin.val_rev]; omega,pow_add,jet,star_mul,star_pow]
      exact ⟨star c * ((s+i.val).choose j.val : GaussianInt),by ring⟩

end
end OMA.A274721.Interpolation.Shifted
