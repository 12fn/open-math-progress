import Mathlib

namespace FourCubeCertificates

def HasCubes (k : ℕ) : Prop :=
  ∃ w x y z : ℕ, 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
    k^3=w^3+x^3+y^3+z^3

def PrimeCertificate (k : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (w,x,y,z) := v
  if x = 0 then 1 < w ∧ w < k ∧ k % w = 0
  else 0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k^3=w^3+x^3+y^3+z^3

instance (k : ℕ) (v : ℕ × ℕ × ℕ × ℕ) : Decidable (PrimeCertificate k v) := by
  unfold PrimeCertificate
  infer_instance

theorem primeCertificate_sound {k : ℕ} {v : ℕ × ℕ × ℕ × ℕ}
    (hv : PrimeCertificate k v) (hp : k.Prime) : HasCubes k := by
  rcases v with ⟨w,x,y,z⟩
  dsimp [PrimeCertificate] at hv
  split_ifs at hv with hx
  · obtain ⟨h1,h2,h3⟩ := hv
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3)
    rcases hd with h | h <;> omega
  · exact ⟨w,x,y,z,hv⟩

end FourCubeCertificates
