import ArithmeticCertificates
set_option maxRecDepth 30000
set_option maxHeartbeats 0
namespace FourCubeCertificates.RangeTest
private def data99 : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (17, 0, 0, 0),
  (2, 0, 0, 0),
  (546, 760, 881, 11950),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (11, 0, 0, 0),
  (2, 0, 0, 0),
  (294, 826, 887, 11956),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (7, 0, 0, 0),
  (2, 0, 0, 0),
  (5, 0, 0, 0),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (116, 474, 1057, 11966),
  (2, 0, 0, 0),
  (134, 403, 1854, 11956),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (5, 0, 0, 0),
  (2, 0, 0, 0),
  (7, 0, 0, 0),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (452, 1029, 1830, 11964),
  (2, 0, 0, 0),
  (23, 0, 0, 0),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (245, 839, 1038, 11983),
  (2, 0, 0, 0),
  (19, 0, 0, 0),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (67, 0, 0, 0),
  (2, 0, 0, 0),
  (5, 0, 0, 0),
  (2, 0, 0, 0),
  (3, 0, 0, 0),
  (2, 0, 0, 0),
  (13, 0, 0, 0),
  (2, 0, 0, 0) ]

private theorem valid99 : ∀ n : Fin 50, PrimeCertificate (11951+n.val) (data99[n.val]!) := by
  decide +kernel

private theorem sound99 (k : ℕ) (hl : 11951 ≤ k) (hh : k < 12001) (hp : k.Prime) : HasCubes k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hl
  exact primeCertificate_sound (valid99 ⟨j, by omega⟩) hp

end FourCubeCertificates.RangeTest
