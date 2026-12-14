import RelDual
open Finset OMA.S_oeis_a268298
namespace A268298


def exactTwo (x : ℤ) (s : ℕ) : Prop := (2:ℤ)^s ∣ x ∧ ¬(2:ℤ)^(s+1) ∣ x

lemma exactTwo.modEq {x : ℤ} {s : ℕ} (h : exactTwo x s) :
    x ≡ (2:ℤ)^s [ZMOD (2:ℤ)^(s+1)] := by
  obtain ⟨⟨a,ha⟩,h⟩ := h
  rw [ha,pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^s ≠ 0)] at h
  rw [ha,Int.modEq_iff_dvd,pow_succ]
  convert! mul_dvd_mul_left ((2:ℤ)^s) (by omega : (2:ℤ) ∣ 1-a) using 1
  ring

lemma exactTwo_iff {x : ℤ} {s : ℕ} :
    exactTwo x s ↔ RelUnit 2 1 x ((2:ℤ)^s) := by
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    rw [pow_succ,mul_dvd_mul_iff_left (by positivity : (2:ℤ)^s≠0)] at h
    refine ⟨1,a,by decide,by norm_cast,?_,by ring⟩
    norm_num
    rw [Int.modEq_iff_dvd];omega
  intro hh
  refine ⟨hh.dvd Nat.prime_two (by simp),?_⟩
  intro h
  have h1 := hh.symm.dvd (b:=s+1) Nat.prime_two (by simpa using h)
  norm_num at h1
  have h2 := Int.le_of_dvd (by positivity) h1
  rw [pow_succ] at h2
  linarith [show 0 < (2:ℤ)^s by positivity]

lemma exactTwo_move {x y : ℤ} {s : ℕ} (h : exactTwo x s)
    (hm : x ≡ y [ZMOD (2:ℤ)^(s+1)]) : exactTwo y s :=
  ⟨(hm.of_dvd (pow_dvd_pow _ (by omega : s ≤ s+1))).dvd_iff.mp h.1,
    fun hd => h.2 (hm.dvd_iff.mpr hd)⟩

lemma exactTwo_neg {x : ℤ} {s : ℕ} : exactTwo (-x) s ↔ exactTwo x s := by
  simp [exactTwo]

