import R3af
open OMA.S_oeis_a262954
namespace A262954

namespace Bilinear
open Finset Sift
open SplitSieve (modulus point)
noncomputable section
variable {P S U V : Finset ℕ} {n i m H Z p r j L s Q : ℕ} {A M : ℚ} {f : ℕ → ℚ}
open Local Short DivSum Shift
open scoped Classical
variable {k a d b : ℕ}

def Rough (Z d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → Z < p

theorem rough_one (Z : ℕ) : Rough Z 1 := fun _ hp h => (hp.not_dvd_one h).elim

theorem rough_of_dvd (h : Rough Z d) (ha : a ∣ d) : Rough Z a :=
  fun _ hp hu => h _ hp (hu.trans ha)

theorem rough_mul : Rough Z (a*b) ↔ Rough Z a ∧ Rough Z b := by
  constructor
  · exact fun h => ⟨rough_of_dvd h (dvd_mul_right ..),rough_of_dvd h (dvd_mul_left ..)⟩
  · rintro ⟨ha,hb⟩ p hp hd
    exact (hp.dvd_mul.mp hd).elim (ha p hp) (hb p hp)

theorem rough_pow (hp : p.Prime) : Rough Z (p^(k+1)) ↔ Z < p := by
  constructor
  · exact fun h => h p hp (dvd_pow_self _ (by omega))
  · intro h q hq hd
    rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)]

theorem rough_coprime (h : Rough Z d) (hm : smooth Z m) : d.Coprime m := by
  by_contra hn
  obtain ⟨p,hp,hd,h₁⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  exact (h p hp hd).not_ge (hm p hp h₁).1

def rdiv (Z b : ℕ) := {d ∈ b.divisors | Rough Z d}

theorem rdiv_single (hn : ¬∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Z < p) :
    (rdiv Z b).card ≤ 1 := by
  have h (d : ℕ) (hd : d ∈ rdiv Z b) : d=1 := by
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    by_contra he
    obtain ⟨p,hp,ha⟩ := Nat.exists_prime_and_dvd he
    exact hn ⟨p,hp,ha.trans (Nat.mem_divisors.mp hd).1,hr p hp ha⟩
  exact card_le_one.mpr fun a ha d hd => (h a ha).trans (h d hd).symm

theorem rdiv_step (Z : ℕ) (hp : p.Prime) (ha : 0 < a) :
    (rdiv Z (p*a)).card ≤ 2*(rdiv Z a).card := by
  have h : rdiv Z (p*a) ⊆ rdiv Z a ∪ (rdiv Z a).image (p*·) := by
    intro d hd
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    rw [← div_union hp ha] at hd
    rcases mem_union.mp hd with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hr⟩)
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,(rough_mul.mp hr).2⟩,rfl⟩)
  exact (card_le_card h).trans ((card_union_le ..).trans (by
    rw [two_mul]; exact Nat.add_le_add_left card_image_le _))

theorem rdiv_card (hz : 1 < Z) (hb : 0 < b) (h : b ≤ Z^k) :
    (rdiv Z b).card ≤ 2^k := by
  induction k generalizing b with
  | zero =>
    have : b = 1 := by rw [pow_zero] at h; omega
    exact (card_le_card (show rdiv Z b ⊆ b.divisors from filter_subset ..)).trans (by simp [this])
  | succ k ih =>
    by_cases he : ∃ p : ℕ, p.Prime ∧ p ∣ b ∧ Z < p
    · obtain ⟨p,hp,⟨a,rfl⟩,ht⟩ := he
      have ha := Nat.pos_of_mul_pos_left hb
      have hl : a ≤ Z^k := by
        rw [pow_succ'] at h
        exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right a ht.le).trans h) (by omega)
      rw [pow_succ']
      exact (rdiv_step Z hp ha).trans (Nat.mul_le_mul_left 2 (ih ha hl))
    · exact (rdiv_single he).trans (Nat.one_le_pow _ _ (by decide))


def restrict (Z : ℕ) (f : ℕ → ℚ) (d : ℕ) := if Rough Z d then f d else 0

theorem partial_restrict (Z : ℕ) (w : Weight) (hp : p.Prime) (k : ℕ) :
    partialSum (restrict Z w.val) p k = if Z < p then partialSum w.val p k else 1 := by
  induction k with
  | zero => simp [partialSum,restrict,rough_one,w.unit]
  | succ k ih =>
    unfold partialSum at *
    rw [sum_range_succ,ih,restrict,sum_range_succ (n:=k+1)]
    simp only [rough_pow hp]
    split <;> simp

def roughWeight (Z : ℕ) (w : Weight) : Weight where
  val := restrict Z w.val
  unit := by simp [restrict,rough_one,w.unit]
  mul := by
    intro a b h
    simp only [restrict,rough_mul,w.mul h]
    split_ifs <;> simp_all
  lower := by
    intro p hp k
    rw [partial_restrict Z w hp]
    split
    · exact w.lower hp k
    · exact ⟨by norm_num,sub_le_self _ (by positivity)⟩
  minor := by
    intro p hp k
    rw [partial_restrict Z w hp]
    split
    · exact w.minor hp k
    · exact ⟨(w.minor hp k).1,sub_le_self _ (by positivity)⟩
  major := by
    intro p hp hs T
    apply le_trans _ (w.major hp hs T)
    refine sum_le_sum fun k _ => ?_
    unfold restrict
    split <;> simp

theorem selected_rough (Z j : ℕ) :
    ∃ t : Finset ℕ, Icc 1 (cutoff j) ⊆ t ∧ t ⊆ Icc 1 ((cutoff j)^65260) ∧
      ∀ n : ℕ, 1 ≤ 2^(120*j+1) * ∑ d ∈ t with Rough Z d, center n d := by
  obtain ⟨t,ht,hs,h⟩ := weights_positive j
  refine ⟨t,ht,hs,fun n => ?_⟩
  have hv (c : ℕ) : 1 ≤ 2^(120*j+1) * ∑ d ∈ t with Rough Z d, single c n d := by
    rw [sum_filter]
    exact h (roughWeight Z (signedWeight c n))
  have he : 2 * (∑ d ∈ t with Rough Z d, center n d) =
      (∑ d ∈ t with Rough Z d, single 1 n d) + ∑ d ∈ t with Rough Z d, single 2 n d := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => center_eq ..
  linarith only [hv 1,hv 2,congrArg (fun x : ℚ => 2^(120*j+1)*x) he]


def valAt (m d : ℕ) : ℚ := if d^2 < m then bias d else 0
def whole (Z b : ℕ) := ∑ d ∈ rdiv Z b, valAt b d
def high (Z : ℕ) (T : Finset ℕ) (b : ℕ) := ∑ d ∈ rdiv Z b \ T, valAt b d

theorem whole_abs (hz : 1 < Z) (hb : 0 < b) (h : b ≤ Z^k) :
    |whole Z b| ≤ 2^k := by
  apply le_trans (abs_sum_le_sum_abs ..)
  have he (d : ℕ) (_ : d ∈ rdiv Z b) : |valAt b d| ≤ 1 := by
    unfold valAt bias
    split_ifs <;> norm_num
  apply le_trans (sum_le_sum he)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast rdiv_card hz hb h

theorem whole_eq (hn : (2*H)^4 ≤ n) (hi : i ∈ candidates n H (primesTo Z)) :
    whole Z (Sift.residual n i) = (low (res n (point n i)):ℚ) := by
  let b := Sift.residual n i
  have he : rdiv Z b = b.divisors := by
    apply filter_true_of_mem
    exact fun d hd p hp h => large_prime hn hi hp (h.trans (Nat.mem_divisors.mp hd).1)
  change (∑ d ∈ rdiv Z b, valAt b d) = (low b:ℚ)
  rw [he,low,Int.cast_sum]
  exact sum_congr rfl fun _ _ => by simp [valAt]

theorem whole_total (hn : (2*H)^4 ≤ n) (hf : ¬GoalAt n) (Z : ℕ) :
    ∑ i ∈ candidates n H (primesTo Z), whole Z (Sift.residual n i) ≤ 1 := by
  let S := candidates n H (primesTo Z)
  have hel : ∀ x ∈ S.image (point n), eligible n x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact phase_spec hn (mem_range.mp (mem_filter.mp hi).1)
  have he := low_total hf hel
  rw [sum_image (by intro i _ l _ e; unfold point at e; omega)] at he
  rw [sum_congr rfl (fun i hi => whole_eq hn hi),← Int.cast_sum]
  exact_mod_cast he

end
end Bilinear

end A262954
