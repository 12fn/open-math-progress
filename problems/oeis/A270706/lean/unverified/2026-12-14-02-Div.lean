import Pairs
import Gap
namespace A270706
open Finset

def chi (m : ℕ) : ℤ :=
  if m%8 = 1 ∨ m%8 = 3 then 1 else if m%8 = 5 ∨ m%8 = 7 then -1 else 0

lemma chi_mul (m n : ℕ) : chi (m*n) = chi m * chi n := by
  have tab : ∀ a b : Fin 8, chi (a.val*b.val) = chi a.val * chi b.val := by decide
  have h := tab ⟨m%8,by omega⟩ ⟨n%8,by omega⟩
  unfold chi at h ⊢
  rw [Nat.mul_mod]
  simpa only [Nat.mod_mod] using h

def total (m : ℕ) : ℤ := ∑ d ∈ m.divisors, chi d

lemma total_mul_inert {p k : ℕ} (hp : Inert p) :
    total (p*k) + total k = ∑ d ∈ k.divisors with ¬p ∣ d, chi d := by
  have hp0 := hp.1.pos
  have he : chi p = -1 := by unfold chi; have := hp.2; split_ifs <;> omega
  have hj : (∑ d ∈ (p*k).divisors with p ∣ d, chi d) = -total k := by
    unfold total
    rw [← sum_neg_distrib]
    symm
    apply sum_bij (fun d _ => p*d)
    · intro d hd
      obtain ⟨hd,hk⟩ := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨mul_dvd_mul_left p hd,mul_ne_zero hp0.ne' hk⟩,dvd_mul_right ..⟩
    · intro d _ e _ h
      exact Nat.eq_of_mul_eq_mul_left hp0 h
    · intro d hd
      obtain ⟨hd,⟨e,rfl⟩⟩ := mem_filter.mp hd
      obtain ⟨he,hn⟩ := Nat.mem_divisors.mp hd
      exact ⟨e,Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hp0 he,
        right_ne_zero_of_mul hn⟩,rfl⟩
    · intro d _
      rw [chi_mul,he,neg_one_mul]
  have hd : ((p*k).divisors.filter fun d => ¬ p ∣ d) =
      (k.divisors.filter fun d => ¬p ∣ d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨(hp.1.coprime_iff_not_dvd.mpr hn).symm.dvd_of_dvd_mul_left h,
        right_ne_zero_of_mul hk⟩,hn⟩
    · rintro ⟨⟨h,hk⟩,hn⟩
      exact ⟨⟨dvd_mul_of_dvd_right h _,mul_ne_zero hp0.ne' hk⟩,hn⟩
  have h := sum_filter_add_sum_filter_not (p*k).divisors (fun d => p ∣ d) chi
  rw [hj,hd] at h
  exact (by unfold total at *; linarith)


lemma no_pair_total_zero {m : ℕ} (hm : m%8 = 1)
    (hn : ¬∃ u : ℕ, m = u^2) (hf : ¬ PositiveNorm m) : total m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨p,q,hp,_,_,hd⟩ := inert_pair hm hn hf
    obtain ⟨k,ek⟩ := dvd_of_mul_right_dvd hd
    have h := total_mul_inert (k := k) hp
    rw [ek]
    by_cases hpk : p ∣ k
    · obtain ⟨r,rfl⟩ := hpk
      have em : m = p^2*r := by rw [ek,sq,mul_assoc]
      have r0 : 0 < r := by
        by_contra! he
        rw [show r = 0 by omega,mul_zero] at em
        omega
      have hlt : r < m := by
        rw [em]; exact lt_mul_of_one_lt_left r0 (one_lt_pow₀ hp.1.one_lt (by decide))
      have ns : ¬ ∃ u : ℕ, r = u^2 := by
        rintro ⟨u,hu⟩
        exact hn ⟨p*u,by rw [em,hu,mul_pow]⟩
      have nf : ¬ PositiveNorm r := fun h => hf (em.symm ▸ scale_norm hp.1.pos h)
      have hr := ih r hlt (core_mod hm em) ns nf
      have hh := total_mul_inert (k := r) hp
      have e : ((p*r).divisors.filter fun d => ¬p ∣ d) =
          (r.divisors.filter fun d => ¬p ∣ d) := by
        ext d
        simp only [mem_filter,Nat.mem_divisors]
        constructor
        · rintro ⟨⟨h,hk⟩,hu⟩
          exact ⟨⟨(hp.1.coprime_iff_not_dvd.mpr hu).symm.dvd_of_dvd_mul_left h,
            right_ne_zero_of_mul hk⟩,hu⟩
        · rintro ⟨⟨h,hk⟩,hu⟩
          exact ⟨⟨dvd_mul_of_dvd_right h _,mul_ne_zero hp.1.ne_zero hk⟩,hu⟩
      rw [e] at h
      linarith
    · have he : (k.divisors.filter fun d => ¬ p ∣ d) = k.divisors := by
        apply filter_true_of_mem
        exact fun d h e => hpk (e.trans (Nat.mem_divisors.mp h).1)
      rw [he] at h
      unfold total at *
      linarith

lemma chi_complement {m d : ℕ} (hm : m%8=1) (hd : d ∣ m) :
    chi (m/d) = chi d := by
  have h : chi (m/d)*chi d = 1 := by
    rw [← chi_mul, Nat.div_mul_cancel hd]
    simp [chi,hm]
  unfold chi at *
  split_ifs at * <;> norm_num at *

lemma total_halves {m D : ℕ} (hm : m%8=1) (hlo : D^2 < m)
    (hhi : m < (D+1)^2) :
    total m = 2 * ∑ d ∈ m.divisors with d ≤ D, chi d := by
  have h (d : ℕ) (hd : d ∈ m.divisors) :
      m/d ∈ m.divisors ∧ m/(m/d) = d ∧ (d ≤ D ↔ ¬m/d ≤ D) := by
    obtain ⟨hd,h₀⟩ := Nat.mem_divisors.mp hd
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd,h₀⟩,
      Nat.div_div_self hd h₀, ?_⟩
    have e := Nat.div_mul_cancel hd
    constructor
    · intro hd' hl
      have := Nat.mul_le_mul hl hd'
      nlinarith
    · intro hl
      by_contra! hh
      have := Nat.mul_le_mul (show D+1 ≤ m/d by omega) hh
      nlinarith
  have e : (∑ d ∈ m.divisors with d ≤ D, chi d) =
      ∑ d ∈ m.divisors with ¬d ≤ D, chi d := by
    apply sum_bij (fun d _ => m/d)
    · intro d hd
      obtain ⟨hd,h₀⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(h d hd).1,(h d hd).2.2.mp h₀⟩
    · intro i hi j hj e
      rw [← (h i (mem_filter.mp hi).1).2.1,e,(h j (mem_filter.mp hj).1).2.1]
    · intro d hd
      obtain ⟨hd,h₀⟩ := mem_filter.mp hd
      obtain ⟨h1,h2,h3⟩ := h d hd
      exact ⟨m/d,mem_filter.mpr ⟨h1,by tauto⟩,h2⟩
    · intro d hd
      exact (chi_complement hm (Nat.mem_divisors.mp (mem_filter.mp hd).1).1).symm
  unfold total
  rw [←sum_filter_add_sum_filter_not _ (fun d => d ≤ D),←e,two_mul]


def truncSum (D m : ℕ) := ∑ d ∈ Icc 1 D, if d ∣ m then chi d else 0

lemma trunc_eq {D m : ℕ} (hm : 0 < m) :
    truncSum D m = ∑ d ∈ m.divisors with d ≤ D, chi d := by
  unfold truncSum
  rw [←sum_filter]
  congr 1
  ext d
  simp only [mem_filter,mem_Icc,Nat.mem_divisors]
  exact ⟨fun h => ⟨⟨h.2,hm.ne'⟩,h.1.2⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm,h.2⟩,h.1.1⟩⟩

lemma fixed_cutoff {m D : ℕ} (h8 : m%8=1) (h1 : D^2 < m+D) (h2 : m < (D+1)^2)
    (he : m ≠ D^2) (hf : ¬ PositiveNorm m) : truncSum D m = 0 := by
  have hp : 0 < m := by omega
  have hn : ¬∃ u : ℕ, m = u^2 := by
    rintro ⟨u,h⟩
    rcases lt_trichotomy u D with hlt|heq|hgt
    · nlinarith
    · exact he (by rw [h,heq])
    · nlinarith
  have h := no_pair_total_zero h8 hn hf
  rw [trunc_eq hp]
  rcases lt_or_gt_of_ne he with lt|gt
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by intro e; rw [e] at lt; omega)
    have nd : ¬k+1 ∣ m := by
      rintro ⟨j,hj⟩
      rcases le_or_gt j k with hj'|hj' <;> nlinarith
    have e : (m.divisors.filter (fun d => d ≤ k+1)) = m.divisors.filter (fun d => d ≤ k) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors]
      by_cases hh : d=k+1
      · subst d; simp [nd]
      · exact and_congr_right fun _ => by omega
    rw [e]
    rw [total_halves h8 (by nlinarith : k^2 < m) lt] at h
    omega
  · rw [total_halves h8 gt h2] at h
    omega


def cutoff (n : ℕ) := Nat.sqrt (8*n+1)

def visible (n : ℕ) (x : ℕ) : Prop :=
  0 < x ∧ 4*x^3*(x+1) < cutoff n ∧
    truncSum (cutoff n) (shift n x).toNat ≠ 0

lemma visible_rep_or_sq {n x : ℕ} (h : visible n x) :
    (∃ t, OMA.S_oeis_a270706.Represents n t ∧ t.1 = x) ∨
      shift n x = ((cutoff n:ℕ):ℤ)^2 := by
  obtain ⟨hx,hg,ht⟩ := h
  have h1 : (cutoff n)^2 ≤ 8*n+1 := by rw [sq]; exact Nat.sqrt_le _
  have h2 : 8*n+1 < (cutoff n + 1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have h3 : cutoff n ≤ 8*n+1 := by nlinarith
  have h4 : shift n x + (4*x^3*(x+1):ℕ) = 8*(n:ℤ)+1 := by
    unfold shift; push_cast; ring
  have h8 := shift_mod n x
  have e : shift n x = ((shift n x).toNat : ℤ) := by omega
  by_cases he : (shift n x).toNat = (cutoff n)^2
  · right; rw [e,he,Nat.cast_pow]
  · left
    refine from_norm (by omega : (x:ℤ) ≠ 0) e ?_
    by_contra hf
    apply ht
    apply fixed_cutoff (by omega) (by omega) _ he hf
    have := Nat.zero_le (4*x^3*(x+1))
    omega

lemma shift_strict {n x y : ℕ} (h : x < y) : shift n y < shift n x := by
  unfold shift
  apply sub_lt_sub_left
  have hy : (0:ℤ) < y := by omega
  gcongr

theorem visible_bound {n : ℕ} (hf : ¬ DoubleRep n)
    (s : Finset ℕ) (hs : ∀ i ∈ s, visible n i) : s.card ≤ 2 := by
  classical
  let P := fun i : ℕ => shift n i = ((cutoff n:ℕ):ℤ)^2
  have h1 : (s.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have e := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((shift_strict (n := n) h).ne e.symm)
    · exact h
    · exact False.elim ((shift_strict (n := n) h).ne e)
  have h2 : (s.filter fun i => ¬P i).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hni⟩ := mem_filter.mp hi
    obtain ⟨hj,hnj⟩ := mem_filter.mp hj
    obtain ⟨u,hu,eu⟩ := (visible_rep_or_sq (hs i hi)).resolve_right hni
    obtain ⟨v,hv,ev⟩ := (visible_rep_or_sq (hs j hj)).resolve_right hnj
    have e : u = v := by by_contra ne; exact hf ⟨u,v,hu,hv,ne⟩
    rw [e,ev] at eu
    omega
  rw [←card_filter_add_card_filter_not P]
  exact Nat.add_le_add h1 h2

end A270706
