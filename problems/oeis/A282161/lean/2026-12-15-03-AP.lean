import Sieve

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def Admissible (t D : ℕ) := Odd t ∧ Odd D ∧ ¬5 ∣ D ∧ Pair t D

lemma shifts9 (r : ℕ) :
    ∃ t D : ℕ, Admissible t D ∧ Root (5*t^4+D^2) ∧
    (5*t^4+D^2) % 9 = (5*r) % 9 := by
  rw [Nat.mul_mod 5 r]
  have h : r%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases r%9
  · exact ⟨1,7,⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,
      ⟨2,72,by decide⟩⟩,⟨7,by decide⟩,by decide⟩
  · exact ⟨35,1071,⟨⟨17,by decide⟩,⟨535,by decide⟩,by decide,
      ⟨10290,21000,by decide⟩⟩,⟨714207,by decide⟩,by decide⟩
  · exact ⟨15,629,⟨⟨7,by decide⟩,⟨314,by decide⟩,by decide,
      ⟨1000,7290,by decide⟩⟩,⟨521899,by decide⟩,by decide⟩
  · exact ⟨1,1,⟨⟨0,by decide⟩,⟨0,by decide⟩,by decide,
      ⟨8,18,by decide⟩⟩,⟨1,by decide⟩,by decide⟩
  · exact ⟨5,63,⟨⟨2,by decide⟩,⟨31,by decide⟩,by decide,
      ⟨120,750,by decide⟩⟩,⟨6529,by decide⟩,by decide⟩
  · exact ⟨21,103,⟨⟨10,by decide⟩,⟨51,by decide⟩,by decide,
      ⟨4802,5832,by decide⟩⟩,⟨305381,by decide⟩,by decide⟩
  · exact ⟨5,91,⟨⟨2,by decide⟩,⟨45,by decide⟩,by decide,
      ⟨90,1000,by decide⟩⟩,⟨6391,by decide⟩,by decide⟩
  · exact ⟨7,189,⟨⟨3,by decide⟩,⟨94,by decide⟩,by decide,
      ⟨168,2058,by decide⟩⟩,⟨20597,by decide⟩,by decide⟩
  · exact ⟨3,583,⟨⟨1,by decide⟩,⟨291,by decide⟩,by decide,
      ⟨2,5832,by decide⟩⟩,⟨189117,by decide⟩,by decide⟩

lemma pair_scale {t D : ℕ} (h : Admissible t D) {c : ℕ} (hc : c ≡ 1 [MOD 90]) :
    Admissible (t*c) (D*c^2) := by
  obtain ⟨ht,hd,h5,a,b,ha,hb,he,hsub⟩ := h
  have hoc : Odd c := Nat.odd_iff.mpr (by unfold Nat.ModEq at hc; omega)
  have hc5 : ¬5 ∣ c := by unfold Nat.ModEq at hc; omega
  have hcpos : 0 < c := by omega
  refine ⟨ht.mul hoc,hd.mul hoc.pow,?_,a*(c:ℤ)^2,b*(c:ℤ)^2,
    by positivity,by positivity,?_,?_⟩
  · intro h
    exact hc5 ((by decide : Nat.Prime 5).dvd_of_dvd_pow
      ((((by decide : Nat.Prime 5).dvd_mul).mp h).resolve_left h5))
  · push_cast
    linear_combination (c:ℤ)^4 * he
  · push_cast
    linear_combination (c:ℤ)^2 * hsub

lemma inert90 {p : ℕ} (hp : Inert p) : ¬p ∣ 90 := by
  have h := inert_large hp
  have h1 : ¬p ∣ 2 := fun e => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) e)
  have h2 : ¬p ∣ 3 := fun e => (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) e)
  have h3 : ¬p ∣ 5 := fun e => (by omega : ¬p ≤ 5) (Nat.le_of_dvd (by decide) e)
  rw [show 90=2*(3*(3*5)) by decide]
  simp only [hp.1.dvd_mul,h1,h2,h3,or_self,not_false_eq_true]

lemma multiplier (M r : ℕ) (hM : 0 < M) :
    ∃ c : ℕ, c ≡ 1 [MOD 90] ∧ ∀ p : ℕ, Inert p → p ∣ M → (p ∣ c ↔ ¬p ∣ r) := by
  classical
  let S := M.primeFactors.filter (fun p => Inert p ∧ ¬p ∣ r)
  have co : (∏ p ∈ S, p).Coprime (90*r) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨_,hi,hr⟩ := Finset.mem_filter.mp hp
    exact hi.1.coprime_iff_not_dvd.mpr (by simp [hi.1.dvd_mul,hr,inert90 hi])
  obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder co 0 1
  refine ⟨c,hc'.of_dvd (dvd_mul_right _ _),?_⟩
  intro p hp hpm
  constructor
  · intro hpc hpr
    have h1 := (hc'.dvd_iff (dvd_mul_of_dvd_right hpr 90)).mp hpc
    exact hp.1.not_dvd_one h1
  · intro hpr
    have hps : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp.1,hpm,hM.ne'⟩,hp,hpr⟩
    exact (Finset.dvd_prod_of_mem (fun x => x) hps).trans (Nat.modEq_zero_iff_dvd.mp hc)

lemma local_shift (M r : ℕ) (hM : 0 < M) :
    ∃ t D : ℕ, Admissible t D ∧ (5*t^4+D^2)%9=(5*r)%9 ∧
      ∀ p : ℕ, Inert p → p ∣ M → (p ∣ 5*t^4+D^2 ↔ ¬p ∣ r) := by
  obtain ⟨t,D,hp,hr,he⟩ := shifts9 r
  obtain ⟨c,hc,hpc⟩ := multiplier M r hM
  refine ⟨t*c,D*c^2,pair_scale hp hc,?_⟩
  rw [show 5*(t*c)^4+(D*c^2)^2=(5*t^4+D^2)*c^4 by ring]
  constructor
  · have h := ((hc.of_dvd (by decide : 9 ∣ 90)).pow 4).mul_left (5*t^4+D^2)
    rw [one_pow, mul_one] at h
    exact h.trans he
  intro p hi hd
  rw [hi.1.dvd_mul, or_iff_right (no_inert_root hr hi), ← hpc p hi hd]
  exact ⟨fun h => hi.1.dvd_of_dvd_pow h, fun h => dvd_pow h (by decide)⟩

lemma arrange (M r : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ t D n k : ℕ, Admissible t D ∧ Hard n ∧ n ≡ r [MOD M] ∧
    5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k ∧
    ∀ p : ℕ, Inert p → p ∣ 160*M → ¬p ∣ k := by
  obtain ⟨t,D,hp,he,hp'⟩ := local_shift (160*M) r (by positivity)
  let C := 5*t^4+D^2
  let L := C+27*D^2+1
  let n := r+288*(M*L)
  have hl : L ≤ M*L := by nlinarith
  have he' : C%9=(5*r)%9 := he
  have hs : C+27*D^2 < 5*n := by unfold n; unfold L at *; omega
  have hk : (5*n-C)%9=0 := by unfold n; omega
  obtain ⟨k,hk'⟩ := Nat.dvd_of_mod_eq_zero hk
  have hnk : C+9*k=5*n := by omega
  have hn : Hard n := by unfold n; unfold Hard at *; omega
  have hmod : n ≡ r [MOD M] := by
    rw [show n=r+288*L*M by unfold n; ring]
    simp
  refine ⟨t,D,n,k,hp,hn,hmod,hnk,by omega,by omega,?_⟩
  intro p hi hd hpk
  have hpm : p ∣ M := by
    rcases hi.1.dvd_mul.mp hd with h|h
    · have h2 : ¬p ∣ 2 := fun e => (by have := inert_large hi; omega : ¬p ≤ 2)
        (Nat.le_of_dvd (by decide) e)
      have h5 : ¬p ∣ 5 := fun e => (by have := inert_large hi; omega : ¬p ≤ 5)
        (Nat.le_of_dvd (by decide) e)
      rw [show 160 = 2^5*5 by decide] at h
      exact (h2 (hi.1.dvd_of_dvd_pow ((hi.1.dvd_mul.mp h).resolve_right h5))).elim
    · exact h
  have h5 : ¬p ∣ 5 := fun e => (by have := inert_large hi; omega : ¬p ≤ 5)
    (Nat.le_of_dvd (by decide) e)
  have hc : p ∣ C ↔ p ∣ r := by
    rw [Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpk 9),hnk,hi.1.dvd_mul,
      or_iff_right h5,hmod.dvd_iff hpm]
  exact iff_not_self (hc.symm.trans (hp' p hi hd))

lemma k_symbol {n t D k : ℕ} (hn : Hard n) (hp : Admissible t D)
    (he : 5*t^4+D^2+9*k=5*n) : J(-5 | k) = 1 := by
  obtain ⟨ht,hd,h5d,_⟩ := hp
  apply symbol_one
  · have hd' : D^2%5 ≠ 0 := fun e => h5d ((by decide : Nat.Prime 5).dvd_of_dvd_pow
      (Nat.dvd_of_mod_eq_zero e))
    have hs : D^2%5=0 ∨ D^2%5=1 ∨ D^2%5=4 := by exact_mod_cast residue5 D
    omega
  · have ht' := (odd_pow ht).2
    have hd' := (odd_pow hd).1
    unfold Hard at hn
    omega

theorem arbitrarily_large (M r N : ℕ) (hM : 0 < M) (hr : Hard r) :
    ∃ n > N, n ≡ r [MOD M] ∧ Hard n ∧ 1 < a n := by
  obtain ⟨t,D,n,k,hp,hn,hnr,he,hb,hk,ha⟩ := arrange M r hM hr
  obtain ⟨j,hj,havoid⟩ := prime_progression (m := 160*M) (by positivity) hk N ha
  let n' := n+288*(M*j)
  have hn' : Hard n' := by unfold n'; unfold Hard at *; omega
  have he' : 5*t^4+D^2+9*(k+160*M*j)=5*n' := by unfold n'; linarith
  have hs := k_symbol hn' hp he'
  have hroot := root_of_avoid (k := k+160*M*j) (fun p hi hd => havoid p hi hd hs)
  refine ⟨n',by have : j ≤ M*j := by nlinarith
                unfold n'; omega, ?_, hn', ?_⟩
  · rw [show n'=n+288*j*M by unfold n'; ring]
    simpa using hnr
  · exact sufficient hn' hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he' (by omega) hroot

end A282161
