import BadLocal5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}

lemma bad_congr {a b : ℕ} (he : a ≡ b [MOD q]) :
    bad q (f.addMul g a (-1)) ↔ bad q (f.addMul g b (-1)) := by
  have hq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
  simp only [bad,← ZMod.intCast_zmod_eq_zero_iff_dvd,A,C,pivot,addMul]
  push_cast
  rw [hq]

def clean (v : Point) :=
  ∀ q : ℕ, q.Prime → q%4=1 →
    ¬ ((v.x:ZMod q)=0 ∧ (v.y:ZMod q)=0 ∧ (v.N:ZMod q)=0)

lemma avoid (h : f.Produces g v) (hn : clean v) (hr : 0<res v) :
    ∃ k : ℕ, ∀ q : ℕ, q.Prime → q%4=1 → ¬bad q (f.addMul g k (-1)) := by
  classical
  have hh (q : ℕ) : ∃ k : ℕ, q.Prime → q%4=1 → ¬bad q (f.addMul g k (-1)) := by
    by_cases he : q.Prime ∧ q%4=1
    · have : Fact q.Prime := ⟨he.1⟩
      obtain ⟨k,hk⟩ := choice he.2 h (hn q he.1 he.2)
      exact ⟨k,fun _ _ => hk⟩
    exact ⟨0,fun hp hq => (he ⟨hp,hq⟩).elim⟩
  choose a ha using hh
  let s := (res v).natAbs.primeFactors
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset a id s
    (fun _ hi => (Nat.prime_of_mem_primeFactors hi).ne_zero)
    (fun _ hi _ hj => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr)
  refine ⟨k,?_⟩
  intro q hp hq hb
  have : Fact q.Prime := ⟨hp⟩
  have hd := res_div hq (changeBasis h (k:ℤ)) hb
  have hmem : q∈s := Nat.mem_primeFactors.mpr ⟨hp,by
    simpa using (Int.natAbs_dvd_natAbs.mpr hd),by omega⟩
  exact ha q hp hq ((bad_congr (hk q hmem)).mp hb)

end FourSquareRefinement.Avoid
