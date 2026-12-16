import AP
namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

lemma available (n : ℕ) (hn : 8388608 ≤ n) :
    ∃ t D k : ℕ, Admissible t D ∧ 5*t^4+D^2+9*k=5*n ∧ 3*D^2 ≤ k ∧ 0 < k := by
  have h : n%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases he : n%9
  · refine ⟨1,7,(5*n-54)/9,⟨⟨0,by decide⟩,⟨3,by decide⟩,by decide,
      ⟨2,72,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨35,1071,(5*n-8650166)/9,⟨⟨17,by decide⟩,⟨535,by decide⟩,by decide,
      ⟨10290,21000,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨15,629,(5*n-648766)/9,⟨⟨7,by decide⟩,⟨314,by decide⟩,by decide,
      ⟨1000,7290,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨1,1,(5*n-6)/9,⟨⟨0,by decide⟩,⟨0,by decide⟩,by decide,
      ⟨8,18,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨5,63,(5*n-7094)/9,⟨⟨2,by decide⟩,⟨31,by decide⟩,by decide,
      ⟨120,750,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨21,103,(5*n-983014)/9,⟨⟨10,by decide⟩,⟨51,by decide⟩,by decide,
      ⟨4802,5832,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨5,91,(5*n-11406)/9,⟨⟨2,by decide⟩,⟨45,by decide⟩,by decide,
      ⟨90,1000,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨7,189,(5*n-47726)/9,⟨⟨3,by decide⟩,⟨94,by decide⟩,by decide,
      ⟨168,2058,by decide⟩⟩,?_⟩
    norm_num
    omega
  · refine ⟨3,583,(5*n-340294)/9,⟨⟨1,by decide⟩,⟨291,by decide⟩,by decide,
      ⟨2,5832,by decide⟩⟩,?_⟩
    norm_num
    omega

lemma obstruction {n t D k : ℕ} (hh : Hard n) (h1 : a n ≤ 1)
    (hp : Admissible t D) (he : 5*t^4+D^2+9*k=5*n) (hb : 3*D^2 ≤ k) (hk : 0 < k) :
    ∃ p : ℕ, Inert p ∧ p ∣ k ∧ p^2 ≤ k := by
  by_contra h
  have hroot : RootUpToSquare k :=
    root_of_avoid (fun _ hi hd => h (small_inert hk (k_symbol hh hp he) hi hd))
  exact (not_lt_of_ge h1) (sufficient hh hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 he hb hroot)
end A282161
