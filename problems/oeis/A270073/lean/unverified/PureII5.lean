import PureI5
namespace FourSquareRefinement.Avoid
open Spin Point Sector
variable {n q : ℕ} {v : Point} {f g : Spin} {k j : ℤ}
variable {x y i r s : ℤ}

lemma crt_test (h : f.Produces g v) (hn : v.N=n) (hs : Squarefree n) (hxy : i*x+j*y=1) (hr : 0<res v) :
    ∃ k : ℕ, ∀ q : ℕ, q.Prime → q%4=1 → ¬obstruction q (f.addMul g k (-1)) x y := by
  classical
  have hh (q : ℕ) : ∃ k : ℕ, q.Prime → q%4=1 → ¬obstruction q (f.addMul g k (-1)) x y := by
    by_cases he : q.Prime ∧ q%4=1
    · have : Fact q.Prime := ⟨he.1⟩
      obtain ⟨k,hk⟩ := local_test he.2 h hn hs hxy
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
  have hd := res_div hq (changeBasis h (k:ℤ)) hb.1
  have hmem : q∈s := Nat.mem_primeFactors.mpr ⟨hp,by
    simpa using (Int.natAbs_dvd_natAbs.mpr hd),by omega⟩
  exact ha q hp hq ((test_congr (hk q hmem)).mp hb)


lemma test_scale (h : obstruction q f x y) (d : ℤ) :
    obstruction q (Clifford.scale d f) x y := by
  refine ⟨bad_scale h.1 d,?_⟩
  have he : Sector.left (Clifford.scale d f) x y=d^2*Sector.left f x y := by
    unfold Sector.left Clifford.scale;dsimp;ring
  rw [he]
  exact dvd_mul_of_dvd_right h.2 _

lemma test_mix {a b : ℤ} (ha : (q:ℤ) ∣ a-1) (hb : (q:ℤ) ∣ b) :
    obstruction q (f.addMul g a b) x y → obstruction q f x y := by
  rintro ⟨hh,ht⟩
  refine ⟨(bad_mix ha hb).mp hh,?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb ht ⊢
  push_cast at ha
  have he := sub_eq_zero.mp ha
  simpa [Sector.left,addMul,he,hb] using ht

lemma wide_test (x y : ℤ) (h : f.Produces g v) (hx : 0<v.x*v.y) (hz : v.z≠0)
    (R D : ℤ) (hr : R≠0) (hd : 0≤D) :
    ∃ u t : Spin, u.Produces t v ∧ D*|pivot u|<u.c^2 ∧
      ∀ q : ℕ, (q:ℤ) ∣ R → obstruction q u x y → obstruction q f x y := by
  obtain ⟨c,a,⟨j,hj⟩,⟨i,hi⟩,he⟩ := close f.a f.c hx (mul_ne_zero hr hz) hd
  obtain ⟨r,s,hr',hs',ha,hc⟩ := mix h R i j
  rw [← hi,show f.a+(a-f.a)=a by ring] at ha
  rw [← hj,show f.c+(c-f.c)=c by ring] at hc
  obtain ⟨u,t,hu,d,heq⟩ := normalize h r s
  refine ⟨u,t,hu,?_,?_⟩
  · have hh : D*|Sector.left (Clifford.scale d u) v.x v.y|<(Clifford.scale d u).c^2 := by
      rw [← heq,Sector.left,ha,hc,mul_comm _ v.y,mul_comm _ v.x]
      exact he
    have hw := shrink hh
    rw [← (coords (kernel hu)).1,abs_mul] at hw
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hd) hw
    have h₁ : 1≤|v.z| := by have := abs_pos.mpr hz;omega
    exact le_mul_of_one_le_right (abs_nonneg _) h₁
  intro q hd' hb
  have hb' := test_scale hb d
  rw [← heq] at hb'
  exact (test_mix (hd'.trans hr') (hd'.trans hs')) hb'

end FourSquareRefinement.Avoid
