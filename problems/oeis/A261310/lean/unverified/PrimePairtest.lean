import BarrierPlan
open OMA.S_oeis_a261310 Finset
namespace ZeroSpacing.Word
variable {c d e m r t q p s x y z R : ℕ} {l u v w : List ℕ} {S : Finset ℕ}

variable {M U H : ℕ}

structure PrimesOf (l : List ℕ) (M R : ℕ) : Prop where
  primes : ∀ r ∈ l, Nat.Prime r
  size : ∀ r ∈ l, r ≤ R
  divides : ∀ r ∈ l, r ∣ M
  positive : 0 < M

theorem prime_lcm (hs : ∀ t ∈ S, t.Coprime p) : (S.lcm id).Coprime p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [Finset.lcm_insert]
    change (Nat.lcm t (S.lcm id)).Coprime p
    exact ((hs t (by simp)).mul_left (ih (fun r hr => hs r (by simp [hr])))).of_dvd_left
      (Nat.lcm_dvd_mul _ _)

theorem lcm_pair (h : Word c l) (f : PrimesOf l M R)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p < q)
    (hu : ∀ x ∈ l, x ≠ p → x ≠ q → U ≤ x) :
    ∃ H, 0<H ∧ p*q*H ≤ M ∧ H.Coprime 10 ∧ q.Coprime (10*H) ∧
      ∀ x ∈ l, pairLetters p q x ∨ (U≤x ∧ x ∣ H) := by
  let S := (l.toFinset.erase p).erase q
  let H := S.lcm id
  have hf (x) (hx : x ∈ S) : x∈l ∧ x ≠ p ∧ x ≠ q := by
    simpa [S,and_assoc,and_left_comm,and_comm] using hx
  have hd : H ∣ M := Finset.lcm_dvd (fun x hx => f.divides x (hf x hx).1)
  have ha : H.Coprime p := prime_lcm (fun x hx =>
    (Nat.coprime_primes (f.primes x (hf x hx).1) (f.primes p hp)).mpr (hf x hx).2.1)
  have hb : H.Coprime q := prime_lcm (fun x hx =>
    (Nat.coprime_primes (f.primes x (hf x hx).1) (f.primes q hq)).mpr (hf x hx).2.2)
  have hc : p.Coprime q := (Nat.coprime_primes (f.primes p hp) (f.primes q hq)).mpr hne.ne
  refine ⟨H,Nat.pos_of_dvd_of_pos hd f.positive,Nat.le_of_dvd f.positive
    ((ha.mul_right hb).symm.mul_dvd_of_dvd_of_dvd
      (hc.mul_dvd_of_dvd_of_dvd (f.divides p hp) (f.divides q hq)) hd),
    prime_lcm (fun x hx => (h.letter_info (hf x hx).1).2),
    (h.letter_info hq).2.mul_right hb.symm,?_⟩
  intro x hx
  by_cases he : pairLetters p q x
  · exact .inl he
  unfold pairLetters at he
  push Not at he
  exact .inr ⟨hu x hx he.1 he.2, Finset.dvd_lcm (f:=id) (by simp [S,hx,he])⟩


theorem pair_13 (h : Word c l) (f : PrimesOf l M R)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p < q)
    (hu : ∀ x ∈ l, x ≠ p → x ≠ q → U ≤ x)
    (h3 : 3≤p) (h5 : 5≤q) (ha : p≤U) (hw : q+2*p ≤ 2*U+3)
    (ht : 13*pairTries p ≤ p*q) :
    13*distance l < M+78*R := by
  obtain ⟨H,hh,hM,hp',hq',hl⟩ := h.lcm_pair f hp hq hne hu
  have hd := (pair_plan h3 hne h5 ha hw).bound h hl hh hp' hq'
  have hb := (Nat.mul_le_mul_right H ht).trans hM
  rw [mul_assoc] at hb
  have := f.size q hq
  omega

theorem pair_13_easy (h : Word c l) (f : PrimesOf l M R)
    (hp : p ∈ l) (hq : q ∈ l) (hne : p < q)
    (hu : ∀ x ∈ l, x ≠ p → x ≠ q → U ≤ x) (ht : 13≤p*q)
    (hs : ∀ {c u}, Word c u → (∀ x ∈ u, pairLetters p q x) → distance u ≤ U) :
    13*distance l < M+78*R := by
  obtain ⟨H,hh,hM,hp',hq',hl⟩ := h.lcm_pair f hp hq hne hu
  have hplan : BarrierPlan (pairLetters p q) q 0 U (min U (3*q)) 1 ∅ := by
    refine ⟨by omega,by simp,by omega,?_,?_⟩
    · intro c u h' hu'
      have := h'.pair_bound (f.primes p hp).one_lt hne hu'
      exact le_min (hs h' hu') (by omega)
    intro c u z h' hu' hd _
    exact absurd (hs h' hu') hd.not_ge
  have hd := hplan.bound h hl hh hp' hq'
  have := (Nat.mul_le_mul_right H ht).trans hM
  have := f.size q hq
  rw [one_mul] at hd
  omega

end ZeroSpacing.Word

