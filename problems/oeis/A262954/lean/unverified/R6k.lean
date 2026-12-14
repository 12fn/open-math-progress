import R6j
open OMA.S_oeis_a262954
namespace A262954
namespace SquareSlice
open Finset DivSum
open scoped Classical
noncomputable section
variable {n H i j p q k m r a b x y z u v d w s t : ℕ}

open Full
theorem plus_inert (hp : p.Prime) (hm : ¬IsSquare (2:ZMod p))
    (he : k^2*b+2*v^2=u^2) (hd : p ∣ b) : p ∣ u ∧ p ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  have hh := congrArg (Nat.cast : ℕ → ZMod p) he
  push_cast at hh
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero,zero_add] at hh
  have hv : (v : ZMod p) = 0 := by
    by_contra hv
    apply hm
    refine ⟨(u : ZMod p)/v, ?_⟩
    field_simp
    linear_combination hh
  have hu : (u : ZMod p) = 0 := by simpa [hv] using hh.symm
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hu,(ZMod.natCast_eq_zero_iff _ _).mp hv⟩

theorem plus_square (hb : Squarefree b) (hk : 0 < k) (hp : p.Prime)
    (hd : p ∣ b) (he : k^2*b+2*v^2=u^2) : IsSquare (2:ZMod p) := by
  by_contra hn
  induction k using Nat.strong_induction_on generalizing u v with
  | h k ih =>
    obtain ⟨⟨s,rfl⟩,⟨t,rfl⟩⟩ := plus_inert hp hn he hd
    obtain ⟨a,ha⟩ := hd
    have h₁ : k^2*a + 2*p*t^2 = p*s^2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [ha] at he
      linear_combination he
    have hh : p ∣ k^2*a :=
      (Nat.dvd_add_iff_left (show p ∣ 2*p*t^2 from dvd_mul_of_dvd_left
        (dvd_mul_left _ _) _)).mpr (by rw [h₁]; exact dvd_mul_right ..)
    have h₂ : p ∣ k := by
      rcases hp.dvd_mul.mp hh with h|h
      · exact hp.dvd_of_dvd_pow h
      exact (hp.not_isUnit (hb p (ha ▸ mul_dvd_mul_left p h))).elim
    obtain ⟨r,hr⟩ := h₂
    have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hk : 0 < p*r)
    apply ih r (by nlinarith [hp.two_le]) hr₀ (u := s) (v := t)
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    rw [hr] at he
    linear_combination he

theorem restrict (hx : x^4 < n) (he : 8*n+1=u^2) : Allowed (core n x) 7 := by
  intro p hp hd
  have : Fact p.Prime := ⟨hp⟩
  have ht := odd_dvd (by have := core_mod n x;omega : core n x%2=1) hd
  obtain ⟨k,hk,hb⟩ := spec n x
  apply (ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)).mp
  apply plus_square hb (squarefree_residue hk).1 hp hd (u:=u) (v:=2*x^2)
  rw [hk,Full.value,show 2*(2*x^2)^2=8*x^4 by ring]
  omega


theorem no_semi (hx : x^4 < n) (he : 8*n+1=u^2)
    (ht : n-x^4=8*t^2) : ¬SemiFive (value n x) := by
  rintro ⟨p,q,hp,hq,h₁,h₂,hd⟩
  have hh : p≠q := by
    rintro rfl
    have hu : p^2=(8*t)^2+1 := by
      rw [Full.value,ht] at hd
      nlinarith
    exact hp.ne_one (Fourth.square_gap hu).1
  have hs : Squarefree (p*q) := (Nat.squarefree_mul
    ((Nat.coprime_primes hp hq).mpr hh)).mpr ⟨hp.prime.squarefree,hq.prime.squarefree⟩
  obtain ⟨k,hk,hb⟩ := spec n x
  have ha : core n x = p*q :=
    Sift.sqfree_unique hk (l:=1) (by rw [one_pow,one_mul];exact hd.symm) hb hs
  have := restrict hx he p hp (by rw [ha];exact dvd_mul_right ..)
  omega

theorem pass_iff (hx : x^4 < n) (he : 8*n+1=u^2) :
    (∃ y, P n x y) ↔ ∀ p : ℕ, p.Prime → p ∣ core n x → p%8 = 1 := by
  rw [test_exact_all,test_iff_allowed]
  constructor
  · rintro ⟨_,ha,_⟩ p hp hd
    have := restrict hx he p hp hd
    rcases ha with h|h <;> have := h p hp hd <;> omega
  intro ha
  exact ⟨hx,.inl (fun p hp hd => .inl (ha p hp hd)),fun _ h => no_semi hx he h⟩

theorem misses_iff (hx : x^4 < n) (he : 8*n+1=u^2) :
    (¬∃ y, P n x y) ↔ two7 (core n x) := by
  rw [test_exact_all,and_iff_right hx,and_iff_left (show ∀ t : ℕ,
      n-x^4=8*t^2 → ¬SemiFive (value n x) from fun _ h => no_semi hx he h)]
  change LastPair.testSet (value n x) ≠ ∅ ↔ _
  rw [three_exact]
  apply or_iff_left
  rintro (⟨p,q,r,hp,_,_,hd⟩|⟨p,q,r,s,hp,_,_,_,hd⟩) <;>
    have := restrict hx he p hp.1 ((dvd_mul_right p q).trans ((dvd_mul_right _ _).trans hd)) <;>
    have := hp.2 <;> omega


theorem square_unique (hu : 3 < u) (he : 8*n+1=u^2) :
    OMA.S_oeis_a262954.a n = 1 ↔ thin u ∧ ∀ x : ℕ, 0 < x → x^4 < n → two7 (core n x) := by
  have ht := trivial_pair (by omega) he
  constructor
  · intro h
    have hh : ¬Two n := fun h₂ => by have := (two_iff n).mp h₂;omega
    constructor
    · apply (unique_zero hu he).mp
      intro h₀
      obtain ⟨y,hy,t,hw,hn⟩ := (Set.one_lt_ncard (atX_fin n 0)).mp h₀
      exact hh ⟨_,_,_,_,hy,hw,.inr hn⟩
    intro x hx hl
    apply (misses_iff hl he).mp
    rintro ⟨y,hy⟩
    exact hh ⟨_,_,_,_,ht,hy,.inl hx.ne⟩
  rintro ⟨hs,h⟩
  have h₀ : 0 < OMA.S_oeis_a262954.a n :=
    (Set.ncard_pos (finitePairs n)).mpr ⟨(0,u/2),ht⟩
  have hz {x y : ℕ} (hp : P n x y) : x=0 ∧ y=u/2 := by
    rcases Nat.eq_zero_or_pos x with hh|hh
    · subst x; exact ⟨rfl,same he hs hp⟩
    have hl := (classify.mp ⟨y,hp⟩).1
    exact ((misses_iff hl he).mpr (h x hh hl) ⟨y,hp⟩).elim
  by_contra! hf
  obtain ⟨x,y,v,w,hp,hq,hh⟩ := (two_iff n).mpr (by omega)
  have := hz hp
  have := hz hq
  omega

end
end SquareSlice


end A262954
