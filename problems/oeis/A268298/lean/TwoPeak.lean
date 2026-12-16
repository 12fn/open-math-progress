import TailThree
open Finset OMA.S_oeis_a268298
namespace A268298

theorem two_peak_tail {k M f g x y u b : ℕ} (hm : 0 < M) (h3 : ¬3 ∣ M)
    (hf : f*g=M) (hx : x*y=M) (hf1 : 1 < f) (hx1 : 1 < x) (hne : f ≠ x)
    (hw : ∃ c : ℕ, c ∣ M ∧ 1<c ∧ c ≠ f ∧ c ≠ x)
    (hb : 0<b) (hbu : b+5 ≤ u) (hP : 8*u^2 ≤ 3^(k+1)*M) (hbP : 9*b^2 ≤ 3^(k+1)*M)
    (hs : ∀ c d : ℕ, c*d=M → c ≠ f → c ≠ x → min (3^(k+1)*d) c ≤ b)
    (he : a (3^k*M)=1) :
    let t := 3^(k+1)
    let E := (G (t*g) f + G (t*y) x).natAbs
    0 < E ∧ 2*E ≤ mag (t*M) u ∧ E ≤ 2*mag (t*M) b := by
  let t := 3^(k+1)
  let S := ((M.divisorsAntidiagonal.erase (1,M)).erase (f,g)).erase (x,y)
  let z := fun v : ℕ × ℕ => min (t*v.2) v.1
  let w := fun v : ℕ × ℕ => G (t*v.2) v.1
  have ht : 3 ≤ t := by dsimp [t];rw [pow_succ'];exact Nat.le_mul_of_pos_right _ (by positivity)
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hsub : S ⊆ M.divisorsAntidiagonal :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  have hS : S.Nonempty := by
    obtain ⟨c,⟨d,hd⟩,hc,h1,h2⟩ := hw
    exact ⟨(c,d),mem_erase.mpr ⟨fun h => h2 (Prod.mk.inj h).1,mem_erase.mpr
      ⟨fun h => h1 (Prod.mk.inj h).1,mem_erase.mpr ⟨fun h => hc.ne' (Prod.mk.inj h).1,
        Nat.mem_divisorsAntidiagonal.mpr ⟨hd.symm,hm.ne'⟩⟩⟩⟩⟩
  have hv (v : ℕ × ℕ) (h : v ∈ S) :
      1 < v.1 ∧ 0 < v.2 ∧ v.1*v.2=M ∧ z v ≤ b := by
    have hd := (Nat.mem_divisorsAntidiagonal.mp (hsub h)).1
    have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hsub h))
    have hb' := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hsub h))
    have hd' : ∀ a b, a*b=M → v.1=a → v=(a,b) := by
      intro a b hab ha'
      exact Prod.ext ha' (Nat.eq_of_mul_eq_mul_left ha (by rw [hd,ha',hab]))
    obtain ⟨hnx,h'⟩ := mem_erase.mp h
    obtain ⟨hnf,h'⟩ := mem_erase.mp h'
    have hnu : v.1 ≠ 1 := fun hh => (mem_erase.mp h').1 (hd' 1 M (one_mul _) hh)
    exact ⟨by omega,hb',hd,hs _ _ hd (fun hh => hnf (hd' f g hf hh)) (fun hh => hnx (hd' x y hx hh))⟩
  have hmag (v : ℕ × ℕ) (h : v ∈ S) : |w v| = (mag (t*M) (z v) : ℤ) := by
    obtain ⟨h1,h2,hd,hz⟩ := hv v h
    have h3' : 1 < t*v.2 := lt_of_lt_of_le (by omega : 1 < t) (Nat.le_mul_of_pos_right _ h2)
    dsimp [w,z]
    rw [G,if_neg h1.ne',if_neg h3'.ne',sub_zero,add_zero]
    exact abs_B_min (by omega) (by omega) (by rw [← hd];ring)
      ((Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hz 2)).trans hbP)
  have hh := small_remainder S z w hP hb hbu hbP hS ((min_inj (by omega) ht3 h3).mono hsub)
    (fun v h => lt_min (Nat.mul_pos (by omega) (hv v h).2.1) (by have := (hv v h).1;omega))
    hmag (fun v h => (hv v h).2.2.2)
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hm.ne'⟩
  have h2 : (f,g) ∈ M.divisorsAntidiagonal.erase (1,M) := mem_erase.mpr
    ⟨fun h => hf1.ne' (Prod.mk.inj h).1,Nat.mem_divisorsAntidiagonal.mpr ⟨hf,hm.ne'⟩⟩
  have h3' : (x,y) ∈ (M.divisorsAntidiagonal.erase (1,M)).erase (f,g) := mem_erase.mpr
    ⟨fun h => hne (Prod.mk.inj h).1.symm,mem_erase.mpr ⟨fun h => hx1.ne' (Prod.mk.inj h).1,
      Nat.mem_divisorsAntidiagonal.mpr ⟨hx,hm.ne'⟩⟩⟩
  have hz : ∑ v ∈ M.divisorsAntidiagonal,w v = 0 := (residual (k:=k) hm h3).symm.trans (sub_eq_zero.mpr he)
  have hw1 : w (1,M) = 0 := G_unit (by change 2 < t*M;nlinarith)
  rw [← sum_erase_add _ _ h1,← sum_erase_add _ _ h2,← sum_erase_add _ _ h3',hw1] at hz
  change (∑ v ∈ S,w v) + G (t*y) x + G (t*g) f + 0 = 0 at hz
  have ha : ∑ v ∈ S,w v = -(G (t*g) f + G (t*y) x) := by omega
  rw [ha,Int.natAbs_neg] at hh
  exact hh
#print axioms two_peak_tail
