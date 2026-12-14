import EllipsePencil
namespace FourSquareRefinement.Pencil
variable {n p : ℕ} {a b c h k M W : ℤ}

lemma detCop (hc : IsCoprime c k) : IsCoprime (det c k) k := by
  obtain ⟨u,v,he⟩ := hc
  refine ⟨u^2,2*u*v*c+v^2*k-u^2*k,?_⟩
  unfold det
  linear_combination (u*c+v*k+1)*he

lemma secondDvd (hc : IsCoprime c k) (ht : det c k ∣ k*M+c*shift a b h k) :
    det c k ∣ c*M-k*shift a b h k := by
  apply (detCop hc).dvd_of_dvd_mul_left
  rw [show k*(c*M-k*shift a b h k)=c*(k*M+c*shift a b h k)-det c k*shift a b h k by
    unfold det; ring]
  exact dvd_sub (dvd_mul_of_dvd_right ht _) (dvd_mul_right _ _)

lemma orient (hp : p.Prime) (hd : det c k=p ∨ (det c k=2*p ∧ p≠2))
    (he : ellipse a b c h k M W) :
    det c k ∣ k*M+c*shift a b h k ∨ det c k ∣ k*(-M)+c*shift a b h k := by
  have hd' : (p:ℤ) ∣ det c k := by rcases hd with h|⟨h,_⟩ <;> simp [h]
  have hprod : det c k ∣ (k*M+c*shift a b h k)*(k*(-M)+c*shift a b h k) := by
    refine ⟨shift a b h k^2-k^2*(a^2-W^2),?_⟩
    unfold ellipse det at *
    linear_combination -k^2*he
  have hpr := Nat.prime_iff_prime_int.mp hp
  have hr := hpr.dvd_or_dvd (hd'.trans hprod)
  rcases hd with h|⟨hh,hp2⟩
  · rwa [h]
  have hsum : 2 ∣ (k*M+c*shift a b h k)*(k*(-M)+c*shift a b h k) :=
    dvd_trans (show 2 ∣ det c k by rw [hh]; exact dvd_mul_right _ _) hprod
  have h2 := Int.prime_two.dvd_or_dvd hsum
  have hcop : IsCoprime (2:ℤ) p := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using (Nat.coprime_primes (by decide : Nat.Prime 2) hp).mpr (Ne.symm hp2)
  rw [hh]
  rw [mul_neg] at *
  have join {x : ℤ} (hx : 2 ∣ x) (hy : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
    obtain ⟨i,rfl⟩ := hx
    exact mul_dvd_mul_left 2 (hcop.symm.dvd_of_dvd_mul_left hy)
  exact hr.imp (fun h => join (by omega) h) (fun h => join (by omega) h)

theorem ofPrime (hn : (n:ℤ)=a^2+3*b^2) (hpy : c^2+h^2=k^2) (hk : k≠0)
    (hc : IsCoprime c k) (hp : p.Prime) (hd : det c k=p ∨ (det c k=2*p ∧ p≠2))
    (he : ellipse a b c h k M W)
    (hb : 0 ≤ b) (ho : 0 ≤ -h*(k*a+h*b)) (hl : c^2*(a^2-b^2) ≤ (h*a+k*b)^2) :
    Good n := by
  have f (m : ℤ) (he : ellipse a b c h k m W) (ht : det c k ∣ k*m+c*shift a b h k) :
      Good n := by
    obtain ⟨X,t,Z,h,hs⟩ := fromEllipse hpy hk hc he ht (secondDvd hc ht) (sector hpy he hb ho hl)
    exact sphereGood hn h hs
  rcases orient hp hd he with h|h
  · exact f M he h
  exact f (-M) (by simpa [ellipse] using he) h

end FourSquareRefinement.Pencil
