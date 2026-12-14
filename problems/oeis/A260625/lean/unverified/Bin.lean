namespace FourSquares13
open ThreeSquares

def Root (D n : ℕ) := ∃ t : ℤ, (n : ℤ) ∣ t^2 + D

lemma reduce_root {D n : ℕ} (hd : 0 < D) (hn : 0 < n) (h : Root D n) :
    ∃ A B C x y : ℤ, 0 < A ∧ -A ≤ 2*B ∧ 2*B ≤ A ∧ A ≤ C ∧
      A*C-B^2 = D ∧ 3*A^2 ≤ 4*D ∧ (n:ℤ) = A*x^2+2*B*x*y+C*y^2 := by
  obtain ⟨t,k,hk⟩ := h
  have he : (n:ℤ)*k-t^2 = D := by linarith
  obtain ⟨p,q,r,s,hps,ha,hb,hb',hc,hdet⟩ :=
    bred_bound n t k (by positivity) (by rw [he]; positivity)
  rw [he] at hdet
  refine ⟨_,_,_,s,-r,ha,hb,hb',hc,hdet,aux_bound _ _ _ _ ha hb hb' hc hdet,?_⟩
  unfold bA bB
  linear_combination -(n:ℤ) * (p*s-q*r+1) * hps

lemma small_forms {A B C D : ℤ} (hd : D=6 ∨ D=14 ∨ D=22)
    (ha : 0<A) (hb : -A ≤ 2*B) (hb' : 2*B ≤ A) (hc : A ≤ C)
    (he : A*C-B^2=D) (hl : 3*A^2 ≤ 4*D) :
    (A=1 ∧ B=0 ∧ C=D) ∨ (A=2 ∧ B=0 ∧ 2*C=D) ∨
      (D=14 ∧ A=3 ∧ (B=1 ∨ B= -1) ∧ C=5) := by
  have h5 : A ≤ 5 := by nlinarith [show D ≤ 22 by omega]
  have hB : -2 ≤ B := by omega
  have hB' : B ≤ 2 := by omega
  interval_cases A <;> interval_cases B <;> norm_num at he <;> omega

lemma square_eight (x : ℤ) : x^2 % 8 = 0 ∨ x^2 % 8 = 1 ∨ x^2 % 8 = 4 := by
  rw [sq,Int.mul_emod]
  have h := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
  have h' := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
  interval_cases x%8 <;> decide

lemma diagonal_norm {D n : ℕ} (hd : D=6 ∨ D=22) (hn : n%8=7) (h : Root D n) :
    ∃ x y : ℤ, (n:ℤ) = x^2 + D*y^2 := by
  obtain ⟨A,B,C,x,y,ha,hb,hb',hc,he,hl,hn'⟩ :=
    reduce_root (by omega) (by omega) h
  rcases small_forms (by omega) ha hb hb' hc he hl with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hc'⟩ | ht
  · exact ⟨x,y,by simpa using hn'⟩
  · have := square_eight x
    have := square_eight y
    rcases hd with rfl|rfl
    · rw [show C=3 by omega] at hn'
      omega
    · rw [show C=11 by omega] at hn'
      omega
  · omega

lemma form14 {n : ℕ} (hn : n%8=3 ∨ n%8=5) (h : Root 14 n) :
    ∃ x y : ℤ, (n:ℤ) = 3*x^2+2*x*y+5*y^2 := by
  obtain ⟨A,B,C,x,y,ha,hb,hb',hc,he,hl,hn'⟩ :=
    reduce_root (by decide) (by omega) h
  have := square_eight x
  have := square_eight y
  rcases small_forms (by omega) ha hb hb' hc he hl with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hc'⟩ | ⟨-,rfl,hb1,rfl⟩
  · norm_num at hn'
    omega
  · rw [show C=7 by omega] at hn'
    norm_num at hn'
    omega
  · rcases hb1 with rfl|rfl
    · exact ⟨x,y, by simpa using hn'⟩
    · exact ⟨x,-y, by rw [hn']; ring⟩

lemma mixed_norm {a b : ℕ} (ha : a%8=3) (hb : b%8=5) (h : Root 14 (a*b)) :
    ∃ x y : ℤ, ((a*b:ℕ) : ℤ) = x^2 + 14*y^2 := by
  obtain ⟨t,ht⟩ := h
  rw [Nat.cast_mul] at ht
  obtain ⟨x,y,h₁⟩ := form14 (.inl ha) ⟨t, dvd_trans (dvd_mul_right _ _) ht⟩
  obtain ⟨u,v,h₂⟩ := form14 (.inr hb) ⟨t, dvd_trans (dvd_mul_left _ _) ht⟩
  refine ⟨3*x*u+x*v+y*u+5*y*v,x*v-y*u,?_⟩
  rw [Nat.cast_mul,h₁,h₂]
  ring

end FourSquares13
