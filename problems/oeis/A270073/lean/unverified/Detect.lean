import Recovery
namespace FourSquareRefinement.Cornacchia

variable {A B C n d N h : ℤ}

def Fits (n A B C : ℤ) (st : ℤ × ℤ) :=
  (A*st.1+B*st.2)^2 < A*n ∧ (A*C-B^2)*st.2^2 ≤ A*n

lemma fits_of_value {a b : ℤ} (hD : 0 < A*C-B^2) (hb : b≠0) (he : n=F A B C a b) :
    Fits n A B C (a,b) := by
  rw [he]
  exact smallFirst hD hb (identity A B C a b)

theorem value_of_fits (cl : Class n A B C d N h) (hA : 0<A) (ha : A<n)
    (hD : 0<A*C-B^2) (hf : Fits n A B C (run n A B d N h)) :
    let st := run n A B d N h
    n=F A B C st.1 st.2 := by
  let uv := pick (A*n) (A*N) (A*h+B*d)
  let st := run n A B d N h
  obtain ⟨hv,⟨j,hj⟩,ht,_⟩ := cl.run_eq hA ha
  have hb : st.2≠0 := ht.symm ▸ mul_ne_zero cl.hd.ne' hv
  have hm : n ∣ F A B C st.1 st.2 := by
    rw [hj,ht]; exact cl.multiple uv.2 j
  have hi := identity A B C st.1 st.2
  have hl : 0 < A * F A B C st.1 st.2 := by
    rw [hi]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hD (sq_pos_of_ne_zero hb))
  have hu : A * F A B C st.1 st.2 < A*n*2 := by linarith only [hi,hf.1,hf.2]
  obtain ⟨k,hk⟩ := hm
  rw [hk,← mul_assoc] at hl hu
  have hp := mul_pos hA (hA.trans ha)
  have he : k=1 := by
    have h₁ := pos_of_mul_pos_right hl hp.le
    have h₂ := lt_of_mul_lt_mul_left hu hp.le
    omega
  exact (hk.trans (by rw [he,mul_one])).symm

theorem detects {n : ℕ} (hs : Squarefree n) (hA : 0<A) (ha : A<n) (hD : 5 ≤ A*C-B^2)
    (P : ℤ → ℤ → Prop) (hP : ∀ a b, P a b → P (-a) (-b)) :
    (∃ a b : ℤ, (n:ℤ)=F A B C a b ∧ P a b) ↔
    ∃ d N h : ℤ, Class n A B C d N h ∧
      let st := run n A B d N h
      Fits n A B C st ∧ P st.1 st.2 := by
  constructor
  · rintro ⟨a,b,he,hp⟩
    obtain ⟨d,N,h,cl,hr⟩ := recover hA ha hD (primitive hs he) he
    obtain ⟨hv,_,ht,_⟩ := cl.run_eq hA ha
    have hb : (run n A B d N h).2≠0 := ht.symm ▸ mul_ne_zero cl.hd.ne' hv
    refine ⟨d,N,h,cl,?_⟩
    rcases hr with hr|hr <;> rw [hr] at hb ⊢
    · exact ⟨fits_of_value (by omega) hb he,hp⟩
    · refine ⟨fits_of_value (by omega) hb ?_,hP a b hp⟩
      rw [he]; unfold F; ring
  · rintro ⟨d,N,h,cl,hf,hp⟩
    exact ⟨_,_,value_of_fits cl hA ha (by omega) hf,hp⟩

end FourSquareRefinement.Cornacchia
