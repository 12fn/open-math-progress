import DescNonzero
namespace RieselBatch

theorem desc_run_general (k T U b L a₀ : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hb : 0<b) (ha₀ : 0<a₀) (h₀ : b*a₀ < k*U)
    (hg₀ : Gap (a₀^2+T*U*(b*a₀)) (T*U*(k*U)) b)
    (hs : (L+2)*k^(2*L+3)<T)
    (he : (L+2)*k^(3*L+3)<T ∨ Nat.Coprime T k) (hl : k^(2*L)*U<T^L) : False := by
  have ht0 : 0<T := by omega
  have hu0 : 0<U := by obtain ⟨e,rfl⟩ := hu; positivity
  have hsm (i : ℕ) (hi : i ≤ L) : (i+2)*k^(2*i+3)<T :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hk (by omega))) hs
  have reach (i : ℕ) (hi : i ≤ L) :
      ∃ a u P R, DescInv k T U b i a u P R ∧ 0<a ∧ 0<u ∧
       Gap (a^2+T*u*(b*a)) (T*u*(k*u)) (k^(2*i)*b) ∧
       T^i*u ≤ k^(2*i)*U := by
    induction i with
    | zero =>
      refine ⟨a₀,U,1,0,⟨by decide,.inr h₀,by simp [Nat.ModEq],by simp [Nat.ModEq],by simp⟩,ha₀,hu0,?_,by simp⟩
      simpa using hg₀
    | succ i ih =>
      obtain ⟨a,u,P,R,hinv,ha,hu',hgap,hsize⟩ := ih (by omega)
      have hbnd : 2*k^2*k^(2*i)<T := calc
        _ = 2*k^(2+2*i) := by rw [mul_assoc,← pow_add]
        _ ≤ (i+2)*k^(2*i+3) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hk (by omega))
        _ < _ := hsm i (by omega)
      have hbnd' : 2*k*k^(2*i)<T :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by
          rw [sq]; exact Nat.le_mul_of_pos_right k hk))) hbnd
      obtain ⟨v,hv,hg⟩ := desc_first k T _ a b u hk ha hu' hbnd' hgap
      obtain ⟨A,hA,hg'⟩ := desc_second k T _ a b u v hk ha hb hbnd hv hg
      obtain ⟨P',R',hinv',hp,hr⟩ := desc_matrix k T U b i a u P R A v hk hb ht0 hinv hv hA
      have both : 0<A ∧ 0<v := by
        rcases he with he | he
        · apply desc_nonzero k T U b (i+1) A v P' R' ht hu hk (by omega) _ hinv' hp hr
          exact lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hk (by omega))) he
        · exact odd_nonzero k T U b (i+1) A v P' R' he ht hu hk (by omega) (hsm _ hi) hinv' hp hr
      obtain ⟨ha',hv'⟩ := both
      rw [← pow_add,show 2+2*i=2*(i+1) by omega] at hg'
      refine ⟨A,v,P',R',hinv',ha',hv',hg',?_⟩
      calc
        _ = T^i*(T*v) := by rw [pow_succ,mul_assoc]
        _ ≤ T^i*(k^2*u) := Nat.mul_le_mul_left _ (desc_shrink k T b a u A v hb hv hA)
        _ = k^2*(T^i*u) := by ring
        _ ≤ k^2*(k^(2*i)*U) := Nat.mul_le_mul_left _ hsize
        _ = _ := by rw [← mul_assoc, ← pow_add,show 2+2*i=2*(i+1) by omega]
  obtain ⟨_,u,_,_,_,_,hu',_,hsize⟩ := reach L le_rfl
  exact hl.not_ge ((Nat.le_mul_of_pos_right _ hu').trans hsize)

theorem desc_run (k T U b L a₀ : ℕ)
    (ht : ∃ e : ℕ, T = 2^e) (hu : ∃ e : ℕ, U = 2^e)
    (hk : 0<k) (hb : 0<b) (ha₀ : 0<a₀) (h₀ : b*a₀ < k*U)
    (hg₀ : Gap (a₀^2+T*U*(b*a₀)) (T*U*(k*U)) b)
    (hs : (L+2)*k^(3*L+3)<T) (hl : k^(2*L)*U<T^L) : False := by
  apply desc_run_general k T U b L a₀ ht hu hk hb ha₀ h₀ hg₀ _ (.inl hs) hl
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))) hs

end RieselBatch
#print axioms RieselBatch.desc_run_general
#print axioms RieselBatch.desc_run
