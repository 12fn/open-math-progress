import Beyond
namespace A282161.Sum
open scoped NumberTheorySymbols
open Finset

def BadExp (n : ℕ) := ∃ p, Inert p ∧ Odd (n.factorization p)
def Single (n : ℕ) := ∃ p s : ℕ, p.Prime ∧ chi p=1 ∧ n=p*s^2
def Cases (n : ℕ) := (R n=0 → BadExp n) ∧ (R n=1 → IsSquare n) ∧ (R n=2 → Single n)

lemma prime_cases {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h5 : p≠5) (e : ℕ) :
    Cases (p^e) := by
  have hn : J(-5 | p) ≠ 0 := jacobiSym.ne_zero (by
    change Nat.gcd 5 p=1
    exact (Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (Ne.symm h5))
  have hc : chi p=1 ∨ chi p= -1 := by
    rw [chi,if_pos (hp.odd_of_ne_two h2)]
    exact (jacobiSym.trichotomy (-5) p).resolve_left hn
  rcases hc with hc|hc
  · have hr : R (p^e)=(e:ℤ)+1 := by rw [r_prime hp,hc];simp
    refine ⟨by omega,fun h => ?_,fun h => ?_⟩
    · rw [show e=0 by omega,pow_zero]
      exact ⟨1,by simp⟩
    exact ⟨p,1,hp,hc,by rw [show e=1 by omega];ring⟩
  have hi : Inert p := by
    rw [chi,if_pos (hp.odd_of_ne_two h2)] at hc
    exact ⟨hp,hc⟩
  have hrec (i : ℕ) : R (p^(i+2))=R (p^i) := by
    rw [prime_step hp h5,if_neg h2,hc];ring
  have hev (i : ℕ) : R (p^(i+i))=1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [show i+1+(i+1)=i+i+2 by omega,hrec,ih]
  have hod (i : ℕ) : R (p^(2*i+1))=0 := by
    induction i with
    | zero => rw [r_prime hp,hc];norm_num [sum_range_succ]
    | succ i ih => rw [show 2*(i+1)+1=2*i+1+2 by omega,hrec,ih]
  rcases Nat.even_or_odd e with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [Cases,hev]
    exact ⟨by omega,fun _ => ⟨p^i,pow_add _ _ _⟩,by omega⟩
  · rw [Cases,hod]
    refine ⟨fun _ => ⟨p,hi,?_⟩,by omega,by omega⟩
    rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,smul_eq_mul,mul_one]
    exact ⟨i,rfl⟩

lemma bad_extend {m n : ℕ} (hm : m≠0) (hn : n≠0) (hc : m.Coprime n)
    (h : BadExp m) : BadExp (m*n) := by
  obtain ⟨p,hp,he⟩ := h
  have hd : p ∣ m := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at he
    exact (by decide : ¬Odd 0) he
  have hd' := hp.1.coprime_iff_not_dvd.mp (hc.coprime_dvd_left hd)
  refine ⟨p,hp,?_⟩
  rwa [Nat.factorization_mul hm hn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd',add_zero]

lemma single_mul {m n : ℕ} (hm : Single m) (hn : IsSquare n) : Single (m*n) := by
  obtain ⟨p,s,hp,hc,rfl⟩ := hm
  obtain ⟨x,rfl⟩ := hn
  exact ⟨p,s*x,hp,hc,by ring⟩

lemma classify {k : ℕ} (ho : Odd k) (hk : ¬5 ∣ k) : Cases k := by
  induction k using Nat.recOnPrimeCoprime with
  | zero => simp at hk
  | prime_pow p e hp =>
    by_cases he : e=0
    · simp [Cases,he]
    have h₂ : p≠2 := by
      intro h
      subst p
      rw [Nat.odd_iff] at ho
      have := dvd_pow_self 2 he
      omega
    exact prime_cases hp h₂ (by rintro rfl;exact hk (dvd_pow_self _ he)) e
  | coprime m n hm hn hc ih ih' =>
    obtain ⟨hom,hon⟩ := Nat.odd_mul.mp ho
    have h₁ : ¬5 ∣ m := fun h => hk (dvd_mul_of_dvd_left h _)
    have h₂ : ¬5 ∣ n := fun h => hk (dvd_mul_of_dvd_right h _)
    obtain ⟨am,bm,cm⟩ := ih hom h₁
    obtain ⟨an,bn,cn⟩ := ih' hon h₂
    have hm₀ := (label_count h₁).1
    have hn₀ := (label_count h₂).1
    rw [Cases,r_mul hc]
    refine ⟨?_,?_,?_⟩
    · intro h
      rcases mul_eq_zero.mp h with h|h
      · exact bad_extend (by omega) (by omega) hc (am h)
      rw [mul_comm]
      exact bad_extend (by omega) (by omega) hc.symm (an h)
    · intro h
      have h' : 0<R m ∧ 0<R n := by
        constructor <;> by_contra! h' <;> nlinarith
      exact (bm (by nlinarith)).mul (bn (by nlinarith))
    · intro h
      have h' : 0<R m ∧ 0<R n := by
        constructor <;> by_contra! h' <;> nlinarith
      by_cases he : R m=1
      · rw [mul_comm]
        exact single_mul (cn (by rw [he,one_mul] at h;exact h)) (bm he)
      have hm₂ : 2 ≤ R m := by omega
      have he' : R n=1 := by nlinarith
      rw [he',mul_one] at h
      exact single_mul (cm h) (bn he')
end A282161.Sum
