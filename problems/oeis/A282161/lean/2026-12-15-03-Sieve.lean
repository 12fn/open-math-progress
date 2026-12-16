import Norm

namespace A282161
open OMA.S_oeis_a282161
open scoped NumberTheorySymbols

def Inert (p : ℕ) : Prop := p.Prime ∧ J(-5 | p) = -1

lemma symbol_one {k : ℕ} (h5 : k%5=1 ∨ k%5=4) (h8 : k%8=5 ∨ k%8=6) :
    J(-5 | k) = 1 := by
  rcases h8 with h|h
  · rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (by omega))]
    change J(-5 | k%20)=1
    rcases (show k%20=1 ∨ k%20=9 by omega) with e|e <;> rw [e] <;> norm_num
  · obtain ⟨j,rfl⟩ : ∃ j, k=2*j := ⟨k/2,by omega⟩
    rw [jacobiSym.mul_right' _ (by decide) (by omega),
      jacobiSym.mod_right (-5) (Nat.odd_iff.mpr (show j%2=1 by omega))]
    change J(-5 | 2)*J(-5 | j%20)=1
    rcases (show j%20=3 ∨ j%20=7 by omega) with e|e <;> rw [e] <;> norm_num

lemma prime_root {p : ℕ} (hp : p.Prime) (h : ¬Inert p) : ∃ a : ℕ, p ∣ a^2+5 := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : IsSquare ((-5:ℤ) : ZMod p) := by
    by_contra hh
    exact h ⟨hp,ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hh⟩
  obtain ⟨x,hx⟩ := hs
  refine ⟨x.val,(ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  push_cast at hx ⊢
  rw [ZMod.natCast_zmod_val, sq, ← hx]
  ring

lemma squarefree_root (m : ℕ) (hm : Squarefree m)
    (h : ∀ p : ℕ, Inert p → ¬p ∣ m) : ∃ b : ℕ, m ∣ b^2+5 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m=1
    · exact ⟨0,by simp [h1]⟩
    obtain ⟨p,hp,j,rfl⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨co,_,hj⟩ := Nat.squarefree_mul_iff.mp hm
    have hlt : j < p*j := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hj.ne_zero]
    obtain ⟨a,ha⟩ := prime_root hp (fun hi => h p hi (dvd_mul_right _ _))
    obtain ⟨b,hb⟩ := ih _ hlt hj (fun q hq e => h q hq (dvd_mul_of_dvd_right e _))
    obtain ⟨c,hc,hc'⟩ := Nat.chineseRemainder co a b
    refine ⟨c, co.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
    · exact (((hc.pow 2).add_right 5).dvd_iff (dvd_refl p)).mpr ha
    · exact (((hc'.pow 2).add_right 5).dvd_iff (dvd_refl j)).mpr hb

lemma root_of_avoid {k : ℕ} (h : ∀ p : ℕ, Inert p → ¬p ∣ k) : RootUpToSquare k := by
  obtain ⟨a,b,rfl,ha⟩ := Nat.sq_mul_squarefree k
  obtain ⟨x,hx⟩ := squarefree_root a ha (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
  exact ⟨b,a,mul_comm _ _,x,by exact_mod_cast hx⟩

lemma small_inert {k : ℕ} (hkpos : 0 < k) (hk : J(-5 | k) = 1) {p : ℕ} (hp : Inert p) (hd : p ∣ k) :
    ∃ q : ℕ, Inert q ∧ q ∣ k ∧ q^2 ≤ k := by
  by_cases h : p^2 ≤ k
  · exact ⟨p,hp,hd,h⟩
  obtain ⟨j,rfl⟩ := hd
  have hj : j ≠ 0 := by intro he; simp [he] at hkpos
  rw [jacobiSym.mul_right' _ hp.1.ne_zero hj,hp.2] at hk
  obtain ⟨q,hq,hqj,he⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show J(-5 | j) = -1 by linarith)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hqj
  have hlt : j < p := by nlinarith
  exact ⟨q,⟨hq,he⟩,dvd_mul_of_dvd_right hqj _,by nlinarith⟩

lemma inert_large {p : ℕ} (hp : Inert p) : 5 < p := by
  by_contra! hle
  have h2 := hp.1.two_le
  have h := hp.2
  have hp4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp.1
  rcases (show p=2 ∨ p=3 ∨ p=5 by omega) with rfl|rfl|rfl <;> norm_num at h

lemma no_inert_root {m : ℕ} (h : Root m) {p : ℕ} (hp : Inert p) : ¬p ∣ m := by
  intro hd
  obtain ⟨b,hb⟩ := h
  have ha := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    ((Int.natCast_dvd_natCast.mpr hd).trans hb)
  refine ZMod.nonsquare_of_jacobiSym_eq_neg_one hp.2 ⟨b, ?_⟩
  push_cast at ha ⊢
  linear_combination -ha

lemma prime_progression {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (N : ℕ)
    (h : ∀ p : ℕ, Inert p → p ∣ m → ¬p ∣ k) :
    ∃ j > N, ∀ p : ℕ, Inert p → p ∣ k + m*j → J(-5 | k+m*j) ≠ 1 := by
  let g := k.gcd m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hk
  have hk' : g*(k/g)=k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hm' : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hm0 : m/g ≠ 0 := by intro e; rw [e,mul_zero] at hm'; omega
  obtain ⟨P,hP,hpr,hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (k/g+(m/g)*N) hm0 (Nat.coprime_div_gcd_div_gcd hg)
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (by omega : k/g ≤ P)).mp hmod.symm
  have e : P = k/g + m/g*j := by omega
  have ej : N < j := by
    by_contra! hle
    have := Nat.mul_le_mul_left (m/g) hle
    omega
  have e' : k+m*j=g*P := by rw [e,mul_add, ← mul_assoc g (m/g),hm',hk']
  refine ⟨j,ej,?_⟩
  have hg' (p : ℕ) (hp : Inert p) (hd : p ∣ g) : False :=
    h p hp (hd.trans (Nat.gcd_dvd_right _ _)) (hd.trans (Nat.gcd_dvd_left _ _))
  intro p hp hd h1
  rw [e'] at hd h1
  have he : p=P := by
    have hd' := (hp.1.dvd_mul.mp hd).resolve_left (hg' p hp)
    exact (Nat.prime_dvd_prime_iff_eq hp.1 hpr).mp hd'
  subst p
  rw [jacobiSym.mul_right' _ hg.ne' hpr.ne_zero,hp.2] at h1
  obtain ⟨q,hq,hdq,heq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show J(-5 | g) = -1 by linarith)
  exact hg' q ⟨hq,heq⟩ hdq
end A282161
