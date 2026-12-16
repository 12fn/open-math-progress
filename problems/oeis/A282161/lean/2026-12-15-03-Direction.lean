import Rounding

namespace A282161.Box
open Finset

def pack (L a b : ℕ) (U : ℤ) := a+(b+1)*((U+L).toNat/b)

lemma pack_bound {L a b : ℕ} {U : ℤ} (ha : a ≤ b) (hb : b ≤ L)
    (hu : U ≤ L) : pack L a b U ≤ 5*L := by
  have h := Nat.mul_div_le (U+L).toNat b
  have h' := Nat.div_le_self (U+L).toNat b
  unfold pack
  rw [add_mul,one_mul]
  omega

lemma unpack {L a a' b : ℕ} {U V U' V' : ℤ} (ha : a ≤ b) (ha' : a' ≤ b)
    (hb : 0 < b) (hc : Nat.Coprime a b) (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (he : (a:ℤ)*U+b*V=a'*U'+b*V') (hp : pack L a b U=pack L a' b U') :
    a=a' ∧ U=U' ∧ V=V' := by
  unfold pack at hp
  have haa := congrArg (· % (b+1)) hp
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : a<b+1),
    Nat.mod_eq_of_lt (by omega : a'<b+1)] at haa
  subst a'
  have hq := Nat.eq_of_mul_eq_mul_left (by omega : 0<b+1) (Nat.add_left_cancel hp)
  have hd : (b:ℤ) ∣ (a:ℤ)*(U'-U) := ⟨V-V', by linarith⟩
  have h := (Nat.isCoprime_iff_coprime.mpr hc.symm).dvd_of_dvd_mul_left hd
  have hm : (U+L).toNat ≡ (U'+L).toNat [MOD b] := by
    rw [Nat.modEq_iff_dvd,show (↑(U'+L).toNat:ℤ) - ↑(U+L).toNat=U'-U by omega]
    exact h
  unfold Nat.ModEq at hm
  have ex := Nat.div_add_mod (U+L).toNat b
  rw [hq,hm,Nat.div_add_mod] at ex
  have huu : U=U' := by omega
  rw [huu] at he
  exact ⟨rfl,huu,mul_left_cancel₀ (by omega : (b:ℤ) ≠ 0) (add_left_cancel he)⟩

lemma primitive {g A B : ℕ} (hg : 0 < g) (he : A.gcd B = g) (hab : A ≤ B) :
    g*(A/g)=A ∧ g*(B/g)=B ∧ 0<B/g ∧ Nat.Coprime (A/g) (B/g) := by
  subst g
  have h : 0 < B := by by_contra! hn; simp [show B=0 by omega,show A=0 by omega] at hg
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)) hg,Nat.coprime_div_gcd_div_gcd hg⟩

lemma equal_direction {L g A B A' B' : ℕ} {U V U' V' : ℤ}
    (hg : 0 < g) (he : A.gcd B = g) (he' : A'.gcd B' = g)
    (hab : A ≤ B) (hab' : A' ≤ B') (hu : -(L:ℤ) ≤ U) (hu' : -(L:ℤ) ≤ U')
    (heq : (A:ℤ)*U+B*V=A'*U'+B'*V')
    (hc : (B/g,pack L (A/g) (B/g) U)=(B'/g,pack L (A'/g) (B'/g) U')) :
    A=A' ∧ B=B' ∧ U=U' ∧ V=V' := by
  obtain ⟨ha,hb,hb₀,hco⟩ := primitive hg he hab
  obtain ⟨ha',hb',-,-⟩ := primitive hg he' hab'
  obtain ⟨h,hp⟩ := Prod.mk.inj hc
  have hBB : B=B' := by rw [← hb,← hb',h]
  subst B'
  have heq' : (↑(A/g):ℤ)*U+↑(B/g)*V=↑(A'/g)*U'+↑(B/g)*V' := by
    apply mul_left_cancel₀ (by omega : (g:ℤ) ≠ 0)
    rw [mul_add,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
      ← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,ha,hb,ha']
    exact heq
  obtain ⟨hA,hUV⟩ := unpack (Nat.div_le_div_right hab) (Nat.div_le_div_right hab')
    hb₀ hco hu hu' heq' hp
  exact ⟨by rw [← ha,← ha',hA],rfl,hUV⟩

lemma one_side {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ B i ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ L/g*(5*L+1) := by
  let f := fun i => (B i/g,pack L (A i/g) (B i/g) (U i))
  suffices S.card ≤ ((Icc 1 (L/g)) ×ˢ range (5*L+1)).card by
    simpa [Nat.card_Icc] using this
  apply card_le_card_of_injOn f
  · intro i h
    obtain ⟨h₁,h₂,h₃,-,h₅,-⟩ := he i h
    have hp := (primitive hg h₁ h₂).2.2.1
    have hl : B i/g ≤ L/g := Nat.div_le_div_right h₃
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp,hl⟩,mem_range.mpr
      (Nat.lt_succ_of_le (pack_bound (Nat.div_le_div_right h₂) (hl.trans (Nat.div_le_self _ _)) h₅))⟩
  · intro i h j h' e
    obtain ⟨h₁,h₂,-,h₄,-,h₆⟩ := he i h
    obtain ⟨h₁',h₂',-,h₄',-,h₆'⟩ := he j h'
    obtain ⟨hA,hB,hU,hV⟩ := equal_direction hg h₁ h₁' h₂ h₂' h₄ h₄' (h₆.trans h₆'.symm) e
    exact hi i h j h' hA hB hU hV

lemma both_sides {α : Type} (S : Finset α) {L g : ℕ} (hg : 0 < g)
    (A B : α → ℕ) (U V : α → ℤ) (c : ℤ)
    (he : ∀ i ∈ S, (A i).gcd (B i)=g ∧ A i ≤ L ∧ B i ≤ L ∧
      -(L:ℤ) ≤ U i ∧ U i ≤ L ∧ -(L:ℤ) ≤ V i ∧ V i ≤ L ∧ (A i:ℤ)*U i+B i*V i=c)
    (hi : ∀ i ∈ S, ∀ j ∈ S, A i=A j → B i=B j → U i=U j → V i=V j → i=j) :
    S.card ≤ 2*(L/g*(5*L+1)) := by
  rw [← card_filter_add_card_filter_not (s:=S) (fun i => A i ≤ B i),two_mul]
  apply Nat.add_le_add
  · apply one_side _ hg A B U V c
    · intro i h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨h₁,-,h₃,h₄,h₅,-,-,h₈⟩ := he i h
      exact ⟨h₁,h',h₃,h₄,h₅,h₈⟩
    exact fun i h j h' => hi i (mem_filter.mp h).1 j (mem_filter.mp h').1
  · apply one_side _ hg B A V U c
    · intro i h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨h₁,h₂,-,-,-,h₆,h₇,h₈⟩ := he i h
      exact ⟨(Nat.gcd_comm _ _).trans h₁,by omega,h₂,h₆,h₇,(add_comm _ _).trans h₈⟩
    exact fun i h j h' b a v u => hi i (mem_filter.mp h).1 j (mem_filter.mp h').1 a b u v
end A282161.Box
