import Character
namespace A282161.Sum
open Finset
abbrev Mark := ℕ × ℕ

def Fits (k : ℕ) (v : Mark) : Prop :=
  0<v.1 ∧ ∃ q : ℕ, k=v.1^2*q ∧ v.2<q ∧ q ∣ v.2^2+5

noncomputable def labels (k : ℕ) : Finset Mark := by
  classical
  exact ((range (k+1)) ×ˢ (range k)).filter (Fits k)

lemma mem_labels {k : ℕ} {v : Mark} : v ∈ labels k ↔ Fits k v := by
  classical
  rw [labels,mem_filter,and_iff_right_iff_imp]
  rintro ⟨hg,q,hk,hb,-⟩
  have h : v.1 ≤ k := by nlinarith [Nat.mul_le_mul_left (v.1^2) (by omega : 1 ≤ q)]
  have h' : q ≤ k := by nlinarith [Nat.mul_le_mul_right q (by nlinarith : 1 ≤ v.1^2)]
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩

lemma mark_divisor {k : ℕ} {v : Mark} (h : Fits k v) : v.1 ∈ k.divisors := by
  obtain ⟨hg,q,rfl,hb,-⟩ := h
  have : 0<q := by omega
  exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _,by positivity⟩

lemma join {m n : ℕ} (hc : m.Coprime n) {x y : Mark} (hx : Fits m x) (hy : Fits n y) :
    ∃ v : Mark, Fits (m*n) v ∧ v.1=x.1*y.1 ∧ v.2%(m/x.1^2)=x.2 ∧ v.2%(n/y.1^2)=y.2 := by
  obtain ⟨hx,q,hq,ha,hq'⟩ := hx
  obtain ⟨hy,r,hr,hb,hr'⟩ := hy
  have co : q.Coprime r := Nat.Coprime.of_dvd ⟨x.1^2,by rw [hq,mul_comm]⟩
    ⟨y.1^2,by rw [hr,mul_comm]⟩ hc
  let b := Nat.chineseRemainder co x.2 y.2
  have ha' : b.val ≡ x.2 [MOD q] := b.property.1
  have hb' : b.val ≡ y.2 [MOD r] := b.property.2
  have hdiv : q*r ∣ b.val^2+5 :=
    co.mul_dvd_of_dvd_of_dvd ((((ha'.pow 2).add_right 5).dvd_iff (dvd_refl q)).mpr hq')
      ((((hb'.pow 2).add_right 5).dvd_iff (dvd_refl r)).mpr hr')
  refine ⟨(x.1*y.1,b.val),⟨Nat.mul_pos hx hy,q*r,?_,
    Nat.chineseRemainder_lt_mul co _ _ (by omega) (by omega),hdiv⟩,rfl,?_,?_⟩
  · dsimp only;rw [hq,hr];ring
  · rw [hq,Nat.mul_div_cancel_left q (by positivity)]
    exact Eq.trans ha' (Nat.mod_eq_of_lt ha)
  · rw [hr,Nat.mul_div_cancel_left r (by positivity)]
    exact Eq.trans hb' (Nat.mod_eq_of_lt hb)

lemma labels_mul {m n : ℕ} (hc : m.Coprime n) :
    (labels m).card*(labels n).card ≤ (labels (m*n)).card := by
  classical
  let S := labels m ×ˢ labels n
  have hex : ∀ v ∈ S, ∃ w : Mark, Fits (m*n) w ∧ w.1=v.1.1*v.2.1 ∧
      w.2%(m/v.1.1^2)=v.1.2 ∧ w.2%(n/v.2.1^2)=v.2.2 := by
    intro v h
    exact join hc (mem_labels.mp (mem_product.mp h).1) (mem_labels.mp (mem_product.mp h).2)
  choose! f hf using hex
  rw [← card_product]
  apply card_le_card_of_injOn f
  · exact fun v h => mem_labels.mpr (hf v h).1
  intro v hv w hw h
  have pairmem : ∀ v ∈ S, (v.1.1,v.2.1) ∈ m.divisors ×ˢ n.divisors := by
    intro x hx
    exact mem_product.mpr ⟨mark_divisor (v:=x.1) (mem_labels.mp (mem_product.mp hx).1),
      mark_divisor (v:=x.2) (mem_labels.mp (mem_product.mp hx).2)⟩
  obtain ⟨-,hv₁,hv₂,hv₃⟩ := hf v hv
  obtain ⟨-,hw₁,hw₂,hw₃⟩ := hf w hw
  rw [h] at hv₁ hv₂ hv₃
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (hc.mul_injOn_divisors (pairmem v hv) (pairmem w hw)
    (hv₁.symm.trans hw₁))
  rw [h₁] at hv₂
  rw [h₂] at hv₃
  exact Prod.ext (Prod.ext h₁ (hv₂.symm.trans hw₂)) (Prod.ext h₂ (hv₃.symm.trans hw₃))
end A282161.Sum
