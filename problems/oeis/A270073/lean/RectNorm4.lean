import RectSupport4
namespace FourSquareRefinement.BoxCount
open Finset
variable {L M R x y : ℕ}

lemma units {a b c e : ℤ} (h : a*c+b*e=1) :
    ¬(2 ∣ c ∧ 2 ∣ e) ∧ ¬(3 ∣ c ∧ 3 ∣ e) := by
  have ht (d : ℤ) (h₁ : d ∣ c) (h₂ : d ∣ e) : d ∣ (1:ℤ) :=
    h ▸ dvd_add (dvd_mul_of_dvd_right h₁ a) (dvd_mul_of_dvd_right h₂ b)
  exact ⟨fun ⟨h₁,h₂⟩ => (by decide : ¬(2:ℤ) ∣ 1) (ht _ h₁ h₂),
    fun ⟨h₁,h₂⟩ => (by decide : ¬(3:ℤ) ∣ 1) (ht _ h₁ h₂)⟩

lemma normalize (c e : ℤ) (hr : c^2+e^2≤(R:ℤ)) :
    ∃ a b m : ℤ, (a,b) ∈ support R.sqrt ∧ c=m*a ∧ e=m*b := by
  by_cases hc : c=0
  · exact ⟨0,1,e,by simp [support],by simp [hc],by simp⟩
  by_cases he : e=0
  · exact ⟨1,0,c,by simp [support],by simp,by simp [he]⟩
  obtain ⟨m,a,b,u,v,hc',he',hu⟩ := Spin.splitPair c e
  rw [hc'] at hc
  rw [he'] at he
  have hm := left_ne_zero_of_mul hc
  have ha := right_ne_zero_of_mul hc
  have hb := right_ne_zero_of_mul he
  have hp : 1≤ m^2 := by have := sq_pos_of_ne_zero hm; omega
  have hh : a^2+b^2≤(R:ℤ) := by
    rw [hc',he',mul_pow,mul_pow] at hr
    nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg a),mul_le_mul_of_nonneg_right hp (sq_nonneg b)]
  obtain ⟨h₂,h₃⟩ := units hu
  rcases lt_or_gt_of_ne ha with hn|hn
  · exact ⟨-a,-b,-m,enter (by omega) (by omega) (by simpa using hh)
      (by simpa using h₂) (by simpa using h₃),by simpa using hc',by simpa using he'⟩
  exact ⟨a,b,m,enter hn hb hh h₂ h₃,hc',he'⟩


end FourSquareRefinement.BoxCount
