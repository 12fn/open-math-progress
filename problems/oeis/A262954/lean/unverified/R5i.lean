import R5h
open OMA.S_oeis_a262954
namespace A262954
namespace Linear
open Finset Sift SplitSieve
open scoped Classical
noncomputable section
variable {n H i j K p q k m r a b X Y Z M N : ℕ} {A S T d e : Finset ℕ}
variable {x y z u v w t c W : ℝ} {h : Bool}

theorem high_step (h : Bool) (hx : 200 ≤ x) (hv : x ≤ v) (ht : t*v^3 ≤ 250) :
    (v-x)*t ≤ profile h x - profile h v := by
  rw [profile_tail h hx,profile_tail h (hx.trans hv)]
  have hp : 0 < x := by linarith
  have hq := hp.trans_le hv
  apply le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < v^3)).mpr ht)
    (sub_nonneg.mpr hv))
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg (v-x)) (show 0 ≤ v+2*x by linarith)]

theorem secant (hx : start h ≤ x) (hv : x ≤ v)
    (hs : ∀ j : ℕ, start h ≤ j → j < 200 → (j:ℝ) ≤ v → t ≤ drop h j)
    (ht : 200 ≤ v → t*v^3 ≤ 250) :
    (v-x)*t ≤ profile h x - profile h v := by
  rcases le_total v 200 with hl|hl
  · exact low_step hx hv (k:=200) (by norm_num; exact hl) le_rfl hs
  rcases le_total x 200 with he|he
  · have ha := low_step hx he (k:=200) (by norm_num) le_rfl
      (t:=t) (fun j hj hu hh => hs j hj hu (hh.trans hl))
    linarith only [ha,high_step h le_rfl hl (ht hl)]
  exact high_step h he hv (ht hl)

theorem profile_anti (hx : start h ≤ x) (hv : x ≤ v) :
    profile h v ≤ profile h x := by
  simpa using secant hx hv (t:=0) (fun _ hj hu _ => drop_nn hj hu) (by norm_num)

theorem profile_nn (hx : start h ≤ x) : 0 ≤ profile h x := by
  rcases le_total x 200 with he|he
  · have ha := profile_anti hx he
    rw [profile_tail h le_rfl] at ha
    exact le_trans (by norm_num) ha
  rw [profile_tail h he]
  positivity

theorem profile_target (hx : 52 ≤ x) : profile false x ≤ 2.02 := by
  have he : (52:ℕ) ≤ x := by simpa using hx
  have ha := profile_anti (h:=false) (x:=(52:ℕ)) (by norm_num [start]) he
  rw [profile_nat false (by decide : 52 ≤ 200)] at ha
  exact ha.trans node_target

theorem late (h : Bool) (hx : 175 ≤ x) : profile h x*x^2 ≤ 140 := by
  have hp : 0 < x := by linarith
  rcases lt_or_ge x 200 with hl|hl
  · have he : 175 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have hu : ⌊x⌋₊ < 200 := Nat.floor_lt hp.le |>.mpr (by simpa using hl)
    have hb := Nat.floor_le hp.le
    have ht : start h ≤ ⌊x⌋₊ := (start_small h).trans (by omega)
    have hv := profile_anti (h:=h) (by exact_mod_cast ht) hb
    rw [profile_nat h hu.le] at hv
    exact (mul_le_mul hv (pow_le_pow_left₀ hp.le (Nat.lt_floor_add_one x).le _)
      (sq_nonneg _) (node_nn ..)).trans (node_tail he hu h)
  rw [profile_tail h hl,div_mul_cancel₀ _ (by positivity)]
  norm_num


def charge (h : Bool) (u : ℝ) :=
  if h then if 50 ≤ u then min (1/25) (profile false u/u) else 1/25
  else profile true u/u

theorem charged (hu : start (!h) ≤ u) :
    charge h u ≤ profile (!h) u / u := by
  cases h
  · exact le_rfl
  simp [charge,show 50 ≤ u by simpa [start] using hu]

theorem tiny (u : ℝ) : charge true u ≤ 1/25 := by
  unfold charge
  simp only [if_true]
  split
  · exact min_le_left ..
  exact le_rfl

theorem drop_charge (hj : start h ≤ j) (hl : j < 200) (hu : j ≤ u+25) :
    charge h u ≤ drop h j := by
  rcases lt_or_ge j (start (!h)+25) with he|he
  · have ht : h = true := by
      cases h
      · norm_num [start] at hj he; omega
      rfl
    rw [ht]
    exact (tiny u).trans (ht ▸ drop_triv hj hl he)
  have ht : start (!h) ≤ j-25 := by omega
  have h₁ : ((j-25:ℕ):ℝ) ≤ u := by rw [Nat.cast_sub (by omega : 25 ≤ j)]; push_cast; linarith
  have h₂ : (start (!h):ℝ) ≤ ↑(j-25) := by exact_mod_cast ht
  have h₃ : 0 < u := by
    have h₄ : (25:ℝ) ≤ start (!h) := by exact_mod_cast start_big _
    linarith
  apply (charged (h₂.trans h₁)).trans
  rw [div_le_iff₀ h₃]
  have ha := profile_anti h₂ h₁
  rw [profile_nat _ (by omega : j-25 ≤ 200)] at ha
  exact (ha.trans (drop_big hj hl he)).trans (mul_le_mul_of_nonneg_left (by linarith)
    (drop_nn hj hl))

theorem tail_charge (hv : 200 ≤ v) (hu : v ≤ u+25) (h : Bool) :
    charge h u * v^3 ≤ 250 := by
  have hl : 175 ≤ u := by linarith
  have hp : 0 < u := by linarith
  have hq : 0 < v := by linarith
  have he : (start (!h):ℝ) ≤ u := by
    have : (start (!h):ℝ) ≤ 50 := by exact_mod_cast start_small _
    linarith
  have ha := charged he
  have hb : profile (!h) u / u * u^3 ≤ 140 := by
    rw [pow_succ,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hp.ne']
    exact late _ hl
  apply (mul_le_mul_of_nonneg_right ha (pow_nonneg hq.le 3)).trans
  have hd := pow_le_pow_left₀ hq.le (show v ≤ 8/7*u by linarith) 3
  have ht := mul_le_mul_of_nonneg_left hd (div_nonneg (profile_nn he) hp.le)
  linarith only [ht,hb]

theorem profile_step (hx : start h ≤ x) (hv : x ≤ v) (hu : v ≤ u+25) :
    (v-x)*charge h u ≤ profile h x - profile h v :=
  secant hx hv (fun j hj hl hh => drop_charge hj hl (hh.trans hu)) fun he => tail_charge he hu h

end
end Linear



end A262954
