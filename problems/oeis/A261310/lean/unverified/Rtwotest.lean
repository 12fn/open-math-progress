import latest

open OMA.S_oeis_a261310

namespace ZeroSpacing

inductive TopTwo (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | start : TopTwo q q 0 0 0
  | step {c v m s r d : ℕ} : TopTwo q c v m s → Prior c v r d →
      TopTwo q (c+10*(r-1)) (v+d+r) (max m r) (max s (min m r))

namespace TopTwo
variable {q c v m s : ℕ}

theorem forget (h : TopTwo q c v m s) : Reach q c v m := by
  induction h with
  | start => exact .start
  | step _ hp ih => exact .step ih hp

theorem bounds (h : TopTwo q c v m s) :
    s ≤ m ∧ m+s ≤ v ∧ q+10*((m-1)+(s-1)) ≤ c ∧ c ≤ q+10*v ∧ 10*v ≤ c := by
  induction h with
  | start => omega
  | @step c v m s r d h hr ih =>
    have := hr.nontriv
    have := hr.room
    omega

theorem attest (h : TopTwo q c v m s) (ho : q%2=1) (hm : 0 < m) :
    ∃ x u, c-10*v ≤ x ∧ x ≤ q ∧ x%2 = 1 ∧ m ∣ x ∧ 3*m ≤ x ∧
      m ≤ u ∧ u ≤ v ∧ m ∣ u ∧ x+10*u ≤ c := by
  induction h with
  | start => omega
  | @step c v m s r d h hr ih =>
    have hroom := hr.room
    have hpos := hr.nontriv
    have := hr.measure
    obtain ⟨hodd,_,hl,_,_⟩ := h.forget.bounds ho
    by_cases hmr : m ≤ r
    · rw [max_eq_right hmr]
      have hv : r ∣ c+10*(r-1) := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
      have hw : r ∣ v+d+r := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
      exact ⟨_,v+d+r,le_rfl,by omega,by omega, Nat.dvd_sub hv (dvd_mul_of_dvd_right hw 10),
        prior_scale hr hodd,by omega,le_rfl,hw,by omega⟩
    · rw [max_eq_left (by omega : r ≤ m)]
      obtain ⟨x,u,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := ih (by omega)
      exact ⟨x,u,by omega,h2,h3,h4,h5,h6,by omega,h8,by omega⟩


def Paired (q c v m s : ℕ) := ∃ a b x y u w : ℕ,
    ((a=m ∧ b=s) ∨ (a=s ∧ b=m)) ∧
    c-10*v ≤ y ∧ y < x ∧ x ≤ q ∧ x%2=1 ∧ y%2=1 ∧
    a ∣ x ∧ b ∣ y ∧ 3*a ≤ x ∧ 3*b ≤ y ∧ a ∣ u ∧ b ∣ w ∧
    a ≤ u ∧ u ≤ w ∧ w+b ≤ v ∧ x ≤ y+10*(w-u+1)

theorem paired (h : TopTwo q c v m s) (ho : q%2=1) (hs : 0 < s) :
    Paired q c v m s := by
  induction h with
  | start => omega
  | @step c v m s r d h hr ih =>
    have hroom := hr.room
    have hpos := hr.nontriv
    have he := hr.measure
    have hv := h.bounds
    have hodd := (h.forget.bounds ho).1
    by_cases hrs : r ≤ s
    · rw [max_eq_left (by omega : r ≤ m),max_eq_left (by omega : min m r ≤ s)]
      obtain ⟨a,b,x,y,u,w,hp,hy,hx,hxq,ha,hb,hax,hby,h1,h2,hau,hbw,h3,h4,h5,h6⟩ := ih (by omega)
      exact ⟨a,b,x,y,u,w,hp,by omega,hx,hxq,ha,hb,hax,hby,h1,h2,hau,hbw,h3,h4,by omega,h6⟩
    obtain ⟨x,u,hl,hq,hx,hxm,h3,hmu,hu,hd,hbound⟩ := h.attest ho (by omega)
    have hdv : r ∣ c+10*(r-1) := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_right _ _)
    have hdw : r ∣ v+d+r := hr.exact_gcd.symm.dvd.trans (Nat.gcd_dvd_left _ _)
    refine ⟨m,r,x,_,u,v+d,?_,le_rfl,by omega,hq,hx,by omega,hxm,
      Nat.dvd_sub hdv (dvd_mul_of_dvd_right hdw 10),h3,prior_scale hr hodd,hd,hr.val,
      hmu,by omega,le_rfl,by omega⟩
    omega


theorem small (h : TopTwo q c v m s) : 11*v ≤ c := by
  cases h with
  | start => omega
  | step _ hr => have := hr.room; have := hr.nontriv; omega

theorem product (h : TopTwo q c v m s) (ho : q%2=1) :
    m*s ≤ q*(11*(v-m-s)+10) := by
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a,b,x,y,u,w,hp,hy,hx,hxq,_,_,hax,hby,_,_,hau,hbw,h3,h4,h5,h6⟩ :=
    h.paired ho (by omega)
  have hab : m*s=a*b := by rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ring
  have hl := h.bounds
  have hup : u ≤ q := by have := h.small; omega
  have hd := Nat.dvd_sub (Nat.mul_dvd_mul hax hbw) (Nat.mul_dvd_mul hau hby)
  have hlt : u*y < x*w := by
    rw [mul_comm u]
    exact (Nat.mul_lt_mul_of_pos_right hx (by omega : 0 < u)).trans_le (Nat.mul_le_mul_left _ h4)
  rw [hab]
  apply (Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd).trans
  calc
    _ = x*(w-u)+u*(x-y) := by
      have hwu := Nat.mul_le_mul_left x h4
      have hxy := Nat.mul_le_mul_left u hx.le
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_comm u x] at *
      omega
    _ ≤ q*(w-u)+q*(x-y) := Nat.add_le_add (Nat.mul_le_mul_right _ hxq) (Nat.mul_le_mul_right _ hup)
    _ ≤ _ := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)


theorem quotient_bound {b w y : ℕ} (hb : 0 < b) (hby : b ∣ y) (hbw : b ∣ w)
    (hy : y%2 = 1) (hlt : y < 3*w) (hu : w < 4*b) : 2*y ≤ 5*w := by
  obtain ⟨l,rfl⟩ := hby
  obtain ⟨e,rfl⟩ := hbw
  have hle : l < 3*e := Nat.lt_of_mul_lt_mul_left
    (by rw [mul_left_comm b 3 e]; exact hlt : b*l < b*(3*e))
  have he : e < 4 := Nat.lt_of_mul_lt_mul_left (by rw [mul_comm b 4]; exact hu : b*e < b*4)
  have hn : l ≠ 8 := by rintro rfl; omega
  rw [mul_left_comm 2 b, mul_left_comm 5 b]
  exact Nat.mul_le_mul_left _ (by omega)

theorem large_rest (h : TopTwo q c v m s) (ho : q%2=1) (hx : c ≤ 12*v) :
    q ≤ 100*(v-m-s)+2000 := by
  by_contra! hq
  obtain ⟨hsm,hms,hc,hcv,hv⟩ := h.bounds
  obtain ⟨_,_,hxq,hm,_⟩ := h.forget.bounds ho
  obtain ⟨a,b,x,y,u,w,hp,hy,hxy,hxq',hodd,hodd',hax,hby,ha,hb,hau,hbw,h3,h4,h5,h6⟩ :=
    h.paired ho (by omega)
  have hbp : 0 < b := by omega
  have hbl := Nat.le_of_dvd (by omega : 0 < w) hbw
  have h5a : x < 5*a := by omega
  have he : x = 3*a := by
    obtain ⟨l,hh⟩ := hax
    rw [mul_comm] at hh
    have hl : l < 5 := Nat.lt_of_mul_lt_mul_right (hh ▸ h5a : l*a < 5*a)
    interval_cases l <;> omega
  have hbound := quotient_bound hbp hby hbw hodd' (by omega) (by omega)
  omega
end TopTwo

theorem Touches.two_jumps {q c v m s : ℕ} (h : Touches c v) (a : TopTwo q c v m s)
    (hq : q%2 = 1) :
    ∃ x y z t, TopTwo q x y z t ∧ x ≤ 12*y ∧ q ≤ 100*(y-z-t)+2000 := by
  induction h generalizing m s with
  | near hx => exact ⟨_,_,_,_,a,hx,a.large_rest hq hx⟩
  | jump hp _ ih => exact ih (a.step hp)

theorem of_two_removed
    (h : ∀ n, N₁ < n → ¬ (X n).Prime →
      ∀ c v m s, TopTwo (X n) c v m s → 100*(v-m-s)+2000 < X n) :
    ∀ n : ℕ, 1 ≤ n → a n = 0 → (10*n+9).Prime := by
  apply of_no_crossing
  intro n hn hc ht
  obtain ⟨c,v,m,s,hr,_,he⟩ := ht.two_jumps TopTwo.start (by unfold X; omega)
  exact (not_le_of_gt (h n hn hc c v m s hr)) he

end ZeroSpacing

#print axioms ZeroSpacing.of_two_removed
