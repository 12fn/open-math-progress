import Cyclic
namespace A401895

theorem value_nonneg (s : List ℕ) : 0 ≤ value s := by unfold value; positivity

theorem value_lt_pow {s : List ℕ} (ok : ∀ d ∈ s, d < 10) : value s < (10 : ℤ)^s.length := by
  unfold value
  exact_mod_cast Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10) ok

/-- A rotation congruence of a nonconstant word survives digit reversal. -/
theorem reverse_rotation_dvd {s : List ℕ} {k : ℕ} (hk : k ≤ s.length)
    (ok : ∀ d ∈ s, d < 10) (low : 0 < value s) (high : value s < (10 : ℤ)^s.length-1)
    (dvd : (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length-1 ∣ (10^k-1)*value s.reverse := by
  let a := s.take (s.length-k)
  let b := s.drop (s.length-k)
  have ab : a ++ b = s := List.take_append_drop .. 
  have len : a.length+b.length = s.length := by rw [← List.length_append,ab]
  have bk : b.length = k := by simp [b]; omega
  have h := rotation_mod a b
  rw [len,bk,ab] at h
  have kmod : 10^k*value s ≡ value s [ZMOD (10 : ℤ)^s.length-1] := by
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨c,hc⟩ := dvd
    exact ⟨-c, by linear_combination -hc⟩
  have rot := h.trans kmod
  have perm : (b++a).Perm s := ab ▸ List.perm_append_comm
  have rl := perm.length_eq
  have bl := value_nonneg (b++a)
  have bh := value_lt_pow (fun d hd => ok d (perm.mem_iff.mp hd))
  rw [rl] at bh
  have same : value (b++a) = value s := by
    apply sub_eq_zero.mp
    by_contra hn
    have bound : |value (b++a) - value s| < (10 : ℤ)^s.length-1 := abs_lt.mpr (by omega)
    have dv := (dvd_abs _ _).mpr (Int.modEq_iff_dvd.mp rot.symm)
    exact (not_le_of_gt bound) (Int.le_of_dvd (abs_pos.mpr hn) dv)
  have ba := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) rl
      (fun d hd => ok d (perm.mem_iff.mp hd)) ok (by unfold value at same; exact_mod_cast same)
  have r := rotation_mod a.reverse b.reverse
  have r1 : a.reverse ++ b.reverse = s.reverse := by simpa using congrArg List.reverse ba
  have r2 : b.reverse ++ a.reverse = s.reverse := by simpa using congrArg List.reverse ab
  rw [List.length_reverse, List.length_reverse, len, bk, r1, r2] at r
  convert Int.modEq_iff_dvd.mp r using 1
  ring

def nines (s : List ℕ) : List ℕ := s.map (fun d => 9-d)

theorem value_nines {s : List ℕ} (ok : ∀ d ∈ s, d < 10) :
    value (nines s) = (10 : ℤ)^s.length-1-value s := by
  induction s with
  | nil => simp [nines,value]
  | cons d t ih =>
    have hd := ok d (by simp)
    have ht := ih (fun z hz => ok z (by simp [hz]))
    have d9 : ((9-d : ℕ):ℤ) = 9-d := by omega
    simp only [nines, List.map_cons, value, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, List.length_cons, pow_succ, d9] at ht ⊢
    linear_combination 10*ht

theorem nines_reverse (s : List ℕ) : (nines s).reverse = nines s.reverse := by
  simp [nines]

theorem nines_ok {s : List ℕ} : ∀ d ∈ nines s, d < 10 := by
  intro d hd
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hd
  omega

private theorem value_cons (d : ℕ) (s : List ℕ) : value (d::s) = d+10*value s := by
  simp [value, Nat.ofDigits_cons]

private theorem value_reverse_cons (d : ℕ) (s : List ℕ) :
    value (d::s).reverse = value s.reverse + 10^s.length*d := by
  rw [List.reverse_cons, value_append]
  simp [value]

/-- A period modulo 10^L+1 transfers to a shifted mirror. -/
theorem plus_period_transfer {s : List ℕ} (ok : ∀ d ∈ s, d < 10)
    (unit : value s % 10 ≠ 0)
    {k : ℕ} (hk : k ≤ 2*s.length)
    (dvd : (10 : ℤ)^s.length+1 ∣ (10^k-1)*value s) :
    (10 : ℤ)^s.length+1 ∣ (10^k-1)*(10*value s.reverse+11) := by
  cases s with
  | nil => simp [value] at unit
  | cons d s =>
    let Q : ℤ := 10^(d::s).length
    let P : ℤ := 10^s.length
    let x := value (d::s)
    let y := value (d::s).reverse
    have qp : Q = 10*P := by dsimp [Q,P]; ring
    have ppos : 0 < P := by dsimp [P]; positivity
    have qpos : 1 < Q := by omega
    have dp : 0 < d := by
      by_contra! he
      have hd : d = 0 := by omega
      rw [value_cons] at unit
      simp [hd] at unit
    let a := (d-1)::s
    have aok : ∀ z ∈ a, z < 10 := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · have := ok d (by simp)
        omega
      · exact ok z (by simp [hz])
    have alen : a.length = (d::s).length := rfl
    have ca : ((d-1:ℕ):ℤ) = (d:ℤ)-1 := by omega
    have av : value a = x-1 := by
      dsimp only [a,x]
      rw [value_cons, value_cons, ca]
      ring
    have ar : value a.reverse = y-P := by
      dsimp only [a,y,P]
      rw [value_reverse_cons, value_reverse_cons, ca]
      ring
    let w := nines a ++ a
    have wl : w.length = 2*(d::s).length := by simp [w, nines, alen, two_mul]
    have small : ∀ z ∈ w, z < 10 := by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact nines_ok z h
      · exact aok z h
    have wv : value w = (Q-1)*x := by
      dsimp only [w]
      rw [value_append, value_nines aok, av]
      simp only [nines, List.length_map, alen]
      change Q-1-(x-1)+Q*(x-1) = _
      ring
    have wr : value w.reverse = (Q-1)*(Q+P-y) := by
      dsimp only [w]
      rw [List.reverse_append, nines_reverse, value_append,
        value_nines (fun z hz => aok z (List.mem_reverse.mp hz)), ar, List.length_reverse,alen]
      change y-P+Q*(Q-1-(y-P)) = _
      ring
    have wp : (10:ℤ)^w.length = Q^2 := by rw [wl, Nat.mul_comm 2, pow_mul]
    have xpos : 0 < x := by
      dsimp only [x]
      rw [value_cons]
      have := value_nonneg s
      omega
    have xhi : x < Q := value_lt_pow ok
    obtain ⟨t,ht⟩ := dvd
    change (10^k-1)*x = (Q+1)*t at ht
    have wd : (10:ℤ)^w.length-1 ∣ (10^k-1)*value w := by
      refine ⟨t,?_⟩
      rw [wp,wv]
      linear_combination (Q-1)*ht
    have pos : 0 < value w := by rw [wv]; exact mul_pos (by omega) xpos
    have high : value w < (10:ℤ)^w.length-1 := by
      rw [wp,wv]
      nlinarith only [mul_lt_mul_of_pos_left xhi (sub_pos.mpr qpos), qpos]
    obtain ⟨i,hi⟩ := reverse_rotation_dvd (wl ▸ hk) small pos high wd
    rw [wp,wr] at hi
    have cancel : (10^k-1)*(Q+P-y) = (Q+1)*i := by
      apply mul_left_cancel₀ (show Q-1 ≠ 0 by omega)
      linear_combination hi
    change Q+1 ∣ (10^k-1)*(10*y+11)
    refine ⟨11*(10^k-1)-10*i,?_⟩
    linear_combination -10*cancel - (10^k-1)*qp

/-- If a full factor of Q+1 divides both x and 10y+11 then its
complementary divisor cannot be small. -/
theorem plus_factor_bound {Q F g x y : ℤ} (hf : 0 < F) (hg : 0 < g)
    (factor : Q+1 = g*F) (pos : 0 < x) (lt : x < Q+1)
    (prod : 3*x*y+2 = 2*Q^2) (dx : F ∣ x) (dy : F ∣ 10*y+11) :
    F < 40*g := by
  obtain ⟨m,hm⟩ := dx
  obtain ⟨n,hn⟩ := dy
  have mpos : 0 < m := pos_of_mul_pos_right (hm ▸ pos) hf.le
  have mlt : m < g := by
    apply lt_of_mul_lt_mul_left (a:=F) _ hf.le
    rw [← hm,mul_comm F g,← factor]
    exact lt
  have cancel : 3*m*y = 2*(Q-1)*g := by
    apply mul_left_cancel₀ (ne_of_gt hf)
    linear_combination prod - 3*y*hm + 2*(Q-1)*factor
  have divi : F ∣ 40*g-33*m := by
    refine ⟨20*g^2-3*m*n,?_⟩
    linear_combination 10*cancel - 3*m*hn + 20*g*factor
  have bound := Int.le_of_dvd (by omega : 0 < 40*g-33*m) divi
  omega

end A401895
