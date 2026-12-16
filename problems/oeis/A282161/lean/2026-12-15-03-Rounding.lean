import Force

namespace A282161
open OMA.S_oeis_a282161

lemma round_down (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop) (ha : P a)
    (N : ℕ) (hb : ∀ x : ℕ, P x → x ≤ N) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ ¬P (x+d) := by
  classical
  let Q := fun j => ¬P (a+j*d)
  have h : ∃ j, Q j := by
    refine ⟨N+1,fun e => ?_⟩
    have := hb _ e
    nlinarith
  let j := Nat.find h
  have h1 : ¬P (a+j*d) := Nat.find_spec h
  have h2 : 0 < j := by by_contra! e; simp [show j=0 by omega,ha] at h1
  have h3 : P (a+(j-1)*d) := not_not.mp (Nat.find_min h (by omega : j-1 < Nat.find h))
  refine ⟨a+(j-1)*d,by simp,h3,?_⟩
  rw [add_assoc,← Nat.succ_mul,show (j-1).succ=j by omega]
  exact h1

lemma round_up (a d : ℕ) (hd : 0 < d) (P : ℕ → Prop)
    (N : ℕ) (hb : ∀ x : ℕ, N ≤ x → P x) :
    ∃ x : ℕ, x ≡ a [MOD d] ∧ P x ∧ (x=a ∨ ∃ y, x=y+d ∧ ¬P y) := by
  classical
  let Q := fun j => P (a+j*d)
  have h : ∃ j, Q j := ⟨N,hb _ (by nlinarith)⟩
  refine ⟨a+Nat.find h*d,by simp,Nat.find_spec h,?_⟩
  cases e : Nat.find h with
  | zero => left; simp
  | succ j =>
    right
    exact ⟨a+j*d,by ring,Nat.find_min h (by omega : j < Nat.find h)⟩

lemma residues (N : ℕ) (hn : Hard N) :
    ∃ a b : ℕ, a ≤ 4 ∧ b ≤ 7 ∧ (6+9*a^2+45*b^2) % 160 = (5*N) % 160 := by
  have h : N%32=7 ∨ N%32=15 ∨ N%32=23 ∨ N%32=28 ∨ N%32=31 := by
    unfold Hard at hn
    omega
  rcases h with h|h|h|h|h
  · exact ⟨1,2,by decide,by decide,by omega⟩
  · exact ⟨4,3,by decide,by decide,by omega⟩
  · exact ⟨4,7,by decide,by decide,by omega⟩
  · exact ⟨1,7,by decide,by decide,by omega⟩
  · exact ⟨4,5,by decide,by decide,by omega⟩

lemma residue_step {N a b r s t : ℕ} (he : (6+9*a^2+45*b^2) % 160 = (5*N) % 160)
    (hr : r ≡ a [MOD 80]) (hs : s ≡ b [MOD 16]) (ht : t ≡ 1 [MOD 40]) :
    (6*t^4+9*r^2+45*s^2) % 160 = (5*N) % 160 := by
  obtain ⟨i,hi⟩ : ∃ i : ℤ, (r:ℤ) = a+80*i := by
    unfold Nat.ModEq at hr; exact ⟨(r:ℤ)/80-(a:ℤ)/80,by omega⟩
  obtain ⟨j,hj⟩ : ∃ j : ℤ, (s:ℤ) = b+16*j := by
    unfold Nat.ModEq at hs; exact ⟨(s:ℤ)/16-(b:ℤ)/16,by omega⟩
  have ht' : t^4 % 160 = 1 := by
    unfold Nat.ModEq at ht
    have h0 := Nat.mod_lt t (by decide : 0 < 160)
    rw [Nat.pow_mod]
    rcases (by omega : t%160=1 ∨ t%160=41 ∨ t%160=81 ∨ t%160=121) with h|h|h|h <;> rw [h]
  have hr' : r^2 % 160 = a^2%160 := by
    have e : ((r:ℤ)^2 - a^2) = 160*(a*i+40*i^2) := by rw [hi]; ring
    have e' : (↑(r^2:ℕ):ℤ) - ↑(a^2:ℕ) = 160*(a*i+40*i^2) := by push_cast; exact e
    omega
  have hs' : s^2 % 32 = b^2%32 := by
    have e : (↑(s^2:ℕ):ℤ) - ↑(b^2:ℕ) = 32*(b*j+8*j^2) := by push_cast; rw [hj]; ring
    omega
  omega

lemma pair_of_one {n t r s : ℕ} (hn : Hard n) (ht : t ≡ 1 [MOD 40])
    (he : 6*t^4+9*r^2+45*s^2=5*n) (hb : 3*t^4 ≤ r^2) :
    1 < a n := by
  have hp : Pair t (t^2) := by
    have ht' : 0 < t := by unfold Nat.ModEq at ht; omega
    refine ⟨8*(t:ℤ)^2,18*(t:ℤ)^2,by positivity,by positivity,by ring,?_⟩
    ring
  have e : 5*t^4+(t^2)^2+9*(r^2+5*s^2)=5*n := by linarith
  have ht2 : t^2%5=1 := by
    rw [Nat.pow_mod,show t%5=1 by unfold Nat.ModEq at ht; omega]
  have ho : Odd t := Nat.odd_iff.mpr (by unfold Nat.ModEq at ht; omega)
  have h4 := (odd_pow ho).2
  have h5 : t^4%5=1 := by rw [show t^4=(t^2)^2 by ring,Nat.pow_mod,ht2]
  apply two_of_norm hn (by unfold Nat.ModEq at ht; omega) hp e
  · rw [show (t^2)^2=t^4 by ring];omega
  · clear * - he h5; omega
  · clear * - he h4 hn
    unfold Hard at hn
    omega
  · exact ⟨r,s,rfl⟩

lemma first_round {N a : ℕ} (hn : 8388608 ≤ N) (ha : a ≤ 4) :
    ∃ r : ℕ, r ≡ a [MOD 80] ∧ 2000 ≤ r ∧ 9*r^2+6 ≤ 5*N ∧
    5*N < 9*(r+80)^2+6 := by
  obtain ⟨r,hr,he,hh⟩ := round_down a 80 (by decide) (fun x => 9*x^2+6 ≤ 5*N)
    (by nlinarith) N (by intro x h; nlinarith)
  refine ⟨r,hr,?_,he,by omega⟩
  by_contra! h
  nlinarith [Nat.pow_le_pow_left (by omega : r+80 ≤ 2080) 2]

lemma second_round {N r : ℕ} (hr : 2000 ≤ r) (he : 9*r^2+6 ≤ 5*N)
    (hh : 5*N < 9*(r+80)^2+6) :
    ∃ t : ℕ, t ≡ 1 [MOD 40] ∧ 3*t^4 ≤ r^2 ∧ t^4 ≤ 250*r ∧
    6*t^4+9*r^2 ≤ 5*N ∧ 5*N < 6*t^4+9*r^2+960*(t+40)^3 := by
  obtain ⟨t,ht,h,h'⟩ := round_down 1 40 (by decide) (fun x => 6*x^4+9*r^2 ≤ 5*N)
    (by norm_num; omega) N (by
      intro x h
      have : x ≤ x^4 := Nat.le_self_pow (by decide) _
      omega)
  have h0 : t^4 ≤ 250*r := by linarith
  refine ⟨t,ht,by nlinarith,h0,h,?_⟩
  linarith [Nat.zero_le t,Nat.zero_le (t^2)]

lemma round_bound {B N r t : ℕ} (hB : 4 ≤ B) (hN : N ≤ B^16)
    (he : 9*r^2+6 ≤ 5*N) (ht : t^4 ≤ 250*r) :
    960*(t+40)^3 ≤ 491520*(B^3)^2 := by
  have hr : r ≤ B^8 := by
    by_contra! h
    have h' : (B^8)^2 < r^2 := by gcongr
    rw [show (B^8)^2=B^16 by ring] at h'
    omega
  have ht' : t ≤ 5*B^2 := by
    by_contra! h
    have h' : (5*B^2)^4 < t^4 := by gcongr
    rw [show (5*B^2)^4=625*B^8 by ring] at h'
    omega
  have h : t+40 ≤ 8*B^2 := by nlinarith
  exact le_trans (Nat.mul_le_mul_left 960 (Nat.pow_le_pow_left h 3)) (by apply le_of_eq; ring)

lemma last_round {N b L U : ℕ} (hb : b ≤ 7) (hU : 64 ≤ U)
    (h : L ≤ 5*N) (h' : 5*N < L+491520*U^2) :
    ∃ s : ℕ, s ≡ b [MOD 16] ∧ 5*N ≤ L+45*s^2 ∧ L+45*s^2 ≤ 5*N+155000*U := by
  obtain ⟨s,hs,he,hl⟩ := round_up b 16 (by decide) (fun x => 5*N ≤ L+45*x^2)
    N (by intro x hx; nlinarith)
  refine ⟨s,hs,he,?_⟩
  rcases hl with rfl|⟨y,rfl,hy⟩
  · nlinarith
  have hyl : y ≤ 105*U := by
    by_contra! he
    nlinarith
  linarith

theorem nearby {N B : ℕ} (hN : 8388608 ≤ N) (hh : Hard N)
    (hb : 4 ≤ B) (hu : N ≤ B^16) :
    ∃ m : ℕ, N ≤ m ∧ m ≤ N+31000*B^3 ∧ m ≡ N [MOD 32] ∧ 1 < a m := by
  obtain ⟨r₀,s₀,ha,hb',hm⟩ := residues _ hh
  obtain ⟨r,hr,hl,he,hg⟩ := first_round hN ha
  obtain ⟨t,ht,hk,hc,h,h'⟩ := second_round hl he hg
  have hu' := round_bound hb hu he hc
  have hu3 : 64 ≤ B^3 := by exact Nat.pow_le_pow_left hb 3
  obtain ⟨s,hs,hs₁,hs₂⟩ := last_round hb' hu3 h (lt_of_lt_of_le h' (Nat.add_le_add_left hu' _))
  have e := residue_step hm hr hs ht
  have heq : 5 ∣ 6*t^4+9*r^2+45*s^2 := by clear * - e; omega
  obtain ⟨m,hme⟩ := heq
  rw [hme] at e hs₁ hs₂
  have hc' : m%32 = N%32 := Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0) (show 5*m ≡ 5*N [MOD 5*32] from e)
  have hh' : Hard m := by clear * - hc' hh; unfold Hard at *; omega
  exact ⟨m,by linarith only [hs₁],by linarith only [hs₂],hc',pair_of_one hh' ht hme hk⟩
end A282161
