import Letters
open Finset OMA.S_oeis_a261310
namespace ZeroSpacing

def apart (r s : ℕ) := ¬ r ∣ s ∧ ¬ s ∣ r

theorem spacing_dvd {i j r : ℕ} (hi : r ∣ g i) (hj : r ∣ g j) (hij : i < j) :
    i+r ≤ j := by
  have di : r ∣ X i := hi.trans (Nat.gcd_dvd_right _ _)
  have dj : r ∣ X j := hj.trans (Nat.gcd_dvd_right _ _)
  have hx : (X i).Coprime 10 := by rw [X,add_comm,Nat.coprime_add_mul_left_left]; decide
  have hd := Nat.dvd_sub dj di
  rw [show X j-X i = 10*(j-i) by unfold X; omega] at hd
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((hx.of_dvd_left di).dvd_of_dvd_mul_left hd)
  omega

theorem exceptional_apart {b n i j : ℕ} (hi : i ∈ exceptional b n) (hj : j ∈ exceptional b n)
    (hne : i ≠ j) : apart (g i) (g j) := by
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  rw [mem_events] at hi hj
  unfold T at h1 h2
  constructor
  · intro hd
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := spacing_dvd (dvd_refl _) hd hl; omega
    · have := spacing_dvd hd (dvd_refl _) hl; omega
  · intro hd
    rcases lt_or_gt_of_ne hne with hl|hl
    · have := spacing_dvd hd (dvd_refl _) hl; omega
    · have := spacing_dvd (dvd_refl _) hd hl; omega

theorem kept_threshold {b n t : ℕ} (ht : b+1 ≤ t) (hi : t ≤ n) :
    kept (exceptional b n) b t ≤ K b t * T b n := by
  induction t, ht using Nat.le_induction with
  | base => simp [kept,K]
  | succ t ht ih =>
    specialize ih (by omega)
    have hj := jmono ht
    rw [next_kept _ ht]
    by_cases hg : 1 < g t
    · rw [show K b (t+1)=K b t+1 by rw [K,K,J.eq_2 t,if_pos hg]; omega,Nat.add_mul,one_mul]
      split
      · rename_i he
        have hu : g t ≤ T b n := le_of_not_gt fun he' =>
          he.2 (mem_filter.mpr ⟨mem_events.mpr ⟨⟨ht,hi⟩,hg⟩,he'⟩)
        omega
      · omega
    · rw [show K b (t+1)=K b t by rw [K,K,J.eq_2 t,if_neg hg,add_zero],
        if_neg (fun hh => hg hh.1),add_zero]
      exact ih

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem threshold_bound (hc : ¬ (X n).Prime) :
    X b ≤ (12*(2^(exceptional b n).card*(K b n+1)^2))*B b := by
  have ht : T b n ≤ (K b n+1)*B b := h.time_bound hc
  have hpos : 10 ≤ B b := Nat.le_sqrt.mpr (by unfold X; omega)
  have hx := kept_threshold h.lt le_rfl
  apply (h.relaxed_total (exceptional b n)).trans
  rw [mul_left_comm 12, mul_assoc]
  apply Nat.mul_le_mul_left
  have hh := Nat.mul_le_mul_left (K b n) ht
  nlinarith only [hx, ht, hh,hpos,Nat.zero_le ((K b n)^2*B b),Nat.zero_le (K b n*B b)]


theorem threshold_sq (hc : ¬ (X n).Prime) :
    X b ≤ (12*(2^(exceptional b n).card*(K b n+1)^2))^2*12 := by
  have hp : 0 < X b := by unfold X; omega
  have hx := h.threshold_bound hc
  have hs : B b ^ 2 ≤ 12*X b := by
    have hbnd := Nat.sqrt_le (11*X b+10)
    have := h.pos
    rw [sq]
    unfold B X at *
    omega
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [← sq,mul_assoc]
  exact (Nat.pow_le_pow_left hx 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ hs)

theorem threshold_product (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) :
    2^100 ≤ 2^(exceptional b n).card*(K b n+1)^2 := by
  by_contra! hh
  have hx := (h.threshold_sq hc).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 12 hh.le) 2))
  norm_num at hx
  unfold N₁ at hb
  unfold X at hx
  omega

theorem threshold_many (hc : ¬ (X n).Prime) (hb : N₁ ≤ b) (hk : K b n ≤ 10^9) :
    41 ≤ (exceptional b n).card := by
  by_contra! hn
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show (exceptional b n).card ≤ 40 by omega)
  have hx := (h.threshold_product hc hb).trans
    (Nat.mul_le_mul hp (Nat.pow_le_pow_left (Nat.add_le_add_right hk 1) 2))
  exact (by decide : ¬ (2:ℕ)^100 ≤ 2^40*(10^9+1)^2) hx

theorem threshold_few (hc : ¬ (X n).Prime) (he : (exceptional b n).card ≤ 2) :
    X b ≤ 2^15*(K b n+1)^4 := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) he
  calc
    _ ≤ (12*(2^2*(K b n+1)^2))^2*12 := (h.threshold_sq hc).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ hp)) 2))
    _ = 27648*(K b n+1)^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
end Cycle

namespace Word

variable {c r s t : ℕ} {l : List ℕ}

theorem coprime (h : Word c (r::s::l)) : r.Coprime s := by
  cases h with
  | link hr hc hd hp ht =>
    cases ht with
    | link _ _ hd' _ _ =>
      have hv : r ∣ c+10*(r-1) := by
        rw [show c+10*(r-1)=(c-10)+10*r by omega]
        exact dvd_add hd (dvd_mul_left _ _)
      have he := Nat.dvd_sub ((Nat.gcd_dvd_left r s).trans hv)
        ((Nat.gcd_dvd_right r s).trans hd')
      rw [show c+10*(r-1)-(c+10*(r-1)-10)=10 by omega] at he
      exact Nat.eq_one_of_dvd_one (by
        rw [← hp.gcd_eq_one]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) he)

theorem apart_next (h : Word c (r::s::l)) : apart r s := by
  have hx := h.coprime.gcd_eq_one
  cases h with
  | link hr _ _ _ ht =>
    cases ht with
    | link hs _ _ _ _ =>
      exact ⟨fun hd => by rw [Nat.gcd_eq_left hd] at hx; omega,
        fun hd => by rw [Nat.gcd_eq_right hd] at hx; omega⟩


theorem valley (h : Word c (r::s::t::l)) (ha : r ∣ t ∨ t ∣ r) :
    min r t < s := by
  cases h with
  | link hr hc hd hp hw =>
    cases hw with
    | link hs _ _ hp' ht =>
      cases ht with
      | link ht _ hdiv _ _ =>
        have h3 : 3 ≤ s := by
          by_contra! hn
          rw [show s=2 by omega] at hp'
          exact (by decide : ¬ Nat.Coprime 2 10) hp'
        have hmr : min r t ∣ r := by
          rcases ha with h|h
          · rw [min_eq_left (Nat.le_of_dvd (by omega : 0 < t) h)]
          · rw [min_eq_right (Nat.le_of_dvd (by omega : 0 < r) h)]; exact h
        have hmt : min r t ∣ t := by
          rcases ha with h|h
          · rw [min_eq_left (Nat.le_of_dvd (by omega : 0 < t) h)]; exact h
          · rw [min_eq_right (Nat.le_of_dvd (by omega : 0 < r) h)]
        have h1 := Nat.dvd_sub (hmt.trans hdiv) (hmr.trans hd)
        have h2 := Nat.dvd_sub h1 (dvd_mul_of_dvd_right hmr 10)
        rw [show c+10*(r-1)+10*(s-1)-10-(c-10)-10*r=10*(s-2) by omega] at h2
        have := Nat.le_of_dvd (show 0 < s-2 by omega)
          ((hp.of_dvd_left hmr).dvd_of_dvd_mul_left h2)
        omega

def comparable : List ℕ → Prop
  | r::s::t::l => (r ∣ t ∨ t ∣ r) ∧ comparable (s::t::l)
  | _ => True

theorem double {x y : ℕ} (h : x < y) (hc : x ∣ y ∨ y ∣ x) (hp : 0 < x) :
    2*x ≤ y := by
  rcases hc with h1|h1
  · obtain ⟨j,hj⟩ := h1
    have h2 : 2 ≤ j := by
      by_contra! hn
      interval_cases j <;> simp_all
    exact (Nat.mul_le_mul_right x h2).trans (by rw [mul_comm]; exact hj.ge)
  · have := Nat.le_of_dvd hp h1
    omega


theorem next (h : Word c (r::l)) : Word (c+10*(r-1)) l := by
  cases h; assumption

theorem first (h : Word c (r::l)) : 1 < r := by
  cases h; assumption

theorem comparable_tail (u : comparable (r::l)) : comparable l := by
  match l with
  | [] => trivial
  | [_] => trivial
  | _::_::_ => rw [comparable] at u; exact u.2

theorem down (h : Word c (r::s::l)) (u : comparable (r::s::l)) (hd : s < r) :
    2^(r::s::l).length ≤ (2*r)^2 := by
  induction len : l.length using Nat.strong_induction_on generalizing c r s l with
  | h len ih =>
    have hr := h.first
    have hs := h.next.first
    cases l with
    | nil => norm_num; nlinarith
    | cons t l =>
      rw [comparable] at u
      have hst : t < s := by have := h.valley u.1; omega
      have ht := h.next.next.first
      have h2 : 2*t ≤ r := double (by omega) u.1.symm (by omega)
      cases l with
      | nil => norm_num; nlinarith
      | cons w l =>
        have hu := u.2
        rw [comparable] at hu
        have hwt : w < t := by have := h.next.valley hu.1; omega
        have hi := ih l.length (by simp at len; omega) h.next.next hu.2 hwt rfl
        rw [List.length_cons,List.length_cons,pow_succ,pow_succ]
        exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)) (by
          nlinarith only [Nat.pow_le_pow_left h2 2])

theorem peak {A : ℕ} (h : Word c (r::l)) (u : comparable (r::l))
    (ha : ∀ x ∈ r::l, x ≤ A) : 2^(r::l).length * r^2 ≤ (2*A)^4 := by
  induction len : l.length using Nat.strong_induction_on generalizing c r l with
  | h len ih =>
    have hr := h.first
    have hrA := ha r (by simp)
    have hsA := Nat.pow_le_pow_left hrA 2
    have hA : 1 ≤ A^2 := Nat.one_le_pow 2 _ (by omega)
    cases l with
    | nil =>
      norm_num
      nlinarith only [hsA,Nat.mul_le_mul_left (A^2) hA,Nat.zero_le (A^4)]
    | cons s l =>
      have hs := h.next.first
      have hsa := ha s (by simp)
      have hu : r ≠ s := h.different
      rcases lt_or_gt_of_ne hu with hlt|hgt
      · cases l with
        | nil =>
          norm_num
          nlinarith only [hsA,Nat.mul_le_mul_left (A^2) hA,Nat.zero_le (A^4)]
        | cons t l =>
          have ht := h.next.next.first
          rw [comparable] at u
          rcases lt_or_gt_of_ne h.next.different with hst|hdt
          · have h2 : 2*r ≤ t := double (by omega) u.1 (by omega)
            have hi := ih l.length (by simp at len; omega) h.next.next (comparable_tail u.2)
              (fun x hx => ha x (by simp [hx])) rfl
            rw [List.length_cons,List.length_cons,pow_succ,pow_succ]
            apply le_trans _ hi
            nlinarith only [Nat.mul_le_mul_left (2^(t::l).length) (Nat.pow_le_pow_left h2 2)]
          · have hh := h.next.down u.2 hdt
            rw [List.length_cons,pow_succ]
            apply (Nat.mul_le_mul (Nat.mul_le_mul_right 2 hh) hsA).trans
            nlinarith only [Nat.mul_le_mul_right (A^2) (Nat.pow_le_pow_left hsa 2),Nat.zero_le (A^4)]
      · exact (Nat.mul_le_mul (h.down u hgt) hsA).trans (by
          nlinarith only [Nat.mul_le_mul_right (A^2) hsA,Nat.zero_le (A^4)])



theorem short {A : ℕ} (h : Word c l) (u : comparable l)
    (ha : ∀ x ∈ l, x ≤ A) (hp : 0 < A) : 2^l.length ≤ (2*A)^4 := by
  cases l with
  | nil => simpa using Nat.one_le_pow 4 (2*A) (by omega)
  | cons r l =>
    have := h.first
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (h.peak u ha)

theorem triple (h : Word c l) (hbad : ¬ comparable l) :
    ∃ u v r s t, l = u++r::s::t::v ∧ apart r s ∧ apart s t ∧ apart r t := by
  induction l generalizing c with
  | nil => exact False.elim (hbad trivial)
  | cons r l ih =>
    cases l with
    | nil => exact False.elim (hbad trivial)
    | cons s l =>
      cases l with
      | nil => exact False.elim (hbad trivial)
      | cons t l =>
        rw [comparable] at hbad
        by_cases hc : r ∣ t ∨ t ∣ r
        · obtain ⟨u,v,x,y,z,he,ha⟩ := ih h.next (fun ht => hbad ⟨hc,ht⟩)
          exact ⟨r::u,v,x,y,z,by rw [he]; rfl,ha⟩
        · exact ⟨[],l,r,s,t,rfl,h.apart_next,h.next.apart_next,not_or.mp hc⟩

set_option exponentiation.threshold 512 in
theorem grows (k : ℕ) (hk : 316 ≤ k) : 2^80*(k+1)^16 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hh : (k+1+1)^16 ≤ 2*(k+1)^16 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32^16)
      rw [← mul_pow]
      apply (Nat.pow_le_pow_left (by omega : 32*(k+1+1) ≤ 33*(k+1)) 16).trans
      rw [mul_pow,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide)
    rw [pow_succ _ k]
    calc
      _ ≤ 2^80*(2*(k+1)^16) := Nat.mul_le_mul_left _ hh
      _ = 2^80*(k+1)^16*2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)
end Word

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem has_triple_or_large (hc : ¬(X n).Prime) (hk : 316 ≤ K b n) :
    3 ≤ (exceptional b n).card ∨
      ∃ l u v r s t, Word (C n) l ∧ l.length = K b n ∧
        (∀ x ∈ l, x ∈ sizes b n) ∧ l = u++r::s::t::v ∧ apart r s ∧ apart s t ∧ apart r t := by
  by_cases hl : 3 ≤ (exceptional b n).card
  · exact .inl hl
  right
  obtain ⟨l,hw,he,hi⟩ := h.word h.lt le_rfl
  have hn : ¬Word.comparable l := by
    intro hu
    have hb := h.threshold_few hc (by omega)
    have bound : ∀ x ∈ l, x ≤ 12*X b := by
      intro x hx
      obtain ⟨i,h1,h2,h3,rfl⟩ := hi x hx
      exact (Nat.le_of_dvd (show 0 < X i by unfold X; omega)
        (show g i ∣ X i from Nat.gcd_dvd_right _ _)).trans (h.size h1 h2.le).2
    have hh := hw.short hu bound (by unfold X; omega)
    rw [he] at hh
    apply (not_le_of_gt (Word.grows _ hk))
    calc
      _ ≤ (2*(12*X b))^4 := hh
      _ ≤ (2*(12*(2^15*(K b n+1)^4)))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)) _
      _ ≤ (2^20*(K b n+1)^4)^4 :=
        Nat.pow_le_pow_left (by rw [← mul_assoc 12,← mul_assoc 2]; exact Nat.mul_le_mul_right _ (by decide)) _
      _ = _ := by rw [mul_pow,← pow_mul,← pow_mul]
  obtain ⟨u,v,r,s,t,hh⟩ := hw.triple hn
  refine ⟨l,u,v,r,s,t,hw,he,?_,hh⟩
  intro x hx
  obtain ⟨i,h1,h2,h3,rfl⟩ := hi x hx
  exact mem_image_of_mem _ (mem_events.mpr ⟨⟨h1,h2⟩,h3⟩)


theorem antichain (hc : ¬(X n).Prime) (hk : 316 ≤ K b n) :
    ∃ r ∈ sizes b n, ∃ s ∈ sizes b n, ∃ t ∈ sizes b n,
      apart r s ∧ apart s t ∧ apart r t := by
  rcases h.has_triple_or_large hc hk with he|⟨l,u,v,r,s,t,_,_,hmem,hl,ha⟩
  · obtain ⟨i,hi,j,hj,k,hk,h1,h2,h3⟩ := two_lt_card.mp he
    exact ⟨g i,mem_image_of_mem _ (mem_filter.mp hi).1,g j,mem_image_of_mem _ (mem_filter.mp hj).1,
      g k,mem_image_of_mem _ (mem_filter.mp hk).1,exceptional_apart hi hj h1,
      exceptional_apart hj hk h3,exceptional_apart hi hk h2⟩
  · exact ⟨r,hmem _ (by simp [hl]),s,hmem _ (by simp [hl]),t,hmem _ (by simp [hl]),ha⟩

theorem not_two_chains (hc : ¬(X n).Prime) (hk : 316 ≤ K b n)
    (S U : Set ℕ) (hs : ∀ r ∈ S, ∀ s ∈ S, r ∣ s ∨ s ∣ r)
    (hu : ∀ r ∈ U, ∀ s ∈ U, r ∣ s ∨ s ∣ r) :
    ¬ ∀ t ∈ sizes b n, t ∈ S ∨ t ∈ U := by
  intro hcover
  obtain ⟨r,hr,s,hk',t,ht,a1,a2,a3⟩ := h.antichain hc hk
  have h1 := not_or.mpr a1
  have h2 := not_or.mpr a2
  have h3 := not_or.mpr a3
  rcases hcover r hr with h₁|h₁ <;> rcases hcover s hk' with h₂|h₂
  · exact h1 (hs _ h₁ _ h₂)
  · rcases hcover t ht with h₃|h₃
    · exact h3 (hs _ h₁ _ h₃)
    · exact h2 (hu _ h₂ _ h₃)
  · rcases hcover t ht with h₃|h₃
    · exact h2 (hs _ h₂ _ h₃)
    · exact h3 (hu _ h₁ _ h₃)
  · exact h1 (hu _ h₁ _ h₂)

end Cycle
end ZeroSpacing

#print axioms ZeroSpacing.Cycle.not_two_chains
