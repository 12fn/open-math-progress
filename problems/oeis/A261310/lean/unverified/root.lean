
def Run (c v d : ℕ) := ∀ q, 1 < q → q ∣ c → d+v%q < q

def History (p c v : ℕ) : ℕ → Prop
  | 0 => c = 11*p+10 ∧ v ≤ p ∧ Run c v (p-v)
  | k+1 => ∃ r d, Prior c v r d ∧ History p (c+10*(r-1)) (v+d+r) k

theorem Prior.measure {c v r d : ℕ} (h : Prior c v r d) :
    (c+10*(r-1)-10*(v+d+r)) + 10*(d+1) = c-10*v := by
  have := h.room
  have := h.nontriv
  omega

namespace Cycle
variable {b n : ℕ} (h : Cycle b n)
include h

theorem history {t : ℕ} (ht : b < t) (htn : t ≤ n) :
    History (X b) (C t) (a t) (K b t) := by
  induction he : K b t generalizing t with
  | zero =>
    obtain ⟨u,hbu,hut,hj,hH,hcase,hq⟩ := h.previous ht htn
    rcases hcase with rfl | ⟨i,hbi,hg,rfl⟩
    · have h0 := reset h.pos h.start
      have hz := (h.size ht htn).1
      have hv : X b = a t + (t-(b+1)) := by unfold H X at *; omega
      rw [History]
      exact ⟨by unfold C X at *; omega,by omega,by
        rw [show X b-a t = t-(b+1) by omega]
        exact hq⟩
    · have := jmono (show b+1 ≤ i from hbi)
      rw [J, if_pos hg] at hj
      unfold K at he
      omega
  | succ k ih =>
    obtain ⟨i,d,hi,hit,hk,hp,hc,hv⟩ := h.last_jump ht htn (by omega)
    rw [History]
    refine ⟨g i,d,hp,?_⟩
    rw [← hc,← hv]
    exact ih hi (by omega) (by omega)

theorem complete_history : History (X b) (X n) 0 (K b n) := by
  simpa [C,h.stop] using h.history h.lt le_rfl
end Cycle


theorem Run.go {t v d : ℕ} (ht : 1 ≤ t) (ha : a t = v+d)
    (hr : Run (X t+10*(v+d)) v d) : a (t+d) = v := by
  induction d generalizing t with
  | zero => simpa using ha
  | succ d ih =>
    let q := (a t).gcd (X t)
    have hx : q ∣ X t := Nat.gcd_dvd_right _ _
    have hv : q ∣ v+(d+1) := ha ▸ (Nat.gcd_dvd_left (a t) (X t) : q ∣ a t)
    have hq : q = 1 := by
      have hp : 0 < q := Nat.gcd_pos_of_pos_left _ (by omega)
      by_contra hne
      have hle := hr q (by omega) (dvd_add hx (dvd_mul_of_dvd_right hv _))
      have hz := Nat.mod_eq_zero_of_dvd hv
      rw [← Nat.mod_add_mod] at hz
      rw [Nat.mod_eq_of_lt (show v%q+(d+1)<q by omega)] at hz
      omega
    have hs : a (t+1)+q=a t := step ht (by omega)
    rw [show t+(d+1)=t+1+d by omega]
    apply ih (by omega) (by omega)
    rw [show X (t+1)+10*(v+d) = X t+10*(v+(d+1)) by unfold X; omega]
    exact fun z hz hd => by have := hr z hz hd; omega

theorem History.replay {p c v k t b : ℕ} (h : History p c v k)
    (hb : 1 ≤ b) (hz : a b = 0) (hp : p = X b) (hx : c = X t+10*v) : a t = v := by
  subst p
  induction k generalizing c v t with
  | zero =>
    rw [History] at h
    obtain ⟨hc,hl,hr⟩ := h
    have ht : b+1+(X b-v)=t := by unfold X at *; omega
    rw [← ht]
    apply Run.go (by omega) (by rw [reset hb hz]; omega)
    rw [show X (b+1)+10*(v+(X b-v))=c by unfold X at *; omega]
    exact hr
  | succ k ih =>
    rw [History] at h
    obtain ⟨r,d,hr,hh⟩ := h
    have hroom := hr.room
    have hn := hr.nontriv
    let i := t-(d+1)
    have hi : 1 ≤ i := by unfold X at hx; unfold i; omega
    have he : c+10*(r-1) = X i+10*(v+d+r) := by unfold i X at *; omega
    have hv := ih he hh
    have hg := hr.exact_gcd
    rw [he, Nat.gcd_add_mul_right_right, ← hv] at hg
    have hs := step hi (by omega)
    rw [hg] at hs
    rw [show t=i+1+d by unfold i; omega]
    apply Run.go (by omega) (by omega)
    rw [show X (i+1)+10*(v+d)=c by unfold X at *; omega]
    exact hr.clear_run



inductive Touches : ℕ → ℕ → Prop
  | near {c v : ℕ} : c ≤ 12*v → Touches c v
  | jump {c v r d : ℕ} : Prior c v r d →
      Touches (c+10*(r-1)) (v+d+r) → Touches c v

theorem Prior.composite {c v r d : ℕ} (h : Prior c v r d) :
    ¬ (c+10*(r-1)).Prime := by
  have := h.nontriv
  have := h.room
  apply Nat.not_prime_of_dvd_of_lt (m := r) _ h.nontriv (by omega)
  rw [show c+10*(r-1)=c-10+10*r by omega]
  exact dvd_add h.divisor (dvd_mul_left _ _)

theorem History.touches {p c v k : ℕ} (h : History p c v k) (hp : 20000 ≤ p)
    (hc : ¬ c.Prime) : Touches c v := by
  induction k generalizing c v with
  | zero =>
    rw [History] at h
    obtain ⟨he,hv,hr⟩ := h
    apply Touches.near
    have hmin := (Nat.minFac_prime (show c ≠ 1 by omega)).one_lt
    have ht := hr c.minFac hmin (Nat.minFac_dvd _)
    have hs := Nat.minFac_sq_le_self (by omega) hc
    have hb : 12*c.minFac+10 ≤ p := by
      by_contra! hneg
      have hm := Nat.mul_le_mul hneg.le hneg.le
      nlinarith only [he,hm,hs,Nat.mul_le_mul_right p hp, hp, Nat.zero_le c.minFac,
        show c.minFac ≤ p by
          by_contra! hgt
          nlinarith only [he,hs,Nat.mul_lt_mul_of_lt_of_lt hgt hgt,
            Nat.mul_le_mul_right p hp,hp]]
    omega
  | succ k ih =>
    rw [History] at h
    obtain ⟨r,d,hr,hh⟩ := h
    exact .jump hr (ih hh hr.composite)

