import Multi
namespace Shift32

def Test (B X W k : ℕ) : Prop :=
  ∀ d : ℕ, d.Prime → Odd d → d ≤ X*W^k → ¬ClearTo B d (d^2*W)

variable {B X W k : ℕ}

lemma test_value {i q r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W)
    (hx : W^(2*k+1) ≤ X) (hi : i < k)
    (hq : q ≤ X*W^i) (hr : X < r) {p : ℕ} (hqp : q.Prime) (ho : Odd q)
    (hd : q*r ∣ p+32) (hc : ClearTo B q (p+32))
    (hall : ∀ d : ℕ, d.Prime → d ∣ p+32 → Odd d ∧ ClearTo B d r) :
    r ≤ X*W^(i+1) ∧ p+32 = q*r := by
  have hqk := hq.trans (Nat.mul_le_mul_left X (Nat.pow_le_pow_right hw hi.le))
  have hlt : p+32 < q^2*W :=
    lt_of_not_ge (fun hge => ht q hqp ho hqk (hc.mono hge))
  obtain ⟨c,he⟩ := hd
  have hmul : r*c ≤ X*W^(i+1) := by
    apply Nat.le_of_mul_le_mul_left _ hqp.pos
    calc
      q*(r*c) = p+32 := by rw [← mul_assoc,← he]
      _ ≤ q^2*W := hlt.le
      _ = q*(q*W) := by ring
      _ ≤ q*((X*W^i)*W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq)
      _ = q*(X*W^(i+1)) := by rw [pow_succ, mul_assoc X]
  have hxp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hck : c ≤ W^k :=
    Nat.le_of_mul_le_mul_left
      (((Nat.mul_le_mul_right c hr.le).trans hmul).trans
        (Nat.mul_le_mul_left X (Nat.pow_le_pow_right hw hi))) hxp
  have hc1 : c = 1 := by
    by_contra hne
    let d := c.minFac
    have hdp : d.Prime := Nat.minFac_prime hne
    have hcp : 0 < c := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at he; omega)
    have hdk : d ≤ W^k := (Nat.minFac_le hcp).trans hck
    have hd : d ∣ p+32 := by
      rw [he]
      exact dvd_trans (Nat.minFac_dvd c) (dvd_mul_left _ _)
    obtain ⟨hdo,hcl⟩ := hall d hdp hd
    have hdw : d^2*W ≤ r := by
      calc
        d^2*W ≤ (W^k)^2*W := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdk _)
        _ = W^(2*k+1) := by rw [← pow_mul, ← pow_succ, Nat.mul_comm k 2]
        _ ≤ X := hx
        _ ≤ r := hr.le
    exact ht d hdp hdo (hdk.trans (Nat.le_mul_of_pos_left _ hxp)) (hcl.mono hdw)
  rw [hc1,mul_one] at he hmul
  exact ⟨hmul,he⟩

lemma test_step {i q r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W)
    (hx : W^(2*k+1) ≤ X) (hi : i < k)
    (hq : q ≤ X*W^i) (hr : X < r) (hl : Link B q r) :
    r ≤ X*W^(i+1) ∧ (q*r-32).Prime ∧ ClearTo B q (q*r) := by
  obtain ⟨hqp,hrp,ho,_,_,p,hp,hd,hc,hall⟩ := hl
  obtain ⟨hmul,he⟩ := test_value ht hw hx hi hq hr hqp ho hd hc hall
  rw [← he,Nat.add_sub_cancel]
  exact ⟨hmul,hp,hc⟩

def Chain (B X W k : ℕ) : Prop :=
  ∃ R : ℕ → ℕ, Function.Injective R ∧
    (∀ i ≤ k, (R i).Prime ∧ Odd (R i) ∧ R i ≤ X*W^i) ∧
    ∀ i < k, X < R (i+1) ∧ (R i*R (i+1) - 32).Prime ∧
      ClearTo B (R i) (R i*R (i+1))

theorem scale_alternative (h : ¬Perm) (B : ℕ) :
    ∃ C, ∀ X ≥ C, ∀ W ≥ 1, ∀ k : ℕ, W^(2*k+1) ≤ X →
      Test B X W k → Chain B X W k := by
  obtain ⟨Q,hQ,hl⟩ := links h B 0
  refine ⟨Q 0,?_⟩
  intro X hX W hw k hx ht
  obtain ⟨n,hn,hgt⟩ := last_small hQ hX
  let R := fun i => Q (n+i)
  have hr (i : ℕ) : X < R (i+1) := hgt _ (by omega)
  have he (i : ℕ) : Link B (R i) (R (i+1)) := (hl (n+i)).2
  have bound (i : ℕ) (hi : i ≤ k) : R i ≤ X*W^i := by
    induction i with
    | zero => simpa [R] using hn
    | succ i ih =>
      exact (test_step ht hw hx hi (ih (by omega)) (hr i) (he i)).1
  refine ⟨R,fun i j heq => Nat.add_left_cancel (hQ heq),?_,?_⟩
  · exact fun i hi => ⟨(he i).1,(he i).2.2.1,bound i hi⟩
  · exact fun i hi => ⟨hr i,(test_step ht hw hx hi (bound i hi.le) (hr i) (he i)).2⟩

theorem perm_of_no_chain {B : ℕ}
    (hc : ∀ C : ℕ, ∃ X ≥ C, ∃ W ≥ 1, ∃ k : ℕ, W^(2*k+1) ≤ X ∧
       Test B X W k ∧ ¬Chain B X W k) : Perm := by
  by_contra h
  obtain ⟨C,hC⟩ := scale_alternative h B
  obtain ⟨X,hX,W,hw,k,hx,ht,hno⟩ := hc C
  exact hno (hC X hX W hw k hx ht)
