import Chain
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Regular (B n : ℕ) : Prop :=
  ∀ i ≥ n, ∀ d : ℕ, d.Prime → d ∣ a i → ClearTo B d (a (i+1))

lemma cut_block (h : ¬Perm) (B : ℕ) :
    ∃ C, ∀ X ≥ C, ∃ n, ∃ Q : ℕ → ℕ,
      Regular B n ∧ Q 0 ≤ X ∧ (∀ i, Shared (Q i) (n+i)) ∧ ∀ i, X < Q (i+1) := by
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,hN,hreg⟩ := tail h M
  obtain ⟨q,hq⟩ := has_shared N hN
  refine ⟨q,?_⟩
  intro X hX
  let S : Set ℕ := {i | ∃ t ≤ X, Shared t i}
  have hmem : N ∈ S := ⟨q,hX,hq⟩
  obtain ⟨U,_,ht⟩ := tail h X
  have hb : BddAbove S := by
    refine ⟨U,?_⟩
    rintro j ⟨t,hle,hsh⟩
    by_contra! hg
    exact (ht j hg.le).not_ge
      ((Nat.minFac_le_of_dvd hsh.2.1.two_le hsh.2.2.1).trans hle)
  let n := sSup S
  have hn : N ≤ n := le_csSup hb hmem
  obtain ⟨r,hr,hs⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_,hmem⟩) hb
  have hex : ∀ i, ∃ t, Shared t (n+i) ∧ (i = 0 → t ≤ X) := by
    intro i
    cases i with
    | zero => exact ⟨r,hs,fun _ => hr⟩
    | succ i =>
      obtain ⟨t,ht'⟩ := has_shared (n+i.succ) (by omega)
      exact ⟨t,ht',by omega⟩
  choose Q hQ using hex
  refine ⟨n,Q,?_,(hQ 0).2 rfl,fun i => (hQ i).1,?_⟩
  · intro i hi d hd hp
    exact clear_departure hm (by omega) hd hp
      ((hreg i (by omega)).trans_le (Nat.minFac_le_of_dvd hd.two_le hp))
  · intro i
    by_contra! hle
    have hle' : n+(i+1) ≤ n := le_csSup hb
      (show n+(i+1) ∈ S from ⟨Q (i+1),hle,(hQ (i+1)).1⟩)
    omega

variable {B X W k n : ℕ}

lemma same_shared {r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W) (hx : W ≤ X)
    (hr : X < r) (hrb : r ≤ X*W^k) (hreg : Regular B n)
    (h : Shared r n) (h' : Shared r (n+1)) :
    ∃ c, a (n+1) = r*c ∧ (c = 1 ∨ (c.Prime ∧ X < c*W)) := by
  obtain ⟨hn,hp,hd,hrd⟩ := h
  have hinc := later_ge hn (by omega : n+1 ≤ n+1+1) hp hd h'.2.2.2
  obtain ⟨ho,hge⟩ := a_odd_and_ge_35 h'.1
  have hu : a (n+1) < r^2*W :=
    lt_of_not_ge fun hle => ht r hp (ho.of_dvd_nat hrd) hrb
      ((hreg n le_rfl r hp hd).mono hle)
  obtain ⟨c,hc⟩ := hrd
  have hcp : 0 < c := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hc; omega)
  have hcw : c < r*W := by
    apply Nat.lt_of_mul_lt_mul_left (a := r)
    rw [← hc,← mul_assoc,← pow_two]
    exact hu
  have hbig : ∀ d : ℕ, d.Prime → d ∣ c → d ≤ r → r*c < d^2*W := by
    intro d hdp hdc hdr
    have hda : d ∣ a (n+1) := by rw [hc]; exact hdc.trans (dvd_mul_left _ _)
    by_contra! he
    apply ht d hdp (ho.of_dvd_nat hda) (hdr.trans hrb)
    apply (hreg (n+1) (by omega) d hdp hda).mono
    exact he.trans (hc ▸ hinc)
  refine ⟨c,hc,?_⟩
  by_cases he : c = 1
  · exact Or.inl he
  right
  have hpr : c.Prime := by
    by_contra hno
    have hsq := Nat.minFac_sq_le_self hcp hno
    have hdr : c.minFac ≤ r := by
      by_contra! hgt
      have hl : r*W ≤ c.minFac^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hgt.le (by omega)
      exact hcw.not_ge (hl.trans hsq)
    have hbad := hbig _ (Nat.minFac_prime he) (Nat.minFac_dvd c) hdr
    exact hbad.not_ge (calc
      c.minFac^2*W ≤ c*W := Nat.mul_le_mul_right _ hsq
      _ ≤ c*r := Nat.mul_le_mul_left _ (by omega)
      _ = r*c := Nat.mul_comm _ _)
  refine ⟨hpr,?_⟩
  rcases le_or_gt c r with hle | hgt
  · have hl := hbig c hpr (dvd_refl c) hle
    rw [show c^2*W = c*W*c by ring] at hl
    exact hr.trans (Nat.lt_of_mul_lt_mul_right hl)
  exact (hr.trans hgt).trans_le (Nat.le_mul_of_pos_right _ hw)

lemma block_step {i q r : ℕ} (ht : Test B X W k) (hw : 1 ≤ W)
    (hx : W^(2*k+1) ≤ X) (hi : i < k)
    (hq : q ≤ X*W^i) (hr : X < r) (hreg : Regular B n)
    (h : Shared q n) (h' : Shared r (n+1)) :
    r ≤ X*W^(i+1) ∧ X < q*W ∧
    ∃ c, a (n+1) = q*c ∧ (c = 1 ∨ (c.Prime ∧ X < c*W)) := by
  have hqk := hq.trans (Nat.mul_le_mul_left X (Nat.pow_le_pow_right hw hi.le))
  by_cases he : q = r
  · subst q
    have hwX : W ≤ X := le_trans (Nat.le_self_pow (by omega) W) hx
    exact ⟨hq.trans (Nat.mul_le_mul_left X (Nat.pow_le_pow_right hw (Nat.le_succ i))),
      hr.trans_le (Nat.le_mul_of_pos_right r hw),same_shared ht hw hwX hr hqk hreg h h'⟩
  have hpr := h'.2.1
  have hpd := h.2.1
  have hed := ((Nat.coprime_primes hpd hpr).mpr he).mul_dvd_of_dvd_of_dvd h.2.2.2 h'.2.2.1
  have hodd := (a_odd_and_ge_35 h.1).1.of_dvd_nat h.2.2.1
  have hc := hreg n le_rfl q hpd h.2.2.1
  have hall : ∀ d : ℕ, d.Prime → d ∣ a (n+1) → Odd d ∧ ClearTo B d r := by
    intro d hd hda
    have hg := (a_odd_and_ge_35 (by have := h.1; omega : 2 ≤ n+1+1)).2
    exact ⟨(a_odd_and_ge_35 h'.1).1.of_dvd_nat hda,
      (hreg (n+1) (by omega) _ hd hda).mono (Nat.le_of_dvd (by omega) h'.2.2.2)⟩
  obtain ⟨p,hp,hpe⟩ := a_prime_sub_32 (by omega : 1 ≤ n+1)
  rw [hpe] at hed hc hall
  obtain ⟨hrb,hm⟩ := test_value ht hw hx hi hq hr hpd hodd hed hc hall
  have hlt : X < q*W := by
    by_contra! hle
    apply ht q hpd hodd hqk
    apply hc.mono
    rw [hm,pow_two,mul_assoc]
    exact Nat.mul_le_mul_left _ (hle.trans hr.le)
  exact ⟨hrb,hlt,r,hpe.trans hm,Or.inr ⟨hpr,hr.trans_le (Nat.le_mul_of_pos_right _ hw)⟩⟩

def Thin (X W m : ℕ) : Prop :=
  ∃ q c, q.Prime ∧ X < q*W ∧ m = q*c ∧ (c = 1 ∨ (c.Prime ∧ X < c*W))

theorem consecutive (h : ¬Perm) (B : ℕ) :
    ∃ C, ∀ X ≥ C, ∀ W ≥ 1, ∀ k : ℕ, W^(2*k+1) ≤ X →
      Test B X W k → ∃ n ≥ 2, ∀ i < k, Thin X W (a (n+i+1)) := by
  obtain ⟨C,hC⟩ := cut_block h B
  refine ⟨C,?_⟩
  intro X hX W hw k hx ht
  obtain ⟨n,Q,hreg,hq,hs,hgt⟩ := hC X hX
  have htail (i : ℕ) : Regular B (n+i) := fun j hj => hreg j (by omega)
  have hb (i : ℕ) (hi : i ≤ k) : Q i ≤ X*W^i := by
    induction i with
    | zero => simpa using hq
    | succ i ih =>
      exact (block_step ht hw hx hi (ih (by omega)) (hgt i)
        (htail i) (hs i) (hs (i+1))).1
  refine ⟨n,(hs 0).1,?_⟩
  intro i hi
  obtain ⟨_,hg,c,he,hpr⟩ := block_step ht hw hx hi (hb i hi.le) (hgt i)
    (htail i) (hs i) (hs (i+1))
  exact ⟨Q i,c,(hs i).2.1,hg,he,hpr⟩

