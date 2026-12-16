import Returns
namespace Shift32

variable {l K B p : ℕ}

lemma compare_eventually (hl : 1 ≤ l) (hb : 35 ≤ B)
    (hctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) (p : ℕ) :
    ∃ T, ∀ X ≥ T, ∃ n < X, 0 < n ∧ 2^p*n ≤ X ∧
      retCount l X + 1 ≤ retCount l n + excCount l X := by
  classical
  let D := max B (2^p)
  refine ⟨D^(l+2),?_⟩
  intro X hx
  let S : Set ℕ := {n | n^(l+2) ≤ X}
  have hd : D ∈ S := hx
  have hupper : BddAbove S :=
    ⟨X,fun n hn => (Nat.le_self_pow (by omega : l+2 ≠ 0) n).trans hn⟩
  let n := sSup S
  have hdn : D ≤ n := le_csSup hupper hd
  have hn : n^(l+2) ≤ X := Nat.sSup_mem ⟨D,hd⟩ hupper
  have hmax : X < (n+1)^(l+2) :=
    lt_of_not_ge fun he => (Nat.lt_succ_self n).not_ge
      (le_csSup hupper (show n+1 ∈ S from he))
  have hbn : B ≤ n := le_trans (le_max_left _ _) hdn
  have h2n : 2^p ≤ n := le_trans (le_max_right _ _) hdn
  have hxn : X ≤ n^(2*(l+2)) := by
    rw [pow_mul]
    exact hmax.le.trans (Nat.pow_le_pow_left (by nlinarith : n+1 ≤ n^2) _)
  have hs : n^2 ≤ X := (Nat.pow_le_pow_right (by omega : 0 < n)
    (by omega : 2 ≤ l+2)).trans hn
  have hn' : n < X := lt_of_lt_of_le (by nlinarith : n < n^2) hs
  have hpn : 2^p*n ≤ X := by
    rw [pow_two] at hs
    exact (Nat.mul_le_mul_right _ h2n).trans hs
  obtain ⟨hu,hc1⟩ := hctrl X (by omega)
  obtain ⟨hv,hc2⟩ := hctrl (X^l) (by omega)
  obtain ⟨hw,hc3⟩ := hctrl ((X^l)^l) (by omega)
  refine ⟨n,hn',by omega,hpn,return_compare hl (by omega)
    ⟨by omega,hu,hv,hw,hc1,hc2,hc3⟩ (hctrl n hbn).2 hn hxn⟩

def Few (D : ℕ → ℕ) : Prop := ∀ K ≥ 1, ∃ T, ∀ X ≥ T, D X ^ K < X

lemma pow_comparison {R D : ℕ → ℕ} (_hp : 0 < p)
    (hr : ∀ X ≥ B, ∃ n < X, 0 < n ∧ 2^p*n ≤ X ∧ R X + 1 ≤ R n + D X)
    (hd : ∀ X ≥ B, D X ^ p < X) :
    ∃ C, ∀ X ≥ 1, R X ^ p ≤ C*X := by
  let C := 2^p + ∑ i ∈ Finset.range B, R i ^ p
  have hc : 2^p ≤ C := Nat.le_add_right _ _
  refine ⟨C,?_⟩
  intro X
  induction X using Nat.strong_induction_on with
  | h X ih =>
    intro hx
    rcases lt_or_ge X B with hlt | hge
    · have hs : R X^p ≤ ∑ i ∈ Finset.range B, R i ^ p :=
        Finset.single_le_sum (f := fun i => R i ^ p) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr hlt)
      exact (hs.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ hx)
    obtain ⟨n,hn,hnp,hpn,hcomp⟩ := hr X hge
    rcases le_total (D X) (R n) with hle | hle
    · calc
        R X ^ p ≤ (2 * R n)^p := Nat.pow_le_pow_left (by omega) _
        _ = 2^p * R n^p := mul_pow _ _ _
        _ ≤ 2^p * (C*n) := Nat.mul_le_mul_left _ (ih n hn hnp)
        _ = C*(2^p*n) := by ring
        _ ≤ C*X := Nat.mul_le_mul_left _ hpn
    calc
      R X ^ p ≤ (2 * D X)^p := Nat.pow_le_pow_left (by omega) _
      _ = 2^p * D X^p := mul_pow _ _ _
      _ ≤ C*X := Nat.mul_le_mul hc (hd X hge).le


lemma few_returns (hl : 1 ≤ l) (hb : 35 ≤ B)
    (hctrl : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) (hd : Few (excCount l)) :
    Few (retCount l) := by
  intro K hk
  obtain ⟨M,hm⟩ := compare_eventually hl hb hctrl (K*2)
  obtain ⟨N,hn⟩ := hd (K*2) (by omega)
  obtain ⟨C,hc⟩ := pow_comparison (B := max M N) (R := retCount l) (D := excCount l)
    (by omega : 0 < K*2) (fun X hx => hm X (by omega)) (fun X hx => hn X (by omega))
  refine ⟨C+1,?_⟩
  intro X hx
  have h := hc X (by omega)
  rw [pow_mul] at h
  by_contra! hge
  exact (Nat.mul_lt_mul_of_pos_right (by omega : C < X) (by omega : 0 < X)).not_ge
    ((by rw [← pow_two]; exact Nat.pow_le_pow_left hge 2 : X*X ≤ (retCount l X ^ K)^2).trans h)

theorem count_dichotomy :
    ∃ l : ℕ, 1 ≤ l ∧ (¬Perm → (∃ K ≥ 1, ∀ T, ∃ X ≥ T, X ≤ excCount l X ^ K) ∨
      (Few (retCount l) ∧ ∃ B ≥ 35, ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l))) := by
  obtain ⟨l,hl,hs⟩ := polynomial_escape
  refine ⟨l,hl,?_⟩
  intro h
  obtain ⟨B,hB⟩ := hs h
  have hb : 35 ≤ max 35 B := le_max_left _ _
  have hc (n : ℕ) (hn : max 35 B ≤ n) := hB n (by omega)
  by_cases hd : Few (excCount l)
  · exact Or.inr ⟨few_returns hl hb hc hd,_,hb,hc⟩
  unfold Few at hd
  push Not at hd
  exact Or.inl hd

#print axioms count_dichotomy

