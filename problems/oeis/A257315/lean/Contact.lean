import Pairs
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Contact (B Y r : ℕ) : Prop :=
  ∃ t p : ℕ, t.Prime ∧ p.Prime ∧ r*t ∣ p+32 ∧ p+32 < Y ∧ ClearTo B t Y

lemma last_multiple (h : ¬Perm) {i Y r : ℕ}
    (hri : r ∣ a i) (hlt : a i < Y) :
    ∃ j ≥ i, r ∣ a j ∧ a j < Y ∧ (r ∣ a (j+1) → Y ≤ a (j+1)) := by
  let S : Set ℕ := {j | r ∣ a j ∧ a j < Y}
  have hmem : i ∈ S := ⟨hri,hlt⟩
  obtain ⟨N,_,ht⟩ := tail h Y
  have hb : BddAbove S := by
    refine ⟨max N 2,?_⟩
    rintro j ⟨_,hjl⟩
    by_contra! hgt
    have hge := (a_odd_and_ge_35 (by omega : 2 ≤ j)).2
    have hlarge := (ht j (by omega)).trans_le (Nat.minFac_le (by omega : 0 < a j))
    omega
  obtain ⟨hd,hl⟩ := Nat.sSup_mem (show S.Nonempty from ⟨_,hmem⟩) hb
  refine ⟨sSup S,le_csSup hb hmem,hd,hl,?_⟩
  intro hnext
  exact le_of_not_gt fun hlt' => (Nat.lt_succ_self _).not_ge
    (le_csSup hb (show sSup S+1 ∈ S from ⟨hnext,hlt'⟩))

lemma later_ge {i j r : ℕ} (hi : 2 ≤ i) (hj : i+1 ≤ j)
    (hr : r.Prime) (hd : r ∣ a i) (hd' : r ∣ a j) : a (i+1) ≤ a j := by
  by_contra! hlt
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ j)
  rw [he] at hd' hlt
  obtain ⟨k,hk,hki,hke⟩ := saturated hi hr hd hp hd' hlt
  exact a_ne_of_lt hk (by omega : k < j) (hke.trans he.symm)

lemma contact_or_prime (h : ¬Perm) {i r B Y M : ℕ}
    (hm : ∀ j ≥ 1, ∀ b : ℕ, b.Prime → b ≤ B → b ∣ a j → a j ≤ M)
    (hs : Shared r i) (hlt : a (i+1) < Y)
    (hlarge : ∀ j > i, M < (a j).minFac)
    (hhigh : ∀ j > i, ∀ t, Shared t j → ClearTo B t Y) :
    Contact B Y r ∨ a (i+1) = r := by
  obtain ⟨hi,hr,hd,hd'⟩ := hs
  obtain ⟨j,hj,hrj,hjy,hmax⟩ := last_multiple h hd' hlt
  have hge := later_ge hi hj hr hd hrj
  have hj2 : 2 ≤ j := by omega
  obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ j)
  by_cases hx : a j = r
  · exact Or.inr (le_antisymm (hge.trans hx.le)
      (Nat.le_of_dvd (by have := (a_odd_and_ge_35 (by omega : 2 ≤ i+1)).2; omega) hd'))
  left
  obtain ⟨t,ht⟩ := has_shared j hj2
  by_cases htr : t = r
  · subst t
    have hnext := hmax ht.2.2.2
    obtain ⟨c,hc⟩ := hrj
    have hne : c ≠ 1 := by rintro rfl; exact hx (by simpa using hc)
    have hs : c.minFac.Prime := Nat.minFac_prime hne
    have hrc : r*c.minFac ∣ a j := by
      rw [hc]
      exact Nat.mul_dvd_mul_left r (Nat.minFac_dvd c)
    have hsd := dvd_of_mul_left_dvd hrc
    have hg := (hlarge j hj).trans_le (Nat.minFac_le_of_dvd hs.two_le hsd)
    refine ⟨c.minFac,p,hs,hp,he ▸ hrc,he ▸ hjy,?_⟩
    exact (clear_departure hm hj2 hs hsd hg).mono hnext
  have hrt := ((Nat.coprime_primes hr ht.2.1).mpr (Ne.symm htr)).mul_dvd_of_dvd_of_dvd
    hrj ht.2.2.1
  exact ⟨t,p,ht.2.1,hp,he ▸ hrt,he ▸ hjy,hhigh j hj t ht⟩

def Jump (B Y q r : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ q ≠ r ∧ ¬ClearTo B q Y ∧ ClearTo B r Y ∧
    ∃ p : ℕ, p.Prime ∧ q*r ∣ p+32 ∧ p+32 < Y ∧ ClearTo B q (p+32)

theorem jump_contact (h : ¬Perm) {B : ℕ} (hB : 3 ≤ B) (D : ℕ) :
    ∃ C, ∀ Y ≥ C, ∃ q r : ℕ, D < q ∧ D < r ∧ Jump B Y q r ∧
      (Contact B Y r ∨ (r-32).Prime) := by
  obtain ⟨M,hm⟩ := small_factor_bound h B
  obtain ⟨N,_,hN⟩ := tail h (max D M)
  obtain ⟨C,hC⟩ := last_low h hB N
  refine ⟨C,?_⟩
  intro Y hY
  obtain ⟨n,q,r,hn,hq,hr,hnq,hcr,hno,hhigh⟩ := hC Y hY
  have hlow := hN (n+1) (by omega)
  have hqg := hlow.trans_le (Nat.minFac_le_of_dvd hq.2.1.two_le hq.2.2.2)
  have hrg := hlow.trans_le (Nat.minFac_le_of_dvd hr.2.1.two_le hr.2.2.1)
  have h1 := clear_departure hm hq.1 hq.2.1 hq.2.2.1 (by omega)
  have h2 := clear_departure hm hr.1 hq.2.1 hq.2.2.2 (by omega)
  have hlt : a (n+1+1) < Y := lt_of_not_ge fun he => hnq (h2.mono he)
  have hne : q ≠ r := fun he => hnq (he.symm ▸ hcr)
  refine ⟨q,r,by omega,by omega,⟨hq.2.1,hr.2.1,hne,hnq,hcr,?_⟩,?_⟩
  · have hqr := ((Nat.coprime_primes hq.2.1 hr.2.1).mpr hne).mul_dvd_of_dvd_of_dvd
      hq.2.2.2 hr.2.2.1
    obtain ⟨p,hp,he⟩ := a_prime_sub_32 (by omega : 1 ≤ n+1)
    refine ⟨p,hp,?_⟩
    rw [← he]
    exact ⟨hqr,lt_of_not_ge (fun hle => hnq (h1.mono hle)),h1⟩
  · have hx := contact_or_prime h hm hr hlt
      (fun j hj => (le_max_right D M).trans_lt (hN j (by omega)))
      (fun j hj => hhigh j (by omega))
    rcases hx with hc | he
    · exact Or.inl hc
    · right
      rw [← he]
      exact sub_32_mapsTo (Set.mem_Ici.mpr (by omega : 1 ≤ n+1+1))

theorem perm_of_isolated_jumps {B D : ℕ} (hB : 3 ≤ B)
    (hc : ∀ C : ℕ, ∃ Y ≥ C, ∀ q r : ℕ, D < q → D < r → Jump B Y q r →
      ¬Contact B Y r ∧ ¬(r-32).Prime) : Perm := by
  by_contra h
  obtain ⟨C,hC⟩ := jump_contact h hB D
  obtain ⟨Y,hY,hy⟩ := hc C
  obtain ⟨q,r,hq,hr,hj,hx⟩ := hC Y hY
  exact hx.elim (hy q r hq hr hj).1 (hy q r hq hr hj).2
