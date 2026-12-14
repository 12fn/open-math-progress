import TriThird
open Finset OMA.S_oeis_a268298
namespace A268298

theorem tri_needed {k M : ℕ} (hM : 1 < M) (h3 : ¬3 ∣ M) (he : a (3^k*M)=1) (hs : ¬IsSquare M) :
    ∃ i j, magClose (3* (3^k*M)) i j ∧
      (j ≤ 2*i → ∃ c, magThird (3*(3^k*M)) i j c) := by
  rw [← mul_assoc,← pow_succ']
  let t := 3^(k+1)
  let S := M.divisorsAntidiagonal.erase (1,M)
  have hM0 : 0 < M := by omega
  have ht : 2 < t := by
    have : 0 < 3^k := by positivity
    dsimp [t];rw [pow_succ];omega
  have ht3 : 3 ∣ t := dvd_pow_self _ (by omega)
  have hmem {z : ℕ × ℕ} (hz : z ∈ S) : z ∈ M.divisorsAntidiagonal := mem_of_mem_erase hz
  have hpos {z : ℕ × ℕ} (hz : z ∈ S) : 0 < t*z.2 ∧ 0 < z.1 :=
    ⟨Nat.mul_pos (by omega) (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal (hmem hz))),
      Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal (hmem hz))⟩
  have hh := paired (k := k) hM0 h3
  have h1 : (1,M) ∈ M.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _,hM0.ne'⟩
  have h2 : B (t*M) 1 = 1 := by
    have hu := G_unit (d := t*M) (by nlinarith)
    simpa [G,sub_eq_zero,show t*M ≠ 1 by nlinarith] using hu
  rw [he,← sum_erase_add _ _ h1, h2] at hh

  let P := t*M
  let Z : ℕ × ℕ → ℕ := fun z => min (t*z.2) z.1
  let W : ℕ × ℕ → ℤ := fun z => B (t*z.2) z.1
  have hp : 0 < P := Nat.mul_pos (by omega) hM0
  have hd (z : ℕ × ℕ) (hz : z ∈ S) : P=t*z.2*z.1 := by
    unfold P;rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1];ring
  have aux (z : ℕ × ℕ) (hz : z ∈ S) : Z z ∣ P ∧ Z z < P/Z z ∧ 0 < mag P (Z z) ∧
      (mag P (Z z):ℤ) ≤ |W z| ∧ |W z| ≤ 2*mag P (Z z) := by
    apply mag_unequal (hpos hz).1 (hpos hz).2 (hd z hz)
    intro h
    apply h3
    rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1,← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht3 _) _
  have hinj : Set.InjOn Z ↑S := (min_inj (by omega) ht3 h3).mono (erase_subset _ _)
  have hpos' (z : ℕ × ℕ) (hz : z ∈ S) : 0 < Z z ∧ Z z ≤ P ∧ 0 < |W z| := by
    obtain ⟨h,_,h1,h2,_⟩ := aux z hz
    exact ⟨lt_min (hpos hz).1 (hpos hz).2,Nat.le_of_dvd hp h,by omega⟩

  have hs' : Odd S.card := by
    have := even_anti hs
    rw [Nat.even_iff] at this
    have h0 := card_pos.mpr (show M.divisorsAntidiagonal.Nonempty from ⟨_,h1⟩)
    rw [Nat.odd_iff,show S=M.divisorsAntidiagonal.erase (1,M) by rfl,card_erase_of_mem h1]
    omega
  have hsum : ∑ z ∈ S,W z=0 := add_right_cancel (hh.symm.trans (zero_add _).symm)
  obtain ⟨T,hT,hod,hzero,hne⟩ := odd_zero_reduce W S hs' hsum
  have ht0 : T.Nonempty := card_pos.mp hod.pos
  have ht' : T.card ≤ P := (card_le_card
    (Subset.trans hT (erase_subset _ _))).trans ((card_anti_le M).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0<t)))
  have hdv (z : ℕ × ℕ) (hz : z ∈ S) : mag P (Z z) ≤ P^2 ∨ (mag P (Z z):ℤ) ∣ W z := by
    apply mag_divides (hpos hz).1 (hpos hz).2 (hd z hz)
    intro h
    apply h3
    rw [← (Nat.mem_divisorsAntidiagonal.mp (hmem hz)).1,← h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht3 _) _
  obtain ⟨i,hi,j,hj,hij,hp',hji,hw⟩ := mag_leader (P:=P) T Z W ht0 (hinj.mono hT)
    (fun z hz => hpos' z (hT hz))
    (fun z hz hl => abs_B_min (hpos (hT hz)).1 (hpos (hT hz)).2 (hd z (hT hz))
      (by unfold Z at hl;omega)) hzero
  obtain ⟨l,hl,hli,hlj,hl'⟩ := tri_third hi hj hij hzero (hne i hi j hj hij)
  have hl'' := hl'.trans (mul_le_mul_of_nonneg_right
    (show (T.card:ℤ) ≤ P by exact_mod_cast ht') (abs_nonneg _))
  have hn := hne i hi j hj hij
  replace hi := hT hi
  replace hj := hT hj
  replace hl := hT hl
  have hli' : Z l≠Z i := fun h => hli (hinj hl hi h)
  have hlj' : Z l≠Z j := fun h => hlj (hinj hl hj h)
  obtain ⟨hl1,hl2,_,_,hl5⟩ := aux l hl
  obtain ⟨hi1,hi2,hi3,hi4,hi5⟩ := aux i hi
  obtain ⟨hj1,hj2,hj3,hj4,hj5⟩ := aux j hj
  have ha : mag P (Z i) ≤ 4*P*mag P (Z j) := by
    have h : (mag P (Z i):ℤ) ≤ 4*P*mag P (Z j) := by
      nlinarith [mul_le_mul_of_nonneg_left hj5 (show (0:ℤ) ≤ P by omega)]
    exact_mod_cast h
  have hb : mag P (Z j) ≤ 4*P*mag P (Z i) := by
    have h : mag P (Z j) ≤ 2*mag P (Z i) := by omega
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  rcases lt_or_gt_of_ne (fun h => hij (hinj hi hj h) : Z i ≠ Z j) with h|h
  · rw [max_eq_right h.le] at hp'
    have hc : magClose P (Z i) (Z j) := ⟨(hpos' i hi).1,h,hi1,hj1,hj2,hp',ha,hb⟩
    exact ⟨_,_,hc,fun hu => ⟨Z l,(hpos' l hl).1,hli',hlj',hl1,hl2,
      tri_mag hp hc hu (hdv i hi) (hdv j hj) hn hl'' hl5⟩⟩
  rw [max_eq_left h.le] at hp'
  have hc : magClose P (Z j) (Z i) := ⟨(hpos' j hj).1,h,hj1,hi1,hi2,hp',hb,ha⟩
  rw [add_comm (W i)] at hn hl''
  exact ⟨_,_,hc,fun hu => ⟨Z l,(hpos' l hl).1,hlj',hli',hl1,hl2,
    tri_mag hp hc hu (hdv j hj) (hdv i hi) hn hl'' hl5⟩⟩
