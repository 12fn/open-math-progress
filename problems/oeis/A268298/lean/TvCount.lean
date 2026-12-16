import TvDir
open Finset OMA.S_oeis_a268298
namespace A268298

open Filter MeasureTheory Topology Set ArithmeticFunction

set_option maxHeartbeats 800000 in
theorem big_semiprime_count {R D k : ℕ} (hr : 4096≤R) (hd : 1≤D) (hd' : D≤R)
    (hu : R≤2^D) {S : Finset ℕ}
    (hs : ∀ n ∈ S, ∃ p q, TvBig R k p q ∧ n=3^k*(p*q)) :
    (S.card:ℝ)≤(2*(R:ℝ)*(1500*D)+1)*16 := by
  choose! p q h using hs
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp;positivity
  obtain ⟨i,hi,hm⟩ := S.exists_max_image p hne
  obtain ⟨H,hH,hR,J,hJ⟩ := tv_index hr hd hu (h i hi).1
  let z (n : ℕ) := (H:ℤ)*p n-J*q n
  let B := R*(1500*D)
  have hz (n : ℕ) (hn : n∈S) : |z n|≤B := hJ _ _ (h n hn).1 (hm _ hn)
  apply count_layer (fun j n => n∈S ∧ z n=j) (by norm_num)
  · exact fun n hn => ⟨_,hn,rfl⟩
  · intro I hI
    have hh : I ⊆ Finset.Icc (-(B:ℤ)) B := by
      intro j hj
      obtain ⟨n,hn,rfl⟩ := hI j hj
      exact Finset.mem_Icc.mpr (abs_le.mp (hz n hn))
    have hc := Finset.card_le_card hh
    rw [Int.card_Icc] at hc
    have : I.card≤2*B+1 := by omega
    exact_mod_cast (show I.card≤2*R*(1500*D)+1 by rwa [mul_assoc])
  intro j T hT
  rcases T.eq_empty_or_nonempty with rfl|⟨m,hm⟩
  · norm_num
  have hinj : Set.InjOn q T := by
    intro a ha b hb he
    have h1 := (hT a ha).2.trans (hT b hb).2.symm
    unfold z at h1
    rw [he] at h1
    have h2 : p a=p b := by exact_mod_cast mul_left_cancel₀ (by positivity : (H:ℤ)≠0) (sub_left_inj.mp h1)
    rw [(h a (hT a ha).1).2,(h b (hT b hb).1).2,he,h2]
  rw [←Finset.card_image_of_injOn hinj]
  let t := 3^(k+1)
  obtain ⟨ht,ht',_⟩ := tv_big (by omega) (rfl : t=3^(k+1)) (h m (hT m hm).1).1
  have h1 : |j|≤(R:ℤ)^3 := by
    rw [←(hT m hm).2]
    apply (hz m (hT m hm).1).trans
    have : B≤R^3 := by unfold B; nlinarith [Nat.mul_le_mul_left R (Nat.mul_le_mul (show 1500≤R by omega) hd')]
    exact_mod_cast this
  have ht9 : 9≤(t:ℤ) := by omega
  have h2 := tv_size (by omega : (8:ℤ)≤R) ht9 (by omega) h1 (by omega : (0:ℤ)<H) (by omega)
  have h3 := tv_card (show 1<R by omega) (tv_nonzero ht9 hH) h2 (S:=T.image q)
  refine le_trans (Nat.cast_le.mpr (h3 ?_)) (by norm_num)
  intro b hb
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hb
  have e := (h n (hT n hn).1).1
  obtain ⟨_,_,h4,_⟩ := tv_big (by omega) (rfl : t=3^(k+1)) e
  have ho := e.ord
  have hl := e.large
  refine ⟨e.prime',by omega,?_⟩
  rw [←(hT n hn).2]
  exact tv_div (variable_cubic e.prime e.prime' (by omega) (by omega) ho k rfl h4 e.sol)
