import Growth
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Traffic (Q : ℕ → ℕ) (l X : ℕ) := {p : ℕ × ℕ //
    (X^l)^l < Q p.1 ∧ X < Q (p.1+1) ∧ p.2 ≤ X ∧ Makes (Q p.1) p.2}

def SparsePath (l : ℕ) : Prop :=
  ∃ Q : ℕ → ℕ, Function.Injective Q ∧
    (∀ B : ℕ, ∃ N, ∀ i ≥ N, B < Q i ∧ Edge B (Q i) (Q (i+1))) ∧
    ∀ K ≥ 1, ∃ T, ∀ X ≥ T, Finite (Traffic Q l X) ∧ Nat.card (Traffic Q l X)^K < X

variable {l X B : ℕ} {Q T : ℕ → ℕ}

lemma launches_path (hf : ∀ i, Final (Q i) (T i))
    (hs : ∀ i, Shared (Q (i+1)) (T i+1)) (i : ℕ) (hx : X < Q (i+1)) :
    Launches X (Q i) := by
  obtain ⟨h,hmax⟩ := hf i
  have hr := hs i
  have hne : Q i ≠ Q (i+1) := by
    intro he
    exact (Nat.lt_succ_self _).not_ge (hmax _ (he.symm ▸ hr))
  have hd := ((Nat.coprime_primes h.2.1 hr.2.1).mpr hne).mul_dvd_of_dvd_of_dvd
    h.2.2.2 hr.2.2.1
  have hg := (a_odd_and_ge_35 hr.1).2
  exact ⟨T i,h,(Nat.mul_lt_mul_of_pos_left hx h.2.1.pos).trans_le (Nat.le_of_dvd (by omega) hd)⟩

lemma traffic_injection (hQ : Function.Injective Q)
    (hf : ∀ i, Final (Q i) (T i)) (hs : ∀ i, Shared (Q (i+1)) (T i+1))
    (hx : 35 ≤ X) (hu : X ≤ X^l) (hv : X^l ≤ (X^l)^l) (hc : Control X (X^l)) :
    Nonempty (Traffic Q l X ↪ Returns (X^l) ((X^l)^l)) := by
  have hex (p : Traffic Q l X) :=
    launch_returns hx hu hv hc le_rfl p.property.1
      (launches_path hf hs _ p.property.2.1) p.property.2.2.1 p.property.2.2.2
  choose j hj using hex
  refine ⟨⟨j,?_⟩⟩
  intro p p' he
  have hmul := (hj p).symm.trans ((congrArg (fun x : Returns (X^l) ((X^l)^l) =>
    a (x.val+1)) he).trans (hj p'))
  have hp := (hf p.val.1).1.2.1
  have hq := recorded_unique hp (lt_of_lt_of_le (by decide : 0 < 2)
    p'.property.2.2.2.1) (p'.property.2.2.1.trans_lt ((hu.trans hv).trans_lt p.property.1))
      hmul (hf p'.val.1).1.2.1
  rw [← hq] at hmul
  exact Subtype.ext (Prod.ext (hQ hq) (Nat.eq_of_mul_eq_mul_left hp.pos hmul))

theorem path_of_few (h : ¬Perm) (hb : 35 ≤ B)
    (hc : ∀ n ≥ B, n ≤ n^l ∧ Control n (n^l)) (hr : Few (retCount l)) :
    SparsePath l := by
  obtain ⟨Q,T,ht,hf,hs⟩ := final_path h
  have hinj : Function.Injective Q := by
    intro i j he
    apply ht.injective
    exact le_antisymm ((hf j).2 _ (he ▸ (hf i).1)) ((hf i).2 _ (he.symm ▸ (hf j).1))
  refine ⟨Q,hinj,?_,?_⟩
  · intro b
    obtain ⟨M,hm⟩ := small_factor_bound h b
    obtain ⟨n,_,hn⟩ := tail h (max b M)
    have large (i : ℕ) (hi : n ≤ i) : max b M < Q i :=
      (hn _ (hi.trans (ht.id_le i))).trans_le
        (Nat.minFac_le_of_dvd (hf i).1.2.1.two_le (hf i).1.2.2.1)
    refine ⟨n,?_⟩
    intro i hi
    have h1 := large i hi
    have h2 := large (i+1) (by omega)
    exact ⟨by omega,edge_of_final hm (hf i) (hs i) (by omega) (by omega)⟩
  intro K hk
  obtain ⟨N,hn⟩ := hr K hk
  refine ⟨max N B,?_⟩
  intro X hx
  obtain ⟨hu,hctrl⟩ := hc X (by omega)
  have hv := (hc (X^l) (by omega)).1
  obtain ⟨e⟩ := traffic_injection hinj hf hs (by omega) hu hv hctrl
  exact ⟨Finite.of_injective e e.injective,
    (Nat.pow_le_pow_left (Nat.card_le_card_of_injective e e.injective) K).trans_lt
      (hn X (by omega))⟩

theorem paucity_alternative :
    ∃ l : ℕ, 1 ≤ l ∧ (¬Perm → (∃ K ≥ 1, ∀ T, ∃ X ≥ T, X ≤ excCount l X ^ K) ∨
      SparsePath l) := by
  obtain ⟨l,hl,h⟩ := count_dichotomy
  refine ⟨l,hl,?_⟩
  intro hn
  rcases h hn with h | ⟨hr,B,hb,hc⟩
  · exact Or.inl h
  exact Or.inr (path_of_few hn hb hc hr)

theorem perm_of_few_exceptions (h : ∀ l ≥ 1, Few (excCount l))
    (hp : ∀ l ≥ 1, ¬SparsePath l) : Perm := by
  by_contra hn
  obtain ⟨l,hl,h'⟩ := paucity_alternative
  rcases h' hn with ⟨K,hk,hK⟩ | hpath
  · obtain ⟨T,hT⟩ := h l hl K hk
    obtain ⟨X,hx,hc⟩ := hK T
    exact (hT X hx).not_ge hc
  exact hp l hl hpath

#print axioms paucity_alternative
#print axioms perm_of_few_exceptions
