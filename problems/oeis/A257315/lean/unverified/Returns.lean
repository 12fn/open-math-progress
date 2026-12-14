import Arithmetic
namespace Shift32
open OMA.S_oeis_a257315 OMA.R_oeis_a257315_R1

def Returns (U V : ℕ) := {j : ℕ // 2 ≤ j ∧ V < a j ∧ V < a (j+1) ∧ a (j+2) ≤ U}

instance finite_returns (U V : ℕ) : Finite (Returns U V) := by
  let f (x : Returns U V) : Fin (U+1) :=
    ⟨a (x.val+2),Nat.lt_succ_of_le x.property.2.2.2⟩
  apply Finite.of_injective f
  intro x y h
  have he : x.val+2 = y.val+2 :=
    a_injOn (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega)) (congrArg Fin.val h)
  exact Subtype.ext (Nat.add_right_cancel he)

variable {N U V W A q r c i j t X l : ℕ}

lemma launch_returns (ha : 35 ≤ A) (hau : A ≤ U) (huv : U ≤ V)
    (ctrl : Control A U) (han : A ≤ N) (hq : V < q)
    (hla : Launches N q) (hc : c ≤ A) (hh : Makes q c) :
    ∃ j : Returns U V, a (j.val+1) = q*c := by
  obtain ⟨i,⟨hi,hp,hd,_⟩,hbig⟩ := hla
  obtain ⟨hc',p,hpp,he⟩ := hh
  obtain ⟨k,hk,_,he'⟩ := saturated hi hp hd hpp
    (by rw [← he]; exact dvd_mul_right _ _)
    (by rw [← he]; exact (Nat.mul_le_mul_left q (hc.trans han)).trans_lt hbig)
  have hkc := he'.trans he.symm
  have hkt : V < a k := by
    rw [hkc]
    exact hq.trans_le (Nat.le_mul_of_pos_right _ (by omega))
  have hk3 : 3 ≤ k := by
    by_contra! hle'
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · have : a 1 = 34 := rfl
      omega
    · have : a 2 = 35 := rfl
      omega
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  obtain ⟨s,hj,hsp,hds,hds'⟩ := has_shared j (by omega)
  rw [hkc] at hds'
  have hjt : V < a j := by
    rcases hsp.dvd_mul.mp hds' with hsq | hsc
    · have hge := (a_odd_and_ge_35 hj).2
      have he' := (Nat.prime_dvd_prime_iff_eq hsp hp).mp hsq
      exact (hq.trans_le he'.symm.le).trans_le (Nat.le_of_dvd (by omega) hds)
    exact (hkt.not_ge ((ctrl j hj s hsp hds
      ((Nat.le_of_dvd (by omega) hsc).trans hc)).trans huv)).elim
  have hdm : c.minFac ∣ a (j+1) := by
    rw [hkc]; exact (Nat.minFac_dvd _).trans (dvd_mul_left _ _)
  have hv := ctrl (j+1) (by omega) _ (Nat.minFac_prime (by omega)) hdm
    ((Nat.minFac_le (by omega)).trans hc)
  exact ⟨⟨j,hj,hjt,hkt,hv⟩,hkc⟩

lemma centers_of_returns (h : Scale N U V W) :
    ∃ f g : Option (Returns U V) → ℕ,
      Function.Injective f ∧ ∀ x, U < f x ∧ f x ≤ V ∧ Companions N W (f x) (g x) := by
  obtain ⟨m,hm,hl⟩ := last_below (h.start.trans (h.nu.trans h.uv))
  let j (x : Returns U V) := x.val
  have hj' (x : Returns U V) := x.property
  let J : Option (Returns U V) → ℕ := fun x => x.elim (m+1) j
  have hjs (x : Returns U V) : j x < m+1 := by
    have hxu := (hj' x).2.2.2
    have huv := h.uv
    by_contra! hle
    exact (hl (j x+2) (by omega)).not_ge (hxu.trans huv)
  have hinj : Function.Injective J := by
    intro x y he
    cases x <;> cases y
    · rfl
    · exact ((hjs _).ne he.symm).elim
    · exact ((hjs _).ne he).elim
    rename_i x y
    exact congrArg some (Subtype.ext he)
  have hp (x : Option (Returns U V)) :
      2 ≤ J x ∧ V < a (J x) ∧ V < a (J x+1) := by
    cases x with
    | none => exact ⟨Nat.le_succ_of_le hm.1,hm.2.2⟩
    | some x => exact ⟨(hj' x).1,(hj' x).2.1,(hj' x).2.2.1⟩
  have hret (x y : Option (Returns U V)) (hxy : J x < J y) : a (J x+2) ≤ U := by
    cases x with
    | some x => exact (hj' x).2.2.2
    | none =>
      cases y with
      | some y => exact ((hjs y).asymm hxy).elim
      | none => exact (lt_irrefl _ hxy).elim
  have he (x : Option (Returns U V)) :=
    choice_before h (hp x).1 (hp x).2.1 (hp x).2.2
  choose i f g hi using he
  have hsep (x y : Option (Returns U V)) (hxy : J x < J y) : i x ≠ i y := by
    have hlt := (hi x).2.2.2.1
    have hx := hret x y hxy
    have huv := h.uv
    rcases (show J x+1 ≤ J y from hxy).eq_or_lt with he' | hl'
    · have hy := (hp y).2.2
      rw [← he'] at hy
      exact (hy.not_ge (hx.trans huv)).elim
    intro he'
    exact ((hi y).2.2.2.2 (J x+2) (by omega) hl').not_ge hx
  refine ⟨f,g,?_,?_⟩
  swap
  · intro x
    obtain ⟨hl',hu',_⟩ := exit_product h.c2 (hi x).1 (hi x).2.1
    exact ⟨hl',hu',(hi x).2.2.1⟩
  intro x y hxy
  have heq := exit_unique (hi x).1 (hi y).1 (hi x).2.1 (hxy.symm ▸ (hi y).2.1)
  rcases lt_trichotomy (J x) (J y) with hl' | he' | hg'
  · exact (hsep x y hl' heq).elim
  · exact hinj he'
  exact (hsep y x hg' heq.symm).elim


def Exceptions (l X : ℕ) := {q : ℕ // q.Prime ∧ X^l < q ∧ q ≤ (X^l)^l ∧
    Desert (2*(l+2)*(l*l)) q}

instance finite_exceptions (l X : ℕ) : Finite (Exceptions l X) :=
  Finite.of_injective (fun x : Exceptions l X =>
    (⟨x.val,Nat.lt_succ_of_le x.property.2.2.1⟩ : Fin ((X^l)^l+1)))
      fun _ _ he => Subtype.ext (congrArg Fin.val he)

noncomputable def retCount (l X : ℕ) := Nat.card (Returns (X^l) ((X^l)^l))
noncomputable def excCount (l X : ℕ) := Nat.card (Exceptions l X)

lemma return_compare (hl : 1 ≤ l) (hn : 35 ≤ N)
    (hsc : Scale X (X^l) ((X^l)^l) (((X^l)^l)^l))
    (h1 : Control N (N^l)) (hnx : N^(l+2) ≤ X) (hxn : X ≤ N^(2*(l+2))) :
    retCount l X + 1 ≤ retCount l N + excCount l X := by
  classical
  have hnu := Nat.le_self_pow (by omega : l ≠ 0) N
  have huv := Nat.le_self_pow (by omega : l ≠ 0) (N^l)
  have hnx' := (Nat.pow_le_pow_right (by omega : 0 < N)
    (by omega : l ≤ l+2)).trans hnx
  have hnxx := hnu.trans hnx'
  have hcomp := Nat.pow_le_pow_left hnx' l
  have hpow : (X^l)^l ≤ N^(2*(l+2)*(l*l)) := by
    rw [← pow_mul,pow_mul N (2*(l+2))]
    exact Nat.pow_le_pow_left hxn _
  let S := Option (Returns (X^l) ((X^l)^l))
  obtain ⟨f,g,hf,hfg⟩ := centers_of_returns hsc
  have hh (x : S) (h : Hit N (f x)) :
      ∃ j : Returns (N^l) ((N^l)^l), ∃ c ≤ N, 2 ≤ c ∧ a (j.val+1) = f x*c := by
    obtain ⟨c,hc,hc'⟩ := h
    obtain ⟨j,hj⟩ := launch_returns hn hnu huv h1 hnxx
      (hcomp.trans_lt ((hfg x).1)) (hfg x).2.2.start hc hc'
    exact ⟨j,c,hc,hc'.1,hj⟩
  have him (x : S) : ∃ z : Returns (N^l) ((N^l)^l) ⊕ Exceptions l X,
      match z with
      | .inl j => ∃ c ≤ N, 2 ≤ c ∧ a (j.val+1) = f x*c
      | .inr u => u.val = f x := by
    by_cases h : Hit N (f x)
    · obtain ⟨j,hj⟩ := hh x h
      exact ⟨.inl j,hj⟩
    have he : 0 < 2*(l+2)*(l*l) := by have : 0 < l := hl; positivity
    exact ⟨.inr ⟨f x,(hfg x).2.2.prime,(hfg x).1,(hfg x).2.1,
      desert_of_no_hit he ((hfg x).2.1.trans hpow) h⟩,rfl⟩
  choose z hz using him
  have hinj : Function.Injective z := by
    intro x y hxy
    have hx := hz x
    have hy := hz y
    rw [hxy] at hx
    apply hf
    generalize z y = v at hx hy
    cases v with
    | inr u => exact hx.symm.trans hy
    | inl j =>
      obtain ⟨c,hc,hc',he⟩ := hx
      obtain ⟨d,hd,hd',he'⟩ := hy
      exact recorded_unique (hfg x).2.2.prime (by omega : 0 < d)
        (hd.trans_lt ((hnu.trans hnx').trans_lt (hsc.nu.trans_lt (hfg x).1)))
        (he.symm.trans he') (hfg y).2.2.prime
  have hcard := Nat.card_le_card_of_injective z hinj
  let _ := Fintype.ofFinite (Returns (X^l) ((X^l)^l))
  let _ := Fintype.ofFinite (Returns (N^l) ((N^l)^l))
  let _ := Fintype.ofFinite (Exceptions l X)
  simpa only [S,retCount,excCount,Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_sum] using hcard

