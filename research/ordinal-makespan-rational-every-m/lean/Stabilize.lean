import Strict

open Finset
namespace OrdinalSched
variable {m K H : ℕ} {r z v : ℝ} {s : Schedule m} {i : Fin m}

theorem restrictLocal (h : LocalRate s i z v H) (le : K ≤ H) : LocalRate s i z v K :=
  fun X g e => h X g (fun a ha => (e a ha).trans le)

theorem liftLocal (h : LocalRate s i z v H) (lt : z < r) :
    ∃ w > v, LocalRate s i r w H := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  let e := (r-z)/(m:ℝ)
  have ep : 0 < e := div_pos (sub_pos.mpr lt) mp
  have eq : e*m = r-z := div_mul_cancel₀ _ mp.ne'
  refine ⟨v+e,by linarith,fun X g ends t fit => ?_⟩
  have nn : 0 ≤ volume X := by
    rw [← (ev X).map_zero]
    exact eval_mono g (fun _ => Nat.cast_nonneg _)
  linarith [h X g ends t fit,mul_nonneg ep.le nn]

def strictPrefixes (s : Schedule m) (r : ℝ) : Prop :=
  ∀ K, ∃ z < r, ∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 ∧
    ∀ i, LocalRate s i z (f i) K

theorem impossible (hm : 0 < m) {a : ℕ → Fin m}
    (strict : strictPrefixes (profile a) (ratio m)) : False := by
  have below (K) : ∃ z < ratio m, ∀ i, LocalRate (profile a) i z 0 K := by
    obtain ⟨z,zl,f,fn,_,good⟩ := strict K
    refine ⟨z,zl,fun i X g e t fit => ?_⟩
    exact le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (fn i) (sub_nonneg.mpr (bulk fit)))) (good i X g e t fit)
  have comp : competitive a (ratio m) := by
    apply (equivalence _ _).mpr
    intro X g t f i
    obtain ⟨K,e⟩ := finiteEnds X
    obtain ⟨z,lt,ok⟩ := below K
    simpa using (ok i X g e t f).trans lt.le
  obtain ⟨d,u,cert,top,dom⟩ := lines comp
  obtain ⟨z,zl,f,_,one,good⟩ := strict (univ.sup d)
  have lt (i) : f i < u i := by
    obtain ⟨w,gt,ok⟩ := liftLocal (restrictLocal (good i) (le_sup (f := d) (mem_univ i))) zl
    exact gt.trans_le (le_of_not_gt fun h => top i w h ok)
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have surplus : 1 < ∑ i, u i := one ▸ sum_lt_sum_of_nonempty
    (s := univ) univ_nonempty (fun i _ => lt i)
  obtain ⟨z,zl,w,h⟩ := strictStep cert dom surplus below
  exact zl.not_ge ((optimum hm).2 ⟨w,h⟩)

theorem takeLocal {a b : ℕ → Fin m} (same : ∀ j < K, a j = b j)
    (h : LocalRate (profile a) i z v K) : LocalRate (profile b) i z v K := by
  intro X g e t f
  have eq : load (profile b) X i = load (profile a) X i := by
    rw [byJob b X K e,byJob a X K e]
    apply sum_congr rfl
    intro j hj
    rw [same j (mem_range.mp hj)]
  rw [eq]
  exact h X g e t f

theorem stabilization (hm : 0 < m) :
    ∃ N : ℕ, ∀ K ≥ N, fluidRatio m K = ratio m := by
  by_contra! fails
  have near (n : ℕ) : ∃ (a : ℕ → Fin m) (z : ℝ), z < ratio m ∧
      ∃ f : Fin m → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 ∧
        ∀ i, LocalRate (profile a) i z (f i) n := by
    obtain ⟨K,le,ne⟩ := fails (n+1)
    have hk : 0 < K := by omega
    have less := lt_of_le_of_ne (share_lower hm hk) ne
    obtain ⟨z,⟨a,f,fn,one,ok⟩,lt⟩ := exists_lt_of_csInf_lt (share_nonempty hm hk) less
    exact ⟨a,z,lt,f,fn,one,fun i => restrictLocal (fluid_local ok i) (by omega)⟩
  choose a ha using near
  obtain ⟨b,hb⟩ := diagonal a
  apply impossible (a := b) hm
  intro K
  obtain ⟨n,le,same⟩ := hb K K
  obtain ⟨z,zl,f,fn,one,ok⟩ := ha n
  exact ⟨z,zl,f,fn,one,fun i => takeLocal same (restrictLocal (ok i) le)⟩

theorem optimal_certificate (hm : 0 < m) :
    ∃ (K : ℕ) (a : ℕ → Fin m) (d : Fin m → ℕ) (u : Fin m → ℝ),
      fluidRatio m K = ratio m ∧ (∀ i, d i ≤ K) ∧
      Certificate (profile a) (fluidRatio m K) d u ∧
      (∀ i v, u i < v → ¬LocalRate (profile a) i (fluidRatio m K) v (d i)) ∧
      (∀ i k, rc (profile a) i k ≤ line (profile a) i (d i) (u i) k) := by
  obtain ⟨N,st⟩ := stabilization hm
  obtain ⟨a,h⟩ := (optimum hm).1
  obtain ⟨d,u,cert,top,dom⟩ := lines h
  let K := max N (univ.sup d)
  refine ⟨K,a,d,u,st K (le_max_left ..),fun i =>
    (le_sup (f := d) (mem_univ i)).trans (le_max_right ..),?_⟩
  rw [st K (le_max_left ..)]
  exact ⟨cert,top,dom⟩

#print axioms stabilization
#print axioms optimal_certificate
end OrdinalSched
