import Unique
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace Lower
open OMA.S_oeis_a338024

def extend {n : ℕ} (_hn : n ≤ 9) (s : Config n) : Config 9 :=
  fun i => if hi : i.val < n then s ⟨i.val, hi⟩ else 0

lemma extend_at {n : ℕ} (hn : n ≤ 9) (s : Config n) (k : Fin n) :
    extend hn s (k.castLE hn) = s k := by simp [extend, k.isLt]

lemma extend_update {n : ℕ} (hn : n ≤ 9) (s : Config n) (k : Fin n) (v : Fin 4) :
    extend hn (Function.update s k v) = Function.update (extend hn s) (k.castLE hn) v := by
  funext i
  by_cases hi : i.val < n
  · by_cases hk : i.val = k.val
    · have he : i = k.castLE hn := Fin.ext hk
      subst i
      simp [extend_at]
    · have he : i ≠ k.castLE hn := by simpa [Fin.ext_iff] using hk
      have he' : (⟨i.val, hi⟩ : Fin n) ≠ k := by simpa [Fin.ext_iff] using hk
      simp [extend, hi, Function.update_of_ne he, Function.update_of_ne he']
  · have he : i ≠ k.castLE hn := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [extend, hi, Function.update_of_ne he]

lemma Path.extend {n : ℕ} {s t : Config n} {ks : List (Fin n)} (hp : Path s t ks)
    (hn : n ≤ 9) : Path (extend hn s) (extend hn t) (ks.map (Fin.castLE hn)) := by
  induction hp with
  | nil s => exact Path.nil _
  | @cons s t ks k hl hp ih =>
    apply Path.cons
    · intro j hj
      have hjn : j.val < n := by have := k.isLt; have := hj; simp [Fin.lt_def] at *; omega
      have hh := hl ⟨j.val, hjn⟩ (by exact hj)
      simpa [Lower.extend, hjn, k.isLt] using hh
    · rw [extend_update] at ih
      simpa only [extend_at] using ih

lemma Path.distance (hb : ∀ s, BaseCert.good s) {s t : Config 9} {ks : List (Fin 9)}
    (hp : Path s t ks) :
    BaseCert.potential (BaseCert.encode t) ≤ BaseCert.potential (BaseCert.encode s) + ks.length := by
  induction hp with
  | nil s => simp
  | @cons s t ks k hl hp ih =>
    have hh := hb (BaseCert.encode s) k
    have hd : BaseCert.decode (BaseCert.encode s) = s := finFunctionFinEquiv.symm_apply_apply _
    simp only [hd] at hh
    have := hh hl
    simp only [List.length_cons]
    omega

theorem base_values : ∀ n : Fin 9,
    BaseCert.potential (BaseCert.encode (extend (show n.val ≤ 9 by omega) (fun _ : Fin n.val => 1))) = predicted n.val := by
  decide +kernel

lemma extend_zero {n : ℕ} (hn : n ≤ 9) : extend hn (fun _ => 0) = (fun _ => 0) := by
  funext i
  simp [extend]

lemma zero_distance : BaseCert.potential (BaseCert.encode (fun _ => 0)) = 0 := by decide +kernel

lemma small_lower (hb : ∀ s, BaseCert.good s) {n : ℕ} (hn : n < 9)
    {ks : List (Fin n)} (hp : Path (fun _ => 0) (fun _ => 1) ks) : predicted n ≤ ks.length := by
  have hh := (hp.extend (by omega)).distance hb
  rw [extend_zero, zero_distance, zero_add, List.length_map] at hh
  rw [base_values ⟨n, hn⟩] at hh
  exact hh

lemma path_of_timed {n : ℕ} (m : ℕ) (f : Fin (m+1) → Config n)
    (hs : ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    ∃ ks : List (Fin n), ks.length = m ∧ Path (f 0) (f (Fin.last m)) ks := by
  induction m with
  | zero => exact ⟨[], rfl, Path.nil _⟩
  | succ m ih =>
    obtain ⟨k, hk, he⟩ := hs 0
    obtain ⟨ks, hlen, hp⟩ := ih (fun i => f i.succ) (fun i => hs i.succ)
    refine ⟨k::ks, by simpa using hlen, ?_⟩
    apply Path.cons k hk
    have he' : f 1 = Function.update (f 0) k (f 0 k + 1) := by simpa using he
    change Path (f 1) (f (Fin.last (m+1))) ks at hp
    rw [he'] at hp
    exact hp

lemma walk_distance (hb : ∀ s, BaseCert.good s) {m : ℕ} {u : Config 9}
    (h : ∃ f : Fin (m+1) → Config 9, f 0 = (fun _ => 0) ∧ f (Fin.last m) = u ∧
      ∀ i : Fin m, Step (f i.castSucc) (f i.succ)) :
    BaseCert.potential (BaseCert.encode u) ≤ m := by
  obtain ⟨f, h0, hlast, hs⟩ := h
  obtain ⟨ks, hlen, hp⟩ := path_of_timed m f hs
  rw [h0, hlast] at hp
  have hh := hp.distance hb
  simpa [zero_distance, hlen] using hh

def gateConfig (s : Fin 512) : Config 9 :=
  fun i => ⟨2+(finFunctionFinEquiv.symm s i : Fin 2).val, by omega⟩

theorem gate_check : ∀ s : Fin 512,
    894 ≤ BaseCert.potential (BaseCert.encode (gateConfig s)) + 1 +
      BaseCert.potential (BaseCert.encode (fun i => 1-gateConfig s i)) := by decide +kernel

lemma gate_bound (u : Config 9) (hu : ∀ i, u i ≠ 0 ∧ u i ≠ 1) :
    894 ≤ BaseCert.potential (BaseCert.encode u) + 1 +
      BaseCert.potential (BaseCert.encode (fun i => 1-u i)) := by
  let b : Fin 9 → Fin 2 := fun i => if u i = 2 then 0 else 1
  have he : gateConfig (finFunctionFinEquiv b) = u := by
    funext i
    simp only [gateConfig, Equiv.symm_apply_apply]
    apply Fin.ext
    change 2 + (b i).val = (u i).val
    have hi := hu i
    have h0 : (u i).val ≠ 0 := fun h => hi.1 (Fin.ext h)
    have h1 : (u i).val ≠ 1 := fun h => hi.2 (Fin.ext h)
    have hlt := (u i).isLt
    by_cases h : u i = 2
    · simp [b, h]
    · have h2 : (u i).val ≠ 2 := fun hh => h (Fin.ext hh)
      simp only [b, if_neg h]
      change 2 + 1 = (u i).val
      omega

  simpa [he] using gate_check (finFunctionFinEquiv b)

lemma ten_lower (hb : ∀ s, BaseCert.good s) {m : ℕ} (h : Solvable 10 m) : 894 ≤ m := by
  obtain ⟨u, l, r, hu, hl, hr, hsum⟩ :=
    OMA.R_oeis_a338024_R1.gate_iff.mp (show ∃ k ≤ m, Solvable (9+1) k from ⟨m, le_rfl, h⟩)
  have h₁ := walk_distance hb hl
  have h₂ := walk_distance hb hr
  have h₃ := gate_bound u hu
  omega

end Lower
namespace Lower
open OMA.S_oeis_a338024

theorem path_lower (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    (n : ℕ) {ks : List (Fin n)} (hp : Path (fun _ => 0) (fun _ => 1) ks) :
    predicted n ≤ ks.length := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 9
    · exact small_lower hb hn hp
    by_cases hten : n = 10
    · subst n
      exact ten_lower hb hp.solvable
    have h₂ := ih (n-2) (by omega) (hp.trim 2)
    have h₃ := ih (n-3) (by omega) (hp.trim 3)
    have h₄ := ih (n-4) (by omega) (hp.trim 4)
    change predicted (n-2) ≤ count 2 ks at h₂
    change predicted (n-3) ≤ count 3 ks at h₃
    change predicted (n-4) ≤ count 4 ks at h₄
    have hw : (ks.length : ℤ) ≥ 32 + count 2 ks + 2*count 3 ks + 2*count 4 ks := by
      obtain ⟨j, rfl⟩ : ∃ j, n = 6+(j+1) := ⟨n-7, by omega⟩
      exact weighted_lower hg (by omega) hp
    have hrec : predicted n = predicted (n-2) + 2*predicted (n-3) + 2*predicted (n-4) + 32 := by
      by_cases h9 : n = 9
      · subst n; decide
      · exact predicted_posrec n (by omega)
    omega

theorem solvable_lower (hg : ∀ s, Cert.good s) (hb : ∀ s, BaseCert.good s)
    {n m : ℕ} (h : Solvable n m) : predicted n ≤ m := by
  obtain ⟨ks, hlen, hp⟩ := path_of_solvable h
  simpa [hlen] using path_lower hg hb n hp

end Lower
theorem OMA.solution : OMA.R_oeis_a338024_R1.H3 := by
  intro f init rec n _hn walk u l r hu hl hr
  obtain ⟨m, hm, hs⟩ :=
    (OMA.R_oeis_a338024_R1.gate_iff (n := n) (budget := l+1+r)).mpr
      ⟨u, l, r, hu, hl, hr, le_rfl⟩
  rw [Lower.eq_predicted f init rec]
  exact_mod_cast (Lower.solvable_lower Cert.good_all BaseCert.good_all hs).trans hm
#print axioms OMA.solution
