import Definitions
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Lower
open OMA.S_oeis_a338024
abbrev Config (n : ℕ) := Fin n → Fin 4

def profile : {n : ℕ} → Config n → Cert.Profile
  | 0, _ => 0
  | n+1, s => Cert.push (s 0) (profile (fun i : Fin n => s i.succ))

lemma profile_ne_zero {n : ℕ} (s : Config (n+1)) : profile s ≠ 0 := by
  exact Cert.push_nonzero _ _

lemma profile_tower (n : ℕ) (c : Fin 4) :
    profile (fun _ : Fin (n+1) => c) = Cert.push c 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Cert.push c (profile (fun _ : Fin (n+1) => c)) = _
    rw [ih, Cert.push_single]

lemma profile_update {n : ℕ} (s : Config n) (k : Fin n) (h : Legal s k) :
    Cert.rel (s k) (profile s) (profile (Function.update s k (s k+1))) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    induction k using Fin.cases with
    | zero =>
      have ht : (fun i : Fin n => Function.update s 0 (s 0+1) i.succ) =
          (fun i : Fin n => s i.succ) := by
        funext i
        simp
      simp only [profile, Function.update_self, ht]
      exact Cert.rel_base _ _
    | succ k =>
      have hl : Legal (fun i : Fin n => s i.succ) k := by
        intro j hj
        exact h j.succ (by simpa using hj)
      have hs := ih (fun i : Fin n => s i.succ) k hl
      have hzero := h 0 (Fin.succ_pos k)
      have ht : (fun i : Fin n => Function.update s k.succ (s k.succ+1) i.succ) =
          Function.update (fun i : Fin n => s i.succ) k (s k.succ+1) := by
        funext i
        by_cases hi : i = k
        · subst i; simp
        · simp [hi, show i.succ ≠ k.succ by simpa using hi]
      simp only [profile, Function.update_of_ne (Fin.succ_ne_zero k).symm, ht]
      exact Cert.rel_push hs (s 0) hzero.1 hzero.2

inductive Path {n : ℕ} : Config n → Config n → List (Fin n) → Prop
  | nil (s) : Path s s []
  | cons {s t : Config n} {ks : List (Fin n)} (k : Fin n)
      (legal : Legal s k) (rest : Path (Function.update s k (s k+1)) t ks) :
      Path s t (k :: ks)

lemma path_of_solvable {n m : ℕ} (h : Solvable n m) :
    ∃ ks : List (Fin n), ks.length = m ∧ Path (fun _ => 0) (fun _ => 1) ks := by
  obtain ⟨f, hf, hl, hs⟩ := h
  have path_of_timed : ∀ (m : ℕ) (f : Fin (m+1) → Config n),
      (∀ i : Fin m, Step (f i.castSucc) (f i.succ)) →
      ∃ ks : List (Fin n), ks.length = m ∧ Path (f 0) (f (Fin.last m)) ks := by
    intro m
    induction m with
    | zero => intro f hs; exact ⟨[], rfl, Path.nil _⟩
    | succ m ih =>
      intro f hs
      obtain ⟨k, hk, he⟩ := hs 0
      obtain ⟨ks, hlen, hp⟩ := ih (fun i => f i.succ) (fun i => hs i.succ)
      refine ⟨k::ks, by simpa using hlen, ?_⟩
      apply Path.cons k hk
      have he' : f 1 = Function.update (f 0) k (f 0 k + 1) := by simpa using he
      change Path (f 1) (f (Fin.last (m+1))) ks at hp
      rw [he'] at hp
      exact hp
  obtain ⟨ks, hlen, hp⟩ := path_of_timed m f hs
  exact ⟨ks, hlen, by simpa [hf, hl] using hp⟩

def suffix {n : ℕ} (d : ℕ) (s : Config n) : Config (n-d) :=
  fun i => s ⟨d+i.val, by omega⟩

def trimMove {n : ℕ} (d : ℕ) (k : Fin n) : Option (Fin (n-d)) :=
  if h : d ≤ k.val then some ⟨k.val-d, by omega⟩ else none

def count {n : ℕ} (d : ℕ) (ks : List (Fin n)) : ℕ :=
  (ks.filterMap (trimMove d)).length

lemma suffix_update_lt {n : ℕ} (d : ℕ) (s : Config n) (k : Fin n)
    (h : k.val < d) (v : Fin 4) : suffix d (Function.update s k v) = suffix d s := by
  funext i
  simp only [suffix]
  apply Function.update_of_ne
  intro he
  have := congrArg Fin.val he
  simp only [Fin.val_mk] at this
  omega

lemma suffix_update_ge {n : ℕ} (d : ℕ) (s : Config n) (k : Fin n)
    (h : d ≤ k.val) (v : Fin 4) :
    suffix d (Function.update s k v) =
      Function.update (suffix d s) ⟨k.val-d, by omega⟩ v := by
  funext i
  by_cases hi : i.val = k.val-d
  · have hi' : i = ⟨k.val-d, by omega⟩ := Fin.ext hi
    rw [hi']
    have he : (⟨d+(k.val-d), by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
    simp [suffix, he]
  · have hi' : i ≠ ⟨k.val-d, by omega⟩ := by simpa [Fin.ext_iff] using hi
    have he : (⟨d+i.val, by omega⟩ : Fin n) ≠ k := by
      intro hh; have := congrArg Fin.val hh; simp at this; omega
    simp [suffix, Function.update_of_ne hi', Function.update_of_ne he]

lemma Path.trim {n : ℕ} {s t : Config n} {ks : List (Fin n)}
    (hp : Path s t ks) (d : ℕ) :
    Path (suffix d s) (suffix d t) (ks.filterMap (trimMove d)) := by
  induction hp with
  | nil s => exact Path.nil _
  | @cons s t ks k hl hp ih =>
    by_cases hk : d ≤ k.val
    · have he : (⟨d+(k.val-d), by omega⟩ : Fin n) = k := Fin.ext (by simp; omega)
      have hs : suffix d s ⟨k.val-d, by omega⟩ = s k := by simp [suffix, he]
      have hl' : Legal (suffix d s) ⟨k.val-d, by omega⟩ := by
        intro j hj
        have h := hl ⟨d+j.val, by omega⟩ (by simpa [Fin.lt_def] using (show d+j.val < k.val by exact Nat.add_lt_of_lt_sub' hj))
        simpa [suffix, he] using h
      simp only [List.filterMap_cons, trimMove, dif_pos hk]
      apply Path.cons _ hl'
      rw [suffix_update_ge d s k hk, ← hs] at ih
      exact ih
    · simp only [List.filterMap_cons, trimMove, dif_neg hk]
      rw [suffix_update_lt d s k (by omega)] at ih
      exact ih

def top6 {n : ℕ} (s : Config (6+n)) : Cert.Board := fun i => s (i.castAdd n)
def tail6 {n : ℕ} (s : Config (6+n)) : Config n := fun i => s (Fin.natAdd 6 i)
def pot {n : ℕ} (s : Config (6+n)) : ℤ := Cert.potential (Cert.encode (top6 s)) (profile (tail6 s))
def diskWeight {n : ℕ} (k : Fin n) : ℤ :=
  1 - (if 2 ≤ k.val then 1 else 0) - 2 * (if 3 ≤ k.val then 1 else 0) - 2 * (if 4 ≤ k.val then 1 else 0)

lemma weight_small : ∀ k : Fin 6, diskWeight k = Cert.weight k := by decide

lemma step_pot (hg : ∀ s, Cert.good s) {n : ℕ} (hn : 0 < n)
    (s : Config (6+n)) (k : Fin (6+n)) (hl : Legal s k) :
    pot (Function.update s k (s k+1)) ≤ pot s + diskWeight k := by
  have hne : profile (tail6 s) ≠ 0 := by
    cases n with
    | zero => omega
    | succ n => exact profile_ne_zero _
  have hd : Cert.decode (Cert.encode (top6 s)) = top6 s := finFunctionFinEquiv.symm_apply_apply _
  have hc := hg (Cert.encode (top6 s)) (profile (tail6 s)) hne
  simp only [hd] at hc
  induction k using Fin.addCases with
  | left k =>
    have hh : Cert.legal (top6 s) k := by
      intro j hj
      exact hl (j.castAdd n) hj
    have ht : top6 (Function.update s (k.castAdd n) (s (k.castAdd n)+1)) =
        Function.update (top6 s) k (top6 s k+1) := by
      exact Function.update_comp_eq_of_injective s (fun _ _ h => Fin.castAdd_inj.mp h) k _
    have hb : tail6 (Function.update s (k.castAdd n) (s (k.castAdd n)+1)) = tail6 s := by
      funext i
      apply Function.update_of_ne
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hw : diskWeight (k.castAdd n) = Cert.weight k := weight_small k
    simpa only [pot, ht, hb, hw] using hc.1 k hh
  | right k =>
    have hh : Legal (tail6 s) k := by
      intro j hj
      exact hl (Fin.natAdd 6 j) (by simpa using hj)
    have hclear : ∀ i : Fin 6, top6 s i ≠ s (Fin.natAdd 6 k) ∧
        top6 s i ≠ s (Fin.natAdd 6 k)+1 := by
      intro i
      exact hl (i.castAdd n) (by simp [Fin.lt_def]; omega)
    have ht : top6 (Function.update s (Fin.natAdd 6 k) (s (Fin.natAdd 6 k)+1)) = top6 s := by
      funext i
      apply Function.update_of_ne
      intro he
      have := congrArg Fin.val he
      simp at this
      omega
    have hb : tail6 (Function.update s (Fin.natAdd 6 k) (s (Fin.natAdd 6 k)+1)) =
        Function.update (tail6 s) k (tail6 s k+1) := by
      exact Function.update_comp_eq_of_injective s (fun _ _ h => (Fin.natAdd_inj 6).mp h) k _
    have hr := profile_update (tail6 s) k hh
    have hv := of_decide_eq_true (List.all_eq_true.mp (hc.2 _ hclear) _ hr)
    have hw : diskWeight (Fin.natAdd 6 k) = -4 := by
      simp [diskWeight, show 2 ≤ 6+k.val by omega, show 3 ≤ 6+k.val by omega,
        show 4 ≤ 6+k.val by omega]
    simpa only [pot, ht, hb, hw, sub_eq_add_neg] using hv

lemma weighted_count {n : ℕ} (ks : List (Fin n)) :
    (ks.map diskWeight).sum = (ks.length : ℤ) - count 2 ks - 2 * count 3 ks - 2 * count 4 ks := by
  induction ks with
  | nil => simp [count]
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    simp only [count, List.filterMap_cons, trimMove, diskWeight]
    split_ifs <;> simp_all <;> omega

lemma Path.weighted {n : ℕ} (hg : ∀ s, Cert.good s) (hn : 0 < n)
    {s t : Config (6+n)} {ks : List (Fin (6+n))} (hp : Path s t ks) :
    pot t ≤ pot s + (ks.map diskWeight).sum := by
  induction hp with
  | nil s => simp
  | cons k hl hp ih =>
    have hh := step_pot hg hn _ k hl
    simp only [List.map_cons, List.sum_cons]
    linarith

lemma weighted_lower (hg : ∀ s, Cert.good s) {n : ℕ} (hn : 0 < n)
    {ks : List (Fin (6+n))} (hp : Path (fun _ => 0) (fun _ => 1) ks) :
    (ks.length : ℤ) ≥ 32 + count 2 ks + 2 * count 3 ks + 2 * count 4 ks := by
  have hh := hp.weighted hg hn
  have h0 : pot (fun _ : Fin (6+n) => (0 : Fin 4)) = 0 := by
    cases n with
    | zero => omega
    | succ n =>
      unfold pot
      change Cert.potential (Cert.encode (fun _ => 0)) (profile (fun _ : Fin (n+1) => 0)) = 0
      rw [profile_tower]
      decide +kernel
  have h1 : pot (fun _ : Fin (6+n) => (1 : Fin 4)) = 32 := by
    cases n with
    | zero => omega
    | succ n =>
      unfold pot
      change Cert.potential (Cert.encode (fun _ => 1)) (profile (fun _ : Fin (n+1) => 1)) = 32
      rw [profile_tower]
      decide +kernel
  rw [h0, h1, weighted_count] at hh
  linarith

lemma Path.timed {n : ℕ} {s t : Config n} {ks : List (Fin n)} (hp : Path s t ks) :
    ∃ f : Fin (ks.length+1) → Config n, f 0 = s ∧ f (Fin.last ks.length) = t ∧
      ∀ i : Fin ks.length, Step (f i.castSucc) (f i.succ) := by
  induction hp with
  | nil s => exact ⟨fun _ => s, rfl, rfl, fun i => i.elim0⟩
  | @cons s t ks k hl hp ih =>
    obtain ⟨f, h0, hlast, hs⟩ := ih
    refine ⟨Fin.cases s f, rfl, ?_, ?_⟩
    · change Fin.cases s f (Fin.last (ks.length+1)) = t
      rw [show Fin.last (ks.length+1) = (Fin.last ks.length).succ from rfl, Fin.cases_succ]
      exact hlast
    · intro i
      induction i using Fin.cases with
      | zero =>
        simp only [List.length_cons, Fin.castSucc_zero, Fin.cases_zero, Fin.cases_succ]
        rw [h0]
        exact ⟨k, hl, rfl⟩
      | succ i => simpa using hs i

lemma Path.solvable {n : ℕ} {ks : List (Fin n)}
    (hp : Path (fun _ => 0) (fun _ => 1) ks) : Solvable n ks.length := hp.timed

end Lower
