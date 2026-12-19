import Graph

namespace Hoffman
variable {k : ℕ}

def Proper (f : V → Fin k) : Prop :=
  ∀ u v, H.Adj u v → f u ≠ f v

def Sees (f : V → Fin k) (u : V) (i : Fin k) : Prop :=
  ∃ w, H.Adj u w ∧ f w = i

noncomputable def distance (f : V → Fin k) (u : V) (i : Fin k) : ℕ :=
  sInf {n : ℕ | ∃ w, f w = i ∧ H.dist u w = n}

def NL (f : V → Fin k) : Prop :=
  Function.Surjective f ∧ Proper f ∧
  ∀ u v, f u = f v → (∀ i, Sees f u i ↔ Sees f v i) → u = v

def Locating (f : V → Fin k) : Prop :=
  Function.Surjective f ∧ Proper f ∧
  ∀ u v, f u = f v → (∀ i, distance f u i = distance f v i) → u = v

-- At one's own colour the minimum is zero.
theorem own_distance (f : V → Fin k) (u : V) :
    distance f u (f u) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {n : ℕ | ∃ w, f w = f u ∧ H.dist u w = n})
    ⟨u, rfl, SimpleGraph.dist_self⟩)

theorem other_distance {f : V → Fin k} (hf : Function.Surjective f)
    (u : V) (i : Fin k) (hne : f u ≠ i) :
    (Sees f u i → distance f u i = 1) ∧
    (¬ Sees f u i → distance f u i = 2) := by
  obtain ⟨x, hx⟩ := hf i
  have ne : Set.Nonempty {n : ℕ | ∃ w, f w = i ∧ H.dist u w = n} :=
    ⟨_, x, hx, rfl⟩
  obtain ⟨w, hw, hd⟩ : ∃ w, f w = i ∧ H.dist u w = distance f u i := Nat.sInf_mem ne
  have uw : u ≠ w := fun he => hne ((congrArg f he).trans hw)
  by_cases h : H.Adj u w
  · exact ⟨fun _ => hd.symm.trans (SimpleGraph.dist_eq_one_iff_adj.mpr h),
      fun hn => (hn ⟨w,h,hw⟩).elim⟩
  have htwo := hd.symm.trans (dist_two uw h)
  refine ⟨?_, fun _ => htwo⟩
  rintro ⟨v, hv, hfv⟩
  have hle : distance f u i ≤ 1 := Nat.sInf_le
    (s := {n : ℕ | ∃ w, f w = i ∧ H.dist u w = n})
    ⟨v, hfv, SimpleGraph.dist_eq_one_iff_adj.mpr hv⟩
  omega

theorem equivalent (f : V → Fin k) : Locating f ↔ NL f := by
  constructor
  · rintro ⟨hf, hp, hl⟩
    refine ⟨hf, hp, ?_⟩
    intro u v huv he
    apply hl u v huv
    intro i
    by_cases h : f u = i
    · exact (congrArg (distance f u) h.symm).trans ((own_distance f u).trans
        ((own_distance f v).symm.trans (congrArg (distance f v) (huv.symm.trans h))))
    have a := other_distance hf u i h
    have b := other_distance hf v i (huv ▸ h)
    by_cases s : Sees f u i
    · exact (a.1 s).trans (b.1 ((he i).mp s)).symm
    · exact (a.2 s).trans (b.2 (mt (he i).mpr s)).symm
  · rintro ⟨hf, hp, hn⟩
    refine ⟨hf, hp, ?_⟩
    intro u v huv he
    apply hn u v huv
    intro i
    by_cases h : f u = i
    · have no : ∀ x, f x = i → ¬Sees f x i := by
        rintro x hx ⟨w, hw, eq⟩
        exact hp x w hw (hx.trans eq.symm)
      exact iff_of_false (no u h) (no v (huv.symm.trans h))
    have a := other_distance hf u i h
    have b := other_distance hf v i (huv ▸ h)
    have eq := he i
    constructor
    · intro s
      by_contra ns
      have := a.1 s
      have := b.2 ns
      omega
    · intro s
      by_contra ns
      have := b.1 s
      have := a.2 ns
      omega

-- An injection implementing the complementary-pair bound. One free bit
-- occupies the own-colour slot. Another complements all the other slots.
open Classical in
noncomputable def pack (f : V → Fin k) (x : V × Bool × Bool) :
    Fin k × (Fin k → Bool) :=
  (f x.1, fun i => if i = f x.1 then x.2.1
                    else x.2.2 ^^ decide (Sees f x.1 i))

theorem pack_inj {f : V → Fin k} (hf : NL f) : Function.Injective (pack f) := by
  classical
  obtain ⟨_, hp, hn⟩ := hf
  rintro ⟨u,a,b⟩ ⟨v,c,d⟩ he
  have huv : f u = f v := congrArg Prod.fst he
  have hbits := congrFun (congrArg Prod.snd he)
  obtain ⟨w, hw, hw'⟩ := common (fun h => hp u v h huv)
  have su : Sees f u (f w) := ⟨w, hw, rfl⟩
  have sv : Sees f v (f w) := ⟨w, hw', rfl⟩
  have ac : a = c := by simpa [pack, huv] using hbits (f u)
  have bd : b = d := by
    simpa [pack, (hp u w hw).symm, (hp v w hw').symm, su, sv] using hbits (f w)
  have uv : u = v := by
    apply hn u v huv
    intro i
    by_cases h : i = f v
    · subst i
      exact iff_of_false (by rintro ⟨x,hx,hc⟩; exact hp u x hx (huv.trans hc.symm))
        (by rintro ⟨x,hx,hc⟩; exact hp v x hx hc.symm)
    have hx : decide (Sees f u i) = decide (Sees f v i) := by
      apply (Bool.xor_right_inj (x := d)).mp
      simpa only [pack, huv, if_neg h, bd] using hbits i
    simpa using hx
  rw [uv, ac, bd]

theorem lower {f : V → Fin k} (hf : NL f) : 6 ≤ k := by
  have h := Fintype.card_le_of_injective _ (pack_inj hf)
  simp [V] at h
  by_contra! lt
  have le : k ≤ 5 := by omega
  have h' := Nat.mul_le_mul le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  omega

end Hoffman
